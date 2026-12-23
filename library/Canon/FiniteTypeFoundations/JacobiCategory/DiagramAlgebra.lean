import Canon.FiniteTypeFoundations.JacobiCategory.DisjointUnion
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The graded algebra of coloured diagrams

The disjoint union makes the space of diagrams with coloured legs a commutative algebra, graded
by the degree, half the number of all vertices. A map of colours gives a map of algebras.

## Main definitions

* `DiagramSpace.degreePart`: the part of each degree.
* `DiagramSpace.recolour u`: the change of colours along `u`.
* `DiagramSpace.strut x y`, `DiagramSpace.strutsOfMatrix A`: struts and their combinations.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u w

namespace DiagramSpace

variable {k : Type u} [CommRing k] {C : Type}

theorem mulHom_of_of {V W L M : Type} [Fintype V] [Fintype W] [Fintype L] [Fintype M]
    (G : Diagram V L) (col : L → C) (H : Diagram W M) (col' : M → C) :
    mulHom k C (of k G col) (of k H col') = of k (G.sum H) (Sum.elim col col') := by
  classical
  rw [mulHom, lift_of, LinearMap.flip_apply, lift_of, LinearMap.flip_apply,
    LinearMap.compr₂_apply, Space.union_cls_cls, ofSpace_cls]

theorem mulHom_comm (x y : DiagramSpace k C) : mulHom k C x y = mulHom k C y x := by
  have h : mulHom k C = (mulHom k C).flip := by
    refine hom_ext fun n L _ _ G col => hom_ext fun m M _ _ H col' => ?_
    rw [LinearMap.flip_apply, mulHom_of_of, mulHom_of_of, Diagram.sum_comm H G]
    refine of_map (H.sum G) (Equiv.sumComm _ _) (Equiv.sumComm M L) _ _ ?_
    rintro (l | l) <;> rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

theorem mulHom_assoc (x y z : DiagramSpace k C) :
    mulHom k C (mulHom k C x y) z = mulHom k C x (mulHom k C y z) := by
  have h : (mulHom k C).compr₂ (mulHom k C) =
      (LinearMap.llcomp k _ _ _ ∘ₗ mulHom k C).compl₂ (mulHom k C) := by
    refine hom_ext fun n L _ _ G col => hom_ext fun m M _ _ H col' =>
      hom_ext fun p N _ _ K col'' => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.llcomp_apply, mulHom_of_of]
    rw [Diagram.sum_assoc G H K]
    refine (of_map ((G.sum H).sum K) (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc L M N) _ _ ?_).symm
    rintro ((l | l) | l) <;> rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h x) y) z

theorem mulHom_nil (x : DiagramSpace k C) :
    mulHom k C (of k (Diagram.nil (Fin 0) (Fin 0)) Fin.elim0) x = x := by
  have h : mulHom k C (of k (Diagram.nil (Fin 0) (Fin 0)) Fin.elim0) = LinearMap.id := by
    refine hom_ext fun n L _ _ G col => ?_
    rw [mulHom_of_of, LinearMap.id_apply]
    refine (of_map ((Diagram.nil (Fin 0) (Fin 0)).sum G) (Equiv.emptySum _ _)
      (Equiv.emptySum (Fin 0) L) _ col ?_).symm.trans ?_
    · rintro (l | l)
      · exact l.elim0
      · rfl
    · refine congrArg (fun D => of k D col) (Diagram.ext fun a => ?_)
      rcases a with ⟨v, i⟩ | l
      · rw [Diagram.map_pair]
        rcases h : G.pair (Sum.inl (v, i)) with b | b <;>
          simp [Diagram.sum, Diagram.ofPerm, Diagram.sumEquiv, h]
      · rw [Diagram.map_pair]
        rcases h : G.pair (Sum.inr l) with b | b <;>
          simp [Diagram.sum, Diagram.ofPerm, Diagram.sumEquiv, h]
  exact LinearMap.congr_fun h x

variable (k C)

/-- The commutative ring structure on `A(C)` in which the product of two diagrams is their
disjoint union, with the colours kept, and the unit is the empty diagram. -/
instance instCommRing : CommRing (DiagramSpace k C) :=
  { (inferInstance : AddCommGroup (DiagramSpace k C)) with
    mul := fun x y => mulHom k C x y
    one := of k (Diagram.nil (Fin 0) (Fin 0)) Fin.elim0
    left_distrib := fun x y z => map_add (mulHom k C x) y z
    right_distrib := fun x y z => LinearMap.map_add₂ (mulHom k C) x y z
    zero_mul := fun x => LinearMap.map_zero₂ (mulHom k C) x
    mul_zero := fun x => map_zero (mulHom k C x)
    mul_assoc := mulHom_assoc
    one_mul := mulHom_nil
    mul_one := fun x => (mulHom_comm x _).trans (mulHom_nil x)
    mul_comm := mulHom_comm }

instance instAlgebra : Algebra k (DiagramSpace k C) :=
  Algebra.ofModule (fun r x y => LinearMap.map_smul₂ (mulHom k C) r x y)
    (fun r x y => map_smul (mulHom k C x) r y)

variable {k C}

theorem of_mul_of {V W L M : Type} [Fintype V] [Fintype W] [Fintype L] [Fintype M]
    (G : Diagram V L) (col : L → C) (H : Diagram W M) (col' : M → C) :
    of k G col * of k H col' = of k (G.sum H) (Sum.elim col col') :=
  mulHom_of_of G col H col'

theorem one_def : (1 : DiagramSpace k C) = of k (Diagram.nil (Fin 0) (Fin 0)) Fin.elim0 := rfl

/-! ### The grading by the degree -/

variable (k C)

/-- The part of degree `d` of `A(C)`: the span of the diagrams with `2 d` vertices, univalent and
trivalent together, so that the degree is half the total number of vertices.

See more: chm-functorial-lmo-invariant p.15
Convention: before completion, over any commutative ring. -/
def degreePart (d : ℕ) : Submodule k (DiagramSpace k C) :=
  BasedSpace.degreePart k (Empty.elim : Empty → Bool) C d

variable {k C}

/-- The number of vertices of a graph is even. -/
theorem even_card_vertices {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L) :
    Even (Fintype.card V + Fintype.card L) := by
  classical
  have hinv : G.pair ^ 2 = 1 := Equiv.ext fun a => by simp [pow_two]
  have hsupp : G.pair.support = Finset.univ := Finset.eq_univ_iff_forall.mpr fun a =>
    Equiv.Perm.mem_support.mpr (G.pair_ne a)
  obtain ⟨r, hr⟩ := hsupp ▸ Equiv.Perm.two_dvd_card_support hinv
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hr
  exact ⟨r - Fintype.card V, by omega⟩

theorem of_mem_degreePart {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L) (col : L → C)
    {d : ℕ} (hd : Fintype.card V + Fintype.card L = 2 * d) :
    of k G col ∈ degreePart k C d := by
  classical
  have hdeg : (ofColoured G col).degree = d := by
    show (Fintype.card V + Fintype.card L) / 2 = d
    omega
  rw [of_eq, ← hdeg]
  exact BasedSpace.of_mem_degreePart (ofColoured G col)

theorem degreePart_induction {d : ℕ} {P : DiagramSpace k C → Prop} {x : DiagramSpace k C}
    (hx : x ∈ degreePart k C d) (h0 : P 0)
    (hof : ∀ (n : ℕ) (L : Type) [Fintype L] [DecidableEq L] (G : Diagram (Fin n) L)
      (col : L → C), n + Fintype.card L = 2 * d → P (of k G col))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : k) x, P x → P (r • x)) : P x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [show BasedSpace.of k _ C D = (of k D.graph (colour D) : DiagramSpace k C) from
      basedOf_eq D,
      ← of_map D.graph (Fintype.equivFin D.V) (Equiv.refl D.L) (colour D) (colour D) fun _ => rfl]
    refine hof _ _ _ _ ?_
    obtain ⟨j, hj⟩ := even_card_vertices D.graph
    rw [ListedDiagram.degree] at hD
    omega
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx => exact hsmul r x hx

instance degreePart.gradedMonoid : SetLike.GradedMonoid (degreePart k C) where
  one_mem := of_mem_degreePart _ _ (by simp)
  mul_mem i j x y hx hy := by
    refine degreePart_induction (P := fun x => x * y ∈ degreePart k C (i + j)) hx (by simp)
      (fun n L _ _ G col hn => ?_)
      (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
      (fun r a ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha)
    refine degreePart_induction (P := fun y => of k G col * y ∈ degreePart k C (i + j)) hy
      (by simp) (fun m M _ _ H col' hm => ?_)
      (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb)
      (fun r a ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha)
    rw [of_mul_of]
    refine of_mem_degreePart _ _ ?_
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega

/-! ### Change of colours and struts -/

variable (k) {C' : Type}

/-- The change of colours along a map `u`, as a linear map: the leg of colour `c` gets the colour
`u c`. -/
def recolourHom (u : C → C') : DiagramSpace k C →ₗ[k] DiagramSpace k C' :=
  lift (fun _ _ _ col => ofSpace k (u ∘ col))
    (fun _ _ _ _ _ _ e col x => ofSpace_relabelLegs e (u ∘ col) x)

/-- The change of colours along a map `u`, as a map of algebras: in every diagram the colour `c`
of a leg is replaced by `u c`.

See more: chm-functorial-lmo-invariant p.21
Convention: `u` need not be injective; colours that it identifies are merged. -/
def recolour (u : C → C') : DiagramSpace k C →ₐ[k] DiagramSpace k C' :=
  AlgHom.ofLinearMap (recolourHom k u)
    (by
      rw [one_def, one_def, recolourHom, lift_of, ofSpace_cls]
      exact congrArg (of k _) (funext fun l => l.elim0))
    (fun x y => by
      have h : (mulHom k C).compr₂ (recolourHom k u) =
          (mulHom k C').compl₁₂ (recolourHom k u) (recolourHom k u) := by
        refine hom_ext fun n L _ _ G col => hom_ext fun m M _ _ H col' => ?_
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mulHom_of_of, recolourHom,
          lift_of, ofSpace_cls]
        exact congrArg (of k _) (Sum.comp_elim u col col')
      exact LinearMap.congr_fun (LinearMap.congr_fun h x) y)

variable {k}

@[simp]
theorem recolour_of {V L : Type} [Fintype V] [Fintype L] (u : C → C') (G : Diagram V L)
    (col : L → C) : recolour k u (of k G col) = of k G (u ∘ col) := by
  classical
  show recolourHom k u (of k G col) = _
  rw [recolourHom, lift_of, ofSpace_cls]

theorem recolour_mem_degreePart (u : C → C') (d : ℕ) (x : DiagramSpace k C)
    (hx : x ∈ degreePart k C d) : recolour k u x ∈ degreePart k C' d :=
  degreePart_induction (P := fun x => recolour k u x ∈ degreePart k C' d) hx (by simp)
    (fun n L _ _ G col hn => by
      rw [recolour_of]
      exact of_mem_degreePart G _ (by rwa [Fintype.card_fin]))
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun r a ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha)

variable (k)

/-- The strut with ends of colours `x` and `y`: a single edge between two legs, of degree one.

See more: chm-functorial-lmo-invariant p.15
Convention: `x = y` is allowed. -/
def strut (x y : C) : DiagramSpace k C :=
  of k SmallDiagram.strut.graph ![x, y]

variable {k}

theorem strut_mem_degreePart (x y : C) : strut k x y ∈ degreePart k C 1 :=
  of_mem_degreePart _ _ (by
    show Fintype.card Empty + Fintype.card (Fin 2) = 2 * 1
    simp)

variable (k)

/-- The combination of struts `∑ i j, A i j • (i — j)` of a matrix `A` indexed by the colours.

See more: chm-functorial-lmo-invariant p.15
Convention: all ordered pairs of colours are summed, so an off-diagonal pair contributes twice for a symmetric matrix; the colours form a finite set. -/
def strutsOfMatrix [Fintype C] (A : Matrix C C k) : DiagramSpace k C :=
  ∑ i, ∑ j, A i j • strut k i j

variable {k}

theorem strutsOfMatrix_mem_degreePart [Fintype C] (A : Matrix C C k) :
    strutsOfMatrix k A ∈ degreePart k C 1 :=
  Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (strut_mem_degreePart i j)

end DiagramSpace

end FiniteTypeFoundations

end
