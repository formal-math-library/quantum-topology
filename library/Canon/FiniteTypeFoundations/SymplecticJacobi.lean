import Canon.Jacobi.Space
import Canon.Jacobi.Union
import Canon.Lemmas.Jacobi.ConnSum
import Mathlib.Algebra.DirectSum.Module

/-!
# Symplectic Jacobi diagrams

The rational vector space of Jacobi diagrams without strut component whose legs are coloured by
vectors, modulo AS, IHX and multilinearity in each colour, with its grading by the number of
trivalent vertices and the subspaces spanned by connected diagrams.

## Main definitions

* `FiniteTypeFoundations.SymplecticJacobi.Space H`: the space `A(H)`.
* `FiniteTypeFoundations.SymplecticJacobi.Space.degreePart H k`: its internal degree `k` part.
* `FiniteTypeFoundations.SymplecticJacobi.Space.connectedPart H k`: the space `A^c_k(H)`.
* `FiniteTypeFoundations.SymplecticJacobi.Space.emptyDiagram`: the empty diagram, the unit.
* `FiniteTypeFoundations.SymplecticJacobi.Series H`: the completion by internal degree.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace SymplecticJacobi

open Jacobi

section strutFree

variable {V W L M : Type*}

/-- Renaming the half-edges at trivalent vertices and the legs keeps struts. -/
theorem legsOnVertices_map_iff (D : Diagram V L) (a : V × Fin 3 ≃ W × Fin 3) (g : L ≃ M) :
    (D.map (Equiv.sumCongr a g)).LegsOnVertices ↔ D.LegsOnVertices := by
  constructor
  · intro h l
    obtain ⟨p, hp⟩ := h (g l)
    rw [show (Sum.inr (g l) : HalfEdge W M) = Equiv.sumCongr a g (Sum.inr l) from rfl,
      Diagram.map_pair_apply] at hp
    rcases hq : D.pair (Sum.inr l) with q | q
    · exact ⟨q, rfl⟩
    · rw [hq] at hp; cases hp
  · intro h l
    obtain ⟨l, rfl⟩ := g.surjective l
    obtain ⟨p, hp⟩ := h l
    exact ⟨a p, by
      rw [show (Sum.inr (g l) : HalfEdge W M) = Equiv.sumCongr a g (Sum.inr l) from rfl,
        Diagram.map_pair_apply, hp]
      rfl⟩

variable [DecidableEq L]

open Classical in
/-- The projection of the combinations of graphs with fixed points that keeps the graphs without
strut component and sends the others to zero. -/
def strutFree : Jacobi.Space ℚ L →ₗ[ℚ] Jacobi.Space ℚ L :=
  Jacobi.Space.lift (fun n D => if D.LegsOnVertices then Jacobi.Space.of ℚ n D else 0)
    (fun n D f => by
      rw [Jacobi.Space.of_relabel]
      exact if_congr (legsOnVertices_map_iff D _ _) rfl rfl)
    (fun n D v i j hij => by
      have hiff : (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).LegsOnVertices ↔
          D.LegsOnVertices := by
        rw [← Equiv.Perm.sumCongr_swap_refl (v, i) (v, j)]
        exact legsOnVertices_map_iff D _ _
      rw [Jacobi.Space.of_swap_slots _ _ _ hij, if_congr hiff rfl rfl]
      split_ifs <;> simp)
    (fun n D v w hvw h => by
      have hiff : ∀ j : Fin 3,
          (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).LegsOnVertices ↔
            D.LegsOnVertices := fun j => by
        rw [← Equiv.Perm.sumCongr_swap_refl (v, 2) (w, j)]
        exact legsOnVertices_map_iff D _ _
      rw [if_congr (hiff 1) rfl rfl, if_congr (hiff 2) rfl rfl]
      split_ifs
      · exact Jacobi.Space.of_ihx n D hvw h
      · rw [add_zero])

open Classical in
@[simp]
theorem strutFree_of (n : ℕ) (D : Diagram (Fin n) L) :
    strutFree (Jacobi.Space.of ℚ n D) =
      if D.LegsOnVertices then Jacobi.Space.of ℚ n D else 0 :=
  Jacobi.Space.lift_of _ _ _ _ n D

open Classical in
/-- The projection commutes with renaming the points. -/
theorem strutFree_relabelLegs [DecidableEq M] (e : L ≃ M) (x : Jacobi.Space ℚ L) :
    strutFree (Jacobi.Space.relabelLegs ℚ e x) = Jacobi.Space.relabelLegs ℚ e (strutFree x) := by
  have key : strutFree.comp (Jacobi.Space.relabelLegs ℚ e) =
      (Jacobi.Space.relabelLegs ℚ e).comp strutFree :=
    Jacobi.Space.hom_ext fun n D => by
      simp only [LinearMap.comp_apply, Jacobi.Space.relabelLegs_of, strutFree_of]
      have hiff : (D.relabelLegs e).LegsOnVertices ↔ D.LegsOnVertices :=
        legsOnVertices_map_iff D _ _
      rw [if_congr hiff rfl rfl]
      split_ifs <;> simp
  exact LinearMap.congr_fun key x

/-- Renaming the points by the identity changes nothing. -/
theorem relabelLegs_refl' (x : Jacobi.Space ℚ L) :
    Jacobi.Space.relabelLegs ℚ (Equiv.refl L) x = x := by
  have key : Jacobi.Space.relabelLegs ℚ (Equiv.refl L) = LinearMap.id :=
    Jacobi.Space.hom_ext fun n D => by
      simp [Diagram.relabelLegs, Diagram.legEquiv]
  exact LinearMap.congr_fun key x

end strutFree

variable (H : Type)

/-- The combinations of pairs of a family of colours, at points `0, …, m - 1` for some `m`, and a
combination of graphs with these fixed points modulo AS and IHX. -/
abbrev Coloured : Type _ := DirectSum (Σ m : ℕ, Fin m → H) fun p => Jacobi.Space ℚ (Fin p.1)

variable {H}

open Classical in
/-- The element of `Coloured H` given by the colours `c` and a combination of graphs. -/
def coloured {m : ℕ} (c : Fin m → H) : Jacobi.Space ℚ (Fin m) →ₗ[ℚ] Coloured H :=
  DirectSum.lof ℚ (Σ m : ℕ, Fin m → H) (fun p => Jacobi.Space ℚ (Fin p.1)) ⟨m, c⟩

variable (H) [AddCommGroup H] [Module ℚ H]

/-- The relations imposed on the graphs with coloured points: renamed points carry their colours
along, a graph with a strut component is zero, and a graph is linear in the colour of each
point. -/
def relators : Set (Coloured H) :=
  {x | ∃ (m m' : ℕ) (e : Fin m ≃ Fin m') (c : Fin m' → H) (y : Jacobi.Space ℚ (Fin m)),
      x = coloured c (Jacobi.Space.relabelLegs ℚ e y) - coloured (c ∘ e) y} ∪
  {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H),
      ¬ D.LegsOnVertices ∧ x = coloured c (Jacobi.Space.of ℚ n D)} ∪
  {x | ∃ (m : ℕ) (c : Fin m → H) (l : Fin m) (a b : H) (y : Jacobi.Space ℚ (Fin m)),
      x = coloured (Function.update c l (a + b)) y - coloured (Function.update c l a) y
        - coloured (Function.update c l b) y} ∪
  {x | ∃ (m : ℕ) (c : Fin m → H) (l : Fin m) (r : ℚ) (a : H) (y : Jacobi.Space ℚ (Fin m)),
      x = coloured (Function.update c l (r • a)) y - r • coloured (Function.update c l a) y}

/-- The space `A(H)` of symplectic Jacobi diagrams: the rational combinations of finite
vertex-oriented uni-trivalent graphs without strut component, with a colour in the rational vector
space `H` at each univalent vertex, modulo AS, IHX and linearity in the colour of each leg. The
univalent vertices have no order: renaming them with their colours changes nothing. The
symplectic form of `H` enters only in the product of diagrams. The graphs may be empty or
disconnected, and components without legs are allowed.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, §3.1, the space A(H_ℚ) of symplectic Jacobi diagrams
See more: chm-functorial-lmo-invariant p.15, A^Y(C), the quotient of A(C) by the ideal of the struts
Convention: diagrams with a strut component are set to zero, which is leaving them out as AS, IHX and linearity do not mix them with the others; the completion by internal degree is `SymplecticJacobi.Series`. -/
def Space : Type :=
  Coloured H ⧸ Submodule.span ℚ (relators H)

instance : AddCommGroup (Space H) := Submodule.Quotient.addCommGroup _

instance : Module ℚ (Space H) := Submodule.Quotient.module _

namespace Space

variable {H}

/-- The quotient map from the graphs with coloured points. -/
def mk : Coloured H →ₗ[ℚ] Space H := Submodule.mkQ _

/-- The **class of a coloured Jacobi diagram** in `A(H)`, the vertices and the legs being numbered;
zero when the diagram has a strut component.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, §3.1, a Jacobi diagram with legs coloured by H_ℚ as an element of A(H_ℚ)
Convention: the diagram is given with numbered vertices and legs, the numbering being forgotten in the class. -/
def ofFin {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) : Space H :=
  mk (coloured c (Jacobi.Space.of ℚ n D))

theorem mk_surjective : Function.Surjective (mk (H := H)) := Submodule.mkQ_surjective _

theorem mk_eq_zero_of_mem {x : Coloured H} (hx : x ∈ relators H) : mk x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hx)

theorem ofFin_eq_zero {n m : ℕ} {D : Diagram (Fin n) (Fin m)} (h : ¬ D.LegsOnVertices)
    (c : Fin m → H) : ofFin D c = 0 :=
  mk_eq_zero_of_mem (Or.inl (Or.inl (Or.inr ⟨n, m, D, c, h, rfl⟩)))

/-- Renamed points carry their colours along. -/
theorem mk_coloured_relabelLegs {m m' : ℕ} (e : Fin m ≃ Fin m') (c : Fin m' → H)
    (y : Jacobi.Space ℚ (Fin m)) :
    mk (coloured c (Jacobi.Space.relabelLegs ℚ e y)) = mk (coloured (c ∘ e) y) := by
  rw [← sub_eq_zero, ← map_sub]
  exact mk_eq_zero_of_mem (Or.inl (Or.inl (Or.inl ⟨m, m', e, c, y, rfl⟩)))

section relations

variable {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (c : Fin m → H)

theorem ofFin_relabel (f : Equiv.Perm (Fin n)) : ofFin (D.relabel f) c = ofFin D c := by
  rw [ofFin, ofFin, Jacobi.Space.of_relabel]

theorem ofFin_relabelLegs (e : Equiv.Perm (Fin m)) :
    ofFin (D.relabelLegs e) (c ∘ e.symm) = ofFin D c := by
  rw [ofFin, ← Jacobi.Space.relabelLegs_of, mk_coloured_relabelLegs, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id]
  rfl

theorem ofFin_swap_slots (v : Fin n) {i j : Fin 3} (hij : i ≠ j) :
    ofFin (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) c = - ofFin D c := by
  rw [ofFin, ofFin, Jacobi.Space.of_swap_slots _ _ _ hij, map_neg, map_neg]

theorem ofFin_ihx {v w : Fin n} (hvw : v ≠ w)
    (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    ofFin D c = ofFin (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) c
      + ofFin (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) c := by
  rw [ofFin, ofFin, ofFin, Jacobi.Space.of_ihx n D hvw h, map_add, map_add]

theorem ofFin_update_add (l : Fin m) (a b : H) :
    ofFin D (Function.update c l (a + b)) =
      ofFin D (Function.update c l a) + ofFin D (Function.update c l b) := by
  rw [ofFin, ofFin, ofFin, ← sub_eq_zero, ← sub_sub, ← map_sub, ← map_sub]
  exact mk_eq_zero_of_mem (Or.inl (Or.inr ⟨m, c, l, a, b, _, rfl⟩))

theorem ofFin_update_smul (l : Fin m) (r : ℚ) (a : H) :
    ofFin D (Function.update c l (r • a)) = r • ofFin D (Function.update c l a) := by
  rw [ofFin, ofFin, ← sub_eq_zero, ← map_smul, ← map_sub]
  exact mk_eq_zero_of_mem (Or.inr ⟨m, c, l, r, a, _, rfl⟩)

end relations

section ofSpace

variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

/-- The element of `A(H)` given by a combination of graphs on a finite set `L` of points and a
colour at each point: the points are forgotten, and graphs with a strut component are sent to
zero. It does not depend on the numbering of the points, by `ofSpace_relabelLegs`. -/
def ofSpace (c : L → H) : Jacobi.Space ℚ L →ₗ[ℚ] Space H :=
  mk.comp ((coloured (c ∘ (Fintype.equivFin L).symm)).comp
    (Jacobi.Space.relabelLegs ℚ (Fintype.equivFin L)))

/-- The class in `A(H)` of a graph with any finite sets of vertices and legs and a colour at each
leg; zero when the graph has a strut component. -/
def cls {V : Type} [Fintype V] (D : Diagram V L) (c : L → H) : Space H := ofSpace c (D.cls ℚ)

/-- Renaming the points does not change the element. -/
theorem ofSpace_relabelLegs (c : M → H) (e : L ≃ M) (x : Jacobi.Space ℚ L) :
    ofSpace c (Jacobi.Space.relabelLegs ℚ e x) = ofSpace (c ∘ e) x := by
  simp only [ofSpace, LinearMap.comp_apply, Jacobi.Space.relabelLegs_relabelLegs]
  have key : e.trans (Fintype.equivFin M) = (Fintype.equivFin L).trans
      ((Fintype.equivFin L).symm.trans (e.trans (Fintype.equivFin M))) := by
    ext l
    simp
  rw [key, ← Jacobi.Space.relabelLegs_relabelLegs, mk_coloured_relabelLegs]
  congr 3
  funext l
  simp

@[simp]
theorem ofSpace_of {m : ℕ} (c : Fin m → H) (n : ℕ) (D : Diagram (Fin n) (Fin m)) :
    ofSpace c (Jacobi.Space.of ℚ n D) = ofFin D c := by
  rw [ofSpace, LinearMap.comp_apply, LinearMap.comp_apply, mk_coloured_relabelLegs,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  rfl

theorem cls_fin {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) :
    cls D c = ofFin D c := by
  rw [cls, Diagram.cls_fin, ofSpace_of]

theorem ofSpace_eq_fin (c : L → H) {m : ℕ} (e : L ≃ Fin m) (x : Jacobi.Space ℚ L) :
    ofSpace c x = ofSpace (c ∘ e.symm) (Jacobi.Space.relabelLegs ℚ e x) := by
  rw [ofSpace_relabelLegs, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- The element is additive in the colour of each point. -/
theorem ofSpace_update_add (c : L → H) (l : L) (a b : H) :
    ofSpace (Function.update c l (a + b)) =
      ofSpace (Function.update c l a) + ofSpace (Function.update c l b) := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.add_apply, ofSpace_eq_fin _ (Fintype.equivFin L),
    Function.update_comp_equiv, Equiv.symm_symm]
  refine LinearMap.congr_fun (f := ofSpace (Function.update (c ∘ (Fintype.equivFin L).symm) _ _))
    (g := ofSpace (Function.update (c ∘ (Fintype.equivFin L).symm) _ a) +
      ofSpace (Function.update (c ∘ (Fintype.equivFin L).symm) _ b)) ?_ _
  exact Jacobi.Space.hom_ext fun n D => by simp [ofFin_update_add]

/-- The element is homogeneous in the colour of each point. -/
theorem ofSpace_update_smul (c : L → H) (l : L) (r : ℚ) (a : H) :
    ofSpace (Function.update c l (r • a)) = r • ofSpace (Function.update c l a) := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.smul_apply, ofSpace_eq_fin _ (Fintype.equivFin L),
    Function.update_comp_equiv, Equiv.symm_symm]
  refine LinearMap.congr_fun (f := ofSpace (Function.update (c ∘ (Fintype.equivFin L).symm) _ _))
    (g := r • ofSpace (Function.update (c ∘ (Fintype.equivFin L).symm) _ a)) ?_ _
  exact Jacobi.Space.hom_ext fun n D => by simp [ofFin_update_smul]

end ofSpace

section lift

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

open Classical in
/-- A linear map out of `Coloured H` is given by one for each family of colours. -/
def liftColoured (F : ∀ (L : Type) [Fintype L] [DecidableEq L],
    (L → H) → Jacobi.Space ℚ L →ₗ[ℚ] M) : Coloured H →ₗ[ℚ] M :=
  DirectSum.toModule ℚ _ M fun p => F (Fin p.1) p.2

omit [AddCommGroup H] [Module ℚ H] in
@[simp]
theorem liftColoured_coloured (F : ∀ (L : Type) [Fintype L] [DecidableEq L],
    (L → H) → Jacobi.Space ℚ L →ₗ[ℚ] M) {m : ℕ} (c : Fin m → H) (y : Jacobi.Space ℚ (Fin m)) :
    liftColoured F (coloured c y) = F (Fin m) c y := by
  classical
  exact DirectSum.toModule_lof (M := fun p : Σ m : ℕ, Fin m → H => Jacobi.Space ℚ (Fin p.1))
    ℚ (φ := fun p => F (Fin p.1) p.2) ⟨m, c⟩ y

theorem relators_le_ker_liftColoured
    (F : ∀ (L : Type) [Fintype L] [DecidableEq L], (L → H) → Jacobi.Space ℚ L →ₗ[ℚ] M)
    (hperm : ∀ (L L' : Type) [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
      (e : L ≃ L') (c : L' → H) (x : Jacobi.Space ℚ L),
      F L' c (Jacobi.Space.relabelLegs ℚ e x) = F L (c ∘ e) x)
    (hadd : ∀ (L : Type) [Fintype L] [DecidableEq L] (c : L → H) (l : L) (a b : H),
      F L (Function.update c l (a + b)) =
        F L (Function.update c l a) + F L (Function.update c l b))
    (hsmul : ∀ (L : Type) [Fintype L] [DecidableEq L] (c : L → H) (l : L) (r : ℚ) (a : H),
      F L (Function.update c l (r • a)) = r • F L (Function.update c l a))
    (hstrut : ∀ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H),
      ¬ D.LegsOnVertices → F (Fin m) c (Jacobi.Space.of ℚ n D) = 0) :
    Submodule.span ℚ (relators H) ≤ LinearMap.ker (liftColoured F) := by
  rw [Submodule.span_le]
  rintro x (((⟨m, m', e, c, y, rfl⟩ | ⟨n, m, D, c, hD, rfl⟩) | ⟨m, c, l, a, b, y, rfl⟩) |
      ⟨m, c, l, r, a, y, rfl⟩) <;>
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, liftColoured_coloured]
  · rw [hperm, sub_self]
  · exact hstrut n m D c hD
  · rw [hadd, LinearMap.add_apply, add_sub_cancel_left, sub_self]
  · rw [hsmul, LinearMap.smul_apply, sub_self]

/-- A linear map out of `A(H)` is given by a linear map on the graphs with named points for every
family of colours, which does not depend on the names, is linear in each colour and is zero on
graphs with a strut component. -/
def lift (F : ∀ (L : Type) [Fintype L] [DecidableEq L], (L → H) → Jacobi.Space ℚ L →ₗ[ℚ] M)
    (hperm : ∀ (L L' : Type) [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
      (e : L ≃ L') (c : L' → H) (x : Jacobi.Space ℚ L),
      F L' c (Jacobi.Space.relabelLegs ℚ e x) = F L (c ∘ e) x)
    (hadd : ∀ (L : Type) [Fintype L] [DecidableEq L] (c : L → H) (l : L) (a b : H),
      F L (Function.update c l (a + b)) =
        F L (Function.update c l a) + F L (Function.update c l b))
    (hsmul : ∀ (L : Type) [Fintype L] [DecidableEq L] (c : L → H) (l : L) (r : ℚ) (a : H),
      F L (Function.update c l (r • a)) = r • F L (Function.update c l a))
    (hstrut : ∀ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H),
      ¬ D.LegsOnVertices → F (Fin m) c (Jacobi.Space.of ℚ n D) = 0) :
    Space H →ₗ[ℚ] M :=
  Submodule.liftQ _ (liftColoured F) (relators_le_ker_liftColoured F hperm hadd hsmul hstrut)

@[simp]
theorem lift_ofFin (F : ∀ (L : Type) [Fintype L] [DecidableEq L],
      (L → H) → Jacobi.Space ℚ L →ₗ[ℚ] M)
    (hperm) (hadd) (hsmul) (hstrut) {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) :
    lift F hperm hadd hsmul hstrut (ofFin D c) = F (Fin m) c (Jacobi.Space.of ℚ n D) :=
  (Submodule.liftQ_apply _ _ _).trans (liftColoured_coloured F c _)

end lift

/-- Two linear maps out of `A(H)` that agree on all diagrams are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {f g : Space H →ₗ[ℚ] M}
    (h : ∀ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H),
      f (ofFin D c) = g (ofFin D c)) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := mk_surjective x
  refine LinearMap.congr_fun (f := f.comp mk) (g := g.comp mk) ?_ y
  classical
  refine DirectSum.linearMap_ext ℚ fun p => Jacobi.Space.hom_ext fun n D => ?_
  exact h n p.1 D p.2

theorem induction_on {P : Space H → Prop} (x : Space H) (h0 : P 0)
    (hof : ∀ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H), P (ofFin D c))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : ℚ) x, P x → P (r • x)) : P x := by
  have htop : Submodule.span ℚ
      {x : Space H | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H), x = ofFin D c} =
      ⊤ := by
    refine (Submodule.ker_mkQ _).symm.trans (LinearMap.ker_eq_top.mpr (hom_ext fun n m D c => ?_))
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨n, m, D, c, rfl⟩)
  have hx : x ∈ Submodule.span ℚ
      {x : Space H | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H), x = ofFin D c} :=
    htop ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨n, m, D, c, rfl⟩ := hx; exact hof n m D c
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx => exact hsmul r x hx

variable (H)

/-- The part of internal degree `k` of `A(H)`: the span of the classes of the diagrams with
exactly `k` trivalent vertices. Each relation keeps the number of trivalent vertices.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, §2.1, grading of A(H_ℚ) by internal degree -/
def degreePart (k : ℕ) : Submodule ℚ (Space H) :=
  Submodule.span ℚ {x | ∃ (m : ℕ) (D : Diagram (Fin k) (Fin m)) (c : Fin m → H), x = ofFin D c}

/-- The space `A^c_k(H)` of connected symplectic Jacobi diagrams of internal degree `k`: the span
in `A(H)` of the classes of the connected diagrams with exactly `k` trivalent vertices. Since
there is no strut, a connected diagram has at least one trivalent vertex, so this is zero for
`k = 0`. Each relation keeps connectedness, so this is the space of connected diagrams modulo
the same relations.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, §3.1, the connected part A^c_k(H_ℚ) of internal degree k
Convention: the empty diagram is not connected. -/
def connectedPart (k : ℕ) : Submodule ℚ (Space H) :=
  Submodule.span ℚ
    {x | ∃ (m : ℕ) (D : Diagram (Fin k) (Fin m)) (c : Fin m → H), D.Connected ∧ x = ofFin D c}

/-- The space `A^c(H)` of connected symplectic Jacobi diagrams, the sum of its parts of internal
degree `k`.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, §3.1, A^c(H_ℚ) = Prim A(H_ℚ), spanned by connected diagrams
See more: chm-functorial-lmo-invariant p.47, A^{Y,c}, spanned by the connected diagrams without strut -/
def connected : Submodule ℚ (Space H) := ⨆ k, connectedPart H k

end Space

namespace Space

/-- The empty diagram `∅` in `A(H)`: the class of the graph without vertices.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, §3.1, Definition 3.2, the unit ∅ of (A, ∅, ⋆, ε, Δ, S) -/
def emptyDiagram : Space H := ofFin (Diagram.nil (Fin 0) (Fin 0)) Fin.elim0

end Space

/-- The completion of `A(H)` by the internal degree: the formal series with one term in each
internal degree.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, §3.1, completion of A(H_ℚ) by internal degree
See more: chm-functorial-lmo-invariant p.15, the i-degree completion of A^Y(C) -/
abbrev Series : Type _ := (k : ℕ) → Space.degreePart H k

/-- The term of internal degree `k` of a series, as an element of `A(H)`.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, §3.1, the internal degree k part of an element of the completion of A(H_ℚ) -/
def Series.component {H : Type} [AddCommGroup H] [Module ℚ H] (f : Series H) (k : ℕ) : Space H :=
  f k

end SymplecticJacobi

end FiniteTypeFoundations

end
