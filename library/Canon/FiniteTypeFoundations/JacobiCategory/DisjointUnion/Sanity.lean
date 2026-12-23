import Canon.FiniteTypeFoundations.JacobiCategory.DisjointUnion
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Degree

/-!
# Tests for the disjoint union of coloured diagrams

The disjoint union is that of graphs with named legs, is the product of the algebra, and remembers
how the colours are joined.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace JacobiCategoryDisjointUnionSanity

open DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C C' : Type}

/-- The vectors `e₀`, `e₁`, `e₂`. -/
def unit (i a : Fin 3) : k := if i = a then 1 else 0

/-- The product of two diagrams consists of both. -/
theorem mulHom_disjointUnion {V W L M : Type} [Fintype V] [Fintype W] [Fintype L] [Fintype M]
    (G : Diagram V L) (col : L → C) (H : Diagram W M) (col' : M → C) :
    mulHom k C (of k G col) (of k H col') = of k (G.sum H) (Sum.elim col col') :=
  mulHom_of_of G col H col'

/-- The product is that of the algebra, with the empty diagram as unit. -/
theorem mulHom_eq_mul (x y : DiagramSpace k C) :
    mulHom k C x y = x * y ∧ mulHom k C 1 x = x :=
  ⟨rfl, one_mul x⟩

/-- Two struts side by side take the product of the values of the linear forms. -/
theorem crossEval_two_struts (v : C → Fin 3 → k) (a b c d : C) :
    crossEval k v (mulHom k C (strut k a b) (strut k c d)) =
      (∑ i, v a i * v b i) * ∑ i, v c i * v d i := by
  rw [show mulHom k C (strut k a b) (strut k c d) = strut k a b * strut k c d from rfl,
    crossEval_mul, crossEval_strut, crossEval_strut]

/-- The product of two struts remembers how the colours are joined. -/
theorem two_struts_ne [Nontrivial k] :
    mulHom k (Fin 2) (strut k 0 0) (strut k 1 1) ≠ mulHom k (Fin 2) (strut k 0 1) (strut k 0 1) := by
  intro h
  have h' := congrArg (crossEval k fun (i : Fin 2) a => (unit i.castSucc a : k)) h
  rw [crossEval_two_struts, crossEval_two_struts] at h'
  simp [unit] at h'

/-- The product adds degrees. -/
theorem mulHom_mem_degreePart {d e : ℕ} {x y : DiagramSpace k C} (hx : x ∈ degreePart k C d)
    (hy : y ∈ degreePart k C e) : mulHom k C x y ∈ degreePart k C (d + e) :=
  SetLike.mul_mem_graded hx hy

/-- Without colours the space is the library's space of graphs without legs. -/
theorem ofSpace_empty_bijective :
    Function.Bijective (ofSpace k (Empty.elim : Empty → Empty)) := by
  classical
  have hempty : ∀ {L : Type}, (L → Empty) → IsEmpty L := fun col => ⟨fun l => (col l).elim⟩
  let back : DiagramSpace k Empty →ₗ[k] Space k Empty :=
    lift (fun L _ _ col => Space.relabelLegs k (@Equiv.equivOfIsEmpty L Empty (hempty col) _))
      (fun L L' _ _ _ _ e col x => by
        rw [Space.relabelLegs_relabelLegs]
        congr 1
        exact congrArg _ (Equiv.ext fun l => (col (e l)).elim))
  have hl : back.comp (ofSpace k (Empty.elim : Empty → Empty)) = LinearMap.id :=
    Space.hom_ext fun n G => by
      rw [LinearMap.comp_apply, ofSpace_of, LinearMap.id_apply]
      refine (lift_of _ _ G _).trans ?_
      rw [Diagram.cls_fin, show (@Equiv.equivOfIsEmpty Empty Empty (hempty Empty.elim) _) =
        Equiv.refl Empty from Equiv.ext fun x => x.elim, Space.relabelLegs_refl]
  have hr : (ofSpace k (Empty.elim : Empty → Empty)).comp back = LinearMap.id :=
    hom_ext fun n L _ _ G col => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, lift_of, Space.relabelLegs_cls, ofSpace_cls]
      refine of_map G (Equiv.refl (Fin n))
        (@Equiv.equivOfIsEmpty L Empty (hempty col) _) col Empty.elim fun l => (col l).elim
  exact ⟨fun x y h => (LinearMap.congr_fun hl x).symm.trans
    ((congrArg back h).trans (LinearMap.congr_fun hl y)),
    fun z => ⟨back z, LinearMap.congr_fun hr z⟩⟩

/-- The union of two struts of colour `0` is counted once by the library's count of the diagrams
with four legs of colour `0` and no vertex. -/
theorem lengthIndicator_two_struts :
    BasedSpace.lengthIndicator ℚ (Empty.elim : Empty → Bool) (Fin 1) (Sum.inr 0) 4
      (mulHom ℚ (Fin 1) (of ℚ (V := Empty) (L := Fin 2) SmallDiagram.strut.graph fun _ => 0)
        (of ℚ (V := Empty) (L := Fin 2) SmallDiagram.strut.graph fun _ => 0)) = 1 := by
  classical
  rw [show mulHom ℚ (Fin 1) (of ℚ (V := Empty) (L := Fin 2) SmallDiagram.strut.graph fun _ => 0)
      (of ℚ (V := Empty) (L := Fin 2) SmallDiagram.strut.graph fun _ => 0) = _ from
    mulHom_of_of (V := Empty) (W := Empty) (L := Fin 2) (M := Fin 2) _ _ _ _, DiagramSpace.of_eq]
  refine (BasedSpace.lengthIndicator_of _ _ _).trans
    (if_pos ⟨⟨fun e : Empty ⊕ Empty => e.elim Empty.elim Empty.elim⟩, ?_⟩)
  refine (List.toFinset_card_of_nodup ((ofColoured _ _).legs_nodup _)).symm.trans
    ((congrArg Finset.card (?_ : _ = (Finset.univ : Finset (Fin 2 ⊕ Fin 2)))).trans rfl)
  ext (l : Fin 2 ⊕ Fin 2)
  refine List.mem_toFinset.trans ((mem_ofColoured_legs _ _ l 0).trans ?_)
  exact iff_of_true (Subsingleton.elim _ _) (Finset.mem_univ l)

/-- The product is commutative and associative, and the empty diagram is its unit on both sides. -/
theorem mulHom_laws (x y z : DiagramSpace k C) :
    mulHom k C x y = mulHom k C y x ∧
      mulHom k C (mulHom k C x y) z = mulHom k C x (mulHom k C y z) ∧
      mulHom k C x (of k (Diagram.nil (Fin 0) (Fin 0)) Fin.elim0) = x :=
  ⟨mul_comm x y, mul_assoc x y z, mul_one x⟩

end JacobiCategoryDisjointUnionSanity

end FiniteTypeFoundations

end
