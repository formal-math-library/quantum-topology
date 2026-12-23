import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Comparison

/-!
# Homotopies that exhibit a functor as a pullback functor

Let `q : C ⟶ X` be an inner fibration and `f : x ⟶ y` an edge of `X`.  A functor `r : C_y ⟶ C_x` is
a pullback functor along `f` if there is a homotopy over `f` from `r` to the identity whose
components are Cartesian edges.  Two such functors are isomorphic.

## Main definitions and results

* `ComplementaryLemmas.IsCartesianPull f r R`: the homotopy `R` exhibits `r` as a pullback functor.
* `ComplementaryLemmas.IsCartesianPull.nonempty_iso`: pullback functors along an edge are isomorphic.
-/

universe u

open CategoryTheory Bicategory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace ComplementaryLemmas

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatCartesianPull (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] {x y : X _⦋0⦌} {f : SSet.Edge x y}

/-- `R` is a homotopy with Cartesian components over the edge `f` from the functor `r` between the
fibres to the identity. -/
structure IsCartesianPull (f : SSet.Edge x y) (r : fiberQCat q y ⟶ fiberQCat q x)
    (R : fiber q y ⊗ Δ[1] ⟶ C) : Prop where
  over : R ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge
  zero : ι₀ ≫ R = r.hom ≫ pullback.fst _ _
  one : ι₁ ≫ R = pullback.fst _ _
  cartesian (c : (fiber q y) _⦋0⦌) :
    IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ R))

/-- The homotopy that defines `f^*` is one. -/
theorem isCartesianPull_pullHomotopy (F : FiberAdjunction q f) :
    IsCartesianPull f F.pull F.pullHomotopy :=
  ⟨F.pullHomotopy_over, F.pullHomotopy_zero, F.pullHomotopy_one, F.pullHomotopy_cartesian⟩

namespace IsCartesianPull

variable {r s : fiberQCat q y ⟶ fiberQCat q x} {R S : fiber q y ⊗ Δ[1] ⟶ C}

/-- A homotopy over `f` factors through one with Cartesian components. -/
theorem exists_hom (hR : IsCartesianPull f r R) (hS : IsCartesianPull f s S) :
    ∃ (φ : r ⟶ s) (v : fiber q y ⊗ Δ[1] ⟶ fiber q x), IsHomotopyClass v φ.base ∧
      IsCompositeOver q (X.σ 0 f.edge) (v ≫ pullback.fst _ _) S R := by
  obtain ⟨w, hw⟩ := exists_isCompositeOver_right (q := q) (X.σ 0 f.edge) hS.cartesian (e := R)
    (hR.one.trans hS.one.symm) (by rw [hS.over, δ_zero_σ_zero]) (by rw [hR.over, δ_one_σ_zero])
  obtain ⟨φ, v, hv, rfl⟩ := exists_isHomotopyClass (x := x) (a := r) (b := s) (w := w)
    (by rw [hw.comp_eq.1, δ_two_σ_zero, f.src_eq]) (by rw [← hw.ι₀_comp, hR.zero])
    (by rw [hw.ι₁_eq_ι₀, hS.zero])
  exact ⟨φ, v, hv, hw⟩

/-- The functors of two homotopies with Cartesian components over `f` are isomorphic. -/
theorem nonempty_iso (hR : IsCartesianPull f r R) (hS : IsCartesianPull f s S) :
    Nonempty (r ≅ s) := by
  have key : ∀ {r s : fiberQCat q y ⟶ fiberQCat q x} {R S : fiber q y ⊗ Δ[1] ⟶ C}
      (hR : IsCartesianPull f r R) {φ : r ⟶ s} {ψ : s ⟶ r}
      {v v' : fiber q y ⊗ Δ[1] ⟶ fiber q x}, IsHomotopyClass v φ.base → IsHomotopyClass v' ψ.base →
      IsCompositeOver q (X.σ 0 f.edge) (v ≫ pullback.fst _ _) S R →
      IsCompositeOver q (X.σ 0 f.edge) (v' ≫ pullback.fst _ _) R S → φ ≫ ψ = 𝟙 r := by
    intro r s R S hR φ ψ v v' hv hv' hw hw'
    obtain ⟨m, hm⟩ := exists_isHomotopyClass_of_hom (φ ≫ ψ)
    refine eq_id_of_isCompositeOver hm ?_
    have h₁ := (IsCompositeOver.assoc_edge f.src_eq
      ((comp_eq_iff_isCompositeOver hv hv' hm).1 rfl) hw').2 hw
    have h₂ := isCompositeOver_const_left hR.over
    have := isCompositeOver_of_comp_eq f.src_eq hR.cartesian h₁ h₂ h₂
    rwa [hR.zero] at this
  obtain ⟨φ, v, hv, hw⟩ := hR.exists_hom hS
  obtain ⟨ψ, v', hv', hw'⟩ := hS.exists_hom hR
  exact ⟨⟨φ, ψ, key hR hv hv' hw hw', key hS hv' hv hw' hw⟩⟩

end IsCartesianPull

end ComplementaryLemmas
