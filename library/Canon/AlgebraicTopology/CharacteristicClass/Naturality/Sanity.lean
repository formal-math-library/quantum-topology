import Canon.AlgebraicTopology.CharacteristicClass.Naturality
import Canon.Lemmas.AlgebraicTopology.BundleClassFamilies
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Tests of the naturality axiom for Stiefel–Whitney classes

* families that satisfy the axiom: the unit family `w = 1`, and the rank modulo 2 in degree `0`;
* a family that does not: the one with `w_0 = 1` over the bases with at most one point only;
* what the axiom gives: isomorphic bundles over one base have the same classes, the classes of a
  pull-back bundle are the pull-backs of the classes, the classes of positive degree of a
  trivial bundle vanish, and the class of degree `0` of the trivial line bundle over the point
  vanishes when that over the two-point space does.
-/

namespace Bundle.NaturalitySanity

open AlgebraicTopology Bundle.ClassFamilies

/-! ### Families that satisfy the axiom, and one that does not -/

/-- The unit family, with `w_0(ξ) = 1` and `w_i(ξ) = 0` for `i > 0`, satisfies the naturality
axiom. -/
theorem isNatural_unitFamily : ModTwoClassFamily.IsNatural unitFamily :=
  fun i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ _ _ => (map_constClass f 1 i).symm

/-- The rank modulo 2, as a class of degree `0`, satisfies the naturality axiom: a bundle map is
an isomorphism on the fibres, so it preserves the rank. -/
theorem isNatural_rankFamily : ModTwoClassFamily.IsNatural rankFamily := by
  intro i B₁ B₂ _ _ F₁ F₂ _ _ _ _ _ _ E₁ E₂ _ _ _ _ _ _ _ _ _ _ _ _ f g _ hg
  rcases isEmpty_or_nonempty B₁ with hB | ⟨⟨b⟩⟩
  · exact (subsingleton_singularCohomology_of_isEmpty i).elim _ _
  · obtain ⟨L, -⟩ := hg b
    show constClass (Module.finrank ℝ F₁ : ZMod 2) i =
      singularCohomologyB.map (ZMod 2) (ZMod 2) i f (constClass (Module.finrank ℝ F₂ : ZMod 2) i)
    rw [map_constClass,
      finrank_eq_of_fibre_equiv (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂) b (f b) L]

/-- The family with `w_0(ξ) = 1` over the bases with at most one point and `w_0(ξ) = 0` over the
other bases does not satisfy the naturality axiom: the map of the two-point space to the point is
covered by a bundle map of the trivial line bundles. -/
theorem not_isNatural_pointFamily : ¬ ModTwoClassFamily.IsNatural pointFamily := by
  intro h
  have h0 := h 0 ℝ ℝ (Bundle.Trivial Bool ℝ) (Bundle.Trivial Unit ℝ) (ContinuousMap.const Bool ())
    (fun x => ⟨(), x.2⟩) (continuous_trivialMap ℝ (ContinuousMap.const Bool ()))
    (fun b => ⟨LinearEquiv.refl ℝ ℝ, fun _ => rfl⟩)
  rw [pointFamily_of_not_subsingleton 0 ℝ (Bundle.Trivial Bool ℝ)
      (fun hs => Bool.false_ne_true (hs.elim false true)),
    pointFamily_of_subsingleton, map_constClass, ← constClass_zero_eq 0] at h0
  exact zero_ne_one (constClass_injective h0)

/-! ### What the axiom gives -/

section Consequences

variable {w : ModTwoClassFamily}

/-- Under the naturality axiom, two vector bundles over the same base that are isomorphic, by a
continuous map of the total spaces that is a linear isomorphism on every fibre, have the same
classes. -/
theorem eq_of_iso (hw : w.IsNatural) (i : ℕ) {B : Type} [TopologicalSpace B] (F₁ F₂ : Type)
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂] (E₁ E₂ : B → Type)
    [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module ℝ (E₁ b)] [TopologicalSpace (TotalSpace F₁ E₁)]
    [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    [∀ b, AddCommMonoid (E₂ b)] [∀ b, Module ℝ (E₂ b)] [TopologicalSpace (TotalSpace F₂ E₂)]
    [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
    (L : ∀ b, E₁ b ≃ₗ[ℝ] E₂ b)
    (hL : Continuous (fun x : TotalSpace F₁ E₁ => (⟨x.1, L x.1 x.2⟩ : TotalSpace F₂ E₂))) :
    w i F₁ E₁ = w i F₂ E₂ := by
  have h := hw i F₁ F₂ E₁ E₂ (ContinuousMap.id B) _ hL (fun b => ⟨L b, fun _ => rfl⟩)
  rw [singularCohomologyB.map_id] at h
  exact h

/-- Under the naturality axiom the classes of a pull-back bundle are the pull-backs of the
classes: `w_i(f^* ξ) = f^* w_i(ξ)`. -/
theorem pullback_eq (hw : w.IsNatural) (i : ℕ) {B₁ B₂ : Type} [TopologicalSpace B₁]
    [TopologicalSpace B₂] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (E : B₂ → Type) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [VectorBundle ℝ F E] (f : C(B₁, B₂)) :
    w i F ((f : B₁ → B₂) *ᵖ E) = singularCohomologyB.map (ZMod 2) (ZMod 2) i f (w i F E) :=
  hw i F F ((f : B₁ → B₂) *ᵖ E) E f (Bundle.Pullback.lift f) (_root_.Pullback.continuous_lift F E f)
    (fun b => ⟨LinearEquiv.refl ℝ (E (f b)), fun _ => rfl⟩)

/-- Under the naturality axiom the classes of positive degree of a trivial bundle vanish: the
bundle is pulled back from a point, whose cohomology of positive degree is zero. -/
theorem trivial_eq_zero (hw : w.IsNatural) (i : ℕ) {B : Type} [TopologicalSpace B] (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    w (i + 1) F (Bundle.Trivial B F) = 0 := by
  have h := hw (i + 1) F F (Bundle.Trivial B F) (Bundle.Trivial Unit F) (ContinuousMap.const B ())
    (fun x => ⟨(), x.2⟩) (continuous_trivialMap F (ContinuousMap.const B ()))
    (fun b => ⟨LinearEquiv.refl ℝ F, fun _ => rfl⟩)
  have hpt : w (i + 1) F (Bundle.Trivial Unit F) = 0 :=
    (subsingleton_singularCohomology_of_subsingleton (ZMod 2) Unit (ZMod 2)
      (Nat.succ_ne_zero i)).elim _ _
  rw [h, hpt, map_zero]

/-- Under the naturality axiom, a family whose class of degree `0` vanishes on the trivial line
bundle over the two-point space has a vanishing class of degree `0` on the trivial line bundle
over the point: the map `p` of the two-point space to the point is covered by a bundle map, so
that the class over two points is `p^*` of the class over the point, and `p` has a section. A
family with a non-zero class over the point and the class zero over two points is therefore not
natural. -/
theorem trivial_unit_eq_zero_of_trivial_bool_eq_zero (hw : w.IsNatural)
    (h : w 0 ℝ (Bundle.Trivial Bool ℝ) = 0) : w 0 ℝ (Bundle.Trivial Unit ℝ) = 0 := by
  have h0 := hw 0 ℝ ℝ (Bundle.Trivial Bool ℝ) (Bundle.Trivial Unit ℝ) (ContinuousMap.const Bool ())
    (fun x => ⟨(), x.2⟩) (continuous_trivialMap ℝ (ContinuousMap.const Bool ()))
    (fun b => ⟨LinearEquiv.refl ℝ ℝ, fun _ => rfl⟩)
  have h1 := congrArg (singularCohomologyB.map (ZMod 2) (ZMod 2) 0 (ContinuousMap.const Unit true))
    h0
  rw [h, map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp] at h1
  have h2 : (ContinuousMap.const Bool ()).comp (ContinuousMap.const Unit true) =
      ContinuousMap.id Unit := by
    ext
  rw [h2, singularCohomologyB.map_id] at h1
  exact h1.symm

end Consequences

end Bundle.NaturalitySanity
