import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Divisor

/-!
# Torsors from rational frames

Let `U` and `W i` be non-empty open sets covering an integral scheme and let `e i` be families of
rational characters which are units on `W i ∩ U` and differ by units on `W i ∩ W j`.  They are the
translations from frames over the `W i` to a section over `U` of a torsor of the split torus.
This is the torsor attached to linear forms on the characters and locally principal divisors
missing `U`, the `e i` being powers of local equations.

## Main results

* `AlgebraicGeometry.SplitTorus.exists_ratTranslation_eq_of_frames`: the torsor.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry.SplitTorus

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left]

/-- **Torsors from rational frames.** -/
theorem exists_ratTranslation_eq_of_frames [Flat (scheme k M).hom]
    [LocallyOfFinitePresentation (scheme k M).hom] (U : X.left.Opens) [Nonempty U] {J : Type*}
    (W : J → X.left.Opens) [∀ i, Nonempty (W i)] (hcov : ∀ x, x ∈ U ∨ ∃ i, x ∈ W i)
    (e : J → (Multiplicative M →* X.left.functionFieldˣ))
    (hU : ∀ i m, IsRationalUnit (W i ⊓ U) (e i m))
    (he : ∀ i j m, IsRationalUnit (W i ⊓ W j) ((e i * (e j)⁻¹) m)) :
    ∃ (P : Over (Spec (CommRingCat.of k))) (π : P ⟶ X) (_ : RightActObj (scheme k M) P)
      (hP : IsPullback (RightActObj.act (M := scheme k M) (X := P)) (fst P (scheme k M)) π π)
      (_ : Flat π.left) (_ : Surjective π.left) (_ : LocallyOfFinitePresentation π.left)
      (β : openOver U ⟶ P) (hβ : β ≫ π = openι U) (σ : ∀ i, openOver (W i) ⟶ P)
      (hσ : ∀ i, σ i ≫ π = openι (W i)), ∀ i, ratTranslation hP (hσ i) hβ = e i := by
  classical
  let S : X.left.Opens → Prop := fun V ↦ V ≤ U ∨ ∃ i, V ≤ W i
  have hS : ∀ V' V, V' ≤ V → S V → S V' := fun V' V h hV ↦
    hV.imp h.trans (Exists.imp fun _ ↦ h.trans)
  have hScov : ∀ x, ∃ V, x ∈ V ∧ S V := fun x ↦
    (hcov x).elim (fun h ↦ ⟨U, h, .inl le_rfl⟩) fun ⟨i, h⟩ ↦ ⟨W i, h, .inr ⟨i, le_rfl⟩⟩
  -- the translation from the frame on an open set to the section on `U`
  let a : X.left.Opens → (Multiplicative M →* X.left.functionFieldˣ) := fun V ↦
    if V ≤ U then 1 else if h : ∃ i, V ≤ W i then e h.choose else 1
  have haW : ∀ i {V : X.left.Opens}, V ≤ W i → ∀ m, IsRationalUnit V ((e i * (a V)⁻¹) m) := by
    intro i V hV m
    by_cases h₁ : V ≤ U
    · have : (e i * (a V)⁻¹) m = e i m := by simp [a, h₁]
      rw [this]
      exact IsRationalUnit.mono (le_inf hV h₁) (@hU i m)
    · have h₂ : ∃ j, V ≤ W j := ⟨i, hV⟩
      simp only [a, if_neg h₁, dif_pos h₂]
      exact IsRationalUnit.mono (le_inf hV h₂.choose_spec) (@he i h₂.choose m)
  have ha : ∀ {V' V : X.left.Opens}, V' ≤ V → S V →
      ∀ m, IsRationalUnit V' ((a V * (a V')⁻¹) m) := by
    intro V' V h hV m
    by_cases h₁ : V ≤ U
    · exact ⟨1, by simp [a, h₁, h.trans h₁]⟩
    · have h₂ : ∃ i, V ≤ W i := hV.resolve_left h₁
      have hV' : a V = e h₂.choose := by simp only [a, if_neg h₁, dif_pos h₂]
      rw [hV']
      exact haW h₂.choose (h.trans h₂.choose_spec) m
  let c : ∀ {V' V : X.left.Opens}, V' ≤ V → S V → (openOver V' ⟶ scheme k M) :=
    fun {V' V} h hV ↦ if hne : Nonempty V' then
      (exists_genericChar_eq (M := M) V' _ (ha h hV)).choose else 1
  have hc : ∀ {V' V : X.left.Opens} (h : V' ≤ V) (hV : S V) [Nonempty V'],
      genericChar V' (c h hV) = a V * (a V')⁻¹ := by
    intro V' V h hV hne
    simp only [c, dif_pos hne]
    exact (exists_genericChar_eq (M := M) V' _ (ha h hV)).choose_spec
  have hcc : ∀ {V'' V' V : X.left.Opens} (h' : V'' ≤ V') (h : V' ≤ V) (hV : S V),
      c (h'.trans h) hV = (openIncl h' ≫ c h hV) * c h' (hS _ _ h hV) := by
    intro V'' V' V h' h hV
    by_cases hne : Nonempty V''
    · have : Nonempty V' := hne.map fun z ↦ ⟨z.1, h' z.2⟩
      refine genericChar_injective V'' ?_
      rw [map_mul, genericChar_comp _ (openIncl_ι h'), hc (h'.trans h) hV, hc h hV,
        hc h' (hS _ _ h hV)]
      exact MonoidHom.ext fun m ↦ by simp [mul_assoc]
    · have : IsEmpty (openOver V'').left := ⟨fun z ↦ hne ⟨z⟩⟩
      exact Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)
  obtain ⟨P, π, inst, hP, hflat, hsurj, hlfp, τ, hτ, hτc⟩ :=
    exists_torsor_of_cocycle S hS hScov c hcc
  have hWS : ∀ i, S (W i) := fun i ↦ .inr ⟨i, le_rfl⟩
  have hUS : S U := .inl le_rfl
  choose g hg using fun i ↦ exists_genericChar_eq (M := M) (W i) _ fun m ↦
    (show IsRationalUnit (W i) ((e i * (a (W i))⁻¹)⁻¹ m) from
      isRationalUnit_iff_mem_range.2 (inv_mem (isRationalUnit_iff_mem_range.1 (haW i le_rfl m))))
  let σ : ∀ i, openOver (W i) ⟶ P := fun i ↦ lift (τ (hWS i)) (g i) ≫ RightActObj.act
  have hσ : ∀ i, σ i ≫ π = openι (W i) := fun i ↦ by
    simp only [σ, Category.assoc]
    rw [hP.w, ← Category.assoc, lift_fst, hτ]
  refine ⟨P, π, inst, hP, hflat, hsurj, hlfp, τ hUS, hτ _, σ, hσ, fun i ↦ ?_⟩
  have step : ∀ {V' V : X.left.Opens} [Nonempty V'] [Nonempty V] (h : V' ≤ V) (hV : S V),
      ratTranslation hP (hτ hV) (hτ (hS _ _ h hV)) = a V * (a V')⁻¹ := by
    intro V' V _ _ h hV
    have hid : openIncl (le_refl V') = 𝟙 (openOver V') :=
      openι_cancel (by rw [openIncl_ι, Category.id_comp])
    rw [← hc h hV]
    refine ratTranslation_eq hP _ _ h le_rfl _ ?_
    rw [hτc, hid, Category.id_comp]
  have := nonempty_inf (W i) U
  have hUa : a U = 1 := if_pos le_rfl
  rw [← ratTranslation_mul hP (hσ i) (hτ (hWS i)) (hτ hUS),
    ← ratTranslation_inv hP (hτ (hWS i)) (hσ i), ratTranslation_act hP (hτ (hWS i)) (g i) (hσ i),
    hg i,
    ← ratTranslation_mul hP (hτ (hWS i)) (hτ (hS _ _ (inf_le_left : W i ⊓ U ≤ _) (hWS i))) (hτ hUS),
    ← ratTranslation_inv hP (hτ hUS) (hτ (hS _ _ (inf_le_left : W i ⊓ U ≤ _) (hWS i))),
    step inf_le_left (hWS i), step inf_le_right hUS, hUa]
  refine MonoidHom.ext fun m ↦ ?_
  simp [mul_assoc]

end AlgebraicGeometry.SplitTorus
