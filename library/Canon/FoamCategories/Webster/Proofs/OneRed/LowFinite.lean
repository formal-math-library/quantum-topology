/-
Resolutions of finitely generated graded modules that vanish up to a degree.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.Setting
import Canon.Lemmas.FloerLinks.Homology.ResolvableMap
import Canon.Lemmas.GradedModule.Abelian
import Canon.Lemmas.GradedModule.Cokernel
import Canon.Lemmas.GradedModule.Free
import Canon.Lemmas.GradedModule.RetractRegular
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finitely generated modules of bounded projective dimension

Over a Noetherian graded algebra whose degrees are bounded below, a finitely generated graded
module that vanishes up to `m` and has finite projective dimension as a module has resolutions
with every slope, the bound lowered by a constant.

## Main results

* `FloerLinks.Webster.OneRed.exists_cover_isLowFinite`
* `FloerLinks.Webster.OneRed.isResolvable_of_hasProjectiveDimensionLT`
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster.OneRed

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜]

/-- The class of the finitely generated modules that vanish up to `m` grows as `m` falls. -/
theorem isLowFinite_anti (n n' : ℤ) (X : GradedModuleCatB 𝒜) (h : n' ≤ n)
    (hX : IsLowFinite 𝒜 n X) : IsLowFinite 𝒜 n' X :=
  ⟨hX.1, fun j hj => hX.2 j (hj.trans h)⟩

/-- A zero object is finitely generated and vanishes in all degrees. -/
theorem isLowFinite_of_isZero (n : ℤ) (X : GradedModuleCatB 𝒜) (h : IsZero X) :
    IsLowFinite 𝒜 n X := by
  have h0 : ∀ x : X, x = 0 := fun x => congrArg (fun f : X ⟶ X => f.1 x) (h.eq_of_src (𝟙 X) 0)
  have : Finite X := ⟨(⟨fun _ => (), fun _ => 0, fun x => (h0 x).symm, fun _ => rfl⟩ : X ≃ Unit).trans
    (Fintype.equivFinOfCardEq Fintype.card_unit)⟩
  exact ⟨Module.Finite.of_finite, fun j _ => (AddSubgroup.eq_bot_iff_forall _).2 fun x _ => h0 x⟩

/-- The sum of two finitely generated modules that vanish up to `n` is one. -/
theorem isLowFinite_biprod (n : ℤ) (X Y : GradedModuleCatB 𝒜) (hX : IsLowFinite 𝒜 n X)
    (hY : IsLowFinite 𝒜 n Y) : IsLowFinite 𝒜 n (X ⊞ Y) := by
  have htot : ∀ z : (X ⊞ Y : GradedModuleCatB 𝒜),
      (biprod.inl : X ⟶ X ⊞ Y).1 ((biprod.fst : X ⊞ Y ⟶ X).1 z) +
        (biprod.inr : Y ⟶ X ⊞ Y).1 ((biprod.snd : X ⊞ Y ⟶ Y).1 z) = z := fun z =>
    congrArg (fun f : X ⊞ Y ⟶ X ⊞ Y => f.1 z) biprod.total
  have := hX.1
  have := hY.1
  refine ⟨Module.Finite.of_surjective
    ((biprod.inl : X ⟶ X ⊞ Y).1.coprod (biprod.inr : Y ⟶ X ⊞ Y).1) fun z => ⟨((biprod.fst : X ⊞ Y ⟶ X).1 z, (biprod.snd : X ⊞ Y ⟶ Y).1 z),
      (LinearMap.coprod_apply _ _ _).trans (htot z)⟩,
    fun j hj => (AddSubgroup.eq_bot_iff_forall _).2 fun z hz => ?_⟩
  have hf := (biprod.fst : X ⊞ Y ⟶ X).2 j z hz
  have hs := (biprod.snd : X ⊞ Y ⟶ Y).2 j z hz
  rw [hX.2 j hj, AddSubgroup.mem_bot] at hf
  rw [hY.2 j hj, AddSubgroup.mem_bot] at hs
  rw [← htot z, hf, hs, map_zero, map_zero, add_zero]

/-- A finitely generated projective module is a projective object. -/
theorem projective_of_isFGProjective {X : GradedModuleCatB 𝒜}
    (h : GradedModuleCatB.isFGProjective 𝒜 X) : Projective X :=
  ⟨fun f e _ => GradedModuleCatB.exists_lift_of_isFGProjective h e f
    (GradedModuleCatB.surjective_of_epi_hom e)⟩

/-- A finitely generated module that vanishes up to `m` is covered by a finitely generated
projective one that vanishes up to `m - b`, for `b` a bound of the negative degrees. -/
theorem exists_cover_isLowFinite {b : ℤ} (hb : ∀ i < -b, 𝒜 i = ⊥) {m : ℤ}
    (X : GradedModuleCatB 𝒜) (hX : IsLowFinite 𝒜 m X) :
    ∃ (P : GradedModuleCatB 𝒜) (π : P ⟶ X), GradedModuleCatB.isFGProjective 𝒜 P ∧
      IsLowFinite 𝒜 (m - b) P ∧ Function.Surjective π.1 := by
  classical
  have := hX.1
  let : DirectSum.Decomposition X.deg := X.isInternal.chooseDecomposition
  obtain ⟨n, g, d, hg, hgs⟩ := IdemModule.exists_homogeneous_generators (A := A) X.deg
  -- generators of degree at most `m` are zero
  let T := {j : Fin n // m < d j}
  let P := GradedModuleCatB.free 𝒜 fun t : T => d t.1
  let π : P ⟶ X := GradedModuleCatB.ofLinearMap
    (Fintype.linearCombination A fun t : T => g t.1) fun i x hx => by
      change (∑ t : T, (show T → A from x) t • g t.1) ∈ _
      exact sum_mem fun t _ => by
        have h := X.smul_mem (GradedModuleCatB.mem_free_deg.1 hx t) (hg t.1)
        rwa [sub_add_cancel] at h
  have hfin : Module.Finite A P := inferInstanceAs (Module.Finite A (T → A))
  refine ⟨P, π, ⟨hfin, inferInstanceAs (Module.Projective A (T → A))⟩,
    ⟨hfin, fun i hi => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => funext fun t => ?_⟩, ?_⟩
  · have h : x t ∈ 𝒜 (i - d t.1) := GradedModuleCatB.mem_free_deg.1 hx t
    rw [hb _ (by have := t.2; omega)] at h
    exact (Submodule.mem_bot k).1 h
  · refine LinearMap.range_eq_top.1 (top_unique (hgs.symm.le.trans (Submodule.span_le.2 ?_)))
    rintro _ ⟨j, rfl⟩
    by_cases hj : m < d j
    · exact ⟨Pi.single (⟨j, hj⟩ : T) 1,
        (Fintype.linearCombination_apply_single A _ _ _).trans (one_smul _ _)⟩
    · have h := hg j
      rw [hX.2 (d j) (by omega), AddSubgroup.mem_bot] at h
      rw [h]
      exact zero_mem _

/-- **Finite projective dimension gives resolutions of every slope.** -/
theorem isResolvable_of_hasProjectiveDimensionLT [IsNoetherianRing A] {b : ℤ} (hb0 : 0 ≤ b)
    (hb : ∀ i < -b, 𝒜 i = ⊥) {D : ℤ} (hD : 0 ≤ D) (d : ℕ) {m : ℤ} {X : GradedModuleCatB 𝒜}
    (hX : IsLowFinite 𝒜 m X) (hpd : HasProjectiveDimensionLT (ModuleCat.of A X) (d + 1)) :
    FloerLinks.IsResolvable (IsLowFinite 𝒜) D (m - d * (D + b)) X := by
  refine isResolvable_of_dimension
    (Fin := fun j n Y => IsLowFinite 𝒜 n Y ∧ HasProjectiveDimensionLT (ModuleCat.of A Y) (j + 1))
    hb0 hD isLowFinite_anti isLowFinite_of_isZero (fun n Y hY => ?_) (fun j n Y hY => ?_) d
    ⟨hX, hpd⟩
  · exact ⟨projective_of_isFGProjective ⟨hY.1.1, (IsProjective.iff_projective _).2
      (projective_iff_hasProjectiveDimensionLT_one.2 hY.2)⟩, hY.1⟩
  obtain ⟨P, π, hP, hlow, hsurj⟩ := exists_cover_isLowFinite hb Y hY.1
  have := hP.1
  have := hP.2
  refine ⟨P, π, projective_of_isFGProjective hP, hlow,
    ⟨fun g h hgh => GradedModuleCatB.hom_ext_apply fun y => ?_⟩, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    exact congrArg (fun f : P ⟶ _ => f.1 x) hgh
  · have hinj := GradedModuleCatB.injective_of_mono (kernel.ι π)
    have : IsNoetherian A P := isNoetherian_of_isNoetherianRing_of_finite A P
    refine ⟨Module.Finite.of_injective (kernel.ι π).1 hinj,
      fun i hi => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => hinj ?_⟩
    have h := (kernel.ι π).2 i x hx
    rw [hlow.2 i hi, AddSubgroup.mem_bot] at h
    rw [h, map_zero]
  · let f : ModuleCat.of A (kernel π : GradedModuleCatB 𝒜) ⟶ ModuleCat.of A P :=
      ModuleCat.ofHom (kernel.ι π).1
    let g : ModuleCat.of A P ⟶ ModuleCat.of A Y := ModuleCat.ofHom π.1
    let S : ShortComplex (ModuleCat A) := ShortComplex.mk f g
      (ModuleCat.hom_ext (LinearMap.ext fun x =>
        congrArg (fun t : (kernel π : GradedModuleCatB 𝒜) ⟶ Y => t.1 x) (kernel.condition π)))
    have hS : S.ShortExact :=
      { exact := S.moduleCat_exact_iff.2 fun x hx => by
          have hx' : (GradedModuleCatB.kernelι π).1 ⟨x, hx⟩ = x := rfl
          refine ⟨(kernel.lift π (GradedModuleCatB.kernelι π)
            (GradedModuleCatB.kernelι_comp π)).1 ⟨x, hx⟩, ?_⟩
          exact (congrArg (fun t : GradedModuleCatB.kernelObj π ⟶ P => t.1 ⟨x, hx⟩)
            (kernel.lift_ι π _ _)).trans hx'
        mono_f := (ModuleCat.mono_iff_injective _).2
          (GradedModuleCatB.injective_of_mono (kernel.ι π))
        epi_g := (ModuleCat.epi_iff_surjective _).2 hsurj }
    exact (hS.hasProjectiveDimensionLT_X₃_iff j
      ((IsProjective.iff_projective (R := A) P).1 hP.2)).1 hY.2

end FloerLinks.Webster.OneRed

end
