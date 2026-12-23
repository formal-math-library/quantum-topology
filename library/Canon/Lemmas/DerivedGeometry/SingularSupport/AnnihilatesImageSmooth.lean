import Canon.Lemmas.DerivedGeometry.SingularSupport.ClassPullback
import Canon.Lemmas.DerivedGeometry.SingularSupport.RelatedCombinations
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Maximal

/-!
# Annihilating the image of classes along smooth squares

Let `ψ : A ⟶ A₁` be a smooth map of quasi-smooth algebras of finite type and `q₁` a point of the
singularities of `A₁` over `p`. If `q₁` annihilates the image of classes along `φ : A₁ ⟶ A'`, so
does `p` along any map homotopic to `ψ ≫ φ`. Conversely, if `p` annihilates the image along
`φ' : A ⟶ A'` and a square of `ψ` and `φ'` is closed by a smooth map `χ : A' ⟶ C` so that the
points of `H₀(C)` cover the compatible pairs of points, then `q₁` annihilates the image along
the fourth side of the square at some point.

## Main results

* `DerivedGeometry.DG.AnnihilatesImageAt.of_smooth`: descent.
* `DerivedGeometry.DG.AnnihilatesImageAt.exists_of_smooth_square`: ascent.
-/

universe u

open CategoryTheory CommDGAlgCat TensorProduct

/-- Two maps of a ring to fields with the same kernel become equal in a common extension. -/
theorem RingHom.exists_field_comp_eq_comp {A K K' : Type u} [CommRing A] [Field K] [Field K']
    (f : A →+* K) (g : A →+* K') (h : RingHom.ker f = RingHom.ker g) :
    ∃ (L : Type u) (_ : Field L) (i : K →+* L) (i' : K' →+* L), i.comp f = i'.comp g := by
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let F := FractionRing (A ⧸ RingHom.ker f)
  let a : F →+* K := IsFractionRing.lift (g := RingHom.kerLift f) (RingHom.kerLift_injective f)
  have hg : Function.Injective (Ideal.Quotient.lift (RingHom.ker f) g fun x hx => h.le hx) :=
    RingHom.lift_injective_of_ker_le_ideal _ _ h.ge
  let b : F →+* K' := IsFractionRing.lift hg
  let _ : Algebra F K := a.toAlgebra
  let _ : Algebra F K' := b.toAlgebra
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (K ⊗[F] K')
  let _ : Field ((K ⊗[F] K') ⧸ M) := Ideal.Quotient.field M
  let π := Ideal.Quotient.mk M
  refine ⟨(K ⊗[F] K') ⧸ M, inferInstance,
    π.comp (Algebra.TensorProduct.includeLeft : K →ₐ[F] K ⊗[F] K').toRingHom,
    π.comp (Algebra.TensorProduct.includeRight : K' →ₐ[F] K ⊗[F] K').toRingHom,
    RingHom.ext fun x => ?_⟩
  let z : F := algebraMap (A ⧸ RingHom.ker f) F (Ideal.Quotient.mk _ x)
  have hf : f x = algebraMap F K z := by
    show f x = a z
    simp [a, z, IsFractionRing.lift_algebraMap]
  have hg' : g x = algebraMap F K' z := by
    show g x = b z
    simp only [b, z, IsFractionRing.lift_algebraMap]
    rfl
  show π (Algebra.TensorProduct.includeLeft (f x)) = π (Algebra.TensorProduct.includeRight (g x))
  rw [hf, hg', AlgHom.commutes, AlgHom.commutes]

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]
  {A A₁ A' C : CommDGAlgCat.{u} k} {ψ : A ⟶ A₁} [Fact (IsSemifree A)] [Fact (IsSemifree A₁)]
  [Fact (IsSemifree A')] [Fact (IsSemifree C)] (hA : IsSemifree A) (hA₁ : IsSemifree A₁)
  (hA' : IsSemifree A') [Algebra.FiniteType k A.zeroHomology] [Algebra.FiniteType k A₁.zeroHomology]
  (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩) (hqA₁ : IsQuasiSmoothAlgebra ⟨A₁, hA₁⟩)
  (hψ : IsFlatMap ψ) (hψs : (zeroHomologyMap ψ).toRingHom.Smooth)
  {p : PrimeSpectrum (SingularityRing A)} {q₁ : PrimeSpectrum (SingularityRing A₁)}

include hA hA₁ hqA hqA₁ hψ hψs in
/-- An evaluation at a point of the singularities of the target of a smooth map pulls back to one at
the point below it. -/
theorem exists_evalHom_of_liesOver (h : LiesOver ψ q₁ p) {L : Type u} [CommRing L]
    (ev : SingularityRing A₁ →+* L) (hev : RingHom.ker ev = q₁.asIdeal) :
    ∃ ev₀ : SingularityRing A →+* L, RingHom.ker ev₀ = p.asIdeal ∧
      (∀ a, ev₀ (algebraMap A.zeroHomology (SingularityRing A) a) =
        ev (algebraMap A₁.zeroHomology (SingularityRing A₁) (zeroHomologyMap ψ a))) ∧
      ∀ ξ η, IsRelatedClass ψ ξ η →
        ev₀ (SymmetricAlgebra.ι _ _ ξ) = ev (SymmetricAlgebra.ι _ _ η) := by
  obtain ⟨Φ, hΦ, hΦ', hl, -⟩ := exists_pullbackHom hA hA₁ hqA hqA₁ hψ hψs
  refine ⟨ev.comp Φ, ?_, fun a => congrArg ev (hΦ a), fun ξ η h => congrArg ev (hΦ' ξ η h)⟩
  rw [← RingHom.comap_ker, hev, ← (hl q₁ p).1 h, PrimeSpectrum.comap_asIdeal]

attribute [local instance] FreeGenerators.order

open DGModule in
include hA hA₁ hA' hqA hqA₁ hψ hψs in
/-- **Descent along smooth maps.** -/
theorem AnnihilatesImageAt.of_smooth {φ : A₁ ⟶ A'} {φ' : A ⟶ A'} {H : A ⟶ PathForms.obj A'}
    (h₀ : H ≫ PathForms.eval A' 0 = ψ ≫ φ) (h₁ : H ≫ PathForms.eval A' 1 = φ')
    {q' : PrimeSpectrum A'.zeroHomology} (hq : LiesOver ψ q₁ p)
    (h : AnnihilatesImageAt φ q₁ q') : AnnihilatesImageAt φ' p q' := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree hA
  obtain ⟨GA₁⟩ := FreeGenerators.nonempty_of_isSemifree hA₁
  obtain ⟨GA'⟩ := FreeGenerators.nonempty_of_isSemifree hA'
  have : IsNoetherianRing A.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing A₁.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨n, x, hx⟩ := exists_surjective_classMap (A := A)
  obtain ⟨n₁, x₁, hx₁⟩ := exists_surjective_classMap (A := A₁)
  obtain ⟨eA, fA⟩ := (isQuasiSmoothAlgebra_iff GA).1 hqA
  obtain ⟨eA₁, fA₁⟩ := (isQuasiSmoothAlgebra_iff GA₁).1 hqA₁
  have cA := Amplitude.exists_contraction GA x hx eA fA
  have cA₁ := Amplitude.exists_contraction GA₁ x₁ hx₁ eA₁ fA₁
  have hsurj := (exists_isRelatedClass_and_span_eq_top hA hA₁ hqA hqA₁ hψ hψs).1
  obtain ⟨K, _, evalP₁, evalQ, hP₁, hQ, hcomp, hann⟩ := h
  obtain ⟨evalP, hP, hPalg, hPrel⟩ :=
    exists_evalHom_of_liesOver hA hA₁ hqA hqA₁ hψ hψs hq evalP₁ hP₁
  have hH₀ : mapZeroHomology φ' = mapZeroHomology (ψ ≫ φ) := by
    rw [← h₁, ← h₀]
    exact mapZeroHomology_eval GA' GA H
  refine ⟨K, inferInstance, evalP, evalQ, hP, hQ, RingHom.ext fun a => ?_,
    fun m b ξ ξ' hcomb => ?_⟩
  · show evalP (algebraMap _ (SingularityRing A) a) = evalQ (zeroHomologyMap φ' a)
    rw [hPalg, show evalP₁ (algebraMap _ (SingularityRing A₁) (zeroHomologyMap ψ a)) =
      evalQ (zeroHomologyMap φ (zeroHomologyMap ψ a)) from RingHom.congr_fun hcomp _]
    simp only [← mapZeroHomology_eq_zeroHomologyMap, hH₀, mapZeroHomology_comp_apply]
  · obtain ⟨g, g', hg, hg', him⟩ :=
      exists_isImageValues_of_isRelatedCombination GA GA' φ' hcomb
    choose η hη using fun l => hsurj (ξ l)
    choose g₁ hg₁ using fun l => QuotientAddGroup.mk_surjective (η l)
    have hrel : ∀ l, IsRelatedValues GA GA₁ ψ (classValue GA GA (g l).1)
        (classValue GA₁ GA₁ (g₁ l).1) := fun l =>
      (isRelatedClass_iff_values GA GA₁ eA cA ψ (g l) (g₁ l)).1 (by
        have h := hη l
        rwa [← hg l, show η l = homClass (g₁ l) from (hg₁ l).symm] at h)
    let e : GA.Index → A'.zeroHomology := fun i =>
      ∑ l, A'.toZeroHomology (b l) * mapZeroHomology φ' (classValue GA GA (g l).1 i)
    let e₁ : GA₁.Index → A'.zeroHomology := fun j =>
      ∑ l, A'.toZeroHomology (b l) * mapZeroHomology φ (classValue GA₁ GA₁ (g₁ l).1 j)
    have hup : IsImageValues GA GA₁ ψ (φ ≫ 𝟙 A') e e₁ := by
      rw [Category.comp_id]
      have h := IsImageValues.sum_mul Finset.univ (fun l => A'.toZeroHomology (b l))
        fun l => (hrel l).isImageValues φ
      rw [← hH₀] at h
      exact h
    have hcyc : ∀ z, evalValues GA' (𝟙 A') (classValue GA' GA' g'.1) (GA'.linearD z) = 0 :=
      fun z => by rw [evalValues_id, linearCombination_classValue_linearD]
    have hdown : IsImageValues GA GA' (ψ ≫ φ) (𝟙 A') e (classValue GA' GA' g'.1) := by
      rw [← h₀]
      refine IsImageValues.of_eval (v := 1) (linearCombination_classValue_linearD GA' g') ?_
      rw [h₁]
      exact him
    have hres : IsImageValues GA₁ GA' φ (𝟙 A') e₁ (classValue GA' GA' g'.1) := by
      refine IsImageValues.of_comp_of_smooth hψ
        (by rw [mapZeroHomology_eq_zeroHomologyMap]; exact hψs) (fun j hj => ?_) (fun z => ?_)
        (fun l hl => classValue_of_degree_ne GA' GA' (𝟙 A') (n := -1) g'.2.1 (by omega))
        hcyc hup hdown
      · refine Finset.sum_eq_zero fun l _ => ?_
        rw [classValue_of_degree_ne GA₁ GA₁ (𝟙 A₁) (n := -1) (g₁ l).2.1 (by omega), map_zero,
          mul_zero]
      · rw [Category.comp_id, evalValues_sum_mul]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [evalValues_mapZeroHomology, linearCombination_classValue_linearD, map_zero, mul_zero]
    have h := hann m b η ξ'
      (by
        have h := isRelatedCombination_of_isImageValues GA₁ GA' φ eA₁ cA₁ b g₁ g' hres
        rwa [hg', show (fun l => homClass (g₁ l)) = η from funext hg₁] at h)
    refine (Finset.sum_congr rfl fun l _ => ?_).trans h
    rw [hPrel _ _ (hη l)]

variable [Algebra.FiniteType k A'.zeroHomology] [Algebra.FiniteType k C.zeroHomology]

open DGModule in
include hA hA₁ hA' hqA hqA₁ hψ hψs in
/-- **Ascent along smooth squares.** -/
theorem AnnihilatesImageAt.exists_of_smooth_square (hC : IsSemifree C)
    (hqA' : IsQuasiSmoothAlgebra ⟨A', hA'⟩) (hqC : IsQuasiSmoothAlgebra ⟨C, hC⟩)
    {φ' : A ⟶ A'} {χ : A' ⟶ C} {φ'' : A₁ ⟶ C} (hχ : IsFlatMap χ)
    (hχs : (zeroHomologyMap χ).toRingHom.Smooth)
    {H : A ⟶ PathForms.obj C} (h₀ : H ≫ PathForms.eval C 0 = φ' ≫ χ)
    (h₁ : H ≫ PathForms.eval C 1 = ψ ≫ φ'')
    (hpts : ∀ (L : Type u) [Field L] (u : A'.zeroHomology →+* L) (v : A₁.zeroHomology →+* L),
      u.comp (zeroHomologyMap φ').toRingHom = v.comp (zeroHomologyMap ψ).toRingHom →
      ∃ (L' : Type u) (_ : Field L') (j : L →+* L') (w : C.zeroHomology →+* L'),
        w.comp (zeroHomologyMap χ).toRingHom = j.comp u ∧
          w.comp (zeroHomologyMap φ'').toRingHom = j.comp v)
    {q' : PrimeSpectrum A'.zeroHomology} (hq : LiesOver ψ q₁ p)
    (h : AnnihilatesImageAt φ' p q') :
    ∃ q'', AnnihilatesImageAt φ'' q₁ q'' := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree hA
  obtain ⟨GA₁⟩ := FreeGenerators.nonempty_of_isSemifree hA₁
  obtain ⟨GA'⟩ := FreeGenerators.nonempty_of_isSemifree hA'
  obtain ⟨GC⟩ := FreeGenerators.nonempty_of_isSemifree hC
  have : IsNoetherianRing A.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing A'.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨n, x, hx⟩ := exists_surjective_classMap (A := A)
  obtain ⟨eA, fA⟩ := (isQuasiSmoothAlgebra_iff GA).1 hqA
  have cA := Amplitude.exists_contraction GA x hx eA fA
  obtain ⟨n', x', hx'⟩ := exists_surjective_classMap (A := A')
  obtain ⟨eA', fA'⟩ := (isQuasiSmoothAlgebra_iff GA').1 hqA'
  have cA' := Amplitude.exists_contraction GA' x' hx' eA' fA'
  obtain ⟨hsurj, hspan₁⟩ := exists_isRelatedClass_and_span_eq_top hA hA₁ hqA hqA₁ hψ hψs
  have hspanC := (exists_isRelatedClass_and_span_eq_top hA' hC hqA' hqC hχ hχs).2
  -- the field and the evaluations
  obtain ⟨K, _, evalP, evalQ, hP, hQ, hcomp, hann⟩ := h
  let K₁ := FractionRing (SingularityRing A₁ ⧸ q₁.asIdeal)
  let ev₁ : SingularityRing A₁ →+* K₁ :=
    (algebraMap (SingularityRing A₁ ⧸ q₁.asIdeal) K₁).comp (Ideal.Quotient.mk q₁.asIdeal)
  have hev₁ : RingHom.ker ev₁ = q₁.asIdeal := by
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective _ K₁),
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  obtain ⟨ev₀, hev₀, hev₀alg, hev₀rel⟩ :=
    exists_evalHom_of_liesOver hA hA₁ hqA hqA₁ hψ hψs hq ev₁ hev₁
  obtain ⟨L, _, i, i', hii'⟩ := RingHom.exists_field_comp_eq_comp evalP ev₀ (hP.trans hev₀.symm)
  obtain ⟨L', _, j, w, hwχ, hwφ⟩ := hpts L (i.comp evalQ)
    (i'.comp (ev₁.comp (algebraMap A₁.zeroHomology (SingularityRing A₁)))) (RingHom.ext fun a => by
      show i (evalQ (zeroHomologyMap φ' a)) =
        i' (ev₁ (algebraMap _ (SingularityRing A₁) (zeroHomologyMap ψ a)))
      rw [← hev₀alg, ← show evalP (algebraMap _ (SingularityRing A) a) =
        evalQ (zeroHomologyMap φ' a) from RingHom.congr_fun hcomp a]
      exact RingHom.congr_fun hii' _)
  let E₁ : SingularityRing A₁ →+* L' := (j.comp i').comp ev₁
  let E : SingularityRing A →+* L' := (j.comp i).comp evalP
  have hE : ∀ ξ η, IsRelatedClass ψ ξ η →
      E (SymmetricAlgebra.ι _ _ ξ) = E₁ (SymmetricAlgebra.ι _ _ η) := fun ξ η hη => by
    show j (i (evalP _)) = j (i' (ev₁ _))
    rw [← hev₀rel ξ η hη]
    exact congrArg j (RingHom.congr_fun hii' _)
  have hwχ' : ∀ a, w (mapZeroHomology χ a) = j (i (evalQ a)) := fun a => by
    rw [mapZeroHomology_eq_zeroHomologyMap]
    exact RingHom.congr_fun hwχ a
  have hwφ' : ∀ a, w (mapZeroHomology φ'' a) =
      E₁ (algebraMap _ (SingularityRing A₁) a) := fun a => by
    rw [mapZeroHomology_eq_zeroHomologyMap]
    exact RingHom.congr_fun hwφ a
  refine ⟨⟨RingHom.ker w, RingHom.ker_isPrime w⟩, L', inferInstance, E₁, w, ?_, rfl,
    RingHom.ext fun a => (RingHom.congr_fun hwφ a).symm, fun m b ξ ξ'' hcomb => ?_⟩
  · rw [RingHom.ker_comp_of_injective _ (j.comp i').injective]
    exact hev₁
  -- the combination, expanded in classes related to classes of `A`
  obtain ⟨g₁, g'', hg₁, hg'', him⟩ :=
    exists_isImageValues_of_isRelatedCombination GA₁ GC φ'' hcomb
  choose nl c η hc using fun l => Submodule.mem_span_set'.1
    (hspan₁ ▸ Submodule.mem_top : ξ l ∈ Submodule.span A₁.zeroHomology
      {η | ∃ ξ₀, IsRelatedClass ψ ξ₀ η})
  choose ξ₀ hξ₀ using fun l r => (η l r).2
  choose g₀ hg₀ using fun l r => QuotientAddGroup.mk_surjective (ξ₀ l r)
  choose h₁' hh₁' using fun l r => QuotientAddGroup.mk_surjective (η l r).1
  choose θ hθ using fun l => exists_classValue_eq_sum (GA := GA₁) Finset.univ (c l) (h₁' l) (g₁ l)
    (by
      rw [hg₁ l, ← hc l]
      exact Finset.sum_congr rfl fun r _ => congrArg (c l r • ·) (hh₁' l r).symm)
  let β : Fin m → C.zeroHomology := fun l => C.toZeroHomology (b l)
  have him₂ : IsImageValues GA₁ GC φ'' (𝟙 C) (fun j => ∑ l, β l * ∑ r,
      mapZeroHomology φ'' (c l r) * mapZeroHomology φ'' (classValue GA₁ GA₁ (h₁' l r).1 j))
      (classValue GC GC g''.1) :=
    him.congr_left (θ := fun j => ∑ l, (-β l) * mapZeroHomology φ'' (θ l j)) fun j hj => by
      rw [Category.comp_id, evalValues_sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [evalValues_mapZeroHomology, ← evalValues_id, ← hθ l j hj]
      simp only [map_sub, map_sum, map_mul]
      ring
  have hrel₀ : ∀ l r, IsRelatedValues GA GA₁ ψ (classValue GA GA (g₀ l r).1)
      (classValue GA₁ GA₁ (h₁' l r).1) := fun l r =>
    (isRelatedClass_iff_values GA GA₁ eA cA ψ (g₀ l r) (h₁' l r)).1 (by
      have h := hξ₀ l r
      rwa [show ξ₀ l r = homClass (g₀ l r) from (hg₀ l r).symm,
        show (η l r).1 = homClass (h₁' l r) from (hh₁' l r).symm] at h)
  have hH₀ : mapZeroHomology (ψ ≫ φ'') = mapZeroHomology (φ' ≫ χ) := by
    rw [← h₁, ← h₀]
    exact mapZeroHomology_eval GC GA H
  let e₀ : GA.Index → C.zeroHomology := fun i => ∑ l, β l * ∑ r,
    mapZeroHomology φ'' (c l r) * mapZeroHomology (φ' ≫ χ) (classValue GA GA (g₀ l r).1 i)
  have him₀ : IsImageValues GA GC (φ' ≫ χ) (𝟙 C) e₀ (classValue GC GC g''.1) := by
    rw [← h₀]
    refine IsImageValues.of_eval (v := 1) (linearCombination_classValue_linearD GC g'') ?_
    rw [h₁]
    refine IsImageValues.trans ?_ him₂
    rw [Category.comp_id]
    have h := IsImageValues.sum_mul Finset.univ β fun l => IsImageValues.sum_mul Finset.univ
      (fun r => mapZeroHomology φ'' (c l r)) fun r => (hrel₀ l r).isImageValues φ''
    rw [hH₀] at h
    exact h
  -- the target class, expanded in classes coming from `A'`
  obtain ⟨nt, t, ζ, ht⟩ := Submodule.mem_span_set'.1
    (hspanC ▸ Submodule.mem_top : homClass g'' ∈ Submodule.span C.zeroHomology
      {ζ | ∃ ξ', IsRelatedClass χ ξ' ζ})
  choose ξ' hξ' using fun s => (ζ s).2
  choose g' hg' using fun s => QuotientAddGroup.mk_surjective (ξ' s)
  choose hζ' hhζ using fun s => QuotientAddGroup.mk_surjective (ζ s).1
  obtain ⟨θC, hθC⟩ := exists_classValue_eq_sum (GA := GC) Finset.univ t hζ' g''
    (by rw [← ht]; exact Finset.sum_congr rfl fun s _ => congrArg (t s • ·) (hhζ s).symm)
  choose mt b' gA hgA using fun s =>
    exists_isImageValues_combination GA GA' φ' eA cA hx fA (g' s)
  have him₃ : ∀ s, IsImageValues GA GC (φ' ≫ χ) (𝟙 C)
      (fun i => mapZeroHomology χ (∑ r, A'.toZeroHomology (b' s r) *
        mapZeroHomology φ' (classValue GA GA (gA s r).1 i)))
      (classValue GC GC (hζ' s).1) := fun s => by
    have h₁ := (hgA s).map χ
    rw [Category.id_comp] at h₁
    have h₂ := ((isRelatedClass_iff_values GA' GC eA' cA' χ (g' s) (hζ' s)).1 (by
      have h := hξ' s
      rwa [show ξ' s = homClass (g' s) from (hg' s).symm,
        show (ζ s).1 = homClass (hζ' s) from (hhζ s).symm] at h)).isImageValues (𝟙 C)
    simp only [Category.comp_id, mapZeroHomology_id_apply] at h₂
    refine IsImageValues.trans ?_ h₂
    rw [Category.comp_id]
    exact h₁
  have him₄ := (IsImageValues.sum_mul Finset.univ t him₃).congr_right
    (d' := classValue GC GC g''.1) (θ := -θC) fun j hj => by
      rw [evalValues_neg, ← hθC j hj]
      ring
  obtain ⟨ψ₀, hψ₀⟩ := him₀.sub him₄
  -- the trivial combination
  have key := sum_mul_eq_zero_of_values_trivial GA hx eA fA (φ' ≫ χ) w
    (E.toAddMonoidHom.comp (SymmetricAlgebra.ι A.zeroHomology _).toAddMonoidHom) (fun a ξ => by
      show E (SymmetricAlgebra.ι _ _ (a • ξ)) = _ * E (SymmetricAlgebra.ι _ _ ξ)
      rw [map_smul, Algebra.smul_def, map_mul, mapZeroHomology_comp_apply, hwχ']
      refine congrArg (· * _) (congrArg (fun y => j (i y)) ?_)
      rw [mapZeroHomology_eq_zeroHomologyMap]
      exact RingHom.congr_fun hcomp a)
    (Sum.elim (fun σ : Σ l, Fin (nl l) => β σ.1 * mapZeroHomology φ'' (c σ.1 σ.2))
      fun σ : Σ s, Fin (mt s) => -(t σ.1 * mapZeroHomology χ (A'.toZeroHomology (b' σ.1 σ.2))))
    (Sum.elim (fun σ => g₀ σ.1 σ.2) fun σ => gA σ.1 σ.2) ψ₀ fun i hi => by
      have h := hψ₀ i hi
      rw [sub_self, evalValues_zero, sub_zero, Category.comp_id] at h
      rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, ← h]
      simp only [e₀, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, map_sum, map_mul, Finset.mul_sum,
        ← mapZeroHomology_comp_apply, neg_mul, Finset.sum_neg_distrib, mul_assoc, sub_eq_add_neg]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma] at key
  simp only [Sum.elim_inl, Sum.elim_inr, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe, map_neg, map_mul, neg_mul,
    Finset.sum_neg_distrib] at key
  have hzero : ∀ s, ∑ r, w (t s) * w (mapZeroHomology χ (A'.toZeroHomology (b' s r))) *
      E (SymmetricAlgebra.ι _ _ (homClass (gA s r))) = 0 := fun s => by
    have h := hann _ (b' s) _ _
      (isRelatedCombination_of_isImageValues GA GA' φ' eA cA (b' s) (gA s) (g' s) (hgA s))
    have h' := congrArg (fun y => w (t s) * j (i y)) h
    simp only [map_sum, map_mul, map_zero, mul_zero, Finset.mul_sum] at h'
    refine (Finset.sum_congr rfl fun r _ => ?_).trans h'
    rw [hwχ', mul_assoc]
    rfl
  simp only [hzero, Finset.sum_const_zero, neg_zero, add_zero] at key
  refine Eq.trans ?_ key
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hc l]
  simp only [map_sum, map_smul, Algebra.smul_def, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hwφ', ← hE _ _ (hξ₀ l r), show ξ₀ l r = homClass (g₀ l r) from (hg₀ l r).symm, mul_assoc]

end DerivedGeometry.DG
