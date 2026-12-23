/-
The renormalised invariant over a semisimple category is the surgery invariant.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.GraphValue
import Canon.DGGPR.Proofs.NormalisedTrace

/-!
# The renormalised invariant of a modular category

Over a modular category the renormalised invariant of the normalised trace is the surgery invariant of
Reshetikhin and Turaev, for every scale of the integral.

## Main results

* `DefectTQFT.RT.isGraphInvariant_of_isRenormalizedValueAt`
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe v

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [IsAlgClosed k] [BraidedCategory C] [RigidCategory C] in
/-- The powers of a multiple of a point. -/
private theorem powPoint_smul {F : C} (Λ : 𝟙_ C ⟶ F) (c : k) :
    ∀ m, Lyubashenko.powPoint (c • Λ) m = c ^ m • Lyubashenko.powPoint Λ m
  | 0 => by rw [pow_zero, one_smul]; rfl
  | m + 1 => by
    rw [Lyubashenko.powPoint, Lyubashenko.powPoint, powPoint_smul Λ c m,
      MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul]
    erw [Linear.comp_smul, Linear.comp_smul]
    rw [smul_smul, ← pow_succ']

/-- The surgery factors for two scales of the integral. -/
private theorem factor_eq {k : Type*} [Field k] {c D g : k} (hc : c ≠ 0) (hD : D ≠ 0) (σ : ℤ) (n : ℕ)
    (x : k) : D ^ (-1 - (n : ℤ)) * (D / (c * g)) ^ (-σ) * x =
      g ^ σ * (D / c) ^ (-σ - (n : ℤ) - 1) * (x / c ^ (n + 1)) := by
  have hd : D / c ≠ 0 := div_ne_zero hD hc
  have e1 : D = c * (D / c) := (mul_div_cancel₀ D hc).symm
  have e2 : D / (c * g) = D / c / g := (div_div _ _ _).symm
  have e3 : x / c ^ (n + 1) = x * c ^ (-1 - (n : ℤ)) := by
    rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
    congr 2
    push_cast
    ring
  rw [e2, e3, zpow_neg (D / c / g), ← inv_zpow, inv_div, div_zpow]
  nth_rw 1 [e1]
  rw [mul_zpow, show -σ - (n : ℤ) - 1 = -σ + (-1 - (n : ℤ)) by ring, zpow_add₀ hd, zpow_neg (D / c) σ]
  ring

/-- **The renormalised invariant is the surgery invariant.**  Let the category be modular, `Λ` any
two-sided integral and `t` the trace that it normalises.  Then the renormalised invariant of a graph is
its surgery invariant for the square root `δ Δ` of the dimension, with `Δ = ∑_i θ_i⁻¹ (dim V_i)²`. -/
theorem isGraphInvariant_of_isRenormalizedValueAt (hmod : TensorCat.IsModular k θ)
    (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C)) (hproj : ∀ X : C, Projective X)
    {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i}
    {w : F ⊗ F ⟶ 𝟙_ C} (hw : TensorCat.IsLeftCoendPairing F i w)
    (hnd : TensorCat.IsNondegeneratePairing w) {m : F ⊗ F ⟶ F}
    (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
    (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≠ 0) (hΛi : TensorCat.IsTwoSidedIntegral m ε Λ) {dp dm : k}
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hN : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
      i P ≫ (λ_ F).inv ≫ (Λ ▷ F) ≫ w = (L ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P →
        t ⟨P, hp.projective⟩ L = dp * dm) {D : k} (hD : D ^ 2 = dp * dm) :
    (D / dm * TensorCat.gaussSum k θ (-1)) ^ 2 = TensorCat.premodularDim k θ ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] {o : Manifold.Orientation I M} {T : InManifold C o} {V : C} {z : k},
      Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T V z →
        ReshetikhinTuraev.IsGraphInvariant k θ (D / dm * TensorCat.gaussSum k θ (-1)) T 0 z := by
  classical
  have := hmod.1.1
  obtain ⟨hfin, -⟩ := hmod.2
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  have hr : TensorCat.IsRibbon θ := hmod.1.2
  have hub : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  have hinj : Function.Injective fun a : k => a • 𝟙 (𝟙_ C) := smul_left_injective k (id_nonzero (𝟙_ C))
  obtain ⟨K, hK₀⟩ : ∃ K, K = kirbyPoint θ i (fun a : TensorCat.SimpleClass C => a.out)
    fun a => TensorCat.ribbonScalarDim k θ a.out := ⟨_, rfl⟩
  obtain ⟨⟨hK, hKi, hgp, hgm, huniq⟩, t₀, ht₀, hteq, hN₀⟩ :=
    exists_kirbyTrace k hmod hC h1 hu hproj hF hw hnd hm hε hθF hK₀
  obtain ⟨c, hc, rfl⟩ := huniq Λ hΛ hΛi
  set gp := TensorCat.gaussSum k θ 1
  set gm := TensorCat.gaussSum k θ (-1)
  have hg : gp * gm = TensorCat.premodularDim k θ := hmod.gaussSum_mul_gaussSum k
  have hg0 : gp * gm ≠ 0 := hg ▸ ((TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter
    k θ hmod.1 fun X _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k X).1 hmod).1
  obtain rfl : c * gp = dp := hinj (by
    show (c * gp) • 𝟙 (𝟙_ C) = dp • 𝟙 (𝟙_ C)
    rw [← hdp, Linear.smul_comp, hgp, smul_smul])
  obtain rfl : c * gm = dm := hinj (by
    show (c * gm) • 𝟙 (𝟙_ C) = dm • 𝟙 (𝟙_ C)
    rw [← hdm, Linear.smul_comp, hgm, smul_smul])
  have hgm0 : gm ≠ 0 := right_ne_zero_of_mul hg0
  have hd0 : c * gp * (c * gm) ≠ 0 := by
    rw [mul_mul_mul_comm]
    exact mul_ne_zero (mul_ne_zero hc hc) hg0
  have hD0 : D ≠ 0 := fun h => hd0 (by rw [← hD, h, zero_pow two_ne_zero])
  have hDc : D / (c * gm) * gm = D / c := by field_simp
  have hDc2 : (D / c) ^ 2 = TensorCat.premodularDim k θ := by
    rw [div_pow, hD, ← hg]
    field_simp
  -- the trace
  obtain ⟨t₁, -, ht₁⟩ := DGGPR.exists_normalisedTrace hC h1 hr hu hF hw hnd hm hε hΛ hΛi hd0
  obtain rfl : t = c • t₀ := by
    refine (ht₁ t ⟨ht, hN⟩).trans (ht₁ (c • t₀) ⟨⟨ht₀.1, ht₀.2.1, fun V W f g => ?_,
      fun V W h f => ?_⟩, fun P p hp L hL => ?_⟩).symm
    · simp [ht₀.2.2.1 V W f g]
    · simp [ht₀.2.2.2 V W h f]
    · have h2 := hN₀ P p hp (c⁻¹ • L) (by
        rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← hL,
          MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
          smul_smul, inv_mul_cancel₀ hc, one_smul])
      rw [map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hc] at h2
      simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, h2]
      ring
  rw [hDc]
  refine ⟨hDc2, ?_⟩
  intro _ _ _ _ _ _ M _ _ _ o T V z hz
  obtain ⟨-, n, L, Tb, φ, G, κ, x, hP, hx, rfl⟩ := hz
  obtain ⟨-, -, hV, E, f, hE, hf, hxe⟩ := hx
  have hx' : Lyubashenko.IsCutValueAt k θ hF K t₀ G κ V (x / c ^ (n + 1)) := by
    refine ⟨ht₀, ⟨hK, m, ε, hm, hε, hKi⟩, hV, E, f, hE, hf, ?_⟩
    rw [← hxe, powPoint_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      map_smul]
    simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hev (col : Fin n → TensorCat.SimpleClass C) :=
    (TensorCat.endScalar_smul_id_eq hub (RibbonDiagramB.eval θ (RibbonDiagramB.closure
      ((Lyubashenko.bottomArcs n (fun j => (col j).out) V).comp (E fun j => (col j).out))))).symm
  have hcol (col : Fin n → TensorCat.SimpleClass C) := hE fun j => (col j).out
  rw [hK₀] at hx'
  have hsum := cutValue_eq_kirbySum hr hub hteq hx' hcol hev
  refine ⟨⟨hmod, fun X _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k X⟩, hDc2,
    inferInstance, n, L, Tb, φ, G, κ, _, hP,
    fun col => (hcol col).imp fun _ h => ⟨_, h.1, h.2, hev col⟩, ?_⟩
  rw [← hsum, ReshetikhinTuraev.anomalyFactor, zpow_zero, one_mul, ReshetikhinTuraev.surgeryFactor]
  exact factor_eq hc hD0 _ n x

end DefectTQFT.RT

end
