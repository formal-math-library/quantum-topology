import Canon.Lemmas.VonNeumann.DualizableIndex
import Canon.Lemmas.VonNeumann.AdjunctionExpectation
import Canon.Lemmas.VonNeumann.NormalHom.Structure
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence

/-!
# Representations on fusions, carried along resolutions of the identity

A normal representation of an algebra that has a faithful one is cut out of an amplification of
it, so the space is resolved by intertwiners `T i` with `∑ (T i)⋆ T i = 1` strongly. Such
resolutions of either factor induce one of a Connes fusion, and along a resolution a normal
representation given on generators moves from one space to the other. So a representation on the
fusion of two faithful pieces extends to every fusion.

## Main results

* `FieldTheoryResults.ConformalNets.exists_resolution`: resolutions by intertwiners.
* `FieldTheoryResults.ConformalNets.IsResolution.mapFirst`, `IsResolution.mapSecond`: on fusions.
* `FieldTheoryResults.ConformalNets.IsResolution.exists_rep`: the representation carried along.
-/

universe u

open Filter Topology VonNeumannAlgebra VonNeumannAlgebra.StandardForm
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- The maps `T i` resolve the identity of their source: the finite sums of `(T i)⋆ T i` are
contractions and tend to one pointwise. -/
structure IsResolution {κ E E₀ : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀]
    (T : κ → (E →L[ℂ] E₀)) : Prop where
  /-- The finite sums are contractions. -/
  norm_sum_le : ∀ s : Finset κ, ‖∑ i ∈ s, (T i).adjoint ∘L T i‖ ≤ 1
  /-- They tend to one. -/
  tendsto : ∀ v, Tendsto (fun s : Finset κ => (∑ i ∈ s, (T i).adjoint ∘L T i) v) atTop (𝓝 v)

variable {κ E E₀ : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀]
  {T : κ → (E →L[ℂ] E₀)}

/-- A resolution preserves the norm. -/
theorem IsResolution.hasSum_norm_sq (hT : IsResolution T) (v : E) :
    HasSum (fun i => ‖T i v‖ ^ 2) (‖v‖ ^ 2) := by
  have h : Tendsto (fun s : Finset κ =>
      (⟪v, (∑ i ∈ s, (T i).adjoint ∘L T i) v⟫_ℂ).re) atTop (𝓝 (⟪v, v⟫_ℂ).re) :=
    (Complex.continuous_re.tendsto _).comp ((tendsto_const_nhds).inner (hT.tendsto v))
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq] at h
  refine h.congr fun s => ?_
  rw [sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq]

/-- A resolution separates vectors. -/
theorem IsResolution.ext (hT : IsResolution T) {v w : E} (h : ∀ i, T i v = T i w) : v = w := by
  refine sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_))
  refine ((hT.hasSum_norm_sq (v - w)).unique ?_)
  simp [map_sub, h]

/-- The isometry of a resolution. -/
theorem IsResolution.exists_isometry (hT : IsResolution T) :
    ∃ U : E →ₗᵢ[ℂ] lp (fun _ : κ => E₀) 2, ∀ v i, U v i = T i v := by
  have hmem : ∀ u : E, Memℓp (fun i => T i u) 2 := fun u =>
    memℓp_gen <| by simpa using (hT.hasSum_norm_sq u).summable
  let U₀ : E →ₗ[ℂ] lp (fun _ : κ => E₀) 2 :=
    { toFun := fun u => ⟨fun i => T i u, hmem u⟩
      map_add' := fun u w => lp.ext (funext fun i => map_add _ u w)
      map_smul' := fun c u => lp.ext (funext fun i => map_smul _ c u) }
  refine ⟨⟨U₀, fun u => ?_⟩, fun v i => rfl⟩
  have h1 : HasSum (fun i => ‖U₀ u i‖ ^ 2) (‖U₀ u‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num) (U₀ u)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (h1.unique (hT.hasSum_norm_sq u))

variable {Hq : Type u} [NormedAddCommGroup Hq] [InnerProductSpace ℂ Hq] [CompleteSpace Hq]
  {Q : VonNeumannAlgebra Hq} {S : Set (Hq →L[ℂ] Hq)}

/-- **A normal representation moves along a resolution**: if on generators the resolution turns
operators of the source into the values of the representation, these are values of a normal
representation on the source. -/
theorem IsResolution.exists_rep (hT : IsResolution T) (hS : Q ≤ generated S)
    (π : Q.toStarSubalgebra →⋆ₐ[ℂ] (E₀ →L[ℂ] E₀)) (hπ : IsNormalMap fun x => π x)
    (h : ∀ s ∈ S, ∃ x : Q.toStarSubalgebra, (x : Hq →L[ℂ] Hq) = s ∧
      ∃ a b : E →L[ℂ] E, (∀ i, T i ∘L a = π x ∘L T i) ∧ ∀ i, T i ∘L b = π (star x) ∘L T i) :
    ∃ Φ : Q.toStarSubalgebra →⋆ₐ[ℂ] (E →L[ℂ] E), IsNormalMap (fun x => Φ x) ∧
      ∀ x (a : E →L[ℂ] E), (∀ i, T i ∘L a = π x ∘L T i) → Φ x = a := by
  obtain ⟨U, hU⟩ := hT.exists_isometry
  let R := IsNormalMap.range π hπ
  let g : Q.toStarSubalgebra →⋆ₐ[ℂ] (lp (fun _ : κ => E₀) 2 →L[ℂ] lp (fun _ : κ => E₀) 2) :=
    (Bicommutant.ampStarAlgHom κ).comp π
  have hgv : ∀ x (v : lp (fun _ : κ => E₀) 2) i, g x v i = π x (v i) := fun x v i => rfl
  have hval : ∀ x, ((IsNormalMap.toRange π hπ x : R.toStarSubalgebra) : E₀ →L[ℂ] E₀) = π x :=
    fun x => rfl
  have hamp : IsNormalMap fun x => (ampCLM ((IsNormalMap.toRange π hπ x : R.toStarSubalgebra) :
      E₀ →L[ℂ] E₀) : lp (fun _ : κ => E₀) 2 →L[ℂ] lp (fun _ : κ => E₀) 2) :=
    IsNormalMap.comp (isNormalMap_ampCLM R κ) (IsNormalMap.toRange π hπ)
  have hg : IsNormalMap fun x => g x := by
    simp only [hval] at hamp
    exact hamp
  have hUa : ∀ x (a : E →L[ℂ] E), (∀ i, T i ∘L a = π x ∘L T i) →
      ∀ v, U (a v) = g x (U v) := fun x a ha v => lp.ext (funext fun i => by
    rw [hU, hgv, hU]
    exact DFunLike.congr_fun (ha i) v)
  obtain ⟨Φ, hΦ, hΦU⟩ := exists_rep_of_isometry hS g hg U fun s hs => by
    obtain ⟨x, hx, a, b, ha, hb⟩ := h s hs
    exact ⟨x, hx, fun v => ⟨⟨a v, hUa x a ha v⟩, b v, hUa (star x) b hb v⟩⟩
  exact ⟨Φ, hΦ, fun x a ha => ContinuousLinearMap.ext fun v =>
    U.injective ((hΦU x v).trans (hUa x a ha v).symm)⟩

variable {Hm : Type u} [NormedAddCommGroup Hm] [InnerProductSpace ℂ Hm] [CompleteSpace Hm]
  {M : VonNeumannAlgebra Hm}

/-- **Intertwiners into a faithful representation resolve the identity.** -/
theorem exists_resolution (π : M.toStarSubalgebra →⋆ₐ[ℂ] (E →L[ℂ] E))
    (hπ : IsNormalMap fun x => π x) (π₀ : M.toStarSubalgebra →⋆ₐ[ℂ] (E₀ →L[ℂ] E₀))
    (hπ₀ : IsNormalMap fun x => π₀ x) (hi : Function.Injective π₀) :
    ∃ (κ : Type u) (T : κ → (E →L[ℂ] E₀)), IsResolution T ∧
      ∀ i x, T i ∘L π x = π₀ x ∘L T i := by
  classical
  let R := IsNormalMap.range π₀ hπ₀
  obtain ⟨τ, hτ, -⟩ := (IsNormalMap.toRange π₀ hπ₀).exists_inverse
    ⟨fun a b hab => hi (congrArg Subtype.val hab), IsNormalMap.toRange_surjective π₀ hπ₀⟩
  obtain ⟨κ, U, hU⟩ := IsNormalMap.exists_isometry_amplification (M := R)
    (π.comp τ.toStarAlgHom) (IsNormalMap.comp hπ τ)
  let u : E →L[ℂ] lp (fun _ : κ => E₀) 2 := U.toContinuousLinearMap
  let T : κ → (E →L[ℂ] E₀) := fun i => lp.evalCLM ℂ (fun _ : κ => E₀) 2 i ∘L u
  have hTadj : ∀ i w, (T i).adjoint w = u.adjoint (lp.single 2 i w) := fun i w =>
    ext_inner_right ℂ fun v => by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
        lp.inner_single_left]
      rfl
  have hsum : ∀ (s : Finset κ) v, (∑ i ∈ s, (T i).adjoint ∘L T i) v =
      u.adjoint (∑ i ∈ s, lp.single 2 i (U v i)) := fun s v => by
    rw [sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => hTadj i (T i v)
  have hu : u.adjoint ∘L u = 1 := (u.norm_map_iff_adjoint_comp_self).1 U.norm_map
  have hu1 : ‖u.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact U.norm_toContinuousLinearMap_le
  refine ⟨κ, T, ⟨fun s => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_,
    fun v => ?_⟩, fun i x => ContinuousLinearMap.ext fun v => ?_⟩
  · rw [hsum, one_mul]
    refine (u.adjoint.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu1).trans ?_)
    have h := lp.norm_sum_single (p := 2) (by norm_num) (fun i => U v i) s
    have h2 := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (U v) s
    rw [← U.norm_map v, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h h2
    rw [h]
    exact h2
  · have h := (u.adjoint.continuous.tendsto _).comp
      (lp.hasSum_single (p := 2) (by norm_num) (U v))
    have hv : u.adjoint (U v) = v := DFunLike.congr_fun hu v
    rw [hv] at h
    exact h.congr fun s => (hsum s v).symm
  · have hτx : τ (IsNormalMap.toRange π₀ hπ₀ x) = x :=
      congrArg (fun g => g x) hτ
    have h := congrArg (fun w : lp (fun _ : κ => E₀) 2 => w i)
      (hU (IsNormalMap.toRange π₀ hπ₀ x) v)
    change U (π (τ (IsNormalMap.toRange π₀ hπ₀ x)) v) i = _ at h
    rw [hτx] at h
    exact h

variable {H H' K L L' : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
  {M₁ : VonNeumannAlgebra H} {M₂ : VonNeumannAlgebra H'} {N : VonNeumannAlgebra K}
  {P : VonNeumannAlgebra L} {P' : VonNeumannAlgebra L'} {St : StandardForm N}
  {X : Bimodule M₁ N} {X₀ : Bimodule M₂ N} {Y : Bimodule N P} {Y₀ : Bimodule N P'}

/-- Induced maps of the first factor compose. -/
theorem mapFirst_comp (F : RelativeTensorProduct St X Y) (F₀ : RelativeTensorProduct St X₀ Y)
    {H'' : Type u} [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] [CompleteSpace H'']
    {M₃ : VonNeumannAlgebra H''} {X₁ : Bimodule M₃ N} (F₁ : RelativeTensorProduct St X₁ Y)
    (A : X.space →L[ℂ] X₀.space) (B : X₀.space →L[ℂ] X₁.space) (hA) (hB) (hBA) :
    F₀.mapFirst F₁ B hB ∘L F.mapFirst F₀ A hA = F.mapFirst F₁ (B ∘L A) hBA :=
  F.ext_tmul fun ξ η => by
    rw [ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapFirst_tmul,
      RelativeTensorProduct.mapFirst_tmul, RelativeTensorProduct.mapFirst_tmul]
    rfl

/-- Two equal composites of maps of the first factor induce equal composites. -/
theorem mapFirst_comp_congr {H'' : Type u} [NormedAddCommGroup H''] [InnerProductSpace ℂ H'']
    [CompleteSpace H''] {M₃ : VonNeumannAlgebra H''} {X₁ : Bimodule M₃ N}
    {H₄ : Type u} [NormedAddCommGroup H₄] [InnerProductSpace ℂ H₄] [CompleteSpace H₄]
    {M₄ : VonNeumannAlgebra H₄} {X₂ : Bimodule M₄ N}
    {F : RelativeTensorProduct St X Y} {F₀ : RelativeTensorProduct St X₀ Y}
    {F₁ : RelativeTensorProduct St X₁ Y} {F₂ : RelativeTensorProduct St X₂ Y}
    {A : X.space →L[ℂ] X₀.space} {B : X₀.space →L[ℂ] X₂.space} {C : X.space →L[ℂ] X₁.space}
    {D : X₁.space →L[ℂ] X₂.space} {hA hB hC hD} (h : B ∘L A = D ∘L C) :
    F₀.mapFirst F₂ B hB ∘L F.mapFirst F₀ A hA = F₁.mapFirst F₂ D hD ∘L F.mapFirst F₁ C hC :=
  F.ext_tmul fun ξ η => by
    simp only [ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapFirst_tmul]
    refine congrArg (fun ζ => F₂.tmul ζ η) (Subtype.ext ?_)
    simp only [StandardForm.coe_boundedVectorsComp, ← ContinuousLinearMap.comp_assoc, h]

/-- Induced maps of the two factors commute. -/
theorem mapFirst_comp_mapSecond {H'' : Type u} [NormedAddCommGroup H''] [InnerProductSpace ℂ H'']
    [CompleteSpace H''] {M₃ : VonNeumannAlgebra H''} {X₁ : Bimodule M₃ N}
    {F : RelativeTensorProduct St X Y} {F₀ : RelativeTensorProduct St X Y₀}
    {F₁ : RelativeTensorProduct St X₁ Y} {F₂ : RelativeTensorProduct St X₁ Y₀}
    {A : X.space →L[ℂ] X₁.space} {B : Y.space →L[ℂ] Y₀.space} {hA hB hA' hB'} :
    F₀.mapFirst F₂ A hA ∘L F.mapSecond F₀ B hB = F₁.mapSecond F₂ B hB' ∘L F.mapFirst F₁ A hA' :=
  F.ext_tmul fun ξ η => by
    simp only [ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapFirst_tmul,
      RelativeTensorProduct.mapSecond_tmul]

/-- Two equal composites of maps of the second factor induce equal composites. -/
theorem mapSecond_comp_congr {L'' : Type u} [NormedAddCommGroup L''] [InnerProductSpace ℂ L'']
    [CompleteSpace L''] {P₃ : VonNeumannAlgebra L''} {Y₁ : Bimodule N P₃}
    {L₄ : Type u} [NormedAddCommGroup L₄] [InnerProductSpace ℂ L₄] [CompleteSpace L₄]
    {P₄ : VonNeumannAlgebra L₄} {Y₂ : Bimodule N P₄}
    {F : RelativeTensorProduct St X Y} {F₀ : RelativeTensorProduct St X Y₀}
    {F₁ : RelativeTensorProduct St X Y₁} {F₂ : RelativeTensorProduct St X Y₂}
    {A : Y.space →L[ℂ] Y₀.space} {B : Y₀.space →L[ℂ] Y₂.space} {C : Y.space →L[ℂ] Y₁.space}
    {D : Y₁.space →L[ℂ] Y₂.space} {hA hB hC hD} (h : B ∘L A = D ∘L C) :
    F₀.mapSecond F₂ B hB ∘L F.mapSecond F₀ A hA = F₁.mapSecond F₂ D hD ∘L F.mapSecond F₁ C hC :=
  F.ext_tmul fun ξ η => by
    simp only [ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapSecond_tmul]
    exact congrArg (F₂.tmul ξ) (DFunLike.congr_fun h η)

/-- The adjoint of an induced map of the second factor. -/
theorem adjoint_mapSecond_map (F : RelativeTensorProduct St X Y)
    (F₀ : RelativeTensorProduct St X Y₀) (B : Y.space →L[ℂ] Y₀.space) (hB) (hB') :
    ContinuousLinearMap.adjoint (F.mapSecond F₀ B hB) =
      F₀.mapSecond F (ContinuousLinearMap.adjoint B) hB' := by
  refine F₀.ext_tmul fun ξ η => F.eq_of_inner_tmul fun ζ θ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, RelativeTensorProduct.mapSecond_tmul,
    RelativeTensorProduct.mapSecond_tmul, F₀.inner_tmul, F.inner_tmul,
    ← ContinuousLinearMap.comp_apply (Y.left _), ← hB', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- **A resolution of the first factor resolves the fusion.** -/
theorem IsResolution.mapFirst {T : κ → (X.space →L[ℂ] X₀.space)} (hT : IsResolution T)
    (hr : ∀ i y, T i ∘L (X.right y).unop = (X₀.right y).unop ∘L T i)
    (F : RelativeTensorProduct St X Y) (F₀ : RelativeTensorProduct St X₀ Y) :
    IsResolution fun i => F.mapFirst F₀ (T i) (hr i) := by
  classical
  have hr' : ∀ (s : Finset κ) y, (∑ i ∈ s, (T i).adjoint ∘L T i) ∘L (X.right y).unop =
      (X.right y).unop ∘L ∑ i ∈ s, (T i).adjoint ∘L T i := fun s y => by
    rw [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.comp_assoc, hr, ← ContinuousLinearMap.comp_assoc,
      adjoint_comp_right (hr i), ContinuousLinearMap.comp_assoc]
  have key : ∀ s : Finset κ,
      ∑ i ∈ s, (F.mapFirst F₀ (T i) (hr i)).adjoint ∘L F.mapFirst F₀ (T i) (hr i) =
        F.mapFirst F _ (hr' s) := fun s => F.ext_tmul fun ξ η => by
    rw [sum_apply, RelativeTensorProduct.mapFirst_tmul,
      show St.boundedVectorsComp _ (hr' s) ξ = ∑ i ∈ s,
        St.boundedVectorsComp ((T i).adjoint) (adjoint_comp_right (hr i))
          (St.boundedVectorsComp (T i) (hr i) ξ) from Subtype.ext <| by
        simp [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_assoc],
      show F.tmul (∑ i ∈ s, _) η = F.tmulₗ.flip η (∑ i ∈ s, _) from rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapFirst_tmul,
      F.adjoint_mapFirst, RelativeTensorProduct.mapFirst_tmul]
    rfl
  refine ⟨fun s => (key s).symm ▸ (F.norm_mapFirst_le F _ _).trans (hT.norm_sum_le s), fun w => ?_⟩
  simp only [key]
  exact tendsto_sub_nhds_zero_iff.1 (F.tendsto_mapFirst_sub _ hr' hT.norm_sum_le
    (fun u => tendsto_sub_nhds_zero_iff.2 (hT.tendsto u)) w)

/-- **A resolution of the second factor resolves the fusion.** -/
theorem IsResolution.mapSecond {T : κ → (Y.space →L[ℂ] Y₀.space)} (hT : IsResolution T)
    (hl : ∀ i n, T i ∘L Y.left n = Y₀.left n ∘L T i)
    (F : RelativeTensorProduct St X Y) (F₀ : RelativeTensorProduct St X Y₀) :
    IsResolution fun i => F.mapSecond F₀ (T i) (hl i) := by
  classical
  have hl' : ∀ i n, (T i).adjoint ∘L Y₀.left n = Y.left n ∘L (T i).adjoint := fun i n => by
    have h := congrArg ContinuousLinearMap.adjoint (hl i (star n))
    simp only [ContinuousLinearMap.adjoint_comp, adjoint_left, star_star] at h
    exact h.symm
  have hls : ∀ (s : Finset κ) n, (∑ i ∈ s, (T i).adjoint ∘L T i) ∘L Y.left n =
      Y.left n ∘L ∑ i ∈ s, (T i).adjoint ∘L T i := fun s n => by
    rw [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.comp_assoc, hl, ← ContinuousLinearMap.comp_assoc, hl',
      ContinuousLinearMap.comp_assoc]
  have key : ∀ (s : Finset κ) ξ η,
      (∑ i ∈ s, (F.mapSecond F₀ (T i) (hl i)).adjoint ∘L F.mapSecond F₀ (T i) (hl i))
        (F.tmul ξ η) = F.tmul ξ ((∑ i ∈ s, (T i).adjoint ∘L T i) η) := fun s ξ η => by
    rw [sum_apply, sum_apply,
      show F.tmul ξ (∑ i ∈ s, _) = F.tmulₗ ξ (∑ i ∈ s, _) from rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapSecond_tmul,
      adjoint_mapSecond_map F F₀ _ _ (hl' i), RelativeTensorProduct.mapSecond_tmul]
    rfl
  have hnorm : ∀ s : Finset κ,
      ‖∑ i ∈ s, (F.mapSecond F₀ (T i) (hl i)).adjoint ∘L F.mapSecond F₀ (T i) (hl i)‖ ≤ 1 := by
    intro s
    rw [show (∑ i ∈ s, (F.mapSecond F₀ (T i) (hl i)).adjoint ∘L F.mapSecond F₀ (T i) (hl i)) =
      F.mapSecond F _ (hls s) from F.ext_tmul fun ξ η => by
        rw [key, RelativeTensorProduct.mapSecond_tmul]]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp only [RelativeTensorProduct.mapSecond, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.norm_map]
    refine ((ConnesFusion.mapRight X _ (hls s)).le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right
      ((ConnesFusion.norm_mapRight_le _ _ _).trans (hT.norm_sum_le s)) (norm_nonneg v)
  refine ⟨hnorm, fun w => ?_⟩
  set e := fun s : Finset κ =>
    ∑ i ∈ s, (F.mapSecond F₀ (T i) (hl i)).adjoint ∘L F.mapSecond F₀ (T i) (hl i)
  have hsub : ∀ w ∈ Submodule.span ℂ (Set.range fun p : St.boundedVectors X × Y.space =>
      F.tmul p.1 p.2), Tendsto (fun s => e s w) atTop (𝓝 w) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨ζ, v⟩, rfl⟩ := hw
      exact (((F.creation ζ).continuous.tendsto v).comp (hT.tendsto v)).congr fun s =>
        (key s ζ v).symm
    | zero => simp
    | add a b _ _ ha hb => simpa [map_add] using ha.add hb
    | smul c a _ ha => simpa [map_smul] using ha.const_smul c
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨w', hw', hww⟩ := Metric.mem_closure_iff.1 (F.dense_span w) (r / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (hsub w' hw') (r / 3) (by positivity)] with s hs
  have h1 : dist (e s w) (e s w') ≤ dist w w' := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((e s).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hnorm s))
  have := dist_triangle4 (e s w) (e s w') w' w
  rw [dist_comm w' w] at this
  linarith

end FieldTheoryResults.ConformalNets
