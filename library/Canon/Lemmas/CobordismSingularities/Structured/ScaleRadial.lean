import Canon.CobordismSingularities.Structured.Bord
import Canon.Lemmas.Tangle.Higher.Moving
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Bordism.Higher.Calculus

/-!
# Rescaling the deepest radial coordinate

A positive smooth function of the parameters of a family, bounded below, rescales the coordinate
`0`: in length `k > 0` the radial coordinate of the deepest codimension.  The rescaled strata and
walls of a tuple form a tuple.  So two positive values of that coordinate are joined by an edge.

## Main definitions

* `mulFirst c`, `scaleGraph g`, `scaleWall g`: the rescalings.

## Main results

* `IsBundleStratum.scale`, `IsWallMap.scale`: strata and identifications of walls are kept.
* `StructuredShape.Tuple.exists_scale`: the rescaled tuple.
-/

open Bundle HigherBord

open scoped ContDiff

noncomputable section

namespace CobordismSingularities

variable {n k l m r : ℕ} {K : Fin n → ℕ}

/-- The multiplication of the term `0` of a sequence by `c`. -/
def mulFirst (c : ℝ) (v : ℕ → ℝ) : ℕ → ℝ := fun p => (if p = 0 then c else 1) * v p

/-- The product with `1` changes nothing. -/
theorem mulFirst_one (v : ℕ → ℝ) : mulFirst 1 v = v := funext fun p => by simp [mulFirst]

/-- The rescaling of the term `0` is additive. -/
theorem mulFirst_add (c : ℝ) (v w : ℕ → ℝ) : mulFirst c (v + w) = mulFirst c v + mulFirst c w :=
  funext fun p => mul_add _ (v p) (w p)

/-- The rescaling of the term `0` respects differences. -/
theorem mulFirst_sub (c : ℝ) (v w : ℕ → ℝ) : mulFirst c (v - w) = mulFirst c v - mulFirst c w :=
  funext fun p => mul_sub _ (v p) (w p)

/-- The rescaling of a single term. -/
theorem mulFirst_single (c : ℝ) (q : ℕ) (a : ℝ) :
    mulFirst c (Pi.single q a) = Pi.single q ((if q = 0 then c else 1) * a) := funext fun p => by
  rcases eq_or_ne p q with rfl | hp
  · simp [mulFirst]
  · simp [mulFirst, Pi.single_eq_of_ne hp]

/-- Rescalings compose. -/
theorem mulFirst_mulFirst (c d : ℝ) (v : ℕ → ℝ) :
    mulFirst c (mulFirst d v) = mulFirst (c * d) v := funext fun p => by
  simp only [mulFirst]
  split_ifs <;> ring

/-- The rescaling commutes with restriction to a set of coordinates. -/
theorem indicator_mulFirst (S : Set ℕ) (c : ℝ) (v : ℕ → ℝ) :
    S.indicator (mulFirst c v) = mulFirst c (S.indicator v) := funext fun p => by
  by_cases hp : p ∈ S <;> simp [mulFirst, hp]

/-- The rescaling is jointly continuous. -/
theorem continuous_mulFirst {A : Type*} [TopologicalSpace A] {c : A → ℝ} {v : A → ℕ → ℝ}
    (hc : Continuous c) (hv : Continuous v) : Continuous fun a => mulFirst (c a) (v a) :=
  continuous_pi fun p => by
    by_cases hp : p = 0
    · simpa [mulFirst, hp] using hc.fun_mul ((continuous_apply 0).comp hv)
    · simp only [mulFirst, if_neg hp, one_mul]
      exact (continuous_apply p).comp hv

/-- The rescaling of the coordinate `0` of `ℝ^r`. -/
def mulFirstCLM (r : ℕ) (c : ℝ) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ContinuousLinearMap.pi fun p => (if (p : ℕ) = 0 then c else 1) • ContinuousLinearMap.proj p

/-- A coordinate of a rescaled vector. -/
@[simp]
theorem mulFirstCLM_apply (c : ℝ) (v : Fin r → ℝ) (p : Fin r) :
    mulFirstCLM r c v p = (if (p : ℕ) = 0 then c else 1) * v p := rfl

/-- Extended by zero it is the rescaling of sequences. -/
theorem extendZero_mulFirstCLM (c : ℝ) (v : Fin r → ℝ) :
    extendZero r (mulFirstCLM r c v) = mulFirst c (extendZero r v) := funext fun p => by
  by_cases hp : p < r <;> simp [extendZero, mulFirst, hp]

/-- Rescalings of `ℝ^r` compose. -/
theorem mulFirstCLM_mulFirstCLM (c d : ℝ) (v : Fin r → ℝ) :
    mulFirstCLM r c (mulFirstCLM r d v) = mulFirstCLM r (c * d) v := funext fun p => by
  simp only [mulFirstCLM_apply]
  split_ifs <;> ring

/-- The rescaling by `1` is the identity. -/
theorem mulFirstCLM_one (v : Fin r → ℝ) : mulFirstCLM r 1 v = v := funext fun p => by
  simp

/-- The rescaling depends continuously on the factor. -/
theorem continuous_mulFirstCLM : Continuous (mulFirstCLM r) := by
  refine continuous_clm_apply.2 fun v => continuous_pi fun p => ?_
  simp only [mulFirstCLM_apply]
  by_cases hp : (p : ℕ) = 0
  · simpa [hp] using continuous_id.fun_mul continuous_const
  · simpa [hp] using continuous_const

section

variable (g : (Fin (l + 1) → ℝ) → ℝ)

/-- The map of the ambient space that rescales the coordinate `0` by `g` of the parameter. -/
def scaleAmbient (e : Ambient r n l) : Ambient r n l := (mulFirstCLM r (g e.2.2) e.1, e.2)

/-- The map of the total space that rescales the coordinate `0` by `g` of the parameter. -/
def scaleTotal (x : Total r n l) : Total r n l := (mulFirstCLM r (g x.2.2.1) x.1, x.2)

/-- The rescaling of graphs: of the coordinate `0` of points and vectors. -/
def scaleGraph {F : Type} {B : Type} {E : B → Type} (z : GraphInf F E n l) : GraphInf F E n l :=
  (((mulFirst (g z.1.1.2.2.1) z.1.1.1, z.1.1.2),
    (mulFirst (g z.1.1.2.2.1) z.1.2.1, z.1.2.2)), z.2)

/-- The rescaling of the sources of identifications of walls. -/
def scaleSource (q : FamilyVector n l × PointVector) : FamilyVector n l × PointVector :=
  (((mulFirst (g q.1.1.2.2.1) q.1.1.1, q.1.1.2),
    (mulFirst (g q.1.1.2.2.1) q.1.2.1, q.1.2.2)), q.2)

/-- The rescaling of graphs of identifications of walls. -/
def scaleWall (w : WallGraph n l) : WallGraph n l :=
  (scaleSource g w.1, (mulFirst (g w.1.1.1.2.2.1) w.2.1, mulFirst (g w.1.1.1.2.2.1) w.2.2))

variable {g}

/-- The image of a rescaled set in the ambient space. -/
theorem image_scaleTotal (M : Set (Total r n l)) :
    Total.toAmbient '' (scaleTotal g ⁻¹' M) = scaleAmbient g ⁻¹' (Total.toAmbient '' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨scaleTotal g x, hx, rfl⟩
  · rintro ⟨y, hy, hye⟩
    have h2 : (y.2.1, y.2.2.1) = e.2 := congrArg Prod.snd hye
    have h3 : y.2.2.1 = e.2.2 := congrArg Prod.snd h2
    refine ⟨(e.1, y.2), ?_, Prod.ext rfl h2⟩
    have : scaleTotal g ((e.1, y.2) : Total r n l) = y := Prod.ext
      ((congrArg (fun s => mulFirstCLM r (g s) e.1) h3).trans (congrArg Prod.fst hye).symm :) rfl
    exact this ▸ hy

/-- The rescaling of the ambient space is smooth. -/
theorem contDiff_scaleAmbient (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (scaleAmbient g : Ambient r n l → _) := by
  refine ContDiff.prodMk (contDiff_pi.2 fun p => ?_) contDiff_snd
  have he : (fun e : Ambient r n l => mulFirstCLM r (g e.2.2) e.1 p) =
      fun e => (if (p : ℕ) = 0 then g e.2.2 else 1) * e.1 p := rfl
  rw [he]
  split
  · exact (hg.comp (contDiff_snd.comp contDiff_snd)).mul ((contDiff_apply ℝ ℝ p).comp contDiff_fst)
  · exact contDiff_const.mul ((contDiff_apply ℝ ℝ p).comp contDiff_fst)

/-- The derivative of the rescaling: the rescaling in `ℝ^r`, plus a term along the change of the
parameter; the times and parameters unchanged. -/
theorem fderiv_scaleAmbient (hg : ContDiff ℝ ∞ g) (x : Ambient r n l) :
    ∃ N : (Fin (l + 1) → ℝ) →L[ℝ] (Fin r → ℝ), ∀ e : Ambient r n l,
      fderiv ℝ (scaleAmbient g) x e = (mulFirstCLM r (g x.2.2) e.1 + N e.2.2, e.2) := by
  let P : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) :=
    ContinuousLinearMap.pi fun p => (if (p : ℕ) = 0 then 1 else 0 : ℝ) • ContinuousLinearMap.proj p
  have hP : ∀ c v, mulFirstCLM r c v = v + (c - 1) • P v := fun c v => funext fun p => by
    simp only [mulFirstCLM, P, ContinuousLinearMap.pi_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> ring
  have he : (scaleAmbient g : Ambient r n l → _) =
      fun e => (e.1 + (g e.2.2 - 1) • P e.1, e.2) :=
    funext fun e => Prod.ext (hP _ _) rfl
  have h1 : HasFDerivAt (fun e : Ambient r n l => g e.2.2 - 1)
      ((fderiv ℝ g x.2.2).comp ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin (l + 1) → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin n → ℝ) × (Fin (l + 1) → ℝ))))) x :=
    ((hg.differentiable (by simp) x.2.2).hasFDerivAt.comp x
      (hasFDerivAt_snd.comp x hasFDerivAt_snd)).sub_const 1
  have h2 := (hasFDerivAt_fst (p := x) (𝕜 := ℝ)).fun_add
    (h1.fun_smul (P.hasFDerivAt.comp x (hasFDerivAt_fst (p := x) (𝕜 := ℝ))))
  refine ⟨(fderiv ℝ g x.2.2).smulRight (P x.1), fun e => ?_⟩
  rw [he]
  show fderiv ℝ (fun y : Ambient r n l => (y.1 + (g y.2.2 - 1) • (⇑P ∘ Prod.fst) y, y.2)) x e = _
  rw [(h2.prodMk (hasFDerivAt_snd (p := x))).fderiv]
  refine Prod.ext (funext fun p => ?_) rfl
  simp [hP, add_assoc]

/-- The derivative of the rescaling lifts every vector without changing its last components. -/
theorem exists_fderiv_scaleAmbient_eq (hg : ContDiff ℝ ∞ g) (x : Ambient r n l)
    (h0 : g x.2.2 ≠ 0) (e : Ambient r n l) :
    ∃ e', fderiv ℝ (scaleAmbient g) x e' = e ∧ e'.2 = e.2 := by
  obtain ⟨N, hN⟩ := fderiv_scaleAmbient hg x
  refine ⟨(mulFirstCLM r (g x.2.2)⁻¹ (e.1 - N e.2.2), e.2), ?_, rfl⟩
  rw [hN, mulFirstCLM_mulFirstCLM, mul_inv_cancel₀ h0, mulFirstCLM_one, sub_add_cancel]

/-- The rescaling of the total space is continuous. -/
theorem continuous_scaleTotal (hg : Continuous g) :
    Continuous (scaleTotal g : Total r n l → _) :=
  Continuous.prodMk ((continuous_mulFirstCLM.comp (hg.comp (continuous_subtype_val.comp
    (continuous_snd.comp continuous_snd)))).clm_apply continuous_fst) continuous_snd

/-- A rescaled family of bordisms is one, with the rescaled vertical vectors. -/
theorem exists_pBordSimplex_scale {d : ℕ} (hg : ContDiff ℝ ∞ g) {δ : ℝ} (hδ : 0 < δ)
    (hgδ : ∀ s, δ ≤ g s) (σ : PBordSimplex r d n K l) :
    ∃ τ : PBordSimplex r d n K l, τ.I = σ.I ∧ τ.M = scaleTotal g ⁻¹' σ.M ∧
      ∀ x ∈ τ.M, ∀ v : (Fin r → ℝ) × (Fin n → ℝ), v ∈ verticalSpace τ.M x ↔
        (mulFirstCLM r (g x.2.2.1) v.1, v.2) ∈ verticalSpace σ.M (scaleTotal g x) := by
  have hb : Bornology.IsBounded (Prod.fst '' (scaleTotal g ⁻¹' σ.M : Set (Total r n l))) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨|C| + |C| / δ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
    have h := ((norm_le_pi_norm (scaleTotal g x).1 p).trans (hC _ ⟨_, hx, rfl⟩)).trans
        (le_abs_self C)
    simp only [scaleTotal, mulFirstCLM, ContinuousLinearMap.pi_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, norm_mul,
      Real.norm_eq_abs] at h
    rw [Real.norm_eq_abs]
    have h3 : 0 ≤ |C| / δ := by positivity
    split_ifs at h
    · rw [abs_of_pos (hδ.trans_le (hgδ _))] at h
      have h4 : |x.1 p| ≤ |C| / δ := by
        rw [le_div_iff₀ hδ]
        nlinarith [hgδ x.2.2.1, abs_nonneg (x.1 p)]
      linarith [abs_nonneg C]
    · rw [abs_one, one_mul] at h
      linarith
  have hcl : ∀ x ∈ closure (scaleTotal g ⁻¹' σ.M : Set (Total r n l)), x.2 ∈ boxFamily σ.I →
      x ∈ scaleTotal g ⁻¹' σ.M := fun x hx hbox =>
    σ.isClosed _ ((continuous_scaleTotal hg.continuous).closure_preimage_subset σ.M hx) hbox
  have hlift : ∀ (x : Total r n l) (e : Ambient r n l),
      ∃ e', fderiv ℝ (scaleAmbient g) x.toAmbient e' = e ∧ e'.2 = e.2 := fun x =>
    exists_fderiv_scaleAmbient_eq hg _ (hδ.trans_le (hgδ _)).ne'
  have hsnd : ∀ (x : Total r n l) (e : Ambient r n l),
      (fderiv ℝ (scaleAmbient g) x.toAmbient e).2 = e.2 := fun x e => by
    obtain ⟨N, hN⟩ := fderiv_scaleAmbient hg x.toAmbient
    rw [hN]
  refine ⟨{
    I := σ.I
    M := scaleTotal g ⁻¹' σ.M
    subset_box := fun x hx => σ.subset_box (scaleTotal g x) hx
    isBounded := hb
    isClosed := hcl
    proper := fun T hT hTc => isCompact_inter_preimage_of_isBounded hb hcl hT hTc
    submersion := fun x hx => ?_
    cut_submersive := fun i j x hx h1 h2 => ?_ }, rfl, rfl, fun x hx v => ?_⟩
  · rw [image_scaleTotal]
    refine IsSubmersiveOnAt.preimage_of_lift (contDiff_scaleAmbient hg) (fun e => ?_)
      (fun e => congrArg Prod.snd (hsnd x e)) (σ.submersion _ hx)
    obtain ⟨e', he', h2⟩ := hlift x e
    exact ⟨e', he', congrArg Prod.snd h2⟩
  · rw [image_scaleTotal]
    refine IsSubmersiveOnAt.preimage_of_lift (contDiff_scaleAmbient hg) (fun e => ?_)
      (fun e => congrArg (fun v : (Fin n → ℝ) × (Fin (l + 1) → ℝ) =>
        ((fun j : {j : Fin n // i ≤ j} => v.1 j.1), v.2)) (hsnd x e))
      (σ.cut_submersive i j _ hx h1 h2)
    obtain ⟨e', he', h2⟩ := hlift x e
    refine ⟨e', he', ?_⟩
    change ((fun j => e'.2.1 j.1, e'.2.2) : ({j : Fin n // i ≤ j} → ℝ) × (Fin (l + 1) → ℝ)) =
      (fun j => e.2.1 j.1, e.2.2)
    rw [h2]
  · obtain ⟨hxM, c, F, -, hF, -⟩ := σ.submersion _ hx
    have hfd : fderiv ℝ (F ∘ scaleAmbient g) x.toAmbient =
        (fderiv ℝ F (scaleTotal g x).toAmbient).comp (fderiv ℝ (scaleAmbient g) x.toAmbient) :=
      fderiv_comp x.toAmbient (hF.1.differentiable (by simp)).differentiableAt
        ((contDiff_scaleAmbient hg).differentiable (by simp)).differentiableAt
    have hFx : IsLocalEquation (scaleAmbient g ⁻¹' (Total.toAmbient '' σ.M)) x.toAmbient
        (F ∘ scaleAmbient g) := by
      obtain ⟨hFs, hs, U, hU, hxU, hMU⟩ := hF
      refine ⟨hFs.comp (contDiff_scaleAmbient hg), ?_, scaleAmbient g ⁻¹' U,
        hU.preimage (contDiff_scaleAmbient hg).continuous, hxU, ?_⟩
      · rw [hfd]
        intro y
        obtain ⟨e, he⟩ := hs y
        obtain ⟨e', he', -⟩ := hlift x e
        exact ⟨e', by rw [ContinuousLinearMap.comp_apply, he', he]⟩
      · rw [← Set.preimage_inter, hMU]
        rfl
    show (v.1, (v.2, (0 : Fin (l + 1) → ℝ))) ∈
        tangentSpace (Total.toAmbient '' (scaleTotal g ⁻¹' σ.M)) x.toAmbient ↔
      ((mulFirstCLM r (g x.2.2.1) v.1, (v.2, (0 : Fin (l + 1) → ℝ))) : Ambient r n l) ∈
        tangentSpace (Total.toAmbient '' σ.M) (scaleTotal g x).toAmbient
    rw [image_scaleTotal, tangentSpace_eq_ker hFx hxM,
      tangentSpace_eq_ker hF ⟨scaleTotal g x, hx, rfl⟩]
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    obtain ⟨N, hN⟩ := fderiv_scaleAmbient hg x.toAmbient
    rw [hfd, ContinuousLinearMap.comp_apply, hN]
    simp only [map_zero, add_zero]
    rfl

variable {j c : ℕ} {B : Type} {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]

/-- Rescaled strata are strata. -/
theorem IsBundleStratum.scale {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) (hg : ContDiff ℝ ∞ g) {δ : ℝ} (hδ : 0 < δ)
    (hgδ : ∀ s, δ ≤ g s) : IsBundleStratum c I fun β => scaleGraph g ⁻¹' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  choose τ hτI hτM hτV using fun β => exists_pBordSimplex_scale hg hδ hgδ (σ β)
  refine ⟨r, τ, fun β β' hne => ?_, fun β => ⟨(hτI β).trans (hσ β).1, fun x hx p hp => ?_, ?_⟩⟩
  · show Disjoint (τ β).M (τ β').M
    rw [hτM, hτM]
    exact (hdisj hne).preimage _
  · rw [hτM] at hx ⊢
    show scaleTotal g ((Function.update x.1 p (-(x.1 p)), x.2) : Total r n l) ∈ (σ β).M
    convert (hσ β).2.1 _ hx p hp using 1
    refine Prod.ext (funext fun q => ?_) rfl
    rcases eq_or_ne q p with rfl | hq
    · simp [scaleTotal]
    · simp [scaleTotal, hq]
  obtain ⟨F, hF, hlin, hG⟩ := (hσ β).2.2
  have hpos : ∀ (x : Total r n l) (p : Fin r), 0 ≤ (scaleTotal g x).1 p ↔ 0 ≤ x.1 p := by
    intro x p
    simp only [scaleTotal, mulFirstCLM, ContinuousLinearMap.pi_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    split
    · exact mul_nonneg_iff_of_pos_left (hδ.trans_le (hgδ _))
    · rw [one_mul]
  have hmem : ∀ x v, (x, v) ∈ cornerBundle (τ β).M c →
      (scaleTotal g x, (mulFirstCLM r (g x.2.2.1) v.1, v.2)) ∈ cornerBundle (σ β).M c :=
    fun x v hxv => ⟨⟨(show x ∈ scaleTotal g ⁻¹' (σ β).M from hτM β ▸ hxv.1.1),
      (hτV β x hxv.1.1 v).1 hxv.1.2⟩,
      fun p hp => (hpos x p).2 (hxv.2 p hp)⟩
  let φ : cornerBundle (τ β).M c → cornerBundle (σ β).M c := fun q => ⟨_, hmem q.1.1 q.1.2 q.2⟩
  refine ⟨F ∘ φ, hF.comp ?_, fun x hx hx0 => ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    have hgc : Continuous fun q : cornerBundle (τ β).M c => g q.1.1.2.2.1 :=
      hg.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_fst.comp continuous_subtype_val))))
    exact ((continuous_scaleTotal hg.continuous).comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
      (((continuous_mulFirstCLM.comp hgc).clm_apply (continuous_fst.comp
        (continuous_snd.comp continuous_subtype_val))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  · have hx' : x ∈ scaleTotal g ⁻¹' (σ β).M := hτM β ▸ hx
    obtain ⟨a, e, he⟩ := hlin _ hx' fun p hp => (hpos x p).2 (hx0 p hp)
    have hc : g x.2.2.1 ≠ 0 := (hδ.trans_le (hgδ _)).ne'
    let L : verticalSpace (τ β).M x ≃ₗ[ℝ] verticalSpace (σ β).M (scaleTotal g x) :=
      { toFun := fun v => ⟨(mulFirstCLM r (g x.2.2.1) v.1.1, v.1.2), (hτV β x hx v.1).1 v.2⟩
        map_add' := fun v w => Subtype.ext (Prod.ext (map_add _ _ _) rfl)
        map_smul' := fun a v => Subtype.ext (Prod.ext (map_smul _ _ _) rfl)
        invFun := fun w => ⟨(mulFirstCLM r (g x.2.2.1)⁻¹ w.1.1, w.1.2), (hτV β x hx _).2 (by
          simp only [mulFirstCLM_mulFirstCLM, mul_inv_cancel₀ hc, mulFirstCLM_one]
          exact w.2)⟩
        left_inv := fun v => Subtype.ext (Prod.ext (by
          simp [mulFirstCLM_mulFirstCLM, inv_mul_cancel₀ hc, mulFirstCLM_one]) rfl)
        right_inv := fun w => Subtype.ext (Prod.ext (by
          simp [mulFirstCLM_mulFirstCLM, mul_inv_cancel₀ hc, mulFirstCLM_one]) rfl) }
    refine ⟨a, L.trans e, fun q hq => ?_⟩
    subst hq
    exact he (φ q) rfl
  · ext z
    constructor
    · intro hz
      have hz' : scaleGraph g z ∈ G β := hz
      rw [hG] at hz'
      obtain ⟨q, hq⟩ := hz'
      have hs : q.1.1.2 = z.1.1.2 := congrArg (fun y => y.1.1.2) hq
      set b := g z.1.1.2.2.1 with hb
      have hb0 : b ≠ 0 := (hδ.trans_le (hgδ _)).ne'
      let x : Total r n l := (mulFirstCLM r b⁻¹ q.1.1.1, z.1.1.2)
      let v : (Fin r → ℝ) × (Fin n → ℝ) := (mulFirstCLM r b⁻¹ q.1.2.1, q.1.2.2)
      have hSx : scaleTotal g x = q.1.1 := Prod.ext (by
        simp [scaleTotal, x, mulFirstCLM_mulFirstCLM, ← hb, mul_inv_cancel₀ hb0,
          mulFirstCLM_one]) hs.symm
      have hxM : x ∈ (τ β).M := by
        rw [hτM, Set.mem_preimage, hSx]
        exact q.2.1.1
      have hv : v ∈ verticalSpace (τ β).M x := by
        rw [hτV β x hxM, hSx]
        simp only [v, x, ← hb, mulFirstCLM_mulFirstCLM, mul_inv_cancel₀ hb0, mulFirstCLM_one]
        exact q.2.1.2
      have hq' : (x, v) ∈ cornerBundle (τ β).M c :=
        ⟨⟨hxM, hv⟩, fun p hp => (hpos x p).1 (hSx.symm ▸ q.2.2 p hp)⟩
      have hφ : φ ⟨_, hq'⟩ = q := Subtype.ext (Prod.ext hSx (Prod.ext (by
        show mulFirstCLM r b (mulFirstCLM r b⁻¹ q.1.2.1) = q.1.2.1
        rw [mulFirstCLM_mulFirstCLM, mul_inv_cancel₀ hb0, mulFirstCLM_one]) rfl))
      refine ⟨⟨_, hq'⟩, Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_)) ?_⟩
      · show extendZero r (mulFirstCLM r b⁻¹ q.1.1.1) = z.1.1.1
        rw [extendZero_mulFirstCLM, show extendZero r q.1.1.1 = mulFirst b z.1.1.1 from
          congrArg (fun y => y.1.1.1) hq, mulFirst_mulFirst, inv_mul_cancel₀ hb0, mulFirst_one]
      · show extendZero r (mulFirstCLM r b⁻¹ q.1.2.1) = z.1.2.1
        rw [extendZero_mulFirstCLM, show extendZero r q.1.2.1 = mulFirst b z.1.2.1 from
          congrArg (fun y => y.1.2.1) hq, mulFirst_mulFirst, inv_mul_cancel₀ hb0, mulFirst_one]
      · exact congrArg (fun y => y.1.2.2) hq
      · show F (φ _) = z.2
        rw [hφ]
        exact congrArg Prod.snd hq
    · rintro ⟨q, rfl⟩
      show scaleGraph g _ ∈ G β
      rw [hG]
      refine ⟨φ q, ?_⟩
      exact Prod.ext (Prod.ext (Prod.ext (extendZero_mulFirstCLM _ _) rfl)
        (Prod.ext (extendZero_mulFirstCLM _ _) rfl)) rfl

end

/-- The rescalings of sources and graphs are continuous. -/
theorem continuous_scaleSource {g : (Fin (l + 1) → ℝ) → ℝ} (hg : Continuous g) :
    Continuous (scaleSource g : FamilyVector n l × PointVector → _) := by
  have hgc : Continuous fun q : FamilyVector n l × PointVector => g q.1.1.2.2.1 :=
    hg.comp (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_fst.comp continuous_fst))))
  exact (((continuous_mulFirst hgc
      (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
    (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
      ((continuous_mulFirst hgc (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_fst)))).prodMk continuous_snd

/-- Rescaled identifications of walls are identifications. -/
theorem IsWallMap.scale {i : ℕ} {D : Set (FamilyVector n l × PointVector)}
    {W : Set (WallGraph n l)} (h : IsWallMap k i D W) {g : (Fin (l + 1) → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg0 : ∀ s, g s ≠ 0) :
    IsWallMap k i (scaleSource g ⁻¹' D) (scaleWall g ⁻¹' W) := by
  obtain ⟨ι, hW, hc, hinj, hproj, hpt, hlin, hsm⟩ := h
  let b : FamilyVector n l × PointVector → ℝ := fun q => (g q.1.1.2.2.1)⁻¹
  let ι' : FamilyVector n l × PointVector → PointVector := fun q =>
    (mulFirst (b q) (ι (scaleSource g q)).1, mulFirst (b q) (ι (scaleSource g q)).2)
  have hbc : Continuous b :=
    ((hg.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_fst.comp continuous_fst))))).inv₀ fun _ => hg0 _)
  have hι : ∀ q, scaleWall g (q, ι' q) = (scaleSource g q, ι (scaleSource g q)) := fun q =>
    Prod.ext rfl (Prod.ext
      (by simp [scaleWall, ι', b, mulFirst_mulFirst, mul_inv_cancel₀ (hg0 _), mulFirst_one])
      (by simp [scaleWall, ι', b, mulFirst_mulFirst, mul_inv_cancel₀ (hg0 _), mulFirst_one]))
  refine ⟨ι', ?_, ?_, fun p hp q hq he => ?_, fun p hp => ?_, fun p hp q hq h1 h2 => ?_,
    fun s e => ?_, fun p₀ hp₀ => ?_⟩
  · ext w
    constructor
    · intro hw
      have hw' : scaleWall g w ∈ W := hw
      rw [hW] at hw'
      obtain ⟨s, hs, he⟩ := hw'
      obtain rfl : s = scaleSource g w.1 := congrArg Prod.fst he
      refine ⟨w.1, hs, Prod.ext rfl ?_⟩
      have h2 : ι (scaleSource g w.1) = (scaleWall g w).2 := congrArg Prod.snd he
      show ι' w.1 = w.2
      simp only [ι', h2, scaleWall, b]
      refine Prod.ext ?_ ?_ <;> dsimp only <;>
        rw [mulFirst_mulFirst, inv_mul_cancel₀ (hg0 _), mulFirst_one]
    · rintro ⟨q, hq, rfl⟩
      show scaleWall g (q, ι' q) ∈ W
      rw [hι, hW]
      exact ⟨_, hq, rfl⟩
  · have h1 := hc.comp (continuous_scaleSource hg.continuous).continuousOn fun q hq => hq
    have hm : ∀ {f : FamilyVector n l × PointVector → ℕ → ℝ},
        ContinuousOn f (scaleSource g ⁻¹' D) →
          ContinuousOn (fun q => mulFirst (b q) (f q)) (scaleSource g ⁻¹' D) := fun hf =>
      continuousOn_pi.2 fun c => by
        by_cases h0 : c = 0
        · subst h0
          simpa [mulFirst] using hbc.continuousOn.fun_mul (continuousOn_pi.1 hf 0)
        · simpa [mulFirst, h0] using continuousOn_pi.1 hf c
    exact (hm h1.fst).prodMk (hm h1.snd)
  · have ht : p.1.1.2 = q.1.1.2 := congrArg (fun x => x.2.1) he
    have hb : b p = b q := by simp only [b, ht]
    have hu : p.1.2.2 = q.1.2.2 := congrArg (fun x => x.2.2) he
    have e1 : mulFirst (g p.1.1.2.2.1) (ι' p).1 = mulFirst (g q.1.1.2.2.1) (ι' q).1 := by
      rw [show (ι' p).1 = (ι' q).1 from congrArg (fun x => x.1.1) he, ht]
    have e2 : mulFirst (g p.1.1.2.2.1) (ι' p).2 = mulFirst (g q.1.1.2.2.1) (ι' q).2 := by
      rw [show (ι' p).2 = (ι' q).2 from congrArg (fun x => x.1.2) he, ht]
    simp only [ι', b, mulFirst_mulFirst, mul_inv_cancel₀ (hg0 _), mulFirst_one] at e1 e2
    have hpq : scaleSource g p = scaleSource g q :=
      hinj hp hq (Prod.ext (Prod.ext e1 e2) (Prod.ext ht hu))
    have e3 := congrArg (fun x => mulFirst (b p) x.1.1.1) hpq
    have e4 := congrArg (fun x => mulFirst (b p) x.1.2.1) hpq
    simp only [scaleSource, b, ht, mulFirst_mulFirst, inv_mul_cancel₀ (hg0 _), mulFirst_one]
      at e3 e4
    exact Prod.ext (Prod.ext (Prod.ext e3 ht) (Prod.ext e4 hu))
      (congrArg (fun x => x.2) hpq :)
  · obtain ⟨h1, h2, h3, h4⟩ := hproj _ hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · show Set.indicator _ (mulFirst _ _) = _
      rw [indicator_mulFirst, h1]
      simp [scaleSource, b, mulFirst_mulFirst, inv_mul_cancel₀ (hg0 _), mulFirst_one]
    · show Set.indicator _ (mulFirst _ _) = _
      rw [indicator_mulFirst, h2]
      simp [scaleSource, b, mulFirst_mulFirst, inv_mul_cancel₀ (hg0 _), mulFirst_one]
    · simp [ι', mulFirst, h3]
    · simp [ι', mulFirst, h4]
  · have h : (scaleSource g p).1.1 = (scaleSource g q).1.1 :=
      congrArg (fun x : TotalInf n l => ((mulFirst (g x.2.2.1) x.1, x.2) : TotalInf n l)) h1
    simp only [ι', hpt _ hp _ hq h h2, b, h1]
  · obtain ⟨L, hL⟩ := hlin (mulFirst (g s.2.2.1) s.1, s.2) e
    let mulL : ℝ → (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := fun c =>
      { toFun := mulFirst c
        map_add' := mulFirst_add c
        map_smul' := fun a v => funext fun p => by simp [mulFirst, mul_left_comm] }
    refine ⟨mulL (g s.2.2.1)⁻¹ ∘ₗ L ∘ₗ
      ((mulL (g s.2.2.1)).prodMap LinearMap.id).prodMap LinearMap.id, ?_⟩
    rintro p hp rfl h2
    exact congrArg (mulFirst _) (hL _ hp rfl h2)
  · obtain ⟨U, hU, hpU, r, r', Ψ, ⟨hΨ, hΨc⟩, hr⟩ := hsm _ hp₀
    let sc : TotalInf n l → TotalInf n l := fun x => (mulFirst (g x.2.2.1) x.1, x.2)
    have hgx : Continuous fun x : TotalInf n l => g x.2.2.1 :=
      hg.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hsc : Continuous sc := (continuous_mulFirst hgx continuous_fst).prodMk continuous_snd
    let A : TotalInf n l → (Fin r' → ℝ) →L[ℝ] (Fin r' → ℝ) := fun x =>
      mulFirstCLM r' (g x.2.2.1)⁻¹
    have hA : Continuous A := continuous_mulFirstCLM.comp (hgx.inv₀ fun _ => hg0 _)
    refine ⟨sc ⁻¹' U, hU.preimage hsc, hpU, r, r', fun x e => A x (Ψ (sc x) e),
      ⟨fun x hx => (A x).contDiff.comp (hΨ _ hx), fun q => ?_⟩, fun p hp hs h0 => ?_⟩
    · refine ContinuousOn.congr ?_ fun p hp =>
        (A p.1).iteratedFDeriv_comp_left (hΨ _ hp.1).contDiffAt (WithTop.coe_le_coe.2 le_top)
      refine (((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin q => Fin r → ℝ) (Fin r' → ℝ) (Fin r' → ℝ)).continuous.comp
          (hA.comp continuous_fst)).continuousOn).clm_apply ?_
      exact (hΨc q).comp (f := fun p : TotalInf n l × (Fin r → ℝ) => (sc p.1, p.2))
        ((hsc.comp continuous_fst).prodMk continuous_snd).continuousOn fun p hp => hp
    · have h0' : (scaleSource g p).1.2 = 0 := by
        show ((mulFirst _ p.1.2.1, p.1.2.2) : (ℕ → ℝ) × (Fin n → ℝ)) = 0
        rw [h0]
        exact Prod.ext (funext fun c => by simp [mulFirst]) rfl
      obtain ⟨e, u, he, hι'⟩ := hr _ hp hs h0'
      refine ⟨e, u, he, ?_⟩
      have hd : fderiv ℝ (fun e => A p.1.1 (Ψ (sc p.1.1) e)) e u =
          A p.1.1 (fderiv ℝ (Ψ (sc p.1.1)) e u) :=
        congrArg (fun L : (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ) => L u)
          ((A p.1.1).hasFDerivAt.comp e ((hΨ _ hs).differentiable (by simp) e).hasFDerivAt).fderiv
      rw [hd]
      simp only [A, extendZero_mulFirstCLM]
      show (mulFirst _ (ι (scaleSource g p)).1, mulFirst _ (ι (scaleSource g p)).2) = _
      rw [hι']
      rfl

/-- **Rescaling a tuple with empty deepest stratum.** For a positive smooth function of the
parameters that is bounded below, the rescaled strata and walls of such a tuple form a tuple: the
collars of the other codimensions keep their unit speed. -/
theorem StructuredShape.Tuple.exists_scale {X : StructuredShape n (k + 1)} (p : X.Tuple m K l)
    (htop : ∀ β, p.strata (Fin.last (k + 1)) β = ∅)
    {g : (Fin (l + 1) → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {δ : ℝ} (hδ : 0 < δ)
    (hgδ : ∀ s, δ ≤ g s) :
    ∃ q : X.Tuple m K l, q.intervals = p.intervals ∧
      (∀ j β, q.strata j β = scaleGraph g ⁻¹' p.strata j β) ∧
      ∀ i j β, q.walls i j β = scaleWall g ⁻¹' p.walls i j β := by
  have hg0 : ∀ s, 0 < g s := fun s => hδ.trans_le (hgδ s)
  have hsingle : ∀ (c a : ℝ) {q : ℕ}, q ≠ 0 →
      mulFirst c (Pi.single q a) = Pi.single q a := fun c a q hq => by
    rw [mulFirst_single, if_neg hq, one_mul]
  have hrad : ∀ i : ℕ, i < k → radialCoord (k + 1) i ≠ 0 := fun i hi => by
    simp only [radialCoord]
    omega
  have hdom : ∀ (i : Fin (k + 1)) (j : Fin ((i : ℕ) + 1)) (β : Fin m),
      X.wallDomain i j (scaleGraph g ⁻¹' p.strata i.succ β) =
        scaleSource g ⁻¹' X.wallDomain i j (p.strata i.succ β) := fun i j β => by
    ext q
    constructor
    · rintro ⟨zS, hS, zE, hE, hx, rfl⟩
      exact ⟨scaleGraph g zS, hS, zE, hE, hx, rfl⟩
    · rintro ⟨zS, hS, zE, hE, hx, he⟩
      refine ⟨(q.1, zS.2), ?_, zE, hE, hx, Prod.ext rfl (congrArg (fun x => x.2) he :)⟩
      show scaleGraph g (q.1, zS.2) ∈ p.strata i.succ β
      rwa [show scaleGraph g ((q.1, zS.2) : X.Graph i.succ l) = zS from
        Prod.ext (congrArg (fun x => x.1) he :) rfl]
  refine ⟨⟨(p.intervals, fun j β => scaleGraph g ⁻¹' p.strata j β,
    fun i j β => scaleWall g ⁻¹' p.walls i j β), fun j => (p.2.1 j).scale hg hδ hgδ,
    fun j β z hz c hc => ?_, fun i j β => ?_, fun i j β => ?_, fun i i' j β => ?_,
      p.2.isDatumShape⟩,
    rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · obtain ⟨h1, h2⟩ := p.2.2.1 j β _ hz c hc
    have hne : (if c = 0 then g z.1.1.2.2.1 else 1) ≠ 0 := by
      split
      · exact (hg0 _).ne'
      · exact one_ne_zero
    exact ⟨(mul_eq_zero.1 h1).resolve_left hne, (mul_eq_zero.1 h2).resolve_left hne⟩
  · show IsWallMap (k + 1) i (X.wallDomain i j (scaleGraph g ⁻¹' p.strata i.succ β)) _
    rw [hdom]
    exact (p.2.2.2.1 i j β).scale hg fun s => (hg0 s).ne'
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.1 i j β
    induction i using Fin.lastCases with
    | last =>
      refine ⟨fun b => ε b / g b.2.1, hc.div (hg.continuous.comp
          (continuous_subtype_val.comp continuous_snd)).continuousOn fun b _ => (hg0 _).ne',
        fun b hb => div_pos (hpos b hb) (hg0 _), fun z hz => iff_of_false ?_ ?_⟩
      · intro hmem
        have h0 : radialCoord (k + 1) (Fin.last k : ℕ) = 0 := by simp [radialCoord]
        have hlt : (scaleGraph g z).1.1.1 (radialCoord (k + 1) (Fin.last k : ℕ)) <
            ε (scaleGraph g z).1.1.2 := by
          rw [h0] at hz ⊢
          have h := (lt_div_iff₀ (hg0 _)).1 hz
          simp only [scaleGraph, mulFirst, if_true]
          rwa [mul_comm]
        obtain ⟨zS, hS, -⟩ := (hε _ hlt).1 hmem
        have hS' : zS ∈ p.strata (Fin.last (k + 1)) β := hS
        rw [htop] at hS'
        exact hS'
      · rintro ⟨zS, hS, -⟩
        have hS' : scaleGraph g zS ∈ p.strata (Fin.last (k + 1)) β := hS
        rw [htop] at hS'
        exact hS'
    | cast i =>
      have hr := hrad i i.isLt
      refine ⟨ε, hc, hpos, fun z hz => ?_⟩
      have hlt : (scaleGraph g z).1.1.1 (radialCoord (k + 1) (i.castSucc : ℕ)) <
          ε (scaleGraph g z).1.1.2 := by
        simp only [Fin.val_castSucc] at hz ⊢
        simpa [scaleGraph, mulFirst, hr] using hz
      refine (hε _ hlt).trans ⟨?_, ?_⟩
      · rintro ⟨zS, hS, zE, hE, pt, hpt, a, b, ha, hb, h1, h2, h3⟩
        simp only [Fin.val_castSucc] at h1 h2
        set c := g z.1.1.2.2.1 with hcdef
        have hc0 : c ≠ 0 := (hg0 _).ne'
        have hts : z.1.1.2 = zS.1.1.2 := (congrArg (fun x : TotalInf n l => x.2) h1 :)
        let zS' : X.Graph i.castSucc.succ l :=
          (((mulFirst c⁻¹ zS.1.1.1, zS.1.1.2), (mulFirst c⁻¹ zS.1.2.1, zS.1.2.2)), zS.2)
        have hc' : g zS.1.1.2.2.1 = c := by rw [← hts]
        have hzS' : scaleGraph g zS' = zS := by
          simp [zS', scaleGraph, hc', mulFirst_mulFirst, mul_inv_cancel₀ hc0, mulFirst_one]
        refine ⟨zS', (show scaleGraph g zS' ∈ p.strata i.castSucc.succ β from hzS'.symm ▸ hS),
          zE, hE, (mulFirst c⁻¹ pt.1, mulFirst c⁻¹ pt.2), ?_, a, b, ha, hb,
          Prod.ext ?_ hts, Prod.ext ?_ (congrArg Prod.snd h2 :), h3⟩
        · show scaleWall g _ ∈ p.walls i.castSucc j β
          convert hpt using 1
          refine Prod.ext (Prod.ext (congrArg Prod.fst hzS' :) rfl) (Prod.ext ?_ ?_)
          · simp [scaleWall, zS', hc', mulFirst_mulFirst, mul_inv_cancel₀ hc0, mulFirst_one]
          · simp [scaleWall, zS', hc', mulFirst_mulFirst, mul_inv_cancel₀ hc0, mulFirst_one]
        · simp only [Fin.val_castSucc]
          have h : mulFirst c z.1.1.1 = Pi.single (radialCoord (k + 1) i) a + pt.1 :=
            congrArg (fun x : TotalInf n l => x.1) h1
          have := congrArg (mulFirst c⁻¹) h
          rwa [mulFirst_mulFirst, inv_mul_cancel₀ hc0, mulFirst_one, mulFirst_add,
            hsingle _ _ hr] at this
        · simp only [Fin.val_castSucc]
          have h : mulFirst c z.1.2.1 = Pi.single (radialCoord (k + 1) i) b + pt.2 :=
            congrArg (fun x : (ℕ → ℝ) × (Fin n → ℝ) => x.1) h2
          have := congrArg (mulFirst c⁻¹) h
          rwa [mulFirst_mulFirst, inv_mul_cancel₀ hc0, mulFirst_one, mulFirst_add,
            hsingle _ _ hr] at this
      · rintro ⟨zS, hS, zE, hE, pt, hpt, a, b, ha, hb, h1, h2, h3⟩
        simp only [Fin.val_castSucc] at h1 h2
        have hts : z.1.1.2 = zS.1.1.2 := (congrArg (fun x : TotalInf n l => x.2) h1 :)
        refine ⟨scaleGraph g zS, hS, zE, hE, _, hpt, a, b, ha, hb, Prod.ext ?_ hts,
          Prod.ext ?_ (congrArg Prod.snd h2 :), h3⟩
        · simp only [Fin.val_castSucc]
          show mulFirst (g z.1.1.2.2.1) z.1.1.1 = _ + mulFirst (g zS.1.1.2.2.1) pt.1
          rw [show z.1.1.1 = _ from congrArg (fun x : TotalInf n l => x.1) h1, hts, mulFirst_add,
            hsingle _ _ hr]
        · simp only [Fin.val_castSucc]
          show mulFirst (g z.1.1.2.2.1) z.1.2.1 = _ + mulFirst (g zS.1.1.2.2.1) pt.2
          rw [show z.1.2.1 = _ from congrArg (fun x : (ℕ → ℝ) × (Fin n → ℝ) => x.1) h2, hts,
            mulFirst_add, hsingle _ _ hr]
  · induction i using Fin.lastCases with
    | last =>
      refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun zS hS => ?_⟩
      have hS' : scaleGraph g zS ∈ p.strata (Fin.last (k + 1)) β := hS
      rw [htop] at hS'
      exact hS'.elim
    | cast i =>
      obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.2.1 i.castSucc i' j β
      refine ⟨ε, hc, hpos, fun zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hv hy hq hq' => ?_⟩
      have hr : radialCoord (k + 1) (i.castSucc : ℕ) ≠ 0 := hrad i i.isLt
      have hr' : radialCoord (k + 1) (i' : ℕ) ≠ 0 := hrad i' (i'.isLt.trans i.isLt)
      let c := g zS.1.1.2.2.1
      have key := hε (scaleGraph g zS) hS eS heS (mulFirst c y.1, mulFirst c y.2) e'
        (mulFirst c q.1, mulFirst c q.2) q' a a' b b' ha ha1 ha' ha'1 hv hy ?_ hq'
      · show scaleWall g _ ∈ p.walls i.castSucc _ β
        convert key using 1
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · show mulFirst c _ = _
          rw [mulFirst_sub, mulFirst_add, hsingle _ _ hr', hsingle _ _ hr]
        · show mulFirst c _ = _
          rw [mulFirst_sub, mulFirst_add, hsingle _ _ hr', hsingle _ _ hr]
      · have hq₀ : scaleWall g _ ∈ p.1.2.2 (i'.castLE i.castSucc.isLt.le) j β := hq
        refine Eq.mp (congrArg (fun w => w ∈ p.1.2.2 (i'.castLE i.castSucc.isLt.le) j β) ?_) hq₀
        refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl) rfl
        · show mulFirst c _ = _
          rw [mulFirst_add, hsingle _ _ hr]
        · show mulFirst c _ = _
          rw [mulFirst_add, hsingle _ _ hr]

end CobordismSingularities
