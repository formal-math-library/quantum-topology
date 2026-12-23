import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.FibrewiseSquash.Line
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Squashing families of embedded bordisms

For a smooth function `t` on the extended simplex the point `(v, y, s)` of
`ℝ^r × ℝ^d × |Δ^l|_e` moves to `(squashVec (t s) v, y, s)`.  This is a fibrewise embedding onto an
open subset, so the image of a family of submanifolds is a family of submanifolds with the same
submersivity over the box and simplex coordinates, and properness over a family of boxes is kept.

## Main definitions

* `HigherBord.Total.squash t`, `HigherBord.Total.unsquash t`: the map and its inverse.
* `HigherBord.squashVertical t x`: its derivative on vertical vectors.

## Main results

* `HigherBord.isSubmersiveOnAt_squash`: submersivity of the image.
* `HigherBord.verticalSpace_squash`: its vertical tangent spaces.
* `HigherBord.isCompact_squash_inter`, `HigherBord.mem_squash_of_mem_closure`: properness and
  closedness.
* `HigherBord.squashBundleHomeomorph`: the vertical tangent bundle of the image.
-/

open Filter Topology
open scoped ContDiff

namespace HigherBord

variable {r d l : ℕ}

/-- The squashing of the first factor, with a parameter depending on the simplex coordinates. -/
noncomputable def Total.squash (t : ExtSimplex l → ℝ) (x : Total r d l) : Total r d l :=
  (squashVec (t x.2.2) x.1, x.2)

/-- The inverse of the squashing. -/
noncomputable def Total.unsquash (t : ExtSimplex l → ℝ) (x : Total r d l) : Total r d l :=
  (fun i => unsquashLine (t x.2.2) (x.1 i), x.2)

/-- The derivative of the squashing at a point, on vectors which are vertical. -/
noncomputable def squashVertical (t : ExtSimplex l → ℝ) (x : Total r d l) :
    ((Fin r → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ) where
  toFun u := (squashWeightVec (t x.2.2) x.1 u.1, u.2)
  map_add' u u' := by
    refine Prod.ext (funext fun i => ?_) rfl
    exact mul_add _ _ _
  map_smul' a u := by
    refine Prod.ext (funext fun i => ?_) rfl
    simp [squashWeightVec, mul_left_comm]

/-- Squashing does not move the box and simplex coordinates. -/
@[simp]
theorem Total.squash_snd (t : ExtSimplex l → ℝ) (x : Total r d l) : (x.squash t).2 = x.2 := rfl

/-- With the parameter zero nothing moves. -/
@[simp]
theorem Total.squash_zero (x : Total r d l) : x.squash (fun _ => 0) = x :=
  Prod.ext (squashVec_zero_left x.1) rfl

/-- The inverse undoes the squashing. -/
theorem Total.unsquash_squash (t : ExtSimplex l → ℝ) (x : Total r d l) :
    (x.squash t).unsquash t = x :=
  Prod.ext (funext fun i => unsquashLine_squashLine _ (x.1 i)) rfl

/-- Squashing is injective. -/
theorem Total.squash_injective (t : ExtSimplex l → ℝ) :
    Function.Injective (Total.squash (r := r) (d := d) t) :=
  Function.LeftInverse.injective (Total.unsquash_squash t)

/-- Squashing by a continuous parameter is continuous. -/
theorem Total.continuous_squash {t : ExtSimplex l → ℝ} (ht : Continuous t) :
    Continuous (Total.squash (r := r) (d := d) t) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_snd
  exact contDiff_squashLine.continuous.comp ((ht.comp (continuous_snd.comp continuous_snd)).prodMk
    ((continuous_apply i).comp continuous_fst))

/-- The inverse is continuous at the squashed points. -/
theorem Total.continuousAt_unsquash {t : ExtSimplex l → ℝ} (ht : Continuous t) (x : Total r d l) :
    ContinuousAt (Total.unsquash t) (x.squash t) := by
  refine ContinuousAt.prodMk (continuousAt_pi.2 fun i => ?_) continuousAt_snd
  exact ((contDiffAt_unsquashLine (p := (t x.2.2, squashLine (t x.2.2) (x.1 i)))
    (sq_mul_squashLine_lt_one _ _)).continuousAt).comp_of_eq
      ((ht.comp (continuous_snd.comp continuous_snd)).continuousAt.prodMk
        ((continuous_apply i).comp continuous_fst).continuousAt) rfl

private theorem continuous_of_isSmooth' {t : ExtSimplex l → ℝ} (ht : ExtSimplex.IsSmooth t) :
    Continuous t := by
  obtain ⟨G, hG, hGt⟩ := ht
  exact (hG.continuous.comp continuous_subtype_val).congr hGt

section Ambient

variable (G : (Fin (l + 1) → ℝ) → ℝ)

/-- The squashing as a map of the ambient vector space. -/
private noncomputable def ambientSquash (e : Ambient r d l) : Ambient r d l :=
  (squashVec (G e.2.2) e.1, e.2)

/-- The inverse of the squashing on the ambient vector space. -/
private noncomputable def ambientUnsquash (e : Ambient r d l) : Ambient r d l :=
  (fun i => unsquashLine (G e.2.2) (e.1 i), e.2)

variable {G}

private theorem contDiff_ambientSquash (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (ambientSquash (r := r) (d := d) G) := by
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_snd
  exact contDiff_squashLine.comp ((hG.comp (contDiff_snd.comp contDiff_snd)).prodMk
    ((contDiff_apply ℝ ℝ i).comp contDiff_fst))

private theorem ambientUnsquash_squash (e : Ambient r d l) :
    ambientUnsquash G (ambientSquash G e) = e :=
  Prod.ext (funext fun i => unsquashLine_squashLine _ (e.1 i)) rfl

private theorem contDiffAt_ambientUnsquash (hG : ContDiff ℝ ∞ G) (e : Ambient r d l) :
    ContDiffAt ℝ ∞ (ambientUnsquash G) (ambientSquash G e) := by
  refine ContDiffAt.prodMk (contDiffAt_pi.2 fun i => ?_) contDiffAt_snd
  exact (contDiffAt_unsquashLine (p := (G e.2.2, squashLine (G e.2.2) (e.1 i)))
    (sq_mul_squashLine_lt_one _ _)).comp (g := fun q : ℝ × ℝ => unsquashLine q.1 q.2)
      (ambientSquash G e) ((hG.comp (contDiff_snd.comp contDiff_snd)).contDiffAt.prodMk
        ((contDiff_apply ℝ ℝ i).comp contDiff_fst).contDiffAt)

private theorem fderiv_ambientSquash_injective (hG : ContDiff ℝ ∞ G) (e : Ambient r d l) :
    Function.Injective (fderiv ℝ (ambientSquash G) e) := by
  have h1 : HasFDerivAt (ambientUnsquash G ∘ ambientSquash G)
      ((fderiv ℝ (ambientUnsquash G) (ambientSquash G e)).comp
        (fderiv ℝ (ambientSquash G) e)) e :=
    ((contDiffAt_ambientUnsquash hG e).differentiableAt (by simp)).hasFDerivAt.comp e
      ((contDiff_ambientSquash hG).differentiable (by simp) e).hasFDerivAt
  have h2 := h1.unique ((hasFDerivAt_id e).congr_of_eventuallyEq
    (Eventually.of_forall ambientUnsquash_squash))
  intro a b h
  have ha := DFunLike.congr_fun h2 a
  have hb := DFunLike.congr_fun h2 b
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
  rw [← ha, ← hb, h]

private theorem fderiv_ambientSquash_snd (hG : ContDiff ℝ ∞ G) (e v : Ambient r d l) :
    (fderiv ℝ (ambientSquash G) e v).2 = v.2 := by
  have h : HasFDerivAt (fun y => (ambientSquash G y).2)
      ((ContinuousLinearMap.snd ℝ (Fin r → ℝ) _).comp (fderiv ℝ (ambientSquash G) e)) e :=
    ((contDiff_ambientSquash hG).differentiable (by simp) e).hasFDerivAt.snd
  exact DFunLike.congr_fun (h.unique hasFDerivAt_snd) v

private theorem fderiv_ambientSquash_vertical (hG : ContDiff ℝ ∞ G) (e : Ambient r d l)
    (a : Fin r → ℝ) (b : Fin d → ℝ) :
    fderiv ℝ (ambientSquash G) e (a, b, 0) = (squashWeightVec (G e.2.2) e.1 a, b, 0) := by
  refine Prod.ext (funext fun i => ?_) (fderiv_ambientSquash_snd hG e (a, b, 0))
  let v : Ambient r d l := (a, b, 0)
  let π : Ambient r d l →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ) _)
  have hline : HasDerivAt (fun x : ℝ => e + x • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add e
  have h1 : HasDerivAt (fun x : ℝ => π (ambientSquash G (e + x • v)))
      (π (fderiv ℝ (ambientSquash G) e v)) 0 := by
    have h : HasFDerivAt (fun y => π (ambientSquash G y))
        (π.comp (fderiv ℝ (ambientSquash G) e)) e :=
      π.hasFDerivAt.comp e
        ((contDiff_ambientSquash hG).differentiable (by simp) e).hasFDerivAt
    exact h.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hfun : (fun x : ℝ => π (ambientSquash G (e + x • v))) =
      fun x : ℝ => squashLine (G e.2.2) (e.1 i + x * a i) := by
    funext x
    simp [π, v, ambientSquash, squashVec]
  rw [hfun] at h1
  have h2 : HasDerivAt (fun x : ℝ => squashLine (G e.2.2) (e.1 i + x * a i))
      (squashWeight (G e.2.2) (e.1 i) * a i) 0 := by
    refine (hasDerivAt_squashLine (G e.2.2) (e.1 i)).comp_of_eq 0 ?_ (by simp)
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a i)).const_add (e.1 i)
  exact h1.unique h2

variable {t : ExtSimplex l → ℝ}

private theorem ambientSquash_toAmbient (hGt : ∀ s : ExtSimplex l, G s.1 = t s)
    (x : Total r d l) : ambientSquash G x.toAmbient = (x.squash t).toAmbient := by
  simp [ambientSquash, Total.squash, Total.toAmbient, hGt]

private theorem image_ambientSquash (hGt : ∀ s : ExtSimplex l, G s.1 = t s)
    (M : Set (Total r d l)) :
    Total.toAmbient '' (Total.squash t '' M) = ambientSquash G '' (Total.toAmbient '' M) := by
  simp only [Set.image_image, ambientSquash_toAmbient hGt]

private theorem eventually_mem_image (hG : ContDiff ℝ ∞ G) {N : Set (Ambient r d l)}
    {e : Ambient r d l} : ∀ W ∈ 𝓝 e, ∀ᶠ y in 𝓝 (ambientSquash G e),
      y ∈ ambientSquash G '' N → y ∈ ambientSquash G '' (N ∩ W) := by
  intro W hW
  have h : Tendsto (ambientUnsquash G) (𝓝 (ambientSquash G e)) (𝓝 e) := by
    simpa only [ambientUnsquash_squash] using (contDiffAt_ambientUnsquash hG e).continuousAt.tendsto
  filter_upwards [h hW] with y hy
  rintro ⟨z, hz, rfl⟩
  rw [Set.mem_preimage, ambientUnsquash_squash] at hy
  exact ⟨z, ⟨hz, hy⟩, rfl⟩

end Ambient

variable {t : ExtSimplex l → ℝ}

/-- Squashing keeps submersivity along every linear map of the box and simplex coordinates. -/
theorem isSubmersiveOnAt_squash (ht : ExtSimplex.IsSmooth t) {c : ℕ} {M : Set (Total r d l)}
    {V : Type*} [AddCommGroup V] [Module ℝ V] {p : Ambient r d l →ₗ[ℝ] V}
    (hp : ∀ e e' : Ambient r d l, e.2 = e'.2 → p e = p e') {T : Submodule ℝ V} {x : Total r d l}
    (h : IsSubmersiveOnAt c (Total.toAmbient '' M) p T x.toAmbient) :
    IsSubmersiveOnAt c (Total.toAmbient '' (Total.squash t '' M)) p T
      (x.squash t).toAmbient := by
  obtain ⟨G, hG, hGt⟩ := ht
  rw [image_ambientSquash hGt, ← ambientSquash_toAmbient hGt]
  exact h.image (contDiff_ambientSquash hG) (fderiv_ambientSquash_injective hG _)
    (Eventually.of_forall fun z hz => Set.mem_image_of_mem _ hz) (eventually_mem_image hG)
    fun e => hp _ _ (fderiv_ambientSquash_snd hG _ e)

/-- The submersion onto the simplex is kept. -/
theorem isSubmersiveOnAt_squash_simplexProj (ht : ExtSimplex.IsSmooth t) {c : ℕ}
    {M : Set (Total r d l)} {T : Submodule ℝ (Fin (l + 1) → ℝ)} {x : Total r d l}
    (h : IsSubmersiveOnAt c (Total.toAmbient '' M) (simplexProj r d l) T x.toAmbient) :
    IsSubmersiveOnAt c (Total.toAmbient '' (Total.squash t '' M)) (simplexProj r d l) T
      (x.squash t).toAmbient :=
  isSubmersiveOnAt_squash ht (fun _ _ he => congrArg Prod.snd he) h

/-- Submersivity of the projections used for the cuts is kept. -/
theorem isSubmersiveOnAt_squash_cutProj (ht : ExtSimplex.IsSmooth t) {c : ℕ}
    {M : Set (Total r d l)} {i : Fin d}
    {T : Submodule ℝ (({j : Fin d // i ≤ j} → ℝ) × (Fin (l + 1) → ℝ))} {x : Total r d l}
    (h : IsSubmersiveOnAt c (Total.toAmbient '' M) (cutProj r d l i) T x.toAmbient) :
    IsSubmersiveOnAt c (Total.toAmbient '' (Total.squash t '' M)) (cutProj r d l i) T
      (x.squash t).toAmbient :=
  isSubmersiveOnAt_squash ht
    (fun e e' he => by simp only [cutProj, LinearMap.coe_mk, AddHom.coe_mk, he]) h

/-- The derivative on vertical vectors is injective. -/
theorem squashVertical_injective (t : ExtSimplex l → ℝ) (x : Total r d l) :
    Function.Injective (squashVertical t x) := fun _ _ h =>
  Prod.ext (squashWeightVec_injective _ _ (congrArg Prod.fst h)) (congrArg Prod.snd h :)

/-- The vertical tangent spaces of a squashed family are the images of those of the family. -/
theorem verticalSpace_squash (ht : ExtSimplex.IsSmooth t) {M : Set (Total r d l)}
    {x : Total r d l} (hx : x ∈ M) {c : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p : Ambient r d l →ₗ[ℝ] V} {T : Submodule ℝ V}
    (h : IsSubmersiveOnAt c (Total.toAmbient '' M) p T x.toAmbient) :
    verticalSpace (Total.squash t '' M) (x.squash t) =
      (verticalSpace M x).map (squashVertical t x) := by
  obtain ⟨G, hG, hGt⟩ := ht
  obtain ⟨-, c', F, -, hF, -, -⟩ := h
  have htan := tangentSpace_image hF (Set.mem_image_of_mem _ hx)
    (contDiff_ambientSquash (r := r) (d := d) hG) (fderiv_ambientSquash_injective hG _)
    (M' := ambientSquash G '' (Total.toAmbient '' M))
    (Eventually.of_forall fun z hz => Set.mem_image_of_mem _ hz) (eventually_mem_image hG)
  have hvert : ∀ u : (Fin r → ℝ) × (Fin d → ℝ),
      fderiv ℝ (ambientSquash G) x.toAmbient (u.1, u.2, 0) =
        ((squashVertical t x u).1, (squashVertical t x u).2, 0) := fun u => by
    rw [fderiv_ambientSquash_vertical hG]
    simp [squashVertical, Total.toAmbient, hGt]
  unfold verticalSpace
  rw [image_ambientSquash hGt, ← ambientSquash_toAmbient hGt, htan]
  ext u
  constructor
  · rintro ⟨v, hv, hvu⟩
    have hv0 : v.2.2 = 0 := by
      have := congrArg (fun w : Ambient r d l => w.2.2) hvu
      change (fderiv ℝ (ambientSquash G) x.toAmbient v).2.2 = 0 at this
      rwa [fderiv_ambientSquash_snd hG] at this
    have hv' : v = (v.1, v.2.1, 0) := Prod.ext rfl (Prod.ext rfl hv0)
    refine ⟨(v.1, v.2.1), ?_, ?_⟩
    · change (v.1, v.2.1, 0) ∈ tangentSpace _ _
      exact hv' ▸ hv
    · have hvu' := hvu
      rw [hv'] at hvu'
      exact Prod.ext
        (congrArg Prod.fst ((hvert (v.1, v.2.1)).symm.trans hvu') :)
        (congrArg (fun w : Ambient r d l => w.2.1) ((hvert (v.1, v.2.1)).symm.trans hvu') :)
  · rintro ⟨u', hu', rfl⟩
    exact ⟨(u'.1, u'.2, 0), hu', hvert u'⟩

/-- Squashing keeps compactness over a compact set. -/
theorem isCompact_squash_inter (ht : Continuous t) (M : Set (Total r d l))
    {K : Set ((Fin d → ℝ) × ExtSimplex l)} (h : IsCompact (M ∩ Prod.snd ⁻¹' K)) :
    IsCompact (Total.squash t '' M ∩ Prod.snd ⁻¹' K) := by
  have : Total.squash t '' M ∩ Prod.snd ⁻¹' K = Total.squash t '' (M ∩ Prod.snd ⁻¹' K) := by
    exact (Set.image_inter_preimage (Total.squash t) M (Prod.snd ⁻¹' K)).symm
  rw [this]
  exact h.image (Total.continuous_squash ht)

/-- The image of a family proper over an open set of box and simplex coordinates is closed over
this set. -/
theorem mem_squash_of_mem_closure (ht : Continuous t) {M : Set (Total r d l)}
    {B : Set ((Fin d → ℝ) × ExtSimplex l)} (hB : IsOpen B)
    (hproper : ∀ K, K ⊆ B → IsCompact K → IsCompact (M ∩ Prod.snd ⁻¹' K))
    {x : Total r d l} (hx : x ∈ closure (Total.squash t '' M)) (hxB : x.2 ∈ B) :
    x ∈ Total.squash t '' M := by
  have : LocallyCompactSpace (ExtSimplex l) :=
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const).locallyCompactSpace
  obtain ⟨K, hK, hKB, hKc⟩ := local_compact_nhds (hB.mem_nhds hxB)
  have h1 : x ∈ closure (Total.squash t '' M ∩ Prod.snd ⁻¹' K) :=
    mem_closure_iff_nhds.2 fun U hU => by
      obtain ⟨y, ⟨hyU, hyK⟩, hyM⟩ := mem_closure_iff_nhds.1 hx _
        (inter_mem hU (continuous_snd.continuousAt.preimage_mem_nhds hK))
      exact ⟨y, hyU, hyM, hyK⟩
  rw [(isCompact_squash_inter ht M (hproper K hKB hKc)).isClosed.closure_eq] at h1
  exact h1.1

/-- A bounded image stays bounded under squashing. -/
theorem isBounded_squash (t : ExtSimplex l → ℝ) {M : Set (Total r d l)}
    (h : Bornology.IsBounded (Prod.fst '' M)) :
    Bornology.IsBounded (Prod.fst '' (Total.squash t '' M)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
  refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
  rintro v ⟨y, ⟨x, hx, rfl⟩, rfl⟩
  exact (norm_squashVec_le _ _).trans (hC _ (Set.mem_image_of_mem _ hx))

/-- The members stay bounded under squashing. -/
theorem isBounded_squash_member (t : ExtSimplex l → ℝ) {M : Set (Total r d l)} (s : ExtSimplex l)
    (h : Bornology.IsBounded (Prod.fst '' (M ∩ {x | x.2.2 = s}))) :
    Bornology.IsBounded (Prod.fst '' (Total.squash t '' M ∩ {x | x.2.2 = s})) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
  refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
  rintro v ⟨y, ⟨⟨x, hx, rfl⟩, hs⟩, rfl⟩
  exact (norm_squashVec_le _ _).trans (hC _ ⟨x, ⟨hx, hs⟩, rfl⟩)

/-- With parameter one the squashed family lies in the cube of radius one. -/
theorem isBounded_squash_one (M : Set (Total r d l)) :
    Bornology.IsBounded (Prod.fst '' (Total.squash (fun _ => 1) '' M)) := by
  refine isBounded_iff_forall_norm_le.2 ⟨1, ?_⟩
  rintro v ⟨y, ⟨x, -, rfl⟩, rfl⟩
  exact norm_squashVec_one_le _

/-- The vertical vector of the original family under a vertical vector of its squashing. -/
private noncomputable def unsquashBundle (t : ExtSimplex l → ℝ)
    (q : Total r d l × ((Fin r → ℝ) × (Fin d → ℝ))) :
    Total r d l × ((Fin r → ℝ) × (Fin d → ℝ)) :=
  (q.1.unsquash t,
    (fun i => q.2.1 i / squashWeight (t q.1.2.2) ((q.1.unsquash t).1 i), q.2.2))

private theorem unsquashBundle_squash (t : ExtSimplex l → ℝ) (x : Total r d l)
    (u : (Fin r → ℝ) × (Fin d → ℝ)) :
    unsquashBundle t (x.squash t, squashVertical t x u) = (x, u) := by
  refine Prod.ext (Total.unsquash_squash t x) (Prod.ext (funext fun i => ?_) rfl)
  simp only [unsquashBundle, Total.unsquash_squash, squashVertical, squashWeightVec,
    LinearMap.coe_mk, AddHom.coe_mk, Total.squash_snd]
  field_simp [(squashWeight_pos (t x.2.2) (x.1 i)).ne']

/-- The vertical tangent bundle of a family is homeomorphic to that of its squashing, by the
squashing and its derivative on vertical vectors. -/
noncomputable def squashBundleHomeomorph (ht : ExtSimplex.IsSmooth t) (M : Set (Total r d l))
    (hsub : ∀ x ∈ M, ∃ c : ℕ, IsSubmersiveOnAt c (Total.toAmbient '' M) (simplexProj r d l)
      (simplexDirection l) x.toAmbient) :
    verticalBundle M ≃ₜ verticalBundle (Total.squash t '' M) where
  toFun q := ⟨(q.1.1.squash t, squashVertical t q.1.1 q.1.2),
    Set.mem_image_of_mem _ q.2.1, by
      obtain ⟨c, hc⟩ := hsub _ q.2.1
      rw [verticalSpace_squash ht q.2.1 hc]
      exact Submodule.mem_map_of_mem q.2.2⟩
  invFun q := ⟨unsquashBundle t q.1, by
    obtain ⟨⟨y, w⟩, hy, hw⟩ := q
    obtain ⟨x, hx, hxy⟩ := hy
    change Total.squash t x = y at hxy
    subst hxy
    obtain ⟨c, hc⟩ := hsub _ hx
    rw [verticalSpace_squash ht hx hc] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [unsquashBundle_squash]
    exact ⟨hx, hu⟩⟩
  left_inv q := Subtype.ext (unsquashBundle_squash t q.1.1 q.1.2)
  right_inv q := by
    obtain ⟨⟨y, w⟩, hy, hw⟩ := q
    obtain ⟨x, hx, hxy⟩ := hy
    change Total.squash t x = y at hxy
    subst hxy
    obtain ⟨c, hc⟩ := hsub _ hx
    obtain ⟨u, hu, rfl⟩ := verticalSpace_squash ht hx hc ▸ hw
    refine Subtype.ext ?_
    simp [unsquashBundle_squash]
  continuous_toFun := by
    have htc : Continuous t := continuous_of_isSmooth' ht
    refine Continuous.subtype_mk (((Total.continuous_squash htc).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
        (Continuous.prodMk (continuous_pi fun i => ?_)
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))) _
    exact (continuous_squashWeight.comp
      ((htc.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_fst.comp continuous_subtype_val)))).prodMk
          ((continuous_apply i).comp (continuous_fst.comp (continuous_fst.comp
            continuous_subtype_val))))).mul
      ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
  continuous_invFun := by
    have htc : Continuous t := continuous_of_isSmooth' ht
    have h1 : Continuous fun q : verticalBundle (Total.squash t '' M) => q.1.1.unsquash t := by
      refine continuous_iff_continuousAt.2 fun q => ?_
      obtain ⟨x, -, hx⟩ := q.2.1
      exact ((Total.continuousAt_unsquash htc x).comp_of_eq
        (continuous_fst.comp continuous_subtype_val).continuousAt hx.symm :)
    refine Continuous.subtype_mk (h1.prodMk (Continuous.prodMk (continuous_pi fun i => ?_)
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))) _
    refine ((continuous_apply i).comp (continuous_fst.comp
      (continuous_snd.comp continuous_subtype_val))).div (continuous_squashWeight.comp
        ((htc.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_fst.comp continuous_subtype_val)))).prodMk
            ((continuous_apply i).comp (continuous_fst.comp h1)))) fun q => ?_
    exact (squashWeight_pos _ _).ne'

end HigherBord
