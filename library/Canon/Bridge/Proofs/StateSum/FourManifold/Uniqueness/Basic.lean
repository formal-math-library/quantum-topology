import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Complexes of class `C¹` in a space with charts

For the uniqueness of triangulations of class `C¹` only two properties of the map of a complex
matter on each face: in a chart it is strictly differentiable within the face, and this differential
is injective on the directions of the face. The dimension of the manifold plays no part, and the
manifold is given by any family of charts with strictly differentiable changes.

## Main definitions

* `Canon.StrictWithin`: strict differentiability within a set.
* `Canon.IsC1Atlas`: charts with strictly differentiable changes of charts.
* `Canon.IsC1Complex`: a finite complex with such a map.
-/

open Set Filter Geometry Metric
open scoped Topology NNReal

namespace Canon

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The map `u` has the strict differential `A` at `x` within `S`. -/
def StrictWithin (u : E → F) (A : E →L[ℝ] F) (S : Set E) (x : E) : Prop :=
  HasFDerivAtFilter u A (𝓝[S] x ×ˢ 𝓝[S] x)

namespace StrictWithin

variable {u v : E → F} {A B : E →L[ℝ] F} {S S' : Set E} {x : E}

/-- Near the point, increments within the set are those of the differential up to a small multiple
of the distance. -/
theorem approx (h : StrictWithin u A S x) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ a ∈ S ∩ ball x r, ∀ b ∈ S ∩ ball x r,
      ‖u a - u b - A (a - b)‖ ≤ η * ‖a - b‖ := by
  have h' := h.isLittleO.def hη
  obtain ⟨t, ht, htt⟩ := mem_prod_self_iff.1 h'
  obtain ⟨r, hr, hrt⟩ := mem_nhdsWithin_iff.1 ht
  exact ⟨r, hr, fun a ha b hb => htt (mk_mem_prod (hrt ⟨ha.2, ha.1⟩) (hrt ⟨hb.2, hb.1⟩))⟩

/-- The estimate on small balls gives strict differentiability. -/
theorem of_approx (h : ∀ η : ℝ, 0 < η → ∃ r > 0, ∀ a ∈ S ∩ ball x r, ∀ b ∈ S ∩ ball x r,
    ‖u a - u b - A (a - b)‖ ≤ η * ‖a - b‖) : StrictWithin u A S x := by
  refine HasFDerivAtFilter.of_isLittleO (Asymptotics.isLittleO_iff.2 fun η hη => ?_)
  obtain ⟨r, hr, hrS⟩ := h η hη
  have hm : S ∩ ball x r ∈ 𝓝[S] x := inter_mem_nhdsWithin S (ball_mem_nhds x hr)
  filter_upwards [prod_mem_prod hm hm] with p hp
  exact hrS _ hp.1 _ hp.2

/-- Strict differentiability passes to smaller sets. -/
theorem mono (h : StrictWithin u A S x) (hS : S' ⊆ S) : StrictWithin u A S' x :=
  HasFDerivAtFilter.mono h (prod_mono (nhdsWithin_mono x hS) (nhdsWithin_mono x hS))

/-- Maps which agree near the point within the set share strict differentials. -/
theorem congr_of_eqOn (h : StrictWithin u A S x) {U : Set E} (hU : U ∈ 𝓝[S] x)
    (he : EqOn v u U) : StrictWithin v A S x :=
  HasFDerivAtFilter.congr_of_eventuallyEq h <| eventually_of_mem (prod_mem_prod hU hU)
    fun _ hp => Prod.ext (he hp.1) (he hp.2)

/-- A strictly differentiable map is continuous within the set. -/
theorem continuousWithinAt (h : StrictWithin u A S x) (hx : x ∈ S) :
    ContinuousWithinAt u S x := by
  have h' : HasFDerivWithinAt u A S x := by
    refine HasFDerivAtFilter.mono h (prod_mono le_rfl ?_)
    exact pure_le_nhdsWithin hx
  exact h'.continuousWithinAt

/-- Strict differentials add. -/
theorem add (hu : StrictWithin u A S x) (hv : StrictWithin v B S x) :
    StrictWithin (fun y => u y + v y) (A + B) S x :=
  HasFDerivAtFilter.add hu hv

/-- Strict differentials subtract. -/
theorem sub (hu : StrictWithin u A S x) (hv : StrictWithin v B S x) :
    StrictWithin (fun y => u y - v y) (A - B) S x :=
  HasFDerivAtFilter.sub hu hv

/-- An affine map is strictly differentiable everywhere. -/
theorem of_affine (a : E →ᴬ[ℝ] F) (S : Set E) (x : E) :
    StrictWithin a a.contLinear S x :=
  of_approx fun η hη => ⟨1, one_pos, fun p _ q _ => by
    have h := a.contLinear_map_vsub p q
    simp only [vsub_eq_sub] at h
    rw [← h, sub_self, norm_zero]
    positivity⟩

/-- A constant map has strict differential zero. -/
theorem const (c : F) (S : Set E) (x : E) :
    StrictWithin (fun _ => c) (0 : E →L[ℝ] F) S x :=
  hasFDerivAtFilter_const c _

/-- The chain rule with a map strictly differentiable at the image point. -/
theorem comp_strict {g : F → G} {B : F →L[ℝ] G} (h : StrictWithin u A S x) (hx : x ∈ S)
    (hg : HasStrictFDerivAt g B (u x)) : StrictWithin (fun y => g (u y)) (B.comp A) S x := by
  have hc := (h.continuousWithinAt hx).tendsto
  exact HasFDerivAtFilter.comp hg h
    ((hc.prodMap hc).mono_right (nhds_prod_eq (x := u x) (y := u x)).ge)

/-- The product of a real function and a map. -/
theorem smul {c : E → ℝ} {c' : E →L[ℝ] ℝ} (hc : StrictWithin c c' S x)
    (hu : StrictWithin u A S x) (hx : x ∈ S) :
    ∃ B, StrictWithin (fun y => c y • u y) B S x :=
  ⟨_, comp_strict (u := fun y => (c y, u y)) (HasFDerivAtFilter.prodMk hc hu) hx
    (isBoundedBilinearMap_smul.hasStrictFDerivAt (c x, u x))⟩

/-- A map of class `C¹` on a convex set is strictly differentiable within it. -/
theorem of_contDiffWithinAt (hS : Convex ℝ S) (hx : x ∈ S)
    (h : ContDiffWithinAt ℝ 1 u S x) :
    ∃ A, StrictWithin u A S x ∧ HasFDerivWithinAt u A S x := by
  obtain ⟨U, hU, -, f', hf', hf'c⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).1 (by simpa using h)
  rw [insert_eq_of_mem hx] at hU
  obtain ⟨ρ, hρ, hρU⟩ := mem_nhdsWithin_iff.1 hU
  have hxU : x ∈ U := hρU ⟨mem_ball_self hρ, hx⟩
  refine ⟨f' x, of_approx fun η hη => ?_, (hf' x hxU).mono_of_mem_nhdsWithin hU⟩
  obtain ⟨r, hr, hrU⟩ := continuousWithinAt_iff.1 hf'c.continuousWithinAt η hη
  have hcv : Convex ℝ (S ∩ ball x (min ρ r)) := hS.inter (convex_ball _ _)
  have hsub : S ∩ ball x (min ρ r) ⊆ U := fun z hz =>
    hρU ⟨ball_subset_ball (min_le_left _ _) hz.2, hz.1⟩
  refine ⟨min ρ r, lt_min hρ hr, fun a ha b hb => ?_⟩
  refine hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := f')
    (fun z hz => (hf' z (hsub hz)).mono hsub) (fun z hz => ?_) hb ha
  rw [← dist_eq_norm]
  exact (hrU (hsub hz) (mem_ball.1 (ball_subset_ball (min_le_right _ _) hz.2))).le

end StrictWithin

/-- A vector in the span of the directions of a finite set is a multiple of the difference of two
points of its hull. -/
theorem exists_smul_sub_of_mem_vectorSpan {s : Finset E} (hs : s.Nonempty) {w : E}
    (hw : w ∈ vectorSpan ℝ (s : Set E)) :
    ∃ (c : ℝ) (p q : E), p ∈ convexHull ℝ (s : Set E) ∧ q ∈ convexHull ℝ (s : Set E) ∧
      w = c • (p - q) := by
  set C := convexHull ℝ (s : Set E)
  have hC : Convex ℝ C := convex_convexHull ℝ _
  obtain ⟨v₀, hv₀⟩ := hs
  have hv₀C : v₀ ∈ C := subset_convexHull ℝ _ hv₀
  rw [vectorSpan_def] at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨p, hp, q, hq, rfl⟩ := hw
    exact ⟨1, p, q, subset_convexHull ℝ _ hp, subset_convexHull ℝ _ hq, (one_smul ℝ _).symm⟩
  | zero => exact ⟨0, v₀, v₀, hv₀C, hv₀C, by simp⟩
  | smul a w _ h =>
    obtain ⟨c, p, q, hp, hq, rfl⟩ := h
    exact ⟨a * c, p, q, hp, hq, by rw [mul_smul]⟩
  | add w₁ w₂ _ _ h₁ h₂ =>
    have key : ∀ w : E, (∃ (c : ℝ) (p q : E), p ∈ C ∧ q ∈ C ∧ w = c • (p - q)) →
        ∃ (c : ℝ) (p q : E), 0 ≤ c ∧ p ∈ C ∧ q ∈ C ∧ w = c • (p - q) := by
      rintro w ⟨c, p, q, hp, hq, rfl⟩
      rcases le_total 0 c with h | h
      · exact ⟨c, p, q, h, hp, hq, rfl⟩
      · exact ⟨-c, q, p, by linarith, hq, hp, by module⟩
    obtain ⟨a, p, q, ha, hp, hq, rfl⟩ := key w₁ h₁
    obtain ⟨b, p', q', hb, hp', hq', rfl⟩ := key w₂ h₂
    rcases (add_nonneg ha hb).eq_or_lt with h | h
    · have ha' : a = 0 := by linarith
      have hb' : b = 0 := by linarith
      exact ⟨0, v₀, v₀, hv₀C, hv₀C, by simp [ha', hb']⟩
    refine ⟨a + b, (a / (a + b)) • p + (b / (a + b)) • p', (a / (a + b)) • q + (b / (a + b)) • q',
      hC hp hp' (div_nonneg ha h.le) (div_nonneg hb h.le) (by field_simp),
      hC hq hq' (div_nonneg ha h.le) (div_nonneg hb h.le) (by field_simp), ?_⟩
    match_scalars <;> field_simp

/-- A strict differential bounded below near the point is injective on the directions of the
face. -/
theorem StrictWithin.eq_zero_of_antilipschitz {u : E → F} {A : E →L[ℝ] F} {s : Finset E} {x : E}
    (h : StrictWithin u A (convexHull ℝ (s : Set E)) x) (hx : x ∈ convexHull ℝ (s : Set E))
    {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 < r)
    (hanti : ∀ a ∈ convexHull ℝ (s : Set E) ∩ ball x r,
      ∀ b ∈ convexHull ℝ (s : Set E) ∩ ball x r, c * ‖a - b‖ ≤ ‖u a - u b‖)
    {w : E} (hw : w ∈ vectorSpan ℝ (s : Set E)) (h0 : A w = 0) : w = 0 := by
  have hne : s.Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hx⟩)
  obtain ⟨l, p, q, hp, hq, rfl⟩ := exists_smul_sub_of_mem_vectorSpan hne hw
  by_contra hne'
  obtain ⟨hl, hpq⟩ := smul_ne_zero_iff.1 hne'
  have hA : A (p - q) = 0 := by
    rw [map_smul] at h0
    exact (smul_eq_zero.1 h0).resolve_left hl
  obtain ⟨r₁, hr₁, happ⟩ := h.approx (half_pos hc)
  have hlim : ∀ z : E, Tendsto (fun ε : ℝ => x + ε • (z - x)) (𝓝[>] 0) (𝓝 x) := fun z => by
    have hc' : Continuous fun ε : ℝ => x + ε • (z - x) := by fun_prop
    simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hεpos, hε1⟩, ⟨⟨hp₁, hp₂⟩, hq₁, hq₂⟩⟩ :=
    (((eventually_mem_nhdsWithin (a := (0 : ℝ))).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (zero_lt_one (α := ℝ))))).and
      (((((hlim p).eventually (ball_mem_nhds x hr)).and
        ((hlim p).eventually (ball_mem_nhds x hr₁)))).and
        (((hlim q).eventually (ball_mem_nhds x hr)).and
          ((hlim q).eventually (ball_mem_nhds x hr₁))))).exists
  have hεI : ε ∈ Icc (0 : ℝ) 1 := ⟨(mem_Ioi.1 hεpos).le, hε1⟩
  have ha := (convex_convexHull ℝ (s : Set E)).add_smul_sub_mem hx hp hεI
  have hb := (convex_convexHull ℝ (s : Set E)).add_smul_sub_mem hx hq hεI
  have h1 := happ _ ⟨ha, hp₂⟩ _ ⟨hb, hq₂⟩
  have h2 := hanti _ ⟨ha, hp₁⟩ _ ⟨hb, hq₁⟩
  have hd : x + ε • (p - x) - (x + ε • (q - x)) = ε • (p - q) := by module
  rw [hd] at h1 h2
  rw [map_smul, hA, smul_zero, sub_zero] at h1
  have hpos : 0 < ‖ε • (p - q)‖ := norm_pos_iff.2 (smul_ne_zero (ne_of_gt hεpos) hpq)
  nlinarith

/-- Strict differentiability with injective differential along a face makes the map bounded below
near the point. -/
theorem StrictWithin.exists_antilipschitz {u : E → F} {A : E →L[ℝ] F} {s : Finset E} {x : E}
    (h : StrictWithin u A (convexHull ℝ (s : Set E)) x)
    (hA : ∀ w ∈ vectorSpan ℝ (s : Set E), A w = 0 → w = 0) :
    ∃ c > 0, ∃ r > 0, ∀ a ∈ convexHull ℝ (s : Set E) ∩ ball x r,
      ∀ b ∈ convexHull ℝ (s : Set E) ∩ ball x r, c * ‖a - b‖ ≤ ‖u a - u b‖ := by
  have : FiniteDimensional ℝ (vectorSpan ℝ (s : Set E)) :=
    finiteDimensional_vectorSpan_of_finite ℝ s.finite_toSet
  let A' := (A : E →ₗ[ℝ] F).comp (vectorSpan ℝ (s : Set E)).subtype
  have hker : LinearMap.ker A' = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun w hw => Subtype.ext (hA w w.2 hw)
  obtain ⟨K, hK, hK'⟩ := A'.exists_antilipschitzWith hker
  have hKr : (0 : ℝ) < K := hK
  obtain ⟨r, hr, happ⟩ := h.approx (η := ((2 : ℝ) * K)⁻¹) (by positivity)
  refine ⟨((2 : ℝ) * K)⁻¹, by positivity, r, hr, fun a ha b hb => ?_⟩
  have hab : a - b ∈ vectorSpan ℝ (s : Set E) := by
    rw [← vectorSpan_convexHull, ← vsub_eq_sub]
    exact vsub_mem_vectorSpan ℝ ha.1 hb.1
  have h1 : ‖a - b‖ ≤ K * ‖A (a - b)‖ := by
    simpa [A'] using hK'.le_mul_dist ⟨a - b, hab⟩ 0
  have h2 := happ a ha b hb
  have h3 : ‖A (a - b)‖ ≤ ‖u a - u b‖ + ‖u a - u b - A (a - b)‖ := norm_le_norm_add_norm_sub _ _
  have h4 : (K : ℝ)⁻¹ * ‖a - b‖ ≤ ‖A (a - b)‖ := by
    rw [inv_mul_le_iff₀ hKr]
    exact h1
  have h5 : (K : ℝ)⁻¹ = ((2 : ℝ) * K)⁻¹ + ((2 : ℝ) * K)⁻¹ := by field_simp; ring
  rw [h5, add_mul] at h4
  linarith

variable {M : Type*} [TopologicalSpace M]

/-- A family of charts with changes strictly differentiable and with injective differential. The
charts need not cover the space: those of the interior of a manifold with boundary will do. -/
structure IsC1Atlas (𝔄 : Set (OpenPartialHomeomorph M F)) : Prop where
  /-- The changes of charts are strictly differentiable, with injective differential. -/
  strict_change : ∀ φ ∈ 𝔄, ∀ ψ ∈ 𝔄, ∀ p ∈ φ.source, p ∈ ψ.source →
    ∃ B : F →L[ℝ] F, HasStrictFDerivAt (ψ ∘ φ.symm) B (φ p) ∧ Function.Injective B

/-- A finite complex mapped injectively and continuously into a space with charts, in each chart
strictly differentiably within each face and with injective differential along the face. -/
structure IsC1Complex (𝔄 : Set (OpenPartialHomeomorph M F)) (K : SimplicialComplex ℝ E)
    (h : E → M) : Prop where
  /-- The complex is finite. -/
  finite : K.faces.Finite
  /-- The map is injective on the space. -/
  injOn : InjOn h K.space
  /-- The map is continuous on the space. -/
  continuousOn : ContinuousOn h K.space
  /-- The map is regular on each face in each chart. -/
  strict : ∀ φ ∈ 𝔄, ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), h x ∈ φ.source →
    ∃ A : E →L[ℝ] F, StrictWithin (fun y => φ (h y)) A (convexHull ℝ (s : Set E)) x ∧
      ∀ w ∈ vectorSpan ℝ (s : Set E), A w = 0 → w = 0

namespace IsC1Complex

variable {𝔄 : Set (OpenPartialHomeomorph M F)} {K : SimplicialComplex ℝ E} {h : E → M}

/-- The space of a `C¹` complex is compact. -/
theorem isCompact_space (hh : IsC1Complex 𝔄 K h) : IsCompact K.space := by
  rw [SimplicialComplex.space]
  exact hh.finite.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- A finite subdivision of a `C¹` complex is one. -/
theorem of_isSubdivision {K' : SimplicialComplex ℝ E} (hh : IsC1Complex 𝔄 K h)
    (hfin : K'.faces.Finite) (hsub : IsSubdivision K' K) : IsC1Complex 𝔄 K' h where
  finite := hfin
  injOn := hsub.space_eq ▸ hh.injOn
  continuousOn := hsub.space_eq ▸ hh.continuousOn
  strict := fun φ hφ s hs x hx hxφ => by
    obtain ⟨t, ht, hst⟩ := hsub.exists_face s hs
    have hst' : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) :=
      convexHull_min hst (convex_convexHull ℝ _)
    obtain ⟨A, hA, hinj⟩ := hh.strict φ hφ t ht x (hst' hx) hxφ
    exact ⟨A, hA.mono hst', fun w hw => hinj w
      (vectorSpan_convexHull (t : Set E) ▸ vectorSpan_mono ℝ hst hw)⟩

/-- In a chart the map is bounded below near each point of a face. -/
theorem exists_antilipschitz (hh : IsC1Complex 𝔄 K h) {φ : OpenPartialHomeomorph M F}
    (hφ : φ ∈ 𝔄) {s : Finset E} (hs : s ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hxφ : h x ∈ φ.source) :
    ∃ c > 0, ∃ r > 0, ∀ a ∈ convexHull ℝ (s : Set E) ∩ ball x r,
      ∀ b ∈ convexHull ℝ (s : Set E) ∩ ball x r,
        c * ‖a - b‖ ≤ ‖φ (h a) - φ (h b)‖ := by
  obtain ⟨A, hA, hinj⟩ := hh.strict φ hφ s hs x hx hxφ
  exact hA.exists_antilipschitz hinj

/-- To see that a map is regular at a point it suffices to look in one chart about its value. -/
theorem strict_of_one (hat : IsC1Atlas 𝔄) {S : Set E} {s : Finset E} {x : E}
    (hx : x ∈ S) (hc : ContinuousWithinAt h S x)
    {φ : OpenPartialHomeomorph M F} (hφ : φ ∈ 𝔄) (hxφ : h x ∈ φ.source) {A : E →L[ℝ] F}
    (hA : StrictWithin (fun y => φ (h y)) A S x)
    (hinj : ∀ w ∈ vectorSpan ℝ (s : Set E), A w = 0 → w = 0) :
    ∀ ψ ∈ 𝔄, h x ∈ ψ.source → ∃ B : E →L[ℝ] F, StrictWithin (fun y => ψ (h y)) B S x ∧
      ∀ w ∈ vectorSpan ℝ (s : Set E), B w = 0 → w = 0 := by
  intro ψ hψ hxψ
  obtain ⟨B, hB, hBinj⟩ := hat.strict_change φ hφ ψ hψ (h x) hxφ hxψ
  refine ⟨B.comp A, (hA.comp_strict hx hB).congr_of_eqOn
    (hc.preimage_mem_nhdsWithin (φ.open_source.mem_nhds hxφ)) fun y hy => ?_,
    fun w hw h0 => hinj w hw (hBinj (h0.trans (map_zero B).symm))⟩
  simp only [Function.comp_apply, φ.left_inv hy]

end IsC1Complex

end Canon
