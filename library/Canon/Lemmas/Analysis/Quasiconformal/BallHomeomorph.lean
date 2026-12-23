import Canon.Lemmas.Analysis.Quasiconformal.Boundary
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Quasiconformal self-homeomorphisms of a ball

The results on quasiconformal embeddings restated for a self-homeomorphism of an open ball whose
images of small spheres have bounded eccentricity: it extends to a homeomorphism of the closed ball
in every dimension, and a homeomorphism of the boundary sphere that fits a homeomorphism of the
closed ball extending it has eccentricity bounded in terms of the dimension and the bound almost
everywhere.

## Main results

* `Quasiconformal.exists_homeomorph_closedBall`
* `Quasiconformal.exists_sphere_distortion`
-/

open Set Metric Filter MeasureTheory Module Function
open scoped Topology ENNReal NNReal

noncomputable section

namespace Quasiconformal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {c : E} {r : ℝ}

/-- Bounded eccentricity at a point of a map between subsets, in terms of equal radii. -/
def SphereDistortionAt {X : Type*} [PseudoMetricSpace X] (φ : X → X) (H : ℝ) (x : X) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y z : X, dist y x = r → dist z x = r →
    dist (φ y) (φ x) ≤ H * dist (φ z) (φ x)

/-- A self-homeomorphism of a ball, as a map of the space. -/
def ballMap (φ : ball c r ≃ₜ ball c r) : E → E :=
  open scoped Classical in fun x => if h : x ∈ ball c r then φ ⟨x, h⟩ else x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- On the ball the extended map is the homeomorphism. -/
theorem ballMap_apply (φ : ball c r ≃ₜ ball c r) (x : ball c r) : ballMap φ x = φ x := by
  simp [ballMap]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The ball is mapped onto itself. -/
theorem image_ballMap (φ : ball c r ≃ₜ ball c r) : ballMap φ '' ball c r = ball c r := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [show x = ((⟨x, hx⟩ : ball c r) : E) from rfl, ballMap_apply]
    exact (φ _).2
  · exact fun hw => ⟨φ.symm ⟨w, hw⟩, (φ.symm _).2, by rw [ballMap_apply, φ.apply_symm_apply]⟩

/-- A self-homeomorphism of a ball with bounded eccentricity is a quasiconformal embedding, and
eccentricity bounds carry over. -/
theorem isEmbeddingOn_ballMap (φ : ball c r ≃ₜ ball c r)
    (hφ : ∃ H, ∀ x, SphereDistortionAt φ H x) :
    IsEmbeddingOn (ballMap φ) (ball c r) ∧ ∀ (x : ball c r) (H : ℝ),
      SphereDistortionAt φ H x → DistortionAt (ballMap φ) H x := by
  have hres : (ball c r).domRestrict (ballMap φ) = fun x => (φ x : E) :=
    funext fun x => ballMap_apply φ x
  have hc : ContinuousOn (ballMap φ) (ball c r) := by
    rw [continuousOn_iff_continuous_domRestrict, hres]
    exact continuous_subtype_val.comp φ.continuous
  have hinj : InjOn (ballMap φ) (ball c r) := by
    rw [injOn_iff_injective, hres]
    exact Subtype.val_injective.comp φ.injective
  have hopen : ∀ V ⊆ ball c r, IsOpen V → IsOpen (ballMap φ '' V) := fun V hV hVo => by
    have : ballMap φ '' V = Subtype.val '' (φ '' (Subtype.val ⁻¹' V)) := by
      rw [image_image]
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hV hx⟩, hx, (ballMap_apply φ ⟨x, hV hx⟩).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, ballMap_apply φ x⟩
    rw [this]
    exact isOpen_ball.isOpenMap_subtype_val _ (φ.isOpenMap _ (hVo.preimage continuous_subtype_val))
  have hbdd : Bornology.IsBounded (ballMap φ '' ball c r) := by
    rw [image_ballMap]; exact isBounded_ball
  have hat : ∀ (x : ball c r) (H : ℝ), SphereDistortionAt φ H x →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y z : E, dist y x = s → dist z x = s →
        dist (ballMap φ y) (ballMap φ x) ≤ H * dist (ballMap φ z) (ballMap φ x) := fun x H h => by
    filter_upwards [h, eventually_closedBall_subset isOpen_ball x.2] with s hs hsub y z hy hz
    have hy' : y ∈ ball c r := hsub (mem_closedBall.2 hy.le)
    have hz' : z ∈ ball c r := hsub (mem_closedBall.2 hz.le)
    rw [show y = ((⟨y, hy'⟩ : ball c r) : E) from rfl, show z = ((⟨z, hz'⟩ : ball c r) : E) from rfl,
      ballMap_apply, ballMap_apply, ballMap_apply]
    exact hs _ _ hy hz
  obtain ⟨H, hH⟩ := hφ
  have hd : ∀ (x : ball c r) (H : ℝ), SphereDistortionAt φ H x →
      DistortionAt (ballMap φ) H x := fun x H h =>
    distortionAt_of_sphere isOpen_ball hc hinj hopen x.2 (hat x H h)
  exact ⟨⟨isOpen_ball, hc, hinj, hopen, hbdd, H, fun x hx => hd ⟨x, hx⟩ H (hH _)⟩, hd⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Maps of the closed ball that are inverse to each other give a homeomorphism of it. -/
theorem exists_homeomorph_of_inverse (φ : ball c r ≃ₜ ball c r) {F G : E → E}
    (hF : ContinuousOn F (closedBall c r)) (hG : ContinuousOn G (closedBall c r))
    (hFm : MapsTo F (closedBall c r) (closedBall c r))
    (hGm : MapsTo G (closedBall c r) (closedBall c r))
    (hGF : ∀ x ∈ closedBall c r, G (F x) = x) (hFG : ∀ x ∈ closedBall c r, F (G x) = x)
    (hFf : ∀ x : ball c r, F x = φ x) :
    ∃ Φ : closedBall c r ≃ₜ closedBall c r, ∀ x : ball c r,
      (Φ ⟨x, ball_subset_closedBall x.2⟩ : E) = φ x :=
  ⟨{ toFun := fun x => ⟨F x, hFm x.2⟩
     invFun := fun x => ⟨G x, hGm x.2⟩
     left_inv := fun x => Subtype.ext (hGF x x.2)
     right_inv := fun x => Subtype.ext (hFG x x.2)
     continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hF).subtype_mk _
     continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 hG).subtype_mk _ }, hFf⟩

/-- A homeomorphism of an open interval extends to the closed interval. -/
theorem exists_extension_Icc {a b : ℝ} (hab : a < b) {h : ℝ → ℝ} (hc : ContinuousOn h (Ioo a b))
    (hi : InjOn h (Ioo a b)) (him : h '' Ioo a b = Ioo a b) :
    ∃ Φ : Icc a b ≃ₜ Icc a b, ∀ x (hx : x ∈ Ioo a b),
      (Φ ⟨x, Ioo_subset_Icc_self hx⟩ : ℝ) = h x := by
  classical
  -- it is enough to treat an increasing map
  suffices hmain : ∀ k : ℝ → ℝ, StrictMonoOn k (Ioo a b) → k '' Ioo a b = Ioo a b →
      ∃ Φ : Icc a b ≃ₜ Icc a b, ∀ x (hx : x ∈ Ioo a b),
        (Φ ⟨x, Ioo_subset_Icc_self hx⟩ : ℝ) = k x by
    rcases ContinuousOn.strictMonoOn_of_injOn_Ioo hab hc hi with hm | ha
    · exact hmain h hm him
    · have hk : (fun x => a + b - h x) '' Ioo a b = Ioo a b := by
        rw [← image_image (fun y => a + b - y), him, image_const_sub_Ioo]
        ring_nf
      obtain ⟨Φ, hΦ⟩ := hmain _ (fun x hx y hy hxy => by linarith [ha hx hy hxy]) hk
      let σ : Icc a b ≃ₜ Icc a b :=
        { toFun := fun x => ⟨a + b - x, by constructor <;> linarith [x.2.1, x.2.2]⟩
          invFun := fun x => ⟨a + b - x, by constructor <;> linarith [x.2.1, x.2.2]⟩
          left_inv := fun x => Subtype.ext (by simp)
          right_inv := fun x => Subtype.ext (by simp)
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      refine ⟨Φ.trans σ, fun x hx => ?_⟩
      change a + b - (Φ ⟨x, _⟩ : ℝ) = h x
      rw [hΦ x hx]
      ring
  intro k hk hkim
  set K : ℝ → ℝ := fun x => if x ∈ Ioo a b then k x else x
  have hKin : ∀ {x}, x ∈ Ioo a b → K x = k x := fun hx => if_pos hx
  have hkm : ∀ {x}, x ∈ Ioo a b → k x ∈ Ioo a b := fun hx => hkim ▸ mem_image_of_mem k hx
  have hKm : MapsTo K (Icc a b) (Icc a b) := fun x hx => by
    by_cases h' : x ∈ Ioo a b
    · rw [hKin h']; exact Ioo_subset_Icc_self (hkm h')
    · rwa [show K x = x from if_neg h']
  have hmono : StrictMono (MapsTo.restrict K _ _ hKm) := fun x y hxy => by
    change K x < K y
    have hxy' : (x : ℝ) < y := hxy
    by_cases hx : (x : ℝ) ∈ Ioo a b <;> by_cases hy : (y : ℝ) ∈ Ioo a b
    · rw [hKin hx, hKin hy]; exact hk hx hy hxy'
    · rw [hKin hx, show K y = y from if_neg hy]
      linarith [(hkm hx).2, not_lt.1 fun h => hy ⟨hx.1.trans hxy', h⟩]
    · rw [hKin hy, show K x = x from if_neg hx]
      linarith [(hkm hy).1, not_lt.1 fun h => hx ⟨h, hxy'.trans hy.2⟩]
    · rwa [show K x = x from if_neg hx, show K y = y from if_neg hy]
  have hsurj : Surjective (MapsTo.restrict K _ _ hKm) := fun ⟨y, hy⟩ => by
    by_cases h' : y ∈ Ioo a b
    · obtain ⟨x, hx, rfl⟩ := hkim.symm ▸ h'
      exact ⟨⟨x, Ioo_subset_Icc_self hx⟩, Subtype.ext (hKin hx)⟩
    · exact ⟨⟨y, hy⟩, Subtype.ext (if_neg h')⟩
  exact ⟨(hmono.orderIsoOfSurjective _ hsurj).toHomeomorph, fun x hx => hKin hx⟩

/-- **A quasiconformal self-homeomorphism of a ball extends to the closed ball**, in every
dimension. -/
theorem exists_homeomorph_closedBall (hr : 0 < r) (φ : ball c r ≃ₜ ball c r)
    (hφ : ∃ H, ∀ x, SphereDistortionAt φ H x) :
    ∃ Φ : closedBall c r ≃ₜ closedBall c r, ∀ x : ball c r,
      (Φ ⟨x, ball_subset_closedBall x.2⟩ : E) = φ x := by
  borelize E
  rcases le_or_gt 2 (finrank ℝ E) with hn | hn
  · obtain ⟨hf, -⟩ := isEmbeddingOn_ballMap φ hφ
    obtain ⟨F, G, hF, hG, hFf, hFm, hGm, -, hGF, hFG⟩ :=
      hf.exists_extension_closedBall (Measure.addHaar : Measure E) hn hr (image_ballMap φ)
    exact exists_homeomorph_of_inverse φ hF hG hFm hGm hGF hFG
      fun x => by rw [hFf x.2, ballMap_apply]
  rcases (Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 hn)) with h0 | h1
  · have : Subsingleton E := finrank_zero_iff.1 h0
    exact ⟨Homeomorph.refl _, fun x => Subsingleton.elim _ _⟩
  -- dimension one: an interval
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hspan : ∀ x : E, ∃ t : ℝ, c + t • e = x := fun x => by
    obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one h1
      (norm_ne_zero_iff.1 (he.trans_ne one_ne_zero)) (x - c)
    exact ⟨t, by rw [ht]; abel⟩
  set ι : ℝ → E := fun t => c + t • e
  have hι : Isometry ι := Isometry.of_dist_eq fun s t => by
    simp [ι, dist_eq_norm, ← sub_smul, norm_smul, he]
  set π : E → ℝ := fun x => (hspan x).choose
  have hιπ : ∀ x, ι (π x) = x := fun x => (hspan x).choose_spec
  have hπι : ∀ t, π (ι t) = t := fun t => hι.injective (hιπ _)
  have hπ : Continuous π :=
    (Isometry.of_dist_eq fun x y => by rw [← hι.dist_eq, hιπ, hιπ] : Isometry π).continuous
  have hmem : ∀ t, (ι t ∈ ball c r ↔ t ∈ Ioo (-r) r) ∧ (ι t ∈ closedBall c r ↔ t ∈ Icc (-r) r) :=
    fun t => by
      simp [ι, dist_eq_norm, norm_smul, he, abs_lt, abs_le]
  set k : ℝ → ℝ := fun t => π (ballMap φ (ι t))
  obtain ⟨hf, -⟩ := isEmbeddingOn_ballMap φ hφ
  obtain ⟨Ψ, hΨ⟩ := exists_extension_Icc (show -r < r by linarith) (h := k)
    (hπ.comp_continuousOn (hf.continuousOn.comp hι.continuous.continuousOn fun t ht =>
      (hmem t).1.2 ht))
    (fun s hs t ht h => hι.injective (hf.injOn ((hmem s).1.2 hs) ((hmem t).1.2 ht)
      (by rw [← hιπ (ballMap φ (ι s)), ← hιπ (ballMap φ (ι t))]; exact congrArg ι h)))
    (by
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine (hmem _).1.1 ?_
        rw [hιπ, ← image_ballMap φ]
        exact mem_image_of_mem _ ((hmem s).1.2 hs)
      · intro ht
        obtain ⟨x, hx, hxe⟩ := (image_ballMap φ).symm ▸ (hmem t).1.2 ht
        exact ⟨π x, (hmem _).1.1 (by rwa [hιπ]), by simp only [k, hιπ, hxe, hπι]⟩)
  let e' : Icc (-r) r ≃ₜ closedBall c r :=
    { toFun := fun t => ⟨ι t, (hmem t).2.2 t.2⟩
      invFun := fun x => ⟨π x, (hmem _).2.1 (by rw [hιπ]; exact x.2)⟩
      left_inv := fun t => Subtype.ext (hπι t)
      right_inv := fun x => Subtype.ext (hιπ x)
      continuous_toFun := (hι.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hπ.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨e'.symm.trans (Ψ.trans e'), fun x => ?_⟩
  have hx : π x ∈ Ioo (-r) r := (hmem _).1.1 (by rw [hιπ]; exact x.2)
  change ι (Ψ ⟨π x, _⟩ : ℝ) = _
  rw [hΨ _ hx]
  simp only [k, hιπ, ballMap_apply]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

include μ in
/-- **The boundary map of a quasiconformal self-map of a ball is quasiconformal**, with a bound
that depends only on the dimension and the bound almost everywhere in the ball. -/
theorem exists_sphere_distortion (hn : 2 ≤ finrank ℝ E) (K : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (c : E) (r : ℝ) (φ : ball c r ≃ₜ ball c r)
      (Φ : closedBall c r ≃ₜ closedBall c r) (ψ : sphere c r ≃ₜ sphere c r),
      (∀ x : ball c r, (Φ ⟨x, ball_subset_closedBall x.2⟩ : E) = φ x) →
      (∀ x : sphere c r, (Φ ⟨x, sphere_subset_closedBall x.2⟩ : E) = ψ x) →
      (∃ H', ∀ x, SphereDistortionAt φ H' x) →
      (∀ᵐ x ∂μ, ∀ hx : x ∈ ball c r, SphereDistortionAt φ K ⟨x, hx⟩) →
      ∀ x, SphereDistortionAt ψ H x := by
  obtain ⟨H, hH, hb⟩ := exists_boundary_distortion μ hn K
  refine ⟨H, hH, fun c r φ Φ ψ hΦφ hΦψ hφ hK x₀ => ?_⟩
  obtain ⟨hf, hfd⟩ := isEmbeddingOn_ballMap φ hφ
  classical
  set F : E → E := fun x => if h : x ∈ closedBall c r then Φ ⟨x, h⟩ else x
  set G : E → E := fun x => if h : x ∈ closedBall c r then Φ.symm ⟨x, h⟩ else x
  have hFe : ∀ x : closedBall c r, F x = Φ x := fun x => dif_pos x.2
  have hGe : ∀ x : closedBall c r, G x = Φ.symm x := fun x => dif_pos x.2
  have hF : ContinuousOn F (closedBall c r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp Φ.continuous).congr fun x => (hFe x).symm
  have hG : ContinuousOn G (closedBall c r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp Φ.symm.continuous).congr fun x => (hGe x).symm
  have hFs : ∀ x : sphere c r, F x = ψ x := fun x => (hFe ⟨x, _⟩).trans (hΦψ x)
  filter_upwards [hb hf (hK.mono fun x h hx => hfd ⟨x, hx⟩ K (h hx)) (image_ballMap φ) hF hG
    (fun x hx => (hFe ⟨x, ball_subset_closedBall hx⟩).trans
      ((hΦφ ⟨x, hx⟩).trans (ballMap_apply φ ⟨x, hx⟩).symm))
    (fun x hx => (hGe ⟨x, hx⟩).symm ▸ (Φ.symm _).2)
    (fun x hx => (hFs ⟨x, hx⟩).symm ▸ (ψ _).2)
    (fun x hx => by rw [hFe ⟨x, hx⟩, hGe, Φ.symm_apply_apply])
    (fun x hx => by rw [hGe ⟨x, hx⟩, hFe, Φ.apply_symm_apply]) x₀ x₀.2] with s hs y z hy hz
  have := hs y z y.2 z.2 hy hz
  rwa [hFs, hFs, hFs] at this

end Quasiconformal
