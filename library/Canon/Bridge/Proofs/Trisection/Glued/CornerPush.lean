/-
Pushing a set with a corner off its thickened faces.
-/
import Canon.Lemmas.Manifold.AmbientFlow
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Trisection.Proofs.Glued.CollarPush
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pushing a set with a corner off its thickened faces

The set `P` of a compact manifold has a corner along the axis of a tube `S × W`, in which it is a
quadrant of the plane `W`.  Its two faces outside the tube are thickened by the interval `[-1, 1]`,
and the thickened faces meet the tube in the strips along two sides of a quadrilateral at the
corner.  A diffeomorphism of the manifold carries `P` onto what is left without the quadrilateral
and the thickened faces.  Near the corner it is a translation.

## Main definitions and results

* `Manifold.IsThickCorner`: the corner with thickened faces.
* `Manifold.IsThickCorner.exists_push`: the diffeomorphism.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section LocalField

variable {E F H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F G} {X N : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace H X]
  [IsManifold I ∞ X] [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] {h : N → X}
  {K : Set N}

/-- The image of a smooth field under a map which is injective and a local diffeomorphism on a
compact set is smooth near each point. -/
theorem exists_field_of_injOn (hK : IsCompact K) (hl : IsLocalDiffeomorphOn J I ∞ h K)
    (hi : InjOn h K) {u : N → F}
    (hu : ContMDiff J J.tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle J N)) {k : N} (hk : k ∈ K) :
    ∃ O ∈ 𝓝 (h k), ∃ V : X → E,
      ContMDiffOn I I.tangent ∞ (fun q => (⟨q, V q⟩ : TangentBundle I X)) O ∧
        ∀ y ∈ K, h y ∈ O → V (h y) = mfderiv J I h y (u y) := by
  obtain ⟨Ψ, hkΨ, hΨ⟩ := hl ⟨k, hk⟩
  have hc : IsClosed (h '' (K \ Ψ.source)) := ((hK.diff Ψ.open_source).image_of_continuousOn
    fun y hy => (hl ⟨y, hy.1⟩).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  refine ⟨Ψ.target ∩ (h '' (K \ Ψ.source))ᶜ, inter_mem (Ψ.open_target.mem_nhds ?_)
    (hc.isOpen_compl.mem_nhds ?_), fun q => mfderiv J I Ψ (Ψ.symm q) (u (Ψ.symm q)), ?_,
    fun y hy hyO => ?_⟩
  · exact hΨ hkΨ ▸ Ψ.map_source hkΨ
  · rintro ⟨y, ⟨hy, hyΨ⟩, e⟩
    exact hyΨ (hi hy hk e ▸ hkΨ)
  · have h1 := Ψ.contMDiffOn_toFun.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
      Ψ.open_source.uniqueMDiffOn
    refine ((h1.comp hu.contMDiffOn fun y hy => hy).comp (Ψ.symm.contMDiffOn_toFun.mono
      inter_subset_left) fun q hq => Ψ.map_target hq.1).congr fun q hq => ?_
    simp only [comp_apply, tangentMapWithin]
    refine Bundle.TotalSpace.ext (Ψ.right_inv hq.1).symm (heq_of_eq ?_)
    exact (congrArg (fun L : F →L[ℝ] E => L (u (Ψ.symm q)))
      (mfderivWithin_of_isOpen Ψ.open_source (Ψ.map_target hq.1))).symm
  · have hyΨ : y ∈ Ψ.source := by_contra fun hn => hyO.2 ⟨y, ⟨hy, hn⟩, rfl⟩
    have e : Ψ.symm (h y) = y := by rw [hΨ hyΨ]; exact Ψ.left_inv hyΨ
    have e' : mfderiv J I h y = mfderiv J I Ψ y :=
      (hΨ.eventuallyEq_of_mem (Ψ.open_source.mem_nhds hyΨ)).mfderiv_eq
    show mfderiv J I Ψ (Ψ.symm (h y)) (u (Ψ.symm (h y))) = _
    rw [e, e']
    rfl

end LocalField

section Corner

variable {ES HS EY HY W E HX S Y X : Type*}
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS] {JS : ModelWithCorners ℝ ES HS}
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY] {JY : ModelWithCorners ℝ EY HY}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HX]
  {I : ModelWithCorners ℝ E HX}
  [TopologicalSpace S] [ChartedSpace HS S] [TopologicalSpace Y] [ChartedSpace HY Y]
  [TopologicalSpace X] [ChartedSpace HX X]

/-- The constant fields along the second factor of a product with a vector space are smooth. -/
theorem contMDiff_constField [IsManifold JS ∞ S] (a : W) :
    ContMDiff (JS.prod 𝓘(ℝ, W)) (JS.prod 𝓘(ℝ, W)).tangent ∞ fun q : S × W =>
      (⟨q, ((0 : ES), a)⟩ : TangentBundle (JS.prod 𝓘(ℝ, W)) (S × W)) :=
  contMDiff_equivTangentBundleProd_symm.comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace JS : S → Type _)).comp contMDiff_fst).prodMk
      (((contMDiff_vectorSpace_iff_contDiff (V := fun _ : W => a)).2 contDiff_const).comp
        contMDiff_snd))

/-- The two coordinates `L` of the plane `W` are counted from the sides of a quadrant.  They are
equal to one at the apex, where two further sides begin: this is the height over the side `b`. -/
def cornerHeight (L : W ≃L[ℝ] (Bool → ℝ)) (b : Bool) (w : W) : ℝ :=
  2 * L w (!b) - L w b - 1

/-- The points of the quadrant of height at most `ε` over both sides: for `ε = 0` a quadrilateral
between the corner and the apex. -/
def cornerMargin (L : W ≃L[ℝ] (Bool → ℝ)) (ε : ℝ) : Set W :=
  {w | ∀ b, 0 ≤ L w b ∧ cornerHeight L b w ≤ ε}

variable (JS JY I) in
/-- The set `P` has a **corner with thickened faces**: in the tube `Φ` it is the quadrant, and its
face on the side `b` outside the tube is thickened by `g b`.  In the collar `κ b` of the face the
coordinates of the thickened face are the height over the side `b` and the place along it. -/
structure IsThickCorner (L : W ≃L[ℝ] (Bool → ℝ)) (v : W) (Φ : S × W → X) (g : Bool → Y × ℝ → X)
    (κ : Bool → S × ℝ → Y) (H : Set Y) (P : Set X) (m : ℝ) : Prop where
  /-- The margin in which the set is known. -/
  pos : 0 < m
  /-- It is smaller than the collars. -/
  lt_one : m < 1
  /-- The apex. -/
  map_apex : ∀ b, L v b = 1
  /-- The tube is embedded. -/
  isOpenEmbedding : IsOpenEmbedding Φ
  /-- It is smooth. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (JS.prod 𝓘(ℝ, W)) I ∞ Φ
  /-- The faces are compact. -/
  isCompact : IsCompact H
  /-- They are thickened by the interval. -/
  isLocalDiffeomorphOn_face : ∀ b,
    IsLocalDiffeomorphOn (JY.prod 𝓘(ℝ)) I ∞ (g b) (H ×ˢ Icc (-1) 1)
  /-- The thickened faces are embedded. -/
  injOn_face : ∀ b, InjOn (g b) (H ×ˢ Icc (-1) 1)
  /-- The collars are smooth. -/
  isLocalDiffeomorph_collar : ∀ b, IsLocalDiffeomorph (JS.prod 𝓘(ℝ)) JY ∞ (κ b)
  /-- They are embedded. -/
  injective_collar : ∀ b, Injective (κ b)
  /-- They point into the face. -/
  collar_mem_iff : ∀ b x s, κ b (x, s) ∈ H ↔ 0 ≤ s
  /-- They begin at its boundary. -/
  frontier_subset_range : ∀ b, frontier H ⊆ range fun x => κ b (x, 0)
  /-- In the tube the thickened faces are strips. -/
  attach : ∀ b x w, 0 ≤ cornerHeight L b w → cornerHeight L b w < 1 → |L w b| ≤ 1 →
    g b (κ b (x, cornerHeight L b w), L w b) = Φ (x, w)
  /-- Near the quadrilateral they are no more than that. -/
  mem_of_mem_face : ∀ b x, ∀ w ∈ cornerMargin L m,
    Φ (x, w) ∈ g b '' (H ×ˢ Icc (-1) 1) → 0 ≤ cornerHeight L b w ∧ |L w b| ≤ 1
  /-- They meet over the apex only. -/
  inter_face : g false '' (H ×ˢ Icc (-1) 1) ∩ g true '' (H ×ˢ Icc (-1) 1) ⊆ Φ '' (univ ×ˢ {v})
  /-- The set is closed. -/
  isClosed : IsClosed P
  /-- Near the quadrilateral it is the quadrant. -/
  tube_mem_iff : ∀ x w, (∀ b, -m < L w b ∧ cornerHeight L b w < m) →
    (Φ (x, w) ∈ P ↔ ∀ b, 0 ≤ L w b)
  /-- It is on one side of its faces. -/
  face_mem_iff : ∀ b, ∀ y ∈ H, ∀ t ∈ Icc (-1 : ℝ) 1, g b (y, t) ∈ P ↔ 0 ≤ t
  /-- Its frontier consists of the two faces. -/
  frontier_subset : frontier P ⊆ Φ '' (univ ×ˢ {w | w ∈ cornerMargin L 0 ∧ ∃ b, L w b = 0}) ∪
    ⋃ b, g b '' (H ×ˢ {0})

variable {L : W ≃L[ℝ] (Bool → ℝ)} {v : W} {Φ : S × W → X} {g : Bool → Y × ℝ → X}
  {κ : Bool → S × ℝ → Y} {H : Set Y} {P : Set X} {m : ℝ}

theorem isCompact_cornerMargin (L : W ≃L[ℝ] (Bool → ℝ)) (ε : ℝ) : IsCompact (cornerMargin L ε) := by
  have h1 : cornerMargin L ε = L ⁻¹' {f | ∀ b, 0 ≤ f b ∧ 2 * f (!b) - f b - 1 ≤ ε} := rfl
  have h2 : IsClosed {f : Bool → ℝ | ∀ b, 0 ≤ f b ∧ 2 * f (!b) - f b - 1 ≤ ε} := by
    simp only [ofPred_forall, ofPred_and]
    exact isClosed_iInter fun b => (isClosed_le continuous_const (continuous_apply b)).inter
      (isClosed_le (by fun_prop) continuous_const)
  rw [h1]
  refine L.toHomeomorph.isCompact_preimage.2 ((isCompact_univ_pi fun _ : Bool => isCompact_Icc
    (a := (0 : ℝ)) (b := 2 + 2 * ε)).of_isClosed_subset h2 fun f hf b _ => ⟨(hf b).1, ?_⟩)
  have h3 := hf true
  have h4 := hf false
  simp only [Bool.not_true, Bool.not_false] at h3 h4
  cases b <;> linarith

theorem cornerMargin_mono (L : W ≃L[ℝ] (Bool → ℝ)) {ε δ : ℝ} (h : ε ≤ δ) :
    cornerMargin L ε ⊆ cornerMargin L δ := fun _ hw b => ⟨(hw b).1, (hw b).2.trans h⟩

theorem add_le_of_mem_cornerMargin {L : W ≃L[ℝ] (Bool → ℝ)} {w : W} (hw : w ∈ cornerMargin L 0) :
    L w true + L w false ≤ 2 := by
  have h1 := (hw true).2
  have h2 := (hw false).2
  simp only [cornerHeight, Bool.not_true, Bool.not_false] at h1 h2
  linarith

/-- There is a point with given height above a side and given place along it. -/
theorem exists_cornerHeight_eq (L : W ≃L[ℝ] (Bool → ℝ)) (b : Bool) (s t : ℝ) :
    ∃ w, cornerHeight L b w = s ∧ L w b = t := by
  refine ⟨L.symm fun b' => if b' = b then t else (1 + s + t) / 2, ?_, by simp⟩
  have h : (!b) ≠ b := by cases b <;> simp
  simp only [cornerHeight, L.apply_symm_apply, if_neg h, if_true]
  ring

/-- The places of the collar of a thick corner with their heights. -/
def cornerCollar (L : W ≃L[ℝ] (Bool → ℝ)) (Φ : S × W → X) (g : Bool → Y × ℝ → X) (H : Set Y) :
    Set (X × ℝ) :=
  (fun k : S × W => (Φ k, min (L k.2 true) (L k.2 false))) '' (univ ×ˢ cornerMargin L 0) ∪
    ⋃ b, (fun k : Y × ℝ => (g b k, k.2)) '' (H ×ˢ Icc 0 1)

/-- The set `P` without its corner and its thickened faces, but with the tops of these. -/
def cornerRest (L : W ≃L[ℝ] (Bool → ℝ)) (Φ : S × W → X) (g : Bool → Y × ℝ → X) (H : Set Y)
    (P : Set X) : Set X :=
  P \ (Φ '' (univ ×ˢ cornerMargin L 0) ∪ ⋃ b, g b '' (H ×ˢ Icc 0 1)) ∪ ⋃ b, g b '' (H ×ˢ {1})

theorem min_apply_eq (L : W ≃L[ℝ] (Bool → ℝ)) (b : Bool) (w : W) :
    min (L w true) (L w false) = min (L w b) (L w (!b)) := by
  cases b
  · exact min_comm _ _
  · rfl

namespace IsThickCorner

variable (hc : IsThickCorner JS JY I L v Φ g κ H P m)

include hc

/-- A point of the tube in a thickened face has the coordinates of the strip. -/
theorem eq_of_eq {b : Bool} {x : S} {w : W} (hw : w ∈ cornerMargin L m) {k : Y × ℝ}
    (hk : k ∈ H ×ˢ Icc (-1 : ℝ) 1) (h : g b k = Φ (x, w)) :
    k = (κ b (x, cornerHeight L b w), L w b) ∧ 0 ≤ cornerHeight L b w := by
  obtain ⟨h0, h1⟩ := hc.mem_of_mem_face b x w hw ⟨k, hk, h⟩
  refine ⟨hc.injOn_face b hk ⟨(hc.collar_mem_iff b _ _).2 h0, abs_le.1 h1⟩ ?_, h0⟩
  rw [hc.attach b x w h0 ((hw b).2.trans_lt hc.lt_one) h1, h]

theorem continuousOn_face (b : Bool) : ContinuousOn (g b) (H ×ˢ Icc 0 1) := fun k hk =>
  (hc.isLocalDiffeomorphOn_face b ⟨k, hk.1, by linarith [hk.2.1],
    hk.2.2⟩).contMDiffAt.continuousAt.continuousWithinAt

theorem apex_mem {ε : ℝ} (hε : 0 ≤ ε) : v ∈ cornerMargin L ε := fun b => by
  simp only [cornerHeight, hc.map_apex]
  exact ⟨zero_le_one, by linarith⟩

/-- The thickened faces meet over the apex only. -/
theorem exists_eq_apex {b : Bool} {k k' : Y × ℝ} (hk : k ∈ H ×ˢ Icc (-1 : ℝ) 1)
    (hk' : k' ∈ H ×ˢ Icc (-1 : ℝ) 1) (h : g b k = g (!b) k') : ∃ x, g b k = Φ (x, v) := by
  have h1 : g b k ∈ Φ '' (univ ×ˢ {v}) := by
    cases b
    · exact hc.inter_face ⟨⟨k, hk, rfl⟩, k', hk', h.symm⟩
    · exact hc.inter_face ⟨⟨k', hk', h.symm⟩, k, hk, rfl⟩
  obtain ⟨⟨x, w⟩, ⟨-, rfl⟩, e⟩ := h1
  exact ⟨x, e.symm⟩

theorem cornerHeight_add (b : Bool) (w : W) (r : ℝ) :
    cornerHeight L b (w + r • v) = cornerHeight L b w + r := by
  simp only [cornerHeight, map_add, map_smul, Pi.add_apply, Pi.smul_apply, hc.map_apex, smul_eq_mul]
  ring

theorem apply_add (b : Bool) (w : W) (r : ℝ) : L (w + r • v) b = L w b + r := by
  simp [hc.map_apex]

/-- In the collar the tube and the thickened face have the same translations. -/
theorem exists_mfderiv_eq (b : Bool) (x : S) {w : W} (h0 : 0 < cornerHeight L b w)
    (h1 : cornerHeight L b w < 1) (ht : |L w b| < 1) : ∃ u : EY,
      (mfderiv (JS.prod 𝓘(ℝ, W)) I Φ (x, w) ((0 : ES), v) : E) =
        mfderiv (JY.prod 𝓘(ℝ)) I (g b) (κ b (x, cornerHeight L b w), L w b) (u, (1 : ℝ)) := by
  set s := cornerHeight L b w with hs
  set t := L w b with htd
  have hκ : MDifferentiableAt 𝓘(ℝ, ℝ) JY (fun r : ℝ => κ b (x, s + r)) 0 := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (JS.prod 𝓘(ℝ)) ∞ fun r : ℝ => (x, s + r) :=
      contMDiff_const.prodMk (contDiff_const.add contDiff_id).contMDiff
    exact ((hc.isLocalDiffeomorph_collar b).contMDiff.comp h1).mdifferentiable (by simp) 0
  have hg : HasMFDerivAt (JY.prod 𝓘(ℝ)) I (g b) (κ b (x, s + 0), t + 0)
      (mfderiv (JY.prod 𝓘(ℝ)) I (g b) (κ b (x, s), t)) := by
    rw [add_zero, add_zero]
    exact ((hc.isLocalDiffeomorphOn_face b ⟨_, (hc.collar_mem_iff b _ _).2 h0.le,
      abs_le.1 ht.le⟩).mdifferentiableAt (by simp)).hasMFDerivAt
  have hΦ : HasMFDerivAt (JS.prod 𝓘(ℝ, W)) I Φ (x, w + (0 : ℝ) • v)
      (mfderiv (JS.prod 𝓘(ℝ, W)) I Φ (x, w)) := by
    rw [zero_smul, add_zero]
    exact (hc.isLocalDiffeomorph.mdifferentiable (by simp) _).hasMFDerivAt
  have hl : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => t + r) 0 (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (0 : ℝ)).const_add t).hasMFDerivAt
  have hw : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, W) (fun r : ℝ => w + r • v) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) :=
    (((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add w).hasMFDerivAt
  have e1 := hg.comp (0 : ℝ) (hκ.hasMFDerivAt.prodMk hl)
  have e2 := hΦ.comp (0 : ℝ) ((hasMFDerivAt_const x (0 : ℝ)).prodMk hw)
  have hev : Φ ∘ (fun r : ℝ => (x, w + r • v)) =ᶠ[𝓝 0]
      g b ∘ fun r : ℝ => (κ b (x, s + r), t + r) := by
    have a1 : ∀ᶠ r : ℝ in 𝓝 0, 0 < s + r :=
      (continuous_const.add continuous_id).continuousAt.eventually_const_lt (by simpa using h0)
    have a2 : ∀ᶠ r : ℝ in 𝓝 0, s + r < 1 :=
      (continuous_const.add continuous_id).continuousAt.eventually_lt_const (by simpa using h1)
    have a3 : ∀ᶠ r : ℝ in 𝓝 0, |t + r| < 1 :=
      (continuous_const.add continuous_id).abs.continuousAt.eventually_lt_const (by simpa using ht)
    filter_upwards [a1, a2, a3] with r b1 b2 b3
    have := hc.attach b x (w + r • v)
    rw [hc.cornerHeight_add, hc.apply_add] at this
    exact (this b1.le b2 b3.le).symm
  refine ⟨mfderiv 𝓘(ℝ, ℝ) JY (fun r : ℝ => κ b (x, s + r)) 0 (1 : ℝ), ?_⟩
  have e3 := DFunLike.congr_fun (hasMFDerivAt_unique e2 (e1.congr_of_eventuallyEq hev)) (1 : ℝ)
  have e4 : ((0 : ES), v) = ((0 : ES), (1 : ℝ) • v) := by rw [one_smul]
  rw [e4]
  exact e3

/-- **The pushing field.**  It is constant in the tube and crosses the thickened faces at speed
one. -/
theorem exists_field [IsManifold JS ∞ S] [IsManifold JY ∞ Y] [IsManifold I ∞ X]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [CompactSpace S] [CompactSpace X] [T2Space X] :
    ∃ V : (q : X) → TangentSpace I q,
      ContMDiff I I.tangent ∞ (fun q => (⟨q, V q⟩ : TangentBundle I X)) ∧
      (∀ x, ∀ w ∈ cornerMargin L m,
        V (Φ (x, w)) = mfderiv (JS.prod 𝓘(ℝ, W)) I Φ (x, w) ((0 : ES), v)) ∧
      ∀ b, ∀ y ∈ H \ κ b '' (univ ×ˢ Iio (m / 2)), ∀ t ∈ Ico (-(1 / 2) : ℝ) 1, ∃ u : EY,
        V (g b (y, t)) = mfderiv (JY.prod 𝓘(ℝ)) I (g b) (y, t) (u, (1 : ℝ)) := by
  have hopen : ∀ b, IsOpenMap (κ b) := fun b =>
    (hc.isLocalDiffeomorph_collar b).isLocalHomeomorph.isOpenMap
  set D : Bool → Set Y := fun b => H \ κ b '' (univ ×ˢ Iio (m / 2)) with hDdef
  have hD : ∀ b, IsCompact (D b) := fun b =>
    hc.isCompact.diff (hopen b _ (isOpen_univ.prod isOpen_Iio))
  have hgc : ∀ b, ContinuousOn (g b) (H ×ˢ Icc (-1) 1) := fun b k hk =>
    (hc.isLocalDiffeomorphOn_face b ⟨k, hk⟩).contMDiffAt.continuousAt.continuousWithinAt
  have hhalf : Icc (-(1 / 2) : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  let t : (q : X) → Set (TangentSpace I q) := fun q =>
    {e | (∀ x, ∀ w ∈ cornerMargin L m, Φ (x, w) = q →
      (e : E) = mfderiv (JS.prod 𝓘(ℝ, W)) I Φ (x, w) ((0 : ES), v)) ∧
      ∀ b, ∀ y ∈ D b, ∀ t ∈ Ico (-(1 / 2) : ℝ) 1, g b (y, t) = q → ∃ u : EY,
        (e : E) = mfderiv (JY.prod 𝓘(ℝ)) I (g b) (y, t) (u, (1 : ℝ))}
  have ht : ∀ q, Convex ℝ (t q) := fun q e he e' he' α β _ _ hαβ => by
    refine ⟨fun x w hw h => ?_, fun b y hy s hs h => ?_⟩
    · have h1 := he.1 x w hw h
      have h2 := he'.1 x w hw h
      rw [h1, h2]
      exact Convex.combo_self hαβ _
    · obtain ⟨u, hu⟩ := he.2 b y hy s hs h
      obtain ⟨u', hu'⟩ := he'.2 b y hy s hs h
      refine ⟨α • u + β • u', ?_⟩
      have h1 : ((α • u + β • u', (1 : ℝ)) : EY × ℝ) = α • (u, 1) + β • (u', 1) := by
        ext <;> simp [hαβ]
      rw [h1, hu, hu']
      exact ((map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).symm
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := (⊤ : ℕ∞))
    (F_fiber := E) (TangentSpace I : X → Type _) t ht fun p => by
    have hbox : IsClosed (Φ '' (univ ×ˢ cornerMargin L m)) :=
      ((isCompact_univ.prod (isCompact_cornerMargin L _)).image
        hc.isOpenEmbedding.continuous).isClosed
    have hface : ∀ b, IsClosed (g b '' (D b ×ˢ Icc (-(1 / 2)) 1)) := fun b =>
      (((hD b).prod isCompact_Icc).image_of_continuousOn
        ((hgc b).mono (prod_mono sdiff_subset hhalf))).isClosed
    by_cases h1 : p ∈ Φ '' (univ ×ˢ cornerMargin L m)
    · -- near the corner
      obtain ⟨⟨x₀, w₀⟩, ⟨-, hw₀⟩, rfl⟩ := h1
      have := FiniteDimensional.proper_real W
      obtain ⟨O, hO, V, hV, hVv⟩ := exists_field_of_injOn (h := Φ)
        (K := univ ×ˢ Metric.closedBall w₀ 1) (isCompact_univ.prod (isCompact_closedBall _ _))
        (fun k => hc.isLocalDiffeomorph k) hc.isOpenEmbedding.injective.injOn
        (contMDiff_constField (JS := JS) v) (k := (x₀, w₀))
        ⟨trivial, Metric.mem_closedBall_self zero_le_one⟩
      set C := ⋃ b, g b '' ((D b \ κ b '' (univ ×ˢ Ioo 0 1)) ×ˢ Icc (-(1 / 2)) 1) with hCdef
      have hC : IsClosed C := isClosed_iUnion_of_finite fun b =>
        ((((hD b).diff (hopen b _ (isOpen_univ.prod isOpen_Ioo))).prod
          isCompact_Icc).image_of_continuousOn ((hgc b).mono (prod_mono
            (sdiff_subset.trans sdiff_subset) hhalf))).isClosed
      have hpC : Φ (x₀, w₀) ∉ C := by
        intro h
        obtain ⟨b, ⟨y, t⟩, ⟨⟨hy, hy'⟩, ht'⟩, e⟩ := mem_iUnion.1 h
        obtain ⟨e', h0⟩ := hc.eq_of_eq hw₀ ⟨hy.1, hhalf ht'⟩ e
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e'
        have h2 : m / 2 ≤ cornerHeight L b w₀ := not_lt.1 fun h =>
          hy.2 ⟨(x₀, cornerHeight L b w₀), ⟨trivial, h⟩, rfl⟩
        exact hy' ⟨_, ⟨trivial, by linarith [hc.pos], (hw₀ b).2.trans_lt hc.lt_one⟩, rfl⟩
      have hball : Φ '' (univ ×ˢ Metric.ball w₀ 1) ∈ 𝓝 (Φ (x₀, w₀)) :=
        (hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)).mem_nhds
          ⟨_, ⟨trivial, Metric.mem_ball_self one_pos⟩, rfl⟩
      have hval : ∀ x w, Φ (x, w) ∈ Φ '' (univ ×ˢ Metric.ball w₀ 1) → Φ (x, w) ∈ O →
          V (Φ (x, w)) = mfderiv (JS.prod 𝓘(ℝ, W)) I Φ (x, w) ((0 : ES), v) := by
        rintro x w ⟨k, ⟨-, hk⟩, e⟩ hO
        obtain rfl := hc.isOpenEmbedding.injective e
        exact hVv (x, w) ⟨trivial, Metric.ball_subset_closedBall hk⟩ hO
      refine ⟨O ∩ Φ '' (univ ×ˢ Metric.ball w₀ 1) ∩ Cᶜ, inter_mem (inter_mem hO hball)
        (hC.isOpen_compl.mem_nhds hpC), V, hV.mono (inter_subset_left.trans inter_subset_left),
        fun q hq => ⟨fun x w hw e => ?_, fun b y hy t ht' e => ?_⟩⟩
      · subst e
        exact hval x w hq.1.2 hq.1.1
      · subst e
        have hyC : y ∈ κ b '' (univ ×ˢ Ioo 0 1) := by_contra fun hn =>
          hq.2 (mem_iUnion.2 ⟨b, (y, t), ⟨⟨hy, hn⟩, Ico_subset_Icc_self ht'⟩, rfl⟩)
        obtain ⟨⟨x, s⟩, ⟨-, hs0, hs1⟩, rfl⟩ := hyC
        obtain ⟨w, rfl, rfl⟩ := exists_cornerHeight_eq L b s t
        have ht1 : |L w b| < 1 := abs_lt.2 ⟨by linarith [ht'.1], ht'.2⟩
        have e := hc.attach b x w (le_of_lt hs0) hs1 ht1.le
        obtain ⟨u, hu⟩ := hc.exists_mfderiv_eq b x hs0 hs1 ht1
        refine ⟨u, Eq.trans ?_ hu⟩
        rw [e]
        exact hval x w (e ▸ hq.1.2) (e ▸ hq.1.1)
    by_cases h2 : ∃ b, p ∈ g b '' (D b ×ˢ Icc (-(1 / 2)) 1)
    · obtain ⟨b, ⟨y, t⟩, ⟨hy, ht'⟩, rfl⟩ := h2
      obtain ⟨O, hO, V, hV, hVv⟩ := exists_field_of_injOn (h := g b) (K := H ×ˢ Icc (-1) 1)
        (hc.isCompact.prod isCompact_Icc) (hc.isLocalDiffeomorphOn_face b)
        (hc.injOn_face b) (contMDiff_constField (JS := JY) (1 : ℝ)) (k := (y, t))
        ⟨hy.1, hhalf ht'⟩
      have hother : g b (y, t) ∉ g (!b) '' (D (!b) ×ˢ Icc (-(1 / 2)) 1) := by
        rintro ⟨⟨y', t'⟩, ⟨hy', ht₁⟩, e⟩
        obtain ⟨x, hx⟩ := hc.exists_eq_apex ⟨hy.1, hhalf ht'⟩ ⟨hy'.1, hhalf ht₁⟩ e.symm
        exact h1 ⟨(x, v), ⟨trivial, hc.apex_mem hc.pos.le⟩, hx.symm⟩
      refine ⟨O ∩ (Φ '' (univ ×ˢ cornerMargin L m))ᶜ ∩
        (g (!b) '' (D (!b) ×ˢ Icc (-(1 / 2)) 1))ᶜ, inter_mem (inter_mem hO
          (hbox.isOpen_compl.mem_nhds h1)) ((hface _).isOpen_compl.mem_nhds hother), V,
        hV.mono (inter_subset_left.trans inter_subset_left),
        fun q hq => ⟨fun x w hw e => (hq.1.2 ⟨_, ⟨trivial, hw⟩, e⟩).elim,
          fun b' y' hy' t' ht₁ e => ?_⟩⟩
      obtain rfl | rfl : b' = b ∨ b' = !b := by cases b <;> cases b' <;> simp
      · subst e
        exact ⟨0, hVv (y', t') ⟨hy'.1, hhalf (Ico_subset_Icc_self ht₁)⟩ hq.1.1⟩
      · exact (hq.2 ⟨(y', t'), ⟨hy', Ico_subset_Icc_self ht₁⟩, e⟩).elim
    · push Not at h2
      refine ⟨(Φ '' (univ ×ˢ cornerMargin L m))ᶜ ∩
        (⋃ b, g b '' (D b ×ˢ Icc (-(1 / 2)) 1))ᶜ, inter_mem (hbox.isOpen_compl.mem_nhds h1)
          ((isClosed_iUnion_of_finite hface).isOpen_compl.mem_nhds (by simpa using h2)),
        fun _ => 0, (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn,
        fun q hq => ⟨fun x w hw e => (hq.1 ⟨_, ⟨trivial, hw⟩, e⟩).elim, fun b y hy t ht₁ e =>
          (hq.2 (mem_iUnion.2 ⟨b, (y, t), ⟨hy, Ico_subset_Icc_self ht₁⟩, e⟩)).elim⟩⟩
  exact ⟨s, s.contMDiff, fun x w hw => (hs _).1 x w hw rfl,
    fun b y hy t ht => (hs _).2 b y hy t ht rfl⟩

/-- In the tube the pushing field moves the points by a translation. -/
theorem flow_tube_eq [IsManifold I ∞ X] [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X]
    {V : (q : X) → TangentSpace I q}
    (hV : ContMDiff I I.tangent ∞ (fun q => (⟨q, V q⟩ : TangentBundle I X)))
    (hVΦ : ∀ x, ∀ w ∈ cornerMargin L m,
      V (Φ (x, w)) = mfderiv (JS.prod 𝓘(ℝ, W)) I Φ (x, w) ((0 : ES), v)) {χ : ℝ → X → X}
    (h0 : ∀ x, χ 0 x = x) (hχ : ∀ x, IsMIntegralCurve (fun t => χ t x) V) (x : S) {w : W} {r : ℝ}
    (hr : 0 ≤ r) (hw : w ∈ cornerMargin L m) (hwr : w + r • v ∈ cornerMargin L m) :
    χ r (Φ (x, w)) = Φ (x, w + r • v) := by
  have hmem : ∀ s ∈ Icc 0 r, w + s • v ∈ cornerMargin L m := fun s hs b => by
    have h1 := hw b
    have h2 := hwr b
    rw [hc.cornerHeight_add, hc.apply_add] at h2 ⊢
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine eqOn_uIcc_of_isMIntegralCurveOn (t := r) hV ((hχ (Φ (x, w))).isMIntegralCurveOn _)
    (c' := fun s => Φ (x, w + s • v)) (fun s hs => ?_) (by simp [h0]) right_mem_uIcc
  rw [uIcc_of_le hr] at hs
  have hl : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, W) (fun r : ℝ => w + r • v) s
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) :=
    (((hasFDerivAt_id s).smul_const v).const_add w).hasMFDerivAt
  have h1 := (hc.isLocalDiffeomorph.mdifferentiable (by simp) (x, w + s • v)).hasMFDerivAt.comp s
    ((hasMFDerivAt_const x s).prodMk hl)
  refine (h1.congr_mfderiv ?_).hasMFDerivWithinAt
  refine ContinuousLinearMap.ext fun (a : ℝ) => ?_
  have e : ((0 : ES), a • v) = a • ((0 : ES), v) := by simp
  change mfderiv (JS.prod 𝓘(ℝ, W)) I Φ (x, w + s • v) ((0 : ES), a • v) =
    a • V (Φ (x, w + s • v))
  rw [hVΦ x _ (hmem s hs), e]
  exact map_smul _ _ _

/-- Across a thickened face, away from its rim, the pushing field raises the height at speed
one. -/
theorem exists_flow_face_eq [T2Space Y] [CompactSpace S] {V : (q : X) → TangentSpace I q}
    {χ : ℝ → X → X} {b : Bool}
    (hVg : ∀ y ∈ H \ κ b '' (univ ×ˢ Iio (m / 2)), ∀ t ∈ Ico (-(1 / 2) : ℝ) 1, ∃ u : EY,
      V (g b (y, t)) = mfderiv (JY.prod 𝓘(ℝ)) I (g b) (y, t) (u, (1 : ℝ)))
    (h0 : ∀ x, χ 0 x = x) (hχ : ∀ x, IsMIntegralCurve (fun t => χ t x) V) {y : Y} (hy : y ∈ H)
    (hy' : y ∉ κ b '' (univ ×ˢ Iic (m / 2))) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ ε > 0, ∀ r ∈ Icc 0 ε, ∃ y' ∈ H, χ r (g b (y, t)) = g b (y', t + r) := by
  obtain ⟨Ψ, hyΨ, hΨ⟩ := hc.isLocalDiffeomorphOn_face b ⟨(y, t), hy, by linarith [ht.1], ht.2.le⟩
  set D : Set Y := H \ κ b '' (univ ×ˢ Iic (m / 2)) with hD
  have hDo : IsOpen D := by
    have h1 : D = interior H \ κ b '' (univ ×ˢ Icc 0 (m / 2)) := by
      refine Subset.antisymm (fun z hz => ⟨by_contra fun hn => ?_, fun h => hz.2 (image_mono
        (prod_mono subset_rfl Icc_subset_Iic_self) h)⟩) fun z hz => ⟨interior_subset hz.1, ?_⟩
      · obtain ⟨x, rfl⟩ := hc.frontier_subset_range b ⟨subset_closure hz.1, hn⟩
        exact hz.2 ⟨(x, 0), ⟨trivial, half_pos hc.pos |>.le⟩, rfl⟩
      · rintro ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
        exact hz.2 ⟨_, ⟨trivial, (hc.collar_mem_iff b x s).1 (interior_subset hz.1), hs⟩, rfl⟩
    rw [h1]
    exact isOpen_interior.sdiff ((isCompact_univ.prod isCompact_Icc).image
      (hc.isLocalDiffeomorph_collar b).contMDiff.continuous).isClosed
  set U : Set (Y × ℝ) := Ψ.source ∩ D ×ˢ Ioo (-(1 / 2)) 1 with hU
  have hUo : IsOpen U := Ψ.open_source.inter (hDo.prod isOpen_Ioo)
  have hyU : (y, t) ∈ U := ⟨hyΨ, ⟨hy, hy'⟩, by linarith [ht.1], ht.2⟩
  have hO : Ψ.target ∩ Ψ.symm ⁻¹' U ∈ 𝓝 (g b (y, t)) := by
    rw [hΨ hyΨ]
    exact (Ψ.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Ψ.open_target hUo).mem_nhds
      ⟨Ψ.map_source hyΨ, by rw [mem_preimage]; exact (Ψ.left_inv hyΨ).symm ▸ hyU⟩
  have hcont : Continuous fun r => χ r (g b (y, t)) :=
    continuous_iff_continuousAt.2 fun r => (hχ _ r).continuousAt
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.1 (hcont.continuousAt (x := 0) (by rw [h0]; exact hO))
  have hback : ∀ k ∈ Ψ.source, Ψ.symm (g b k) = k := fun k hk => by
    rw [hΨ hk]
    exact Ψ.left_inv hk
  have hforth : ∀ q ∈ Ψ.target, g b (Ψ.symm q) = q := fun q hq =>
    (hΨ (Ψ.map_target hq)).trans (Ψ.right_inv hq)
  have hderiv : ∀ r ∈ Metric.ball (0 : ℝ) ε,
      HasDerivAt (fun r => (Ψ.symm (χ r (g b (y, t)))).2) 1 r := fun r hr => by
    set q := χ r (g b (y, t)) with hq
    obtain ⟨hqt, hqU⟩ := hball hr
    set k := Ψ.symm q with hk
    have hgk : g b k = q := hforth q hqt
    have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun p => (Ψ.symm p).2) q :=
      mdifferentiableAt_snd.comp q (Ψ.symm.mdifferentiableAt (by simp) hqt)
    obtain ⟨u, hu⟩ := hVg k.1 ⟨hqU.2.1.1, fun h => hqU.2.1.2 (image_mono
      (prod_mono subset_rfl Iio_subset_Iic_self) h)⟩ k.2 (Ioo_subset_Ico_self hqU.2.2)
    have hg : MDifferentiableAt (JY.prod 𝓘(ℝ)) I (g b) k :=
      (hc.isLocalDiffeomorphOn_face b ⟨k, hqU.2.1.1, by linarith [hqU.2.2.1],
        hqU.2.2.2.le⟩).mdifferentiableAt (by simp)
    have hsnd : mfderiv I 𝓘(ℝ, ℝ) (fun p => (Ψ.symm p).2) (g b k) (V (g b k)) = (1 : ℝ) := by
      have h1 := mfderiv_comp k (g := fun p => (Ψ.symm p).2) (f := g b) (by rw [hgk]; exact hf) hg
      have h2 : (fun p => (Ψ.symm p).2) ∘ g b =ᶠ[𝓝 k] Prod.snd := by
        filter_upwards [Ψ.open_source.mem_nhds hqU.1] with k' hk'
        exact congrArg Prod.snd (hback k' hk')
      rw [h2.mfderiv_eq, mfderiv_snd] at h1
      exact (congrArg _ hu).trans (DFunLike.congr_fun h1 (u, (1 : ℝ))).symm
    rw [hgk] at hsnd
    have h4 := hf.hasMFDerivAt.comp r (hχ _ r)
    let l : ℝ →L[ℝ] ℝ := (mfderiv I 𝓘(ℝ, ℝ) (fun p => (Ψ.symm p).2) q).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V q))
    have h5 : l 1 = 1 := (congrArg (mfderiv I 𝓘(ℝ, ℝ) (fun p => (Ψ.symm p).2) q)
      (one_smul ℝ (V q))).trans hsnd
    have h6 : HasFDerivAt (fun r => (Ψ.symm (χ r (g b (y, t)))).2) l r := h4.hasFDerivAt
    exact h5 ▸ h6.hasDerivAt
  refine ⟨ε / 2, half_pos hε, fun r hr => ?_⟩
  have hsub : uIcc 0 r ⊆ Metric.ball 0 ε := fun a ha => by
    rw [uIcc_of_le hr.1] at ha
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ha.1]
    linarith [ha.2, hr.2]
  have h7 := (convex_uIcc (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun a ha => ((hderiv a (hsub ha)).fun_sub (hasDerivAt_id' a)).hasDerivWithinAt)
    (fun a _ => by simp) left_mem_uIcc right_mem_uIcc
  simp only [zero_mul, norm_le_zero_iff, h0, hback _ hyΨ, sub_zero, sub_eq_zero] at h7
  obtain ⟨hqt, hqU⟩ := hball (hsub right_mem_uIcc)
  refine ⟨(Ψ.symm (χ r (g b (y, t)))).1, hqU.2.1.1, ?_⟩
  have h8 : t + r = (Ψ.symm (χ r (g b (y, t)))).2 := by linarith
  rw [h8]
  exact (hforth _ hqt).symm

theorem mem_cornerCollar (x : S) {w : W} (hw : w ∈ cornerMargin L m)
    (h : min (L w true) (L w false) ≤ 1) :
    (Φ (x, w), min (L w true) (L w false)) ∈ cornerCollar L Φ g H := by
  by_cases h0 : ∀ b, cornerHeight L b w ≤ 0
  · exact Or.inl ⟨(x, w), ⟨trivial, fun b => ⟨(hw b).1, h0 b⟩⟩, rfl⟩
  push Not at h0
  obtain ⟨b, hb⟩ := h0
  have h1 : L w (!b) = (1 + cornerHeight L b w + L w b) / 2 := by rw [cornerHeight]; ring
  rw [min_apply_eq L b] at h ⊢
  have h2 : L w b ≤ 1 := by
    rcases min_le_iff.1 h with h | h <;> linarith
  have h3 : L w b ≤ L w (!b) := by linarith
  rw [min_eq_left h3]
  exact Or.inr (mem_iUnion.2 ⟨b, (κ b (x, cornerHeight L b w), L w b),
    ⟨(hc.collar_mem_iff b _ _).2 hb.le, (hw b).1, h2⟩, Prod.ext (hc.attach b x w hb.le
      ((hw b).2.trans_lt hc.lt_one) (abs_le.2 ⟨by linarith [(hw b).1], h2⟩)) rfl⟩)

/-- A point of a thickened face near its rim is in the tube. -/
theorem exists_eq_tube (b : Bool) (x : S) {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) m)
    (ht : t ∈ Ico (0 : ℝ) 1) : ∃ w, g b (κ b (x, s), t) = Φ (x, w) ∧
      (∀ b, 0 ≤ L w b ∧ cornerHeight L b w < m) ∧ min (L w true) (L w false) = t := by
  obtain ⟨w, rfl, rfl⟩ := exists_cornerHeight_eq L b s t
  have h1 : L w (!b) = (1 + cornerHeight L b w + L w b) / 2 := by rw [cornerHeight]; ring
  have h2 : cornerHeight L (!b) w = 2 * L w b - L w (!b) - 1 := by rw [cornerHeight, Bool.not_not]
  refine ⟨w, hc.attach b x w hs.1 (hs.2.trans hc.lt_one) (abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩),
    fun b' => ?_, ?_⟩
  · obtain rfl | rfl : b' = b ∨ b' = !b := by cases b <;> cases b' <;> simp
    · exact ⟨ht.1, hs.2⟩
    · exact ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.1, hc.pos]⟩
  · rw [min_apply_eq L b, min_eq_left]
    linarith [ht.2, hs.1]

/-- The image is the whole set without the collar of height one. -/
theorem mem_cornerRest_iff {z : X} {τ : ℝ} (hz : (z, τ) ∈ cornerCollar L Φ g H) :
    z ∈ cornerRest L Φ g H P ↔ τ = 1 := by
  rcases hz with ⟨⟨x, w⟩, ⟨-, hw⟩, e⟩ | h
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    constructor
    · rintro (⟨-, hn⟩ | h)
      · exact (hn (Or.inl ⟨_, ⟨trivial, hw⟩, rfl⟩)).elim
      · obtain ⟨b, ⟨y, t⟩, ⟨hy, rfl⟩, e⟩ := mem_iUnion.1 h
        obtain ⟨e', h0⟩ := hc.eq_of_eq (cornerMargin_mono L hc.pos.le hw)
          ⟨hy, by norm_num, le_rfl⟩ e
        have h1 : L w b = 1 := (congrArg Prod.snd e').symm
        have h2 : L w (!b) = 1 := by
          have := (hw b).2
          rw [cornerHeight] at this h0
          linarith
        show min (L w true) (L w false) = 1
        rw [min_apply_eq L b, h1, h2, min_self]
    · intro (h : min (L w true) (L w false) = 1)
      have h1 := add_le_of_mem_cornerMargin hw
      have h2 := min_le_left (L w true) (L w false)
      have h3 := min_le_right (L w true) (L w false)
      have h4 : L w false = 1 := by linarith
      have h5 : cornerHeight L false w = 0 := by
        rw [cornerHeight, Bool.not_false]
        linarith
      exact Or.inr (mem_iUnion.2 ⟨false, (κ false (x, cornerHeight L false w), L w false),
        ⟨(hc.collar_mem_iff _ _ _).2 h5.ge, h4⟩, hc.attach false x w h5.ge (by linarith)
          (by rw [h4, abs_one])⟩)
  · obtain ⟨b, ⟨y, t⟩, ⟨hy, ht⟩, e⟩ := mem_iUnion.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    have hk : (y, t) ∈ H ×ˢ Icc (-1 : ℝ) 1 := ⟨hy, by linarith [ht.1], ht.2⟩
    constructor
    · rintro (⟨-, hn⟩ | h)
      · exact (hn (Or.inr (mem_iUnion.2 ⟨b, _, ⟨hy, ht⟩, rfl⟩))).elim
      · obtain ⟨b', ⟨y', t'⟩, ⟨hy', rfl⟩, e⟩ := mem_iUnion.1 h
        have hk' : (y', (1 : ℝ)) ∈ H ×ˢ Icc (-1 : ℝ) 1 := ⟨hy', by norm_num, le_rfl⟩
        obtain rfl | rfl : b' = b ∨ b' = !b := by cases b <;> cases b' <;> simp
        · exact (congrArg Prod.snd (hc.injOn_face b' hk' hk e)).symm
        · obtain ⟨x, hx⟩ := hc.exists_eq_apex hk hk' e.symm
          exact (congrArg Prod.snd (hc.eq_of_eq (hc.apex_mem hc.pos.le) hk hx).1).trans
            (hc.map_apex b)
    · exact fun h => Or.inr (mem_iUnion.2 ⟨b, (y, t), ⟨hy, h⟩, rfl⟩)

/-- The frontier of the image consists of the tops of the thickened faces. -/
theorem frontier_cornerRest [CompactSpace S] [T2Space X]
    (hR : IsClosed (cornerRest L Φ g H P)) :
    frontier (cornerRest L Φ g H P) = ⋃ b, g b '' (H ×ˢ {1}) := by
  set Q := Φ '' (univ ×ˢ cornerMargin L 0) ∪ ⋃ b, g b '' (H ×ˢ Icc 0 1) with hQdef
  have hQ : IsClosed Q := (((isCompact_univ.prod (isCompact_cornerMargin L 0)).image
    hc.isOpenEmbedding.continuous).union (isCompact_iUnion fun b =>
      (hc.isCompact.prod isCompact_Icc).image_of_continuousOn (hc.continuousOn_face b))).isClosed
  refine Subset.antisymm (fun z hz => (hR.frontier_subset hz).resolve_left fun h => ?_)
    fun z hz => ⟨subset_closure (Or.inr hz), fun hi => ?_⟩
  · have h1 : z ∈ interior P \ Q := by
      refine ⟨by_contra fun hn => h.2 ?_, h.2⟩
      rcases hc.frontier_subset ⟨subset_closure h.1, hn⟩ with ⟨k, ⟨-, hk, -⟩, rfl⟩ | h2
      · exact Or.inl ⟨k, ⟨trivial, hk⟩, rfl⟩
      · obtain ⟨b, ⟨y, t⟩, ⟨hy, rfl⟩, rfl⟩ := mem_iUnion.1 h2
        exact Or.inr (mem_iUnion.2 ⟨b, (y, 0), ⟨hy, le_rfl, zero_le_one⟩, rfl⟩)
    exact hz.2 (mem_interior.2 ⟨interior P \ Q, fun y hy => Or.inl ⟨interior_subset hy.1, hy.2⟩,
      isOpen_interior.sdiff hQ, h1⟩)
  · obtain ⟨b, ⟨y, t⟩, ⟨hy, rfl⟩, rfl⟩ := mem_iUnion.1 hz
    have h1 : ContinuousAt (fun r : ℝ => g b (y, r)) 1 :=
      ContinuousAt.comp (f := fun r : ℝ => (y, r)) (x := 1)
        (hc.isLocalDiffeomorphOn_face b ⟨(y, 1), hy, by norm_num, le_rfl⟩).contMDiffAt.continuousAt
        (by fun_prop)
    obtain ⟨r, hr, hr'⟩ := (((h1.eventually (isOpen_interior.mem_nhds hi)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    exact hr'.2.ne ((hc.mem_cornerRest_iff (Or.inr (mem_iUnion.2
      ⟨b, (y, r), ⟨hy, hr'.1.le, hr'.2.le⟩, rfl⟩))).1 (interior_subset hr))

/-- Near the tube a set with a corner is in its collar. -/
theorem eventually_exists_mem_cornerCollar (x : S) {w : W}
    (hw : ∀ b, 0 ≤ L w b ∧ cornerHeight L b w < m) (h1 : min (L w true) (L w false) < 1) :
    ∀ᶠ z in 𝓝 (Φ (x, w)), z ∈ P → ∃ σ, (z, σ) ∈ cornerCollar L Φ g H := by
  have hL : ∀ b, Continuous fun w => L w b := fun b => (continuous_apply b).comp L.continuous
  have ho : IsOpen {w' | (∀ b, -m < L w' b ∧ cornerHeight L b w' < m) ∧
      min (L w' true) (L w' false) < 1} := by
    simp only [ofPred_and, ofPred_forall]
    refine (isOpen_iInter_of_finite fun b => (isOpen_lt continuous_const (hL b)).inter
      (isOpen_lt ?_ continuous_const)).inter (isOpen_lt ((hL _).min (hL _)) continuous_const)
    exact (((hL _).const_mul 2).sub (hL b)).sub continuous_const
  filter_upwards [(hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod ho)).mem_nhds
    ⟨(x, w), ⟨trivial, fun b => ⟨by linarith [(hw b).1, hc.pos], (hw b).2⟩, h1⟩, rfl⟩]
  rintro _ ⟨⟨x', w'⟩, ⟨-, h2, h3⟩, rfl⟩ hP
  exact ⟨_, hc.mem_cornerCollar x'
    (fun b => ⟨(hc.tube_mem_iff x' w' h2).1 hP b, (h2 b).2.le⟩) h3.le⟩

omit hc in
/-- The flow of a smooth field on a compact manifold, by diffeomorphisms. -/
private theorem exists_diffeomorph_flow [IsManifold I ∞ X] [BoundarylessManifold I X]
    [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X] {V : (q : X) → TangentSpace I q}
    (hV : ContMDiff I I.tangent ∞ fun q => (⟨q, V q⟩ : TangentBundle I X)) :
    ∃ χ : ℝ → X ≃ₘ⟮I, I⟯ X, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × X => χ p.1 p.2) ∧
      (∀ x, χ 0 x = x) ∧ (∀ s t x, χ (s + t) x = χ s (χ t x)) ∧
      ∀ x, IsMIntegralCurve (fun t => χ t x) V := by
  obtain ⟨Θ, hs, h0, hΘ, hadd, -⟩ := exists_contMDiff_flow hV isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun _ hx => (hx trivial).elim
  have ht (t : ℝ) : ContMDiff I I ∞ (Θ t) := hs.comp (contMDiff_const.prodMk contMDiff_id)
  have hi (t : ℝ) (x : X) : Θ (-t) (Θ t x) = x := by rw [← hadd, neg_add_cancel, h0]
  exact ⟨fun t => ⟨⟨Θ t, Θ (-t), hi t, fun x => by simpa using hi (-t) x⟩, ht t, ht (-t)⟩, hs, h0,
    hadd, hΘ⟩

/-- **The push.**  A diffeomorphism of the manifold carries a set with a corner and thickened faces
onto what is left without the corner and these faces.  Near the corner it is a translation. -/
theorem exists_push [IsManifold JS ∞ S] [IsManifold JY ∞ Y] [IsManifold I ∞ X]
    [BoundarylessManifold I X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [CompactSpace S]
    [CompactSpace X] [T2Space X] [T2Space Y] :
    ∃ F : X ≃ₘ⟮I, I⟯ X, F '' P = cornerRest L Φ g H P ∧
      F '' frontier P = ⋃ b, g b '' (H ×ˢ {1}) ∧
      ∀ x w, (∀ b, 0 ≤ L w b ∧ cornerHeight L b w ≤ m - 1) → F (Φ (x, w)) = Φ (x, w + v) := by
  obtain ⟨V, hV, hVΦ, hVg⟩ := hc.exists_field
  obtain ⟨χ, hs, h0, hadd, hχ⟩ := exists_diffeomorph_flow hV
  have htube : ∀ x, ∀ w ∈ cornerMargin L m, ∀ r, 0 ≤ r →
      w + r • v ∈ cornerMargin L m → χ r (Φ (x, w)) = Φ (x, w + r • v) :=
    fun x w hw r hr hwr => hc.flow_tube_eq hV hVΦ (χ := fun t => χ t) h0 hχ x hr hw hwr
  -- in the tube the points of the collar rise
  have hrise : ∀ x w, (∀ b, 0 ≤ L w b ∧ cornerHeight L b w < m) →
      min (L w true) (L w false) < 1 → ∃ ε > 0, ∀ r ∈ Icc 0 ε,
        (χ r (Φ (x, w)), min (L w true) (L w false) + r) ∈ cornerCollar L Φ g H := by
    intro x w hw h1
    obtain ⟨ε, hε, hεt, hεf, hε1⟩ : ∃ ε > 0, ε ≤ m - cornerHeight L true w ∧
        ε ≤ m - cornerHeight L false w ∧ ε ≤ 1 - min (L w true) (L w false) :=
      ⟨min (m - cornerHeight L true w) (min (m - cornerHeight L false w)
        (1 - min (L w true) (L w false))), lt_min (by linarith [(hw true).2])
          (lt_min (by linarith [(hw false).2]) (by linarith)), min_le_left _ _,
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    refine ⟨ε, hε, fun r hr => ?_⟩
    have h2 : w + r • v ∈ cornerMargin L m := fun b => by
      rw [hc.cornerHeight_add, hc.apply_add]
      exact ⟨by linarith [(hw b).1, hr.1], by cases b <;> linarith [hr.2]⟩
    have h3 := hc.mem_cornerCollar x h2
    simp only [hc.apply_add, min_add_add_right] at h3
    rw [htube x w (fun b => ⟨(hw b).1, (hw b).2.le⟩) r hr.1 h2]
    exact h3 (by linarith [hr.2])
  have himg : χ 1 '' P = cornerRest L Φ g H P := by
    refine Topology.image_eq_of_collar_flow (χ := fun t => χ t) (G := cornerCollar L Φ g H)
      (fun x => hs.continuous.comp (Continuous.prodMk_left x)) h0 hadd hc.isClosed ?_ ?_ ?_
      (fun z τ => hc.mem_cornerRest_iff) ?_ ?_ ?_ ?_
    · rintro z (⟨hz, -⟩ | hz)
      · exact hz
      · obtain ⟨b, ⟨y, t⟩, ⟨hy, rfl⟩, rfl⟩ := mem_iUnion.1 hz
        exact (hc.face_mem_iff b y hy 1 ⟨by norm_num, le_rfl⟩).2 zero_le_one
    · refine ((isCompact_univ.prod (isCompact_cornerMargin L 0)).image ?_).union
        (isCompact_iUnion fun b => (hc.isCompact.prod isCompact_Icc).image_of_continuousOn
          ((hc.continuousOn_face b).prodMk continuousOn_snd))
      exact hc.isOpenEmbedding.continuous.prodMk
        (((continuous_apply true).comp (L.continuous.comp continuous_snd)).min
          ((continuous_apply false).comp (L.continuous.comp continuous_snd)))
    · rintro z τ (⟨⟨x, w⟩, ⟨-, hw⟩, e⟩ | h)
      · obtain ⟨-, rfl⟩ := Prod.ext_iff.1 e
        have := add_le_of_mem_cornerMargin hw
        have h1 := min_le_left (L w true) (L w false)
        have h2 := min_le_right (L w true) (L w false)
        exact ⟨le_min (hw true).1 (hw false).1, by linarith⟩
      · obtain ⟨b, ⟨y, t⟩, ⟨-, ht⟩, e⟩ := mem_iUnion.1 h
        obtain ⟨-, rfl⟩ := Prod.ext_iff.1 e
        exact ht
    · intro z hz hn
      by_cases hQ : z ∈ Φ '' (univ ×ˢ cornerMargin L 0) ∪ ⋃ b, g b '' (H ×ˢ Icc 0 1)
      · rcases hQ with ⟨k, hk, rfl⟩ | h
        · exact ⟨_, Or.inl ⟨k, hk, rfl⟩⟩
        · obtain ⟨b, k, hk, rfl⟩ := mem_iUnion.1 h
          exact ⟨_, Or.inr (mem_iUnion.2 ⟨b, k, hk, rfl⟩)⟩
      · exact (hn (Or.inl ⟨hz, hQ⟩)).elim
    · intro z hz
      rcases hc.frontier_subset hz with ⟨⟨x, w⟩, ⟨-, hw, b, hb⟩, rfl⟩ | h
      · refine Or.inl ⟨(x, w), ⟨trivial, hw⟩, Prod.ext rfl ?_⟩
        show min (L w true) (L w false) = 0
        rw [min_apply_eq L b, hb, min_eq_left (hw _).1]
      · obtain ⟨b, ⟨y, t⟩, ⟨hy, rfl⟩, rfl⟩ := mem_iUnion.1 h
        exact Or.inr (mem_iUnion.2 ⟨b, (y, 0), ⟨hy, le_rfl, zero_le_one⟩, rfl⟩)
    · rintro z τ (⟨⟨x, w⟩, ⟨-, hw⟩, e⟩ | h) hτ
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
        exact hc.eventually_exists_mem_cornerCollar x
          (fun b => ⟨(hw b).1, (hw b).2.trans_lt hc.pos⟩) hτ
      · obtain ⟨b, ⟨y, t⟩, ⟨hy, ht⟩, e⟩ := mem_iUnion.1 h
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
        change t < 1 at hτ
        by_cases hyi : y ∈ interior H
        · have h1 := image_mem_map (m := g b) ((isOpen_interior.prod isOpen_Ioo).mem_nhds
            (show (y, t) ∈ interior H ×ˢ Ioo (-1 : ℝ) 1 from ⟨hyi, by linarith [ht.1], hτ⟩))
          rw [(hc.isLocalDiffeomorphOn_face b).isLocalHomeomorphOn.map_nhds_eq
            (show (y, t) ∈ H ×ˢ Icc (-1 : ℝ) 1 from ⟨hy, by linarith [ht.1], ht.2⟩)] at h1
          filter_upwards [h1]
          rintro _ ⟨⟨y', t'⟩, ⟨hy', ht'⟩, rfl⟩ hP
          exact ⟨t', Or.inr (mem_iUnion.2 ⟨b, (y', t'), ⟨interior_subset hy',
            (hc.face_mem_iff b y' (interior_subset hy') t' (Ioo_subset_Icc_self ht')).1 hP,
            ht'.2.le⟩, rfl⟩)⟩
        · obtain ⟨x, rfl⟩ := hc.frontier_subset_range b ⟨subset_closure hy, hyi⟩
          obtain ⟨w, e, hw, hm⟩ :=
            hc.exists_eq_tube b x (s := 0) ⟨le_rfl, hc.pos⟩ ⟨ht.1, hτ⟩
          show ∀ᶠ z in 𝓝 (g b (κ b (x, 0), t)), _
          rw [e]
          exact hc.eventually_exists_mem_cornerCollar x hw (hm ▸ hτ)
    · rintro z τ (⟨⟨x, w⟩, ⟨-, hw⟩, e⟩ | h) hτ
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
        exact hrise x w (fun b => ⟨(hw b).1, (hw b).2.trans_lt hc.pos⟩) hτ
      · obtain ⟨b, ⟨y, t⟩, ⟨hy, ht⟩, e⟩ := mem_iUnion.1 h
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
        change t < 1 at hτ
        by_cases hy' : y ∈ κ b '' (univ ×ˢ Iio m)
        · obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := hy'
          obtain ⟨w, e, hw, hm⟩ :=
            hc.exists_eq_tube b x ⟨(hc.collar_mem_iff b x s).1 hy, hs⟩ ⟨ht.1, hτ⟩
          have h1 := hrise x w hw (hm ▸ hτ)
          rw [hm, ← e] at h1
          exact h1
        · obtain ⟨ε, hε, h⟩ := hc.exists_flow_face_eq (χ := fun t => χ t) (hVg b) h0 hχ hy
            (fun h => hy' (image_mono
              (prod_mono subset_rfl (Iic_subset_Iio.2 (half_lt_self hc.pos))) h)) ⟨ht.1, hτ⟩
          refine ⟨min ε (1 - t), lt_min hε (by linarith), fun r hr => ?_⟩
          obtain ⟨y', hy₁, e⟩ := h r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
          exact Or.inr (mem_iUnion.2 ⟨b, (y', t + r), ⟨hy₁, by linarith [ht.1, hr.1],
            by linarith [hr.2.trans (min_le_right _ _)]⟩, Prod.ext e.symm rfl⟩)
  refine ⟨χ 1, himg, ?_, fun x w hw => ?_⟩
  · have h1 : IsClosed (cornerRest L Φ g H P) :=
      himg ▸ (χ 1).toHomeomorph.isClosedMap _ hc.isClosed
    rw [← hc.frontier_cornerRest h1, ← himg]
    exact (χ 1).toHomeomorph.image_frontier P
  · have h1 := htube x w (fun b => ⟨(hw b).1, (hw b).2.trans (by norm_num)⟩) 1 zero_le_one
      fun b => by
        rw [hc.cornerHeight_add, hc.apply_add]
        exact ⟨by linarith [(hw b).1], by linarith [(hw b).2]⟩
    rwa [one_smul] at h1

end IsThickCorner

end Corner

end Manifold

end
