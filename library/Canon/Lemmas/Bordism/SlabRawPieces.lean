/-
The raw disc and the raw pair of pants of the elementary pieces.
-/
import Canon.Lemmas.Bordism.SlabChartPieces
import Canon.Lemmas.Bordism.DiscHeight
import Canon.Lemmas.Bordism.MorseModelsPants

/-!
# The raw disc and the raw pair of pants of the elementary pieces

A continuous injective map of the disc, the cap, the pair of pants or the reversed pair of pants
into a two-dimensional bordism `W`, which is an orientation-preserving local diffeomorphism off
the boundary, is read in the standard planar model of the piece: it becomes a raw disc
(`BordismB.IsRawDisc`) or a raw pair of pants (`BordismB.IsRawPants`) of `W`, and the boundary
circles of the model go to the boundary of the piece.  The cap and the reversed pair of pants
are the disc and the pair of pants with the opposite orientation; for them the model is composed
with the complex conjugation.

## Main results

* `BordismB.IsPlanarEmbedding.isPlaneDiffeoAt_comp_leftInverse`: an oriented local diffeomorphism
  of a planar bordism, read in the plane through a left inverse of the planar embedding.
* `BordismB.IsStandardDisc.exists_rawDisc`, `BordismB.IsStandardPants.exists_rawPants`: a map of a
  bordism with a standard model, read in the model, for any orientation of the target.
* `BordismB.exists_isRawDisc_disc`, `BordismB.exists_isRawDisc_cap`,
  `BordismB.exists_isRawPants_pants`, `BordismB.exists_isRawPants_copants`: the four pieces.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

/-- The image of a set of the plane which the complex conjugation maps into itself, by a map
composed with the conjugation, is the image of the set by the map. -/
theorem Complex.image_comp_conjCLE {X : Type*} (d : ℂ → X) {s : Set ℂ}
    (hs : MapsTo Complex.conjCLE s s) : (d ∘ Complex.conjCLE) '' s = d '' s := by
  have he : Complex.conjCLE '' s = s := by
    refine hs.image_subset.antisymm fun z hz => ⟨Complex.conjCLE z, hs hz, ?_⟩
    rw [Complex.conjCLE_apply, Complex.conjCLE_apply, Complex.conj_conj]
  rw [image_comp, he]

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-! ### Reading a map through a planar embedding -/

section Piece

variable {S L : ClosedOrientedManifold 1} {P : BordismB S L} {ι : P.carrier → ℂ}
  {W : BordismB M N} {jP : P.carrier → W.carrier} {g : ℂ → P.carrier}

/-- A continuous map of a planar bordism, read in the plane through a left inverse of the planar
embedding, is continuous on the image of the embedding. -/
theorem IsPlanarEmbedding.continuousOn_comp_leftInverse (h : P.IsPlanarEmbedding ι)
    (hg : Function.LeftInverse g ι) (hc : Continuous jP) :
    ContinuousOn (jP ∘ g) (range ι) := by
  refine hc.comp_continuousOn ?_
  rw [continuousOn_iff_continuous_domRestrict]
  refine (h.isEmbedding.continuous_iff).2 ?_
  have he : ι ∘ (range ι).domRestrict g = Subtype.val := by
    funext z
    exact hg.rightInvOn_range z.2
  rw [he]
  exact continuous_subtype_val

/-- Let `x` be a point of a planar bordism `P` whose image in the plane has an open
neighbourhood inside the image of the planar embedding, and let `jP` be a map of `P` into `W`
which is at `x` a local diffeomorphism carrying the orientation of `P` to `o`.  Then `jP`, read
in the plane through a left inverse of the planar embedding, is at the image of `x` a local
diffeomorphism carrying the orientation of the plane to `o`. -/
theorem IsPlanarEmbedding.isPlaneDiffeoAt_comp_leftInverse (h : P.IsPlanarEmbedding ι)
    (hg : Function.LeftInverse g ι) {V : Set ℂ} (hV : IsOpen V) (hVr : V ⊆ range ι)
    {o : Manifold.Orientation (𝓡∂ 2) W.carrier} {x : P.carrier} (hx : ι x ∈ V)
    (hloc : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ jP x)
    (hor : P.orientation.PreservesAt o jP x) : IsPlaneDiffeoAt o (jP ∘ g) (ι x) := by
  have hι : IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ ι x :=
    h.isLocalDiffeomorphAt hV hVr hx
  have hcomp : (jP ∘ g) ∘ ι = jP := by
    funext y
    show jP (g (ι y)) = jP y
    rw [hg y]
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (jP ∘ g) (ι x) :=
    Manifold.isLocalDiffeomorphAt_of_comp_right hι (by rw [hcomp]; exact hloc)
  exact ⟨h1, Manifold.Orientation.PreservesAt.of_comp_right (h.preserves x)
    (by rw [hcomp]; exact hor) (h1.mdifferentiableAt (by simp))
    (hι.mdifferentiableAt (by simp))⟩

end Piece

/-! ### The complex conjugation -/

/-- The complex conjugation fixes the distance to the point `-1 / 4`. -/
theorem norm_conj_add_quarter (z : ℂ) : ‖Complex.conjCLE z + 1 / 4‖ = ‖z + 1 / 4‖ := by
  rw [← Complex.norm_conj (z + 1 / 4), map_add, map_div₀, map_one, Complex.conj_ofNat,
    Complex.conjCLE_apply]

/-- The complex conjugation fixes the distance to the point `1 / 4`. -/
theorem norm_conj_sub_quarter (z : ℂ) : ‖Complex.conjCLE z - 1 / 4‖ = ‖z - 1 / 4‖ := by
  rw [← Complex.norm_conj (z - 1 / 4), map_sub, map_div₀, map_one, Complex.conj_ofNat,
    Complex.conjCLE_apply]

/-- The complex conjugation maps the closed unit disc to itself. -/
theorem mapsTo_conj_closedBall :
    MapsTo Complex.conjCLE (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall 0 1) := by
  intro z hz
  rw [mem_closedBall_zero_iff] at hz ⊢
  rwa [Complex.conjCLE_apply, Complex.norm_conj]

/-- The complex conjugation maps the standard pair of pants of the plane to itself. -/
theorem mapsTo_conj_pantsDomain : MapsTo Complex.conjCLE pantsDomain pantsDomain := by
  rintro z ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.conjCLE_apply, Complex.norm_conj]
    exact h1
  · rw [norm_conj_add_quarter]
    exact h2
  · rw [norm_conj_sub_quarter]
    exact h3

/-- A local diffeomorphism of the plane into `W` which reverses the orientation, composed with
the complex conjugation, is an oriented local diffeomorphism. -/
theorem IsPlaneDiffeoAt.comp_conj {W : BordismB M N} {o : Manifold.Orientation (𝓡∂ 2) W.carrier}
    {d : ℂ → W.carrier} {z : ℂ} (hd : IsPlaneDiffeoAt (-o) d (Complex.conjCLE z)) :
    IsPlaneDiffeoAt o (d ∘ Complex.conjCLE) z := by
  refine hd.comp_of_det_neg
    (Filter.Eventually.of_forall fun _ => Complex.conjCLE.contDiff.contDiffAt) ?_
  rw [ContinuousLinearEquiv.fderiv]
  show LinearMap.det Complex.conjAe.toLinearMap < 0
  rw [Complex.det_conjAe]
  norm_num

/-- A map which is continuous and injective on the closed unit disc and an
orientation-reversing local diffeomorphism on the open disc becomes a raw disc after the complex
conjugation. -/
theorem isRawDisc_comp_conj {W : BordismB M N} {d : ℂ → W.carrier}
    (hc : ContinuousOn d (Metric.closedBall 0 1)) (hi : InjOn d (Metric.closedBall 0 1))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, IsPlaneDiffeoAt (-W.orientation) d z) :
    IsRawDisc W (d ∘ Complex.conjCLE) := by
  refine ⟨hc.comp Complex.conjCLE.continuous.continuousOn mapsTo_conj_closedBall,
    hi.comp Complex.conjCLE.injective.injOn mapsTo_conj_closedBall,
    fun z hz => IsPlaneDiffeoAt.comp_conj (hd _ ?_)⟩
  rw [mem_ball_zero_iff] at hz ⊢
  rwa [Complex.conjCLE_apply, Complex.norm_conj]

/-- A map which is continuous and injective on the standard pair of pants of the plane and an
orientation-reversing local diffeomorphism at its interior points becomes a raw pair of pants
after the complex conjugation. -/
theorem isRawPants_comp_conj {W : BordismB M N} {d : ℂ → W.carrier}
    (hc : ContinuousOn d pantsDomain) (hi : InjOn d pantsDomain)
    (hd : ∀ z : ℂ, ‖z‖ < 1 → 1 / 12 < ‖z + 1 / 4‖ → 1 / 12 < ‖z - 1 / 4‖ →
      IsPlaneDiffeoAt (-W.orientation) d z) :
    IsRawPants W (d ∘ Complex.conjCLE) := by
  refine ⟨hc.comp Complex.conjCLE.continuous.continuousOn mapsTo_conj_pantsDomain,
    hi.comp Complex.conjCLE.injective.injOn mapsTo_conj_pantsDomain,
    fun z h1 h2 h3 => IsPlaneDiffeoAt.comp_conj (hd _ ?_ ?_ ?_)⟩
  · rwa [Complex.conjCLE_apply, Complex.norm_conj]
  · rwa [norm_conj_add_quarter]
  · rwa [norm_conj_sub_quarter]

/-! ### The disc and the cap -/

/-- In the standard disc model every point of the unit circle is the image of a point of the
outgoing boundary. -/
theorem IsStandardDisc.exists_outCollar_eq {P : BordismB (ClosedOrientedManifold.empty 1) circle}
    {ι : P.carrier → ℂ} (h : IsStandardDisc P ι) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ q : EuclideanHalfSpace 1 × circle.carrier, q.1.1 0 = 0 ∧ ι (P.outCollar q) = z := by
  have hmem : z ∈ range ι := by
    rw [h.2.1, mem_closedBall_zero_iff, hz]
  obtain ⟨x, rfl⟩ := hmem
  obtain ⟨q, hq, rfl⟩ := (norm_eq_one_iff_of_isStandardDisc h x).1 hz
  exact ⟨q, hq, rfl⟩

/-- **The raw disc of a standard disc model.**  A continuous injective map `jP` of a bordism
with the standard disc model into `W`, which off the boundary is a local diffeomorphism carrying
the orientation to the orientation `o` of `W`, read in the plane through the model, is
continuous and injective on the closed unit disc and a local diffeomorphism carrying the
orientation of the plane to `o` on the open disc; the closed disc goes onto the image of `jP`
and the unit circle to the outgoing boundary. -/
theorem IsStandardDisc.exists_rawDisc {P : BordismB (ClosedOrientedManifold.empty 1) circle}
    {ι : P.carrier → ℂ} (h : IsStandardDisc P ι) {W : BordismB M N}
    (o : Manifold.Orientation (𝓡∂ 2) W.carrier) {jP : P.carrier → W.carrier}
    (hc : Continuous jP) (hinj : Function.Injective jP)
    (hloc : ∀ w, w ∉ (𝓡∂ 2).boundary P.carrier →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ jP w ∧ P.orientation.PreservesAt o jP w) :
    ∃ d : ℂ → W.carrier, ContinuousOn d (Metric.closedBall 0 1) ∧
      InjOn d (Metric.closedBall 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, IsPlaneDiffeoAt o d z) ∧
      d '' Metric.closedBall 0 1 = range jP ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∃ q : EuclideanHalfSpace 1 × circle.carrier, q.1.1 0 = 0 ∧
        d z = jP (P.outCollar q) := by
  have hne : Nonempty P.carrier := by
    have h0 : (0 : ℂ) ∈ range ι := by
      rw [h.2.1]
      exact Metric.mem_closedBall_self zero_le_one
    exact ⟨h0.choose⟩
  obtain ⟨g, hg⟩ := h.1.1.hasLeftInverse
  refine ⟨jP ∘ g, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h.2.1]
    exact h.1.continuousOn_comp_leftInverse hg hc
  · rw [← h.2.1]
    exact hinj.comp_injOn hg.rightInvOn_range.injOn
  · intro z hz
    have hzr : z ∈ range ι := by
      rw [h.2.1]
      exact Metric.ball_subset_closedBall hz
    obtain ⟨x, rfl⟩ := hzr
    have hx : x ∉ (𝓡∂ 2).boundary P.carrier := by
      have hi : (𝓡∂ 2).IsInteriorPoint x :=
        isInteriorPoint_of_isStandardDisc h (mem_ball_zero_iff.1 hz).ne
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hi
    exact h.1.isPlaneDiffeoAt_comp_leftInverse hg Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans h.2.1.ge) hz (hloc x hx).1 (hloc x hx).2
  · rw [← h.2.1]
    rw [image_comp, ← image_univ, hg.image_image, image_univ]
  · intro z hz
    obtain ⟨q, hq, rfl⟩ := h.exists_outCollar_eq hz
    exact ⟨q, hq, congrArg jP (hg _)⟩

/-- **The raw disc of the disc.**  A continuous injective map of the disc into `W`
which is an orientation-preserving local diffeomorphism off the boundary is a raw disc, read in
the standard model; the unit circle is the outgoing boundary. -/
theorem exists_isRawDisc_disc {W : BordismB M N} {jP : disc.carrier → W.carrier}
    (hc : Continuous jP) (hinj : Function.Injective jP)
    (hloc : ∀ w, w ∉ (𝓡∂ 2).boundary disc.carrier →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ jP w ∧
        disc.orientation.PreservesAt W.orientation jP w) :
    ∃ d : ℂ → W.carrier, IsRawDisc W d ∧ d '' Metric.closedBall 0 1 = range jP ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∃ q : EuclideanHalfSpace 1 × circle.carrier, q.1.1 0 = 0 ∧
        d z = jP (disc.outCollar q) := by
  obtain ⟨ι, hι⟩ := disc_spec
  obtain ⟨d, h1, h2, h3, h4, h5⟩ := hι.exists_rawDisc W.orientation hc hinj hloc
  exact ⟨d, ⟨h1, h2, h3⟩, h4, h5⟩

/-- **The raw disc of the cap.**  The same for the cap; the unit circle is the incoming
boundary.  (The cap is the disc with the opposite orientation: compose with the complex
conjugation.) -/
theorem exists_isRawDisc_cap {W : BordismB M N} {jP : cap.carrier → W.carrier}
    (hc : Continuous jP) (hinj : Function.Injective jP)
    (hloc : ∀ w, w ∉ (𝓡∂ 2).boundary cap.carrier →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ jP w ∧
        cap.orientation.PreservesAt W.orientation jP w) :
    ∃ d : ℂ → W.carrier, IsRawDisc W d ∧ d '' Metric.closedBall 0 1 = range jP ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∃ q : EuclideanHalfSpace 1 × circle.carrier, q.1.1 0 = 0 ∧
        d z = jP (cap.inCollar q) := by
  obtain ⟨ι, hι⟩ := disc_spec
  have hloc' : ∀ w, w ∉ (𝓡∂ 2).boundary disc.carrier →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ jP w ∧
        disc.orientation.PreservesAt (-W.orientation) jP w := fun w hw =>
    ⟨(hloc w hw).1, Manifold.Orientation.PreservesAt.of_neg_left (hloc w hw).2⟩
  obtain ⟨d, h1, h2, h3, h4, h5⟩ :=
    hι.exists_rawDisc (P := disc) (-W.orientation) (jP := jP) hc hinj hloc'
  refine ⟨d ∘ Complex.conjCLE, isRawDisc_comp_conj h1 h2 h3, ?_, ?_⟩
  · rw [Complex.image_comp_conjCLE d mapsTo_conj_closedBall]
    exact h4
  · intro z hz
    exact h5 (Complex.conjCLE z) (by rwa [Complex.conjCLE_apply, Complex.norm_conj])

/-! ### The pair of pants and the reversed pair of pants -/

/-- In the standard pair of pants model every point of the unit circle is the image of a point
of the outgoing boundary. -/
theorem IsStandardPants.exists_outCollar_eq {P : BordismB (circle.sum circle) circle}
    {ι : P.carrier → ℂ} (h : IsStandardPants P ι) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ q : EuclideanHalfSpace 1 × circle.carrier, q.1.1 0 = 0 ∧ ι (P.outCollar q) = z := by
  have h0 : (Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0 = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  set w : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ with hw
  have e : ι (P.outCollar (Manifold.halfLineMk 0, w)) =
      ((1 - Real.arctan ((Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0) / Real.pi : ℝ) : ℂ)
        * (w : ℂ) := h.2.2.2.2 (Manifold.halfLineMk 0, w)
  rw [h0, Real.arctan_zero, zero_div, sub_zero, Complex.ofReal_one, one_mul] at e
  exact ⟨(Manifold.halfLineMk 0, w), h0, e⟩

/-- In the standard pair of pants model every point of the two inner circles is the image of a
point of the incoming boundary. -/
theorem IsStandardPants.exists_inCollar_eq {P : BordismB (circle.sum circle) circle}
    {ι : P.carrier → ℂ} (h : IsStandardPants P ι) {z : ℂ}
    (hz : ‖z + 1 / 4‖ = 1 / 12 ∨ ‖z - 1 / 4‖ = 1 / 12) :
    ∃ q : EuclideanHalfSpace 1 × (circle.sum circle).carrier, q.1.1 0 = 0 ∧
      ι (P.inCollar q) = z := by
  have h0 : (Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0 = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  rcases hz with hz | hz
  · have hn : ‖12 * (z + 1 / 4)‖ = 1 := by
      rw [norm_mul, hz]
      norm_num
    set w : Circle := ⟨12 * (z + 1 / 4), mem_sphere_zero_iff_norm.2 hn⟩ with hw
    have e : ι (P.inCollar (Manifold.halfLineMk 0, Sum.inl w)) = -1 / 4 +
        (((1 + Real.arctan ((Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0) / Real.pi) / 12
          : ℝ) : ℂ) * (w : ℂ) := h.2.2.1 (Manifold.halfLineMk 0, w)
    rw [h0, Real.arctan_zero, zero_div] at e
    refine ⟨(Manifold.halfLineMk 0, Sum.inl w), h0, e.trans ?_⟩
    change -1 / 4 + (((1 + 0) / 12 : ℝ) : ℂ) * (12 * (z + 1 / 4)) = z
    push_cast
    ring
  · have hn : ‖12 * (z - 1 / 4)‖ = 1 := by
      rw [norm_mul, hz]
      norm_num
    set w : Circle := ⟨12 * (z - 1 / 4), mem_sphere_zero_iff_norm.2 hn⟩ with hw
    have e : ι (P.inCollar (Manifold.halfLineMk 0, Sum.inr w)) = 1 / 4 +
        (((1 + Real.arctan ((Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0) / Real.pi) / 12
          : ℝ) : ℂ) * (w : ℂ) := h.2.2.2.1 (Manifold.halfLineMk 0, w)
    rw [h0, Real.arctan_zero, zero_div] at e
    refine ⟨(Manifold.halfLineMk 0, Sum.inr w), h0, e.trans ?_⟩
    change 1 / 4 + (((1 + 0) / 12 : ℝ) : ℂ) * (12 * (z - 1 / 4)) = z
    push_cast
    ring

/-- The set of the interior points of the standard pair of pants of the plane is open. -/
theorem isOpen_pantsInterior :
    IsOpen {z : ℂ | ‖z‖ < 1 ∧ 1 / 12 < ‖z + 1 / 4‖ ∧ 1 / 12 < ‖z - 1 / 4‖} := by
  have h1 : Continuous fun z : ℂ => ‖z + 1 / 4‖ := by fun_prop
  have h2 : Continuous fun z : ℂ => ‖z - 1 / 4‖ := by fun_prop
  exact (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2))

/-- **The raw pair of pants of a standard pair of pants model.**  A continuous injective map
`jP` of a bordism with the standard pair of pants model into `W`, which off the boundary is a
local diffeomorphism carrying the orientation to the orientation `o` of `W`, read in the plane
through the model, is continuous and injective on the standard pair of pants of the plane and a
local diffeomorphism carrying the orientation of the plane to `o` at its interior points; the
pair of pants goes onto the image of `jP`, the two inner circles to the incoming boundary and
the unit circle to the outgoing boundary. -/
theorem IsStandardPants.exists_rawPants {P : BordismB (circle.sum circle) circle}
    {ι : P.carrier → ℂ} (h : IsStandardPants P ι) {W : BordismB M N}
    (o : Manifold.Orientation (𝓡∂ 2) W.carrier) {jP : P.carrier → W.carrier}
    (hc : Continuous jP) (hinj : Function.Injective jP)
    (hloc : ∀ w, w ∉ (𝓡∂ 2).boundary P.carrier →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ jP w ∧ P.orientation.PreservesAt o jP w) :
    ∃ d : ℂ → W.carrier, ContinuousOn d pantsDomain ∧ InjOn d pantsDomain ∧
      (∀ z : ℂ, ‖z‖ < 1 → 1 / 12 < ‖z + 1 / 4‖ → 1 / 12 < ‖z - 1 / 4‖ →
        IsPlaneDiffeoAt o d z) ∧
      d '' pantsDomain = range jP ∧
      (∀ z : ℂ, ‖z + 1 / 4‖ = 1 / 12 ∨ ‖z - 1 / 4‖ = 1 / 12 →
        ∃ q : EuclideanHalfSpace 1 × (circle.sum circle).carrier, q.1.1 0 = 0 ∧
          d z = jP (P.inCollar q)) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∃ q : EuclideanHalfSpace 1 × circle.carrier, q.1.1 0 = 0 ∧
        d z = jP (P.outCollar q) := by
  have hr : range ι = pantsDomain := h.2.1
  have hne : Nonempty P.carrier := h.connectedSpace.toNonempty
  obtain ⟨g, hg⟩ := h.1.1.hasLeftInverse
  refine ⟨jP ∘ g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hr]
    exact h.1.continuousOn_comp_leftInverse hg hc
  · rw [← hr]
    exact hinj.comp_injOn hg.rightInvOn_range.injOn
  · intro z h1 h2 h3
    have hVr : {z : ℂ | ‖z‖ < 1 ∧ 1 / 12 < ‖z + 1 / 4‖ ∧ 1 / 12 < ‖z - 1 / 4‖} ⊆
        range ι := by
      rw [hr]
      exact fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
    obtain ⟨x, rfl⟩ := hVr ⟨h1, h2, h3⟩
    have hx : x ∉ (𝓡∂ 2).boundary P.carrier := by
      rw [h.mem_boundary_iff]
      rintro (hb | hb | hb)
      · exact h1.ne hb
      · exact h2.ne' hb
      · exact h3.ne' hb
    exact h.1.isPlaneDiffeoAt_comp_leftInverse hg isOpen_pantsInterior hVr ⟨h1, h2, h3⟩
      (hloc x hx).1 (hloc x hx).2
  · rw [← hr]
    rw [image_comp, ← image_univ, hg.image_image, image_univ]
  · intro z hz
    obtain ⟨q, hq, rfl⟩ := h.exists_inCollar_eq hz
    exact ⟨q, hq, congrArg jP (hg _)⟩
  · intro z hz
    obtain ⟨q, hq, rfl⟩ := h.exists_outCollar_eq hz
    exact ⟨q, hq, congrArg jP (hg _)⟩

/-- **The raw pair of pants of the pair of pants.**  A continuous injective map of the
pair of pants into `W` which is an orientation-preserving local diffeomorphism off the boundary
is a raw pair of pants, read in the standard model; the two inner circles are the incoming
boundary and the unit circle is the outgoing boundary. -/
theorem exists_isRawPants_pants {W : BordismB M N} {jP : pants.carrier → W.carrier}
    (hc : Continuous jP) (hinj : Function.Injective jP)
    (hloc : ∀ w, w ∉ (𝓡∂ 2).boundary pants.carrier →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ jP w ∧
        pants.orientation.PreservesAt W.orientation jP w) :
    ∃ d : ℂ → W.carrier, IsRawPants W d ∧ d '' pantsDomain = range jP ∧
      (∀ z ∈ pantsDomain, ‖z + 1 / 4‖ = 1 / 12 ∨ ‖z - 1 / 4‖ = 1 / 12 →
        ∃ q : EuclideanHalfSpace 1 × (circle.sum circle).carrier, q.1.1 0 = 0 ∧
          d z = jP (pants.inCollar q)) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∃ q : EuclideanHalfSpace 1 × circle.carrier, q.1.1 0 = 0 ∧
        d z = jP (pants.outCollar q) := by
  obtain ⟨ι, hι⟩ := pants_spec
  obtain ⟨d, h1, h2, h3, h4, h5, h6⟩ := hι.exists_rawPants W.orientation hc hinj hloc
  exact ⟨d, ⟨h1, h2, h3⟩, h4, fun z _ hz => h5 z hz, h6⟩

/-- **The raw pair of pants of the reversed pair of pants.**  The same for the
reversed pair of pants; the unit circle is the incoming boundary and the two inner circles are
the outgoing boundary.  (Compose with the complex conjugation.) -/
theorem exists_isRawPants_copants {W : BordismB M N} {jP : copants.carrier → W.carrier}
    (hc : Continuous jP) (hinj : Function.Injective jP)
    (hloc : ∀ w, w ∉ (𝓡∂ 2).boundary copants.carrier →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ jP w ∧
        copants.orientation.PreservesAt W.orientation jP w) :
    ∃ d : ℂ → W.carrier, IsRawPants W d ∧ d '' pantsDomain = range jP ∧
      (∀ z ∈ pantsDomain, ‖z + 1 / 4‖ = 1 / 12 ∨ ‖z - 1 / 4‖ = 1 / 12 →
        ∃ q : EuclideanHalfSpace 1 × (circle.sum circle).carrier, q.1.1 0 = 0 ∧
          d z = jP (copants.outCollar q)) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∃ q : EuclideanHalfSpace 1 × circle.carrier, q.1.1 0 = 0 ∧
        d z = jP (copants.inCollar q) := by
  obtain ⟨ι, hι⟩ := pants_spec
  have hloc' : ∀ w, w ∉ (𝓡∂ 2).boundary pants.carrier →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ jP w ∧
        pants.orientation.PreservesAt (-W.orientation) jP w := fun w hw =>
    ⟨(hloc w hw).1, Manifold.Orientation.PreservesAt.of_neg_left (hloc w hw).2⟩
  obtain ⟨d, h1, h2, h3, h4, h5, h6⟩ :=
    hι.exists_rawPants (P := pants) (-W.orientation) (jP := jP) hc hinj hloc'
  refine ⟨d ∘ Complex.conjCLE, isRawPants_comp_conj h1 h2 h3, ?_, ?_, ?_⟩
  · rw [Complex.image_comp_conjCLE d mapsTo_conj_pantsDomain]
    exact h4
  · intro z _ hz
    refine h5 (Complex.conjCLE z) ?_
    rwa [norm_conj_add_quarter, norm_conj_sub_quarter]
  · intro z hz
    exact h6 (Complex.conjCLE z) (by rwa [Complex.conjCLE_apply, Complex.norm_conj])

end BordismB
