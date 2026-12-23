/-
The double of the exterior of the figure-eight knot as a zero surgery.
-/
import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Knot.SumFilling
import Canon.Bridge.Proofs.LMO.SurgeryExistence
import Canon.Bridge.Proofs.Surgery.ZeroSurgery
import Canon.Knot.FigureEight
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Knot.FigureEightInversion
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumExists
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Model
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.MirrorSurface
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.GeneralPosition.SmoothModel

/-!
# The double of the exterior of the figure-eight knot

Zero surgery on the connected sum of a knot and its mirror image is two exteriors of the knot,
one of them reflected, glued along their boundary tori.  For the figure-eight knot the inversions
of the exterior turn the gluing into the identity: zero surgery on the sum is the double of the
exterior.

## Main results

* `Knot.exists_doubledExterior_presentation`
-/

noncomputable section

open Set Topology Metric Function
open scoped Manifold ContDiff ComplexConjugate Real

namespace Knot

open Canon (Torus SolidTorus IsTube)

namespace Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K)

/-- The boundary torus of the exterior of a tube, with the circle coordinate first. -/
def exteriorPoint (p : Torus) : T.exterior :=
  ⟨T.solidTorus (Canon.SolidTorus.boundaryMap p), by
    rw [← T.knotExterior_solidTorus]
    exact (T.isTube_solidTorus.isTubeFamily.boundaryTorus () p).2⟩

/-- A homeomorphism of the sphere which reflects both coordinates of the solid torus, with a
constant shift along the core, restricts to the exterior. -/
theorem exists_exteriorHomeomorph_of_rev {c : ℝ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → g (T 0 (t, w)) = T 0 (c - t, conj w)) :
    ∃ e : T.exterior ≃ₜ T.exterior, ∀ p : Torus,
      e (T.exteriorPoint p) = T.exteriorPoint (Circle.exp c * p.1⁻¹, p.2⁻¹) := by
  have hmem : ∀ x, x ∈ T.openTube ↔ g x ∈ T.openTube := fun x => by
    simp only [openTube, mem_iUnion, mem_image, Fin.exists_fin_one]
    constructor
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      exact ⟨(c - t, conj w), ⟨mem_univ _, by simpa using hw'⟩, (hg t w hw'.le).symm⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, e⟩
      have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      refine ⟨(c - t, conj w), ⟨mem_univ _, by simpa using hw'⟩, g.injective ?_⟩
      rw [hg _ _ (by simpa using hw'.le), ← e, sub_sub_cancel, Complex.conj_conj]
  refine ⟨g.subtype fun x => not_congr (hmem x), fun p => Subtype.ext ?_⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
  show g (T.solidTorus (Canon.SolidTorus.boundaryMap p)) =
    T.circleTube 0 (Circle.exp c * p.1⁻¹, ((p.2⁻¹ : Circle) : ℂ))
  rw [← ht, ← Circle.exp_neg, ← Circle.exp_add, ← sub_eq_add_neg, T.circleTube_exp,
    Circle.coe_inv_eq_conj, ← hg t _ (Circle.norm_coe _).le]
  refine congrArg g ?_
  show T.circleTube 0 (p.1, (p.2 : ℂ)) = _
  rw [← ht, T.circleTube_exp]

end Tube

/-- **The double of the exterior of the figure-eight knot is a zero surgery.**  For a zero-framed
oriented tube of the figure-eight knot there are a connected sum of the knot and its mirror image,
a framed knot of framing zero on it and a manifold presented by it which is two copies of the
exterior glued along the boundary torus by the identity. -/
theorem exists_doubledExterior_presentation (T : Tube figureEight.toSphere)
    (h0 : T.IsZeroFramed) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ (K : Canon.Knot) (F : Canon.SpatialFramedLink) (N : Canon.ClosedOrientedManifold 3),
      Canon.Knot.IsConnectedSum figureEight.toPeriodOneKnot
        ⟨figureEight.toPeriodOneKnot.1.mirror, figureEight.toPeriodOneKnot.2⟩ K ∧
      F.toLink = K.1 ∧ (∀ i, F.framingNumber i = 0) ∧
      F.IsSurgeryPresentation N.orientation ∧
      ∃ g₁ g₂ : T.exterior → N.carrier, IsClosedEmbedding g₁ ∧ IsClosedEmbedding g₂ ∧
        range g₁ ∪ range g₂ = univ ∧
        ∀ x y, g₁ x = g₂ y ↔ x = y ∧ x ∈ range T.exteriorPoint := by
  set K₁ : Canon.Knot := figureEight.toPeriodOneKnot
  set K₂ : Canon.Knot := ⟨K₁.1.mirror, K₁.2⟩
  obtain ⟨K, hK⟩ := Canon.Knot.exists_isConnectedSum K₁ K₂
  obtain ⟨τ₁, τ₂, τ, h₁, h₂, h, ⟨ho₁, hS₁, -, hc₁⟩, ⟨ho₂, hS₂, -, hc₂⟩, ⟨ho, hS, -, hc⟩,
    i₁, i₂, hsplit⟩ := hK.exists_exteriorSplitting
  have himg : K₁.1.sphereImage = figureEight.toSphere.carrier :=
    Link.sphereImage_toPeriodOne figureEight
  -- the framed knot and the manifold it presents
  obtain ⟨v, hv, hf⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply K.1 fun _ => 0
  let F : Canon.SpatialFramedLink := ⟨K.1, v, hv⟩
  let e : Fin 1 ≃ Fin F.numComponents := finCongr K.2.symm
  let L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨Link.ofPeriodOne F.toLink e, fun _ => 0⟩
  obtain ⟨N, hN, hsurg⟩ := Kirby.exists_isSurgeryPresentation_and_isSurgery
    (L := L) (F := F) (e := e) rfl fun i => (hf (e i)).symm
  obtain ⟨S, hS0, hdehn⟩ := hsurg.exists_isDehnSurgery
  have hzero : S.IsZeroFramed :=
    (Tube.isZeroFramed_iff_sphereLinkingNumber_corePair S).2 hS0
  have hcar : L.toSphere.toLink.carrier = K.1.sphereImage := by
    rw [show L.toSphere.toLink = (Link.ofPeriodOne F.toLink e).toSphere from rfl,
      ← Link.sphereImage_toPeriodOne]
    refine congrArg (Canon.toSphereThree '' ·) ?_
    rw [Link.image_toPeriodOne]
    ext x
    simp only [Link.carrier, Canon.Link.image, mem_iUnion, mem_range, Link.ofPeriodOne_apply]
    refine ⟨fun ⟨i, t, ht⟩ => ⟨e i, _, ht⟩, fun ⟨i, t, ht⟩ => ⟨e.symm i, 2 * π * t, ?_⟩⟩
    rw [e.apply_symm_apply, inv_mul_cancel_left₀ (by positivity)]
    exact ht
  have hzs : Canon.IsZeroSurgery K.1.sphereImage N.carrier :=
    hcar ▸ hdehn.isZeroSurgery hzero
  obtain ⟨hτ', j, k₀, hfill⟩ := hzs.isDehnSurgery_longitude ho hS hc
  obtain ⟨φ, hφ⟩ := hfill.exists_gluingMap ()
  let swap : Torus ≃ₜ Torus := Homeomorph.prodComm Circle Circle
  have hswap : (Canon.Slope.ofCoprime 0 1 isCoprime_one_right).IsRepresentedBy
      (swap '' Canon.SolidTorus.meridian) := by
    refine Canon.Slope.ofCoprime_isRepresentedBy _ (Set.ext fun p => ?_)
    obtain ⟨a, b⟩ := p
    simp [swap, Canon.SolidTorus.meridian, Canon.torusCurve]
  obtain ⟨Ψ, hΨ⟩ := Canon.exists_extension_of_isRepresentedBy
    (hfill.isRepresentedBy_gluingMap () hφ) hswap
  let k : SolidTorus → N.carrier := k₀ () ∘ Ψ.symm
  have hmer : ∀ z w : Circle, k (Canon.SolidTorus.boundaryMap (w, z)) =
      j (h.exteriorTorusMap (z, w)) := fun z w => by
    have e1 : Canon.SolidTorus.boundaryMap (w, z) =
        Ψ (Canon.SolidTorus.boundaryMap (φ.symm (z, w))) := by
      rw [hΨ, φ.apply_symm_apply]
      rfl
    show k₀ () (Ψ.symm _) = _
    rw [e1, Ψ.symm_apply_apply, ← hφ, φ.apply_symm_apply]
    rfl
  have hk : IsClosedEmbedding k :=
    (hfill.isClosedEmbedding_solidTorus ()).comp Ψ.symm.isClosedEmbedding
  have hrange : range k = range (k₀ ()) := Ψ.symm.surjective.range_comp _
  have hinter : range j ∩ range k ⊆ k '' Canon.SolidTorus.boundary := by
    rw [hrange, hfill.inter_eq]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨Canon.SolidTorus.boundaryMap (swap.symm (φ t)), ⟨_, rfl⟩,
      congrArg (k₀ ()) (Ψ.symm_apply_eq.2 (hΨ t).symm)⟩
  obtain ⟨f₁, f₂, hf₁, hf₂, hcover, heq⟩ := hsplit.exists_embeddings_of_longitude_filling
    hfill.isClosedEmbedding hk (by
      rw [hrange, ← hfill.union_eq_univ]
      exact congrArg _ (iUnion_const (range (k₀ ()))).symm) hinter hmer
  -- the two sides as copies of the exterior of the given tube
  obtain ⟨g₀, hg₀⟩ := exists_homeomorph_figureEight_tube_rev T hT (Or.inl rfl)
  obtain ⟨gπ, hgπ⟩ := exists_homeomorph_figureEight_tube_rev T hT (Or.inr rfl)
  obtain ⟨R₀, hR₀⟩ := T.exists_exteriorHomeomorph_of_rev hg₀
  obtain ⟨Rπ, hRπ⟩ := T.exists_exteriorHomeomorph_of_rev hgπ
  have hexp : Circle.exp π * Circle.exp π = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  obtain ⟨s₁, a₁, hs₁, ha₁⟩ := T.exists_exteriorHomeomorph_of_preferred h0 hT h₁ ho₁ hS₁
    (hc₁.trans himg)
  have hpoint : ∀ (s : ℤ) (x : T.exterior) (p : Torus),
      (x : sphere _ _) = T 0 (Complex.arg ((p.1 ^ s : Circle) : ℂ), ((p.2 ^ s : Circle) : ℂ)) →
        x = T.exteriorPoint (p.1 ^ s, p.2 ^ s) := fun s x p hx =>
    Subtype.ext hx
  obtain ⟨b₁, hb₁⟩ : ∃ b : Canon.knotExterior τ₁ ≃ₜ T.exterior,
      ∀ z w, b (h₁.exteriorTorusMap (z, w)) = T.exteriorPoint (z, w) := by
    rcases hs₁ with rfl | rfl
    · exact ⟨a₁, fun z w => by
        have := hpoint 1 _ (z, w) (ha₁ (z, w))
        simp only [zpow_one] at this
        exact this⟩
    · refine ⟨a₁.trans R₀, fun z w => ?_⟩
      have := hpoint (-1) _ (z, w) (ha₁ (z, w))
      show R₀ (a₁ (h₁.isTubeFamily.boundaryTorus () (z, w))) = _
      rw [this, hR₀]
      simp
  have hm₂ := Canon.isTube_mirrorTube h₂
  obtain ⟨s₂, a₂, hs₂, ha₂⟩ := T.exists_exteriorHomeomorph_of_preferred h0 hT hm₂
    (Canon.isOrientationPreservingTube_mirrorTube ho₂) (Canon.isSeifertFramed_mirrorTube hS₂) (by
      rw [Canon.tubeCore_mirrorTube, hc₂, Canon.Link.sphereImage_mirror, ← image_comp, ← himg]
      exact (congrArg (· '' K₁.1.sphereImage)
        (funext fun x => Canon.sphereFlip.symm_apply_apply x)).trans (image_id _))
  obtain ⟨b₂, hb₂⟩ : ∃ b : Canon.knotExterior τ₂ ≃ₜ T.exterior, ∀ z w,
      b (h₂.exteriorTorusMap (z, w)) = T.exteriorPoint (Circle.exp π * z⁻¹, w) := by
    have key : ∀ z w, a₂ (Canon.mirrorExterior τ₂ (h₂.exteriorTorusMap (z, w))) =
        T.exteriorPoint (z ^ s₂, (w⁻¹) ^ s₂) := fun z w => by
      refine hpoint s₂ _ (z, w⁻¹) ?_
      rw [← ha₂ (z, w⁻¹)]
      exact congrArg (fun x => ((a₂ x : T.exterior) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (Canon.boundaryTorus_mirrorTube h₂ (z, w)).symm
    rcases hs₂ with rfl | rfl
    · refine ⟨((Canon.mirrorExterior τ₂).trans a₂).trans Rπ, fun z w => ?_⟩
      show Rπ (a₂ (Canon.mirrorExterior τ₂ (h₂.exteriorTorusMap (z, w)))) = _
      rw [key, hRπ]
      simp
    · refine ⟨(((Canon.mirrorExterior τ₂).trans a₂).trans Rπ).trans R₀, fun z w => ?_⟩
      show R₀ (Rπ (a₂ (Canon.mirrorExterior τ₂ (h₂.exteriorTorusMap (z, w))))) = _
      rw [key, hRπ, hR₀]
      simp [inv_eq_of_mul_eq_one_right hexp, mul_comm z⁻¹]
  refine ⟨K, F, N, hK, rfl, hf, hN, f₁ ∘ b₁.symm, f₂ ∘ b₂.symm, hf₁.comp b₁.symm.isClosedEmbedding,
    hf₂.comp b₂.symm.isClosedEmbedding, ?_, fun x y => ?_⟩
  · rw [b₁.symm.surjective.range_comp, b₂.symm.surjective.range_comp, hcover]
  have hflip : ∀ z z' : Circle, (z' : ℂ) = -conj (z : ℂ) → Circle.exp π * z'⁻¹ = z := by
    intro z z' hz
    refine Circle.ext ?_
    rw [Circle.coe_mul, Circle.coe_inv_eq_conj, hz, Circle.coe_exp, Complex.exp_pi_mul_I]
    simp
  rw [Function.comp_apply, Function.comp_apply, heq]
  constructor
  · rintro ⟨z, z', w, hz, hx, hy⟩
    have hx' : x = T.exteriorPoint (z, w) := by
      rw [← hb₁, ← hx, b₁.apply_symm_apply]
    refine ⟨?_, _, hx'.symm⟩
    rw [hx', ← b₂.apply_symm_apply y, hy, hb₂, hflip z z' hz]
  · rintro ⟨rfl, ⟨z, w⟩, rfl⟩
    refine ⟨z, Circle.exp π * z⁻¹, w, ?_, ?_, ?_⟩
    · rw [Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_exp, Complex.exp_pi_mul_I]
      simp
    · rw [b₁.symm_apply_eq, hb₁]
    · rw [b₂.symm_apply_eq, hb₂, mul_inv_rev, inv_inv, ← inv_eq_of_mul_eq_one_right hexp,
        mul_comm z, mul_inv_cancel_left]

end Knot

end
