/-
Disjoint flat discs below the plane are determined by their rims.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.BandIsotopy
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Knot.FibrewiseIsotopy
import Canon.Lemmas.SkeinStructure.Sector.Transverse
import Canon.Lemmas.Topology.FiniteUnionComponents
import Canon.Manifold3.Hierarchy.Proofs.First.SimplyConnectedTwoSided
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Discs below the plane with given rims

The discs of an all-`A` state surface lie below the projection plane, which they meet in their rims.
Two families of such discs with the same rims are carried onto one another by a homeomorphism of
space that fixes the points on and above the plane.

By the planar Schoenflies theorem one rim may be taken to be the unit circle.  Near a point of it
the disc is a half plane perpendicular to the plane, so it is locally bicollared in a half ball;
being simply connected it has a collar, and discs with collars in a ball are determined by their
rims.

## Main definitions

* `StatementNotions.StateSurfaceGuts.lowerBall`: the half ball below the plane.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_discChart`: the disc at its rim.
* `StatementNotions.StateSurfaceGuts.exists_discCollar`: the collar of a disc in a half ball.
* `StatementNotions.StateSurfaceGuts.exists_homeomorph_lowerDiscs`: the homeomorphism.
-/

open Set Metric Topology

noncomputable section

namespace StatementNotions.StateSurfaceGuts

/-- The exchange of coordinates under the polar chart. -/
private def polarFrame : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) where
  toFun p := (⟨p.1.re, p.2⟩, -p.1.im)
  invFun q := (⟨q.1.re, -q.2⟩, q.1.im)
  left_inv p := by simp
  right_inv q := by simp
  continuous_toFun := by
    refine Continuous.prodMk ?_ (by fun_prop)
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (by fun_prop : Continuous fun p : ℂ × ℝ => (p.1.re, p.2))
  continuous_invFun := by
    refine Continuous.prodMk ?_ (by fun_prop)
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (by fun_prop : Continuous fun p : ℂ × ℝ => (p.1.re, -p.2))

/-- The chart of `ℂ × ℝ` at a point `z₀` of the plane with the logarithm of the radius, the depth
below the plane and the angle for coordinates. -/
private def polarChart (z₀ : ℂ) (h : z₀ ≠ 0) : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) :=
  polarFrame.toOpenPartialHomeomorph.trans
    ((Complex.expOpenPartialHomeomorph.transHomeomorph (Homeomorph.mulLeft₀ z₀ h)).prod
      (OpenPartialHomeomorph.refl ℝ))

private theorem polarChart_apply {z₀ : ℂ} (h : z₀ ≠ 0) (p : ℂ × ℝ) :
    polarChart z₀ h p = (z₀ * Complex.exp ⟨p.1.re, p.2⟩, -p.1.im) := rfl

private theorem mem_polarChart_source {z₀ : ℂ} (h : z₀ ≠ 0) {p : ℂ × ℝ} :
    p ∈ (polarChart z₀ h).source ↔ p.2 ∈ Ioo (-Real.pi) Real.pi := by
  simp [polarChart, polarFrame, Complex.expOpenPartialHomeomorph]

/-- A flat disc below the plane whose rim is the unit circle of the plane is near each point of the
rim a half plane perpendicular to the plane. -/
theorem exists_rimChart {e : ℂ × ℝ → ℂ × ℝ} (he : IsOpenEmbedding e)
    (hrim : ∀ z : ℂ, ‖z‖ = 1 → e (z, 0) = (z, 0)) (hlow : ∀ z : ℂ, ‖z‖ < 1 → (e (z, 0)).2 < 0)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) :
    ∃ T : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), 0 ∈ T.source ∧ T 0 = (z₀, 0) ∧
      ∀ q ∈ T.source, ((T q).2 ≤ 0 ↔ 0 ≤ q.1.im) ∧
        ((∃ z : ℂ, ‖z‖ ≤ 1 ∧ e (z, 0) = T q) ↔ q.1.re = 0 ∧ 0 ≤ q.1.im) := by
  have h0 : z₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hz₀]; exact one_ne_zero)
  let P := polarChart z₀ h0
  let N : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := (Homeomorph.neg ℂ).prodCongr (Homeomorph.refl ℝ)
  let Q := N.toOpenPartialHomeomorph.trans P
  let E := he.toOpenPartialHomeomorph e
  let G := (P.trans E.symm).trans Q.symm
  have hP : ∀ p, P p = (z₀ * Complex.exp ⟨p.1.re, p.2⟩, -p.1.im) := polarChart_apply h0
  have hQ : ∀ p, Q p = (z₀ * Complex.exp ⟨-p.1.re, p.2⟩, p.1.im) := fun p => by
    show P (-p.1, p.2) = _
    rw [hP]
    simp
  have hPn : ∀ p, ‖(P p).1‖ = Real.exp p.1.re := fun p => by
    rw [hP, norm_mul, hz₀, one_mul, Complex.norm_exp]
  have hQn : ∀ p, ‖(Q p).1‖ = Real.exp (-p.1.re) := fun p => by
    rw [hQ, norm_mul, hz₀, one_mul, Complex.norm_exp]
  have hPs : ∀ p, p ∈ P.source ↔ p.2 ∈ Ioo (-Real.pi) Real.pi := fun p => mem_polarChart_source h0
  have hQs : ∀ p, p ∈ Q.source ↔ p.2 ∈ Ioo (-Real.pi) Real.pi := fun p => by
    simp [Q, N, hPs]
  have hGs : ∀ p, p ∈ G.source ↔ p ∈ P.source ∧ P p ∈ range e ∧ E.symm (P p) ∈ Q.target :=
    fun p => by simp [G, E, and_assoc]
  have heG : ∀ p ∈ G.source, e (Q (G p)) = P p := fun p hp => by
    obtain ⟨-, h2, h3⟩ := (hGs p).1 hp
    show e (Q (Q.symm (E.symm (P p)))) = P p
    rw [Q.right_inv h3]
    exact E.right_inv (by simpa [E] using h2)
  have haxis : ∀ y : ℝ, P (0, y) = Q (0, y) ∧ e (Q (0, y)) = P (0, y) := fun y => by
    have h1 : P (0, y) = Q (0, y) := by rw [hP, hQ]; simp
    have h2 : (Q (0, y)).2 = 0 := by rw [hQ]; simp
    refine ⟨h1, ?_⟩
    rw [h1]
    have := hrim (Q (0, y)).1 (by rw [hQn]; simp)
    rwa [← h2, Prod.mk.eta] at this
  have hEsymm : ∀ p, E.symm (e p) = p := fun p => E.left_inv (by simp [E])
  have hG : ∀ y : ℝ, ((0 : ℂ), y) ∈ P.source → ((0 : ℂ), y) ∈ G.source ∧ G (0, y) = (0, y) := by
    intro y hy
    have hys : ((0 : ℂ), y) ∈ Q.source := (hQs _).2 ((hPs _).1 hy)
    have h1 : E.symm (P (0, y)) = Q (0, y) := by rw [← (haxis y).2, hEsymm]
    refine ⟨(hGs _).2 ⟨hy, ⟨_, (haxis y).2⟩, h1 ▸ Q.map_source hys⟩, ?_⟩
    show Q.symm (E.symm (P (0, y))) = _
    rw [h1, Q.left_inv hys]
  have h0P : (0 : ℂ × ℝ) ∈ P.source := (hPs _).2 (by simp [Real.pi_pos])
  have hdisc : ∀ p ∈ G.source, (∃ z : ℂ, ‖z‖ ≤ 1 ∧ e (z, 0) = P p) ↔
      (G p).1.im = 0 ∧ 0 ≤ (G p).1.re := by
    intro p hp
    constructor
    · rintro ⟨z, hz, hzp⟩
      have h1 : Q (G p) = (z, 0) := he.injective ((heG p hp).trans hzp.symm)
      have h2 := hQn (G p)
      rw [h1] at h2
      rw [hQ] at h1
      refine ⟨congrArg Prod.snd h1, ?_⟩
      have h3 : Real.exp (-(G p).1.re) ≤ 1 := h2 ▸ hz
      rw [Real.exp_le_one_iff] at h3
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨(Q (G p)).1, ?_, ?_⟩
      · rw [hQn, Real.exp_le_one_iff]
        linarith
      · rw [← heG p hp]
        congr 1
        exact Prod.ext rfl (by rw [hQ]; exact h1.symm)
  have hlowG : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), p.1.im ≤ 0 → (G p).1.im = 0 → 0 ≤ (G p).1.re → p.1 = 0 := by
    filter_upwards [G.open_source.mem_nhds (hG 0 h0P).1] with p hp hi h1 h2
    obtain ⟨z, hz, hzp⟩ := (hdisc p hp).2 ⟨h1, h2⟩
    have hpz : (P p).2 = -p.1.im := by rw [hP]
    rcases hz.lt_or_eq with hz | hz
    · have := hlow z hz
      rw [hzp, hpz] at this
      linarith
    · rw [hrim z hz] at hzp
      have h3 := hPn p
      rw [← hzp, hz, eq_comm, Real.exp_eq_one_iff] at h3
      rw [← hzp] at hpz
      exact Complex.ext h3 (neg_eq_zero.1 hpz.symm)
  obtain ⟨Ψ, hΨ0, hΨt, hΨ⟩ := SkeinStructure.exists_transverse G (hG 0 h0P).1
    (fun y hy => (hG y ((hGs _).1 hy).1).2) hlowG
  have hsrc : ∀ q, q ∈ (Ψ.trans P).source ↔ q ∈ Ψ.source := fun q =>
    ⟨fun h => h.1, fun h => ⟨h, ((hGs _).1 (hΨt (Ψ.map_source h))).1⟩⟩
  refine ⟨Ψ.trans P, (hsrc 0).2 hΨ0, ?_, fun q hq => ?_⟩
  · show P (Ψ 0) = _
    rw [(hΨ 0 hΨ0).1 (by simp), hP]
    have : (⟨(0 : ℂ × ℝ).1.re, (0 : ℂ × ℝ).2⟩ : ℂ) = 0 := rfl
    rw [this]
    simp
  · have hq' := (hsrc q).1 hq
    obtain ⟨h1, h2, h3⟩ := hΨ q hq'
    refine ⟨?_, (hdisc _ (hΨt (Ψ.map_source hq'))).trans h3⟩
    show (P (Ψ q)).2 ≤ 0 ↔ _
    rw [hP]
    show -(Ψ q).1.im ≤ 0 ↔ _
    rcases le_or_gt q.1.im 0 with h | h
    · rw [h1 h, neg_nonpos]
    · exact iff_of_true (neg_nonpos.2 (h2 h).le) h.le

/-- A flat disc below the plane with its rim on the plane is near each point of the rim a half plane
perpendicular to the plane. -/
theorem exists_discChart {Δ : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)}
    {e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} (he : IsOpenEmbedding e)
    (heΔ : ∀ z : closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = Δ z)
    (hlow : ∀ z, Δ z 2 ≤ 0 ∧ (Δ z 2 = 0 ↔ ‖(z : ℂ)‖ = 1)) {z₀ : closedBall (0 : ℂ) 1}
    (hz₀ : ‖(z₀ : ℂ)‖ = 1) :
    ∃ T : OpenPartialHomeomorph (ℂ × ℝ) (EuclideanSpace ℝ (Fin 3)), 0 ∈ T.source ∧ T 0 = Δ z₀ ∧
      ∀ q ∈ T.source, (T q 2 ≤ 0 ↔ 0 ≤ q.1.im) ∧ (T q ∈ range Δ ↔ q.1.re = 0 ∧ 0 ≤ q.1.im) := by
  let κ := Knot.spaceComplexReal
  have hκ : ∀ p, (κ p).2 = p 2 := fun p => rfl
  have hΔ : ∀ z : ℂ, ∀ hz : ‖z‖ ≤ 1, e (z, 0) = Δ ⟨z, mem_closedBall_zero_iff.2 hz⟩ := fun z hz =>
    heΔ ⟨z, mem_closedBall_zero_iff.2 hz⟩
  have hheight : ∀ z : ℂ, ‖z‖ = 1 → (κ (e (z, 0))).2 = 0 := fun z hz => by
    rw [hκ, hΔ z hz.le]
    exact (hlow _).2.2 hz
  let k : ℂ → ℂ := fun z => (κ (e (z, 0))).1
  have hk : Continuous k :=
    continuous_fst.comp (κ.continuous.comp (he.continuous.comp (by fun_prop)))
  have hinj : InjOn k (sphere 0 1) := fun z hz w hw h => by
    have h' : κ (e (z, 0)) = κ (e (w, 0)) :=
      Prod.ext h ((hheight z (mem_sphere_zero_iff_norm.1 hz)).trans
        (hheight w (mem_sphere_zero_iff_norm.1 hw)).symm)
    exact congrArg Prod.fst (he.injective (κ.injective h'))
  obtain ⟨g, hg⟩ := Jordan.exists_homeomorph_plane (J := sphere (0 : ℂ) 1) (J' := k '' sphere 0 1)
    ⟨fun w => (w : ℂ), by fun_prop, Subtype.val_injective, by
      ext z
      exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩⟩
    ⟨fun w => k w, hk.comp (by fun_prop), fun w w' h => Subtype.ext (hinj w.2 w'.2 h), by
      ext z
      exact ⟨fun ⟨w, hw⟩ => ⟨w, w.2, hw⟩, fun ⟨w, hw, h⟩ => ⟨⟨w, hw⟩, h⟩⟩⟩
    hk.continuousOn hinj rfl
  let μ : EuclideanSpace ℝ (Fin 3) ≃ₜ ℂ × ℝ := κ.trans (g.symm.prodCongr (Homeomorph.refl ℝ))
  have hμ : ∀ p, (μ p).2 = p 2 := fun p => rfl
  have hrim : ∀ z : ℂ, ‖z‖ = 1 → μ (e (z, 0)) = (z, 0) := fun z hz => by
    refine Prod.ext ?_ (hheight z hz)
    show g.symm (k z) = z
    rw [← hg (mem_sphere_zero_iff_norm.2 hz), g.symm_apply_apply]
  obtain ⟨T, hT0, hT, hTq⟩ := exists_rimChart (μ.isOpenEmbedding.comp he) hrim (fun z hz => by
    rw [Function.comp_apply, hμ, hΔ z hz.le]
    exact (hlow _).1.lt_of_ne fun h => hz.ne ((hlow _).2.1 h)) hz₀
  refine ⟨T.transHomeomorph μ.symm, hT0, ?_, fun q hq => ?_⟩
  · show μ.symm (T 0) = _
    rw [hT, ← hrim _ hz₀, μ.symm_apply_apply, heΔ]
  · obtain ⟨h1, h2⟩ := hTq q hq
    have h3 : T.transHomeomorph μ.symm q = μ.symm (T q) := rfl
    refine ⟨?_, Iff.trans ?_ h2⟩
    · rw [← h1, h3, ← hμ, μ.apply_symm_apply]
    · rw [h3]
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨z, mem_closedBall_zero_iff.1 z.2, by
          rw [Function.comp_apply, heΔ, hz, μ.apply_symm_apply]⟩
      · rintro ⟨z, hz, h⟩
        exact ⟨⟨z, mem_closedBall_zero_iff.2 hz⟩, by
          rw [← hΔ z hz, ← h, Function.comp_apply, μ.symm_apply_apply]⟩

/-! ### The bicollar -/

/-- The open interval about zero and the line, with zero at zero. -/
private theorem exists_homeomorph_Ioo :
    ∃ g : Ioo (-1 : ℝ) 1 ≃ₜ ℝ, g ⟨0, by simp⟩ = 0 :=
  ⟨(orderIsoIooNegOneOne ℝ).toHomeomorph.symm, (orderIsoIooNegOneOne ℝ).toHomeomorph.symm_apply_eq.2
    (Subtype.ext (by simp [orderIsoIooNegOneOne]; exact (zero_div _).symm))⟩

/-- The zero level of a product with the line is two-sided. -/
private theorem isTwoSided_of_prod {Z M : Type*} [TopologicalSpace Z] [TopologicalSpace M]
    (c : Z × ℝ ≃ₜ M) {S : Set M} (hS : ∀ p, c p ∈ S ↔ p.2 = 0) : Canon.IsTwoSided S := by
  obtain ⟨g, hg⟩ := exists_homeomorph_Ioo
  let e : S ≃ₜ Z :=
    { toFun := fun x => (c.symm x).1
      invFun := fun z => ⟨c (z, 0), (hS _).2 rfl⟩
      left_inv := fun x => by
        have h : (c.symm x).2 = 0 := (hS _).1 (by simp)
        refine Subtype.ext ?_
        show c ((c.symm x).1, 0) = x
        rw [← h, Prod.mk.eta, c.apply_symm_apply]
      right_inv := fun z => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨c ∘ e.prodCongr g, c.isOpenEmbedding.comp (e.prodCongr g).isOpenEmbedding, fun x => ?_⟩
  show c (e x, g _) = x
  rw [hg]
  exact congrArg Subtype.val (e.symm_apply_apply x)

/-- A set is locally bicollared at a point at which a chart carries it onto a locally bicollared
set of a model. -/
private theorem exists_piece {E E' : Type} [TopologicalSpace E] [TopologicalSpace E'] {A D : Set E}
    {A' D' : Set E'} (T : OpenPartialHomeomorph E' E) (hA : ∀ q ∈ T.source, T q ∈ A ↔ q ∈ A')
    (hD : ∀ q ∈ T.source, T q ∈ D ↔ q ∈ D')
    (h : Canon.IsLocallyBicollared (Subtype.val ⁻¹' D' : Set A')) {x : A}
    (hx : (x : E) ∈ T.target) :
    ∃ (X : Type) (_ : TopologicalSpace X) (f : X → A), IsOpenEmbedding f ∧ x ∈ range f ∧
      Canon.IsLocallyBicollared (f ⁻¹' (Subtype.val ⁻¹' D)) := by
  let s := T.source.domRestrict T
  let j : {q : A' // (q : E') ∈ T.source} ≃ₜ s ⁻¹' A :=
    { toFun := fun q => ⟨⟨q.1.1, q.2⟩, (hA _ q.2).2 q.1.2⟩
      invFun := fun y => ⟨⟨y.1.1, (hA _ y.1.2).1 y.2⟩, y.1.2⟩
      left_inv := fun q => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hxs := T.map_target hx
  have hTx := T.right_inv hx
  refine ⟨{q : A' // (q : E') ∈ T.source}, inferInstance, A.restrictPreimage s ∘ j,
    (T.isOpenEmbedding_restrict.restrictPreimage A).comp j.isOpenEmbedding,
    ⟨⟨⟨T.symm x, (hA _ hxs).1 (by rw [hTx]; exact x.2)⟩, hxs⟩, Subtype.ext hTx⟩, ?_⟩
  have heq : (A.restrictPreimage s ∘ j) ⁻¹' (Subtype.val ⁻¹' D) =
      (Subtype.val : {q : A' // (q : E') ∈ T.source} → A') ⁻¹' (Subtype.val ⁻¹' D') :=
    Set.ext fun q => hD _ q.2
  rw [heq]
  exact h.preimage (T.open_source.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal

/-- The half ball below the plane. -/
def lowerBall (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  closedBall 0 R ∩ {p | p 2 ≤ 0}

/-- A flat disc below the plane with its rim on the plane is locally bicollared in a half ball. -/
theorem isLocallyBicollared_disc {Δ : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)}
    {e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} (he : IsOpenEmbedding e)
    (heΔ : ∀ z : closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = Δ z)
    (hlow : ∀ z, Δ z 2 ≤ 0 ∧ (Δ z 2 = 0 ↔ ‖(z : ℂ)‖ = 1)) {R : ℝ} (hR : range Δ ⊆ ball 0 R) :
    Canon.IsLocallyBicollared (Subtype.val ⁻¹' range Δ : Set (lowerBall R)) := by
  refine Canon.IsLocallyBicollared.of_pieces ?_
  rintro ⟨x, z₀, hz₀⟩
  rcases (mem_closedBall_zero_iff.1 z₀.2).lt_or_eq with hz | hz
  · -- an inner point of the disc
    let O : Set (ℂ × ℝ) := {q | ‖q.1‖ < 1} ∩ e ⁻¹' (ball 0 R ∩ {p | p 2 < 0})
    have hO : IsOpen O := (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)).preimage he.continuous)
    let T := (he.toOpenPartialHomeomorph e).restrOpen O hO
    have hTs : ∀ q, q ∈ T.source ↔ q ∈ O := fun q => by simp [T]
    refine exists_piece (A' := univ) (D' := {q | q.2 = 0}) T (fun q hq => ?_) (fun q hq => ?_)
      (isTwoSided_of_prod (Homeomorph.Set.univ _).symm fun p => Iff.rfl).isLocallyBicollared ?_
    · have h := ((hTs q).1 hq).2
      exact iff_of_true ⟨ball_subset_closedBall h.1, (show e q 2 < 0 from h.2).le⟩ trivial
    · have h := ((hTs q).1 hq).1
      constructor
      · rintro ⟨z, hzq⟩
        have : ((z : ℂ), (0 : ℝ)) = q := he.injective ((heΔ z).trans hzq)
        exact this ▸ rfl
      · intro h0
        refine ⟨⟨q.1, mem_closedBall_zero_iff.2 (le_of_lt h)⟩, ?_⟩
        rw [← heΔ]
        exact congrArg e (Prod.ext rfl h0.symm)
    · have hmem : ((z₀ : ℂ), (0 : ℝ)) ∈ T.source := by
        refine (hTs _).2 ⟨hz, ?_⟩
        rw [mem_preimage, heΔ]
        exact ⟨hR ⟨z₀, rfl⟩, (hlow z₀).1.lt_of_ne fun h => hz.ne ((hlow z₀).2.1 h)⟩
      have hx : T ((z₀ : ℂ), (0 : ℝ)) = (x : EuclideanSpace ℝ (Fin 3)) := (heΔ z₀).trans hz₀
      exact hx ▸ T.map_source hmem
  · -- a point of the rim
    obtain ⟨T, hT0, hT, hTq⟩ := exists_discChart he heΔ hlow hz
    let T' := T.restrOpen (T.source ∩ T ⁻¹' ball 0 R) (T.isOpen_inter_preimage isOpen_ball)
    have hTs : ∀ q, q ∈ T'.source ↔ q ∈ T.source ∧ T q ∈ ball 0 R := fun q => by simp [T']
    let c : {v : ℝ × ℝ // 0 ≤ v.1} × ℝ ≃ₜ {q : ℂ × ℝ | 0 ≤ q.1.im} :=
      { toFun := fun p => ⟨(⟨p.2, p.1.1.1⟩, p.1.1.2), p.1.2⟩
        invFun := fun q => (⟨(q.1.1.im, q.1.2), q.2⟩, q.1.1.re)
        left_inv := fun p => rfl
        right_inv := fun q => rfl
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
          exact Complex.equivRealProdCLM.symm.continuous.comp
            (by fun_prop : Continuous fun p : {v : ℝ × ℝ // 0 ≤ v.1} × ℝ => (p.2, p.1.1.1))
        continuous_invFun := by fun_prop }
    refine exists_piece (A' := {q | 0 ≤ q.1.im}) (D' := {q | q.1.re = 0 ∧ 0 ≤ q.1.im}) T'
      (fun q hq => ?_) (fun q hq => (hTq q ((hTs q).1 hq).1).2)
      (isTwoSided_of_prod (S := Subtype.val ⁻¹' {q | q.1.re = 0 ∧ 0 ≤ q.1.im}) c
        fun p => ⟨fun h => h.1, fun h => ⟨h, p.1.2⟩⟩).isLocallyBicollared ?_
    · have h := (hTs q).1 hq
      exact (and_iff_right (ball_subset_closedBall h.2)).trans (hTq q h.1).1
    · have hmem : (0 : ℂ × ℝ) ∈ T'.source := (hTs _).2 ⟨hT0, by rw [hT]; exact hR ⟨z₀, rfl⟩⟩
      have hx : T' 0 = (x : EuclideanSpace ℝ (Fin 3)) := hT.trans hz₀
      exact hx ▸ T'.map_source hmem

/-- A flat disc below the plane with its rim on the plane has a collar in a half ball, which meets
the boundary of the half ball over the rim only. -/
theorem exists_discCollar {Δ : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)}
    {e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} (he : IsOpenEmbedding e)
    (heΔ : ∀ z : closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = Δ z)
    (hlow : ∀ z, Δ z 2 ≤ 0 ∧ (Δ z 2 = 0 ↔ ‖(z : ℂ)‖ = 1)) {R : ℝ} (hR : range Δ ⊆ ball 0 R)
    (φ : lowerBall R ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ c : closedBall (0 : ℂ) 1 × ℝ → lowerBall R, IsOpenEmbedding c ∧
      (∀ z, (c (z, 0) : EuclideanSpace ℝ (Fin 3)) = Δ z) ∧
        ∀ p, ‖(φ (c p) : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 1 := by
  obtain ⟨eP, heP⟩ := SkeinStructure.Guts.exists_homeomorph_complexDisc
  have hcB : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hΔe : IsEmbedding Δ := by
    have h : Δ = e ∘ (fun z : ℂ => (z, (0 : ℝ))) ∘ Subtype.val := funext fun z => (heΔ z).symm
    rw [h]
    exact he.isEmbedding.comp ((isEmbedding_prodMkLeft (0 : ℝ)).comp IsEmbedding.subtypeVal)
  let D : Set (lowerBall R) := Subtype.val ⁻¹' range Δ
  let k : closedBall (0 : ℂ) 1 ≃ₜ D := hΔe.toHomeomorph.trans
    { toFun := fun x => ⟨⟨x, ball_subset_closedBall (hR x.2), by
        obtain ⟨z, hz⟩ := x.2
        exact hz ▸ (hlow z).1⟩, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hk : ∀ z, ((k z : lowerBall R) : EuclideanSpace ℝ (Fin 3)) = Δ z := fun z => rfl
  have hD2 : Canon.IsTopologicalManifoldWithBoundary 2 D :=
    Canon.isTopologicalManifoldWithBoundary_closedBall.of_homeomorph (eP.trans k)
  have hDc : IsCompact D := isCompact_iff_compactSpace.2 k.compactSpace
  have hloc : Canon.IsLocallyBicollared D := isLocallyBicollared_disc he heΔ hlow hR
  have hcon : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace D := k.symm.contractibleSpace
  obtain ⟨b, hb, hb0⟩ := NormalSurfaces.Haken.Hierarchy.isTwoSided_of_simplyConnected
    (Canon.isTopologicalManifoldWithBoundary_closedBall.of_homeomorph φ.symm) hDc
    ⟨hDc.isClosed, hD2, hloc.image_manifoldBoundary_eq hD2, hloc⟩
  obtain ⟨g, hg⟩ := exists_homeomorph_Ioo
  have hc : IsOpenEmbedding (b ∘ k.prodCongr g.symm) := hb.comp (k.prodCongr g.symm).isOpenEmbedding
  refine ⟨b ∘ k.prodCongr g.symm, hc, fun z => ?_, fun p => ?_⟩
  · show (b (k z, g.symm 0) : EuclideanSpace ℝ (Fin 3)) = _
    rw [← hg, g.symm_apply_apply, hb0, hk]
  · have : Nonempty (closedBall (0 : ℂ) 1 × ℝ) := ⟨p⟩
    have hC2 : Canon.IsTopologicalManifoldWithBoundary 2 (closedBall (0 : ℂ) 1) :=
      Canon.isTopologicalManifoldWithBoundary_closedBall.of_homeomorph eP
    exact Canon.mem_manifoldBoundary_closedBall_iff.symm.trans <|
      (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff φ.toOpenPartialHomeomorph
        (mem_univ _)).symm.trans <|
      (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff
        (hc.toOpenPartialHomeomorph (b ∘ k.prodCongr g.symm)) (mem_univ p)).symm.trans <|
      hC2.mem_manifoldBoundary_prod_real_iff.trans <|
      (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff eP.symm.toOpenPartialHomeomorph
        (mem_univ _)).trans <| Canon.mem_manifoldBoundary_closedBall_iff.trans <| by
      rw [← heP]
      exact iff_of_eq (congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖ = 1)
        (eP.apply_symm_apply p.1))

/-- **Disjoint flat discs below the plane are determined by their rims.** Two families of disjoint
flat discs below the plane, with their rims on the plane and making up the same set there, are
carried onto one another by a homeomorphism of space that is the identity above the plane. -/
theorem exists_homeomorph_lowerDiscs {m m' : ℕ}
    {Δ : Fin m → closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)}
    {Δ' : Fin m' → closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)}
    (he : ∀ j, ∃ e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsOpenEmbedding e ∧ ∀ z : closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = Δ j z)
    (he' : ∀ j, ∃ e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsOpenEmbedding e ∧ ∀ z : closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = Δ' j z)
    (hd : Pairwise fun j k => Disjoint (range (Δ j)) (range (Δ k)))
    (hd' : Pairwise fun j k => Disjoint (range (Δ' j)) (range (Δ' k)))
    (hlow : ∀ j z, Δ j z 2 ≤ 0 ∧ (Δ j z 2 = 0 ↔ ‖(z : ℂ)‖ = 1))
    (hlow' : ∀ j z, Δ' j z 2 ≤ 0 ∧ (Δ' j z 2 = 0 ↔ ‖(z : ℂ)‖ = 1))
    (hrim : (⋃ j, Δ j '' {z | ‖(z : ℂ)‖ = 1}) = ⋃ j, Δ' j '' {z | ‖(z : ℂ)‖ = 1}) :
    ∃ u : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), (∀ p, 0 ≤ p 2 → u p = p) ∧
      u '' (⋃ j, range (Δ j)) = ⋃ j, range (Δ' j) := by
  have hcB : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hcont : ∀ {n : ℕ} {Γ : Fin n → closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)},
      (∀ j, ∃ e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding e ∧
        ∀ z : closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = Γ j z) → ∀ j, Continuous (Γ j) :=
    fun h j => by
      obtain ⟨e, he, heΓ⟩ := h j
      exact (he.continuous.comp (by fun_prop : Continuous fun z : closedBall (0 : ℂ) 1 =>
        ((z : ℂ), (0 : ℝ)))).congr heΓ
  -- the rims are matched
  have hrimc : IsConnected {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    have h : {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} =
        range fun w : Circle => ⟨(w : ℂ), mem_closedBall_zero_iff.2 w.norm_coe.le⟩ := by
      ext z
      exact ⟨fun hz => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩, fun ⟨w, hw⟩ => hw ▸ w.norm_coe⟩
    rw [h]
    exact isConnected_range (by fun_prop)
  have hrimk : IsCompact {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
    (isClosed_eq (by fun_prop) continuous_const).isCompact
  obtain ⟨σ, hσ⟩ := exists_equiv_image_eq_of_image_iUnion
    (fun j => hrimc.image _ (hcont he j).continuousOn)
    (fun j => (hrimk.image (hcont he j)).isClosed)
    (fun i j hij => (hd hij).mono (image_subset_range _ _) (image_subset_range _ _))
    (fun j => hrimc.image _ (hcont he' j).continuousOn)
    (fun j => (hrimk.image (hcont he' j)).isClosed)
    (fun i j hij => (hd' hij).mono (image_subset_range _ _) (image_subset_range _ _))
    (Homeomorph.refl _) (by simpa using hrim)
  -- a half ball around the discs
  obtain ⟨R, hR0, hR⟩ := ((isCompact_iUnion fun j => isCompact_range (hcont he j)).union
    (isCompact_iUnion fun j => isCompact_range (hcont he' j))).isBounded.subset_ball_lt 0 0
  have hRj : ∀ j, range (Δ j) ⊆ ball 0 R := fun j =>
    ((subset_iUnion _ j).trans subset_union_left).trans hR
  have hRj' : ∀ j, range (Δ' j) ⊆ ball 0 R := fun j =>
    ((subset_iUnion _ j).trans subset_union_right).trans hR
  obtain ⟨φ, hφ⟩ := Canon.exists_homeomorph_closedBall_of_convex (C := lowerBall R)
    ((convex_closedBall _ _).inter (convex_halfSpace_le ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0))
    (isClosed_closedBall.inter (isClosed_le (by fun_prop) continuous_const))
    ⟨EuclideanSpace.single 2 (-(R / 2)), mem_interior.2 ⟨ball 0 R ∩ {p | p 2 < 0},
      inter_subset_inter ball_subset_closedBall fun p (hp : p 2 < 0) => hp.le,
      isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const),
      by simp [abs_of_pos hR0, hR0], by simp [hR0]⟩⟩
    (isBounded_closedBall.subset inter_subset_left)
  choose e hee heΔ using he
  choose e' hee' heΔ' using he'
  choose c hc hc0 hcn using fun j => exists_discCollar (hee j) (heΔ j) (hlow j) (hRj j) φ
  choose c' hc' hc0' hcn' using fun j => exists_discCollar (hee' j) (heΔ' j) (hlow' j) (hRj' j) φ
  obtain ⟨h, -, -, hfix, himg⟩ := SkeinStructure.Guts.exists_isotopy_discs φ
    (fun x hx => (hφ x).2 hx) hc (fun j => hc' (σ j)) hcn (fun j => hcn' (σ j))
    (fun i j hij => disjoint_left.2 fun x ⟨z, hz⟩ ⟨w, hw⟩ => disjoint_left.1 (hd hij)
      ⟨z, (hc0 i z).symm.trans (congrArg Subtype.val hz)⟩
      ⟨w, (hc0 j w).symm.trans (congrArg Subtype.val hw)⟩)
    (fun i j hij => disjoint_left.2 fun x ⟨z, hz⟩ ⟨w, hw⟩ => disjoint_left.1
      (hd' (σ.injective.ne hij)) ⟨z, (hc0' _ z).symm.trans (congrArg Subtype.val hz)⟩
      ⟨w, (hc0' _ w).symm.trans (congrArg Subtype.val hw)⟩)
    (fun i => Subtype.val_injective.image_injective (by
      simp only [image_image, hc0, hc0']
      simpa using hσ i))
  refine ⟨h 1, fun p hp => hfix 1 p fun hpB => (hφ _).2 ⟨subset_closure hpB, fun hpi => ?_⟩, ?_⟩
  · have hl : Continuous fun t : ℝ => p + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      fun_prop
    obtain ⟨t, ht, ht0⟩ := (((hl.tendsto' 0 p (by simp)).eventually
      (mem_interior_iff_mem_nhds.1 hpi)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
        self_mem_nhdsWithin |>.exists
    have h1 : p 2 + t ≤ 0 := by simpa using ht.2
    have h2 : 0 < t := ht0
    linarith
  · rw [image_iUnion, ← σ.surjective.iUnion_comp]
    refine iUnion_congr fun j => ?_
    have := himg j
    simp only [hc0, hc0'] at this
    exact this

end StatementNotions.StateSurfaceGuts
