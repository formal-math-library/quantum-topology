/-
The boundary tori from their segments in the pictures.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Tori.Agree
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.Waypoint

/-!
# The boundary tori from their segments

When each segment of the boundary of a triangle's disc runs along an arc of a block, seen there in
the tube, the angles of the pictures make one family of injective maps of the circle on the whole
boundary, since they agree at the shared faces.  The numbers of its turns are the framings for
which the tori lie as `IsTorusBoundary` asks.

## Main results

* `Canon.ShadowRow.RowData.exists_isTorusBoundary`
-/

open Set Metric Function Topology
open scoped Real

noncomputable section

namespace Canon.CraneYetter

variable {B : BlockArcs} {K : Set (Fin 5)} {J : Set (Fin 10)} {X : Type*} [TopologicalSpace X]
  {A : Set X} {face : Fin 5 → Set X} {coord : Fin 5 → X → ℂ × ℝ} {rim : Fin 10 → Set X}
  {angle : Fin 10 → X → Circle}

/-- The rims of two arcs of one picture are apart. -/
theorem UsedPicture.eq_of_mem_rim (P : UsedPicture B K J A face coord rim angle) {j j' : Fin 10}
    (hj : j ∈ J) (hj' : j' ∈ J) {y : X} (hy : y ∈ A) (hr : y ∈ rim j) (hr' : y ∈ rim j') :
    j = j' := by
  obtain ⟨s, hs⟩ := P.picture_rim j hj y ⟨hy, hr⟩
  obtain ⟨s', hs'⟩ := P.picture_rim j' hj' y ⟨hy, hr'⟩
  exact (B.ribbonTube_inj j j' _ _ (by rw [Circle.norm_coe]; norm_num)
    (by rw [Circle.norm_coe]; norm_num) (toSphereThree_injective (hs.symm.trans hs'))).1

/-- The angle is continuous along a compact part of a rim whose places along the arc are
continuous. -/
theorem UsedPicture.continuousOn_angle {Z : Type*} [TopologicalSpace Z]
    (P : UsedPicture B K J A face coord rim angle) {j : Fin 10} {T : Set Z} (hT : IsCompact T)
    {f : Z → X} (hf : ContinuousOn f T) (hfA : MapsTo f T A) {place : Z → ℝ}
    (hplace : ContinuousOn place T) (hpic : ∀ z ∈ T, P.picture (f z) =
      toSphereThree (ribbonTube (B.arc j) (place z, (angle j (f z) : ℂ)))) :
    ContinuousOn (fun z => angle j (f z)) T := by
  let q : ℝ × Circle → SphereThree := fun p =>
    toSphereThree (ribbonTube (B.arc j) (p.1, (p.2 : ℂ)))
  have hq : Continuous q := continuous_toSphereThree.comp ((contDiff_ribbonTube B j).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hqi : Injective q := fun p p' e => by
    obtain ⟨-, h⟩ := B.ribbonTube_inj j j _ _ (by rw [Circle.norm_coe]; norm_num)
      (by rw [Circle.norm_coe]; norm_num) (toSphereThree_injective e)
    exact Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2)
  have hS : IsCompact ((place '' T) ×ˢ (univ : Set Circle)) :=
    (hT.image_of_continuousOn hplace).prod isCompact_univ
  have hinv : ContinuousOn (fun y => (invFun q y).2) (q '' ((place '' T) ×ˢ univ)) :=
    continuousOn_image_of_isCompact hS hq.continuousOn
      (continuous_snd.continuousOn.congr fun p _ => by
        show (invFun q (q p)).2 = _
        rw [leftInverse_invFun hqi p])
  refine (hinv.comp (P.continuousOn_picture.comp hf hfA) fun z hz => ?_).congr fun z hz => ?_
  · exact ⟨(place z, angle j (f z)), ⟨mem_image_of_mem _ hz, trivial⟩, (hpic z hz).symm⟩
  · show _ = (invFun q (P.picture (f z))).2
    rw [hpic z hz]
    exact (congrArg Prod.snd (leftInverse_invFun hqi (place z, angle j (f z)))).symm

end Canon.CraneYetter

namespace Canon.ShadowRow

open CraneYetter

namespace RowData

variable {ν σ τ : Type} [Finite ν] (R : RowData ν σ τ) {Y : Type} [TopologicalSpace Y]
  {region : ν → Set Y} {face : σ → Set Y} {H : σ → Y → ℂ × ℝ} {rim : ν → Fin 10 → Set Y}
  {angle : ν → Fin 10 → Y → Circle}
  (P : ∀ ξ, UsedPicture (R.pattern ξ).arcs (R.fingers ξ) (R.usedArcs ξ) (region ξ)
    (fun k => face (R.side ξ k).1) (fun k => faceChart H (R.side ξ k)) (rim ξ) (angle ξ))

include P

/-- **The boundary tori from their segments.** The angles along the segments make one family on
each torus; for the numbers of its turns as framings the tori lie in the pictures as they
should. -/
theorem exists_isTorusBoundary {chart : τ → ℂ × Circle → Y} {lo hi : ν → Fin 10 → ℝ}
    {place : ν → Fin 10 → ℝ → ℝ}
    (hinter : ∀ ξ η, ξ ≠ η → ∀ y ∈ region ξ ∩ region η, ∃ c, y ∈ face c ∧
      (∃ k ∈ R.fingers ξ, (R.side ξ k).1 = c) ∧ ∃ k ∈ R.fingers η, (R.side η k).1 = c)
    (hchart : ∀ Δ, ContinuousOn (chart Δ) (closedBall 0 1 ×ˢ univ))
    (heq : ∀ Δ Δ', ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle),
      ∀ p' ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle),
        chart Δ p = chart Δ' p' → Δ = Δ' ∧ p = p')
    (hcover : ∀ Δ (z : ℂ) b, ‖z‖ = 1 → ∃ ξ, chart Δ (z, b) ∈ region ξ)
    (hseg : ∀ ξ, ∀ a ∈ R.usedArcs ξ, lo ξ a ≤ hi ξ a ∧ hi ξ a ≤ lo ξ a + 1 ∧
      ContinuousOn (place ξ a) (Icc (lo ξ a) (hi ξ a)) ∧ place ξ a (lo ξ a) ≤ 1 / 4 ∧
      3 / 4 ≤ place ξ a (hi ξ a))
    (hrim : ∀ ξ, ∀ a ∈ R.usedArcs ξ, ∀ t ∈ Icc (lo ξ a) (hi ξ a), ∀ (b : Circle) (y : Y),
      y = chart (R.arcLabel ξ a) ((Circle.exp (2 * π * t) : ℂ), b) →
        y ∈ region ξ ∧ y ∈ rim ξ a ∧ (P ξ).picture y = toSphereThree
          (ribbonTube ((R.pattern ξ).arcs.arc a) (place ξ a t, (angle ξ a y : ℂ))))
    (hdisj : ∀ ξ, ∀ a ∈ R.usedArcs ξ, ∀ η, ∀ b ∈ R.usedArcs η,
      R.arcLabel ξ a = R.arcLabel η b → (ξ, a) ≠ (η, b) →
        Disjoint ((fun t => Circle.exp (2 * π * t)) '' Icc (lo ξ a) (hi ξ a))
          ((fun t => Circle.exp (2 * π * t)) '' Ioo (lo η b) (hi η b)))
    (hreg : ∀ ξ Δ (z : ℂ) b, ‖z‖ ≤ 1 → chart Δ (z, b) ∈ region ξ →
      ∃ a ∈ R.usedArcs ξ, R.arcLabel ξ a = Δ ∧
        ∃ t ∈ Icc (lo ξ a) (hi ξ a), z = Circle.exp (2 * π * t)) :
    ∃ (A : τ → Circle × Circle → Circle) (n : τ → ℤ),
      ({ R with framing := n } : RowData ν σ τ).IsTorusBoundary (fun ξ => (P ξ).picture) region
        rim angle chart lo hi place A := by
  -- the angle at a point of a torus, in any block there
  have ex : ∀ Δ (p : Circle × Circle), ∃ ξ, ∃ a ∈ R.usedArcs ξ,
      R.arcLabel ξ a = Δ ∧ ∃ t ∈ Icc (lo ξ a) (hi ξ a), p.1 = Circle.exp (2 * π * t) := by
    intro Δ p
    obtain ⟨ξ, hξ⟩ := hcover Δ p.1 p.2 (Circle.norm_coe _)
    obtain ⟨a, ha, hl, t, ht, hz⟩ := hreg ξ Δ p.1 p.2 (Circle.norm_coe _).le hξ
    exact ⟨ξ, a, ha, hl, t, ht, Subtype.ext hz⟩
  choose ξ₀ a₀ ha₀ hl₀ t₀ ht₀ hz₀ using ex
  let A : τ → Circle × Circle → Circle := fun Δ p =>
    angle (ξ₀ Δ p) (a₀ Δ p) (chart Δ ((p.1 : ℂ), p.2))
  have hA : ∀ ξ, ∀ a ∈ R.usedArcs ξ, ∀ t ∈ Icc (lo ξ a) (hi ξ a), ∀ b : Circle,
      angle ξ a (chart (R.arcLabel ξ a) ((Circle.exp (2 * π * t) : ℂ), b)) =
        A (R.arcLabel ξ a) (Circle.exp (2 * π * t), b) := by
    intro ξ a ha t ht b
    set Δ := R.arcLabel ξ a with hΔ
    set p : Circle × Circle := (Circle.exp (2 * π * t), b)
    obtain ⟨hy, hr, -⟩ := hrim ξ a ha t ht b _ rfl
    obtain ⟨hy₀, hr₀, -⟩ := hrim _ _ (ha₀ Δ p) _ (ht₀ Δ p) b
      (chart Δ ((p.1 : ℂ), b)) (by rw [hl₀, hz₀])
    show angle ξ a (chart Δ ((p.1 : ℂ), b)) = angle (ξ₀ Δ p) (a₀ Δ p) (chart Δ ((p.1 : ℂ), b))
    rcases eq_or_ne ξ (ξ₀ Δ p) with e | e
    · generalize hg : a₀ Δ p = a' at *
      have ha' := ha₀ Δ p
      rw [hg] at ha'
      clear hg
      revert hy₀ hr₀ ha'
      rw [← e]
      intro hy₀ hr₀ ha'
      rw [(P ξ).eq_of_mem_rim ha ha' hy hr hr₀]
    · obtain ⟨c, hf, ⟨k, hk, hkc⟩, l, hl, hlc⟩ := hinter ξ _ e _ ⟨hy, hy₀⟩
      exact (R.arcLabel_eq_and_angle_eq P e ⟨hy, hy₀⟩ hk hl (hkc.trans hlc.symm)
        (hkc.symm ▸ hf) ha (ha₀ Δ p) hr hr₀).2
  have hexp : Continuous fun t : ℝ => Circle.exp (2 * π * t) :=
    Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  have hcA : ∀ Δ, Continuous (A Δ) := by
    intro Δ
    let I := {p : ν × Fin 10 // p.2 ∈ R.usedArcs p.1 ∧ R.arcLabel p.1 p.2 = Δ}
    let q : ℝ × Circle → Circle × Circle := fun w => (Circle.exp (2 * π * w.1), w.2)
    have hq : Continuous q := (hexp.comp continuous_fst).prodMk continuous_snd
    let T : I → Set (ℝ × Circle) := fun i => Icc (lo i.1.1 i.1.2) (hi i.1.1 i.1.2) ×ˢ univ
    have hT : ∀ i, IsCompact (T i) := fun i => isCompact_Icc.prod isCompact_univ
    refine (locallyFinite_of_finite fun i => q '' T i).continuous ?_
      (fun i => ((hT i).image hq).isClosed) fun i => ?_
    · refine eq_univ_of_forall fun p => mem_iUnion.2
        ⟨⟨(ξ₀ Δ p, a₀ Δ p), ha₀ Δ p, hl₀ Δ p⟩, (t₀ Δ p, p.2), ⟨ht₀ Δ p, trivial⟩, ?_⟩
      exact Prod.ext (hz₀ Δ p).symm rfl
    obtain ⟨⟨ξ, a⟩, ha, rfl⟩ := i
    have hc : ContinuousOn (fun w : ℝ × Circle =>
        chart (R.arcLabel ξ a) ((Circle.exp (2 * π * w.1) : ℂ), w.2))
        (Icc (lo ξ a) (hi ξ a) ×ˢ univ) :=
      (hchart _).comp ((continuous_subtype_val.comp (hexp.comp continuous_fst)).prodMk
        continuous_snd).continuousOn fun w _ =>
          ⟨mem_closedBall_zero_iff.2 (Circle.norm_coe _).le, trivial⟩
    refine continuousOn_image_of_isCompact (isCompact_Icc.prod isCompact_univ) hq.continuousOn
      (((P ξ).continuousOn_angle (j := a) (isCompact_Icc.prod isCompact_univ) hc
        (fun w hw => (hrim ξ a ha w.1 hw.1 w.2 _ rfl).1)
        ((hseg ξ a ha).2.2.1.comp continuousOn_fst fun w hw => hw.1)
        fun w hw => (hrim ξ a ha w.1 hw.1 w.2 _ rfl).2.2).congr fun w hw => ?_)
    exact (hA ξ a ha w.1 hw.1 w.2).symm
  have turns := fun Δ => exists_circleTurning
    (f := fun t => A Δ (Circle.exp (2 * π * t), 1))
    ((hcA Δ).comp (hexp.prodMk continuous_const)) fun t => by
      simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  choose n φ hφ hφe hφp using turns
  refine ⟨A, n, hchart, heq, hcover, hseg, hdisj, fun ξ Δ z b hz hmem => ?_, hcA,
    fun Δ z b b' e => ?_, fun Δ => ⟨φ Δ, hφ Δ, hφe Δ, hφp Δ⟩⟩
  · obtain ⟨a, ha, hl, t, ht, rfl⟩ := hreg ξ Δ z b hz hmem
    subst hl
    obtain ⟨-, hr, hpic⟩ := hrim ξ a ha t ht b _ rfl
    refine ⟨a, ha, rfl, hr, t, ht, rfl, hA ξ a ha t ht b, fun s hs => ?_⟩
    exact (Prod.ext_iff.1 ((R.pattern ξ).arcs.ribbonTube_inj a a _ _
      (by rw [Circle.norm_coe]; norm_num) (by rw [Circle.norm_coe]; norm_num)
      (toSphereThree_injective (hpic.symm.trans hs))).2).1
  · obtain ⟨ξ, a, ha, rfl, t, ht, rfl⟩ : ∃ ξ, ∃ a ∈ R.usedArcs ξ, R.arcLabel ξ a = Δ ∧
        ∃ t ∈ Icc (lo ξ a) (hi ξ a), z = Circle.exp (2 * π * t) :=
      ⟨_, _, ha₀ Δ (z, b), hl₀ Δ (z, b), _, ht₀ Δ (z, b), hz₀ Δ (z, b)⟩
    simp only at e
    rw [← hA ξ a ha t ht b, ← hA ξ a ha t ht b'] at e
    obtain ⟨hy, -, h1⟩ := hrim ξ a ha t ht b _ rfl
    obtain ⟨hy', -, h2⟩ := hrim ξ a ha t ht b' _ rfl
    rw [e] at h1
    exact (Prod.ext_iff.1 (heq _ _ _ ⟨mem_closedBall_zero_iff.2 (Circle.norm_coe _).le, trivial⟩
      _ ⟨mem_closedBall_zero_iff.2 (Circle.norm_coe _).le, trivial⟩
      ((P ξ).injOn_picture hy hy' (h1.trans h2.symm))).2).2

end RowData

end Canon.ShadowRow

end
