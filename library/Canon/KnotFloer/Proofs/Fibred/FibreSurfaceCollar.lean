/-
The collars of the sheet of a surface exterior with onto germs.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.TautStart
import Canon.KnotFloer.Proofs.Fibred.ChildGerms
import Canon.KnotFloer.Proofs.Fibred.CutGermChildren
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.TautNeg
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.FirstPiece

/-!
# The collars of the sheet

The edge of a surface exterior lies in `R₊`, so it has no germ along `R₋`.  When the germs of the
first piece are onto, it follows that the collar above the sheet, and the collar below it with a
collar of the edge, are equivalences into the exterior less the sheet.  A radial push moves the
exterior into its open part along the levels of the angle.

## Main results

* `FarFloer.FibredDetection.eventually_isGroupoidEquiv_collars`
* `FarFloer.FibredDetection.exists_radialPush`
-/

noncomputable section

open Set Metric Filter Topology Function Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- Where the germs of the first piece are onto, the germs of the children of one width are
equivalences into the open children. -/
theorem exists_isGroupoidEquiv_firstGerms (hX : IsSurfaceExterior F τ E φ) {h : ℕ}
    (hh : K.1.HasSeifertGenus h) (hF : F.HasGenus h)
    (H : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree, E.IsAdmissibleWidth φ ε →
      P₀.height = E.cutHeight φ ε →
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) →
      P₀.filled = ∅ → P₀.IsTaut → IsGermOnto P₀.height P₀.sign) :
    ∃ ε, E.IsAdmissibleWidth φ ε ∧ ∀ P', E.IsChildOfWidth φ ε P' →
      ∀ᶠ η in 𝓝[>] (0 : ℝ),
        IsGroupoidEquiv (sideGerm P'.height P'.sign η) {x | 0 < P'.height x} ∧
          IsGroupoidEquiv (sideGerm P'.height (-P'.sign) η) {x | 0 < P'.height x} := by
  obtain ⟨ε, hHε, P₁, hadm, hh₁, hs₁, -, ⟨w₀, -, -, hsut₁⟩, -, hballs⟩ :=
    (H.and hX.eventually_exists_firstPiece).exists
  refine ⟨ε, hadm, fun P' hc => ?_⟩
  have hcut : IsPreconnected {x | 0 ≤ E.cutHeight φ ε x} := by
    rw [← hh₁]
    exact P₁.isConnected.isPreconnected
  have hside : P'.side = {x | 0 ≤ E.cutHeight φ ε x} := by
    obtain ⟨-, ⟨x₀, hx₀, hx⟩, -⟩ := hc
    rw [hx]
    exact (connectedComponentIn_subset _ _).antisymm
      (hcut.subset_connectedComponentIn hx₀ subset_rfl)
  have hedge : P'.edge = {x | E.cutHeight φ ε x = 0} := by
    rw [hc.edge_eq, hside]
    exact inter_eq_right.2 fun x hx => (show _ = _ from hx).ge
  have hnear : ∀ x, E.cutHeight φ ε x = 0 → P'.height =ᶠ[𝓝 x] E.cutHeight φ ε := fun x hx => by
    obtain ⟨-, -, ⟨U, hU, hsU, he⟩, -⟩ := hc
    exact he.eventuallyEq_of_mem (hU.mem_nhds (hsU (hside ▸ (show 0 ≤ E.cutHeight φ ε x from
      hx.ge))))
  let P₀ : Piece SphereThree :=
    { height := E.cutHeight φ ε
      sign := P'.sign
      filled := ∅
      isCompactSide := (hadm.2 ε ⟨hadm.1, le_rfl⟩).1
      contMDiff_sign := P'.contMDiff_sign
      transverse := fun x hx hs => by
        have he : (fun y => (E.cutHeight φ ε y, P'.sign y)) =ᶠ[𝓝 x]
            fun y => (P'.height y, P'.sign y) := by
          filter_upwards [hnear x hx] with y hy
          rw [hy]
        rw [he.mfderiv_eq]
        exact P'.transverse x (hedge.ge hx) hs
      isConnected := hh₁ ▸ P₁.isConnected
      filled_subset := empty_subset _
      filled_components := fun _ h => absurd h (notMem_empty _) }
  have hs₀ : ∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
      (P₀.sign x = 0 ↔ E.cutSign φ x = 0) := fun x hx => hc.2.2.2.1 x (hedge.ge hx)
  have hsut₀ : P₀.sutures = range fun z => toSphereThree (τ (z, w₀)) := by
    rw [← hsut₁]
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have he : x ∈ P₁.edge := show P₁.height x = 0 by rw [hh₁]; exact hx.1
      exact ⟨he, (hs₁ x he).2.2 ((hs₀ x hx.1).2.1 hx.2)⟩
    · have he : x ∈ P₀.edge := show E.cutHeight φ ε x = 0 by rw [← hh₁]; exact hx.1
      exact ⟨he, (hs₀ x he).2.2 ((hs₁ x hx.1).2.1 hx.2)⟩
  have hb₀ : Chartwise.SpheresBoundBalls {x | 0 < P₀.height x} := by
    show Chartwise.SpheresBoundBalls {x | 0 < E.cutHeight φ ε x}
    rwa [← hh₁]
  have htaut := hX.isTaut_of_cut hh hF (P₀ := P₀) hadm rfl hs₀ hsut₀ hb₀
  have hgerm := eventually_isGroupoidEquiv_sideGerms
    (isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)) htaut
    (hsut₀ ▸ range_nonempty _) rfl (hHε P₀ hadm rfl hs₀ rfl htaut)
  have hopen : ∀ x, 0 < P'.height x ↔ 0 < E.cutHeight φ ε x := fun x =>
    ⟨fun h => by rwa [hc.height_eq (show x ∈ P'.side from h.le)] at h,
      fun h => by rwa [hc.height_eq (hside ▸ (show x ∈ {y | 0 ≤ E.cutHeight φ ε y} from h.le))]⟩
  have hval : ∀ x, 0 < E.cutHeight φ ε x → P'.height x = E.cutHeight φ ε x := fun x h =>
    hc.height_eq (hside ▸ (show x ∈ {y | 0 ≤ E.cutHeight φ ε y} from h.le))
  have hopen' : {x | 0 < P'.height x} = {x | 0 < P₀.height x} := Set.ext hopen
  have hgermEq : ∀ s : SphereThree → ℝ, ∀ η,
      sideGerm P'.height s η = sideGerm P₀.height s η := fun s η => Set.ext fun x =>
    ⟨fun ⟨h1, h2, h3⟩ => ⟨(hopen x).1 h1, by rwa [hval x ((hopen x).1 h1)] at h2, h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨(hopen x).2 h1, by rw [hval x h1]; exact h2, h3⟩⟩
  filter_upwards [hgerm] with η hη
  rw [hopen', hgermEq, hgermEq]
  exact hη

/-- **The collars of the sheet.**  Where the germs of the first piece are onto, the collar above
the sheet, and the collar below it with a collar of the edge, are equivalences into the exterior
less the sheet. -/
theorem eventually_isGroupoidEquiv_collars (hX : IsSurfaceExterior F τ E φ) {h : ℕ}
    (hh : K.1.HasSeifertGenus h) (hF : F.HasGenus h)
    (H : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree, E.IsAdmissibleWidth φ ε →
      P₀.height = E.cutHeight φ ε →
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) →
      P₀.filled = ∅ → P₀.IsTaut → IsGermOnto P₀.height P₀.sign) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      IsGroupoidEquiv {x | 0 < E.height x ∧ 0 < (φ x).re ∧ (φ x).im ∈ Ioo 0 a}
          {x | 0 < E.height x ∧ φ x ≠ 1} ∧
        IsGroupoidEquiv {x | 0 < E.height x ∧ φ x ≠ 1 ∧
            (0 < (φ x).re ∧ (φ x).im ∈ Ioo (-a) 0 ∨ E.height x < η)}
          {x | 0 < E.height x ∧ φ x ≠ 1} := by
  obtain ⟨ε, hε, hC⟩ := exists_isGroupoidEquiv_firstGerms hX hh hF H
  have hs := hX.isSheet
  have h₁ := eventually_isGroupoidEquiv_slabBottom hs hε fun P' hP' =>
    (hC P' hP').mono fun _ h => h.1
  have h₂ := eventually_isGroupoidEquiv_slabBottom (P := E.neg) hs.neg (hε.neg hs) fun P' hP' => by
    have hc := hP'.neg hs.neg
    rw [E.neg_neg, conj_conj_comp] at hc
    filter_upwards [hC _ hc] with η hη
    have he : -P'.neg.sign = P'.sign := funext fun x => _root_.neg_neg (P'.sign x)
    rw [← he]
    exact hη.2
  filter_upwards [h₁, h₂, Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with η h₁ h₂ hη
  filter_upwards [h₁, h₂] with a h₁ h₂
  have hone : ∀ x, starRingEnd ℂ (φ x) = 1 ↔ φ x = 1 := fun x => by
    rw [← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
  have hneg : cutInterior E.neg (starRingEnd ℂ ∘ φ) = cutInterior E φ :=
    Set.ext fun x => and_congr Iff.rfl (not_congr (hone x))
  refine ⟨?_, ?_⟩
  · rw [show {x | 0 < E.height x ∧ φ x ≠ 1} = cutInterior E φ from rfl]
    convert h₁ using 1
    ext x
    simp only [slabBottom, collarAbove, sideGerm, cutInterior, mem_inter_iff, mem_union,
      mem_ofPred_eq, hX.sign_eq]
    refine ⟨fun h => ⟨.inl h, h.1, fun h1 => by simp [h1] at h⟩, ?_⟩
    rintro ⟨h | ⟨-, -, h⟩, -⟩
    exacts [h, absurd h (by linarith [hη.2])]
  · rw [hneg] at h₂
    rw [show {x | 0 < E.height x ∧ φ x ≠ 1} = cutInterior E φ from rfl]
    convert h₂ using 1
    ext x
    simp only [slabBottom, collarAbove, sideGerm, cutInterior, mem_inter_iff, mem_union,
      mem_ofPred_eq, ne_eq, hone, comp_apply, Complex.conj_re, Complex.conj_im,
      show E.neg.height = E.height from rfl,
      show ∀ y, E.neg.sign y = -E.sign y from fun _ => rfl, hX.sign_eq, mem_Ioo]
    refine ⟨fun ⟨h0, h1, h2⟩ => ⟨h2.imp (fun h => ⟨h0, h.1, by linarith, by linarith⟩)
      (fun h => ⟨h0, h, by linarith [hη.1]⟩), h0, h1⟩, ?_⟩
    rintro ⟨h, h0, h1⟩
    exact ⟨h0, h1, h.imp (fun h => ⟨h.2.1, by linarith, by linarith⟩) fun h => h.2.1⟩

/-- **The radial push.**  The exterior is moved into its open part, along the levels of the angle,
by maps that keep the open part. -/
theorem exists_radialPush (hX : IsSurfaceExterior F τ E φ) :
    ∃ Φ : unitInterval × SphereThree → SphereThree, ContinuousOn Φ (univ ×ˢ E.side) ∧
      (∀ x ∈ E.side, Φ (0, x) = x) ∧
      (∀ u, ∀ x ∈ E.side, Φ (u, x) ∈ E.side ∧ φ (Φ (u, x)) = φ x) ∧
      (∀ u x, 0 < E.height x → 0 < E.height (Φ (u, x))) ∧
      ∀ x ∈ E.side, 0 < E.height (Φ (1, x)) := by
  classical
  set σ : Circle × ℂ → SphereThree := toSphereThree ∘ τ
  have hσ : IsOpenEmbedding σ := isOpenEmbedding_toSphereThree.comp hX.isOpenEmbedding
  set e := hσ.toOpenPartialHomeomorph σ
  have heσ : ∀ p, e.symm (σ p) = p := fun p => e.left_inv (x := p) (by simp [e])
  set A : Set SphereThree := σ '' (univ ×ˢ closedBall 0 (5 / 4))
  let g : unitInterval × (Circle × ℂ) → Circle × ℂ := fun q =>
    (q.2.1, (max ‖q.2.2‖ (1 + (q.1 : ℝ) / 4) / ‖q.2.2‖) • q.2.2)
  let Φ : unitInterval × SphereThree → SphereThree := fun q =>
    if q.2 ∈ A then σ (g (q.1, e.symm q.2)) else q.2
  have hAside : ∀ {x}, x ∈ E.side → x ∈ A →
      ∃ z w, 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 5 / 4 ∧ σ (z, w) = x := by
    rintro _ hx ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨z, w, not_lt.1 fun h =>
      hX.side_eq.le hx ⟨(z, w), ⟨trivial, mem_ball_zero_iff.2 h⟩, rfl⟩,
      mem_closedBall_zero_iff.1 hw, rfl⟩
  -- the values in the tube
  have key : ∀ (u : unitInterval) z (w : ℂ), 1 ≤ ‖w‖ → ‖w‖ ≤ 5 / 4 →
      Φ (u, σ (z, w)) = σ (g (u, z, w)) ∧
      ‖(g (u, z, w)).2‖ = max ‖w‖ (1 + (u : ℝ) / 4) ∧
      E.height (Φ (u, σ (z, w))) = max ‖w‖ (1 + (u : ℝ) / 4) ^ 2 - 1 ∧
      φ (Φ (u, σ (z, w))) = φ (σ (z, w)) := by
    intro u z w h1 h2
    have hΦ : Φ (u, σ (z, w)) = σ (g (u, z, w)) := by
      simp only [Φ, if_pos (show σ (z, w) ∈ A from
        ⟨_, ⟨trivial, mem_closedBall_zero_iff.2 h2⟩, rfl⟩), heσ]
    set m := max ‖w‖ (1 + (u : ℝ) / 4)
    have hm0 : 1 ≤ m := h1.trans (le_max_left _ _)
    have hm2 : m ≤ 5 / 4 := max_le h2 (by linarith [u.2.2])
    have hw0 : 0 < ‖w‖ := one_pos.trans_le h1
    have hn : ‖(g (u, z, w)).2‖ = m := by
      show ‖(m / ‖w‖) • w‖ = m
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hw0.le),
        div_mul_cancel₀ _ hw0.ne']
    refine ⟨hΦ, hn, ?_, ?_⟩
    · rw [hΦ]
      show E.height (toSphereThree (τ (g (u, z, w)))) = _
      rw [hX.height_tube _ _ (by rw [hn]; linarith), hn]
    · rw [hΦ]
      show φ (toSphereThree (τ (z, (m / ‖w‖) • w))) = φ (toSphereThree (τ (z, w)))
      rw [hX.angle_tube z _ (by rw [show ‖(m / ‖w‖) • w‖ = m from hn]; linarith)
          (by rw [show ‖(m / ‖w‖) • w‖ = m from hn]; linarith),
        hX.angle_tube z w (by linarith) (by linarith), show ‖(m / ‖w‖) • w‖ = m from hn,
        Complex.real_smul, Complex.ofReal_div]
      have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      field_simp
  have hsmul : ∀ (u : unitInterval) z (w : ℂ), 1 + (u : ℝ) / 4 ≤ ‖w‖ → g (u, z, w) = (z, w) :=
    fun u z w hle => by
      have hw : ‖w‖ ≠ 0 := by linarith [u.2.1]
      simp only [g, max_eq_left hle, div_self hw, one_smul]
  refine ⟨Φ, ?_, fun x hx => ?_, fun u x hx => ?_, fun u x hx => ?_, fun x hx => ?_⟩
  · have hA : IsClosed A :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image hσ.continuous).isClosed
    set B : Set SphereThree := (σ '' (univ ×ˢ ball 0 (5 / 4)))ᶜ
    have hB : IsClosed B := (hσ.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
    have hsplit : (univ : Set unitInterval) ×ˢ E.side =
        univ ×ˢ (E.side ∩ A) ∪ univ ×ˢ (E.side ∩ B) := by
      rw [← prod_union, ← inter_union_distrib_left, show A ∪ B = univ from ?_, inter_univ]
      exact eq_univ_of_forall fun x => (em (x ∈ σ '' (univ ×ˢ ball 0 (5 / 4)))).imp
        (fun h => image_mono (prod_mono subset_rfl ball_subset_closedBall) h) id
    rw [hsplit]
    have hside : IsClosed E.side := E.isCompact_side.isClosed
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod (hside.inter hA))
      (isClosed_univ.prod (hside.inter hB))
    · have hsymm : ContinuousOn (fun q : unitInterval × SphereThree => (q.1, e.symm q.2))
          (univ ×ˢ (E.side ∩ A)) :=
        continuousOn_fst.prodMk (e.continuousOn_symm.comp continuousOn_snd fun q hq => by
          obtain ⟨p, -, hp⟩ := hq.2.2
          rw [← hp]
          simp [e])
      have hg : ContinuousOn g {q | q.2.2 ≠ 0} := by
        refine (continuous_fst.comp continuous_snd).continuousOn.prodMk (ContinuousOn.smul
          (ContinuousOn.div ?_ ?_ fun q hq => norm_ne_zero_iff.2 hq) (by fun_prop))
        · fun_prop
        · fun_prop
      refine ((hσ.continuous.comp_continuousOn (hg.comp hsymm fun q hq => ?_))).congr
        fun q hq => if_pos hq.2.2
      obtain ⟨z, w, h1, -, hp⟩ := hAside hq.2.1 hq.2.2
      show (e.symm q.2).2 ≠ 0
      rw [← hp, heσ]
      exact norm_pos_iff.1 (show 0 < ‖w‖ by linarith)
    · refine continuousOn_snd.congr fun q hq => ?_
      by_cases hqA : q.2 ∈ A
      · obtain ⟨z, w, h1, h2, hp⟩ := hAside hq.2.1 hqA
        have h3 : ‖w‖ = 5 / 4 := h2.antisymm (not_lt.1 fun h => hq.2.2
          ⟨(z, w), ⟨trivial, mem_ball_zero_iff.2 h⟩, hp⟩)
        have := (key q.1 z w h1 h2).1
        rw [hp, hsmul q.1 z w (by linarith [q.1.2.2]), hp] at this
        exact this
      · exact if_neg hqA
  · by_cases hxA : x ∈ A
    · obtain ⟨z, w, h1, h2, rfl⟩ := hAside hx hxA
      rw [(key 0 z w h1 h2).1, hsmul 0 z w (by simpa using h1)]
    · exact if_neg hxA
  · by_cases hxA : x ∈ A
    · obtain ⟨z, w, h1, h2, rfl⟩ := hAside hx hxA
      obtain ⟨-, -, k1, k2⟩ := key u z w h1 h2
      refine ⟨show 0 ≤ E.height _ from ?_, k2⟩
      rw [k1]
      nlinarith [le_max_left ‖w‖ (1 + (u : ℝ) / 4)]
    · rw [show Φ (u, x) = x from if_neg hxA]
      exact ⟨hx, rfl⟩
  · by_cases hxA : x ∈ A
    · obtain ⟨z, w, h1, h2, rfl⟩ := hAside hx.le hxA
      rw [(key u z w h1 h2).2.2.1]
      have hw : E.height (σ (z, w)) = ‖w‖ ^ 2 - 1 := hX.height_tube z w (by linarith)
      rw [hw] at hx
      nlinarith [le_max_left ‖w‖ (1 + (u : ℝ) / 4)]
    · rwa [show Φ (u, x) = x from if_neg hxA]
  · by_cases hxA : x ∈ A
    · obtain ⟨z, w, h1, h2, rfl⟩ := hAside hx hxA
      rw [(key 1 z w h1 h2).2.2.1]
      have h5 : (5 : ℝ) / 4 ≤ max ‖w‖ (1 + ((1 : unitInterval) : ℝ) / 4) :=
        le_max_of_le_right (by norm_num)
      nlinarith
    · rw [show Φ (1, x) = x from if_neg hxA]
      refine (hX.height_pos_iff x).2 fun h => hxA (image_mono (prod_mono subset_rfl
        (closedBall_subset_closedBall (by norm_num))) h)

end FarFloer.FibredDetection
