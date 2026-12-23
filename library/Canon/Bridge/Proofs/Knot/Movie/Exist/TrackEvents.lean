import Canon.Bridge.Proofs.Knot.Movie.Exist.Holds
import Canon.Bridge.Proofs.Knot.Movie.Exist.TrackHomotopy
import Canon.Lemmas.Diagram.EventMove
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Diagram.PresentsCurls
import Canon.Lemmas.Diagram.PresentsErase
import Canon.Lemmas.Knot.Cobordism.StepTime
import Canon.Lemmas.Reidemeister.DoublePointPath

/-!
# Tracks of isotopies and their events

A property of cobordisms that is closed under movies holds of the track of every isotopy between
links with diagrams. The isotopy is made generic; near each of its finitely many events its track
is a Reidemeister step followed by an isotopy of the plane, and between them it is an isotopy of
the plane.

## Main results

* `Knot.IsTrace.exists_carriesDart`: followed crossings give every dart an image.
* `Knot.IsMovieClosed.exists_holds_track_event`, `Knot.IsMovieClosed.holds_track`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Real
open Diagram (PlaneDiagram freeze vertProj)

namespace Knot

variable {n : ℕ} {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Frame X) (G : Frame Y),
    LinkCobordism F.link G.link → Prop} {deaths : Prop}

/-- Every double point of the vertical projection at the time `0` is followed by continuous
parameters of double points up to the time `1`. -/
def HasDoublePointPaths (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Prop :=
  ∀ i j σ τ, vertProj (Φ 0 i σ) = vertProj (Φ 0 j τ) → ¬ Diagram.SameParam i j σ τ →
    ∃ u v : ℝ → ℝ, ContinuousOn u (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧ u 0 = σ ∧ v 0 = τ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, vertProj (Φ t i (u t)) = vertProj (Φ t j (v t)) ∧
        ¬ Diagram.SameParam i j (u t) (v t)

/-- A family that follows every crossing carries every dart. -/
theorem IsTrace.exists_carriesDart {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X}
    {G : Frame Y} {E : LinkCobordism F.link G.link}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (h : IsTrace F G E Φ e) (hpath : HasDoublePointPaths Φ)
    (d : X.1.Dart) : ∃ d', CarriesDart F G Φ e d d' := by
  have hF := F.isMarking
  obtain ⟨u, v, hu, hv, hu₀, hv₀, huv⟩ := hpath _ _ (F.par d) (F.par (X.1.rot d))
    (by
      rw [h.2.1, ← F.isProjectionOf.1, ← F.isProjectionOf.1]
      exact (hF.apply_dart_eq d).trans (hF.apply_dart_eq (X.1.rot d)).symm)
    (hF.not_sameParam_rot d)
  obtain ⟨heq, hne⟩ := huv 1 ⟨zero_le_one, le_rfl⟩
  replace heq : G.diagram (e (F.comp d)) (u 1) = G.diagram (e (F.comp (X.1.rot d))) (v 1) := by
    rw [G.isProjectionOf.1, G.isProjectionOf.1, ← h.2.2.1, ← h.2.2.1]
    exact heq
  have hne' : ¬ Diagram.SameParam (e (F.comp d)) (e (F.comp (X.1.rot d))) (u 1) (v 1) :=
    fun hs => hne ⟨e.injective hs.1, hs.2⟩
  obtain ⟨d', hd', hout⟩ := G.isMarking.exists_dart (G.diagram.mem_crossings heq hne') (X.2.out d)
  have hd₁ : G.diagram (G.comp d') (G.par d') =
      G.diagram (G.comp (Y.1.rot d')) (G.par (Y.1.rot d')) :=
    (G.isMarking.apply_dart_eq d').trans (G.isMarking.apply_dart_eq (Y.1.rot d')).symm
  have hrot : Diagram.SameParam (e (F.comp (X.1.rot d))) (G.comp (Y.1.rot d')) (v 1)
      (G.par (Y.1.rot d')) := by
    refine (G.diagram.sameParam_or_sameParam hd₁ ?_ (G.isMarking.not_sameParam_rot d')).resolve_left
      fun hs => hne' ((hs.trans hd').symm)
    rw [← heq]
    exact (G.diagram.apply_eq_of_sameParam hd').symm
  have hang : ∀ {i j : Fin G.n} {a b : ℝ}, Diagram.SameParam i j a b → (a : Real.Angle) = b :=
    fun hs => Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨hs.2.choose, by
      linarith [hs.2.choose_spec]⟩
  exact ⟨d', hd'.1, hrot.1.symm, hout, u, v, hu, hv, hu₀, hv₀, (hang hd').symm, hang hrot, huv⟩

namespace IsMovieClosed

/-- The property holds of the track of an isotopy through links in general position. -/
theorem holds_track_of_isProjectionOf (hP : IsMovieClosed P deaths)
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsIsotopyPath L₀ L₁ Φ)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram n, D.IsProjectionOf (Φ t)) :
    Holds P (LinkCobordism.track Φ h) := by
  obtain ⟨D₀, hD₀⟩ := hD 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨D₁, hD₁⟩ := hD 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨hs, η, hη, h0, h1⟩ := id h
  rw [h0 0 hη] at hD₀
  rw [h1 1 (by linarith)] at hD₁
  obtain ⟨P₀, o₀, comp₀, par₀, hm₀⟩ := Diagram.PD.exists_presents D₀
  obtain ⟨P₁, o₁, comp₁, par₁, hm₁⟩ := Diagram.PD.exists_presents D₁
  let F₀ : Frame ⟨P₀, o₀⟩ := ⟨n, L₀, D₀, hD₀, comp₀, par₀, hm₀,
    (Finite.equivFinOfCardEq hm₀.2.2.2.2.2.2.symm).symm⟩
  let F₁ : Frame ⟨P₁, o₁⟩ := ⟨n, L₁, D₁, hD₁, comp₁, par₁, hm₁,
    (Finite.equivFinOfCardEq hm₁.2.2.2.2.2.2.symm).symm⟩
  have htr : IsTrace F₀ F₁ (LinkCobordism.track Φ h) Φ (Equiv.refl _) :=
    ⟨hs, h0 0 hη, fun i θ => by rw [h1 1 (by linarith)]; rfl, fun _ _ _ => Iff.rfl⟩
  obtain ⟨s, hs, hk⟩ := htr.exists_isRealizedBy hD
  exact hP.holds_of_isRealizedBy hs (fun hk' => by simp [hk] at hk') fun hk' => by simp [hk] at hk'

/-- The property holds of the track of an isotopy that is one Reidemeister move in a round disc,
if it changes the number of crossings or follows all of them. -/
theorem holds_track_of_move (hP : IsMovieClosed P deaths)
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsIsotopyPath L₀ L₁ Φ) {D H : PlaneDiagram n} (hD : D.IsProjectionOf L₀)
    (hH : H.IsProjectionOf L₁) {x : EuclideanSpace ℝ (Fin 2)} {R t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht₁ : t₀ < 1)
    (hgen : ∀ t ∈ Icc (0 : ℝ) 1, (∃ E : PlaneDiagram n, E.IsProjectionOf (Φ t)) ↔ t ≠ t₀)
    (hdisc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ,
      (L₀ i θ ∉ vertCylinder (Metric.closedBall x R) → Φ t i θ = L₀ i θ) ∧
        (L₀ i θ ∈ vertCylinder (Metric.closedBall x R) →
          Φ t i θ ∈ vertCylinder (Metric.closedBall x R)))
    (hkind : (∃ i a b u v, D.AddsKink H x R i a b u v ∨ H.AddsKink D x R i a b u v) ∨
      (∃ i j a b a' b' p q, D.AddsBigon H x R i j a b a' b' p q ∨
        H.AddsBigon D x R i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' y z w y' z' w',
        D.SlidesTriangle H x R i j k a b a' b' a'' b'' y z w y' z' w')
    (hclean : D.crossingNumber ≠ H.crossingNumber ∨ HasDoublePointPaths Φ) :
    Holds P (LinkCobordism.track Φ h) := by
  obtain ⟨hs, η, hη, h0, h1⟩ := id h
  obtain ⟨P₀, o₀, comp₀, par₀, hm₀⟩ := Diagram.PD.exists_presents D
  obtain ⟨P₁, o₁, comp₁, par₁, hm₁⟩ := Diagram.PD.exists_presents H
  let F₀ : Frame ⟨P₀, o₀⟩ := ⟨n, L₀, D, hD, comp₀, par₀, hm₀,
    (Finite.equivFinOfCardEq hm₀.2.2.2.2.2.2.symm).symm⟩
  let F₁ : Frame ⟨P₁, o₁⟩ := ⟨n, L₁, H, hH, comp₁, par₁, hm₁,
    (Finite.equivFinOfCardEq hm₁.2.2.2.2.2.2.symm).symm⟩
  let st : MovieStep ⟨P₀, o₀⟩ ⟨P₁, o₁⟩ := (MoveKind.reidemeister,
    CarriesDart F₀ F₁ Φ (Equiv.refl _), fun j j' => (F₁.loop j' : Fin F₁.n) = F₀.loop j,
    fun j d' => F₁.comp d' = F₀.loop j, fun d j' => (F₁.loop j' : Fin F₁.n) = F₀.comp d)
  have htr : IsTrace F₀ F₁ (LinkCobordism.track Φ h) Φ (Equiv.refl _) :=
    ⟨hs, h0 0 hη, fun i θ => by rw [h1 1 (by linarith)]; rfl, fun _ _ _ => Iff.rfl⟩
  exact hP.holds_of_isRealizedBy (F₀ := F₀) (G₀ := F₁) (s := st) (show IsReidemeisterStep F₀ F₁
    (LinkCobordism.track Φ h) st from ⟨Φ, Equiv.refl _, H, x, R, t₀, htr,
      by rw [h1 1 (by linarith)]; exact hH, ht₀, ht₁, hgen, hdisc, hkind,
      fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩)
    (fun h => nomatch h) fun _ hcr => htr.exists_carriesDart (hclean.resolve_left fun hne =>
      hne (hm₀.numCrossings_eq.symm.trans (hcr.trans hm₁.numCrossings_eq)))

/-- Near an event time of a smooth family of links the property holds of the track from a time
before the event to a time after it. -/
theorem exists_holds_track_event (hP : IsMovieClosed P deaths)
    (G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) {e : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (he : Diagram.IsEventTimeAt (fun u i τ => vertProj (G u i τ)) e x) :
    ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
      (∀ u ∈ Icc s t, u ≠ e → ∃ D : PlaneDiagram n, D.IsProjectionOf (G u)) →
      ∀ h : IsIsotopyPath (G s) (G t) fun w => G (s + (t - s) * smoothStep (1 / 3) (2 / 3) w),
        Holds P (LinkCobordism.track _ h) := by
  set c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun u i τ => vertProj (G u i τ)
  have hper : ∀ u i, Function.Periodic (G u i) (2 * π) := fun u i => (G u).periodic i
  have hcper : ∀ i, Function.Periodic (c e i) (2 * π) := fun i τ =>
    congrArg vertProj (hper e i τ)
  have hcont : ∀ i, Continuous (G e i) := fun i => ((G e).contDiff i).continuous
  obtain ⟨ρ₁, hρ₁, hmove⟩ := he.exists_moveInRoundDisc G hG
  obtain ⟨ρ₂, hρ₂, hhyb⟩ := Diagram.exists_hybrid_numberedIsotopic G hG he
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  set ρ := min ρ₁ ρ₂
  obtain ⟨χ, hχ⟩ := Diagram.exists_isBumpAt x hρ
  obtain ⟨δ₁, hδ₁, hmove⟩ := hmove ρ hρ (min_le_left _ _) χ hχ
  obtain ⟨δ₂, hδ₂, hhyb⟩ := hhyb ρ hρ (min_le_right _ _) χ hχ
  have hχ1 : ∀ y ∈ Metric.ball x (ρ / 2), χ y = 1 := fun y hy =>
    hχ.eq_one y (Metric.ball_subset_closedBall hy)
  have hfam := (Diagram.eventually_freeze_injective (F := fun u i => G u i) (e := e) hG hper
    hχ.contDiff (fun i τ => (G e).deriv_ne_zero i τ) fun i j σ τ h => (G e).injective h).and
    (Diagram.eventually_freeze (F := fun u i => G u i) (e := e) hG hper (half_pos hρ)
      hχ.contDiff hχ1 (he.isGenericOn hcper))
  have hclose : ∀ᶠ u in 𝓝 e, ∀ i τ, dist (c u i τ) (c e i τ) < ρ :=
    eventually_all.2 fun i => Reidemeister.eventually_forall_dist_lt two_pi_pos
      (h := fun z : ℝ × ℝ => c z.1 i z.2)
      ((Diagram.vertProjL.contDiff.comp (hG i)).continuous)
      (fun u τ => congrArg vertProj (hper u i τ)) e hρ
  obtain ⟨δ₃, hδ₃, hfam⟩ := Metric.eventually_nhds_iff.1 hfam
  obtain ⟨δ₄, hδ₄, hclose⟩ := Metric.eventually_nhds_iff.1 hclose
  set cf : Fin n → (ℝ × ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 2) := fun i z =>
    vertProj (freeze (fun u i => G u i) e χ i z)
  obtain ⟨δ₅, hδ₅, hdouble⟩ : ∃ δ₅ > 0, ((∀ l τ, deriv (c e l) τ ≠ 0) ∧
      ∀ l m τ σ, c e l τ = c e m σ → ¬ Diagram.SameParam l m τ σ →
        Diagram.planeDet (deriv (c e l) τ) (deriv (c e m) σ) ≠ 0) →
      ∀ a ∈ Metric.ball ((e, e, 0) : ℝ × ℝ × ℝ) δ₅, ∀ i j σ τ, cf i (a, σ) = cf j (a, τ) →
        ¬ Diagram.SameParam i j σ τ → ∃ U V : ℝ × ℝ × ℝ → ℝ,
          ContinuousOn U (Metric.ball (e, e, 0) δ₅) ∧ ContinuousOn V (Metric.ball (e, e, 0) δ₅) ∧
            U a = σ ∧ V a = τ ∧ ∀ a' ∈ Metric.ball ((e, e, 0) : ℝ × ℝ × ℝ) δ₅,
              cf i (a', U a') = cf j (a', V a') ∧ ¬ Diagram.SameParam i j (U a') (V a') := by
    by_cases hcl : (∀ l τ, deriv (c e l) τ ≠ 0) ∧
      ∀ l m τ σ, c e l τ = c e m σ → ¬ Diagram.SameParam l m τ σ →
        Diagram.planeDet (deriv (c e l) τ) (deriv (c e m) σ) ≠ 0
    swap
    · exact ⟨1, one_pos, fun h => absurd h hcl⟩
    have hbase : ∀ i, (fun z => cf i ((e, e, 0), z)) = c e i := fun i => funext fun z =>
      congrArg vertProj (Diagram.freeze_diag i 0 z)
    obtain ⟨N, hN, hpath⟩ := Reidemeister.exists_nhds_forall_doublePoint_path (h := cf)
      (a₀ := (e, e, 0)) two_pi_pos
      (fun i => (Diagram.vertProjL.contDiff.comp (Diagram.contDiff_freeze hG hχ.contDiff i)).of_le
        (by simp))
      (fun i a τ => congrArg vertProj (Diagram.periodic_freeze hper i a τ))
      (fun i τ => by rw [hbase]; exact hcl.1 i τ)
      (fun i j σ τ he hne => by
        rw [hbase, hbase]
        exact hcl.2 i j σ τ ((congrFun (hbase i) σ).symm.trans (he.trans (congrFun (hbase j) τ)))
          hne)
    obtain ⟨δ₅, hδ₅, hsub⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨δ₅, hδ₅, fun _ a ha i j σ τ he hne => ?_⟩
    obtain ⟨U, V, hU, hV, hUa, hVa, huv⟩ := hpath a (hsub ha) i j σ τ he hne
    exact ⟨U, V, hU.mono hsub, hV.mono hsub, hUa, hVa, fun a' ha' => huv a' (hsub ha')⟩
  obtain ⟨δ, hδ, hd₁, hd₂, hd₃, hd₄, hd₅⟩ :
      ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ ∧ δ ≤ δ₅ :=
    ⟨min (min (min δ₁ δ₂) (min δ₃ δ₄)) δ₅, by positivity,
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), min_le_right _ _⟩
  refine ⟨δ, hδ, fun s t hs hse het ht hgen h => ?_⟩
  set β : ℝ → ℝ := smoothStep (1 / 3) (2 / 3)
  have hβ : ContDiff ℝ ∞ β := contDiff_smoothStep _ _
  have hβI : ∀ w, β w ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨smoothStep_nonneg _ _ w, smoothStep_le_one _ _ w⟩
  have hβ0 : ∀ w ≤ 1 / 3, β w = 0 := fun w hw => smoothStep_of_le (by norm_num) hw
  have hβ1 : ∀ w, 2 / 3 ≤ w → β w = 1 := fun w hw => smoothStep_of_ge (by norm_num) hw
  have hts : 0 ≤ t - s := by linarith
  have hmem : ∀ A ∈ Icc (0 : ℝ) 1, s + (t - s) * A ∈ Icc s t := fun A hA =>
    ⟨by nlinarith [hA.1], by nlinarith [hA.2]⟩
  have hnear : ∀ u ∈ Icc s t, dist u e < δ := fun u hu => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hpair : ∀ u ∈ Icc s t, dist ((s, u) : ℝ × ℝ) (e, e) < δ₃ := fun u hu => by
    rw [Prod.dist_eq]
    exact (max_lt (hnear s ⟨le_rfl, by linarith⟩) (hnear u hu)).trans_le hd₃
  -- the frozen links
  have hLk : ∀ u ∈ Icc s t, ∀ V ∈ Icc (0 : ℝ) 1,
      ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        ∀ i τ, L i τ = freeze (fun u i => G u i) e χ i ((s, u, V), τ) := fun u hu V hV =>
    let h := (hfam (hpair u hu)).1 V hV
    ⟨Link.ofContDiff (fun i τ => freeze (fun u i => G u i) e χ i ((s, u, V), τ))
      (fun i => (Diagram.contDiff_freeze hG hχ.contDiff i).comp
        (contDiff_const.prodMk contDiff_id))
      (fun i => Diagram.periodic_freeze hper i _) h.1 h.2, fun _ _ => rfl⟩
  have : Nonempty (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) := ⟨G e⟩
  choose! Lk hLk using hLk
  -- a moving pair of the time and the freezing gives a smooth moving link
  have hsmooth : ∀ (A V : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ A → ContDiff ℝ ∞ V → (∀ w, A w ∈ Icc (0 : ℝ) 1) →
      (∀ w, V w ∈ Icc (0 : ℝ) 1) → ∀ i, ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ =>
        Lk (s + (t - s) * A p.1) (V p.1) i p.2 := fun A V hA hV hAI hVI i => by
    have e : (fun p : (ℝ × ℝ) × ℝ => Lk (s + (t - s) * A p.1) (V p.1) i p.2) =
        fun p => freeze (fun u i => G u i) e χ i ((s, s + (t - s) * A p.1, V p.1), p.2) :=
      funext fun p => hLk _ (hmem _ (hAI _)) _ (hVI _) i p.2
    rw [e]
    exact (Diagram.contDiff_freeze hG hχ.contDiff i).comp ((contDiff_const.prodMk
      ((contDiff_const.add (contDiff_const.mul (hA.comp contDiff_fst))).prodMk
        (hV.comp contDiff_fst))).prodMk contDiff_snd)
  have hLk1 : ∀ u ∈ Icc s t, Lk u 1 = G u := fun u hu => Link.ext fun i τ => by
    rw [hLk u hu 1 ⟨zero_le_one, le_rfl⟩, Diagram.freeze_one]
  have hLks : ∀ V ∈ Icc (0 : ℝ) 1, Lk s V = G s := fun V hV => Link.ext fun i τ => by
    rw [hLk s ⟨le_rfl, by linarith⟩ V hV]
    simp [freeze]
  -- the hybrid and its diagram
  obtain ⟨Gh, hGh, hGD⟩ := hhyb s t (by linarith) hse het (by linarith)
  obtain ⟨D, hD⟩ := hgen s ⟨le_rfl, by linarith⟩ hse.ne
  obtain ⟨D', hD'⟩ := hgen t ⟨by linarith, le_rfl⟩ het.ne'
  obtain ⟨H, hH, -, hover⟩ := hGD D D' hD hD'
  obtain ⟨R, hR, hkind⟩ := hmove s t (by linarith) hse het (by linarith) Gh D H hGh hD hH hover
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hLk0 : Lk t 0 = Gh := Link.ext fun i τ => by
    rw [hLk t ⟨by linarith, le_rfl⟩ 0 h0, Diagram.freeze_zero, hGh]
  -- in general position
  have hfrgen : ∀ u ∈ Icc s t, u ≠ e → ∀ V ∈ Icc (0 : ℝ) 1,
      ∃ E : PlaneDiagram n, E.IsProjectionOf (Lk u V) := fun u hu hue V hV => by
    obtain ⟨Du, hDu⟩ := hgen u hu hue
    obtain ⟨L, E, hL, hE⟩ := Diagram.exists_isProjectionOf_of_isGenericOn
      (fun i => (Diagram.contDiff_freeze hG hχ.contDiff i).comp
        (contDiff_const.prodMk contDiff_id))
      (fun i => Diagram.periodic_freeze hper i _) ((hfam (hpair u hu)).1 V hV).1
      ((hfam (hpair u hu)).1 V hV).2
      ((hfam (hpair u hu)).2 (Diagram.isGenericOn_of_isProjectionOf hDu fun _ _ => rfl) V hV)
    exact ⟨E, (Link.ext fun i τ => (hL i τ).trans (hLk u hu V hV i τ).symm : L = Lk u V) ▸ hE⟩
  -- the two parts
  let Ψ₁ := fun w => Lk (s + (t - s) * β w) 0
  let Ψ₂ := fun w => Lk (s + (t - s) * 1) (β w)
  have ht' : s + (t - s) * 1 = t := by ring
  have hp₁ : IsIsotopyPath (G s) Gh Ψ₁ :=
    ⟨fun i => (hsmooth (fun q => β q.1) (fun _ => 0) (hβ.comp contDiff_fst) contDiff_const
      (fun _ => hβI _) (fun _ => h0) i).comp (f := fun p : ℝ × ℝ => ((p.1, 0), p.2))
        ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd), 1 / 3, by norm_num,
      fun w hw => by simp only [Ψ₁, hβ0 w hw.le, mul_zero, add_zero, hLks 0 h0],
      fun w hw => by simp only [Ψ₁, hβ1 w (by linarith), ht', hLk0]⟩
  have hp₂ : IsIsotopyPath Gh (G t) Ψ₂ :=
    ⟨fun i => (hsmooth (fun _ => 1) (fun q => β q.1) contDiff_const (hβ.comp contDiff_fst)
      (fun _ => h1) (fun _ => hβI _) i).comp (f := fun p : ℝ × ℝ => ((p.1, 0), p.2))
        ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd), 1 / 3, by norm_num,
      fun w hw => by simp only [Ψ₂, hβ0 w hw.le, ht', hLk0],
      fun w hw => by simp only [Ψ₂, hβ1 w (by linarith), ht', hLk1 t ⟨by linarith, le_rfl⟩]⟩
  have hk₂ : Holds P (LinkCobordism.track Ψ₂ hp₂) := hP.holds_track_of_isProjectionOf hp₂
    fun w _ => hfrgen _ (hmem 1 h1) (by rw [ht']; exact het.ne') _ (hβI w)
  have hk₁ : Holds P (LinkCobordism.track Ψ₁ hp₁) := by
    obtain ⟨t₀, ht₀, ht₀', hiff⟩ := exists_smoothStep_third_eq_iff
      (κ₀ := (e - s) / (t - s)) (div_pos (by linarith) (by linarith))
      ((div_lt_one (by linarith)).2 (by linarith))
    have hue : ∀ w, s + (t - s) * β w = e ↔ w = t₀ := fun w => by
      rw [← hiff w, eq_div_iff (by linarith : t - s ≠ 0)]
      constructor <;> intro h <;> linarith
    have hfix : ∀ w i θ, vertProj (G e i θ) ∉ Metric.ball x ρ → Ψ₁ w i θ = G s i θ :=
      fun w i θ hθ =>
        (hLk _ (hmem _ (hβI w)) 0 h0 i θ).trans
          (Diagram.freeze_zero_of_eq_zero (F := fun u i => G u i) (hχ.eq_zero _ hθ) _ _)
    have hin : ∀ u ∈ Icc s t, ∀ i θ, vertProj (G e i θ) ∈ Metric.ball x ρ →
        G u i θ ∈ vertCylinder (Metric.closedBall x R) := fun u hu i θ hθ => by
      show dist (vertProj (G u i θ)) x ≤ R
      linarith [dist_triangle (vertProj (G u i θ)) (vertProj (G e i θ)) x,
        hclose ((hnear u hu).trans_le hd₄) i θ, Metric.mem_ball.1 hθ]
    refine hP.holds_track_of_move hp₁ hD hH ht₀ ht₀' ?_ ?_
      (hkind.imp_right (Or.imp_right And.right)) ?_
    rotate_left 2
    · rcases hkind with ⟨_, _, _, _, _, hk | hk⟩ | ⟨_, _, _, _, _, _, _, _, hk | hk⟩ | ⟨hcl, -⟩
      rotate_right
      · have hamem : ∀ w, ((s, s + (t - s) * β w, 0) : ℝ × ℝ × ℝ) ∈
            Metric.ball (e, e, 0) δ₅ := fun w => by
          rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_self]
          exact max_lt ((hnear s ⟨le_rfl, by linarith⟩).trans_le hd₅)
            (max_lt ((hnear _ (hmem _ (hβI w))).trans_le hd₅) hδ₅)
        have hcf : ∀ w i τ, vertProj (Ψ₁ w i τ) = cf i ((s, s + (t - s) * β w, 0), τ) :=
          fun w i τ => congrArg vertProj (hLk _ (hmem _ (hβI w)) 0 h0 i τ)
        refine Or.inr fun i j σ τ heq hne => ?_
        rw [hcf, hcf] at heq
        obtain ⟨U, V, hU, hV, hU₀, hV₀, huv⟩ := hdouble hcl _ (hamem 0) i j σ τ heq hne
        have hA : Continuous fun w => ((s, s + (t - s) * β w, 0) : ℝ × ℝ × ℝ) :=
          continuous_const.prodMk ((continuous_const.add
            (continuous_const.mul hβ.continuous)).prodMk continuous_const)
        refine ⟨fun w => U (s, s + (t - s) * β w, 0), fun w => V (s, s + (t - s) * β w, 0),
          hU.comp hA.continuousOn fun w _ => hamem w, hV.comp hA.continuousOn fun w _ => hamem w,
          hU₀, hV₀, fun w _ => ?_⟩
        rw [hcf, hcf]
        exact huv _ (hamem w)
      all_goals have := hk.crossingNumber_eq; exact Or.inl (by omega)
    · refine fun w _ => ⟨?_, fun hw => hfrgen _ (hmem _ (hβI w)) (mt (hue w).1 hw) 0 h0⟩
      rintro ⟨E, hE⟩ rfl
      refine he.not_isGenericOn (fun i τ hiτ => ?_)
        (Diagram.isGenericOn_of_isProjectionOf hE (hLk _ (hmem _ (hβI w)) 0 h0))
      rw [(hue w).2 rfl]
      exact (Diagram.freeze_eventuallyEq (F := fun u i => G u i) (e := e) (hcont i) hχ1
        (show c e i τ ∈ Metric.ball x (ρ / 2) by
          rw [hiτ]; exact Metric.mem_ball_self (half_pos hρ)) s e 0).fun_comp vertProj
    · intro w _ i θ
      by_cases hθ : vertProj (G e i θ) ∈ Metric.ball x ρ
      · refine ⟨fun hne => absurd (hin s ⟨le_rfl, by linarith⟩ i θ hθ) hne, fun _ => ?_⟩
        simp only [Ψ₁]
        rw [hLk _ (hmem _ (hβI w)) 0 h0, Diagram.freeze_zero]
        have hm := hmem _ (hβI w)
        obtain ⟨χ0, χ1⟩ := hχ.mem_Icc (vertProj (G e i θ))
        exact hin _ ⟨by nlinarith [hm.1], by nlinarith [hm.2]⟩ i θ hθ
      · exact ⟨fun _ => hfix w i θ hθ, fun hmem => by rwa [hfix w i θ hθ]⟩
  -- the track is their stack
  let Hm : ℝ → ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n := fun r w =>
    Lk (s + (t - s) * ((1 - smoothTransition r) * β w + smoothTransition r * β (2 * w)))
      ((1 - smoothTransition r) + smoothTransition r * β (2 * w - 1))
  let A : ℝ × ℝ → ℝ := fun q =>
    (1 - smoothTransition q.1) * β q.2 + smoothTransition q.1 * β (2 * q.2)
  let V : ℝ × ℝ → ℝ := fun q =>
    (1 - smoothTransition q.1) + smoothTransition q.1 * β (2 * q.2 - 1)
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothTransition q.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hA : ContDiff ℝ ∞ A := ((contDiff_const.sub hr).mul (hβ.comp contDiff_snd)).add
    (hr.mul (hβ.comp (contDiff_const.mul contDiff_snd)))
  have hV : ContDiff ℝ ∞ V := (contDiff_const.sub hr).add
    (hr.mul (hβ.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)))
  have hI : ∀ r a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      (1 - smoothTransition r) * a + smoothTransition r * b ∈ Icc (0 : ℝ) 1 := fun r a b ha hb => by
    have := smoothTransition.nonneg r
    have := smoothTransition.le_one r
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hVI : ∀ q, V q ∈ Icc (0 : ℝ) 1 := fun q => by
    simpa [V] using hI q.1 1 _ h1 (hβI (2 * q.2 - 1))
  have hAI : ∀ q, A q ∈ Icc (0 : ℝ) 1 := fun q => hI q.1 _ _ (hβI _) (hβI _)
  have hHm : ∀ i, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => Hm q.1.1 q.1.2 i q.2 :=
    fun i => hsmooth A V hA hV hAI hVI i
  have hlo : ∀ r w, w < 1 / 6 → Hm r w = G s := fun r w hw => by
    simp only [Hm, hβ0 w (by linarith), hβ0 (2 * w) (by linarith), mul_zero, add_zero]
    exact hLks _ (hVI (r, w))
  have hhi : ∀ r w, 1 - 1 / 6 < w → Hm r w = G t := fun r w hw => by
    simp only [Hm, hβ1 w (by linarith), hβ1 (2 * w) (by linarith), hβ1 (2 * w - 1) (by linarith),
      mul_one, sub_add_cancel, add_sub_cancel, hLk1 t ⟨by linarith, le_rfl⟩]
  have hp : ∀ r, IsIsotopyPath (G s) (G t) (Hm r) := fun r =>
    ⟨fun i => (hHm i).comp (f := fun p : ℝ × ℝ => ((r, p.1), p.2))
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd), 1 / 6, by norm_num,
      hlo r, hhi r⟩
  have e₀ : Hm 0 = fun w => G (s + (t - s) * β w) := funext fun w => by
    simp only [Hm, smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
    exact hLk1 _ (hmem _ (hβI w))
  have e₁ : Hm 1 = IsotopyPath.comp Ψ₁ Ψ₂ := funext fun w => by
    simp only [Hm, IsotopyPath.comp, smoothTransition.one, sub_self, zero_mul, zero_add, one_mul]
    split_ifs with hw
    · rw [hβ0 (2 * w - 1) (by linarith)]
    · rw [hβ1 (2 * w) (by linarith [not_le.1 hw])]
  have key := LinkCobordism.isotopic_track_of_homotopic hHm (by norm_num : (0 : ℝ) < 1 / 6)
    (fun r r' w hw => by
      rcases hw with hw | hw
      · rw [hlo r w hw, hlo r' w hw]
      · rw [hhi r w hw, hhi r' w hw]) 0 1 (hp 0) (hp 1)
  simp only [e₀, e₁] at key
  have hst := hP.holds_stack hH hk₁ hk₂
  rw [LinkCobordism.stack_track] at hst
  exact hP.holds_isotopicB key.symm hst

/-- The property holds of the track of every isotopy between links with diagrams. -/
theorem holds_track (hP : IsMovieClosed P deaths)
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : IsIsotopyPath L₀ L₁ Φ) {D₀ D₁ : PlaneDiagram n} (h₀ : D₀.IsProjectionOf L₀)
    (h₁ : D₁.IsProjectionOf L₁) : Holds P (LinkCobordism.track Φ hΦ) := by
  obtain ⟨hs, η, hη, hb, hb'⟩ := id hΦ
  obtain ⟨ε, hε, hclose⟩ := LinkCobordism.exists_isotopicB_track hΦ
  obtain ⟨G, hG, hG0, hG1, hGc, T, hT, hTsub, hgen, hev⟩ := Diagram.exists_generic_isotopy Φ hs
    (by rw [hb 0 hη]; exact Reidemeister.isGeneric_of_isProjectionOf h₀)
    (by rw [hb' 1 (by linarith)]; exact Reidemeister.isGeneric_of_isProjectionOf h₁) hε
  rw [hb 0 hη] at hG0
  rw [hb' 1 (by linarith)] at hG1
  set β : ℝ → ℝ := smoothStep (1 / 3) (2 / 3)
  have hβ0 : ∀ w ≤ 1 / 3, β w = 0 := fun w hw => smoothStep_of_le (by norm_num) hw
  have hβ1 : ∀ w, 2 / 3 ≤ w → β w = 1 := fun w hw => smoothStep_of_ge (by norm_num) hw
  obtain ⟨h', hiso⟩ := hclose G hG hG0 hG1 (fun u hu i θ => ⟨(hGc u hu i θ).1, (hGc u hu i θ).2.1⟩)
    β (contDiff_smoothStep _ _) (fun w => ⟨smoothStep_nonneg _ _ w, smoothStep_le_one _ _ w⟩)
    (1 / 3) (by norm_num) (fun w hw => hβ0 w hw.le) fun w hw => hβ1 w (by linarith)
  refine hP.holds_isotopicB hiso.symm ?_
  suffices main : ∀ S : Finset ℝ, ∀ a b, 0 ≤ a → a < b → b ≤ 1 → a ∉ T → b ∉ T →
      (∀ u ∈ T, u ∈ Ioo a b → u ∈ S) → ∀ A B (h : IsIsotopyPath A B fun w => G (a + (b - a) * β w)),
        Holds P (LinkCobordism.track _ h) by
    have h2 := main hT.toFinset 0 1 le_rfl one_pos le_rfl (fun h => lt_irrefl _ (hTsub h).1)
      (fun h => lt_irrefl _ (hTsub h).2) (fun u hu _ => hT.mem_toFinset.2 hu) L₀ L₁
      (by simpa using h')
    simpa using h2
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro a b ha hab hb haT hbT hS A B h
    refine hP.holds_track_of_isProjectionOf h fun w _ =>
        Diagram.exists_isProjectionOf_of_isGeneric _
      (hgen _ ?_ fun hw => ?_)
    · constructor <;> nlinarith [smoothStep_nonneg (1 / 3) (2 / 3) w,
        smoothStep_le_one (1 / 3) (2 / 3) w]
    · have h0 : a ≤ a + (b - a) * β w := by nlinarith [smoothStep_nonneg (1 / 3) (2 / 3) w]
      have h1 : a + (b - a) * β w ≤ b := by nlinarith [smoothStep_le_one (1 / 3) (2 / 3) w]
      exact Finset.notMem_empty _ (hS _ hw ⟨lt_of_le_of_ne h0 fun e => haT (by rw [e]; exact hw),
        lt_of_le_of_ne h1 fun e => hbT (by rw [← e]; exact hw)⟩)
  | insert e S _ ih =>
    intro a b ha hab hb haT hbT hS A B h
    by_cases he : e ∈ T ∧ e ∈ Ioo a b
    swap
    · exact ih a b ha hab hb haT hbT (fun u hu hu' =>
        (Finset.mem_insert.1 (hS u hu hu')).resolve_left fun h => he ⟨h ▸ hu, h ▸ hu'⟩) A B h
    obtain ⟨heT, heab⟩ := he
    obtain ⟨x, hx⟩ := hev e heT
    obtain ⟨δ₁, hδ₁, hstep⟩ := hP.exists_holds_track_event G hG hx
    obtain ⟨δ₂, hδ₂, hfree⟩ := Metric.isOpen_iff.1
      (hT.sdiff (t := {e})).isClosed.isOpen_compl e (by simp)
    obtain ⟨d, hd, hd₁, hd₂, hd₃, hd₄⟩ : ∃ d > 0, d < δ₁ ∧ d < δ₂ ∧ d < e - a ∧ d < b - e :=
      ⟨min (min δ₁ δ₂) (min (e - a) (b - e)) / 2, by
        have := heab.1; have := heab.2; positivity, by
        have := heab.1; have := heab.2
        have h1 := min_le_left (min δ₁ δ₂) (min (e - a) (b - e))
        have h2 := min_le_right (min δ₁ δ₂) (min (e - a) (b - e))
        have := min_le_left δ₁ δ₂; have := min_le_right δ₁ δ₂
        have := min_le_left (e - a) (b - e); have := min_le_right (e - a) (b - e)
        have hp : 0 < min (min δ₁ δ₂) (min (e - a) (b - e)) :=
          lt_min (lt_min hδ₁ hδ₂) (lt_min (by linarith) (by linarith))
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    have hnot : ∀ u ∈ Icc (e - d) (e + d), u ≠ e → u ∉ T := fun u hu hne hT' =>
      hfree (show u ∈ Metric.ball e δ₂ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
        ⟨hT', hne⟩
    have hex : ∀ u ∈ Icc a b, u ∉ T → ∃ D : PlaneDiagram n, D.IsProjectionOf (G u) :=
      fun u hu hne => Diagram.exists_isProjectionOf_of_isGeneric _
        (hgen u ⟨ha.trans hu.1, hu.2.trans hb⟩ hne)
    have hsT : e - d ∉ T := hnot _ ⟨le_rfl, by linarith⟩ (by linarith)
    have htT : e + d ∉ T := hnot _ ⟨by linarith, le_rfl⟩ (by linarith)
    obtain ⟨Ds, hDs⟩ := hex (e - d) ⟨by linarith, by linarith⟩ hsT
    obtain ⟨Dt, hDt⟩ := hex (e + d) ⟨by linarith, by linarith⟩ htT
    have hpath : ∀ c c', IsIsotopyPath (G c) (G c') fun w => G (c + (c' - c) * β w) := fun c c' =>
      ⟨fun i => (hG i).comp
          (((contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))).comp
        contDiff_fst).prodMk contDiff_snd), 1 / 3, by norm_num,
        fun w hw => by simp [hβ0 w hw.le], fun w hw => by simp [hβ1 w (by linarith)]⟩
    have hl := ih a (e - d) ha (by linarith) (by linarith) haT hsT (fun u hu hu' =>
      (Finset.mem_insert.1 (hS u hu ⟨hu'.1, by linarith [hu'.2]⟩)).resolve_left fun h => by
        linarith [hu'.2]) _ _ (hpath a (e - d))
    have hm := hstep (e - d) (e + d) (by linarith) (by linarith) (by linarith) (by linarith)
      (fun u hu hne => hex u ⟨by linarith [hu.1], by linarith [hu.2]⟩ (hnot u hu hne))
      (hpath (e - d) (e + d))
    have hr := ih (e + d) b (by linarith) (by linarith) hb htT hbT (fun u hu hu' =>
      (Finset.mem_insert.1 (hS u hu ⟨by linarith [hu'.1], hu'.2⟩)).resolve_left fun h => by
        linarith [hu'.1]) _ _ (hpath (e + d) b)
    have key := hP.holds_stack hDt (hP.holds_stack hDs hl hm) hr
    rw [LinkCobordism.stack_track, LinkCobordism.stack_track] at key
    obtain rfl : A = G a := by
      obtain ⟨-, ε', hε', h0, -⟩ := h
      rw [← h0 0 hε']
      simp [hβ0]
    obtain rfl : B = G b := by
      obtain ⟨-, ε', hε', -, h1⟩ := h
      rw [← h1 1 (by linarith)]
      simp [hβ1 1 (by norm_num)]
    let σ : ℝ → ℝ := fun w => a + (e - d - a) * β (4 * w) + (2 * d) * β (4 * w - 1) +
      (b - (e + d)) * β (2 * w - 1)
    have hσ : ContDiff ℝ ∞ σ :=
      ((contDiff_const.add (contDiff_const.mul ((contDiff_smoothStep _ _).comp
        (contDiff_const.mul contDiff_id)))).add (contDiff_const.mul ((contDiff_smoothStep _ _).comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const)))).add
        (contDiff_const.mul ((contDiff_smoothStep _ _).comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const)))
    have eσ : (IsotopyPath.comp (IsotopyPath.comp (fun w => G (a + (e - d - a) * β w))
        (fun w => G (e - d + (e + d - (e - d)) * β w))) fun w => G (e + d + (b - (e + d)) * β w)) =
        fun w => G (σ w) := funext fun w => by
      simp only [IsotopyPath.comp, σ]
      split_ifs with h₁ h₂
      · rw [hβ0 (4 * w - 1) (by linarith), hβ0 (2 * w - 1) (by linarith)]
        ring_nf
      · rw [hβ1 (4 * w) (by linarith), hβ0 (2 * w - 1) (by linarith)]
        ring_nf
      · rw [hβ1 (4 * w) (by linarith), hβ1 (4 * w - 1) (by linarith)]
        ring_nf
    simp only [β] at key eσ
    simp only [eσ] at key
    refine hP.holds_isotopicB (LinkCobordism.isotopicB_track_comp hG hσ
      (contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _)))
      (by norm_num : (0 : ℝ) < 1 / 12) (fun w hw => ?_) _ h) key
    rcases hw with hw | hw
    · show σ w = a + (b - a) * β w
      simp only [σ, hβ0 w (by linarith), hβ0 (4 * w) (by linarith), hβ0 (4 * w - 1) (by linarith),
        hβ0 (2 * w - 1) (by linarith)]
      ring
    · show σ w = a + (b - a) * β w
      simp only [σ, hβ1 w (by linarith), hβ1 (4 * w) (by linarith), hβ1 (4 * w - 1) (by linarith),
        hβ1 (2 * w - 1) (by linarith)]
      ring

end IsMovieClosed

end Knot

end
