/-
Glued borders of framings frame along interpolating data near a broken solution.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairFixedFraming

/-!
# Framings along fixed-end paths near a broken solution

Far before a solution of interpolating data a path near a trajectory of the first functional meets
only the first Hessians, far after it one near a trajectory of the second only the second ones.
So the data are those of the pieces moved in time on their sides, and the glued border of framings
of the pieces frames them along paths with fixed ends near these.

## Main results

* `FarTopology.InstantonClosed.eventually_isPathFraming_gluedBorder_before`: broken before.
* `FarTopology.InstantonClosed.eventually_isPathFraming_gluedBorder_after`: broken after.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The frames of the data rest. -/
theorem isRestingPath_homotopy_frame : IsRestingPath e H.frame 1 :=
  ⟨H.smooth_frame,
    fun t ht => by rw [H.frame_left t (by linarith), H.frame_left _ (by norm_num)],
    fun t ht => by rw [H.frame_right t ht, H.frame_right _ le_rfl]⟩

/-- **The glued border frames along paths with fixed ends near a solution broken before**, where
the Hessians at the three ends are injective: the trajectory of the first functional lies far
before the solution at time zero. -/
theorem eventually_isPathFraming_gluedBorder_before {α η γ : Form M} (hα : IsConnection α)
    (hη : IsConnection η) (hγ : IsConnection γ)
    (hiα : Function.Injective (hessianEnd P π hα))
    (hiη : Function.Injective (hessianEnd P π hη))
    (hiγ : Function.Injective (hessianEnd P' π' hγ)) {A B : ℝ → Form M}
    (hA : IsEndPath e α η A) (hB : IsEndPath e η γ B)
    {x₁ x₂ : Border (PairPath M) (PairPath M)}
    (hx₁ : IsPathFraming e (fun t => hessian P π (A t)) x₁)
    (hx₂ : IsPathFraming e (fun t => H.operatorAt t (B t)) x₂)
    {X : Type*} {l : Filter X} {a b : X → ℝ} (ha : Tendsto a l atBot) (hb : ∀ᶠ x in l, b x = 0)
    (p : X → ℝ → Form M) (hp : ∀ᶠ x in l, IsEndPath e α γ (p x))
    (hn : IsNearPieces e l a b A B p) :
    ∀ᶠ x in l,
      IsPathFraming e (fun t => H.operatorAt t (p x t)) (gluedBorder x₂ x₁ (b x, a x)) := by
  obtain ⟨g₁, hg₁, k₁⟩ := exists_isSwitchModel_hessian P π hα hη hiα hiη
  obtain ⟨g₂, hg₂, k₂⟩ := exists_isSwitchModel_homotopy H hη hγ hiη hiγ
  obtain ⟨g, hg, k⟩ := exists_isSwitchModel_homotopy H hα hγ hiα hiγ
  refine eventually_isPathFraming_gluedBorder_of_pieces (isRestingPath_homotopy_frame H)
    (r₁ := 1) ⟨(isRestingPath_frame e).smooth, fun _ _ => rfl, fun _ _ => rfl⟩
    (isRestingPath_homotopy_frame H) (hasTermLift_hessian P π (by norm_num))
    (hasTermLift_homotopy H (by norm_num)) hα hη hγ
    (eventually_small_weight hg₁ fun d hd C hC => k₁ d hd 3 (by norm_num) C hC)
    (eventually_small_weight hg₂ fun d hd C hC => k₂ d hd 3 (by norm_num) C hC)
    (eventually_small_weight hg fun d hd C hC => k d hd 3 (by norm_num) C hC)
    hA hB hx₁ hx₂ ((tendsto_neg_atBot_atTop.comp ha).congr' (hb.mono fun x hx => by simp [hx]))
    (fun ρ => ?_) (fun ρ => ?_) p hp hn
  · filter_upwards [hb, ha.eventually (eventually_lt_atBot (-(2 * ρ)))] with x hbx hax t ht
    have ht0 : t < 0 := by rw [hbx] at ht; linarith
    exact ⟨(eventually_lt_nhds ht0).mono fun s hs => H.frame_left s hs.le,
      fun C _ v _ => operatorAt_of_nonpos H ht0.le C v⟩
  · filter_upwards [hb] with x hbx t _
    exact ⟨.of_forall fun s => by simp [hbx], fun C _ v _ => by simp [hbx]⟩

/-- **The glued border frames along paths with fixed ends near a solution broken after**, where
the Hessians at the three ends are injective: the trajectory of the second functional lies far
after the solution at time zero. -/
theorem eventually_isPathFraming_gluedBorder_after {α η γ : Form M} (hα : IsConnection α)
    (hη : IsConnection η) (hγ : IsConnection γ)
    (hiα : Function.Injective (hessianEnd P π hα))
    (hiη : Function.Injective (hessianEnd P' π' hη))
    (hiγ : Function.Injective (hessianEnd P' π' hγ)) {A B : ℝ → Form M}
    (hA : IsEndPath e α η A) (hB : IsEndPath e η γ B)
    {x₁ x₂ : Border (PairPath M) (PairPath M)}
    (hx₁ : IsPathFraming e (fun t => H.operatorAt t (A t)) x₁)
    (hx₂ : IsPathFraming e (fun t => hessian P' π' (B t)) x₂)
    {X : Type*} {l : Filter X} {a b : X → ℝ} (hb : Tendsto b l atTop) (ha : ∀ᶠ x in l, a x = 0)
    (p : X → ℝ → Form M) (hp : ∀ᶠ x in l, IsEndPath e α γ (p x))
    (hn : IsNearPieces e l a b A B p) :
    ∀ᶠ x in l,
      IsPathFraming e (fun t => H.operatorAt t (p x t)) (gluedBorder x₂ x₁ (b x, a x)) := by
  obtain ⟨g₁, hg₁, k₁⟩ := exists_isSwitchModel_homotopy H hα hη hiα hiη
  obtain ⟨g₂, hg₂, k₂⟩ := exists_isSwitchModel_hessian P' π' hη hγ hiη hiγ
  obtain ⟨g, hg, k⟩ := exists_isSwitchModel_homotopy H hα hγ hiα hiγ
  refine eventually_isPathFraming_gluedBorder_of_pieces (isRestingPath_homotopy_frame H)
    (isRestingPath_homotopy_frame H) (r₂ := 1)
    ⟨(isRestingPath_frame e').smooth, fun _ _ => rfl, fun _ _ => rfl⟩
    (hasTermLift_homotopy H (by norm_num))
    ((hasTermLift_hessian P' π' (by norm_num)).changeFrame (by norm_num)) hα hη hγ
    (eventually_small_weight hg₁ fun d hd C hC => k₁ d hd 3 (by norm_num) C hC)
    (eventually_small_weight hg₂ fun d hd C hC => ?_)
    (eventually_small_weight hg fun d hd C hC => k d hd 3 (by norm_num) C hC)
    hA hB hx₁ hx₂ (hb.congr' (ha.mono fun x hx => by simp [hx]))
    (fun ρ => ?_) (fun ρ => ?_) p hp hn
  · obtain ⟨R, Zm, Zp, hR⟩ := k₂ d hd 3 (by norm_num) C (hC.changeFrame hη hγ)
    exact hR.exists_changeFrame
  · filter_upwards [ha] with x hax t _
    exact ⟨.of_forall fun s => by simp [hax], fun C _ v _ => by simp [hax]⟩
  · filter_upwards [ha, hb.eventually (eventually_gt_atTop (2 * ρ + 2))] with x hax hbx t ht
    have ht1 : 1 < t := by rw [hax] at ht; linarith
    exact ⟨(eventually_gt_nhds ht1).mono fun s hs => H.frame_right s hs.le,
      fun C _ v _ => operatorAt_of_one_le H ht1.le C v⟩

end FarTopology.InstantonClosed

end
