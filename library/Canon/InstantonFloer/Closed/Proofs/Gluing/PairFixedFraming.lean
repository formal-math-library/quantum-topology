/-
Glued borders of framings frame along paths with fixed ends near two pieces.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFramings
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedModelInstances

/-!
# Framings along fixed-end paths near two pieces

Operators of paths which on the two sides are those of two pieces moved in time have, where all
have models in every small weight, models spliced from those of the pieces along paths near them.
So framings of the pieces glue as pieces for gluing, and the glued border frames along all paths
with fixed ends near the pieces.  Hessians along paths with ends where they are injective are an
instance.

## Main results

* `FarTopology.InstantonClosed.eventually_exists_gluingPiece_of_pieces`: glued pieces.
* `FarTopology.InstantonClosed.eventually_isPathFraming_gluedBorder_of_pieces`: the engine.
* `FarTopology.InstantonClosed.eventually_isPathFraming_gluedBorder`: Hessians.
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
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable [ConnectedSpace M]

/-- **Gluing pieces of framings.**  Where operators are, on the sides, those of two pieces moved
in time, and all three have models in every small weight, framings of the pieces glue in each small
weight along all paths with fixed ends near them to pieces of their glued border with one bound,
whose coordinates of the unknowns are those of the pieces moved in time. -/
theorem eventually_exists_gluingPiece_of_pieces {F F₁ F₂ : ℝ → OrientedFrame o}
    {r r₁ r₂ : ℝ} (hF : IsRestingPath e F r) (hF₁ : IsRestingPath e F₁ r₁)
    (hF₂ : IsRestingPath e F₂ r₂) {Φ Φ₁ Φ₂ : ℝ → Form M → Pair M → Pair M}
    (h₁ : HasTermLift e 3 F₁ Φ₁) (h₂ : HasTermLift e 3 F₂ Φ₂) {α η γ : Form M}
    (hα : IsConnection α) (hη : IsConnection η) (hγ : IsConnection γ)
    {Dm Dn Dp : PairPath M → PairPath M}
    (hm₁ : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ C, IsEndPath e α η C → ∃ B Xm Xp,
      IsSwitchModel e 3 d (fun t => Φ₁ t (C t)) Dm Dn F₁ r₁ B Xm Xp)
    (hm₂ : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ C, IsEndPath e η γ C → ∃ B Xm Xp,
      IsSwitchModel e 3 d (fun t => Φ₂ t (C t)) Dn Dp F₂ r₂ B Xm Xp)
    (hm : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ C, IsEndPath e α γ C → ∃ B Xm Xp,
      IsSwitchModel e 3 d (fun t => Φ t (C t)) Dm Dp F r B Xm Xp)
    {A B : ℝ → Form M} (hA : IsEndPath e α η A) (hB : IsEndPath e η γ B)
    {x₁ x₂ : Border (PairPath M) (PairPath M)}
    (hx₁ : IsPathFraming e (fun t => Φ₁ t (A t)) x₁)
    (hx₂ : IsPathFraming e (fun t => Φ₂ t (B t)) x₂)
    {X : Type*} {l : Filter X} {a b : X → ℝ} (hab : Tendsto (fun x => b x - a x) l atTop)
    (hleft : ∀ ρ, ∀ᶠ x in l, ∀ t, t ≤ (a x + b x) / 2 + ρ →
      F =ᶠ[𝓝 t] (fun s => F₁ (s - a x)) ∧
        ∀ C, IsConnection C → ∀ v, IsSmoothPair v → Φ t C v = Φ₁ (t - a x) C v)
    (hright : ∀ ρ, ∀ᶠ x in l, ∀ t, (a x + b x) / 2 - ρ ≤ t →
      F =ᶠ[𝓝 t] (fun s => F₂ (s - b x)) ∧
        ∀ C, IsConnection C → ∀ v, IsSmoothPair v → Φ t C v = Φ₂ (t - b x) C v)
    (p : X → ℝ → Form M) (hp : ∀ᶠ x in l, IsEndPath e α γ (p x))
    (hn : IsNearPieces e l a b A B p) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ c, ∀ᶠ x in l, ∃ (R : Fin 2 → ℝ →ᵇ
          (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Zm Zp : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (q : GluingPiece e 3 d F (R 0) (gluedBorder x₂ x₁ (b x, a x))
        ((Fin x₂.m → ℝ) × (Fin x₁.m → ℝ)) ((Fin x₂.n → ℝ) × (Fin x₁.n → ℝ))),
      IsSwitchModel e 3 d (fun t => Φ t (p x t)) Dm Dp F r R Zm Zp ∧ ‖q.sol‖ ≤ c ∧
      ∀ (h : x₂.m + x₁.m = (gluedBorder x₂ x₁ (b x, a x)).m) z,
        q.unknowns z = ((Real.exp (d * b x) • fun i => z (Fin.cast h (Fin.castAdd x₁.m i))),
          Real.exp (d * a x) • fun i => z (Fin.cast h (Fin.natAdd x₂.m i))) := by
  obtain ⟨-, hx₁f⟩ := hx₁
  obtain ⟨-, hx₂f⟩ := hx₂
  have h3 : 2 ≤ 3 := by norm_num
  filter_upwards [eventually_exists_isBorderReading (e := e) h3 x₁ hx₁f.1 hx₁f.2.1,
    eventually_exists_isBorderReading (e := e) h3 x₂ hx₂f.1 hx₂f.2.1, hm₁, hm₂, hm]
    with d hd₁ hd₂ hk₁ hk₂ hk
  obtain ⟨B₁, Xm₁, Xp₁, M₁⟩ := hk₁ A hA
  obtain ⟨B₂, Xm₂, Xp₂, M₂⟩ := hk₂ B hB
  have hex : ∀ x, ∃ R Zm Zp, IsEndPath e α γ (p x) →
      IsSwitchModel e 3 d (fun t => Φ t (p x t)) Dm Dp F r R Zm Zp := fun x => by
    by_cases h : IsEndPath e α γ (p x)
    · obtain ⟨R, Zm, Zp, hR⟩ := hk _ h
      exact ⟨R, Zm, Zp, fun _ => hR⟩
    · exact ⟨B₁, Xm₁, Xp₁, fun h' => absurd h' h⟩
  choose R Zm Zp hR using hex
  have hs : IsSplicedModel e l a b F₁ F₂ (fun _ => F) B₁ B₂ R :=
    isSplicedModel_of_pieces h3 hA hB hα hη hη hγ hn (hp.mono fun _ h => h.1) h₁ h₂ hab
      (Φ := fun _ => Φ) hleft hright M₁ M₂ (hp.mono fun x hx => hR x hx)
  obtain ⟨Ψ₁, Q₁, hr₁⟩ := hd₁ _ _ hF₁
  obtain ⟨Ψ₂, Q₂, hr₂⟩ := hd₂ _ _ hF₂
  obtain ⟨p₁, hu₁, -, hw₁⟩ := exists_gluingPiece M₁.linearised hr₁ hx₁f
  obtain ⟨p₂, hu₂, -, hw₂⟩ := exists_gluingPiece M₂.linearised hr₂ hx₂f
  obtain ⟨C₀, -, hC₀⟩ := exists_isFrameBound hF h3
  obtain ⟨C₁, -, hC₁⟩ := exists_isFrameBound hF₁ h3
  obtain ⟨C₂, -, hC₂⟩ := exists_isFrameBound hF₂ h3
  have hmono : ∀ {C : ℝ} {f : OrientedFrame o}, IsFrameBound e 3 C f → C ≤ max C₀ (max C₁ C₂) →
      IsFrameBound e 3 (max C₀ (max C₁ C₂)) f := fun {C f} h hle u v hv =>
    ⟨(h u v hv).1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
      (h u v hv).2.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩
  obtain ⟨L, ε, η₀, hL, hε, hη₀, hglue⟩ := exists_glued_gluingPiece (e := e) (n := 3) (d := d)
    (C := max C₀ (max C₁ C₂))
    (P := Fin x₁.m → ℝ) (Y := Fin x₁.n → ℝ) (P' := Fin x₂.m → ℝ) (Y' := Fin x₂.n → ℝ)
    (le_max_of_le_left (norm_nonneg p₁.sol) : 0 ≤ max ‖p₁.sol‖ ‖p₂.sol‖) one_pos
  obtain ⟨T₁, hT₁, ht₁⟩ := hw₁ η₀ hη₀
  obtain ⟨T₂, hT₂, ht₂⟩ := hw₂ η₀ hη₀
  refine ⟨48 * max ‖p₁.sol‖ ‖p₂.sol‖, ?_⟩
  filter_upwards [hp, hab.eventually_gt_atTop (2 * (L + T₁ + T₂)), hs.frame_left L,
    hs.frame_right L, hs.near_left L ε hε, hs.near_right L ε hε]
    with x hpx hfar hfl hfr hnl hnr
  obtain ⟨q₁, hq₁, hU₁, -⟩ := p₁.exists_translate (a x)
  obtain ⟨q₂, hq₂, hU₂, -⟩ := p₂.exists_translate (b x)
  obtain ⟨_, q', -, hq', hG⟩ := hglue q₁ q₂ (F := F) (B := R x 0)
    (m := (a x + b x) / 2) h3 hF (hF₁.comp_sub (a x)) (hF₂.comp_sub (b x))
    (fun t => hmono (hC₀ t) (le_max_left _ _))
    (fun t => hmono (hC₁ _) ((le_max_left _ _).trans (le_max_right _ _)))
    (fun t => hmono (hC₂ _) ((le_max_right _ _).trans (le_max_right _ _)))
    ((hq₁ _ _ _ _ ht₁).mono (le_max_left _ _) le_rfl le_rfl le_rfl)
    ((hq₂ _ _ _ _ ht₂).mono (le_max_right _ _) le_rfl le_rfl le_rfl) hη₀.le le_rfl
    (by linarith) (by linarith) hfl hfr
    (fun t ht => by simpa [sub_eq_add_neg] using hnl t ht 0)
    (fun t ht => by simpa [sub_eq_add_neg] using hnr t ht 0)
  refine ⟨R x, Zm x, Zp x, q', hR x hpx, hq'.norm_sol, fun h z => ?_⟩
  refine (hG.unknowns_eq' h z).trans ?_
  rw [hU₁ rfl, hU₂ rfl, hu₁, hu₂]
  rfl

/-- **Gluing framings of two pieces.**  Where operators are, on the sides, those of two pieces
moved in time, and all three have models in every small weight, the glued border of framings of
the pieces frames along all paths with fixed ends near them. -/
theorem eventually_isPathFraming_gluedBorder_of_pieces {F F₁ F₂ : ℝ → OrientedFrame o}
    {r r₁ r₂ : ℝ} (hF : IsRestingPath e F r) (hF₁ : IsRestingPath e F₁ r₁)
    (hF₂ : IsRestingPath e F₂ r₂) {Φ Φ₁ Φ₂ : ℝ → Form M → Pair M → Pair M}
    (h₁ : HasTermLift e 3 F₁ Φ₁) (h₂ : HasTermLift e 3 F₂ Φ₂) {α η γ : Form M}
    (hα : IsConnection α) (hη : IsConnection η) (hγ : IsConnection γ)
    {Dm Dn Dp : PairPath M → PairPath M}
    (hm₁ : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ C, IsEndPath e α η C → ∃ B Xm Xp,
      IsSwitchModel e 3 d (fun t => Φ₁ t (C t)) Dm Dn F₁ r₁ B Xm Xp)
    (hm₂ : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ C, IsEndPath e η γ C → ∃ B Xm Xp,
      IsSwitchModel e 3 d (fun t => Φ₂ t (C t)) Dn Dp F₂ r₂ B Xm Xp)
    (hm : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ C, IsEndPath e α γ C → ∃ B Xm Xp,
      IsSwitchModel e 3 d (fun t => Φ t (C t)) Dm Dp F r B Xm Xp)
    {A B : ℝ → Form M} (hA : IsEndPath e α η A) (hB : IsEndPath e η γ B)
    {x₁ x₂ : Border (PairPath M) (PairPath M)}
    (hx₁ : IsPathFraming e (fun t => Φ₁ t (A t)) x₁)
    (hx₂ : IsPathFraming e (fun t => Φ₂ t (B t)) x₂)
    {X : Type*} {l : Filter X} {a b : X → ℝ} (hab : Tendsto (fun x => b x - a x) l atTop)
    (hleft : ∀ ρ, ∀ᶠ x in l, ∀ t, t ≤ (a x + b x) / 2 + ρ →
      F =ᶠ[𝓝 t] (fun s => F₁ (s - a x)) ∧
        ∀ C, IsConnection C → ∀ v, IsSmoothPair v → Φ t C v = Φ₁ (t - a x) C v)
    (hright : ∀ ρ, ∀ᶠ x in l, ∀ t, (a x + b x) / 2 - ρ ≤ t →
      F =ᶠ[𝓝 t] (fun s => F₂ (s - b x)) ∧
        ∀ C, IsConnection C → ∀ v, IsSmoothPair v → Φ t C v = Φ₂ (t - b x) C v)
    (p : X → ℝ → Form M) (hp : ∀ᶠ x in l, IsEndPath e α γ (p x))
    (hn : IsNearPieces e l a b A B p) :
    ∀ᶠ x in l, IsPathFraming e (fun t => Φ t (p x t)) (gluedBorder x₂ x₁ (b x, a x)) := by
  obtain ⟨d, c, hc⟩ := (eventually_exists_gluingPiece_of_pieces hF hF₁ hF₂ h₁ h₂ hα hη hγ hm₁
    hm₂ hm hA hB hx₁ hx₂ hab hleft hright p hp hn).exists
  filter_upwards [hc] with x ⟨R, Zm, Zp, q, hR, _⟩
  exact ⟨hx₂.1.add hx₁.1, q.isFraming hR.linearised⟩

variable {P : PerturbationFamily e} {π : P.Element}

/-- **The glued border frames along paths with fixed ends near two pieces**, where the Hessians
at the three ends are injective and the pieces are far apart. -/
theorem eventually_isPathFraming_gluedBorder {α η γ : Form M} (hα : IsConnection α)
    (hη : IsConnection η) (hγ : IsConnection γ)
    (hiα : Function.Injective (hessianEnd P π hα))
    (hiη : Function.Injective (hessianEnd P π hη))
    (hiγ : Function.Injective (hessianEnd P π hγ)) {A B : ℝ → Form M}
    (hA : IsEndPath e α η A) (hB : IsEndPath e η γ B)
    {x₁ x₂ : Border (PairPath M) (PairPath M)}
    (hx₁ : IsPathFraming e (fun t => hessian P π (A t)) x₁)
    (hx₂ : IsPathFraming e (fun t => hessian P π (B t)) x₂)
    {X : Type*} {l : Filter X} {a b : X → ℝ} (hab : Tendsto (fun x => b x - a x) l atTop)
    (p : X → ℝ → Form M) (hp : ∀ᶠ x in l, IsEndPath e α γ (p x))
    (hn : IsNearPieces e l a b A B p) :
    ∀ᶠ x in l,
      IsPathFraming e (fun t => hessian P π (p x t)) (gluedBorder x₂ x₁ (b x, a x)) := by
  obtain ⟨g₁, hg₁, k₁⟩ := exists_isSwitchModel_hessian P π hα hη hiα hiη
  obtain ⟨g₂, hg₂, k₂⟩ := exists_isSwitchModel_hessian P π hη hγ hiη hiγ
  obtain ⟨g, hg, k⟩ := exists_isSwitchModel_hessian P π hα hγ hiα hiγ
  have hrest : IsRestingPath e (fun _ => e) 1 :=
    ⟨(isRestingPath_frame e).smooth, fun _ _ => rfl, fun _ _ => rfl⟩
  exact eventually_isPathFraming_gluedBorder_of_pieces hrest hrest hrest
    (Φ := fun _ => hessian P π) (hasTermLift_hessian P π (by norm_num))
    (hasTermLift_hessian P π (by norm_num)) hα hη hγ
    (eventually_small_weight hg₁ fun d hd C hC => k₁ d hd 3 (by norm_num) C hC)
    (eventually_small_weight hg₂ fun d hd C hC => k₂ d hd 3 (by norm_num) C hC)
    (eventually_small_weight hg fun d hd C hC => k d hd 3 (by norm_num) C hC)
    hA hB hx₁ hx₂ hab (fun _ => .of_forall fun _ _ _ => ⟨.refl _ _, fun _ _ _ _ => rfl⟩)
    (fun _ => .of_forall fun _ _ _ => ⟨.refl _ _, fun _ _ _ _ => rfl⟩) p hp hn

end FarTopology.InstantonClosed

end
