import Canon.CyclicExpansion.Proofs.Existence.SectorValue
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.ArcReplacement
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.OuterPiece

/-!
# Pairs of framed arcs over a plane chart in the product with the circle

Over a chart `w` of the plane in a surface `X` a path in the plane with an angle and a vector
gives framed points of `X × S¹`. A link holds two such arcs over the rectangle `(-1,1) × (-2,2)`
when these are all its framed points over it; either arc may be exchanged for another, or moved,
as long as it avoids the other one, and a local model inside the rectangle may be put in their
place.

## Main definitions

* `Canon.Saddle.chartPoint`, `Canon.Saddle.chartBand`: the framed points.
* `Canon.Saddle.HoldsPair`: a link holds two arcs over the rectangle.

## Main results

* `Canon.Saddle.tangentMap_turn`: tangent maps of maps through the chart.
* `Canon.Saddle.HoldsPair.exists_exchange`, `Canon.Saddle.HoldsPair.isIsotopic_of_family`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.Saddle

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {w : ℝ × ℝ → X}

/-- The point of the product with the circle over a point of the chart at an angle in turns. -/
def turn (w : ℝ × ℝ → X) (z : (ℝ × ℝ) × ℝ) : X × Circle := (w z.1, Circle.exp (2 * π * z.2))

/-- The framed point over `q` at the angle `θ`, with the vector `(v, c)` of the chart and the
circle. -/
def chartPoint (w : ℝ × ℝ → X) (q : ℝ × ℝ) (θ : ℝ) (v : ℝ × ℝ) (c : ℝ) :
    TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  tangentMap 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡 2).prod (𝓡 1)) (turn w) ⟨(q, θ), ((v, c) : (ℝ × ℝ) × ℝ)⟩

/-- The framed points along a path of the plane with an angle and a vector. -/
def chartBand (w : ℝ × ℝ → X) (γ : ℝ → ℝ × ℝ) (θ : ℝ → ℝ) (v : ℝ → ℝ × ℝ) (c : ℝ → ℝ) (u : ℝ) :
    TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  chartPoint w (γ u) (θ u) (v u) (c u)

theorem chartPoint_proj (q : ℝ × ℝ) (θ : ℝ) (v : ℝ × ℝ) (c : ℝ) :
    (chartPoint w q θ v c).proj = (w q, Circle.exp (2 * π * θ)) := rfl

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
theorem turn_eq_turn_iff (hw : Injective w) {q q' : ℝ × ℝ} {θ θ' : ℝ} :
    turn w (q, θ) = turn w (q', θ') ↔ q = q' ∧ ∃ k : ℤ, θ = θ' + k := by
  refine ⟨fun h => ?_, fun ⟨hq, k, hk⟩ => Prod.ext (congrArg w hq) ?_⟩
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    exact ⟨hw (congrArg Prod.fst h), k, by nlinarith [Real.two_pi_pos]⟩
  · exact Circle.exp_eq_exp.2 ⟨k, by rw [hk]; ring⟩

section

variable [IsManifold (𝓡 2) ∞ X] (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
include hws

omit [IsManifold (𝓡 2) ∞ X] in
theorem contMDiff_turn : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡 2).prod (𝓡 1)) ∞ (turn w) :=
  (hws.comp contDiff_fst.contMDiff).prodMk
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_snd).contMDiff)

omit [IsManifold (𝓡 2) ∞ X] in
/-- The differential of `turn` in the two factors. -/
theorem mfderiv_turn_apply (z v : (ℝ × ℝ) × ℝ) :
    mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡 2).prod (𝓡 1)) (turn w) z v =
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w z.1 v.1, v.2 • (circlePush z.2).2) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w z.1 := hws.mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp (2 * π * s)) z.2 :=
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).mdifferentiableAt
      (n := ∞) (by simp)
  have h1 := hd.hasMFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).hasMFDerivAt
  have h2 := he.hasMFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).hasMFDerivAt
  change mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡 2).prod (𝓡 1))
    (fun z => ((w ∘ Prod.fst) z, ((fun s : ℝ => Circle.exp (2 * π * s)) ∘ Prod.snd) z)) z v = _
  rw [(h1.prodMk h2).mfderiv]
  refine Prod.ext rfl ?_
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp (2 * π * s)) z.2 v.2 = _
  conv_lhs => rw [show v.2 = v.2 • (1 : ℝ) by simp]
  exact map_smul _ _ _

omit [IsManifold (𝓡 2) ∞ X] in
/-- The tangent map of a map through the chart and an angle. -/
theorem tangentMap_turn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → (ℝ × ℝ) × ℝ} {p : E} (hF : DifferentiableAt ℝ F p) (v : E) :
    tangentMap 𝓘(ℝ, E) ((𝓡 2).prod (𝓡 1)) (turn w ∘ F) ⟨p, v⟩ =
      chartPoint w (F p).1 (F p).2 (fderiv ℝ F p v).1 (fderiv ℝ F p v).2 := by
  rw [tangentMap_comp_at (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) E)
    ((contMDiff_turn hws).mdifferentiableAt (by simp)) hF.mdifferentiableAt]
  refine congrArg (tangentMap 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡 2).prod (𝓡 1)) (turn w)) ?_
  exact congrArg (Bundle.TotalSpace.mk (F p)) (by rw [mfderiv_eq_fderiv]; rfl)

theorem contMDiff_chartPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q v : E → ℝ × ℝ} {θ c : E → ℝ} (hq : ContDiff ℝ ∞ q) (hθ : ContDiff ℝ ∞ θ)
    (hv : ContDiff ℝ ∞ v) (hc : ContDiff ℝ ∞ c) :
    ContMDiff 𝓘(ℝ, E) ((𝓡 2).prod (𝓡 1)).tangent ∞
      fun e => chartPoint w (q e) (θ e) (v e) (c e) := by
  have hl : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, (ℝ × ℝ) × ℝ).tangent ∞ fun e =>
      (⟨(q e, θ e), ((v e, c e) : (ℝ × ℝ) × ℝ)⟩ : TangentBundle 𝓘(ℝ, (ℝ × ℝ) × ℝ) _) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, (ℝ × ℝ) × ℝ)) (n := ∞)).comp
      (contMDiff_iff_contDiff.2 ((hq.prodMk hθ).prodMk (hv.prodMk hc)) :
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) ∞
          fun e => ((q e, θ e), (v e, c e)))
  exact ((contMDiff_turn hws).contMDiff_tangentMap (by simp)).comp hl

omit [IsManifold (𝓡 2) ∞ X] in
theorem chartPoint_flat (q : ℝ × ℝ) (θ : ℝ) :
    chartPoint w q θ 0 1 = (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
      (⟨w q, (0 : EuclideanSpace ℝ (Fin 2))⟩, circlePush θ) := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  refine (mfderiv_turn_apply hws (q, θ) ((0 : ℝ × ℝ), (1 : ℝ))).trans ?_
  exact Prod.ext (map_zero _) (one_smul _ _)

end

/-- The rectangle `(-1,1) × (-2,2)` of the chart, times the circle. -/
def slab (w : ℝ × ℝ → X) : Set (X × Circle) := Prod.fst ⁻¹' (w '' (Ioo (-1) 1 ×ˢ Ioo (-2) 2))

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
theorem turn_mem_slab_iff (hw : Injective w) {z : (ℝ × ℝ) × ℝ} :
    turn w z ∈ slab w ↔ |z.1.1| < 1 ∧ |z.1.2| < 2 := by
  rw [abs_lt, abs_lt]
  change w z.1 ∈ w '' _ ↔ _
  rw [hw.mem_set_image]
  rfl

/-- An arc of framed points of the rectangle, its ends outside. -/
abbrev IsSlabArc [IsManifold (𝓡 2) ∞ X] (w : ℝ × ℝ → X) (R : ℝ)
    (P : ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle)) : Prop :=
  IsArc (slab w) R P

/-- The two arcs do not meet. -/
def Avoids (R : ℝ) (P Q : ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle)) : Prop :=
  ∀ s ∈ Ioo (-R) R, ∀ t ∈ Ioo (-R) R, (P s).proj ≠ (Q t).proj

theorem Avoids.symm {R : ℝ} {P Q : ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    (h : Avoids R P Q) : Avoids R Q P := fun s hs t ht e => h t ht s hs e.symm

theorem avoids_chartBand (hw : Injective w) {R : ℝ} {γ δ : ℝ → ℝ × ℝ} {θ θ' : ℝ → ℝ}
    {v v' : ℝ → ℝ × ℝ} {c c' : ℝ → ℝ}
    (h : ∀ s ∈ Ioo (-R) R, ∀ t ∈ Ioo (-R) R, γ s = δ t → ∀ k : ℤ, θ s ≠ θ' t + k) :
    Avoids R (chartBand w γ θ v c) (chartBand w δ θ' v' c') := fun s hs t ht e => by
  obtain ⟨hq, k, hk⟩ := (turn_eq_turn_iff hw).1 e
  exact h s hs t ht hq k hk

variable [IsManifold (𝓡 2) ∞ X]

theorem isBandAt_chartBand (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p)) {γ v : ℝ → ℝ × ℝ} {θ c : ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hθ : ContDiff ℝ ∞ θ) (hv : ContDiff ℝ ∞ v) (hc : ContDiff ℝ ∞ c)
    {u : ℝ}
    (hli : ∀ a b : ℝ, a • deriv γ u + b • v u = 0 → a * deriv θ u + b * c u = 0 →
      a = 0 ∧ b = 0) :
    IsBandAt (chartBand w γ θ v c) u := by
  refine ⟨contMDiff_chartPoint hws hγ hθ hv hc u, ?_⟩
  have hd : DifferentiableAt ℝ (fun u => (γ u, θ u)) u :=
    ((hγ.prodMk hθ).differentiable (by simp)).differentiableAt
  have hvel : curveVelocity ((𝓡 2).prod (𝓡 1)) (fun y => (chartBand w γ θ v c y).proj) u =
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡 2).prod (𝓡 1)) (turn w) (γ u, θ u)
        ((deriv γ u, deriv θ u) : (ℝ × ℝ) × ℝ) := by
    change mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 1)) (turn w ∘ fun u => (γ u, θ u)) u (1 : ℝ) = _
    rw [mfderiv_comp u ((contMDiff_turn hws).mdifferentiableAt (by simp)) hd.mdifferentiableAt,
      mfderiv_eq_fderiv]
    refine congrArg (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡 2).prod (𝓡 1)) (turn w) (γ u, θ u)) ?_
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun u => (γ u, θ u)) (x := u)).trans
      (((hγ.differentiable (by simp) u).hasDerivAt).prodMk
        ((hθ.differentiable (by simp) u).hasDerivAt)).deriv
  rw [hvel]
  change LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
    ![mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡 2).prod (𝓡 1)) (turn w) (γ u, θ u) (deriv γ u, deriv θ u),
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡 2).prod (𝓡 1)) (turn w) (γ u, θ u) (v u, c u)]
  refine LinearIndependent.pair_iff.2 fun a b e => ?_
  rw [mfderiv_turn_apply hws, mfderiv_turn_apply hws] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero] at e1
  simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero] at e2
  have e2' : (a * deriv θ u + b * c u) •
      ((circlePush (θ u)).2 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    rw [add_smul, mul_smul, mul_smul]; exact e2
  refine hli a b (hwi (γ u) ?_) ((smul_eq_zero.1 e2').resolve_right (circlePush_snd_ne_zero _))
  erw [map_add, map_smul, map_smul, map_zero]
  exact e1

theorem isSlabArc_chartBand (hwo : IsOpenEmbedding w)
    (hws : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w)
    (hwi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p)) {R : ℝ} {γ v : ℝ → ℝ × ℝ}
    {θ c : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hθ : ContDiff ℝ ∞ θ) (hv : ContDiff ℝ ∞ v)
    (hc : ContDiff ℝ ∞ c)
    (hli : ∀ u ∈ Ioo (-R) R, ∀ a b : ℝ, a • deriv γ u + b • v u = 0 →
      a * deriv θ u + b * c u = 0 → a = 0 ∧ b = 0)
    (hmem : ∀ u ∈ Ioo (-R) R, |(γ u).1| < 1 ∧ |(γ u).2| < 2)
    (hend : ∀ u, |u| = R → 2 ≤ |(γ u).2|) (hinj : InjOn γ (Ioo (-R) R)) :
    IsSlabArc w R (chartBand w γ θ v c) where
  band u hu := isBandAt_chartBand hws hwi hγ hθ hv hc (hli u hu)
  continuous := (contMDiff_turn hws).continuous.comp (hγ.continuous.prodMk hθ.continuous)
  mem u hu := (turn_mem_slab_iff hwo.injective (z := (γ u, θ u))).2 (hmem u hu)
  notMem u hu h :=
    absurd ((turn_mem_slab_iff hwo.injective (z := (γ u, θ u))).1 h).2 (not_lt.2 (hend u hu))
  injOn s hs t ht e := hinj hs ht ((turn_eq_turn_iff hwo.injective
    (θ := θ s) (θ' := θ t)).1 e).1

variable {C K : Set (TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle))} {R : ℝ}
  {P Q P' Q' : ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle)}
  {L L' : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)}

/-- Over the rectangle the link consists of the two arcs, elsewhere of the framed points `C`. -/
def HoldsPair (w : ℝ × ℝ → X) (C : Set (TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle))) (R : ℝ)
    (P Q : ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle))
    (L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)) : Prop :=
  Disjoint (Bundle.TotalSpace.proj '' C) (slab w) ∧
    L.support = C ∪ (P '' Ioo (-R) R ∪ Q '' Ioo (-R) R)

namespace HoldsPair

theorem comm (h : HoldsPair w C R P Q L) : HoldsPair w C R Q P L :=
  ⟨h.1, by rw [h.2, union_comm (P '' _)]⟩

theorem holdsArc (h : HoldsPair w C R P Q L) (hP : IsSlabArc w R P)
    (hPQ : Avoids R P Q) :
    HoldsArc (slab w \ Bundle.TotalSpace.proj '' (Q '' Ioo (-R) R)) (C ∪ Q '' Ioo (-R) R) R P L ∧
      IsArc (slab w \ Bundle.TotalSpace.proj '' (Q '' Ioo (-R) R)) R P := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [image_union, disjoint_union_left]
    exact ⟨h.1.mono_right sdiff_subset, disjoint_sdiff_right⟩
  · rw [h.2, union_assoc, union_comm (P '' _)]
  · refine ⟨hP.band, hP.continuous, fun σ hσ => ⟨hP.mem σ hσ, ?_⟩,
      fun σ hσ hm => hP.notMem σ hσ hm.1, hP.injOn⟩
    rintro ⟨_, ⟨t, ht, rfl⟩, e⟩
    exact hPQ σ hσ t ht e.symm

/-- The first arc may be exchanged for one with the same ends. -/
theorem exists_exchange [T2Space X] (h : HoldsPair w C R P Q L) (hP : IsSlabArc w R P)
    (hP' : IsSlabArc w R P') (hPQ : Avoids R P Q) (hP'Q : Avoids R P' Q)
    (hend : ∀ σ, R - 1 / 4 ≤ |σ| → P' σ = P σ) :
    ∃ L' : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle), HoldsPair w C R P' Q L' := by
  obtain ⟨hL, harc⟩ := h.holdsArc hP hPQ
  have harc' : IsArc (slab w \ Bundle.TotalSpace.proj '' (Q '' Ioo (-R) R)) R P' :=
    ⟨hP'.band, hP'.continuous, fun σ hσ => ⟨hP'.mem σ hσ,
      fun ⟨_, ⟨t, ht, e'⟩, e⟩ => hP'Q σ hσ t ht (by subst e'; exact e.symm)⟩,
      fun σ hσ hm => hP'.notMem σ hσ hm.1, hP'.injOn⟩
  obtain ⟨L', -, hL'⟩ := harc.exists_holdsArc harc' hL hend
  exact ⟨L', h.1, by rw [hL', union_assoc, union_comm (Q '' _)]⟩

/-- A family of first arcs that avoid the second moves the link by an isotopy. -/
theorem isIsotopic_of_family [T2Space X]
    {F : ℝ × ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    (h₀ : HoldsPair w C R (fun σ => F (0, σ)) Q L)
    (h₁ : HoldsPair w C R (fun σ => F (1, σ)) Q L')
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡 1)).tangent ∞ F)
    (harc : ∀ s, IsSlabArc w R fun σ => F (s, σ))
    (havoid : ∀ s, Avoids R (fun σ => F (s, σ)) Q)
    (hend : ∀ s σ, R - 1 / 4 ≤ |σ| → F (s, σ) = F (0, σ)) : L.IsIsotopic L' := by
  have hfam : IsArcFamily (slab w \ Bundle.TotalSpace.proj '' (Q '' Ioo (-R) R)) R F := by
    refine ⟨hF, fun s => ⟨(harc s).band, (harc s).continuous, fun σ hσ => ⟨(harc s).mem σ hσ, ?_⟩,
      fun σ hσ hm => (harc s).notMem σ hσ hm.1, (harc s).injOn⟩, hend⟩
    rintro ⟨_, ⟨t, ht, rfl⟩, e⟩
    exact havoid s σ hσ t ht e.symm
  exact hfam.isIsotopic (h₀.holdsArc (harc 0) (havoid 0)).1
    (h₁.holdsArc (harc 1) (havoid 1)).1

/-- Links holding the same arcs are isotopic. -/
theorem isIsotopic [T2Space X] (h : HoldsPair w C R P Q L) (h' : HoldsPair w C R P Q L') :
    L.IsIsotopic L' :=
  FramedLink.isIsotopic_of_support_eq (by rw [h.2, h'.2])

end HoldsPair

variable {φ : EuclideanSpace ℝ (Fin 3) → X × Circle} {S S' : Set (EuclideanSpace ℝ (Fin 3))}

/-- The framed points of two arcs. -/
abbrev pairSupport (R : ℝ) (P Q : ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle)) :
    Set (TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle)) :=
  P '' Ioo (-R) R ∪ Q '' Ioo (-R) R

/-- The arcs are the model inside the cube. -/
def IsModelPair (φ : EuclideanSpace ℝ (Fin 3) → X × Circle) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (R : ℝ) (P Q : ℝ → TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle)) : Prop :=
  Skein.localPiece φ S ⊆ pairSupport R P Q ∧
    ∀ z ∈ pairSupport R P Q, z.proj ∈ φ '' Skein.modelBox → z ∈ Skein.localPiece φ S

theorem IsModelPair.agreesWith (h : HoldsPair w C R P Q L) (hφ : IsModelPair φ S R P Q)
    (hsub : φ '' Skein.modelBox ⊆ slab w) :
    Skein.AgreesWith φ
      (C ∪ {z ∈ pairSupport R P Q | z.proj ∉ φ '' Skein.modelBox}) S L := by
  refine ⟨?_, h.2.trans ?_⟩
  · rw [image_union, disjoint_union_left]
    refine ⟨h.1.mono_right hsub, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hmem
    exact hz.2 hmem
  · rw [union_assoc]
    refine congrArg (C ∪ ·) (subset_antisymm (fun z hz => ?_) ?_)
    · by_cases hm : z.proj ∈ φ '' Skein.modelBox
      · exact .inr (hφ.2 z hz hm)
      · exact .inl ⟨hz, hm⟩
    · rintro z (hz | hz)
      exacts [hz.1, hφ.1 hz]

/-- A link that agrees with another model holds the arcs of that model, which equal the first
ones outside the cube. -/
theorem IsModelPair.holdsPair {R' : ℝ} (h : HoldsPair w C R P Q L)
    (hφ' : IsModelPair φ S' R' P' Q')
    (hout : ∀ z, z.proj ∉ φ '' Skein.modelBox → (z ∈ pairSupport R P Q ↔ z ∈ pairSupport R' P' Q'))
    (hL' : Skein.AgreesWith φ (C ∪ {z ∈ pairSupport R P Q | z.proj ∉ φ '' Skein.modelBox}) S' L') :
    HoldsPair w C R' P' Q' L' := by
  refine ⟨h.1, hL'.2.trans ?_⟩
  rw [union_assoc]
  refine congrArg (C ∪ ·) (subset_antisymm ?_ fun z hz => ?_)
  · rintro z (hz | hz)
    exacts [(hout z hz.2).1 hz.1, hφ'.1 hz]
  · by_cases hm : z.proj ∈ φ '' Skein.modelBox
    · exact .inr (hφ'.2 z hz hm)
    · exact .inl ⟨(hout z hm).2 hz, hm⟩

end Canon.Saddle

end
