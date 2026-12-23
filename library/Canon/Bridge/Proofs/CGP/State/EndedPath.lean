/-
The bands of the ribbons of a diagram that end on a boundary.
-/
import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Lemmas.Analysis.EndClock

/-!
# The bands of ribbons that end on a boundary

An embedding of a neighbourhood of the part of a diagram in the open cube sends the ribbons with
free ends towards a boundary.  When near every free end the ribbon follows a framed curve that is
smooth up to the boundary, by a clock that tends to `0`, a change of parameter of the ribbon makes
its band smooth on the closed interval.  The vectors of the band are the side vectors, replaced by
the framing near the free ends.

## Main definitions

* `RibbonGraphB.Diagram.Realisation.endSide`: the vectors of the bands.
* `RibbonGraphB.Diagram.EndFlow`: a framed curve followed near a free end.
* `RibbonGraphB.Diagram.Realisation.IsEndedPath`: the band of a ribbon, ended by the flows.

## Main results

* `RibbonGraphB.Diagram.Realisation.endSide_cone`: the vectors stay in the cone of side vectors.
* `RibbonGraphB.Diagram.Realisation.exists_isEndedPath`: the band exists.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The parameter at distance `τ` from the end `e` is at distance `1 - τ` from the other end. -/
theorem dirParam_not (d : Bool) (t : ℝ) : dirParam (!d) t = dirParam d (1 - t) := by
  cases d <;> simp [dirParam]

/-- The two ends in the two parameters. -/
theorem dirParam_zero_one (d : Bool) : dirParam d 0 = level (!d) ∧ dirParam d 1 = level d := by
  cases d <;> simp [dirParam, level]

/-- The velocity of a curve run by a function of the parameter, within sets of parameters. -/
theorem mfderivWithin_comp_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : ℝ → M} {σ : ℝ → ℝ} {S T : Set ℝ} {t k : ℝ}
    (hf : MDifferentiableWithinAt 𝓘(ℝ) I f T (σ t)) (hσ : HasDerivWithinAt σ k S t)
    (hST : MapsTo σ S T) (hS : UniqueMDiffWithinAt 𝓘(ℝ) S t) :
    (mfderivWithin 𝓘(ℝ) I (f ∘ σ) S t (1 : ℝ) : E) =
      k • (mfderivWithin 𝓘(ℝ) I f T (σ t) (1 : ℝ) : E) := by
  rw [mfderivWithin_comp t hf hσ.differentiableWithinAt.mdifferentiableWithinAt hST hS,
    mfderivWithin_eq_fderivWithin, hσ.hasFDerivWithinAt.fderivWithin hS.uniqueDiffWithinAt]
  set L : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ) I f T (σ t)
  show L ((1 : ℝ) • k) = k • L 1
  rw [one_smul, ← map_smul, smul_eq_mul, mul_one]

/-- Independence is kept when the first vector is scaled. -/
private theorem linearIndependent_smul_pair {E : Type*} [AddCommGroup E] [Module ℝ E] {a b : E} {k : ℝ}
    (hk : k ≠ 0) (h : LinearIndependent ℝ ![a, b]) : LinearIndependent ℝ ![k • a, b] := by
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  rw [smul_smul] at hxy
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h _ y hxy
  exact ⟨(mul_eq_zero.1 h1).resolve_right hk, h2⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

open Classical in
/-- The share of the framing in the vectors of a band: it is `1` near the free ends and `0` at
the others. -/
def endWeight (D : Diagram A B) (r : Fin D.graph.ribbons) (s : ℝ) : ℝ :=
  (if D.graph.IsFree (r, false) then Real.smoothTransition (2 - 6 * s) else 0) +
    if D.graph.IsFree (r, true) then Real.smoothTransition (2 - 6 * (1 - s)) else 0

variable (D : Diagram A B) (r : Fin D.graph.ribbons)

/-- The share is smooth. -/
theorem contDiff_endWeight : ContDiff ℝ ∞ (D.endWeight r) := by
  unfold endWeight
  refine ContDiff.add ?_ ?_ <;> split_ifs <;>
    first
      | exact contDiff_const
      | exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The share lies between `0` and `1`. -/
theorem endWeight_mem (s : ℝ) : D.endWeight r s ∈ Icc (0 : ℝ) 1 := by
  have h0 := Real.smoothTransition.nonneg (2 - 6 * s)
  have h1 := Real.smoothTransition.nonneg (2 - 6 * (1 - s))
  have h2 := Real.smoothTransition.le_one (2 - 6 * s)
  have h3 := Real.smoothTransition.le_one (2 - 6 * (1 - s))
  have h4 : Real.smoothTransition (2 - 6 * s) = 0 ∨
      Real.smoothTransition (2 - 6 * (1 - s)) = 0 := by
    rcases le_or_gt s (1 / 2) with h | h
    · exact Or.inr (Real.smoothTransition.zero_of_nonpos (by linarith))
    · exact Or.inl (Real.smoothTransition.zero_of_nonpos (by linarith))
  unfold endWeight
  split_ifs <;> constructor <;> rcases h4 with h4 | h4 <;> linarith

/-- On an annulus the share is `0`. -/
theorem endWeight_annular (hr : D.graph.annular r = true) (s : ℝ) : D.endWeight r s = 0 := by
  have h : ∀ e, ¬ D.graph.IsFree (r, e) := fun e he => Bool.noConfusion (he.1.symm.trans hr)
  simp [endWeight, h]

/-- Near a free end the share is `1`. -/
theorem endWeight_near {e : Bool} (he : D.graph.IsFree (r, e)) {τ : ℝ} (hτ : τ ≤ 1 / 6) :
    D.endWeight r (dirParam (!e) τ) = 1 := by
  cases e <;> simp only [endWeight, Bool.not_false, Bool.not_true, dirParam, if_true,
    Bool.false_eq_true, if_false, sub_sub_cancel, if_pos he] <;>
  · rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 6 * τ by linarith),
      Real.smoothTransition.zero_of_nonpos (show 2 - 6 * (1 - τ) ≤ 0 by linarith)]
    simp

/-- At an attached end the share is `0`. -/
theorem endWeight_level {e : Bool} (he : ¬ D.graph.IsFree (r, e)) :
    D.endWeight r (level e) = 0 := by
  have h : Real.smoothTransition (2 - 6 : ℝ) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  cases e <;> simp [endWeight, level, if_neg he, h]

namespace Realisation

variable {D} (R : D.Realisation)

/-- The vectors of the bands: side vectors, turned into the framing near the free ends. -/
def endSide (r : Fin D.graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 - D.endWeight r s) • R.side r s + D.endWeight r s • D.framing r s

/-- The vectors are smooth. -/
theorem contDiff_endSide : ContDiff ℝ ∞ (R.endSide r) :=
  ((contDiff_const.sub (D.contDiff_endWeight r)).smul (R.side_contDiff r)).add
    ((D.contDiff_endWeight r).smul (D.framing_contDiff r))

/-- On an annulus the vectors are the side vectors. -/
theorem endSide_annular (hr : D.graph.annular r = true) : R.endSide r = R.side r :=
  funext fun s => by simp [endSide, D.endWeight_annular r hr s]

/-- At an attached end the vector is the side vector. -/
theorem endSide_level {e : Bool} (he : ¬ D.graph.IsFree (r, e)) :
    R.endSide r (level e) = R.side r (level e) := by
  simp [endSide, D.endWeight_level r he]

/-- Near a free end the vectors are the framing. -/
theorem endSide_near {e : Bool} (he : D.graph.IsFree (r, e)) {τ : ℝ} (hτ : τ ≤ 1 / 6) :
    R.endSide r (dirParam (!e) τ) = D.framing r (dirParam (!e) τ) := by
  simp [endSide, D.endWeight_near r he hτ]

/-- **The vectors stay in the cone of side vectors**, closed by the framing. -/
theorem endSide_cone {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < det3 (D.dirVel r s) (R.endSide r s) (D.framing r s) ∨
      R.endSide r s = D.framing r s := by
  rcases (D.endWeight_mem r s).2.lt_or_eq with h | h
  · left
    have e : det3 (D.dirVel r s) (R.endSide r s) (D.framing r s) =
        (1 - D.endWeight r s) * det3 (D.dirVel r s) (R.side r s) (D.framing r s) := by
      simp only [endSide, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    rw [e]
    exact mul_pos (by linarith) (R.side_pos r s hs)
  · right
    simp [endSide, h]

/-- The velocity and the vector of a band are independent. -/
theorem linearIndependent_endSide {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![D.dirVel r s, R.endSide r s] := by
  rcases R.endSide_cone r hs with h | h
  · exact linearIndependent_of_det3_pos h
  · exact h ▸ D.linearIndependent_dirVel r hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] (ψ : ℝ × ℝ × ℝ → M)

/-- A ribbon in the manifold, run in its direction, with these vectors. -/
def endBand (t : ℝ) : TangentBundle I M :=
  tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ
    ⟨D.strand r (dirParam (D.graph.dir r) t), R.endSide r (dirParam (D.graph.dir r) t)⟩

/-- The core of a band. -/
theorem endBand_proj (t : ℝ) :
    (R.endBand r I ψ t).proj = ψ (D.strand r (dirParam (D.graph.dir r) t)) := rfl

variable {I ψ} {U : Set (ℝ × ℝ × ℝ)} [IsManifold I ∞ M]

/-- A band is smooth where its core lies in the domain of the embedding. -/
theorem contMDiffOn_endBand (hψ : IsEmbeddingOn I ψ U) {J : Set ℝ}
    (hJ : ∀ t ∈ J, D.strand r (dirParam (D.graph.dir r) t) ∈ U) :
    ContMDiffOn 𝓘(ℝ) I.tangent ∞ (R.endBand r I ψ) J := by
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (fun t =>
      (⟨D.strand r (dirParam (D.graph.dir r) t), R.endSide r (dirParam (D.graph.dir r) t)⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) := by
    have h2 := (((D.strand_contDiff r).comp (contDiff_dirParam (D.graph.dir r))).contMDiff).prodMk
      ((R.contDiff_endSide r).comp (contDiff_dirParam (D.graph.dir r))).contMDiff
    rw [chartedSpaceSelf_prod] at h2
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h2
  exact ((hψ.smooth.contMDiffOn_tangentMapWithin (by simp) hψ.isOpen.uniqueMDiffOn).congr
    fun p hp => (tangentMapWithin_eq_tangentMap (hψ.isOpen.uniqueMDiffOn _ hp)
      ((hψ.smooth.contMDiffAt (hψ.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))).symm).comp
    h1.contMDiffOn hJ

omit [IsManifold I ∞ M] in
/-- Velocity and vector of a band in the manifold are independent. -/
theorem linearIndependent_endBand (hψ : IsEmbeddingOn I ψ U) {s k : ℝ} (hk : k ≠ 0)
    (hs : s ∈ Icc (0 : ℝ) 1) (hU : D.strand r s ∈ U) :
    LinearIndependent ℝ
      ![k • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.strand r s) (D.dirVel r s) : E),
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.strand r s) (R.endSide r s) : E)] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (R.linearIndependent_endSide r hs) (a * k) b <| by
    refine (injective_iff_map_eq_zero _).1 (hψ.immersed _ hU) _ ?_
    refine (map_add _ _ _).trans (Eq.trans (congrArg₂ (· + ·) ?_ (map_smul _ b _)) hab)
    exact (map_smul _ (a * k) _).trans (mul_smul a k _)
  exact ⟨(mul_eq_zero.1 h1).resolve_right hk, h2⟩

end Realisation

/-- **A framed curve followed near a free end**: it is smooth up to its start, transversal to its
vector there, and near the end the ribbon with its framing follows it, by a clock. -/
structure EndFlow (D : Diagram A B) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (ψ : ℝ × ℝ × ℝ → M) (U : Set (ℝ × ℝ × ℝ))
    (b : Fin D.graph.ribbons × Bool) where
  /-- The curve. -/
  flow : ℝ → TangentBundle I M
  /-- How far from the end the ribbon follows the curve. -/
  radius : ℝ
  /-- The parameter of the curve at a distance from the end. -/
  clock : ℝ → ℝ
  radius_pos : 0 < radius
  contDiffOn_clock : ContDiffOn ℝ ∞ clock (Ioo 0 radius)
  deriv_clock_pos : ∀ τ ∈ Ioo 0 radius, 0 < deriv clock τ
  clock_pos : ∀ τ ∈ Ioo 0 radius, 0 < clock τ
  tendsto_clock : Tendsto clock (𝓝[>] 0) (𝓝 0)
  smooth_flow : ContMDiffOn 𝓘(ℝ) I.tangent ∞ flow (Ici 0)
  independent_flow : LinearIndependent ℝ
    ![(mfderivWithin 𝓘(ℝ) I (fun u => (flow u).proj) (Ici 0) 0 (1 : ℝ) : E), (flow 0).2]
  flow_clock : ∀ τ ∈ Ioo 0 radius, D.strand b.1 (dirParam (!b.2) τ) ∈ U ∧
    flow (clock τ) = tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ
      ⟨D.strand b.1 (dirParam (!b.2) τ), D.framing b.1 (dirParam (!b.2) τ)⟩

namespace Realisation

variable {D} (R : D.Realisation) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {ψ : ℝ × ℝ × ℝ → M} {U : Set (ℝ × ℝ × ℝ)}
  (F : ∀ b, D.graph.IsFree b → D.EndFlow I ψ U b)

/-- `g` is the band of the ribbon `r` with its parameter changed by `θ`, ended by the flows. -/
structure IsEndedPath (r : Fin D.graph.ribbons) (θ : ℝ → ℝ) (g : ℝ → TangentBundle I M) :
    Prop where
  zero : θ 0 = 0
  one : θ 1 = 1
  strictMono : StrictMono θ
  continuous : Continuous θ
  inside : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv θ t ∧ g t = R.endBand r I ψ (θ t) ∧
    (mfderivWithin 𝓘(ℝ) I (fun u => (g u).proj) (Icc 0 1) t (1 : ℝ) : E) =
      deriv θ t • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ
        (D.strand r (dirParam (D.graph.dir r) (θ t)))
        (D.dirVel r (dirParam (D.graph.dir r) (θ t)))
  attached : ∀ b : Fin 2, ¬ D.graph.IsFree (r, finTwoEquiv b == D.graph.dir r) →
    g ((b : ℕ) : ℝ) = R.endBand r I ψ ((b : ℕ) : ℝ) ∧
    (mfderivWithin 𝓘(ℝ) I (fun u => (g u).proj) (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ
        (D.strand r (dirParam (D.graph.dir r) ((b : ℕ) : ℝ)))
        (D.dirVel r (dirParam (D.graph.dir r) ((b : ℕ) : ℝ)))
  free : ∀ (b : Fin 2) (h : D.graph.IsFree (r, finTwoEquiv b == D.graph.dir r)),
    g ((b : ℕ) : ℝ) = (F _ h).flow 0 ∧
    (∀ᶠ u in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), ∃ v ∈ Ici (0 : ℝ), g u = (F _ h).flow v) ∧ ∃ c ≠ (0 : ℝ),
      (mfderivWithin 𝓘(ℝ) I (fun u => (g u).proj) (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ) : E) =
        c • (mfderivWithin 𝓘(ℝ) I (fun u => ((F _ h).flow u).proj) (Ici 0) 0 (1 : ℝ) : E)
  smooth : ContMDiffOn 𝓘(ℝ) I.tangent ∞ g (Icc 0 1)
  independent : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![(mfderivWithin 𝓘(ℝ) I (fun u => (g u).proj) (Icc 0 1) t (1 : ℝ) : E), (g t).2]

variable {F}

/-- The points of a ribbon other than its free ends are in the domain of the embedding. -/
theorem strand_mem_of_inter_openCube (hU : D.support ∩ openCube ⊆ U) {r : Fin D.graph.ribbons}
    {s : ℝ} (hs : D.graph.annular r = true ∨ s ∈ Icc (0 : ℝ) 1)
    (hfree : ∀ e, D.graph.IsFree (r, e) → s ≠ level e) :
    D.strand r s ∈ U ∧ D.strand r s ∈ openCube := by
  have hcube : D.strand r s ∈ openCube := by
    rcases hs with h | h
    · rw [← D.strand_fract h]
      exact D.strand_mem_openCube r _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        fun e he => absurd he.1 (by simp [h])
    · exact D.strand_mem_openCube r s h hfree
  exact ⟨hU ⟨D.strand_mem_support_or r hs, hcube⟩, hcube⟩

variable (F)

open Classical in
/-- **The band of a ribbon can be ended by the flows at its free ends.** -/
theorem exists_isEndedPath (hψ : IsEmbeddingOn I ψ U) (hU : D.support ∩ openCube ⊆ U)
    {r : Fin D.graph.ribbons} :
    ∃ (θ : ℝ → ℝ) (g : ℝ → TangentBundle I M), R.IsEndedPath F r θ g := by
  set d := D.graph.dir r with hd
  -- the changes of parameter at the two ends
  obtain ⟨c₀, a₀, θ₀, hc₀, ha₀, ha₀', hθ₀c, hθ₀m, hθ₀s, hθ₀d, hθ₀id, hclock₀⟩ :
      ∃ (c a : ℝ) (θ : ℝ → ℝ), 0 < c ∧ 0 < a ∧ a < 1 / 3 ∧ Continuous θ ∧ StrictMono θ ∧
        (∀ t, (t ≠ 0 ∨ ¬ D.graph.IsFree (r, !d)) → ContDiffAt ℝ ∞ θ t) ∧
        (∀ t, (t ≠ 0 ∨ ¬ D.graph.IsFree (r, !d)) → 0 < deriv θ t) ∧
        (∀ t, (t ∉ Ioo (0 : ℝ) (1 / 3) ∨ ¬ D.graph.IsFree (r, !d)) → θ t = t) ∧
        ∀ h : D.graph.IsFree (r, !d), ∀ t ∈ Ioo (0 : ℝ) a,
          θ t ∈ Ioo (0 : ℝ) (min (F _ h).radius (1 / 6)) ∧ (F _ h).clock (θ t) = c * t := by
    by_cases h : D.graph.IsFree (r, !d)
    · have hsub : Ioo 0 (min (F _ h).radius (1 / 6)) ⊆ Ioo 0 (F _ h).radius :=
        Ioo_subset_Ioo_right (min_le_left _ _)
      obtain ⟨c, a, θ, hc, ha, ha', hθc, hθm, hθs, hθd, hθid, hclock⟩ := Real.exists_clock_left
        (lt_min (F _ h).radius_pos (by norm_num : (0 : ℝ) < 1 / 6))
        ((F _ h).contDiffOn_clock.mono hsub) (fun τ hτ => (F _ h).deriv_clock_pos τ (hsub hτ))
        (fun τ hτ => (F _ h).clock_pos τ (hsub hτ)) (F _ h).tendsto_clock
      exact ⟨c, a, θ, hc, ha, ha', hθc, hθm,
        fun t ht => hθs.contDiffAt (isOpen_compl_singleton.mem_nhds (ht.resolve_right (not_not.2 h))),
        fun t ht => hθd t (ht.resolve_right (not_not.2 h)),
        fun t ht => hθid t (ht.resolve_right (not_not.2 h)), fun _ => hclock⟩
    · exact ⟨1, 1 / 4, id, one_pos, by norm_num, by norm_num, continuous_id, strictMono_id,
        fun t _ => contDiffAt_id, fun t _ => by simp, fun t _ => rfl, fun h' => absurd h' h⟩
  obtain ⟨c₁, a₁, θ₁, hc₁, ha₁, ha₁', hθ₁c, hθ₁m, hθ₁s, hθ₁d, hθ₁id, hclock₁⟩ :
      ∃ (c a : ℝ) (θ : ℝ → ℝ), 0 < c ∧ 0 < a ∧ a < 1 / 3 ∧ Continuous θ ∧ StrictMono θ ∧
        (∀ t, (t ≠ 1 ∨ ¬ D.graph.IsFree (r, d)) → ContDiffAt ℝ ∞ θ t) ∧
        (∀ t, (t ≠ 1 ∨ ¬ D.graph.IsFree (r, d)) → 0 < deriv θ t) ∧
        (∀ t, (t ∉ Ioo (2 / 3 : ℝ) 1 ∨ ¬ D.graph.IsFree (r, d)) → θ t = t) ∧
        ∀ h : D.graph.IsFree (r, d), ∀ t ∈ Ioo (1 - a) (1 : ℝ),
          1 - θ t ∈ Ioo (0 : ℝ) (min (F _ h).radius (1 / 6)) ∧
            (F _ h).clock (1 - θ t) = c * (1 - t) := by
    by_cases h : D.graph.IsFree (r, d)
    · have hsub : Ioo 0 (min (F _ h).radius (1 / 6)) ⊆ Ioo 0 (F _ h).radius :=
        Ioo_subset_Ioo_right (min_le_left _ _)
      obtain ⟨c, a, θ, hc, ha, ha', hθc, hθm, hθs, hθd, hθid, hclock⟩ := Real.exists_clock_right
        (lt_min (F _ h).radius_pos (by norm_num : (0 : ℝ) < 1 / 6))
        ((F _ h).contDiffOn_clock.mono hsub) (fun τ hτ => (F _ h).deriv_clock_pos τ (hsub hτ))
        (fun τ hτ => (F _ h).clock_pos τ (hsub hτ)) (F _ h).tendsto_clock
      exact ⟨c, a, θ, hc, ha, ha', hθc, hθm,
        fun t ht => hθs.contDiffAt (isOpen_compl_singleton.mem_nhds (ht.resolve_right (not_not.2 h))),
        fun t ht => hθd t (ht.resolve_right (not_not.2 h)),
        fun t ht => hθid t (ht.resolve_right (not_not.2 h)), fun _ => hclock⟩
    · exact ⟨1, 1 / 4, id, one_pos, by norm_num, by norm_num, continuous_id, strictMono_id,
        fun t _ => contDiffAt_id, fun t _ => by simp, fun t _ => rfl, fun h' => absurd h' h⟩
  set θ : ℝ → ℝ := θ₁ ∘ θ₀ with hθdef
  have h00 : θ₀ 0 = 0 := hθ₀id 0 (Or.inl fun h => lt_irrefl _ h.1)
  have h01 : θ₀ 1 = 1 := hθ₀id 1 (Or.inl fun h => absurd h.2 (by norm_num))
  have hθ0 : θ 0 = 0 := by
    show θ₁ (θ₀ 0) = 0
    rw [h00]
    exact hθ₁id 0 (Or.inl fun h => absurd h.1 (by norm_num))
  have hθ1 : θ 1 = 1 := by
    show θ₁ (θ₀ 1) = 1
    rw [h01]
    exact hθ₁id 1 (Or.inl fun h => lt_irrefl _ h.2)
  have hθm : StrictMono θ := hθ₁m.comp hθ₀m
  have hθI : ∀ t ∈ Icc (0 : ℝ) 1, θ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hθ0 ▸ hθm.monotone ht.1, hθ1 ▸ hθm.monotone ht.2⟩
  have hθIoo : ∀ t ∈ Ioo (0 : ℝ) 1, θ t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨hθ0 ▸ hθm ht.1, hθ1 ▸ hθm ht.2⟩
  have hnear0 : ∀ t, t < 1 / 3 → θ t = θ₀ t := fun t ht => hθ₁id _ (Or.inl fun h => by
    have h13 : θ₀ (1 / 3) = 1 / 3 := hθ₀id _ (Or.inl fun h => lt_irrefl _ h.2)
    linarith [hθ₀m ht, h.1])
  have hnear1 : ∀ t, 1 / 3 < t → θ t = θ₁ t := fun t ht =>
    congrArg θ₁ (hθ₀id t (Or.inl fun h => ht.not_gt h.2))
  -- smoothness away from the free ends
  set G : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ (t = 0 → ¬ D.graph.IsFree (r, !d)) ∧
    (t = 1 → ¬ D.graph.IsFree (r, d))} with hG
  have hθd : ∀ t ∈ G, ContDiffAt ℝ ∞ θ t ∧ HasDerivAt θ (deriv θ t) t ∧ 0 < deriv θ t := by
    rintro t ⟨-, h0, h1⟩
    have e0 : t ≠ 0 ∨ ¬ D.graph.IsFree (r, !d) := (Classical.em (t = 0)).elim (Or.inr ∘ h0) Or.inl
    have e1 : θ₀ t ≠ 1 ∨ ¬ D.graph.IsFree (r, d) :=
      (Classical.em (θ₀ t = 1)).elim (fun e => Or.inr (h1 (hθ₀m.injective (e.trans h01.symm)))) Or.inl
    have hs : ContDiffAt ℝ ∞ θ t := (hθ₁s _ e1).comp t (hθ₀s _ e0)
    refine ⟨hs, (hs.differentiableAt (by simp)).hasDerivAt, ?_⟩
    rw [hθdef, deriv_comp t ((hθ₁s _ e1).differentiableAt (by simp))
      ((hθ₀s _ e0).differentiableAt (by simp))]
    exact mul_pos (hθ₁d _ e1) (hθ₀d _ e0)
  have hmemU : ∀ t ∈ G, D.strand r (dirParam d (θ t)) ∈ U := by
    rintro t ⟨ht, h0, h1⟩
    refine (strand_mem_of_inter_openCube hU (Or.inr (dirParam_mem_Icc (hθI t ht))) ?_).1
    intro e he hse
    have hse' : θ t = dirParam d (level e) := by
      rw [← hse, dirParam_dirParam]
    rcases Bool.eq_or_eq_not e d with rfl | rfl
    · refine h1 (hθm.injective ?_) he
      rw [hθ1, hse', ← (dirParam_zero_one d).2, dirParam_dirParam]
    · refine h0 (hθm.injective ?_) he
      rw [hθ0, hse', ← (dirParam_zero_one d).1, dirParam_dirParam]
  -- the band
  set g : ℝ → TangentBundle I M := fun t =>
    if h : t ≤ 0 ∧ D.graph.IsFree (r, !d) then (F _ h.2).flow 0
    else if h : 1 ≤ t ∧ D.graph.IsFree (r, d) then (F _ h.2).flow 0
    else R.endBand r I ψ (θ t) with hg
  have hgG : ∀ t ∈ G, g t = R.endBand r I ψ (θ t) := by
    rintro t ⟨ht, h0, h1⟩
    simp only [hg]; rw [dif_neg fun h => h0 (le_antisymm h.1 ht.1) h.2,
      dif_neg fun h => h1 (le_antisymm ht.2 h.1) h.2]
  have hGo : ∀ t ∈ G, G ∈ 𝓝[Icc (0 : ℝ) 1] t := by
    rintro t ⟨ht, h0, h1⟩
    obtain ⟨V, hV, hV0, hV1⟩ : ∃ V ∈ 𝓝 t, ((0 : ℝ) ∈ V → t = 0) ∧ ((1 : ℝ) ∈ V → t = 1) := by
      refine ⟨{u | (t ≠ 0 → u ≠ 0) ∧ (t ≠ 1 → u ≠ 1)}, ?_, fun h => not_not.1 fun h' => h.1 h' rfl,
        fun h => not_not.1 fun h' => h.2 h' rfl⟩
      have e0 : ∀ᶠ u in 𝓝 t, t ≠ 0 → u ≠ 0 := by
        rcases eq_or_ne t 0 with h | h
        · exact Eventually.of_forall fun _ h' => absurd h h'
        · exact (isOpen_ne.eventually_mem h).mono fun _ hu _ => hu
      have e1 : ∀ᶠ u in 𝓝 t, t ≠ 1 → u ≠ 1 := by
        rcases eq_or_ne t 1 with h | h
        · exact Eventually.of_forall fun _ h' => absurd h h'
        · exact (isOpen_ne.eventually_mem h).mono fun _ hu _ => hu
      exact e0.and e1
    filter_upwards [nhdsWithin_le_nhds hV, self_mem_nhdsWithin] with u hu huI
    exact ⟨huI, fun e => h0 (hV0 (e ▸ hu)), fun e => h1 (hV1 (e ▸ hu))⟩
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t := fun t ht =>
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have hsmoothG : ∀ t ∈ G, ContMDiffWithinAt 𝓘(ℝ) I.tangent ∞ g (Icc 0 1) t ∧
      (mfderivWithin 𝓘(ℝ) I (fun u => (g u).proj) (Icc 0 1) t (1 : ℝ) : E) =
        deriv θ t • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.strand r (dirParam d (θ t)))
          (D.dirVel r (dirParam d (θ t))) := by
    intro t ht
    have hev : g =ᶠ[𝓝[Icc (0 : ℝ) 1] t] fun u => R.endBand r I ψ (θ u) := by
      filter_upwards [hGo t ht] with u hu' using hgG u hu'
    set J := {u | D.strand r (dirParam d u) ∈ U}
    have hJ : IsOpen J := hψ.isOpen.preimage
      ((D.strand_contDiff r).continuous.comp (contDiff_dirParam d).continuous)
    have hsb : ContMDiffWithinAt 𝓘(ℝ) I.tangent ∞ (fun u => R.endBand r I ψ (θ u)) (Icc 0 1) t :=
      (((R.contMDiffOn_endBand r hψ fun u hu' => hu').contMDiffAt
        (hJ.mem_nhds (hmemU t ht))).comp t (hθd t ht).1.contMDiffAt).contMDiffWithinAt
    refine ⟨hsb.congr_of_eventuallyEq hev (hgG t ht), ?_⟩
    obtain ⟨L, hL, hL1⟩ := hasMFDerivAt_core hψ r (hmemU t ht)
    have hev' : (fun u => (g u).proj) =ᶠ[𝓝[Icc (0 : ℝ) 1] t]
        (fun u => ψ (D.strand r (dirParam d u))) ∘ θ :=
      hev.mono fun u hu' => congrArg Bundle.TotalSpace.proj hu'
    rw [hev'.mfderivWithin_eq (congrArg Bundle.TotalSpace.proj (hgG t ht))]
    refine (mfderivWithin_comp_param (T := univ) hL.mdifferentiableAt.mdifferentiableWithinAt
      (hθd t ht).2.1.hasDerivWithinAt (mapsTo_univ _ _) (hu t ht.1)).trans ?_
    rw [mfderivWithin_univ, hL.mfderiv, hL1]
  -- the free ends
  have hend0 : ∀ h : D.graph.IsFree (r, !d), g 0 = (F _ h).flow 0 ∧
      (∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0, ∃ v ∈ Ici (0 : ℝ), g u = (F _ h).flow v) ∧
      ContMDiffWithinAt 𝓘(ℝ) I.tangent ∞ g (Icc 0 1) 0 ∧
      (mfderivWithin 𝓘(ℝ) I (fun u => (g u).proj) (Icc 0 1) 0 (1 : ℝ) : E) =
        c₀ • (mfderivWithin 𝓘(ℝ) I (fun u => ((F _ h).flow u).proj) (Ici 0) 0 (1 : ℝ) : E) := by
    intro h
    have h0 : g 0 = (F _ h).flow 0 := by rw [hg]; exact dif_pos ⟨le_rfl, h⟩
    have hev : g =ᶠ[𝓝[Icc (0 : ℝ) 1] 0] (F _ h).flow ∘ fun u => c₀ * u := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ha₀), self_mem_nhdsWithin] with u hu' huI
      rcases huI.1.eq_or_lt with rfl | hpos
      · simp [h0]
      obtain ⟨hm, hcl⟩ := hclock₀ h u ⟨hpos, hu'⟩
      have hu1 : u < 1 / 3 := hu'.trans ha₀'
      have hflow := ((F _ h).flow_clock _ ⟨hm.1, hm.2.trans_le (min_le_left _ _)⟩).2
      simp only [hg]; rw [dif_neg fun h' => hpos.not_ge h'.1,
        dif_neg fun h' => absurd h'.1 (by linarith)]
      show R.endBand r I ψ (θ u) = (F _ h).flow (c₀ * u)
      rw [← hcl, hflow, hnear0 u hu1, Bool.not_not, endBand, ← hd]
      have := R.endSide_near r h (hm.2.le.trans (min_le_right _ _))
      rw [Bool.not_not] at this
      rw [this]
    have hmaps : MapsTo (fun u => c₀ * u) (Icc (0 : ℝ) 1) (Ici 0) := fun u hu' =>
      mul_nonneg hc₀.le hu'.1
    refine ⟨h0, by
      filter_upwards [hev, self_mem_nhdsWithin] with u hu' huI using ⟨_, hmaps huI, hu'⟩,
      (ContMDiffWithinAt.comp 0 (by simpa using (F _ h).smooth_flow 0 self_mem_Ici)
      (contDiffAt_const.mul contDiffAt_id).contMDiffAt.contMDiffWithinAt hmaps).congr_of_eventuallyEq hev
        (by simp [h0]), ?_⟩
    have hev' : (fun u => (g u).proj) =ᶠ[𝓝[Icc (0 : ℝ) 1] 0]
        (fun u => ((F _ h).flow u).proj) ∘ fun u => c₀ * u :=
      hev.mono fun u hu' => congrArg Bundle.TotalSpace.proj hu'
    rw [hev'.mfderivWithin_eq (by simp [h0])]
    refine (mfderivWithin_comp_param (T := Ici 0) ?_
      (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c₀).hasDerivWithinAt) hmaps
      (hu 0 (left_mem_Icc.2 zero_le_one))).trans (by rw [mul_zero])
    rw [mul_zero]
    exact ((Bundle.contMDiff_proj (TangentSpace I : M → Type _)).comp_contMDiffOn
      (F _ h).smooth_flow 0 self_mem_Ici).mdifferentiableWithinAt (by simp)
  have hend1 : ∀ h : D.graph.IsFree (r, d), g 1 = (F _ h).flow 0 ∧
      (∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 1, ∃ v ∈ Ici (0 : ℝ), g u = (F _ h).flow v) ∧
      ContMDiffWithinAt 𝓘(ℝ) I.tangent ∞ g (Icc 0 1) 1 ∧
      (mfderivWithin 𝓘(ℝ) I (fun u => (g u).proj) (Icc 0 1) 1 (1 : ℝ) : E) =
        (-c₁) • (mfderivWithin 𝓘(ℝ) I (fun u => ((F _ h).flow u).proj) (Ici 0) 0 (1 : ℝ) : E) := by
    intro h
    have h1 : g 1 = (F _ h).flow 0 := by
      simp only [hg]; rw [dif_neg fun h' => absurd h'.1 (by norm_num)]
      exact dif_pos ⟨le_rfl, h⟩
    have hev : g =ᶠ[𝓝[Icc (0 : ℝ) 1] 1] (F _ h).flow ∘ fun u => c₁ * (1 - u) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show 1 - a₁ < (1 : ℝ) by linarith)),
        self_mem_nhdsWithin] with u hu' huI
      rcases huI.2.eq_or_lt with rfl | hlt
      · simp [h1]
      obtain ⟨hm, hcl⟩ := hclock₁ h u ⟨hu', hlt⟩
      have hu1 : 1 / 3 < u := by linarith [show 1 - a₁ < u from hu']
      have hflow := ((F _ h).flow_clock _ ⟨hm.1, hm.2.trans_le (min_le_left _ _)⟩).2
      simp only [hg]; rw [dif_neg fun h' => absurd h'.1 (by linarith),
        dif_neg fun h' => hlt.not_ge h'.1]
      show R.endBand r I ψ (θ u) = (F _ h).flow (c₁ * (1 - u))
      rw [← hcl, hflow, hnear1 u hu1, endBand, ← hd]
      have := R.endSide_near r h (hm.2.le.trans (min_le_right _ _))
      simp only [dirParam_not, sub_sub_cancel] at this
      rw [this, show dirParam (!d) (1 - θ₁ u) = dirParam d (θ₁ u) by
        rw [dirParam_not, sub_sub_cancel]]
    have hmaps : MapsTo (fun u => c₁ * (1 - u)) (Icc (0 : ℝ) 1) (Ici 0) := fun u hu' =>
      mul_nonneg hc₁.le (sub_nonneg.2 hu'.2)
    refine ⟨h1, by
      filter_upwards [hev, self_mem_nhdsWithin] with u hu' huI using ⟨_, hmaps huI, hu'⟩,
      (ContMDiffWithinAt.comp 1 (by simpa using (F _ h).smooth_flow 0 self_mem_Ici)
      (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).contMDiffAt.contMDiffWithinAt
        hmaps).congr_of_eventuallyEq hev (by simp [h1]), ?_⟩
    have hev' : (fun u => (g u).proj) =ᶠ[𝓝[Icc (0 : ℝ) 1] 1]
        (fun u => ((F _ h).flow u).proj) ∘ fun u => c₁ * (1 - u) :=
      hev.mono fun u hu' => congrArg Bundle.TotalSpace.proj hu'
    rw [hev'.mfderivWithin_eq (by simp [h1])]
    refine (mfderivWithin_comp_param (T := Ici 0) ?_
      (by simpa using (((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul c₁).hasDerivWithinAt) hmaps
      (hu 1 (right_mem_Icc.2 zero_le_one))).trans (by rw [sub_self, mul_zero])
    rw [sub_self, mul_zero]
    exact ((Bundle.contMDiff_proj (TangentSpace I : M → Type _)).comp_contMDiffOn
      (F _ h).smooth_flow 0 self_mem_Ici).mdifferentiableWithinAt (by simp)
  have hb : ∀ b : Fin 2, (finTwoEquiv b == D.graph.dir r) = if b = 0 then !d else d := fun b => by
    rw [← hd]
    fin_cases b <;> cases d <;> rfl
  refine ⟨θ, g, hθ0, hθ1, hθm, hθ₁c.comp hθ₀c, fun t ht => ?_, fun b hb' => ?_, fun b h => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · have htG : t ∈ G := ⟨Ioo_subset_Icc_self ht, fun e => absurd e ht.1.ne',
      fun e => absurd e ht.2.ne⟩
    exact ⟨(hθd t htG).2.2, hgG t htG, (hsmoothG t htG).2⟩
  · rw [hb b] at hb'
    have htG : ((b : ℕ) : ℝ) ∈ G := by
      fin_cases b <;> simp [hG] at hb' ⊢ <;> exact hb'
    have hθb : θ ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by fin_cases b <;> simp [hθ0, hθ1]
    have hder : deriv θ ((b : ℕ) : ℝ) = 1 := by
      have hid : θ =ᶠ[𝓝 ((b : ℕ) : ℝ)] id := by
        fin_cases b
        · filter_upwards [show Iio (1 / 3 : ℝ) ∈ 𝓝 ((0 : ℕ) : ℝ) from
            Iio_mem_nhds (by norm_num)] with u hu'
          exact (hnear0 u hu').trans (hθ₀id u (Or.inr (by simpa using hb')))
        · filter_upwards [show Ioi (1 / 3 : ℝ) ∈ 𝓝 ((1 : ℕ) : ℝ) from
            Ioi_mem_nhds (by norm_num)] with u hu'
          exact (hnear1 u hu').trans (hθ₁id u (Or.inr (by simpa using hb')))
      rw [hid.deriv_eq]
      exact deriv_id _
    refine ⟨by rw [hgG _ htG, hθb], ?_⟩
    rw [(hsmoothG _ htG).2, hder, hθb]
    exact one_smul ℝ _
  · have key : ∀ e e' (he : D.graph.IsFree (r, e)) (he' : D.graph.IsFree (r, e')), e = e' →
        (F _ he).flow = (F _ he').flow := by
      rintro e e' he he' rfl
      rfl
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · have h' : D.graph.IsFree (r, !d) := by simpa [hb] using h
      rw [key _ _ h h' (by simp [hb]), Fin.val_zero, Nat.cast_zero]
      exact ⟨(hend0 h').1, (hend0 h').2.1, c₀, hc₀.ne', (hend0 h').2.2.2⟩
    · have h' : D.graph.IsFree (r, d) := by simpa [hb] using h
      rw [key _ _ h h' (by simp [hb]), Fin.val_one, Nat.cast_one]
      exact ⟨(hend1 h').1, (hend1 h').2.1, -c₁, neg_ne_zero.2 hc₁.ne', (hend1 h').2.2.2⟩
  · by_cases h0 : t = 0 ∧ D.graph.IsFree (r, !d)
    · exact h0.1 ▸ (hend0 h0.2).2.2.1
    by_cases h1 : t = 1 ∧ D.graph.IsFree (r, d)
    · exact h1.1 ▸ (hend1 h1.2).2.2.1
    exact (hsmoothG t ⟨ht, fun e h => h0 ⟨e, h⟩, fun e h => h1 ⟨e, h⟩⟩).1
  · by_cases h0 : t = 0 ∧ D.graph.IsFree (r, !d)
    · obtain ⟨rfl, h⟩ := h0
      rw [(hend0 h).2.2.2, (hend0 h).1]
      exact linearIndependent_smul_pair hc₀.ne' (F _ h).independent_flow
    by_cases h1 : t = 1 ∧ D.graph.IsFree (r, d)
    · obtain ⟨rfl, h⟩ := h1
      rw [(hend1 h).2.2.2, (hend1 h).1]
      exact linearIndependent_smul_pair (neg_ne_zero.2 hc₁.ne') (F _ h).independent_flow
    have htG : t ∈ G := ⟨ht, fun e h => h0 ⟨e, h⟩, fun e h => h1 ⟨e, h⟩⟩
    rw [(hsmoothG t htG).2, hgG t htG]
    exact R.linearIndependent_endBand r hψ (hθd t htG).2.2.ne'
      (dirParam_mem_Icc (hθI t ht)) (hmemU t htG)

end Realisation

end Diagram

end RibbonGraphB
