/-
The fibre class of a drilled level.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledTurn
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.LowDimensionalTopology.Tower.Drilled
import Canon.Lemmas.LowDimensionalTopology.Tower.NaturalClasses
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# The fibre of a drilled level

A drilled level is covered by its collar, where the turn gives a loop through every point, and by
the part above three quarters of the collar, onto which the level squeezes.  The classes of the
turn and those of the fibre of the level squeezed inwards agree where both are given, so they make
one class that is carried to itself along all paths, and the drilled level is again a level.

## Main results

* `LowDimensionalTopology.Tower.IsCollarDrilled.fromPath_turn`: the turn has the class of the fibre.
* `LowDimensionalTopology.Tower.IsCollarDrilled.exists_isFibreClass`: **the drilled level is a level**.

This file contains auxiliary lemmas only.
-/

open Set Metric Complex
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath mapOfEq fundamentalGroupMulEquivOfPath)

noncomputable section

namespace LowDimensionalTopology.Tower.IsCollarDrilled

variable {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x} {t N : ℕ}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
  {ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ}
  {χ : ℂ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3) → ℂ} {τ : SolidTori 1}

/-- The loops of the turn in a set that the turn keeps. -/
theorem exists_turnLoops (hd : IsCollarDrilled X h c ci N χ d τ)
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : ∀ x ∈ S, x ∈ c '' (frontier X ×ˢ Icc (0 : ℝ) 1) → ∀ u ∈ Icc (0 : ℝ) 1,
      collarTurn c ci χ d (x, u) ∈ S) :
    ∃ ℓ : ∀ v : ↥(Subtype.val ⁻¹' (c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) : Set S), Path (v : S) v,
      Continuous (fun q : ↥(Subtype.val ⁻¹' (c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) : Set S) × I =>
        ℓ q.1 q.2) ∧
      ∀ v (u : I), (ℓ v u : EuclideanSpace ℝ (Fin 3)) = collarTurn c ci χ d (v.1.1, u) := by
  let F : ↥(Subtype.val ⁻¹' (c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) : Set S) × I → S :=
    fun q => ⟨_, hS _ q.1.1.2 q.1.2 _ q.2.2⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    let f : ↥(Subtype.val ⁻¹' (c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) : Set S) × I →
        EuclideanSpace ℝ (Fin 3) × ℝ := fun q => (q.1.1.1, q.2)
    have hf : Continuous f := by fun_prop
    exact hd.continuousOn_turn.comp_continuous hf fun q => ⟨q.1.2, q.2.2⟩
  exact ⟨fun v => ⟨⟨fun u => F (v, u), hF.comp (continuous_const.prodMk continuous_id)⟩,
    Subtype.ext ((congrArg (fun r => collarTurn c ci χ d (v.1.1, r)) Int.cast_zero.symm).trans
      (hd.turn_int v.2 0)),
    Subtype.ext ((congrArg (fun r => collarTurn c ci χ d (v.1.1, r)) Int.cast_one.symm).trans
      (hd.turn_int v.2 1))⟩, hF, fun v u => rfl⟩

/-- The collar is path connected. -/
theorem isPathConnected_collar (hd : IsCollarDrilled X h c ci N χ d τ) :
    IsPathConnected (c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) := by
  refine IsPathConnected.image' ?_ hd.continuousOn
  rw [← hd.chart.range_eq, ← image_univ]
  exact (((convex_univ (𝕜 := ℝ)).isPathConnected univ_nonempty).image'
    hd.chart.continuous.continuousOn).prod
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))

/-- **The turn has the class of the fibre.** -/
theorem fromPath_turn (hX : IsSeifertLevel t X h) (hd : IsCollarDrilled X h c ci N χ d τ)
    {x : X} (hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ c '' (frontier X ×ˢ Icc (0 : ℝ) 1))
    (l : Path x x)
    (hl : ∀ u : I, (l u : EuclideanSpace ℝ (Fin 3)) = collarTurn c ci χ d (x.1, u)) :
    fromPath (qmk l) = h x := by
  set C := c '' (frontier X ×ˢ Icc (0 : ℝ) 1)
  have hCX : C ⊆ X := image_subset_iff.2 hd.mapsTo
  obtain ⟨ℓ, hℓc, hℓ⟩ := hd.exists_turnLoops (S := X) fun y _ hy u _ => hCX (hd.turn_mem hy u)
  have hsame : ∀ (v : ↥(Subtype.val ⁻¹' C : Set X)) (m : Path (v : X) v),
      (∀ u : I, (m u : EuclideanSpace ℝ (Fin 3)) = collarTurn c ci χ d (v.1.1, u)) → m = ℓ v :=
    fun v m hm => Path.ext (funext fun u => Subtype.ext ((hm u).trans (hℓ v u).symm))
  have h0 : χ 0 ∈ C := hd.frontier_subset_collar (hd.chart_mem_frontier 0)
  let v₀ : ↥(Subtype.val ⁻¹' C : Set X) := ⟨⟨χ 0, hCX h0⟩, h0⟩
  obtain ⟨m, hm, hmh⟩ := hd.fibre v₀ rfl
  have hm' : m = ℓ v₀ := hsame v₀ m fun u => by
    rw [hm u]
    show _ = collarTurn c ci χ d (χ 0, u)
    rw [← hd.zero _ (hd.chart_mem_frontier 0), hd.turn_apply 0 ⟨le_rfl, zero_le_one⟩,
      hd.zero _ (hd.chart_mem_frontier _), zero_add]
  have : PathConnectedSpace C := isPathConnected_iff_pathConnectedSpace.1 hd.isPathConnected_collar
  let ι : C → ↥(Subtype.val ⁻¹' C : Set X) := fun y => ⟨⟨y, hCX y.2⟩, y.2⟩
  have hι : Continuous ι := (continuous_subtype_val.subtype_mk _).subtype_mk _
  let p : Path v₀ ⟨x, hx⟩ :=
    ((PathConnectedSpace.somePath (⟨χ 0, h0⟩ : C) ⟨x.1, hx⟩).map hι).cast rfl rfl
  rw [hsame ⟨x, hx⟩ l hl, ← mulEquivOfPath_loopFamily
    (j := Subtype.val) continuous_subtype_val ℓ hℓc p, ← hm', hmh]
  exact hX.isFibreClass.natural _ _ _

/-- The core of the drilled solid torus has the class of the fibre. -/
theorem fromPath_core (hX : IsSeifertLevel t X h) (hd : IsCollarDrilled X h c ci N χ d τ)
    (γ : C(Circle, X)) (hγ : ∀ z, (γ z : EuclideanSpace ℝ (Fin 3)) = τ.map 0 (z, 0)) :
    fromPath (qmk (FundamentalGroup.circleLoop γ)) = h (γ 1) := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcore : ∀ u : ℝ, (γ (Circle.exp (2 * Real.pi * u)) : EuclideanSpace ℝ (Fin 3)) =
      c (χ ((u : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I), 1 / 2) := fun u => by
    refine (hγ _).trans ((hd.core _).trans ?_)
    rw [mul_div_cancel_left₀ _ (by positivity)]
  have h1 : (γ 1 : EuclideanSpace ℝ (Fin 3)) = c (χ (((1 / 2 : ℝ) : ℂ) * Complex.I), 1 / 2) := by
    simpa using hcore 0
  refine hd.fromPath_turn hX (h1 ▸ hd.mem_collar _ hhalf) _ fun u => ?_
  show (γ (Circle.exp (2 * Real.pi * u)) : EuclideanSpace ℝ (Fin 3)) = _
  rw [hcore, h1, hd.turn_apply _ hhalf, add_comm]

/-- The core of the drilled solid torus is not null-homotopic in the level. -/
theorem exists_core (hX : IsSeifertLevel t X h) (hd : IsCollarDrilled X h c ci N χ d τ) :
    ∃ γ : C(Circle, X), (∀ z, (γ z : EuclideanSpace ℝ (Fin 3)) ∈ τ.openSet) ∧
      ¬ γ.Nullhomotopic := by
  have hmem : ∀ z : Circle, τ.map 0 (z, 0) ∈ τ.openSet := fun z =>
    SolidTori.map_mem_openSet_iff τ |>.2 (by simp)
  let γ : C(Circle, X) := ⟨fun z => ⟨τ.map 0 (z, 0),
      interior_subset (hd.closure_subset (subset_closure (hmem z)))⟩,
    ((τ.isOpenEmbedding 0).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  refine ⟨γ, hmem, fun hnull => hX.isFibreClass.infinite (γ 1) ?_⟩
  rw [← hd.fromPath_core hX γ fun _ => rfl,
    show fromPath (qmk (FundamentalGroup.circleLoop γ)) = 1 from
      Quotient.sound ((FundamentalGroup.circleLoop_homotopic_refl_iff γ).2 hnull)]
  exact IsOfFinOrder.one

/-- **A drilled level is a level**, and its fibre goes to the fibre. -/
theorem exists_isFibreClass (hX : IsSeifertLevel t X h) (hd : IsCollarDrilled X h c ci N χ d τ) :
    ∃ hY : ∀ y : ↥(X \ τ.openSet), FundamentalGroup ↥(X \ τ.openSet) y,
      IsFibreClass (X \ τ.openSet) hY ∧
      (∀ {u : ℕ}, IsPolyhedronWith u (X \ τ.openSet) → IsSeifertLevel u (X \ τ.openSet) hY) ∧
      ∀ y : ↥(X \ τ.openSet), FundamentalGroup.map
        (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ τ.openSet), X)) y (hY y) =
          h (Set.inclusion sdiff_subset y) := by
  classical
  set C := c '' (frontier X ×ˢ Icc (0 : ℝ) 1)
  set Y := X \ τ.openSet
  have hXc := hX.polyhedron.isCompact
  have hCX : C ⊆ X := image_subset_iff.2 hd.mapsTo
  obtain ⟨ℓX, -, hℓX⟩ := hd.exists_turnLoops (S := X) fun y _ hy u _ => hCX (hd.turn_mem hy u)
  obtain ⟨ℓ, hℓc, hℓ⟩ := hd.exists_turnLoops (S := Y) fun y hy hy' u _ =>
    ⟨hCX (hd.turn_mem hy' u), fun hin => hy.2 ((hd.turn_mem_openSet_iff hy' u).1 hin)⟩
  -- the squeezes
  let g₀ : ℝ → ℝ := fun s => max 0 (4 * s - 3)
  let g₁ : ℝ → ℝ := fun s => 3 / 4 + s / 4
  have hg₀ : MapsTo g₀ (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [hs.2])⟩
  have hg₁ : MapsTo g₁ (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by simp only [g₁]; linarith [hs.1], by simp only [g₁]; linarith [hs.2]⟩
  have hc₀ : ContinuousOn (collarSqueeze X c ci g₀) X :=
    hd.continuousOn_squeeze hXc (by fun_prop) hg₀ (by norm_num [g₀])
  have hc₁ : ContinuousOn (collarSqueeze X c ci g₁) X :=
    hd.continuousOn_squeeze hXc (by fun_prop) hg₁ (by norm_num [g₁])
  have hψY : ∀ x ∈ X, collarSqueeze X c ci g₁ x ∈ Y := fun x hx => by
    refine ⟨hd.squeeze_mem hg₁ hx, fun hin => ?_⟩
    by_cases hxC : x ∈ C
    · obtain ⟨z, s, hs, rfl⟩ := hd.exists_of_mem_collar hxC
      rw [hd.squeeze_apply g₁ z hs, hd.mem_openSet_iff z (hg₁ hs)] at hin
      have := (abs_lt.1 hin.2).2
      simp only [g₁] at this
      linarith [hs.1]
    · rw [collarSqueeze, if_neg hxC] at hin
      exact hxC (hd.openSet_subset_collar hin)
  let φ : C(Y, X) := ⟨fun y => ⟨collarSqueeze X c ci g₀ y.1, hd.squeeze_mem hg₀ y.2.1⟩,
    (hc₀.comp_continuous continuous_subtype_val fun y => y.2.1).subtype_mk _⟩
  let ψ : C(X, Y) := ⟨fun x => ⟨collarSqueeze X c ci g₁ x.1, hψY x x.2⟩,
    (hc₁.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _⟩
  let W : Set Y := {y | (y : EuclideanSpace ℝ (Fin 3)) ∉ c '' (frontier X ×ˢ Icc (0 : ℝ) (3 / 4))}
  have hlow : Icc (0 : ℝ) (3 / 4) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hW : IsOpen W := by
    refine (IsCompact.isClosed ?_).isOpen_compl.preimage continuous_subtype_val
    exact (((hXc.of_isClosed_subset isClosed_frontier hXc.isClosed.frontier_subset).prod
      isCompact_Icc).image_of_continuousOn (hd.continuousOn.mono (prod_mono le_rfl hlow)))
  have hlevel : ∀ (z : ℂ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ y : Y, y ∈ W →
      (y : EuclideanSpace ℝ (Fin 3)) = c (χ z, s) → g₁ (g₀ s) = s := fun z s hs y hy e => by
    have hlt : 3 / 4 < s := not_le.1 fun hle =>
      hy ⟨(χ z, s), ⟨hd.chart_mem_frontier z, hs.1, hle⟩, e.symm⟩
    simp only [g₀, g₁]
    rw [max_eq_right (by linarith)]
    ring
  have hψφ : ∀ y ∈ W, ψ (φ y) = y := fun y hy => Subtype.ext (by
    show collarSqueeze X c ci g₁ (collarSqueeze X c ci g₀ y.1) = y.1
    by_cases hyC : (y : EuclideanSpace ℝ (Fin 3)) ∈ C
    · obtain ⟨z, s, hs, e⟩ := hd.exists_of_mem_collar hyC
      rw [← e, hd.squeeze_apply g₀ z hs, hd.squeeze_apply g₁ z (hg₀ hs),
        hlevel z s hs y hy e.symm]
    · simp only [collarSqueeze, if_neg (show (y : EuclideanSpace ℝ (Fin 3)) ∉
        c '' (frontier X ×ˢ Icc (0 : ℝ) 1) from hyC)])
  have hWC : ∀ y : Y, (y : EuclideanSpace ℝ (Fin 3)) ∉ C → y ∈ W := fun y hy hy' =>
    hy (image_mono (prod_mono le_rfl hlow) hy')
  let hY : ∀ y : Y, FundamentalGroup Y y := fun y =>
    if hy : (y : EuclideanSpace ℝ (Fin 3)) ∈ C then fromPath (qmk (ℓ ⟨y, hy⟩))
    else mapOfEq ψ (hψφ y (hWC y hy)) (h (φ y))
  have hYW : ∀ (y : Y) (hy : y ∈ W), hY y = mapOfEq ψ (hψφ y hy) (h (φ y)) := fun y hy => by
    by_cases hyC : (y : EuclideanSpace ℝ (Fin 3)) ∈ C
    · obtain ⟨z, s, hs, e⟩ := hd.exists_of_mem_collar hyC
      have hφy : (φ y : EuclideanSpace ℝ (Fin 3)) = c (χ z, g₀ s) := by
        show collarSqueeze X c ci g₀ y.1 = _
        rw [← e, hd.squeeze_apply g₀ z hs]
      have hφC : (φ y : EuclideanSpace ℝ (Fin 3)) ∈ C := hφy ▸ hd.mem_collar z (hg₀ hs)
      simp only [hY, dif_pos hyC]
      rw [← hd.fromPath_turn hX hφC (ℓX ⟨φ y, hφC⟩) (hℓX ⟨φ y, hφC⟩),
        FundamentalGroup.mapOfEq_apply]
      refine congrArg (fun p => fromPath (qmk p)) (Path.ext (funext fun u => Subtype.ext ?_))
      show (ℓ ⟨y, hyC⟩ u : EuclideanSpace ℝ (Fin 3)) =
        collarSqueeze X c ci g₁ (ℓX ⟨φ y, hφC⟩ u).1
      rw [hℓ, hℓX]
      show collarTurn c ci χ d (y.1, u) = collarSqueeze X c ci g₁ (collarTurn c ci χ d ((φ y).1, u))
      rw [hφy, hd.turn_apply z (hg₀ hs), hd.squeeze_apply g₁ _ (hg₀ hs), ← e, hd.turn_apply z hs,
        hlevel z s hs y hy e.symm]
    · simp only [hY, dif_neg hyC]
  have hnat : ∀ (y y' : Y) (p : Path y y'), fundamentalGroupMulEquivOfPath p (hY y) = hY y' := by
    refine fun y y' p => mulEquivOfPath_eq_of_local (fun y₀ => ?_) p
    by_cases hy₀ : y₀ ∈ W
    · refine ⟨W, hW.mem_nhds hy₀, fun {a b} γ hγ => ?_⟩
      have ha : a ∈ W := γ.source ▸ hγ 0
      have hb : b ∈ W := γ.target ▸ hγ 1
      rw [hYW a ha, hYW b hb, NormalSurfaces.SeifertClass.mulEquivOfPath_mapOfEq ψ (hψφ a ha)
        (hψφ b hb) (γ.map φ.continuous) γ (fun u => (hψφ _ (hγ u)).symm), hX.isFibreClass.natural]
    · obtain ⟨⟨q, s⟩, ⟨hq, hs⟩, he⟩ := not_not.1 hy₀
      have hnhd : C ∈ nhdsWithin (y₀ : EuclideanSpace ℝ (Fin 3)) X :=
        hd.collar_mem_nhdsWithin ⟨(q, s), ⟨hq, hs.1, hs.2.trans_lt (by norm_num)⟩, he⟩
      refine ⟨Subtype.val ⁻¹' C,
        preimage_coe_mem_nhds_subtype.2 (nhdsWithin_mono _ sdiff_subset hnhd),
        fun {a b} γ hγ => ?_⟩
      have ha : (a : EuclideanSpace ℝ (Fin 3)) ∈ C := γ.source ▸ hγ 0
      have hb : (b : EuclideanSpace ℝ (Fin 3)) ∈ C := γ.target ▸ hγ 1
      let γ' : Path (⟨a, ha⟩ : ↥(Subtype.val ⁻¹' C : Set Y)) ⟨b, hb⟩ :=
        ⟨⟨fun u => ⟨γ u, hγ u⟩, γ.continuous.subtype_mk _⟩, Subtype.ext γ.source,
          Subtype.ext γ.target⟩
      simp only [hY, dif_pos ha, dif_pos hb]
      exact mulEquivOfPath_loopFamily continuous_subtype_val ℓ hℓc γ'
  let incl : C(Y, X) := ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
  have hmanY := isTopologicalManifold_drilled hX.isManifold hd.closure_subset
  have hconY := isConnected_drilled hXc.isClosed hX.isConnected hd.closure_subset
  have : ConnectedSpace Y := isConnected_iff_connectedSpace.1 hconY
  have := hmanY.pathConnectedSpace
  have hincl : ∀ y, FundamentalGroup.map incl y (hY y) = h (incl y) := fun y => by
    have hf : χ 0 ∈ Y := ⟨hXc.isClosed.frontier_subset (hd.chart_mem_frontier 0), fun hin =>
      disjoint_left.1 (disjoint_frontier_closure_openSet hd.closure_subset)
        (hd.chart_mem_frontier 0) (subset_closure hin)⟩
    have hfC : χ 0 ∈ C := hd.frontier_subset_collar (hd.chart_mem_frontier 0)
    let p : Path (⟨χ 0, hf⟩ : Y) y := PathConnectedSpace.somePath _ _
    rw [← hnat _ _ p, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      ← hX.isFibreClass.natural _ _ (p.map incl.continuous)]
    refine congrArg _ ?_
    simp only [hY, dif_pos hfC]
    exact hd.fromPath_turn hX hfC ((ℓ ⟨⟨χ 0, hf⟩, hfC⟩).map incl.continuous) (hℓ _)
  have hfib : IsFibreClass Y hY := by
    refine ⟨hnat, fun y hfin => hX.isFibreClass.infinite (incl y) ?_, fun y hy => ?_⟩
    · rw [← hincl]
      exact (FundamentalGroup.map incl y).isOfFinOrder hfin
    rw [frontier_drilled hXc.isClosed hd.closure_subset] at hy
    have hyC : (y : EuclideanSpace ℝ (Fin 3)) ∈ C :=
      hy.elim (fun h => hd.frontier_subset_collar h)
        fun h => hd.frontier_openSet_subset_collar hXc h
    refine ⟨ℓ ⟨y, hyC⟩, fun s => ?_, fun a ha b hb hab => ?_, by simp only [hY, dif_pos hyC]⟩
    · rw [frontier_drilled hXc.isClosed hd.closure_subset, hℓ]
      exact hd.turn_mem_frontier hXc hy s.2
    · have := congrArg Subtype.val hab
      rw [hℓ, hℓ] at this
      exact Subtype.ext (hd.turn_injOn hyC ⟨a.2.1, ha⟩ ⟨b.2.1, hb⟩ this)
  obtain ⟨γ, hγ, hnull⟩ := hd.exists_core hX
  exact ⟨hY, hfib, fun hu => ⟨hu, hconY,
    isIrreducible_drilled hX.isIrreducible hd.closure_subset hγ hnull, hmanY,
    fun x hx => frontier_tori_drilled hXc.isClosed hd.closure_subset hX.tori hx, hfib⟩, hincl⟩

end LowDimensionalTopology.Tower.IsCollarDrilled

end
