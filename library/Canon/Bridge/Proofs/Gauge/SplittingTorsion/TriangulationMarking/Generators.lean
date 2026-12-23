/-
Generators of the middle surface adapted to the circles of the edges.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Dual
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Upper
import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingExists
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingGroup
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CurveWord
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Skein.LoopClass

/-!
# Generators of the middle surface adapted to the circles of the edges

A maximal system of the circles of edges is carried to the circles round the holes of the standard
surface.  So the middle surface has standard generators `aᵢ`, `bᵢ` with `bᵢ` the circle of the
`i`-th edge or its reverse along some path from the base point.  These are trivial in the upper
body, as the circle lies in a simply connected piece near the edge, so the images of the `aᵢ` are
free generators of its group.  Each `aᵢ` reads there as a loop that meets the circles at one
time only, and then that of the `i`-th edge.

* `Gauge.SplittingTorsion.edgeCircle`: the circle of an edge as a loop of the surface.
* `Gauge.SplittingTorsion.map_upper_between_edgeCircle`: it is trivial in the upper body.
* `Gauge.SplittingTorsion.exists_edge_generators`: the generators.
-/

noncomputable section

open Set Function Topology
open Canon Canon.Kuperberg Canon.Kuperberg.TriangulationDiagram
open HandlebodyProfile
open RegularFunction (incl)
open CharacterVariety.HandlebodyDensity (Tuple prefixProd)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)
open FramedCover
open scoped Manifold ContDiff

namespace Gauge.SplittingTorsion

private theorem mapOfEq_rfl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : X) (z : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f rfl z = FundamentalGroup.map f x z := by
  induction z using Path.Homotopic.Quotient.ind with | mk p => ?_
  rw [FundamentalGroup.mapOfEq_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

/-- A loop of one simple closed curve is, up to the direction, a loop of every curve with the
same points, run from any of them. -/
private theorem loopRepresents_shift_or_inv {F : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    {γ δ : SimpleClosedCurve (𝓡 2) F} (h : γ.range ⊆ δ.range) {x : F} {z : FundamentalGroup F x}
    (hz : LoopRepresents γ.toFun z) (c : ℝ) :
    LoopRepresents (fun t => δ.toFun (c + t)) z ∨
      LoopRepresents (fun t => δ.toFun (c + t)) z⁻¹ := by
  obtain ⟨u, hu, hγ⟩ := SimpleClosedCurve.exists_eq_reparam h
  obtain ⟨d, hd, hud⟩ := hu.exists_shift
  let H : C(ℝ × ℝ, F) := ⟨fun p => δ.toFun ((1 - p.1) * u p.2 + p.1 * (c + d * p.2)), by
    exact δ.contMDiff_toFun.continuous.comp (((continuous_const.sub continuous_fst).mul
      (hu.contDiff.continuous.comp continuous_snd)).add (continuous_fst.mul
        (continuous_const.add (continuous_const.mul continuous_snd))))⟩
  have hper : ∀ s t, H (s, t + 1) = H (s, t) := fun s t => by
    show δ.toFun _ = δ.toFun _
    rw [hud, show (1 - s) * (u t + d) + s * (c + d * (t + 1)) =
      (1 - s) * u t + s * (c + d * t) + d * 1 by ring]
    exact δ.periodic.int_mul d _
  have h0 : (fun t => H (0, t)) = γ.toFun := by
    rw [← hγ]
    funext t
    simp [H, SimpleClosedCurve.reparam]
  have h1 := LoopRepresents.of_homotopy hper (h0.symm ▸ hz)
  rcases hd with rfl | rfl
  · left
    have e : (fun t => H (1, t)) = fun t => δ.toFun (c + t) := by funext t; simp [H]
    exact e ▸ h1
  · right
    have e : (fun t => H (1, -t)) = fun t => δ.toFun (c + t) := by funext t; simp [H]
    exact e ▸ h1.reverse fun t => hper 1 t

/-- The circles round the holes of the standard surface are a cut system. -/
private theorem isCutSystem_holeCircles {g : ℕ} [ConnectedSpace (Surface g)]
    {h : Fin g → SimpleClosedCurve (𝓡 2) (Surface g)}
    (hco : ∀ (k : Fin g) t, incl (h k t) = !₂[3 * (((k : ℕ) : ℝ) + 1) +
      Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]) : IsCutSystem h := by
  choose m _ hm t₁ ht₁ using fun k : Fin g => StandardSurface.exists_meridianCircle k.isLt
  have hgap : ∀ i j : Fin g, i ≠ j → 3 ≤ |(3 : ℝ) * ((i : ℕ) + 1) - 3 * ((j : ℕ) + 1)| := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
      exact le_trans (by linarith) (neg_le_abs _)
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
      exact le_trans (by linarith) (le_abs_self _)
  refine isCutSystem_of_meetsOnce (StandardCollar.orientation g) (y := m)
    (fun i j hij => disjoint_left.2 ?_)
    (fun i => StandardSurface.isTransverse_and_ncard_of_circles (hco i) (hm i) (ht₁ i))
    (fun i j hij => disjoint_left.2 ?_)
  all_goals
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    have h0 := congrArg (fun p => incl p 0) ht
    simp only [(hm _ _).1, hco] at h0
    simp at h0
    have := hgap i j hij
    have h1 := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * s))
    have h2 := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * t))
    rw [le_abs] at this
    rcases this with this | this <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A homomorphism onto a free group of rank `g` which kills the second generators makes the
images of the first ones free generators. -/
private theorem exists_mulEquiv_of_trivial {g : ℕ} {π G : Type*} [Group π] [Group G]
    {a b : Fin g → π} (h : CharacterVariety.IsStandardSurfaceGenerators a b) (φ : π →* G)
    (hφ : Surjective φ) (hb : ∀ i, φ (b i) = 1) (hG : Nonempty (FreeGroup (Fin g) ≃* G)) :
    ∃ e : FreeGroup (Fin g) ≃* G, ∀ i, φ (a i) = e (FreeGroup.of i) := by
  let L := FreeGroup.lift fun i => φ (a i)
  have e : φ.comp (FreeGroup.lift fun p : Fin g × Fin 2 => ![a p.1, b p.1] p.2) =
      L.comp (FreeGroup.lift fun p : Fin g × Fin 2 => ![FreeGroup.of p.1, 1] p.2) := by
    refine FreeGroup.ext_hom _ _ fun ⟨i, j⟩ => ?_
    fin_cases j <;> simp [L, hb]
  have hL : Surjective L := fun z => by
    obtain ⟨v, rfl⟩ := (hφ.comp h.surjective) z
    exact ⟨_, (DFunLike.congr_fun e v).symm⟩
  obtain ⟨eG⟩ := hG
  have hinj : Injective L := fun u v huv =>
    injective_of_surjective_freeGroup (f := eG.symm.toMonoidHom.comp L)
      (eG.symm.surjective.comp hL) (congrArg eG.symm huv)
  exact ⟨MulEquiv.ofBijective L ⟨hinj, hL⟩, fun i => FreeGroup.lift_apply_of.symm⟩

/-- The loop across a hole, based along the rim, meets the circles round the holes at one time
only, and then that of its own hole. -/
private theorem exists_loop_meeting_once {g : ℕ} {h : Fin g → SimpleClosedCurve (𝓡 2) (Surface g)}
    (hco : ∀ (k : Fin g) t, incl (h k t) = !₂[3 * (((k : ℕ) : ℝ) + 1) +
      Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]) (i : Fin g) :
    ∃ (l : Path (StandardSurface.base g) (StandardSurface.base g)) (t₀ : unitInterval),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) =
        (StandardSurface.loops g).s i ∧
      ∀ t j, l t ∈ (h j).range → j = i ∧ t = t₀ := by
  open StandardSurface RegularFunction in
  set A := arcCurve g true i.isLt with hA
  set c : ℝ := 3 * (((i : ℕ) : ℝ) + 1) with hc
  have hAc : ∀ t, incl (A t) 0 = c ∧ 1 ≤ incl (A t) 1 := fun t => by
    obtain ⟨hy, -, -, -⟩ := arcPlane_mem i.isLt (t, 0)
    refine ⟨(arcBand_coord i.isLt true (t, 0)).1.trans (by simp [arcAbscissa, holeAbscissa, hc]),
      ?_⟩
    simpa [hA, arcCurve, incl_arcBand i.isLt, arcPoint, sign, holeEdge, arcAbscissa,
      holeAbscissa] using hy.1
  have hhole : ∀ j p, p ∈ (h j).range → factor g (some j) (incl p) = 0 := by
    rintro j _ ⟨s, rfl⟩
    simp [hco, factor]
  have hx : |c| ≤ 3 * (g : ℝ) + 2 := by
    have : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    rw [abs_of_pos (by positivity)]
    linarith
  have hx2 : c ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 :=
    sq_le_sq.2 (hx.trans_eq (abs_of_nonneg (by positivity)).symm)
  have hA0 : A 0 = lift g true (c, sign true * rim g c) := by
    refine isEmbedding_incl.injective ?_
    have hf : factor g none !₂[c, rim g c, 0] = 0 := by
      simp [factor, rim, Real.sq_sqrt (sub_nonneg.2 hx2)]
    rw [incl_lift true (inRegion_rim hx2 (b := true))]
    show incl (arcBand g i true (0, 0)) = _
    simp [incl_arcBand i.isLt, arcPoint, arcPlane, arcMiddle, arcRadius, arcAbscissa,
      holeAbscissa, sign, ← hc, profile_eq_zero hf]
    ring
  obtain ⟨q, hq⟩ : ∃ q : Path (base g) (A 0),
      ∀ s, q s ∈ quarter g (true, true) ∧ factor g none (incl (q s)) = 0 := by
    have hj := hA0 ▸ (joinedIn_rim hx true true false).symm
    refine ⟨hj.somePath, fun s => ⟨(hj.somePath_mem s).1, ?_⟩⟩
    let U := {s : unitInterval | factor g none (incl (hj.somePath s)) = 0}
    have hcl : ∀ k, IsClosed {s : unitInterval | factor g k (incl (hj.somePath s)) = 0} :=
      fun k => isClosed_eq (by
        have := isEmbedding_incl (f := regular g) |>.continuous
        rcases k with _ | k <;> simp only [factor] <;> fun_prop) continuous_const
    have hU : Uᶜ = ⋃ k, {s : unitInterval | factor g (some k) (incl (hj.somePath s)) = 0} := by
      ext s
      simp only [U, mem_compl_iff, mem_ofPred_eq, mem_iUnion]
      have h0 := (hj.somePath_mem s).1.2
      have h1 := (hj.somePath_mem s).2.2
      simp only [sign, if_true, Bool.false_eq_true, if_false, neg_mul, one_mul,
        Left.nonneg_neg_iff] at h0 h1
      refine ⟨fun hne => ?_, fun ⟨k, hk⟩ hn => ?_⟩
      · obtain ⟨_ | k, hk⟩ := (height_eq_zero_iff _).1 (le_antisymm h1 h0)
        exacts [absurd hk hne, ⟨k, hk⟩]
      · exact (factor_pos_of_nonpos hn.le (l := some k) (by simp)).ne' hk
    have hclopen : IsClopen U :=
      ⟨hcl none, isClosed_compl_iff.1 (hU ▸ isClosed_iUnion_of_finite fun k => hcl (some k))⟩
    have h0 : (0 : unitInterval) ∈ U := by
      simp [U, factor]
      ring
    exact (hclopen.eq_univ ⟨0, h0⟩ ▸ mem_univ s : s ∈ U)
  let ℓ : Path (A 0) (A 0) :=
    ⟨⟨fun r => A r, A.contMDiff_toFun.continuous.comp continuous_subtype_val⟩, rfl,
      by simpa using A.periodic 0⟩
  have hoff : ∀ s j, q s ∉ (h j).range := fun s j hs =>
    (factor_pos_of_nonpos (hq s).2.le (l := some j) (by simp)).ne' (hhole j _ hs)
  -- on the middle part there is one meeting point
  have hmeet : ∀ (r : unitInterval) j, ℓ r ∈ (h j).range →
      j = i ∧ incl (A r) = !₂[c, 1, 0] := fun r j hr => by
    have h0 : factor g (some j) (incl (A r)) = 0 := hhole j _ hr
    have hz : incl (A r) 2 = 0 := (height_eq_zero_iff _).2 ⟨_, h0⟩
    obtain ⟨hx0, hy⟩ := hAc r
    simp only [factor, hx0] at h0
    have hd : c - 3 * (((j : ℕ) : ℝ) + 1) = 0 := by nlinarith
    refine ⟨Fin.ext (by exact_mod_cast (by linarith : ((j : ℕ) : ℝ) = (i : ℕ))), ?_⟩
    have hy1 : incl (A r) 1 = 1 := by nlinarith
    ext l
    fin_cases l <;> simp [hx0, hy1, hz]
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : unitInterval, ∀ r j, ℓ r ∈ (h j).range → r = r₀ := by
    by_cases hne : ∃ r j, ℓ r ∈ (h j).range
    · obtain ⟨r₀, j₀, h₀⟩ := hne
      refine ⟨r₀, fun r j hr => ?_⟩
      obtain ⟨m, hm⟩ := A.injective_mod r r₀
        (isEmbedding_incl.injective ((hmeet r j hr).2.trans (hmeet r₀ j₀ h₀).2.symm))
      have hends : ∀ r : unitInterval, (∃ j, ℓ r ∈ (h j).range) → r ≠ 0 ∧ r ≠ 1 := fun r ⟨j, hr⟩ =>
        ⟨fun e => hoff 1 j (by rwa [q.target, ← ℓ.source, ← e]),
          fun e => hoff 1 j (by rwa [q.target, ← ℓ.target, ← e])⟩
      obtain ⟨a0, a1⟩ := hends r ⟨j, hr⟩
      obtain ⟨b0, b1⟩ := hends r₀ ⟨j₀, h₀⟩
      have a0' := unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 a0)
      have b0' := unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 b0)
      have a1' := unitInterval.coe_lt_one.2 (unitInterval.lt_one_iff_ne_one.2 a1)
      have b1' := unitInterval.coe_lt_one.2 (unitInterval.lt_one_iff_ne_one.2 b1)
      have h1 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
      have h2 : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
      obtain rfl : m = 0 := by omega
      exact Subtype.ext (by simpa using hm.symm)
    · exact ⟨0, fun r j hr => absurd ⟨r, j, hr⟩ hne⟩
  refine ⟨(q.trans ℓ).trans q.symm, ⟨((r₀ : ℝ) + 1) / 4, by linarith [r₀.2.1],
    by linarith [r₀.2.2]⟩, fromPath_arcCurve i.isLt ⟨le_rfl, by norm_num⟩ q
      (range_subset_iff.2 fun s => (hq s).1) ℓ fun r => by simp [ℓ, hA], fun t j ht => ?_⟩
  rw [Path.trans_apply] at ht
  split_ifs at ht with h1
  · rw [Path.trans_apply] at ht
    split_ifs at ht with h2
    · exact absurd ht (hoff _ j)
    · have e := congrArg Subtype.val (hr₀ _ j ht)
      refine ⟨(hmeet _ j ht).1, Subtype.ext ?_⟩
      dsimp only at e ⊢
      linarith
  · rw [Path.symm_apply] at ht
    exact absurd ht (hoff _ j)

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)} {M : Type*} [TopologicalSpace M]
  (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M)

/-- The circle of an edge in the middle surface, from the middle before the first passing. -/
def edgeCircle (e : T.Simplex 1) :
    Path (surfaceEquiv f ((upperLoop e).path (-(2 * (wireLength T e : ℝ))⁻¹)))
      (surfaceEquiv f ((upperLoop e).path (-(2 * (wireLength T e : ℝ))⁻¹))) where
  toFun t := surfaceEquiv f ((upperLoop e).path (-(2 * (wireLength T e : ℝ))⁻¹ + t))
  continuous_toFun := (surfaceEquiv f).continuous.comp
    ((upperLoop e).contMDiff_path.continuous.comp (by fun_prop))
  source' := by simp
  target' := by
    show surfaceEquiv f ((upperLoop e).path (_ + ((1 : unitInterval) : ℝ))) = _
    rw [Set.Icc.coe_one, (upperLoop e).periodic_path]

/-- The circle of an edge is trivial in the upper body. -/
theorem map_upper_between_edgeCircle {x : ↥(lowerPiece f ∩ upperPiece f)} (e : T.Simplex 1)
    (P : Quotient x (surfaceEquiv f ((upperLoop e).path (-(2 * (wireLength T e : ℝ))⁻¹)))) :
    FundamentalGroup.map
      ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ x
      (between (P.trans (mk (edgeCircle f e))) P) = 1 := by
  induction P using Path.Homotopic.Quotient.ind with | mk p => ?_
  let ι : C(↥(lowerPiece f ∩ upperPiece f), ↥(upperPiece f)) :=
    ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
  have : Nontrivial (Fin n) :=
    ⟨⟨e.1 0, e.1 1, fun h => absurd (e.injective h) (by decide)⟩⟩
  have htriv := mk_eq_refl_of_subset_upperCircle e ((edgeCircle f e).map ι.continuous) fun t =>
    ⟨_, (range_curve_upperLoop e).subset (mem_range_self _), weightMap_surfaceEquiv f _⟩
  show mk (((p.trans (edgeCircle f e)).trans p.symm).map ι.continuous) = mk (Path.refl _)
  rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, htriv, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl, ← Path.map_symm, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm]
  rfl

/-- **The generators.**  For a maximal system of circles of edges the surface has standard
generators the second kind of which are these circles, up to conjugation and direction, and the
first kind of which are free generators of the upper body, each read there from a loop that meets
the circles at one time only, and then that of its own edge. -/
theorem exists_edge_generators [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {g : ℕ}
    (hs : Canon.IsHeegaardSplitting g (lowerPiece f) (upperPiece f)) {σ : Fin g → T.Simplex 1}
    (β : CutVertex g (Surface T)) (hβ : ∀ i, (β.curve i).range = upperCircle (σ i)) :
    ∃ (x₀ : ↥(lowerPiece f ∩ upperPiece f))
      (a b : Fin g → FundamentalGroup ↥(lowerPiece f ∩ upperPiece f) x₀)
      (freeRight : FreeGroup (Fin g) ≃*
        FundamentalGroup ↥(upperPiece f) (Set.inclusion inter_subset_right x₀)),
      CharacterVariety.IsStandardSurfaceGenerators a b ∧
      (∀ i, FundamentalGroup.map
        ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ x₀ (a i) =
          freeRight (FreeGroup.of i)) ∧
      (∀ i, FundamentalGroup.map
        ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ x₀ (b i) =
          1) ∧
      (∀ i, ∃ (l : Path x₀ x₀) (t₀ : unitInterval), FundamentalGroup.map
          ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ x₀ (a i) =
        FundamentalGroup.map
          ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ x₀
          (FundamentalGroup.fromPath (mk l)) ∧
        ∀ t j, ∀ y ∈ upperCircle (σ j), (l t : M) = f (collar T (y, 0)) → j = i ∧ t = t₀) ∧
      ∀ i, ∃ (ε : ℤˣ)
        (P : Quotient x₀
          (surfaceEquiv f ((upperLoop (σ i)).path (-(2 * (wireLength T (σ i) : ℝ))⁻¹)))),
        b i = between (P.trans (mk (edgeCircle f (σ i)))) P ^ ((ε : ℤˣ) : ℤ) := by
  have hpc := isPathConnected_iff_pathConnectedSpace.1 hs.isPathConnected_inter
  have : ConnectedSpace (Surface T) :=
    (surfaceEquiv f).symm.surjective.connectedSpace (surfaceEquiv f).symm.continuous
  have : ConnectedSpace (surfaceManifold T).carrier := ‹ConnectedSpace (Surface T)›
  obtain ⟨e, -⟩ := CutVertex.exists_diffeomorph_standardSurface (S := surfaceManifold T) β
  have : ConnectedSpace (Surface g) :=
    (StandardSurface.isSurfaceOfType g).connectedSpace
  -- the circles round the holes
  choose h hrep hco using fun k : Fin g => StandardSurface.exists_holeCircle k.isLt
  have hcut : IsCutSystem h := isCutSystem_holeCircles hco
  -- carried to the circles of the edges
  let e' : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface T := e.symm
  obtain ⟨w, k, -, hk, him⟩ := exists_word_image_eq (surfaceOrientation T)
    (hcut.mapDiffeomorph e') β.isCutSystem
  obtain ⟨φ, hφ⟩ := hk.isIsotopicToIdIn_univ.exists_diffeomorph
  let D : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface T :=
    (e'.trans (TwistWord.toDiffeomorph w)).trans φ
  have hD : ∀ i, ((h i).mapDiffeomorph D).range = upperCircle (σ i) := fun i => by
    rw [← hβ i, ← him i]
    show range (fun t => φ (TwistWord.toDiffeomorph w (e' (h i t)))) = _
    rw [← hφ, ← image_comp]
    exact range_comp (φ ∘ TwistWord.toDiffeomorph w) fun t => e' (h i t)
  -- the standard generators
  set Φ : Surface g ≃ₜ ↥(lowerPiece f ∩ upperPiece f) :=
    D.toHomeomorph.trans (surfaceEquiv f) with hΦ
  let B := StandardSurface.base g
  let F := FundamentalGroup.map (Φ : C(Surface g, ↥(lowerPiece f ∩ upperPiece f))) B
  have hbij : Bijective F :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv Φ.toHomotopyEquiv).fullyFaithfulFunctor
      |>.map_bijective _ _
  have hgen := (StandardSurface.isStandardSurfaceGenerators_loops g).map (f := F) hbij
  set a : Fin g → FundamentalGroup ↥(lowerPiece f ∩ upperPiece f) (Φ B) :=
    F ∘ fun i => (StandardSurface.loops g).standard g (i, 0) with ha
  set b : Fin g → FundamentalGroup ↥(lowerPiece f ∩ upperPiece f) (Φ B) :=
    F ∘ fun i => (StandardSurface.loops g).standard g (i, 1) with hb
  have hcircle : ∀ i, ∃ (ε : ℤˣ) (P : Quotient (Φ B)
      (surfaceEquiv f ((upperLoop (σ i)).path (-(2 * (wireLength T (σ i) : ℝ))⁻¹)))),
      b i = between (P.trans (mk (edgeCircle f (σ i)))) P ^ ((ε : ℤˣ) : ℤ) := by
    intro i
    have hz : LoopRepresents (h i).toFun ((StandardSurface.loops g).standard g (i, 1))⁻¹ := by
      refine (hrep i).of_isConj (isConj_iff.2 ⟨prefixProd (StandardSurface.loops g).x i, ?_⟩)
      exact conj_inv.symm
    have hz' := hz.mapOfEq (y₀ := D B) ⟨D, D.continuous⟩ rfl
    have key : ∀ {y : FundamentalGroup (Surface T) (D B)},
        LoopRepresents (fun t => (upperLoop (σ i)).path
          (-(2 * (wireLength T (σ i) : ℝ))⁻¹ + t)) y →
        ∃ P : Quotient (Φ B)
          (surfaceEquiv f ((upperLoop (σ i)).path (-(2 * (wireLength T (σ i) : ℝ))⁻¹))),
          FundamentalGroup.map
            (surfaceEquiv f : C(Surface T, ↥(lowerPiece f ∩ upperPiece f))) (D B) y =
            between (P.trans (mk (edgeCircle f (σ i)))) P := by
      intro y hy
      obtain ⟨l, p, hl, hy'⟩ := hy.mapOfEq
        (y₀ := Φ B) (surfaceEquiv f : C(Surface T, ↥(lowerPiece f ∩ upperPiece f))) rfl
      refine ⟨(mk p).cast rfl (by simp), ?_⟩
      refine Eq.trans ?_ (hy'.trans ?_)
      · exact (mapOfEq_rfl _ _ _).symm
      rw [← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans]
      show _ = FundamentalGroup.fromPath ((mk _).trans (mk _).symm)
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
      refine congrArg (fun q => FundamentalGroup.fromPath (mk q)) (Path.ext (funext fun t => ?_))
      simp only [Path.trans_apply, Path.cast_coe, Path.symm_apply, Function.comp_apply, hl]
      rfl
    have hbi : b i = FundamentalGroup.map
        (surfaceEquiv f : C(Surface T, ↥(lowerPiece f ∩ upperPiece f))) (D B)
        (FundamentalGroup.map ⟨D, D.continuous⟩ B
          ((StandardSurface.loops g).standard g (i, 1))) :=
      Canon.fundamentalGroup_map_comp
        (surfaceEquiv f : C(Surface T, ↥(lowerPiece f ∩ upperPiece f))) ⟨D, D.continuous⟩ _
    have hz'' : FundamentalGroup.map
        (surfaceEquiv f : C(Surface T, ↥(lowerPiece f ∩ upperPiece f))) (D B)
        (FundamentalGroup.mapOfEq ⟨D, D.continuous⟩ (rfl : D B = D B)
          ((StandardSurface.loops g).standard g (i, 1))⁻¹) = (b i)⁻¹ := by
      refine (congrArg _ ((mapOfEq_rfl _ _ _).trans (map_inv _ _))).trans ?_
      exact (map_inv _ _).trans (congrArg Inv.inv hbi.symm)
    rcases loopRepresents_shift_or_inv (δ := (upperLoop (σ i)).curve)
      (γ := (h i).mapDiffeomorph D) (by rw [hD, range_curve_upperLoop]) hz'
      (-(2 * (wireLength T (σ i) : ℝ))⁻¹) with hy | hy
    · obtain ⟨P, hP⟩ := key hy
      refine ⟨-1, P, ?_⟩
      rw [hP.symm.trans hz'', Units.val_neg, Units.val_one, zpow_neg_one, inv_inv]
    · obtain ⟨P, hP⟩ := key hy
      refine ⟨1, P, ?_⟩
      exact ((inv_inv (b i)).symm.trans
        (hP.symm.trans ((map_inv _ _).trans (congrArg Inv.inv hz''))).symm).trans (zpow_one _).symm
  -- the group of the upper body
  let ι : C(↥(lowerPiece f ∩ upperPiece f), ↥(upperPiece f)) :=
    ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
  have hb1 : ∀ i, FundamentalGroup.map ι (Φ B) (b i) = 1 := fun i => by
    obtain ⟨ε, P, hP⟩ := hcircle i
    rw [hP, map_zpow, map_upper_between_edgeCircle, one_zpow]
  have hloop : ∀ i, ∃ (l : Path (Φ B) (Φ B)) (t₀ : unitInterval),
      FundamentalGroup.map ι (Φ B) (a i) =
        FundamentalGroup.map ι (Φ B) (FundamentalGroup.fromPath (mk l)) ∧
      ∀ t j, ∀ y ∈ upperCircle (σ j), (l t : M) = f (collar T (y, 0)) → j = i ∧ t = t₀ := by
    intro i
    obtain ⟨l, t₀, hl, honce⟩ := exists_loop_meeting_once hco i
    refine ⟨l.map Φ.continuous, t₀, ?_, fun t j y hy ht => honce t j ?_⟩
    · -- the conjugating product of the loops round the holes dies in the upper body
      let ψ := (FundamentalGroup.map ι (Φ B)).comp F
      have hx : ∀ m < g, (ψ ∘ (StandardSurface.loops g).x) m = 1 := fun m hm => by
        have h1 : ψ ((StandardSurface.loops g).standard g (⟨m, hm⟩, 1)) = 1 := hb1 ⟨m, hm⟩
        simp only [Tuple.standard, one_ne_zero, if_false] at h1
        rwa [map_mul, map_mul, map_inv, conj_eq_one_iff] at h1
      have hone : ∀ m, prefixProd (fun _ => (1 : FundamentalGroup ↥(upperPiece f)
          (Set.inclusion inter_subset_right (Φ B)))) m = 1 := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [CharacterVariety.HandlebodyDensity.prefixProd_succ, ih, one_mul]
      have hq : ψ (prefixProd (StandardSurface.loops g).x i) = 1 := by
        rw [CharacterVariety.HandlebodyDensity.map_prefixProd,
          CharacterVariety.HandlebodyDensity.prefixProd_congr fun m hm => hx m (hm.trans i.isLt)]
        exact hone _
      show ψ ((StandardSurface.loops g).standard g (i, 0)) = ψ (FundamentalGroup.fromPath (mk l))
      rw [hl]
      simp only [Tuple.standard, if_true]
      rw [map_mul, map_mul, map_inv, hq, one_mul, inv_one, mul_one]
    · obtain ⟨s, hs⟩ := (hD j).ge hy
      refine ⟨s, D.injective (hs.trans ?_)⟩
      exact (surfaceEquiv f).injective (Subtype.ext ((coe_surfaceEquiv f y).trans ht.symm))
  have hsurj : Surjective (FundamentalGroup.map ι (Φ B)) := by
    intro z
    obtain ⟨v, hv⟩ := hs.symm.map_inclusion_surjective
      ⟨(Φ B : M), (Φ B).2.2, (Φ B).2.1⟩ z
    induction v using Path.Homotopic.Quotient.ind with | mk γ =>
    exact ⟨FundamentalGroup.fromPath (mk (γ.map (continuous_inclusion
      (inter_comm (upperPiece f) (lowerPiece f)).le))), hv ▸ rfl⟩
  obtain ⟨eR, heR⟩ := exists_mulEquiv_of_trivial hgen (FundamentalGroup.map ι (Φ B)) hsurj hb1
    (hs.isHandlebody_right.nonempty_mulEquiv_freeGroup (Set.inclusion inter_subset_right (Φ B)))
  exact ⟨Φ B, a, b, eR, hgen, heR, hb1, hloop, hcircle⟩

end Gauge.SplittingTorsion
