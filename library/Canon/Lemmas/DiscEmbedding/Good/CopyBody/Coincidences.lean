/-
The coincidences in the coordinates of a capped body.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Coords

/-!
# The coincidences of a capped body

The pieces of a capped body are compact and meet only in circles which lie on tori, so for every
small size the coordinates coincide only where children and caps are glued to their curves, where
the two curves of a torus cross and at the plumbings of the caps.  Near a circle this is read off
from the gluing and the injectivity of the coordinates below.

## Main definitions

* `DiscEmbedding.CappedBody.Radii.capSites`: the plumbings of the caps, in both orders.

## Main results

* `DiscEmbedding.CappedBody.Radii.eventually_injective`, `eventually_child_root`,
  `eventually_child_child`, `eventually_cap_root`, `eventually_cap_child`, `eventually_cap_cap`.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- A thickened compact core meets another only near their common points. -/
theorem eventually_mem_of_eq {X Y M : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace M] [T2Space M] {f : X × ℂ → M}
    {g : Y × ℂ → M} {η : ℝ} (hη : 0 < η) (hf : ContinuousOn f {u | squareNorm u.2 < η})
    (hg : ContinuousOn g {u | squareNorm u.2 < η}) {U : Set X} {V : Set Y} (hU : IsOpen U)
    (hV : IsOpen V) (h : ∀ x y, f (x, 0) = g (y, 0) → x ∈ U ∧ y ∈ V) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u v, squareNorm u.2 < δ → squareNorm v.2 < δ → f u = g v →
      u.1 ∈ U ∧ v.1 ∈ V := by
  obtain ⟨δ₀, hδ₀, hP⟩ := exists_forall_squareNorm_lt (X := X) (Y := Y)
    (P := fun u v => f u = g v → u.1 ∈ U ∧ v.1 ∈ V) fun x y => by
    by_cases he : f (x, 0) = g (y, 0)
    · obtain ⟨hx, hy⟩ := h x y he
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (prod_mem_nhds (hU.mem_nhds hx) (hV.mem_nhds hy))] with q hq _
      exact hq
    · have hsq : Continuous squareNorm := continuous_squareNorm
      have hfx : ContinuousAt f (x, 0) := hf.continuousAt
        ((isOpen_lt (hsq.comp continuous_snd) continuous_const).mem_nhds
          (show squareNorm (0 : ℂ) < η by simpa [squareNorm] using hη))
      have hgy : ContinuousAt g (y, 0) := hg.continuousAt
        ((isOpen_lt (hsq.comp continuous_snd) continuous_const).mem_nhds
          (show squareNorm (0 : ℂ) < η by simpa [squareNorm] using hη))
      have hc : ContinuousAt (fun q : (X × Y) × ℂ × ℂ => (f (q.1.1, q.2.1), g (q.1.2, q.2.2)))
          ((x, y), 0, 0) :=
        (hfx.comp (f := fun q : (X × Y) × ℂ × ℂ => (q.1.1, q.2.1))
            (Continuous.continuousAt (by fun_prop))).prodMk
          (hgy.comp (f := fun q : (X × Y) × ℂ × ℂ => (q.1.2, q.2.2))
            (Continuous.continuousAt (by fun_prop)))
      filter_upwards [hc.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds
        (show (f (x, 0), g (y, 0)) ∈ (diagonal M)ᶜ from he))] with q hq he'
      exact absurd he' hq
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ u v hu hv
  exact hP u v (hu.trans hδ.2) (hv.trans hδ.2)

theorem squareNorm_sideFlip_mk {δ ρ t : ℝ} {h : Bool} (hρ : ρ ∈ Ico 0 δ) (ht : |t| < δ) :
    squareNorm (sideFlip h ⟨ρ, t⟩) < δ := by
  rw [squareNorm_sideFlip]
  exact max_lt (by rw [abs_of_nonneg hρ.1]; exact hρ.2) ht

/-- Where curves of two halves cross, both leave at depth zero. -/
theorem eq_zero_of_sideFlip_eq {h : Bool} {ρ ρ' t t' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    (he : sideFlip h ⟨ρ, t⟩ = sideFlip (!h) ⟨ρ', t'⟩) : ρ = 0 ∧ ρ' = 0 ∧ t = t' := by
  have e1 := congrArg Complex.re he
  have e2 := congrArg Complex.im he
  cases h <;> simp [sideFlip] at e1 e2 <;> exact ⟨by linarith, by linarith, e2⟩

/-- Where curves of two halves cross, both coordinates are small. -/
theorem abs_lt_of_crossing {δ : ℝ} {h : Bool} {z w w' : ℂ} (hw : squareNorm w < δ)
    (hw' : squareNorm w' < δ) (hz : acrossCoord h z = w.re) (hz' : acrossCoord (!h) z = w'.re) :
    |z.re| < δ ∧ |z.im| < δ := by
  have e := (le_max_left _ _).trans_lt hw
  have e' := (le_max_left _ _).trans_lt hw'
  rw [← hz] at e
  rw [← hz'] at e'
  cases h
  exacts [⟨e', e⟩, ⟨e, e'⟩]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The torus point of a stage does not depend on the name of the stage. -/
theorem TubedDiscs.coe_stageTorus_eq {ι : Type*} (T : TubedDiscs J M ι)
    {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) {i : ι} (hi : pq.1.1 = i) (z : ℂ) :
    (T.stageTorus h hi z : M) = T.stageTorus h rfl z := by
  subst hi
  rfl

namespace CappedBody

variable {κ : Type} {B : CappedBody J M κ}

theorem finite_childPair (c : B.Pair × Bool) : Finite (B.ChildPair c) :=
  ((B.child c.2).pairs.finite_toSet.subset fun _ h => h.1).to_subtype

theorem capIndex_inj {k k' : Σ c, B.ChildPair c × Bool} (hd : k'.1.2 = k.1.2)
    (hh : k'.2.2 = k.2.2) (he : (k'.2.1 : (B.Pair × ℂ) × (B.Pair × ℂ)) = k.2.1) : k' = k := by
  obtain ⟨⟨pq, d⟩, ⟨q, hq⟩, h⟩ := k
  obtain ⟨⟨pq', d'⟩, ⟨q', hq'⟩, h'⟩ := k'
  simp only at hd hh he
  subst hd hh he
  obtain rfl : pq = pq' := hq.2.symm.trans hq'.2
  rfl

namespace Radii

variable (R : B.Radii)

/-- The collar of depth `a` of a child. -/
def collar (c : B.Pair × Bool) (a : ℝ) : Set (R.ChildSpace c) :=
  (fun u : ℝ × ℝ => R.childRim c u.1 u.2) '' (Ioc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico 0 a)

/-- The plumbings of the caps, in both orders. -/
def capSites (_R : B.Radii) : Set ((Σ c, B.ChildPair c × Bool) × ℂ ×
    (Σ c, B.ChildPair c × Bool) × ℂ × Unit × Bool) :=
  {s | ∃ pq ∈ (B.cap s.1.1.2 s.1.2.2).pairs, pq.1.1 = B.capIndex s.1 ∧ s.2.2.1 = s.1 ∧
    s.2.2.2.2.2 = (B.cap s.1.1.2 s.1.2.2).sign pq ∧
      ((s.2.1 = pq.1.2 ∧ s.2.2.2.1 = pq.2.2) ∨ (s.2.1 = pq.2.2 ∧ s.2.2.2.1 = pq.1.2))}

variable {R} {δ : ℝ}

theorem IsSmall.le_collarDepth (hs : R.IsSmall δ) (h : Bool) :
    δ ≤ (R.childDiscs h).collarDepth := by
  linarith [hs.le_depth h, R.collarDepth_le_childDiscs h, (B.child h).collarDepth_pos]

theorem isOpen_collar [T2Space M] (hs : R.IsSmall δ) (c : B.Pair × Bool) :
    IsOpen (R.collar c δ) :=
  TubedDiscs.isOpen_stageRim (T := R.childDiscs c.2) (hs.le_collarDepth c.2)

theorem mem_collar_of_rim (hs : R.IsSmall δ) {c : B.Pair × Bool} {p : R.ChildSpace c}
    (hp : (p : M) ∈ (B.child c.2).rim c.1) : p ∈ R.collar c δ := by
  obtain ⟨x, hx, he⟩ := hp
  have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  rw [collar, show (fun u : ℝ × ℝ => R.childRim c u.1 u.2) = fun u : ℝ × ℝ =>
    (R.childDiscs c.2).stageRim c.1 u.1 u.2 from rfl,
    TubedDiscs.image_stageRim_eq (T := R.childDiscs c.2) (hs.le_collarDepth c.2)]
  exact ⟨x, (R.childDiscs c.2).mem_kept_of_norm_eq_one hx', by linarith [hs.pos], he⟩

theorem rootMap_zero (p : R.RootSpace) : R.rootMap (p, 0) = p.2 := by
  simp only [rootMap, neg_zero]
  exact B.root.stageNormal_zero R.root_mem p.1 p.2

theorem childMap_zero (c : B.Pair × Bool) (p : R.ChildSpace c) : R.childMap c (p, 0) = p := by
  simp only [childMap, bandFibre_self_zero, show negRe 0 = 0 by simp [negRe]]
  exact (B.child c.2).stageNormal_zero (R.child_mem c.2) c.1 p

theorem capMap_zero (k : Σ c, B.ChildPair c × Bool) (x : ℂ) :
    R.capMap k (x, 0) = (B.cap k.1.2 k.2.2).toFun (B.capIndex k) (x, 0) := by
  simp only [capMap, bandFibre_self_zero]

theorem continuousOn_capMap_disc (hs : R.IsSmall δ) (k : Σ c, B.ChildPair c × Bool) :
    ContinuousOn (fun u : ↥(closedBall (0 : ℂ) 1) × ℂ => R.capMap k (u.1, u.2))
      {u | squareNorm u.2 < δ} :=
  (continuousOn_capMap hs k).comp (by fun_prop)
    fun u hu => ⟨mem_closedBall_zero_iff.1 u.1.2, hu⟩

/-- The torus points of the root determine pair and coordinate near their curves. -/
theorem rootTorus_inj {pq pq' : B.Pair} {z z' : ℂ} (hz : z ∈ torusSquare) (hz' : z' ∈ torusSquare)
    (hn : z ∈ nearCurves (1 / 4)) (he : R.rootTorus pq z = R.rootTorus pq' z') :
    pq = pq' ∧ z = z' := by
  have hi : pq'.1.1.1 = pq.1.1.1 := (congrArg Sigma.fst he).symm
  have hv : (R.rootDiscs.stageTorus pq.2 rfl z : M) = R.rootDiscs.stageTorus pq'.2 rfl z' :=
    congrArg (fun p : R.RootSpace => (p.2 : M)) he
  obtain ⟨h1, h2⟩ := TubedDiscs.stageTorus_inj (T := R.rootDiscs) pq.2 rfl pq'.2 hi hz hz' hn
    (Subtype.ext (hv.trans (R.rootDiscs.coe_stageTorus_eq pq'.2 hi z').symm))
  exact ⟨Subtype.ext h1, h2⟩

/-- The coordinates of a collar point are those of the root over the torus. -/
theorem exists_root_of_mem_collar {a : ℝ} (ha : R.IsSmall a) {c : B.Pair × Bool}
    {u : R.ChildSpace c × ℂ} (hu : u.1 ∈ R.collar c a) (hw : squareNorm u.2 < a) :
    ∃ z ∈ torusSquare, ∃ ρ ∈ Ico 0 a, acrossCoord c.2 z = u.2.re ∧
      u.1 = R.childRim c (alongCoord c.2 z) ρ ∧
      squareNorm (sideFlip c.2 ⟨ρ, u.2.im⟩) < a ∧
      R.childMap c u = R.rootMap (R.rootTorus c.1 z, sideFlip c.2 ⟨ρ, u.2.im⟩) := by
  obtain ⟨⟨s, ρ⟩, ⟨hsI, hρ⟩, he⟩ := hu
  have hre : |u.2.re| < a := (le_max_left _ _).trans_lt hw
  have him : |u.2.im| < a := (le_max_right _ _).trans_lt hw
  obtain ⟨hre1, hre2⟩ := abs_lt.1 hre
  refine ⟨torusPoint c.2 s u.2.re, torusPoint_mem hsI
    ⟨by linarith [ha.le], by linarith [ha.le]⟩, ρ, hρ, acrossCoord_torusPoint _ _ _, ?_,
    squareNorm_sideFlip_mk hρ him, ?_⟩
  · rw [alongCoord_torusPoint]
    exact he.symm
  · rw [← childMap_rim ha c (by rwa [acrossCoord_torusPoint]) hρ him, acrossCoord_torusPoint,
      alongCoord_torusPoint]
    exact congrArg (R.childMap c) (Prod.ext he.symm rfl)

/-- The coordinates of a cap near its circle are those of its child over the torus. -/
theorem exists_child_of_collar {a : ℝ} (ha : R.IsSmall a) {k : Σ c, B.ChildPair c × Bool}
    {u : ℂ × ℂ} (hn : ‖u.1‖ ≤ 1) (hu : 1 - a < ‖u.1‖) (hw : squareNorm u.2 < a) :
    ∃ z ∈ torusSquare, ∃ ρ ∈ Ico 0 a, acrossCoord k.2.2 z = u.2.re ∧
      u.1 = collarPoint (alongCoord k.2.2 z) ρ ∧
      squareNorm (sideFlip k.2.2 ⟨ρ, u.2.im⟩) < a ∧
      R.capMap k u = R.childMap k.1 (R.childTorus k.1 k.2.1 z, sideFlip k.2.2 ⟨ρ, u.2.im⟩) := by
  obtain ⟨s, hsI, he⟩ := exists_collarPoint_eq u.1
  have hρ : 1 - ‖u.1‖ ∈ Ico 0 a := ⟨by linarith, by linarith⟩
  have hre : |u.2.re| < a := (le_max_left _ _).trans_lt hw
  have him : |u.2.im| < a := (le_max_right _ _).trans_lt hw
  obtain ⟨hre1, hre2⟩ := abs_lt.1 hre
  refine ⟨torusPoint k.2.2 s u.2.re, torusPoint_mem hsI
    ⟨by linarith [ha.le], by linarith [ha.le]⟩, 1 - ‖u.1‖, hρ, acrossCoord_torusPoint _ _ _, ?_,
    squareNorm_sideFlip_mk hρ him, ?_⟩
  · rw [alongCoord_torusPoint]
    exact he.symm
  · rw [← capMap_collarPoint ha k (by rwa [acrossCoord_torusPoint]) hρ him,
      acrossCoord_torusPoint, alongCoord_torusPoint]
    exact congrArg (R.capMap k) (Prod.ext he.symm rfl)

theorem mem_nearCurves_of_across {a : ℝ} (ha : R.IsSmall a) {h : Bool} {z : ℂ} {w : ℂ}
    (hz : acrossCoord h z = w.re) (hw : squareNorm w < a) : z ∈ nearCurves (1 / 4) :=
  (abs_across_lt_quarter ha (hz ▸ (le_max_left _ _).trans_lt hw)).2

variable [T2Space M] [Finite κ]

/-- **The coordinates of root and children are injective.** -/
theorem eventually_injective : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    (∀ u u' : R.RootSpace × ℂ, squareNorm u.2 < δ → squareNorm u'.2 < δ →
      R.rootMap u = R.rootMap u' → u = u') ∧
    ∀ c, ∀ u u' : R.ChildSpace c × ℂ, squareNorm u.2 < δ → squareNorm u'.2 < δ →
      R.childMap c u = R.childMap c u' → u = u' := by
  have hroot : ∀ i j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (p : ↥(R.rootDiscs.stage i))
      (p' : ↥(R.rootDiscs.stage j)) (w w' : ℂ), squareNorm w < δ → squareNorm w' < δ →
      R.rootMap (⟨i, p⟩, w) = R.rootMap (⟨j, p'⟩, w') →
        ((⟨i, p⟩, w) : R.RootSpace × ℂ) = (⟨j, p'⟩, w') := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨η, hη, hinj⟩ := B.root.exists_injOn_stageNormal R.root_mem i
      filter_upwards [Ioo_mem_nhdsGT hη.1] with δ hδ p p' w w' hw hw' he
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinj
        (show squareNorm (p, -w).2 < η by rw [squareNorm_neg]; exact hw.trans hδ.2)
        (show squareNorm (p', -w').2 < η by rw [squareNorm_neg]; exact hw'.trans hδ.2) he)
      simp only [neg_inj] at h1 h2
      rw [h1, h2]
    · have := isCompact_iff_compactSpace.1 (R.rootDiscs.isCompact_stage i)
      have := isCompact_iff_compactSpace.1 (R.rootDiscs.isCompact_stage j)
      have hc : ∀ k, Continuous fun u : ↥(R.rootDiscs.stage k) × ℂ =>
          R.rootMap (⟨k, u.1⟩, u.2) := fun k =>
        continuous_rootMap.comp (Continuous.prodMk (f := fun u : ↥(R.rootDiscs.stage k) × ℂ =>
          (⟨k, u.1⟩ : R.RootSpace)) (continuous_sigmaMk.comp continuous_fst) continuous_snd)
      filter_upwards [eventually_mem_of_eq (U := ∅) (V := ∅) one_pos (hc i).continuousOn
        (hc j).continuousOn isOpen_empty isOpen_empty fun x y he => by
          simp only [rootMap_zero] at he
          exact (disjoint_left.1 (R.rootDiscs.disjoint_stage hij) x.2 (he ▸ y.2)).elim]
        with δ hδ p p' w w' hw hw' he
      exact ((hδ (p, w) (p', w') hw hw' he).1).elim
  have hchild : ∀ c, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u u' : R.ChildSpace c × ℂ, squareNorm u.2 < δ →
      squareNorm u'.2 < δ → R.childMap c u = R.childMap c u' → u = u' := by
    intro c
    obtain ⟨η, hη, hinj⟩ := (B.child c.2).exists_injOn_stageNormal (R.child_mem c.2) c.1
    filter_upwards [R.eventually_isSmall, Ioo_mem_nhdsGT (div_pos hη.1 (by norm_num : (0:ℝ) < 20))]
      with δ hs hδ u u' hu hu' he
    have hb : ∀ w : R.ChildSpace c × ℂ, squareNorm w.2 < δ → squareNorm (negRe (bandFibre (!c.2)
        ((R.childDiscs c.2).stageLevel c.1 w.1) w.2)) < η := fun w hw => by
      rw [squareNorm_negRe]
      refine ((squareNorm_le_norm' _).trans
        (hs.norm_bandFibre_le (TubedDiscs.stageLevel_mem _) hw)).trans_lt ?_
      linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 20)).1 hδ.2, hs.pos]
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinj (hb u hu) (hb u' hu') he)
    simp only at h1 h2
    refine Prod.ext h1 ?_
    rw [h1] at h2
    exact bandFibre_inj (TubedDiscs.stageLevel_mem _)
      (((le_max_left _ _).trans_lt hu).trans_le (by linarith [hs.le]))
      (((le_max_left _ _).trans_lt hu').trans_le (by linarith [hs.le])) (negRe.injective h2)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => hroot i j,
    eventually_all.2 hchild] with δ h1 h2
  exact ⟨fun ⟨⟨i, p⟩, w⟩ ⟨⟨j, p'⟩, w'⟩ hw hw' he => h1 i j p p' w w' hw hw' he, h2⟩

/-- **A child meets the root only along its curve.** -/
theorem eventually_child_root : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c (u : R.ChildSpace c × ℂ)
    (u' : R.RootSpace × ℂ), squareNorm u.2 < δ → squareNorm u'.2 < δ →
    R.childMap c u = R.rootMap u' →
      ∃ z ∈ torusSquare, |acrossCoord c.2 z| < δ ∧ 0 ≤ (sideFlip c.2 u'.2).re ∧
        u'.1 = R.rootTorus c.1 z ∧
        u.1 = R.childRim c (alongCoord c.2 z) (sideFlip c.2 u'.2).re ∧
        u.2 = ⟨acrossCoord c.2 z, u'.2.im⟩ := by
  obtain ⟨a, ha, hinj, -⟩ := (R.eventually_isSmall.and R.eventually_injective).exists
  have : CompactSpace R.RootSpace := by
    have := fun i => isCompact_iff_compactSpace.1 (R.rootDiscs.isCompact_stage i)
    infer_instance
  refine eventually_all.2 fun c => ?_
  have := isCompact_iff_compactSpace.1 ((R.childDiscs c.2).isCompact_stage c.1)
  filter_upwards [Ioo_mem_nhdsGT ha.pos, eventually_mem_of_eq (U := R.collar c a) (V := univ) ha.pos
    (continuousOn_childMap ha c) (continuous_rootMap (R := R)).continuousOn (isOpen_collar ha c)
    isOpen_univ
    fun p q he => by
      rw [childMap_zero (R := R), rootMap_zero (R := R)] at he
      exact ⟨mem_collar_of_rim ha (R.child_root c.2 c.1
        ⟨p.2, by rw [he]; exact R.rootDiscs.stage_subset_stages q.1 q.2.2⟩), trivial⟩]
    with δ hδ hcol u u' hu hu' he
  have hua : squareNorm u.2 < a := hu.trans hδ.2
  obtain ⟨z, hz, ρ, hρ, hac, h1, hF, hval⟩ :=
    exists_root_of_mem_collar ha (hcol u u' hu hu' he).1 hua
  have he' := hinj _ u' hF (hu'.trans hδ.2) (hval.symm.trans he)
  subst he'
  refine ⟨z, hz, by rw [hac]; exact (le_max_left _ _).trans_lt hu, ?_⟩
  simp only [sideFlip_sideFlip]
  exact ⟨hρ.1, trivial, h1, Complex.ext hac.symm (by simp [sideFlip_im])⟩

/-- **Children meet only where their curves cross.** -/
theorem eventually_child_child : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c c' (u : R.ChildSpace c × ℂ)
    (u' : R.ChildSpace c' × ℂ), squareNorm u.2 < δ → squareNorm u'.2 < δ →
    R.childMap c u = R.childMap c' u' → (∃ h : c' = c, u = h ▸ u') ∨
      c' = (c.1, !c.2) ∧ ∃ z ∈ torusSquare, ∃ t : ℝ, |z.re| < δ ∧ |z.im| < δ ∧
        u.1 = R.childRim c (alongCoord c.2 z) 0 ∧ u.2 = ⟨acrossCoord c.2 z, t⟩ ∧
        u'.1 = R.childRim c' (alongCoord c'.2 z) 0 ∧ u'.2 = ⟨acrossCoord c'.2 z, t⟩ := by
  obtain ⟨a, ha, hinj⟩ := (R.eventually_isSmall.and R.eventually_injective).exists
  refine eventually_all.2 fun c => eventually_all.2 fun c' => ?_
  rcases eq_or_ne c' c with rfl | hne
  · filter_upwards [Ioo_mem_nhdsGT ha.pos] with δ hδ u u' hu hu' he
    exact Or.inl ⟨rfl, hinj.2 c' u u' (hu.trans hδ.2) (hu'.trans hδ.2) he⟩
  obtain ⟨pq, h⟩ := c
  obtain ⟨pq', h'⟩ := c'
  have := isCompact_iff_compactSpace.1 ((R.childDiscs h).isCompact_stage pq)
  have := isCompact_iff_compactSpace.1 ((R.childDiscs h').isCompact_stage pq')
  by_cases hh : h' = h
  · subst hh
    have hne' : pq ≠ pq' := fun e => hne (by rw [e])
    filter_upwards [eventually_mem_of_eq (U := ∅) (V := ∅) ha.pos
      (continuousOn_childMap ha (pq, h')) (continuousOn_childMap ha (pq', h')) isOpen_empty
      isOpen_empty fun x y he => by
        rw [childMap_zero, childMap_zero] at he
        exact (disjoint_left.1 ((R.childDiscs h').disjoint_stage hne') x.2 (he ▸ y.2)).elim]
      with δ hδ u u' hu hu' he
    exact ((hδ u u' hu hu' he).1).elim
  obtain rfl : h' = !h := Bool.eq_not.2 hh
  filter_upwards [Ioo_mem_nhdsGT ha.pos, eventually_mem_of_eq (U := R.collar (pq, h) a)
    (V := R.collar (pq', !h) a) ha.pos (continuousOn_childMap ha _) (continuousOn_childMap ha _)
    (isOpen_collar ha _) (isOpen_collar ha _) fun x y he => by
      rw [childMap_zero, childMap_zero] at he
      refine ⟨mem_collar_of_rim ha (R.child_child h pq
        ⟨x.2, by rw [he]; exact TubedDiscs.stage_subset_stages _ pq' y.2⟩), mem_collar_of_rim ha
        (R.child_child (!h) pq' ⟨y.2, ?_⟩)⟩
      rw [Bool.not_not, ← he]
      exact TubedDiscs.stage_subset_stages _ pq x.2]
    with δ hδ hcol u u' hu hu' he
  obtain ⟨hcu, hcu'⟩ := hcol u u' hu hu' he
  obtain ⟨z, hz, ρ, hρ, hac, h1, hF, hval⟩ := exists_root_of_mem_collar ha hcu (hu.trans hδ.2)
  obtain ⟨z', hz', ρ', hρ', hac', h1', hF', hval'⟩ :=
    exists_root_of_mem_collar ha hcu' (hu'.trans hδ.2)
  obtain ⟨hT, hfib⟩ := Prod.ext_iff.1 (hinj.1 _ _ hF hF' (hval.symm.trans (he.trans hval')))
  obtain ⟨hpq, hzz⟩ := rootTorus_inj hz hz' (mem_nearCurves_of_across ha hac (hu.trans hδ.2)) hT
  simp only at hpq hfib
  subst hzz
  obtain ⟨rfl, rfl, ht⟩ := eq_zero_of_sideFlip_eq hρ.1 hρ'.1 hfib
  obtain ⟨hzr, hzi⟩ := abs_lt_of_crossing hu hu' hac hac'
  exact Or.inr ⟨by rw [hpq], z, hz, u.2.im, hzr, hzi, h1, Complex.ext hac.symm rfl, h1',
    Complex.ext hac'.symm ht.symm⟩

/-- **Caps miss the root.** -/
theorem eventually_cap_root : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k (u : ℂ × ℂ) (u' : R.RootSpace × ℂ),
    ‖u.1‖ ≤ 1 → squareNorm u.2 < δ → squareNorm u'.2 < δ → R.capMap k u ≠ R.rootMap u' := by
  obtain ⟨a, ha⟩ := R.eventually_isSmall.exists
  have := finite_childPair (B := B)
  have : CompactSpace R.RootSpace := by
    have := fun i => isCompact_iff_compactSpace.1 (R.rootDiscs.isCompact_stage i)
    infer_instance
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  refine eventually_all.2 fun k => ?_
  filter_upwards [eventually_mem_of_eq (U := ∅) (V := ∅) ha.pos (continuousOn_capMap_disc ha k)
    (continuous_rootMap (R := R)).continuousOn isOpen_empty isOpen_empty fun x p he => by
      simp only [capMap_zero] at he
      refine (disjoint_left.1 (R.cap_root k.1.2 k.2.2)
        (mem_iUnion.2 ⟨B.capIndex k, x, x.2, rfl⟩) ?_).elim
      show (B.cap k.1.2 k.2.2).toFun (B.capIndex k) (x, 0) ∈ R.rootDiscs.stages
      rw [he, rootMap_zero (R := R)]
      exact R.rootDiscs.stage_subset_stages p.1 p.2.2] with δ hδ u u' hn hu hu' he
  exact (hδ (⟨u.1, mem_closedBall_zero_iff.2 hn⟩, u.2) u' hu hu' he).1.elim

/-- **A cap meets the children only along its curve.** -/
theorem eventually_cap_child : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k c (u : ℂ × ℂ)
    (u' : R.ChildSpace c × ℂ), ‖u.1‖ ≤ 1 → squareNorm u.2 < δ → squareNorm u'.2 < δ →
    R.capMap k u = R.childMap c u' → ∃ h : c = k.1, ∃ z ∈ torusSquare,
      |acrossCoord k.2.2 z| < δ ∧ 0 ≤ (sideFlip k.2.2 u'.2).re ∧
      (h ▸ u'.1) = R.childTorus k.1 k.2.1 z ∧
      u.1 = collarPoint (alongCoord k.2.2 z) (sideFlip k.2.2 u'.2).re ∧
      u.2 = ⟨acrossCoord k.2.2 z, u'.2.im⟩ := by
  obtain ⟨a, ha, hcc⟩ := (R.eventually_isSmall.and R.eventually_child_child).exists
  have := finite_childPair (B := B)
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  refine eventually_all.2 fun k => eventually_all.2 fun c => ?_
  have := isCompact_iff_compactSpace.1 ((R.childDiscs c.2).isCompact_stage c.1)
  filter_upwards [Ioo_mem_nhdsGT ha.pos, eventually_mem_of_eq
    (U := {x : ↥(closedBall (0 : ℂ) 1) | 1 - a < ‖(x : ℂ)‖}) (V := univ) ha.pos
    (continuousOn_capMap_disc ha k) (continuousOn_childMap ha c)
    (isOpen_lt continuous_const (by fun_prop)) isOpen_univ fun x p he => by
      simp only [capMap_zero, childMap_zero] at he
      refine ⟨?_, trivial⟩
      show 1 - a < ‖(x : ℂ)‖
      rw [R.cap_child k.1.2 k.2.2 (B.capIndex k) x x.2 c.2
        (by rw [he]; exact TubedDiscs.stage_subset_stages _ c.1 p.2)]
      linarith [ha.pos]]
    with δ hδ hcol u u' hn hu hu' he
  obtain ⟨z, hz, ρ, hρ, hac, h1, hF, hval⟩ := exists_child_of_collar ha (k := k) hn
    (hcol (⟨u.1, mem_closedBall_zero_iff.2 hn⟩, u.2) u' hu hu' he).1 (hu.trans hδ.2)
  rcases hcc k.1 c _ u' hF (hu'.trans hδ.2) (hval.symm.trans he) with
    ⟨hc, heq⟩ | ⟨-, z₁, -, t, -, -, hT, -⟩
  · subst hc
    dsimp only at heq
    subst heq
    refine ⟨rfl, z, hz, by rw [hac]; exact (le_max_left _ _).trans_lt hu, ?_⟩
    simp only [sideFlip_sideFlip]
    exact ⟨hρ.1, trivial, h1, Complex.ext hac.symm (by simp [sideFlip_im])⟩
  · exact absurd hT.symm (TubedDiscs.stageRim_ne_stageTorus (T := R.childDiscs k.1.2)
      k.2.1.2.1 k.2.1.2.2 ⟨le_rfl, (R.childDiscs k.1.2).collarDepth_pos.le⟩ _ _)

omit [T2Space M] [Finite κ] in
/-- Next to a plumbing a cap has its own coordinates. -/
theorem collarLevel_box (hs : R.IsSmall δ) {h h' : Bool} {p x : ℂ}
    (hp : ‖p‖ + (B.cap h h').radius < 1) (hx : ‖x - p‖ ≤ 10 * δ) :
    collarLevel (B.capWidth h h') x = 1 := by
  refine collarLevel_eq_one (B.capWidth_pos h h') ?_
  have hw : B.capWidth h h' ≤ (B.cap h h').radius / 4 := min_le_right _ _
  linarith [norm_le_norm_add_norm_sub' x p, hs.le_cap h h', hs.pos]

/-- **Caps meet only at plumbings and where their curves cross.** -/
theorem eventually_cap_cap : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k k' (u u' : ℂ × ℂ),
    ‖u.1‖ ≤ 1 → squareNorm u.2 < δ → ‖u'.1‖ ≤ 1 → squareNorm u'.2 < δ →
    R.capMap k u = R.capMap k' u' → (k = k' ∧ u = u') ∨
      (∃ x y b, (k, x, k', y, (), b) ∈ R.capSites ∧ squareNorm (u.1 - x) < δ ∧
        (u'.1 - y, u'.2) = plumbSwap b (u.1 - x, u.2)) ∨
      k' = ⟨k.1, k.2.1, !k.2.2⟩ ∧ ∃ z ∈ torusSquare, ∃ t : ℝ, |z.re| < δ ∧ |z.im| < δ ∧
        u.1 = collarPoint (alongCoord k.2.2 z) 0 ∧ u.2 = ⟨acrossCoord k.2.2 z, t⟩ ∧
        u'.1 = collarPoint (alongCoord k'.2.2 z) 0 ∧ u'.2 = ⟨acrossCoord k'.2.2 z, t⟩ := by
  obtain ⟨a, ha, hcc⟩ := (R.eventually_isSmall.and R.eventually_child_child).exists
  have := finite_childPair (B := B)
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  refine eventually_all.2 fun k => eventually_all.2 fun k' => ?_
  by_cases hfam : k'.1.2 = k.1.2 ∧ k'.2.2 = k.2.2
  · -- one family: only plumbings
    obtain ⟨⟨pq, d⟩, j, h⟩ := k
    obtain ⟨⟨pq', d'⟩, j', h'⟩ := k'
    obtain ⟨rfl, rfl⟩ := hfam
    filter_upwards [R.eventually_isSmall] with δ hs u u' hn hu hn' hu' he
    set D := B.cap d' h' with hD
    have hv := hs.norm_bandFibre_le (turn := h') (collarLevel_mem (B.capWidth d' h') u.1) hu
    have hv' := hs.norm_bandFibre_le (turn := h') (collarLevel_mem (B.capWidth d' h') u'.1) hu'
    have hR : 10 * δ < D.radius := by linarith [hs.le_cap d' h', hs.pos]
    have hquart : ∀ {w : ℂ}, squareNorm w < δ → |w.re| < 1 / 4 := fun {w} hw =>
      ((le_max_left _ _).trans_lt hw).trans_le (by linarith [hs.le])
    obtain ⟨hij, hxy, hVV⟩ | ⟨e, hemem, hcase⟩ := PlumbedDiscs.eq_cases (D := D)
      (i := B.capIndex ⟨(pq, d'), j, h'⟩) (j := B.capIndex ⟨(pq', d'), j', h'⟩)
      (mem_closedBall_zero_iff.2 hn) (mem_closedBall_zero_iff.2 hn') (hv.trans_lt hR)
      (hv'.trans_lt hR) he
    · refine Or.inl ⟨(capIndex_inj (k := ⟨(pq, d'), j, h'⟩) (k' := ⟨(pq', d'), j', h'⟩) rfl rfl
        (congrArg Subtype.val hij).symm).symm, Prod.ext hxy ?_⟩
      rw [hxy] at hVV
      exact bandFibre_inj (collarLevel_mem _ _) (hquart hu) (hquart hu') hVV
    · have hself := B.cap_self d' h' e hemem
      have hk : (⟨(pq', d'), j', h'⟩ : Σ c, B.ChildPair c × Bool) = ⟨(pq, d'), j, h'⟩ := by
        refine capIndex_inj rfl rfl (congrArg Subtype.val
          (show B.capIndex ⟨(pq', d'), j', h'⟩ = B.capIndex ⟨(pq, d'), j, h'⟩ from ?_))
        rcases hcase with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩
        exacts [h2.symm.trans (hself.symm.trans h1), h2.symm.trans (hself.trans h1)]
      obtain ⟨x₀, y₀, hsite, hx, hy, hbx, hby⟩ :
          ∃ x₀ y₀, ((⟨(pq, d'), j, h'⟩ : Σ c, B.ChildPair c × Bool), x₀,
              (⟨(pq', d'), j', h'⟩ : Σ c, B.ChildPair c × Bool), y₀, (), D.sign e) ∈ R.capSites ∧
            u.1 = x₀ + sheetFlip (D.sign e)
              (bandFibre h' (collarLevel (B.capWidth d' h') u'.1) u'.2) ∧
            u'.1 = y₀ + sheetFlip (D.sign e)
              (bandFibre h' (collarLevel (B.capWidth d' h') u.1) u.2) ∧
            ‖x₀‖ + D.radius < 1 ∧ ‖y₀‖ + D.radius < 1 := by
        rcases hcase with ⟨h1, -, hx, hy⟩ | ⟨h1, -, hy, hx⟩
        · exact ⟨e.1.2, e.2.2, ⟨e, hemem, h1, hk, rfl, Or.inl ⟨rfl, rfl⟩⟩, hx, hy,
            (D.norm_pairs e hemem).1, (D.norm_pairs e hemem).2⟩
        · exact ⟨e.2.2, e.1.2, ⟨e, hemem, hself.trans h1, hk, rfl, Or.inr ⟨rfl, rfl⟩⟩, hx, hy,
            (D.norm_pairs e hemem).2, (D.norm_pairs e hemem).1⟩
      have hl : collarLevel (B.capWidth d' h') u.1 = 1 := collarLevel_box hs hbx
        (by rw [hx, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip]; exact hv')
      have hl' : collarLevel (B.capWidth d' h') u'.1 = 1 := collarLevel_box hs hby
        (by rw [hy, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip]; exact hv)
      rw [hl', bandFibre_one] at hx
      rw [hl, bandFibre_one] at hy
      refine Or.inr (Or.inl ⟨x₀, y₀, D.sign e, hsite, ?_, ?_⟩)
      · rw [hx, add_sub_cancel_left, squareNorm_sheetFlip]
        exact hu'
      · simp [plumbSwap, hx, hy, sheetFlip_sheetFlip]
  · -- two families: only crossings
    filter_upwards [Ioo_mem_nhdsGT ha.pos, eventually_mem_of_eq
      (U := {x : ↥(closedBall (0 : ℂ) 1) | 1 - a < ‖(x : ℂ)‖})
      (V := {x : ↥(closedBall (0 : ℂ) 1) | 1 - a < ‖(x : ℂ)‖}) ha.pos
      (continuousOn_capMap_disc ha k) (continuousOn_capMap_disc ha k')
      (isOpen_lt continuous_const (by fun_prop)) (isOpen_lt continuous_const (by fun_prop))
      fun x y he => by
        simp only [capMap_zero] at he
        have hne : (k.1.2, k.2.2) ≠ (k'.1.2, k'.2.2) := fun e =>
          hfam ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
        refine ⟨?_, ?_⟩
        · show 1 - a < ‖(x : ℂ)‖
          rw [B.cap_cap _ _ _ _ hne _ x x.2 (mem_iUnion.2 ⟨_, y, y.2, he.symm⟩)]
          linarith [ha.pos]
        · show 1 - a < ‖(y : ℂ)‖
          rw [B.cap_cap _ _ _ _ hne.symm _ y y.2 (mem_iUnion.2 ⟨_, x, x.2, he⟩)]
          linarith [ha.pos]]
      with δ hδ hcol u u' hn hu hn' hu' he
    obtain ⟨hcu, hcu'⟩ := hcol (⟨u.1, mem_closedBall_zero_iff.2 hn⟩, u.2)
      (⟨u'.1, mem_closedBall_zero_iff.2 hn'⟩, u'.2) hu hu' he
    obtain ⟨z, hz, ρ, hρ, hac, h1, hF, hval⟩ :=
      exists_child_of_collar ha (k := k) hn hcu (hu.trans hδ.2)
    obtain ⟨z', hz', ρ', hρ', hac', h1', hF', hval'⟩ :=
      exists_child_of_collar ha (k := k') hn' hcu' (hu'.trans hδ.2)
    have hua := hu.trans hδ.2
    rcases hcc k.1 k'.1 _ _ hF hF' (hval.symm.trans (he.trans hval')) with
      ⟨hc, heq⟩ | ⟨-, z₁, -, t, -, -, hT, -⟩
    · obtain ⟨c, j, h⟩ := k
      obtain ⟨c', j', h'⟩ := k'
      simp only at hc
      subst hc
      dsimp only at heq
      obtain ⟨hT, hfib⟩ := Prod.ext_iff.1 heq
      obtain ⟨hjj, hzz⟩ := TubedDiscs.stageTorus_inj (T := R.childDiscs c'.2) j.2.1 j.2.2 j'.2.1
        j'.2.2 hz hz' (mem_nearCurves_of_across ha hac hua) hT
      obtain rfl : j = j' := Subtype.ext hjj
      subst hzz
      obtain rfl : h' = !h := Bool.eq_not.2 fun e => hfam ⟨rfl, e⟩
      simp only at hfib hac hac' h1 h1'
      obtain ⟨rfl, rfl, ht⟩ := eq_zero_of_sideFlip_eq hρ.1 hρ'.1 hfib
      obtain ⟨hzr, hzi⟩ := abs_lt_of_crossing hu hu' hac hac'
      exact Or.inr (Or.inr ⟨rfl, z, hz, u.2.im, hzr, hzi, h1, Complex.ext hac.symm rfl, h1',
        Complex.ext hac'.symm ht.symm⟩)
    · exact absurd hT.symm (TubedDiscs.stageRim_ne_stageTorus (T := R.childDiscs k.1.2)
        k.2.1.2.1 k.2.1.2.2 ⟨le_rfl, (R.childDiscs k.1.2).collarDepth_pos.le⟩ _ _)

end Radii

end CappedBody

end DiscEmbedding
