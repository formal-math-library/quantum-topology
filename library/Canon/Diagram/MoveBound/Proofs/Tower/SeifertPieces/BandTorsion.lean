/-
Classes with a power on the fibre are conjugate into the cut piece.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Band
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.TreeSegments
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.OfBand
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree

/-!
# Torsion modulo the fibre and a band

The pieces beside the middle of a band are the vertices of a tree on which the group of the level
acts.  The band meets the frontier of a torus in an annulus, so both sides are joined beside it and
all vertices are translates of one.  The fibre runs along both sides and is natural, so it fixes
every vertex.  A class with a power on the fibre has a finite orbit, hence fixes a vertex: it is
conjugate to the class of a loop off the middle, and pushed along the band one in the cut piece.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertBand.exists_conj_of_pow_mem`.
-/

open Set Real Topology Canon
open scoped Manifold unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath toPath fundamentalGroupMulEquivOfPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- On a tree an element with a power fixing a vertex fixes a vertex. -/
theorem exists_fixed_of_pow_fixed {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}
    (hT : T.IsTree) (hadj : TreeSplitting.PreservesAdj G T)
    (hinv : TreeSplitting.NoInversion G T) {a : G} {k : ℕ} (hk : 0 < k) {v : V}
    (hv : a ^ k • v = v) : ∃ w : V, a • w = w := by
  classical
  set S : Finset V := (Finset.range k).image fun i => a ^ i • v with hS
  have hmem : ∀ n : ℤ, a ^ n • v ∈ S := fun n => by
    have hk' : (k : ℤ) ≠ 0 := by omega
    have h0 := Int.emod_nonneg n hk'
    refine Finset.mem_image.2 ⟨(n % k).toNat, Finset.mem_range.2 ?_, ?_⟩
    · have := Int.emod_lt_of_pos n (show (0 : ℤ) < k by omega)
      omega
    have hfix : a ^ ((k : ℤ) * (n / k)) • v = v := by
      rw [zpow_mul, zpow_natCast]
      exact MulAction.mem_stabilizer_iff.1
        (zpow_mem (MulAction.mem_stabilizer_iff.2 hv) (n / k))
    calc a ^ (n % k).toNat • v = a ^ (n % k) • a ^ ((k : ℤ) * (n / k)) • v := by
          rw [hfix, ← zpow_natCast, Int.toNat_of_nonneg h0]
      _ = a ^ n • v := by rw [← mul_smul, ← zpow_add, Int.emod_add_mul_ediv]
  obtain ⟨w, hw⟩ := Splitting.exists_fixed_of_bounded (G := Subgroup.zpowers a) (T := T) hT
    (fun g x y h => hadj (g : G) h) (fun g x y h hx hy => hinv (g : G) h hx hy)
    (S := (↑S : Set V)) ⟨v, by simpa using hmem 0⟩
    (B := (S ×ˢ S).sup fun p => T.dist p.1 p.2)
    (fun x hx y hy => Finset.le_sup (f := fun p => T.dist p.1 p.2) (b := (x, y))
      (Finset.mem_product.2 ⟨hx, hy⟩))
    fun g x hx => by
      obtain ⟨n, hn⟩ := g.2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      have : (g : G) • a ^ i • v = a ^ (n + i) • v := by
        rw [← mul_smul, ← hn, zpow_add, zpow_natCast]
      exact (Finset.mem_coe.2 (this ▸ hmem _) : (g : G) • a ^ i • v ∈ (↑S : Set V))
  exact ⟨w, hw ⟨a, Subgroup.mem_zpowers a⟩⟩

/-- Pieces joined by a path in the subset are translates. -/
theorem exists_smul_eq_of_path {M : Type*} [TopologicalSpace M] {x₀ : M} {W : Set M} {x y : M}
    {hx : x ∈ W} {hy : y ∈ W} (p : Path.Homotopic.Quotient x₀ x)
    (q : Path.Homotopic.Quotient x₀ y) (η : Path x y) (hη : ∀ t, η t ∈ W) :
    ∃ g : FundamentalGroup M x₀, g • Piece.of hx p = Piece.of hy q := by
  refine ⟨(fromPath ((q.trans (qmk η).symm).trans p.symm))⁻¹, ?_⟩
  rw [Piece.smul_of, inv_inv]
  refine Piece.of_eq_of_iff.2 ⟨η, hη, ?_⟩
  show q = (((q.trans (qmk η).symm).trans p.symm).trans p).trans (qmk η)
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

variable {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The fibre fixes a piece through which one of its loops runs. -/
theorem IsFibreClass.smul_of (hh : IsFibreClass X h) {x₀ : X} {W : Set X} {y : X} (hy : y ∈ W)
    (l : Path y y) (hl : ∀ t, l t ∈ W) (hcl : fromPath (qmk l) = h y)
    (p : Path.Homotopic.Quotient x₀ y) : h x₀ • Piece.of hy p = Piece.of hy p := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  rw [Piece.smul_mk_eq_iff]
  let lW : Path (⟨y, hy⟩ : W) ⟨y, hy⟩ :=
    ⟨⟨fun t => ⟨l t, hl t⟩, l.continuous.subtype_mk _⟩, Subtype.ext l.source,
      Subtype.ext l.target⟩
  refine ⟨fromPath (qmk lW), ?_⟩
  show (fundamentalGroupMulEquivOfPath γ).symm
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)) ⟨y, hy⟩
      (fromPath (qmk lW))) = h x₀
  rw [MulEquiv.symm_apply_eq, hh.natural x₀ y γ, ← hcl]
  rfl

/-- The nearest height in a band. -/
abbrev boxHeight (r : ℝ) : Icc (-1 : ℝ) 1 :=
  projIcc (-1) 1 (by norm_num) r

/-- A point of a band as a point of the level. -/
def boxPoint (hb : IsSeifertBand X h β)
    (p : (Circle × Icc (0 : ℝ) 1) × Icc (-1 : ℝ) 1) : X :=
  ⟨β (p.1.1, p.1.2, p.2), hb.mapsTo
    (seifertBandBox_mono one_le_two ⟨mem_univ _, p.1.2.2, p.2.2⟩)⟩

namespace IsSeifertBand

theorem isEmbedding_boxPoint (hb : IsSeifertBand X h β) : IsEmbedding (boxPoint hb) := by
  refine (Continuous.isClosedEmbedding ?_ fun p q e => ?_).isEmbedding
  · exact (hb.continuousOn.comp_continuous (by fun_prop) fun p =>
      seifertBandBox_mono one_le_two ⟨mem_univ _, p.1.2.2, p.2.2⟩).subtype_mk _
  · have h' := hb.injOn (seifertBandBox_mono one_le_two ⟨mem_univ _, p.1.2.2, p.2.2⟩)
      (seifertBandBox_mono one_le_two ⟨mem_univ _, q.1.2.2, q.2.2⟩) (congrArg Subtype.val e)
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (Prod.ext h'.1 (Subtype.ext h'.2.1)) (Subtype.ext h'.2.2)

theorem isOpen_image_boxPoint (hb : IsSeifertBand X h β) :
    IsOpen (boxPoint hb '' {q | |(q.2 : ℝ)| < 1}) := by
  obtain ⟨O, hO, hOX⟩ := hb.exists_isOpen
  have hK : IsCompact (β '' (seifertBandBox 2 ∩ {p | 1 ≤ |p.2.2|})) :=
    ((isCompact_seifertBandBox 2).inter_right (isClosed_le continuous_const (by fun_prop)))
      |>.image_of_continuousOn (hb.continuousOn.mono inter_subset_left)
  have heq : boxPoint hb '' {q | |(q.2 : ℝ)| < 1} =
      Subtype.val ⁻¹' (O \ β '' (seifertBandBox 2 ∩ {p | 1 ≤ |p.2.2|})) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' := abs_lt.1 (show |(q.2 : ℝ)| < 1 from hq)
      refine ⟨(hOX.superset ⟨_, ⟨mem_univ _, q.1.2.2, by linarith [hq'.1], by linarith [hq'.2]⟩,
        rfl⟩).1, ?_⟩
      rintro ⟨p, ⟨hp, hp1⟩, he⟩
      have := hb.injOn hp (seifertBandBox_mono one_le_two ⟨mem_univ _, q.1.2.2, q.2.2⟩) he
      subst this
      exact not_lt.2 hp1 (show |(q.2 : ℝ)| < 1 from hq)
    · rintro ⟨hyO, hyK⟩
      obtain ⟨p, hp, he⟩ := hOX.subset ⟨hyO, y.2⟩
      have hlt : |p.2.2| < 1 := not_le.1 fun h1 =>
        hyK ⟨p, ⟨⟨hp.1, hp.2.1, Ioo_subset_Icc_self hp.2.2⟩, h1⟩, he⟩
      exact ⟨((p.1, ⟨p.2.1, hp.2.1⟩), ⟨p.2.2, (abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩), hlt,
        Subtype.ext he⟩
  rw [heq]
  exact (hO.sdiff hK.isClosed).preimage continuous_subtype_val

/-- The middle annulus of a band, collared by the band. -/
abbrev middleBand (hb : IsSeifertBand X h β) : TwoSidedCut X :=
  TwoSidedCut.ofBand hb.isEmbedding_boxPoint hb.isOpen_image_boxPoint

theorem notMem_middle (hb : IsSeifertBand X h β) {y : X} (hy : y.1 ∈ seifertCut X β) :
    y ∈ hb.middleBand.surfaceᶜ := by
  rintro ⟨a, rfl⟩
  exact hy.2 ⟨(a.1, a.2, 0), ⟨mem_univ _, a.2.2, by norm_num, by norm_num⟩, rfl⟩

/-- The fibre is the class of the copy of the core at every height. -/
theorem exists_loop_side (hX : IsFibreClass X h) (hb : IsSeifertBand X h β) (s : Icc (-1 : ℝ) 1) :
    ∃ l : Path (boxPoint hb ((1, ⟨0, by norm_num⟩), s)) (boxPoint hb ((1, ⟨0, by norm_num⟩), s)),
      (∀ θ, ∃ z, l θ = boxPoint hb ((z, ⟨0, by norm_num⟩), s)) ∧ fromPath (qmk l) = h _ := by
  set e : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  obtain ⟨l₀, hl₀, hc₀⟩ := hb.core (boxPoint hb ((1, e), bandMiddle)) rfl
  let G : C(I × I, X) := ⟨fun q => boxPoint hb ((Circle.exp (2 * π * (q.1 : ℝ)), e),
      boxHeight ((q.2 : ℝ) * s)),
    hb.isEmbedding_boxPoint.continuous.comp (Continuous.prodMk (by fun_prop)
      (continuous_projIcc.comp (by fun_prop)))⟩
  have hs : boxHeight (s : ℝ) = s := projIcc_val _ _
  have h0 : boxHeight 0 = bandMiddle := projIcc_of_mem _ (by norm_num)
  let l : Path (boxPoint hb ((1, e), s)) (boxPoint hb ((1, e), s)) :=
    ⟨⟨fun θ => G (θ, 1), by fun_prop⟩, by simp [G, hs],
      by simp [G, hs]⟩
  let c : Path (boxPoint hb ((1, e), bandMiddle)) (boxPoint hb ((1, e), s)) :=
    ⟨⟨fun τ => G (0, τ), by fun_prop⟩, by simp [G, h0],
      by simp [G, hs]⟩
  refine ⟨l, fun θ => ⟨Circle.exp (2 * π * (θ : ℝ)), ?_⟩, ?_⟩
  · show G (θ, 1) = boxPoint hb ((Circle.exp (2 * π * (θ : ℝ)), e), s)
    simp [G, hs]
  have hsq : (l₀.trans c).Homotopic (c.trans l) := by
    refine Path.Homotopic.of_square G l₀ c c l (fun θ => ?_) (fun τ => ?_) (fun τ => rfl)
      fun θ => rfl
    · refine Subtype.ext ((hl₀ θ).trans ?_)
      show _ = β (_, _, ((boxHeight (((0 : I) : ℝ) * s) : Icc (-1 : ℝ) 1) : ℝ))
      rw [Set.Icc.coe_zero, zero_mul, h0]
    · show G (0, τ) = G (1, τ)
      simp [G]
  rw [← hX.natural _ _ c, ← hc₀, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  show fromPath (qmk l) = fromPath ((qmk c.symm).trans ((qmk l₀).trans (qmk c)))
  rw [← Path.Homotopic.Quotient.mk_trans l₀ c, Path.Homotopic.Quotient.eq.2 hsq,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- The two sides of the middle are joined off it, round the torus of one end. -/
theorem exists_path_sides (hb : IsSeifertBand X h β) (hXc : IsClosed X) {s s' : Icc (-1 : ℝ) 1}
    (hs : 0 < (s : ℝ)) (hs' : (s' : ℝ) < 0) :
    ∃ η : Path (boxPoint hb ((1, ⟨0, by norm_num⟩), s))
        (boxPoint hb ((1, ⟨0, by norm_num⟩), s')),
      ∀ t, η t ∈ hb.middleBand.surfaceᶜ := by
  obtain ⟨τ, hτc, hτi, hτr, hτ⟩ := hb.exists_chart 0 (.inl rfl)
  let u : I → ℝ := fun t => (1 - (t : ℝ)) * s + (t : ℝ) * ((s' : ℝ) + 6)
  have hfr : ∀ t, τ ((1 : Circle), Circle.exp (u t * (π / 3))) ∈ frontier X := fun t =>
    connectedComponentIn_subset _ _ (hτr ▸ mem_range_self _)
  have hper : Circle.exp (((s' : ℝ) + 6) * (π / 3)) = Circle.exp ((s' : ℝ) * (π / 3)) := by
    rw [show ((s' : ℝ) + 6) * (π / 3) = (s' : ℝ) * (π / 3) + 2 * π by ring, Circle.exp_add,
      Circle.exp_two_pi, mul_one]
  have h2 : ∀ s : Icc (-1 : ℝ) 1, (s : ℝ) ∈ Icc (-2 : ℝ) 2 := fun s =>
    ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  let η : Path (boxPoint hb ((1, ⟨0, by norm_num⟩), s))
      (boxPoint hb ((1, ⟨0, by norm_num⟩), s')) :=
    ⟨⟨fun t => ⟨τ (1, Circle.exp (u t * (π / 3))), hXc.frontier_subset (hfr t)⟩,
      (hτc.comp (continuous_const.prodMk (by fun_prop))).subtype_mk _⟩,
      Subtype.ext (by simpa [u, boxPoint] using hτ 1 s (h2 s)),
      Subtype.ext (by simpa [u, boxPoint, hper] using hτ 1 s' (h2 s'))⟩
  refine ⟨η, fun t ht => ?_⟩
  obtain ⟨⟨z, e⟩, hze⟩ := ht
  have hval : β (z, e, 0) = τ (1, Circle.exp (u t * (π / 3))) := congrArg Subtype.val hze
  have hbox : ∀ e' : Icc (0 : ℝ) 1, (z, (e' : ℝ), (0 : ℝ)) ∈ seifertBandBox 2 := fun e' =>
    ⟨mem_univ _, e'.2, by norm_num, by norm_num⟩
  rcases (hb.mem_frontier_iff _ (hbox e)).1 (hval ▸ hfr t) with he | he <;>
    simp only at he <;> rw [he] at hval
  · rw [← hτ z 0 (by norm_num), zero_mul, Circle.exp_zero] at hval
    have hexp := (Prod.ext_iff.1 (hτi hval)).2
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 hexp.symm
    have ht1 := t.2.1
    have ht2 := t.2.2
    have hu : u t ∈ Ioo (0 : ℝ) 6 := convex_Ioo 0 6 (x := (s : ℝ)) ⟨hs, by linarith [s.2.2]⟩
      (y := (s' : ℝ) + 6) ⟨by linarith [s'.2.1], by linarith⟩ (sub_nonneg.2 ht2) ht1
      (sub_add_cancel _ _)
    obtain ⟨hu0, hu6⟩ := hu
    have hm' : u t = 6 * (m : ℝ) :=
      mul_right_cancel₀ (div_ne_zero pi_ne_zero three_ne_zero) (by rw [hm]; ring)
    have hm0 : (0 : ℝ) < m := by linarith
    have hm1 : (m : ℝ) < 1 := by linarith
    norm_cast at hm0 hm1
    omega
  · refine hb.components_ne ?_
    obtain ⟨τ', -, -, hτr', hτ'⟩ := hb.exists_chart 1 (.inr rfl)
    rw [connectedComponentIn_eq (show β (z, 1, 0) ∈ connectedComponentIn (frontier X) (β (1, 0, 0))
      from hτr ▸ hval ▸ mem_range_self _)]
    exact (connectedComponentIn_eq (show β (z, 1, 0) ∈ connectedComponentIn (frontier X)
      (β (1, 1, 0)) from hτr' ▸ ⟨_, hτ' z 0 (by norm_num)⟩)).symm

/-- A loop off the middle is homotopic to one in the cut piece. -/
theorem exists_loop_seifertCut (hb : IsSeifertBand X h β) {x : X}
    (hx : x.1 ∈ seifertCut X β) (l : Path x x) (hl : ∀ t, l t ∈ hb.middleBand.surfaceᶜ) :
    ∃ l' : Path x x, (∀ t, (l' t).1 ∈ seifertCut X β) ∧ l.Homotopic l' := by
  classical
  set k := boxPoint hb
  have hk := hb.isEmbedding_boxPoint
  let e := hk.toHomeomorph.symm
  let W := hb.middleBand.surfaceᶜ
  have hne : ∀ (a : Circle × Icc (0 : ℝ) 1) (s : Icc (-1 : ℝ) 1), k (a, s) ∈ W → (s : ℝ) ≠ 0 :=
    fun a s hw h0 => hw ⟨a, congrArg k (Prod.ext rfl (Subtype.ext h0.symm))⟩
  let push : (Circle × Icc (0 : ℝ) 1) × Icc (-1 : ℝ) 1 → I → X := fun q t =>
    k (q.1, boxHeight ((q.2 : ℝ) * ((1 - (t : ℝ)) + t / |(q.2 : ℝ)|)))
  let F : W × I → X := fun z =>
    if hr : (z.1 : X) ∈ range k then push (e ⟨_, hr⟩) z.2 else z.1
  have hband : ∀ (z : W × I) q, k q = z.1 → F z = push q z.2 := fun z q hq => by
    have hr : (z.1 : X) ∈ range k := ⟨q, hq⟩
    simp only [F, dif_pos hr]
    rw [show e ⟨(z.1 : X), hr⟩ = q from hk.toHomeomorph.symm_apply_eq.2 (Subtype.ext hq.symm)]
  have hout : ∀ z : W × I, (z.1 : X).1 ∈ seifertCut X β → F z = z.1 := fun z hz => by
    by_cases hr : (z.1 : X) ∈ range k
    · obtain ⟨⟨a, s⟩, hq⟩ := hr
      have hs : |(s : ℝ)| = 1 := le_antisymm (abs_le.2 s.2) (not_lt.1 fun hlt => hz.2
        ⟨(a.1, a.2, s), ⟨mem_univ _, a.2.2, abs_lt.1 hlt⟩, congrArg Subtype.val hq⟩)
      rw [hband z _ hq, ← hq]
      simp only [push, hs, div_one, sub_add_cancel, mul_one, boxHeight]
      rw [projIcc_val]
    · exact dif_neg hr
  have hF : Continuous F := by
    have hcl : IsClosed {z : W × I | (z.1 : X) ∈ range k} :=
      (isCompact_range hk.continuous).isClosed.preimage (by fun_prop)
    have hcl' : IsClosed {z : W × I | (z.1 : X) ∉ k '' {q | |(q.2 : ℝ)| < 1}} :=
      hb.isOpen_image_boxPoint.isClosed_compl.preimage
        (continuous_subtype_val.comp continuous_fst)
    have hcov : {z : W × I | (z.1 : X) ∈ range k} ∪
        {z : W × I | (z.1 : X) ∉ k '' {q | |(q.2 : ℝ)| < 1}} = univ :=
      eq_univ_of_forall fun z => (em ((z.1 : X) ∈ k '' _)).elim
        (fun hz => .inl (image_subset_range _ _ hz)) .inr
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl hcl'
    · rw [continuousOn_iff_continuous_domRestrict]
      let q : {z : W × I | (z.1 : X) ∈ range k} → (Circle × Icc (0 : ℝ) 1) × Icc (-1 : ℝ) 1 :=
        fun z => e ⟨_, z.2⟩
      have hq : Continuous q := e.continuous.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _)
      have hkq : ∀ z, k (q z) = z.1.1 := fun z =>
        congrArg Subtype.val (e.symm_apply_apply ⟨_, z.2⟩)
      have hs : Continuous fun z => ((q z).2 : ℝ) :=
        continuous_subtype_val.comp (continuous_snd.comp hq)
      have ht : Continuous fun z : {z : W × I | (z.1 : X) ∈ range k} => ((z.1.2 : I) : ℝ) := by
        fun_prop
      have hw : Continuous fun z : {z : W × I | (z.1 : X) ∈ range k} =>
          ((q z).2 : ℝ) * ((1 - (z.1.2 : ℝ)) + (z.1.2 : ℝ) / |((q z).2 : ℝ)|) :=
        hs.mul ((continuous_const.sub ht).add (ht.div hs.abs
          fun z => abs_ne_zero.2 (hne (q z).1 _ (hkq z ▸ z.1.1.2))))
      refine (hk.continuous.comp (Continuous.prodMk (continuous_fst.comp hq)
        ((continuous_projIcc (h := (by norm_num : (-1 : ℝ) ≤ 1))).comp hw))).congr
        fun z => ?_
      exact (hband z.1 (q z) (hkq z)).symm
    · refine (continuous_subtype_val.comp continuous_fst).continuousOn.congr fun z hz => hout z ?_
      exact ⟨(z.1 : X).2, fun ⟨p, hp, he⟩ => hz ⟨((p.1, ⟨p.2.1, hp.2.1⟩),
        ⟨p.2.2, Ioo_subset_Icc_self hp.2.2⟩), abs_lt.2 hp.2.2, Subtype.ext he⟩⟩
  have h0 : ∀ z : W, F (z, 0) = z := fun z => by
    by_cases hr : (z : X) ∈ range k
    · obtain ⟨q, hq⟩ := hr
      rw [hband (z, 0) q hq, ← hq]
      simp [push, projIcc_val]
    · exact dif_neg hr
  have hxW : x ∈ W := hb.notMem_middle hx
  have h1 : ∀ z : W, (F (z, 1)).1 ∈ seifertCut X β := fun z => by
    by_cases hr : (z : X) ∈ range k
    · obtain ⟨⟨a, s⟩, hq⟩ := hr
      have hs := hne a s (hq ▸ z.2)
      rw [hband (z, 1) _ hq]
      refine ⟨(push (a, s) 1).2, fun ⟨p, hp, he⟩ => ?_⟩
      have hp' : (p.1, p.2.1, p.2.2) ∈ seifertBandBox 2 :=
        ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
      set w := boxHeight
        ((s : ℝ) * ((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) / |(s : ℝ)|)) with hw
      have := hb.injOn hp' (seifertBandBox_mono one_le_two ⟨mem_univ _, a.2.2, w.2⟩) he
      have hpw : p.2.2 = (w : ℝ) := congrArg (fun r : Circle × ℝ × ℝ => r.2.2) this
      have habs : |(s : ℝ) * ((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) / |(s : ℝ)|)| = 1 := by
        simp [abs_mul, mul_inv_cancel₀ (abs_ne_zero.2 hs)]
      have hlt := abs_lt.2 hp.2.2
      rw [hpw, hw, boxHeight, projIcc_of_mem _ (abs_le.1 habs.le), habs] at hlt
      exact lt_irrefl _ hlt
    · rw [show F (z, 1) = z from dif_neg hr]
      exact ⟨(z : X).2, fun ⟨p, hp, he⟩ => hr ⟨((p.1, ⟨p.2.1, hp.2.1⟩),
        ⟨p.2.2, Ioo_subset_Icc_self hp.2.2⟩), Subtype.ext he⟩⟩
  have hfix : ∀ (θ : I) (t : I), l θ = x → F (⟨l θ, hl θ⟩, t) = x := fun θ t hθ =>
    (congrArg (fun z : W => F (z, t)) (Subtype.ext hθ : (⟨l θ, hl θ⟩ : W) = ⟨x, hxW⟩)).trans
      (hout (⟨x, hxW⟩, t) hx)
  let l' : Path x x := ⟨⟨fun t => F (⟨l t, hl t⟩, 1), by fun_prop⟩,
    hfix 0 1 l.source, hfix 1 1 l.target⟩
  refine ⟨l', fun t => h1 _, ?_⟩
  have hsq := Path.Homotopic.of_square ⟨fun z => F (⟨l z.1, hl z.1⟩, z.2), by fun_prop⟩ l
    (Path.refl x) (Path.refl x) l' (fun s => (h0 ⟨l s, hl s⟩).symm)
    (fun t => (hfix 1 t l.target).symm) (fun t => (hfix 0 t l.source).symm) fun _ => rfl
  refine Path.Homotopic.Quotient.exact ?_
  simpa using Path.Homotopic.Quotient.eq.2 hsq

/-- At a point of the cut piece: a class with a power on the fibre is conjugate to the class of a
loop in the cut piece. -/
theorem exists_conj_loop {t : ℕ} (hX : IsSeifertLevel t X h) (hb : IsSeifertBand X h β)
    {x₀ : X} (hx₀ : x₀.1 ∈ seifertCut X β) {k : ℕ} (hk : 0 < k) {a : FundamentalGroup X x₀}
    (ha : a ^ k ∈ Subgroup.zpowers (h x₀)) :
    ∃ (c : FundamentalGroup X x₀) (l : Path x₀ x₀), (∀ s, (l s).1 ∈ seifertCut X β) ∧
      a = c * fromPath (qmk l) * c⁻¹ := by
  have hman := hX.isManifold.toOther
  let _ : ChartedSpace (EuclideanHalfSpace 3) X := hman.atlas
  have := hman.locallyPathConnectedSpace
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hX.isConnected
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ y : X, ∃ N ∈ 𝓝 y, ∀ (b : X) (l : Path b b), range l ⊆ N →
      l.Homotopic (Path.refl b) := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3)
  have hXc : IsClosed X := hX.polyhedron.isCompact.isClosed
  set C := hb.middleBand
  have hxW : x₀ ∈ C.surfaceᶜ := hb.notMem_middle hx₀
  have : PathConnectedSpace (Circle × Icc (0 : ℝ) 1) := by
    have : PathConnectedSpace (Icc (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc 0 1).isPathConnected ⟨0, by norm_num⟩)
    infer_instance
  set o : Circle × Icc (0 : ℝ) 1 := (1, ⟨0, by norm_num⟩)
  -- the vertices are the translates of the two sides of one edge
  have hs₀ : boxPoint hb (o, bandMiddle) ∈ C.surface := ⟨o, rfl⟩
  have hpos : ∀ r : ℝ, C.collar (⟨_, hs₀⟩, r) = boxPoint hb (o, openLevel r) :=
    fun r => TwoSidedCut.collar_ofBand _ _ hs₀ r
  have hE : ∀ e : Piece x₀ C.surface, ∃ g : FundamentalGroup X x₀,
      g • Piece.of hs₀ (qmk (PathConnectedSpace.somePath x₀ _)) = e := fun e => by
    obtain ⟨y, ⟨b, rfl⟩, q, rfl⟩ := e.exists_of
    obtain ⟨η⟩ : Joined o b := PathConnectedSpace.joined o b
    exact exists_smul_eq_of_path _ _ ((η.map (f := fun d => boxPoint hb (d, bandMiddle))
      (hb.isEmbedding_boxPoint.continuous.comp (by fun_prop)))) fun t => ⟨η t, rfl⟩
  set e₀ : Piece x₀ C.surface := Piece.of hs₀ (qmk (PathConnectedSpace.somePath x₀ _))
  have hoff : ∀ {r : ℝ}, r ≠ 0 → ∀ z, boxPoint hb ((z, o.2), openLevel r) ∈ C.surfaceᶜ :=
    fun hr z => TwoSidedCut.band_notMem_surface _ _ (openLevel_ne_middle hr)
  -- the fibre fixes both sides
  have hfix : ∀ {r : ℝ} (hr : r ≠ 0), h x₀ • C.side hr e₀ = C.side hr e₀ := fun {r} hr => by
    obtain ⟨l, hl, hlc⟩ := hb.exists_loop_side hX.isFibreClass (openLevel r)
    have hW : ∀ θ, l θ ∈ C.surfaceᶜ := fun θ => by
      obtain ⟨z, hz⟩ := hl θ
      exact hz ▸ hoff hr z
    have key : ∀ y, y = boxPoint hb (o, openLevel r) → ∀ (hy : y ∈ C.surfaceᶜ)
        (p : Path.Homotopic.Quotient x₀ y), h x₀ • Piece.of hy p = Piece.of hy p := by
      rintro _ rfl hy p
      exact hX.isFibreClass.smul_of hy l hW hlc p
    rw [C.side_of]
    exact key _ (hpos r) _ _
  have hone := one_ne_zero (α := ℝ)
  -- the two sides are translates
  obtain ⟨g₁, hg₁⟩ : ∃ g : FundamentalGroup X x₀, g • C.plus e₀ = C.minus e₀ := by
    obtain ⟨η, hη⟩ := hb.exists_path_sides hXc (s := openLevel 1) (s' := openLevel (-1))
      (by simp [openLevel, orderIsoIooNegOneOne, Set.codRestrict])
      (by simp [openLevel, orderIsoIooNegOneOne, Set.codRestrict, neg_div])
    rw [TwoSidedCut.minus, TwoSidedCut.plus, C.side_of, C.side_of]
    exact exists_smul_eq_of_path _ _ (η.cast (hpos 1) (hpos (-1))) hη
  have hall : ∀ v : Piece x₀ C.surfaceᶜ, ∃ g : FundamentalGroup X x₀, g • C.plus e₀ = v :=
      fun v => by
    obtain ⟨w, hw⟩ : ∃ w, (C.graph x₀).Adj v w := by
      obtain ⟨u, hu⟩ : ∃ u, v ≠ u := by
        by_cases hv : v = C.plus e₀
        · exact ⟨C.minus e₀, fun h' => C.minus_ne_plus_self hloc e₀ (h'.symm.trans hv)⟩
        · exact ⟨_, hv⟩
      obtain ⟨p⟩ := (C.isTree_graph hloc).connected.preconnected v u
      exact ⟨_, p.adj_snd fun hn => hu hn.eq⟩
    rcases (C.graph_adj_iff hloc).1 hw with ⟨e, he, -⟩ | ⟨e, -, he⟩ <;> obtain ⟨g, rfl⟩ := hE e
    · exact ⟨g * g₁, by rw [mul_smul, hg₁, ← C.minus_smul, he]⟩
    · exact ⟨g, by rw [← C.plus_smul, he]⟩
  -- the fibre is central, so it fixes every vertex
  have hcen : ∀ g : FundamentalGroup X x₀, g * h x₀ = h x₀ * g := fun g => by
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath g)
    have hn := hX.isFibreClass.natural x₀ x₀ l
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, hl, MulAut.conj_apply] at hn
    exact mul_inv_eq_iff_eq_mul.1 hn
  have hhfix : ∀ v : Piece x₀ C.surfaceᶜ, h x₀ • v = v := fun v => by
    obtain ⟨g, rfl⟩ := hall v
    rw [← mul_smul, ← hcen g, mul_smul, hfix hone]
  set v₀ : Piece x₀ C.surfaceᶜ := Piece.of hxW (qmk (Path.refl x₀))
  have hk₀ : a ^ k • v₀ = v₀ := MulAction.mem_stabilizer_iff.1
    ((Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 (hhfix v₀))) ha)
  obtain ⟨w, hw⟩ := exists_fixed_of_pow_fixed (C.isTree_graph hloc) C.preservesAdj
    (C.noInversion hloc) hk hk₀
  obtain ⟨g, rfl⟩ := hall w
  obtain ⟨g₀, hg₀⟩ := hall v₀
  have hu : ((g * g₀⁻¹)⁻¹ * a * (g * g₀⁻¹)) • v₀ = v₀ := by
    have : C.plus e₀ = g₀⁻¹ • v₀ := by rw [← hg₀, inv_smul_smul]
    rw [this, ← mul_smul g, ← mul_smul] at hw
    rw [mul_assoc, mul_smul, mul_smul a, ← mul_smul a, hw, inv_smul_smul]
  obtain ⟨b, hb'⟩ := (Piece.smul_mk_eq_iff _ hxW (Path.refl x₀)).1 hu
  obtain ⟨lW, rfl⟩ : ∃ lW : Path (⟨x₀, hxW⟩ : ↥C.surfaceᶜ) ⟨x₀, hxW⟩, fromPath (qmk lW) = b :=
    Path.Homotopic.Quotient.mk_surjective (toPath b)
  obtain ⟨l', hl', hll⟩ := hb.exists_loop_seifertCut hx₀ (lW.map continuous_subtype_val)
    fun t => (lW t).2
  refine ⟨g * g₀⁻¹, l', hl', ?_⟩
  have hmap : fromPath (qmk l') = (g * g₀⁻¹)⁻¹ * a * (g * g₀⁻¹) := by
    rw [← hb', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      show qmk l' = qmk (lW.map continuous_subtype_val) from Path.Homotopic.Quotient.eq.2 hll.symm]
    refine ((fundamentalGroupMulEquivOfPath (Path.refl x₀)).symm_apply_eq.2 ?_).symm
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).symm
  rw [hmap]
  group

/-- **A class with a power on the fibre is conjugate into the cut piece.** -/
theorem exists_conj_of_pow_mem {t : ℕ} (hX : IsSeifertLevel t X h) (hb : IsSeifertBand X h β)
    (x : seifertCut X β) {k : ℕ} (hk : 0 < k)
    (a : FundamentalGroup X ⟨x.1, x.2.1⟩) (ha : a ^ k ∈ Subgroup.zpowers (h ⟨x.1, x.2.1⟩)) :
    ∃ (c : FundamentalGroup X ⟨x.1, x.2.1⟩) (a₁ : FundamentalGroup (seifertCut X β) x),
      a = c * FundamentalGroup.map
        (⟨inclusion (sdiff_subset : seifertCut X β ⊆ X), continuous_inclusion _⟩ :
          C(seifertCut X β, X)) x a₁ * c⁻¹ := by
  obtain ⟨c, l, hl, he⟩ := hb.exists_conj_loop hX (x₀ := ⟨x.1, x.2.1⟩) x.2 hk ha
  let l₁ : Path x x := ⟨⟨fun s => ⟨(l s).1, hl s⟩,
      (continuous_subtype_val.comp l.continuous).subtype_mk _⟩,
    Subtype.ext (Subtype.ext_iff.1 l.source :), Subtype.ext (Subtype.ext_iff.1 l.target :)⟩
  exact ⟨c, fromPath (qmk l₁), he⟩

end IsSeifertBand

end LowDimensionalTopology.Tower
