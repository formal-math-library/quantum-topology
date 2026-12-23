/-
Ribbon diagrams over a surface put together from pieces of ribbons joined end to end.
-/
import Canon.Lemmas.Checks.SkeinCategory.PieceGraph
import Canon.Lemmas.Checks.SkeinCategory.StraightEnds

/-!
# Diagrams over a surface from pieces of ribbons

A ribbon diagram over a surface may be given by coupons and pieces of ribbons, some of whose bases
are joined in pairs so that the pieces fit together smoothly. The chains of pieces are the ribbons
of a diagram, whose figure consists of the points of the pieces and of the coupons. Over the square
this is `RibbonGraphB.Assembly`.

## Main definitions

* `Checks.SkeinCategory.SurfacePieces`: coupons and pieces of ribbons over a surface, joined end to
  end.

## Main statements

* `Checks.SkeinCategory.SurfacePieces.exists_diagram`: they form a diagram.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace Checks.SkeinCategory

open RibbonGraphB RibbonGraphB.Chain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {U : Opens M}

/-- Coupons `c : K` and pieces of ribbons `p : P` over the surface `U`, with bottom `A` and top
`D`. The joined bases of the pieces fit together smoothly, other bases are attached to the coupons,
and the remaining ones lie at the heights `0` and `1` at the points of `A` and `D`. Otherwise the
pieces and coupons satisfy the conditions of a ribbon diagram. -/
structure SurfacePieces (A D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (P K : Type)
    extends PieceGraph C P K where
  /-- The core curves of the pieces. -/
  curve : P → ℝ → M × ℝ
  /-- The framings of the pieces. -/
  frame : P → ℝ → ℝ × ℝ × ℝ
  /-- The squares of the coupons. -/
  plaque : K → ℝ × ℝ → M × ℝ
  smooth : ∀ p, IsSmoothRibbon (curve p) (frame p)
  plaque_contMDiff : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q => (plaque c q).1) ∧
    ContDiff ℝ ∞ fun q => (plaque c q).2
  fits : ∀ z, J.mate z ≠ z → ∀ᶠ t in 𝓝 (0 : ℝ),
    curve z.1 (fromEnd z.2 t) = curve (J.mate z).1 (fromEnd (J.mate z).2 (-t)) ∧
      frame z.1 (fromEnd z.2 t) = frame (J.mate z).1 (fromEnd (J.mate z).2 (-t))
  independent : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![spaceDeriv (curve p) s 1, frame p s]
  curve_injective : ∀ p p' s s', s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
    curve p s = curve p' s' → (p = p' ∧ s = s') ∨
      ∃ e e', s = level e ∧ s' = level e' ∧ J.mate (p, e) = (p', e') ∧ (p, e) ≠ (p', e')
  plaque_upward : ∀ c, ∀ q ∈ unitSquare, 0 < (spaceDeriv (plaque c) q (0, 1)).2.2
  plaque_immersion : ∀ c, ∀ q ∈ unitSquare, Function.Injective (spaceDeriv (plaque c) q)
  plaque_injective : ∀ c c' q q', q ∈ unitSquare → q' ∈ unitSquare →
    plaque c q = plaque c' q' → c = c' ∧ q = q'
  plaque_mem : ∀ c, ∀ q ∈ unitSquare, (plaque c q).1 ∈ U ∧ (plaque c q).2 ∈ Ioo (0 : ℝ) 1
  curve_plaque : ∀ p c s q, s ∈ Icc (0 : ℝ) 1 → q ∈ unitSquare → curve p s = plaque c q →
    ∃ e top, (p, e) ∈ legs c top ∧ s = level e ∧ q.2 = level top
  legs_attached : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
    List.Forall₂ (fun z x => IsSurfaceLegAt (curve z.1) (frame z.1) (plaque c) z.2 top x)
      (legs c top) xs
  curve_mem : ∀ p s, s ∈ Icc (0 : ℝ) 1 →
    (∀ e, J.mate (p, e) = (p, e) → (∀ c top, (p, e) ∉ legs c top) → s ≠ level e) →
      (curve p s).1 ∈ U ∧ (curve p s).2 ∈ Ioo (0 : ℝ) 1
  outer_end : ∀ z, J.mate z = z → (∀ c top, z ∉ legs c top) →
    ∃ top, ∃ a ∈ (if top then D else A).pts, col z.1 = a.2.1 ∧
      a.2.2 = ((z.2 == dir z.1) == top) ∧
        IsSurfaceVerticalEnd (curve z.1) (frame z.1) z.2 top a.1
  boundary_covered : ∀ top, ∀ a ∈ (if top then D else A).pts, ∃ z, J.mate z = z ∧
    (∀ c top, z ∉ legs c top) ∧ curve z.1 (level z.2) = (a.1.proj, level top)

namespace SurfacePieces

variable {A D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {P K : Type} [Finite P]
  (T : SurfacePieces A D P K)

/-- The pieces with their framings. -/
def path (p : P) (s : ℝ) : (M × ℝ) × ℝ × ℝ × ℝ :=
  (T.curve p s, T.frame p s)

/-- The pieces with their framings fit together at the joined bases. -/
theorem fits_path : T.J.Fits T.path :=
  fits_of_ends fun z hz => (T.fits z hz).mono fun _ ht => Prod.ext ht.1 ht.2

/-- The core curve of a ribbon: the curves of the pieces of its chain, one after the other. -/
def strand (r : Fin (Nat.card T.J.Chain)) (s : ℝ) : M × ℝ :=
  (T.J.merged T.path (T.chain r) s).1

/-- The framing of a ribbon: the framings of the pieces of its chain, one after the other. -/
def framing (r : Fin (Nat.card T.J.Chain)) (s : ℝ) : ℝ × ℝ × ℝ :=
  (T.J.merged T.path (T.chain r) s).2

/-- The ribbons with their framings are smooth. -/
theorem isSmoothRibbon (r : Fin (Nat.card T.J.Chain)) :
    IsSmoothRibbon (T.strand r) (T.framing r) := by
  refine .of_eventually fun s₀ => ?_
  set m := ⌊(T.J.len (T.chain r) : ℝ) * s₀⌋ with hm
  set x := T.J.piece (T.chain r) (T.J.ind (T.chain r) m) with hx
  have hφ : ContDiff ℝ ∞ fun s : ℝ => if x.2 then
      1 - ((T.J.len (T.chain r) : ℝ) * s - T.J.off (T.chain r) m)
      else (T.J.len (T.chain r) : ℝ) * s - T.J.off (T.chain r) m := by
    split_ifs <;> fun_prop
  exact ⟨_, _, (T.smooth x.1).comp hφ, (T.fits_path.merged_eventually_eq (T.chain r) s₀).mono
    fun s hs => ⟨congrArg Prod.fst hs, congrArg Prod.snd hs⟩⟩

/-- The `j`-th piece of a chain of `L` pieces is run through on `[j / L, (j + 1) / L]`, at `L` times
its speed. -/
theorem strand_apply (r : Fin (Nat.card T.J.Chain)) {j : ℕ} (hj : j < T.J.len (T.chain r)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    T.strand r ((j + u) / (T.J.len (T.chain r) : ℝ)) = T.curve (T.J.piece (T.chain r) j).1
        (if (T.J.piece (T.chain r) j).2 then 1 - u else u) ∧
      T.framing r ((j + u) / (T.J.len (T.chain r) : ℝ)) = T.frame (T.J.piece (T.chain r) j).1
        (if (T.J.piece (T.chain r) j).2 then 1 - u else u) ∧
      spaceDeriv (T.strand r) ((j + u) / (T.J.len (T.chain r) : ℝ)) 1 =
        ((T.J.len (T.chain r) : ℝ) * (if (T.J.piece (T.chain r) j).2 then -1 else 1)) •
          spaceDeriv (T.curve (T.J.piece (T.chain r) j).1)
            (if (T.J.piece (T.chain r) j).2 then 1 - u else u) 1 := by
  have h1 := T.fits_path.merged_apply (T.chain r) hj hu
  refine ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, ?_⟩
  set x := T.J.piece (T.chain r) j with hx
  have hL : (T.J.len (T.chain r) : ℝ) ≠ 0 := by exact_mod_cast (T.J.len_pos (T.chain r)).ne'
  have h2 : HasDerivAt (fun s : ℝ => if x.2 then 1 - ((T.J.len (T.chain r) : ℝ) * s - j)
      else (T.J.len (T.chain r) : ℝ) * s - j)
      ((T.J.len (T.chain r) : ℝ) * (if x.2 then -1 else 1))
      ((j + u) / (T.J.len (T.chain r) : ℝ)) := by
    have h3 := ((hasDerivAt_id ((j + u) / (T.J.len (T.chain r) : ℝ))).const_mul
      (T.J.len (T.chain r) : ℝ)).sub_const (j : ℝ)
    cases x.2
    · simpa using h3
    · simpa using h3.const_sub 1
  have h4 : (T.J.len (T.chain r) : ℝ) * ((j + u) / (T.J.len (T.chain r) : ℝ)) - j = u := by
    rw [mul_div_cancel₀ _ hL, add_sub_cancel_left]
  have h5 := (T.smooth x.1).spaceDeriv_comp h2
  rw [h4] at h5
  exact (spaceDeriv_congr ((T.fits_path.merged_eventually_eq_piece (T.chain r) hj hu).mono
    fun s hs => congrArg Prod.fst hs) 1).trans h5

/-- Every point of a ribbon lies on a piece of its chain. -/
theorem exists_local (r : Fin (Nat.card T.J.Chain)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ j < T.J.len (T.chain r), ∃ u ∈ Icc (0 : ℝ) 1, s = (j + u) / (T.J.len (T.chain r) : ℝ) ∧
      T.strand r s = T.curve (T.J.piece (T.chain r) j).1
        (if (T.J.piece (T.chain r) j).2 then 1 - u else u) := by
  obtain ⟨j, hj, u, hu, rfl⟩ := T.J.exists_eq_add_div (T.chain r) hs
  exact ⟨j, hj, u, hu, rfl, (T.strand_apply r hj hu).1⟩

/-! ### The ribbons at the unmatched bases -/

/-- Near an unmatched base of a piece, the ribbon runs along the piece, with the same framing. -/
theorem strand_eventually_eq {z : P × Bool} (hz : T.J.mate z = z) :
    ∀ᶠ s in 𝓝 (level (T.endMap z).2),
      T.strand (T.endMap z).1 s = T.curve z.1 (T.endPar z s) ∧
        T.framing (T.endMap z).1 s = T.frame z.1 (T.endPar z s) := by
  have hc : T.chain (T.endMap z).1 = T.J.chainOf z := T.chain_idx _
  filter_upwards [T.merged_eventually_eq_endPar T.fits_path hz] with s hs
  unfold strand framing
  rw [hc, hs]
  exact ⟨rfl, rfl⟩

/-- At an unmatched base the ribbon and the piece have the same end point and the same framing
vector. -/
theorem strand_endMap {z : P × Bool} (hz : T.J.mate z = z) :
    T.strand (T.endMap z).1 (level (T.endMap z).2) = T.curve z.1 (level z.2) ∧
      T.framing (T.endMap z).1 (level (T.endMap z).2) = T.frame z.1 (level z.2) := by
  have h := (T.strand_eventually_eq hz).self_of_nhds
  rwa [T.endPar_level] at h

/-- At an unmatched base the velocity of the ribbon is that of the piece times the number of pieces
of the chain, up to a sign. -/
theorem spaceDeriv_strand_endMap {z : P × Bool} (hz : T.J.mate z = z) :
    spaceDeriv (T.strand (T.endMap z).1) (level (T.endMap z).2) 1 =
      (outward z.2 * ((T.J.len (T.J.chainOf z) : ℝ) * outward (T.endMap z).2)) •
        spaceDeriv (T.curve z.1) (level z.2) 1 := by
  rw [spaceDeriv_congr ((T.strand_eventually_eq hz).mono fun s hs => hs.1) 1,
    (T.smooth z.1).spaceDeriv_comp (T.hasDerivAt_endPar z _), T.endPar_level]

/-- If a piece ends vertically at an unmatched base, so does the ribbon. -/
theorem isSurfaceVerticalEnd_endMap {z : P × Bool} (hz : T.J.mate z = z) {top : Bool}
    {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M}
    (h : IsSurfaceVerticalEnd (T.curve z.1) (T.frame z.1) z.2 top ξ) :
    IsSurfaceVerticalEnd (T.strand (T.endMap z).1) (T.framing (T.endMap z).1) (T.endMap z).2
      top ξ := by
  refine ⟨by rw [(T.strand_endMap hz).1, h.1], by rw [(T.strand_endMap hz).2, h.2.1], ?_⟩
  have ht : Tendsto (T.endPar z) (𝓝[Icc (0 : ℝ) 1] (level (T.endMap z).2))
      (𝓝[Icc (0 : ℝ) 1] (level z.2)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, T.eventually_endPar_mem z⟩
    have := ((T.continuous_endPar z).continuousAt (x := level (T.endMap z).2)).tendsto
    rw [T.endPar_level] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually h.2.2,
    (T.strand_eventually_eq hz).filter_mono nhdsWithin_le_nhds] with s hs hs'
  rw [hs'.1, hs'.2, (T.strand_endMap hz).2]
  exact hs

/-- If a piece is attached to a square by an unmatched base, so is the ribbon. -/
theorem isSurfaceLegAt_endMap {z : P × Bool} (hz : T.J.mate z = z) {κ : ℝ × ℝ → M × ℝ}
    {top : Bool} {x : ℝ} (h : IsSurfaceLegAt (T.curve z.1) (T.frame z.1) κ z.2 top x) :
    IsSurfaceLegAt (T.strand (T.endMap z).1) (T.framing (T.endMap z).1) κ (T.endMap z).2
      top x := by
  have hL : (0 : ℝ) < (T.J.len (T.J.chainOf z) : ℝ) := by exact_mod_cast T.J.len_pos _
  obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := h
  refine ⟨by rw [(T.strand_endMap hz).1, h1], ⟨(T.J.len (T.J.chainOf z) : ℝ) * a,
    (T.J.len (T.J.chainOf z) : ℝ) * b, mul_pos hL hb, ?_⟩,
    by rw [(T.strand_endMap hz).2]; exact h3⟩
  rw [T.spaceDeriv_strand_endMap hz, smul_smul]
  have e1 : -outward (T.endMap z).2 *
      (outward z.2 * ((T.J.len (T.J.chainOf z) : ℝ) * outward (T.endMap z).2)) =
      (T.J.len (T.J.chainOf z) : ℝ) * -outward z.2 := by
    linear_combination (-(outward z.2 * (T.J.len (T.J.chainOf z) : ℝ))) *
      outward_mul_self (T.endMap z).2
  rw [e1, mul_smul, h2, smul_add, smul_smul, smul_smul, mul_assoc]

/-! ### The diagram -/

variable [Finite K]

/-- The ribbons are disjoint and have no double points, except that the two ends of an annulus may
agree. -/
theorem strand_injective (r r' : Fin (Nat.card T.J.Chain)) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : T.strand r s = T.strand r' s') :
    r = r' ∧ (s = s' ∨ T.graph.annular r = true ∧ |s - s'| = 1) := by
  obtain ⟨j, hj, u, hu, rfl, hst⟩ := T.exists_local r hs
  obtain ⟨j', hj', u', hu', rfl, hst'⟩ := T.exists_local r' hs'
  rw [hst, hst'] at h
  have chain_inj : ∀ {a b : Fin (Nat.card T.J.Chain)}, T.chain a = T.chain b → a = b :=
    fun hab => by simpa using congrArg T.idx hab
  have param : ∀ {b : Bool} {u v : ℝ}, (if b then 1 - u else u) = (if b then 1 - v else v) →
      u = v := by
    intro b u v huv
    cases b
    · simpa using huv
    · simpa using huv
  rcases T.curve_injective _ _ _ _ (ite_sub_mem_Icc _ hu) (ite_sub_mem_Icc _ hu') h with
    ⟨hp, hw⟩ | ⟨e, e', hw, hw', hm, hne⟩
  · obtain rfl : r = r' := chain_inj (T.J.eq_of_piece_fst_eq hp)
    obtain rfl : j = j' := T.J.piece_fst_injective _ hj hj' hp
    exact ⟨rfl, Or.inl (by rw [param hw])⟩
  · obtain ⟨i, hi, v, hp', hv, hpos⟩ := T.exists_piece_of_mate (T.chain r) hj hw hm hne
    obtain rfl : r = r' := chain_inj (T.J.eq_of_piece_fst_eq hp')
    obtain rfl : i = j' := T.J.piece_fst_injective _ hi hj' hp'
    obtain rfl : v = u' := param (hv.trans hw'.symm)
    exact ⟨rfl, hpos.imp_right fun h => ⟨(T.annular_iff r).2 h.1, h.2⟩⟩

/-- The points of the ribbons, with their tangent and framing directions and their colours, are
those of the pieces. -/
theorem mem_ribbon_iff (w : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      w = (T.strand r s, (a * outward (T.graph.dir r)) • spaceDeriv (T.strand r) s 1,
        b • T.framing r s + c • spaceDeriv (T.strand r) s 1, T.ribbonCol r)) ↔
    ∃ p, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      w = (T.curve p s, (a * outward (T.dir p)) • spaceDeriv (T.curve p) s 1,
        b • T.frame p s + c • spaceDeriv (T.curve p) s 1, T.col p) := by
  have fibre : ∀ (r : Fin (Nat.card T.J.Chain)) {j : ℕ}, j < T.J.len (T.chain r) →
      ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → ((∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        w = (T.strand r ((j + u) / (T.J.len (T.chain r) : ℝ)), (a * outward (T.graph.dir r)) •
          spaceDeriv (T.strand r) ((j + u) / (T.J.len (T.chain r) : ℝ)) 1,
          b • T.framing r ((j + u) / (T.J.len (T.chain r) : ℝ)) +
            c • spaceDeriv (T.strand r) ((j + u) / (T.J.len (T.chain r) : ℝ)) 1, T.ribbonCol r)) ↔
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        w = (T.curve (T.J.piece (T.chain r) j).1
            (if (T.J.piece (T.chain r) j).2 then 1 - u else u),
          (a * outward (T.dir (T.J.piece (T.chain r) j).1)) •
            spaceDeriv (T.curve (T.J.piece (T.chain r) j).1)
              (if (T.J.piece (T.chain r) j).2 then 1 - u else u) 1,
          b • T.frame (T.J.piece (T.chain r) j).1
              (if (T.J.piece (T.chain r) j).2 then 1 - u else u) +
            c • spaceDeriv (T.curve (T.J.piece (T.chain r) j).1)
              (if (T.J.piece (T.chain r) j).2 then 1 - u else u) 1,
          T.col (T.J.piece (T.chain r) j).1)) := by
    intro r j hj u hu
    obtain ⟨h1, h2, h3⟩ := T.strand_apply r hj hu
    have hL : (0 : ℝ) < (T.J.len (T.chain r) : ℝ) := by exact_mod_cast T.J.len_pos (T.chain r)
    have hσ : (T.J.len (T.chain r) : ℝ) * (if (T.J.piece (T.chain r) j).2 then -1 else 1) ≠ 0 :=
      mul_ne_zero hL.ne' (by split_ifs <;> norm_num)
    have hdir : outward (T.graph.dir r) * (if (T.J.piece (T.chain r) j).2 then -1 else 1) =
        outward (T.dir (T.J.piece (T.chain r) j).1) := by
      show outward (T.fwd (T.J.start (T.chain r))) * _ = _
      rw [← T.fwd_piece _ hj]
      unfold PieceGraph.fwd
      cases (T.J.piece (T.chain r) j).2 <;> cases T.dir (T.J.piece (T.chain r) j).1 <;>
        simp [outward]
    have e : ∀ a : ℝ, a * outward (T.graph.dir r) *
        ((T.J.len (T.chain r) : ℝ) * (if (T.J.piece (T.chain r) j).2 then -1 else 1)) =
          a * (T.J.len (T.chain r) : ℝ) * outward (T.dir (T.J.piece (T.chain r) j).1) :=
      fun a => by rw [← hdir]; ring
    rw [h1, h2, h3, show T.ribbonCol r = _ from (T.col_piece _ j).symm]
    constructor
    · rintro ⟨a, ha, b, hb, c, rfl⟩
      exact ⟨a * (T.J.len (T.chain r) : ℝ), mul_pos ha hL, b, hb,
        c * ((T.J.len (T.chain r) : ℝ) * (if (T.J.piece (T.chain r) j).2 then -1 else 1)),
        by rw [smul_smul, smul_smul, e]⟩
    · rintro ⟨a, ha, b, hb, c, rfl⟩
      exact ⟨a / (T.J.len (T.chain r) : ℝ), div_pos ha hL, b, hb,
        c / ((T.J.len (T.chain r) : ℝ) * (if (T.J.piece (T.chain r) j).2 then -1 else 1)),
        by rw [smul_smul, smul_smul, e, div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hσ]⟩
  constructor
  · rintro ⟨r, s, hs, hw⟩
    obtain ⟨j, hj, u, hu, rfl, -⟩ := T.exists_local r hs
    exact ⟨_, _, ite_sub_mem_Icc _ hu, (fibre r hj hu).1 hw⟩
  · rintro ⟨p, s, hs, hw⟩
    obtain ⟨R, j, hj, rfl⟩ := T.J.exists_piece_fst p
    obtain ⟨r, rfl⟩ : ∃ r, T.chain r = R := ⟨T.idx R, T.chain_idx R⟩
    have hu := ite_sub_mem_Icc (T.J.piece (T.chain r) j).2 hs
    have hus : (if (T.J.piece (T.chain r) j).2 then
        1 - (if (T.J.piece (T.chain r) j).2 then 1 - s else s)
        else (if (T.J.piece (T.chain r) j).2 then 1 - s else s)) = s := by
      cases (T.J.piece (T.chain r) j).2 <;> simp
    have h := (fibre r hj hu).2
    rw [hus] at h
    have hL : (0 : ℝ) < (T.J.len (T.chain r) : ℝ) := by exact_mod_cast T.J.len_pos (T.chain r)
    refine ⟨r, _, ⟨div_nonneg (add_nonneg (Nat.cast_nonneg j) hu.1) hL.le,
      (div_le_one hL).2 ?_⟩, h hw⟩
    have : (j : ℝ) + 1 ≤ (T.J.len (T.chain r) : ℝ) := by exact_mod_cast hj
    linarith [hu.2]

open FurtherNotions in
variable [IsOrientedAtlas M] in
/-- **Pieces form a diagram.** The chains of pieces are the ribbons of a diagram. Its figure
consists of the points of the pieces, with their tangent and framing directions and their colours,
and of the coupons. -/
theorem exists_diagram : ∃ H : SurfaceDiagram U A D,
    H.data = ⟨T.graph, T.colouring, T.strand, T.framing,
      fun c => T.plaque ((Finite.equivFin K).symm c)⟩ ∧ H.figure =
    ({w | ∃ p, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        w = (T.curve p s, (a * outward (T.dir p)) • spaceDeriv (T.curve p) s 1,
          b • T.frame p s + c • spaceDeriv (T.curve p) s 1, T.col p)},
      range fun κ => (unitSquare.domRestrict (T.plaque κ), T.arrow κ)) := by
  refine ⟨{
    graph := T.graph
    colouring := T.colouring
    strand := T.strand
    framing := T.framing
    plaque := fun c => T.plaque ((Finite.equivFin K).symm c)
    boundary_covered := fun top a ha => by
      obtain ⟨z, hz, hlegs, hpt⟩ := T.boundary_covered top a ha
      exact ⟨T.endMap z, T.isFree_endMap ⟨hz, hlegs⟩, by rw [(T.strand_endMap hz).1, hpt]⟩
    plaque_upward := fun _ q hq => T.plaque_upward _ q hq
    strand_contMDiff := fun r => (T.isSmoothRibbon r).strand
    framing_contMDiff := fun r => (T.isSmoothRibbon r).framing
    plaque_contMDiff := fun _ => T.plaque_contMDiff _
    framing_independent := fun r s hs => by
      obtain ⟨j, hj, u, hu, rfl, -⟩ := T.exists_local r hs
      obtain ⟨-, hfr, hd⟩ := T.strand_apply r hj hu
      have hL : (T.J.len (T.chain r) : ℝ) ≠ 0 := by
        exact_mod_cast (T.J.len_pos (T.chain r)).ne'
      rw [hfr, hd]
      refine Diagram.Reparam.linearIndependent_smul_left
        (T.independent _ _ (ite_sub_mem_Icc _ hu)) (mul_ne_zero hL ?_)
      split_ifs <;> norm_num
    plaque_immersion := fun _ q hq => T.plaque_immersion _ q hq
    annular_periodic := fun r hr => by
      have h := fun s => Matching.merged_add_one (γ := T.path) ((T.annular_iff r).1 hr) s
      exact ⟨fun s => congrArg Prod.fst (h s), fun s => congrArg Prod.snd (h s)⟩
    strand_injective := fun r r' _ _ hs hs' h => T.strand_injective r r' hs hs' h
    plaque_injective := fun _ _ _ _ hq hq' h =>
      (T.plaque_injective _ _ _ _ hq hq' h).imp_left fun h => (Finite.equivFin K).symm.injective h
    strand_plaque := fun r c s q hs hq h => by
      obtain ⟨j, hj, u, hu, rfl, hst⟩ := T.exists_local r hs
      rw [hst] at h
      obtain ⟨e', top, hmem, hw, hq2⟩ := T.curve_plaque _ _ _ _ (ite_sub_mem_Icc _ hu) hq h
      obtain ⟨e, he, hpos⟩ := T.endMap_of_param r hj (T.legs_unmatched _ _ _ hmem) hw
      exact ⟨e, top, he ▸ List.mem_map_of_mem hmem, hpos, hq2⟩
    legs_attached := fun c top => by
      obtain ⟨xs, h1, h2, h3⟩ := T.legs_attached ((Finite.equivFin K).symm c) top
      refine ⟨xs, h1, h2, List.forall₂_map_left_iff.2 ?_⟩
      rw [List.forall₂_iff_zip] at h3 ⊢
      exact ⟨h3.1, fun hzx => T.isSurfaceLegAt_endMap
        (T.legs_unmatched _ _ _ (List.of_mem_zip hzx).1) (h3.2 hzx)⟩
    strand_mem := fun r s hs h => by
      obtain ⟨j, hj, u, hu, rfl, hst⟩ := T.exists_local r hs
      rw [hst]
      refine T.curve_mem _ _ (ite_sub_mem_Icc _ hu) fun e' hz hlegs hw => ?_
      obtain ⟨e, he, hpos⟩ := T.endMap_of_param r hj hz hw
      exact h e (he ▸ T.isFree_endMap ⟨hz, hlegs⟩) hpos
    plaque_mem := fun _ q hq => T.plaque_mem _ q hq
    free_end := fun b hb => by
      obtain ⟨z, hz, rfl⟩ := T.exists_outerFree_of_isFree hb
      obtain ⟨top, a, ha, hcol, hdir, hv⟩ := T.outer_end z hz.1 hz.2
      exact ⟨top, a, ha, (T.ribbonCol_endMap z).trans hcol,
        by rw [T.upward_endMap hz.1, hdir], T.isSurfaceVerticalEnd_endMap hz.1 hv⟩ }, rfl, ?_⟩
  refine Prod.ext (Set.ext T.mem_ribbon_iff) ?_
  ext w
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨(Finite.equivFin K).symm c, Prod.ext rfl (T.mk_colouring_coupon c).symm⟩
  · rintro ⟨κ, rfl⟩
    obtain ⟨c, rfl⟩ := (Finite.equivFin K).symm.surjective κ
    exact ⟨c, Prod.ext rfl (T.mk_colouring_coupon c)⟩

end SurfacePieces

end Checks.SkeinCategory

end
