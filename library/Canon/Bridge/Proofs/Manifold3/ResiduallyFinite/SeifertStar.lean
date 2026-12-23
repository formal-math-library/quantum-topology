import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.InnerCyclic
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.RegularFibre
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.SeifertBoundary
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.Sheets
import Canon.Lemmas.Alexander.McMullen.UniversalCrossed
import Canon.Lemmas.GroupTheory.TreeAction.StarQuotient
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.FreeBase
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.FibreClass

/-!
# The base group of a Seifert piece

The tree of the vertical annuli of a Seifert piece has a star as quotient: the piece over the
outer region in the middle, one over each half disc at the tips.  The fibre is the group of every
annulus, the middle is free modulo the fibre and the tips are cyclic, so modulo the fibre the
group of the piece is a free product, and a lift of the edge of the half plane past one half disc
turns by one power of its factor.

## Main results

* `Manifold3.exists_basePresentation`
* `Manifold3.exists_hasBoundaryQuotients_of_seifert`
-/

open Set Topology FundamentalGroup NormalSurfaces NormalSurfaces.SeifertBase MulAction
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece)

noncomputable section

namespace Manifold3

variable {X : Type} [TopologicalSpace X] {S : Manifold3.SeifertFibration X}

/-- Pieces over the complement of the cut that are equal lie over one sheet. -/
theorem eq_sheet_of_piece_eq {r : ℕ} {j : HalfPlane → Quotient S.fibres} (hj : IsOpenEmbedding j)
    {C : Canon.TwoSidedCut X} (hC : C.surface = S.fibreMk ⁻¹' range (fun a => j (bands r (a, 0))))
    {x y y' : X} {hy : y ∈ C.surfaceᶜ} {hy' : y' ∈ C.surfaceᶜ}
    {q : Path.Homotopic.Quotient x y} {q' : Path.Homotopic.Quotient x y'}
    (h : Piece.of hy q = Piece.of hy' q') {k k' : Option (Fin r)}
    (hk : S.fibreMk y ∈ sheet j k) (hk' : S.fibreMk y' ∈ sheet j k') : k = k' := by
  obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 h
  have := mem_sheet_of_path hj hC η hη hk 1
  rw [η.target] at this
  exact eq_of_mem_sheet hj this hk'

/-- An orbit class fixes every piece over a union of fibres. -/
theorem smul_piece_eq_of_isOrbitClass [T2Space X] [LocallyPathConnectedSpace X] {W : Set X}
    (hW : ∀ y z, S.fibres.r y z → y ∈ W → z ∈ W) {x : X} {h : FundamentalGroup X x}
    (hh : TorusFamily.IsOrbitClass S h) (v : Piece x W) : h • v = v := by
  obtain ⟨y, hy, q, rfl⟩ := v.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨a, ha⟩ := TorusUniqueness.mem_pi1Image_of_isOrbitClass (hh.mulEquivOfPath γ) hy
    fun z hz => hW y z hz hy
  refine (Piece.smul_mk_eq_iff h hy γ).2 ⟨a, ?_⟩
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom] at ha ⊢
  rw [MulEquiv.symm_apply_eq, fundamentalGroupMulEquivOfPath_refl] at ha
  rw [MulEquiv.symm_apply_eq]
  exact ha

/-- The orbit classes at a point generate a normal subgroup. -/
theorem normal_zpowers_of_isOrbitClass [T2Space X] [LocallyPathConnectedSpace X] {x : X}
    {h : FundamentalGroup X x} (hh : TorusFamily.IsOrbitClass S h) :
    (Subgroup.zpowers h).Normal := ⟨fun a ⟨n, hna⟩ g => by
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath g)
  have hd := hh.mulEquivOfPath l
  rw [fundamentalGroupMulEquivOfPath_loop, show fromPath (qmk l) = g by rw [hl]] at hd
  subst hna
  show g * h ^ n * g⁻¹ ∈ _
  rw [← conj_zpow]
  refine zpow_mem ?_ n
  rcases TorusUniqueness.eq_or_inv_of_isOrbitClass hh hd with e | e <;>
    rw [MulAut.conj_apply] at e <;> rw [e]
  exacts [Subgroup.mem_zpowers h, inv_mem (Subgroup.mem_zpowers h)]⟩

/-- The fundamental group of a piece is finitely generated. -/
theorem fg_fundamentalGroup_of_isToralPiece (hX : TorusUniqueness.IsToralPiece X) (x : X) :
    Group.FG (FundamentalGroup X x) := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.t2Space
  let := hX.isOrientableManifold.1.atlas
  exact ChartedSpace.fundamentalGroup_fg_of_modelWithCorners
    (modelWithCornersEuclideanHalfSpace 3) X x

/-- The loops of a piece near a point are null homotopic. -/
theorem exists_nhds_nullhomotopic_of_isToralPiece (hX : TorusUniqueness.IsToralPiece X) :
    ∀ z : X, ∃ N ∈ 𝓝 z, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a) :=
  letI := hX.isOrientableManifold.1.atlas
  fun z => Canon.exists_nhds_loops_nullhomotopic_of_model (modelWithCornersEuclideanHalfSpace 3) z

section Cut

variable {r : ℕ} {j : HalfPlane → Quotient S.fibres} (hj : IsOpenEmbedding j)
  {C : Canon.TwoSidedCut X}
  (hcol : ∀ (s : C.surface) (t : ℝ), ∃ a, S.fibreMk (s : X) = j (bands r (a, 0)) ∧
    S.fibreMk (C.collar (s, t)) = j (bands r (a, t)))
include hj hcol

/-- The negative side of a band lies over its half disc. -/
theorem collar_mem_sheet_of_neg (s : C.surface) (t : ℝ) (a : Fin r × Icc (-1 : ℝ) 1)
    (hs : S.fibreMk (s : X) = j (bands r (a, 0))) (ht : t < 0) :
    S.fibreMk (C.collar (s, t)) ∈ sheet j (some a.1) := by
  obtain ⟨b, hb, hb'⟩ := hcol s t
  obtain rfl : a = b :=
    congrArg Prod.fst ((hj.comp isOpenEmbedding_bands.1).injective (hs.symm.trans hb))
  refine ⟨_, ?_, hb'.symm⟩
  show radius a.1 (bands r (a, t)) < 3 / 8
  rw [bands, radius_band, bandRadius]
  have : t / (1 + |t|) < 0 := div_neg_of_neg_of_pos ht (by positivity)
  linarith

/-- The positive side of a band lies over the outer region. -/
theorem collar_mem_sheet_of_pos (s : C.surface) (t : ℝ) (ht : 0 < t) :
    S.fibreMk (C.collar (s, t)) ∈ sheet j (none : Option (Fin r)) := by
  obtain ⟨b, -, hb'⟩ := hcol s t
  rw [hb']
  refine (mem_outerRegion_iff hj).2 fun l => ?_
  by_contra hl
  push Not at hl
  have hk : radius b.1 (bands r (b, t)) = bandRadius t := radius_band _ _
  obtain rfl : l = b.1 := eq_of_radius_lt (z := bands r (b, t)) (by linarith)
    (hk ▸ (bandRadius_mem t).2)
  rw [hk, bandRadius] at hl
  have : 0 < t / (1 + |t|) := div_pos ht (by positivity)
  linarith

variable (hX : TorusUniqueness.IsToralPiece X)
  (hC : C.surface = S.fibreMk ⁻¹' range (fun a => j (bands r (a, 0))))
  {x : X} (hx : S.fibreMk x ∈ sheet j (none : Option (Fin r)))

include hX hC

omit hcol hX in
/-- A piece over the outer region reached inside it is the middle of the star. -/
theorem piece_eq_of_path_outer {y : X} (p : Path x y)
    (hp : ∀ t, S.fibreMk (p t) ∈ sheet j (none : Option (Fin r))) (hy : y ∈ C.surfaceᶜ) :
    Piece.of hy (qmk p) =
      Piece.of (W := C.surfaceᶜ) (notMem_surface_of_mem_sheet hj hC hx) (qmk (Path.refl x)) := by
  rw [← Path.Homotopic.Quotient.refl_trans (qmk p), ← Path.Homotopic.Quotient.mk_refl]
  exact Piece.of_trans _ _ _ p fun t => notMem_surface_of_mem_sheet hj hC (hp t)

/-- **The star of the annulus tree**, with its tips over the half discs. -/
theorem exists_star (hE : exceptional S = range (j ∘ cone (r := r))) :
    ∃ (e₀ : Fin r → Piece x C.surface),
      (∀ k, C.plus (e₀ k) =
        Piece.of (W := C.surfaceᶜ) (notMem_surface_of_mem_sheet hj hC hx) (qmk (Path.refl x))) ∧
      (∀ k, ∃ (y : X) (hy : S.fibreMk y ∈ sheet j (some k)) (p : Path x y),
        C.minus (e₀ k) = Piece.of (notMem_surface_of_mem_sheet hj hC hy) (qmk p)) ∧
      ∀ e : Piece x C.surface, ∃ (g : FundamentalGroup X x) (k : Fin r), g • e₀ k = e := by
  have := hX.connectedSpace
  have hpath : ∀ {k : Option (Fin r)} {y y' : X}, S.fibreMk y ∈ sheet j k →
      S.fibreMk y' ∈ sheet j k → ∃ η : Path y y', ∀ t, S.fibreMk (η t) ∈ sheet j k :=
    fun {k y y'} hy hy' => by
      obtain ⟨η, hη⟩ := (isPathConnected_preimage_sheet hj hX k hy).joinedIn y hy y' hy'
      exact ⟨η, hη⟩
  have hexs : ∀ k : Fin r, ∃ s : C.surface,
      S.fibreMk (s : X) = j (bands r ((k, ⟨0, by norm_num⟩), 0)) := fun k => by
    obtain ⟨s, hs⟩ := S.fibreMk_surjective (j (bands r ((k, ⟨0, by norm_num⟩), 0)))
    exact ⟨⟨s, hC.superset ⟨(k, ⟨0, by norm_num⟩), hs.symm⟩⟩, hs⟩
  choose s hs using hexs
  choose p hp using fun k => hpath hx (collar_mem_sheet_of_pos hj hcol (s k) 1 one_pos)
  let q : ∀ k, Path.Homotopic.Quotient x (s k : X) := fun k =>
    (qmk (p k)).trans (C.out (s k) 1).symm
  refine ⟨fun k => Piece.of (s k).2 (q k), fun k => ?_, fun k => ?_, fun e => ?_⟩
  · show C.side _ (Piece.of (s k).2 (q k)) = _
    rw [C.side_of, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    exact piece_eq_of_path_outer hj hC hx _ (hp k) _
  · obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective ((q k).trans (C.out (s k) (-1)))
    refine ⟨C.collar (s k, -1), collar_mem_sheet_of_neg hj hcol (s k) (-1) (k, ⟨0, by norm_num⟩)
      (hs k) (by norm_num), γ, ?_⟩
    rw [hγ]
    exact C.side_of _ (s k).2 (q k)
  · obtain ⟨y, hy, q', rfl⟩ := e.exists_of
    obtain ⟨a, ha⟩ := hC.subset hy
    obtain ⟨η, hη⟩ := joinedIn_surface hj hC hE ha.symm (hs a.1) rfl
    refine ⟨(fromPath ((q'.trans (qmk η)).trans (q a.1).symm))⁻¹, a.1, ?_⟩
    rw [Piece.smul_of, inv_inv, ← Piece.of_trans hy (s a.1).2 q' η hη]
    congr 1
    show (((q'.trans (qmk η)).trans (q a.1).symm).trans (q a.1)) = _
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]

omit hcol in
/-- The group of a tip is cyclic and holds the fibre with finite index. -/
theorem exists_tip_generator (hE : exceptional S = range (j ∘ cone (r := r))) {k : Fin r}
    {h : FundamentalGroup X x} (hinf : ¬ IsOfFinOrder h) {y₀ : X}
    (hy₀ : S.fibreMk y₀ ∈ sheet j (some k)) (p : Path x y₀) {v : Piece x C.surfaceᶜ}
    (hv : v = Piece.of (notMem_surface_of_mem_sheet hj hC hy₀) (qmk p)) (hhv : h • v = v) :
    ∃ (z : FundamentalGroup X x) (α : ℕ), 0 < α ∧ z • v = v ∧
      (∀ g : FundamentalGroup X x, g • v = v → g ∈ Subgroup.zpowers z) ∧
      ∀ m : ℤ, z ^ m ∈ Subgroup.zpowers h ↔ (α : ℤ) ∣ m := by
  have := hX.connectedSpace
  obtain ⟨y, hy⟩ := S.fibreMk_surjective (j (cone k))
  have hyk : S.fibreMk y ∈ sheet j (some k) :=
    ⟨cone k, show radius k (cone k) < 3 / 8 by rw [radius_cone]; norm_num, hy.symm⟩
  obtain ⟨ν, hν⟩ := (isPathConnected_preimage_sheet hj hX _ hy₀).joinedIn y₀ hy₀ y hyk
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective ((qmk p).trans (qmk ν))
  have hue : v = Piece.of (notMem_surface_of_mem_sheet hj hC hyk) (qmk γ) := by
    rw [hv, hγ]
    exact (Piece.of_trans _ _ _ ν fun t => notMem_surface_of_mem_sheet hj hC (k := some k)
      (hν t : S.fibreMk (ν t) ∈ sheet j (some k))).symm
  obtain ⟨z₀, hz₀⟩ := exists_zpowers_ge_inner hj hE hy (hy.symm ▸ hyk : S.fibreMk y ∈ j '' inner k)
  set z₁ := (fundamentalGroupMulEquivOfPath γ).symm z₀
  have hle : stabilizer (FundamentalGroup X x) v ≤ Subgroup.zpowers z₁ := fun g hg => by
    rw [mem_stabilizer_iff, hue, Piece.smul_mk_eq_iff, pi1Image_compl_surface hj hC γ hyk] at hg
    obtain ⟨a, rfl⟩ := hg
    obtain ⟨m, hm⟩ := hz₀ ⟨a, rfl⟩
    refine ⟨m, ?_⟩
    show z₁ ^ m = _
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom] at hm ⊢
    rw [show z₁ ^ m = (fundamentalGroupMulEquivOfPath γ).symm (z₀ ^ m) from (map_zpow _ _ _).symm,
      hm]
    congr 1
    refine (MulEquiv.symm_apply_eq _).2 ?_
    exact (fundamentalGroupMulEquivOfPath_refl _).symm
  have : IsCyclic (stabilizer (FundamentalGroup X x) v) :=
    isCyclic_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective _)
  obtain ⟨w, hw⟩ := IsCyclic.exists_generator (α := stabilizer (FundamentalGroup X x) v)
  have hwgen : ∀ g : FundamentalGroup X x, g • v = v →
      g ∈ Subgroup.zpowers (w : FundamentalGroup X x) := fun g hg => by
    obtain ⟨m, hm⟩ := hw ⟨g, hg⟩
    exact ⟨m, congrArg Subtype.val hm⟩
  obtain ⟨a, ha⟩ := hwgen h hhv
  have ha0 : a ≠ 0 := by
    rintro rfl
    refine hinf ?_
    rw [← ha]
    show IsOfFinOrder ((w : FundamentalGroup X x) ^ (0 : ℤ))
    rw [zpow_zero]
    exact IsOfFinOrder.one
  have hwinf : ¬ IsOfFinOrder (w : FundamentalGroup X x) := fun hf =>
    hinf (ha ▸ hf.zpow)
  refine ⟨w, a.natAbs, Int.natAbs_pos.2 ha0, w.2, hwgen, fun m => ?_⟩
  rw [Int.natAbs_dvd]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hinj := injective_zpow_iff_not_isOfFinOrder.2 hwinf
    refine hinj ?_
    show (w : FundamentalGroup X x) ^ m = (w : FundamentalGroup X x) ^ (a * i)
    rw [zpow_mul, show (w : FundamentalGroup X x) ^ a = h from ha]
    exact hi.symm
  · rintro ⟨i, rfl⟩
    exact ⟨i, by rw [zpow_mul, show (w : FundamentalGroup X x) ^ a = h from ha]⟩

variable (hrange : range C.collar = S.fibreMk ⁻¹' range (j ∘ bands r))
include hrange

/-- A lift of the edge past a half disc crosses into the piece over it and out again. -/
theorem exists_adj_of_edge_lift {k : Fin r} {y y' : X} (pp : Path x y) (l : Path y y')
    (pp' : Path x y') (hpp : ∀ t, S.fibreMk (pp t) ∈ sheet j (none : Option (Fin r)))
    (hpp' : ∀ t, S.fibreMk (pp' t) ∈ sheet j (none : Option (Fin r)))
    (hl : ∀ (t : unitInterval) (z : HalfPlane),
      (z : ℂ) = (((k : ℕ) : ℝ) - 1 / 2 + t : ℝ) → S.fibreMk (l t) = j z) :
    let o : Piece x C.surfaceᶜ :=
      Piece.of (notMem_surface_of_mem_sheet hj hC hx) (qmk (Path.refl x))
    ∃ (y₂ : X) (hy₂ : S.fibreMk y₂ ∈ sheet j (some k)) (q₂ : Path.Homotopic.Quotient x y₂),
      (C.graph x).Adj o (Piece.of (notMem_surface_of_mem_sheet hj hC hy₂) q₂) ∧
      (C.graph x).Adj ((fromPath (qmk ((pp.trans l).trans pp'.symm)))⁻¹ • o)
        (Piece.of (notMem_surface_of_mem_sheet hj hC hy₂) q₂) := by
  intro o
  have := hX.compactSpace
  have := hX.connectedSpace
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_nullhomotopic_of_isToralPiece hX
  have hin : ∀ {y : X} {k : Option (Fin r)}, S.fibreMk y ∈ sheet j k → y ∈ C.surfaceᶜ :=
    fun hy => notMem_surface_of_mem_sheet hj hC hy
  -- the points of the segment
  let zt : unitInterval → HalfPlane := fun t =>
    ⟨((((k : ℕ) : ℝ) - 1 / 2 + t : ℝ) : ℂ), by simp⟩
  have hlt : ∀ t, S.fibreMk (l t) = j (zt t) := fun t => hl t (zt t) rfl
  have hrad : ∀ (t : unitInterval) (i : Fin r),
      radius i (zt t) = |((k : ℕ) : ℝ) - 1 / 2 + t - (i : ℕ)| := fun t i => by
    show ‖((((k : ℕ) : ℝ) - 1 / 2 + t : ℝ) : ℂ) - ((i : ℕ) : ℂ)‖ = _
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hk : ∀ t : unitInterval, radius k (zt t) = |(t : ℝ) - 1 / 2| := fun t => by
    rw [hrad]; congr 1; ring
  have hout : ∀ t : unitInterval, 3 / 8 < |(t : ℝ) - 1 / 2| →
      S.fibreMk (l t) ∈ sheet j (none : Option (Fin r)) := fun t ht => by
    rw [hlt]
    refine (mem_outerRegion_iff hj).2 fun i => ?_
    rcases eq_or_ne i k with rfl | hik
    · rwa [hk]
    have h1 : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - (i : ℕ)| := by
      have : (1 : ℤ) ≤ |((k : ℕ) : ℤ) - ((i : ℕ) : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.2 fun e => hik (Fin.ext (by exact_mod_cast e.symm)))
      exact_mod_cast this
    have h2 : |(t : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have h3 := abs_sub_abs_le_abs_sub (((k : ℕ) : ℝ) - (i : ℕ)) (1 / 2 - (t : ℝ))
    rw [hrad, show ((k : ℕ) : ℝ) - 1 / 2 + t - (i : ℕ) =
      ((k : ℕ) : ℝ) - (i : ℕ) - (1 / 2 - t) by ring]
    rw [abs_sub_comm (1 / 2 : ℝ)] at h3
    linarith
  have hinn : ∀ t : unitInterval, |(t : ℝ) - 1 / 2| < 3 / 8 →
      S.fibreMk (l t) ∈ sheet j (some k) := fun t ht =>
    ⟨zt t, show radius k (zt t) < 3 / 8 by rwa [hk], (hlt t).symm⟩
  have hcollar : ∀ t : unitInterval, |(t : ℝ) - 1 / 2| ∈ Ioo (1 / 4 : ℝ) (1 / 2) →
      l t ∈ range C.collar := fun t ht => by
    rw [hrange]
    obtain ⟨b, hb⟩ : zt t ∈ range (bands r) :=
      isOpenEmbedding_bands.2 ▸ ⟨k, by rw [hk]; exact ht⟩
    exact ⟨b, (congrArg j hb).trans (hlt t).symm⟩
  let Q : ∀ t : unitInterval, Path.Homotopic.Quotient x (l t) := fun t =>
    (qmk pp).trans (qmk ((l.subpath 0 t).cast l.source.symm rfl))
  have hQ : ∀ a b, Q b = (Q a).trans (qmk (l.subpath a b)) := fun a b => by
    show (qmk pp).trans _ = ((qmk pp).trans _).trans _
    rw [Path.Homotopic.Quotient.trans_assoc]
    refine congrArg (Path.Homotopic.Quotient.trans (qmk pp)) ?_
    rw [← Path.Homotopic.Quotient.mk_trans]
    rw [show ((l.subpath 0 a).cast l.source.symm rfl).trans (l.subpath a b) =
        ((l.subpath 0 a).trans (l.subpath a b)).cast l.source.symm rfl from Path.ext rfl]
    exact Path.Homotopic.Quotient.eq.2
      ⟨((Path.Homotopy.subpathTransSubpath l 0 a b).cast rfl rfl).symm.pathCast _ _⟩
  have hconst : ∀ {K : Option (Fin r)} (a b : unitInterval)
      (hab : ∀ t ∈ uIcc a b, S.fibreMk (l t) ∈ sheet j K),
      Piece.of (hin (hab a left_mem_uIcc)) (Q a) = Piece.of (hin (hab b right_mem_uIcc)) (Q b) :=
    fun {K} a b hab => by
    rw [hQ a b]
    refine (Piece.of_trans _ _ _ _ fun t => hin (k := K) ?_).symm
    obtain ⟨t', ht', e⟩ := (Path.range_subpath l a b).subset (mem_range_self t)
    exact e ▸ hab t' ht'
  have hcross : ∀ (a b : unitInterval), 3 / 8 < |(a : ℝ) - 1 / 2| → |(b : ℝ) - 1 / 2| < 3 / 8 →
      (∀ t ∈ uIcc a b, |(t : ℝ) - 1 / 2| ∈ Ioo (1 / 4 : ℝ) (1 / 2)) →
      ∀ ha hb, (C.graph x).Adj (Piece.of (W := C.surfaceᶜ) (x := l a) ha (Q a))
        (Piece.of (W := C.surfaceᶜ) (x := l b) hb (Q b)) := fun a b hao hbi hab ha hb => by
    obtain ⟨⟨sa, ta⟩, hsa⟩ := hcollar a (hab a left_mem_uIcc)
    obtain ⟨⟨sb, tb⟩, hsb⟩ := hcollar b (hab b right_mem_uIcc)
    have hta : 0 < ta := by
      rcases lt_trichotomy ta 0 with h' | rfl | h'
      · obtain ⟨c, hc, -⟩ := hcol sa ta
        exact absurd (eq_of_mem_sheet hj (hsa ▸ collar_mem_sheet_of_neg hj hcol sa ta c hc h') (hout a hao))
          (Option.some_ne_none _)
      · exact absurd (hsa ▸ C.collar_mem_surface_iff.2 rfl) ha
      · exact h'
    have htb : tb < 0 := by
      rcases lt_trichotomy tb 0 with h' | rfl | h'
      · exact h'
      · exact absurd (hsb ▸ C.collar_mem_surface_iff.2 rfl) hb
      · exact absurd (eq_of_mem_sheet hj (hsb ▸ collar_mem_sheet_of_pos hj hcol sb tb h') (hinn b hbi))
          (Option.some_ne_none k).symm
    obtain ⟨e, he1, he2⟩ := C.exists_ends_eq_of_path (l.subpath a b) (fun t => by
      obtain ⟨t', ht', e⟩ := (Path.range_subpath l a b).subset (mem_range_self t)
      exact e ▸ hcollar t' (hab t' ht')) hsa hsb hta htb ha hb (Q a)
    rw [← hQ a b] at he2
    rw [← he1, ← he2]
    exact (C.adj_ends hloc e).symm
  let t₀ : unitInterval := ⟨1 / 16, by norm_num⟩
  let t₁ : unitInterval := ⟨3 / 16, by norm_num⟩
  let t₂ : unitInterval := ⟨1 / 2, by norm_num⟩
  let t₃ : unitInterval := ⟨13 / 16, by norm_num⟩
  let t₄ : unitInterval := ⟨15 / 16, by norm_num⟩
  have habs : ∀ {a b : unitInterval} {t : unitInterval} (ht : t ∈ uIcc a b) {lo hi : ℝ},
      lo ≤ (a : ℝ) → lo ≤ (b : ℝ) → (a : ℝ) ≤ hi → (b : ℝ) ≤ hi → lo ≤ (t : ℝ) ∧ (t : ℝ) ≤ hi :=
    fun {a b t} ht {lo hi} h1 h2 h3 h4 => by
    rcases mem_uIcc.1 ht with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact ⟨h1.trans (Subtype.coe_le_coe.2 h5), (Subtype.coe_le_coe.2 h6).trans h4⟩
    · exact ⟨h2.trans (Subtype.coe_le_coe.2 h5), (Subtype.coe_le_coe.2 h6).trans h3⟩
  have hI₂ : S.fibreMk (l t₂) ∈ sheet j (some k) := hinn t₂ (by norm_num [t₂])
  set mid := Piece.of (W := C.surfaceᶜ) (hin hI₂) (Q t₂)
  set endv := Piece.of (W := C.surfaceᶜ) (hin (k := none) (hout 1 (by norm_num))) (Q 1)
  have hadj1 : (C.graph x).Adj o mid := by
    have hA : ∀ t ∈ uIcc (0 : unitInterval) t₀,
        S.fibreMk (l t) ∈ sheet j (none : Option (Fin r)) := fun t ht => hout t (by
      have := habs ht (lo := 0) (hi := 1 / 16) (by simp) (by simp [t₀]) (by simp) (by simp [t₀])
      rw [abs_of_nonpos (by linarith)]; linarith)
    have hB : ∀ t ∈ uIcc t₁ t₂, S.fibreMk (l t) ∈ sheet j (some k) := fun t ht => hinn t (by
      have := habs ht (lo := 3 / 16) (hi := 1 / 2) (by simp [t₁]) (by norm_num [t₂])
        (by norm_num [t₁]) (by simp [t₂])
      rw [abs_of_nonpos (by linarith)]; linarith)
    have h0 : Piece.of (W := C.surfaceᶜ) (hin (hA 0 left_mem_uIcc)) (Q 0) = o := by
      have hQ0 : Q 0 = (qmk pp).cast rfl l.source := by
        show (qmk pp).trans _ = _
        rw [show (l.subpath 0 0).cast l.source.symm rfl =
          (Path.refl y).cast rfl l.source from Path.ext (funext fun t => by simp)]
        rw [Path.Homotopic.Quotient.mk_cast, ← Canon.quotient_trans_cast_right,
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
      rw [hQ0, Piece.of_cast l.source _ (hin (k := none) (by simpa using hpp 1))]
      exact piece_eq_of_path_outer hj hC hx pp hpp _
    rw [← h0, hconst 0 t₀ hA]
    show (C.graph x).Adj _ (Piece.of _ (Q t₂))
    rw [← hconst t₁ t₂ hB]
    refine hcross t₀ t₁ (by norm_num [t₀, abs_of_nonpos]) (by norm_num [t₁, abs_of_nonpos])
      (fun t ht => ?_) _ _
    have := habs ht (lo := 1 / 16) (hi := 3 / 16) (by simp [t₀]) (by norm_num [t₁])
      (by norm_num [t₀]) (by simp [t₁])
    rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith
  have hadj2 : (C.graph x).Adj endv mid := by
    have hA : ∀ t ∈ uIcc t₄ (1 : unitInterval),
        S.fibreMk (l t) ∈ sheet j (none : Option (Fin r)) := fun t ht => hout t (by
      have := habs ht (lo := 15 / 16) (hi := 1) (by simp [t₄]) (by norm_num) (by norm_num [t₄])
        (by simp)
      rw [abs_of_nonneg (by linarith)]; linarith)
    have hB : ∀ t ∈ uIcc t₂ t₃, S.fibreMk (l t) ∈ sheet j (some k) := fun t ht => hinn t (by
      have := habs ht (lo := 1 / 2) (hi := 13 / 16) (by simp [t₂]) (by norm_num [t₃])
        (by norm_num [t₂]) (by simp [t₃])
      rw [abs_of_nonneg (by linarith)]; linarith)
    show (C.graph x).Adj (Piece.of _ (Q 1)) (Piece.of _ (Q t₂))
    rw [← hconst t₄ 1 hA, hconst t₂ t₃ hB]
    refine hcross t₄ t₃ (by norm_num [t₄, abs_of_nonneg]) (by norm_num [t₃, abs_of_nonneg])
      (fun t ht => ?_) _ _
    have := habs ht (lo := 13 / 16) (hi := 15 / 16) (by norm_num [t₄]) (by simp [t₃])
      (by simp [t₄]) (by norm_num [t₃])
    rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith
  -- reading the two crossings
  have hwo : (fromPath (qmk ((pp.trans l).trans pp'.symm)))⁻¹ • o = endv := by
    have hQ1 : Q 1 = ((qmk pp).trans (qmk l)).cast rfl l.target := by
      show (qmk pp).trans _ = _
      rw [show (l.subpath 0 1).cast l.source.symm rfl = l.cast rfl l.target from
        Path.ext (by simp)]
      rw [Path.Homotopic.Quotient.mk_cast, ← Canon.quotient_trans_cast_right]
    have hy' : y' ∈ C.surfaceᶜ := hin (k := none) (by simpa using hpp' 1)
    show _ • Piece.of _ _ = Piece.of _ (Q 1)
    rw [hQ1, Piece.of_cast l.target _ hy', Piece.smul_of, inv_inv]
    refine Piece.of_eq_of_iff.2 ⟨pp', fun t => hin (hpp' t), ?_⟩
    show (qmk pp).trans (qmk l) =
      ((qmk ((pp.trans l).trans pp'.symm)).trans (qmk (Path.refl x))).trans (qmk pp')
    rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.mk_trans]
  exact ⟨_, hI₂, Q t₂, hadj1, hwo ▸ hadj2⟩

end Cut

/-- **The base presentation of a Seifert piece.** -/
theorem exists_basePresentation (hX : TorusUniqueness.IsToralPiece X)
    (S : Manifold3.SeifertFibration X) : ∃ x, Nonempty (BasePresentation S x) := by
  classical
  have := hX.compactSpace
  have := hX.connectedSpace
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_nullhomotopic_of_isToralPiece hX
  obtain ⟨r, j, hj, hE, him⟩ := TorusUniqueness.exists_halfPlane_exceptional hX S
  obtain ⟨C, hC, hcol, hrange⟩ := TorusUniqueness.exists_twoSidedCut hj hE
  obtain ⟨x, hx⟩ : ∃ x, S.fibreMk x ∈ sheet j (none : Option (Fin r)) := by
    obtain ⟨x, hx⟩ := S.fibreMk_surjective (j ⟨Complex.I, by simp⟩)
    refine ⟨x, hx ▸ (mem_outerRegion_iff hj).2 fun k => ?_⟩
    have h1 := Complex.abs_im_le_norm (Complex.I - ((k : ℕ) : ℂ))
    simp only [Complex.sub_im, Complex.I_im, Complex.natCast_im, sub_zero, abs_one] at h1
    show 3 / 8 < ‖Complex.I - ((k : ℕ) : ℂ)‖
    linarith
  obtain ⟨h, hh⟩ := TorusUniqueness.exists_isOrbitClass S x
  have hinf := TorusUniqueness.not_isOfFinOrder_of_isOrbitClass hX hh
  have hn := normal_zpowers_of_isOrbitClass hh
  have hin : ∀ {y : X} {k : Option (Fin r)}, S.fibreMk y ∈ sheet j k → y ∈ C.surfaceᶜ :=
    fun hy => notMem_surface_of_mem_sheet hj hC hy
  let o : Piece x C.surfaceᶜ := Piece.of (hin hx) (qmk (Path.refl x))
  obtain ⟨e₀, hplus, hminus, htrans⟩ := exists_star hj hcol hX hC hx hE
  let u : Fin r → Piece x C.surfaceᶜ := fun k => C.minus (e₀ k)
  choose yu hu_sheet pu hu_of using hminus
  have ho : ∀ (g : FundamentalGroup X x) k, g • u k ≠ o := fun g k hg => by
    simp only [u, hu_of, Piece.smul_of] at hg
    exact Option.some_ne_none k (eq_sheet_of_piece_eq hj hC hg (hu_sheet k) hx)
  have hu : ∀ (g : FundamentalGroup X x) k k', g • u k = u k' → k = k' := fun g k k' hg => by
    simp only [u, hu_of, Piece.smul_of] at hg
    exact Option.some_inj.1 (eq_sheet_of_piece_eq hj hC hg (hu_sheet k) (hu_sheet k'))
  have hT := C.isTree_graph (x₀ := x) hloc
  have hedge : ∀ ⦃v w⦄, (C.graph x).Adj v w → ∃ (g : FundamentalGroup X x) (k : Fin r),
      g • o = v ∧ g • u k = w ∨ g • o = w ∧ g • u k = v := fun v w hvw => by
    rcases (C.graph_adj_iff hloc).1 hvw with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ <;>
      obtain ⟨g, k, rfl⟩ := htrans e <;>
      rw [C.minus_smul] at h1 <;> rw [C.plus_smul, hplus] at h2
    exacts [⟨g, k, .inr ⟨h2, h1⟩⟩, ⟨g, k, .inl ⟨h2, h1⟩⟩]
  have hstar : ∀ k, (C.graph x).Adj o (u k) := fun k => by
    have := (C.adj_ends hloc (e₀ k)).symm
    rwa [hplus] at this
  -- the fibre fixes the tree and is all that fixes an edge
  have hfix : ∀ v : Piece x C.surfaceᶜ, h • v = v := fun v =>
    smul_piece_eq_of_isOrbitClass (fun y z hyz hy hz => (hy : y ∉ C.surface) (by
      rw [hC, mem_preimage] at hz ⊢
      rwa [S.fibreMk_eq_iff.2 hyz])) hh v
  have hNfix : ∀ g ∈ Subgroup.zpowers h, ∀ v : Piece x C.surfaceᶜ, g • v = v := fun g hg v =>
    (Subgroup.zpowers_le.2 (show h ∈ stabilizer _ v from hfix v)) hg
  have hedgeN : ∀ k (g : FundamentalGroup X x), g • o = o → g • u k = u k →
      g ∈ Subgroup.zpowers h := fun k g hgo hgu => by
    have he : g • e₀ k = e₀ k := C.ends_injective hloc (by rw [C.minus_smul]; exact hgu)
      (by rw [C.plus_smul, hplus]; exact hgo)
    obtain ⟨s, hs, q, hq⟩ := (e₀ k).exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    rw [← hq] at he
    obtain ⟨c, hc⟩ := TorusUniqueness.exists_representsLoop_of_mem_pi1Image
      ((Piece.smul_mk_eq_iff g hs γ).1 he)
    obtain ⟨H, h0, hH, _, h1⟩ := exists_homotopy_const_of_mem_middle hj hE
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, X)).comp c)
      fun t => hC.subset (c t).2
    exact exists_mem_zpowers_of_null _ H h0 hH h1 hc hh
  -- over the outer region
  have hstab : stabilizer (FundamentalGroup X x) o = Canon.CharacterVariety.pi1Image
      (S.fibreMk ⁻¹' sheet j (none : Option (Fin r))) ⟨x, hx⟩ (Path.refl x) := by
    ext g
    rw [← pi1Image_compl_surface hj hC (Path.refl x) hx]
    exact Piece.smul_mk_eq_iff g _ _
  obtain ⟨α', ρ, hρker, hρorb⟩ := TorusUniqueness.exists_freeQuotient hX S x
  have hρ : ∀ g : FundamentalGroup X x, g • o = o → ρ g = 1 → g ∈ Subgroup.zpowers h :=
    fun g hgo hg => by
    obtain ⟨c, hc⟩ := TorusUniqueness.exists_representsLoop_of_mem_pi1Image (hstab.le hgo)
    obtain ⟨H, h0, hH, _, h1⟩ := exists_homotopy_const_of_mem_outer hj hE
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(_, X)).comp c) (fun t => (c t).2)
      ((hc.map (⟨S.fibreMk, S.continuous_fibreMk⟩ : C(X, Quotient S.fibres))).eq_one_iff_nullhomotopic.1
        (hρker g hg))
    exact exists_mem_zpowers_of_null _ H h0 hH h1 hc hh
  -- the tips
  choose z α hαpos hzu hzgen hα using fun k =>
    exists_tip_generator hj hX hC hE hinf (hu_sheet k) (pu k) (hu_of k) (hfix (u k))
  have := hn
  obtain ⟨n, free, hfree, hfree_range, hgen, hUP⟩ := TreeAction.exists_freeProduct_of_star hT
    (fun g _ _ hvw => C.preservesAdj g hvw) hedge hstar ho hu (fun g hg => hNfix g hg o) hedgeN z
    hzu hzgen α hα ρ (fun g hg => by
      obtain ⟨m, rfl⟩ := hg
      show ρ (h ^ m) = 1
      rw [map_zpow, hρorb h hh, one_zpow]) hρ (fg_fundamentalGroup_of_isToralPiece hX x)
  refine ⟨x, ⟨⟨r, j, hj, hE, him, hx, h, hh, hn, hinf, n, free, hfree, ?_,
    fun k => QuotientGroup.mk' _ (z k), α, hαpos, fun k => ?_, hgen, hUP, ?_⟩⟩⟩
  · rw [hfree_range, hstab]
    rfl
  · rw [← map_pow, ← zpow_natCast]
    exact (QuotientGroup.eq_one_iff _).2 ((hα k _).2 dvd_rfl)
  intro k y y' pp l pp' hpp hpp' hl
  obtain ⟨y₂, hy₂, q₂, hadj1, hadj2⟩ :=
    exists_adj_of_edge_lift hj hcol hX hC hx hrange pp l pp' hpp hpp' hl
  set mid := Piece.of (W := C.surfaceᶜ) (hin hy₂) q₂
  set w : FundamentalGroup X x := fromPath (qmk ((pp.trans l).trans pp'.symm))
  have hmid : ∀ {v : Piece x C.surfaceᶜ}, (C.graph x).Adj v mid →
      ∃ g : FundamentalGroup X x, g • o = v ∧ g • u k = mid := fun {v} hv => by
    obtain ⟨g, i, ⟨h1, h2⟩ | ⟨h1, -⟩⟩ := hedge hv
    · refine ⟨g, h1, ?_⟩
      have hi : g • u i = Piece.of _ _ := h2
      simp only [u, hu_of, Piece.smul_of] at hi
      rwa [← Option.some_inj.1 (eq_sheet_of_piece_eq hj hC hi (hu_sheet i) hy₂)]
    · have hm : g • Piece.of _ _ = Piece.of _ _ := h1
      rw [Piece.smul_of] at hm
      exact absurd (eq_sheet_of_piece_eq hj hC hm hx hy₂).symm (Option.some_ne_none k)
  obtain ⟨g₀, hg₀, hg₀'⟩ := hmid hadj1
  obtain ⟨g₁, hg₁, hg₁'⟩ := hmid hadj2
  obtain ⟨m, hm⟩ := hzgen k (g₀⁻¹ * g₁) (by rw [mul_smul, hg₁', inv_smul_eq_iff, hg₀'])
  have hfre : ∀ g : FundamentalGroup X x, g • o = o →
      ∃ a, free a = QuotientGroup.mk' (Subgroup.zpowers h) g := fun g hg =>
    MonoidHom.mem_range.1 (hfree_range ▸ Subgroup.mem_map_of_mem _ hg)
  obtain ⟨a, ha⟩ := hfre g₀ hg₀
  obtain ⟨b, hb⟩ := hfre (g₁⁻¹ * w⁻¹) (by rw [mul_smul, inv_smul_eq_iff, hg₁])
  refine ⟨b⁻¹, a⁻¹, -m, ?_⟩
  rw [map_inv, map_inv, ha, hb, zpow_neg, ← map_zpow, show z k ^ m = g₀⁻¹ * g₁ from hm,
    ← map_inv, ← map_inv, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  group


/-- Every Seifert piece that is not virtually boundary has the boundary quotients. -/
theorem exists_hasBoundaryQuotients_of_seifert (hX : TorusUniqueness.IsToralPiece X)
    (hv : ¬ TorusUniqueness.IsVirtuallyBoundary X)
    (hS : Nonempty (Manifold3.SeifertFibration X)) : ∃ x : X, HasBoundaryQuotients x := by
  obtain ⟨S⟩ := hS
  obtain ⟨x, ⟨P⟩⟩ := exists_basePresentation hX S
  exact ⟨x, P.hasBoundaryQuotients hX hv⟩

end Manifold3

end
