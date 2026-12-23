import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.Outer
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.AnnulusTree

/-!
# The sheets of the cut of a Seifert piece

The half circles cut the space of fibres into the outer region and the half discs; over them lie
the complementary pieces of the vertical annuli, one path connected part over each, the outer one
on the positive side.

## Main results

* `Canon.TwoSidedCut.exists_ends_eq_of_path`: a path across the collar joins the ends of an edge.
* `Manifold3.exists_mem_sheet`, `Manifold3.isPathConnected_preimage_sheet`.
* `Manifold3.joinedIn_surface`: an annulus is path connected.
-/

open Set Topology FundamentalGroup NormalSurfaces NormalSurfaces.SeifertBase
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

/-- A subset has less than a larger one in the fundamental group. -/
theorem Canon.CharacterVariety.pi1Image_mono_of_subset {M : Type*} [TopologicalSpace M]
    {W W' : Set M} (hW : W ⊆ W') {x₀ w : M} (hw : w ∈ W) (γ : Path x₀ w) :
    Canon.CharacterVariety.pi1Image W ⟨w, hw⟩ γ ≤
      Canon.CharacterVariety.pi1Image W' ⟨w, hW hw⟩ γ := by
  rintro _ ⟨a, rfl⟩
  refine ⟨FundamentalGroup.map ⟨inclusion hW, continuous_inclusion hW⟩ ⟨w, hw⟩ a, ?_⟩
  simp only [MonoidHom.coe_comp, Function.comp_apply]
  exact congrArg _ (FundamentalGroup.map_comp_apply _ _ _ _).symm

/-- A path in the collar from the positive side to the negative side joins the ends of an
edge. -/
theorem Canon.TwoSidedCut.exists_ends_eq_of_path {M : Type*} [TopologicalSpace M]
    (C : Canon.TwoSidedCut M) {x₀ x y : M} (η : Path x y) (hη : ∀ t, η t ∈ range C.collar)
    {sx sy : C.surface} {a b : ℝ} (hx : C.collar (sx, a) = x) (hy : C.collar (sy, b) = y)
    (ha : 0 < a) (hb : b < 0) (hxS : x ∈ C.surfaceᶜ) (hyS : y ∈ C.surfaceᶜ)
    (p : Path.Homotopic.Quotient x₀ x) :
    ∃ e, C.plus e = Canon.Piece.of hxS p ∧
      C.minus e = Canon.Piece.of hyS (p.trans (qmk η)) := by
  subst hx hy
  refine ⟨C.edgeAt p, C.side_edgeAt _ ha.ne' (by simpa using ha) p, ?_⟩
  have h := C.collarLabelling.map_path _ _ (mem_range_self (sx, a)) (mem_range_self (sy, b)) p η hη
  rw [C.collarLabelling_collar, C.collarLabelling_collar] at h
  rw [← h]
  exact C.side_edgeAt _ hb.ne (by simpa using hb) _

namespace Manifold3

variable {X : Type} [TopologicalSpace X] {S : Manifold3.SeifertFibration X} {r : ℕ}
  {j : HalfPlane → Quotient S.fibres}

/-- The outer region, and the half discs, of the space of fibres. -/
def sheet (j : HalfPlane → Quotient S.fibres) (k : Option (Fin r)) : Set (Quotient S.fibres) :=
  k.elim (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ fun k => j '' inner k

/-- Distinct sheets are disjoint. -/
theorem eq_of_mem_sheet (hj : IsOpenEmbedding j) {k l : Option (Fin r)} {c : Quotient S.fibres}
    (hk : c ∈ sheet j k) (hl : c ∈ sheet j l) : k = l := by
  rcases k with _ | k <;> rcases l with _ | l
  · rfl
  · obtain ⟨z, hz, rfl⟩ := hl
    exact absurd ⟨z, ⟨l, (show radius l z < 3 / 8 from hz).le⟩, rfl⟩ hk
  · obtain ⟨z, hz, rfl⟩ := hk
    exact absurd ⟨z, ⟨k, (show radius k z < 3 / 8 from hz).le⟩, rfl⟩ hl
  · obtain ⟨z, hz, rfl⟩ := hk
    obtain ⟨z', hz', e⟩ := hl
    obtain rfl := hj.injective e
    refine congrArg some (eq_of_radius_lt (z := z') ?_ ?_)
    · linarith [show radius k z' < 3 / 8 from hz]
    · linarith [show radius l z' < 3 / 8 from hz']

/-- Sheets are open. -/
theorem isOpen_sheet (hj : IsOpenEmbedding j) (k : Option (Fin r)) : IsOpen (sheet j k) := by
  rcases k with _ | k
  exacts [isOpen_outerRegion hj, hj.isOpenMap _ (isOpen_inner k)]

variable (hj : IsOpenEmbedding j) {C : Canon.TwoSidedCut X}
  (hC : C.surface = S.fibreMk ⁻¹' range (fun a => j (bands r (a, 0))))

include hj hC

omit hj in
/-- Every point off the annuli lies over a sheet. -/
theorem exists_mem_sheet {y : X} (hy : y ∉ C.surface) :
    ∃ k : Option (Fin r), S.fibreMk y ∈ sheet j k := by
  by_cases h : S.fibreMk y ∈ sheet j (none : Option (Fin r))
  · exact ⟨none, h⟩
  obtain ⟨z, ⟨k, hk⟩, hz⟩ := not_not.1 h
  rcases mem_range_middle_or (r := r) (z := z) with ⟨a, ha⟩ | ho | ⟨l, hl⟩
  · exact absurd (hC.superset ⟨a, (congrArg j ha).trans hz⟩) hy
  · exact absurd (ho k) (not_lt.2 hk)
  · exact ⟨some l, z, hl, hz⟩

/-- Nothing over a sheet is on the annuli. -/
theorem notMem_surface_of_mem_sheet {y : X} {k : Option (Fin r)} (hy : S.fibreMk y ∈ sheet j k) :
    y ∉ C.surface := by
  rw [hC]
  rintro ⟨a, ha⟩
  rcases k with _ | k
  · exact hy ⟨bands r (a, 0), ⟨a.1, (radius_bands_zero a).le⟩, ha⟩
  · obtain ⟨z, hz, hzy⟩ := hy
    obtain rfl := hj.injective (hzy.trans ha.symm)
    have h1 : radius k (bands r (a, 0)) < 3 / 8 := hz
    obtain rfl : k = a.1 :=
      eq_of_radius_lt (z := bands r (a, 0)) (by linarith) (by rw [radius_bands_zero]; norm_num)
    linarith [radius_bands_zero a]

/-- A path off the annuli stays over one sheet. -/
theorem mem_sheet_of_path {x y : X} (η : Path x y) (hη : ∀ t, η t ∈ C.surfaceᶜ)
    {k : Option (Fin r)} (hx : S.fibreMk x ∈ sheet j k) (t : unitInterval) :
    S.fibreMk (η t) ∈ sheet j k := by
  have hU : IsOpen (⋃ (l : Option (Fin r)) (_ : l ≠ k), sheet j l) :=
    isOpen_biUnion fun l _ => isOpen_sheet hj l
  refine (isPreconnected_range (S.continuous_fibreMk.comp η.continuous)).subset_left_of_subset_union
    (isOpen_sheet hj k) hU (disjoint_left.2 fun c hc hc' => ?_) ?_
    ⟨_, mem_range_self 0, by simpa using hx⟩ (mem_range_self t)
  · obtain ⟨l, hl, hcl⟩ := mem_iUnion₂.1 hc'
    exact hl (eq_of_mem_sheet hj hcl hc)
  · rintro _ ⟨s, rfl⟩
    obtain ⟨l, hl⟩ := exists_mem_sheet hC (hη s)
    by_cases hlk : l = k
    exacts [.inl (hlk ▸ hl), .inr (mem_iUnion₂.2 ⟨l, hlk, hl⟩)]

/-- The classes of loops off the annuli are those of loops over the sheet of their point. -/
theorem pi1Image_compl_surface {x y : X} (γ : Path x y) {k : Option (Fin r)}
    (hy : S.fibreMk y ∈ sheet j k) :
    Canon.CharacterVariety.pi1Image C.surfaceᶜ ⟨y, notMem_surface_of_mem_sheet hj hC hy⟩ γ =
      Canon.CharacterVariety.pi1Image (S.fibreMk ⁻¹' sheet j k) ⟨y, hy⟩ γ := by
  refine le_antisymm ?_ (Canon.CharacterVariety.pi1Image_mono_of_subset
    (W := S.fibreMk ⁻¹' sheet j k) (fun z hz => notMem_surface_of_mem_sheet hj hC hz) hy γ)
  rintro _ ⟨a, rfl⟩
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  have hl := mem_sheet_of_path hj hC (l.map continuous_subtype_val) (fun t => (l t).2) hy
  let l' : Path (⟨y, hy⟩ : S.fibreMk ⁻¹' sheet j k) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨l t, hl t⟩
      continuous_toFun := (continuous_subtype_val.comp l.continuous).subtype_mk _
      source' := Subtype.ext (show (l 0 : X) = y by rw [l.source])
      target' := Subtype.ext (show (l 1 : X) = y by rw [l.target]) }
  refine ⟨fromPath (qmk l'), ?_⟩
  simp only [MonoidHom.coe_comp, Function.comp_apply]
  exact congrArg _ (congrArg (fun p : Path y y => fromPath (qmk p)) (Path.ext rfl))

omit hC
/-- Each sheet has path connected preimage. -/
theorem isPathConnected_preimage_sheet (hX : TorusUniqueness.IsToralPiece X)
    (k : Option (Fin r)) {y : X} (hy : S.fibreMk y ∈ sheet j k) :
    IsPathConnected (S.fibreMk ⁻¹' sheet j k) := by
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  refine ((isOpen_sheet hj k).preimage S.continuous_fibreMk).isConnected_iff_isPathConnected.1
    ⟨⟨y, hy⟩, isPreconnected_preimage_fibreMk ?_⟩
  rcases k with _ | k
  · exact isPreconnected_outerRegion hj
  · refine IsPreconnected.image ?_ _ hj.continuous.continuousOn
    refine (IsInducing.subtypeVal (t := {z : ℂ | 0 ≤ z.im})).isPreconnected_image.1 ?_
    have e : (Subtype.val '' (inner k : Set {z : ℂ // 0 ≤ z.im}) : Set ℂ) =
        {z : ℂ | 0 ≤ z.im} ∩ Metric.ball ((k : ℕ) : ℂ) (3 / 8) := by
      ext z
      simp [SeifertBase.inner, radius, dist_eq_norm, and_comm]
    erw [e]
    exact (((convex_halfSpace_im_ge (0 : ℝ)).inter (convex_ball _ _))).isPreconnected

variable (hE : exceptional S = range (j ∘ cone (r := r)))
include hC hE

/-- The annulus over a half circle is path connected. -/
theorem joinedIn_surface {s s' : X} {a a' : Fin r × Icc (-1 : ℝ) 1}
    (hs : S.fibreMk s = j (bands r (a, 0))) (hs' : S.fibreMk s' = j (bands r (a', 0)))
    (h : a.1 = a'.1) : JoinedIn C.surface s s' := by
  obtain ⟨e, he, hr, hp⟩ := exists_bandEmbedding hj hE
  have hcoord : ∀ {s : X} {a : Fin r × Icc (-1 : ℝ) 1}, S.fibreMk s = j (bands r (a, 0)) →
      ∃ v, e ((a, 0), v) = s := fun {s a} hs => by
    obtain ⟨⟨q, v⟩, rfl⟩ : s ∈ range e := hr.superset ⟨(a, 0), hs.symm⟩
    obtain rfl : q = (a, 0) :=
      (hj.comp isOpenEmbedding_bands.1).injective ((hp (q, v)).symm.trans hs)
    exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := hcoord hs
  obtain ⟨v', hv'⟩ := hcoord hs'
  have : PathConnectedSpace (Icc (-1 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc _ _).isPathConnected ⟨0, by norm_num⟩)
  let p : Path (a.2, v) (a'.2, v') := PathConnectedSpace.somePath _ _
  have hec : Continuous fun q : Icc (-1 : ℝ) 1 × Circle => e (((a.1, q.1), 0), q.2) :=
    he.continuous.comp (by fun_prop)
  refine ⟨(p.map hec).cast hv.symm ?_, fun t => ?_⟩
  · rw [← hv', h]
  · exact hC.superset ⟨(a.1, (p t).1), (hp (((a.1, (p t).1), (0 : ℝ)), (p t).2)).symm⟩

end Manifold3

end
