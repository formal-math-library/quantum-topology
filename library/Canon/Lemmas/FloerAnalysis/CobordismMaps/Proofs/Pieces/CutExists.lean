/-
Cuts of heights at regular levels which separate the indices.
-/
import Canon.Lemmas.Bordism.RegularBicollar
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Assoc
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.LevelPaths
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Topology.PathsThroughLevel
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Cuts at levels which separate the indices

A regular level of a height has a collar which deforms into it.  If the indices are at most two
below it and at least two above, the paths of either side with both ends in the level deform into
it; so the level is path connected, the arc of the piece runs, up to homotopy, through any of its
points with a half on each side, and the piece is cut there.

## Main results

* `FloerAnalysis.Piece.IsHeight.exists_collar_homotopy`: the collar;
* `FloerAnalysis.Piece.IsHeight.exists_halfPaths`: the two halves of the arc;
* `FloerAnalysis.Piece.IsHeight.exists_isCutVia_of_indices`, `exists_isCut_of_indices`: the cut;
* `FloerAnalysis.Piece.IsCutVia.exists_isCut_below`: the level moved down past regular values;
* `FloerAnalysis.Piece.IsOrdered.exists_isCut_three`: the three classes.
-/

open scoped Manifold ContDiff
open Set Function Manifold Topology

noncomputable section

namespace FloerAnalysis

namespace Piece

variable {X X' : BasedThreeManifold} {P : Piece X X'} {v : ℝ}

/-- A regular level has a collar which deforms into it without changing the sides. -/
theorem IsHeight.exists_collar_homotopy (h : P.IsHeight) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ x, P.fn x = v → ¬ IsCriticalPoint (𝓡∂ 4) P.fn x) :
    ∃ (O : Set P.cob.bordism.carrier) (H : ℝ × P.cob.bordism.carrier → P.cob.bordism.carrier),
      IsOpen O ∧ (∀ p, P.fn p = v → p ∈ O) ∧ ContinuousOn H (Icc 0 1 ×ˢ O) ∧
      (∀ p ∈ O, H (0, p) = p) ∧ (∀ p ∈ O, P.fn (H (1, p)) = v) ∧
      (∀ p ∈ O, ∀ s ∈ Icc (0 : ℝ) 1, P.fn p ≤ v → P.fn (H (s, p)) ≤ v) ∧
      ∀ p ∈ O, ∀ s ∈ Icc (0 : ℝ) 1, v < P.fn p → v ≤ P.fn (H (s, p)) := by
  classical
  obtain ⟨L, δ, β, hδ, -, -, hβ, hinj, -, hval, hcov⟩ :=
    P.cob.bordism.exists_bicollar_of_regular h.contMDiff
      (fun x hx => h.isInteriorPoint_of_mem_Ioo hx) hv.1 hv.2 hreg
  set S : Set (ℝ × L.carrier) := {p | |p.1| < δ}
  have hS : IsOpen S := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hloc : IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ β S := fun p => hβ p p.2
  have hcont : Continuous (S.domRestrict β) :=
    continuousOn_iff_continuous_domRestrict.1 hloc.contMDiffOn.continuousOn
  have hopen : IsOpenMap (S.domRestrict β) := isOpenMap_iff_nhds_le.2 fun p => by
    rw [Set.domRestrict_eq, ← Filter.map_map, map_nhds_subtype_val, hS.nhdsWithin_eq p.2,
      hloc.isLocalHomeomorphOn.map_nhds_eq p.2]
    exact le_rfl
  have hemb : IsOpenEmbedding (S.domRestrict β) :=
    .of_continuous_injective_isOpenMap hcont
      (fun p q e => Subtype.ext (hinj p.2 q.2 e)) hopen
  set e := hemb.isEmbedding.toHomeomorph
  have hshrink : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : S,
      (((1 - s) * p.1.1, p.1.2) : ℝ × L.carrier) ∈ S := fun s hs p => by
    show |(1 - s) * p.1.1| < δ
    rw [abs_mul, abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])).trans_lt p.2
  set H : ℝ × P.cob.bordism.carrier → P.cob.bordism.carrier := fun p =>
    if hp : p.2 ∈ range (S.domRestrict β) then
      β ((1 - p.1) * (e.symm ⟨p.2, hp⟩).1.1, (e.symm ⟨p.2, hp⟩).1.2) else p.2
  have hH : ∀ (s : ℝ) (q : S), H (s, β q) = β ((1 - s) * q.1.1, q.1.2) := fun s q => by
    have hq : β q ∈ range (S.domRestrict β) := ⟨q, rfl⟩
    have e' : e.symm ⟨β q, hq⟩ = q := e.symm_apply_eq.2 (Subtype.ext rfl)
    simp only [H]
    rw [dif_pos hq, e']
  refine ⟨range (S.domRestrict β), H, hemb.isOpen_range, fun p hp => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, hqp⟩ := hcov p (by simpa [hp] using hδ)
    exact ⟨⟨q, hq⟩, hqp⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun p : Icc (0 : ℝ) 1 ×ˢ range (S.domRestrict β) =>
        (⟨((1 - p.1.1) * (e.symm ⟨p.1.2, p.2.2⟩).1.1, (e.symm ⟨p.1.2, p.2.2⟩).1.2),
          hshrink _ p.2.1 _⟩ : S) := by fun_prop
    refine (hcont.comp hc).congr fun p => ?_
    simp only [H, Set.domRestrict_apply]
    rw [dif_pos p.2.2]
    rfl
  · rintro _ ⟨q, rfl⟩
    simp [Set.domRestrict_apply, hH]
  · rintro _ ⟨q, rfl⟩
    rw [Set.domRestrict_apply, hH, hval _ (by simpa using hδ)]
    simp
  · rintro _ ⟨q, rfl⟩ s hs hle
    rw [Set.domRestrict_apply, hval _ q.2] at hle
    rw [Set.domRestrict_apply, hH, hval _ (hshrink s hs q)]
    nlinarith [hs.2, (show q.1.1 ≤ 0 by linarith)]
  · rintro _ ⟨q, rfl⟩ s hs hlt
    rw [Set.domRestrict_apply, hval _ q.2] at hlt
    rw [Set.domRestrict_apply, hH, hval _ (hshrink s hs q)]
    nlinarith [hs.2, (show 0 < q.1.1 by linarith)]

/-- A height takes every value of the unit interval. -/
theorem IsHeight.exists_eq (h : P.IsHeight) (hv : v ∈ Icc (0 : ℝ) 1) : ∃ y, P.fn y = v :=
  intermediate_value_univ (P.cob.bordism.inEnd X.basepoint) (P.cob.bordism.outEnd X'.basepoint)
    h.contMDiff.continuous (by
      rwa [(h.eq_zero_iff _).2 (mem_range_self _), (h.eq_one_iff _).2 (mem_range_self _)])

variable (h : P.IsHeight) (hv : v ∈ Ioo (0 : ℝ) 1)
  (hreg : ∀ x, P.fn x = v → ¬ IsCriticalPoint (𝓡∂ 4) P.fn x)
  (hA : ∀ ⦃a b : P.cob.bordism.carrier⦄ (p : Path a b), P.fn a = v → P.fn b = v →
    (∀ t, P.fn (p t) ≤ v) → ∃ q : Path a b, (∀ t, P.fn (q t) = v) ∧ p.Homotopic q)
  (hB : ∀ ⦃a b : P.cob.bordism.carrier⦄ (p : Path a b), P.fn a = v → P.fn b = v →
    (∀ t, v ≤ P.fn (p t)) → ∃ q : Path a b, (∀ t, P.fn (q t) = v) ∧ p.Homotopic q)
include h hv hreg hA hB

/-- The level is path connected. -/
theorem IsHeight.isPathConnected_level : IsPathConnected {x | P.fn x = v} := by
  have : LocallyPathConnectedSpace P.cob.bordism.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) P.cob.bordism.carrier
  have : PathConnectedSpace P.cob.bordism.carrier :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨y, hy⟩ := h.exists_eq (Ioo_subset_Icc_self hv)
  obtain ⟨O, H, hO, hvO, hc, h0, h1, hle, hge⟩ := h.exists_collar_homotopy hv hreg
  exact Path.isPathConnected_level h.contMDiff.continuous hA hB hO hvO hc h0 h1 hle hge hy

/-- The arc runs, up to homotopy, through any point of the level with a half on each side. -/
theorem IsHeight.exists_halfPaths {y : P.cob.bordism.carrier} (hy : P.fn y = v) :
    ∃ (a : Path (P.cob.bordism.inEnd X.basepoint) y)
      (b : Path y (P.cob.bordism.outEnd X'.basepoint)),
      (∀ t, P.fn (a t) ≤ v) ∧ (∀ t, v ≤ P.fn (b t)) ∧ (a.trans b).Homotopic P.cob.arc := by
  have : LocallyPathConnectedSpace P.cob.bordism.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) P.cob.bordism.carrier
  have : PathConnectedSpace P.cob.bordism.carrier :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨O, H, hO, hvO, hc, h0, h1, hle, hge⟩ := h.exists_collar_homotopy hv hreg
  exact Path.exists_homotopic_trans_through h.contMDiff.continuous hA hB hO hvO hc h0 h1 hle hge
    hy P.cob.arc (((h.eq_zero_iff _).2 (mem_range_self _)).trans_le hv.1.le)
    (hv.2.trans_eq ((h.eq_one_iff _).2 (mem_range_self _)).symm)

/-- The two sides are path connected. -/
theorem IsHeight.isPathConnected_sides :
    IsPathConnected {x | P.fn x ≤ v} ∧ IsPathConnected {x | v ≤ P.fn x} := by
  have : LocallyPathConnectedSpace P.cob.bordism.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) P.cob.bordism.carrier
  have : PathConnectedSpace P.cob.bordism.carrier :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨O, H, hO, hvO, hc, h0, h1, hle, hge⟩ := h.exists_collar_homotopy hv hreg
  have hL := h.isPathConnected_level hv hreg hA hB
  obtain ⟨y, hy⟩ := h.exists_eq (Ioo_subset_Icc_self hv)
  refine ⟨⟨y, hy.le, fun {x} hx => ?_⟩, ⟨y, hy.ge, fun {x} hx => ?_⟩⟩
  · obtain ⟨a, -, ha, -, -⟩ := Path.exists_homotopic_trans_through h.contMDiff.continuous hA hB hO
      hvO hc h0 h1 hle hge hy
      (PathConnectedSpace.somePath x (P.cob.bordism.outEnd X'.basepoint)) hx
      (hv.2.trans_eq (h.apply_outEnd _).symm)
    exact JoinedIn.symm ⟨a, ha⟩
  · rcases eq_or_lt_of_le (show v ≤ P.fn x from hx) with hx' | hx'
    · exact (hL.joinedIn y hy x hx'.symm).mono fun z (hz : P.fn z = v) => hz.ge
    · obtain ⟨-, b, -, hb, -⟩ := Path.exists_homotopic_trans_through h.contMDiff.continuous hA hB
        hO hvO hc h0 h1 hle hge hy
        (PathConnectedSpace.somePath (P.cob.bordism.inEnd X.basepoint) x)
        ((h.apply_inEnd _).trans_le hv.1.le) hx'
      exact ⟨b, hb⟩

omit h hv hreg hA hB

/-- **A height is cut at a level which separates the indices.**  If the indices are at most two
below a regular level and at least two above, the level and the two sides are connected and the
piece is cut there, with any point of the level as middle base point. -/
theorem IsHeight.exists_isCutVia_of_indices (h : P.IsHeight) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ x, P.fn x = v → ¬ IsCriticalPoint (𝓡∂ 4) P.fn x)
    (hlow : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x < v → morseIndexB (𝓡∂ 4) P.fn x ≤ 2)
    (hhigh : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → v < P.fn x → 2 ≤ morseIndexB (𝓡∂ 4) P.fn x)
    {y : P.cob.bordism.carrier} (hy : P.fn y = v) :
    ∃ (Z : BasedThreeManifold) (Q₁ : Piece X Z) (Q₂ : Piece Z X')
      (j₁ : Q₁.cob.bordism.carrier → P.cob.bordism.carrier)
      (j₂ : Q₂.cob.bordism.carrier → P.cob.bordism.carrier),
      P.IsCutVia Q₁ Q₂ v j₁ j₂ ∧ Q₁.IsHeight ∧ Q₂.IsHeight ∧
      j₁ (Q₁.cob.bordism.outEnd Z.basepoint) = y := by
  have hreg' : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x ≠ v := fun x hx e => hreg x e hx
  have hA := fun ⦃a b⦄ (p : Path a b) ha hb =>
    h.exists_homotopic_level_of_le hv hreg' p ha hb hlow
  have hB := fun ⦃a b⦄ (p : Path a b) ha hb =>
    h.exists_homotopic_level_of_ge hv hreg' p ha hb hhigh
  obtain ⟨hS₁, hS₂⟩ := h.isPathConnected_sides hv hreg hA hB
  obtain ⟨a, b, ha, hb, hab⟩ := h.exists_halfPaths hv hreg hA hB hy
  obtain ⟨Z, Q₁, Q₂, j₁, j₂, hc, h₁, h₂, hj, -, -⟩ := h.exists_isCutVia hv.1 hv.2 hreg
    (h.isPathConnected_level hv hreg hA hB).isConnected hS₁.isConnected hS₂.isConnected hy a ha
    b hb hab
  exact ⟨Z, Q₁, Q₂, j₁, j₂, hc, h₁, h₂, hj⟩

/-- The cut at a level which separates the indices, with the indices of the parts. -/
theorem IsHeight.exists_isCut_of_indices (h : P.IsHeight) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ x, P.fn x = v → ¬ IsCriticalPoint (𝓡∂ 4) P.fn x) {s t : Set ℕ}
    (hs : ∀ i ∈ s, i ≤ 2) (ht : ∀ i ∈ t, 2 ≤ i)
    (hlow : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x < v → morseIndexB (𝓡∂ 4) P.fn x ∈ s)
    (hhigh : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → v < P.fn x → morseIndexB (𝓡∂ 4) P.fn x ∈ t) :
    ∃ (Z : BasedThreeManifold) (Q₁ : Piece X Z) (Q₂ : Piece Z X'),
      P.IsCut Q₁ Q₂ v ∧ Q₁.HasIndices s ∧ Q₂.HasIndices t := by
  obtain ⟨y, hy⟩ := h.exists_eq (Ioo_subset_Icc_self hv)
  obtain ⟨Z, Q₁, Q₂, j₁, j₂, hc, h₁, h₂, -⟩ := h.exists_isCutVia_of_indices hv hreg
    (fun x hx hxv => hs _ (hlow x hx hxv)) (fun x hx hxv => ht _ (hhigh x hx hxv)) hy
  exact ⟨Z, Q₁, Q₂, isCut_iff.2 ⟨j₁, j₂, hc⟩, hc.hasIndices_left h hreg h₁ hlow,
    hc.hasIndices_right h hreg h₂ hhigh⟩

/-- **An ordered height splits into the three classes.** -/
theorem IsOrdered.exists_isCut_three (h : P.IsOrdered) :
    ∃ (Y Z : BasedThreeManifold) (L : Piece X Y) (R : Piece Y X') (M : Piece Y Z) (H : Piece Z X')
      (j₁ : L.cob.bordism.carrier → P.cob.bordism.carrier)
      (j₂ : R.cob.bordism.carrier → P.cob.bordism.carrier)
      (k₁ : M.cob.bordism.carrier → R.cob.bordism.carrier)
      (k₂ : H.cob.bordism.carrier → R.cob.bordism.carrier) (w : ℝ),
      P.IsCutVia L R (1 / 3) j₁ j₂ ∧ R.IsHeight ∧ R.IsCutVia M H w k₁ k₂ ∧ w ∈ Ioo (0 : ℝ) 1 ∧
      (∀ x, (P.fn (j₂ x) = 2 / 3 ↔ R.fn x = w)) ∧
      L.HasIndices (block 0) ∧ M.HasIndices (block 1) ∧ H.HasIndices (block 2) := by
  obtain ⟨hP, ho⟩ := h
  have hv : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hle4 : ∀ x, morseIndexB (𝓡∂ 4) P.fn x ≤ 4 := fun x =>
    (morseIndex_le_finrank P.fn x).trans_eq finrank_euclideanSpace_fin
  have hreg : ∀ x, P.fn x = 1 / 3 → ¬ IsCriticalPoint (𝓡∂ 4) P.fn x := fun x hx hc => by
    obtain ⟨h₁, h₂, h₃⟩ := ho x hc
    rcases le_or_gt (morseIndexB (𝓡∂ 4) P.fn x) 1 with e | e
    · linarith [h₁ e]
    rcases (show 2 ≤ morseIndexB (𝓡∂ 4) P.fn x from e).eq_or_lt with e | e
    · linarith [(h₂ e.symm).1]
    · linarith [h₃ e]
  have hlow : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x < 1 / 3 →
      morseIndexB (𝓡∂ 4) P.fn x ≤ 1 := fun x hc hx => by
    obtain ⟨-, h₂, h₃⟩ := ho x hc
    by_contra e
    rcases (show 2 ≤ morseIndexB (𝓡∂ 4) P.fn x by omega).eq_or_lt with e | e
    · linarith [(h₂ e.symm).1]
    · linarith [h₃ e]
  have hhigh : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → 1 / 3 < P.fn x →
      2 ≤ morseIndexB (𝓡∂ 4) P.fn x := fun x hc hx => by
    by_contra e
    linarith [(ho x hc).1 (by omega)]
  obtain ⟨y, hy⟩ := hP.exists_eq (Ioo_subset_Icc_self hv)
  obtain ⟨Y, L, R, j₁, j₂, hcut, hL, hR, -⟩ := hP.exists_isCutVia_of_indices hv hreg
    (fun x hc hx => (hlow x hc hx).trans one_le_two) hhigh hy
  obtain ⟨φ, -, hd, hf⟩ := hcut.right.reparam
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  -- the upper level in the upper part
  obtain ⟨z, hz⟩ := hP.exists_eq (v := 2 / 3) (by norm_num)
  obtain ⟨r, hr⟩ : z ∈ range j₂ := hcut.right.range_eq ▸ (by rw [mem_ofPred_eq, hz]; norm_num)
  have hφw : φ (R.fn r) = 2 / 3 := by rw [← hf, hr, hz]
  have hw : R.fn r ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨(hR.mem_Icc r).1.lt_of_ne' fun e => ?_, (hR.mem_Icc r).2.lt_of_ne fun e => ?_⟩
    · obtain ⟨q, hq⟩ := (hR.eq_zero_iff r).1 e
      have := hcut.fn_seam q
      rw [hcut.seam, hq, hr, hz] at this
      norm_num at this
    · obtain ⟨q, hq⟩ := (hR.eq_one_iff r).1 e
      have := congrArg P.fn (hcut.apply_outEnd q)
      rw [hq, hr, hz, hP.apply_outEnd] at this
      norm_num at this
  have hR' : ∀ x, IsCriticalPoint (𝓡∂ 4) R.fn x →
      IsCriticalPoint (𝓡∂ 4) P.fn (j₂ x) ∧ 1 / 3 < P.fn (j₂ x) ∧
      morseIndexB (𝓡∂ 4) R.fn x = morseIndexB (𝓡∂ 4) P.fn (j₂ x) := fun x hx =>
    have hc := hcut.isCriticalPoint_right hP hreg hR x
    ⟨hc.1.1 hx, hc.2 hx⟩
  have hregR : ∀ x, R.fn x = R.fn r → ¬ IsCriticalPoint (𝓡∂ 4) R.fn x := fun x hx hc => by
    obtain ⟨hc', hgt, -⟩ := hR' x hc
    have hval : P.fn (j₂ x) = 2 / 3 := by rw [hf, hx, hφw]
    obtain ⟨-, h₂, h₃⟩ := ho _ hc'
    rcases (hhigh _ hc' hgt).eq_or_lt with e | e
    · linarith [(h₂ e.symm).2]
    · linarith [h₃ e]
  have hlowR : ∀ x, IsCriticalPoint (𝓡∂ 4) R.fn x → R.fn x < R.fn r →
      morseIndexB (𝓡∂ 4) R.fn x = 2 := fun x hc hx => by
    obtain ⟨hc', hgt, hi⟩ := hR' x hc
    have hval : P.fn (j₂ x) < 2 / 3 := by
      rw [hf, ← hφw]
      exact hm hx
    rw [hi]
    rcases (hhigh _ hc' hgt).eq_or_lt with e | e
    · exact e.symm
    · linarith [(ho _ hc').2.2 e]
  have hhighR : ∀ x, IsCriticalPoint (𝓡∂ 4) R.fn x → R.fn r < R.fn x →
      3 ≤ morseIndexB (𝓡∂ 4) R.fn x := fun x hc hx => by
    obtain ⟨hc', hgt, hi⟩ := hR' x hc
    have hval : 2 / 3 < P.fn (j₂ x) := by
      rw [hf, ← hφw]
      exact hm hx
    rw [hi]
    rcases (hhigh _ hc' hgt).eq_or_lt with e | e
    · linarith [((ho _ hc').2.1 e.symm).2]
    · exact e
  obtain ⟨Z, M, H, k₁, k₂, hcut', hM, hH, -⟩ := hR.exists_isCutVia_of_indices hw hregR
    (fun x hc hx => (hlowR x hc hx).le)
    (fun x hc hx => le_trans (by norm_num) (hhighR x hc hx)) (y := r) rfl
  refine ⟨Y, Z, L, R, M, H, j₁, j₂, k₁, k₂, R.fn r, hcut, hR, hcut', hw, fun x => ?_,
    hcut.hasIndices_left hP hreg hL fun x hc hx => ?_,
    hcut'.hasIndices_left hR hregR hM fun x hc hx => ?_,
    hcut'.hasIndices_right hR hregR hH fun x hc hx => ?_⟩
  · rw [hf, ← hφw]
    exact hm.injective.eq_iff
  · have := hlow x hc hx
    simp only [block, Matrix.cons_val_zero, mem_insert_iff, mem_singleton_iff]
    omega
  · simpa [block] using hlowR x hc hx
  · have := hhighR x hc hx
    have := (hR' x hc).2.2 ▸ hle4 (j₂ x)
    simp only [block, Matrix.cons_val, mem_insert_iff, mem_singleton_iff]
    omega

/-- **The level is moved down** past values without critical points. -/
theorem IsCutVia.exists_isCut_below {Y : BasedThreeManifold} {A : Piece X Y} {B : Piece Y X'}
    {j₁ : A.cob.bordism.carrier → P.cob.bordism.carrier}
    {j₂ : B.cob.bordism.carrier → P.cob.bordism.carrier} (hc : P.IsCutVia A B v j₁ j₂)
    (hP : P.IsHeight) (hA : A.IsHeight) (hB : B.IsHeight) {s t : Set ℕ} (hs : ∀ i ∈ s, i ≤ 2)
    (hAs : A.HasIndices s) (hBt : B.HasIndices t) {u : ℝ} (hu : 0 < u) (huv : u < v)
    (hno : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x ∉ Icc u v) :
    ∃ (Z : BasedThreeManifold) (A' : Piece X Z) (S : Piece Z Y) (B' : Piece Z X') (a b : ℝ),
      P.IsCut A' B' u ∧ A'.HasIndices s ∧ B'.HasIndices t ∧ A.IsCut A' S a ∧ B'.IsCut S B b ∧
      S.HasIndices ∅ := by
  have hregv : ∀ x, P.fn x = v → ¬ IsCriticalPoint (𝓡∂ 4) P.fn x := fun x hx h' =>
    hno x h' ⟨by linarith, hx.le⟩
  have hregu : ∀ x, P.fn x = u → ¬ IsCriticalPoint (𝓡∂ 4) P.fn x := fun x hx h' =>
    hno x h' ⟨hx.ge, by linarith⟩
  have hv1 : v ≤ 1 := by
    rw [← hc.fn_seam Y.basepoint]
    exact (hP.mem_Icc _).2
  obtain ⟨z, hz⟩ := hP.exists_eq (v := u) ⟨hu.le, huv.le.trans hv1⟩
  obtain ⟨r, hr⟩ : z ∈ range j₁ := hc.left.range_eq ▸ (by rw [mem_ofPred_eq, hz]; exact huv.le)
  obtain ⟨φ, -, hd, hf⟩ := hc.left.reparam
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  have hφr : φ (A.fn r) = u := by rw [← hf, hr, hz]
  have ha : A.fn r ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨(hA.mem_Icc r).1.lt_of_ne' fun e => ?_, (hA.mem_Icc r).2.lt_of_ne fun e => ?_⟩
    · obtain ⟨q, hq⟩ := (hA.eq_zero_iff r).1 e
      have := congrArg P.fn (hc.apply_inEnd q)
      rw [hq, hr, hz, hP.apply_inEnd] at this
      exact hu.ne' this
    · obtain ⟨q, hq⟩ := (hA.eq_one_iff r).1 e
      have := hc.fn_seam q
      rw [hq, hr, hz] at this
      exact huv.ne this
  have hA' : ∀ x, IsCriticalPoint (𝓡∂ 4) A.fn x → A.fn x < A.fn r := fun x hx => by
    obtain ⟨hiff, hside⟩ := hc.isCriticalPoint_left hP hregv hA x
    by_contra e
    have : u ≤ P.fn (j₁ x) := by
      rw [hf, ← hφr]
      exact hm.monotone (not_lt.1 e)
    exact hno _ (hiff.1 hx) ⟨this, (hside hx).1.le⟩
  obtain ⟨Z, A', S, k₁, k₂, hk, hA'h, hS, hy⟩ := hA.exists_isCutVia_of_indices ha
    (fun x hx hxc => (hA' x hxc).ne hx) (fun x hx _ => hs _ (hAs.2 x hx))
    (fun x hx hxr => absurd (hA' x hx) hxr.not_gt) (y := r) rfl
  obtain ⟨B', l₂, b, m₁, m₂, hB', hcut, hcut'⟩ :=
    hc.exists_assoc_left hP hA hB hA'h hS hk
  rw [hy, hr, hz] at hcut
  refine ⟨Z, A', S, B', A.fn r, b, isCut_iff.2 ⟨_, _, hcut⟩,
    hk.hasIndices_left hA (fun x hx hxc => (hA' x hxc).ne hx) hA'h fun x hx _ => hAs.2 x hx,
    hcut.hasIndices_right hP hregu hB' fun x hx hxu => ?_, isCut_iff.2 ⟨_, _, hk⟩,
    isCut_iff.2 ⟨_, _, hcut'⟩,
    hk.hasIndices_right hA (fun x hx hxc => (hA' x hxc).ne hx) hS fun x hx hxr =>
      absurd (hA' x hx) hxr.not_gt⟩
  have hxv : v < P.fn x := not_le.1 fun e => hno x hx ⟨hxu.le, e⟩
  obtain ⟨w, rfl⟩ : x ∈ range j₂ := hc.right.range_eq ▸ hxv.le
  obtain ⟨hiff, hside⟩ := hc.isCriticalPoint_right hP hregv hB w
  exact (hside (hiff.2 hx)).2 ▸ hBt.2 w (hiff.2 hx)

end Piece

end FloerAnalysis
