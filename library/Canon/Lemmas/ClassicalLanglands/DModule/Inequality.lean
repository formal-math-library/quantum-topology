import Canon.Lemmas.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.ClassicalLanglands.DModule.ChartLocus
import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount

/-!
# Bernstein's inequality for D-modules

Every component of the characteristic variety of a coherent `D_X`-module that lies over the part
of dimension `n` has dimension at least `n`, and the module is holonomic exactly when, on each
affine open with coordinates, its sections have a characteristic variety no bigger than the number
of coordinates.

## Main results

* `ClassicalLanglands.le_topologicalKrullDim_component`: Bernstein's inequality.
* `ClassicalLanglands.isHolonomicDModule_iff`: holonomicity in charts.
-/

universe u

noncomputable section

/-- The empty space has dimension `⊥`. -/
theorem topologicalKrullDim_eq_bot_of_isEmpty {T : Type*} [TopologicalSpace T] [IsEmpty T] :
    topologicalKrullDim T = ⊥ :=
  Order.krullDim_eq_bot_iff.2 ⟨fun Z => isEmptyElim Z.2.nonempty.some⟩

/-- The zero module has a characteristic variety of every dimension. -/
theorem DifferentialFrame.hasCharDimLE_of_subsingleton {R D : Type*} [CommRing R] [Ring D] {n : ℕ}
    (Φ : DifferentialFrame R D n) (M : Type*) [AddCommGroup M] [Module D M] [Subsingleton M]
    (d : ℕ) : Φ.HasCharDimLE M d :=
  ⟨inferInstance, fun G _ P hP hle => (hP.ne_top (top_le_iff.1
    ((Module.annihilator_eq_top_iff.2 (G.subsingleton_gr_iff.2 ‹_›)).ge.trans hle))).elim⟩

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Topology Opposite

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] in
/-- Affine opens with coordinates are a basis. -/
theorem exists_affineOpens_coordinateSystem_le {x : X.left} {W : X.left.Opens} (hx : x ∈ W) :
    ∃ U : X.left.affineOpens, U.1 ≤ W ∧ x ∈ U.1 ∧
      ∃ m : ℕ, Nonempty (CoordinateSystem k Γ(X.left, U.1) (Fin m)) := by
  obtain ⟨V, hxV, hV, m, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X x
  obtain ⟨g, hgW, hxg⟩ := hV.exists_basicOpen_le (V := W) ⟨x, hx⟩ hxV
  exact ⟨⟨X.left.basicOpen g, hV.basicOpen g⟩, hgW, hxg, m,
    ⟨basicOpenCoordinates X hV g c⟩⟩

omit [CharZero k] in
/-- A sheaf is zero on an open if it has no sections on the affine opens with coordinates in it. -/
theorem isZeroOn_of_subsingleton {W : X.left.Opens}
    (h : ∀ (U : X.left.affineOpens) (m : ℕ), CoordinateSystem k Γ(X.left, U.1) (Fin m) →
      U.1 ≤ W → Subsingleton (dSections M U.1)) : IsZeroOn M W := by
  intro V hV
  refine ⟨fun s t => ?_⟩
  let F := (forgetAction X).obj M
  choose U hU hxU hc using fun x : V => exists_affineOpens_coordinateSystem_le (k := k) x.2
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, F.isSheaf⟩ (fun x => (U x).1) V
    (fun x => homOfLE (hU x)) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩) s t fun x => ?_
  obtain ⟨m, ⟨c⟩⟩ := hc x
  exact @Subsingleton.elim _ (h (U x) m c ((hU x).trans hV)) _ _

omit [CharZero k] [Smooth X.hom] in
theorem preimage_characteristicVarietyOver {U : X.left.affineOpens} {W : X.left.Opens}
    (hUW : U.1 ≤ W) :
    cotangentChart X U ⁻¹' characteristicVarietyOver M W =
      cotangentChart X U ⁻¹' characteristicVariety M := by
  refine Set.ext fun p => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [Set.mem_preimage, cotangentProjection_cotangentChart]
  exact hUW (cotangentChartBase_mem X U p)

theorem topologicalKrullDim_preimage_le {U : X.left.affineOpens} {W : X.left.Opens}
    (hUW : U.1 ≤ W) :
    topologicalKrullDim (cotangentChart X U ⁻¹' characteristicVariety M) ≤
      topologicalKrullDim (characteristicVarietyOver M W) := by
  rw [← preimage_characteristicVarietyOver hUW]
  exact ((isOpenEmbedding_cotangentChart U).restrictPreimage _).isInducing.topologicalKrullDim_le

/-- The characteristic variety over an open is at least as big as each chart inside it. -/
theorem topologicalKrullDim_characteristicLocus_le (hM : IsCoherentDModule M)
    {U : X.left.affineOpens} {W : X.left.Opens} (hUW : U.1 ≤ W) :
    topologicalKrullDim (characteristicLocus X U.1 (dSections M U.1)) ≤
      topologicalKrullDim (characteristicVarietyOver M W) := by
  rw [← cotangentChart_preimage_characteristicVariety hM]
  exact topologicalKrullDim_preimage_le hUW

/-- **Bernstein's inequality.** A component of the characteristic variety which meets the part of
dimension `n` has dimension at least `n`. -/
theorem le_topologicalKrullDim_component (hM : IsCoherentDModule M)
    {C : Set (characteristicVariety M)}
    (hC : C ∈ irreducibleComponents (characteristicVariety M)) {n : ℕ}
    {x : characteristicVariety M} (hx : x ∈ C)
    (hn : cotangentProjection X x.1 ∈ dimensionLocus X n) :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim C := by
  obtain ⟨U, -, hxU, m, ⟨c⟩⟩ := exists_affineOpens_coordinateSystem_le (k := k)
    (W := ⊤) (x := cotangentProjection X x.1) trivial
  obtain rfl := coordinateSystem_card_eq U.2 c hxU hn
  have hrange : x.1 ∈ Set.range (cotangentChart X U) := by
    rw [range_cotangentChart]
    exact hxU
  obtain ⟨D, hD, hDC⟩ := exists_irreducibleComponent_preimage_le
    (isOpenEmbedding_cotangentChart U) hC ⟨x, hx, hrange⟩
  have := hM.finite U.2
  revert hD hDC D
  rw [cotangentChart_preimage_sectionsModule hM U]
  exact fun D hD hDC =>
    (le_topologicalKrullDim_of_mem_irreducibleComponents U.2 c hD).trans hDC

/-- A coherent module which is not zero on the part of dimension `n` has a characteristic variety
of dimension at least `n` there. -/
theorem le_topologicalKrullDim_characteristicVarietyOver (hM : IsCoherentDModule M) {n : ℕ}
    (h : ¬ IsZeroOn M (dimensionLocus X n)) :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim (characteristicVarietyOver M (dimensionLocus X n)) := by
  contrapose! h
  refine isZeroOn_of_subsingleton fun U m c hUW => ?_
  by_contra hne
  rw [not_subsingleton_iff_nontrivial] at hne
  have := hM.finite U.2
  obtain ⟨p, hp⟩ := characteristicLocus_nonempty (N := sectionsModule X M U.1) U.2 c
  obtain rfl := coordinateSystem_card_eq U.2 c (cotangentChartBase_mem X U p)
    (hUW (cotangentChartBase_mem X U p))
  have hcomp := le_topologicalKrullDim_of_mem_irreducibleComponents U.2 c
    (irreducibleComponent_mem_irreducibleComponents
      (⟨p, hp⟩ : characteristicLocus X U.1 (sectionsModule X M U.1)))
  have hle := topologicalKrullDim_preimage_le (M := M) hUW
  rw [cotangentChart_preimage_sectionsModule hM] at hle
  exact h.not_ge ((hcomp.trans (topologicalKrullDim_subspace_le _ _)).trans hle)

/-- Charts around all points of an open bound the characteristic variety over it. -/
theorem topologicalKrullDim_characteristicVarietyOver_le {W : X.left.Opens} {d : ℕ}
    (h : ∀ x ∈ W, ∃ U : X.left.affineOpens, x ∈ U.1 ∧
      topologicalKrullDim (cotangentChart X U ⁻¹' characteristicVariety M) ≤ d) :
    topologicalKrullDim (characteristicVarietyOver M W) ≤ d := by
  choose U hxU hd using fun x : W => h x x.2
  refine topologicalKrullDim_le_of_subset_iUnion_range (fun x => cotangentChart X (U x))
    (fun x => isOpenEmbedding_cotangentChart (U x)) (fun p hp => ?_) fun x =>
      (IsEmbedding.inclusion fun q hq => hq.1).isInducing.topologicalKrullDim_le.trans (hd x)
  refine Set.mem_iUnion.2 ⟨⟨_, hp.2⟩, ?_⟩
  rw [range_cotangentChart]
  exact hxU ⟨_, hp.2⟩

/-- A coherent module is holonomic if each point has a chart in which the characteristic variety is
no bigger than the number of coordinates. -/
theorem isHolonomicDModule_of_topologicalKrullDim_le (hM : IsCoherentDModule M)
    (h : ∀ x : X.left, ∃ (U : X.left.affineOpens) (m : ℕ)
      (_ : CoordinateSystem k Γ(X.left, U.1) (Fin m)), x ∈ U.1 ∧
        topologicalKrullDim (cotangentChart X U ⁻¹' characteristicVariety M) ≤ m) :
    IsHolonomicDModule M := by
  refine ⟨hM, fun n => or_iff_not_imp_left.2 fun hne =>
    le_antisymm (topologicalKrullDim_characteristicVarietyOver_le fun x hx => ?_)
      (le_topologicalKrullDim_characteristicVarietyOver hM hne)⟩
  obtain ⟨U, m, c, hxU, hd⟩ := h x
  rw [coordinateSystem_card_eq U.2 c hxU hx] at hd
  exact ⟨U, hxU, hd⟩

/-- On an affine open with coordinates the characteristic variety has dimension at most `d` if and
only if the sections have this bound for the frame. -/
theorem hasCharDimLE_iff_topologicalKrullDim_le (hM : IsCoherentDModule M)
    {U : X.left.affineOpens} {m : ℕ} (c : CoordinateSystem k Γ(X.left, U.1) (Fin m)) {d : ℕ} :
    (differentialFrameOn X U.2 c).HasCharDimLE (dSections M U.1) d ↔
      topologicalKrullDim (cotangentChart X U ⁻¹' characteristicVariety M) ≤ d := by
  rw [cotangentChart_preimage_characteristicVariety hM]
  have : Module.Finite (differentialOperatorsOn X U.1) (dSections M U.1) := hM.finite U.2
  exact (topologicalKrullDim_characteristicLocus_le_iff U.2 c).symm

/-- The characteristic variety over an open has dimension at most `d` if and only if the sections
on each affine open with coordinates in it have this bound for the frame. -/
theorem topologicalKrullDim_characteristicVarietyOver_le_iff (hM : IsCoherentDModule M)
    {W : X.left.Opens} {d : ℕ} :
    topologicalKrullDim (characteristicVarietyOver M W) ≤ d ↔
      ∀ (U : X.left.affineOpens) (m : ℕ) (c : CoordinateSystem k Γ(X.left, U.1) (Fin m)),
        U.1 ≤ W → (differentialFrameOn X U.2 c).HasCharDimLE (dSections M U.1) d := by
  refine ⟨fun h _ _ c hUW => (hasCharDimLE_iff_topologicalKrullDim_le hM c).2
    ((topologicalKrullDim_preimage_le hUW).trans h),
    fun h => topologicalKrullDim_characteristicVarietyOver_le fun x hx => ?_⟩
  obtain ⟨U, hUW, hxU, m, ⟨c⟩⟩ := exists_affineOpens_coordinateSystem_le (k := k) hx
  have hd := h U m c hUW
  exact ⟨U, hxU, (hasCharDimLE_iff_topologicalKrullDim_le hM c).1 hd⟩

/-- A coherent module is holonomic if and only if on each affine open with `m` coordinates its
sections have a characteristic variety of dimension at most `m`. -/
theorem isHolonomicDModule_iff :
    IsHolonomicDModule M ↔ IsCoherentDModule M ∧
      ∀ (U : X.left.affineOpens) (m : ℕ) (c : CoordinateSystem k Γ(X.left, U.1) (Fin m)),
        (differentialFrameOn X U.2 c).HasCharDimLE (dSections M U.1) m := by
  refine ⟨fun ⟨hM, h⟩ => ⟨hM, fun U m c => ?_⟩, fun ⟨hM, h⟩ =>
    isHolonomicDModule_of_topologicalKrullDim_le hM fun x => ?_⟩
  · have := smooth_sections (k := k) U.2
    have hUW := le_dimensionLocus_of_coordinateSystem U.2 c
    rcases h m with h0 | hm
    · have : Subsingleton (dSections M U.1) := h0 U.1 hUW
      exact (differentialFrameOn X U.2 c).hasCharDimLE_of_subsingleton _ m
    · exact (topologicalKrullDim_characteristicVarietyOver_le_iff hM).1 hm.le U m c hUW
  · obtain ⟨U, -, hxU, m, ⟨c⟩⟩ := exists_affineOpens_coordinateSystem_le (k := k) (x := x)
      (W := ⊤) trivial
    have hd := h U m c
    exact ⟨U, m, c, hxU, (hasCharDimLE_iff_topologicalKrullDim_le hM c).1 hd⟩

end ClassicalLanglands
