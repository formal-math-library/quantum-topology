/-
The two sheets of a three-fold model over a small neighbourhood of a branch point.
-/
import Canon.Lemmas.BranchedCover.FlatChartLift
import Canon.Lemmas.BranchedCover.ThreeFold.Model
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# The sheets of a three-fold model near the branch set

Let `p : M → X` be a three-fold model over `K` with `M` compact and `X` Hausdorff.  Over a small
open neighbourhood `W` of a point of `K` the preimage falls into two disjoint open sheets: a
folded one, on which `p` is a double branched covering of `W`, and a plain one, which `p` maps
homeomorphically onto `W`.

## Main definitions

* `BranchedCover.SheetPair p K W`: the two sheets over `W`.

## Main results

* `BranchedCover.IsThreeFoldModel.exists_sheetPair`: small neighbourhoods have such sheets.
-/

open Set Topology Metric

noncomputable section

namespace BranchedCover

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {K : Set X}

/-- The two sheets of `p` over the open set `W`: a folded sheet, on which `p` is a double
branched covering of `W` along `K`, and a plain sheet, mapped bijectively. -/
structure SheetPair (p : M → X) (K : Set X) (W : Set X) where
  /-- The folded sheet. -/
  fold : Set M
  /-- The plain sheet. -/
  flat : Set M
  isOpen_base : IsOpen W
  isOpen_fold : IsOpen fold
  isOpen_flat : IsOpen flat
  disjoint : Disjoint fold flat
  union_eq : fold ∪ flat = p ⁻¹' W
  bijOn_flat : BijOn p flat W
  isOpenMap_flat : ∀ O ⊆ flat, IsOpen O → IsOpen (p '' O)
  isDoubleBranchedCover : ∀ h : MapsTo p fold W,
    Manifold3.IsDoubleBranchedCover h.restrict (Subtype.val ⁻¹' K)

/-- The folded sheet lies over the base. -/
theorem SheetPair.mapsTo_fold {W : Set X} (s : SheetPair p K W) : MapsTo p s.fold W :=
  fun _ hx => (s.union_eq.subset (Or.inl hx) : _)

/-- In a pair of charts of a branching index the preimage of a small neighbourhood of the branch
point, within the chart upstairs, lies in a given neighbourhood of the point. -/
theorem exists_nhds_source_inter_subset {x : M} {m : ℕ} (hm : 0 < m)
    {e : OpenPartialHomeomorph M (ℂ × ℝ)} {f : OpenPartialHomeomorph X (ℂ × ℝ)}
    (hx : x ∈ e.source)
    (hmaps : MapsTo p e.source f.source) (hex : e x = (0, 0))
    (hef : ∀ y ∈ e.source, f (p y) = ((e y).1 ^ m, (e y).2)) {O : Set M} (hO : IsOpen O)
    (hxO : x ∈ O) :
    ∃ W ⊆ f.source, IsOpen W ∧ p x ∈ W ∧ e.source ∩ p ⁻¹' W ⊆ O := by
  have h0 : ((0 : ℂ), (0 : ℝ)) ∈ e.target ∩ e.symm ⁻¹' O := by
    refine ⟨hex ▸ e.map_source hx, ?_⟩
    rw [mem_preimage, ← hex, e.left_inv hx]
    exact hxO
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hO) _ h0
  set s : ℝ := min r 1 with hs
  have hs0 : 0 < s := lt_min hr one_pos
  refine ⟨f.source ∩ f ⁻¹' ball 0 (s ^ m), inter_subset_left,
    f.isOpen_inter_preimage isOpen_ball, ⟨hmaps hx, ?_⟩, ?_⟩
  · rw [mem_preimage, hef x hx, hex, zero_pow hm.ne']
    exact mem_ball_self (pow_pos hs0 m)
  · rintro y ⟨hye, -, hy⟩
    rw [mem_preimage, hef y hye, mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff,
      norm_pow] at hy
    have h1 : ‖(e y).1‖ < s := lt_of_pow_lt_pow_left₀ m hs0.le hy.1
    have h2 : ‖(e y).2‖ < s :=
      hy.2.trans_le (pow_le_of_le_one hs0.le (min_le_right r 1) hm.ne')
    have h3 : e y ∈ e.target ∩ e.symm ⁻¹' O := hrO <| by
      rw [mem_ball, dist_eq_norm, show (((0 : ℂ), (0 : ℝ)) : ℂ × ℝ) = 0 from rfl, sub_zero,
        Prod.norm_def]
      exact max_lt (h1.trans_le (min_le_left r 1)) (h2.trans_le (min_le_left r 1))
    have h4 : e.symm (e y) ∈ O := h3.2
    rwa [e.left_inv hye] at h4

/-- A chart in which `p` is `(z, t) ↦ (z, t)` maps bijectively onto the chart below. -/
theorem bijOn_source_of_pow_one {e : OpenPartialHomeomorph M (ℂ × ℝ)}
    {f : OpenPartialHomeomorph X (ℂ × ℝ)} (het : e.target = branchingCylinder)
    (hft : f.target = branchingCylinder) (hmaps : MapsTo p e.source f.source)
    (hef : ∀ y ∈ e.source, f (p y) = ((e y).1 ^ 1, (e y).2)) :
    BijOn p e.source f.source := by
  have hef' : ∀ y ∈ e.source, f (p y) = e y := fun y hy => by rw [hef y hy, pow_one]
  refine ⟨hmaps, fun y hy y' hy' h => ?_, fun w hw => ?_⟩
  · exact e.injOn hy hy' (by rw [← hef' y hy, ← hef' y' hy', h])
  · have h1 : f w ∈ e.target := by rw [het, ← hft]; exact f.map_source hw
    refine ⟨e.symm (f w), e.map_target h1, f.injOn (hmaps (e.map_target h1)) hw ?_⟩
    rw [hef' _ (e.map_target h1), e.right_inv h1]

/-- A chart restricted to a nonempty open subset of its domain, as a chart of the subspace. -/
theorem exists_subtype_chart {W : Set X} (hW : IsOpen W) [Nonempty ↥W]
    (f : OpenPartialHomeomorph X (ℂ × ℝ)) (hWf : W ⊆ f.source) :
    ∃ e' : OpenPartialHomeomorph ↥W (ℂ × ℝ),
      e'.source = univ ∧ e'.target = f '' W ∧ ∀ w : ↥W, e' w = f w := by
  have hj : IsOpenEmbedding fun w : ↥W => f w := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (f.continuousOn.comp_continuous continuous_subtype_val fun w => hWf w.2)
      (fun w w' h => Subtype.ext (f.injOn (hWf w.2) (hWf w'.2) h)) fun O hO => ?_
    rw [show (fun w : ↥W => f w) '' O = f '' (Subtype.val '' O) from (image_image _ _ _).symm]
    exact f.isOpen_image_of_subset_source (hW.isOpenMap_subtype_val O hO)
      (image_subset_iff.2 fun w _ => hWf w.2)
  refine ⟨hj.toOpenPartialHomeomorph _, rfl, ?_, fun w => rfl⟩
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_target, image_eq_range]

/-- **The sheets exist over small neighbourhoods.**  Every point of the branch set has an open
neighbourhood, inside any given one, over which the model has a folded and a plain sheet, with
the points of index `2` and `1` in them. -/
theorem IsThreeFoldModel.exists_sheetPair [CompactSpace M] [T2Space M] [T2Space X]
    (h : IsThreeFoldModel p K) {y : X} (hy : y ∈ K) {V : Set X} (hV : IsOpen V) (hyV : y ∈ V) :
    ∃ W ⊆ V, y ∈ W ∧ Nonempty (SheetPair p K W) := by
  obtain ⟨x₂, x₁, hne, hfib, h₂, h₁⟩ := h.exists_pair y hy
  have hp₂ : p x₂ = y := by
    have : x₂ ∈ p ⁻¹' {y} := by rw [hfib]; exact mem_insert _ _
    exact this
  have hp₁ : p x₁ = y := by
    have : x₁ ∈ p ⁻¹' {y} := by rw [hfib]; exact mem_insert_of_mem _ rfl
    exact this
  obtain ⟨O₂, O₁, hO₂, hO₁, hx₂O, hx₁O, hOO⟩ := t2_separation hne
  obtain ⟨-, e₂, f₂, hmaps₂, -, hx₂, het₂, hft₂, hex₂, hef₂, hfB₂⟩ := h₂
  obtain ⟨-, e₁, f₁, hmaps₁, -, hx₁, het₁, hft₁, hex₁, hef₁, hfB₁⟩ := h₁
  obtain ⟨W₂, hW₂f, hW₂o, hyW₂, hW₂sub⟩ := exists_nhds_source_inter_subset two_pos hx₂
    hmaps₂ hex₂ hef₂ hO₂ hx₂O
  obtain ⟨W₁, hW₁f, hW₁o, hyW₁, hW₁sub⟩ := exists_nhds_source_inter_subset one_pos hx₁
    hmaps₁ hex₁ hef₁ hO₁ hx₁O
  rw [hp₂] at hyW₂
  rw [hp₁] at hyW₁
  -- over a small neighbourhood there are no further points
  have hclosed : IsClosed (p '' (e₂.source ∪ e₁.source)ᶜ) :=
    h.continuous.isClosedMap _ (e₂.open_source.union e₁.open_source).isClosed_compl
  have hyc : y ∉ p '' (e₂.source ∪ e₁.source)ᶜ := by
    rintro ⟨x, hx, hxy⟩
    have : x ∈ p ⁻¹' {y} := hxy
    rw [hfib] at this
    rcases this with rfl | rfl
    exacts [hx (Or.inl hx₂), hx (Or.inr hx₁)]
  set W := V ∩ W₂ ∩ W₁ ∩ (p '' (e₂.source ∪ e₁.source)ᶜ)ᶜ with hWdef
  have hWo : IsOpen W := ((hV.inter hW₂o).inter hW₁o).inter hclosed.isOpen_compl
  have hyW : y ∈ W := ⟨⟨⟨hyV, hyW₂⟩, hyW₁⟩, hyc⟩
  have : Nonempty ↥W := ⟨⟨y, hyW⟩⟩
  have hWf₂ : W ⊆ f₂.source := fun w hw => hW₂f hw.1.1.2
  have hWf₁ : W ⊆ f₁.source := fun w hw => hW₁f hw.1.2
  set fold := e₂.source ∩ p ⁻¹' W
  set flat := e₁.source ∩ p ⁻¹' W
  have hbij₁ := bijOn_source_of_pow_one het₁ hft₁ hmaps₁ hef₁
  have hdisj : Disjoint fold flat :=
    disjoint_left.2 fun x hx₂' hx₁' => disjoint_left.1 hOO
      (hW₂sub ⟨hx₂'.1, hx₂'.2.1.1.2⟩) (hW₁sub ⟨hx₁'.1, hx₁'.2.1.2⟩)
  have hunion : fold ∪ flat = p ⁻¹' W := by
    refine subset_antisymm (union_subset inter_subset_right inter_subset_right) fun x hx => ?_
    by_contra hc
    refine hx.2 ⟨x, fun hxe => hc (hxe.imp (fun h => ⟨h, hx⟩) fun h => ⟨h, hx⟩), rfl⟩
  have hbij : BijOn p flat W :=
    ⟨fun x hx => hx.2, fun x hx x' hx' => hbij₁.injOn hx.1 hx'.1, fun w hw => by
      obtain ⟨x, hx, rfl⟩ := hbij₁.surjOn (hWf₁ hw)
      exact ⟨x, ⟨hx, hw⟩, rfl⟩⟩
  refine ⟨W, fun w hw => hw.1.1.1, hyW, ⟨{
    fold := fold
    flat := flat
    isOpen_base := hWo
    isOpen_fold := e₂.open_source.inter (hWo.preimage h.continuous)
    isOpen_flat := e₁.open_source.inter (hWo.preimage h.continuous)
    disjoint := hdisj
    union_eq := hunion
    bijOn_flat := hbij
    isOpenMap_flat := fun O hOsub hO => by
      have hOe : O ⊆ e₁.source := fun x hx => (hOsub hx).1
      rw [show p '' O = f₁.symm '' (e₁ '' O) by
        rw [image_image]
        refine image_congr fun x hx => ?_
        have h1 := hef₁ x (hOe hx)
        rw [pow_one] at h1
        exact (f₁.left_inv (hmaps₁ (hOe hx))).symm.trans (congrArg f₁.symm h1)]
      exact f₁.symm.isOpen_image_of_subset_source (e₁.isOpen_image_of_subset_source hO hOe)
        (by
          rw [f₁.symm_source, hft₁, ← het₁]
          exact (image_mono hOe).trans e₁.image_source_eq_target.subset)
    isDoubleBranchedCover := fun hmap => ?_ }⟩⟩
  set q := hmap.restrict
  have hq : Continuous q := (h.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨e', he's, he't, he'⟩ := exists_subtype_chart hWo f₂ hWf₂
  have hfo : IsOpen fold := e₂.open_source.inter (hWo.preimage h.continuous)
  have : Nonempty ↥fold := ⟨⟨x₂, hx₂, show p x₂ ∈ W from hp₂.symm ▸ hyW⟩⟩
  obtain ⟨e, hes, het, he⟩ := exists_subtype_chart hfo e₂ inter_subset_left
  have htgt : e.target = (fun u : ℂ × ℝ => (u.1 ^ 2, u.2)) ⁻¹' (f₂ '' W) := by
    rw [het]
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨p x, hx.2, hef₂ x hx.1⟩
    · rintro ⟨v, hv, hveq⟩
      have hu : u ∈ e₂.target := by
        rw [het₂, mem_branchingCylinder]
        have h5 : f₂ v ∈ branchingCylinder := hft₂ ▸ f₂.map_source (hWf₂ hv)
        rw [hveq, mem_branchingCylinder, norm_pow] at h5
        exact ⟨lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [one_pow]; exact h5.1), h5.2⟩
      refine ⟨e₂.symm u, ⟨e₂.map_target hu, ?_⟩, e₂.right_inv hu⟩
      show p (e₂.symm u) ∈ W
      have h6 : p (e₂.symm u) = v := f₂.injOn (hmaps₂ (e₂.map_target hu)) (hWf₂ hv) (by
        rw [hef₂ _ (e₂.map_target hu), e₂.right_inv hu, hveq])
      rw [h6]
      exact hv
  refine ⟨fun w hw => ?_, fun w _ => ?_⟩
  · -- off the branch set
    let g : ↥W ≃ₜ ↥(f₂ '' W) :=
      ((Homeomorph.Set.univ ↥W).symm.trans ((Homeomorph.setCongr he's.symm).trans
        e'.toHomeomorphSourceTarget)).trans (Homeomorph.setCongr he't)
    let T : ↥fold ≃ₜ ↥((fun u : ℂ × ℝ => (u.1 ^ 2, u.2)) ⁻¹' (f₂ '' W)) :=
      ((Homeomorph.Set.univ ↥fold).symm.trans ((Homeomorph.setCongr hes.symm).trans
        e.toHomeomorphSourceTarget)).trans (Homeomorph.setCongr htgt)
    have hgw : (g w : ℂ × ℝ) = f₂ w := he' w
    have hcov : IsEvenlyCovered
        ((f₂ '' W).restrictPreimage fun u : ℂ × ℝ => (u.1 ^ 2, u.2)) (g w) (Fin 2) :=
      IsEvenlyCovered.restrictPreimage _ (g w).2
        (isEvenlyCovered_sqModel fun h0 => hw ((hfB₂ w (hWf₂ w.2)).2 (hgw ▸ h0)))
    have hcomp : q = g.symm ∘ ((f₂ '' W).restrictPreimage fun u : ℂ × ℝ => (u.1 ^ 2, u.2)) ∘ T := by
      funext x
      rw [Function.comp_apply, eq_comm, Homeomorph.symm_apply_eq]
      refine Subtype.ext ?_
      show ((e x).1 ^ 2, (e x).2) = e' (q x)
      rw [he, he']
      exact (hef₂ x x.2.1).symm
    have h7 := (hcov.comp_homeomorph T).homeomorph_comp g.symm
    rw [g.symm_apply_apply] at h7
    rw [hcomp]
    exact h7
  · -- the charts of index two
    refine (exists_charts_sq_iff_polarDouble q _ w).1
      ⟨e, e', by rw [he's]; trivial, by rw [hes, he's, preimage_univ],
        by rw [htgt, he't], fun x _ => ?_, fun x _ => ?_⟩
    · rw [he', he]
      exact hef₂ x x.2.1
    · rw [he']
      exact hfB₂ x (hWf₂ x.2)

/-- The radial squeeze `w ↦ w / (1 + ‖w‖)` of the plane onto the open unit disc, as an open
partial homeomorphism. -/
theorem exists_squeeze : ∃ φ : OpenPartialHomeomorph ℂ ℂ,
    φ.source = univ ∧ φ.target = ball 0 1 ∧ ∀ w, φ w = (1 + ‖w‖)⁻¹ • w := by
  refine ⟨{
    toFun := fun w => (1 + ‖w‖)⁻¹ • w
    invFun := fun v => (1 - ‖v‖)⁻¹ • v
    source := univ
    target := ball 0 1
    map_source' := fun w _ => by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity),
        inv_mul_lt_iff₀ (by positivity), mul_one]
      linarith
    map_target' := fun _ _ => trivial
    left_inv' := fun w _ => by
      have h : 0 < 1 + ‖w‖ := by positivity
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h, smul_smul]
      rw [show (1 - (1 + ‖w‖)⁻¹ * ‖w‖)⁻¹ * (1 + ‖w‖)⁻¹ = 1 by field_simp; ring]
      exact one_smul _ _
    right_inv' := fun v hv => by
      have h : 0 < 1 - ‖v‖ := sub_pos.2 (mem_ball_zero_iff.1 hv)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h, smul_smul]
      rw [show (1 + (1 - ‖v‖)⁻¹ * ‖v‖)⁻¹ * (1 - ‖v‖)⁻¹ = 1 by field_simp; ring]
      exact one_smul _ _
    open_source := isOpen_univ
    open_target := isOpen_ball
    continuousOn_toFun := by
      refine Continuous.continuousOn (Continuous.fun_smul ?_ continuous_id')
      exact (continuous_const.add continuous_norm).inv₀ fun w => ne_of_gt (by
        show (0 : ℝ) < 1 + ‖w‖
        positivity)
    continuousOn_invFun := by
      refine ContinuousOn.smul (((continuous_const.sub continuous_norm).continuousOn).inv₀
        fun v hv => (sub_pos.2 (mem_ball_zero_iff.1 hv)).ne') continuousOn_id }, rfl, rfl,
    fun w => rfl⟩

/-- The radial squeeze of the plane by `w ↦ w / (1 + ‖w‖)` squares to the squeeze by
`z ↦ z / √(1 + ‖z‖²)`. -/
theorem univUnitBall_sq (z : ℂ) :
    (OpenPartialHomeomorph.univUnitBall z) ^ 2 = (1 + ‖z ^ 2‖)⁻¹ • z ^ 2 := by
  rw [OpenPartialHomeomorph.univUnitBall_apply, smul_pow, norm_pow, inv_pow,
    Real.sq_sqrt (by positivity)]

/-- **Charts lift to the folded sheet.**  A straightening chart of the base over which the sheets
lie lifts to a chart of the folded sheet in which `p` is `(z, t) ↦ (z², t)`. -/
theorem SheetPair.exists_fold_chart {W : Set X} (s : SheetPair p K W)
    (e' : OpenPartialHomeomorph X (ℂ × ℝ)) (ht : e'.target = branchingCylinder)
    (hB : ∀ y ∈ e'.source, y ∈ K ↔ (e' y).1 = 0) (hsub : e'.source ⊆ W) :
    ∃ e : OpenPartialHomeomorph M (ℂ × ℝ), e.target = branchingCylinder ∧
      e.source = s.fold ∩ p ⁻¹' e'.source ∧
      ∀ y ∈ e.source, e' (p y) = ((e y).1 ^ 2, (e y).2) := by
  obtain ⟨φ, hφs, hφt, hφ⟩ := exists_squeeze
  have : Nonempty ↥(Ioo (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  let h : OpenPartialHomeomorph ℝ ℝ :=
    (orderIsoIooNegOneOne ℝ).toHomeomorph.toOpenPartialHomeomorph.trans
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
        (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ))
  have hhs : h.source = univ := by simp [h]
  have hht : h.target = Ioo (-1 : ℝ) 1 := by simp [h, Ioo_def]
  let a : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) := φ.prod h
  let b : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) := OpenPartialHomeomorph.univUnitBall.prod h
  have has : a.source = univ := by simp [a, hφs, hhs]
  have hat : a.target = branchingCylinder :=
      by simp [a, hφt, hht, branchingCylinder, Real.ball_eq_Ioo]
  have hbs : b.source = univ := by simp [b, hhs, OpenPartialHomeomorph.univUnitBall]
  have hbt : b.target = branchingCylinder := by
    simp [b, hht, branchingCylinder, Real.ball_eq_Ioo, OpenPartialHomeomorph.univUnitBall]
  have hab : ∀ q : ℂ × ℝ, a (q.1 ^ 2, q.2) = ((b q).1 ^ 2, (b q).2) := fun q => by
    simp only [a, b, OpenPartialHomeomorph.prod_apply, hφ, univUnitBall_sq]
  -- the chart downstairs, as a flat chart of the base
  let c₀ : OpenPartialHomeomorph X (ℂ × ℝ) := e'.trans a.symm
  have hc₀s : c₀.source = e'.source := by
    simp only [c₀, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hat,
      ← ht]
    exact inter_eq_left.2 fun y hy => e'.map_source hy
  have hc₀t : c₀.target = univ := by
    simp only [c₀, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, has,
      OpenPartialHomeomorph.symm_symm, univ_inter]
    exact eq_univ_of_forall fun q => by
      rw [mem_preimage, ht, ← hat]
      exact a.map_source (has ▸ mem_univ q)
  have ha1 : ∀ q, (a q).1 = 0 ↔ q.1 = 0 := fun q => by
    simp only [a, OpenPartialHomeomorph.prod_apply, hφ, smul_eq_zero, inv_eq_zero]
    exact or_iff_right (by positivity)
  have hc₀a : ∀ y ∈ e'.source, a (c₀ y) = e' y := fun y hy =>
    a.right_inv (by rw [hat, ← ht]; exact e'.map_source hy)
  have hWo := s.isOpen_base
  have hinv : ∀ q, c₀.symm q ∈ e'.source := fun q =>
    hc₀s.subset (c₀.map_target (hc₀t.symm.subset (mem_univ q)))
  let c : FlatChart ↥W (Subtype.val ⁻¹' K) :=
    { source := Subtype.val ⁻¹' e'.source
      isOpen_source := e'.open_source.preimage continuous_subtype_val
      toHomeomorph :=
        { toFun := fun w => c₀ w.1.1
          invFun := fun q => ⟨⟨c₀.symm q, hsub (hinv q)⟩, hinv q⟩
          left_inv := fun w => Subtype.ext (Subtype.ext (c₀.left_inv (hc₀s.symm ▸ w.2)))
          right_inv := fun q => c₀.right_inv (hc₀t ▸ mem_univ q)
          continuous_toFun := c₀.continuousOn.comp_continuous (by fun_prop)
            fun w => hc₀s.symm ▸ w.2
          continuous_invFun := ((c₀.continuousOn_symm.comp_continuous continuous_id
            fun q => hc₀t ▸ mem_univ q).subtype_mk _).subtype_mk _ }
      mem_iff := fun w => by
        show (w.1.1 ∈ K) ↔ (c₀ w.1.1).1 = 0
        rw [hB _ w.2, ← hc₀a _ w.2, ha1] }
  obtain ⟨c', hc's, hc'⟩ := FlatChart.exists_lift (s.isDoubleBranchedCover s.mapsTo_fold) c
  set O : Set M := s.fold ∩ p ⁻¹' e'.source with hO
  have hcq : ∀ (y : ↥s.fold), y ∈ c'.source ↔ p y ∈ e'.source := fun y => by rw [hc's]; rfl
  let j : ℂ × ℝ → M := fun q => ((c'.toHomeomorph.symm q).1 : M)
  have hj : IsOpenEmbedding j :=
    s.isOpen_fold.isOpenEmbedding_subtypeVal.comp
      (c'.isOpen_source.isOpenEmbedding_subtypeVal.comp c'.toHomeomorph.symm.isOpenEmbedding)
  have hjr : range j = O := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(c'.toHomeomorph.symm q).1.2, (hcq _).1 (c'.toHomeomorph.symm q).2⟩
    · intro hx
      exact ⟨c'.toHomeomorph ⟨⟨x, hx.1⟩, (hcq _).2 hx.2⟩, by simp [j]⟩
  refine ⟨(hj.toOpenPartialHomeomorph j).symm.trans b, ?_, ?_, ?_⟩
  · simp [hbt]
  · simp [hbs, hjr]
  · intro y hy
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, hbs, preimage_univ, inter_univ] at hy
    obtain ⟨q, rfl⟩ := hy
    have hyO : j q ∈ O := hjr ▸ mem_range_self q
    have h1 := hc' (c'.toHomeomorph.symm q).1 (c'.toHomeomorph.symm q).2 hyO.2
    rw [Subtype.coe_eta, Homeomorph.apply_symm_apply] at h1
    rw [OpenPartialHomeomorph.trans_apply, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv,
      ← hab, ← h1]
    exact (hc₀a _ hyO.2).symm

/-- **Charts lift to the plain sheet.**  A chart of the base over which the sheets lie lifts to
a chart of the plain sheet in which `p` is the identity. -/
theorem SheetPair.exists_flat_chart {W : Set X} (s : SheetPair p K W) (hp : Continuous p)
    [Nonempty ↥s.flat] {Z : Type*} [TopologicalSpace Z] (e' : OpenPartialHomeomorph X Z)
    (hsub : e'.source ⊆ W) :
    ∃ e : OpenPartialHomeomorph M Z, e.target = e'.target ∧
      e.source = s.flat ∩ p ⁻¹' e'.source ∧ ∀ y ∈ e.source, e' (p y) = e y := by
  have hj : IsOpenEmbedding fun x : ↥s.flat => p x :=
    .of_continuous_injective_isOpenMap (hp.comp continuous_subtype_val)
      (fun x x' hx => Subtype.ext (s.bijOn_flat.injOn x.2 x'.2 hx)) fun O hO => by
        rw [show (fun x : ↥s.flat => p x) '' O = p '' (Subtype.val '' O) from
          (image_image _ _ _).symm]
        exact s.isOpenMap_flat _ (Subtype.coe_image_subset _ _)
          (s.isOpen_flat.isOpenMap_subtype_val O hO)
  let e₀ := (s.isOpen_flat.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : ↥s.flat → M)).symm.trans (hj.toOpenPartialHomeomorph _)
  have he₀s : e₀.source = s.flat := by simp [e₀]
  have he₀ : ∀ y ∈ s.flat, e₀ y = p y := fun y hy => by
    obtain ⟨x, rfl⟩ : ∃ x : ↥s.flat, (x : M) = y := ⟨⟨y, hy⟩, rfl⟩
    show p ((s.isOpen_flat.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : ↥s.flat → M)).symm x : M) = p x
    rw [show ((x : M)) = (Subtype.val : ↥s.flat → M) x from rfl,
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have he₀t : e₀.target = W := by
    rw [← e₀.image_source_eq_target, he₀s, image_congr he₀, s.bijOn_flat.image_eq]
  refine ⟨e₀.trans e', ?_, ?_, fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.trans_target, he₀t]
    exact inter_eq_left.2 fun q hq => hsub (e'.map_target hq)
  · rw [OpenPartialHomeomorph.trans_source, he₀s]
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [mem_preimage, ← he₀ y h1]; exact h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [mem_preimage, he₀ y h1]; exact h2⟩
  · rw [OpenPartialHomeomorph.trans_source, he₀s] at hy
    rw [OpenPartialHomeomorph.trans_apply, he₀ y hy.1]

end BranchedCover
