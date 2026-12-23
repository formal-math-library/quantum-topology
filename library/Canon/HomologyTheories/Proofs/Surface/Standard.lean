/-
Orientable surfaces of finite type are built from disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Standard
import Canon.FactorizationHomology.Models.ComponentsConnected
import Canon.HomologyTheories.Proofs.Surface.GoodCover
import Canon.HomologyTheories.Proofs.Surface.Planar
import Canon.HomologyTheories.Proofs.Surface.StandardSheets

/-!
# Orientable surfaces of finite type are built from disks

Near the equator the signed depth of a point of the standard surface of genus `g` is the
coordinate of a product of `g + 1` circles with an interval. Clipped in a band that avoids
finitely many punctures off the equator, it is a collar-gluing of the punctured surface into
its two sheets.

## Main results

* `HomologyTheories.exists_homeomorph_collar`
* `HomologyTheories.IsBuiltFromDisks.of_isOfType`
-/

universe u v

open Set Topology Metric FactorizationHomology Surface Surface.StandardModel
open FactorizationHomology.StandardCollar

noncomputable section

namespace HomologyTheories

variable {g : ℕ}

/-- Around the equator of the standard surface there is a band that avoids any given finite set
of points off the equator and is narrower than half the margin between the circles. -/
theorem exists_collarWidth {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : P.Finite)
    (hPc : P ⊆ carrier g) (h2 : ∀ q ∈ P, q 2 ≠ 0) :
    ∃ δ > 0, 2 * δ < margin g ∧ ∀ q ∈ P, δ ≤ |height g q| := by
  classical
  obtain ⟨δ, hδ, hle⟩ := (insert (margin g / 3) (hP.toFinset.image fun q => |height g q|)
    ).exists_min_image id (Finset.insert_nonempty _ _)
  have hpos : 0 < δ := by
    rcases Finset.mem_insert.1 hδ with rfl | h
    · exact div_pos (margin_pos g) three_pos
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      rw [abs_height (hPc (hP.mem_toFinset.1 hq))]
      exact (depth_base_pos_iff (hPc (hP.mem_toFinset.1 hq))).2 (h2 q (hP.mem_toFinset.1 hq))
  refine ⟨δ, hpos, ?_, fun q hq => hle _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (hP.mem_toFinset.2 hq)))⟩
  have : δ ≤ margin g / 3 := hle _ (Finset.mem_insert_self _ _)
  linarith [margin_pos g]

/-- The closed band of the points of signed depth at most `δ` is the product of the `g + 1`
equator circles with `[-δ, δ]`, the second coordinate being the signed depth. -/
theorem exists_homeomorph_collar [TopologicalSpace (Option (Fin g))]
    [DiscreteTopology (Option (Fin g))] {δ : ℝ} (hδ : 2 * δ < margin g) :
    ∃ e : {q : carrier g // height g q.1 ∈ Icc (-δ) δ} ≃ₜ
        (Option (Fin g) × Circle) × Icc (-δ) δ,
      ∀ x, ((e x).2 : ℝ) = height g x.1.1 := by
  have hm : 2 * (margin g / 2) ≤ margin g := by linarith
  let H : C(carrier g, ℝ) := ⟨fun q => height g q.1, (continuousOn_height g).domRestrict⟩
  have : CompactSpace (carrier g) := isCompact_iff_compactSpace.1 (isCompact_carrier g)
  have : CompactSpace {q : carrier g // height g q.1 ∈ Icc (-δ) δ} :=
    isCompact_iff_compactSpace.1 ((isClosed_Icc.preimage H.continuous).isCompact)
  have hlt : ∀ x : {q : carrier g // height g q.1 ∈ Icc (-δ) δ},
      depth g (base x.1.1) < margin g / 2 := fun x => by
    rw [← abs_height x.1.2]
    linarith [abs_le.2 x.2]
  choose idx hidx using fun x => exists_bd_lt (hlt x)
  have hidxc : Continuous idx := IsLocallyConstant.continuous <|
    IsLocallyConstant.iff_isOpen_fiber.2 fun a => by
      have : idx ⁻¹' {a} = {x | bd g a (base x.1.1) < margin g / 2} :=
        Set.ext fun x => ⟨fun h => h ▸ hidx x, fun h => eq_of_bd_lt hm (hidx x) h⟩
      rw [this]
      exact isOpen_lt ((continuous_bd a).comp (continuous_base.comp
        (continuous_subtype_val.comp continuous_subtype_val))) continuous_const
  have hbd : ∀ x, bd g (idx x) (base x.1.1) = |height g x.1.1| := fun x => by
    rw [abs_height x.1.2, depth_eq hm (hidx x)]
  have hne : ∀ x, base x.1.1 - centre g (idx x) ≠ 0 := fun x => norm_pos_iff.1 <| by
    rw [norm_sub_centre, hbd]
    refine radius_add_side_mul_pos ?_
    rw [abs_abs]
    linarith [abs_le.2 x.2, margin_le_radius (idx x), margin_pos g]
  let F : {q : carrier g // height g q.1 ∈ Icc (-δ) δ} → (Option (Fin g) × Circle) × Icc (-δ) δ :=
    fun x => ((idx x, circleDir ⟨_, hne x⟩), ⟨height g x.1.1, x.2⟩)
  have hF : Continuous F := (hidxc.prodMk (continuous_circleDir.comp (((continuous_base.comp
      (continuous_subtype_val.comp continuous_subtype_val)).sub
        ((continuous_of_discreteTopology (f := centre g)).comp hidxc)).subtype_mk hne))).prodMk
    ((H.continuous.comp continuous_subtype_val).subtype_mk _)
  have hinj : Function.Injective F := by
    intro x y hxy
    simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at hxy
    obtain ⟨⟨hi, hdir⟩, hht⟩ := hxy
    have hb : base x.1.1 = base y.1.1 := by
      refine sub_left_inj.1 (show base x.1.1 - centre g (idx y) = base y.1.1 - centre g (idx y)
        from ?_)
      have hx : (‖base x.1.1 - centre g (idx x)‖ : ℂ) * circleDir ⟨_, hne x⟩ =
          base x.1.1 - centre g (idx x) := norm_mul_circleDir ⟨_, hne x⟩
      have hy : (‖base y.1.1 - centre g (idx y)‖ : ℂ) * circleDir ⟨_, hne y⟩ =
          base y.1.1 - centre g (idx y) := norm_mul_circleDir ⟨_, hne y⟩
      rw [← hy]
      nth_rw 1 [← hi]
      rw [← hx, hdir]
      rw [norm_sub_centre, hbd, norm_sub_centre, hbd, hi, hht]
    refine Subtype.ext (Subtype.ext ?_)
    have hsign : x.1.1 2 < 0 ↔ y.1.1 2 < 0 := by
      rw [← height_neg_iff x.1.2, ← height_neg_iff y.1.2, hht]
    rcases lt_or_ge (x.1.1 2) 0 with hz | hz
    · rw [← sheet_base x.1.2 (σ := -1) (by norm_num) (by linarith), hb,
        sheet_base y.1.2 (σ := -1) (by norm_num) (by linarith [hsign.1 hz])]
    · rw [← sheet_base x.1.2 (σ := 1) (by norm_num) (by linarith), hb,
        sheet_base y.1.2 (σ := 1) (by norm_num)
          (by rw [one_mul]; exact not_lt.1 fun h => absurd (hsign.2 h) (not_lt.2 hz))]
  have hsurj : Function.Surjective F := by
    rintro ⟨⟨a, θ⟩, t, ht⟩
    have hta : |t| ≤ δ := abs_le.2 ht
    have hr : 0 < radius g a + side a * |t| := radius_add_side_mul_pos <| by
      rw [abs_abs]
      linarith [margin_le_radius a, margin_pos g]
    set w : ℂ := centre g a + (↑(radius g a + side a * |t|) : ℂ) * θ with hw
    have hwa : bd g a w = |t| := by
      simp only [bd, hw, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, Circle.norm_coe, mul_one]
      cases a <;> simp [side]
    have hd : depth g w = |t| := by rw [depth_eq hm (a := a) (by linarith), hwa]
    have hp : 0 ≤ profile g w.re w.im := profile_nonneg_iff_bd.2 fun b => by
      rcases eq_or_ne b a with rfl | hb
      · exact hwa ▸ abs_nonneg t
      · linarith [margin_le_bd_add hb w, margin_pos g]
    have hσ : (if 0 ≤ t then 1 else -1 : ℝ) ^ 2 = 1 := by split_ifs <;> norm_num
    have hh : height g (sheet g (if 0 ≤ t then 1 else -1) w) = t := height_sheet hd rfl
    let x : {q : carrier g // height g q.1 ∈ Icc (-δ) δ} :=
      ⟨⟨_, sheet_mem_carrier hσ hp⟩, hh.symm ▸ ht⟩
    have hi : idx x = a := eq_of_bd_lt hm (hidx x) <| by
      rw [base_sheet, hwa]
      linarith
    refine ⟨x, Prod.ext (Prod.ext hi ?_) (Subtype.ext hh)⟩
    refine Eq.trans (congrArg circleDir (Subtype.ext ?_)) (circleDir_mul hr θ
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero θ)))
    change base x.1.1 - centre g (idx x) = _
    rw [hi, base_sheet, hw, add_sub_cancel_left]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩) hF,
    fun _ => rfl⟩

/-- The standard surface less finitely many points of the upper sheet is a surface without
boundary. -/
theorem isManifold_punctured (g p : ℕ) : IsCollarGluing.IsManifold 2 (punctured g p) := by
  have hg : IsCollarGluing.IsManifold 2 (carrier g) := by
    choose e he using exists_chart g
    exact ⟨inferInstance, inferInstance, ⟨{
      atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }⟩⟩
  have ho : IsOpen {x : carrier g | ∀ j : Fin p, x.1 ≠ sheet g 1 (puncture g j)} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_compl_singleton.preimage continuous_subtype_val
  exact (hg.of_isOpen ho).of_homeomorph
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The product of a finite discrete space with the circle is a curve. -/
theorem isManifold_discrete_prod_circle (ι : Type*) [TopologicalSpace ι] [DiscreteTopology ι]
    [Finite ι] : IsCollarGluing.IsManifold 1 (ι × Circle) := by
  let : ChartedSpace PUnit.{1} ι := ChartedSpace.ofDiscreteTopology
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1))
      (ModelProd PUnit.{1} (EuclideanSpace ℝ (Fin 1))) :=
    (Homeomorph.uniqueProd PUnit.{1} (EuclideanSpace ℝ (Fin 1))).symm.chartedSpace
  exact ⟨inferInstance, inferInstance,
    ⟨ChartedSpace.comp _ (ModelProd PUnit.{1} (EuclideanSpace ℝ (Fin 1))) _⟩⟩

/-- The punctured standard surface has a collar-gluing whose collar is a union of `g + 1` open
annuli and whose two pieces are homeomorphic to its two open sheets. -/
theorem exists_isCollarGluing_punctured (g p : ℕ) [TopologicalSpace (Option (Fin g))]
    [DiscreteTopology (Option (Fin g))] :
    ∃ f : C(punctured g p, ℝ), IsCollarGluing 2 f ∧
      Nonempty ((f ⁻¹' Ico (-1 : ℝ) 1) ≃ₜ {x : punctured g p // x.1 2 < 0}) ∧
      Nonempty ((f ⁻¹' Ioc (-1 : ℝ) 1) ≃ₜ {x : punctured g p // 0 < x.1 2}) ∧
      Nonempty ((f ⁻¹' {(0 : ℝ)}) ≃ₜ Option (Fin g) × Circle) := by
  obtain ⟨δ, hδ0, hδ, hP⟩ := exists_collarWidth (g := g)
    (P := range fun j : Fin p => sheet g 1 (puncture g j)) (finite_range _)
    (range_subset_iff.2 fun j => sheet_mem_carrier (by norm_num) (profile_puncture_pos j).le)
    (forall_mem_range.2 fun j => by
      rw [sheet_two, one_mul]
      exact (Real.sqrt_pos.2 (profile_puncture_pos j)).ne')
  obtain ⟨e, he⟩ := exists_homeomorph_collar (g := g) hδ
  let u : C(punctured g p, ℝ) := ⟨fun x => height g x.1,
    (continuousOn_height g).comp_continuous continuous_subtype_val fun x => x.2.1⟩
  let f : C(punctured g p, ℝ) := ⟨fun x => max (-1) (min (u x / δ) 1), by fun_prop⟩
  have hIoo : ∀ x, f x ∈ Ioo (-1 : ℝ) 1 ↔ u x ∈ Ioo (-δ) δ := fun x => by
    refine (clamp_mem_Ioo_iff _).trans ?_
    rw [mem_Ioo, mem_Ioo, lt_div_iff₀ hδ0, div_lt_one hδ0, neg_one_mul]
  let σ : Ioo (-δ) δ ≃ₜ Ioo (-1 : ℝ) 1 :=
    { toFun := fun t => ⟨t / δ, by
        rw [lt_div_iff₀ hδ0, neg_one_mul]; exact t.2.1, by rw [div_lt_one hδ0]; exact t.2.2⟩
      invFun := fun t => ⟨t * δ, by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
      left_inv := fun t => Subtype.ext (div_mul_cancel₀ _ hδ0.ne')
      right_inv := fun t => Subtype.ext (mul_div_cancel_right₀ _ hδ0.ne') }
  let collarBand : (f ⁻¹' Ioo (-1 : ℝ) 1) ≃ₜ
      {z : {q : carrier g // height g q.1 ∈ Icc (-δ) δ} // height g z.1.1 ∈ Ioo (-δ) δ} :=
    { toFun := fun x =>
        ⟨⟨⟨x.1.1, x.1.2.1⟩, Ioo_subset_Icc_self ((hIoo x.1).1 x.2)⟩, (hIoo x.1).1 x.2⟩
      invFun := fun z => ⟨⟨z.1.1.1, z.1.1.2, fun j h =>
        (hP _ (mem_range_self j)).not_gt (h ▸ abs_lt.2 z.2)⟩, (hIoo _).2 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let bandProd : {y : (Option (Fin g) × Circle) × Icc (-δ) δ // (y.2 : ℝ) ∈ Ioo (-δ) δ} ≃ₜ
      Ioo (-1 : ℝ) 1 × (Option (Fin g) × Circle) :=
    { toFun := fun y => (σ ⟨y.1.2, y.2⟩, y.1.1)
      invFun := fun y => ⟨(y.2, ⟨σ.symm y.1, Ioo_subset_Icc_self (σ.symm y.1).2⟩), (σ.symm y.1).2⟩
      left_inv := fun y => Subtype.ext (Prod.ext rfl (Subtype.ext
        (congrArg Subtype.val (σ.symm_apply_apply ⟨y.1.2, y.2⟩) :)))
      right_inv := fun y => Prod.ext (σ.apply_symm_apply y.1) rfl }
  let T := collarBand.trans ((e.subtype fun z => by rw [he]).trans bandProd)
  have hT : ∀ x, ((T x).1 : ℝ) = f x := fun x => by
    refine Eq.trans ?_ (clamp_eq_self ((clamp_mem_Ioo_iff _).1 x.2)).symm
    change ((e (collarBand x).1).2 : ℝ) / δ = _
    rw [he]
    rfl
  let t := trivializationOfHomeomorph ((Ioo (-1 : ℝ) 1).restrictPreimage f) T fun z =>
    Subtype.ext (hT z)
  have hf : IsCollarGluing 2 f := isCollarGluing_of_trivialization f (isManifold_punctured g p)
    (fun x => clamp_mem_Icc _) (isManifold_discrete_prod_circle _) fun s => ⟨t, mem_univ s⟩
  have hsign : ∀ x, (f x < 0 ↔ x.1 2 < 0) ∧ (0 < f x ↔ 0 < x.1 2) := fun x => by
    rw [← height_neg_iff x.2.1, ← height_pos_iff x.2.1]
    exact ⟨by simp [f, u, div_neg_iff, hδ0, hδ0.not_gt], by simp [f, u, hδ0]⟩
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · obtain ⟨a⟩ := hf.nonempty_homeomorph_preimage_Ico (a := 0) (by norm_num) zero_le_one
    exact ⟨a.trans (Homeomorph.setCongr (Set.ext fun x =>
      ⟨fun h => (hsign x).1.1 h.2, fun h => ⟨(hf.2.1 x).1, (hsign x).1.2 h⟩⟩))⟩
  · obtain ⟨a⟩ := hf.neg.nonempty_homeomorph_preimage_Ico (a := 0) (by norm_num) zero_le_one
    refine ⟨((Homeomorph.setCongr (Set.ext fun x => ?_)).trans a).trans
      (Homeomorph.setCongr (Set.ext fun x => ?_))⟩
    · simp only [mem_preimage, ContinuousMap.neg_apply, mem_Ico, mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · simp only [mem_preimage, ContinuousMap.neg_apply, mem_Ico, neg_lt_zero, (hsign x).2]
      exact and_iff_right (by linarith [(hf.2.1 x).2])
  · let z : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
    let level : (f ⁻¹' {(0 : ℝ)}) ≃ₜ (Ioo (-1 : ℝ) 1).restrictPreimage f ⁻¹' {z} :=
      { toFun := fun x => ⟨⟨x.1, mem_preimage.2 ((x.2 : f x.1 = 0).symm ▸ z.2)⟩, Subtype.ext x.2⟩
        invFun := fun y => ⟨y.1.1, congrArg Subtype.val y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨level.trans (t.preimageSingletonHomeomorph (mem_univ z))⟩

/-- A surface of finite type without boundary is homeomorphic to the standard surface with
punctures on the upper sheet. -/
theorem nonempty_homeomorph_punctured_of_isOfType {S : Type v} [TopologicalSpace S] {p : ℕ}
    (h : Surface.IsOfType S g 0 p) : Nonempty (S ≃ₜ punctured g p) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  let q : Fin p → standard g := fun j =>
    ⟨sheet g 1 (puncture g j), sheet_mem_carrier (one_pow 2) (profile_puncture_pos j).le⟩
  have hq : Function.Injective q := fun i j hij =>
    Fin.ext (puncture_injective g (Complex.ofReal_injective
      (by simpa [q] using congrArg (fun x : standard g => base x.1) hij)))
  let x : Fin p → standard g := fun j => ((P.equivFinOfCardEq hP).symm j).1
  obtain ⟨F, hF⟩ : ∃ F : standard g ≃ₜ standard g, ∀ j, F (x j) = q j :=
    have : ConnectedSpace (carrier g) :=
      Subtype.connectedSpace (isPathConnected_carrier g).isConnected
    Surface.exists_homeomorph_map_family (M := carrier g) (exists_chart g) (Fin p) x q
      (Subtype.val_injective.comp (P.equivFinOfCardEq hP).symm.injective) hq
  have hset : ∀ y : standard g,
      y ∈ ((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ ↔ ∀ j, F y ≠ q j := fun y => by
    simp only [← hF, F.injective.ne_iff, iUnion_of_empty, empty_union, mem_compl_iff,
      Finset.mem_coe]
    exact ⟨fun hy j hj => hy (hj ▸ ((P.equivFinOfCardEq hP).symm j).2),
      fun hy hyP => hy (P.equivFinOfCardEq hP ⟨y, hyP⟩)
        (congrArg Subtype.val ((P.equivFinOfCardEq hP).symm_apply_apply ⟨y, hyP⟩).symm)⟩
  refine ⟨e.trans ((F.subtype (q := fun y => ∀ j, y ≠ q j) hset).trans ?_)⟩
  exact
    { toFun := fun y => ⟨y.1.1, y.1.2, fun j hj => y.2 j (Subtype.ext hj)⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, fun j hj => y.2.2 j (congrArg Subtype.val hj)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A finite disjoint union of open annuli is finitary and built from disks. -/
theorem isFinitaryManifold_and_isBuiltFromDisks_annuli (ι : Type) [TopologicalSpace ι]
    [DiscreteTopology ι] [Finite ι] :
    IsFinitaryManifold 2 ((ι × Circle) × ℝ) ∧ IsBuiltFromDisks.{u} ((ι × Circle) × ℝ) := by
  let V : ι → Set ((ι × Circle) × ℝ) := fun a => {y | y.1.1 = a}
  have hV : ∀ a, IsClopen (V a) := fun a =>
    (isClopen_discrete {a}).preimage (continuous_fst.comp continuous_fst)
  have hd : Pairwise (Function.onFun Disjoint V) := fun a b hab =>
    Set.disjoint_left.2 fun y h h' => hab (h.symm.trans h')
  have hc : ⋃ a, V a = univ := eq_univ_of_forall fun y => mem_iUnion.2 ⟨y.1.1, rfl⟩
  have hA : ∀ a, HasDiskGluing (V a) := fun a => hasDiskGluing_circle_prod_real.congr
    { toFun := fun y => ⟨((a, y.1), y.2), rfl⟩
      invFun := fun y => (y.1.1.2, y.1.2)
      left_inv := fun _ => rfl
      right_inv := fun y => Subtype.ext (Prod.ext (Prod.ext y.2.symm rfl) rfl) }
  exact ⟨isFinitaryManifold_of_disjoint_cover V (fun a => (hV a).isOpen) hd hc
      fun a => (hA a).isFinitaryManifold,
    .of_isClopen_cover hV hd hc fun a => .of_hasDiskGluing (hA a)⟩

/-- An orientable surface of finite type without boundary is built from disks. -/
theorem IsBuiltFromDisks.of_isOfType {S : Type v} [TopologicalSpace S] {g p : ℕ}
    (h : Surface.IsOfType S g 0 p) : IsBuiltFromDisks.{u} S := by
  obtain ⟨e⟩ := nonempty_homeomorph_punctured_of_isOfType h
  let : TopologicalSpace (Option (Fin g)) := ⊥
  have : DiscreteTopology (Option (Fin g)) := ⟨rfl⟩
  obtain ⟨f, hf, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := exists_isCollarGluing_punctured g p
  have hl := (hasDiskGluing_lower g p).congr a.symm
  have hr := (hasDiskGluing_upper g p).congr b.symm
  obtain ⟨hc, Hc⟩ := isFinitaryManifold_and_isBuiltFromDisks_annuli.{u} (Option (Fin g))
  let d := c.prodCongr (Homeomorph.refl ℝ)
  exact IsBuiltFromDisks.congr e.symm (.of_gluing hf hl.isFinitaryManifold hr.isFinitaryManifold
    (hc.of_homeomorph d.symm) (.of_hasDiskGluing hl) (.of_hasDiskGluing hr)
    (Hc.congr d.symm))

end HomologyTheories

end
