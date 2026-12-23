/-
The gaps of disc-like open subsets of [-1, 1] and the bar constructions of two algebras.
-/
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.FactorizationHomology.Models.IntervalComponents
import Canon.FactorizationHomology.Models.IntervalFirstLabelBar

/-!
# Components as cuts of the gaps

The connected components of a disc-like open subset of `[-1, 1]` that contains both end points
are the monotone maps from its linearly ordered set of gaps to `[1]`.  So the sets of connected
components are the simplicial set `Δ[1]` pulled back along the count of gaps, and the labellings
by the monoid of first labels are its bar construction pulled back in the same way.

## Main definitions and results

* `FactorizationHomology.IntervalOp.cut U x`: the cut of the gaps of `U` at the point `x`.
* `FactorizationHomology.IntervalOp.componentsIsoCuts`: the components are the cuts, naturally.
* `FactorizationHomology.IntervalOp.isColimitCutsCocone`: the colimit of `Δ[1]` is a point.
* `FactorizationHomology.IntervalOp.labelsIsoBar S`: the labellings are the bar construction of
  `Option S` pulled back along the count of gaps, naturally.
-/

open CategoryTheory SSet Simplicial Opposite Set InfinityCat

namespace FactorizationHomology

namespace IntervalOp

/-- For a point `x`, the map from the gaps of `U` to `[1]` that is `1` at the gaps above `x`. -/
noncomputable def cut (U : Disc.containsEnds.{0}.FullSubcategory) (x : ℝ) :
    DeltaN.of.{1} (fun _ : Fin 1 => ⦋gapDegree U.obj.down.1⦌) ⟶ DeltaN.of fun _ => ⦋1⦌ :=
  fun _ => SimplexCategory.Hom.mk
    { toFun := fun i => if x < gapStart U i then (1 : Fin 2) else 0
      monotone' := fun i j hij => by
        change (if x < gapStart U i then (1 : Fin 2) else 0) ≤ if x < gapStart U j then 1 else 0
        split_ifs with h h'
        · exact le_rfl
        · exact absurd (h.trans_le ((gapStart U).monotone hij)) h'
        · exact Fin.zero_le _
        · exact le_rfl }

/-- Two points of `U` lie below the same gaps exactly when they lie in one component. -/
theorem cut_eq_cut_iff (U : Disc.containsEnds.{0}.FullSubcategory) {x y : ℝ}
    (hx : x ∈ U.obj.down.1) (hy : y ∈ U.obj.down.1) :
    cut U x = cut U y ↔ uIcc x y ⊆ U.obj.down.1 := by
  have hiff : cut U x = cut U y ↔ ∀ i, (x < gapStart U i ↔ y < gapStart U i) := by
    constructor
    · intro h i
      have h' : (if x < gapStart U i then (1 : Fin 2) else 0) =
          if y < gapStart U i then 1 else 0 :=
        congrArg (fun t => (t 0).toOrderHom i) h
      split_ifs at h' with h1 h2
      · exact iff_of_true h1 h2
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact iff_of_false h1 (by assumption)
    · intro h
      exact funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
        if_congr (h i) rfl rfl))
  rw [hiff]
  constructor
  · intro h z hz
    by_contra hzU
    have hzJ : z ∈ Icc (-1 : ℝ) 1 :=
      ordConnected_Icc.uIcc_subset (U.obj.down.2.subset hx) (U.obj.down.2.subset hy) hz
    obtain ⟨hle, hd⟩ := gapIndex_spec (U := U) hzJ hzU
    rcases mem_uIcc.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt : x < gapStart U (gapIndex U hzJ hzU) :=
        not_le.1 fun hge => Set.disjoint_left.1 hd ⟨hge, h1⟩ hx
      linarith [(h _).1 hlt]
    · have hlt : y < gapStart U (gapIndex U hzJ hzU) :=
        not_le.1 fun hge => Set.disjoint_left.1 hd ⟨hge, h1⟩ hy
      linarith [(h _).2 hlt]
  · intro h i
    have hi := (gapStart_mem U i).2.1
    exact ⟨fun hlt => not_le.1 fun hge => hi (h (mem_uIcc.2 (Or.inl ⟨hlt.le, hge⟩))),
      fun hlt => not_le.1 fun hge => hi (h (mem_uIcc.2 (Or.inr ⟨hlt.le, hge⟩)))⟩

/-- Every monotone map from the gaps of `U` to `[1]` is the cut at a point of `U`. -/
theorem exists_cut_eq (U : Disc.containsEnds.{0}.FullSubcategory)
    (t : DeltaN.of.{1} (fun _ : Fin 1 => ⦋gapDegree U.obj.down.1⦌) ⟶ DeltaN.of fun _ => ⦋1⦌) :
    ∃ x ∈ U.obj.down.1, cut U x = t := by
  obtain ⟨T, hT⟩ : ∃ T : Fin (gapDegree U.obj.down.1 + 1) →o Fin 2, T = (t 0).toOrderHom :=
    ⟨_, rfl⟩
  have hred : ∀ x, (∀ i, x < gapStart U i ↔ T i = 1) → cut U x = t := fun x hx =>
    funext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      change (if x < gapStart U i then (1 : Fin 2) else 0) = (t 0).toOrderHom i
      rw [← hT]
      split_ifs with h
      · exact ((hx i).1 h).symm
      · exact (Fin.eq_zero_or_eq_succ (T i)).elim Eq.symm
          fun ⟨l, hl⟩ => absurd ((hx i).2 (hl.trans (by rw [Subsingleton.elim l 0]; rfl))) h
  by_cases hex : ∃ i, T i = 1
  · obtain ⟨i₀, hi₀, hmin⟩ : ∃ i₀, T i₀ = 1 ∧ ∀ j, j < i₀ → T j ≠ 1 :=
      ⟨Fin.find _ hex, Fin.find_spec hex, fun j hj => Fin.find_min hex hj⟩
    obtain ⟨hs, hsU, y, hy, hsub⟩ := gapStart_mem U i₀
    have hne : max y (if h : (i₀ : ℕ) = 0 then -1 else gapStart U ⟨i₀ - 1, by omega⟩) <
        gapStart U i₀ := by
      refine max_lt hy ?_
      split_ifs with h
      · refine lt_of_le_of_ne hs.1 fun e => hsU ?_
        rw [← e]
        exact U.property.1
      · exact (gapStart U).strictMono (by rw [Fin.lt_def]; simp only; omega)
    obtain ⟨v, hv1, hv2⟩ := exists_between hne
    refine ⟨v, hsub ⟨(le_max_left _ _).trans_lt hv1, hv2⟩, hred v fun i => ⟨fun hlt => ?_,
      fun hT1 => hv2.trans_le ((gapStart U).monotone (not_lt.1 fun hlt => hmin i hlt hT1))⟩⟩
    refine le_antisymm (Fin.le_last _) (hi₀.ge.trans (T.monotone (not_lt.1 fun hlt' => ?_)))
    have h0 : (i₀ : ℕ) ≠ 0 := by rw [Fin.lt_def] at hlt'; omega
    have h1 := (le_max_right _ _).trans_lt hv1
    rw [dif_neg h0] at h1
    exact lt_irrefl v ((hlt.trans_le ((gapStart U).monotone
      (Fin.le_def.2 (by rw [Fin.lt_def] at hlt'; simp only; omega)))).trans h1)
  · exact ⟨1, U.property.2, hred 1 fun i =>
      ⟨fun h => absurd h (not_lt.2 (gapStart_mem U i).1.2), fun h => absurd ⟨i, h⟩ hex⟩⟩

/-- The connected components of a disc-like set that contains both end points are the monotone
maps from its gaps to `[1]`. -/
noncomputable def componentsEquivCuts (U : Disc.containsEnds.{0}.FullSubcategory) :
    ConnectedComponents U.obj.down.1 ≃
      (DeltaN.of.{1} (fun _ : Fin 1 => ⦋gapDegree U.obj.down.1⦌) ⟶ DeltaN.of fun _ => ⦋1⦌) :=
  Equiv.ofBijective
    (Quotient.lift (fun x : U.obj.down.1 => cut U x) fun x y h =>
      (cut_eq_cut_iff U x.2 y.2).2
        ((connectedComponents_mk_eq_mk_iff x y).1 (Quotient.sound h)))
    ⟨fun c c' => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c'
      exact fun h =>
        (connectedComponents_mk_eq_mk_iff x y).2 ((cut_eq_cut_iff U x.2 y.2).1 h),
    fun t => (exists_cut_eq U t).elim fun x hx => ⟨ConnectedComponents.mk ⟨x, hx.1⟩, hx.2⟩⟩

/-- The connected components are, naturally in the set, the simplicial set `Δ[1]` pulled back
along the count of gaps: the functor that counts gaps has the components in the right number
and order. -/
noncomputable def componentsIsoCuts :
    Disc.containsEnds.{0}.ι ⋙ Disc.componentsFunctor (Icc (-1 : ℝ) 1) ≅
      Disc.gaps ⋙ yoneda.obj (DeltaN.of.{1} fun _ : Fin 1 => ⦋1⦌) :=
  NatIso.ofComponents (fun U => (componentsEquivCuts U).toIso) fun {U V} f => by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine funext fun k => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    change (if (x : ℝ) < gapStart V i then (1 : Fin 2) else 0) =
      if (x : ℝ) < gapStart U (gapMap f.hom.down.down i) then 1 else 0
    have h := gapIndex_spec (U := U) (gapStart_mem V i).1
      fun hm => (gapStart_mem V i).2.1 (f.hom.down.down hm)
    exact if_congr ⟨fun hlt => not_le.1 fun hge => Set.disjoint_left.1 h.2 ⟨hge, hlt.le⟩ x.2,
      fun hlt => hlt.trans_le h.1⟩ rfl rfl

/-- The cocone with the one-point set as vertex under the monotone maps to `[1]`. -/
def cutsCocone : Limits.Cocone (yoneda.obj (DeltaN.of.{1} fun _ : Fin 1 => ⦋1⦌)) where
  pt := PUnit
  ι := { app := fun _ => ↾fun _ => PUnit.unit }

/-- The colimit of `Δ[1]` over `Δᵒᵖ`, as a diagram of sets, is one point. -/
def isColimitCutsCocone : Limits.IsColimit cutsCocone where
  desc s := ↾fun _ => s.ι.app (op (DeltaN.of fun _ => ⦋1⦌)) (𝟙 _)
  fac s X := by
    refine ConcreteCategory.hom_ext _ _ fun g => ?_
    let g' : X.unop ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌ := g
    have h := ConcreteCategory.congr_hom (s.w g'.op) (𝟙 (DeltaN.of.{1} fun _ : Fin 1 => ⦋1⦌))
    exact h.symm.trans (congrArg (s.ι.app X) (Category.comp_id g'))
  uniq s m hm := by
    refine ConcreteCategory.hom_ext _ _ fun u => ?_
    exact ConcreteCategory.congr_hom (hm (op (DeltaN.of fun _ : Fin 1 => ⦋1⦌)))
      (𝟙 (DeltaN.of.{1} fun _ : Fin 1 => ⦋1⦌))

variable {S : Type}

/-- The restriction of a cut of the gaps along an inclusion is the cut at the same point. -/
theorem gaps_map_comp_cut {U V : Disc.containsEnds.{0}.FullSubcategory} (f : U ⟶ V) {x : ℝ}
    (hx : x ∈ U.obj.down.1) : (Disc.gaps.map f).unop ≫ cut U x = cut V x :=
  (ConcreteCategory.congr_hom (componentsIsoCuts.hom.naturality f)
    (ConnectedComponents.mk ⟨x, hx⟩)).symm

/-- A point at the left of another gives a cut at the left of the other cut. -/
theorem leftOf_cut (U : Disc.containsEnds.{0}.FullSubcategory) {x y : ℝ} (h : x ≤ y) :
    Cut.LeftOf (cut U x) (cut U y) := fun i => by
  change (if y < gapStart U i then (1 : Fin 2) else 0) ≤ if x < gapStart U i then 1 else 0
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (h.trans_lt h₁) h₂
  · exact Fin.zero_le _
  · exact le_rfl

/-- The first label of a labelling of `U` among the points joined to `y` in `W` is the first
label of the corresponding function of the cuts, among the cuts at these points. -/
theorem firstLab_eq_first (U : Disc.containsEnds.{0}.FullSubcategory)
    (g : {g : ℝ → Option S // IsLabelling U.obj.down.1 g})
    (a : Cut (DeltaN.of.{1} fun _ : Fin 1 => ⦋gapDegree U.obj.down.1⦌) → Option S)
    (ha : ∀ x ∈ U.obj.down.1, a (cut U x) = g.1 x) (W : Set ℝ) (y : ℝ)
    (P : Cut (DeltaN.of.{1} fun _ : Fin 1 => ⦋gapDegree U.obj.down.1⦌) → Prop)
    (hP : ∀ x ∈ U.obj.down.1, uIcc x y ⊆ W ↔ P (cut U x)) :
    firstLab W (fun t l => g.1 t = some l) y = Cut.first P a := by
  have key : ∀ l, IsFirst W (fun t l => g.1 t = some l) y l → Cut.IsFirst P a l := by
    rintro l ⟨x, hxW, hl, hm⟩
    have hx : x ∈ U.obj.down.1 := g.2.1 x (by rw [hl]; simp)
    refine ⟨cut U x, (hP x hx).1 hxW, (ha x hx).trans hl, fun s' hs' hle l' hl' => ?_⟩
    obtain ⟨u, hu, rfl⟩ := exists_cut_eq U s'
    rcases le_total u x with h | h
    · exact hm u l' h ((hP u hu).2 hs') ((ha u hu).symm.trans hl')
    · have hux : cut U u = cut U x := hle.antisymm (leftOf_cut U h)
      exact Option.some.inj (hl'.symm.trans
        ((congrArg a hux).trans ((ha x hx).trans hl)))
  refine Option.ext fun l => (firstLab_eq_some_iff.trans ⟨key l, fun h => ?_⟩).trans
    Cut.first_eq_some_iff.symm
  obtain ⟨s, hs, hl, -⟩ := id h
  obtain ⟨x, hx, rfl⟩ := exists_cut_eq U s
  obtain ⟨l₀, hl₀⟩ := exists_isFirst_labelling U.obj.down.2 g W y
    ⟨x, l, (hP x hx).2 hs, (ha x hx).symm.trans hl⟩
  exact (key l₀ hl₀).unique h ▸ hl₀

/-- The labellings of a set that contains both end points are the functions on the cuts of its
gaps: one factor for every component. -/
noncomputable def labelEquivCuts (S : Type) (U : Disc.containsEnds.{0}.FullSubcategory) :
    {g : ℝ → Option S // IsLabelling U.obj.down.1 g} ≃
      (Cut (DeltaN.of.{1} fun _ : Fin 1 => ⦋gapDegree U.obj.down.1⦌) → Option S) where
  toFun g t := g.1 (exists_cut_eq U t).choose
  invFun a := open Classical in
    ⟨fun x => if x ∈ U.obj.down.1 then a (cut U x) else none, fun x hx =>
        by_contra fun h => hx (if_neg h), fun x y h =>
      (if_pos (h left_mem_uIcc)).trans (((congrArg a
        ((cut_eq_cut_iff U (h left_mem_uIcc) (h right_mem_uIcc)).2 h))).trans
          (if_pos (h right_mem_uIcc)).symm)⟩
  left_inv g := Subtype.ext <| funext fun x => by
    by_cases hx : x ∈ U.obj.down.1
    · have hc := (exists_cut_eq U (cut U x)).choose_spec
      exact (if_pos hx).trans (g.2.2 _ _ ((cut_eq_cut_iff U hc.1 hx).1 hc.2))
    · exact (if_neg hx).trans (g.2.eq_none hx).symm
  right_inv a := funext fun t =>
    (if_pos (exists_cut_eq U t).choose_spec.1).trans
      (congrArg a (exists_cut_eq U t).choose_spec.2)

theorem labelEquivCuts_cut (U : Disc.containsEnds.{0}.FullSubcategory)
    (g : {g : ℝ → Option S // IsLabelling U.obj.down.1 g}) {x : ℝ} (hx : x ∈ U.obj.down.1) :
    labelEquivCuts S U g (cut U x) = g.1 x :=
  have hc := (exists_cut_eq U (cut U x)).choose_spec
  g.2.2 _ _ ((cut_eq_cut_iff U hc.1 hx).1 hc.2)

/-- The values of the algebra of first labels on the sets that contain both end points are,
naturally in the set, the bar construction of the monoid of first labels pulled back along the
count of gaps: the inclusions multiply the labels in the order of the line. -/
noncomputable def labelsIsoBar (S : Type) :
    Disc.containsEnds.{0}.ι ⋙ Disc.labelFunctor S (Icc (-1 : ℝ) 1) ≅
      Disc.gaps ⋙ Cut.barFunctor S :=
  NatIso.ofComponents (fun U => (labelEquivCuts S U).toIso) fun {U V} f => by
    refine ConcreteCategory.hom_ext _ _ fun g => funext fun t => ?_
    have hy := (exists_cut_eq V t).choose_spec
    refine firstLab_eq_first U g _ (fun x => labelEquivCuts_cut U g) V.obj.down.1
      (exists_cut_eq V t).choose _ fun x hx => ?_
    refine (cut_eq_cut_iff V (f.hom.down.down hx) hy.1).symm.trans ?_
    rw [hy.2, gaps_map_comp_cut f hx]
    exact Iff.rfl

end IntervalOp

end FactorizationHomology
