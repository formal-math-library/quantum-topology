/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.RowLabels
import Canon.Lemmas.CircleCore.States.SomeColours

/-!
# Parts of states in a row

Some of the colours of states in a row form states in a row with fewer lines. These may be chosen
such that their label is joined to the part of the given label by a path that is constant on the
columns.

## Main results

* `AdditionalLemmas.CircleCore.Colouring.exists_colouring_isFold`: colours that are sorted anew.
* `AdditionalLemmas.CircleCore.RowStates.exists_part`: parts of states in a row.
* `AdditionalLemmas.CircleCore.exists_hom_of_cylinder`: paths of labels as morphisms.
-/

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion Set
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a a' b l m m' : ℕ}

section Colours

variable {Z : Stack b}

/-- Heights that agree with each other do so in both directions. -/
theorem Agree.symm {P : Set (ℝ × ℝ)} {M u : ℝ × ℝ → ℝ} {A B : ℝ} (h : Agree P M A B u)
    (hAB : A ≤ B) (hM : Differentiable ℝ M) : Agree P u A B M := by
  have lt (q) (hq : q ∈ P) (hu : u q < A) : M q < A := by
    by_contra! h₁
    obtain h₂ | h₂ := le_or_gt (M q) B
    · exact (h₁.trans_eq (h.eq q hq ⟨h₁, h₂⟩).symm).not_gt hu
    · exact (hu.trans_le hAB).not_gt (h.gt q hq h₂)
  have gt (q) (hq : q ∈ P) (hu : B < u q) : B < M q := by
    by_contra! h₁
    obtain h₂ | h₂ := lt_or_ge (M q) A
    · exact ((h.lt q hq h₂).trans_le hAB).not_gt hu
    · exact ((h.eq q hq ⟨h₂, h₁⟩).trans_le h₁).not_gt hu
  have key (q) (hq : q ∈ P) (hu : u q ∈ Icc A B) : M q ∈ Icc A B :=
    ⟨le_of_not_gt fun h' => (h.lt q hq h').not_ge hu.1,
      le_of_not_gt fun h' => (h.gt q hq h').not_ge hu.2⟩
  exact ⟨fun q hq hu => (h.eq q hq (key q hq hu)).symm,
    fun q hq hu => (h.hasFDerivAt q hq (key q hq hu)).fderiv ▸ (hM q).hasFDerivAt, lt, gt⟩

/-- **Some of the colours of a surface**, sorted anew. -/
theorem Colouring.exists_colouring_isFold (Y : Colouring Z m) (γ : Fin m → Fin (m' + 1)) :
    ∃ (Z' : Stack b) (Y' : Colouring Z' m'), Y.IsFold Y' γ := by
  choose W X hX using fun j : Fin m' => Y.exists_isFold fun β => if γ β = j.succ then 1 else 0
  obtain ⟨Z', X', hX'⟩ := Y.exists_isFold fun β => if γ β = 0 then 0 else 1
  have one {p : Prop} [Decidable p] : (if p then 1 else 0 : Fin 2) = Fin.succ 0 ↔ p := by
    split_ifs with h
    exacts [iff_of_true rfl h, iff_of_false (by decide) h]
  have hP (j) : (X j).part 0 = ⋃ β, ⋃ (_ : γ β = j.succ), Y.part β :=
    ((hX j).part 0).trans (iUnion_congr fun β => iUnion_congr_Prop one fun _ => rfl)
  have hc (j) : ((X j).stack 0).c = Z'.c := ((X j).c_eq 0).trans ((hX j).c_eq.trans hX'.c_eq.symm)
  have hi : ⋃ k, X'.part k = ⋃ j, (X j).part 0 := by
    ext q
    simp only [mem_iUnion, hP, hX'.part, exists_prop]
    constructor
    · rintro ⟨k, β, hβ, hq⟩
      obtain rfl := Fin.fin_one_eq_zero k
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 fun h : γ β = 0 => by simp [h] at hβ
      exact ⟨j, β, hj.symm, hq⟩
    · rintro ⟨j, β, hβ, hq⟩
      exact ⟨0, β, by simp [hβ], hq⟩
  refine ⟨Z', ⟨fun j => (X j).stack 0, fun j => (X j).part 0, hc, fun j => ?_,
    fun j => (X j).isInside 0, fun j j' hj => ?_, fun j => (X j).isCompact 0,
    fun j => (X j).subset 0, hi ▸ X'.isInside_iUnion⟩, hX'.c_eq, hP, fun j q t ht => ?_⟩
  · have h₁ := (X j).agree 0
    have h₂ := (hX j).agree.subset (subset_iUnion _ 0)
    have h₃ := (hX'.agree.symm Z'.c_lt.le (Z'.contDiff.differentiable (by simp))).subset
      ((subset_iUnion _ j).trans hi.superset)
    rw [(hX j).c_eq] at h₁ h₂
    rw [hX'.c_eq] at h₃ ⊢
    exact (h₁.trans h₂).trans h₃
  · refine disjoint_left.2 fun q hq hq' => hj ?_
    obtain ⟨β, hβ, hq⟩ := mem_iUnion₂.1 (hP j ▸ hq)
    obtain ⟨β', hβ', hq'⟩ := mem_iUnion₂.1 (hP j' ▸ hq')
    obtain rfl := part_eq hq hq'
    exact Fin.succ_injective _ (hβ.symm.trans hβ')
  · exact ((hX j).graph 0 q t ht).trans (exists_congr fun β => and_congr_left' one)

end Colours

/-- **The ends of a path of maps are joined** at every object, and so are their images, by the
identity if the path has a constant image. -/
theorem exists_hom_of_cylinder {D Y : NUpleSimplicialSpace.{0} 1} (K : cylinder D ⟶ Y) (w : D.Obj)
    {y y' : Y.Obj} (h₀ : objMap (cylinderIncl D 0 ≫ K) w = y)
    (h₁ : objMap (cylinderIncl D 1 ≫ K) w = y') :
    ∃ φ : hoCat.mk y ⟶ hoCat.mk y', ∀ {Y' : NUpleSimplicialSpace.{0} 1} (g : Y ⟶ Y') {k : D ⟶ Y'},
      K ≫ g = cylinderPoint D 1 ≫ k →
        HEq ((hoCat.map g).map φ) (𝟙 (hoCat.mk (objMap k w))) := by
  subst h₀ h₁
  have h (i : Fin 2) := (congrArg (intervalVertex i ≫ ·) (pathOf_curry (K.app (op (zeroIndex 1)))
    w).symm).trans (vertex_comp_pathOf_objMap (cylinderPath_ev K i) w)
  refine ⟨pathHom _ (h 0) (h 1), fun {Y'} g {k} hk => ?_⟩
  have e : (lift (𝟙 _) (SSet.const w) ≫ K.app (op (zeroIndex 1))) ≫ g.app _ =
      SSet.const (objMap k w) :=
    (Category.assoc _ _ _).trans ((congrArg (fun t => lift (𝟙 _) (SSet.const w) ≫ t.app _) hk).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k.app _) (lift_snd _ _)).trans
        (SSet.const_comp _ _))))
  have e' (i : Fin 2) : objMap g (objMap (cylinderIncl D i ≫ K) w) = objMap k w := by
    refine congrArg (fun t => objMap t w) (?_ : (cylinderIncl D i ≫ K) ≫ g = k)
    rw [Category.assoc, hk, cylinderIncl_point_assoc]
  have key : ∀ {δ : Δ[1] ⟶ Y'.obj (op (zeroIndex 1))} {c z z' : Y'.Obj} (_ : δ = SSet.const c)
      (_ : z = c) (_ : z' = c) (q₀ : intervalVertex 0 ≫ δ = SSet.const z)
      (q₁ : intervalVertex 1 ≫ δ = SSet.const z'), HEq (pathHom δ q₀ q₁) (𝟙 (hoCat.mk c)) := by
    rintro δ c _ _ rfl rfl rfl q₀ q₁
    exact heq_of_eq (pathHom_const q₀ q₁)
  have h' (i : Fin 2) := (Category.assoc _ _ (g.app _)).symm.trans ((congrArg (· ≫ _) (h i)).trans
    (SSet.const_comp _ _))
  exact (heq_of_eq (map_pathHom g _ (h 0) (h 1) (h' 0) (h' 1))).trans (key e (e' 0) (e' 1) _ _)

/-- The groups of the members for a map `γ` of finite pointed sets: members that are left out stay
by themselves. -/
def partGroup (γ : Fin m → Fin (m' + 1)) (β : Fin m) : Fin m ⊕ Fin m' :=
  Fin.cases (.inl β) .inr (γ β)

theorem partGroup_eq_inr_iff {γ : Fin m → Fin (m' + 1)} {β : Fin m} {j : Fin m'} :
    partGroup γ β = .inr j ↔ γ β = j.succ := by
  unfold partGroup
  generalize γ β = i
  induction i using Fin.cases with
  | zero => exact iff_of_false Sum.inl_ne_inr (Fin.succ_ne_zero j).symm
  | succ i => exact Sum.inr_injective.eq_iff.trans (Fin.succ_injective _).eq_iff.symm

/-- The columns of the groups. -/
theorem elim_partGroup {C : Type*} {γ : Fin m → Fin (m' + 1)} {t : Fin m → C} {s : Fin m' → C}
    (h : ∀ β j, γ β = j.succ → s j = t β) (β : Fin m) : Sum.elim t s (partGroup γ β) = t β := by
  have h' := h β
  unfold partGroup
  generalize γ β = i at h'
  induction i using Fin.cases with
  | zero => rfl
  | succ i => exact h' i rfl

section Rows

variable {D : Type*} [Category* D] {Z : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ D}
  {X : D} {c : SimplexCategory} {d : SimplexCategoryᵒᵖ} {γ : Fin m → Fin (m' + 1)}
  {t : Fin m → (c ⟶ ⦋1⦌)} {s : Fin m' → (c ⟶ ⦋1⦌)} {v : X ⟶ Z.obj ((m : ℕ), op ⦋1⦌, d)}
  {x : X ⟶ Z.obj ((m : ℕ), op c, d)}

/-- **The groups that are kept**, as single members of a row. -/
theorem IsGroupedRow.part (h : IsGroupedRow (partGroup γ) (Sum.elim t s) v x)
    (ht : ∀ β j, γ β = j.succ → s j = t β) :
    IsRow s (v ≫ Z.map (SegalGamma.ofFun γ ×ₘ 𝟙 _ ×ₘ 𝟙 d))
      (x ≫ Z.map (SegalGamma.ofFun γ ×ₘ 𝟙 _ ×ₘ 𝟙 d)) where
  group j := by
    have e : (keep fun β => partGroup γ β = .inr j) ≫ SegalGamma.ofFun γ =
        SegalGamma.ofFun γ ≫ keep fun i => id i = j := SegalGamma.hom_ext fun i => by
      induction i using Fin.cases with
      | zero => rfl
      | succ β =>
        refine (congrArg (SegalGamma.ofFun γ).hom.toFun (keep_succ _ β)).trans ?_
        change _ = (keep fun i => id i = j).hom.toFun (γ β)
        by_cases h' : γ β = j.succ
        · rw [if_pos (partGroup_eq_inr_iff.2 h'), h', keep_succ]
          exact h'.trans (if_pos rfl).symm
        · rw [if_neg fun e => h' (partGroup_eq_inr_iff.1 e)]
          generalize γ β = i at h'
          induction i using Fin.cases with
          | zero => rfl
          | succ i =>
            exact ((keep_succ _ i).trans (if_neg fun e => h' (congrArg Fin.succ e))).symm
    refine (comp_map_comp_map x _ _ rfl).trans ((comp_map_eq_comp_map (h.group (.inr j))
      (SegalGamma.ofFun γ ×ₘ 𝟙 _ ×ₘ 𝟙 _) ?_ ?_).trans (comp_map_comp_map v _ _ rfl).symm)
    · exact Prod.ext e rfl
    · exact Prod.ext e (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) rfl)
  column α := by
    have e : between (fun β => Sum.elim t s (partGroup γ β)) α ≫ SegalGamma.ofFun γ =
        SegalGamma.ofFun γ ≫ between s α := SegalGamma.hom_ext fun i => by
      induction i using Fin.cases with
      | zero => rfl
      | succ β =>
        refine (congrArg (SegalGamma.ofFun γ).hom.toFun (between_succ _ α β)).trans ?_
        change _ = (between s α).hom.toFun (γ β)
        rw [elim_partGroup ht]
        have h' : (SegalGamma.ofFun γ).hom.toFun β.succ = γ β := rfl
        have ht := ht β
        generalize γ β = i at h' ht
        induction i using Fin.cases with
        | zero =>
          split_ifs
          exacts [h', rfl]
        | succ i =>
          rw [between_succ, ht i rfl]
          split_ifs
          exacts [h', rfl]
    refine (comp_map_comp_map x _ _ rfl).trans ((comp_map_eq_comp_map (h.column α)
      (SegalGamma.ofFun γ ×ₘ 𝟙 _ ×ₘ 𝟙 _) ?_ ?_).trans (comp_map_comp_map v _ _ rfl).symm)
    · exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) rfl)
    · exact Prod.ext e rfl

/-- Members outside the lines may be left out of a row. -/
theorem IsRow.keep (h₀ : ∀ {X x} (f g : X ⟶ Z.obj ((0 : ℕ), x)), f = g) (h : IsRow t v x)
    (hv : ∀ j, IsUnitMap (v ≫ Z.map (𝟙 _ ×ₘ vertices 1 j ×ₘ 𝟙 d))) {p : Fin m → Prop}
    [DecidablePred p] (hp : ∀ β, ¬p β →
      (t β).toOrderHom 0 = 1 ∨ (t β).toOrderHom (Fin.last _) = 0) :
    IsRow t v (x ≫ Z.map (keep p ×ₘ 𝟙 _ ×ₘ 𝟙 d)) where
  group β := by
    refine (comp_map_comp_map x _ _ (h := (CircleCore.keep fun i => p i ∧ id i = β) ×ₘ 𝟙 _ ×ₘ 𝟙 d)
      (Prod.ext (keep_comp_keep _ _) (Prod.ext (Category.comp_id _) (Category.comp_id _)))).trans ?_
    by_cases hβ : p β
    · exact (congrArg (fun g => x ≫ Z.map (g ×ₘ 𝟙 _ ×ₘ 𝟙 d))
        (keep_congr fun i => and_iff_right_of_imp fun e : i = β => e ▸ hβ)).trans (h.group β)
    · refine (isUnitMap_comp_map x (fun i => ?_) _).eq h₀ ?_
      · induction i using Fin.cases with
        | zero => rfl
        | succ i =>
          exact (keep_succ _ i).trans (if_neg fun e : p i ∧ i = β => hβ (e.2 ▸ e.1))
      · obtain ⟨j, hj⟩ | ⟨i, i', hi, hi'⟩ := exists_const_or (t β)
        · rw [hj]
          exact (hv j).of_comp _ ((SimplexCategory.const c ⦋0⦌ 0).op ×ₘ 𝟙 d) rfl
        · obtain h' | h' := hp β hβ
          · exact absurd (h' ▸ (t β).toOrderHom.monotone (Fin.zero_le i)) (by rw [hi]; decide)
          · exact absurd (h' ▸ (t β).toOrderHom.monotone (Fin.le_last i')) (by rw [hi']; decide)
  column α := by
    have e : between t α ≫ CircleCore.keep p = between t α :=
      (keep_comp_keep _ _).trans (keep_congr fun β => and_iff_left_of_imp fun h => by
        by_contra hβ
        have h' (i) : (t β).toOrderHom (α.toOrderHom i) = i := congrArg (fun g => g.toOrderHom i) h
        obtain h₁ | h₁ := hp β hβ
        · exact absurd (h₁ ▸ (t β).toOrderHom.monotone (Fin.zero_le (α.toOrderHom 0)))
            (by rw [h']; decide)
        · exact absurd (h₁ ▸ (t β).toOrderHom.monotone (Fin.le_last (α.toOrderHom 1)))
            (by rw [h']; decide))
    refine (comp_map_comp_map x _ _ rfl).trans ((comp_map_eq_comp_map (h.column α)
      (CircleCore.keep p ×ₘ 𝟙 _ ×ₘ 𝟙 _) ?_ ?_))
    · exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) rfl)
    · exact Prod.ext e (Prod.ext (Category.comp_id _) (Category.comp_id _))

end Rows

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {D : NUpleSimplicialSpace.{0} 1} {Z : Stack b} {Y : Colouring Z m}
  {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {P : Y.Ground} {γ : Fin m → Fin (m' + 1)} {s' : Fin m' → (⦋a'⦌ ⟶ ⦋1⦌)}
  {φ : ⦋a'⦌ ⟶ ⦋a⦌} {M : ℕ}

/-- **The values of surfaces between selected lines** form a row, also if those in one column are
taken together. -/
theorem Colouring.isGroupedRow_members_part (hf : IsConstantOnClusters f M) (hm : m ≤ M)
    (hs₁ : ∀ β, (s β).toOrderHom 0 = 0 ∧ (s β).toOrderHom (Fin.last _) = 1)
    (hs : ∀ β j, γ β = j.succ → s' j = φ ≫ s β)
    (u : Fin (l + 1) → (Z.over (Y.site s P)).space.carrier) :
    IsGroupedRow (partGroup γ) (Sum.elim (fun β => φ ≫ s β) s') (cellMap f (Y.bordism l))
      (cellMap f (j := (m, op ⦋a'⦌, op ⦋b⦌))
        (StableStrTuple.reindex (columnMap φ b) (Y.members u).toTuple)) := by
  refine cellMap_left f (Y.members u).toTuple φ ▸ ⟨fun i => ?_, fun α => ?_⟩
  · have hi (β : Fin m) (h : (keep fun β => partGroup γ β = i).hom.toFun β.succ ≠ 0) :
        φ ≫ s β = Sum.elim (fun β => φ ≫ s β) s' i := by
      have h' : partGroup γ β = i := by
        by_contra h'
        exact h ((keep_succ _ β).trans (if_neg h'))
      exact h' ▸ (elim_partGroup hs β).symm
    refine (comp_map_comp_map _ _ _ ?_).trans ((hf.cellMap_eq hm (liesBetween_members u)
      liesBetween_bordism (fun i => (Stack.isCutAt_line u).levels i) (members_eq u hs₁)
      (keep fun β => partGroup γ β = i) (keep fun β => partGroup γ β = i) φ
      (Sum.elim (fun β => φ ≫ s β) s' i) (Sum.elim (fun β => φ ≫ s β) s' i)
      (fun β hβ _ _ => hi β hβ) (fun β _ _ _ => Category.comp_id _) fun β j =>
        and_congr_right fun hβ => ?_))
    · exact Prod.ext (Category.id_comp _) (Prod.ext (Category.comp_id _) (Category.comp_id _))
    · rw [hi β (hβ ▸ Fin.succ_ne_zero j), Category.comp_id]
  · have h := (((liesBetween_members u).isGroupedRow (γ := id) hf hm liesBetween_bordism
      (fun i => (Stack.isCutAt_line u).levels i) (members_eq u hs₁)).restrict φ).column α
    refine h.trans (congrArg (fun t => cellMap f (Y.bordism l) ≫
      (grids R).map (t ×ₘ 𝟙 _ ×ₘ 𝟙 _)) ?_)
    exact keep_congr fun β => Iff.of_eq (congrArg (α ≫ · = 𝟙 _) (elim_partGroup hs β).symm)

variable {Z' : Stack b} {Y' : Colouring Z' m'} (h : Y.IsFold Y' γ) {P' : Y'.Ground}
  (hP : P'.1 ⊆ P.1) (hs : ∀ β j, γ β = j.succ → s' j = φ ≫ s β)
  (hs₀ : ∀ β, γ β = 0 → (φ ≫ s β).toOrderHom 0 = 1 ∨ (φ ≫ s β).toOrderHom (Fin.last _) = 0)
  (u : Fin (l + 1) → (Z.over (Y.site s P)).space.carrier)

/-- The surfaces of some of the colours between selected lines. -/
theorem Colouring.IsFold.gamma_members :
    StableStrTuple.gamma (SegalGamma.ofFun γ).hom.toFun
        (StableStrTuple.reindex (columnMap φ b) (Y.members u).toTuple) =
      (Y'.members fun r => h.sheet hP φ hs hs₀ (u r)).toTuple := by
  have hg (j : Fin 3) :
      (levelMap a (SimplexCategory.δ (Fin.last (b + 1))) j).comp (columnMap φ b j) =
        (columnMap φ (b + 1) j).comp (levelMap a' (SimplexCategory.δ (Fin.last (b + 1))) j) := by
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  have hI : ((Y.members u).reindex (columnMap φ b)).I =
      (Y'.members fun r => h.sheet hP φ hs hs₀ (u r)).I :=
    congrArg Sheet.I ((congrArg (Pits.outer u) (funext hg)).trans
      ((h.isPart φ hs hs₀ P P' hP).isPart_over.outer_map u _).symm)
  refine (congrArg _ (PlanarFamily.toTuple_reindex _ _)).trans
    (PlanarFamily.toTuple_gamma _ _ _ hI fun j => Set.ext fun x => ?_)
  have hbox : x.2 ∈ boxFamily (Y'.members fun r => h.sheet hP φ hs hs₀ (u r)).I →
      x.2.1 1 ∈ Set.Ioo (Z.c 0) (Z.c (Fin.last b) + 1) := fun hb =>
    h.c_eq ▸ level_mem (Y := Y') (Stack.isCutAt_line fun r => h.sheet hP φ hs hs₀ (u r)) hb
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨hx, hb⟩
    obtain ⟨β, hβ, e⟩ := (h.graph j _ _ (hbox hb)).1 hx
    exact ⟨β, hβ, e, hI ▸ hb⟩
  · rintro ⟨β, hβ, hx, hb⟩
    have hb := hI ▸ hb
    exact ⟨(h.graph j _ _ (hbox hb)).2 ⟨β, hβ, hx⟩, hb⟩

include hs₀ in
/-- Colours outside the selected lines may be left out. -/
theorem Colouring.gamma_keep_members :
    StableStrTuple.gamma (keep fun β => γ β ≠ 0).hom.toFun
        (StableStrTuple.reindex (columnMap φ b) (Y.members u).toTuple) =
      StableStrTuple.reindex (columnMap φ b) (Y.members u).toTuple := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
  refine (mem_gamma_iff _ _ β z).trans ⟨?_, fun hz => ⟨β, ?_, hz⟩⟩
  · rintro ⟨β', hβ, hz⟩
    rw [keep_succ] at hβ
    split_ifs at hβ
    · exact Fin.succ_injective _ hβ ▸ hz
    · exact absurd hβ.symm (Fin.succ_ne_zero β)
  · refine (keep_succ _ β).trans (if_pos fun h => ?_)
    have h' := ((liesBetween_members u).mem_reindex_iff φ β z).1 hz
    obtain h₁ | h₁ := hs₀ β h
    · exact zero_ne_one (h'.2.1.symm.trans h₁)
    · exact zero_ne_one (h₁.symm.trans h'.2.2)

/-- Every simplicial space contains an empty one. -/
theorem exists_mono_of_isEmpty (D : NUpleSimplicialSpace.{0} 1) :
    ∃ (A : NUpleSimplicialSpace.{0} 1) (i : A ⟶ D), Mono i ∧ ∀ E, Nonempty (Unique (A ⟶ E)) := by
  let A : NUpleSimplicialSpace.{0} 1 :=
    (Functor.const _).obj ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})
  have h (E : NUpleSimplicialSpace.{0} 1) : Unique (A ⟶ E) :=
    { default :=
        { app _ := SSet.Subcomplex.isInitialBot.to _
          naturality _ _ _ := SSet.Subcomplex.isInitialBot.hom_ext _ _ }
      uniq _ := NatTrans.ext (funext fun _ => SSet.Subcomplex.isInitialBot.hom_ext _ _) }
  have (k : (Fin 1 → SimplexCategory)ᵒᵖ) : Mono ((h D).default.app k) :=
    have (l : SimplexCategoryᵒᵖ) : Mono (((h D).default.app k).app l) :=
      (mono_iff_injective _).2 fun x _ _ => x.2.elim
    NatTrans.mono_of_mono_app _
  exact ⟨A, (h D).default, NatTrans.mono_of_mono_app _, fun E => ⟨h E⟩⟩

variable {u : Fin (l + 1) → (Z.over (Y.site s P)).space.carrier}
  {N : (Discs.Bord m b).Obj} {N' : (Discs.Bord m' b).Obj} {q : D ⟶ Fill f N}
  {p : D ⟶ (Functor.const _).obj Δ[l]}

theorem keep_comp_mergeHom (γ : Fin m → Fin (m' + 1)) :
    (keep fun β => γ β ≠ 0) ≫ mergeHom m = SegalGamma.ofFun γ ≫ mergeHom m' :=
  SegalGamma.hom_ext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ β =>
      refine (congrArg (mergeHom m).hom.toFun (keep_succ _ β)).trans ?_
      change _ = (mergeHom m').hom.toFun (γ β)
      generalize γ β = i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact congrArg (mergeHom m).hom.toFun (if_pos (Fin.succ_ne_zero i))

/-- **A part of states in a row as states in a row.** -/
theorem RowStates.exists_part (hR : IsStrictTarget R) (hf : IsConstantOnSheets f x)
    (hc : IsConstantOnClusters f M) (hm : m ≤ M) (hN : Y.bordism 0 = N)
    (hs₁ : ∀ β, (s β).toOrderHom 0 = 0 ∧ (s β).toOrderHom (Fin.last _) = 1)
    (hN' : objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) N = N') (X : RowStates f u p q) :
    ∃ (X' : RowStates f (fun r => h.sheet hP φ hs hs₀ (u r)) p
        (q ≫ Fill.fold f (SegalGamma.ofFun γ) hN'))
      (K : cylinder D ⟶ (labelledWells b).space x ⦋a'⦌),
      cylinderIncl D 0 ≫ K = X.label hR.point hf ≫ ColumnSystem.restrict φ ∧
        cylinderIncl D 1 ≫ K = X'.label hR.point hf ∧
          ∀ α : ⦋1⦌ ⟶ ⦋a'⦌, K ≫ ColumnSystem.restrict α =
            cylinderPoint D 1 ≫ X'.label hR.point hf ≫ ColumnSystem.restrict α := by
  have h₀ := exists_unique_of_subsingleton x hR.point
  have unit {j k} {g : Fill f N ⟶ (grids R).obj j} {t : j ⟶ k}
      (h : g ≫ (grids R).map t = constHom (unitObj h₀ k) _) :
      IsUnitMap ((q ≫ g) ≫ (grids R).map t) := by
    rw [Category.assoc, h, comp_constHom]
    exact isUnitMap_constHom h₀
  have hv (j) : IsUnitMap ((q ≫ fillingsι _) ≫ (grids R).map (𝟙 _ ×ₘ vertices 1 j ×ₘ 𝟙 _)) :=
    unit (fillingsι_side h₀ _ j)
  have hl : IsUnitMap ((q ≫ fillingsι _) ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0)) :=
    unit (fillingsι_row h₀ _)
  let U : D ⟶ (grids R).obj ((m : ℕ), op ⦋a'⦌, op ⦋b⦌) := p ≫ cellMap f (j := (m, op ⦋a'⦌, op ⦋b⦌))
    (StableStrTuple.reindex (columnMap φ b) (Y.members u).toTuple)
  have hU : IsGroupedRow (partGroup γ) (Sum.elim (fun β => φ ≫ s β) s') ((q ≫ fillingsι _) ≫
      (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op)) U := by
    have h := (Colouring.isGroupedRow_members_part hc hm hs₁ hs u).comp p
    rw [Colouring.cellMap_bordism, comp_constHom, hN] at h
    have e := (congrArg (q ≫ ·) (fillingsι_face (objMap ((gridsHom f).app _) N))).trans
      (comp_constHom q _)
    exact (((Category.assoc _ _ _).trans e).symm ▸ h)
  obtain ⟨A, i, _, hA⟩ := exists_mono_of_isEmpty D
  have ext {E} (g g' : A ⟶ E) : g = g' := (hA E).some.instSubsingleton.elim _ _
  obtain ⟨x₀, -, hx₀, low₀, up₀⟩ := exists_state_isGroupedRow hR.fibrant hR.monoidal hR.point
    (partGroup γ) (Sum.elim (fun β => φ ≫ s β) s') i hv (y := (hA _).some.default) hl
    ⟨fun _ => ext _ _, fun _ => ext _ _⟩ ⟨(hA _).some.default, ext _ _⟩ hU (ext _ _)
  let k := keep fun β => γ β ≠ 0
  let x₁ := x₀ ≫ (grids R).map (k ×ₘ 𝟙 _ ×ₘ 𝟙 _)
  let xφ := X.cell ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _)
  have e : (fun β => Sum.elim (fun β => φ ≫ s β) s' (partGroup γ β)) = fun β => φ ≫ s β :=
    funext (elim_partGroup hs)
  have hx₁ : IsRow (fun β => φ ≫ s β) (q ≫ fillingsι _) x₁ := by
    refine IsRow.keep (hom_ext_of_subsingleton hR.point) ?_ hv fun β hβ => hs₀ β (not_not.1 hβ)
    exact e ▸ hx₀.isRow
  have up₁ : x₁ ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) = U :=
    (map_comp_map_eq (label_comp_step _ _)).trans ((congrArg (· ≫ _) up₀).trans
      ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) ((cellMap_gamma f _ k).trans
        (congrArg (cellMap f) (Colouring.gamma_keep_members hs₀ u))))))
  have upφ : xφ ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) = U :=
    (map_comp_map_eq (face_comp_line _ _ _).symm).trans ((congrArg (· ≫ _) X.upper).trans
      ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) (cellMap_left f _ φ))))
  have low₁ : IsUnitMap (x₁ ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0)) := by
    have e := map_comp_map_eq (Z := grids R) (y := x₀)
      (label_comp_step (a := op ⦋a'⦌) k (vertices (b + 1) 0))
    exact e ▸ low₀.comp_map k (𝟙 _)
  have lowφ : IsUnitMap (xφ ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0)) := by
    have e := map_comp_map_eq (Z := grids R) (y := X.cell)
      (face_comp_line (𝟙 _) (vertices (b + 1) 0) φ.op)
    exact e ▸ X.low.comp_map _ _
  have hφ : IsRow (fun β => φ ≫ s β) (q ≫ fillingsι _) xφ := X.isRow.restrict φ
  have hι (i : Fin 2) {E} (g : D ⟶ E) := cylinderIncl_point_assoc D i g
  have cyl {j k} {t : j ⟶ k} {g : D ⟶ (grids R).obj j} (h : IsUnitMap (g ≫ (grids R).map t)) :
      IsUnitMap ((cylinderPoint D 1 ≫ g) ≫ (grids R).map t) := by
    obtain ⟨t', ht⟩ := h
    exact ⟨cylinderPoint D 1 ≫ t', (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ht).trans
      (Category.assoc _ _ _).symm)⟩
  obtain ⟨H, hH, row, low, up⟩ := exists_state_isGroupedRow hR.fibrant hR.monoidal hR.point id
    (fun β => φ ≫ s β) (cylinderEnds D) (v := cylinderPoint D 1 ≫ q ≫ fillingsι _)
    (y := endsDesc xφ x₁) (u := cylinderPoint D 1 ≫ U) (fun j => cyl (hv j)) (cyl hl)
    (by
      rw [cylinderEnds_comp, hι, hι]
      exact hφ.endsDesc hx₁)
    ((endsDesc_comp _ _ _).symm ▸ lowφ.endsDesc low₁)
    (by
      rw [Category.assoc]
      exact (e ▸ hU.isRow : IsGroupedRow id (fun β => φ ≫ s β) _ U).comp (cylinderPoint D 1))
    (by rw [cylinderEnds_comp, hι, hι, endsDesc_comp, upφ, up₁])
  let u' (r) := h.sheet hP φ hs hs₀ (u r)
  have hγ := (cellMap_gamma f _ (SegalGamma.ofFun γ)).trans
    (congrArg (cellMap f) (h.gamma_members hP hs hs₀ u))
  have merge {E : NUpleSimplicialSpace.{0} 1} {c d : SimplexCategoryᵒᵖ}
      (g : E ⟶ (grids R).obj ((m : ℕ), c, d)) : (g ≫ (grids R).map (k ×ₘ 𝟙 _ ×ₘ 𝟙 _)) ≫
        (grids R).map (mergeHom m ×ₘ 𝟙 _ ×ₘ 𝟙 _) =
      (g ≫ (grids R).map (SegalGamma.ofFun γ ×ₘ 𝟙 _ ×ₘ 𝟙 _)) ≫
        (grids R).map (mergeHom m' ×ₘ 𝟙 _ ×ₘ 𝟙 _) :=
    map_comp_map_eq (Prod.ext (keep_comp_mergeHom γ) rfl)
  have base : U ≫ (grids R).map (mergeHom m ×ₘ 𝟙 _ ×ₘ 𝟙 _) =
      p ≫ cellMap f (Stack.cell Y'.isInside_iUnion u').base := by
    refine (Category.assoc _ _ _).trans (congrArg (p ≫ ·) ?_)
    refine (congrArg (· ≫ _) ((cellMap_gamma f _ k).trans
      (congrArg (cellMap f) (Colouring.gamma_keep_members hs₀ u))).symm).trans ?_
    refine (merge _).trans ((congrArg (· ≫ _) hγ).trans ((cellMap_gamma f _ _).trans
      (congrArg (cellMap f) (Y'.gamma_members u' fun _ => rfl))))
  let X' : RowStates f u' p (q ≫ Fill.fold f (SegalGamma.ofFun γ) hN') :=
    { cell := x₀ ≫ (grids R).map (SegalGamma.ofFun γ ×ₘ 𝟙 _ ×ₘ 𝟙 _)
      isRow := by
        have e : (q ≫ Fill.fold f (SegalGamma.ofFun γ) hN') ≫ fillingsι _ =
            (q ≫ fillingsι _) ≫ (grids R).map (SegalGamma.ofFun γ ×ₘ 𝟙 _ ×ₘ 𝟙 _) :=
          (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsMap_ι _ _ _ _)).trans
            (Category.assoc _ _ _).symm)
        exact e.symm ▸ hx₀.part hs
      low := by
        have e := map_comp_map_eq (Z := grids R) (y := x₀)
          (label_comp_step (a := op ⦋a'⦌) (SegalGamma.ofFun γ) (vertices (b + 1) 0))
        exact e ▸ low₀.comp_map _ _
      upper := (map_comp_map_eq (label_comp_step _ _)).trans ((congrArg (· ≫ _) up₀).trans
        ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) hγ))) }
  let t : States x a' b ((cylinderPoint D 1 ≫ p) ≫
      cellMap f (Stack.cell Y'.isInside_iUnion u').base) :=
    IsRow.states hR.point row low (mergeHom m) (by
      rw [up, Category.assoc, base, Category.assoc])
  let w := Stack.cell Y'.isInside_iUnion u'
  have ends (i) {t' : States x a' b (p ≫ cellMap f w.base)}
      (ht : cylinderIncl D i ≫ t.cell = t'.cell) :
      cylinderIncl D i ≫ w.label hf (cylinderPoint D 1 ≫ p) t = w.label hf p t' :=
    labelledWells.hom_ext ht
      ((congrArg (cylinderIncl D i ≫ ·) (Category.assoc _ p (cellMap f w.floor))).trans (hι i _))
      ((congrArg (cylinderIncl D i ≫ ·) (Category.assoc _ p (cellMap f w.sheet))).trans (hι i _))
  refine ⟨X', w.label hf (cylinderPoint D 1 ≫ p) t, ?_, ends 1 ?_, fun α => ?_⟩
  · let t₀ : States x a' b (p ≫ cellMap f w.base) :=
      IsRow.states hR.point hφ lowφ (mergeHom m) (by rw [upφ, base])
    refine Eq.trans (ends 0 (t' := t₀) ?_) (X.label_restrict hR.point hf h hP φ hs hs₀ (t := t₀)
      (comp_map_comp_map _ _ _ (Prod.ext (Category.id_comp _)
        (Prod.ext (Category.comp_id _) (Category.comp_id _)))).symm).symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (cylinderIncl_comp hH 0))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (cylinderIncl_comp hH 1)).trans
      (merge _))
  · have comm {E : NUpleSimplicialSpace.{0} 1} (g : E ⟶ (grids R).obj ((m : ℕ), _, _)) :=
      map_comp_map_eq (Z := grids R) (y := g)
        (face_comp_line (mergeHom m) (𝟙 (op ⦋b + 1⦌)) α.op)
    have col : H ≫ (grids R).map (𝟙 _ ×ₘ α.op ×ₘ 𝟙 _) =
        cylinderPoint D 1 ≫ x₁ ≫ (grids R).map (𝟙 _ ×ₘ α.op ×ₘ 𝟙 _) :=
      (IsGroupedRow.column row α).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (IsGroupedRow.column hx₁ α).symm))
    have state : t.cell ≫ (grids R).map (𝟙 _ ×ₘ α.op ×ₘ 𝟙 _) =
        cylinderPoint D 1 ≫ (X'.states (x := x) hR.point).cell ≫
          (grids R).map (𝟙 _ ×ₘ α.op ×ₘ 𝟙 _) :=
      (comm H).trans ((congrArg (· ≫ _) col).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((comm x₁).symm.trans (congrArg (· ≫ _) (merge x₀))))))
    refine labelledWells.hom_ext ?_ ?_ ?_
    · exact state
    · exact (congrArg (· ≫ (grids R).map _) (Category.assoc (cylinderPoint D 1) p
        (cellMap f w.floor))).trans (Category.assoc _ _ _)
    · exact (congrArg (· ≫ (grids R).map _) (Category.assoc (cylinderPoint D 1) p
        (cellMap f w.sheet))).trans (Category.assoc _ _ _)

end AdditionalLemmas.CircleCore

end
