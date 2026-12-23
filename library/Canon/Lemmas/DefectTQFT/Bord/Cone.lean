/-
Coning an isomorphism of links.
-/
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation
import Mathlib.Algebra.BigOperators.Field

/-!
# Cones

A complex is a cone at a vertex `a` when every simplex stays one, in the same stratum, after `a`
is added.  An isomorphism between the links of the apexes of two cones, with equal data at the
apexes, extends over the cones.

* `DefectTQFT.StratifiedComplex.IsConeAt P a`.
* `DefectTQFT.StratifiedComplex.exists_iso_of_isConeAt`: the coned isomorphism.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {a b : ℕ}

/-- The complex is a cone at the vertex `a`, the strata continuing to the apex. -/
structure IsConeAt (P : StratifiedComplex L c) (a : ℕ) : Prop where
  apex : {a} ∈ P.faces
  insert_mem : ∀ s ∈ P.faces, insert a s ∈ P.faces
  label_insert : ∀ s ∈ P.faces, s ≠ {a} → P.label (insert a s) = P.label s

/-- A determinant of points of a simplex expanded along a vertex, which is moved to the end of
the listing. -/
theorem frameDet_expand {m : ℕ} {s : Finset ℕ} (hs : s.card = m + 1) (ha : a ∈ s)
    (h₀ : (s.erase a).card = m) (p : Fin (m + 1) → ℕ → ℝ) :
    frameDet s hs p = (((shuffleSign (s.erase a) {a} : ℤˣ) : ℤ) : ℝ) *
      ((-1) ^ m * ∑ i : Fin (m + 1),
        (-1) ^ (i : ℕ) * p i a * frameDet (s.erase a) h₀ (fun j => p (i.succAbove j))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, s.orderEmbOfFin hs r = a :=
    Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact ha)
  have hcols : (fun j => s.orderEmbOfFin hs (r.succAbove j)) = (s.erase a).orderEmbOfFin h₀ :=
    Finset.orderEmbOfFin_unique h₀ (fun j => Finset.mem_erase.2
      ⟨fun h => r.succAbove_ne j ((s.orderEmbOfFin hs).injective (h.trans hr.symm)),
        Finset.orderEmbOfFin_mem s hs _⟩)
      ((s.orderEmbOfFin hs).strictMono.comp (Fin.strictMono_succAbove r))
  have hgt : (s.erase a).filter (a < ·) =
      (Finset.Ioi r).map (s.orderEmbOfFin hs).toEmbedding := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_map, Finset.mem_Ioi,
      RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨⟨_, hv⟩, hav⟩ => ?_, ?_⟩
    · obtain ⟨q, rfl⟩ : ∃ q, s.orderEmbOfFin hs q = v :=
        Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hv)
      exact ⟨q, (s.orderEmbOfFin hs).lt_iff_lt.1 (hr.symm ▸ hav), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have h : a < s.orderEmbOfFin hs q := hr ▸ (s.orderEmbOfFin hs).lt_iff_lt.2 hq
      exact ⟨⟨h.ne', Finset.orderEmbOfFin_mem s hs _⟩, h⟩
  have hpair : (((s.erase a) ×ˢ ({a} : Finset ℕ)).filter fun q => q.2 < q.1).card = m - r := by
    have : ((s.erase a) ×ˢ ({a} : Finset ℕ)).filter (fun q => q.2 < q.1) =
        ((s.erase a).filter (a < ·)) ×ˢ ({a} : Finset ℕ) := by
      ext ⟨v, w⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hv, rfl⟩, h⟩
        exact ⟨⟨hv, h⟩, rfl⟩
      · rintro ⟨⟨hv, h⟩, rfl⟩
        exact ⟨⟨hv, rfl⟩, h⟩
    rw [this, Finset.card_product, hgt, Finset.card_map, Fin.card_Ioi, Finset.card_singleton]
    omega
  have hsgn : (((shuffleSign (s.erase a) {a} : ℤˣ) : ℤ) : ℝ) * (-1) ^ m = (-1) ^ (r : ℕ) := by
    rw [shuffleSign, hpair]
    push_cast
    have hrm : (r : ℕ) ≤ m := by omega
    rw [← pow_add, show m - r + m = (r : ℕ) + 2 * (m - r) by omega, pow_add, pow_mul]
    simp
  rw [frameDet, Matrix.det_succ_column _ r, ← mul_assoc, hsgn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply, hr, frameDet, ← hcols, pow_add]
  rw [show (Matrix.of fun i j => p i (s.orderEmbOfFin hs j)).submatrix i.succAbove r.succAbove =
    Matrix.of fun j k => p (i.succAbove j) (s.orderEmbOfFin hs (r.succAbove k)) from rfl]
  ring

namespace IsConeAt

/-- The simplices of the link of the apex are those of the cone that miss it. -/
theorem mem_faces_link (hP : IsConeAt P a) {u : Finset ℕ} :
    u ∈ (P.link a).faces ↔ u ∈ P.faces ∧ a ∉ u := by
  show (if a ∈ u ∨ u = ∅ then none else P.label (insert a u)).isSome ↔ _
  split_ifs with h
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and, not_not]
    intro hu
    exact h.resolve_right (nonempty_of_mem_faces hu).ne_empty
  · obtain ⟨hau, hne⟩ := not_or.1 h
    exact ⟨fun hs => ⟨P.isSome_of_subset hs (Finset.subset_insert a u)
      (Finset.nonempty_iff_ne_empty.2 hne), hau⟩, fun hu => hP.insert_mem u hu.1⟩

/-- The labels of the link of the apex are those of the cone. -/
theorem label_link (hP : IsConeAt P a) {u : Finset ℕ} (hu : u ∈ P.faces) (ha : a ∉ u) :
    (P.link a).label u = P.label u := by
  show (if a ∈ u ∨ u = ∅ then none else P.label (insert a u)) = _
  rw [if_neg (not_or.2 ⟨ha, (nonempty_of_mem_faces hu).ne_empty⟩)]
  exact hP.label_insert u hu fun h => ha (by simp [h])

/-- A simplex top in its stratum holds the apex. -/
theorem mem_of_isTop (hP : IsConeAt P a) {s : Finset ℕ} (hs : P.IsTop s) : a ∈ s := by
  by_contra ha
  obtain ⟨x, hx, hc⟩ := hs
  have hsf : s ∈ P.faces := mem_faces.2 (by rw [hx]; rfl)
  have h := P.card_le ((hP.label_insert s hsf fun h => ha (by simp [h])).trans hx)
  rw [Finset.card_insert_of_notMem ha] at h
  omega

/-- The points of the link of the apex are those of the cone with no weight at the apex. -/
theorem mem_points_link (hP : IsConeAt P a) (y : (P.link a).Space) :
    y.1 ∈ P.points ∧ y.1 a = 0 :=
  have h := hP.mem_faces_link.1 y.2.2.2.1
  ⟨mem_points_of_mem_faces h.1 y.2.1 (fun _ hv => eq_zero_of_support_subset y subset_rfl hv)
    (sum_eq_one _ y (Finset.filter_subset _ _) subset_rfl),
    eq_zero_of_support_subset y subset_rfl h.2⟩

theorem apex_weight_le_one (x : P.Space) : x.1 a ≤ 1 := by
  by_cases ha : a ∈ P.vertexFinset
  · exact x.2.2.2.2 ▸ Finset.single_le_sum (fun w _ => x.2.1 w) ha
  · rw [x.2.2.1 a ha]; exact zero_le_one

/-- The other coordinates vanish at a point of weight one at the apex. -/
theorem eq_zero_of_apex_eq_one (hP : IsConeAt P a) (x : P.Space) (hx : x.1 a = 1) {v : ℕ}
    (hv : v ≠ a) : x.1 v = 0 := by
  classical
  by_contra hne
  have hva : v ∈ P.vertexFinset :=
    Finset.mem_of_mem_filter v ((ne_zero_iff_mem_support x v).1 hne)
  have haa : a ∈ P.vertexFinset := subset_vertexFinset hP.apex (Finset.mem_singleton_self a)
  have := Finset.sum_le_sum_of_subset_of_nonneg
    (s := ({v, a} : Finset ℕ)) (t := P.vertexFinset) (f := x.1)
    (Finset.insert_subset hva (Finset.singleton_subset_iff.2 haa)) fun w _ _ => x.2.1 w
  rw [Finset.sum_pair hv, x.2.2.2.2, hx] at this
  exact hne (le_antisymm (by linarith) (x.2.1 v))

/-- The point of the base below a point other than the apex. -/
def base (hP : IsConeAt P a) (x : P.Space) (hx : x.1 a < 1) : (P.link a).Space :=
  ⟨fun v => if v = a then 0 else x.1 v / (1 - x.1 a), by
    classical
    have hpos : 0 < 1 - x.1 a := by linarith
    have hvf : (P.support x.1).erase a ∈ (P.link a).faces := by
      refine hP.mem_faces_link.2 ⟨mem_faces.2 (P.isSome_of_subset x.2.2.2.1
        (Finset.erase_subset _ _) ?_), Finset.notMem_erase a _⟩
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      have hsub : P.support x.1 ⊆ {a} := fun v hv => Finset.mem_singleton.2 <| by
        by_contra hne
        simpa [he] using Finset.mem_erase.2 ⟨hne, hv⟩
      have h := sum_eq_one P x (Finset.singleton_subset_iff.2 (subset_vertexFinset hP.apex
        (Finset.mem_singleton_self a))) hsub
      rw [Finset.sum_singleton] at h
      linarith
    refine mem_points_of_mem_faces hvf (fun v => ?_) (fun v hv => ?_) ?_
    · split_ifs
      · exact le_rfl
      · exact div_nonneg (x.2.1 v) hpos.le
    · split_ifs with h
      · rfl
      · rw [eq_zero_of_support_subset x subset_rfl fun h' => hv (Finset.mem_erase.2 ⟨h, h'⟩),
          zero_div]
    · rw [Finset.sum_congr rfl fun v hv => if_neg (Finset.mem_erase.1 hv).1, ← Finset.sum_div,
        div_eq_one_iff_eq hpos.ne']
      have h : ∑ v ∈ P.support x.1, x.1 v = 1 :=
        sum_eq_one P x (Finset.filter_subset _ _) subset_rfl
      by_cases ha : a ∈ P.support x.1
      · rw [← Finset.add_sum_erase _ _ ha] at h
        exact eq_sub_of_add_eq' h
      · rw [Finset.erase_eq_of_notMem ha, eq_zero_of_support_subset x subset_rfl ha, sub_zero]
        exact h⟩

theorem support_base (hP : IsConeAt P a) (x : P.Space) (hx : x.1 a < 1) :
    (P.link a).support (hP.base x hx).1 = (P.support x.1).erase a := by
  ext v
  rw [← ne_zero_iff_mem_support, Finset.mem_erase, ← ne_zero_iff_mem_support]
  simp only [base]
  split_ifs with h
  · simp [h]
  · simp [h, sub_ne_zero.2 hx.ne']

theorem base_eq_of_apex_eq_zero (hP : IsConeAt P a) (x : P.Space) (hx : x.1 a = 0) :
    (hP.base x (hx ▸ one_pos)).1 = x.1 := by
  funext v
  simp only [base, hx, sub_zero, div_one]
  split_ifs with h
  · rw [h, hx]
  · rfl

end IsConeAt

/-- A continuous piecewise linear map out of a complex is globally a selection among finitely
many affine maps. -/
theorem exists_global_selection (f : P.Space → ℕ → ℝ)
    (hf : ∀ x, PL.IsAffineSelectionAt Subtype.val f x) :
    ∃ A : Finset ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)), ∀ x, ∃ g ∈ A, f x = g x.1 := by
  classical
  choose U hU A hA using hf
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  refine ⟨t.biUnion A, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht.2 (mem_univ x))
  obtain ⟨g, hg, he⟩ := hA y x hxy
  exact ⟨g, Finset.mem_biUnion.2 ⟨y, hy, hg⟩, he⟩

section ConeMap

variable (hP : IsConeAt P a) (hQ : IsConeAt Q b) (e : Iso (P.link a) (Q.link b))

/-- The cone on `e`: the weight of the apex is kept and the base is moved by `e`. -/
def coneFun (x : P.Space) : ℕ → ℝ :=
  if hx : x.1 a < 1 then
    fun v => if v = b then x.1 a else (1 - x.1 a) * (e.toHomeomorph (hP.base x hx)).1 v
  else Pi.single b 1

theorem coneFun_apex (x : P.Space) : coneFun hP e x b = x.1 a := by
  unfold coneFun
  split_ifs with hx
  · simp
  · rw [Pi.single_eq_same]
    exact (le_antisymm (IsConeAt.apex_weight_le_one x) (not_lt.1 hx)).symm

theorem coneFun_of_ne (x : P.Space) (hx : x.1 a < 1) {v : ℕ} (hv : v ≠ b) :
    coneFun hP e x v = (1 - x.1 a) * (e.toHomeomorph (hP.base x hx)).1 v := by
  rw [coneFun, dif_pos hx]
  exact if_neg hv

theorem coneFun_of_not_lt (x : P.Space) (hx : ¬ x.1 a < 1) :
    coneFun hP e x = Pi.single b 1 :=
  dif_neg hx

theorem coneFun_nonneg (x : P.Space) (v : ℕ) : 0 ≤ coneFun hP e x v := by
  by_cases hv : v = b
  · subst hv; rw [coneFun_apex]; exact x.2.1 a
  · by_cases hx : x.1 a < 1
    · rw [coneFun_of_ne hP e x hx hv]
      exact mul_nonneg (by linarith) ((e.toHomeomorph _).2.1 v)
    · rw [coneFun_of_not_lt hP e x hx, Pi.single_eq_of_ne hv]

include hQ in
theorem coneFun_mem (x : P.Space) : coneFun hP e x ∈ Q.points := by
  classical
  by_cases hx : x.1 a < 1
  · set y := e.toHomeomorph (hP.base x hx)
    have hy := hQ.mem_faces_link.1 y.2.2.2.1
    refine mem_points_of_mem_faces (hQ.insert_mem _ hy.1) (coneFun_nonneg hP e x)
      (fun v hv => ?_) ?_
    · rw [Finset.mem_insert, not_or] at hv
      rw [coneFun_of_ne hP e x hx hv.1]
      exact mul_eq_zero_of_right _ (eq_zero_of_support_subset y subset_rfl hv.2)
    · rw [Finset.sum_insert hy.2, coneFun_apex,
        Finset.sum_congr rfl fun v hv => coneFun_of_ne hP e x hx fun h =>
          hy.2 (by rw [h] at hv; exact hv),
        ← Finset.mul_sum,
        show ∑ v ∈ (Q.link b).support y.1, y.1 v = 1 from
          sum_eq_one _ y (Finset.filter_subset _ _) subset_rfl]
      ring
  · rw [coneFun_of_not_lt hP e x hx]
    exact mem_points_of_mem_faces hQ.apex (fun v => by
      by_cases h : v = b
      · simp [h]
      · simp [Pi.single_eq_of_ne h]) (fun v hv => Pi.single_eq_of_ne (by simpa using hv) _)
      (by simp)

/-- The cone on `e` as a map of spaces. -/
def coneMap (x : P.Space) : Q.Space := ⟨coneFun hP e x, coneFun_mem hP hQ e x⟩

theorem coneMap_apex (x : P.Space) : (coneMap hP hQ e x).1 b = x.1 a := coneFun_apex hP e x

theorem base_coneMap (x : P.Space) (hx : x.1 a < 1) :
    hQ.base (coneMap hP hQ e x) ((coneMap_apex hP hQ e x).trans_lt hx) =
      e.toHomeomorph (hP.base x hx) := by
  refine Subtype.ext (funext fun v => ?_)
  show (if v = b then 0 else coneFun hP e x v / (1 - coneFun hP e x b)) = _
  by_cases hv : v = b
  · subst hv
    rw [if_pos rfl]
    exact (hQ.mem_points_link _).2.symm
  · rw [if_neg hv, coneFun_apex, coneFun_of_ne hP e x hx hv]
    exact mul_div_cancel_left₀ _ (sub_pos.2 hx).ne'

theorem coneMap_symm_coneMap (x : P.Space) :
    coneMap hQ hP e.symm (coneMap hP hQ e x) = x := by
  refine Subtype.ext (funext fun v => ?_)
  change coneFun hQ e.symm (coneMap hP hQ e x) v = x.1 v
  by_cases hv : v = a
  · subst hv
    rw [coneFun_apex]
    exact coneFun_apex hP e x
  · by_cases hx : x.1 a < 1
    · have hx' : (coneMap hP hQ e x).1 b < 1 := (coneMap_apex hP hQ e x).trans_lt hx
      rw [coneFun_of_ne hQ e.symm _ hx' hv, base_coneMap hP hQ e x hx]
      simp only [Iso.symm, Homeomorph.symm_apply_apply, coneMap, coneFun_apex, IsConeAt.base,
        if_neg hv]
      exact mul_div_cancel₀ _ (sub_pos.2 hx).ne'
    · rw [coneFun_of_not_lt hQ e.symm _ (by simpa [coneMap, coneFun_apex] using hx),
        Pi.single_eq_of_ne hv]
      exact (hP.eq_zero_of_apex_eq_one x
        (le_antisymm (IsConeAt.apex_weight_le_one x) (not_lt.1 hx)) hv).symm

include hQ in
theorem exists_selection_coneFun :
    ∃ A : Finset ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)), ∀ x : P.Space, ∃ g ∈ A, coneFun hP e x = g x.1 := by
  classical
  obtain ⟨A, hA⟩ := exists_global_selection _ e.isPL
  let d : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := LinearMap.id - (LinearMap.proj a).smulRight (Pi.single a 1)
  let apexLine : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := (LinearMap.proj a).smulRight (Pi.single b 1)
  let lift : ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)) → ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)) := fun g =>
    (apexLine + g.linear.comp d - (LinearMap.proj a).smulRight (g 0)).toAffineMap +
      AffineMap.const ℝ _ (g 0)
  have hlift : ∀ g x, lift g x =
      x a • Pi.single b 1 + g.linear (x - x a • Pi.single a 1) + (1 - x a) • g 0 := fun g x => by
    simp only [lift, apexLine, d, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      LinearMap.comp_apply, LinearMap.id_apply, AffineMap.const_apply]
    module
  refine ⟨insert (lift 0) (A.image lift), fun x => ?_⟩
  by_cases hx : x.1 a < 1
  · obtain ⟨g, hg, he⟩ := hA (hP.base x hx)
    refine ⟨lift g, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hg), ?_⟩
    have hne : 1 - x.1 a ≠ 0 := (sub_pos.2 hx).ne'
    have hb : x.1 - x.1 a • Pi.single a 1 = (1 - x.1 a) • (hP.base x hx).1 := by
      funext v
      by_cases hv : v = a
      · simp [hv, IsConeAt.base]
      · simp [hv, IsConeAt.base, mul_div_cancel₀ _ hne]
    rw [hlift, hb, map_smul, add_assoc, ← smul_add,
      show g.linear (hP.base x hx).1 + g 0 = g (hP.base x hx).1 from (congrFun g.decomp _).symm,
      ← he]
    funext v
    by_cases hv : v = b
    · subst hv
      simp [coneFun_apex, (hQ.mem_points_link (e.toHomeomorph (hP.base x hx))).2]
    · simp [coneFun_of_ne hP e x hx hv, hv]
  · refine ⟨lift 0, Finset.mem_insert_self _ _, ?_⟩
    have h1 : x.1 a = 1 := le_antisymm (IsConeAt.apex_weight_le_one x) (not_lt.1 hx)
    simp [coneFun_of_not_lt hP e x hx, hlift, h1]

theorem continuous_coneMap : Continuous (coneMap hP hQ e) := by
  refine continuous_induced_rng.2 (continuous_pi fun v => ?_)
  show Continuous fun x : P.Space => coneFun hP e x v
  by_cases hv : v = b
  · subst hv
    simp only [coneFun_apex]
    exact (continuous_apply a).comp continuous_subtype_val
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x.1 a < 1
  · have hU : IsOpen {y : P.Space | y.1 a < 1} :=
      isOpen_lt ((continuous_apply a).comp continuous_subtype_val) continuous_const
    refine ContinuousOn.continuousAt (s := {y : P.Space | y.1 a < 1}) ?_ (hU.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    have hbase : Continuous fun y : {y : P.Space | y.1 a < 1} => hP.base y.1 y.2 := by
      refine continuous_induced_rng.2 (continuous_pi fun w => ?_)
      simp only [Function.comp_def, IsConeAt.base]
      split_ifs
      · exact continuous_const
      · exact (((continuous_apply w).comp continuous_subtype_val).comp continuous_subtype_val).div
          (continuous_const.sub
            (((continuous_apply a).comp continuous_subtype_val).comp continuous_subtype_val))
          fun y => (sub_pos.2 y.2).ne'
    refine ((((continuous_const (y := (1 : ℝ))).sub
      (((continuous_apply a).comp continuous_subtype_val).comp continuous_subtype_val))).mul
        (((continuous_apply v).comp continuous_subtype_val).comp
          (e.toHomeomorph.continuous.comp hbase))).congr fun y => ?_
    exact (coneFun_of_ne hP e y.1 y.2 hv).symm
  · have h1 : x.1 a = 1 := le_antisymm (IsConeAt.apex_weight_le_one x) (not_lt.1 hx)
    have h0 : coneFun hP e x v = 0 := by
      rw [coneFun_of_not_lt hP e x hx, Pi.single_eq_of_ne hv]
    rw [ContinuousAt, h0]
    refine squeeze_zero (fun y => coneFun_nonneg hP e y v) (g := fun y => 1 - y.1 a) (fun y => ?_)
      ?_
    · by_cases hy : y.1 a < 1
      · rw [coneFun_of_ne hP e y hy hv]
        refine mul_le_of_le_one_right (sub_nonneg.2 hy.le) ?_
        exact IsConeAt.apex_weight_le_one (a := v) (e.toHomeomorph (hP.base y hy))
      · rw [coneFun_of_not_lt hP e y hy, Pi.single_eq_of_ne hv]
        exact sub_nonneg.2 (IsConeAt.apex_weight_le_one y)
    · have h : Continuous fun y : P.Space => 1 - y.1 a :=
        continuous_const.sub ((continuous_apply a).comp continuous_subtype_val)
      simpa [h1] using h.tendsto x

include hP in
/-- The sign of a top simplex of a cone is that of the simplex of the link below it, corrected by
the move of the apex to the end. -/
theorem orient_link_of_isTop {s : Finset ℕ} (hs : P.IsTop s) (hne : (s.erase a).Nonempty) :
    (P.link a).IsTop (s.erase a) ∧
      (P.link a).orient (s.erase a) = P.orient s * shuffleSign (s.erase a) {a} := by
  have ha := hP.mem_of_isTop hs
  have hsf : s ∈ P.faces := by
    obtain ⟨x, hx, -⟩ := hs
    exact mem_faces.2 (by rw [hx]; rfl)
  have hif : ¬ (a ∈ s.erase a ∨ s.erase a = ∅) := by simp [hne.ne_empty]
  obtain ⟨x, hx, hc⟩ := hs
  have hl : (P.link a).label (s.erase a) = some x := by
    show (if a ∈ s.erase a ∨ s.erase a = ∅ then none else P.label (insert a (s.erase a))) = _
    rw [if_neg hif, Finset.insert_erase ha, hx]
  have hc' : (s.erase a).card + (c + 1) = x.1 + 1 := by
    rw [Finset.card_erase_of_mem ha]
    have := Finset.card_pos.2 ⟨a, ha⟩
    omega
  refine ⟨⟨x, hl, hc'⟩, ?_⟩
  refine (if_pos ⟨x, ?_, hc'⟩).trans (by rw [Finset.insert_erase ha])
  exact hl

include hQ in
/-- Non-negative combinations of the bases of a tuple with equal values have images with equal
values, where the coned map is affine on the hull of the tuple. -/
theorem sum_coneFun_eq {k : ℕ} (p : Fin k → P.Space) (hp : IsAffineOnHull (coneMap hP hQ e) p)
    {w w' : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    (h : ∀ v, v ≠ a → ∑ i, w i * (p i).1 v = ∑ i, w' i * (p i).1 v) {v : ℕ} (hv : v ≠ b) :
    ∑ i, w i * coneFun hP e (p i) v = ∑ i, w' i * coneFun hP e (p i) v := by
  classical
  -- the point of the cone with non-negative weights `u`, and what the map does to it
  have key : ∀ u : Fin k → ℝ, (∀ i, 0 ≤ u i) →
      (0 < ∑ i, u i * (1 - (p i).1 a) → ∃ (x : P.Space) (hx : x.1 a < 1),
        (∀ v', v' ≠ a → ∑ i, u i * (p i).1 v' =
          (∑ i, u i * (1 - (p i).1 a)) * (hP.base x hx).1 v') ∧
        ∑ i, u i * coneFun hP e (p i) v =
          (∑ i, u i * (1 - (p i).1 a)) * (e.toHomeomorph (hP.base x hx)).1 v) := fun u hu hpos => by
    have hU : 0 < ∑ i, u i := by
      refine lt_of_lt_of_le hpos (Finset.sum_le_sum fun i _ => ?_)
      exact mul_le_of_le_one_right (hu i) (by linarith [(p i).2.1 a])
    obtain ⟨x, hx1, hx2⟩ := hp (fun i => u i / ∑ j, u j)
      ⟨fun i => div_nonneg (hu i) hU.le, by rw [← Finset.sum_div, div_self hU.ne']⟩
    have hx : ∀ v', x.1 v' = (∑ i, u i * (p i).1 v') / ∑ j, u j := fun v' => by
      rw [hx1, Finset.sum_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Pi.smul_apply, smul_eq_mul]; exact div_mul_eq_mul_div _ _ _
    have hr : (∑ i, u i * (1 - (p i).1 a)) = (∑ j, u j) * (1 - x.1 a) := by
      rw [hx a, mul_sub, mul_one, mul_div_cancel₀ _ hU.ne', ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hlt : x.1 a < 1 := by
      by_contra hge
      rw [hr] at hpos
      nlinarith [not_lt.1 hge]
    refine ⟨x, hlt, fun v' hv' => ?_, ?_⟩
    · simp only [IsConeAt.base, if_neg hv']
      rw [hr, mul_assoc, mul_div_cancel₀ _ (sub_pos.2 hlt).ne', hx v', mul_div_cancel₀ _ hU.ne']
    · have h2 := congrFun hx2 v
      simp only [coneMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
      rw [coneFun_of_ne hP e x hlt hv] at h2
      rw [hr, mul_assoc, h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← mul_assoc, mul_div_cancel₀ _ hU.ne']
  have mass : ∀ i, ∑ v' ∈ P.vertexFinset.erase a, (p i).1 v' = 1 - (p i).1 a := fun i => by
    rw [Finset.sum_erase_eq_sub (subset_vertexFinset hP.apex (Finset.mem_singleton_self a)),
      (p i).2.2.2.2]
  have hm : ∑ i, w i * (1 - (p i).1 a) = ∑ i, w' i * (1 - (p i).1 a) := by
    simp only [← mass, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v' hv' => h v' (Finset.ne_of_mem_erase hv')
  rcases lt_or_eq_of_le (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (sub_nonneg.2 (IsConeAt.apex_weight_le_one (p i)))) with hpos | hzero
  · obtain ⟨x, hx, hxv, hxe⟩ := key w hw hpos
    obtain ⟨x', hx', hxv', hxe'⟩ := key w' hw' (hm ▸ hpos)
    rw [hxe, hxe', hm]
    have : hP.base x hx = hP.base x' hx' := Subtype.ext (funext fun v' => by
      by_cases hv' : v' = a
      · simp [IsConeAt.base, hv']
      · have := (hxv v' hv').symm.trans ((h v' hv').trans (hxv' v' hv'))
        rw [hm] at this
        exact mul_left_cancel₀ (hm ▸ hpos).ne' this)
    rw [this]
  · have hz : ∀ u : Fin k → ℝ, (∀ i, 0 ≤ u i) → ∑ i, u i * (1 - (p i).1 a) = 0 →
        ∑ i, u i * coneFun hP e (p i) v = 0 := fun u hu h0 => by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          mul_nonneg (hu j) (sub_nonneg.2 (IsConeAt.apex_weight_le_one (p j)))).1 h0 i
        (Finset.mem_univ i)) with h1 | h1
      · rw [h1, zero_mul]
      · rw [coneFun_of_not_lt hP e (p i) (by linarith), Pi.single_eq_of_ne hv, mul_zero]
    rw [hz w hw hzero.symm, hz w' hw' (hm ▸ hzero.symm)]

include hQ in
/-- The base of a tuple with non-degenerate minor has an image with non-degenerate minor, and
the map is affine on the hull of the base. -/
theorem isAffineOnHull_base {k : ℕ} (q : Fin k → P.Space) (hq : IsAffineOnHull (coneMap hP hQ e) q)
    (hlt : ∀ i, (q i).1 a < 1) :
    IsAffineOnHull e.toHomeomorph fun i => hP.base (q i) (hlt i) := by
  intro w hw
  have hpos : ∀ i, 0 < 1 - (q i).1 a := fun i => sub_pos.2 (hlt i)
  let W : ℝ := ∑ i, w i / (1 - (q i).1 a)
  have hW : 0 < W := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      exact one_ne_zero (hw.2 ▸ Finset.sum_eq_zero fun i _ => not_not.1 fun hi => h ⟨i, hi⟩ :)
    exact Finset.sum_pos' (fun j _ => div_nonneg (hw.1 j) (hpos j).le)
      ⟨i, Finset.mem_univ i, div_pos (lt_of_le_of_ne (hw.1 i) (Ne.symm hi)) (hpos i)⟩
  obtain ⟨x, hx1, hx2⟩ := hq (fun i => w i / (1 - (q i).1 a) / W)
    ⟨fun i => div_nonneg (div_nonneg (hw.1 i) (hpos i).le) hW.le,
      by rw [← Finset.sum_div]; exact div_self hW.ne'⟩
  have hxa : 1 - x.1 a = 1 / W := by
    have h1 : ∑ i, w i / (1 - (q i).1 a) / W = 1 := by
      rw [← Finset.sum_div]; exact div_self hW.ne'
    have h2 : ∑ i, (w i / (1 - (q i).1 a) / W - w i / (1 - (q i).1 a) / W * (q i).1 a) =
        1 / W := by
      rw [Finset.sum_congr rfl fun i _ => show _ = w i / W by
        rw [← mul_one_sub, div_div, mul_comm (1 - (q i).1 a) W, ← div_div,
          div_mul_cancel₀ _ (hpos i).ne'], ← Finset.sum_div, hw.2]
    rw [Finset.sum_sub_distrib, h1] at h2
    rw [hx1, Finset.sum_apply]
    simpa only [Pi.smul_apply, smul_eq_mul] using h2
  have hlt' : x.1 a < 1 := by linarith [one_div_pos.2 hW]
  refine ⟨hP.base x hlt', funext fun v => ?_, funext fun v => ?_⟩
  · rw [Finset.sum_apply]
    simp only [IsConeAt.base, Pi.smul_apply, smul_eq_mul]
    by_cases hv : v = a
    · simp [hv]
    · simp only [if_neg hv, hxa]
      rw [hx1, Finset.sum_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [(hpos i).ne']
  · rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hv : v = b
    · subst hv
      simp [(hQ.mem_points_link _).2]
    · have h2 := congrFun hx2 v
      simp only [coneMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        coneFun_of_ne hP e x hlt' hv, hxa] at h2
      rw [one_div, inv_mul_eq_iff_eq_mul₀ hW.ne'] at h2
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [coneFun_of_ne hP e (q i) (hlt i) hv]
        field_simp [(hpos i).ne']

include hQ in
/-- The coned map keeps the orientations. -/
theorem orientation_coneMap (hor : P.orient {a} = Q.orient {b}) (s t : Finset ℕ) (k : ℕ)
    (hs : s.card = k) (ht : t.card = k) (p : Fin k → P.Space) (hsT : P.IsTop s)
    (htT : Q.IsTop t) (hps : ∀ i, P.support (p i).1 ⊆ s)
    (hpt : ∀ i, Q.support (coneMap hP hQ e (p i)).1 ⊆ t)
    (hp : IsAffineOnHull (coneMap hP hQ e) p)
    (h0 : frameDet s hs (fun i => (p i).1) ≠ 0)
    (h0' : frameDet t ht (fun i => (coneMap hP hQ e (p i)).1) ≠ 0) :
    0 < ((P.orient s : ℤ) : ℝ) * frameDet s hs (fun i => (p i).1) *
      (((Q.orient t : ℤ) : ℝ) * frameDet t ht fun i => (coneMap hP hQ e (p i)).1) := by
  classical
  have ha := hP.mem_of_isTop hsT
  have hb := hQ.mem_of_isTop htT
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
    ⟨k - 1, by have := Finset.card_pos.2 ⟨a, ha⟩; omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : s = {a} := (Finset.eq_singleton_or_nontrivial ha).resolve_right fun h => by
      have := Finset.one_lt_card_iff_nontrivial.2 h; omega
    obtain rfl : t = {b} := (Finset.eq_singleton_or_nontrivial hb).resolve_right fun h => by
      have := Finset.one_lt_card_iff_nontrivial.2 h; omega
    have e1 : frameDet {a} hs (fun i => (p i).1) = (p 0).1 a := by
      simp [frameDet, Finset.orderEmbOfFin_singleton]
    have e2 : frameDet {b} ht (fun i => (coneMap hP hQ e (p i)).1) = (p 0).1 a := by
      simp [frameDet, Finset.orderEmbOfFin_singleton, coneMap, coneFun_apex]
    rw [e1, e2, ← hor]
    exact mul_self_pos.2 (mul_ne_zero (by simp) (e1 ▸ h0))
  have hs₀ : (s.erase a).card = m := by rw [Finset.card_erase_of_mem ha, hs]; omega
  have ht₀ : (t.erase b).card = m := by rw [Finset.card_erase_of_mem hb, ht]; omega
  -- a linear map with the values of the map on the bases
  let f₁ : (Fin (m + 1) → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    Fintype.linearCombination ℝ fun i v => if v = a then 0 else (p i).1 v
  let f₂ : (Fin (m + 1) → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    Fintype.linearCombination ℝ fun i v => if v = b then 0 else coneFun hP e (p i) v
  have hker : LinearMap.ker f₁ ≤ LinearMap.ker f₂ := fun w hw => by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hw ⊢
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hv : v = b
    · simp [hv]
    simp only [if_neg hv]
    have h := sum_coneFun_eq hP hQ e p hp (w := fun i => max (w i) 0)
      (w' := fun i => max (-w i) 0) (fun i => le_max_right _ _) (fun i => le_max_right _ _)
      (fun v' hv' => by
        have h := congrFun hw v'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, if_neg hv'] at h
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        refine Eq.trans ?_ h
        exact Finset.sum_congr rfl fun i _ => by
          rcases le_total (w i) 0 with hi | hi
          · simp [max_eq_right hi, max_eq_left (neg_nonneg.2 hi)]
          · simp [max_eq_left hi, max_eq_right (neg_nonpos.2 hi)]) hv
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun i _ => by
      rcases le_total (w i) 0 with hi | hi
      · simp [max_eq_right hi, max_eq_left (neg_nonneg.2 hi)]
      · simp [max_eq_left hi, max_eq_right (neg_nonpos.2 hi)]
  obtain ⟨T, hT⟩ := LinearMap.exists_extend
    (((LinearMap.ker f₁).liftQ f₂ hker).comp f₁.quotKerEquivRange.symm.toLinearMap)
  have hTf : ∀ i, T (fun v => if v = a then 0 else (p i).1 v) =
      fun v => if v = b then 0 else coneFun hP e (p i) v := fun i => by
    have hfi : f₁ (Pi.single i 1) = fun v => if v = a then 0 else (p i).1 v := by
      simp [f₁, Fintype.linearCombination_apply_single]
    have h := LinearMap.congr_fun hT ⟨f₁ (Pi.single i 1), LinearMap.mem_range_self _ _⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at h
    rw [← hfi, h, LinearMap.quotKerEquivRange_symm_apply_image f₁ (Pi.single i 1)]
    simp [f₂, Fintype.linearCombination_apply_single]
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun l j =>
    T (Pi.single ((s.erase a).orderEmbOfFin hs₀ l) 1) ((t.erase b).orderEmbOfFin ht₀ j)
  have hminor : ∀ i : Fin (m + 1),
      frameDet (t.erase b) ht₀ (fun j => (coneMap hP hQ e (p (i.succAbove j))).1) =
        frameDet (s.erase a) hs₀ (fun j => (p (i.succAbove j)).1) * R.det := fun i => by
    simp only [frameDet, ← Matrix.det_mul]
    congr 1
    ext j l
    have hvb : (t.erase b).orderEmbOfFin ht₀ l ≠ b :=
      (Finset.mem_erase.1 (Finset.orderEmbOfFin_mem _ ht₀ l)).1
    have hexp : (fun v => if v = a then 0 else (p (i.succAbove j)).1 v) =
        ∑ l, (p (i.succAbove j)).1 ((s.erase a).orderEmbOfFin hs₀ l) •
          (Pi.single ((s.erase a).orderEmbOfFin hs₀ l) 1 : ℕ → ℝ) := by
      have h1 : ∀ F : ℕ → ℕ → ℝ, ∑ v ∈ s.erase a, F v =
          ∑ l, F ((s.erase a).orderEmbOfFin hs₀ l) := fun F => by
        conv_lhs => rw [← Finset.map_orderEmbOfFin_univ _ hs₀, Finset.sum_map]
        rfl
      rw [← h1 fun v => (p (i.succAbove j)).1 v • (Pi.single v 1 : ℕ → ℝ)]
      funext v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_erase]
      by_cases hv : v = a
      · simp [hv]
      by_cases hvs : v ∈ s
      · simp [hv, hvs]
      · simp [hv, hvs, eq_zero_of_support_subset (p (i.succAbove j)) (hps _) hvs]
    have h := congrFun (hTf (i.succAbove j)) ((t.erase b).orderEmbOfFin ht₀ l)
    rw [hexp, map_sum] at h
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, if_neg hvb] at h
    simp only [Matrix.of_apply, Matrix.mul_apply, R, coneMap]
    exact h.symm
  rw [frameDet_expand hs ha hs₀] at h0 ⊢
  rw [frameDet_expand ht hb ht₀] at h0' ⊢
  have hsum : ∑ i : Fin (m + 1), (-1) ^ (i : ℕ) * (coneMap hP hQ e (p i)).1 b *
      frameDet (t.erase b) ht₀ (fun j => (coneMap hP hQ e (p (i.succAbove j))).1) =
      (∑ i : Fin (m + 1), (-1) ^ (i : ℕ) * (p i).1 a *
        frameDet (s.erase a) hs₀ (fun j => (p (i.succAbove j)).1)) * R.det := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hminor, coneMap_apex]; ring
  rw [hsum] at h0' ⊢
  set S := ∑ i : Fin (m + 1), (-1) ^ (i : ℕ) * (p i).1 a *
    frameDet (s.erase a) hs₀ (fun j => (p (i.succAbove j)).1) with hS
  have hS0 : S ≠ 0 := fun h => h0 (by rw [h]; ring)
  have hR0 : R.det ≠ 0 := fun h => h0' (by rw [h]; ring)
  obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1),
      frameDet (s.erase a) hs₀ (fun j => (p (i.succAbove j)).1) ≠ 0 := by
    by_contra h
    exact hS0 (Finset.sum_eq_zero fun i _ => by simp [not_not.1 fun hi => h ⟨i, hi⟩])
  have hvanish : ∀ j, (p (i.succAbove j)).1 a < 1 := fun j => by
    by_contra hge
    refine hi (Matrix.det_eq_zero_of_row_eq_zero j fun l => ?_)
    have hla : (s.erase a).orderEmbOfFin hs₀ l ≠ a :=
      (Finset.mem_erase.1 (Finset.orderEmbOfFin_mem _ hs₀ l)).1
    simp only [Matrix.of_apply]
    exact hP.eq_zero_of_apex_eq_one _
      (le_antisymm (IsConeAt.apex_weight_le_one _) (not_lt.1 hge)) hla
  let q : Fin m → (P.link a).Space := fun j => hP.base (p (i.succAbove j)) (hvanish j)
  have hqe : ∀ j, hQ.base (coneMap hP hQ e (p (i.succAbove j)))
      ((coneMap_apex hP hQ e _).trans_lt (hvanish j)) = e.toHomeomorph (q j) := fun j =>
    base_coneMap hP hQ e _ (hvanish j)
  have hp' : IsAffineOnHull (coneMap hP hQ e) fun j => p (i.succAbove j) := fun w hw => by
    obtain ⟨x, hx1, hx2⟩ := hp (i.insertNth 0 w) ⟨fun l => by
      rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j, rfl⟩ <;> simp [hw.1],
      by rw [Fin.sum_univ_succAbove _ i]; simp [hw.2]⟩
    refine ⟨x, ?_, ?_⟩
    · rw [hx1, Fin.sum_univ_succAbove _ i]; simp
    · rw [hx2, Fin.sum_univ_succAbove _ i]; simp
  have scale : ∀ {K : StratifiedComplex L c} {d : ℕ} (hK : IsConeAt K d) (r : Finset ℕ)
      (hr : r.card = m) (hrd : d ∉ r) (y : Fin m → K.Space) (hy : ∀ j, (y j).1 d < 1),
      frameDet r hr (fun j => (y j).1) =
        (∏ j, (1 - (y j).1 d)) * frameDet r hr (fun j => (hK.base (y j) (hy j)).1) :=
    fun {K d} hK r hr hrd y hy => by
      rw [frameDet, frameDet, ← Matrix.det_mul_column]
      congr 1
      ext j l
      have hl : r.orderEmbOfFin hr l ≠ d := fun h => hrd (h ▸ Finset.orderEmbOfFin_mem r hr l)
      simp [IsConeAt.base, hl, mul_div_cancel₀ _ (sub_pos.2 (hy j)).ne']
  have hμ : 0 < ∏ j, (1 - (p (i.succAbove j)).1 a) :=
    Finset.prod_pos fun j _ => sub_pos.2 (hvanish j)
  have hsc := scale hP _ hs₀ (Finset.notMem_erase a s) (fun j => p (i.succAbove j)) hvanish
  have hsc' := scale hQ _ ht₀ (Finset.notMem_erase b t)
    (fun j => coneMap hP hQ e (p (i.succAbove j)))
    (fun j => (coneMap_apex hP hQ e _).trans_lt (hvanish j))
  simp only [hqe, hminor] at hsc'
  simp only [coneMap, coneFun_apex] at hsc'
  rw [hsc] at hsc'
  have hq0 : frameDet (s.erase a) hs₀ (fun j => (q j).1) ≠ 0 := fun h =>
    hi (by rw [hsc, h, mul_zero])
  have hRq : frameDet (t.erase b) ht₀ (fun j => (e.toHomeomorph (q j)).1) =
      frameDet (s.erase a) hs₀ (fun j => (q j).1) * R.det :=
    mul_left_cancel₀ hμ.ne' (by rw [← hsc', mul_assoc])
  obtain ⟨hsl, hso⟩ := orient_link_of_isTop hP hsT (Finset.card_pos.1 (hs₀ ▸ hm))
  obtain ⟨htl, hto⟩ := orient_link_of_isTop hQ htT (Finset.card_pos.1 (ht₀ ▸ hm))
  have hkey := e.orientation_eq _ _ m hs₀ ht₀ q hsl htl
    (fun j => by rw [hP.support_base]; exact Finset.erase_subset_erase a (hps _))
    (fun j => by rw [← hqe, hQ.support_base]; exact Finset.erase_subset_erase b (hpt _))
    (isAffineOnHull_base hP hQ e _ hp' hvanish) hq0
    (by rw [hRq]; exact mul_ne_zero hq0 hR0)
  rw [hRq, hso, hto] at hkey
  push_cast at hkey
  have hpow : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  refine pos_of_mul_pos_left (b := frameDet (s.erase a) hs₀ (fun j => (q j).1) *
    frameDet (s.erase a) hs₀ (fun j => (q j).1)) ?_ (mul_self_nonneg _)
  refine lt_of_lt_of_eq (mul_pos hkey (mul_self_pos.2 hS0)) ?_
  linear_combination (-(((P.orient s : ℤ) : ℝ) * ((Q.orient t : ℤ) : ℝ) *
    (((shuffleSign (s.erase a) {a} : ℤˣ) : ℤ) : ℝ) *
    (((shuffleSign (t.erase b) {b} : ℤˣ) : ℤ) : ℝ) * R.det * S * S *
    frameDet (s.erase a) hs₀ (fun j => (q j).1) *
    frameDet (s.erase a) hs₀ (fun j => (q j).1))) * hpow

include hQ in
/-- Two cones with the same data at the apexes and isomorphic links of the apexes are isomorphic,
by the cone on the given isomorphism. -/
theorem exists_iso_coneFun (hlab : P.label {a} = Q.label {b})
    (hor : P.orient {a} = Q.orient {b}) :
    ∃ E : Iso P Q, ∀ x : P.Space, (E.toHomeomorph x).1 = coneFun hP e x := by
  classical
  let F : P.Space ≃ Q.Space :=
    { toFun := coneMap hP hQ e
      invFun := coneMap hQ hP e.symm
      left_inv := coneMap_symm_coneMap hP hQ e
      right_inv := coneMap_symm_coneMap hQ hP e.symm }
  have hsel : ∀ {K K' : StratifiedComplex L c} {d d' : ℕ} (hK : IsConeAt K d)
      (hK' : IsConeAt K' d') (f : Iso (K.link d) (K'.link d')) (x : K.Space),
      PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ coneMap hK hK' f) x :=
    fun {K K' d d'} hK hK' f x => by
      obtain ⟨A, hA⟩ := exists_selection_coneFun hK hK' f
      exact ⟨univ, univ_mem, A, fun y _ => hA y⟩
  refine ⟨{
    toHomeomorph := Continuous.homeoOfEquivCompactToT2 (f := F) (continuous_coneMap hP hQ e)
    isPL := hsel hP hQ e
    isPL_symm := hsel hQ hP e.symm
    labelAt_eq := fun x => ?_
    orientation_eq := orientation_coneMap hP hQ e hor }, fun _ => rfl⟩
  · show Q.label (Q.support (coneFun hP e x)) = P.label (P.support x.1)
    by_cases hx : x.1 a < 1
    · have hbase := e.labelAt_eq (hP.base x hx)
      unfold labelAt at hbase
      rw [← base_coneMap hP hQ e x hx, hQ.support_base, hP.support_base] at hbase
      have key : ∀ {K : StratifiedComplex L c} {d : ℕ} (hK : IsConeAt K d) (z : K.Space),
          ((K.support z.1).erase d).Nonempty →
          (K.link d).label ((K.support z.1).erase d) = K.label (K.support z.1) := by
        intro K d hK z hne
        by_cases hd : d ∈ K.support z.1
        · show (if _ ∨ _ then none else K.label (insert d _)) = _
          rw [if_neg (by simp [hne.ne_empty]), Finset.insert_erase hd]
        · rw [Finset.erase_eq_of_notMem hd]
          exact hK.label_link z.2.2.2.1 hd
      have hne : ∀ {K : StratifiedComplex L c} {d : ℕ} (hK : IsConeAt K d) (z : K.Space),
          z.1 d < 1 → ((K.support z.1).erase d).Nonempty := fun hK z hz => by
        rw [← hK.support_base z hz]
        exact nonempty_of_mem_faces (hK.base z hz).2.2.2.1
      rw [key hQ _ (hne hQ _ ((coneMap_apex hP hQ e x).trans_lt hx)),
        key hP x (hne hP x hx)] at hbase
      exact hbase
    · have h1 : x.1 a = 1 := le_antisymm (IsConeAt.apex_weight_le_one x) (not_lt.1 hx)
      have hb : Q.support (coneFun hP e x) = {b} := by
        ext v
        rw [coneFun_of_not_lt hP e x hx, Finset.mem_singleton, mem_support]
        by_cases hv : v = b
        · subst hv
          simp [subset_vertexFinset hQ.apex (Finset.mem_singleton_self _)]
        · simp [hv]
      have ha : P.support x.1 = {a} := by
        ext v
        rw [Finset.mem_singleton, mem_support]
        by_cases hv : v = a
        · subst hv
          simp [subset_vertexFinset hP.apex (Finset.mem_singleton_self _), h1]
        · simp [hv, hP.eq_zero_of_apex_eq_one x h1 hv]
      rw [ha, hb, hlab]

include hP hQ in
/-- Two cones with the same data at the apexes and isomorphic links of the apexes are isomorphic,
by an isomorphism that carries apex to apex and extends the given one on the bases. -/
theorem exists_iso_of_isConeAt (hlab : P.label {a} = Q.label {b})
    (hor : P.orient {a} = Q.orient {b}) :
    ∃ E : Iso P Q,
      (∀ x : P.Space, x.1 a = 1 → (E.toHomeomorph x).1 = Pi.single b 1) ∧
      ∀ (y : (P.link a).Space) (x : P.Space), x.1 = y.1 →
        (E.toHomeomorph x).1 = (e.toHomeomorph y).1 := by
  obtain ⟨E, hE⟩ := exists_iso_coneFun hP hQ e hlab hor
  refine ⟨E, fun x hx => ?_, fun y x hxy => ?_⟩
  · exact (hE x).trans (coneFun_of_not_lt hP e x (by rw [hx]; exact lt_irrefl 1))
  · rw [hE]
    have h0 : x.1 a = 0 := hxy ▸ (hP.mem_points_link y).2
    funext v
    by_cases hv : v = b
    · subst hv
      rw [coneFun_apex, h0, (hQ.mem_points_link _).2]
    · rw [coneFun_of_ne hP e x (h0 ▸ one_pos) hv,
        show hP.base x (h0 ▸ one_pos) = y from
          Subtype.ext ((hP.base_eq_of_apex_eq_zero x h0).trans hxy), h0, sub_zero, one_mul]

end ConeMap

end DefectTQFT.StratifiedComplex

end
