/-
The obstruction to extending a point of a stage of the tower of total spaces.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.Family
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Fintype.Lattice

/-!
# The obstruction to extending a partial point of a total space

A family of maps `Δᵏ → Yᵏ` for `k ≤ m` that agrees along the cofaces of a cosimplicial space `Y`
defines a map `∂Δᵐ⁺¹ → Yᵐ⁺¹`. The family extends to `k = m + 1` if and only if this map is
null-homotopic.

## Main definitions

* `ComplementaryLemmas.SimplexBoundary`: the boundary of a simplex.
* `ComplementaryLemmas.TotFamily.obstruction`: the map `∂Δᵐ⁺¹ → Yᵐ⁺¹` of a family.
-/

universe u

open CategoryTheory
open scoped Simplicial unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- The boundary `∂Δᵐ` of the simplex `Δᵐ`: the points with a coordinate that is zero. -/
abbrev SimplexBoundary (m : ℕ) : Type := {z : stdSimplex ℝ (Fin (m + 1)) // ∃ i, z i = 0}

/-- The coordinates of a point of a simplex depend continuously on it. -/
theorem continuous_coordinate {m : ℕ} (i : Fin m) :
    Continuous fun z : stdSimplex ℝ (Fin m) => z i :=
  (continuous_apply i).comp continuous_subtype_val

/-- The point of `Δᵐ` that the `i`-th face inclusion sends to a point `z` of `Δᵐ⁺¹` whose `i`-th
coordinate is zero. -/
def removeCoordinate {m : ℕ} (i : Fin (m + 2)) (z : stdSimplex ℝ (Fin (m + 2))) (h : z i = 0) :
    stdSimplex ℝ (Fin (m + 1)) :=
  ⟨fun j => z (i.succAbove j), fun _ => z.2.1 _, by
    have e := z.2.2
    rw [Fin.sum_univ_succAbove _ i, show z.1 i = 0 from h, zero_add] at e
    exact e⟩

/-- The coordinates of a point of a face. -/
theorem map_succAbove_apply {m : ℕ} (i : Fin (m + 2)) (w : stdSimplex ℝ (Fin (m + 1)))
    (j : Fin (m + 1)) : stdSimplex.map i.succAbove w (i.succAbove j) = w j := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp only [Fin.succAbove_right_inj, Finset.filter_eq', Finset.mem_univ, if_true,
    Finset.sum_singleton]

/-- The inclusion of a face is injective. -/
theorem map_succAbove_injective {m : ℕ} (i : Fin (m + 2)) :
    Function.Injective (stdSimplex.map (S := ℝ) i.succAbove) := fun w w' h =>
  stdSimplex.ext (funext fun j => by rw [← map_succAbove_apply i w, h, map_succAbove_apply])

/-- The opposite coordinate of a point of a face is zero. -/
theorem map_succAbove_self {m : ℕ} (i : Fin (m + 2)) (w : stdSimplex ℝ (Fin (m + 1))) :
    stdSimplex.map i.succAbove w i = 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun x hx => (Fin.succAbove_ne i x (Finset.mem_filter.1 hx).2).elim

/-- The face inclusion sends the point without the `i`-th coordinate back to the given point. -/
@[simp]
theorem map_succAbove_removeCoordinate {m : ℕ} (i : Fin (m + 2)) (z : stdSimplex ℝ (Fin (m + 2)))
    (h : z i = 0) : stdSimplex.map i.succAbove (removeCoordinate i z h) = z := by
  ext j
  induction j using i.succAboveCases with
  | x => exact (map_succAbove_self i _).trans h.symm
  | p j => exact map_succAbove_apply i _ j

section Cone

variable {m : ℕ}

/-- The segments from the points `z` of the boundary of a simplex to its centre: the value at `(t, z)`
is the point of the segment at time `t`. -/
def towardsCentre : C(I × SimplexBoundary m, stdSimplex ℝ (Fin (m + 1))) where
  toFun q := ⟨fun i => (1 - q.1) * q.2.1 i + q.1 * ((m : ℝ) + 1)⁻¹,
    fun i => add_nonneg (mul_nonneg (sub_nonneg.2 q.1.2.2) (q.2.1.2.1 i))
      (mul_nonneg q.1.2.1 (by positivity)), by
    have h : ∑ i, q.2.1 i = 1 := stdSimplex.sum_eq_one q.2.1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => by
    have h : Continuous fun q : I × SimplexBoundary m => q.2.1 i :=
      (continuous_coordinate i).comp (continuous_subtype_val.comp continuous_snd)
    fun_prop) _

/-- The segments cover a simplex of positive dimension. -/
theorem surjective_towardsCentre : Function.Surjective (towardsCentre (m := m + 1)) := by
  intro p
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => p i
  have hm : (0 : ℝ) < (m + 1 : ℕ) + 1 := by positivity
  have hs : ∑ j, (p j - p i) = 1 - ((m + 1 : ℕ) + 1 : ℝ) * p i := by
    rw [Finset.sum_sub_distrib, stdSimplex.sum_eq_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h₀ : 0 ≤ 1 - ((m + 1 : ℕ) + 1 : ℝ) * p i :=
    hs ▸ Finset.sum_nonneg fun j _ => sub_nonneg.2 (hi j)
  let t : I := ⟨((m + 1 : ℕ) + 1 : ℝ) * p i, mul_nonneg hm.le (stdSimplex.zero_le p i),
    sub_nonneg.1 h₀⟩
  rcases h₀.eq_or_lt with h | h
  · refine ⟨(1, ⟨stdSimplex.vertex 0, 1, by simp⟩), stdSimplex.ext (funext fun j => ?_)⟩
    have hj : p j - p i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hi j)).1
      (hs.trans h.symm) j (Finset.mem_univ j)
    show (1 - ((1 : I) : ℝ)) * _ + ((1 : I) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)⁻¹ = p j
    rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, sub_eq_zero.1 hj]
    field_simp
    linarith
  · refine ⟨(t, ⟨⟨fun j => (p j - p i) / (1 - ((m + 1 : ℕ) + 1 : ℝ) * p i),
      fun j => div_nonneg (sub_nonneg.2 (hi j)) h.le, ?_⟩, i, ?_⟩), stdSimplex.ext (funext fun j => ?_)⟩
    · rw [← Finset.sum_div, hs]; exact div_self h.ne'
    · exact (congrArg (· / _) (sub_self (p i))).trans (zero_div _)
    · show (1 - ((m + 1 : ℕ) + 1 : ℝ) * p i) * ((p j - p i) / (1 - ((m + 1 : ℕ) + 1 : ℝ) * p i)) +
        ((m + 1 : ℕ) + 1 : ℝ) * p i * (((m + 1 : ℕ) : ℝ) + 1)⁻¹ = p j
      rw [mul_div_cancel₀ _ h.ne']
      field_simp
      ring

/-- Two segments meet only at the centre, and each is run through once. -/
theorem towardsCentre_eq {q q' : I × SimplexBoundary m} (h : towardsCentre q = towardsCentre q') :
    q.1 = q'.1 ∧ (q.1 = 1 ∨ q.2 = q'.2) := by
  have hc (i : Fin (m + 1)) : (1 - q.1) * q.2.1 i + q.1 * ((m : ℝ) + 1)⁻¹ =
      (1 - q'.1) * q'.2.1 i + q'.1 * ((m : ℝ) + 1)⁻¹ := congrFun (congrArg Subtype.val h) i
  have hm : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
  have ht : q.1 = q'.1 := by
    obtain ⟨i, hi⟩ := q.2.2
    obtain ⟨j, hj⟩ := q'.2.2
    have h₁ := hc i
    have h₂ := hc j
    rw [hi, mul_zero, zero_add] at h₁
    rw [hj, mul_zero, zero_add] at h₂
    refine Subtype.ext (le_antisymm ?_ ?_)
    · refine le_of_mul_le_mul_right ?_ hm
      rw [← h₂]
      exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.2 q.1.2.2) (stdSimplex.zero_le _ _))
    · refine le_of_mul_le_mul_right ?_ hm
      rw [h₁]
      exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.2 q'.1.2.2) (stdSimplex.zero_le _ _))
  refine ⟨ht, or_iff_not_imp_left.2 fun h₁ => Subtype.ext (stdSimplex.ext (funext fun i => ?_))⟩
  have h₂ := hc i
  rw [← ht] at h₂
  exact mul_left_cancel₀ (sub_ne_zero.2 fun h => h₁ (Subtype.ext h.symm)) (add_right_cancel h₂)

/-- A map from the boundary of a simplex of positive dimension extends to the simplex if and only if
it is null-homotopic. -/
theorem exists_extension_iff {Z : Type*} [TopologicalSpace Z] (f : C(SimplexBoundary (m + 1), Z)) :
    (∃ g : C(stdSimplex ℝ (Fin (m + 1 + 1)), Z), ∀ z, g z.1 = f z) ↔ f.Nullhomotopic := by
  constructor
  · rintro ⟨g, hg⟩
    have : ContractibleSpace (stdSimplex ℝ (Fin (m + 1 + 1))) :=
      (convex_stdSimplex ℝ _).contractibleSpace ⟨_, (stdSimplex.vertex 0).2⟩
    obtain ⟨p, hp⟩ := id_nullhomotopic (stdSimplex ℝ (Fin (m + 1 + 1)))
    refine ⟨g p, ?_⟩
    have h := ((ContinuousMap.Homotopic.refl g).comp hp).comp
      (ContinuousMap.Homotopic.refl (⟨Subtype.val, continuous_subtype_val⟩ :
        C(SimplexBoundary (m + 1), stdSimplex ℝ (Fin (m + 1 + 1)))))
    have e : f = g.comp ⟨Subtype.val, continuous_subtype_val⟩ :=
      ContinuousMap.ext fun z => (hg z).symm
    rw [e]
    exact h
  · rintro ⟨c, ⟨H⟩⟩
    have hc : IsClosed {z : stdSimplex ℝ (Fin (m + 1 + 1)) | ∃ i, z i = 0} := by
      rw [Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_coordinate i) continuous_const
    have : CompactSpace (SimplexBoundary (m + 1)) := isCompact_iff_compactSpace.1 hc.isCompact
    have hq : Topology.IsQuotientMap (towardsCentre (m := m + 1)) :=
      .of_surjective_continuous surjective_towardsCentre towardsCentre.continuous
    have hH : Function.FactorsThrough H.toContinuousMap (towardsCentre (m := m + 1)) := by
      rintro ⟨t, z⟩ ⟨t', z'⟩ h
      obtain ⟨rfl : t = t', rfl | rfl : t = 1 ∨ z = z'⟩ := towardsCentre_eq h
      · exact (H.apply_one z).trans (H.apply_one z').symm
      · rfl
    refine ⟨hq.lift H.toContinuousMap hH, fun z => ?_⟩
    have hz : towardsCentre (0, z) = z.1 := stdSimplex.ext (funext fun i => by
      show (1 - ((0 : I) : ℝ)) * z.1 i + ((0 : I) : ℝ) * _ = z.1 i
      rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero])
    rw [← hz]
    exact (DFunLike.congr_fun (hq.lift_comp H.toContinuousMap hH) (0, z)).trans (H.apply_zero z)

end Cone

namespace TotFamily

variable {Y : CosimplicialObject TopCat.{u}} {m : ℕ}

/-- The last map `Δᵐ → Yᵐ` of a family of maps for `k ≤ m`. -/
def last (f : TotFamily Y (m + 1 : ℕ)) : C(stdSimplex ℝ (Fin (m + 1)), Y.obj ⦋m⦌) :=
  f.1 ⟨m, Nat.cast_lt.2 m.lt_succ_self⟩

/-- The last map of a family depends continuously on the family. -/
theorem continuous_last : Continuous (last (Y := Y) (m := m)) :=
  (continuous_apply (A := fun k : {k : ℕ // (k : ℕ∞) < (m + 1 : ℕ)} =>
    C(stdSimplex ℝ (Fin (k.1 + 1)), Y.obj ⦋k.1⦌)) ⟨m, Nat.cast_lt.2 m.lt_succ_self⟩).comp
      continuous_subtype_val

/-- The values of a family on two faces of `Δᵐ⁺¹` agree where the faces meet. -/
theorem δ_last_eq (f : TotFamily Y (m + 1 : ℕ)) (z : stdSimplex ℝ (Fin (m + 2))) {i j : Fin (m + 2)}
    (hi : z i = 0) (hj : z j = 0) : (Y.δ i).hom (f.last (removeCoordinate i z hi)) =
      (Y.δ j).hom (f.last (removeCoordinate j z hj)) := by
  wlog h : i < j generalizing i j
  · rcases (not_lt.1 h).eq_or_lt with rfl | h'
    · rfl
    · exact (this hj hi h').symm
  obtain _ | m := m
  · obtain rfl : i = 0 := Fin.ext (show i.1 = 0 by omega)
    obtain rfl : j = 1 := Fin.ext (show j.1 = 1 by omega)
    exact absurd (stdSimplex.add_eq_one z) (by rw [hi, hj]; norm_num)
  obtain ⟨i, rfl⟩ : ∃ i', i = Fin.castSucc i' := ⟨i.castPred (ne_of_lt (h.trans_le (Fin.le_last j))),
    (Fin.castSucc_castPred _ _).symm⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = Fin.succ j' := ⟨j.pred (ne_of_gt ((Fin.zero_le _).trans_lt h)),
    (Fin.succ_pred _ _).symm⟩
  have hij : i ≤ j := Fin.castSucc_lt_succ_iff.1 h
  have hz : removeCoordinate j.succ z hj i = 0 := by
    change z (j.succ.succAbove i) = 0
    rwa [Fin.succAbove_of_castSucc_lt _ _ h]
  set w := removeCoordinate i _ hz
  have hw : stdSimplex.map i.succAbove w = removeCoordinate j.succ z hj :=
    map_succAbove_removeCoordinate i _ hz
  have hc (v : stdSimplex ℝ (Fin (m + 1))) : stdSimplex.map i.castSucc.succAbove
      (stdSimplex.map j.succAbove v) = stdSimplex.map j.succ.succAbove
        (stdSimplex.map i.succAbove v) := by
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    refine congrArg (fun g => stdSimplex.map g v) (funext fun k => ?_)
    exact (congrArg (fun g => SimplexCategory.Hom.toOrderHom g k)
      (SimplexCategory.δ_comp_δ hij)).symm
  have hw' : stdSimplex.map j.succAbove w = removeCoordinate i.castSucc z hi :=
    map_succAbove_injective i.castSucc (by
      rw [hc, hw, map_succAbove_removeCoordinate, map_succAbove_removeCoordinate])
  have h₁ := f.2 m (Nat.cast_lt.2 (m + 1).lt_succ_self) i w
  have h₂ := f.2 m (Nat.cast_lt.2 (m + 1).lt_succ_self) j w
  rw [hw] at h₁
  rw [hw'] at h₂
  refine (congrArg (Y.δ i.castSucc).hom h₂).trans (Eq.trans ?_
    (congrArg (Y.δ j.succ).hom h₁).symm)
  exact ConcreteCategory.congr_hom (Y.δ_comp_δ hij).symm _

/-- The obstruction to extending a family of maps `Δᵏ → Yᵏ`, `k ≤ m`, to `k = m + 1`: the map
`∂Δᵐ⁺¹ → Yᵐ⁺¹` that on the `i`-th face is `Δᵐ → Yᵐ` followed by the `i`-th coface of `Y`. It depends
continuously on the family. -/
def obstruction : C(TotFamily Y (m + 1 : ℕ), C(SimplexBoundary (m + 1), Y.obj ⦋m + 1⦌)) :=
  ContinuousMap.curry ⟨fun p => (Y.δ p.2.2.choose).hom
      (p.1.last (removeCoordinate _ p.2.1 p.2.2.choose_spec)), by
    refine (locallyFinite_of_finite fun i : Fin (m + 2) =>
      {p : TotFamily Y (m + 1 : ℕ) × SimplexBoundary (m + 1) | p.2.1 i = 0}).continuous ?_
        (fun i => ?_) fun i => ?_
    · exact Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 p.2.2
    · exact isClosed_eq ((continuous_coordinate i).comp (continuous_subtype_val.comp
        continuous_snd)) continuous_const
    · rw [continuousOn_iff_continuous_domRestrict]
      have h : Continuous fun p : {p : TotFamily Y (m + 1 : ℕ) × SimplexBoundary (m + 1) |
          p.2.1 i = 0} => (Y.δ i).hom (p.1.1.last (removeCoordinate i p.1.2.1 p.2)) :=
        (Y.δ i).hom.continuous.comp (continuous_eval.comp (((continuous_last (Y := Y)).comp
          (continuous_fst.comp continuous_subtype_val)).prodMk (Continuous.subtype_mk
            (continuous_pi fun j => (continuous_coordinate (i.succAbove j)).comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) _)))
      exact h.congr fun p => p.1.1.δ_last_eq p.1.2.1 p.2 p.1.2.2.choose_spec⟩

/-- On the `i`-th face the obstruction is the last map of the family followed by the `i`-th coface. -/
theorem obstruction_face (f : TotFamily Y (m + 1 : ℕ)) (i : Fin (m + 2))
    (w : stdSimplex ℝ (Fin (m + 1))) :
    obstruction f ⟨stdSimplex.map i.succAbove w, i, map_succAbove_self i w⟩ =
      (Y.δ i).hom (f.last w) := by
  refine (f.δ_last_eq _ _ (map_succAbove_self i w)).trans (congrArg (fun v => (Y.δ i).hom (f.last v))
    (map_succAbove_injective i ?_))
  rw [map_succAbove_removeCoordinate]

/-- The maps `Δᵏ → Yᵏ`, `k ≤ m + 1`, of a family extended by a map `Δᵐ⁺¹ → Yᵐ⁺¹`. -/
def extendMap (f : TotFamily Y (m + 1 : ℕ)) (e : C(stdSimplex ℝ (Fin (m + 1 + 1)), Y.obj ⦋m + 1⦌))
    (k : ℕ) (hk : k ≤ m + 1) : C(stdSimplex ℝ (Fin (k + 1)), Y.obj ⦋k⦌) :=
  if h : k < m + 1 then f.1 ⟨k, Nat.cast_lt.2 h⟩ else (hk.antisymm (not_lt.1 h)).symm ▸ e

/-- Below the new level the maps are those of the family. -/
theorem extendMap_of_lt (f : TotFamily Y (m + 1 : ℕ))
    (e : C(stdSimplex ℝ (Fin (m + 1 + 1)), Y.obj ⦋m + 1⦌)) {k : ℕ} (h : k < m + 1) :
    f.extendMap e k h.le = f.1 ⟨k, Nat.cast_lt.2 h⟩ := dif_pos h

/-- At the new level the map is the given one. -/
theorem extendMap_last (f : TotFamily Y (m + 1 : ℕ))
    (e : C(stdSimplex ℝ (Fin (m + 1 + 1)), Y.obj ⦋m + 1⦌)) : f.extendMap e (m + 1) le_rfl = e :=
  dif_neg (lt_irrefl _)

/-- The extension of a family by a map `Δᵐ⁺¹ → Yᵐ⁺¹` that agrees with it on the faces. -/
def extend (f : TotFamily Y (m + 1 : ℕ)) (e : C(stdSimplex ℝ (Fin (m + 1 + 1)), Y.obj ⦋m + 1⦌))
    (he : ∀ i w, e (stdSimplex.map (Fin.succAbove i) w) = (Y.δ i).hom (f.last w)) :
    TotFamily Y (m + 1 + 1 : ℕ) :=
  ⟨fun k => f.extendMap e k.1 (Nat.lt_succ_iff.1 (Nat.cast_lt.1 k.2)), by
    intro k hk i z
    have hk' : k < m + 1 := Nat.lt_of_succ_lt_succ (Nat.cast_lt.1 hk)
    refine Eq.trans ?_ (congrArg (fun g => (Y.δ i).hom (g z)) (f.extendMap_of_lt e hk')).symm
    rcases (Nat.lt_succ_iff.1 hk').eq_or_lt with rfl | h
    · exact (DFunLike.congr_fun (f.extendMap_last e) _).trans (he i z)
    · exact (DFunLike.congr_fun (f.extendMap_of_lt e (Nat.succ_lt_succ h)) _).trans
        (f.2 k (Nat.cast_lt.2 (Nat.succ_lt_succ h)) i z)⟩

/-- A family of maps `Δᵏ → Yᵏ`, `k ≤ m`, extends to `k = m + 1` if and only if its obstruction
`∂Δᵐ⁺¹ → Yᵐ⁺¹` is null-homotopic. -/
theorem exists_restrict_eq_iff (f : TotFamily Y (m + 1 : ℕ)) :
    (∃ g : TotFamily Y (m + 1 + 1 : ℕ), restrict (Nat.cast_le.2 (Nat.le_succ _)) g = f) ↔
      (obstruction f).Nullhomotopic := by
  rw [← exists_extension_iff]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g.last, fun ⟨z, i, hi⟩ => ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w, stdSimplex.map i.succAbove w = z :=
      ⟨_, map_succAbove_removeCoordinate i z hi⟩
    exact (g.2 m (Nat.cast_lt.2 (m + 1).lt_succ_self) i w).trans
      (obstruction_face (restrict (Nat.cast_le.2 (Nat.le_succ _)) g) i w).symm
  · rintro ⟨e, he⟩
    exact ⟨f.extend e fun i w => (he ⟨_, i, map_succAbove_self i w⟩).trans (obstruction_face f i w),
      Subtype.ext (funext fun k => f.extendMap_of_lt e (Nat.cast_lt.1 k.2))⟩

end TotFamily

end ComplementaryLemmas
