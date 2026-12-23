import Canon.Bordism.Higher.Interval.Sanity
import Canon.Bordism.Higher.OpenInterval
import Canon.Lemmas.Bordism.Higher.IntervalPair
import Mathlib.Topology.Algebra.Order.Field

/-!
# Tests for the space of intervals closed in an open interval

* The identity on underlying tuples is an isomorphism `closedIso` from the simplicial space of
  closed intervals; it reads `I_0 ≤ ⋯ ≤ I_k` as the subsets `Ĩ_j = I_j ∩ (a_0, b_k)`, and its
  inverse takes closures.
* The values at a parameter of the simplices of the level `0` are exactly the open intervals
  `(a, b)` with `a < b`; the closed interval `[0, 1]` is not one.
* For the pair `[0, 1] ≤ [2, 3]` the subsets are `(0, 1]` and `[2, 3)`; the pair
  `(0, 1] ≤ [2, 3]` is not a simplex of the level `1`.
* The open intervals `(s, s + 1)` form a `1`-simplex of the level `0`; the open intervals
  `(|s|, |s| + 1)`, whose end points are not smooth in the parameter, do not.
* The shapes of the source: when `a_j ≠ a_0` for `0 < j` and `b_j ≠ b_k` for `j < k`, the
  subsets are `(a_0, b_0] ≤ [a_1, b_1] ≤ ⋯ ≤ [a_{k-1}, b_{k-1}] ≤ [a_k, b_k)`.
* Each subset of a simplex is not empty, lies in the open interval from the infimum of the
  first subset to the supremum of the last one, is closed in it, and is the part in it of its
  closure, a closed interval; the subsets are ordered.
* The simplicial structure: a map `g : [m] → [k]` selects the closures with indices
  `g 0, …, g m` and cuts them down to the new open interval. The faces of the pair
  `(0, 1] ≤ [2, 3)` are the open intervals `(0, 1)` and `(2, 3)`, and the degeneracy of a
  single interval repeats it.
-/

namespace HigherBord

namespace OpenIntervalSanity

open IntSimplex CategoryTheory Opposite Simplicial

variable {k l : ℕ}

/-! ### The subsets read from a family of closed intervals -/

/-- Each subset `Ĩ_j` contains the interior `(a_j, b_j)` of the closed interval `I_j`. -/
theorem Ioo_subset_intervalInOpen (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) :
    Set.Ioo (I.a j s) (I.b j s) ⊆ I.intervalInOpen j s := fun _ ht =>
  ⟨⟨ht.1.le, ht.2.le⟩, lt_of_le_of_lt (I.a_mono 0 j (Fin.zero_le _) s) ht.1,
    lt_of_lt_of_le ht.2 (I.b_mono j (Fin.last k) (Fin.le_last _) s)⟩

/-- The infimum of the subset `Ĩ_j` is the left end point `a_j`. -/
theorem sInf_intervalInOpen (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) :
    sInf (I.intervalInOpen j s) = I.a j s := by
  have hne : (Set.Ioo (I.a j s) (I.b j s)).Nonempty := Set.nonempty_Ioo.2 (I.lt j s)
  refine le_antisymm ?_ (le_csInf (hne.mono (Ioo_subset_intervalInOpen I j s)) fun t ht => ht.1.1)
  have h := csInf_le_csInf (t := I.intervalInOpen j s) ⟨I.a j s, fun t ht => ht.1.1⟩ hne
    (Ioo_subset_intervalInOpen I j s)
  rwa [csInf_Ioo (I.lt j s)] at h

/-- The supremum of the subset `Ĩ_j` is the right end point `b_j`. -/
theorem sSup_intervalInOpen (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) :
    sSup (I.intervalInOpen j s) = I.b j s := by
  have hne : (Set.Ioo (I.a j s) (I.b j s)).Nonempty := Set.nonempty_Ioo.2 (I.lt j s)
  refine le_antisymm (csSup_le (hne.mono (Ioo_subset_intervalInOpen I j s)) fun t ht => ht.1.2) ?_
  have h := csSup_le_csSup (t := I.intervalInOpen j s) ⟨I.b j s, fun t ht => ht.1.2⟩ hne
    (Ioo_subset_intervalInOpen I j s)
  rwa [csSup_Ioo (I.lt j s)] at h

/-- The first subset is `(a_0, b_0]` when the first right end point is not the last one. -/
theorem intervalInOpen_first (I : IntSimplex k l) (s : ExtSimplex l)
    (h : I.b 0 s ≠ I.b (Fin.last k) s) : I.intervalInOpen 0 s = Set.Ioc (I.a 0 s) (I.b 0 s) := by
  have hb : I.b 0 s < I.b (Fin.last k) s :=
    lt_of_le_of_ne (I.b_mono 0 (Fin.last k) (Fin.zero_le _) s) h
  ext t
  exact ⟨fun ht => ⟨ht.2.1, ht.1.2⟩, fun ht => ⟨⟨ht.1.le, ht.2⟩, ht.1, lt_of_le_of_lt ht.2 hb⟩⟩

/-- The last subset is `[a_k, b_k)` when the last left end point is not the first one. -/
theorem intervalInOpen_last (I : IntSimplex k l) (s : ExtSimplex l)
    (h : I.a (Fin.last k) s ≠ I.a 0 s) :
    I.intervalInOpen (Fin.last k) s = Set.Ico (I.a (Fin.last k) s) (I.b (Fin.last k) s) := by
  have ha : I.a 0 s < I.a (Fin.last k) s :=
    lt_of_le_of_ne (I.a_mono 0 (Fin.last k) (Fin.zero_le _) s) (Ne.symm h)
  ext t
  exact ⟨fun ht => ⟨ht.1.1, ht.2.2⟩, fun ht => ⟨⟨ht.1, ht.2.le⟩, lt_of_lt_of_le ha ht.1, ht.2⟩⟩

/-- A subset `Ĩ_j` is the whole closed interval `[a_j, b_j]` when its left end point is not the
first one and its right end point is not the last one. -/
theorem intervalInOpen_middle (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l)
    (ha : I.a j s ≠ I.a 0 s) (hb : I.b j s ≠ I.b (Fin.last k) s) :
    I.intervalInOpen j s = Set.Icc (I.a j s) (I.b j s) := by
  have ha' : I.a 0 s < I.a j s := lt_of_le_of_ne (I.a_mono 0 j (Fin.zero_le _) s) (Ne.symm ha)
  have hb' : I.b j s < I.b (Fin.last k) s :=
    lt_of_le_of_ne (I.b_mono j (Fin.last k) (Fin.le_last _) s) hb
  exact Set.inter_eq_left.2 fun t ht =>
    ⟨lt_of_lt_of_le ha' ht.1, lt_of_le_of_lt ht.2 hb'⟩

/-- For the pair `[0, 1] ≤ [2, 3]` the two subsets are `(0, 1]` and `[2, 3)`. -/
theorem separatedPair_intervalInOpen (s : ExtSimplex l) :
    (separatedPair l).intervalInOpen 0 s = Set.Ioc 0 1 ∧
      (separatedPair l).intervalInOpen 1 s = Set.Ico 2 3 := by
  constructor
  · refine intervalInOpen_first (separatedPair l) s ?_
    show (1 : ℝ) ≠ 3
    norm_num
  · refine intervalInOpen_last (separatedPair l) s ?_
    show (2 : ℝ) ≠ 0
    norm_num

/-! ### The isomorphism from the space of closed intervals -/

/-- The identity on underlying tuples `(I_0 ≤ ⋯ ≤ I_k) ↦ (Ĩ_0 ≤ ⋯ ≤ Ĩ_k)`, an isomorphism from
the simplicial space of closed intervals onto the simplicial space of intervals closed in an
open interval. -/
noncomputable def closedIso : Int ≅ IntOpen :=
  NatIso.ofComponents
    (fun K => NatIso.ofComponents
      (fun L => (intervalInOpenEquiv K.unop.len L.unop.len).toIso)
      (fun f => by
        ext I : 3
        exact congrArg (intervalInOpenEquiv _ _)
          (congrArg (IntSimplex.spatial f.unop.toOrderHom) (Equiv.symm_apply_apply _ I).symm)))
    (fun g => by
      ext L I : 4
      exact congrArg (intervalInOpenEquiv _ _)
        (congrArg (IntSimplex.reindex g.unop.toOrderHom) (Equiv.symm_apply_apply _ I).symm))

/-- The isomorphism reads a family of closed intervals as the family of the subsets
`Ĩ_j = I_j ∩ (a_0, b_k)`. -/
theorem closedIso_hom_apply (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) :
    ((closedIso.hom.app (op ⦋k⦌)).app (op ⦋l⦌) I).1 j s =
      Set.Icc (I.a j s) (I.b j s) ∩ Set.Ioo (I.a 0 s) (I.b (Fin.last k) s) :=
  rfl

/-- The value of the isomorphism on a family of closed intervals, as a family of subsets. -/
theorem closedIso_hom_val (I : IntSimplex k l) :
    ((closedIso.hom.app (op ⦋k⦌)).app (op ⦋l⦌) I).1 = I.intervalInOpen :=
  rfl

/-- Every simplex of `IntOpen` is read from a family of closed intervals: a property that holds
for the images of the isomorphism holds for every simplex. -/
theorem forall_closedIso_hom {p : (IntOpen.obj (op ⦋k⦌)).obj (op ⦋l⦌) → Prop}
    (h : ∀ I : IntSimplex k l, p ((closedIso.hom.app (op ⦋k⦌)).app (op ⦋l⦌) I))
    (F : (IntOpen.obj (op ⦋k⦌)).obj (op ⦋l⦌)) : p F := by
  obtain ⟨I, hI⟩ := F.2
  obtain rfl : F = (closedIso.hom.app (op ⦋k⦌)).app (op ⦋l⦌) I := Subtype.ext hI.symm
  exact h I

/-- The inverse isomorphism takes closures: the closed intervals of the family that a simplex
is read from are the closures of its subsets. -/
theorem closedIso_inv_apply (F : (IntOpen.obj (op ⦋k⦌)).obj (op ⦋l⦌)) (j : Fin (k + 1))
    (s : ExtSimplex l) :
    Set.Icc (((closedIso.inv.app (op ⦋k⦌)).app (op ⦋l⦌) F).a j s)
      (((closedIso.inv.app (op ⦋k⦌)).app (op ⦋l⦌) F).b j s) = closure (F.1 j s) := by
  revert F
  refine forall_closedIso_hom fun I => ?_
  have h : (closedIso.inv.app (op ⦋k⦌)).app (op ⦋l⦌)
      ((closedIso.hom.app (op ⦋k⦌)).app (op ⦋l⦌) I) = I :=
    Equiv.symm_apply_apply (intervalInOpenEquiv k l) I
  rw [h, closedIso_hom_val, closure_intervalInOpen]

/-! ### Simplices of low level -/

/-- The values of the simplices of the level `0` are exactly the open intervals `(a, b)` with
`a < b`: a single interval is read as an open interval. -/
theorem level_zero_iff (l : ℕ) (U : Set ℝ) :
    (∃ (F : (IntOpen.obj (op ⦋0⦌)).obj (op ⦋l⦌)) (s : ExtSimplex l), F.1 0 s = U) ↔
      ∃ a b : ℝ, a < b ∧ U = Set.Ioo a b := by
  constructor
  · rintro ⟨F, s, rfl⟩
    revert F
    refine forall_closedIso_hom fun I => ?_
    exact ⟨I.a 0 s, I.b 0 s, I.lt 0 s, Set.inter_eq_right.2 Set.Ioo_subset_Icc_self⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨(closedIso.hom.app (op ⦋0⦌)).app (op ⦋l⦌) (IntSimplex.const 0 l a b hab),
      ExtSimplex.vertex 0, Set.inter_eq_right.2 Set.Ioo_subset_Icc_self⟩

/-- The closed interval `[0, 1]` is not a value of a simplex of the level `0`. -/
theorem Icc_not_level_zero (l : ℕ) :
    ¬ ∃ (F : (IntOpen.obj (op ⦋0⦌)).obj (op ⦋l⦌)) (s : ExtSimplex l),
      F.1 0 s = Set.Icc 0 1 := by
  intro h
  obtain ⟨a, b, -, hab⟩ := (level_zero_iff l _).1 h
  have h0 : (0 : ℝ) ∈ Set.Ioo a b := hab ▸ ⟨le_rfl, zero_le_one⟩
  have ha : (a / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hab]
    exact ⟨by linarith [h0.1], by linarith [h0.1, h0.2]⟩
  linarith [ha.1, h0.1]

/-- The pair `[0, 1] ≤ [2, 3]` is read as the simplex `(0, 1] ≤ [2, 3)` of the level `1`. -/
theorem exists_Ioc_Ico (l : ℕ) :
    ∃ F : (IntOpen.obj (op ⦋1⦌)).obj (op ⦋l⦌),
      ∀ s, F.1 0 s = Set.Ioc 0 1 ∧ F.1 1 s = Set.Ico 2 3 :=
  ⟨(closedIso.hom.app (op ⦋1⦌)).app (op ⦋l⦌) (separatedPair l), separatedPair_intervalInOpen⟩

/-- A family that varies with the parameter: the open intervals `(s, s + 1)`, for `s` the last
coordinate of the parameter, form a `1`-simplex of the level `0`. -/
theorem exists_Ioo_coord :
    ∃ F : (IntOpen.obj (op ⦋0⦌)).obj (op ⦋1⦌), ∀ s, F.1 0 s = Set.Ioo (s.1 1) (s.1 1 + 1) :=
  ⟨(closedIso.hom.app (op ⦋0⦌)).app (op ⦋1⦌)
    { a := fun _ s => s.1 1
      b := fun _ s => s.1 1 + 1
      smooth_a := fun _ => ExtSimplex.isSmooth_coord 1
      smooth_b := fun _ => (ExtSimplex.isSmooth_coord 1).add (ExtSimplex.isSmooth_const 1)
      lt := fun _ s => lt_add_one (s.1 1)
      a_mono := fun _ _ _ _ => le_rfl
      b_mono := fun _ _ _ _ => le_rfl },
    fun _ => Set.inter_eq_right.2 Set.Ioo_subset_Icc_self⟩

/-- The simplices are smooth families: the open intervals `(|s|, |s| + 1)`, whose end points
are not smooth functions of the parameter, do not form a `1`-simplex of the level `0`. -/
theorem not_exists_Ioo_abs :
    ¬ ∃ F : (IntOpen.obj (op ⦋0⦌)).obj (op ⦋1⦌),
      ∀ s, F.1 0 s = Set.Ioo |s.1 1| (|s.1 1| + 1) := by
  rintro ⟨F, hF⟩
  obtain ⟨I, hI⟩ := F.2
  have ha : (fun s => I.a 0 s) = fun s : ExtSimplex 1 => |s.1 1| := funext fun s => by
    rw [← sInf_intervalInOpen I 0 s, congrFun (congrFun hI 0) s, hF s,
      csInf_Ioo (lt_add_one |s.1 1|)]
  exact ExtSimplex.not_isSmooth_abs (ha ▸ I.smooth_a 0)

/-! ### The subsets of a simplex -/

/-- Each subset of a simplex is not empty. -/
theorem nonempty (F : (IntOpen.obj (op ⦋k⦌)).obj (op ⦋l⦌)) (j : Fin (k + 1))
    (s : ExtSimplex l) : (F.1 j s).Nonempty := by
  revert F
  refine forall_closedIso_hom fun I => ?_
  exact (Set.nonempty_Ioo.2 (I.lt j s)).mono (Ioo_subset_intervalInOpen I j s)

/-- Each subset of a simplex lies in the open interval from the infimum of the first subset to
the supremum of the last one. -/
theorem subset_Ioo (F : (IntOpen.obj (op ⦋k⦌)).obj (op ⦋l⦌)) (j : Fin (k + 1))
    (s : ExtSimplex l) :
    F.1 j s ⊆ Set.Ioo (sInf (F.1 0 s)) (sSup (F.1 (Fin.last k) s)) := by
  revert F
  refine forall_closedIso_hom fun I => ?_
  rw [closedIso_hom_val, sInf_intervalInOpen, sSup_intervalInOpen]
  exact Set.inter_subset_right

/-- The closure of each subset of a simplex is a closed interval with non-empty interior, from
the infimum of the subset to its supremum. -/
theorem closure_eq_Icc (F : (IntOpen.obj (op ⦋k⦌)).obj (op ⦋l⦌)) (j : Fin (k + 1))
    (s : ExtSimplex l) :
    sInf (F.1 j s) < sSup (F.1 j s) ∧
      closure (F.1 j s) = Set.Icc (sInf (F.1 j s)) (sSup (F.1 j s)) := by
  revert F
  refine forall_closedIso_hom fun I => ?_
  rw [closedIso_hom_val, sInf_intervalInOpen, sSup_intervalInOpen]
  exact ⟨I.lt j s, closure_intervalInOpen I j s⟩

/-- Each subset of a simplex is the part of its closure in the open interval from the infimum of
the first subset to the supremum of the last one: `Ĩ_j = I_j ∩ (a_0, b_k)`. -/
theorem eq_closure_inter_Ioo (F : (IntOpen.obj (op ⦋k⦌)).obj (op ⦋l⦌)) (j : Fin (k + 1))
    (s : ExtSimplex l) :
    F.1 j s = closure (F.1 j s) ∩ Set.Ioo (sInf (F.1 0 s)) (sSup (F.1 (Fin.last k) s)) := by
  revert F
  refine forall_closedIso_hom fun I => ?_
  rw [closedIso_hom_val, sInf_intervalInOpen, sSup_intervalInOpen, closure_intervalInOpen]
  rfl

/-- Each subset of a simplex is closed in the open interval from the infimum of the first
subset to the supremum of the last one: it is the part in this open interval of a closed subset
of the real line. -/
theorem isClosed (F : (IntOpen.obj (op ⦋k⦌)).obj (op ⦋l⦌)) (j : Fin (k + 1))
    (s : ExtSimplex l) :
    ∃ C : Set ℝ, IsClosed C ∧
      F.1 j s = C ∩ Set.Ioo (sInf (F.1 0 s)) (sSup (F.1 (Fin.last k) s)) :=
  ⟨closure (F.1 j s), isClosed_closure, eq_closure_inter_Ioo F j s⟩

/-- The subsets of a simplex are ordered: the infima and the suprema increase with the
index. -/
theorem ordered (F : (IntOpen.obj (op ⦋k⦌)).obj (op ⦋l⦌)) (i j : Fin (k + 1)) (h : i ≤ j)
    (s : ExtSimplex l) :
    sInf (F.1 i s) ≤ sInf (F.1 j s) ∧ sSup (F.1 i s) ≤ sSup (F.1 j s) := by
  revert F
  refine forall_closedIso_hom fun I => ?_
  rw [closedIso_hom_val, sInf_intervalInOpen, sInf_intervalInOpen, sSup_intervalInOpen,
    sSup_intervalInOpen]
  exact ⟨I.a_mono i j h s, I.b_mono i j h s⟩

/-- The shapes of the source: when no other subset has the infimum of the first one or the
supremum of the last one, the first subset is `(a_0, b_0]`, the last one is `[a_k, b_k)`, and
the subsets between them are the closed intervals `[a_j, b_j]`. -/
theorem generic_shape (F : (IntOpen.obj (op ⦋k⦌)).obj (op ⦋l⦌)) (s : ExtSimplex l)
    (ha : ∀ j, j ≠ 0 → sInf (F.1 j s) ≠ sInf (F.1 0 s))
    (hb : ∀ j, j ≠ Fin.last k → sSup (F.1 j s) ≠ sSup (F.1 (Fin.last k) s)) (hk : k ≠ 0) :
    F.1 0 s = Set.Ioc (sInf (F.1 0 s)) (sSup (F.1 0 s)) ∧
      F.1 (Fin.last k) s =
        Set.Ico (sInf (F.1 (Fin.last k) s)) (sSup (F.1 (Fin.last k) s)) ∧
      ∀ j, j ≠ 0 → j ≠ Fin.last k → F.1 j s = Set.Icc (sInf (F.1 j s)) (sSup (F.1 j s)) := by
  revert F
  refine forall_closedIso_hom fun I => ?_
  simp only [closedIso_hom_val, sInf_intervalInOpen, sSup_intervalInOpen]
  intro ha hb
  have h0 : (0 : Fin (k + 1)) ≠ Fin.last k := fun h =>
    hk (by simpa using (congrArg Fin.val h).symm)
  exact ⟨intervalInOpen_first I s (hb 0 h0), intervalInOpen_last I s (ha _ (Ne.symm h0)),
    fun j hj0 hjk => intervalInOpen_middle I j s (ha j hj0) (hb j hjk)⟩

/-- The pair `(0, 1] ≤ [2, 3]`, whose last subset contains its supremum, is not a simplex of
the level `1`. -/
theorem Ioc_Icc_not_level_one (l : ℕ) :
    ¬ ∃ (F : (IntOpen.obj (op ⦋1⦌)).obj (op ⦋l⦌)) (s : ExtSimplex l),
      F.1 0 s = Set.Ioc 0 1 ∧ F.1 1 s = Set.Icc 2 3 := by
  rintro ⟨F, s, -, h1⟩
  have h3 : (3 : ℝ) ∈ F.1 1 s := h1 ▸ ⟨by norm_num, le_rfl⟩
  have hlt := (subset_Ioo F 1 s h3).2
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  rw [hlast, h1, csSup_Icc (by norm_num : (2 : ℝ) ≤ 3)] at hlt
  exact lt_irrefl _ hlt

/-! ### The simplicial structure -/

/-- A map of `Δ` in the space direction restricts the parameter of a simplex along the induced
map of extended simplices. -/
theorem spatial_apply {m : ℕ} (f : ⦋m⦌ ⟶ ⦋l⦌) (F : (IntOpen.obj (op ⦋k⦌)).obj (op ⦋l⦌))
    (j : Fin (k + 1)) (s : ExtSimplex m) :
    ((IntOpen.obj (op ⦋k⦌)).map f.op F).1 j s = F.1 j (ExtSimplex.map f.toOrderHom s) := by
  revert F
  refine forall_closedIso_hom fun I => ?_
  have h : (IntOpen.obj (op ⦋k⦌)).map f.op ((closedIso.hom.app (op ⦋k⦌)).app (op ⦋l⦌) I) =
      (closedIso.hom.app (op ⦋k⦌)).app (op ⦋m⦌) (I.spatial f.toOrderHom) :=
    congrArg (intervalInOpenEquiv k m)
      (congrArg (IntSimplex.spatial f.toOrderHom) (Equiv.symm_apply_apply _ I))
  rw [h]
  rfl

/-- The structure map of a map `g : [m] → [k]` of `Δ` sends the simplex read from
`I_0 ≤ ⋯ ≤ I_k` to the simplex read from `I_{g 0} ≤ ⋯ ≤ I_{g m}`. -/
theorem map_closedIso_hom {m : ℕ} (g : ⦋m⦌ ⟶ ⦋k⦌) (I : IntSimplex k l) :
    (IntOpen.map g.op).app (op ⦋l⦌) ((closedIso.hom.app (op ⦋k⦌)).app (op ⦋l⦌) I) =
      (closedIso.hom.app (op ⦋m⦌)).app (op ⦋l⦌) (I.reindex g.toOrderHom) :=
  congrArg (intervalInOpenEquiv m l)
    (congrArg (IntSimplex.reindex g.toOrderHom) (Equiv.symm_apply_apply _ I))

/-- The structure map of a map `g : [m] → [k]` of `Δ` in terms of the subsets: the `j`-th new
subset is the closure of the subset of index `g j`, cut down to the open interval from the
infimum of the subset of index `g 0` to the supremum of the subset of index `g m`. -/
theorem map_apply {m : ℕ} (g : ⦋m⦌ ⟶ ⦋k⦌) (F : (IntOpen.obj (op ⦋k⦌)).obj (op ⦋l⦌))
    (j : Fin (m + 1)) (s : ExtSimplex l) :
    ((IntOpen.map g.op).app (op ⦋l⦌) F).1 j s =
      closure (F.1 (g.toOrderHom j) s) ∩
        Set.Ioo (sInf (F.1 (g.toOrderHom 0) s)) (sSup (F.1 (g.toOrderHom (Fin.last m)) s)) := by
  revert F
  refine forall_closedIso_hom fun I => ?_
  rw [map_closedIso_hom, closedIso_hom_val, closedIso_hom_val, sInf_intervalInOpen,
    sSup_intervalInOpen, closure_intervalInOpen]
  rfl

/-- The faces of the simplex `(0, 1] ≤ [2, 3)` of the level `1` are the open intervals `(0, 1)`
and `(2, 3)`: a face selects a closed interval and reads it again, it does not select a
subset. -/
theorem face_Ioc_Ico (F : (IntOpen.obj (op ⦋1⦌)).obj (op ⦋l⦌))
    (h : ∀ s, F.1 0 s = Set.Ioc 0 1 ∧ F.1 1 s = Set.Ico 2 3) (s : ExtSimplex l) :
    ((IntOpen.map (SimplexCategory.δ 1).op).app (op ⦋l⦌) F).1 0 s = Set.Ioo 0 1 ∧
      ((IntOpen.map (SimplexCategory.δ 0).op).app (op ⦋l⦌) F).1 0 s = Set.Ioo 2 3 := by
  have h1 : (SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1) = 0 := rfl
  have h0 : (SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) = 1 := rfl
  have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
  constructor
  · rw [map_apply, hlast, h1, (h s).1, closure_Ioc (by norm_num : (0 : ℝ) ≠ 1),
      csInf_Ioc (by norm_num : (0 : ℝ) < 1), csSup_Ioc (by norm_num : (0 : ℝ) < 1)]
    exact Set.inter_eq_right.2 Set.Ioo_subset_Icc_self
  · rw [map_apply, hlast, h0, (h s).2, closure_Ico (by norm_num : (2 : ℝ) ≠ 3),
      csInf_Ico (by norm_num : (2 : ℝ) < 3), csSup_Ico (by norm_num : (2 : ℝ) < 3)]
    exact Set.inter_eq_right.2 Set.Ioo_subset_Icc_self

/-- The degeneracy of a simplex of the level `0` repeats its open interval. -/
theorem degeneracy_apply (F : (IntOpen.obj (op ⦋0⦌)).obj (op ⦋l⦌)) (j : Fin 2)
    (s : ExtSimplex l) :
    ((IntOpen.map (SimplexCategory.σ 0).op).app (op ⦋l⦌) F).1 j s = F.1 0 s := by
  have hj : ∀ i : Fin 2, (SimplexCategory.σ (0 : Fin 1)).toOrderHom i = 0 := fun i =>
    Subsingleton.elim (α := Fin 1) _ _
  rw [map_apply, hj, hj, hj]
  exact (eq_closure_inter_Ioo F 0 s).symm

/-! ### The Segal condition -/

/-- Two simplices of the level `1` such that the target of the first is the source of the
second have exactly one composite: a simplex of the level `2` whose last face is the first and
whose zeroth face is the second. -/
theorem existsUnique_composite (F G : (IntOpen.obj (op ⦋1⦌)).obj (op ⦋l⦌))
    (h : (IntOpen.map (SimplexCategory.δ 0).op).app (op ⦋l⦌) F =
      (IntOpen.map (SimplexCategory.δ 1).op).app (op ⦋l⦌) G) :
    ∃! H : (IntOpen.obj (op ⦋2⦌)).obj (op ⦋l⦌),
      (IntOpen.map (SimplexCategory.δ 2).op).app (op ⦋l⦌) H = F ∧
        (IntOpen.map (SimplexCategory.δ 0).op).app (op ⦋l⦌) H = G := by
  revert F G
  refine forall_closedIso_hom fun I => forall_closedIso_hom fun J h => ?_
  rw [map_closedIso_hom, map_closedIso_hom] at h
  obtain ⟨K, ⟨hK2, hK0⟩, hK⟩ :=
    IntervalSanity.Int_existsUnique_composite I J ((intervalInOpenEquiv 0 l).injective h)
  refine ⟨(closedIso.hom.app (op ⦋2⦌)).app (op ⦋l⦌) K, ⟨?_, ?_⟩, ?_⟩
  · rw [map_closedIso_hom]
    exact congrArg (intervalInOpenEquiv 1 l) hK2
  · rw [map_closedIso_hom]
    exact congrArg (intervalInOpenEquiv 1 l) hK0
  · refine forall_closedIso_hom fun K' h' => ?_
    obtain ⟨h2, h0⟩ := h'
    rw [map_closedIso_hom] at h2 h0
    exact congrArg (intervalInOpenEquiv 2 l)
      (hK K' ⟨(intervalInOpenEquiv 1 l).injective h2, (intervalInOpenEquiv 1 l).injective h0⟩)

end OpenIntervalSanity

end HigherBord
