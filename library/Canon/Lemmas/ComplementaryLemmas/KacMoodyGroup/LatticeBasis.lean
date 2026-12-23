import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.GradedBasis
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Lattice

/-!
# Graded bases of the lattices in highest weight modules

The lattice in the irreducible highest weight module of a dominant weight has a basis of homogeneous
vectors, on which the divided powers of the Chevalley generators act.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.KacMoodyGroup

/-- The first divided power. -/
lemma dividedPower_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (x : Module.End F V) :
    dividedPower x 1 = x := by
  rw [dividedPower, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one]

variable {I : Type*} {A : Matrix I I ℤ} (l : I → ℤ)

variable (A) in
/-- The vectors of one degree in the highest weight module. -/
def degreePart (d : I →₀ ℤ) : Submodule ℚ (highest A l) where
  carrier := {v | ∀ c, opScale A l c v = c d • v}
  zero_mem' c := by rw [map_zero, smul_zero]
  add_mem' hv hw c := by rw [map_add, hv, hw, smul_add]
  smul_mem' a v hv c := by rw [map_smul, hv, smul_comm]

/-- Operators on words that change the degree by a constant act on the highest weight module in the
same way. -/
lemma mapQ_mem_degreePart {φ : Module.End ℚ (List I →₀ ℚ)} {e : I →₀ ℤ}
    (h : Moves wordDegree (fun d d' ↦ d' = d + e) φ)
    (hφ : relationSpace A l ≤ (relationSpace A l).comap φ) {d : I →₀ ℤ} {v : highest A l}
    (hv : v ∈ degreePart A l d) : Submodule.mapQ _ _ φ hφ v ∈ degreePart A l (d + e) := fun c ↦ by
  have h1 : opScale A l c (Submodule.mapQ _ _ φ hφ v) =
      Submodule.mapQ _ _ φ hφ (opScale A l (fun d ↦ c (d + e)) v) := by
    induction v using Submodule.Quotient.induction_on with
    | H x => exact congrArg (Submodule.mkQ _) (wordScale_apply_of_moves h c x)
  rw [h1, hv, map_smul]

/-- The operators `h_i` act through the degree. -/
lemma opH_of_mem_degreePart (i : I) {d : I →₀ ℤ} {v : highest A l} (h : v ∈ degreePart A l d) :
    opH A l i v = degreeWeight A l i d • v := (h _).trans (Int.cast_smul_eq_zsmul ℚ _ v)

variable (A) in
/-- The vectors of one degree in the lattice. -/
def latticePart (d : I →₀ ℤ) : Submodule ℤ (lattice A l) :=
  ((degreePart A l d).restrictScalars ℤ).comap (lattice A l).subtype

/-- The degree of a list of divided powers of the `f_i`. -/
def listDegree (w : List (I × ℕ)) : I →₀ ℤ :=
  -(w.map fun p ↦ Finsupp.single p.1 (p.2 : ℤ)).sum

/-- The degree of a longer list. -/
lemma listDegree_cons (p : I × ℕ) (w : List (I × ℕ)) :
    listDegree (p :: w) = listDegree w - Finsupp.single p.1 (p.2 : ℤ) := by
  rw [listDegree, listDegree, List.map_cons, List.sum_cons, neg_add, neg_add_eq_sub]

open Classical in
/-- The projection to the vectors of one degree. -/
def degreeProj (d : I →₀ ℤ) : Module.End ℚ (highest A l) := opScale A l (Pi.single d 1)

/-- The projection fixes the vectors of this degree. -/
lemma degreeProj_of_mem {d : I →₀ ℤ} {v : highest A l} (h : v ∈ degreePart A l d) :
    degreeProj l d v = v := by
  classical
  rw [degreeProj, h, Pi.single_eq_same, one_smul]

/-- The projection kills the vectors of other degrees. -/
lemma degreeProj_of_mem_of_ne {d d' : I →₀ ℤ} (hd : d' ≠ d) {v : highest A l}
    (h : v ∈ degreePart A l d') : degreeProj l d v = 0 := by
  classical
  rw [degreeProj, h, Pi.single_eq_of_ne hd, zero_smul]

/-- The total degree of a list of divided powers. -/
lemma linearCombination_listDegree (w : List (I × ℕ)) :
    Finsupp.linearCombination ℤ (fun _ ↦ (1 : ℤ)) (listDegree w) = -(w.map Prod.snd).sum := by
  induction w with
  | nil => simp [listDegree]
  | cons p w ih =>
    rw [listDegree_cons, map_sub, ih, Finsupp.linearCombination_single]
    push_cast [List.map_cons, List.sum_cons, smul_eq_mul]
    ring

/-- Divided powers of total degree zero do not change the highest weight vector. -/
lemma dividedVector_of_sum_eq_zero {w : List (I × ℕ)} (h : (w.map Prod.snd).sum = 0) :
    listDegree w = 0 ∧ dividedVector A l w = top A l := by
  induction w with
  | nil => exact ⟨neg_zero, rfl⟩
  | cons p w ih =>
    rw [List.map_cons, List.sum_cons, add_eq_zero] at h
    rw [listDegree_cons, dividedVector, h.1, dividedPower_zero, (ih h.2).1, (ih h.2).2]
    exact ⟨by simp, rfl⟩

/-- Divided powers of total degree one act on the highest weight vector as one `f_i`. -/
lemma dividedVector_of_sum_eq_one {w : List (I × ℕ)} (h : (w.map Prod.snd).sum = 1) :
    ∃ i, listDegree w = -Finsupp.single i 1 ∧ dividedVector A l w = opF A l i (top A l) := by
  induction w with
  | nil => exact absurd h Nat.zero_ne_one
  | cons p w ih =>
    rw [List.map_cons, List.sum_cons] at h
    rcases Nat.eq_zero_or_pos p.2 with hp | hp
    · obtain ⟨i, hi, hw⟩ := ih (by omega)
      refine ⟨i, ?_, ?_⟩
      · rw [listDegree_cons, hp, Nat.cast_zero, Finsupp.single_zero, sub_zero, hi]
      · rw [dividedVector, hp, dividedPower_zero, hw]
        rfl
    · have hp1 : p.2 = 1 := by omega
      obtain ⟨h1, h2⟩ := dividedVector_of_sum_eq_zero (A := A) l (w := w) (by omega)
      exact ⟨p.1, by rw [listDegree_cons, h1, hp1, Nat.cast_one, zero_sub],
        by rw [dividedVector, hp1, dividedPower_one, h2]⟩

/-- Only finitely many vectors are made by divided powers of bounded total degree. -/
lemma finite_dividedVector [Finite I] (t : ℕ) :
    (dividedVector A l '' {w | (w.map Prod.snd).sum ≤ t}).Finite := by
  induction t with
  | zero =>
    refine (Set.finite_singleton (top A l)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (dividedVector_of_sum_eq_zero l (Nat.le_zero.1 hw)).2
  | succ t ih =>
    refine ((Set.finite_singleton (top A l)).union (Set.finite_iUnion fun i ↦
      (Set.finite_Iic (t + 1)).biUnion fun n _ ↦ ih.image (dividedPower (opF A l i) n))).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    induction w with
    | nil => exact .inl rfl
    | cons p w ihw =>
      rw [Set.mem_ofPred_eq, List.map_cons, List.sum_cons] at hw
      rcases Nat.eq_zero_or_pos p.2 with hp | hp
      · have h := ihw (by rw [Set.mem_ofPred_eq]; omega)
        rw [dividedVector, hp, dividedPower_zero]
        exact h
      · refine .inr (Set.mem_iUnion.2 ⟨p.1, Set.mem_iUnion₂.2 ⟨p.2, ?_, ?_⟩⟩)
        · rw [Set.mem_Iic]
          omega
        · exact ⟨_, ⟨w, by rw [Set.mem_ofPred_eq]; omega, rfl⟩, rfl⟩

variable [DecidableEq I] (hA : A.IsGeneralizedCartan)

/-- The operators `e_i` (sign `1`) and `f_i` (sign `-1`). -/
def generator (s : ℤˣ) (i : I) : Module.End ℚ (highest A l) :=
  if s = 1 then opE l hA i else opF A l i

/-- The divided powers of the generators change the degree. -/
lemma dividedPower_generator_mem (s : ℤˣ) (i : I) (n : ℕ) {d : I →₀ ℤ} {v : highest A l}
    (h : v ∈ degreePart A l d) : dividedPower (generator l hA s i) n v ∈
      degreePart A l (d + Finsupp.single i (s * n : ℤ)) := by
  have h1 (v : highest A l) (d : I →₀ ℤ) (h : v ∈ degreePart A l d) :
      generator l hA s i v ∈ degreePart A l (d + Finsupp.single i (s : ℤ)) := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact mapQ_mem_degreePart l (moves_wordE A l i) (wordE_le A l hA i) h
    · have h2 := mapQ_mem_degreePart l (moves_wordF i) (wordF_le A l i) h
      rw [← Finsupp.single_neg] at h2
      exact h2
  refine Submodule.smul_mem _ _ ?_
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have h2 := h1 _ _ ih
    rw [add_assoc, ← Finsupp.single_add, ← mul_add_one, ← Nat.cast_succ] at h2
    rw [pow_succ']
    exact h2

variable (hl : ∀ i, 0 ≤ l i)

include hl in
/-- The generators are locally nilpotent. -/
lemma generator_nilpotent (s : ℤˣ) (i : I) (v : highest A l) :
    ∃ n, ((generator l hA s i) ^ n) v = 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  exacts [opE_nilpotent l hA i v, opF_nilpotent l hA hl i v]

/-- The divided powers of the Chevalley generators on a highest weight module of dominant weight. -/
def highestAction : DividedAction ℚ A (highest A l) where
  op s i := dividedPower (generator l hA s i)
  op_pow s i n := by
    rw [dividedPower_one, dividedPower, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul]
  commute {i j} h := by
    rw [dividedPower_one, dividedPower_one]
    exact commute_iff_lie_eq.2 (((opRelations l hA).lie_e_f i j).trans (if_neg h))
  serre s i j h := by
    rw [dividedPower_one, dividedPower_one]
    rcases Int.units_eq_one_or s with rfl | rfl
    exacts [serre_opE l hA h, serre_opF h]
  finite s i v :=
    (DividedFamily.ofNilpotent (generator l hA s i) (generator_nilpotent l hA hl s i)).finite v

/-- The divided powers of the Chevalley generators on the lattice in a highest weight module of
dominant weight. -/
def latticeAction := (highestAction l hA hl).restrict (lattice A l) fun s i n v hv ↦ by
  rcases Int.units_eq_one_or s with rfl | rfl
  exacts [dividedPower_opE_mem l hA i n hv, dividedPower_opF_mem l i n hv]

/-- The generators on the lattice are those on the module. -/
lemma latticeAction_op_one (s : ℤˣ) (i : I) (v : lattice A l) :
    ((latticeAction l hA hl).op s i 1 v).1 = generator l hA s i v.1 :=
  LinearMap.congr_fun (dividedPower_one (generator l hA s i)) v.1

include hA in
/-- The degree of a vector that divided powers of the `f_i` make from the highest weight vector. -/
lemma dividedVector_mem (w : List (I × ℕ)) :
    dividedVector A l w ∈ degreePart A l (listDegree w) := by
  induction w with
  | nil =>
    rw [show listDegree ([] : List (I × ℕ)) = 0 from neg_zero]
    exact opScale_top A l
  | cons p w ih =>
    have h := dividedPower_generator_mem l hA (-1) p.1 p.2 ih
    rw [Units.val_neg, Units.val_one, neg_one_mul, Finsupp.single_neg, ← sub_eq_add_neg,
      ← listDegree_cons] at h
    exact h

include hA in
/-- The lattice is the direct sum of its homogeneous parts. -/
lemma isInternal_latticePart : DirectSum.IsInternal (latticePart A l) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · refine fun d ↦ Submodule.disjoint_def.2 fun v hv hv' ↦ Subtype.ext ?_
    have h1 : ⨆ (j : I →₀ ℤ) (_ : j ≠ d), latticePart A l j ≤
        LinearMap.ker ((degreeProj l d).restrictScalars ℤ ∘ₗ (lattice A l).subtype) :=
      iSup₂_le fun j hj v hv ↦ degreeProj_of_mem_of_ne l hj hv
    exact (degreeProj_of_mem l hv).symm.trans (h1 hv')
  · refine eq_top_iff.2 fun v _ ↦ ?_
    have h1 : lattice A l ≤ (⨆ d, latticePart A l d).map (lattice A l).subtype := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨w, rfl⟩
      exact ⟨⟨dividedVector A l w, Submodule.subset_span ⟨w, rfl⟩⟩,
        Submodule.mem_iSup_of_mem (listDegree w) (dividedVector_mem l hA w), rfl⟩
    obtain ⟨w, hw, hv⟩ := h1 v.2
    exact Subtype.ext hv ▸ hw

include hA in
/-- The homogeneous parts of the lattice are spanned by the vectors that divided powers make. -/
lemma mem_span_of_mem_degreePart {d : I →₀ ℤ} {v : highest A l} (hv : v ∈ lattice A l)
    (hd : v ∈ degreePart A l d) :
    v ∈ Submodule.span ℤ (dividedVector A l '' {w | listDegree w = d}) := by
  have h1 : lattice A l ≤ (Submodule.span ℤ (dividedVector A l '' {w | listDegree w = d})).comap
      ((degreeProj l d).restrictScalars ℤ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, rfl⟩
    change degreeProj l d (dividedVector A l w) ∈
      Submodule.span ℤ (dividedVector A l '' {w | listDegree w = d})
    by_cases hw : listDegree w = d
    · rw [degreeProj_of_mem l (hw ▸ dividedVector_mem l hA w)]
      exact Submodule.subset_span ⟨w, hw, rfl⟩
    · rw [degreeProj_of_mem_of_ne l hw (dividedVector_mem l hA w)]
      exact zero_mem _
  exact (congrArg (· ∈ _) (degreeProj_of_mem l hd)).mp (h1 hv)

include hA in
/-- A homomorphism that maps the vectors made by divided powers of one degree into a subgroup maps
the vectors of the lattice of this degree into it. -/
lemma map_mem_of_dividedVector {W : Type*} [AddCommGroup W] (φ : highest A l →+ W)
    {K : AddSubgroup W} {d : I →₀ ℤ} (h : ∀ w, listDegree w = d → φ (dividedVector A l w) ∈ K)
    {v : highest A l} (hv : v ∈ lattice A l) (hd : v ∈ degreePart A l d) : φ v ∈ K := by
  have h1 : Submodule.span ℤ (dividedVector A l '' {w | listDegree w = d}) ≤
      (AddSubgroup.toIntSubmodule K).comap φ.toIntLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    exact h w hw
  exact h1 (mem_span_of_mem_degreePart l hA hv hd)

include hA in
/-- The homogeneous parts of the lattice are finitely generated. -/
lemma finite_latticePart [Finite I] (d : I →₀ ℤ) :
    Module.Finite ℤ (latticePart A l d) := by
  refine Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_injective (lattice A l).subtype
    Subtype.val_injective (Submodule.FG.of_le (T := Submodule.span ℤ
      (dividedVector A l '' {w | listDegree w = d})) (Submodule.fg_span ?_) ?_))
  · refine (finite_dividedVector l
      (-Finsupp.linearCombination ℤ (fun _ ↦ (1 : ℤ)) d).toNat).subset (Set.image_mono ?_)
    rintro w rfl
    rw [Set.mem_ofPred_eq, linearCombination_listDegree, neg_neg, Int.toNat_natCast]
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_span_of_mem_degreePart l hA v.2 hv

/-- The commutator of the generators `e_i` and `f_i` acts on the homogeneous parts by scalars. -/
lemma latticeAction_lie (i : I) (d : I →₀ ℤ) (v : lattice A l)
    (hv : v ∈ latticePart A l d) :
    ⁅(latticeAction l hA hl).op 1 i 1, (latticeAction l hA hl).op (-1) i 1⁆ v =
      (l i + Finsupp.linearCombination ℤ (A i) d) • v := Subtype.ext <| by
  rw [Ring.lie_def, LinearMap.sub_apply, Submodule.coe_sub, Module.End.mul_apply,
    Module.End.mul_apply, latticeAction_op_one, latticeAction_op_one, latticeAction_op_one,
    latticeAction_op_one]
  exact (sub_eq_of_eq_add' (opE_opF_self l hA i v.1)).trans (opH_of_mem_degreePart l i hv)

variable [Finite I]

/-- The lattice has a basis of homogeneous vectors. -/
def latticeBasis : GradedBasis (latticeAction l hA hl) l
    (Σ d, Fin (Module.finrank ℤ (latticePart A l d))) :=
  have : IsAddTorsionFree (highest A l) := .of_module_rat _
  .ofInternal (latticeAction l hA hl) l (isInternal_latticePart l hA) (finite_latticePart l hA)
    (fun s i n _ _ hv ↦ dividedPower_generator_mem l hA s i n hv) (latticeAction_lie l hA hl)

/-- A vector of the lattice that spans a homogeneous part is a vector of the basis, up to a sign. -/
lemma exists_latticeBasis_eq {d : I →₀ ℤ} {v : highest A l} (hv0 : v ≠ 0)
    (hv : ∃ w, listDegree w = d ∧ dividedVector A l w = v)
    (h : ∀ w, listDegree w = d → dividedVector A l w = v) :
    ∃ x, (latticeBasis l hA hl).degree x = d ∧
      ∃ c : ℤˣ, ((latticeBasis l hA hl).basis x).1 = (c : ℤ) • v := by
  have : IsAddTorsionFree (highest A l) := .of_module_rat _
  obtain ⟨w, hw, hwv⟩ := hv
  obtain ⟨x, hx, c, hc⟩ := GradedBasis.exists_basis_eq_smul (latticeAction l hA hl) l
    (isInternal_latticePart l hA) (finite_latticePart l hA)
    (fun s i n _ _ hv ↦ dividedPower_generator_mem l hA s i n hv) (latticeAction_lie l hA hl)
    (d := d) (v := ⟨v, Submodule.subset_span ⟨w, hwv⟩⟩)
    (by subst hw hwv; exact dividedVector_mem l hA w) (fun h ↦ hv0 (congrArg Subtype.val h))
    fun x hx ↦ by
      have h1 := Submodule.span_mono (t := {v}) (by rintro _ ⟨w, hw, rfl⟩; exact h w hw)
        (mem_span_of_mem_degreePart l hA x.2 hx)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
      exact ⟨c, Subtype.ext hc.symm⟩
  exact ⟨x, hx, c, congrArg Subtype.val hc⟩

/-- The highest weight vector and the vectors `f_i v` are vectors of the basis, up to signs. -/
theorem exists_extremal (h : ∀ i, l i ≠ 0) : ∃ x, ∃ y : I → _,
    (latticeBasis l hA hl).degree x = 0 ∧
    (∀ i, (latticeBasis l hA hl).degree (y i) = -Finsupp.single i 1) ∧
    (∀ i, ∃ c : ℤˣ, (latticeBasis l hA hl).basis.repr ((latticeAction l hA hl).op (-1) i 1
      ((latticeBasis l hA hl).basis x)) = Finsupp.single (y i) (c : ℤ)) ∧
    ∀ i, ∃ c : ℤˣ, (latticeBasis l hA hl).basis.repr ((latticeAction l hA hl).op 1 i 1
      ((latticeBasis l hA hl).basis (y i))) = Finsupp.single x (c * l i) := by
  have : IsAddTorsionFree (highest A l) := .of_module_rat _
  have h1 (i : I) : opE l hA i (opF A l i (top A l)) = l i • top A l := by
    rw [opE_opF_self, opE_top, map_zero, zero_add, opH_top]
  have h2 (i : I) : opF A l i (top A l) ≠ 0 := fun h' ↦ by
    have h3 := h1 i
    rw [h', map_zero, eq_comm, smul_eq_zero] at h3
    exact h3.elim (h i) (top_ne_zero A l)
  obtain ⟨x, hx, c, hc⟩ := exists_latticeBasis_eq l hA hl (d := 0) (top_ne_zero A l)
    ⟨[], neg_zero, rfl⟩ fun w hw ↦ (dividedVector_of_sum_eq_zero l (by
      have h3 := linearCombination_listDegree w
      rw [hw, map_zero] at h3
      omega)).2
  have h3 (i : I) := exists_latticeBasis_eq l hA hl (d := -Finsupp.single i 1) (h2 i)
    ⟨[(i, 1)], by simp [listDegree], LinearMap.congr_fun (dividedPower_one (opF A l i)) _⟩
    fun w hw ↦ by
      have h3 := linearCombination_listDegree w
      rw [hw, map_neg, Finsupp.linearCombination_single, smul_eq_mul, one_mul] at h3
      obtain ⟨j, hj, hv⟩ := dividedVector_of_sum_eq_one (A := A) l (w := w) (by omega)
      rw [hj, neg_inj, Finsupp.single_left_inj one_ne_zero] at hw
      rw [hv, hw]
  choose y hy e he using h3
  have h4 {v : lattice A l} {z} {n : ℤ} (h : v = n • (latticeBasis l hA hl).basis z) :
      (latticeBasis l hA hl).basis.repr v = Finsupp.single z n := by
    rw [h, map_zsmul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨x, y, hx, hy, fun i ↦ ⟨c * (e i)⁻¹, h4 (Subtype.ext ?_)⟩,
    fun i ↦ ⟨e i * c⁻¹, h4 (Subtype.ext ?_)⟩⟩
  · rw [latticeAction_op_one, hc, Submodule.coe_smul, he, map_zsmul, smul_smul, ← Units.val_mul,
      inv_mul_cancel_right]
    rfl
  · rw [latticeAction_op_one, he, Submodule.coe_smul, hc, map_zsmul, smul_smul, mul_right_comm,
      ← Units.val_mul, inv_mul_cancel_right, mul_smul, ← h1]
    rfl

end ComplementaryLemmas.KacMoodyGroup
