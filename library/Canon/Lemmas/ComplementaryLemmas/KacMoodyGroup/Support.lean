import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Expansion

/-!
# Matrix entries on Schubert pieces

The elements of a Schubert piece carry a basis vector of a highest weight module to combinations of
finitely many basis vectors, and only finitely many basis vectors of a lowest weight module to
combinations that contain a given basis vector.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice IntegralKacMoody

variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {D : KacMoodyRootDatum I X}

/-- The coefficients that are one except at one index. -/
def side (i j : I) : ℤ := if j = i then 0 else 1

omit [Finite I] in
lemma side_nonneg (i j : I) : 0 ≤ side i j := by
  rw [side]
  split_ifs <;> decide

section Weight

variable {k : Type*} [Field k] {c : I → ℤ}

/-- The differences of comparable weights are sums of simple roots. -/
lemma le_of_below (hc : ∀ i, 0 ≤ c i) {y y' : X × (I →₀ ℤ)} (h : (gradedRoots D).Below y y') :
    linearCombination ℤ c y.2 ≤ linearCombination ℤ c y'.2 := by
  refine sub_nonneg.1 ?_
  rw [← map_sub, ← Prod.snd_sub]
  rw [GradedRoots.Below] at h
  generalize y' - y = z at h
  induction h using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    change 0 ≤ linearCombination ℤ c (single i 1)
    rw [linearCombination_single, one_smul]
    exact hc i
  | zero => exact (map_zero _).ge
  | add x y _ _ hx hy =>
    rw [Prod.snd_add, map_add]
    exact add_nonneg hx hy

/-- The elements of the Borel subgroup raise the degrees. -/
lemma moves_borel (hc : ∀ i, 0 ≤ c i) {g : D.MinimalKacMoodyGroup k}
    (hg : g ∈ MinimalKacMoody.borel D k) : Moves weight
      (fun y y' ↦ linearCombination ℤ c y.2 ≤ linearCombination ℤ c y'.2)
        (action D k g : Operators D k) := by
  obtain ⟨t, u, hu, h⟩ := exists_of_mem_borel (action_mem_borel.2 hg)
  rw [h]
  refine (moves_torusElt t).mul (moves_of_mem_unipotentGroup (positiveGroup_le hu)) ?_
  rintro y _ _ (rfl | h) rfl
  exacts [le_rfl, le_of_below hc h.1]

/-- The elements of a minimal parabolic subgroup do not lower the coefficients of the other simple
roots. -/
lemma moves_parabolic (hc : ∀ i, 0 ≤ c i) {i : I} (hi : c i = 0) {g : D.MinimalKacMoodyGroup k}
    (hg : g ∈ MinimalKacMoody.borel D k ⊔ (MinimalKacMoody.rootHom D k (-1) i).range) :
    Moves weight (fun y y' ↦ linearCombination ℤ c y.2 ≤ linearCombination ℤ c y'.2)
      (action D k g : Operators D k) := by
  let r (y y' : X × (I →₀ ℤ)) : Prop := linearCombination ℤ c y.2 ≤ linearCombination ℤ c y'.2
  let S : Subgroup (D.MinimalKacMoodyGroup k) :=
    { carrier := {g | Moves weight r (action D k g : Operators D k) ∧
        Moves weight r (action D k g⁻¹ : Operators D k)}
      one_mem' := by
        rw [Set.mem_ofPred_eq, inv_one, map_one, Units.val_one]
        exact ⟨.one fun _ ↦ le_rfl, .one fun _ ↦ le_rfl⟩
      mul_mem' := by
        rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
        rw [Set.mem_ofPred_eq, mul_inv_rev, map_mul, map_mul, Units.val_mul, Units.val_mul]
        exact ⟨hg.mul hh fun _ _ _ ↦ le_trans, hh'.mul hg' fun _ _ _ ↦ le_trans⟩
      inv_mem' := fun {g} h ↦ ⟨h.2, by rw [inv_inv]; exact h.1⟩ }
  have h1 (a : Multiplicative k) :
      Moves weight r (action D k (MinimalKacMoody.rootHom D k (-1) i a) : Operators D k) := by
    rw [action_rootHom]
    refine (moves_of_mem_unipotentGroup (rootElt_mem_unipotentGroup (-1) i a)).mono ?_
    rintro y _ (rfl | ⟨n, rfl⟩)
    · exact le_rfl
    · have h1 : linearCombination ℤ c ((gradedRoots D).root i).2 = 0 :=
        (linearCombination_single ℤ 1 i).trans (by rw [hi, smul_zero])
      refine le_of_eq ?_
      rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, map_add, map_nsmul, map_zsmul, h1, smul_zero,
        smul_zero, add_zero]
  have h2 : MinimalKacMoody.borel D k ⊔ (MinimalKacMoody.rootHom D k (-1) i).range ≤ S :=
    sup_le (fun g hg ↦ ⟨moves_borel hc hg, moves_borel hc (inv_mem hg)⟩) (by
      rintro _ ⟨a, rfl⟩
      exact ⟨h1 a, by rw [← map_inv]; exact h1 a⁻¹⟩)
  exact (h2 hg).1

end Weight

section Row

variable (L : IntegrableLattice D)

omit [DecidableEq I] in
/-- The matrix entries of a group element on one lattice. -/
lemma rep_apply (k : Type*) [Field k] (g : D.MinimalKacMoodyGroup k) (b b' : L.basis) :
    MinimalKacMoody.rep k L g (single b 1) b' =
      (action D k g : Operators D k) (single ⟨L, b⟩ 1) ⟨L, b'⟩ :=
  (sigmaEnd_apply (fun M : IntegrableLattice D ↦ MinimalKacMoody.rep k M g) L b b').symm

omit [DecidableEq I] in
/-- The matrix entries of a product. -/
lemma rep_mul_apply (g h : D.MinimalKacMoodyGroup ℚ) (b b' : L.basis) :
    MinimalKacMoody.rep ℚ L (g * h) (single b 1) b' =
      ∑ c ∈ (MinimalKacMoody.rep ℚ L h (single b 1)).support,
        MinimalKacMoody.rep ℚ L h (single b 1) c * MinimalKacMoody.rep ℚ L g (single c 1) b' := by
  rw [map_mul, Module.End.mul_apply, apply_eq_sum]
  rfl

/-- A basis vector of a highest weight module is carried by the elements of a Schubert piece to
combinations of finitely many basis vectors. -/
theorem finite_row (h0 : ∀ t, {b | t ≤ height (L.degree b)}.Finite)
    (h : ∀ i t, {b | t ≤ linearCombination ℤ (side i) (L.degree b)}.Finite)
    (w : List I) (b : L.basis) :
    {c | ∃ g ∈ schubertPiece D w, MinimalKacMoody.rep ℚ L g (single b 1) c ≠ 0}.Finite := by
  induction w generalizing b with
  | nil =>
    refine (h0 (height (L.degree b))).subset ?_
    rintro c ⟨g, hg, hc⟩
    rw [rep_apply] at hc
    exact moves_borel (c := fun _ ↦ 1) (fun _ ↦ zero_le_one) hg _ _ hc
  | cons i w ih =>
    refine ((ih b).biUnion fun e _ ↦ h i (linearCombination ℤ (side i)
      (L.degree e))).subset ?_
    rintro c ⟨_, ⟨p, hp, g, hg, rfl⟩, hc⟩
    rw [rep_mul_apply] at hc
    obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    refine Set.mem_biUnion (x := e) ⟨g, hg, left_ne_zero_of_mul he⟩ ?_
    have h1 := right_ne_zero_of_mul he
    rw [rep_apply] at h1
    exact moves_parabolic (side_nonneg i) (if_pos rfl) hp _ _ h1

/-- Only finitely many basis vectors of a lowest weight module are carried by the elements of a
Schubert piece to combinations that contain a given basis vector. -/
theorem finite_column (h0 : ∀ t, {b | height (L.degree b) ≤ t}.Finite)
    (h : ∀ i t, {b | linearCombination ℤ (side i) (L.degree b) ≤ t}.Finite)
    (w : List I) (c : L.basis) :
    {b | ∃ g ∈ schubertPiece D w, MinimalKacMoody.rep ℚ L g (single b 1) c ≠ 0}.Finite := by
  induction w generalizing c with
  | nil =>
    refine (h0 (height (L.degree c))).subset ?_
    rintro b ⟨g, hg, hb⟩
    rw [rep_apply] at hb
    exact moves_borel (c := fun _ ↦ 1) (fun _ ↦ zero_le_one) hg _ _ hb
  | cons i w ih =>
    refine ((h i (linearCombination ℤ (side i) (L.degree c))).biUnion
      fun e _ ↦ ih e).subset ?_
    rintro b ⟨_, ⟨p, hp, g, hg, rfl⟩, hb⟩
    rw [rep_mul_apply] at hb
    obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    refine Set.mem_biUnion (x := e) ?_ ⟨g, hg, left_ne_zero_of_mul he⟩
    have h1 := right_ne_zero_of_mul he
    rw [rep_apply] at h1
    exact moves_parabolic (side_nonneg i) (if_pos rfl) hp _ _ h1

end Row

section Finite

variable {l : I → ℤ} (hl : ∀ i, 0 ≤ l i) {y : X} (hy : ∀ i, D.coroot i y = l i)

omit [Finite I] in
/-- The value of a simple coroot on the degree of a list of divided powers. -/
lemma linearCombination_listDegree_le {A : Matrix I I ℤ} (hA : A.IsGeneralizedCartan) (i : I)
    {C : ℤ} (hC : ∀ j, -C ≤ A i j) (w : List (I × ℕ)) :
    height (listDegree w) = listDegree w i + linearCombination ℤ (side i) (listDegree w) ∧
      linearCombination ℤ (A i) (listDegree w) ≤
        2 * listDegree w i - C * linearCombination ℤ (side i) (listDegree w) := by
  induction w with
  | nil => simp [listDegree]
  | cons p w ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : (0 : ℤ) ≤ p.2 := Int.natCast_nonneg _
    rw [height] at h1
    rw [listDegree_cons, map_sub, map_sub, map_sub, Finsupp.sub_apply, height,
      linearCombination_single, linearCombination_single, linearCombination_single, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_one, side, single_apply]
    split_ifs with h
    · rw [h, hA.diag]
      constructor <;> linarith
    · have h4 := mul_le_mul_of_nonneg_left (hC p.1) h3
      constructor <;> linarith

/-- The degrees of the basis vectors of an integrable lattice are invariant under the simple
reflections. -/
lemma exists_degree_eq (L : IntegrableLattice D) (i : I) (b : L.basis) :
    ∃ c, L.degree c = L.degree b - D.coroot i (L.weight b) • single i 1 := by
  have h1 : (weylElt D i (1 : ℚˣ) : Operators D ℚ) (single ⟨L, b⟩ 1) ≠ 0 := fun h ↦ by
    have h2 := LinearMap.congr_fun (weylElt D i (1 : ℚˣ)).inv_mul (single ⟨L, b⟩ 1)
    rw [Module.End.mul_apply, h, map_zero, Module.End.one_apply, eq_comm, single_eq_zero] at h2
    exact one_ne_zero h2
  obtain ⟨q, hq⟩ := Finsupp.ne_iff.1 h1
  have h2 := congrArg Prod.snd (moves_weylElt i (1 : ℚˣ) _ _ hq)
  rw [val_weylElt] at hq
  obtain ⟨c, rfl, -⟩ := exists_of_sigmaEnd_ne_zero hq
  exact ⟨c, h2⟩

include hy in
/-- Only finitely many basis vectors of a highest weight module have a degree in which the
coefficients of all simple roots but one are bounded. -/
lemma finite_side_le (i : I) (t : ℤ) : {x | t ≤ linearCombination ℤ (side i)
    ((highestBasis l D.cartan_isGeneralizedCartan hl).degree x)}.Finite := by
  have hA := D.cartan_isGeneralizedCartan
  obtain ⟨C, hC⟩ := (Set.finite_range fun j ↦ -D.cartan i j).bddAbove
  have hC' (j : I) : -max C 0 ≤ D.cartan i j := by
    have := hC ⟨j, rfl⟩
    have := le_max_left C 0
    dsimp only at *
    linarith
  refine (finite_height_le l hA hl (-l i + (max C 0 + 1) * t)).subset fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨x', hx'⟩ := exists_degree_eq (highLattice hl hy) i x
  obtain ⟨w', hw'⟩ := exists_listDegree_eq l hA hl x'
  have h1 : (highLattice hl hy).degree x' i ≤ 0 :=
    (DFunLike.congr_fun hw' i).symm.le.trans (height_le_listDegree w' i).2
  obtain ⟨w, hw⟩ := exists_listDegree_eq l hA hl x
  obtain ⟨h2, h3⟩ := linearCombination_listDegree_le hA i hC' w
  have h4 : D.coroot i ((highLattice hl hy).weight x) =
      l i + linearCombination ℤ (D.cartan i) (listDegree w) := by
    change D.coroot i (y + linearCombination ℤ D.root ((highestBasis l hA hl).degree x)) = _
    rw [map_add, hy, apply_linearCombination, hw]
    exact congrArg (fun f : I → ℤ ↦ l i + linearCombination ℤ f _) (funext (D.coroot_root i))
  have h5 : (highLattice hl hy).degree x = listDegree w := hw.symm
  rw [hx', h4, h5, Finsupp.sub_apply, Finsupp.smul_apply, single_eq_same, smul_eq_mul,
    mul_one] at h1
  rw [← hw] at hx ⊢
  rw [h2]
  have h6 := mul_le_mul_of_nonneg_left hx (le_max_right C 0)
  linarith

end Finite

end ComplementaryLemmas.KacMoodyGroup
