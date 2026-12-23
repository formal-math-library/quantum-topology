import Canon.Khovanov.OrientationCube
import Canon.Lemmas.Khovanov.OrderingPerm

/-!
# Tests for the orientation skew cube

The lists that stand for the linear orders on a finite set are the increasing lists of its
linear orders, `n!` of them on a set of `n` elements, and two of them differ by exactly one
permutation.  The orientation group of a finite set is infinite cyclic: the class of a linear
order is a generator, two linear orders have the same class exactly when they differ by an even
permutation, and opposite classes when they differ by an odd one, as when two entries are
swapped.  The structure maps of the orientation cube are isomorphisms, they put the new element
first, and putting it last instead differs by the sign `(-1)^|T|`.  The square faces
anticommute and do not commute.  Examples: the two linear orders on a set of two elements, and
the structure map out of the empty set.
-/

namespace KhovanovB.orientationCube.Sanity

universe u

open CategoryTheory

variable {I : Type u} [DecidableEq I] {T : Finset I}

/-! ### The orientation group -/

omit [DecidableEq I] in
/-- Every finite set has a linear order. -/
theorem nonempty_setOrdering (T : Finset I) : Nonempty (SetOrdering T) :=
  ⟨⟨Finset.univ.toList, Finset.nodup_toList _,
    fun t => Finset.mem_toList.2 (Finset.mem_univ t)⟩⟩

omit [DecidableEq I] in
/-- The lists are the linear orders on `T`: for every linear order on the elements of `T`,
exactly one list of `SetOrdering T` is increasing. -/
theorem existsUnique_sortedLT (T : Finset I) [LinearOrder {i // i ∈ T}] :
    ∃! x : SetOrdering T, x.1.SortedLT := by
  refine ⟨⟨Finset.univ.sort, Finset.sort_nodup _ _,
    fun t => (Finset.mem_sort _).2 (Finset.mem_univ t)⟩, Finset.sortedLT_sort _,
    fun y hy => Subtype.ext ?_⟩
  exact List.Perm.eq_of_sortedLE hy.sortedLE (Finset.sortedLT_sort _).sortedLE
    ((List.perm_ext_iff_of_nodup y.2.1 (Finset.sort_nodup _ _)).2 fun t => by simp [y.2.2 t])

omit [DecidableEq I] in
/-- Every list of `SetOrdering T` is the increasing list of a linear order on the elements of
`T`: the order of their places in the list. -/
theorem exists_linearOrder_sortedLT (x : SetOrdering T) :
    ∃ _ : LinearOrder {i // i ∈ T}, x.1.SortedLT := by
  classical
  refine ⟨LinearOrder.lift' (fun t => x.1.idxOf t)
    fun s t h => (List.idxOf_inj (x.2.2 s)).1 h, fun i j hij => ?_⟩
  show x.1.idxOf (x.1.get i) < x.1.idxOf (x.1.get j)
  rw [List.get_idxOf x.2.1, List.get_idxOf x.2.1]
  exact hij

/-- Two linear orders on `T` differ by exactly one permutation of `T`, applied entry by entry:
the parity `p(x, y)` of the source is the parity of this permutation. -/
theorem existsUnique_perm (x y : SetOrdering T) :
    ∃! σ : Equiv.Perm {i // i ∈ T}, y.1 = x.1.map σ :=
  existsUnique_perm_map_eq x y

/-- A set of `n` elements has `n!` linear orders. -/
theorem natCard_setOrdering (T : Finset I) : Nat.card (SetOrdering T) = T.card.factorial := by
  obtain ⟨x₀⟩ := nonempty_setOrdering T
  have e : Equiv.Perm {i // i ∈ T} ≃ SetOrdering T :=
    Equiv.ofBijective (fun σ => ⟨x₀.1.map σ, x₀.2.1.map σ.injective,
      fun t => List.mem_map.2 ⟨σ.symm t, x₀.2.2 _, σ.apply_symm_apply t⟩⟩)
      ⟨fun σ τ h => perm_eq_of_map_eq x₀.2.2 (congrArg Subtype.val h), fun y => by
        obtain ⟨σ, hσ, -⟩ := existsUnique_perm x₀ y
        exact ⟨σ, Subtype.ext hσ.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe]

/-- The homomorphism from the orientation group to the integers that sends the class of a linear
order to its sign with respect to a fixed linear order `x₀`, the sign of the permutation that
carries `x₀` to it. -/
noncomputable def signHom (x₀ : SetOrdering T) : OrientationGroup T →+ ℤ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun y => ((relSign x₀ y : ℤˣ) : ℤ)) (by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨x, y, σ, hy, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_zsmul, FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of, relSign_mul x₀ x y σ hy, Units.val_mul, smul_eq_mul,
      ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul, sub_self])

/-- The sign homomorphism on the class of a linear order. -/
theorem signHom_mk (x₀ y : SetOrdering T) :
    signHom x₀ (OrientationGroup.mk y) = ((relSign x₀ y : ℤˣ) : ℤ) := by
  unfold signHom OrientationGroup.mk
  rw [QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]

/-- Every element of the orientation group is a multiple of the class of a given linear
order. -/
theorem exists_eq_zsmul_mk (x₀ : SetOrdering T) (v : OrientationGroup T) :
    ∃ n : ℤ, v = n • OrientationGroup.mk x₀ := by
  induction v using QuotientAddGroup.induction_on with
  | H z =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of y =>
      obtain ⟨σ, hσ, -⟩ := existsUnique_perm y x₀
      exact ⟨_, OrientationGroup.mk_eq_zsmul y x₀ σ hσ⟩
    | neg y ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨-n, by rw [QuotientAddGroup.mk_neg, hn, neg_smul]⟩
    | add x y hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      exact ⟨n + m, by rw [QuotientAddGroup.mk_add, hn, hm, add_smul]⟩

/-- **The orientation group is infinite cyclic**, and the class of a linear order `x₀` is a
generator: there is an isomorphism to `ℤ` that sends the class of every linear order `y` to its
sign with respect to `x₀`, so the class of `x₀` to `1`. -/
theorem exists_addEquiv_int (x₀ : SetOrdering T) :
    ∃ e : OrientationGroup T ≃+ ℤ, ∀ (y : SetOrdering T) (σ : Equiv.Perm {i // i ∈ T}),
      y.1 = x₀.1.map σ → e (OrientationGroup.mk y) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  have h1 : signHom x₀ (OrientationGroup.mk x₀) = 1 := by
    rw [signHom_mk, relSign_eq x₀ x₀ 1 (by simp)]
    simp
  refine ⟨AddEquiv.ofBijective (signHom x₀)
    ⟨?_, fun n => ⟨n • OrientationGroup.mk x₀, by rw [map_zsmul, h1, smul_eq_mul, mul_one]⟩⟩,
    fun y σ h => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨n, rfl⟩ := exists_eq_zsmul_mk x₀ v
    rw [map_zsmul, h1, smul_eq_mul, mul_one] at hv
    rw [hv, zero_smul]
  · show signHom x₀ (OrientationGroup.mk y) = _
    rw [signHom_mk, relSign_eq x₀ y σ h]

/-- The orientation group of every finite set is isomorphic to `ℤ`, and the classes of the
linear orders are its two generators. -/
theorem exists_addEquiv_int_generator (T : Finset I) :
    ∃ e : OrientationGroup T ≃+ ℤ, ∀ x : SetOrdering T,
      e (OrientationGroup.mk x) = 1 ∨ e (OrientationGroup.mk x) = -1 := by
  obtain ⟨x₀⟩ := nonempty_setOrdering T
  obtain ⟨e, he⟩ := exists_addEquiv_int x₀
  refine ⟨e, fun x => ?_⟩
  obtain ⟨σ, hσ, -⟩ := existsUnique_perm x₀ x
  rw [he x σ hσ]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- A multiple of the class of a linear order vanishes only when the multiplier does: the
orientation group has no torsion and is not zero. -/
theorem zsmul_mk_eq_zero_iff (x : SetOrdering T) (n : ℤ) :
    n • OrientationGroup.mk x = 0 ↔ n = 0 := by
  obtain ⟨e, he⟩ := exists_addEquiv_int x
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have h' := congrArg e h
  rw [map_zsmul, he x 1 (by simp), map_zero] at h'
  simpa using h'

/-- Linear orders that differ by a permutation `σ` have the same class exactly when `σ` is
even. -/
theorem mk_eq_mk_iff (x y : SetOrdering T) (σ : Equiv.Perm {i // i ∈ T}) (h : y.1 = x.1.map σ) :
    OrientationGroup.mk y = OrientationGroup.mk x ↔ Equiv.Perm.sign σ = 1 := by
  obtain ⟨e, he⟩ := exists_addEquiv_int x
  rw [← e.injective.eq_iff, he y σ h, he x 1 (by simp), Equiv.Perm.sign_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide

/-- Linear orders that differ by a permutation `σ` have opposite classes exactly when `σ` is
odd. -/
theorem mk_eq_neg_mk_iff (x y : SetOrdering T) (σ : Equiv.Perm {i // i ∈ T})
    (h : y.1 = x.1.map σ) :
    OrientationGroup.mk y = -OrientationGroup.mk x ↔ Equiv.Perm.sign σ = -1 := by
  obtain ⟨e, he⟩ := exists_addEquiv_int x
  rw [← e.injective.eq_iff, map_neg, he y σ h, he x 1 (by simp), Equiv.Perm.sign_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide

/-- Swapping two entries of a linear order changes the sign of its class. -/
theorem mk_eq_neg_mk_of_swap (x y : SetOrdering T) (l₁ l₂ l₃ : List {i // i ∈ T})
    (u w : {i // i ∈ T}) (hx : x.1 = l₁ ++ u :: l₂ ++ w :: l₃)
    (hy : y.1 = l₁ ++ w :: l₂ ++ u :: l₃) :
    OrientationGroup.mk y = -OrientationGroup.mk x := by
  have hnd := x.2.1
  rw [hx] at hnd
  have key : ∀ l : List {i // i ∈ T}, u ∉ l → w ∉ l → l.map (Equiv.swap u w) = l :=
    fun l h1 h2 => (List.map_congr_left fun t ht => Equiv.swap_apply_of_ne_of_ne
      (fun e : t = u => h1 (e ▸ ht)) (fun e : t = w => h2 (e ▸ ht))).trans (List.map_id _)
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd
  have huw : u ≠ w := fun e => hnd.2.2 u (Or.inr (Or.inl rfl)) w (Or.inl rfl) e
  refine (mk_eq_neg_mk_iff x y (Equiv.swap u w) ?_).2 (Equiv.Perm.sign_swap huw)
  rw [hy, hx]
  simp only [List.map_append, List.map_cons, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [key l₁ (fun h => hnd.1.2.2 u h u (Or.inl rfl) rfl)
      (fun h => hnd.2.2 w (Or.inl h) w (Or.inl rfl) rfl),
    key l₂ hnd.1.2.1.1 (fun h => hnd.2.2 w (Or.inr (Or.inr h)) w (Or.inl rfl) rfl),
    key l₃ (fun h => hnd.2.2 u (Or.inr (Or.inl rfl)) u (Or.inr h) rfl) hnd.2.1.1]

/-! ### The structure maps -/

omit [DecidableEq I] in
/-- When the index set is finite, every subset of it is one of the finite subsets at which the
cube has its objects. -/
theorem existsUnique_finset_coe_eq [Finite I] (S : Set I) : ∃! T : Finset I, (T : Set I) = S :=
  ⟨S.toFinite.toFinset, by simp, fun T hT => by ext; simp [← hT]⟩

omit [DecidableEq I] in
/-- A linear order on `T` is determined by the list of its elements. -/
theorem setOrdering_ext {x y : SetOrdering T}
    (h : x.1.map Subtype.val = y.1.map Subtype.val) : x = y :=
  Subtype.ext (List.map_injective_iff.2 Subtype.val_injective h)

omit [DecidableEq I] in
/-- A linear order on `T` lists as many elements as `T` has. -/
theorem length_setOrdering (x : SetOrdering T) : x.1.length = T.card := by
  classical
  rw [← List.toFinset_card_of_nodup x.2.1,
    Finset.eq_univ_iff_forall.2 fun t => List.mem_toFinset.2 (x.2.2 t), Finset.card_univ,
    Fintype.card_coe]

/-- The linear order `ax` lists `a` and then the elements of `T` in the order `x`. -/
theorem map_val_cons {a : I} (ha : a ∉ T) (x : SetOrdering T) :
    (x.cons ha).1.map Subtype.val = a :: x.1.map Subtype.val := by
  simp [SetOrdering.cons, insertIncl, Function.comp_def]

/-- The object of the orientation cube at `T` is the orientation group of `T`. -/
theorem orientationCube_obj (T : Finset I) :
    (orientationCube I).obj T = AddCommGrpCat.of (OrientationGroup T) :=
  rfl

/-- The structure map from `T` to `Ta` sends the class of a linear order `x` on `T` to the
class of the linear order on `Ta` that lists `a` first and then the elements of `T` in the
order `x`. -/
theorem orientationCube_map_mk (T : Finset I) (a : I) (ha : a ∉ T) (x : SetOrdering T)
    (y : SetOrdering (insert a T)) (hy : y.1.map Subtype.val = a :: x.1.map Subtype.val) :
    ((orientationCube I).map T a ha).hom (OrientationGroup.mk x) = OrientationGroup.mk y := by
  have e : y = x.cons ha := setOrdering_ext (hy.trans (map_val_cons ha x).symm)
  rw [e]
  exact orientationMap_mk T a ha x

/-- Putting the new element last instead of first changes the structure map by the sign `-1`
to the number of elements of `T`: the structure map sends the class of `x` to `(-1)^|T|` times
the class of the linear order on `Ta` that lists the elements of `T` in the order `x` and then
`a`. -/
theorem orientationCube_map_mk_append (T : Finset I) (a : I) (ha : a ∉ T) (x : SetOrdering T)
    (y : SetOrdering (insert a T)) (hy : y.1.map Subtype.val = x.1.map Subtype.val ++ [a]) :
    ((orientationCube I).map T a ha).hom (OrientationGroup.mk x) =
      (-1 : ℤ) ^ T.card • OrientationGroup.mk y := by
  have hc : y.1 = (x.cons ha).1.rotate 1 := by
    apply List.map_injective_iff.2 Subtype.val_injective
    rw [hy, List.map_rotate, map_val_cons]
    simp
  have r := OrientationGroup.mk_eq_zsmul (x.cons ha) y (x.cons ha).1.formPerm
    (by rw [hc, map_formPerm_eq_rotate (x.cons ha).2.1])
  rw [sign_formPerm (x.cons ha).2.1 (by simp [SetOrdering.cons]), length_setOrdering,
    Finset.card_insert_of_notMem ha, Nat.add_sub_cancel] at r
  refine (orientationMap_mk T a ha x).trans (r.trans ?_)
  simp

/-- The structure maps of the orientation cube are isomorphisms. -/
theorem bijective_orientationCube_map (T : Finset I) (a : I) (ha : a ∉ T) :
    Function.Bijective ((orientationCube I).map T a ha).hom := by
  obtain ⟨x₀⟩ := nonempty_setOrdering T
  have hm : ∀ n : ℤ, orientationMap T a ha (n • OrientationGroup.mk x₀) =
      n • OrientationGroup.mk (x₀.cons ha) := fun n =>
    (map_zsmul _ _ _).trans (congrArg _ (orientationMap_mk T a ha x₀))
  show Function.Bijective (orientationMap T a ha)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨n, rfl⟩ := exists_eq_zsmul_mk x₀ v
    rw [hm, zsmul_mk_eq_zero_iff] at hv
    rw [hv, zero_smul]
  · intro w
    obtain ⟨n, rfl⟩ := exists_eq_zsmul_mk (x₀.cons ha) w
    exact ⟨n • OrientationGroup.mk x₀, hm n⟩

/-- The two composites from `E(T)` to `E(Tab)` on the class of a linear order `x`: through
`E(Ta)` it goes to the class of the order that lists `b`, `a` and then `x`, through `E(Tb)` to
the class of the order that lists `a`, `b` and then `x`, and these two classes are opposite and
different. -/
theorem orientationCube_map_map_mk (T : Finset I) (a b : I) (ha : a ∉ T) (hb : b ∉ T)
    (hab : b ∉ insert a T) (hba : a ∉ insert b T) (x : SetOrdering T)
    (y z : SetOrdering (insert b (insert a T)))
    (hy : y.1.map Subtype.val = b :: a :: x.1.map Subtype.val)
    (hz : z.1.map Subtype.val = a :: b :: x.1.map Subtype.val) :
    ((orientationCube I).map (insert a T) b hab).hom
        (((orientationCube I).map T a ha).hom (OrientationGroup.mk x)) = OrientationGroup.mk y ∧
      (eqToHom (congrArg (orientationCube I).obj (Finset.insert_comm a b T))).hom
        (((orientationCube I).map (insert b T) a hba).hom
          (((orientationCube I).map T b hb).hom (OrientationGroup.mk x))) =
        OrientationGroup.mk z ∧
      OrientationGroup.mk y = -OrientationGroup.mk z ∧
      OrientationGroup.mk y ≠ OrientationGroup.mk z := by
  have hyz : OrientationGroup.mk y = -OrientationGroup.mk z := by
    obtain ⟨u, l', hzl, hu, hl'⟩ := List.map_eq_cons_iff.1 hz
    obtain ⟨w, l, hl'l, hw, hl⟩ := List.map_eq_cons_iff.1 hl'
    refine mk_eq_neg_mk_of_swap z y [] [] l u w (hzl.trans (congrArg _ hl'l))
      (List.map_injective_iff.2 Subtype.val_injective ?_)
    rw [hy]
    simp [hu, hw, hl]
  refine ⟨?_, ?_, hyz, fun h => ?_⟩
  · rw [orientationCube_map_mk T a ha x (x.cons ha) (map_val_cons ha x)]
    exact orientationCube_map_mk _ b hab _ y (by rw [hy, map_val_cons])
  · rw [orientationCube_map_mk T b hb x (x.cons hb) (map_val_cons hb x),
      orientationCube_map_mk _ a hba _ ((x.cons hb).cons hba) (map_val_cons hba _)]
    refine (OrientationGroup.eqToHom_mk (Finset.insert_comm a b T) _).trans
      (congrArg _ (setOrdering_ext ?_))
    rw [hz, ← map_val_cons hb x, ← map_val_cons hba]
    simp [SetOrdering.cast]
  · rw [h, eq_neg_iff_add_eq_zero, ← two_zsmul, zsmul_mk_eq_zero_iff] at hyz
    exact absurd hyz (by decide)

/-- The square faces of the orientation cube do not commute. -/
theorem orientationCube_map_comp_ne (T : Finset I) (a b : I) (ha : a ∉ T) (hb : b ∉ T)
    (hab : b ∉ insert a T) (hba : a ∉ insert b T) :
    (orientationCube I).map T a ha ≫ (orientationCube I).map (insert a T) b hab ≠
      (orientationCube I).map T b hb ≫ (orientationCube I).map (insert b T) a hba ≫
        eqToHom (congrArg (orientationCube I).obj (Finset.insert_comm a b T)) := by
  intro h
  obtain ⟨x₀⟩ := nonempty_setOrdering T
  have h' := (orientationCube I).anticomm T a b ha hb hab hba
  rw [← h] at h'
  have h3 := congrArg (fun φ => φ.hom (OrientationGroup.mk x₀)) h'
  have h4 : OrientationGroup.mk ((x₀.cons ha).cons hab) +
      OrientationGroup.mk ((x₀.cons ha).cons hab) = 0 := by
    rw [← orientationMap_mk, ← orientationMap_mk]
    exact h3
  rw [← two_zsmul, zsmul_mk_eq_zero_iff] at h4
  exact absurd h4 (by decide)

/-! ### The two linear orders on a set of two elements -/

/-- The linear order `0, 1` on the set of the two elements of `Fin 2`. -/
def zeroOne : SetOrdering (Finset.univ : Finset (Fin 2)) :=
  ⟨[⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩], by decide, by decide⟩

/-- The linear order `1, 0` on the set of the two elements of `Fin 2`. -/
def oneZero : SetOrdering (Finset.univ : Finset (Fin 2)) :=
  ⟨[⟨1, Finset.mem_univ 1⟩, ⟨0, Finset.mem_univ 0⟩], by decide, by decide⟩

/-- The two linear orders on a set of two elements have opposite classes, which are
different. -/
theorem mk_zeroOne :
    OrientationGroup.mk zeroOne = -OrientationGroup.mk oneZero ∧
      OrientationGroup.mk zeroOne ≠ OrientationGroup.mk oneZero := by
  have h : OrientationGroup.mk zeroOne = -OrientationGroup.mk oneZero :=
    mk_eq_neg_mk_of_swap oneZero zeroOne [] [] [] _ _ rfl rfl
  refine ⟨h, fun h' => ?_⟩
  rw [h', eq_neg_iff_add_eq_zero, ← two_zsmul, zsmul_mk_eq_zero_iff] at h
  exact absurd h (by decide)

/-- The empty set has one linear order, and the structure map from the empty set to the set of
one element `a` sends its class to the class of the linear order on that set. -/
theorem orientationCube_map_empty (a : I) (x : SetOrdering (∅ : Finset I))
    (y : SetOrdering (insert a (∅ : Finset I))) :
    ((orientationCube I).map ∅ a (Finset.notMem_empty a)).hom (OrientationGroup.mk x) =
      OrientationGroup.mk y := by
  refine orientationCube_map_mk ∅ a _ x y ?_
  have hx : x.1 = [] := List.eq_nil_iff_forall_not_mem.2 fun t => absurd t.2 (Finset.notMem_empty _)
  have hlen := length_setOrdering y
  rw [Finset.card_insert_of_notMem (Finset.notMem_empty a), Finset.card_empty] at hlen
  match y, hlen with
  | ⟨[t], _⟩, _ =>
    have ht : t.1 = a := by simpa using t.2
    show [t.1] = a :: List.map Subtype.val x.1
    rw [hx, ht]
    rfl

end KhovanovB.orientationCube.Sanity
