/-
Tests for the extension of a trace to formal direct sums and for Euler characteristics with
respect to a trace.
-/
import Canon.BarNatan.EulerCharacteristic
import Canon.Lemmas.BarNatan.TraceEulerKom
import Canon.Lemmas.BarNatan.TraceExample
import Canon.Lemmas.BarNatan.TraceMatExt
import Canon.Topology.Knot.Khovanov.TraceGroup
import Canon.Topology.Knot.Khovanov.TraceGroup.Trace.Sanity
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.CategoryTheory.Preadditive.SingleObj

/-!
# Tests for dimensions and Euler characteristics with respect to a trace

* The extension of a trace to formal direct sums gives the trace back on the formal sums with
  one summand, and it is the only trace on the formal direct sums that does.  The dimension of
  a formal direct sum is the sum of the dimensions of its summands; only the diagonal entries
  of a matrix count.
* The Euler characteristic of a formal complex is the alternating sum of the dimensions of its
  chain objects over any range of degrees outside which they vanish.  A complex with one object
  `X` in degree `n` has the Euler characteristic `(-1) ^ n • dim X`, and a complex with a
  morphism `X ⟶ Y` from degree `n` to degree `n + 1` has `(-1) ^ n • (dim X - dim Y)`.
* Homotopy equivalent formal complexes have the same Euler characteristic.
* Every trace factors in exactly one way through the universal trace, with values in the trace
  group, and the Euler characteristic with respect to a trace is the image of the universal
  Euler characteristic.
* The formal direct sums of copies of the one object of the integers are the matrices of
  integers; on them the extension of the trace of the integers is the ordinary trace of
  matrices, every trace is a multiple of it, and the trace group is isomorphic to the integers.
* For the trace of linear maps of rational vector spaces, the plane in degree `0` mapping to the
  line in degree `1` has the Euler characteristic `1`, the line in degree `1` has `-1`, and the
  line in degree `0` is not homotopy equivalent to the line in degree `1`.  The universal Euler
  characteristic of the line in degree `1` is minus the class of its identity in the trace
  group, which is not zero.
-/

namespace BarNatan

namespace EulerCharacteristicSanity

open CategoryTheory CategoryTheory.Preadditive

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {A : Type w} [AddCommGroup A]

/-! ### The extension of a trace to formal direct sums -/

/-- The value of the extended trace is the sum of the values of the trace on the diagonal
entries. -/
theorem mat_apply (τ : Trace C A) (M : Mat_ C) (F : M ⟶ M) :
    τ.mat.toFun M F = ∑ i, τ.toFun (M.X i) (F i i) :=
  rfl

/-- **The extension gives the trace back**: on a formal sum with the single summand `X`, the
extended trace of the one by one matrix with entry `f` is the trace of `f`. -/
theorem mat_embedding (τ : Trace C A) (X : C) (f : X ⟶ X) :
    τ.mat.toFun ((Mat_.embedding C).obj X) ((Mat_.embedding C).map f) = τ.toFun X f :=
  (Fintype.sum_unique fun i : PUnit =>
    τ.toFun (((Mat_.embedding C).obj X).X i) ((Mat_.embedding C).map f i i) :)

/-- **The extension is unique**: a trace on the formal direct sums that gives `τ` back on the
formal sums with one summand is the extension of `τ`. -/
theorem eq_mat_of_embedding (τ : Trace C A) (σ : Trace (Mat_ C) A)
    (h : ∀ (X : C) (f : X ⟶ X),
      σ.toFun ((Mat_.embedding C).obj X) ((Mat_.embedding C).map f) = τ.toFun X f) :
    σ = τ.mat :=
  Trace.mat_ext σ τ.mat fun X f => by rw [h, mat_embedding]

/-- **Dimensions add up**: the dimension of a formal direct sum, for the extended trace, is the
sum of the dimensions of its summands. -/
theorem mat_id (τ : Trace C A) (M : Mat_ C) :
    τ.mat.toFun M (𝟙 M) = ∑ i, τ.toFun (M.X i) (𝟙 (M.X i)) := by
  rw [mat_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Mat_.id_apply_self]

/-- A matrix whose diagonal entries vanish has extended trace zero, whatever its other
entries. -/
theorem mat_eq_zero_of_diag (τ : Trace C A) (M : Mat_ C) (F : M ⟶ M) (h : ∀ i, F i i = 0) :
    τ.mat.toFun M F = 0 := by
  rw [mat_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [h, map_zero]

/-- The line `ℚ`, as a formal sum with one summand, has dimension `1` for the extension of the
trace of linear maps. -/
theorem mat_embedding_line :
    rankTrace.mat.toFun ((Mat_.embedding (FGModuleCat ℚ)).obj (FGModuleCat.of ℚ ℚ)) (𝟙 _) = 1 := by
  rw [← (Mat_.embedding (FGModuleCat ℚ)).map_id, mat_embedding, rankTrace_id_line]

/-- The formal direct sum of the plane `ℚ²` and the space `ℚ³` has dimension `5` for the
extension of the trace of linear maps. -/
theorem mat_rankTrace_example :
    rankTrace.mat.toFun ⟨Fin 2, ![FGModuleCat.of ℚ (Fin 2 → ℚ), FGModuleCat.of ℚ (Fin 3 → ℚ)]⟩
      (𝟙 _) = 5 := by
  rw [mat_id, Fin.sum_univ_two, rankTrace_id, rankTrace_id]
  change ((Module.finrank ℚ (Fin 2 → ℚ) : ℕ) : ℚ) + ((Module.finrank ℚ (Fin 3 → ℚ) : ℕ) : ℚ) = 5
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
  norm_num

/-! ### The Euler characteristic -/

/-- **The alternating sum of the dimensions**: if the chain objects of `K` vanish outside the
degrees from `a` to `b`, the Euler characteristic of `K` is the sum over these degrees `r` of
`(-1) ^ r` times the dimension of the chain object in degree `r`. -/
theorem eulerCharacteristic_eq_sum (τ : Trace C A) (K : Kom C) {a b : ℤ}
    (hK : ∀ i : ℤ, i < a ∨ b < i → Limits.IsZero (K.obj.X i)) :
    τ.eulerCharacteristic K =
      ∑ r ∈ Finset.Icc a b, r.negOnePow • τ.toFun (K.obj.X r) (𝟙 (K.obj.X r)) :=
  traceEulerChar_eq_sum τ.toFun hK

/-- A complex whose chain objects vanish outside the degree `n` has the Euler characteristic
`(-1) ^ n` times the dimension of its chain object in degree `n`. -/
theorem eulerCharacteristic_of_isZero (τ : Trace C A) (K : Kom C) (n : ℤ)
    (h : ∀ i : ℤ, i ≠ n → Limits.IsZero (K.obj.X i)) :
    τ.eulerCharacteristic K = n.negOnePow • τ.toFun (K.obj.X n) (𝟙 (K.obj.X n)) := by
  rw [eulerCharacteristic_eq_sum τ K (a := n) (b := n) fun i hi => h i (by omega),
    Finset.Icc_self, Finset.sum_singleton]

/-- **Homotopy invariance**: homotopy equivalent formal complexes have the same Euler
characteristic. -/
theorem eulerCharacteristic_eq_of_homotopyEquivalent (τ : Trace C A) {K L : Kom C}
    (h : K.HomotopyEquivalent L) : τ.eulerCharacteristic K = τ.eulerCharacteristic L :=
  Kom.HomotopyEquivalent.traceEulerChar_eq τ.toFun τ.comp_comm h

/-- The Euler characteristic is the Lefschetz number of the identity: the alternating sum of
the values of the trace on the components of the identity of the complex. -/
theorem eulerCharacteristic_eq_lefschetzNumber (τ : Trace C A) (K : Kom C) :
    τ.eulerCharacteristic K = lefschetzNumber τ.toFun (𝟙 K.obj) :=
  rfl

/-- The Euler characteristic is the alternating sum of the dimensions `Trace.dim` of the chain
objects. -/
theorem eulerCharacteristic_eq_finsum_dim (τ : Trace C A) (K : Kom C) :
    τ.eulerCharacteristic K =
      ∑ᶠ r : ℤ, r.negOnePow • τ.dim ((Mat_.embedding C).obj (K.obj.X r)) :=
  finsum_congr fun r => congrArg (r.negOnePow • ·) <| by
    let X := K.obj.X r
    have h := Fintype.sum_unique fun i : PUnit =>
      τ.toFun (((Mat_.embedding C).obj X).X i) ((Mat_.embedding C).map (𝟙 X) i i)
    rw [CategoryTheory.Functor.map_id] at h
    refine (h.trans (congrArg (τ.toFun X) ?_)).symm
    exact Mat_.id_apply_self _ _

/-- The Euler characteristic of a formal complex is `Trace.eulerChar` of the cochain complex
under it. -/
theorem eulerCharacteristic_eq_eulerChar (τ : Trace C A) (K : Kom C) :
    τ.eulerCharacteristic K = τ.eulerChar K.obj :=
  rfl

section ZeroObject

variable [Limits.HasZeroObject C]

/-- The object `X` in degree `n` has the Euler characteristic `(-1) ^ n` times the dimension of
`X`. -/
theorem eulerCharacteristic_single (τ : Trace C A) (X : C) (n : ℤ) :
    τ.eulerCharacteristic (Kom.single X n) = n.negOnePow • τ.toFun X (𝟙 X) := by
  rw [eulerCharacteristic_of_isZero τ _ n fun i hi => Kom.isZero_single X n i hi,
    Trace.toFun_id_eq_of_iso τ (Kom.singleIso X n)]

/-- A morphism `f : X ⟶ Y` from degree `n` to degree `n + 1` has the Euler characteristic
`(-1) ^ n` times the dimension of `X` minus the dimension of `Y`. -/
theorem eulerCharacteristic_double (τ : Trace C A) {X Y : C} (f : X ⟶ Y) (n : ℤ) :
    τ.eulerCharacteristic (Kom.double f n) =
      n.negOnePow • (τ.toFun X (𝟙 X) - τ.toFun Y (𝟙 Y)) := by
  rw [eulerCharacteristic_eq_sum τ _ (a := n) (b := n + 1) (Kom.isZero_double f n),
    show Finset.Icc n (n + 1) = {n, n + 1} from by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega,
    Finset.sum_pair (by omega), Trace.toFun_id_eq_of_iso τ (Kom.doubleIso₀ f n),
    Trace.toFun_id_eq_of_iso τ (Kom.doubleIso₁ f n), Int.negOnePow_succ, Units.neg_smul,
    smul_sub, sub_eq_add_neg]

/-- The Euler characteristic of the identity of `X`, from degree `n` to degree `n + 1`, is
zero. -/
theorem eulerCharacteristic_double_id (τ : Trace C A) (X : C) (n : ℤ) :
    τ.eulerCharacteristic (Kom.double (𝟙 X) n) = 0 := by
  rw [eulerCharacteristic_double, sub_self, smul_zero]

end ZeroObject

/-! ### The universal trace -/

open scoped Classical in
/-- **Every trace factors through the universal trace**, in exactly one way: there is exactly
one additive map `φ` from the trace group of `C` to `A` that sends the class of every
endomorphism `f` to `τ f`. -/
theorem existsUnique_comp_universalTrace (τ : Trace C A) :
    ∃! φ : TraceGroup C →+ A, ∀ (X : C) (f : X ⟶ X),
      φ ((universalTrace C).toFun X f) = τ.toFun X f := by
  have hle : traceRelations C ≤ (DirectSum.toAddMonoid τ.toFun).ker := by
    rw [traceRelations, AddSubgroup.closure_le]
    rintro r ⟨X, Y, f, g, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, DirectSum.toAddMonoid_of,
      DirectSum.toAddMonoid_of, τ.comp_comm, sub_self]
  refine ⟨QuotientAddGroup.lift (traceRelations C) (DirectSum.toAddMonoid τ.toFun) hle,
    fun X f => ?_, fun ψ hψ => ?_⟩
  · change (QuotientAddGroup.lift (traceRelations C) (DirectSum.toAddMonoid τ.toFun) hle)
      (QuotientAddGroup.mk (DirectSum.of (fun X : C => X ⟶ X) X f)) = _
    rw [QuotientAddGroup.lift_mk, DirectSum.toAddMonoid_of]
  · refine QuotientAddGroup.addMonoidHom_ext _ (DirectSum.addHom_ext fun X f => ?_)
    change ψ ((universalTrace C).toFun X f) = _
    rw [hψ X f]
    change _ = (QuotientAddGroup.lift (traceRelations C) (DirectSum.toAddMonoid τ.toFun) hle)
      (QuotientAddGroup.mk (DirectSum.of (fun X : C => X ⟶ X) X f))
    rw [QuotientAddGroup.lift_mk, DirectSum.toAddMonoid_of]

/-- **The universal Euler characteristic**: the Euler characteristic of a formal complex with
respect to a trace `τ` is the image of its Euler characteristic with respect to the universal
trace, an element of the trace group, under the additive map through which `τ` factors. -/
theorem eulerCharacteristic_eq_map_universalTrace (τ : Trace C A) (φ : TraceGroup C →+ A)
    (h : ∀ (X : C) (f : X ⟶ X), φ ((universalTrace C).toFun X f) = τ.toFun X f) (K : Kom C) :
    τ.eulerCharacteristic K = φ ((universalTrace C).eulerCharacteristic K) := by
  obtain ⟨a, b, hK⟩ := K.property
  rw [eulerCharacteristic_eq_sum τ K hK, eulerCharacteristic_eq_sum (universalTrace C) K hK,
    map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [map_zsmul_unit, h]

/-! ### Matrices of integers -/

/-- The integers as a category with one object, whose endomorphisms are the integers with the
product as composition, and on it the trace that sends an integer to itself. -/
def intTrace : Trace (SingleObj ℤ) ℤ where
  toFun _ := AddMonoidHom.id ℤ
  comp_comm f g := @mul_comm ℤ _ g f

/-- The formal direct sums of copies of the one object of the integers, with their morphisms,
are the matrices of integers: the composite of two morphisms is the product of matrices. -/
theorem intMatrix_comp {L M N : Mat_ (SingleObj ℤ)} (F : L ⟶ M) (G : M ⟶ N) (i : L.ι)
    (k : N.ι) :
    (show ℤ from (F ≫ G) i k) = ∑ j, (show ℤ from F i j) * (show ℤ from G j k) :=
  (Mat_.comp_apply F G i k).trans (Finset.sum_congr rfl fun j _ => @mul_comm ℤ _ (G j k) (F i j))

/-- On the matrices of integers the extension of the trace of the integers is the ordinary
trace of matrices, the sum of the diagonal entries. -/
theorem mat_intTrace (M : Mat_ (SingleObj ℤ)) (F : M ⟶ M) :
    intTrace.mat.toFun M F = Matrix.trace (Matrix.of fun i j : M.ι => (F i j : ℤ)) :=
  rfl

/-- **The traces on the matrices of integers**: every trace on the matrices of integers, with
values in any abelian group, is the ordinary trace of matrices times the value of the trace on
the one by one matrix `1`. -/
theorem trace_intMatrix (σ : Trace (Mat_ (SingleObj ℤ)) A) (M : Mat_ (SingleObj ℤ))
    (F : M ⟶ M) :
    σ.toFun M F = intTrace.mat.toFun M F •
      σ.toFun ((Mat_.embedding (SingleObj ℤ)).obj (SingleObj.star ℤ)) (𝟙 _) := by
  rw [σ.toFun_eq_sum_diag, mat_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : F i i = (show ℤ from F i i) • 𝟙 (M.X i) :=
    (mul_one (show ℤ from F i i)).symm
  conv_lhs => rw [h]
  rw [Functor.map_zsmul, map_zsmul, CategoryTheory.Functor.map_id]
  rfl

/-- Every element of an abelian group is the value on the one by one matrix `1` of a trace on
the matrices of integers. -/
theorem exists_trace_intMatrix (a : A) :
    ∃ σ : Trace (Mat_ (SingleObj ℤ)) A,
      σ.toFun ((Mat_.embedding (SingleObj ℤ)).obj (SingleObj.star ℤ)) (𝟙 _) = a :=
  ⟨PreadditiveTraceSanity.postcomp intTrace.mat (zmultiplesHom A a), by
    change zmultiplesHom A a (intTrace.mat.toFun _ (𝟙 _)) = a
    rw [← (Mat_.embedding (SingleObj ℤ)).map_id, mat_embedding]
    exact one_zsmul a⟩

/-- The formal sum of two copies of the one object of the integers. -/
abbrev intPlane : Mat_ (SingleObj ℤ) := ⟨Fin 2, fun _ => SingleObj.star ℤ⟩

/-- The formal sum with one copy of the one object of the integers. -/
abbrev intLine : Mat_ (SingleObj ℤ) := ⟨Fin 1, fun _ => SingleObj.star ℤ⟩

/-- The matrix with rows `1, 2` and `3, 4` has the extended trace `5`. -/
theorem mat_intTrace_example :
    intTrace.mat.toFun intPlane (fun i j => (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ) i j) = 5 := by
  exact (mat_intTrace intPlane _).trans
    (Matrix.trace_fin_two (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ))

/-- **The sum of all entries is not a trace**: no trace on the matrices of integers sends every
square matrix to the sum of all its entries.  The row `1, 0` and the column `0, 1` compose to
the zero one by one matrix in one order and to a matrix with a single entry `1` in the other. -/
theorem not_exists_trace_sum_entries :
    ¬ ∃ σ : Trace (Mat_ (SingleObj ℤ)) ℤ, ∀ (M : Mat_ (SingleObj ℤ)) (F : M ⟶ M),
      σ.toFun M F = ∑ i, ∑ j, (show ℤ from F i j) := by
  rintro ⟨σ, hσ⟩
  let r : intLine ⟶ intPlane := fun _ j => (![1, 0] : Fin 2 → ℤ) j
  let c : intPlane ⟶ intLine := fun i _ => (![0, 1] : Fin 2 → ℤ) i
  have h := σ.comp_comm r c
  simp only [hσ, intMatrix_comp, Fin.sum_univ_two, Fin.sum_univ_one] at h
  revert h
  decide

open scoped Classical in
/-- **The trace group of the matrices of integers** is isomorphic to the integers, by the
ordinary trace of matrices: up to multiples, the ordinary trace is the only trace on the
matrices of integers. -/
theorem exists_addEquiv_traceGroup_intMatrix :
    ∃ e : TraceGroup (Mat_ (SingleObj ℤ)) ≃+ ℤ, ∀ (M : Mat_ (SingleObj ℤ)) (F : M ⟶ M),
      e ((universalTrace (Mat_ (SingleObj ℤ))).toFun M F) = intTrace.mat.toFun M F := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_comp_universalTrace intTrace.mat
  let g : TraceGroup (Mat_ (SingleObj ℤ)) := (universalTrace (Mat_ (SingleObj ℤ))).toFun
    ((Mat_.embedding (SingleObj ℤ)).obj (SingleObj.star ℤ)) (𝟙 _)
  have hg : φ g = 1 := by
    rw [hφ, ← (Mat_.embedding (SingleObj ℤ)).map_id, mat_embedding]
    rfl
  have h1 : (zmultiplesHom _ g).comp φ = AddMonoidHom.id _ := by
    refine QuotientAddGroup.addMonoidHom_ext _ (DirectSum.addHom_ext fun M F => ?_)
    change zmultiplesHom _ g (φ ((universalTrace (Mat_ (SingleObj ℤ))).toFun M F)) =
      (universalTrace (Mat_ (SingleObj ℤ))).toFun M F
    rw [hφ, trace_intMatrix (universalTrace (Mat_ (SingleObj ℤ))) M F]
    rfl
  have h2 : φ.comp (zmultiplesHom _ g) = AddMonoidHom.id ℤ := by
    ext
    change φ ((1 : ℤ) • g) = 1
    rw [one_zsmul, hg]
  exact ⟨AddMonoidHom.toAddEquiv φ (zmultiplesHom _ g) h1 h2, hφ⟩

/-! ### Rational vector spaces -/

/-- For the trace of linear maps the Euler characteristic is Mathlib's, that of the complex of
vector spaces. -/
theorem eulerCharacteristic_rankTrace (K : Kom (FGModuleCat ℚ)) :
    rankTrace.eulerCharacteristic K = HomologicalComplex.eulerChar
      (((forget₂ (FGModuleCat ℚ) (ModuleCat ℚ)).mapHomologicalComplex _).obj K.obj) := by
  obtain ⟨a, b, hK⟩ := K.property
  rw [eulerCharacteristic_eq_sum rankTrace K hK,
    HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ (Finset.Icc a b),
    Int.cast_sum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [rankTrace_id, Int.cast_mul, Int.cast_natCast, Units.smul_def, zsmul_eq_mul]
    rfl
  · rw [GradedObject.finrankSupport_subset_iff]
    intro i hi
    have h := (forget₂ (FGModuleCat ℚ) (ModuleCat ℚ)).map_isZero (hK i (by
      rw [Finset.coe_Icc, Set.mem_Icc] at hi
      omega))
    exact @Module.finrank_zero_of_subsingleton ℚ _ _ _ _ _ (ModuleCat.isZero_iff_subsingleton.1 h)

/-- The plane in degree `0` mapping to the line in degree `1`, by any linear map, has the Euler
characteristic `2 - 1 = 1`. -/
theorem eulerCharacteristic_plane_line
    (f : FGModuleCat.of ℚ (Fin 2 → ℚ) ⟶ FGModuleCat.of ℚ ℚ) :
    rankTrace.eulerCharacteristic (Kom.double f 0) = 1 := by
  rw [eulerCharacteristic_double, rankTrace_id, rankTrace_id_line, Int.negOnePow_zero, one_smul]
  change ((Module.finrank ℚ (Fin 2 → ℚ) : ℕ) : ℚ) - 1 = 1
  rw [Module.finrank_fin_fun]
  norm_num

/-- The line in degree `n` has the Euler characteristic `(-1) ^ n`. -/
theorem eulerCharacteristic_line (n : ℤ) :
    rankTrace.eulerCharacteristic (Kom.single (FGModuleCat.of ℚ ℚ) n) =
      ((n.negOnePow : ℤ) : ℚ) := by
  rw [eulerCharacteristic_single, rankTrace_id_line]
  rcases Int.even_or_odd n with h | h
  · rw [Int.negOnePow_even n h, one_smul, Units.val_one, Int.cast_one]
  · rw [Int.negOnePow_odd n h, Units.neg_smul, one_smul, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one]

/-- The line in degree `1` has the Euler characteristic `-1`. -/
theorem eulerCharacteristic_line_one :
    rankTrace.eulerCharacteristic (Kom.single (FGModuleCat.of ℚ ℚ) 1) = -1 := by
  rw [eulerCharacteristic_line, Int.negOnePow_one]
  norm_num

/-- The line in degree `-1` has the Euler characteristic `-1`. -/
theorem eulerCharacteristic_line_neg_one :
    rankTrace.eulerCharacteristic (Kom.single (FGModuleCat.of ℚ ℚ) (-1)) = -1 := by
  rw [eulerCharacteristic_line, Int.negOnePow_neg, Int.negOnePow_one]
  norm_num

/-- **The degree matters**: the line in degree `0` is not homotopy equivalent to the line in
degree `1`, since their Euler characteristics `1` and `-1` differ. -/
theorem not_homotopyEquivalent_line :
    ¬ (Kom.single (FGModuleCat.of ℚ ℚ) 0).HomotopyEquivalent
      (Kom.single (FGModuleCat.of ℚ ℚ) 1) := by
  intro h
  have h2 := eulerCharacteristic_eq_of_homotopyEquivalent rankTrace h
  rw [eulerCharacteristic_line, eulerCharacteristic_line_one, Int.negOnePow_zero] at h2
  norm_num at h2

/-- For a complex of formal direct sums the trace is extended: the formal direct sum of the
plane and the line, placed in degree `1`, has the Euler characteristic `-3`. -/
theorem eulerCharacteristic_mat_example :
    rankTrace.mat.eulerCharacteristic (Kom.single
      (⟨Fin 2, ![FGModuleCat.of ℚ (Fin 2 → ℚ), FGModuleCat.of ℚ ℚ]⟩ : Mat_ (FGModuleCat ℚ)) 1) =
        -3 := by
  rw [eulerCharacteristic_single, mat_id, Fin.sum_univ_two, rankTrace_id, Int.negOnePow_one,
    Units.neg_smul, one_smul]
  change -(((Module.finrank ℚ (Fin 2 → ℚ) : ℕ) : ℚ) +
    rankTrace.toFun (FGModuleCat.of ℚ ℚ) (𝟙 (FGModuleCat.of ℚ ℚ))) = -3
  rw [Module.finrank_fin_fun, rankTrace_id_line]
  norm_num

/-- **A universal Euler characteristic**: with respect to the universal trace of the category
of the finite-dimensional rational vector spaces, the line in degree `1` has as its Euler
characteristic minus the class of the identity of the line in the trace group, and this class
is not zero. -/
theorem eulerCharacteristic_universalTrace_line :
    (universalTrace (FGModuleCat ℚ)).eulerCharacteristic (Kom.single (FGModuleCat.of ℚ ℚ) 1) =
        -(universalTrace (FGModuleCat ℚ)).toFun (FGModuleCat.of ℚ ℚ) (𝟙 _) ∧
      (universalTrace (FGModuleCat ℚ)).eulerCharacteristic
        (Kom.single (FGModuleCat.of ℚ ℚ) 1) ≠ 0 := by
  refine ⟨by rw [eulerCharacteristic_single, Int.negOnePow_one, Units.neg_smul, one_smul],
    fun h0 => ?_⟩
  obtain ⟨φ, hφ, -⟩ := existsUnique_comp_universalTrace rankTrace
  have h := eulerCharacteristic_eq_map_universalTrace rankTrace φ hφ
    (Kom.single (FGModuleCat.of ℚ ℚ) 1)
  rw [h0, map_zero, eulerCharacteristic_line_one] at h
  norm_num at h

end EulerCharacteristicSanity

end BarNatan
