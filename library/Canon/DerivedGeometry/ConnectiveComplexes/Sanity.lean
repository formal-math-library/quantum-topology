import Canon.DerivedGeometry.ConnectiveComplexes
import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.DerivedGeometry.DGCategory.Sanity
import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.SymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.TensorOfLines
import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.Truncation
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology

/-!
# Tests of the connective part of `Vect`

A complex free on one generator of degree `e`, with zero differential, is connective exactly when
`e` is not negative; in particular the unit is, and the shift of the ground ring into degree `-1`
is not.  A complex `k → k` with a term in a negative degree is connective exactly when it has no
homology.  Every complex has a truncation, and a connective complex has only null homotopic maps to
a complex with homology in negative degrees alone.  Tuples of connective complexes lie over their
sets of positions, and multilinear maps over their maps of positions.  In the tensor product of
complexes free on one generator each the degrees add up, and over a field of characteristic zero
the connective complexes are a symmetric monoidal subcategory of `Vect`.
-/

namespace DerivedGeometry.ConnectiveComplexesSanity

open CategoryTheory Simplicial Opposite

universe u

variable (k : Type u) [CommRing k]

/-- The complex `k[e]`: free on one generator of degree `e`. -/
noncomputable abbrev lineTuple (e : ℤ) : SemifreeTuple k :=
  ⟨groundSemifree k, InfinityCat.FinPtd.of 1,
    fun _ => SemifreeModule.free _ fun _ : PUnit.{u + 1} => e⟩

/-- The vertex of `Vect` given by `k[e]`. -/
noncomputable def line (e : ℤ) : (Vect k : SSet.{u + 1}) _⦋0⦌ :=
  ⟨tupleVertex (lineTuple k e), (tupleVertex_mem (lineTuple k e) rfl).1⟩

variable {k}

lemma d_line (e : ℤ) (x : ((lineTuple k e).obj 0).toDGModule.carrier) :
    ((lineTuple k e).obj 0).toDGModule.d x = 0 := by
  change SemifreeModule.extendD _ (fun _ => 0) x = 0
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i c =>
    rw [SemifreeModule.extendD_single, smul_zero, add_zero]
    exact Finsupp.single_zero i

/-- The homology of `k[e]` vanishes outside degree `e`. -/
theorem homologyVanishes_line {e i : ℤ} (h : i ≠ e) (a : Fin (lineTuple k e).index.card) :
    ((lineTuple k e).obj a).toDGModule.HomologyVanishes i := by
  rintro x ⟨hx, -⟩
  have hx0 : x = 0 := Finsupp.ext fun j =>
    eq_zero_of_mem_groundDeg k (n := i - e) (sub_ne_zero.2 h) (hx j)
  rw [hx0]
  exact zero_mem _

/-- The homology of `k[e]` does not vanish in degree `e`. -/
theorem not_homologyVanishes_line [Nontrivial k] (e : ℤ) :
    ¬ ((lineTuple k e).obj 0).toDGModule.HomologyVanishes e := by
  intro h
  let x : PUnit.{u + 1} →₀ k := Finsupp.single PUnit.unit 1
  have hx : (show ((lineTuple k e).obj 0).toDGModule.carrier from x) ∈
      ((lineTuple k e).obj 0).toDGModule.cycles e := by
    refine ⟨fun j => ?_, d_line e _⟩
    show x j ∈ groundDeg k (e - e)
    simp [groundDeg]
  obtain ⟨y, -, hy⟩ := h hx
  have h0 : (0 : PUnit.{u + 1} →₀ k) = x := (d_line e y).symm.trans hy
  simpa [x] using DFunLike.congr_fun h0 PUnit.unit

/-- A line in degree at least zero is connective. -/
theorem line_mem {e : ℤ} (he : 0 ≤ e) : line k e ∈ (connectiveVect k).obj (op ⦋0⦌) := by
  intro v a i hi
  exact homologyVanishes_line (by omega) a

/-- A line in negative degree is not connective. -/
theorem line_not_mem [Nontrivial k] {e : ℤ} (he : e < 0) :
    line k e ∉ (connectiveVect k).obj (op ⦋0⦌) := by
  intro h
  exact not_homologyVanishes_line e (h (𝟙 _) (⟨0, Nat.one_pos⟩ : Fin 1) e he)

/-- The unit is connective. -/
theorem unit_mem : line k 0 ∈ (connectiveVect k).obj (op ⦋0⦌) :=
  line_mem le_rfl

/-- The shift of the ground ring to degree `-1` is not connective. -/
theorem shift_not_mem [Nontrivial k] : line k (-1) ∉ (connectiveVect k).obj (op ⦋0⦌) :=
  line_not_mem (by norm_num)

/-! ### Complexes with two terms -/

/-- Of two generators the second has `a` times the first as differential. -/
noncomputable def twoTermDifferential (a : k) (i : ULift.{u} Bool) : ULift.{u} Bool →₀ k :=
  if i.down then Finsupp.single ⟨false⟩ a else 0

lemma twist_ground (c : k) : Twist.twist (groundAlgebra k).obj c = c :=
  (Twist.twist_apply (n := 0) (show c ∈ groundDeg k 0 by simp [groundDeg])).trans (by simp)

lemma extendD_twoTerm (a : k) (x : ULift.{u} Bool →₀ k) :
    SemifreeModule.extendD (groundAlgebra k).obj (twoTermDifferential a) x =
      Finsupp.single ⟨false⟩ (x ⟨true⟩ * a) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, ← Finsupp.single_add, Finsupp.add_apply, add_mul]
  | single i c =>
    rw [SemifreeModule.extendD_single, show (groundAlgebra k).obj.d c = 0 from rfl,
      Finsupp.single_zero, zero_add, twist_ground]
    obtain ⟨_ | _⟩ := i
    · rw [Finsupp.single_apply, if_neg (by simp), zero_mul, Finsupp.single_zero]
      exact smul_zero c
    · rw [Finsupp.single_eq_same]
      exact Finsupp.smul_single' _ _ _

/-- The complex `k → k` in degrees `n + 1` and `n` with multiplication by `a` as differential. -/
noncomputable def twoTerm (n : ℤ) (a : k) : SemifreeModule (groundAlgebra k).obj where
  basis := ULift.{u} Bool
  degree i := n + i.down.toNat
  rank i := i.down.toNat
  differential := twoTermDifferential a
  differential_mem := by
    rintro ⟨_ | _⟩ j
    · exact zero_mem _
    · change (Finsupp.single (⟨false⟩ : ULift.{u} Bool) a) j ∈ groundDeg k _
      classical
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        simp [groundDeg]
      · exact zero_mem _
  rank_lt := by
    rintro ⟨_ | _⟩ j h
    · exact (h rfl).elim
    · obtain rfl := (Finsupp.single_apply_ne_zero.1 h).1
      exact Nat.one_pos
  differential_sq i := (extendD_twoTerm a _).trans (by
    rw [show twoTermDifferential a i ⟨true⟩ = 0 by
      obtain ⟨_ | _⟩ := i <;> simp [twoTermDifferential], zero_mul, Finsupp.single_zero])

lemma mem_groundDeg_iff {m : ℤ} {c : k} : c ∈ groundDeg k m ↔ (m ≠ 0 → c = 0) := by
  by_cases h : m = 0 <;> simp [groundDeg, h]

lemma mem_deg_twoTerm {n i : ℤ} {a : k} {x : ULift.{u} Bool →₀ k} :
    x ∈ (twoTerm n a).toDGModule.deg i ↔
      (i ≠ n → x ⟨false⟩ = 0) ∧ (i ≠ n + 1 → x ⟨true⟩ = 0) := by
  have h : x ∈ (twoTerm n a).toDGModule.deg i ↔
      ∀ j : ULift.{u} Bool, x j ∈ groundDeg k (i - (n + j.down.toNat)) := Iff.rfl
  simp only [h, mem_groundDeg_iff, ULift.forall, Bool.forall_bool]
  simp [sub_ne_zero]

/-- The homology of the complex `k → k` is made of the elements killed by `a`, above, and of the
quotient by `a`, below. -/
theorem homologyVanishes_twoTerm_iff (n i : ℤ) (a : k) :
    (twoTerm n a).toDGModule.HomologyVanishes i ↔
      (i = n → IsUnit a) ∧ (i = n + 1 → ∀ c, c * a = 0 → c = 0) := by
  have hd : ∀ x : ULift.{u} Bool →₀ k, (twoTerm n a).toDGModule.d x =
      (Finsupp.single ⟨false⟩ (x ⟨true⟩ * a) : ULift.{u} Bool →₀ k) := extendD_twoTerm a
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ x ⟨hx, hx₀⟩ => ?_⟩
  · rintro rfl
    obtain ⟨y, -, hy⟩ := h (x := (Finsupp.single ⟨false⟩ 1 : ULift.{u} Bool →₀ k))
      ⟨mem_deg_twoTerm.2 (by simp), (hd _).trans (by simp; rfl)⟩
    have h' : (Finsupp.single ⟨false⟩ ((show ULift.{u} Bool →₀ k from y) ⟨true⟩ * a) :
      ULift.{u} Bool →₀ k) = Finsupp.single ⟨false⟩ 1 := (hd y).symm.trans hy
    exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (Finsupp.single_injective _ h'))
  · rintro rfl c hc
    obtain ⟨y, -, hy⟩ := h (x := (Finsupp.single ⟨true⟩ c : ULift.{u} Bool →₀ k))
      ⟨mem_deg_twoTerm.2 (by simp), (hd _).trans (by simp [hc]; rfl)⟩
    have h' : (Finsupp.single ⟨false⟩ ((show ULift.{u} Bool →₀ k from y) ⟨true⟩ * a) :
      ULift.{u} Bool →₀ k) = Finsupp.single ⟨true⟩ c := (hd y).symm.trans hy
    simpa using (DFunLike.congr_fun h' ⟨true⟩).symm
  · replace hx := mem_deg_twoTerm.1 hx
    replace hx₀ : (show ULift.{u} Bool →₀ k from x) ⟨true⟩ * a = 0 :=
      (Finsupp.single_eq_zero (a := (⟨false⟩ : ULift.{u} Bool))).1 ((hd x).symm.trans hx₀)
    by_cases hi : i = n
    · obtain ⟨b, hb⟩ := (h₁ hi).dvd (a := (show ULift.{u} Bool →₀ k from x) ⟨false⟩)
      refine ⟨(Finsupp.single ⟨true⟩ b : ULift.{u} Bool →₀ k), mem_deg_twoTerm.2 (by simp [hi]),
        (hd _).trans (Finsupp.ext fun j => ?_)⟩
      obtain ⟨_ | _⟩ := j
      · simp [hb, mul_comm]
      · simp [hx.2 (by omega)]
    · have h0 : x = (0 : ULift.{u} Bool →₀ k) := Finsupp.ext fun j => by
        obtain ⟨_ | _⟩ := j
        · exact hx.1 hi
        · by_cases hi' : i = n + 1
          · exact h₂ hi' _ hx₀
          · exact hx.2 hi'
      rw [h0]
      exact zero_mem _

/-- The lower homology of the complex `k → k` is the quotient by `a`. -/
theorem nonempty_homology_twoTerm_equiv (n : ℤ) (a : k) :
    Nonempty ((twoTerm n a).toDGModule.homology n ≃+ k ⧸ Ideal.span {a}) := by
  have hd : ∀ x : ULift.{u} Bool →₀ k, (twoTerm n a).toDGModule.d x =
      (Finsupp.single ⟨false⟩ (x ⟨true⟩ * a) : ULift.{u} Bool →₀ k) := extendD_twoTerm a
  let f : (twoTerm n a).toDGModule.cycles n →+ k ⧸ Ideal.span {a} :=
    ((Ideal.Quotient.mk (Ideal.span {a})).toAddMonoidHom.comp
      (Finsupp.applyAddHom (⟨false⟩ : ULift.{u} Bool) : (ULift.{u} Bool →₀ k) →+ k)).comp
        ((twoTerm n a).toDGModule.cycles n).subtype
  have hf : Function.Surjective f := fun c => by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨⟨(Finsupp.single ⟨false⟩ c : ULift.{u} Bool →₀ k), mem_deg_twoTerm.2 (by simp),
      (hd _).trans (by simp; rfl)⟩, congrArg _ Finsupp.single_eq_same⟩
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq ?_).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)⟩
  ext ⟨x, hx, hx₀⟩
  have hx' := mem_deg_twoTerm.1 hx
  rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, show f ⟨x, hx, hx₀⟩ =
    Ideal.Quotient.mk _ ((show ULift.{u} Bool →₀ k from x) ⟨false⟩) from rfl,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y, -, hy⟩
    have h : (Finsupp.single ⟨false⟩ ((show ULift.{u} Bool →₀ k from y) ⟨true⟩ * a) :
      ULift.{u} Bool →₀ k) = x := (hd y).symm.trans hy
    exact ⟨_, Finsupp.single_eq_same.symm.trans (DFunLike.congr_fun h ⟨false⟩)⟩
  · rintro ⟨b, hb⟩
    refine ⟨(Finsupp.single ⟨true⟩ b : ULift.{u} Bool →₀ k), mem_deg_twoTerm.2 (by simp),
      (hd _).trans (Finsupp.ext fun j => ?_)⟩
    obtain ⟨_ | _⟩ := j
    · simp [hb]
    · simp [hx'.2 (by omega)]

/-- The complex `k → k` that has its lower term in a negative degree is connective exactly when it
has no homology, so when `a` is a unit. -/
theorem twoTerm_mem_iff (n : ℤ) (a : k) :
    (moduleObject (groundSemifree k) (twoTerm n a)).1 ∈ (connectiveVect k).obj (op ⦋0⦌) ↔
      0 ≤ n ∨ IsUnit a := by
  refine (InfinityCat.vertex_mem_fullSubcomplex_iff _).trans ⟨fun h => ?_, fun h _ i hi => ?_⟩
  · refine (le_or_gt 0 n).imp_right fun hn => ?_
    exact ((homologyVanishes_twoTerm_iff n n a).1 (h (⟨0, Nat.one_pos⟩ : Fin 1) n hn)).1 rfl
  · refine (homologyVanishes_twoTerm_iff n i a).2 ⟨fun h' => h.resolve_left (by omega),
      fun h' c hc => ?_⟩
    exact (h.resolve_left (by omega)).mul_left_eq_zero.1 hc

/-- A retract of a connective complex in the homotopy category is connective; in particular a
complex equivalent to a connective one is. -/
theorem mem_of_retract [Algebra ℚ k]
    {x y : (InfinityCat.underlying (vectProj k) : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (SSet.hoObj x) (SSet.hoObj y)) (hy : y.1 ∈ (connectiveVect k).obj (op ⦋0⦌)) :
    x.1 ∈ (connectiveVect k).obj (op ⦋0⦌) := by
  refine (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 fun a i hi => ?_
  exact forall_tupleOf_of_retract r (fun M => M.HomologyVanishes i)
    (fun g h hgh hN => hN.of_maps g h hgh)
    (fun a => (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hy a i hi) a

/-- **Truncation.**  Every complex has a map from a connective complex through which every map
from a connective complex factors, uniquely up to homotopy. -/
theorem exists_truncation [Algebra ℚ k]
    (x : (InfinityCat.underlying (vectProj k) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (y : (InfinityCat.underlying (vectProj k) : SSet.{u + 1}) _⦋0⦌)
      (e : SSet.hoObj y ⟶ SSet.hoObj x), y.1 ∈ (connectiveVect k).obj (op ⦋0⦌) ∧
        ∀ z : (InfinityCat.underlying (vectProj k) : SSet.{u + 1}) _⦋0⦌,
          z.1 ∈ (connectiveVect k).obj (op ⦋0⦌) →
            Function.Bijective fun a : SSet.hoObj z ⟶ SSet.hoObj y => a ≫ e :=
  exists_truncation_vect x

open DGModule in
/-- **Orthogonality.**  Any two maps from a connective complex to a complex that has homology in
negative degrees alone are homotopic. -/
theorem subsingleton_hom [Algebra ℚ k]
    {x y : (InfinityCat.underlying (vectProj k) : SSet.{u + 1}) _⦋0⦌}
    (hx : x.1 ∈ (connectiveVect k).obj (op ⦋0⦌))
    (hy : ∀ a, ∀ i, 0 ≤ i → ((tupleOf y.1.1).obj a).toDGModule.HomologyVanishes i) :
    Subsingleton (SSet.hoObj x ⟶ SSet.hoObj y) := by
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject (R := groundSemifree k) x
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject (R := groundSemifree k) y
  have hA := IsSemifree.deg_eq_bot (groundSemifree k).2
  let N := M.toDGModule.connectiveCover 0 hA
  have hN (i : ℤ) : N.HomologyVanishes i := (lt_or_ge i 0).elim
    (homologyVanishes_connectiveCover hA) fun hi =>
      (hy (⟨0, Nat.one_pos⟩ : Fin 1) i hi).connectiveCover hA
  have h₀ := P.homComp_bijective (isQuasiIsoMap_of_homology (0 : homCycles N N 0)
    (fun n y hy => ⟨0, zero_mem _, by simpa using hN n hy⟩) fun n x hx _ => hN n hx) 0
  have h₁ := SemifreeModule.homComp_connectiveCoverι_bijective (M := M.toDGModule) hA
    (moduleObject_mem_connectiveVect_iff.1 hx) le_rfl
  refine ⟨fun f g => ?_⟩
  obtain ⟨f, rfl⟩ := exists_homMk_chainMapEdge f
  obtain ⟨g, rfl⟩ := exists_homMk_chainMapEdge g
  obtain ⟨f', hf⟩ := h₁.2 (homClass f)
  obtain ⟨g', hg⟩ := h₁.2 (homClass g)
  refine homMk_chainMapEdge_eq_iff.2 (hf.symm.trans (Eq.trans (congrArg _ (h₀.1 ?_)) hg))
  rw [show homClass (0 : homCycles N N 0) = 0 from rfl, map_zero]
  rfl

/-! ### The map to pointed finite sets -/

/-- Every tuple of connective complexes is an object of the connective part, over its set of
positions. -/
theorem exists_connective_tuple (n : ℕ) (M : Fin n → SemifreeModule (groundAlgebra k).obj)
    (hM : ∀ a, ∀ i < 0, (M a).toDGModule.HomologyVanishes i) :
    ∃ x : (connectiveVect k : SSet.{u + 1}) _⦋0⦌,
      tupleOf x.1.1 = ⟨groundSemifree k, InfinityCat.FinPtd.of n, M⟩ ∧
        (connectiveVectProj k).app _ x = InfinityCat.NFin.pt n := by
  obtain ⟨x, hx, hn⟩ := DGCategorySanity.exists_tuple n M
  refine ⟨⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ?_⟩, hx, hn⟩
  change ∀ a, ∀ i : ℤ, i < 0 → ((tupleOf x.1).obj a).toDGModule.HomologyVanishes i
  rw [show tupleOf x.1 = _ from hx]
  exact hM

/-- A connective line lies over the pointed set with one point beside the base point. -/
theorem proj_line {e : ℤ} (he : 0 ≤ e) :
    (connectiveVectProj k).app _
      (⟨line k e, line_mem he⟩ : (connectiveVect k : SSet.{u + 1}) _⦋0⦌) =
        InfinityCat.NFin.pt 1 := by
  obtain ⟨f, hf⟩ := (tupleVertex_mem (lineTuple k e) rfl).2
  exact hf.symm.trans (by simp [Subsingleton.elim f (𝟙 _)])

/-- A multilinear map of complexes from one tuple of connective complexes to another is a map of
the connective part, over its map of positions. -/
theorem exists_connective_edge {X Y : SemifreeOperators (groundSemifree k).1} (F : X ⟶ Y)
    (hX : ∀ a, ∀ i < 0, (X.obj a).toDGModule.HomologyVanishes i)
    (hY : ∀ a, ∀ i < 0, (Y.obj a).toDGModule.HomologyVanishes i) :
    ∃ e : (connectiveVect k : SSet.{u + 1}) _⦋1⦌, e.1 = (strictEdge (groundSemifree k) F).edge ∧
      (connectiveVectProj k).app (op ⦋1⦌) e =
        ComposableArrows.mk₁ ((SemifreeOperators.toFinPtd (groundSemifree k).1).map F) :=
  ⟨⟨_, InfinityCat.mem_fullSubcomplex_of_edge (strictEdge (groundSemifree k) F) hX hY⟩, rfl,
    modProj_strictEdge F⟩

/-- The tensor product of the connective complexes `k[e 1], …, k[e n]` is `k[e 1 + … + e n]`; for
`n = 0` this says that `k` is the unit. -/
theorem isTensorOf_line [Algebra ℚ k] {n : ℕ} (e : Fin n → ℤ) (he : ∀ a, 0 ≤ e a) :
    InfinityCat.IsTensorOf (connectiveVectProj k)
      (fun a => (⟨line k (e a), line_mem (he a)⟩ : (connectiveVect k : SSet.{u + 1}) _⦋0⦌))
      ⟨line k (∑ a, e a), line_mem (Finset.sum_nonneg fun a _ => he a)⟩ :=
  isTensorOf_connectiveVect (fun _ => rfl) rfl

/-- Over a field of characteristic zero connective complexes are closed under the tensor product:
they form a symmetric monoidal infinity-category, and the inclusion in `Vect` is symmetric
monoidal. -/
theorem isSymmetricMonoidal_and_isSymMonFunctor (K : Type u) [Field K] [CharZero K] :
    InfinityCat.IsSymmetricMonoidal (connectiveVectProj K) ∧
      InfinityCat.IsSymMonFunctor (connectiveVectProj K) (vectProj K) (connectiveVect K).ι :=
  ⟨isSymmetricMonoidal_connectiveVectProj K, isSymMonFunctor_connectiveVect_ι K⟩

end DerivedGeometry.ConnectiveComplexesSanity
