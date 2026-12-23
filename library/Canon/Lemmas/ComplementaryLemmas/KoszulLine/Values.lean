/-
Values of the functors of Koszul duality for a polynomial algebra in one variable.
-/
import Canon.Lemmas.ComplementaryLemmas.KoszulLine.Adjunction

/-!
# Values of the functors of Koszul duality

## Main definitions

All names are in `ComplementaryLemmas.KoszulLine`.

* `tensorAugSelfIso`, `tensorAugAugIso`: the tensor product with `k` takes `k[x]` to `k` and `k` to
  the free `Λ`-module on a generator of degree `-1`.
* `homAugAugIso`, `homAugExteriorIso`: its right adjoint takes them back.
* `homAugTensorAugIso`: the right adjoint recovers the modules whose degrees are bounded above.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.KoszulLine

variable {k : Type u} [Field k]

attribute [local instance] scalarModule

theorem eq_zero_of_x_mul {a : (polynomialAlgebra k).carrier} (h : x k * a = 0) : a = 0 :=
  (mul_eq_zero (M₀ := AddMonoidAlgebra k ℕ)).1 h |>.resolve_left fun h =>
    one_ne_zero ((AddMonoidAlgebra.single_eq_zero (r := (1 : k))).1 h)

theorem eq_single {a : AddMonoidAlgebra k ℕ} {i : ℕ} (ha : ∀ j ≠ i, a.coeff j = 0) :
    a = AddMonoidAlgebra.single i (a.coeff i) := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [ha j h, h.symm]

/-- A homogeneous polynomial is a constant up to a multiple of `x`. -/
theorem exists_eq_add_x_mul {n : ℤ} {a : (polynomialAlgebra k).carrier}
    (ha : a ∈ (polynomialAlgebra k).deg n) : ∃ c ∈ DGModule.zeroDeg k n,
      ∃ b ∈ (polynomialAlgebra k).deg (n + 1 + 1), a = algebraMap k _ c + x k * b := by
  have h₀ (j : ℕ) (hj : -2 * (j : ℤ) ≠ n) : AddMonoidAlgebra.coeff a j = 0 := by
    by_contra h
    exact hj (ha j (Finsupp.mem_support_iff.2 h))
  by_cases h : ∃ i : ℕ, -2 * (i : ℤ) = n
  · obtain ⟨i, rfl⟩ := h
    have hi := eq_single (a := a) (i := i) fun j hj => h₀ j (by omega)
    cases i with
    | zero =>
      refine ⟨AddMonoidAlgebra.coeff a 0, DGModule.mem_zeroDeg_zero k _, 0, zero_mem _, hi.trans ?_⟩
      rw [mul_zero, add_zero]
      rfl
    | succ i =>
      refine ⟨0, zero_mem _, AddMonoidAlgebra.single i (AddMonoidAlgebra.coeff a (i + 1)), ?_,
        hi.trans ?_⟩
      · rw [show -2 * ((i + 1 : ℕ) : ℤ) + 1 + 1 = -2 * i by push_cast; ring]
        exact AddMonoidAlgebra.single_mem_gradeBy _ _ _
      · rw [map_zero, zero_add]
        refine Eq.trans ?_ (AddMonoidAlgebra.single_mul_single _ _ _ _).symm
        rw [one_mul, add_comm]
  · refine ⟨0, zero_mem _, 0, zero_mem _, ?_⟩
    rw [map_zero, mul_zero, add_zero]
    exact AddMonoidAlgebra.ext (Finsupp.ext fun j => h₀ j fun hj => h ⟨j, hj⟩)

theorem algebraMap_mem_of_mem_zeroDeg {n : ℤ} {c : k} (hc : c ∈ DGModule.zeroDeg k n) :
    algebraMap k _ c ∈ (polynomialAlgebra k).deg n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact SetLike.algebraMap_mem_graded (polynomialAlgebra k).deg c
  · rw [DGModule.eq_zero_of_mem_zeroDeg k hn hc, map_zero]
    exact zero_mem _

variable (k)

/-- The field `k` maps to the tensor product of `k[x]` with `k`. -/
def augToTensorSelf : augΛ k ⟶ tensorObj (DGModule.self (polynomialAlgebra k)) :=
  let φ : (augΛ k).carrier →+ (tensorObj (DGModule.self (polynomialAlgebra k))).carrier :=
    (AddMonoidHom.inl _ _).comp (algebraMap k (polynomialAlgebra k).carrier).toAddMonoidHom
  { toLinearMap :=
      { φ with
        map_smul' := map_smul_of_y φ
          (fun c n => Prod.ext ((map_mul (algebraMap k (polynomialAlgebra k).carrier) c n).trans
              (fstPart_smul c (φ n)).symm)
            ((smul_zero _).symm.trans (sndPart_smul c (φ n)).symm))
          fun n => Prod.ext (((congrArg _ (zero_mul (M₀ := k) n)).trans (map_zero _)).trans
              (fstPart_y_smul (φ n)).symm) (sndPart_y_smul (φ n)).symm }
    map_mem := fun hc => ⟨algebraMap_mem_of_mem_zeroDeg hc, zero_mem _⟩
    map_d := fun _ => (map_zero φ).trans (Prod.ext
      ((congrArg (0 + ·) (smul_zero (x k))).trans (add_zero _)).symm
      ((congrArg Neg.neg (map_zero (DGModule.self (polynomialAlgebra k)).d)).trans neg_zero).symm) }

theorem quasiIsomorphisms_augToTensorSelf :
    DGModule.quasiIsomorphisms _ (augToTensorSelf k) := by
  refine fun n => ⟨?_, ?_⟩
  · rintro ⟨(a : (polynomialAlgebra k).carrier), (b : (polynomialAlgebra k).carrier)⟩ ⟨⟨ha, hb⟩, h⟩
    obtain ⟨c, hc, a', ha', rfl⟩ := exists_eq_add_x_mul ha
    obtain rfl : b = 0 := eq_zero_of_x_mul ((zero_add _).symm.trans (congrArg Prod.fst h))
    refine ⟨c, ⟨hc, rfl⟩, (0, -a'), ⟨zero_mem _, Submodule.neg_mem _ ha'⟩, Prod.ext ?_ ?_⟩
    · change 0 + x k * -a' = algebraMap k _ c - (algebraMap k _ c + x k * a')
      rw [mul_neg]
      abel
    · exact ((congrArg Neg.neg (map_zero (DGModule.self (polynomialAlgebra k)).d)).trans
        neg_zero).trans (sub_zero _).symm
  · rintro c - ⟨⟨u, (v : (polynomialAlgebra k).carrier)⟩, -, h⟩
    let ε := AddMonoidAlgebra.lift k k ℕ (powersHom k 0)
    have hx : ε (x k) = 0 :=
      (AddMonoidAlgebra.lift_single _ _ _).trans ((one_smul k _).trans (pow_one 0))
    have h' : 0 + x k * v = algebraMap k _ c := congrArg Prod.fst h
    have hc : c = (0 : k) := by
      refine (ε.commutes c).symm.trans ((congrArg ε h').symm.trans ?_)
      rw [zero_add]
      exact (map_mul ε _ _).trans ((congrArg (· * _) hx).trans (zero_mul _))
    exact ⟨0, zero_mem _, hc.symm⟩

variable {k} in
theorem x_smul_augS (b : (augS k).carrier) : x k • b = 0 := by
  have h : AddMonoidAlgebra.lift k k ℕ (powersHom k 0) (x k) = 0 :=
    (AddMonoidAlgebra.lift_single _ _ _).trans ((one_smul k _).trans (pow_one 0))
  exact (congrArg (fun c : k => c * (show k from b)) h).trans (zero_mul _)

variable {k} in
theorem smul_augS (c : k) (b : (augS k).carrier) : c • b = (c * show k from b : k) :=
  congrArg (fun c : k => c * (show k from b))
    ((AddMonoidAlgebra.lift k k ℕ (powersHom k 0)).commutes c)

/-- The free `Λ`-module on a generator of degree `-1`. -/
abbrev shiftedExterior : DGModule (exteriorAlgebra k) :=
  (SemifreeModule.free (exteriorAlgebra k) fun _ : PUnit.{u + 1} => -1).toDGModule

variable {k} in
theorem d_shiftedExterior (z : (shiftedExterior k).carrier) : (shiftedExterior k).d z = 0 := by
  have h : SemifreeModule.extendD (exteriorAlgebra k)
      (fun _ : PUnit.{u + 1} => (0 : PUnit.{u + 1} →₀ (exteriorAlgebra k).carrier)) = 0 := by
    refine Finsupp.addHom_ext fun i c => ?_
    rw [SemifreeModule.extendD_single, smul_zero, add_zero]
    exact Finsupp.single_zero i
  exact DFunLike.congr_fun h z

variable {k} in
theorem d_tensorObj_augS (q : (tensorObj (augS k)).carrier) : (tensorObj (augS k)).d q = 0 :=
  Prod.ext ((congrArg (0 + ·) (x_smul_augS (sndPart (augS k) q))).trans (add_zero _)) neg_zero

/-- The element `b + y a` of `Λ` for the element `a + ε b` of `k ⊕ ε k`. -/
def exteriorPart : (tensorObj (augS k)).carrier →+ DualNumber k :=
  AddMonoidHom.mk' (fun q => (sndPart (augS k) q, fstPart (augS k) q)) fun _ _ => rfl

variable {k} in
theorem exteriorPart_smul (c : k) (q : (tensorObj (augS k)).carrier) :
    exteriorPart k (c • q) = algebraMap k (DualNumber k) c * exteriorPart k q := by
  rw [← Algebra.smul_def]
  exact TrivSqZeroExt.ext ((sndPart_smul c q).trans (smul_augS c _))
    ((fstPart_smul c q).trans (smul_augS c _))

variable {k} in
theorem exteriorPart_y_smul (q : (tensorObj (augS k)).carrier) :
    exteriorPart k (y k • q) = TrivSqZeroExt.inr 1 * exteriorPart k q := by
  refine TrivSqZeroExt.ext ((sndPart_y_smul q).trans ?_) ((fstPart_y_smul q).trans ?_)
  · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, zero_mul]
    rfl
  · rw [DualNumber.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, zero_mul, one_mul,
      zero_add]
    rfl

variable {k} in
theorem exteriorPart_mem {n : ℤ} {q : (tensorObj (augS k)).carrier}
    (hq : q ∈ (tensorObj (augS k)).deg n) : exteriorPart k q ∈ exteriorDegree k (n + 1) :=
  ⟨fun h => DGModule.eq_zero_of_mem_zeroDeg k h hq.2, fun h =>
    DGModule.eq_zero_of_mem_zeroDeg k (fun hn => h (by rw [hn, zero_add])) hq.1⟩

/-- The tensor product of `k` with `k` is the free `Λ`-module on a generator of degree `-1`. -/
def tensorAugToExterior : tensorObj (augS k) ⟶ shiftedExterior k :=
  let φ : (tensorObj (augS k)).carrier →+ (shiftedExterior k).carrier :=
    (Finsupp.singleAddHom PUnit.unit).comp (exteriorPart k)
  { toLinearMap :=
      { φ with
        map_smul' := map_smul_of_y φ
          (fun c q => (congrArg (Finsupp.single PUnit.unit) (exteriorPart_smul c q)).trans
            (Finsupp.smul_single (M := (exteriorAlgebra k).carrier)
              (algebraMap k (exteriorAlgebra k).carrier c) PUnit.unit (exteriorPart k q)).symm)
          fun q => (congrArg (Finsupp.single PUnit.unit) (exteriorPart_y_smul q)).trans
            (Finsupp.smul_single (M := (exteriorAlgebra k).carrier) (y k) PUnit.unit
              (exteriorPart k q)).symm }
    map_mem := fun {n _} hq => (SemifreeModule.free (exteriorAlgebra k) _).single_mem
      (exteriorPart_mem hq) (add_neg_cancel_right n 1)
    map_d := fun q => ((congrArg φ (d_tensorObj_augS q)).trans (map_zero φ)).trans
      (d_shiftedExterior (φ q)).symm }

variable {k} in
theorem mem_zeroDeg {n : ℤ} {c : k} (h : n ≠ 0 → c = 0) : c ∈ DGModule.zeroDeg k n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact DGModule.mem_zeroDeg_zero k c
  · rw [h hn]
    exact zero_mem _

theorem quasiIsomorphisms_tensorAugToExterior :
    DGModule.quasiIsomorphisms _ (tensorAugToExterior k) := by
  have h (z : PUnit.{u + 1} →₀ DualNumber k) : z = Finsupp.single PUnit.unit (z PUnit.unit) :=
    Finsupp.ext fun _ => Finsupp.single_eq_same.symm
  have hsurj (z : PUnit.{u + 1} →₀ DualNumber k) : (tensorAugToExterior k).toLinearMap
      ((z PUnit.unit).snd, (z PUnit.unit).fst) = z := (h z).symm
  refine DGModule.quasiIsomorphisms_of_bijective ⟨fun q q' h => ?_, fun z => ⟨_, hsurj z⟩⟩
    fun n z hz => ⟨_, ⟨mem_zeroDeg (k := k) fun hn => (hz PUnit.unit).2 fun h => hn ?_,
      mem_zeroDeg (k := k) fun hn => (hz PUnit.unit).1 fun h => hn ?_⟩, hsurj z⟩
  · have h' : exteriorPart k q = exteriorPart k q' := Finsupp.single_injective PUnit.unit h
    exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
  · have h : n - -1 = 1 := h
    omega
  · have h : n - -1 = 0 := h
    omega

variable {k} in
/-- On modules whose degrees are bounded above, all homogeneous power series are polynomials. -/
theorem quasiIsomorphisms_polynomialInclusion_of_bounded {N : DGModule (exteriorAlgebra k)} {b : ℤ}
    (hN : ∀ n, b < n → ∀ m ∈ N.deg n, m = 0) :
    DGModule.quasiIsomorphisms _ (polynomialInclusion.app N) := by
  have h {n : ℤ} {f : ℕ → N.carrier} (hf : f ∈ seriesDegree N False n) :
      f ∈ seriesDegree N True n :=
    ⟨hf.1, fun _ => ⟨(b + 1 - n).toNat, fun i hi => hN _ (by omega) _ (hf.1 i)⟩⟩
  have h' : seriesCarrier N False ≤ seriesCarrier N True :=
    iSup_le fun n f hf => mem_seriesCarrier (h hf)
  exact DGModule.quasiIsomorphisms_of_bijective
    ⟨fun f g hfg => Subtype.ext (congrArg (fun f : seriesCarrier N False => f.1) hfg),
      fun f => ⟨⟨f.1, h' f.2⟩, rfl⟩⟩
    fun n f hf => ⟨⟨f.1, h' f.2⟩, h hf, rfl⟩

variable {k} in
/-- A `k[x]`-module whose degrees are bounded above is obtained back from its tensor product with
`k`. -/
def homAugTensorAugIso {M : DGModule (polynomialAlgebra k)} {b : ℤ}
    (hM : ∀ n, b < n → ∀ m ∈ M.deg n, m = 0) :
    (homAug k).obj ((tensorAug k).obj ((DGModule.quasiIsomorphisms _).Q.obj M)) ≅
      (DGModule.quasiIsomorphisms _).Q.obj M :=
  (Localization.Construction.wIso _ (quasiIsomorphisms_polynomialInclusion_of_bounded
    (N := tensorObj M) (b := b) fun n hn m hm =>
      Prod.ext (hM n hn _ hm.1) (hM (n + 1) (by omega) _ hm.2))).symm ≪≫
    Localization.Construction.wIso _ quasiIsomorphisms_evaluation

/-- The tensor product of `k[x]` with `k` is `k`. -/
def tensorAugSelfIso :
    (tensorAug k).obj ((DGModule.quasiIsomorphisms _).Q.obj (DGModule.self (polynomialAlgebra k))) ≅
      (DGModule.quasiIsomorphisms _).Q.obj (augΛ k) :=
  (Localization.Construction.wIso _ (quasiIsomorphisms_augToTensorSelf k)).symm

/-- The tensor product of `k` with `k` is the free `Λ`-module on a generator of degree `-1`. -/
def tensorAugAugIso :
    (tensorAug k).obj ((DGModule.quasiIsomorphisms _).Q.obj (augS k)) ≅
      (DGModule.quasiIsomorphisms _).Q.obj (shiftedExterior k) :=
  Localization.Construction.wIso _ (quasiIsomorphisms_tensorAugToExterior k)

/-- The right adjoint takes `k` to `k[x]`. -/
def homAugAugIso :
    (homAug k).obj ((DGModule.quasiIsomorphisms _).Q.obj (augΛ k)) ≅
      (DGModule.quasiIsomorphisms _).Q.obj (DGModule.self (polynomialAlgebra k)) :=
  (homAug k).mapIso (tensorAugSelfIso k).symm ≪≫ homAugTensorAugIso (b := 0) fun n hn a ha =>
    AddMonoidAlgebra.ext (Finsupp.ext fun j => by
      by_contra h
      have : -2 * (j : ℤ) = n := ha j (Finsupp.mem_support_iff.2 h)
      omega)

/-- The right adjoint takes the free `Λ`-module on a generator of degree `-1` to `k`. -/
def homAugExteriorIso :
    (homAug k).obj ((DGModule.quasiIsomorphisms _).Q.obj (shiftedExterior k)) ≅
      (DGModule.quasiIsomorphisms _).Q.obj (augS k) :=
  (homAug k).mapIso (tensorAugAugIso k).symm ≪≫ homAugTensorAugIso (b := 0) fun _ hn _ ha =>
    DGModule.eq_zero_of_mem_zeroDeg k hn.ne' ha

end ComplementaryLemmas.KoszulLine
