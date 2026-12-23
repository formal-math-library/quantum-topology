import Canon.Lemmas.DerivedGeometry.ClosedSupport.OpenTestPoint
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso

/-!
# Torsion is stable under base change

A semifree module is torsion at `f` exactly when its base change to `R[t, e]`, `d e = f t - 1`, is
acyclic, so torsion is kept by every base change.

* `DerivedGeometry.isAcyclic_baseChange_openPointIncl_iff`: the criterion.
* `DerivedGeometry.isTorsionAt_baseChange`: base change keeps torsion.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

open SemifreeModule CellExtension

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k}

/-- Multiplication by a scalar on the left, on coefficients. -/
theorem lineCoeff_incl_mul (j : ℕ) (a : R.obj.carrier)
    (p : (lineExtension R).total.obj.carrier) :
    lineCoeff R j ((lineExtension R).incl.hom.toAlgHom a * p) = a * lineCoeff R j p :=
  @FreeExtension.coeff_monomial_mul k _ R _ (lineExtension R).order _ (fun _ => rfl) 0 a _
    (lineExponent R j) (zero_add _).symm p

variable (R) in
/-- The term `a t ^ j`. -/
noncomputable def lineMonomial (j : ℕ) : R.obj.carrier →+ (lineExtension R).total.obj.carrier :=
  (FreeExtension.monomial R (lineExtension R).degree (lineExponent R j).1).toAddMonoidHom

theorem lineMonomial_mem {j : ℕ} {n : ℤ} {a : R.obj.carrier} (ha : a ∈ R.obj.deg n) :
    lineMonomial R j a ∈ (lineExtension R).total.obj.deg n :=
  FreeExtension.monomial_mem_deg ha (by rw [weight_lineExtension, Nat.cast_zero, add_zero])

theorem lineCoeff_lineMonomial (i j : ℕ) (a : R.obj.carrier) :
    lineCoeff R i (lineMonomial R j a) = if i = j then a else 0 := by
  split_ifs with h
  · subst h
    exact FreeExtension.coeff_monomial_self _ a
  · exact FreeExtension.coeff_monomial_of_ne
      (fun h' => h (Finsupp.single_injective _ h').symm) a

/-- An element of `R[t]` is determined by its coefficients. -/
theorem lineCoeff_ext {p q : (lineExtension R).total.obj.carrier}
    (h : ∀ j, lineCoeff R j p = lineCoeff R j q) : p = q :=
  FreeExtension.ext fun e => by
    rw [show e = lineExponent R (e.1 PUnit.unit) from Subtype.ext (Finsupp.unique_single e.1)]
    exact h _

/-- Torsion passes to `R[t]`. -/
theorem isTorsionAt_baseChange_lineExtension (f : zeroCycles R) (M : SemifreeModule R.obj)
    (h : M.toDGModule.IsTorsionAt f.1) :
    (M.baseChange (lineExtension R).incl.hom).toDGModule.IsTorsionAt
      (zeroCyclesMap (lineExtension R).incl f).1 := by
  rw [SemifreeModule.isTorsionAt_iff] at h ⊢
  intro n (w : M.basis →₀ (lineExtension R).total.obj.carrier) hw
    (hdw : extendD (lineExtension R).total.obj
      (fun i => (M.differential i).mapRange (lineExtension R).incl.hom.toAlgHom (map_zero _)) w = 0)
  have hΛ := fun j (x : M.basis →₀ (lineExtension R).total.obj.carrier) =>
    mapRange_extendD (φ := (lineExtension R).incl.hom) (lineCoeff_d j) (lineCoeff_twist j)
      (lineCoeff_mul_incl j) M.differential x
  have hm : ∀ j, Finsupp.mapRange.addMonoidHom (lineCoeff R j) w ∈ M.degSubgroup n :=
    fun j i => lineCoeff_mem (hw i)
  choose e y hy hdy using fun j => h n _ (hm j) (by rw [← hΛ, hdw, map_zero])
  obtain ⟨J, hJ⟩ := exists_mapRange_lineCoeff_eq_zero w
  let K := (Finset.range J).sup e
  let Y : M.basis →₀ (lineExtension R).total.obj.carrier := ∑ j ∈ Finset.range J,
    Finsupp.mapRange.addMonoidHom (lineMonomial R j) (f.1 ^ (K - e j) • y j)
  refine ⟨K, Y, AddSubgroup.sum_mem _ fun j _ i => lineMonomial_mem
    (smul_mem_zero (pow_mem_zero f.2.1 f.2.2 _).1 (hy j) i), ?_⟩
  have hY : ∀ i, Finsupp.mapRange.addMonoidHom (lineCoeff R i) Y =
      if i < J then f.1 ^ (K - e i) • y i else 0 := by
    intro i
    refine Finsupp.ext fun l => ?_
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, Finsupp.finsetSum_apply,
      map_sum]
    simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, lineCoeff_lineMonomial,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs <;> rfl
  refine Finsupp.ext fun l => lineCoeff_ext fun i => ?_
  refine Eq.trans (DFunLike.congr_fun (hΛ i Y) l) ?_
  show _ = lineCoeff R i ((zeroCyclesMap (lineExtension R).incl f).1 ^ K * w l)
  rw [show (zeroCyclesMap (lineExtension R).incl f).1 =
    (lineExtension R).incl.hom.toAlgHom f.1 from rfl, ← map_pow, lineCoeff_incl_mul, hY]
  split_ifs with hi
  · rw [extendD_zero_smul _ (pow_mem_zero f.2.1 f.2.2 _).1 (pow_mem_zero f.2.1 f.2.2 _).2, hdy,
      ← mul_smul, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_range.2 hi))]
    rfl
  · rw [map_zero, show lineCoeff R i (w l) = 0 from DFunLike.congr_fun (hJ i (not_lt.1 hi)) l,
      mul_zero]
    rfl

/-- **A semifree module is torsion at `f` exactly when its base change to `R[t, e]` is acyclic.** -/
theorem isAcyclic_baseChange_openPointIncl_iff (f : zeroCycles R) (M : SemifreeModule R.obj) :
    (M.baseChange (openPointIncl f).hom).toDGModule.IsAcyclic ↔
      M.toDGModule.IsTorsionAt f.1 := by
  refine ⟨isTorsionAt_of_baseChange_openPointIncl f M, fun h => ?_⟩
  have ht := IsOddCell.isTorsionAt_baseChange
    (oneCell_isOddCell (openPointEquation f).2.1 (openPointEquation f).2.2)
    (zeroCyclesMap (lineExtension R).incl f).2.1 (zeroCyclesMap (lineExtension R).incl f).2.2
    (isTorsionAt_baseChange_lineExtension f M h)
  rw [SemifreeModule.baseChange_baseChange] at ht
  exact DGModule.isAcyclic_of_span_eq_top (f := fun _ : Unit => zeroCyclesMap (openPointIncl f) f)
    (by
      rw [Set.range_const, Ideal.span_singleton_eq_top]
      exact isUnit_toZeroHomology_openPointIncl f)
    fun _ => ht

variable {R' : CommDGAlgCat.{u} k}

/-- The map of the test algebras given by a map of algebras. -/
theorem exists_openPointMap (φ : R ⟶ R') (f : zeroCycles R) :
    ∃ χ : openPoint f ⟶ openPoint (zeroCyclesMap φ f),
      openPointIncl f ≫ χ = φ ≫ openPointIncl (zeroCyclesMap φ f) := by
  have hy : ∀ _ : PUnit.{u + 1}, (lineVariable R').1 ∈
      (lineExtension R').total.obj.deg ((0 : ℕ) : ℤ) := fun _ => (lineVariable R').2.1
  have hd : ∀ _ : PUnit.{u + 1}, (lineExtension R').total.obj.d (lineVariable R').1 =
      (φ ≫ (lineExtension R').incl).hom.toAlgHom 0 :=
    fun _ => ((lineVariable R').2.2).trans (map_zero _).symm
  let χ₀ : (lineExtension R).total ⟶ (lineExtension R').total :=
    liftCycles (fun _ : PUnit.{u + 1} => 0) (fun _ => 0) (fun _ => zero_mem _)
      (fun _ => map_zero _) (φ ≫ (lineExtension R').incl)
      (y := fun _ => (lineVariable R').1) hy hd
  have h₀ : (lineExtension R).incl ≫ χ₀ = φ ≫ (lineExtension R').incl :=
    incl_liftCycles _ _ _ _ _ hy hd
  have hv : zeroCyclesMap χ₀ (lineVariable R) = lineVariable R' :=
    Subtype.ext (liftCycles_gen _ _ _ _ _ hy hd PUnit.unit)
  have hg : χ₀.hom.toAlgHom (openPointEquation f).1 =
      (openPointEquation (zeroCyclesMap φ f)).1 := by
    refine congrArg Subtype.val (show zeroCyclesMap χ₀ (openPointEquation f) = _ from ?_)
    rw [openPointEquation, openPointEquation, map_sub, map_mul, map_one, hv]
    refine congrArg (fun c => c * lineVariable R' - 1) (Subtype.ext ?_)
    exact congrArg (fun g : R ⟶ (lineExtension R').total => g.hom.toAlgHom f.1) h₀
  refine ⟨oneCellMap χ₀ (openPointEquation f).2.1 (openPointEquation f).2.2
    (openPointEquation _).2.1 (openPointEquation _).2.2 hg, ?_⟩
  rw [Category.assoc, incl_oneCellMap, ← Category.assoc, h₀, Category.assoc]

/-- **Base change keeps torsion.** -/
theorem isTorsionAt_baseChange (φ : R ⟶ R') (f : zeroCycles R) {M : SemifreeModule R.obj}
    (h : M.toDGModule.IsTorsionAt f.1) :
    (M.baseChange φ.hom).toDGModule.IsTorsionAt (zeroCyclesMap φ f).1 := by
  obtain ⟨χ, hχ⟩ := exists_openPointMap φ f
  refine (isAcyclic_baseChange_openPointIncl_iff _ _).1 ?_
  have hA := (isAcyclic_baseChange_openPointIncl_iff f M).2 h
  rw [SemifreeModule.baseChange_baseChange,
    show φ.hom ≫ (openPointIncl (zeroCyclesMap φ f)).hom = (openPointIncl f).hom ≫ χ.hom from
      (congrArg (fun g : R ⟶ openPoint (zeroCyclesMap φ f) => g.hom) hχ).symm,
    ← SemifreeModule.baseChange_baseChange]
  exact fun n z hz => mem_boundaries_baseChange χ.hom _ (fun m x hx => hA m hx) hz

end DerivedGeometry
