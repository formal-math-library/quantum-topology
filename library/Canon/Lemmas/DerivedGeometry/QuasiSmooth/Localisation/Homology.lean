import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinUniversal
import Canon.Lemmas.DerivedGeometry.EtaleLift.CellHomology
import Canon.Lemmas.DerivedGeometry.EtaleLift.VariableHomology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Algebra

/-!
# The homology of a localisation

Inverting a cycle `a` of degree zero by a variable `t` and a generator bounding `t a - 1` inverts
its class in homology: every cycle becomes, after multiplication by a power of `a`, homologous to
one of the algebra, and a cycle of the algebra that bounds is killed by a power of `a` up to
boundaries.

* `DerivedGeometry.Localisation.exists_cycle_eq`: cycles of the localisation;
* `DerivedGeometry.Localisation.exists_pow_mul_mem_boundaries`: cycles that bound.
-/

universe u

open CategoryTheory CommDGAlgCat AddMonoidAlgebra

noncomputable section

namespace DerivedGeometry.Localisation

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (a : A.zeroCycles)

/-- The element `t a - 1` of `A[t]`. -/
def variableRelation : zeroCycles (adjoinVariables A Unit) :=
  adjoinedVariable A Unit () * zeroCyclesMap (toAdjoinVariables A Unit) a - 1

/-- The coefficient of a power of the variable. -/
abbrev coeffAt (z : VariableExtension A Unit) (e : ℕ) : A.obj.carrier :=
  z.coeff (Finsupp.single () e)

theorem variableRelation_val :
    ((variableRelation a).1 : VariableExtension A Unit) = single (Finsupp.single () 1) a.1 - 1 :=
  congrArg (fun t : VariableExtension A Unit => t - 1)
    ((single_mul_single (R := A.obj.carrier) (Finsupp.single () 1) 0 1 a.1).trans
      (by rw [add_zero, one_mul]))

theorem mul_variableRelation (z : VariableExtension A Unit) :
    (show (adjoinVariables A Unit).obj.carrier from z) * (variableRelation a).1 =
      (z * (single (Finsupp.single () 1) a.1 - 1) : VariableExtension A Unit) :=
  congrArg (fun t : VariableExtension A Unit => z * t) (variableRelation_val a)

theorem coeffAt_mul_relation_zero (z : VariableExtension A Unit) :
    coeffAt (z * (single (Finsupp.single () 1) a.1 - 1)) 0 = -coeffAt z 0 := by
  classical
  rw [mul_sub, mul_one]
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp [coeffAt]
  | add x y hx hy =>
    simp only [coeffAt, coeff_sub, coeff_add, add_mul, Finsupp.sub_apply, Finsupp.add_apply]
      at hx hy ⊢
    rw [add_sub_add_comm, hx, hy, neg_add]
  | single e b =>
    simp only [coeffAt, coeff_sub, Finsupp.sub_apply, single_mul_single, coeff_single,
      Finsupp.single_apply]
    rw [if_neg (fun h => ?_)]
    · simp
    · have := DFunLike.congr_fun h ()
      simp at this

theorem coeffAt_mul_relation_succ (z : VariableExtension A Unit) (n : ℕ) :
    coeffAt (z * (single (Finsupp.single () 1) a.1 - 1)) (n + 1) =
      coeffAt z n * a.1 - coeffAt z (n + 1) := by
  classical
  rw [mul_sub, mul_one]
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp [coeffAt]
  | add x y hx hy =>
    simp only [coeffAt, coeff_sub, coeff_add, add_mul, Finsupp.sub_apply, Finsupp.add_apply]
      at hx hy ⊢
    rw [add_sub_add_comm, hx, hy, sub_add_sub_comm]
  | single e b =>
    simp only [coeffAt, coeff_sub, Finsupp.sub_apply, single_mul_single, coeff_single,
      Finsupp.single_apply]
    by_cases he : e = Finsupp.single () n <;> simp [he]

theorem boundary_coeff {q : ℤ} {z : VariableExtension A Unit}
    (hz : z ∈ homogeneousBoundaries (adjoinVariables A Unit) q) (e : ℕ) :
    coeffAt z e ∈ homogeneousBoundaries A q := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨_, hw (Finsupp.single () e), (VariableExtension.coeff_d w _).symm⟩

/-- Multiplication by `t a - 1` is injective on homology. -/
theorem mem_boundaries_of_mul_relation {q : ℤ} (z : (adjoinVariables A Unit).obj.carrier)
    (hz : z ∈ homogeneousCycles (adjoinVariables A Unit) q)
    (h : z * (variableRelation a).1 ∈ homogeneousBoundaries (adjoinVariables A Unit) q) :
    z ∈ homogeneousBoundaries (adjoinVariables A Unit) q := by
  obtain ⟨z, rfl⟩ : ∃ w : VariableExtension A Unit, w = z := ⟨z, rfl⟩
  have h' : (z * (single (Finsupp.single () 1) a.1 - 1) : VariableExtension A Unit) ∈
      homogeneousBoundaries (adjoinVariables A Unit) q := mul_variableRelation a z ▸ h
  have key : ∀ e, coeffAt z e ∈ homogeneousBoundaries A q := fun e => by
    induction e with
    | zero =>
      have h0 := boundary_coeff h' 0
      rw [coeffAt_mul_relation_zero] at h0
      simpa using neg_mem h0
    | succ n ih =>
      have h1 := boundary_coeff h' (n + 1)
      rw [coeffAt_mul_relation_succ] at h1
      simpa using sub_mem (mul_zeroCycle_mem_boundaries ih a) h1
  rw [← sum_coeff_single z]
  refine Submodule.sum_mem _ fun e _ => ?_
  have he : e = Finsupp.single () (e ()) := Finsupp.unique_single e
  obtain ⟨w, hw, hdw⟩ := key (e ())
  refine ⟨(single e w : VariableExtension A Unit), VariableExtension.single_mem_deg hw e, ?_⟩
  show VariableExtension.d A Unit _ = _
  rw [VariableExtension.d_single, hdw, coeffAt, ← he]

/-- The localisation as an extension by a variable and an odd generator. -/
abbrev oddModel : CommDGAlgCat.{u} k :=
  CommDGAlgCat.adjoinOdd (zeroCyclesMap (𝟙 (adjoinVariables A Unit)) (variableRelation a))

/-- The map from the algebra to that model. -/
abbrev toOddModel : A ⟶ oddModel a :=
  toAdjoinVariables A Unit ≫ 𝟙 (adjoinVariables A Unit) ≫
    toAdjoinOdd (zeroCyclesMap (𝟙 (adjoinVariables A Unit)) (variableRelation a))

theorem isHomologyQuotient_oddModel :
    IsHomologyQuotient (𝟙 (adjoinVariables A Unit) ≫
        toAdjoinOdd (zeroCyclesMap (𝟙 (adjoinVariables A Unit)) (variableRelation a)))
      (⊥ ⊔ Ideal.span {variableRelation a}) := by
  refine isHomologyQuotient_id.adjoinOdd _ fun q z hz h => ?_
  have hbot : ∀ y ∈ relationCycles (adjoinVariables A Unit) ⊥ q,
      y ∈ homogeneousBoundaries (adjoinVariables A Unit) q := fun y hy => by
    refine relationCycles_le le_rfl (fun w _ c hc => ?_) hy
    rw [Ideal.mem_bot] at hc
    simp [hc]
  exact boundaries_le_relationCycles _ _ (mem_boundaries_of_mul_relation a z hz (hbot _ h))

/-- Every cycle of the model is, after multiplication by a power of `a`, homologous to a cycle of
the algebra. -/
theorem exists_cycle_eq_oddModel {q : ℤ} {x : (oddModel a).obj.carrier}
    (hx : x ∈ homogeneousCycles (oddModel a) q) :
    ∃ (m : ℕ) (z : A.obj.carrier), z ∈ homogeneousCycles A q ∧
      x * (toOddModel a).hom.toAlgHom (a.1 ^ m) - (toOddModel a).hom.toAlgHom z ∈
        homogeneousBoundaries (oddModel a) q := by
  let ι : adjoinVariables A Unit ⟶ oddModel a := 𝟙 (adjoinVariables A Unit) ≫
    toAdjoinOdd (zeroCyclesMap (𝟙 (adjoinVariables A Unit)) (variableRelation a))
  let T : zeroCycles (adjoinVariables A Unit) := adjoinedVariable A Unit ()
  let C : zeroCycles (adjoinVariables A Unit) := zeroCyclesMap (toAdjoinVariables A Unit) a
  have hrel : ∀ {w : (adjoinVariables A Unit).obj.carrier}
      (_ : w ∈ homogeneousCycles (adjoinVariables A Unit) q) (c : zeroCycles (adjoinVariables A Unit)),
      ι.hom.toAlgHom (w * (c * (variableRelation a)).1) ∈ homogeneousBoundaries (oddModel a) q :=
    fun hw c => ((isHomologyQuotient_oddModel a).mem_boundaries_iff q _
      (mul_zeroCycle_mem_cycles hw _)).2 (mul_mem_relationCycles hw
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ c (Ideal.mem_span_singleton_self _))))
  obtain ⟨y, hy, hxy⟩ := (isHomologyQuotient_oddModel a).surjective q x hx
  suffices ∃ (m : ℕ) (z : A.obj.carrier), z ∈ homogeneousCycles A q ∧
      ι.hom.toAlgHom (y * (C ^ m).1 - (toAdjoinVariables A Unit).hom.toAlgHom z) ∈
        homogeneousBoundaries (oddModel a) q by
    obtain ⟨m, z, hz, h⟩ := this
    refine ⟨m, z, hz, ?_⟩
    have h' := mul_zeroCycle_mem_boundaries hxy (zeroCyclesMap ι (C ^ m))
    have hpow : ι.hom.toAlgHom (C ^ m).1 = (toOddModel a).hom.toAlgHom (a.1 ^ m) := by
      rw [SubmonoidClass.coe_pow, map_pow, map_pow]
      rfl
    rw [map_sub, map_mul, hpow] at h
    have := add_mem h' h
    rw [show (zeroCyclesMap ι (C ^ m)).1 = (toOddModel a).hom.toAlgHom (a.1 ^ m) from hpow,
      sub_mul, sub_add_sub_cancel] at this
    exact this
  obtain ⟨y, rfl⟩ : ∃ w : VariableExtension A Unit, w = y := ⟨y, rfl⟩
  refine cycles_induction (z := y) (P := fun y => ∃ (m : ℕ) (z : A.obj.carrier),
    z ∈ homogeneousCycles A q ∧
      ι.hom.toAlgHom ((show (adjoinVariables A Unit).obj.carrier from y) * (C ^ m).1 -
        (toAdjoinVariables A Unit).hom.toAlgHom z) ∈ homogeneousBoundaries (oddModel a) q)
    hy ?_ (fun p p' hp hp' => ?_) (fun e b hb => ?_)
  · refine ⟨0, 0, zero_mem _, ?_⟩
    show ι.hom.toAlgHom ((0 : (adjoinVariables A Unit).obj.carrier) * _ - _) ∈ _
    simp
  · obtain ⟨m, z, hz, h⟩ := hp
    obtain ⟨m', z', hz', h'⟩ := hp'
    obtain ⟨p, rfl⟩ : ∃ v : (adjoinVariables A Unit).obj.carrier, v = p := ⟨p, rfl⟩
    obtain ⟨p', rfl⟩ : ∃ v : (adjoinVariables A Unit).obj.carrier, v = p' := ⟨p', rfl⟩
    refine ⟨m + m', z * (a ^ m').1 + z' * (a ^ m).1, add_mem (mul_zeroCycle_mem_cycles hz _)
      (mul_zeroCycle_mem_cycles hz' _), ?_⟩
    have := add_mem (mul_zeroCycle_mem_boundaries h (zeroCyclesMap ι (C ^ m')))
      (mul_zeroCycle_mem_boundaries h' (zeroCyclesMap ι (C ^ m)))
    refine (congrArg (· ∈ homogeneousBoundaries (oddModel a) q) ?_).mp this
    have hC : ∀ j, (toAdjoinVariables A Unit).hom.toAlgHom (a ^ j).1 = (C ^ j).1 := fun j => by
      rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, map_pow]
      rfl
    show ι.hom.toAlgHom (p * _ - _) * ι.hom.toAlgHom (C ^ m').1 +
      ι.hom.toAlgHom (p' * _ - _) * ι.hom.toAlgHom (C ^ m).1 =
        ι.hom.toAlgHom ((p + p') * _ - _)
    rw [← map_mul, ← map_mul, ← map_add]
    refine congrArg _ ?_
    rw [map_add, map_mul, map_mul, hC, hC, show (C ^ (m + m')).1 = (C ^ m).1 * (C ^ m').1 by
      rw [pow_add, Subalgebra.coe_mul]]
    rw [sub_mul, sub_mul, add_mul, mul_assoc, mul_assoc,
      show (C ^ m').1 * (C ^ m).1 = (C ^ m).1 * (C ^ m').1 from
        congrArg Subtype.val (mul_comm (C ^ m') (C ^ m))]
    abel
  · refine ⟨e (), b, hb, ?_⟩
    have he : e = Finsupp.single () (e ()) := Finsupp.unique_single e
    have hmono : (single e b : VariableExtension A Unit) =
        ((toAdjoinVariables A Unit).hom.toAlgHom b : (adjoinVariables A Unit).obj.carrier) *
          (T ^ e ()).1 := by
      have hT : ∀ n, ((T ^ n).1 : VariableExtension A Unit) = single (Finsupp.single () n) 1 :=
        fun n => by
          have h := polynomialCycle_monomial A Unit (Finsupp.single () n) 1
          rw [← MvPolynomial.X_pow_eq_monomial, map_pow, polynomialCycle,
            MvPolynomial.eval₂Hom_X'] at h
          exact h
      refine (?_ : _ = (single 0 b : VariableExtension A Unit) * single e 1).trans
        (congrArg ((single 0 b : VariableExtension A Unit) * ·)
          ((hT (e ())).trans (by rw [← he])).symm)
      rw [single_mul_single, zero_add, mul_one]
    obtain ⟨c, hc⟩ : variableRelation a ∣ (T ^ e () * C ^ e () - 1) := by
      rw [← mul_pow]
      have := sub_one_dvd_pow_sub_one (T * C) (e ())
      exact this
    have hbc : (toAdjoinVariables A Unit).hom.toAlgHom b ∈
        homogeneousCycles (adjoinVariables A Unit) q := map_mem_cycles _ hb
    have h := hrel hbc c
    rw [mul_comm c, ← hc] at h
    refine (congrArg (· ∈ homogeneousBoundaries (oddModel a) q) ?_).mp h
    refine congrArg _ ?_
    show _ * ((T ^ e ()).1 * (C ^ e ()).1 - 1) = _
    rw [mul_sub, mul_one, ← mul_assoc]
    exact congrArg (fun t : (adjoinVariables A Unit).obj.carrier =>
      t * (C ^ e ()).1 - (toAdjoinVariables A Unit).hom.toAlgHom b) hmono.symm

/-- A cycle of the algebra that bounds in the model is killed by a power of `a` up to
boundaries. -/
theorem exists_pow_mul_mem_boundaries_oddModel {q : ℤ} {z : A.obj.carrier}
    (hz : z ∈ homogeneousCycles A q)
    (h : (toOddModel a).hom.toAlgHom z ∈ homogeneousBoundaries (oddModel a) q) :
    ∃ N : ℕ, z * (a ^ N).1 ∈ homogeneousBoundaries A q := by
  let R := adjoinVariables A Unit
  let F := variableRelation a
  have hrel := ((isHomologyQuotient_oddModel a).mem_boundaries_iff q _
    (map_mem_cycles (toAdjoinVariables A Unit) hz)).1 h
  let M : Submodule k R.obj.carrier :=
    homogeneousBoundaries R q ⊔
      (homogeneousCycles R q).map (LinearMap.mulRight k F.1)
  have hM : (toAdjoinVariables A Unit).hom.toAlgHom z ∈ M := by
    refine relationCycles_le (M := M) le_sup_left (fun w hw c hc => ?_) hrel
    rw [bot_sup_eq] at hc
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    refine Submodule.mem_sup_right ⟨w * r.1, mul_zeroCycle_mem_cycles hw r, ?_⟩
    show w * r.1 * F.1 = w * (r * F).1
    rw [mul_assoc]
    rfl
  obtain ⟨b, hb, _, ⟨w, hw, rfl⟩, hbw⟩ := Submodule.mem_sup.1 hM
  obtain ⟨w, rfl⟩ : ∃ v : VariableExtension A Unit, v = w := ⟨w, rfl⟩
  have hcoef : ∀ e, coeffAt (single 0 z : VariableExtension A Unit) e -
      coeffAt (w * (single (Finsupp.single () 1) a.1 - 1)) e ∈ homogeneousBoundaries A q :=
    fun e => by
      have h1 : (single 0 z : VariableExtension A Unit) -
          w * (single (Finsupp.single () 1) a.1 - 1) ∈ homogeneousBoundaries R q := by
        have e1 : (show VariableExtension A Unit from b) =
            single 0 z - w * (single (Finsupp.single () 1) a.1 - 1) :=
          (eq_sub_of_add_eq hbw).trans
            (congrArg (fun t : VariableExtension A Unit => single 0 z - t)
              (mul_variableRelation a w))
        exact e1 ▸ hb
      have h2 := boundary_coeff h1 e
      exact h2
  have key : ∀ e, coeffAt w e + z * (a ^ e).1 ∈ homogeneousBoundaries A q := fun e => by
    induction e with
    | zero =>
      have h0 := hcoef 0
      rw [coeffAt_mul_relation_zero, coeffAt, Finsupp.single_zero, coeff_single,
        Finsupp.single_eq_same, sub_neg_eq_add] at h0
      rw [pow_zero, Subalgebra.coe_one, mul_one, add_comm]
      exact h0
    | succ n ih =>
      have h1 := hcoef (n + 1)
      rw [coeffAt_mul_relation_succ, coeffAt, coeff_single, Finsupp.single_eq_of_ne
        (fun h => by simp [Finsupp.ext_iff] at h), zero_sub, neg_sub] at h1
      have := add_mem h1 (mul_zeroCycle_mem_boundaries ih a)
      rw [add_mul, show ∀ x y v : A.obj.carrier, x - y + (y + v) = x + v from fun x y v => by abel]
        at this
      rwa [pow_succ, Subalgebra.coe_mul, ← mul_assoc]
  obtain ⟨N, hN⟩ : ∃ N, coeffAt w N = 0 := by
    classical
    obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset (w.coeff.support.image fun e => e ())
    refine ⟨N, Finsupp.notMem_support_iff.1 fun hmem => hN ?_⟩
    exact Finset.mem_image.2 ⟨_, hmem, Finsupp.single_eq_same⟩
  have := key N
  rw [hN, zero_add] at this
  exact ⟨N, this⟩

variable [Algebra ℚ k]

/-- The comparison maps between the localisation and the model. -/
theorem exists_comparison :
    ∃ (h₁ : algebra a ⟶ oddModel a) (h₂ : oddModel a ⟶ algebra a),
      incl a ≫ h₁ = toOddModel a ∧ toOddModel a ≫ h₂ = incl a ∧ h₁ ≫ h₂ = 𝟙 (algebra a) := by
  let R := adjoinVariables A Unit
  let F := zeroCyclesMap (𝟙 R) (variableRelation a)
  let ι : R ⟶ oddModel a := toAdjoinOdd F
  let T : zeroCycles (oddModel a) := zeroCyclesMap ι (adjoinedVariable A Unit ())
  let g₁ : (inverseCells A).total ⟶ oddModel a :=
    CellExtension.liftCycles (ι := PUnit.{u + 1}) (fun _ => 0) (fun _ => 0)
      (fun _ => zero_mem _) (fun _ => map_zero A.obj.d) (toOddModel a) (y := fun _ => T.1)
      (fun _ => T.2.1) fun _ => T.2.2.trans (map_zero (toOddModel a).hom.toAlgHom).symm
  have hg : (inverseCells A).incl ≫ g₁ = toOddModel a := CellExtension.incl_lift _ _ _
  have hg' : ∀ r, g₁.hom.toAlgHom ((inverseCells A).incl.hom.toAlgHom r) =
      (toOddModel a).hom.toAlgHom r := fun r =>
    DFunLike.congr_fun (congrArg (fun F : A ⟶ oddModel a => F.hom.toAlgHom) hg) r
  have hrel : g₁.hom.toAlgHom (relation a).1 = ι.hom.toAlgHom F.1 := by
    show g₁.hom.toAlgHom ((inverseCells A).incl.hom.toAlgHom a.1 * (inverseCycle A).1 - 1) =
      ι.hom.toAlgHom ((adjoinedVariable A Unit ()).1 *
        (toAdjoinVariables A Unit).hom.toAlgHom a.1 - 1)
    rw [map_sub, map_sub, map_mul, map_mul, map_one, map_one, hg',
      show g₁.hom.toAlgHom (inverseCycle A).1 = T.1 from CellExtension.lift_gen _ _ _ _]
    exact congrArg (· - 1) (congrArg Subtype.val
      (mul_comm (zeroCyclesMap ι (zeroCyclesMap (toAdjoinVariables A Unit) a)) T))
  let h₁ : algebra a ⟶ oddModel a :=
    CellExtension.liftCycles (ι := PUnit.{u + 1}) (fun _ => 1) (fun _ => (relation a).1)
      (fun _ => by simpa using (relation a).2.1) (fun _ => (relation a).2.2) g₁
      (y := fun _ => oddGenerator F) (fun _ => oddGenerator_mem F) fun _ => by
        rw [hrel]
        exact CommDGAlgCat.OddExtension.ext (B := R)
          (show R.obj.d 0 + degreeSign R 1 * F.1 = F.1 by
            rw [map_zero, zero_add, degreeSign_apply (SetLike.one_mem_graded R.obj.deg)]
            simp)
          (show R.obj.d 1 = 0 from DGAlgCat.d_unit R.obj)
  obtain ⟨f, hf, hft⟩ := exists_desc_adjoinVariables (incl a) fun _ : Unit => inverse a
  have hfa : ∀ r, f.hom.toAlgHom ((toAdjoinVariables A Unit).hom.toAlgHom r) =
      (incl a).hom.toAlgHom r := fun r =>
    DFunLike.congr_fun (congrArg (fun F : A ⟶ algebra a => F.hom.toAlgHom) hf) r
  let U : (algebra a).obj.deg 1 :=
    ⟨(inverterCells a).gen PUnit.unit, (inverterCells a).gen_mem PUnit.unit⟩
  obtain ⟨h₂, hh₂, hh₂U⟩ := exists_desc_adjoinOdd (F := F) f U (by
    refine (CellExtension.ofCycles_d_gen _ _ _ _ PUnit.unit).trans ?_
    show (inverterCells a).incl.hom.toAlgHom
        ((inverseCells A).incl.hom.toAlgHom a.1 * (inverseCycle A).1 - 1) =
      f.hom.toAlgHom ((adjoinedVariable A Unit ()).1 *
        (toAdjoinVariables A Unit).hom.toAlgHom a.1 - 1)
    rw [map_sub, map_sub, map_mul, map_mul, map_one, map_one, hfa,
      show f.hom.toAlgHom (adjoinedVariable A Unit ()).1 = (inverse a).1 from
        congrArg Subtype.val (hft ())]
    exact congrArg (· - 1) (congrArg Subtype.val
      (mul_comm (zeroCyclesMap (incl a) a) (inverse a))))
  have e₁ : incl a ≫ h₁ = toOddModel a := by
    show ((inverseCells A).incl ≫ (inverterCells a).incl) ≫ h₁ = _
    rw [Category.assoc, show (inverterCells a).incl ≫ h₁ = g₁ from CellExtension.incl_lift _ _ _, hg]
  have e₂ : toOddModel a ≫ h₂ = incl a := by
    show (toAdjoinVariables A Unit ≫ 𝟙 R ≫ toAdjoinOdd F) ≫ h₂ = _
    rw [Category.id_comp, Category.assoc, hh₂, hf]
  refine ⟨h₁, h₂, e₁, e₂, ?_⟩
  refine CellExtension.hom_ext (E := inverterCells a) ?_ fun i => ?_
  · refine CellExtension.hom_ext (E := inverseCells A) ?_ fun i => ?_
    · show (incl a ≫ h₁) ≫ h₂ = incl a ≫ 𝟙 _
      rw [e₁, e₂, Category.comp_id]
    · show h₂.hom.toAlgHom (h₁.hom.toAlgHom
        ((inverterCells a).incl.hom.toAlgHom ((inverseCells A).gen i))) = (inverse a).1
      rw [show h₁.hom.toAlgHom ((inverterCells a).incl.hom.toAlgHom ((inverseCells A).gen i)) =
        g₁.hom.toAlgHom ((inverseCells A).gen i) from DFunLike.congr_fun (congrArg
          (fun F : (inverseCells A).total ⟶ oddModel a => F.hom.toAlgHom)
          (show (inverterCells a).incl ≫ h₁ = g₁ from CellExtension.incl_lift _ _ _)) _,
        show g₁.hom.toAlgHom ((inverseCells A).gen i) = T.1 from CellExtension.lift_gen _ _ _ _]
      show h₂.hom.toAlgHom (ι.hom.toAlgHom (adjoinedVariable A Unit ()).1) = _
      rw [show h₂.hom.toAlgHom (ι.hom.toAlgHom (adjoinedVariable A Unit ()).1) =
        f.hom.toAlgHom (adjoinedVariable A Unit ()).1 from DFunLike.congr_fun (congrArg
          (fun F : R ⟶ algebra a => F.hom.toAlgHom) hh₂) _]
      exact congrArg Subtype.val (hft ())
  · show h₂.hom.toAlgHom (h₁.hom.toAlgHom ((inverterCells a).gen i)) = _
    rw [show h₁.hom.toAlgHom ((inverterCells a).gen i) = oddGenerator F from
      CellExtension.lift_gen _ _ _ _, hh₂U]
    rfl

/-- **Cycles of a localisation.** After multiplication by a power of `a` every cycle of the
localisation is homologous to one of the algebra. -/
theorem exists_cycle_eq {q : ℤ} {x : (algebra a).obj.carrier}
    (hx : x ∈ homogeneousCycles (algebra a) q) :
    ∃ (m : ℕ) (z : A.obj.carrier), z ∈ homogeneousCycles A q ∧
      x * (incl a).hom.toAlgHom (a.1 ^ m) - (incl a).hom.toAlgHom z ∈
        homogeneousBoundaries (algebra a) q := by
  obtain ⟨h₁, h₂, -, e₂, e₃⟩ := exists_comparison a
  obtain ⟨m, z, hz, h⟩ := exists_cycle_eq_oddModel a (map_mem_cycles h₁ hx)
  refine ⟨m, z, hz, ?_⟩
  have := map_mem_boundaries h₂ h
  rwa [map_sub, map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    show (h₂.hom.toAlgHom.comp h₁.hom.toAlgHom) x = x from DFunLike.congr_fun
      (congrArg (fun F : algebra a ⟶ algebra a => F.hom.toAlgHom) e₃) x,
    show h₂.hom.toAlgHom.comp (toOddModel a).hom.toAlgHom = (incl a).hom.toAlgHom from
      congrArg (fun F : A ⟶ algebra a => F.hom.toAlgHom) e₂] at this

/-- **Cycles that bound in a localisation** are killed by a power of `a` up to boundaries. -/
theorem exists_pow_mul_mem_boundaries {q : ℤ} {z : A.obj.carrier}
    (hz : z ∈ homogeneousCycles A q)
    (h : (incl a).hom.toAlgHom z ∈ homogeneousBoundaries (algebra a) q) :
    ∃ N : ℕ, z * (a ^ N).1 ∈ homogeneousBoundaries A q := by
  obtain ⟨h₁, -, e₁, -, -⟩ := exists_comparison a
  refine exists_pow_mul_mem_boundaries_oddModel a hz ?_
  have := map_mem_boundaries h₁ h
  rwa [← AlgHom.comp_apply, show h₁.hom.toAlgHom.comp (incl a).hom.toAlgHom =
    (toOddModel a).hom.toAlgHom from
      congrArg (fun F : A ⟶ oddModel a => F.hom.toAlgHom) e₁] at this

end DerivedGeometry.Localisation

end
