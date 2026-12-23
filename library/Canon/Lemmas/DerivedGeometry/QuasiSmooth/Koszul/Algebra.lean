import Canon.Lemmas.DerivedGeometry.QuasiSmooth.CellGenerators
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Presentation.Equations

/-!
# The semifree algebra of a list of equations

For polynomials `f₁, …, fₘ` in `n` variables the semifree algebra on the variables in degree zero
and one generator of degree one bounding each `fⱼ`: the derived zero locus in affine space.

* `DerivedGeometry.Koszul.algebra f`, with `DerivedGeometry.Koszul.generators f`;
* `DerivedGeometry.Koszul.exists_hom`: maps out of it;
* `DerivedGeometry.Koszul.classMap_surjective`, `DerivedGeometry.Koszul.ker_classMap`: its `H₀`.
-/

universe u

open CategoryTheory CommDGAlgCat MvPolynomial

noncomputable section

namespace DerivedGeometry.Koszul

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The variables, as cells of degree zero over the ground ring. -/
abbrev variableCells (k : Type u) [CommRing k] [Algebra ℚ k] (n : ℕ) :
    CellExtension (groundAlgebra k) :=
  CellExtension.ofCycles (groundAlgebra k) (ι := ULift.{u} (Fin n)) (fun _ => 0) (fun _ => 0)
    (fun _ => zero_mem _) fun _ => map_zero _

/-- The algebra on the variables. -/
abbrev variableAlgebra (k : Type u) [CommRing k] [Algebra ℚ k] (n : ℕ) : CommDGAlgCat.{u} k :=
  (variableCells k n).total

/-- The variables of that algebra, as cycles. -/
def variableCycle (k : Type u) [CommRing k] [Algebra ℚ k] (n : ℕ) (i : Fin n) :
    (variableAlgebra k n).zeroCycles :=
  ⟨(variableCells k n).gen (ULift.up i), (variableCells k n).gen_mem (ULift.up i), by
    rw [CellExtension.d_gen]
    exact map_zero _⟩

variable {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)

/-- The generators of degree one bounding the equations. -/
abbrev equationCells : CellExtension (variableAlgebra k n) :=
  CellExtension.ofCycles (variableAlgebra k n) (ι := ULift.{u} (Fin m)) (fun _ => 1)
    (fun j => Presentation.substitution (variableCycle k n) (f j.down))
    (fun j => by simpa using Presentation.substitution_mem (variableCycle k n) (f j.down))
    fun j => Presentation.d_substitution (variableCycle k n) (f j.down)

/-- The semifree algebra of the equations `f`. -/
def algebra : CommDGAlgCat.{u} k :=
  (equationCells f).total

/-- The variables and the bounding generators. -/
def generators : FreeGenerators (algebra f) :=
  (equationCells f).generators ((variableCells k n).generators (groundGenerators k))

/-- The index of a variable. -/
def varIndex (i : Fin n) : (generators f).Index :=
  (equationCells f).baseIndex ((variableCells k n).generators (groundGenerators k))
    ((variableCells k n).cellIndex (groundGenerators k) (ULift.up i))

/-- The index of a bounding generator. -/
def eqIndex (j : Fin m) : (generators f).Index :=
  (equationCells f).cellIndex ((variableCells k n).generators (groundGenerators k)) (ULift.up j)

theorem degree_varIndex (i : Fin n) : (generators f).degree (varIndex f i) = 0 := rfl

theorem degree_eqIndex (j : Fin m) : (generators f).degree (eqIndex f j) = 1 := rfl

theorem varIndex_inj {l l' : Fin n} : varIndex f l = varIndex f l' ↔ l = l' :=
  ⟨fun h => congrArg ULift.down ((CellExtension.cellIndex_inj _ _).1
    ((CellExtension.baseIndex_inj _ _).1 h)), fun h => h ▸ rfl⟩

theorem eqIndex_inj {j j' : Fin m} : eqIndex f j = eqIndex f j' ↔ j = j' :=
  ⟨fun h => congrArg ULift.down ((CellExtension.cellIndex_inj _ _).1 h), fun h => h ▸ rfl⟩

theorem varIndex_ne_eqIndex (l : Fin n) (j : Fin m) : varIndex f l ≠ eqIndex f j :=
  CellExtension.baseIndex_ne_cellIndex _ _ _ _

/-- Every generator is a variable or bounds an equation. -/
theorem index_cases (i : (generators f).Index) :
    (∃ l, i = varIndex f l) ∨ ∃ j, i = eqIndex f j := by
  rcases (equationCells f).generators_cases
    ((variableCells k n).generators (groundGenerators k)) i with ⟨l, rfl⟩ | ⟨j, rfl⟩
  · rcases (variableCells k n).generators_cases (groundGenerators k) l with ⟨e, rfl⟩ | ⟨l, rfl⟩
    · exact (e : PEmpty.{u + 1}).elim
    · exact Or.inl ⟨l.down, rfl⟩
  · exact Or.inr ⟨j.down, rfl⟩

/-- The variables, as cycles of degree zero. -/
def coordinate (i : Fin n) : (algebra f).zeroCycles :=
  zeroCyclesMap (equationCells f).incl (variableCycle k n i)

theorem gen_varIndex (i : Fin n) :
    (generators f).gen (varIndex f i) = (coordinate f i).1 := rfl

theorem incl_substitution (p : MvPolynomial (Fin n) k) :
    (equationCells f).incl.hom.toAlgHom (Presentation.substitution (variableCycle k n) p) =
      Presentation.substitution (coordinate f) p :=
  DFunLike.congr_fun
    (show (equationCells f).incl.hom.toAlgHom.comp
        (Presentation.substitution (variableCycle k n)) =
      Presentation.substitution (coordinate f) from MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, Presentation.substitution_X]
        exact (Presentation.substitution_X (coordinate f) i).symm) p

/-- The differential of a bounding generator is its equation. -/
theorem d_gen_eq (j : Fin m) :
    (algebra f).obj.d ((generators f).gen (eqIndex f j)) =
      Presentation.substitution (coordinate f) (f j) :=
  (CellExtension.ofCycles_d_gen _ _ _ _ (ULift.up j)).trans (incl_substitution f (f j))

/-- A solution of the equations up to boundaries gives a map. -/
theorem exists_hom {A : CommDGAlgCat.{u} k} (x : Fin n → A.zeroCycles)
    (a : Fin m → A.obj.carrier) (ha : ∀ j, a j ∈ A.obj.deg 1)
    (hda : ∀ j, A.obj.d (a j) = Presentation.substitution x (f j)) :
    ∃ φ : algebra f ⟶ A, (∀ i, φ.hom.toAlgHom ((generators f).gen (varIndex f i)) = (x i).1) ∧
      ∀ j, φ.hom.toAlgHom ((generators f).gen (eqIndex f j)) = a j := by
  let g : variableAlgebra k n ⟶ A :=
    CellExtension.liftCycles (ι := ULift.{u} (Fin n)) (fun _ => 0) (fun _ => 0)
      (fun _ => zero_mem _) (fun _ => map_zero (groundAlgebra k).obj.d) (fromGround A)
      (y := fun i => (x i.down).1) (fun i => (x i.down).2.1)
      fun i => (x i.down).2.2.trans (map_zero _).symm
  have hg : ∀ i, g.hom.toAlgHom (variableCycle k n i).1 = (x i).1 := fun i =>
    CellExtension.lift_gen _ _ _ _
  have hsub : ∀ p, g.hom.toAlgHom (Presentation.substitution (variableCycle k n) p) =
      Presentation.substitution x p := fun p =>
    DFunLike.congr_fun (show g.hom.toAlgHom.comp (Presentation.substitution (variableCycle k n)) =
      Presentation.substitution x from MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, Presentation.substitution_X, Presentation.substitution_X, hg]) p
  let φ : algebra f ⟶ A :=
    CellExtension.liftCycles (ι := ULift.{u} (Fin m)) (fun _ => 1)
      (fun j => Presentation.substitution (variableCycle k n) (f j.down))
      (fun j => by simpa using Presentation.substitution_mem (variableCycle k n) (f j.down))
      (fun j => Presentation.d_substitution (variableCycle k n) (f j.down))
      g (y := fun j => a j.down) (fun j => ha j.down)
      fun j => (hda j.down).trans (hsub (f j.down)).symm
  refine ⟨φ, fun i => ?_, fun j => CellExtension.lift_gen _ _ _ _⟩
  show ((equationCells f).incl ≫ φ).hom.toAlgHom (variableCycle k n i).1 = _
  rw [show (equationCells f).incl ≫ φ = g from CellExtension.incl_lift _ _ _]
  exact hg i

/-- The variables generate `H₀`. -/
theorem classMap_surjective :
    Function.Surjective (Presentation.classMap (coordinate f)) := by
  intro h
  obtain ⟨a, ha, rfl⟩ := (generators f).exists_classZero_eq h
  refine (generators f).deg_induction
    (C := fun a => ∃ p, Presentation.classMap (coordinate f) p = (generators f).classZero a)
    ⟨1, by rw [map_one, map_one]⟩ ⟨0, by rw [map_zero, map_zero]⟩
    (fun r r' ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, by rw [map_add, map_add, hp, hq]⟩)
    (fun c r ⟨p, hp⟩ => ⟨c • p, by rw [map_smul, map_smul, hp]⟩) ?_ ha
  intro i hi r ⟨p, hp⟩
  rcases index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
  · refine ⟨X l * p, ?_⟩
    rw [map_mul, map_mul, hp, ← Presentation.classZero_substitution (generators f),
      Presentation.substitution_X]
    rfl
  · rw [degree_eqIndex] at hi
    omega

/-- The equations generate the relations between the variables in `H₀`. -/
theorem ker_classMap :
    RingHom.ker (Presentation.classMap (coordinate f)) = Ideal.span (Set.range f) := by
  refine le_antisymm (fun p hp => ?_) (Ideal.span_le.2 ?_)
  · let S := ofAlgebra k (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f))
    let x : Fin n → S.zeroCycles := fun i =>
      ⟨Ideal.Quotient.mk _ (X i), mem_degreeZeroDeg_zero _, rfl⟩
    have hx : ∀ q, Presentation.substitution x q = Ideal.Quotient.mk _ q := fun q =>
      DFunLike.congr_fun (show Presentation.substitution x = Ideal.Quotient.mkₐ k _ from
        MvPolynomial.algHom_ext fun i => Presentation.substitution_X x i) q
    obtain ⟨φ, hφ, -⟩ := exists_hom f x (fun _ => 0) (fun _ => zero_mem _) fun j => by
      rw [hx, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self j))]
      exact map_zero S.obj.d
    have hφ' : ∀ q, φ.hom.toAlgHom (Presentation.substitution (coordinate f) q) =
        Presentation.substitution x q := fun q =>
      DFunLike.congr_fun (show φ.hom.toAlgHom.comp (Presentation.substitution (coordinate f)) =
        Presentation.substitution x from MvPolynomial.algHom_ext fun i => by
          rw [AlgHom.comp_apply, Presentation.substitution_X, Presentation.substitution_X]
          exact hφ i) q
    obtain ⟨c, -, hc⟩ := ((generators f).classZero_eq_zero_iff
      (Presentation.substitution_mem _ p)).1
        (by rw [Presentation.classZero_substitution]; exact hp)
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [← hx, ← hφ', ← hc, φ.hom.map_d]
    rfl
  · rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← Presentation.classZero_substitution (generators f),
      ← d_gen_eq, (generators f).classZero_d]

/-- A chain of the linear complex in degree zero is a combination of the variables. -/
theorem eq_sum_varIndex {z : (generators f).LinearModule}
    (hz : ∀ i, (generators f).degree i ≠ 0 → z i = 0) :
    z = ∑ l, Finsupp.single (varIndex f l) (z (varIndex f l)) := by
  classical
  ext i
  rw [Finsupp.finsetSum_apply]
  rcases index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
  · simp [Finsupp.single_apply, varIndex_inj]
  · rw [hz _ (by rw [degree_eqIndex]; decide), Finset.sum_eq_zero fun l _ =>
      Finsupp.single_eq_of_ne (varIndex_ne_eqIndex f l j).symm]

/-- A chain of the linear complex in degree one is a combination of the bounding generators. -/
theorem eq_sum_eqIndex {z : (generators f).LinearModule}
    (hz : ∀ i, (generators f).degree i ≠ 1 → z i = 0) :
    z = ∑ j, Finsupp.single (eqIndex f j) (z (eqIndex f j)) := by
  classical
  ext i
  rw [Finsupp.finsetSum_apply]
  rcases index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
  · rw [hz _ (by rw [degree_varIndex]; decide), Finset.sum_eq_zero fun j _ =>
      Finsupp.single_eq_of_ne (varIndex_ne_eqIndex f l j)]
  · simp [Finsupp.single_apply, eqIndex_inj]

/-- A chain of the linear complex above degree one vanishes. -/
theorem eq_zero_of_two_le {d : ℕ} (hd : 2 ≤ d) {z : (generators f).LinearModule}
    (hz : ∀ i, (generators f).degree i ≠ d → z i = 0) : z = 0 := by
  ext i
  refine hz i ?_
  rcases index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
  · rw [degree_varIndex]; omega
  · rw [degree_eqIndex]; omega

/-- The differential of the linear complex on the bounding generators: the Jacobian. -/
theorem linearD_eqIndex (j : Fin m) (c : (algebra f).zeroHomology) :
    (generators f).linearD (Finsupp.single (eqIndex f j) c) =
      ∑ l, Finsupp.single (varIndex f l)
        (c * Presentation.classMap (coordinate f) (pderiv l (f j))) := by
  rw [FreeGenerators.linearD_single, d_gen_eq, Presentation.linearPart_substitution,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (coordinate f l).1 = (generators f).gen (varIndex f l) from rfl,
    FreeGenerators.linearPart_gen, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
    smul_eq_mul, mul_one]

end DerivedGeometry.Koszul
