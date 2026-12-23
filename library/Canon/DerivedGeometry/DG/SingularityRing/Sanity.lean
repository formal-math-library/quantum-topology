import Canon.DerivedGeometry.DG.AtiyahClass.Sanity
import Canon.DerivedGeometry.DG.Differentials.Sanity
import Canon.DerivedGeometry.DG.FaithfullyFlat.Sanity
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.SingularityRing
import Canon.Lemmas.DerivedGeometry.DGExamples.CompleteIntersection
import Canon.Lemmas.DerivedGeometry.DGExamples.DoublePoint
import Canon.Lemmas.DerivedGeometry.DGModule.UnitMaps
import Canon.Lemmas.DerivedGeometry.SingularSupport.CentralAction
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentObjects
import Canon.Lemmas.DerivedGeometry.SingularSupport.OddGeneratorClass
import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothCodifferential
import Canon.Lemmas.DerivedGeometry.SingularSupport.WeightGrading
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Monomial

/-!
# Tests of the ring of functions on the singularities and of the total modules of maps

* Over `ℚ[ε]` with `|ε| = 1`, which has nothing in negative degrees, the class of `∂/∂ε` is a
  non-zero class of degree two.
* Over a ground ring there are no such classes, and without them the ring is `H₀`.
* The total module of maps into a module without generators is zero.
* Over `ℚ[ε]` the powers of that class are all different and non-zero, so the ring is symmetric,
  not exterior: it is the polynomial ring over `H₀` in that class. The residue field has a non-zero
  endomorphism in degree `-2`.
* For equations in affine space the classes of degree two of the semifree model are the cokernel
  of the Jacobian matrix; for a regular sequence the model resolves the ring that they define. So
  the double point `ℚ[x]/(x²)`, which is not semifree itself, has one such class `ξ`, killed by `x`,
  and its ring is `ℚ[x, ξ]/(x², xξ)`.
* A quasi-isomorphism of semifree models is a bijection on the classes of degree two.
* The ring acts on the maps between modules, and composition is linear over it on both sides.
* The ring is graded by the number of classes of degree two in a product, Noetherian for derived
  zero loci, and the maps between two coherent modules are finitely generated over it.
* Maps of degree `n` from the free module on one generator are the homology in degree `n`.
-/

namespace DerivedGeometry.DG.SingularityRingSanity

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule CommDGAlgCat TrivSqZeroExt

open DGExamples (closedOddDual)

open AtiyahClassSanity OddResidueField

/-- The class of `∂/∂ε` is a non-zero class of degree two. -/
theorem derivationClass_ne_zero : (homClass derivationCycle : DegreeTwoClass closedOddDual) ≠ 0 :=
    by
  intro hz
  obtain ⟨f, hf, hfi⟩ := contractAtiyah_gen residueField derivationCycle
  refine homClass_ne_zero f 1 (ne_of_eq_of_ne (b := 1) ?_ one_ne_zero)
    (hf.symm.trans ((congrArg _ hz).trans (map_zero _)))
  refine (congrArg (fun c => (dual c).fst) (hfi (1 : ℕ) (0 : ℕ))).trans ?_
  refine (congrArg (fun c => (dual c).fst) (congrArg (fun e => derivationCycle.1
    (universalDerivation closedOddDual e)) Finsupp.single_eq_same)).trans ?_
  exact (congrArg TrivSqZeroExt.fst (derivationCycle_universalDerivation oddVariable rfl)).trans
      fst_one

/-- Classes of degree two go out of the differentials and lower degrees: there is a non-zero one
over an algebra with nothing outside degrees `0` and `1` and only scalars in degree `0`. -/
theorem exists_nontrivial_degreeTwoClass : ∃ (R : CommDGAlgCat.{0} ℚ) (_ : Fact (IsSemifree R)),
    (∀ n, n ≠ 0 → n ≠ 1 → ∀ x ∈ R.obj.deg n, x = 0) ∧
      (∀ x ∈ R.obj.deg 0, ∃ c : ℚ, c • (1 : R.obj.carrier) = x) ∧
        Nontrivial (DegreeTwoClass R) := by
  refine ⟨closedOddDual, inferInstance, fun n h0 h1 x hx => ?_, fun x hx => ?_,
    nontrivial_of_ne _ _ derivationClass_ne_zero⟩
  · rcases mem_deg hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | h
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact h.trans (inl_zero ℚ)
  · rcases mem_deg hx with ⟨-, r, rfl⟩ | ⟨h, -⟩ | rfl
    · exact ⟨r, show r • (1 : DualNumber ℚ) = inl r by ext <;> simp⟩
    · omega
    · exact ⟨0, show (0 : ℚ) • (1 : DualNumber ℚ) = inl 0 by ext <;> simp⟩

/-- The value of a class of degree two of `ℚ[ε]` at `dε`, as an element of `H₀`. -/
noncomputable def valueAtEps :
    DegreeTwoClass closedOddDual →ₗ[CommDGAlgCat.zeroHomology closedOddDual]
        CommDGAlgCat.zeroHomology closedOddDual :=
  let w : (differentials closedOddDual).carrier := universalDerivation closedOddDual oddVariable
  have hw : w ∈ (differentials closedOddDual).deg 1 := DifferentialsSanity.universalDerivation_mem
      oddVariable_mem
  let g : homCycles (differentials closedOddDual) (DGModule.self closedOddDual.obj) (-1) →+
      CommDGAlgCat.zeroCycles closedOddDual :=
    AddMonoidHom.mk' (fun c => ⟨c.1 w, c.2.1.1 hw, rfl⟩) fun _ _ => Subtype.ext rfl
  let l : DegreeTwoClass closedOddDual →+ CommDGAlgCat.zeroHomology closedOddDual :=
    QuotientAddGroup.lift _ ((CommDGAlgCat.toZeroHomology
        closedOddDual).toLinearMap.toAddMonoidHom.comp g)
      fun c hc => by
        obtain ⟨h, -, hh⟩ := hc
        refine (congrArg (CommDGAlgCat.toZeroHomology closedOddDual) (Subtype.ext ?_)).trans
          (map_zero (CommDGAlgCat.toZeroHomology closedOddDual))
        change c.1 w = 0
        have hd : (differentials closedOddDual).d w = 0 :=
          (DifferentialsSanity.universalDerivation_d oddVariable).symm.trans (map_zero _)
        refine ((DFunLike.congr_fun hh w).symm.trans ?_)
        let h' : (differentials closedOddDual).carrier →+ closedOddDual.obj.carrier := h
        change closedOddDual.obj.d (h' w) - ((-1 + 1 : ℤ).negOnePow : ℤ) • h' ((differentials
            closedOddDual).d w) = 0
        rw [hd, map_zero, smul_zero, sub_zero]
        rfl
  { toFun := l
    map_add' := map_add l
    map_smul' := fun a ξ => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      induction ξ using QuotientAddGroup.induction_on with
      | H c =>
        refine Eq.trans ?_ (map_mul (CommDGAlgCat.toZeroHomology closedOddDual) a ⟨c.1 w, c.2.1.1
            hw, rfl⟩)
        rfl }

/-- The class of `∂/∂ε` has the value one at `dε`. -/
theorem valueAtEps_derivationClass : valueAtEps (homClass derivationCycle) = 1 := by
  refine (congrArg (CommDGAlgCat.toZeroHomology closedOddDual) (Subtype.ext ?_)).trans
    (map_one (CommDGAlgCat.toZeroHomology closedOddDual))
  exact derivationCycle_universalDerivation oddVariable rfl

/-- A class of degree two of `ℚ[ε]` is determined by its value at `dε`, and every value occurs:
the classes are a free module of rank one over `H₀`. -/
theorem valueAtEps_bijective : Function.Bijective valueAtEps := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ξ hξ => ?_, fun a =>
    ⟨a • (homClass derivationCycle : DegreeTwoClass closedOddDual), by
      rw [map_smul, valueAtEps_derivationClass, smul_eq_mul, mul_one]⟩⟩
  induction ξ using QuotientAddGroup.induction_on with
  | H c =>
    let g : (differentials closedOddDual).carrier →+ closedOddDual.obj.carrier := c.1
    have hw : g (universalDerivation closedOddDual oddVariable) = 0 := by
      obtain ⟨y, -, hy⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hξ
      exact hy.symm.trans rfl
    have hb : ∀ b : closedOddDual.obj.carrier, ∃ r s : ℚ,
        b = algebraMap ℚ _ r + algebraMap ℚ _ s * oddVariable := fun b =>
      ⟨(dual b).fst, (dual b).snd, show dual b = algebraMap ℚ (DualNumber ℚ) (dual b).fst +
        algebraMap ℚ (DualNumber ℚ) (dual b).snd * dual oddVariable by
          ext <;> simp [dual, oddVariable, TrivSqZeroExt.algebraMap_eq_inl]⟩
    have hzero : ∀ u ∈ {u | ∃ a b : closedOddDual.obj.carrier,
        a • universalDerivation closedOddDual b = u}, g u = 0 := by
      rintro _ ⟨a, b, rfl⟩
      have hb0 : g (universalDerivation closedOddDual b) = 0 := by
        obtain ⟨r, s, rfl⟩ := hb b
        rw [map_add, DifferentialsSanity.universalDerivation_algebraMap, zero_add,
          DifferentialsSanity.universalDerivation_mul (SetLike.algebraMap_mem_graded _ s)
            oddVariable_mem, DifferentialsSanity.universalDerivation_algebraMap, smul_zero,
          smul_zero, add_zero]
        refine (c.2.1.2 (SetLike.algebraMap_mem_graded _ s) _).trans ?_
        rw [show c.1 (universalDerivation closedOddDual oddVariable) = 0 from hw, smul_zero,
          smul_zero]
        rfl
      induction a using DirectSum.Decomposition.inductionOn closedOddDual.obj.deg with
      | zero => rw [zero_smul]; exact map_zero g
      | add x y hx hy => rw [add_smul, map_add, hx, hy, add_zero]
      | @homogeneous m a =>
        refine (c.2.1.2 a.2 _).trans ?_
        rw [show c.1 (universalDerivation closedOddDual b) = 0 from hb0, smul_zero, smul_zero]
        rfl
    suffices hc : c = 0 by rw [hc]; rfl
    refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
    change g x = 0
    induction DifferentialsSanity.differentials_generated x using AddSubgroup.closure_induction with
    | mem u hu => exact hzero u hu
    | zero => exact map_zero g
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | neg u _ hu => rw [map_neg, hu, neg_zero]

/-- The functions on the singularities of the semifree algebra `ℚ[ε]`, the self-intersection of the
origin of a line: a polynomial ring over `H₀` in the class of `∂/∂ε`. -/
theorem exists_singularityRing_equiv_polynomial : IsSemifree closedOddDual ∧
    ∃ e : SingularityRing closedOddDual ≃ₐ[CommDGAlgCat.zeroHomology closedOddDual]
        Polynomial (CommDGAlgCat.zeroHomology closedOddDual),
      e (SymmetricAlgebra.ι _ _ (homClass derivationCycle)) = Polynomial.X := by
  let H := CommDGAlgCat.zeroHomology closedOddDual
  let ξ₀ : DegreeTwoClass closedOddDual := homClass derivationCycle
  let φ : SingularityRing closedOddDual →ₐ[H] Polynomial H :=
    SymmetricAlgebra.lift ((LinearMap.id (R := H) (M := H)).smulRight Polynomial.X ∘ₗ valueAtEps)
  let ψ : Polynomial H →ₐ[H] SingularityRing closedOddDual :=
    Polynomial.aeval (SymmetricAlgebra.ι H (DegreeTwoClass closedOddDual) ξ₀)
  have hφ : φ (SymmetricAlgebra.ι H _ ξ₀) = Polynomial.X := by
    rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, valueAtEps_derivationClass]
    simp
  refine ⟨DGExamples.isSemifree_closedOddDual, AlgEquiv.ofAlgHom φ ψ (Polynomial.algHom_ext ?_)
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => ?_)), hφ⟩
  · simpa [ψ] using hφ
  · have hξ : valueAtEps ξ • ξ₀ = ξ := valueAtEps_bijective.1 (by
      rw [map_smul, valueAtEps_derivationClass, smul_eq_mul, mul_one])
    change ψ (φ (SymmetricAlgebra.ι H _ ξ)) = SymmetricAlgebra.ι H _ ξ
    conv_rhs => rw [← hξ, map_smul]
    rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
      LinearMap.id_apply, map_smul, Polynomial.aeval_X]

/-- The class of one is not zero in `H₀(ℚ[ε])`. -/
theorem nontrivial_zeroHomology : Nontrivial (CommDGAlgCat.zeroHomology closedOddDual) :=
  Ideal.Quotient.nontrivial_iff.2 fun ht => by
    obtain ⟨y, -, hy⟩ := (ht ▸ Submodule.mem_top : (1 : CommDGAlgCat.zeroCycles closedOddDual) ∈
      CommDGAlgCat.zeroBoundaries closedOddDual)
    exact one_ne_zero (α := ℚ) (congrArg TrivSqZeroExt.fst (hy.symm.trans rfl))

/-- The powers of the class of `∂/∂ε` in the ring of functions on the singularities are non-zero
and all different: the ring is a polynomial ring in that direction, not an exterior one. -/
theorem pow_derivationClass : (∀ n : ℕ, SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology closedOddDual)
      (DegreeTwoClass closedOddDual) (homClass derivationCycle) ^ n ≠ 0) ∧
    Function.Injective fun n : ℕ => (SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology closedOddDual)
      (DegreeTwoClass closedOddDual) (homClass derivationCycle) ^ n : SingularityRing
          closedOddDual) := by
  have := nontrivial_zeroHomology
  obtain ⟨-, e, he⟩ := exists_singularityRing_equiv_polynomial
  refine ⟨fun n h => ?_, fun a b hab => ?_⟩
  · have := congrArg e h
    simp [map_pow, he, Polynomial.X_pow_eq_monomial] at this
  · have := congrArg e hab
    simpa [map_pow, he, Polynomial.X_pow_eq_monomial, Polynomial.monomial_eq_monomial_iff]
      using this

/-- A single class of degree two gives more functions than a finite module over `H₀`. -/
theorem exists_not_finite : ∃ (R : CommDGAlgCat.{0} ℚ) (_ : Fact (IsSemifree R))
    (ξ : DegreeTwoClass R),
    (∀ η, ∃ a : R.zeroHomology, a • ξ = η) ∧
      ¬ Module.Finite R.zeroHomology (SingularityRing R) := by
  obtain ⟨-, e, -⟩ := exists_singularityRing_equiv_polynomial
  refine ⟨closedOddDual, inferInstance, homClass derivationCycle, fun η =>
    ⟨valueAtEps η, valueAtEps_bijective.1 (by
      rw [map_smul, valueAtEps_derivationClass, smul_eq_mul, mul_one])⟩, fun h => ?_⟩
  have := nontrivial_zeroHomology
  exact Polynomial.not_finite (Module.Finite.equiv e.toLinearEquiv)

/-- The residue field has a non-zero endomorphism in degree `-2`, so the total module of maps is
not only the classes of degree zero. -/
theorem exists_totalHom_ne_zero : ∃ (R : CommDGAlgCat.{0} ℚ) (F : SemifreeModule R.obj)
    (y : homHomology F.toDGModule F.toDGModule (-2)),
    DirectSum.of (fun n => homHomology F.toDGModule F.toDGModule n) (-2) y ≠
      (0 : TotalHom F F) := by
  obtain ⟨f, hf, hfi⟩ := contractAtiyah_gen residueField derivationCycle
  refine ⟨closedOddDual, residueField, homClass f, fun hz => homClass_ne_zero f 1 (ne_of_eq_of_ne
      (b := 1) ?_ one_ne_zero) ?_⟩
  · refine (congrArg (fun c => (dual c).fst) (hfi (1 : ℕ) (0 : ℕ))).trans ?_
    refine (congrArg (fun c => (dual c).fst) (congrArg (fun e => derivationCycle.1
      (universalDerivation closedOddDual e)) Finsupp.single_eq_same)).trans ?_
    exact (congrArg TrivSqZeroExt.fst (derivationCycle_universalDerivation oddVariable rfl)).trans
        fst_one
  · exact DirectSum.of_injective (β := fun n => homHomology residueField.toDGModule
      residueField.toDGModule n) (-2) (hz.trans (map_zero _).symm)

/-- Maps of positive degree count, as those to a module with its generator in degree one. -/
theorem exists_nontrivial_totalHom : ∃ (R : CommDGAlgCat.{0} ℚ) (F G : SemifreeModule R.obj),
    (∀ n, n ≠ 0 → ∀ x ∈ F.toDGModule.deg n, x = 0) ∧
      (∀ n, n ≤ 0 → ∀ x ∈ G.toDGModule.deg n, x = 0) ∧ Nontrivial (TotalHom F G) := by
  let R := groundAlgebra.{0} ℚ
  let G : SemifreeModule R.obj := SemifreeModule.free R.obj fun _ : PUnit.{1} => 1
  refine ⟨R, SemifreeModule.unit R.obj, G,
    fun n hn x hx => Finsupp.ext fun i =>
      eq_zero_of_mem_groundDeg ℚ (show n - 0 ≠ 0 by omega) (hx i),
    fun n hn x hx => Finsupp.ext fun i =>
      eq_zero_of_mem_groundDeg ℚ (show n - 1 ≠ 0 by omega) (hx i), ?_⟩
  have hG (x : G.toDGModule.carrier) : G.toDGModule.d x = 0 := by
    induction x using Finsupp.induction_linear with
    | zero => exact map_zero G.toDGModule.d
    | add a b ha hb =>
      exact (map_add G.toDGModule.d a b).trans ((congrArg₂ (· + ·) ha hb).trans (add_zero 0))
    | single i c =>
      refine (SemifreeModule.extendD_single _ i c).trans ?_
      rw [show G.differential i = 0 from rfl, smul_zero, add_zero]
      exact Finsupp.single_zero i
  obtain ⟨e, -⟩ := exists_homHomology_unit_equiv (R := R) G.toDGModule 1
  let x : G.toDGModule.cycles 1 := ⟨(G.gen PUnit.unit).val, G.gen_mem PUnit.unit, hG _⟩
  refine nontrivial_of_ne (DirectSum.of _ 1 (e.symm (QuotientAddGroup.mk x))) 0 fun h => ?_
  have hx : (QuotientAddGroup.mk x : G.toDGModule.homology 1) = 0 := e.symm.injective
    ((DirectSum.of_injective (β := fun n => homHomology _ G.toDGModule n) 1
      (h.trans (map_zero _).symm)).trans (map_zero e.symm).symm)
  obtain ⟨y, -, hy⟩ := (mk_eq_zero_iff x).1 hx
  exact one_ne_zero (α := ℚ) (Finsupp.single_eq_same.symm.trans
    (DFunLike.congr_fun (F := PUnit.{1} →₀ ℚ) ((hG y).symm.trans hy).symm PUnit.unit))

/-- An algebra that consists of scalars has no differentials. -/
theorem differentials_eq_zero {k : Type} [CommRing k] {R : CommDGAlgCat.{0} k}
    (h : Function.Surjective (algebraMap k R.obj.carrier)) (x : (differentials R).carrier) :
    x = 0 := by
  induction DifferentialsSanity.differentials_generated x using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨a, b, rfl⟩ := hu
    obtain ⟨c, rfl⟩ := h b
    rw [DifferentialsSanity.universalDerivation_algebraMap, smul_zero]
  | zero => rfl
  | add u v _ _ hu hv => rw [hu, hv, add_zero]
  | neg u _ hu => rw [hu, neg_zero]

/-- A ground ring has no differentials, so no class of degree two. -/
theorem subsingleton_degreeTwoClass_groundAlgebra (k : Type) [CommRing k]
    [Fact (IsSemifree (groundAlgebra.{0} k))] :
    Subsingleton (DegreeTwoClass (groundAlgebra.{0} k)) := by
  have hx := differentials_eq_zero (R := groundAlgebra.{0} k) fun b => ⟨b, rfl⟩
  refine ⟨fun a b => ?_⟩
  induction a using QuotientAddGroup.induction_on with
  | H a => induction b using QuotientAddGroup.induction_on with
    | H b => exact congrArg _ (Subtype.ext (AddMonoidHom.ext fun x => by
        rw [hx x]; exact (map_zero a.1).trans (map_zero b.1).symm))

/-- A surjective map of dg algebras with acyclic kernel is a quasi-isomorphism. -/
theorem isQuasiIso_of_exists_primitive {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}
    {f : A ⟶ B} (hf : Function.Surjective f.hom.toAlgHom)
    (h : ∀ a, f.hom.toAlgHom a = 0 → A.obj.d a = 0 →
      ∃ c, f.hom.toAlgHom c = 0 ∧ A.obj.d c = a) : DGAlgCat.IsQuasiIso f.hom := by
  have hs (n : ℤ) (b) (hb : b ∈ B.obj.deg n) : ∃ a ∈ A.obj.deg n, f.hom.toAlgHom a = b := by
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨decompose A.obj.deg a n, (decompose A.obj.deg a n).2,
      (map_decompose f a n).trans (decompose_of_mem_same _ hb)⟩
  have hk (n : ℤ) (a) (ha : a ∈ A.obj.deg (n - 1)) (hfa : f.hom.toAlgHom a = 0)
      (hda : A.obj.d a = 0) : ∃ c ∈ A.obj.deg n, f.hom.toAlgHom c = 0 ∧ A.obj.d c = a := by
    obtain ⟨c, hc, rfl⟩ := h a hfa hda
    refine ⟨decompose A.obj.deg c n, (decompose A.obj.deg c n).2, ?_, ?_⟩
    · rw [map_decompose, hc, decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
    · rw [d_decompose, decompose_of_mem_same _ ha]
  have hd (C : CommDGAlgCat.{u} k) {i j : ℤ} (h : j + 1 = i) (x : C.obj.deg i) :
      ((C.obj.toChainComplex.d i j).hom x : C.obj.deg j).1 = C.obj.d x.1 :=
    Sanity.coe_toChainComplex_d C.obj h x
  refine ⟨fun n => (HomologicalComplex.moduleCat_quasiIsoAt_iff (DGAlgCat.Hom.toChainMap f.hom)
    (n + 1) n (n - 1) (ChainComplex.prev ℤ n) (ChainComplex.next ℤ n)).2
      ⟨fun (z : B.obj.deg n) hz => ?_, fun (x : A.obj.deg n) (w : B.obj.deg (n + 1)) hx hw => ?_⟩⟩
  · obtain ⟨a, ha, hab⟩ := hs n z.1 z.2
    obtain ⟨c, hc, hfc, hdc⟩ := hk n (A.obj.d a) (A.obj.d_mem ha) (by
      rw [f.hom.map_d, hab]
      exact (hd B (sub_add_cancel n 1) z).symm.trans (congrArg Subtype.val hz)) (A.obj.d_d a)
    refine ⟨(⟨a - c, sub_mem ha hc⟩ : A.obj.deg n), 0, Subtype.ext
      ((hd A (sub_add_cancel n 1) _).trans ?_), Subtype.ext ?_⟩
    · exact (map_sub A.obj.d a c).trans (sub_eq_zero.2 hdc.symm)
    · rw [map_zero, add_zero]
      exact ((map_sub f.hom.toAlgHom a c).trans (by rw [hfc, sub_zero, hab])).symm
  · obtain ⟨a, ha, hab⟩ := hs (n + 1) w.1 w.2
    obtain ⟨c, hc, -, hdc⟩ := hk (n + 1) (x.1 - A.obj.d a)
      (by simpa using sub_mem x.2 (by simpa using A.obj.d_mem ha))
      (by rw [map_sub, f.hom.map_d, hab, sub_eq_zero]
          exact (congrArg Subtype.val hw).trans (hd B rfl w))
      (by rw [map_sub, A.obj.d_d, sub_zero]
          exact (hd A (sub_add_cancel n 1) x).symm.trans (congrArg Subtype.val hx))
    exact ⟨(⟨a + c, add_mem ha hc⟩ : A.obj.deg (n + 1)), Subtype.ext (((map_add A.obj.d a c).trans
      (by rw [hdc, add_sub_cancel])).symm.trans (hd A rfl ⟨a + c, _⟩).symm)⟩

/-- The classes of degree two of the semifree model of the zero locus of `f₁, …, fₘ` in affine space
are the cokernel of the Jacobian matrix. If the equations form a regular sequence, the model is
quasi-isomorphic to the ring that they define, so these are the classes of a scheme. -/
theorem degreeTwoClass_zeroLocus {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]
    {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k) :
    Nonempty (((Fin m → (Koszul.algebra f).zeroHomology) ⧸
        Submodule.span (Koszul.algebra f).zeroHomology (Set.range fun l j =>
          Presentation.classMap (Koszul.coordinate f) (MvPolynomial.pderiv l (f j))))
      ≃ₗ[(Koszul.algebra f).zeroHomology] DegreeTwoClass (Koszul.algebra f)) ∧
    (RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) k) (List.ofFn f) →
      ∃ π : Koszul.algebra f ⟶
          ofAlgebra k (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)),
        DGAlgCat.IsQuasiIso π.hom) := by
  refine ⟨exists_degreeTwoClass_equiv_jacobian f, fun hf => ?_⟩
  obtain ⟨π, hπ, h⟩ := Koszul.exists_surjective_ofAlgebra f hf
    (φ := Ideal.Quotient.mkₐ k (Ideal.span (Set.range f))) Ideal.Quotient.mk_surjective
    (Ideal.mk_ker (I := Ideal.span (Set.range f)))
  exact ⟨π, isQuasiIso_of_exists_primitive hπ h⟩

/-- Affine space has no class of degree two. -/
theorem subsingleton_degreeTwoClass_affineSpace {k : Type u} [CommRing k] [Algebra ℚ k]
    [IsNoetherianRing k] {n : ℕ} (f : Fin 0 → MvPolynomial (Fin n) k) :
    Subsingleton (DegreeTwoClass (Koszul.algebra f)) :=
  let ⟨e⟩ := exists_degreeTwoClass_equiv_jacobian f
  e.toEquiv.symm.subsingleton

/-- Quasi-isomorphic semifree models have the same classes of degree two, so that these belong to
the affine dg scheme and not to its model. -/
theorem exists_degreeTwoClass_equiv {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]
    {A B : {R : CommDGAlgCat.{u} k // IsSemifree R}} [Algebra.FiniteType k A.1.zeroHomology]
    [Algebra.FiniteType k B.1.zeroHomology] (hqA : IsQuasiSmoothAlgebra A)
    (hqB : IsQuasiSmoothAlgebra B) {f : A.1 ⟶ B.1}
    (hf : DGAlgCat.IsQuasiIso f.hom) :
    ∃ e : DegreeTwoClass A.1 ≃+ DegreeTwoClass B.1,
      (∀ a ξ, e (a • ξ) = zeroHomologyMap f a • e ξ) ∧ ∀ ξ, IsRelatedClass f ξ (e ξ) := by
  have h0 : Function.Bijective (homologyZeroMap f) :=
    (Function.Bijective.of_comp_iff _ (zeroDegreeClass_bijective (A := A.1))).1
      ((zeroDegreeClass_bijective (A := B.1)).comp (Sanity.bijective_homologyModuleMap hf 0))
  have hb : Function.Bijective (zeroHomologyMap f) := by
    convert ((zeroClassEquiv B.1).symm.bijective.comp h0).comp
      (zeroClassEquiv A.1).bijective using 1
    exact funext fun r => ((zeroClassEquiv B.1).symm_apply_apply _).symm.trans
      (congrArg (zeroClassEquiv B.1).symm (zeroClassEquiv_zeroHomologyMap f r))
  have hflat : IsFlatMap f :=
    (Sanity.isFaithfullyFlatMap_of_isQuasiIso hf).imp_left RingHom.FaithfullyFlat.flat
  have hs : (zeroHomologyMap f).toRingHom.Smooth :=
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 (RingHom.Etale.of_bijective hb)).2
  obtain ⟨hex, hspan⟩ := exists_isRelatedClass_and_span_eq_top A.2 B.2 hqA hqB hflat hs
  choose r hr using hex
  have huniq : ∀ {ξ η}, IsRelatedClass f ξ η → r ξ = η :=
    fun h => eq_of_isRelatedClass_of_smooth A.2 B.2 hqA hqB hflat hs (hr _) h
  have hadd : ∀ ξ ζ, r (ξ + ζ) = r ξ + r ζ := fun ξ ζ => huniq (isRelatedClass_add (hr ξ) (hr ζ))
  have hsmul : ∀ a ξ, r (a • ξ) = zeroHomologyMap f a • r ξ := fun a ξ => by
    rw [huniq (isRelatedClass_smul a (hr ξ)), mapZeroHomology_eq_zeroHomologyMap]
  let l : DegreeTwoClass A.1 →+ DegreeTwoClass B.1 := AddMonoidHom.mk' r hadd
  let φ := RingEquiv.ofBijective (zeroHomologyMap f) hb
  refine ⟨AddEquiv.ofBijective l ⟨(injective_iff_map_eq_zero l).2 fun ξ h => ?_, fun η => ?_⟩,
    hsmul, hr⟩
  · let : Module A.1.zeroHomologyᵐᵒᵖ (DegreeTwoClass A.1) :=
      Module.compHom _ ((RingHom.id A.1.zeroHomology).fromOpposite fun _ _ => mul_comm _ _)
    have : IsCentralScalar A.1.zeroHomology (DegreeTwoClass A.1) := ⟨fun _ _ => rfl⟩
    have key := sum_mul_eq_zero_of_sum_smul_eq_zero A.2 B.2 hqA
      ((inlHom A.1.zeroHomology (DegreeTwoClass A.1)).comp φ.symm.toRingHom)
      (inrHom A.1.zeroHomology (DegreeTwoClass A.1)).toAddMonoidHom (fun a ξ => ?_)
      (fun _ : Unit => 1) (fun _ => ξ) (fun _ => r ξ) (fun _ => hr ξ) ?_
    · refine inr_injective (R := A.1.zeroHomology) ?_
      rw [inr_zero, ← key, Fintype.sum_unique, map_one, one_mul]
      rfl
    · show inr (a • ξ) = inl (φ.symm (φ a)) * inr ξ
      rw [φ.symm_apply_apply, inl_mul_inr]
    · rw [Fintype.sum_unique, one_smul]
      exact h
  · have h : η ∈ Submodule.span B.1.zeroHomology {ξ' | ∃ ξ, IsRelatedClass f ξ ξ'} :=
      hspan ▸ Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem x h =>
      obtain ⟨ξ, h⟩ := h
      exact ⟨ξ, huniq h⟩
    | zero => exact ⟨0, map_zero l⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add l a b⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hb.2 c
      exact ⟨c • a, hsmul c a⟩

/-- The dual numbers are the polynomials in one variable modulo its square. -/
theorem aeval_eps : Function.Surjective
      (MvPolynomial.aeval fun _ => DualNumber.eps : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] DualNumber ℚ) ∧
    RingHom.ker (MvPolynomial.aeval fun _ => DualNumber.eps :
        MvPolynomial (Fin 1) ℚ →ₐ[ℚ] DualNumber ℚ) =
      Ideal.span (Set.range DGExamples.doublePoint) := by
  have h (a b : ℚ) (q : MvPolynomial (Fin 1) ℚ) : MvPolynomial.aeval (fun _ => DualNumber.eps)
      (MvPolynomial.C a + (MvPolynomial.C b + q * MvPolynomial.X 0) * MvPolynomial.X 0) =
        (inl a + inr b : DualNumber ℚ) := by
    simp only [map_add, map_mul, MvPolynomial.aeval_X, add_mul, mul_assoc, DualNumber.eps_mul_eps,
      mul_zero, add_zero, MvPolynomial.aeval_C]
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  refine ⟨fun x => ⟨_, (h x.fst x.snd 0).trans (inl_fst_add_inr_snd_eq x)⟩,
    le_antisymm (fun p hp => ?_) (Ideal.span_le.2 ?_)⟩
  · obtain ⟨q, hq⟩ := DGExamples.exists_eq_C_add_mul_X p
    obtain ⟨r, hr⟩ := DGExamples.exists_eq_C_add_mul_X q
    rw [hq, hr, RingHom.mem_ker] at hp
    have h0 := (h _ _ r).symm.trans hp
    have h1 : MvPolynomial.constantCoeff p = 0 := by simpa using congrArg fst h0
    have h2 : MvPolynomial.constantCoeff q = 0 := by simpa using congrArg snd h0
    rw [hq, hr, h1, h2, map_zero, zero_add, zero_add, mul_assoc, ← pow_two]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
  · rintro _ ⟨_, rfl⟩
    simp [RingHom.mem_ker, pow_two, DualNumber.eps_mul_eps]

/-- The ring `ℚ[x]/(x²)` of the double point, placed in degree zero, is not semifree. Its semifree
model is quasi-isomorphic to it and has one class of degree two up to rational multiples, which the
coordinate kills: a polynomial acts by its value at the origin. -/
theorem degreeTwoClass_doublePoint : ¬ IsSemifree (ofAlgebra ℚ (DualNumber ℚ)) ∧
    (∃ π : Koszul.algebra DGExamples.doublePoint ⟶ ofAlgebra ℚ (DualNumber ℚ),
      DGAlgCat.IsQuasiIso π.hom) ∧
    ∃ e : DegreeTwoClass (Koszul.algebra DGExamples.doublePoint) ≃+ ℚ, ∀ p ξ,
      e (Presentation.classMap (Koszul.coordinate DGExamples.doublePoint) p • ξ) =
        MvPolynomial.constantCoeff p * e ξ := by
  refine ⟨not_isSemifree_ofAlgebra ?_, ?_, DGExamples.exists_degreeTwoClass_doublePoint_equiv⟩
  · change 1 < Module.finrank ℚ (ℚ × ℚ)
    simp
  · obtain ⟨π, hπ, h⟩ := Koszul.exists_surjective_ofAlgebra DGExamples.doublePoint (by
      rw [List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
      exact (IsRegular.of_ne_zero (pow_ne_zero 2 (MvPolynomial.X_ne_zero 0))).left)
      aeval_eps.1 aeval_eps.2
    exact ⟨π, isQuasiIso_of_exists_primitive hπ h⟩

/-- The functions on the singularities of the double point are the polynomials over `ℚ[x]/(x²)` in
its class of degree two, modulo the product of that class with `x`. -/
theorem singularityRing_doublePoint :
    ∃ (ξ : DegreeTwoClass (Koszul.algebra DGExamples.doublePoint))
      (e : SingularityRing (Koszul.algebra DGExamples.doublePoint)
        ≃ₐ[(Koszul.algebra DGExamples.doublePoint).zeroHomology]
          Polynomial (Koszul.algebra DGExamples.doublePoint).zeroHomology ⧸ Ideal.span
            {Polynomial.C (Presentation.classMap (Koszul.coordinate DGExamples.doublePoint)
              (MvPolynomial.X 0)) * Polynomial.X}),
      e (SymmetricAlgebra.ι _ _ ξ) = Ideal.Quotient.mk _ Polynomial.X :=
  DGExamples.exists_singularityRing_doublePoint_equiv

/-- The functions on the singularities of a derived zero locus form a Noetherian ring, and the
total module of maps between two coherent modules is finitely generated over it. -/
theorem finite_zeroLocus {k : Type u} [Field k] [Algebra ℚ k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) : IsNoetherianRing (SingularityRing (Koszul.algebra f)) ∧
      ∀ F G : SemifreeModule (Koszul.algebra f).obj, F.toDGModule.IsCoherent →
        G.toDGModule.IsCoherent →
          Module.Finite (SingularityRing (Koszul.algebra f)) (TotalHom F G) :=
  have : Algebra.FiniteType k (Koszul.algebra f).zeroHomology :=
    Algebra.FiniteType.of_surjective (Presentation.classMap (Koszul.coordinate f))
      (Koszul.classMap_surjective f)
  ⟨isNoetherianRing_singularityRing_koszul f, fun _ _ =>
    finite_totalHom_of_isCoherent (isSemifree_koszul f) (isPerfectOfTorAmplitude_koszul f)⟩

section General

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

section Semifree

variable [Fact (IsSemifree R)]

/-- Without non-zero classes of degree two the singularity ring is `H₀`. -/
theorem singularityRing_algebraMap_surjective [Subsingleton (DegreeTwoClass R)] :
    Function.Surjective (algebraMap (CommDGAlgCat.zeroHomology R) (SingularityRing R)) := by
  intro x
  induction x using SymmetricAlgebra.induction with
  | algebraMap a => exact ⟨a, rfl⟩
  | ι ξ => exact ⟨0, by rw [Subsingleton.elim ξ 0, map_zero, map_zero]⟩
  | mul a b ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    exact ⟨p * q, map_mul _ p q⟩
  | add a b ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    exact ⟨p + q, map_add _ p q⟩

/-- The singularity ring is commutative: classes of degree two commute. -/
theorem ι_mul_comm (ξ η : DegreeTwoClass R) :
    SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ *
        SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) η =
      (SymmetricAlgebra.ι _ _ η * SymmetricAlgebra.ι _ _ ξ : SingularityRing R) :=
  mul_comm _ _

/-- Without non-zero classes of degree two the singularity ring is finite if `H₀` is. -/
theorem finite_singularityRing [Subsingleton (DegreeTwoClass R)]
    [Finite (CommDGAlgCat.zeroHomology R)] : Finite (SingularityRing R) :=
  Finite.of_surjective _ singularityRing_algebraMap_surjective

/-- The ring is graded: it is the direct sum of the sums of products of `p` classes of degree two,
for all `p`. -/
theorem isInternal_pow_range_ι : DirectSum.IsInternal fun p : ℕ =>
    LinearMap.range (SymmetricAlgebra.ι R.zeroHomology (DegreeTwoClass R)) ^ p :=
  isInternal_degreePart R

/-- The ring acts through the centre, as the even part of Hochschild cohomology does: composition of
maps of any degrees between semifree modules is linear over it on both sides. -/
theorem exists_comp_smul (F G H : SemifreeModule R.obj) :
    ∃ c : TotalHom G H →+ TotalHom F G →+ TotalHom F H,
      (∀ {m n l : ℤ} (h : n + m = l) (y : homHomology G.toDGModule H.toDGModule m)
        (x : homHomology F.toDGModule G.toDGModule n),
          c (DirectSum.of _ m y) (DirectSum.of _ n x) = DirectSum.of _ l (homComp h y x)) ∧
      ∀ (s : SingularityRing R) y x, c (s • y) x = s • c y x ∧ c y (s • x) = s • c y x :=
  ⟨TotalHom.comp, TotalHom.comp_of, fun s y x =>
    ⟨TotalHom.smul_comp s y x, TotalHom.comp_smul s y x⟩⟩

end Semifree

/-- Maps of degree `n` from the free module on one generator to a module are the homology of that
module in degree `n`, by the value at the generator. -/
theorem totalHom_unit (G : SemifreeModule R.obj) :
    ∃ e : TotalHom (SemifreeModule.unit R.obj) G ≃ₗ[R.zeroHomology] ⨁ n, G.toDGModule.homology n,
      ∀ (n : ℤ) (f : homCycles (SemifreeModule.unit R.obj).toDGModule G.toDGModule n)
        (x : G.toDGModule.cycles n),
        x.1 = f.1 ((SemifreeModule.unit R.obj).gen PUnit.unit).val →
          e (DirectSum.of (homHomology (SemifreeModule.unit R.obj).toDGModule G.toDGModule) n
            (homClass f)) = DirectSum.of G.toDGModule.homology n (QuotientAddGroup.mk x) := by
  choose e he using exists_homHomology_unit_equiv (R := R) G.toDGModule
  refine ⟨DFinsupp.mapRange.linearEquiv e, fun n f x hx => ?_⟩
  obtain rfl : x = unitValue _ _ f := Subtype.ext hx
  exact (DFinsupp.mapRange_single (hf := fun i => map_zero (e i))).trans (congrArg _ (he n f))

/-- Every total module of maps into a module without generators is zero. -/
theorem subsingleton_totalHom (F G : SemifreeModule R.obj) [IsEmpty G.basis] :
    Subsingleton (TotalHom F G) :=
  have : Subsingleton G.toDGModule.carrier :=
    inferInstanceAs (Subsingleton (G.basis →₀ R.obj.carrier))
  have : ∀ n, Subsingleton (homHomology F.toDGModule G.toDGModule n) := fun n =>
    ⟨fun a b => by
      induction a using QuotientAddGroup.induction_on with
      | H a => induction b using QuotientAddGroup.induction_on with
        | H b => exact congrArg _ (Subtype.ext (AddMonoidHom.ext fun x => Subsingleton.elim _ _))⟩
  ⟨fun a b => DFinsupp.ext fun n => Subsingleton.elim _ _⟩

end General

end DerivedGeometry.DG.SingularityRingSanity
