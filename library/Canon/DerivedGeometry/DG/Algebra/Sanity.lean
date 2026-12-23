import Canon.DerivedGeometry.DG.Algebra
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.PolynomialForms.Sanity
import Canon.AlgebraicTopology.Quasicategory.DGAlgebra.Sanity
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ConservativeEquivalence
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.DGExamples.OddGenerator
import Canon.Lemmas.DerivedGeometry.DGExamples.OddPolynomial
import Canon.Lemmas.SatakeTheory.DerivedFoundations.GroundMaps
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Canon.InfinityCat.CoherentNerve
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Checks of semifree commutative dg algebras and their infinity-category

The ground ring is semifree on no generator and the dual numbers with `ε` in degree `1` on one odd
generator; forms on the interval are not, having a negative degree, nor is `ℚ × ℚ` in degree
zero, nor the polynomials over `𝔽₂` in a variable of degree one, whose square is not zero.  The
maps of the simplicial category of semifree algebras are the maps of dg algebras, the simplices of
maps from `R` to `S` are the maps `R → S ⊗ Ω(Δᵐ)` and the ground ring is initial.  The vertices of
the infinity-category are the semifree algebras and every map of dg algebras gives an edge.  Over a
`ℚ`-algebra the mapping spaces are Kan complexes, the nerve is a quasicategory and every connective
algebra has a semifree resolution; the mapping spaces are not discrete, as distinct maps may be
homotopic.
-/

namespace DerivedGeometry.DGAlgebraSanity

universe u

open CategoryTheory Opposite Simplicial DGAlgCat.Sanity
open DGExamples (oddDual oddEps_mem)

section Semifree

variable (k : Type u) [CommRing k]

/-- The forms on the point, that is the ground ring, are semifree on no generator. -/
theorem isSemifree_forms_zero : IsSemifree ((polynomialForms k).obj (op ⦋0⦌)) := by
  classical
  refine ⟨PEmpty.{u + 1}, inferInstance,
    fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, ?_⟩
  let e : k ≃ₗ[k] PolynomialForm k 0 := LinearEquiv.ofBijective
    (Algebra.linearMap k (PolynomialForm k 0)) (PolynomialFormsSanity.forms_zero_bijective k)
  refine ⟨((Module.Basis.singleton PUnit.{1} k).map e).reindex
    { toFun := fun _ => ⟨0, fun i => i.elim⟩
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Subsingleton.elim _ _) }, fun i => ?_⟩
  show _ = orderedMonomial (A := PolynomialForm k 0) (fun i : PEmpty.{u + 1} => i.elim) i.1
  rw [Subsingleton.elim i.1 0]
  refine Eq.trans ?_ (show (1 : PolynomialForm k 0) =
    orderedMonomial (A := PolynomialForm k 0) (fun i : PEmpty.{u + 1} => i.elim) 0 from
      (by simp [orderedMonomial]))
  exact (Module.Basis.reindex_apply _ _ _).trans ((Module.Basis.map_apply _ _ _).trans
    ((congrArg e (Module.Basis.singleton_apply _ _ _)).trans
      (map_one (algebraMap k (PolynomialForm k 0)))))

/-- A semifree algebra has no elements of negative degree, as all monomials in generators of
nonnegative degree have nonnegative degree. -/
theorem deg_eq_bot_of_neg {R : CommDGAlgCat.{u} k} (h : IsSemifree R) {n : ℤ} (hn : n < 0) :
    R.obj.deg n = ⊥ := by
  classical
  obtain ⟨ι, _, x, deg, hx, -, b, hb⟩ := h
  have hpow : ∀ (i : ι) (e : ℕ), x i ^ e ∈ R.obj.deg (e • (deg i : ℤ)) := fun i e =>
    SetLike.pow_mem_graded e (hx i)
  have hmon : ∀ e, ∃ m : ℕ, orderedMonomial x e ∈ R.obj.deg (m : ℤ) := by
    intro e
    unfold orderedMonomial
    induction e.support.sort (· ≤ ·) with
    | nil => exact ⟨0, by simpa using SetLike.one_mem_graded R.obj.deg⟩
    | cons i l ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨e i * deg i + m, ?_⟩
      rw [List.map_cons, List.prod_cons]
      convert SetLike.mul_mem_graded (hpow i (e i)) hm using 2
      simp
  have htop : (⊤ : Submodule k R.obj.carrier) ≤ ⨆ (j : ℤ) (_ : j ≠ n), R.obj.deg j := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    obtain ⟨m, hm⟩ := hmon e.1
    rw [hb]
    exact Submodule.mem_iSup_of_mem (m : ℤ) (Submodule.mem_iSup_of_mem (by omega) hm)
  have hd := (DirectSum.Decomposition.isInternal R.obj.deg).submodule_iSupIndep n
  exact eq_bot_iff.2 fun y hy => by
    simpa using Submodule.disjoint_def.1 hd y hy (htop trivial)

/-- The forms on the interval are not semifree. -/
theorem not_isSemifree_interval [Nontrivial k] :
    ¬ IsSemifree ((polynomialForms k).obj (op ⦋1⦌)) := fun h => by
  have h' : (PolynomialFormsSanity.forms k 1).deg (-1) = ⊥ :=
    deg_eq_bot_of_neg k h (by omega)
  exact PolynomialFormsSanity.dt_ne_zero k (0 : Fin 1)
    ((Submodule.mem_bot k).1 (h'.le (PolynomialFormsSanity.dt_mem_deg k (0 : Fin 1))))

end Semifree

/-- The dual numbers with `ε` of degree `1` are semifree on one odd generator. -/
theorem isSemifree_oddDual : IsSemifree oddDual := by
  classical
  let J := {e : PUnit.{1} →₀ ℕ // ∀ i : PUnit.{1}, Odd 1 → e i ≤ 1}
  let v : J → DualNumber ℚ := fun e => orderedMonomial (fun _ : PUnit.{1} => DualNumber.eps) e.1
  have hv : ∀ e : J, v e = DualNumber.eps ^ (e.1 PUnit.unit) := fun e => by
    simp only [v, orderedMonomial]
    by_cases h : e.1 PUnit.unit = 0
    · have : e.1 = 0 := Finsupp.ext fun _ => h
      simp [this]
    · have : e.1.support = {PUnit.unit} := by ext; simpa using h
      simp [this]
  let f : Fin 2 ≃ J :=
    { toFun := fun j => ⟨Finsupp.single PUnit.unit j.1, fun _ _ => by
        rw [Finsupp.single_eq_same]; omega⟩
      invFun := fun e => ⟨e.1 PUnit.unit, Nat.lt_succ_of_le (e.2 _ odd_one)⟩
      left_inv := fun j => by ext; simp
      right_inv := fun e => Subtype.ext (Finsupp.ext fun i => by simp) }
  have hl : LinearIndependent ℚ v := by
    rw [← linearIndependent_equiv f, Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Function.comp_apply, hv] at hg
    have h0 := congrArg TrivSqZeroExt.fst hg
    have h1 := congrArg TrivSqZeroExt.snd hg
    simp [f] at h0 h1
    exact Fin.forall_fin_two.2 ⟨h0, h1⟩
  have hs : ⊤ ≤ Submodule.span ℚ (Set.range v) := fun x _ => by
    have : x = x.fst • v (f 0) + x.snd • v (f 1) := by
      rw [hv, hv]
      ext <;> simp [f]
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  exact ⟨PUnit, inferInstance, fun _ => DualNumber.eps, fun _ => 1, fun _ => oddEps_mem,
    fun _ _ => DualNumber.eps_mul_eps,
    Module.Basis.mk hl hs, fun e => Module.Basis.mk_apply hl hs e⟩

/-- A product of two copies of `ℚ` in degree zero, as a commutative dg algebra. -/
noncomputable def pointPair : CommDGAlgCat.{0} ℚ where
  obj := ofAlgebra ℚ (ℚ × ℚ)
  property {m n x y} hx hy := by
    show x * y = _ • (y * x)
    by_cases hm : m = 0
    · simp [hm, mul_comm]
    · simp only [degZero, hm, if_false, Submodule.mem_bot] at hx
      simp [hx]

/-- A product of two copies of `ℚ` in degree zero is not semifree: a free algebra of finite
dimension in degree zero has no generator. -/
theorem not_isSemifree_pointPair : ¬ IsSemifree pointPair := by
  classical
  rintro ⟨ι, _, x, deg, hx, -, b, hb⟩
  have : Finite {e : ι →₀ ℕ // ∀ i, Odd (deg i) → e i ≤ 1} :=
    Module.Finite.finite_basis (R := ℚ) (M := ℚ × ℚ) b
  have hcard := Module.finrank_eq_nat_card_basis b
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have : Nat.card {e : ι →₀ ℕ // ∀ i, Odd (deg i) → e i ≤ 1} = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨⟨0, fun i => by simp⟩⟩⟩
    rw [this] at hcard
    change Module.finrank ℚ (ℚ × ℚ) = 1 at hcard
    simp at hcard
  · have hd : deg i = 0 := by
      by_contra hne
      have h0 : x i = 0 := by
        have h := hx i
        change x i ∈ degZero ℚ (ℚ × ℚ) (deg i : ℤ) at h
        simp only [degZero, Nat.cast_eq_zero, hne, if_false] at h
        exact (Submodule.mem_bot ℚ).1 h
      have h1 : ∀ j, Odd (deg j) → Finsupp.single i 1 j ≤ 1 := fun j _ => by
        rw [Finsupp.single_apply]; split <;> omega
      refine b.ne_zero ⟨Finsupp.single i 1, h1⟩ ?_
      rw [hb]
      simp [orderedMonomial, h0]
    have hmem : ∀ n : ℕ, ∀ j, Odd (deg j) → Finsupp.single i n j ≤ 1 := fun n j hj => by
      rcases eq_or_ne i j with rfl | hij
      · simp [hd] at hj
      · simp [Finsupp.single_eq_of_ne hij.symm]
    have : Finite ℕ := Finite.of_injective (fun n => (⟨_, hmem n⟩ :
      {e : ι →₀ ℕ // ∀ i, Odd (deg i) → e i ≤ 1})) fun n m h =>
        Finsupp.single_injective i (congrArg Subtype.val h)
    exact not_finite ℕ

/-- The polynomials over `𝔽₂` in a variable of degree one are not semifree: an odd generator of a
semifree algebra squares to zero, and this algebra has no zero divisors. -/
theorem not_isSemifree_oddPolynomial : ¬ IsSemifree DGExamples.oddPolynomial := by
  classical
  rintro ⟨ι, _, x, deg, hx, hsq, b, hb⟩
  let D := DGExamples.oddPolynomial.obj.deg
  have heven : ∀ i, Even (deg i) := fun i => by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h0 : x i = 0 :=
      (mul_self_eq_zero (M₀ := AddMonoidAlgebra (ZMod 2) ℕ) (a := x i)).1 (hsq i hodd)
    have h1 : ∀ j, Odd (deg j) → Finsupp.single i 1 j ≤ 1 := fun j _ => by
      rw [Finsupp.single_apply]; split <;> omega
    refine b.ne_zero ⟨Finsupp.single i 1, h1⟩ ?_
    rw [hb]
    simp [orderedMonomial, h0]
  have hmon : ∀ e, ∃ m : ℕ, orderedMonomial x e ∈ D ((2 * m : ℕ) : ℤ) := by
    intro e
    unfold orderedMonomial
    induction e.support.sort (· ≤ ·) with
    | nil => exact ⟨0, by simpa using SetLike.one_mem_graded D⟩
    | cons i l ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨a, ha⟩ := heven i
      refine ⟨e i * a + m, ?_⟩
      rw [List.map_cons, List.prod_cons]
      convert SetLike.mul_mem_graded (SetLike.pow_mem_graded (e i) (hx i)) hm using 2
      rw [ha]
      push_cast
      ring
  have htop : (⊤ : Submodule (ZMod 2) DGExamples.oddPolynomial.obj.carrier) ≤
      ⨆ (j : ℤ) (_ : j ≠ 1), D j := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    obtain ⟨m, hm⟩ := hmon e.1
    rw [hb]
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (by omega) hm)
  exact AddMonoidAlgebra.single_ne_zero.2 one_ne_zero (Submodule.disjoint_def.1
    ((DirectSum.Decomposition.isInternal D).submodule_iSupIndep 1) _
    DGExamples.oddVariable_mem (htop trivial))

section Maps

variable {k : Type u} [CommRing k]

/-- The forms on the point add nothing: `a ↦ a ⊗ 1` is bijective. -/
theorem tensorLeft_point_bijective (S : CommDGAlgCat.{u} k) :
    Function.Bijective
      (CommDGAlgCat.tensorLeft S ((polynomialForms k).obj (op ⦋0⦌))).hom.toAlgHom := by
  let P : CommDGAlgCat.{u} k := (polynomialForms k).obj (op ⦋0⦌)
  let e : k ≃ₗ[k] PolynomialForm k 0 := LinearEquiv.ofBijective
    (Algebra.linearMap k (PolynomialForm k 0)) (PolynomialFormsSanity.forms_zero_bijective k)
  let r : CommDGAlgCat.TensorCarrier S P →ₗ[k] S.obj.carrier :=
    (TensorProduct.rid k S.obj.carrier).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id e.symm.toLinearMap ∘ₗ
      (GradedTensorProduct.of k S.obj.deg P.obj.deg).symm.toLinearMap
  have hr : ∀ (a : S.obj.carrier) (c : k),
      r (CommDGAlgCat.tm a (e c : P.obj.carrier)) = c • a := fun a c => by
    show TensorProduct.rid k _ (a ⊗ₜ e.symm (e c)) = _
    rw [e.symm_apply_apply, TensorProduct.rid_tmul]
  refine Function.bijective_iff_has_inverse.2 ⟨r, fun a => ?_, fun z => ?_⟩
  · show r (CommDGAlgCat.tm a 1) = a
    rw [show (1 : P.obj.carrier) = e 1 from (map_one (algebraMap k (PolynomialForm k 0))).symm,
      hr, one_smul]
  · show CommDGAlgCat.tm (r z) 1 = z
    induction z using CommDGAlgCat.tensor_induction with
    | h0 => rw [map_zero, CommDGAlgCat.zero_tm]
    | hadd z z' hz hz' => rw [map_add, CommDGAlgCat.add_tm, hz, hz']
    | h i j a b ha hb =>
      obtain ⟨c, rfl⟩ := e.surjective b
      rw [hr, CommDGAlgCat.smul_tm]
      refine ((CommDGAlgCat.tm_smul c a 1).symm).trans (congrArg (CommDGAlgCat.tm a) ?_)
      exact (Algebra.algebraMap_eq_smul_one (A := PolynomialForm k 0) c).symm

/-- A map of dg algebras, tensored with the forms. -/
noncomputable def tensorFormsMap {R S : CommDGAlgCat.{u} k} (ψ : R ⟶ S) :
    tensorForms R ⟶ tensorForms S where
  app a := CommDGAlgCat.tensorMap ψ (𝟙 ((polynomialForms k).obj a))
  naturality a b f := by
    show CommDGAlgCat.tensorMap (𝟙 R) ((polynomialForms k).map f) ≫ CommDGAlgCat.tensorMap ψ _ =
      CommDGAlgCat.tensorMap ψ _ ≫ CommDGAlgCat.tensorMap (𝟙 S) ((polynomialForms k).map f)
    rw [← CommDGAlgCat.tensorMap_comp, ← CommDGAlgCat.tensorMap_comp, Category.id_comp,
      Category.comp_id, Category.id_comp, Category.comp_id]

variable (R S : (semifreeAlgebras k).Obj)

/-- The map of semifree algebras given by a map of dg algebras: it fixes the forms. -/
noncomputable def ofDGMap (ψ : R.1 ⟶ S.1) : R ⟶ S :=
  ⟨tensorFormsMap ψ, fun _ _ =>
    (CommDGAlgCat.tensorRight_tensorMap ψ (𝟙 _)).trans (Category.id_comp _)⟩

/-- The maps of the category of semifree algebras are the maps of dg algebras. -/
theorem ofDGMap_bijective : Function.Bijective (ofDGMap R S) := by
  refine ⟨fun ψ ψ' h => ?_, fun f => ?_⟩
  · have h' := congrArg (fun g : R ⟶ S => (constIncl R.1).app (op ⦋0⦌) ≫ g.1.app (op ⦋0⦌)) h
    have h'' : CommDGAlgCat.tensorLeft _ _ ≫ CommDGAlgCat.tensorMap ψ (𝟙 _) =
        CommDGAlgCat.tensorLeft _ _ ≫ CommDGAlgCat.tensorMap ψ' (𝟙 _) := h'
    rw [CommDGAlgCat.tensorLeft_tensorMap, CommDGAlgCat.tensorLeft_tensorMap] at h''
    refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => ?_))
    exact (tensorLeft_point_bijective S.1).1
      (congrArg (fun g : R.1 ⟶ CommDGAlgCat.tensor S.1 ((polynomialForms k).obj (op ⦋0⦌)) =>
        g.hom.toAlgHom a) h'')
  · let P : CommDGAlgCat.{u} k := (polynomialForms k).obj (op ⦋0⦌)
    let ι : DGAlgCat.Hom S.1.obj (CommDGAlgCat.tensor S.1 P).obj :=
      (CommDGAlgCat.tensorLeft S.1 P).hom
    let E : S.1.obj.carrier ≃ₐ[k] (CommDGAlgCat.tensor S.1 P).obj.carrier :=
      AlgEquiv.ofBijective ι.toAlgHom (tensorLeft_point_bijective S.1)
    let g : DGAlgCat.Hom R.1.obj (CommDGAlgCat.tensor S.1 P).obj :=
      ((constIncl R.1).app (op ⦋0⦌) ≫ f.1.app (op ⦋0⦌)).hom
    have hmem : ∀ {n : ℤ} {y : S.1.obj.carrier},
        ι.toAlgHom y ∈ (CommDGAlgCat.tensor S.1 P).obj.deg n → y ∈ S.1.obj.deg n := by
      classical
      intro n y hy
      rw [← DirectSum.sum_support_decompose S.1.obj.deg y]
      refine Submodule.sum_mem _ fun j hj => ?_
      by_cases hjn : j = n
      · subst hjn; exact SetLike.coe_mem _
      · suffices (DirectSum.decompose S.1.obj.deg y j : S.1.obj.carrier) = 0 by
          rw [this]; exact zero_mem _
        refine (tensorLeft_point_bijective S.1).1 ?_
        let D := (CommDGAlgCat.tensor S.1 P).obj.deg
        have key : ∀ z : S.1.obj.carrier,
            (DirectSum.decompose D (ι.toAlgHom z) j : _) =
              ι.toAlgHom (DirectSum.decompose S.1.obj.deg z j) := by
          intro z
          induction z using DirectSum.Decomposition.inductionOn S.1.obj.deg with
          | zero => simp
          | add z z' hz hz' => simp [hz, hz']
          | @homogeneous i z =>
            by_cases hij : i = j
            · subst hij
              rw [DirectSum.decompose_of_mem_same D (ι.map_mem z.2),
                DirectSum.decompose_of_mem_same S.1.obj.deg z.2]
            · rw [DirectSum.decompose_of_mem_ne D (ι.map_mem z.2) hij,
                DirectSum.decompose_of_mem_ne S.1.obj.deg z.2 hij, map_zero]
        show ι.toAlgHom _ = ι.toAlgHom 0
        rw [map_zero, ← key y, DirectSum.decompose_of_mem_ne D hy (Ne.symm hjn)]
    let ψ : R.1 ⟶ S.1 := ObjectProperty.homMk
      { toAlgHom := E.symm.toAlgHom.comp g.toAlgHom
        map_mem := fun {j x} hx => hmem (show E (E.symm (g.toAlgHom x)) ∈ _ from
          (E.apply_symm_apply (g.toAlgHom x)).symm ▸ g.map_mem hx)
        map_d := fun x => E.injective <| by
          show E (E.symm (g.toAlgHom (R.1.obj.d x))) =
            ι.toAlgHom (S.1.obj.d (E.symm (g.toAlgHom x)))
          rw [E.apply_symm_apply, ι.map_d, g.map_d]
          exact congrArg _ (E.apply_symm_apply _).symm }
    have h0 : ψ ≫ CommDGAlgCat.tensorLeft S.1 P =
        (constIncl R.1).app (op ⦋0⦌) ≫ f.1.app (op ⦋0⦌) :=
      ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => E.apply_symm_apply _))
    refine ⟨ψ, Subtype.ext (NatTrans.ext (funext fun n => ?_))⟩
    refine CommDGAlgCat.tensor_hom_ext ?_ ?_
    · show _ ≫ CommDGAlgCat.tensorMap ψ (𝟙 _) = _
      rw [CommDGAlgCat.tensorLeft_tensorMap]
      have e1 : (constIncl R.1).app n =
          (constIncl R.1).app (op ⦋0⦌) ≫ (tensorForms R.1).map ((n.unop.const ⦋0⦌ 0).op) := by
        have := (constIncl R.1).naturality ((n.unop.const ⦋0⦌ 0).op)
        simpa using this
      have e2 : (constIncl S.1).app n =
          (constIncl S.1).app (op ⦋0⦌) ≫ (tensorForms S.1).map ((n.unop.const ⦋0⦌ 0).op) := by
        have := (constIncl S.1).naturality ((n.unop.const ⦋0⦌ 0).op)
        simpa using this
      show ψ ≫ (constIncl S.1).app n = (constIncl R.1).app n ≫ f.1.app n
      refine ((congrArg (ψ ≫ ·) e2).trans ?_).trans (congrArg (· ≫ f.1.app n) e1).symm
      refine (Category.assoc _ _ _).symm.trans ?_
      refine ((congrArg (· ≫ _) h0).trans ?_).trans (Category.assoc _ _ _).symm
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (f.1.naturality _).symm)
    · exact ((ofDGMap R S ψ).2 n ((n.unop.const ⦋0⦌ 0).op)).trans
        (f.2 n ((n.unop.const ⦋0⦌ 0).op)).symm

/-- An `m`-simplex of maps from `R` to `S` is a map of dg algebras `R → S ⊗ Ω(Δᵐ)`, and the faces
and degeneracies of the simplices are those of the forms. -/
theorem exists_simplexEquiv :
    ∃ e : ∀ d : SimplexCategoryᵒᵖ, (SimplicialCategory.sHom R S : SSet.{u}).obj d ≃
        (R.1 ⟶ CommDGAlgCat.tensor S.1 ((polynomialForms k).obj d)),
      ∀ {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d')
        (φ : (SimplicialCategory.sHom R S : SSet.{u}).obj d),
        e d' ((SimplicialCategory.sHom R S : SSet.{u}).map g φ) =
          e d φ ≫ CommDGAlgCat.tensorMap (𝟙 S.1) ((polynomialForms k).map g) :=
  ⟨mapsUnderFormsEquiv R.1 S.1, fun g φ => mapsUnderFormsEquiv_map g φ⟩

/-- The ground ring is initial: in every dimension there is exactly one simplex of maps from it to
a semifree algebra. -/
theorem existsUnique_simplex_ground (d : SimplexCategoryᵒᵖ) :
    ∃! _φ : (SimplicialCategory.sHom (C := (semifreeAlgebras k).Obj)
      ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ S : SSet.{u}).obj d, True :=
  SatakeTheory.existsUnique_simplex_groundAlgebra S d

/-- A simplex of maps is known by its values on the constants. -/
theorem simplex_ext {d : SimplexCategoryᵒᵖ}
    (φ φ' : ((semifreeAlgebras k).hom R S : SSet.{u}).obj d)
    (h : ∀ n θ, (constIncl R.1).app n ≫ φ.1.app n θ = (constIncl R.1).app n ≫ φ'.1.app n θ) :
    φ = φ' := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun n => funext fun θ => ?_))
  exact CommDGAlgCat.tensor_hom_ext (h n θ) ((φ.2 n θ).trans (φ'.2 n θ).symm)

variable (k)

/-- The vertex of the infinity-category at a semifree algebra. -/
noncomputable def vertex (A : (semifreeAlgebras k).Obj) : (DGAlgebra k) _⦋0⦌ :=
  (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌) (ComposableArrows.mk₀ A)

/-- Distinct semifree algebras give distinct vertices. -/
theorem vertex_injective : Function.Injective (vertex k) := fun _ _ h =>
  congrArg (fun x : ComposableArrows _ 0 => x.obj 0)
    (CoherentNerve.ofNerve_app_injective _ (op ⦋0⦌) h)

/-- Every vertex of the infinity-category is at a semifree algebra. -/
theorem vertex_isSemifree (v : (DGAlgebra k) _⦋0⦌) :
    IsSemifree (EnrichedFunctor.obj (V := SSet) v ⟨⟨0⟩⟩).1 :=
  (EnrichedFunctor.obj (V := SSet) v ⟨⟨0⟩⟩).2

variable {k}

/-- A map of dg algebras gives an edge between its ends. -/
theorem exists_edge (ψ : R.1 ⟶ S.1) :
    ∃ e : (DGAlgebra k) _⦋1⦌, (DGAlgebra k).δ 1 e = vertex k R ∧
      (DGAlgebra k).δ 0 e = vertex k S := by
  refine ⟨(CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ (ofDGMap R S ψ)), ?_, ?_⟩
  · refine (NatTrans.naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
      (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans (congrArg _ ?_)
    exact ComposableArrows.ext₀ rfl
  · refine (NatTrans.naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
      (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans (congrArg _ ?_)
    exact ComposableArrows.ext₀ rfl

/-- Two maps of semifree algebras are homotopic edges of the infinity-category exactly when a
simplex of dimension one of maps under the forms joins them: the nerve is the coherent one. -/
theorem homotopic_edges_iff (f g : R ⟶ S) :
    (∃ σ : (DGAlgebra k) _⦋2⦌,
        (DGAlgebra k).δ 0 σ = (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 S)) ∧
        (DGAlgebra k).δ 1 σ = (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
        (DGAlgebra k).δ 2 σ = (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) ↔
      ∃ e : (SimplicialCategory.sHom R S) _⦋1⦌,
        (SimplicialCategory.sHom R S).δ 1 e = SimplicialCategory.homEquiv' R S f ∧
          (SimplicialCategory.sHom R S).δ 0 e = SimplicialCategory.homEquiv' R S g :=
  CoherentNerve.exists_two_simplex_iff f g

end Maps

section Rational

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Over a `ℚ`-algebra every connective commutative dg algebra has a semifree resolution: a map
from a semifree algebra onto it whose kernel is acyclic. -/
theorem exists_isSemifree_resolution (A : CommDGAlgCat.{u} k)
    (hA : ∀ m : ℤ, m < 0 → ∀ a ∈ A.obj.deg m, a = 0) :
    ∃ (R : CommDGAlgCat.{u} k) (f : R ⟶ A), IsSemifree R ∧
      Function.Surjective f.hom.toAlgHom ∧
        ∀ a, f.hom.toAlgHom a = 0 → R.obj.d a = 0 → ∃ c, f.hom.toAlgHom c = 0 ∧ R.obj.d c = a :=
  ⟨semifreeResolution A, resolutionProj A, isSemifree_semifreeResolution A,
    surjective_resolutionProj A hA, resolutionProj_exists_primitive A⟩

/-- Over a `ℚ`-algebra the maps between two semifree algebras form a Kan complex. -/
theorem kanComplex_hom (R S : (semifreeAlgebras k).Obj) :
    SSet.KanComplex (SimplicialCategory.sHom R S : SSet.{u}) :=
  kanComplex_mapsUnderForms S.1 R.2

variable (k) in
/-- Over a `ℚ`-algebra the semifree algebras form a quasicategory. -/
theorem dgAlgebra_quasicategory : SSet.Quasicategory (DGAlgebra k) :=
  quasicategory_dgAlgebra k

/-- The mapping spaces are not discrete: on the resolution of `ℚ` the identity and the composite
through `ℚ`, which kills a free generator of degree zero, are two maps with a triangle whose
third side is an identity. -/
theorem exists_homotopic_ne :
    ∃ (R S : (semifreeAlgebras ℚ).Obj) (f g : R ⟶ S), f ≠ g ∧ ∃ σ : (DGAlgebra ℚ) _⦋2⦌,
      (DGAlgebra ℚ).δ 0 σ =
          (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 S)) ∧
        (DGAlgebra ℚ).δ 1 σ = (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
        (DGAlgebra ℚ).δ 2 σ = (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
  classical
  let X : (semifreeAlgebras ℚ).Obj :=
    ⟨semifreeResolution (groundAlgebra ℚ), isSemifree_semifreeResolution _⟩
  let K : (semifreeAlgebras ℚ).Obj := ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩
  let p : X.1 ⟶ K.1 := resolutionProj (groundAlgebra ℚ)
  have hp : IsHomologyBijective p := isHomologyBijective_of_surjective _
    (surjective_resolutionProj _ groundAlgebra_deg_eq_zero) (resolutionProj_exists_primitive _)
  obtain ⟨g, hg, -⟩ := hp.exists_rightInverse
  obtain ⟨g', -, r, h₁, h₀⟩ := hg.exists_rightInverse
  refine ⟨X, X, 𝟙 X, homOfMap g' ≫ homOfMap g, fun hne => ?_,
    (CoherentNerve.exists_two_simplex_iff _ _).2 ⟨r, h₁, h₀⟩⟩
  let F := fromGround (groundAlgebra ℚ)
  let E := CellExtension.Factorization.extension F
  let i : E.Index := ⟨0, CellExtension.Factorization.cell F
    (0 : (groundAlgebra ℚ).obj.deg ((0 : ℕ) : ℤ)) 0 (zero_mem _) (map_zero _)
    ((map_zero _).trans (map_zero _).symm)⟩
  let y : E.Index → (groundAlgebra ℚ).obj.carrier := fun j => if j = i then 1 else 0
  have hy : ∀ j, y j ∈ (groundAlgebra ℚ).obj.deg (E.degree j : ℤ) := fun j => by
    by_cases h : j = i
    · subst h
      show y i ∈ (groundAlgebra ℚ).obj.deg 0
      simp only [y, if_pos]
      exact SetLike.one_mem_graded (groundAlgebra ℚ).obj.deg
    · simp only [y, if_neg h]
      exact zero_mem _
  have hone : CellExtension.extend F hy (E.gen i) = 1 :=
    (CellExtension.extend_gen F hy i).trans (if_pos rfl)
  have hzero : p.hom.toAlgHom (E.gen i) = 0 := CellExtension.Factorization.proj_gen F i
  have hid : g' ≫ g = 𝟙 X.1 := by
    refine (ofDGMap_bijective X X).1 ?_
    exact (homOfMap_comp g' g).trans (hne.symm.trans homOfMap_id.symm)
  obtain ⟨c, hc⟩ : ∃ c : ℚ, (g'.hom.toAlgHom (E.gen i) : ℚ) = c := ⟨_, rfl⟩
  have hgen : E.gen i = algebraMap ℚ E.total.obj.carrier c :=
    (congrArg (fun φ : X.1 ⟶ X.1 => φ.hom.toAlgHom (E.gen i)) hid).symm.trans
      ((congrArg g.hom.toAlgHom hc).trans (g.hom.toAlgHom.commutes c))
  have hc0 : c = 0 := (p.hom.toAlgHom.commutes c).symm.trans
    ((congrArg p.hom.toAlgHom hgen).symm.trans hzero)
  rw [hc0, map_zero] at hgen
  exact zero_ne_one ((map_zero (CellExtension.extend F hy)).symm.trans
    ((congrArg (CellExtension.extend F hy) hgen.symm).trans hone))

end Rational

end DerivedGeometry.DGAlgebraSanity
