import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Maps out of a resolution of a tensor product with a polynomial algebra

Let `Q` resolve an algebra `B` and let `Z` resolve `B ⊗ k[x₁, …, xₙ]`, both semifree, with maps
`Q ⟶ Z` and `k[x₁, …, xₙ] ⟶ Z` over the inclusions. The maps out of `Z` are the pairs of maps
out of `Q` and out of the polynomials, up to homotopy equivalence of mapping spaces: the extension
of `Q` by `n` variables is another resolution, and maps out of it are such pairs exactly.

## Main results

* `DerivedGeometry.isIso_lift_withVariables`: maps out of an extension by variables.
* `DerivedGeometry.isHomotopyEquivalence_lift_joint`: maps out of the resolution of a joint point.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory TensorProduct

namespace DerivedGeometry

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k]

/-- Composition with a map of dg algebras is composition of the underlying maps. -/
theorem mapsUnderFormsEquiv_sPrecomp {X Y R : (semifreeAlgebras k).Obj} (f : X.1 ⟶ Y.1)
    (d : SimplexCategoryᵒᵖ) (φ : (sHom Y R).obj d) :
    mapsUnderFormsEquiv X.1 R.1 d ((CoherentNerve.sPrecomp (homOfMap f) R).app d φ) =
      f ≫ mapsUnderFormsEquiv Y.1 R.1 d φ :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (constants_tensorFormsHom f d)).trans (Category.assoc _ _ _))

variable [Algebra ℚ k] (Q : (semifreeAlgebras k).Obj) (n : ℕ)

/-- The extension of a semifree algebra by variables of degree zero. -/
noncomputable abbrev withVariablesObj : (semifreeAlgebras k).Obj :=
  ⟨(CellExtension.withVariables Q.1 (ULift.{u} (Fin n))).total,
    CellExtension.isSemifree_total _ Q.2⟩

/-- The variables, as a map from the polynomial algebra to the extension. -/
noncomputable def variablesHom :
    (polynomialDGAlgebra k n).1 ⟶ (withVariablesObj Q n).1 :=
  CommDGAlgCat.ofZeroCyclesHom
    (MvPolynomial.aeval fun i =>
      ⟨_, CellExtension.gen_mem_zeroCycles (B := Q.1) (ULift.up i)⟩)

theorem variablesHom_X (i : Fin n) :
    (variablesHom Q n).hom.toAlgHom (MvPolynomial.X i) =
      (CellExtension.withVariables Q.1 (ULift.{u} (Fin n))).gen (ULift.up i) :=
  congrArg Subtype.val (MvPolynomial.aeval_X _ i)

/-- Maps out of an extension by variables are pairs of maps out of the base and out of the
polynomial algebra. -/
theorem bijective_withVariables (T : CommDGAlgCat.{u} k) :
    Function.Bijective fun h : (withVariablesObj Q n).1 ⟶ T =>
      (((CellExtension.withVariables Q.1 (ULift.{u} (Fin n))).incl ≫ h : Q.1 ⟶ T),
        (variablesHom Q n ≫ h : (polynomialDGAlgebra k n).1 ⟶ T)) := by
  refine ⟨fun h h' e => ?_, fun p => ?_⟩
  · refine CellExtension.hom_ext (Prod.ext_iff.1 e).1 fun i => ?_
    have := congrArg (fun g : (polynomialDGAlgebra k n).1 ⟶ T =>
      g.hom.toAlgHom (MvPolynomial.X i.down)) (Prod.ext_iff.1 e).2
    rw [← variablesHom_X Q n i.down]
    exact this
  · have hy : ∀ i : ULift.{u} (Fin n), p.2.hom.toAlgHom (MvPolynomial.X i.down) ∈
        CommDGAlgCat.zeroCycles T := fun i =>
      CommDGAlgCat.mem_zeroCycles_of_hom p.2 _
    refine ⟨CellExtension.liftCycles (fun _ : ULift.{u} (Fin n) => 0) (fun _ => 0)
      (fun _ => zero_mem _) (fun _ => map_zero _) p.1 (fun i => (hy i).1)
      (fun i => (hy i).2.trans (map_zero _).symm), Prod.ext (CellExtension.incl_lift _ _ _) ?_⟩
    refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext ?_)
    refine MvPolynomial.algHom_ext fun i => ?_
    show (CellExtension.liftCycles (fun _ : ULift.{u} (Fin n) => 0) (fun _ => 0)
      (fun _ => zero_mem _) (fun _ => map_zero _) p.1 (fun i => (hy i).1)
      (fun i => (hy i).2.trans (map_zero _).symm)).hom.toAlgHom
        ((variablesHom Q n).hom.toAlgHom (MvPolynomial.X i)) = p.2.hom.toAlgHom (MvPolynomial.X i)
    rw [variablesHom_X]
    exact CellExtension.extend_gen (E := CellExtension.withVariables Q.1 (ULift.{u} (Fin n))) p.1
      (fun j => (hy j).1) (ULift.up i)

/-- The mapping space out of an extension by variables is the product of those out of the base
and out of the polynomial algebra. -/
theorem isIso_lift_withVariables (R : (semifreeAlgebras k).Obj) :
    IsIso (lift (CoherentNerve.sPrecomp
        (homOfMap (X := Q) (Y := withVariablesObj Q n)
          (CellExtension.withVariables Q.1 (ULift.{u} (Fin n))).incl) R)
      (CoherentNerve.sPrecomp
        (homOfMap (X := polynomialDGAlgebra k n) (Y := withVariablesObj Q n)
          (variablesHom Q n)) R)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  let E := (mapsUnderFormsEquiv Q.1 R.1 d).prodCongr
    (mapsUnderFormsEquiv (polynomialDGAlgebra k n).1 R.1 d)
  have h := (bijective_withVariables Q n ((tensorForms R.1).obj d)).comp
    (mapsUnderFormsEquiv (withVariablesObj Q n).1 R.1 d).bijective
  refine (Function.Bijective.of_comp_iff' E.bijective _).1
    (Eq.subst (motive := Function.Bijective) (funext fun φ => ?_) h)
  symm
  exact Prod.ext (mapsUnderFormsEquiv_sPrecomp (X := Q) (Y := withVariablesObj Q n) _ d φ)
    (mapsUnderFormsEquiv_sPrecomp (X := polynomialDGAlgebra k n) (Y := withVariablesObj Q n) _ d φ)

/-- A homotopy equivalence followed by an isomorphism is a homotopy equivalence. -/
private theorem isHomotopyEquivalence_comp_of_isIso {X Y Z : SSet.{u}} {f : X ⟶ Y}
    (hf : InfinityCat.IsHomotopyEquivalence f) (ψ : Y ⟶ Z) [IsIso ψ] :
    InfinityCat.IsHomotopyEquivalence (f ≫ ψ) := by
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := hf
  refine ⟨inv ψ ≫ g, ⟨?_⟩, ⟨?_⟩⟩
  · rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact H
  · exact SSet.RelativeMorphism.Homotopy.mk ((inv ψ ▷ Δ[1]) ≫ K.h ≫ ψ)
      (by rw [SSet.ι₀_comp_assoc, K.h₀_assoc, Category.assoc]; rfl)
      (by rw [SSet.ι₁_comp_assoc, K.h₁_assoc, Category.id_comp, IsIso.inv_hom_id]; rfl)
      (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim))

variable {Q n} {B : Type u} [CommRing B] [Algebra k B] {Z : (semifreeAlgebras k).Obj}

/-- **Maps out of the resolution of a joint point.** If `Q` resolves `B` and `Z` resolves
`B ⊗ k[x₁, …, xₙ]`, the maps out of `Z` are up to homotopy equivalence the pairs of maps out of
`Q` and out of `k[x₁, …, xₙ]`. -/
theorem isHomotopyEquivalence_lift_joint {q : Q.1 ⟶ CommDGAlgCat.ofAlgebra k B}
    (hq : Function.Surjective q.hom.toAlgHom)
    (hker : ∀ a, q.hom.toAlgHom a = 0 → Q.1.obj.d a = 0 →
      ∃ c, q.hom.toAlgHom c = 0 ∧ Q.1.obj.d c = a)
    {z : Z.1 ⟶ CommDGAlgCat.ofAlgebra k (B ⊗[k] MvPolynomial (Fin n) k)}
    (hz : Function.Surjective z.hom.toAlgHom)
    (hker' : ∀ a, z.hom.toAlgHom a = 0 → Z.1.obj.d a = 0 →
      ∃ c, z.hom.toAlgHom c = 0 ∧ Z.1.obj.d c = a)
    (l : Q.1 ⟶ Z.1) (r : (polynomialDGAlgebra k n).1 ⟶ Z.1)
    (hl : ∀ a, z.hom.toAlgHom (l.hom.toAlgHom a) = q.hom.toAlgHom a ⊗ₜ 1)
    (hr : ∀ p, z.hom.toAlgHom (r.hom.toAlgHom p) = 1 ⊗ₜ p) (R : (semifreeAlgebras k).Obj) :
    InfinityCat.IsHomotopyEquivalence
      (lift (CoherentNerve.sPrecomp (homOfMap l) R)
        (CoherentNerve.sPrecomp (homOfMap (X := polynomialDGAlgebra k n) r) R)) := by
  obtain ⟨f, hf⟩ := (bijective_withVariables Q n Z.1).2 (l, r)
  have hfl := (Prod.ext_iff.1 hf).1
  have hfr := (Prod.ext_iff.1 hf).2
  let e : MvPolynomial (ULift.{u} (Fin n)) B ≃ₐ[k] B ⊗[k] MvPolynomial (Fin n) k :=
    ((MvPolynomial.renameEquiv B Equiv.ulift).restrictScalars k).trans
      ((MvPolynomial.algebraTensorAlgEquiv k B).symm.restrictScalars k)
  let e' : CommDGAlgCat.ofAlgebra k (MvPolynomial (ULift.{u} (Fin n)) B) ⟶
      CommDGAlgCat.ofAlgebra k (B ⊗[k] MvPolynomial (Fin n) k) :=
    CommDGAlgCat.ofZeroCyclesHom (e.toAlgHom.codRestrict _ fun _ =>
      ⟨CommDGAlgCat.mem_degreeZeroDeg_zero _, rfl⟩)
  have he : ∀ x, e'.hom.toAlgHom x = e x := fun _ => rfl
  have hover : f ≫ z = CellExtension.toPolynomial (ULift.{u} (Fin n)) q ≫ e' := by
    refine CellExtension.hom_ext ?_ fun i => ?_
    · refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => ?_))
      have h1 : f.hom.toAlgHom ((CellExtension.withVariables Q.1 _).incl.hom.toAlgHom a) =
          l.hom.toAlgHom a := congrArg (fun g : Q.1 ⟶ Z.1 => g.hom.toAlgHom a) hfl
      refine (congrArg z.hom.toAlgHom h1).trans ((hl a).trans ?_)
      refine ((he _).trans ((congrArg e (CellExtension.toPolynomial_monomial _ q 0 a)).trans ?_)).symm
      show (MvPolynomial.algebraTensorAlgEquiv k B).symm (MvPolynomial.rename ULift.down
        (MvPolynomial.monomial 0 (q.hom.toAlgHom a))) = _
      rw [MvPolynomial.rename_monomial, MvPolynomial.algebraTensorAlgEquiv_symm_monomial]
      simp
    · have h1 : f.hom.toAlgHom ((CellExtension.withVariables Q.1 _).gen i) =
          r.hom.toAlgHom (MvPolynomial.X i.down) :=
        (congrArg f.hom.toAlgHom (variablesHom_X Q n i.down).symm).trans
          (congrArg (fun g : (polynomialDGAlgebra k n).1 ⟶ Z.1 =>
            g.hom.toAlgHom (MvPolynomial.X i.down)) hfr)
      refine (congrArg z.hom.toAlgHom h1).trans ((hr _).trans ?_)
      have h2 : (CellExtension.toPolynomial (ULift.{u} (Fin n)) q).hom.toAlgHom
          ((CellExtension.withVariables Q.1 _).gen i) = MvPolynomial.X i :=
        CellExtension.extend_gen (E := CellExtension.withVariables Q.1 (ULift.{u} (Fin n)))
          (q ≫ CellExtension.constantsHom _) (y := fun j => MvPolynomial.X j)
          (fun _ => CommDGAlgCat.mem_degreeZeroDeg_zero _) i
      refine ((he _).trans ((congrArg e h2).trans ?_)).symm
      simp [e]
  have hfe := isHomotopyEquivalence_sPrecomp_of_over (X := withVariablesObj Q n) (Y := Z)
    (q := CellExtension.toPolynomial (ULift.{u} (Fin n)) q ≫ e') (q' := z)
    (fun y => by
      obtain ⟨x, hx⟩ := CellExtension.surjective_toPolynomial (ULift.{u} (Fin n)) hq (e.symm y)
      exact ⟨x, (he _).trans ((congrArg e hx).trans (e.apply_symm_apply y))⟩)
    (fun p hp hdp => by
      obtain ⟨w, hw, hdw⟩ := CellExtension.toPolynomial_exists_primitive (ULift.{u} (Fin n))
        hker p (e.injective ((he _).symm.trans (hp.trans (map_zero e).symm))) hdp
      exact ⟨w, (congrArg e'.hom.toAlgHom hw).trans (map_zero _), hdw⟩)
    hz hker' hover R
  have := isIso_lift_withVariables Q n R
  let ψ := lift (CoherentNerve.sPrecomp (homOfMap (X := Q) (Y := withVariablesObj Q n)
      (CellExtension.withVariables Q.1 (ULift.{u} (Fin n))).incl) R)
    (CoherentNerve.sPrecomp (homOfMap (X := polynomialDGAlgebra k n) (Y := withVariablesObj Q n)
      (variablesHom Q n)) R)
  have hψ : lift (CoherentNerve.sPrecomp (homOfMap l) R)
      (CoherentNerve.sPrecomp (homOfMap (X := polynomialDGAlgebra k n) r) R) =
      CoherentNerve.sPrecomp (homOfMap f) R ≫ ψ := by
    refine Eq.trans ?_ (comp_lift _ _ _).symm
    exact congrArg₂ lift
      ((congrArg (fun g => CoherentNerve.sPrecomp g R)
        ((congrArg homOfMap hfl).symm.trans (homOfMap_comp _ _))).trans
          (CoherentNerve.sPrecomp_comp _ _ R))
      ((congrArg (fun g => CoherentNerve.sPrecomp g R)
        ((congrArg (homOfMap (X := polynomialDGAlgebra k n)) hfr).symm.trans
          (homOfMap_comp _ _))).trans (CoherentNerve.sPrecomp_comp _ _ R))
  rw [hψ]
  exact isHomotopyEquivalence_comp_of_isIso hfe ψ

end DerivedGeometry
