import Canon.Lemmas.DerivedGeometry.DGModule.ColourMaps
import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.InvertibleLocally
import Canon.Lemmas.DerivedGeometry.DGModule.ScalarEndomorphisms
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.InvertibleSections

/-!
# Scalars of the unit act on every module by multiplication

In the monoidal homotopy category of modules over a semifree algebra an endomorphism of the unit
that is multiplication by a class of degree zero acts, by tensoring, on every object as
multiplication by that class.

## Main results

* `DerivedGeometry.inv_map_rightAct_eq_scalarEnd`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators
open DerivedGeometry.PerfectStacks (rightAct comp_rightAct)
open DerivedGeometry.DGModule (homClass homCycleOfHom homId scalarCycle)

noncomputable section

namespace DerivedGeometry

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Conjugates of conjugates. -/
private theorem comp_conj_comp {C : Type*} [Category C] {a b c c' d d' : C} (f : a ⟶ b) (g : b ⟶ c)
    (s : c ⟶ c') (h : c' ⟶ d) (j : d ⟶ d') :
    f ≫ (g ≫ s ≫ h) ≫ j = (f ≫ g) ≫ s ≫ h ≫ j := by
  simp

/-- A conjugate of a conjugate. -/
private theorem eqToIso_trans_conj {C : Type*} [Category C] {a b c : C} (h : a = b) (i : a ≅ c)
    (z : a ⟶ a) :
    (eqToIso h.symm ≪≫ i).inv ≫ (eqToHom h.symm ≫ z ≫ eqToHom h) ≫ (eqToIso h.symm ≪≫ i).hom =
      i.inv ≫ z ≫ i.hom := by
  subst h
  simp

/-- Multiplication by a cycle as a chain map, with its class. -/
theorem exists_scalarHom (a : CommDGAlgCat.zeroCycles R.1) (P : SemifreeModule R.1.obj) :
    ∃ g : P.toDGModule ⟶ P.toDGModule, (∀ x, g.toLinearMap x = a.1 • x) ∧
      moduleClass (R := R) g = scalarEnd (CommDGAlgCat.toZeroHomology R.1 a)
        (SSet.hoObj (moduleObject R P) : SSet.hoFunctor.obj (moduleCategory R)) := by
  obtain ⟨g, hg⟩ := exists_homCycleOfHom_eq (scalarCycle P.toDGModule a)
  have hg' : ∀ x, g.toLinearMap x = a.1 • x := fun x => congrArg
    (fun c : DGModule.homCycles P.toDGModule P.toDGModule 0 => c.1 x) hg
  refine ⟨g, hg', ?_⟩
  rw [scalarEnd_moduleObject]
  refine (congrArg (fun c => hoClass (R := R) (homClass c)) hg :).trans (congrArg hoClass ?_)
  exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))

/-- Multiplication on the second factor is multiplication on the tensor product. -/
theorem pairTensor_scalar (M N : SemifreeModule R.1.obj) (a : CommDGAlgCat.zeroCycles R.1)
    {f : N.toDGModule ⟶ N.toDGModule} (hf : ∀ x, f.toLinearMap x = a.1 • x)
    {g : (pairTensor M N).toDGModule ⟶ (pairTensor M N).toDGModule}
    (hg : ∀ x, g.toLinearMap x = a.1 • x) :
    chainColourHom g ≫ (pairTensorIso M N).hom =
      (pairTensorIso M N).hom ≫ moduleColour R M ◁ chainColourHom f := by
  obtain ⟨h, hh, hval⟩ := exists_pairTensor_map (R := R) (𝟙 M.toDGModule) f
  obtain rfl : h = g := SemifreeModule.hom_ext _ fun b => by
    let x := genTuple (M := (pairTuple M N).obj) (S := Finset.univ) b
    let x' := DGModule.slot x 1 ((x 1).smul a.1 a.2.1)
    have hx : ∀ l, x l = ((pairTuple M N).obj l).gen (b ⟨l, Finset.mem_univ _⟩) := fun l =>
      genTuple_of_mem (M := (pairTuple M N).obj) b (Finset.mem_univ l)
    have h₀ : x' 0 = M.gen (b ⟨0, Finset.mem_univ _⟩) :=
      (Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ _).trans (hx 0)
    have h₁ : x' 1 = (N.gen (b ⟨1, Finset.mem_univ _⟩)).smul a.1 a.2.1 :=
      (Function.update_self _ _ _).trans (congrArg (fun y => DGModule.Homog.smul y a.1 a.2.1) (hx 1))
    rw [hg]
    refine (hval b x' ?_ ?_ ?_ ?_).trans ?_
    · exact congrArg DGModule.Homog.degree h₀
    · exact congrArg DGModule.Homog.val h₀
    · exact (congrArg DGModule.Homog.degree h₁).trans (zero_add _)
    · exact (congrArg DGModule.Homog.val h₁).trans (hf _).symm
    · refine ((semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).map_smul'
        (Finset.mem_univ _) x a.1 a.2.1).trans ?_
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact congrArg (a.1 • ·) (semifreeTensorMap_genTuple (𝟙 R.1.obj) (pairTuple M N).obj _ b)
  rw [pairTensorIso_natural₂ (𝟙 M.toDGModule) f h hh, chainColourHom_id, id_tensorHom]

/-- **Scalars of the unit act on every module as multiplication.** -/
theorem inv_map_rightAct_eq_scalarEnd
    {s : R.1.zeroHomology ≃* End (𝟙_ (HomotopyMod R))}
    (hs : haveI := isEquivalence_underlyingToColours (modTensorCategory R)
      ∀ t, (underlyingToColours (modTensorCategory R)).inv.map (s t) = scalarEnd t _)
    (t : R.1.zeroHomology) (X : HomotopyMod R) :
    haveI := isEquivalence_underlyingToColours (modTensorCategory R)
    (underlyingToColours (modTensorCategory R)).inv.map (rightAct (s t) X) = scalarEnd t _ := by
  let LD := underlyingToColours (modTensorCategory R)
  have : LD.IsEquivalence := isEquivalence_underlyingToColours _
  let η := LD.asEquivalence.unitIso
  let ε := LD.asEquivalence.counitIso
  obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective t
  let t := CommDGAlgCat.toZeroHomology R.1 a
  -- the scalars, among colours
  have hinv : ∀ (Q) {X : HomotopyMod R} (e : LD.obj Q ≅ X) (f : X ⟶ X),
      f = e.inv ≫ LD.map (scalarEnd t Q) ≫ e.hom →
        LD.inv.map f = scalarEnd t (LD.inv.obj X) := fun Q X e f hf => by
    rw [hf, scalarEnd_eq_conj t ((LD.inv.mapIso e).symm ≪≫ (η.app Q).symm), Functor.map_comp,
      Functor.map_comp]
    refine (congrArg (fun z => LD.inv.map e.inv ≫ z ≫ LD.inv.map e.hom)
      (LD.asEquivalence.inv_fun_map _ _ (scalarEnd t Q))).trans ?_
    exact comp_conj_comp _ _ _ _ _
  have hmod : ∀ (P : SemifreeModule R.1.obj) (g : P.toDGModule ⟶ P.toDGModule),
      moduleClass (R := R) g = scalarEnd t
          (SSet.hoObj (moduleObject R P) : SSet.hoFunctor.obj (moduleCategory R)) →
      chainColourHom g = eqToHom (colour_moduleObject P).symm ≫ LD.map (scalarEnd t
        (SSet.hoObj (moduleObject R P))) ≫ eqToHom (colour_moduleObject P) := fun P g hg => by
    rw [chainColourHom_eq, hg]
  -- on the unit
  let U := SemifreeModule.unit R.1.obj
  obtain ⟨i⟩ := nonempty_objColour_iso_unit (C := modTensorCategory R) (x := unitObject R)
    (isUnitObject_unitObject R (isSymmetricMonoidal_modProj R))
  let ι : moduleColour R U ≅ 𝟙_ (HomotopyMod R) := eqToIso (colour_moduleObject U).symm ≪≫ i
  obtain ⟨f, hf, hfc⟩ := exists_scalarHom a U
  have hsU : (s t : 𝟙_ (HomotopyMod R) ⟶ 𝟙_ _) = ι.inv ≫ chainColourHom f ≫ ι.hom := by
    refine LD.inv.map_injective ((hs t).trans (hinv (SSet.hoObj (moduleObject R U)) i _ ?_).symm)
    rw [hmod U f hfc]
    exact eqToIso_trans_conj (colour_moduleObject U) i _
  -- on a module
  have hM : ∀ M : SemifreeModule R.1.obj, rightAct (s t) (moduleColour R M) =
      eqToHom (colour_moduleObject M).symm ≫ LD.map (scalarEnd t
        (SSet.hoObj (moduleObject R M))) ≫ eqToHom (colour_moduleObject M) := fun M => by
    let T := pairTensor M U
    obtain ⟨h, hh, hgc⟩ := exists_scalarHom a T
    have hhc := pairTensor_scalar M U a hf hh
    let e : moduleColour R T ≅ moduleColour R M :=
      pairTensorIso M U ≪≫ whiskerLeftIso (moduleColour R M) ι ≪≫ ρ_ _
    have he : rightAct (s t) (moduleColour R M) = e.inv ≫ chainColourHom h ≫ e.hom := by
      simp only [e, rightAct, hsU, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
        whiskerLeftIso_inv, Category.assoc, MonoidalCategory.whiskerLeft_comp]
      rw [reassoc_of% hhc, Iso.inv_hom_id_assoc]
    let d := eqToIso (colour_moduleObject T) ≪≫ e ≪≫ eqToIso (colour_moduleObject M).symm
    obtain ⟨d', hd'⟩ := LD.map_surjective d.hom
    have := (LD.map_comp _ _).symm.trans
      ((congrArg LD.map (scalarEnd_naturality t d')).trans (LD.map_comp _ _))
    rw [hd'] at this
    rw [he, hmod T h hgc, ← cancel_epi e.hom, Iso.hom_inv_id_assoc]
    rw [← cancel_epi (eqToHom (colour_moduleObject T)),
      ← cancel_mono (eqToHom (colour_moduleObject M).symm)]
    simpa [d] using this.symm
  -- in general
  obtain ⟨M, rfl⟩ := exists_moduleColour_eq X
  exact hinv (SSet.hoObj (moduleObject R M)) (eqToIso (colour_moduleObject M)) _ (hM M)

end DerivedGeometry

end
