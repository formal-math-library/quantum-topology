import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.Conservative
import Canon.Bridge.Proofs.InfinityCat.Presheaves.CorepresentedDiscrete
import Canon.Lemmas.InfinityCat.Proofs.ConservativeGeneration

/-!
# Discrete values of functors corepresented at a one-dimensional module

A functor to spaces with a universal arrow to its value at a one-dimensional module is discrete
at the complexes of modules, these being fully faithful.  Conversely a connective complex has an
edge to the complex of a module that is bijective on `H₀`, so on the classes out of the unit; if
the functor is discrete at the complex it inverts this edge, which is then invertible by
conservativity.

See more: Lurie, *Higher algebra*, Proposition 7.1.1.13.

## Main results

* `DerivedGeometry.bijective_comp_unitShift_zero`: classes out of the unit and `H₀`.
* `DerivedGeometry.isDiscrete_app_iff`: the values are discrete exactly at the discrete
  complexes.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat

noncomputable section

namespace DerivedGeometry

open SemifreeModule (unit)

variable {k : Type u} [Field k] [CharZero k]

/-- Bijectivity of composition with a morphism is invariant under isomorphisms. -/
private theorem bijective_comp_conj {A : Type*} [Category A] {S S' P P' Q Q' : A} (s : S ≅ S')
    (a : P ≅ P') (b : Q ≅ Q') (f : P' ⟶ Q') (hf : Function.Bijective fun c : S' ⟶ P' => c ≫ f) :
    Function.Bijective fun c : S ⟶ P => c ≫ a.hom ≫ f ≫ b.inv := by
  convert ((s.homCongr b).symm.bijective.comp hf).comp (s.homCongr a).bijective using 1
  funext c
  simp [Iso.homCongr]

/-- A fully faithful functor reflects bijectivity of composition with a morphism. -/
private theorem bijective_comp_of_map {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    [F.Full] [F.Faithful] {S P Q : A} (e : P ⟶ Q)
    (h : Function.Bijective fun c : F.obj S ⟶ F.obj P => c ≫ F.map e) :
    Function.Bijective fun c : S ⟶ P => c ≫ e := by
  refine (Function.Bijective.of_comp_iff' (f := F.map)
    ⟨F.map_injective, F.map_surjective⟩ _).1 ?_
  convert h.comp (⟨F.map_injective, F.map_surjective⟩ : Function.Bijective
    fun c : S ⟶ P => F.map c) using 1
  funext c
  exact F.map_comp c e

/-- A chain map bijective on `H₀` is bijective on the classes out of the unit. -/
theorem bijective_comp_unitShift_zero {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {P Q : SemifreeModule R.1.obj} (f : P.toDGModule ⟶ Q.toDGModule)
    (hf : Function.Bijective (DGModule.homologyMap (R := R.1) f)) :
    Function.Bijective fun c : SSet.hoObj (moduleObject R ((unit R.1.obj).shift 0)) ⟶
      SSet.hoObj (moduleObject R P) => c ≫ moduleClass f := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  let val : ∀ {N : SemifreeModule R.1.obj}
      (_ : ((unit R.1.obj).shift 0).toDGModule ⟶ N.toDGModule), N.toDGModule.homology 0 :=
    fun a => QuotientAddGroup.mk ⟨_, DGModule.map_mem_cycles a
      (SemifreeModule.gen_mem_cycles_unitShift PUnit.unit)⟩
  have hval : ∀ {N : SemifreeModule R.1.obj}
      (a b : ((unit R.1.obj).shift 0).toDGModule ⟶ N.toDGModule),
      moduleClass a = moduleClass b ↔ val a = val b := fun {N} a b => by
    rw [homMk_chainMapEdge_eq_iff, SemifreeModule.homClass_eq_iff_unitShift a b PUnit.unit,
      ← sub_eq_zero (a := val a)]
    refine Iff.trans ?_ (DGModule.mk_eq_zero_iff (M := N.toDGModule) (_ - _)).symm
    exact AddSubgroup.mem_map
  refine ⟨fun c c' h => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := exists_moduleClass_eq c
    obtain ⟨b, rfl⟩ := exists_moduleClass_eq c'
    refine (hval a b).2 (hf.1 ?_)
    exact (hval (a ≫ f) (b ≫ f)).1
      ((moduleClass_comp a f).symm.trans (h.trans (moduleClass_comp b f)))
  · obtain ⟨b, rfl⟩ := exists_moduleClass_eq c
    obtain ⟨z, hz⟩ := hf.2 (val b)
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨a, ha⟩ := SemifreeModule.exists_hom_unitShift z.2
    refine ⟨moduleClass a, (moduleClass_comp a f).trans ((hval (a ≫ f) b).2 (Eq.trans ?_ hz))⟩
    exact congrArg QuotientAddGroup.mk (Subtype.ext (congrArg f.toLinearMap (ha PUnit.unit)))

omit [CharZero k] in
variable (k) in
/-- The connective complexes are fully faithful among the modules on homotopy categories. -/
theorem full_faithful_hoFunctor_connectiveToModules :
    (hoFunctor.map (connectiveToModules k)).toFunctor.Full ∧
      (hoFunctor.map (connectiveToModules k)).toFunctor.Faithful := by
  obtain ⟨e, he⟩ := exists_iso_connectiveComplexes k
  have := quasicategory_moduleCategory (groundSemifree k)
  have := (Cat.equivOfIso (hoFunctor.mapIso e)).isEquivalence_functor
  have : (hoFunctor.map e.hom).toFunctor.IsEquivalence := this
  let i := (InfinityCat.fullSubcomplex (moduleCategory (groundSemifree k))
    {x | ∀ a, ∀ i : ℤ, i < 0 → ((tupleOf ((moduleCategoryIncl (groundSemifree k)).app _ x)).obj
      a).toDGModule.HomologyVanishes i}).ι
  have : (hoFunctor.map i).toFunctor.Full := full_mapHomotopyCategory_ι _
  have : (hoFunctor.map i).toFunctor.Faithful := faithful_mapHomotopyCategory_ι _
  rw [← he, Functor.map_comp, Cat.Hom.comp_toFunctor]
  exact ⟨inferInstance, inferInstance⟩

/-- **The values of a functor with a universal arrow at a one-dimensional module are discrete
exactly at the discrete connective complexes.** -/
theorem isDiscrete_app_iff
    {g : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶
      SSet.infinityCategoryOfSpaces.{u}}
    {W : ModuleCat.{u} k} (hW : W ≃ₗ[k] k)
    {η : Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
      (g.app _ ((moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm W)))}
    (hη : IsUniversalArrow g η)
    (x : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌) :
    SSet.infinityCategoryOfSpaces.IsDiscrete (g.app _ x) ↔
      x ∈ discreteConnectiveComplexes k := by
  let R := groundSemifree k
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_connectiveComplexes k
  have := quasicategory_moduleCategory R
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have hmc : ∀ V : ModuleCat.{u} k, SSet.infinityCategoryOfSpaces.IsDiscrete
      (g.app _ ((moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm V))) :=
    isDiscrete_app_of_isUniversalArrow (isFullyFaithful_moduleComplexes k) hη
  obtain ⟨m, hm, hme⟩ := exists_isEquivalence_discreteComplexes k
  constructor
  swap
  · intro hx
    obtain ⟨-, -, Φ, -, hΦ⟩ := hme
    let x' : (InfinityCat.fullSubcomplex _ (discreteConnectiveComplexes k) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
    obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent hΦ x'
    obtain ⟨j⟩ := nonempty_hoIso_map
      (InfinityCat.fullSubcomplex _ (discreteConnectiveComplexes k)).ι ⟨i⟩
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso j
    obtain ⟨V, hV⟩ := nerveEquiv.symm.surjective (Φ.app _ x')
    refine (he.map g).isDiscrete ?_
    refine Set.mem_of_eq_of_mem (s := {y | SSet.infinityCategoryOfSpaces.IsDiscrete y})
      (congrArg (g.app _) ?_) (hmc V)
    rw [hV, ← hm]
    rfl
  intro hx
  -- an edge to the complex of a module that is bijective on classes out of the unit
  obtain ⟨P, hP⟩ := exists_eq_moduleObject ((connectiveToModules k).app _ x)
  obtain ⟨e, he⟩ := exists_iso_connectiveComplexes k
  have hPn : ∀ n < 0, P.toDGModule.HomologyVanishes n := fun n hn => by
    have hmem := (vertex_mem_fullSubcomplex_iff _).1 (e.hom.app _ x).2
    have h := (forall_tupleOf_iff _ n).1 fun a => hmem a n hn
    rw [show (e.hom.app _ x).1 = moduleObject R P from
      (congrArg (fun φ => φ.app (op ⦋0⦌) x) he).trans hP, moduleOf_moduleObject] at h
    exact h
  let H : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1) :=
    ModuleCat.of _ (P.toDGModule.homology 0)
  have := isEquivalence_degreeZeroClasses (k := k)
  let V := (degreeZeroClasses k).objPreimage H
  let φ := ((degreeZeroClasses k).objObjPreimageIso H).symm.toLinearEquiv
  have hA := IsSemifree.deg_eq_bot R.2
  have hN : ∀ n, 0 < n → (moduleComplex V).toDGModule.HomologyVanishes n := fun n hn => by
    rintro y ⟨hy, -⟩
    rw [eq_zero_of_mem_moduleComplex hn.ne' hy]
    exact zero_mem _
  obtain ⟨c, hc⟩ := (SemifreeModule.homologyZeroMap_bijective (R := R.1)
    (N := (moduleComplex V).toDGModule) hA hPn hN).2 φ.toLinearMap
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨f, rfl⟩ := exists_homCycleOfHom_eq c
  have hf : Function.Bijective (DGModule.homologyMap (R := R.1) f) := by
    rw [show DGModule.homologyMap (R := R.1) f = φ.toLinearMap from hc]
    exact φ.bijective
  obtain ⟨hfull, hfaith⟩ := full_faithful_hoFunctor_connectiveToModules k
  let F := (hoFunctor.map (connectiveToModules k)).toFunctor
  have : F.Full := hfull
  have : F.Faithful := hfaith
  let v₀ := (moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm W)
  let y := (moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm V)
  let a : SSet.hoObj ((connectiveToModules k).app _ x) ≅ SSet.hoObj (moduleObject R P) :=
    eqToIso (congrArg SSet.hoObj hP)
  let b : SSet.hoObj ((connectiveToModules k).app _ y) ≅
      SSet.hoObj (moduleObject R (moduleComplex V)) :=
    eqToIso (congrArg SSet.hoObj (connectiveToModules_moduleComplexes V))
  have : Module.Finite k W := Module.Finite.equiv hW.symm
  let σ : Module.Free.ChooseBasisIndex k W ≃ PUnit.{u + 1} :=
    Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hW.finrank_eq, Module.finrank_self,
        Fintype.card_punit])
  obtain ⟨i⟩ := nonempty_hoIso_of_degree_eq (R := R) (L := moduleComplex W)
    (M := (unit R.1.obj).shift 0) (fun _ => rfl) (fun i => SemifreeModule.d_gen_unitShift i) σ
    (fun _ => SemifreeModule.degree_unitShift _)
  let s : SSet.hoObj ((connectiveToModules k).app _ v₀) ≅
      SSet.hoObj (moduleObject R ((unit R.1.obj).shift 0)) :=
    eqToIso (congrArg SSet.hoObj (connectiveToModules_moduleComplexes W)) ≪≫ i
  obtain ⟨ε, hε⟩ := F.map_surjective (X := SSet.hoObj x) (Y := SSet.hoObj y)
    (a.hom ≫ moduleClass f ≫ b.inv)
  obtain ⟨ε, rfl⟩ := TwoCells.exists_homMk_eq ε
  have hCbij : Function.Bijective fun c : SSet.hoObj v₀ ⟶ SSet.hoObj x =>
      c ≫ Truncated.HomotopyCategory.homMk ε.toTruncated := by
    refine bijective_comp_of_map F _ ?_
    rw [hε]
    exact bijective_comp_conj s a b _ (bijective_comp_unitShift_zero f hf)
  -- the functor inverts it
  let G := Truncated.mapHomotopyCategory ((truncation 2).map g)
  have hgε : IsInvertibleEdge (ε.map g) := by
    refine isInvertibleEdge_of_isDiscrete_of_bijective hx (hmc V) _ ?_
    have hsq : (fun c : SSet.hoObj SSet.kanComplexNerve.point.{u} ⟶ SSet.hoObj (g.app _ x) =>
        c ≫ Truncated.HomotopyCategory.homMk (ε.map g).toTruncated) ∘
          (fun c => Truncated.HomotopyCategory.homMk η.toTruncated ≫
            G.map (X := SSet.hoObj v₀) (Y := SSet.hoObj x) c) =
        (fun c => Truncated.HomotopyCategory.homMk η.toTruncated ≫
          G.map (X := SSet.hoObj v₀) (Y := SSet.hoObj y) c) ∘
          fun c : SSet.hoObj v₀ ⟶ SSet.hoObj x =>
            c ≫ Truncated.HomotopyCategory.homMk ε.toTruncated :=
      funext fun c => ((congrArg (Truncated.HomotopyCategory.homMk η.toTruncated ≫ ·)
        (G.map_comp c (Truncated.HomotopyCategory.homMk ε.toTruncated))).trans
          (Category.assoc _ _ _).symm).symm
    refine (Function.Bijective.of_comp_iff _ (hη.bijective_homMk x)).1 ?_
    exact (congrArg Function.Bijective hsq).mpr ((hη.bijective_homMk y).comp hCbij)
  obtain ⟨I⟩ := (isConservative_of_isUniversalArrow hW hη ε hgε).nonempty_invStruct
  have hy : (connectiveToModules k).app _ y ∈ heartObjects R := by
    show y ∈ discreteConnectiveComplexes k
    have h := (vertex_mem_fullSubcomplex_iff _).1 (m.app (op ⦋0⦌) (nerveEquiv.symm V)).2
    exact Set.mem_of_eq_of_mem
      (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm V)) hm).symm h
  have : IsIso (Truncated.HomotopyCategory.homMk
      (I.inv.map (connectiveToModules k)).toTruncated) :=
    isIso_homMk_of_invStruct
      ((⟨ε, I.invHomId, I.homInvId⟩ : I.inv.InvStruct).map (connectiveToModules k))
  exact fun a n hn => (forall_tupleOf_iff _ n).2 (homologyVanishes_moduleOf_of_iso
    (@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk
      (I.inv.map (connectiveToModules k)).toTruncated) this)
    ((forall_tupleOf_iff _ n).1 fun b => hy b n hn)) a

end DerivedGeometry

end
