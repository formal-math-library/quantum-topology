import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulPowers
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SequentialSections
import Canon.Lemmas.InfinityCat.TowerSlices
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Contractible sections where a list of cycles is nilpotent

Let `l` be a list of cycles of degree zero of a semifree algebra `R`. The algebras under `R` over
which they are nilpotent are exhausted by those under the Koszul algebras of their powers. So a left
fibration has contractible sections over them if its fibres at these Koszul algebras are
contractible.

## Main results

* `CoherentNerve.hasContractibleSections_of_tower`: the same for any tower.
* `DerivedGeometry.hasContractibleSections_nilpotentSlice`: the statement.
-/

universe v u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory InfinityCat HomotopicalAlgebra
  SSet.modelCategoryQuillen DerivedGeometry MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {r : C} {E : ℕᵒᵖ ⥤ C}
  (b : (Functor.const ℕᵒᵖ).obj r ⟶ E) {P : Set ((underSlice.{v, u} r) _⦋0⦌)}

/-- **Contractible sections over the part `P`.** A left fibration whose fibres at the stages are
contractible has contractible sections over `P`. -/
theorem hasContractibleSections_of_tower [∀ X Y : C, SSet.KanComplex (sHom X Y)]
    [SSet.Quasicategory (SimplicialNerve C)]
    [∀ (n : ℕ) (y : C), Fibration (sPrecomp (b.app (op n)) y)]
    (hP : ∀ (n : ℕ) {y : C} (g : E.obj (op n) ⟶ y), sliceVertex (b.app (op n) ≫ g) ∈ P)
    (hfill : ∀ {y : C} (g : r ⟶ y), sliceVertex g ∈ P → ∀ (n d : ℕ)
      (a : (∂Δ[d] : SSet.{v}) ⟶ sHom (E.obj (op n)) y),
      a ≫ sPrecomp (b.app (op n)) y = SSet.const (homEquiv' r y g) →
        ∃ (m : ℕ) (h : n ≤ m) (w : Δ[d] ⟶ sHom (E.obj (op m)) y),
          ∂Δ[d].ι ≫ w = a ≫ sPrecomp (E.map (homOfLE h).op) y ∧
            w ≫ sPrecomp (b.app (op m)) y = SSet.const (homEquiv' r y g))
    {B : SSet.{max u v}} [SSet.Quasicategory B] {W : CategoryTheory.Over B}
    (hW : SSet.leftFibrations W.hom) (v : (fullSubcomplex (underSlice r) P : SSet.{max u v}) ⟶ B)
    (h : ∀ (n : ℕ) (t : (fullSubcomplex (underSlice r) P : SSet.{max u v}) _⦋0⦌),
      t.1 = sliceVertex (b.app (op n)) →
        SSet.trivialFibrations (toUnit (fibre W.hom (v.app _ t) : SSet.{max u v}))) :
    HasContractibleSections W v := by
  let c := colimit.cocone (towerSlices.{v, u} E)
  have hc : IsColimit c := colimit.isColimit _
  refine hasContractibleSections_of_isColimit hW hc v _
    (rlp_monomorphisms_towerSlices b hP hfill hc) fun n => ?_
  let D := fullSubcomplex (underSlice r) P
  let π : c.pt ⟶ (D : SSet.{max u v}) := hc.desc (towerSlicesCocone b hP)
  let x := sliceVertex (𝟙 (E.obj (op n)))
  let i : CategoryTheory.Over.mk (SSet.yonedaEquiv.symm x ≫ c.ι.app n ≫ π ≫ v) ⟶
      CategoryTheory.Over.mk (c.ι.app n ≫ π ≫ v) :=
    CategoryTheory.Over.homMk (SSet.yonedaEquiv.symm x)
  refine HasContractibleSections.of_isLocalAlong hW i (SSet.isLocalAlong_of_leftAnodyne i
    (isStronglyInitial_sliceVertex_id (E.obj (op n))).leftAnodyne hW) ?_
  refine hasContractibleSections_of_fibres hW _ fun t => h n _ ?_
  have hπ : (c.ι.app n ≫ π) ≫ D.ι = restrictSlice (b.app (op n)) :=
    congrArg (fun t : (towerSlices E).obj n ⟶ (D : SSet.{max u v}) => t ≫ D.ι)
      (hc.fac (towerSlicesCocone b hP) n)
  have ht : (SSet.yonedaEquiv.symm x).app _ t = x := by
    rw [SSet.yonedaEquiv_symm_zero]
    exact const_app_zero _ _
  refine Eq.trans ?_ ((restrictSlice_sliceVertex (b.app (op n)) (𝟙 _)).trans
    (congrArg sliceVertex (Category.comp_id _)))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hπ (op ⦋0⦌)) _).trans
    (congrArg ((restrictSlice (b.app (op n))).app (op ⦋0⦌)) ht)

end CoherentNerve

namespace DerivedGeometry

open CoherentNerve CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : (semifreeAlgebras k).Obj}
  {l : List (zeroCycles R.1)} {P : Set ((underSlice R) _⦋0⦌)}

/-- **Contractible sections where cycles are nilpotent.** Let `P` be the algebras under `R` over
which the cycles of `l` are nilpotent in homology. A left fibration whose fibres at the Koszul
algebras of the powers of `l` are contractible has contractible sections over `P`. -/
theorem hasContractibleSections_nilpotentSlice
    (hP : ∀ {Z : (semifreeAlgebras k).Obj} (g : R ⟶ Z), sliceVertex g ∈ P ↔
      ∀ f ∈ l, IsNilpotent (ReducedPoints.mapsClass (S := Z.1) (homEquiv' R Z g) (𝟙 _) f))
    {B : SSet.{u + 1}} [SSet.Quasicategory B] {W : CategoryTheory.Over B}
    (hW : SSet.leftFibrations W.hom) (v : (fullSubcomplex (underSlice R) P : SSet.{u + 1}) ⟶ B)
    (h : ∀ (n : ℕ) (t : (fullSubcomplex (underSlice R) P : SSet.{u + 1}) _⦋0⦌),
      t.1 = sliceVertex ((toKoszulPowers R l).app (op n)) →
        SSet.trivialFibrations (toUnit (fibre W.hom (v.app _ t) : SSet.{u + 1}))) :
    HasContractibleSections W v :=
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) :=
    quasicategory_dgAlgebra (k := k)
  have := fibration_sPrecomp_toKoszulPowers R l
  hasContractibleSections_of_tower (toKoszulPowers R l)
    (fun n _ g => (hP _).2 fun _ hf => isNilpotent_mapsClass_toKoszulPowers R l hf n g)
    (fun g hg n d a ha => exists_fill_koszulPowers g ((hP g).1 hg) n d a ha) hW v h

end DerivedGeometry

end
