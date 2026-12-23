import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.InitialPoint
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.PointSections

/-!
# Line bundles that are ample on the derived stack of a scheme are ample

Let `X` be a quasi-compact separated scheme over a field of characteristic zero, `Z` its derived
stack and `M` an invertible sheaf on `X` whose sheaf on `Z` is ample on classical points.  Sections
of powers over the classical points are sections of powers of `M`, and the locus where such a
section does not vanish is an affine open because the affine points that land in it have an initial
one.  So `M` is ample.

## Main results

* `DerivedGeometry.IsSheafFunctor.isAmple`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat AlgebraicGeometry InfinityCat.RelativeLocalization

noncomputable section

namespace DerivedGeometry

open Scheme (lineComplex KFlatTuple)
open Scheme.Modules (nonvanishingLocus)
open Prestack

/-- Let a nerve be equivalent to `Y`.  If a part of `Y` closed under isomorphisms is affine, then
the objects that map to it have an initial object. -/
theorem exists_isInitial_of_isAffineSubprestack {C : Type (u + 1)} [Category.{u} C]
    {Y : SSet.{u + 1}} {t : nerve C ⟶ Y} (ht : InfinityCat.IsEquivalence t) {D : Set (Y _⦋0⦌)}
    (hD : ∀ a b, Y.VertexIso a b → a ∈ D → b ∈ D) {P : ObjectProperty C}
    (hP : ∀ x, P x ↔ t.app (op ⦋0⦌) (nerveEquiv.symm x) ∈ D) (h : IsAffineSubprestack D) :
    ∃ o : P.FullSubcategory, Nonempty (IsInitial o) := by
  obtain ⟨F, -, hF⟩ := exists_isEquivalence_restrict_of_iff ht (P := nerveVertices P) (Q := D)
    (fun x => (hP (nerveEquiv x)).trans (iff_of_eq (congrArg (fun y => t.app (op ⦋0⦌) y ∈ D)
      (nerveEquiv.symm_apply_apply x)))) hD
  have : IsIso (nerveToFull P) :=
    ⟨fullToNerve P, nerveToFull_fullToNerve P, fullToNerve_nerveToFull P⟩
  obtain ⟨x, hx⟩ := (exists_isStronglyInitial_iff_of_isEquivalence
    ((isEquivalence_of_isIso (nerveToFull P)).comp hF)).2 h
  have hi := hx.isHomInitial
  exact ⟨nerveEquiv x, (isHomInitial_nerve_iff_isInitial _).1
    ((congrArg (IsHomInitial _) (nerveEquiv.symm_apply_apply x).symm).mp hi)⟩

variable {k : Type u} [Field k] [CharZero k]
  {c : CocartesianLifts (KFlatTuple.proj (P := qcsSchemes k))} {X : (qcsSchemes k).FullSubcategory}
  {Z : Prestack k} {s : nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⟶
    (dgPoints Z : SSet.{u + 1})}
  {Λ : kFlatFibre X ⟶ (QCohTensor Z : SSet.{u + 1})} (h : IsSheafFunctor c X s Λ)

/-- **A line bundle on a scheme that is ample on its stack is ample.** -/
theorem IsSheafFunctor.isAmple {η : (schemeOrdinaryPoints k).obj X.obj ⟶ Z.obj}
    (hη : IsUniversalMapTo IsDerivedStack η)
    (hs₀ : s ≫ dgPoints.algebra Z = schemePointAlgebras X.obj)
    (hs : AreNaturallyEquivalent (η.left : nerve _ ⟶ Z.points) (s ≫ (dgPoints Z).ι ≫ fst _ _))
    {M : X.obj.left.Modules} (hI : M.IsInvertible)
    (hM : IsAmpleOnClassicalPoints Z (h.sheaf (lineComplex M hI))) :
    StatementNotions.IsAmple M := by
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨t, ht, hte⟩ := exists_isEquivalence_classicalDGPoints
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hη s hs
  have := hte.2.1
  obtain ⟨-, m, n, e, he, hA, hF⟩ := hM
  let g := (classicalDGPoints Z).ι ▷ NFin.{u + 1} ≫ dgPoints.algebra Z ▷ NFin.{u + 1}
  have hg : classicalDGPoints.algebra Z ▷ NFin.{u + 1} = g := comp_whiskerRight _ _ _
  have ht' : t ≫ classicalDGPoints.algebra Z = schemePointAlgebras X.obj := by
    rw [← Category.assoc, ht, hs₀]
  have hr : IsSymMonFunctor (qcohProj Z) (coCartesianSectionsProj (moduleFamilyProj k) g)
      (classicalRestriction Z) := ⟨coCartesianSectionsRestrict_proj _ _ _, fun _ he =>
        isCoCartesianEdge_coCartesianSectionsRestrict hq _ he⟩
  have h₀ : (Λ ≫ classicalRestriction Z) ≫ coCartesianSectionsProj (moduleFamilyProj k) g =
      tuplePositions X := by
    rw [Category.assoc, hr.1, h.comp_proj]
  have h₁ : ∀ x, AreNaturallyEquivalentOver (moduleFamilyProj k)
      ((Λ ≫ classicalRestriction Z) ≫ coCartesianSectionsEval (moduleFamilyProj k) g
        (t.app _ (nerveEquiv.symm x)))
      (lift (SSet.const (nerveEquiv.symm x)) (𝟙 _) ≫ tupleValues c X) := fun x => by
    refine (congrArg (AreNaturallyEquivalentOver (moduleFamilyProj k) · _) ?_).mpr
      (h.values (nerveEquiv.symm x))
    refine (Category.assoc _ _ _).trans (congrArg (Λ ≫ ·) ?_)
    refine (coCartesianSectionsRestrict_comp_eval (moduleFamilyProj k)
      (dgPoints.algebra Z ▷ NFin.{u + 1}) (classicalDGPoints Z).ι _).trans ?_
    exact congrArg (coCartesianSectionsEval _ _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app ht (op ⦋0⦌)) _)
  have hv : ∀ K, ((singleSections h₀).app (op ⦋0⦌) (nerveEquiv.symm K)).1 =
      (classicalRestriction Z).app (op ⦋0⦌) (h.sheaf K).1 := fun K =>
    congrArg (fun v => (Λ ≫ classicalRestriction Z).app (op ⦋0⦌) ((nerveFamilyFibreIso _ X).hom.app
      (op ⦋0⦌) v)) (ComposableArrows.ext₀ rfl)
  -- the sections of powers of `M`
  have hσ : ∀ j, ∃ σ : Γ(Scheme.Modules.tensorPower M (n j), ⊤), ∀ x (U : X.obj.left.Opens),
      IsAffineOpen U → x.2.left ⁻¹ᵁ U = ⊤ →
        (IsCoCartesianEdge (moduleFamilyProj k) ((coCartesianSectionsEval (moduleFamilyProj k) g
          (t.app _ (nerveEquiv.symm x))).app _ (e j)) ↔
            x.2.left ⁻¹ᵁ nonvanishingLocus _ σ = ⊤) := fun j => by
    obtain ⟨-, hp, he⟩ := he j
    refine exists_section_of_edge hg ht' h₀ (StatementNotions.isInvertible_tensorPower hI (n j))
      (StatementNotions.isInvertible_tensorPower hI 0) h₁ ?_ ?_ he hp
    · rw [hv]
      exact (congrArg (fun x => IsTensorOf _ x _) (funext fun i => i.elim0)).mp
        ((h.isPowerOf hI 0).map hr)
    · rw [hv]
      exact (h.isPowerOf hI (n j)).map hr
  choose σ hσ using hσ
  -- the loci where they do not vanish
  let D : Fin m → Set ((classicalDGPoints Z : SSet.{u + 1}) _⦋0⦌) := fun j =>
    {y | IsCoCartesianEdge (moduleFamilyProj k)
      ((coCartesianSectionsEval (moduleFamilyProj k) g y).app _ (e j))}
  have hD : ∀ j {a b : (classicalDGPoints Z : SSet.{u + 1}) _⦋0⦌}, SSet.Edge a b → a ∈ D j →
      b ∈ D j := fun j _ _ ε ha =>
    have := hq.1
    isCoCartesianEdge_eval_of_edge (Edge.mk' (e j)) ε ha
  have hU : ∀ j, IsAffineOpen (nonvanishingLocus _ (σ j)) := fun j => by
    obtain ⟨o, ⟨ho⟩⟩ := exists_isInitial_of_isAffineSubprestack hte (D := D j) (fun a b ⟨i⟩ ha => by
      obtain ⟨ε, -⟩ := TwoCells.exists_homMk_eq i.hom
      exact hD j ε ha) (P := fun x => t.app (op ⦋0⦌) (nerveEquiv.symm x) ∈ D j) (fun _ => Iff.rfl)
      (hA j)
    exact Scheme.isAffineOpen_of_isInitial (fun f hx => hD j ((nerve.edgeMk f).map t) hx)
      (fun x V hV hx => hσ j x V hV hx) ho
  refine ⟨hI, ?_, fun p => ?_⟩
  · have := X.property.1
    exact QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  · obtain ⟨x, hx, hxp⟩ := Scheme.exists_isField_point p
    obtain ⟨ψ⟩ := nonempty_zeroHomology_schemePointAlgebras x
    have ha := ConcreteCategory.congr_hom (NatTrans.congr_app ht' (op ⦋0⦌)) (nerveEquiv.symm x)
    obtain ⟨j, hj⟩ := hF (t.app (op ⦋0⦌) (nerveEquiv.symm x))
      ((congrArg (fun A => IsField (algebraOf A).1.zeroHomology) ha).mpr (ψ.toMulEquiv.isField hx))
    obtain ⟨U, hU', hpU, -⟩ := exists_isAffineOpen_mem_and_subset (x := p) (U := ⊤) trivial
    have hσp := (hσ j x U hU' (top_le_iff.1 fun q _ => (congrArg (· ∈ U) (hxp q)).mpr hpU)).1 hj
    let := hx.toField
    let q : PrimeSpectrum x.1 := default
    exact ⟨n j, σ j, (he j).1, (congrArg (· ∈ nonvanishingLocus _ (σ j)) (hxp q)).mp
      (hσp.ge trivial), hU j⟩

end DerivedGeometry
