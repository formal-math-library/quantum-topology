import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ZeroHomologyIso
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.AffineLoci
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.ClassicalPoints
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.LineBundles
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.SectionEdgeLoci
import Canon.Lemmas.DerivedGeometry.SmoothDescent.NerveModules
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianSectionsConservative
import Canon.Lemmas.InfinityCat.TensorOfUnit

/-!
# Ample line bundles on schemes are ample on their derived stacks

Let `X` be a quasi-compact separated scheme over a field of characteristic zero, `Z` its derived
stack and `M` an ample invertible sheaf. The sheaf on `Z` that `M` defines is ample on classical
points: the sections of powers of `M` whose loci of nonvanishing are affine and cover `X` define
sections of powers on `Z`, and the points where these do not vanish are those that land in the
loci.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace DerivedGeometry

open Scheme (KFlatTuple lineComplex)
open Scheme.Modules (nonvanishingLocus)

open Prestack in
/-- Isomorphic classical points have isomorphic rings. -/
theorem nonempty_zeroHomology_algEquiv_of_iso {k : Type u} [CommRing k] [Algebra ℚ k]
    {Z : Prestack k} {y z : (classicalDGPoints Z : SSet.{u + 1}) _⦋0⦌} (i : hoObj y ≅ hoObj z) :
    Nonempty ((algebraOf ((classicalDGPoints.algebra Z).app _ y)).1.zeroHomology ≃ₐ[k]
      (algebraOf ((classicalDGPoints.algebra Z).app _ z)).1.zeroHomology) := by
  have h : ∀ {A B : SSet.{u + 1}} (f : A ⟶ B) {a b : A _⦋0⦌}, Nonempty (hoObj a ≅ hoObj b) →
      Nonempty (hoObj (f.app _ a) ≅ hoObj (f.app _ b)) := fun f _ _ ⟨i⟩ =>
    ⟨(hoFunctor.map f).toFunctor.mapIso i⟩
  exact nonempty_zeroHomology_algEquiv (h _ (h _ ⟨i⟩))

variable {k : Type u} [Field k] [CharZero k]
  {c : CocartesianLifts (KFlatTuple.proj (P := qcsSchemes k))} {X : (qcsSchemes k).FullSubcategory}
  {Z : Prestack k} {s : nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⟶
    (Prestack.dgPoints Z : SSet.{u + 1})}
  {Λ : kFlatFibre X ⟶ (Prestack.QCohTensor Z : SSet.{u + 1})} (h : IsSheafFunctor c X s Λ)

include h in
/-- The value of an edge of sheaves at an affine point is coCartesian exactly when that of the
edge of tuples is. -/
theorem IsSheafFunctor.isCoCartesianEdge_eval_iff
    (x : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements) _⦋0⦌)
    (e : (kFlatFibre X) _⦋1⦌) :
    IsCoCartesianEdge (moduleFamilyProj k) ((coCartesianSectionsEval (moduleFamilyProj k)
        (Prestack.dgPoints.algebra Z ▷ NFin.{u + 1}) (s.app _ x)).app _ (Λ.app _ e)) ↔
      IsCoCartesianEdge (moduleFamilyProj k)
        ((lift (SSet.const x) (𝟙 (kFlatFibre X)) ≫ tupleValues c X).app _ e) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  exact (h.values x).isCoCartesianEdge_app_iff (isCoCartesianFibration_moduleFamilyProj k) e

open Prestack in
/-- The restriction to the classical truncation, at a classical point. -/
theorem classicalRestriction_eval (y : (classicalDGPoints Z : SSet.{u + 1}) _⦋0⦌)
    (e : (QCohTensor Z : SSet.{u + 1}) _⦋1⦌) :
    (coCartesianSectionsEval (moduleFamilyProj k) ((classicalDGPoints Z).ι ▷ NFin.{u + 1} ≫
        dgPoints.algebra Z ▷ NFin.{u + 1}) y).app _ ((classicalRestriction Z).app _ e) =
      (coCartesianSectionsEval (moduleFamilyProj k)
        (dgPoints.algebra Z ▷ NFin.{u + 1}) y.1).app _ e := by
  rw [← NatTrans.comp_app_apply]
  exact congrArg (fun f => f.app (op ⦋1⦌) e) (coCartesianSectionsRestrict_comp_eval
    (moduleFamilyProj k) (dgPoints.algebra Z ▷ NFin.{u + 1}) (classicalDGPoints Z).ι y)

open Prestack in
/-- The ring of an affine point of a scheme is that of its algebra. -/
theorem nonempty_zeroHomology_schemePointAlgebras {X : Over (Spec (CommRingCat.of k))}
    (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements) :
    Nonempty ((algebraOf ((schemePointAlgebras X).app (op ⦋0⦌) (nerveEquiv.symm x))).1.zeroHomology
      ≃ₐ[k] x.1) :=
  ⟨(CommAlgCat.algEquivOfIso (resolvedRing k x.1)).symm⟩

omit [CharZero k] in
/-- An affine point of a scheme with values in a field lands in one of the members of a covering. -/
theorem exists_preimage_eq_top_of_isField {X : Over (Spec (CommRingCat.of k))}
    (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements) (hx : IsField x.1)
    {ι : Type*} {U : ι → X.left.Opens} (hU : ∀ p, ∃ i, p ∈ U i) : ∃ i, x.2.left ⁻¹ᵁ U i = ⊤ := by
  let := hx.toField
  let q₀ : PrimeSpectrum x.1 := default
  obtain ⟨i, hi⟩ := hU (x.2.left q₀)
  refine ⟨i, TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun q => ?_)⟩
  obtain rfl : q = q₀ := Subsingleton.elim (α := PrimeSpectrum x.1) q q₀
  exact hi

open Prestack in
/-- **An ample line bundle on a scheme gives an ample line bundle on its stack.** -/
theorem IsSheafFunctor.isAmpleOnClassicalPoints {η : (schemeOrdinaryPoints k).obj X.obj ⟶ Z.obj}
    (hη : IsUniversalMapTo IsDerivedStack η)
    (hs₀ : s ≫ Prestack.dgPoints.algebra Z = schemePointAlgebras X.obj)
    (hs : AreNaturallyEquivalent (η.left : nerve _ ⟶ Z.points)
      (s ≫ (Prestack.dgPoints Z).ι ≫ fst _ _)) {M : X.obj.left.Modules}
    (hI : M.IsInvertible) (hM : StatementNotions.IsAmple M) :
    IsAmpleOnClassicalPoints Z (h.sheaf (lineComplex M hI)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  obtain ⟨-, hX, hsec⟩ := hM
  choose n σ hn hp hU using hsec
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun p => (nonvanishingLocus _ (σ p) : Set X.obj.left))
    (fun p => (nonvanishingLocus _ _).isOpen) (fun p _ => Set.mem_iUnion.2 ⟨p, hp p⟩)
  choose e he₁ he₂ he₃ using fun p =>
    exists_sectionEdge c (StatementNotions.isInvertible_tensorPower hI (n p)) (σ p)
  obtain ⟨t, ht, hte⟩ := exists_isEquivalence_classicalDGPoints
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hη s hs
  let D : X.obj.left → Set ((classicalDGPoints Z : SSet.{u + 1}) _⦋0⦌) := fun p =>
    {y | IsCoCartesianEdge (moduleFamilyProj k) ((coCartesianSectionsEval (moduleFamilyProj k)
      ((classicalDGPoints Z).ι ▷ NFin.{u + 1} ≫ dgPoints.algebra Z ▷ NFin.{u + 1}) y).app _
        ((classicalRestriction Z).app _ (Λ.app _ (e p))))}
  have hDt : ∀ p (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements),
      x.2.left ⁻¹ᵁ nonvanishingLocus _ (σ p) = ⊤ ↔ t.app (op ⦋0⦌) (nerveEquiv.symm x) ∈ D p := by
    intro p x
    refine (he₃ p x).symm.trans ((h.isCoCartesianEdge_eval_iff (ComposableArrows.mk₀ x)
      (e p)).symm.trans (iff_of_eq (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_)))
    rw [classicalRestriction_eval]
    exact congrArg (fun y => (coCartesianSectionsEval (moduleFamilyProj k)
      (dgPoints.algebra Z ▷ NFin.{u + 1}) y).app _ (Λ.app _ (e p)))
        (ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌)) (ComposableArrows.mk₀ x)).symm
  have hD : ∀ p a b, (classicalDGPoints Z : SSet.{u + 1}).VertexIso a b → a ∈ D p → b ∈ D p := by
    rintro p a b ⟨m⟩ ha
    have := hte.2.1
    have := (isCoCartesianFibration_moduleFamilyProj k).1
    obtain ⟨ε, -⟩ := TwoCells.exists_homMk_eq m.hom
    exact isCoCartesianEdge_eval_of_edge (Edge.mk' ((classicalRestriction Z).app _
      (Λ.app _ (e p)))) ε ha
  refine ⟨h.isLineBundle hI hη hs, T.card, fun j => n (T.equivFin.symm j).1, fun j =>
    (classicalRestriction Z).app _ (Λ.app _ (e (T.equivFin.symm j).1)), fun j => ⟨hn _, ?_, ?_⟩,
    fun j => ?_, fun y hy => ?_⟩
  · have hF : IsSymMonFunctor (qcohProj Z) (coCartesianSectionsProj (moduleFamilyProj k)
        ((classicalDGPoints Z).ι ▷ NFin.{u + 1} ≫ dgPoints.algebra Z ▷ NFin.{u + 1}))
        (classicalRestriction Z) := ⟨coCartesianSectionsRestrict_proj _ _ _, fun _ he =>
      isCoCartesianEdge_coCartesianSectionsRestrict (isCoCartesianFibration_moduleFamilyProj k)
        _ he⟩
    refine (congrArg (InfinityCat.IsPowerOf _ _ _) ?_).mp ((h.isPowerOf hI _).map hF)
    exact (congrArg ((Λ ≫ classicalRestriction Z).app _) (he₂ _).symm).trans
      (δ_naturality_apply (Λ ≫ classicalRestriction Z) (0 : Fin 2) _)
  · have hq : (Λ ≫ classicalRestriction Z) ≫ coCartesianSectionsProj (moduleFamilyProj k)
        ((classicalDGPoints Z).ι ▷ NFin.{u + 1} ≫ dgPoints.algebra Z ▷ NFin.{u + 1}) =
          tuplePositions X :=
      (Category.assoc _ _ _).trans ((congrArg (Λ ≫ ·)
        (coCartesianSectionsRestrict_proj _ _ _)).trans h.comp_proj)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hq (op ⦋1⦌)) _).trans (he₁ _)
  · obtain ⟨o, ⟨ho⟩⟩ := exists_isInitial_of_isAffineOpen (hU (T.equivFin.symm j).1)
      (P := fun x => x.2.left ⁻¹ᵁ nonvanishingLocus _ (σ (T.equivFin.symm j).1) = ⊤)
      fun _ => Iff.rfl
    exact isAffineSubprestack_of_isInitial hte (hD _) (hDt _) ho
  · have := isEquivalence_hoFunctor_map hte
    let G := (hoFunctor.map t).toFunctor
    let x₀ : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements) _⦋0⦌ :=
      (G.objPreimage (hoObj y)).as.as
    obtain ⟨x, hx₀⟩ : ∃ x, nerveEquiv.symm x = x₀ := ⟨nerveEquiv x₀, nerveEquiv.symm_apply_apply x₀⟩
    have i : hoObj (t.app (op ⦋0⦌) (nerveEquiv.symm x)) ≅ hoObj y :=
      eqToIso (congrArg (fun z => hoObj (t.app (op ⦋0⦌) z)) hx₀) ≪≫ G.objObjPreimageIso (hoObj y)
    obtain ⟨φ⟩ := nonempty_zeroHomology_algEquiv_of_iso i
    obtain ⟨ψ⟩ := nonempty_zeroHomology_schemePointAlgebras x
    have ha : (classicalDGPoints.algebra Z).app _ (t.app (op ⦋0⦌) (nerveEquiv.symm x)) =
        (schemePointAlgebras X.obj).app (op ⦋0⦌) (nerveEquiv.symm x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ dgPoints.algebra Z) ht)).trans hs₀) (op ⦋0⦌)) (nerveEquiv.symm x)
    have hx : IsField x.1 := ψ.symm.toMulEquiv.isField
      ((congrArg (fun A => IsField (algebraOf A).1.zeroHomology) ha).mp (φ.toMulEquiv.isField hy))
    obtain ⟨j, hj⟩ := exists_preimage_eq_top_of_isField x hx
      (U := fun j => nonvanishingLocus _ (σ (T.equivFin.symm j).1)) fun p => by
        obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ p))
        exact ⟨T.equivFin ⟨q, hq⟩, by rwa [Equiv.symm_apply_apply]⟩
    exact ⟨j, hD _ _ _ ⟨i⟩ ((hDt _ x).1 hj)⟩

end DerivedGeometry
