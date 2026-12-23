import Canon.Lemmas.DerivedGeometry.Sieves.CopowerLocality
import Canon.Lemmas.InfinityCat.AugmentedReverse
import Canon.Lemmas.InfinityCat.ConerveClasses
import Canon.Lemmas.InfinityCat.Descent.AdjointFromInitial
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Monadicity.VertexReplacement

/-!
# A Čech conerve as copowers in the slice

An augmented Čech conerve of an edge out of `a` is, up to natural equivalence, the augmented
cosimplicial object of a diagram of copowers in the slice under `a`, with the identity at the
empty set and the edge at the point.

## Main results

* `InfinityCat.IsAugmentedCechConerve.exists_copowers`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open DerivedGeometry (augmentedCopowers)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C] {a b : C _⦋0⦌} {f : SSet.Edge a b}
  {X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ C}

/-- The identity of `a`, in the slice under `a`. -/
abbrev altSlice.identityVertex (a : C _⦋0⦌) :
    (altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
  altSlice.coconeVertexOf (SSet.const a) a (comp_const _ _) (comp_const _ _)

/-- An isomorphism out of an opposite, read back. -/
theorem backIso_app {U S : SSet.{u}} (τ : U.op ≅ S) (z : U _⦋0⦌) :
    (opFunctor.mapIso τ.symm ≪≫ opFunctorCompOpFunctorIso.{u}.app U).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (τ.hom.app (op ⦋0⦌) (opObjEquiv.symm z))) = z :=
  congrArg (fun y => opObjEquiv (opObjEquiv y))
    (ConcreteCategory.congr_hom (NatTrans.congr_app τ.hom_inv_id (op ⦋0⦌)) (opObjEquiv.symm z))

/-- **Conerves are copowers in the slice.** -/
theorem IsAugmentedCechConerve.exists_copowers (hX : IsAugmentedCechConerve f X) :
    ∃ G : nerve FintypeCat.Skeleton.{u} ⟶ altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C),
      (∀ n, IsColimitCocone (nerveCocone (pointsCofan n) ≫ G)
        (G.app (op ⦋0⦌) (nerveEquiv.symm (FintypeCat.Skeleton.mk n)))) ∧
      G.app (op ⦋0⦌) (nerveEquiv.symm (FintypeCat.Skeleton.mk 0)) = altSlice.identityVertex a ∧
      (Nonempty (SSet.Edge (DerivedGeometry.copowerPointValue G) (altSlice.edgeVertex a f)) ∧
        Nonempty (SSet.Edge (altSlice.edgeVertex a f) (DerivedGeometry.copowerPointValue G))) ∧
      AreNaturallyEquivalent (augmentedCopowers G ≫ altSlice.forget _) X := by
  let U : SSet.{u} := altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)
  let π : U ⟶ C := altSlice.forget _
  have hπ : leftFibrations π := altSlice.leftFibrations_forget _
  have := hπ.innerFibration
  have : Quasicategory U := quasicategory_of_innerFibration π
  let d : C.op _⦋0⦌ := opObjEquiv.symm a
  let τ : U.op ⟶ altSliceOver (yonedaEquiv.symm d) := altSlice.toOverOp a
  let i := opFunctorCompOpFunctorIso.{u}
  obtain ⟨F, ⟨⟨e, he⟩, hF⟩, hn⟩ := hX
  let φ : (altSliceOver (yonedaEquiv.symm d)).op ≅ U :=
    opFunctor.mapIso (asIso τ).symm ≪≫ i.app U
  let G₁ : nerve FintypeCat.Skeleton.{u} ⟶ U := (nerveReverse _ ≫ opFunctor.map F) ≫ φ.hom
  have hφπ : φ.hom ≫ π =
      opFunctor.map (altSliceOver.forget (yonedaEquiv.symm d)) ≫ i.hom.app C := by
    have h : inv τ ≫ opFunctor.map π = altSliceOver.forget (yonedaEquiv.symm d) := by
      rw [IsIso.inv_comp_eq]
      exact (altSlice.toOverOp_forget (x := a)).symm
    rw [← h, Functor.map_comp, Category.assoc]
    exact (Category.assoc _ _ _).trans (congrArg (opFunctor.map (inv τ) ≫ ·)
      (i.hom.naturality π).symm)
  have hG₁ : ∀ n, IsColimitCocone (nerveCocone (pointsCofan n) ≫ G₁)
      (G₁.app (op ⦋0⦌) (nerveEquiv.symm (FintypeCat.Skeleton.mk n))) := fun n => by
    have h := (hF n).comp_iso φ
    rw [pointsCocone, Category.assoc] at h
    convert h using 1
    rfl
  have hX₁ : AreNaturallyEquivalent (augmentedCopowers G₁ ≫ π) X := by
    have h := (hn.op.comp_left augmentedReverse).comp_right (i.hom.app C)
    simp only [Category.assoc] at h
    rw [augmentedReverse_oppositeAugmentedObject,
      augmentedReverse_augmentedSimplicialPower F] at h
    rw [augmentedCopowers, Category.assoc, Category.assoc, hφπ]
    have : Quasicategory ((𝟭 SSet.{u}).obj C) := ‹Quasicategory C›
    exact h.symm
  -- the identity at the empty set
  have : IsEmpty ((nerve (Discrete (ULift.{u} (Fin 0))) : SSet.{u}) _⦋0⦌) :=
    ⟨fun x => (x.obj 0).as.down.elim0⟩
  let x₀ : (nerve FintypeCat.Skeleton.{u} : SSet.{u}) _⦋0⦌ :=
    nerveEquiv.symm (FintypeCat.Skeleton.mk 0)
  have hi : ∀ x, ∃ y, (x = x₀ → y = altSlice.identityVertex a) ∧ (x ≠ x₀ → y = G₁.app _ x) ∧
      ∃ ε : SSet.Edge y (G₁.app _ x), IsInvertibleEdge ε := fun x => by
    by_cases hx : x = x₀
    · subst hx
      obtain ⟨ε, ⟨I⟩⟩ := (HomInitial.isStronglyInitial_identity a).exists_invStruct
        ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1 (hG₁ 0))
      exact ⟨_, fun _ => rfl, fun h => absurd rfl h, ε, I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
    · exact ⟨_, fun h => absurd h hx, fun _ => rfl, SSet.Edge.id _, isInvertibleEdge_id _⟩
  choose y hy hy' ε hε using hi
  obtain ⟨G, hG, hGG₁⟩ := exists_areNaturallyEquivalent_of_vertices G₁ y ε hε
  refine ⟨G, fun n => ?_, (hG _).trans (hy _ rfl), ?_,
    ((hGG₁.comp_left _).comp_right π).trans hX₁⟩
  · exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hGG₁
      (ι₁_nerveHomotopy _ |>.trans (nerveMap_const _))).2 (hG₁ n)
  · have hne : nerveEquiv.symm (FintypeCat.Skeleton.mk 1) ≠ x₀ := fun h =>
      absurd (congrArg FintypeCat.Skeleton.len (nerveEquiv.symm.injective h)) (by decide)
    rw [show DerivedGeometry.copowerPointValue G = G₁.app _ _ from (hG _).trans (hy' _ hne)]
    let c := altSliceOver.coneVertex d (opEdge f).edge (opEdge f).tgt_eq
    have hc : φ.hom.app (op ⦋0⦌) (opObjEquiv.symm c) = altSlice.edgeVertex a f := by
      have h := backIso_app (asIso τ) (altSlice.edgeVertex a f)
      have h' : (asIso τ).hom.app (op ⦋0⦌) (opObjEquiv.symm (altSlice.edgeVertex a f)) = c :=
        altSlice.toOverOp_edgeVertex (x := a) f
      rw [h'] at h
      exact h
    obtain ⟨g, -, -⟩ := id he
    exact ⟨⟨((opEdge g).map φ.hom).ofEq rfl hc⟩, ⟨((opEdge e).map φ.hom).ofEq hc rfl⟩⟩

end InfinityCat
