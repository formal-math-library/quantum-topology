import Canon.Bordism.Higher.BoundaryTheory
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.CoreIdentification
import Canon.CobordismProgram.InvertibleTheories
import Canon.HigherCat.InvertibleTheories
import Canon.Lemmas.HigherCat.PiAnodyne

/-!
# The morphisms of the (∞,1)-category of targets

The relative category `Target n` has the strict maps of symmetric monoidal complete n-fold Segal
spaces as its maps.  Inverting its weak equivalences gives all symmetric monoidal functors: the
morphisms of the localisation from `A` to `C` are the symmetric monoidal functors from `A` to `C`
up to equivalence, the path components of the space of objects of `symmMonoidalFun A C`.

## Main results

* `HigherCat.IsSymmetricMonoidalComplete.of_isWeakEquivalence`: symmetric monoidal complete n-fold
  Segal spaces are closed under levelwise weak equivalences to diagrams of Kan complexes.
* `CobordismProgram.Target.exists_homEquiv`: the morphisms of the localisation.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismGeneral.Models

variable {n : ℕ}

/-- A diagram of Kan complexes that receives a levelwise weak equivalence from a symmetric monoidal
complete n-fold Segal space is one too. -/
theorem HigherCat.IsSymmetricMonoidalComplete.of_isWeakEquivalence
    {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hA : IsSymmetricMonoidalComplete A)
    (f : A ⟶ B) (hf : ∀ m k, IsWeakEquivalence ((f.app m).app k))
    (hB : ∀ m k, SSet.KanComplex ((B.obj m).obj k)) : IsSymmetricMonoidalComplete B := by
  have hc (m : SegalGamma) : IsCompleteNFoldSegal (B.obj m) :=
    (isCompleteNFoldSegal_iff_of_isWeakEquivalence (f.app m) (hf m)
      (fun k => (hA.2 m).2.1 k.unop) (hB m)).1 (hA.2 m)
  refine ⟨⟨fun m => (hc m).1, fun m k => IsWeakEquivalence.of_comp_left (hf m k) ?_⟩, hc⟩
  have e : (f.app m).app k ≫
      Limits.Pi.lift (fun β : Fin m => (B.map (SegalGamma.segalMorphism m β)).app k) =
      Limits.Pi.lift (fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app k) ≫
        Limits.Pi.map fun _ : Fin m => (f.app (1 : ℕ)).app k :=
    Limits.Pi.hom_ext _ _ fun β => by
      simp only [Category.assoc, Limits.Pi.lift_π, Limits.Pi.map_π, Limits.Pi.lift_π_assoc]
      exact (NatTrans.congr_app (f.naturality (SegalGamma.segalMorphism m β)) k).symm
  rw [e]
  exact (hA.1.2 m k).comp
    (@isWeakEquivalence_pi_map_of_kanComplex_target _ _ _ (fun _ => hB _ k) _ fun _ => hf _ k)

namespace CobordismProgram.Target

/-- Targets as diagrams of simplicial sets on the product of `Γ` with the multi-indices. -/
abbrev diagram (n : ℕ) :
    Target.{u} n ⥤ SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  ObjectProperty.ι (IsSymmetricMonoidalComplete.{u} (n := n)) ⋙ Functor.uncurry

/-- The weak equivalences of targets are those of their diagrams. -/
theorem diagramEquivalences_diagram :
    diagramEquivalences (diagram.{u} n) = (Target.{u} n).weakEquivalences := by
  ext A C F
  exact ⟨fun h k m => h (k, m), fun h x => h x.1 x.2⟩

/-- The targets form a Kan saturated category of diagrams. -/
theorem isKanSaturated_diagram : IsKanSaturated (diagram.{u} n) where
  kan A x := (A.property.2 x.1).2.1 x.2.unop
  closed A Z f hf hZ := by
    let g : A.obj ⟶ Functor.curry.obj Z :=
      { app := fun m =>
          { app := fun k => f.app (m, k)
            naturality := fun k k' φ => by
              have h := f.naturality ((𝟙 m, φ) : (m, k) ⟶ (m, k'))
              simpa [diagram] using h }
        naturality := fun m m' φ => by
          ext k : 2
          have h := f.naturality ((φ, 𝟙 k) : (m, k) ⟶ (m', k))
          simpa [diagram] using h }
    exact ⟨⟨Functor.curry.obj Z, A.property.of_isWeakEquivalence g (fun m k => hf (m, k))
      fun m k => hZ (m, k)⟩, ⟨eqToIso (Functor.uncurry_obj_curry_obj Z)⟩⟩

/-- The symmetric monoidal functors are the coherent transformations of diagrams on the product of
`Γ` with the multi-indices. -/
def coreIso (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    coherentNat (Functor.uncurry.obj A) (Functor.uncurry.obj C) ≅ (symmMonoidalFun A C).core where
  hom := coherentNat.precomp (pointCellIso A).inv _
  inv := coherentNat.precomp (pointCellIso A).hom _
  hom_inv_id := (coherentNat.precomp_comp _ _ _).symm.trans
    ((congrArg (coherentNat.precomp · _) (pointCellIso A).hom_inv_id).trans
      (coherentNat.precomp_id _ _))
  inv_hom_id := (coherentNat.precomp_comp _ _ _).symm.trans
    ((congrArg (coherentNat.precomp · _) (pointCellIso A).inv_hom_id).trans
      (coherentNat.precomp_id _ _))

/-- Restriction along a map is precomposition of coherent transformations. -/
theorem precomp_coreIso {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ A')
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    coherentNat.precomp (Functor.uncurry.map F) (Functor.uncurry.obj C) ≫ (coreIso A C).hom =
      (coreIso A' C).hom ≫ (symmMonoidalFun.precomp F C).app (op (zeroIndex n)) :=
  (coherentNat.precomp_comp _ _ _).symm.trans
    ((congrArg (coherentNat.precomp · _)
      (CartesianMonoidalCategory.whiskerRight_fst _ _).symm).trans (coherentNat.precomp_comp _ _ _))

/-- Composition with a map is postcomposition of coherent transformations. -/
theorem postcomp_coreIso (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (G : C ⟶ C') :
    coherentNat.postcomp (Functor.uncurry.obj A) (Functor.uncurry.map G) ≫ (coreIso A C').hom =
      (coreIso A C).hom ≫ symmMonoidalFun.postcomp A G :=
  (coherentNat.precomp_postcomp _ _).symm

/-- **The morphisms of the (∞,1)-category of targets.**  In the localisation of the targets at
their weak equivalences the morphisms from `A` to `C` are the symmetric monoidal functors from `A`
to `C` up to equivalence: the path components of the space of objects of `symmMonoidalFun A C`.  A
map of targets goes to the class of the functor it gives, and composition with a map of targets,
in front or behind, to composition of functors with it. -/
theorem exists_homEquiv (n : ℕ) : ∃ e : ∀ A C : Target.{u} n,
    ((Target n).weakEquivalences.Q.obj A ⟶ (Target n).weakEquivalences.Q.obj C) ≃
      SSet.π₀ (symmMonoidalFun A.obj C.obj).core,
    (∀ (A C : Target n) (F : A ⟶ C), e A C ((Target n).weakEquivalences.Q.map F) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans F.hom)) ∧
    (∀ (A A' C : Target n) (F : A ⟶ A')
      (m : (Target n).weakEquivalences.Q.obj A' ⟶ (Target n).weakEquivalences.Q.obj C),
      e A C ((Target n).weakEquivalences.Q.map F ≫ m) =
        SSet.mapπ₀ ((symmMonoidalFun.precomp F.hom C.obj).app (op (zeroIndex n))) (e A' C m)) ∧
    ∀ (A C C' : Target n)
      (m : (Target n).weakEquivalences.Q.obj A ⟶ (Target n).weakEquivalences.Q.obj C)
      (G : C ⟶ C'), e A C' (m ≫ (Target n).weakEquivalences.Q.map G) =
        SSet.mapπ₀ (symmMonoidalFun.postcomp A.obj G.hom) (e A C m) := by
  rw [← diagramEquivalences_diagram]
  have hU := isKanSaturated_diagram.{u} (n := n)
  refine ⟨fun A C => (homEquivCoherent hU A C).trans
    (SSet.π₀Functor.mapIso (coreIso A.obj C.obj)).toEquiv, fun A C F => ?_, fun A A' C F m => ?_,
    fun A C C' m G => ?_⟩
  · refine (congrArg (SSet.mapπ₀ (coreIso A.obj C.obj).hom) (homEquivCoherent_map hU F)).trans ?_
    exact congrArg SSet.π₀.mk (coherentNat.precomp_ofNatTrans _ _)
  · refine (congrArg (SSet.mapπ₀ (coreIso A.obj C.obj).hom)
      (homEquivCoherent_map_comp hU F m)).trans ?_
    refine (SSet.mapπ₀_comp_apply _ _ _).symm.trans ?_
    exact (congrArg (SSet.mapπ₀ · _) (precomp_coreIso F.hom C.obj)).trans
      (SSet.mapπ₀_comp_apply (coreIso A'.obj C.obj).hom _ _)
  · refine (congrArg (SSet.mapπ₀ (coreIso A.obj C'.obj).hom)
      (homEquivCoherent_comp_map hU m G)).trans ?_
    refine (SSet.mapπ₀_comp_apply _ _ _).symm.trans ?_
    exact (congrArg (SSet.mapπ₀ · _) (postcomp_coreIso A.obj G.hom)).trans
      (SSet.mapπ₀_comp_apply (coreIso A.obj C.obj).hom _ _)

end CobordismProgram.Target
