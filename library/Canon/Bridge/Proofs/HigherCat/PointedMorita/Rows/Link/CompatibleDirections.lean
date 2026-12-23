/-
The algebra directions of composite algebras in compatible rows.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Compatible
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.AlgDirections
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones

/-!
# The algebra directions of compatible rows

Rows compatible with geometric realizations have good relative tensor products, and their
degeneracies preserve colimits of simplicial objects.  So composite algebras in them are Segal in
every direction of the algebras, if the degeneracies are homotopy monomorphisms.

## Main results

* `InfinityCat.preservesColimitOf_of_preservesColimitsOfShape_nDelta`
* `HigherCat.Bridge.isSegalSpace_slice_of_isCompatibleRows`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-- The shape of simplicial objects, in the two forms. -/
noncomputable def nDeltaOneIso :
    NDelta.{u} 1 ≅ SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) :=
  let F : (DeltaN.{u} 1)ᵒᵖ ⥤ SimplexCategoryᵒᵖ :=
    { obj := fun X => op (X.unop.shape 0), map := fun f => (f.unop 0).op }
  let G : SimplexCategoryᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ :=
    { obj := fun a => op (DeltaN.of fun _ => a.unop)
      map := fun f => (show DeltaN.of (fun _ => _) ⟶ DeltaN.of (fun _ => _) from
        fun _ => f.unop).op }
  have hFG : F ⋙ G = 𝟭 _ := by
    have hobj : ∀ X : (DeltaN.{u} 1)ᵒᵖ, G.obj (F.obj X) = X := fun X => Opposite.unop_injective
      (ULift.ext _ _ (funext fun i => by obtain rfl := Subsingleton.elim i 0; rfl))
    refine CategoryTheory.Functor.ext hobj fun X Y f => Quiver.Hom.unop_inj ?_
    obtain ⟨a, rfl⟩ : ∃ a, X = G.obj a := ⟨F.obj X, (hobj X).symm⟩
    obtain ⟨b, rfl⟩ : ∃ b, Y = G.obj b := ⟨F.obj Y, (hobj Y).symm⟩
    funext i
    obtain rfl := Subsingleton.elim i 0
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.id_map]
    rfl
  have hGF : G ⋙ F = 𝟭 _ := rfl
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun x => ⟨x ⋙ F⟩
      invFun := fun y => y.down ⋙ G
      left_inv := fun x => congrArg (x ⋙ ·) hFG
      right_inv := fun y => ULift.ext _ _ (congrArg (y.down ⋙ ·) hGF) })
    fun _ => rfl

/-- A map preserving colimits indexed by the nerve of the opposite of the simplex category
preserves those of every simplicial object. -/
theorem preservesColimitOf_of_preservesColimitsOfShape_nDelta {X Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] {G : X ⟶ Y} (h : PreservesColimitsOfShape (NDelta.{u} 1) G)
    (d : SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⟶ X) :
    SSet.PreservesColimitOf G d := by
  intro k z _ hc
  have hk : ι₁ ≫ k = const z := (isColimitCocone_iff_isColimitCylinder.2 hc).choose
  have hkG : ι₁ ≫ k ≫ G = const (G.app _ z) := by rw [← Category.assoc, hk, const_comp]
  refine (IsColimitCylinder.precomp_iff_rightAnodyne hkG nDeltaOneIso.hom
    (rightAnodyne.of_isIso _)).1 ?_
  rw [← Category.assoc]
  exact isColimitCocone_iff_isColimitCylinder.1 (h _ z (isColimitCocone_iff_isColimitCylinder.2
    ((IsColimitCylinder.precomp_iff_rightAnodyne hk nDeltaOneIso.hom
      (rightAnodyne.of_isIso _)).2 hc)))

end InfinityCat

namespace HigherCat.Bridge

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- In rows compatible with geometric realizations whose degeneracies keep coCartesian edges and
are homotopy monomorphisms, composite algebras are Segal in the directions of the algebras. -/
theorem isSegalSpace_slice_of_isCompatibleRows
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
      IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
        IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
    (hc : IsCompatibleRows (nerve (DeltaCat.{u} 1)ᵒᵖ) π)
    (hmono : ∀ (l : Fin m → SimplexCategory)
      (G : (underlying (π.app (op (zeroIndex m))) : SSet.{u}) ⟶
        (underlying (π.app (op l)) : SSet.{u})),
      G ≫ (underlying (π.app (op l))).ι =
        (underlying (π.app (op (zeroIndex m)))).ι ≫ 𝒱.map (toZero l).op →
      ∀ j : ℕ, IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map G))
        (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map G)))
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (hY : IsAlgRows π n Y)
    (k : SegalGamma) (i : Fin n) (K : Fin (n + 1 + m) → SimplexCategory) :
    IsSegalSpace ((Y.obj k).slice (Fin.castAdd m i.castSucc) K) := by
  have := hπ (op (zeroIndex m))
  obtain ⟨G, hG, hpres⟩ := hc.2 ((dropFunctor (n + 1) m).obj K)
  have hq : ∀ l, Quasicategory (underlying (π.app (op l)) : SSet.{u}) := fun l =>
    have := (hπ (op l)).1.1
    quasicategory_fibre _ _
  exact isSegalSpace_slice_of_isAlgRows hπ _ (hdeg _) hY
    (fun _ _ hr => hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric hc.1 hr) hG
    (hmono _ G hG) (preservesColimitOf_of_preservesColimitsOfShape_nDelta hpres) k i K rfl

end HigherCat.Bridge
