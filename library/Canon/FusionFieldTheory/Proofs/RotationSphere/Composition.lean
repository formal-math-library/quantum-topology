/-
Loops of arrows detected by their composites.
-/
import Canon.FusionFieldTheory.Proofs.Core.Composition
import Canon.FusionFieldTheory.Proofs.RotationSphere.Detection
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete

/-!
# Loops of arrows with null composites

If a family of composition witnesses has first sides a family of arrows, second sides constant
and composites constant, all up to homotopy, then every loop of the family gives an automorphism
which composition with the second side sends to the identity.

## Main results

* `FusionFieldTheory.RotationSphere.compositionFunctor_map_homOfPath_eq_id`: the criterion.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory.RotationSphere

open HigherCat HigherCat.NUpleSimplicialSpace

/-- A map of 1-uple simplicial spaces on the spaces of objects. -/
abbrev objectsMap {V W : NUpleSimplicialSpace.{u} 1} (F : V ⟶ W) :
    V.zeroSlice _⦋0⦌ ⟶ W.zeroSlice _⦋0⦌ :=
  ((curryMap F).app (op ⦋0⦌)).app (op (zeroIndex 0))

/-- It sends objects to their images. -/
theorem objectsMap_objZero {V W : NUpleSimplicialSpace.{u} 1} (F : V ⟶ W) (v : V.Obj) :
    (objectsMap F).app (op ⦋0⦌) (V.objZero v) = W.objZero (objMap F v) :=
  congrArg (fun t => t.app (op ⦋0⦌) v)
    (F.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)

/-- A map carries the morphism of a loop in a family to one conjugate to the morphism of the loop
in any family homotopic to the image. -/
theorem exists_conjugate_map {V W : NUpleSimplicialSpace.{u} 1}
    [SSet.KanComplex (W.zeroSlice _⦋0⦌)] (F : V ⟶ W) {K : SSet.{u}}
    {v : K ⟶ V.zeroSlice _⦋0⦌} {ψ : K ⟶ W.zeroSlice _⦋0⦌}
    (hψ : HomotopyClass.mk (v ≫ objectsMap F) = HomotopyClass.mk ψ) {t : V.Obj} {y : W.Obj}
    {k₀ : K _⦋0⦌} (hv : v.app (op ⦋0⦌) k₀ = V.objZero t)
    (hy : ψ.app (op ⦋0⦌) k₀ = W.objZero y) (l : Δ[1] ⟶ K)
    (hl₀ : intervalVertex 0 ≫ l = SSet.const k₀) (hl₁ : intervalVertex 1 ≫ l = SSet.const k₀)
    (h₀ : intervalVertex 0 ≫ l ≫ v = SSet.const (V.objZero t))
    (h₁ : intervalVertex 1 ≫ l ≫ v = SSet.const (V.objZero t))
    (h₀' : intervalVertex 0 ≫ l ≫ ψ = SSet.const (W.objZero y))
    (h₁' : intervalVertex 1 ≫ l ≫ ψ = SSet.const (W.objZero y)) :
    ∃ α : hoCat.mk (objMap F t) ≅ hoCat.mk y,
      (hoCat.map F).map (hoCat.homOfPath (l ≫ v) h₀ h₁) ≫ α.hom =
        α.hom ≫ hoCat.homOfPath (l ≫ ψ) h₀' h₁' := by
  obtain ⟨g₀, g₁, he⟩ := exists_map_homOfPath_eq F (l ≫ v) h₀ h₁
  obtain ⟨α, hα⟩ := exists_conjugate_of_mk_eq hψ
    (show (objectsMap F).app (op ⦋0⦌) (v.app (op ⦋0⦌) k₀) = W.objZero (objMap F t) by
      rw [hv, objectsMap_objZero]) hy l hl₀ hl₁ g₀ g₁ h₀' h₁'
  exact ⟨α, (congrArg (· ≫ α.hom) he).trans hα⟩

/-- **A loop of arrows with null composites composes to the identity.** -/
theorem compositionFunctor_map_homOfPath_eq_id {X : NUpleSimplicialSpace.{u} 2}
    (hX : IsCompleteNFoldSegal X) {f g h : X.Obj} {a : (X.homSpace f g).Obj}
    {b : (X.homSpace g h).Obj} {y : (X.homSpace f h).Obj} {K : SSet.{u}}
    {φ : K ⟶ (X.homSpace f g).zeroSlice _⦋0⦌} (w : K ⟶ (X.compSpace f g h).zeroSlice _⦋0⦌)
    (hfirst : HomotopyClass.mk (w ≫ objectsMap (X.compFirst f g h)) = HomotopyClass.mk φ)
    (hsecond : HomotopyClass.mk (w ≫ objectsMap (X.compSecond f g h)) =
      HomotopyClass.mk (SSet.const ((X.homSpace g h).objZero b)))
    (hcomposite : HomotopyClass.mk (w ≫ objectsMap (X.compComposite f g h)) =
      HomotopyClass.mk (SSet.const ((X.homSpace f h).objZero y)))
    {k₀ : K _⦋0⦌} (hk : φ.app (op ⦋0⦌) k₀ = (X.homSpace f g).objZero a) (l : Δ[1] ⟶ K)
    (hl₀ : intervalVertex 0 ≫ l = SSet.const k₀) (hl₁ : intervalVertex 1 ≫ l = SSet.const k₀)
    (h₀ : intervalVertex 0 ≫ l ≫ φ = SSet.const ((X.homSpace f g).objZero a))
    (h₁ : intervalVertex 1 ≫ l ≫ φ = SSet.const ((X.homSpace f g).objZero a)) :
    (Core.compositionFunctor f g h hX).map
      (Prod.mkHom (hoCat.homOfPath (l ≫ φ) h₀ h₁) (𝟙 (hoCat.mk b))) = 𝟙 _ := by
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.2.1 M.unop
  have : SSet.KanComplex ((X.homSpace f g).zeroSlice _⦋0⦌) := kanComplex_homSpace_obj kX f g _
  have : SSet.KanComplex ((X.homSpace g h).zeroSlice _⦋0⦌) := kanComplex_homSpace_obj kX g h _
  have : SSet.KanComplex ((X.homSpace f h).zeroSlice _⦋0⦌) := kanComplex_homSpace_obj kX f h _
  obtain ⟨t, ht⟩ : ∃ t, w.app (op ⦋0⦌) k₀ = (X.compSpace f g h).objZero t :=
    (objZero_surjective _ (w.app (op ⦋0⦌) k₀)).imp fun _ => Eq.symm
  have hw : ∀ i, intervalVertex i ≫ l = SSet.const k₀ →
      intervalVertex i ≫ l ≫ w = SSet.const ((X.compSpace f g h).objZero t) := fun i hi => by
    rw [← Category.assoc, hi, SSet.const_comp, ht]
  obtain ⟨α, hα⟩ := exists_conjugate_map (X.compFirst f g h) hfirst ht hk l hl₀ hl₁
    (hw 0 hl₀) (hw 1 hl₁) h₀ h₁
  obtain ⟨β, hβ⟩ := exists_conjugate_map (X.compSecond f g h) hsecond ht
    (const_app_vertex _ _) l hl₀ hl₁ (hw 0 hl₀) (hw 1 hl₁)
    (by simp [SSet.comp_const]) (by simp [SSet.comp_const])
  obtain ⟨γ, hγ⟩ := exists_conjugate_map (X.compComposite f g h) hcomposite ht
    (const_app_vertex _ _) l hl₀ hl₁ (hw 0 hl₀) (hw 1 hl₁)
    (by simp [SSet.comp_const]) (by simp [SSet.comp_const])
  simp only [SSet.comp_const, homOfPath_const_eq, Category.comp_id] at hβ hγ
  let θ := hoCat.homOfPath (l ≫ w) (hw 0 hl₀) (hw 1 hl₁)
  have hc : (hoCat.map (X.compComposite f g h)).map θ = 𝟙 _ :=
    (cancel_mono γ.hom).1 (hγ.trans (Category.id_comp _).symm)
  have hp : (Core.compositionFunctor f g h hX).map ((Core.witnessPair f g h).map θ) = 𝟙 _ := by
    have nat := (Core.compositionFunctorIso f g h hX).hom.naturality θ
    rw [hc, Category.comp_id] at nat
    exact (cancel_mono ((Core.compositionFunctorIso f g h hX).hom.app (hoCat.mk t))).1
      (nat.trans (Category.id_comp _).symm)
  have conj : (Core.witnessPair f g h).map θ ≫ Prod.mkHom α.hom β.hom =
      Prod.mkHom α.hom β.hom ≫ Prod.mkHom (hoCat.homOfPath (l ≫ φ) h₀ h₁) (𝟙 (hoCat.mk b)) :=
    Prod.ext hα (hβ.trans (Category.comp_id _).symm)
  have := congrArg (Core.compositionFunctor f g h hX).map conj
  have e := ((Functor.map_comp _ _ _).symm.trans this).trans (Functor.map_comp _ _ _)
  exact ((cancel_epi ((Core.compositionFunctor f g h hX).map (Iso.prod α β).hom)).1
    ((Category.comp_id _).trans (((congrArg (· ≫ _) hp).trans (Category.id_comp _)).symm.trans
      e))).symm

end FusionFieldTheory.RotationSphere
