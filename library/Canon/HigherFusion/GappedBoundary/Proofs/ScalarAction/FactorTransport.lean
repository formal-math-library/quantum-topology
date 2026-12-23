/-
Whiskering factors along maps between named images and along paths of arrows.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.WhiskerFactor
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.PartTransfer
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.NonzeroTransfer
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ArrowPaths
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.CompositeWhisker
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.EndTransport

/-!
# Whiskering factors along paths of arrows

Two arrows in one component of all arrows have the same endomorphisms. The comparison lifts
monoidally and keeps products with endomorphisms of the unit, and a whiskering factor at the
second arrow, through an object equivalent to `y`, gives one at the first, through `y`.

* `HigherFusion.HasWhiskerFactor.map_named`, `HigherFusion.HasWhiskerFactor.of_map_named`: along
  maps, between named images.
* `HigherFusion.exists_arrowTransport`: the comparison along paths of arrows.
-/

universe u₁ v₁

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading
open FusionFieldTheory
open FusionFieldTheory.Core
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

section Named

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  (hX' : IsCompleteNFoldSegal X') (g : X ⟶ X') {x y z : X.Obj} {x' y' z' : X'.Obj}
  (hx : objMap g x = x') (hy : objMap g y = y') (hz : objMap g z = z')

/-- **Forwards**, between named images. -/
theorem HasWhiskerFactor.map_named {W : (X.homSpace x z).Obj} {W' : (X'.homSpace x' z').Obj}
    (hW : objMap (homSpaceMapOfEq g hx hz) W = W') {S : Type u₁} [Category.{v₁} S]
    {G : S ⥤ hoCat ((X.homSpace x z).homSpace W W)} {r : (X.homSpace x y).Obj}
    {π : (X.homSpace y z).Obj}
    [(hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq g hx hy)
      (rfl : objMap _ r = _) (rfl : objMap _ r = _))).IsEquivalence]
    (h : HasWhiskerFactor hX G r π) :
    HasWhiskerFactor hX' (G ⋙ hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq g hx hz) hW hW))
      (objMap (homSpaceMapOfEq g hx hy) r) (objMap (homSpaceMapOfEq g hy hz) π) := by
  subst hx hy hz hW
  revert h
  revert ‹(hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq g _ _) _ _)).IsEquivalence›
  rw [homSpaceMapOfEq_rfl g x z, homSpaceMapOfEq_rfl g x y, homSpaceMapOfEq_rfl g y z,
    homSpaceMapOfEq_rfl (homSpaceMap g x z) W W, homSpaceMapOfEq_rfl (homSpaceMap g x y) r r]
  intros
  exact HasWhiskerFactor.map hX' g ‹_›

/-- **Backwards**, between named images. -/
theorem HasWhiskerFactor.of_map_named {W : (X.homSpace x z).Obj} {W' : (X'.homSpace x' z').Obj}
    (hW : objMap (homSpaceMapOfEq g hx hz) W = W') {S : Type u₁} [Category.{v₁} S]
    {G : S ⥤ hoCat ((X.homSpace x z).homSpace W W)} {r : (X.homSpace x y).Obj}
    {π : (X.homSpace y z).Obj}
    [(hoCat.map (homSpaceMapOfEq g hx hz)).Full] [(hoCat.map (homSpaceMapOfEq g hx hz)).Faithful]
    [(hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq g hx hy)
      (rfl : objMap _ r = _) (rfl : objMap _ r = _))).IsEquivalence]
    (h : HasWhiskerFactor hX' (G ⋙ hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq g hx hz) hW hW))
      (objMap (homSpaceMapOfEq g hx hy) r) (objMap (homSpaceMapOfEq g hy hz) π)) :
    HasWhiskerFactor hX G r π := by
  subst hx hy hz hW
  revert h
  revert ‹(hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq g _ _) _ _)).IsEquivalence›
    ‹(hoCat.map (homSpaceMapOfEq g _ _)).Full›
    ‹(hoCat.map (homSpaceMapOfEq g _ _)).Faithful›
  rw [homSpaceMapOfEq_rfl g x z, homSpaceMapOfEq_rfl g x y, homSpaceMapOfEq_rfl g y z,
    homSpaceMapOfEq_rfl (homSpaceMap g x z) W W, homSpaceMapOfEq_rfl (homSpaceMap g x y) r r]
  intros
  exact HasWhiskerFactor.of_map hX' g ‹_›

end Named

section Paths

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} {γ δ : (pathUple X).Obj}
  {x z x' z' : X.Obj} (h₀ : objMap (pathUple.ev X 0) γ = x) (g₀ : objMap (pathUple.ev X 0) δ = z)
  (h₁ : objMap (pathUple.ev X 1) γ = x') (g₁ : objMap (pathUple.ev X 1) δ = z')

include h₀ g₀ h₁ g₁ in
/-- The two ends of an arrow of paths lie in one component. -/
theorem π₀_mk_arrowEnds_eq (hX : IsCompleteNFoldSegal X) (k : ((pathUple X).homSpace γ δ).Obj)
    {l : (X.homSpace x z).Obj} {l' : (X.homSpace x' z').Obj}
    (i : hoCat.mk (objMap (homSpaceMapOfEq (pathUple.ev X 0) h₀ g₀) k) ≅ hoCat.mk l)
    (i' : hoCat.mk (objMap (homSpaceMapOfEq (pathUple.ev X 1) h₁ g₁) k) ≅ hoCat.mk l') :
    SSet.π₀.mk (objMap (homSpaceArrow X x z) l) =
      SSet.π₀.mk (objMap (homSpaceArrow X x' z') l') := by
  subst h₀ g₀ h₁ g₁
  revert i i'
  rw [homSpaceMapOfEq_rfl, homSpaceMapOfEq_rfl]
  intro i i'
  exact (π₀_mk_homSpaceArrow_map hX _ k i).symm.trans
    ((π₀_mk_pathSpace_ev _ _).trans (π₀_mk_homSpaceArrow_map hX _ k i'))

/-- **Factors at one end of a path of arrows** give factors at the other, through an equivalent
middle object. -/
theorem exists_pathEnd_factor (hX : IsCompleteNFoldSegal X) {k : ((pathUple X).homSpace γ δ).Obj}
    {W : (X.homSpace x z).Obj} {W' : (X.homSpace x' z').Obj}
    (k₀ : objMap (homSpaceMapOfEq (pathUple.ev X 0) h₀ g₀) k = W)
    (k₁ : objMap (homSpaceMapOfEq (pathUple.ev X 1) h₁ g₁) k = W')
    [(hoCat.map
      (homSpaceMapOfEq (homSpaceMapOfEq (pathUple.ev X 0) h₀ g₀) k₀ k₀)).IsEquivalence]
    {y y' : X.Obj} (hy : IsEquivalentObj X y y') (r' : (X.homSpace x' y').Obj)
    (π' : (X.homSpace y' z').Obj) :
    ∃ (r : (X.homSpace x y).Obj) (π : (X.homSpace y z).Obj),
      SSet.π₀.mk (objMap (homSpaceArrow X x y) r) = SSet.π₀.mk (objMap (homSpaceArrow X x' y') r') ∧
        SSet.π₀.mk (objMap (homSpaceArrow X y z) π) =
          SSet.π₀.mk (objMap (homSpaceArrow X y' z') π') ∧
        ∀ {S : Type u₁} [Category.{v₁} S] (G : S ⥤ hoCat ((X.homSpace x z).homSpace W W)),
          HasWhiskerFactor hX (G ⋙ (hoCat.map
              (homSpaceMapOfEq (homSpaceMapOfEq (pathUple.ev X 0) h₀ g₀) k₀ k₀)).inv ⋙ hoCat.map
              (homSpaceMapOfEq (homSpaceMapOfEq (pathUple.ev X 1) h₁ g₁) k₁ k₁)) r' π' →
            HasWhiskerFactor hX G r π := by
  have hP := isCompleteNFoldSegal_pathUple hX
  have hw : ∀ (i : Fin 2) {a b : (pathUple X).Obj} {a' b' : X.Obj}
      (ha : objMap (pathUple.ev X i) a = a') (hb : objMap (pathUple.ev X i) b = b'),
      ∀ K, IsWeakEquivalence ((homSpaceMapOfEq (pathUple.ev X i) ha hb).app K) :=
    fun i _ _ _ _ ha hb => isWeakEquivalence_homSpaceMapOfEq_ev hX i ha hb
  have he : ∀ (i : Fin 2) {a b : (pathUple X).Obj} {a' b' : X.Obj}
      (ha : objMap (pathUple.ev X i) a = a') (hb : objMap (pathUple.ev X i) b = b'),
      (hoCat.map (homSpaceMapOfEq (pathUple.ev X i) ha hb)).IsEquivalence :=
    fun i a b a' b' ha hb => HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal
      (isCompleteNFoldSegal_homSpace hP a b).1 (isCompleteNFoldSegal_homSpace hX a' b').1 _
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence _
        (fun K => (isCompleteNFoldSegal_homSpace hP a b).2.1 _)
        (fun K => (isCompleteNFoldSegal_homSpace hX a' b').2.1 _) (hw i ha hb))
  obtain ⟨ε, e₀, e₁⟩ := exists_pathUple_obj hX hy
  have := he 1 h₁ e₁
  have := he 1 e₁ g₁
  have := he 1 h₁ g₁
  obtain ⟨r₁, ⟨i⟩⟩ := exists_objMap_iso (homSpaceMapOfEq (pathUple.ev X 1) h₁ e₁) r'
  obtain ⟨π₁, ⟨j⟩⟩ := exists_objMap_iso (homSpaceMapOfEq (pathUple.ev X 1) e₁ g₁) π'
  refine ⟨_, _, π₀_mk_arrowEnds_eq h₀ e₀ h₁ e₁ hX r₁ (Iso.refl _) i,
    π₀_mk_arrowEnds_eq e₀ g₀ e₁ g₁ hX π₁ (Iso.refl _) j, fun {S _} G h => ?_⟩
  have := isEquivalence_map_homSpaceMapOfEq (isCompleteNFoldSegal_homSpace hP γ ε)
    (isCompleteNFoldSegal_homSpace hX x' y') (hw 1 h₁ e₁) (rfl : objMap _ r₁ = _)
    (rfl : objMap _ r₁ = _)
  have := isEquivalence_map_homSpaceMapOfEq (isCompleteNFoldSegal_homSpace hP γ ε)
    (isCompleteNFoldSegal_homSpace hX x y) (hw 0 h₀ e₀) (rfl : objMap _ r₁ = _)
    (rfl : objMap _ r₁ = _)
  let E₀ := hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq (pathUple.ev X 0) h₀ g₀) k₀ k₀)
  refine ((HasWhiskerFactor.of_map_named hP hX (pathUple.ev X 1) h₁ e₁ g₁ k₁
    (G := G ⋙ E₀.inv) (h.congr i.symm j.symm (Iso.refl _) fun s => by simp [E₀])).map_named hP hX
      (pathUple.ev X 0) h₀ e₀ g₀ k₀).precomp (𝟭 S) fun s => ?_
  exact homMk_eq_of_iso (isCompleteNFoldSegal_homSpace hX x z)
    (E₀.asEquivalence.counitIso.app (G.obj s)).symm

end Paths

/-- Factors at the ends of a path of arrows, in a 3-fold space. -/
theorem exists_pathEnd_factor_three {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {γ δ : (pathUple X).Obj} {x z x' z' : X.Obj} (h₀ : objMap (pathUple.ev X 0) γ = x)
    (g₀ : objMap (pathUple.ev X 0) δ = z) (h₁ : objMap (pathUple.ev X 1) γ = x')
    (g₁ : objMap (pathUple.ev X 1) δ = z') {k : ((pathUple X).homSpace γ δ).Obj}
    {W : (X.homSpace x z).Obj} {W' : (X.homSpace x' z').Obj}
    (k₀ : objMap (homSpaceMapOfEq (pathUple.ev X 0) h₀ g₀) k = W)
    (k₁ : objMap (homSpaceMapOfEq (pathUple.ev X 1) h₁ g₁) k = W')
    [(hoCat.map
      (homSpaceMapOfEq (homSpaceMapOfEq (pathUple.ev X 0) h₀ g₀) k₀ k₀)).IsEquivalence]
    {y y' : X.Obj} (hy : IsEquivalentObj X y y') (r' : (X.homSpace x' y').Obj)
    (π' : (X.homSpace y' z').Obj) :
    ∃ (r : (X.homSpace x y).Obj) (π : (X.homSpace y z).Obj),
      SSet.π₀.mk (objMap (homSpaceArrow X x y) r) = SSet.π₀.mk (objMap (homSpaceArrow X x' y') r') ∧
        SSet.π₀.mk (objMap (homSpaceArrow X y z) π) =
          SSet.π₀.mk (objMap (homSpaceArrow X y' z') π') ∧
        ∀ {S : Type u₁} [Category.{v₁} S] (G : S ⥤ hoCat ((X.homSpace x z).homSpace W W)),
          HasWhiskerFactor (n := 0) hX (G ⋙ (hoCat.map
              (homSpaceMapOfEq (homSpaceMapOfEq (pathUple.ev X 0) h₀ g₀) k₀ k₀)).inv ⋙ hoCat.map
              (homSpaceMapOfEq (homSpaceMapOfEq (pathUple.ev X 1) h₁ g₁) k₁ k₁)) r' π' →
            HasWhiskerFactor (n := 0) hX G r π := by
  with_reducible exact exists_pathEnd_factor (n := 0) h₀ g₀ h₁ g₁ hX k₀ k₁ hy r' π'

/-- Transport between the two ends of a given arrow of paths. -/
theorem exists_pathEnds_transport {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) {γ δ : (pathUple (A.obj (1 : ℕ))).Obj}
    {x z x' z' : (A.obj (1 : ℕ)).Obj} (h₀ : objMap (pathUple.ev (A.obj (1 : ℕ)) 0) γ = x)
    (g₀ : objMap (pathUple.ev (A.obj (1 : ℕ)) 0) δ = z)
    (h₁ : objMap (pathUple.ev (A.obj (1 : ℕ)) 1) γ = x')
    (g₁ : objMap (pathUple.ev (A.obj (1 : ℕ)) 1) δ = z')
    {k : ((pathUple (A.obj (1 : ℕ))).homSpace γ δ).Obj}
    {W : ((A.obj (1 : ℕ)).homSpace x z).Obj} {W' : ((A.obj (1 : ℕ)).homSpace x' z').Obj}
    (k₀ : objMap (homSpaceMapOfEq (pathUple.ev (A.obj (1 : ℕ)) 0) h₀ g₀) k = W)
    (k₁ : objMap (homSpaceMapOfEq (pathUple.ev (A.obj (1 : ℕ)) 1) h₁ g₁) k = W')
    (hxz : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace x z))
    (hxz' : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace x' z')) :
    ∃ T : hoCat (((A.obj (1 : ℕ)).homSpace x z).homSpace W W) ⥤
        hoCat (((A.obj (1 : ℕ)).homSpace x' z').homSpace W' W'),
      T.IsEquivalence ∧ LiftsMonoidally hxz hxz' T ∧
        (∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) {g g'}
          (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (T.map η) (T.map θ)) ∧
        ∀ {y y' : (A.obj (1 : ℕ)).Obj}, IsEquivalentObj (A.obj (1 : ℕ)) y y' →
          ∀ (r' : ((A.obj (1 : ℕ)).homSpace x' y').Obj)
            (π' : ((A.obj (1 : ℕ)).homSpace y' z').Obj),
            ∃ (r : ((A.obj (1 : ℕ)).homSpace x y).Obj) (π : ((A.obj (1 : ℕ)).homSpace y z).Obj),
              SSet.π₀.mk (objMap (homSpaceArrow _ x y) r) =
                  SSet.π₀.mk (objMap (homSpaceArrow _ x' y') r') ∧
                SSet.π₀.mk (objMap (homSpaceArrow _ y z) π) =
                  SSet.π₀.mk (objMap (homSpaceArrow _ y' z') π') ∧
                ∀ {S : Type u₁} [Category.{v₁} S]
                  (G : S ⥤ hoCat (((A.obj (1 : ℕ)).homSpace x z).homSpace W W)),
                  HasWhiskerFactor (n := 0) (hA.2 (1 : ℕ)) (G ⋙ T) r' π' →
                    HasWhiskerFactor (n := 0) (hA.2 (1 : ℕ)) G r π := by
  have hX : IsCompleteNFoldSegal (A.obj (1 : ℕ)) := hA.2 (1 : ℕ)
  have hP := isCompleteNFoldSegal_pathUple hX
  let ev := pathUple.ev (A.obj (1 : ℕ))
  have hwk : ∀ (i : Fin 2) {x₀ z₀ : (A.obj (1 : ℕ)).Obj} (ha : objMap (ev i) γ = x₀)
      (hb : objMap (ev i) δ = z₀), ∀ K, IsWeakEquivalence ((homSpaceMapOfEq (ev i) ha hb).app K) :=
    fun i _ _ ha hb => isWeakEquivalence_homSpaceMapOfEq_ev hX i ha hb
  let E₀ := hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq (ev 0) h₀ g₀) k₀ k₀)
  let E₁ := hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq (ev 1) h₁ g₁) k₁ k₁)
  have i₀ : E₀.IsEquivalence := isEquivalence_map_homSpaceMapOfEq
    (isCompleteNFoldSegal_homSpace hP γ δ) hxz (hwk 0 h₀ g₀) _ _
  have : E₁.IsEquivalence := isEquivalence_map_homSpaceMapOfEq
    (isCompleteNFoldSegal_homSpace hP γ δ) hxz' (hwk 1 h₁ g₁) _ _
  have : (hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev A 0).app (1 : ℕ)) h₀ g₀ k₀
    k₀)).IsEquivalence := i₀
  refine ⟨E₀.inv ⋙ E₁, inferInstance,
    ((liftsMonoidally_map (isCompleteNFoldSegal_homSpace hP γ δ) hxz
      (homSpaceMapOfEq (ev 0) h₀ g₀) k₀).inv).comp
      (liftsMonoidally_map (isCompleteNFoldSegal_homSpace hP γ δ) hxz'
        (homSpaceMapOfEq (ev 1) h₁ g₁) k₁), fun {a} φ {g g'} η θ H => ?_,
    fun {y y'} hy r' π' => ?_⟩
  · exact H.pathEnds hA (p := γ) (q := δ) (k := k) (k' := k) h₀ g₀ k₀ k₀ h₁ g₁ k₁ k₁
  obtain ⟨r, π, hr, hπ, hfac⟩ := exists_pathEnd_factor_three.{u₁, v₁} hX h₀ g₀ h₁ g₁ k₀ k₁
    hy r' π'
  exact ⟨r, π, hr, hπ, fun G h => hfac G h⟩

/-- **Along paths of arrows.** The endomorphisms of two arrows in one component agree, monoidally
and with products, and whiskering factors move back to an equivalent middle object. -/
theorem exists_arrowTransport {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) {x z x' z' : (A.obj (1 : ℕ)).Obj}
    {W : ((A.obj (1 : ℕ)).homSpace x z).Obj} {W' : ((A.obj (1 : ℕ)).homSpace x' z').Obj}
    (e : SSet.π₀.mk (objMap (homSpaceArrow _ x z) W) =
      SSet.π₀.mk (objMap (homSpaceArrow _ x' z') W'))
    (hxz : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace x z))
    (hxz' : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace x' z')) :
    ∃ T : hoCat (((A.obj (1 : ℕ)).homSpace x z).homSpace W W) ⥤
        hoCat (((A.obj (1 : ℕ)).homSpace x' z').homSpace W' W'),
      T.IsEquivalence ∧ LiftsMonoidally hxz hxz' T ∧
        (∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) {g g'}
          (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (T.map η) (T.map θ)) ∧
        ∀ {y y' : (A.obj (1 : ℕ)).Obj}, IsEquivalentObj (A.obj (1 : ℕ)) y y' →
          ∀ (r' : ((A.obj (1 : ℕ)).homSpace x' y').Obj)
            (π' : ((A.obj (1 : ℕ)).homSpace y' z').Obj),
            ∃ (r : ((A.obj (1 : ℕ)).homSpace x y).Obj) (π : ((A.obj (1 : ℕ)).homSpace y z).Obj),
              SSet.π₀.mk (objMap (homSpaceArrow _ x y) r) =
                  SSet.π₀.mk (objMap (homSpaceArrow _ x' y') r') ∧
                SSet.π₀.mk (objMap (homSpaceArrow _ y z) π) =
                  SSet.π₀.mk (objMap (homSpaceArrow _ y' z') π') ∧
                ∀ {S : Type u₁} [Category.{v₁} S]
                  (G : S ⥤ hoCat (((A.obj (1 : ℕ)).homSpace x z).homSpace W W)),
                  HasWhiskerFactor (n := 0) (hA.2 (1 : ℕ)) (G ⋙ T) r' π' →
                    HasWhiskerFactor (n := 0) (hA.2 (1 : ℕ)) G r π := by
  obtain ⟨γ, δ, h₀, g₀, h₁, g₁, k, k₀, k₁⟩ :=
    exists_pathUple_arrow (fun M => (hA.2 (1 : ℕ)).2.1 M.unop) W W' e
  exact exists_pathEnds_transport hA h₀ g₀ h₁ g₁ k₀ k₁ hxz hxz'

end HigherFusion

end
