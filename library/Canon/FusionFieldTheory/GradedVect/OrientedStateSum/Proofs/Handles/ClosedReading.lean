/-
The reading of closed surfaces at a point with invertible circle over a hub.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.RowLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutLegs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.PathTheta
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovedVectors
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellMap

/-!
# The reading of closed surfaces

At a point over the empty leg of a hub the loops are read in bimodule functors, by an equivalence
which keeps identities.  Along an invertible circle this reading extends to the 1-morphisms to the
end of the circle, and sends the circle to the identity.  A family of loops which goes in the hub,
along one homotopy, to stabilised values is compared with these values naturally along paths.

## Main results

* `FusionFieldTheory.Handles.exists_loopsLabel_of_leg`: **the loops on the empty leg.**
* `FusionFieldTheory.Handles.exists_circleReading`: **the reading along the circle.**
* `FusionFieldTheory.Handles.exists_movedTheta`: **the comparison with the values.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart TensorCat
open FusionFieldTheory.Dualizable (pt isMarked_cells arrFunctor pairPins)
open FusionFieldTheory.CosliceTwo.SimplexFamily (homMap homMap_obj_edge)
open CartesianMonoidalCategory (toUnit)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

omit [PerfectField k] in
/-- Maps along equalities are equivalences. -/
theorem isEquivalence_hoCat_map_eqToHom {V V' : NUpleSimplicialSpace.{0} 1} (q : V = V') :
    (hoCat.map (eqToHom q)).IsEquivalence := by
  subst q
  rw [eqToHom_refl, hoCat.map_id]
  infer_instance

section Leg

variable {H : NUpleSimplicialSpace.{0} 2} (hH : IsCompleteNFoldSegal H)
  (hHf : Canon.IsInjectivelyFibrant H) {U : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (kU : ∀ K, SSet.KanComplex (U.obj K)) (cU : ∀ K, IsWeakEquivalence (toUnit (U.obj K)))
  {l : U ⟶ H.curry _⦋0⦌} {c₀ c : (Functor.const _).obj Δ[0] ⟶ U}
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k)) ⟶ H)
  (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
  (hc₀ : c₀ ≫ l = (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
    (P.obj (FinTensorCat.vect k))).objPoint
      (P.one (FinBimodCat.regular (FinTensorCat.vect k))) ≫ (curryMap Φ).app (op ⦋0⦌))
  {x : H.Obj} (hx : c ≫ l = H.objPoint x ≫ (curryMap (𝟙 H)).app (op ⦋0⦌))
  {Y : NUpleSimplicialSpace.{0} 1}
  (L : (FinBimodCat.regular (FinTensorCat.vect k) ⟶
    FinBimodCat.regular (FinTensorCat.vect k)) ⥤ hoCat Y) [L.IsEquivalence]
  (p : Y = legsHom l l) (hL : legsLabel P Φ hc₀ hc₀ ≅ L ⋙ hoCat.map (eqToHom p))

include hH hHf kU cU hΦ hL in
/-- **The loops on a leg**, read in bimodule functors. -/
theorem exists_loopsLabel_of_leg :
    (legsLoops hH hx ⋙ hoCat.map (eqToHom p.symm) ⋙ L.inv).IsEquivalence ∧
      Nonempty (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)) ≅
        (legsLoops hH hx ⋙ hoCat.map (eqToHom p.symm) ⋙ L.inv).obj (𝟙 (pt hH x))) := by
  obtain ⟨E, ⟨h⟩⟩ := exists_legReading P hH hHf kU cU Φ hΦ hc₀ hx
  obtain ⟨j⟩ := nonempty_iso_comp_inv (arrFunctor hH x x) (E.hom () ()) L
    (q := hoCat.map (eqToHom p)) (q' := hoCat.map (eqToHom p.symm))
    (by rw [← hoCat.map_comp, eqToHom_trans, eqToHom_refl, hoCat.map_id]) hL _ h
  have kH : ∀ K, SSet.KanComplex (H.obj K) := fun K => hHf.kanComplex_obj K
  have hT := isEquivalence_hoCat_map_of_levelwise (toLegsHom (𝟙 H) hx hx)
    (fun K => kanComplex_homSpace_obj kH _ _ K) (kanComplex_legsHom_obj _ _ kH kU kU)
    (isWeakEquivalence_toLegsHom_app (𝟙 H) hx hx kH kH
      (fun _ => isWeakEquivalence_id _) kU cU kU cU)
  have := hT.2 (hT.1.1 (hH.1.homSpace _ _).isSegalSpace_zeroSlice)
  have := isEquivalence_hoCat_map_eqToHom p.symm
  have : (legsLoops hH hx).IsEquivalence := Functor.isEquivalence_trans _ _
  exact ⟨Functor.isEquivalence_trans _ _, ⟨E.idIso () ≪≫ j.app _⟩⟩

end Leg

section Circle

variable {H : NUpleSimplicialSpace.{0} 2} {hH : IsCompleteNFoldSegal H} {x : H.Obj}
  {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type} {τ : W _⦋0⦌ ⟶ discreteSpace S}
  {h : IsMarked τ} (M : MarkMap h (isMarked_cells hH)) {a o : MarkedBicat h}
  (ha : M.pseudofunctor.obj a = pt hH x)
  {C : Type*} [Category C] (L' : (pt hH x ⟶ pt hH x) ⥤ C)

/-- An object carried to a point keeps its identity. -/
theorem nonempty_homMap_id : Nonempty ((homMap M ha ha).obj (𝟙 a) ≅ 𝟙 (pt hH x)) := by
  have key : ∀ {b : MarkedBicat (isMarked_cells hH)} (hb : M.pseudofunctor.obj a = b),
      Nonempty ((homMap M hb hb).obj (𝟙 a) ≅ 𝟙 b) := by
    rintro b rfl
    exact ⟨M.pseudofunctor.mapId a⟩
  exact key ha

/-- **The reading along an invertible circle.** -/
theorem exists_circleReading {f : a ⟶ o} (hf : CobordismLow.DimensionTwo.DualPart.IsInvertible f)
    {one : C} (u₀ : one ≅ L'.obj (𝟙 (pt hH x))) :
    ∃ (R : (a ⟶ o) ⥤ C) (_ : postcomp a f ⋙ R ≅ homMap M ha ha ⋙ L') (_ : one ≅ R.obj f),
      L'.IsEquivalence → (homMap M ha ha).IsEquivalence → R.IsEquivalence := by
  obtain ⟨g, ⟨i⟩, ⟨i'⟩⟩ := hf
  obtain ⟨j⟩ := nonempty_homMap_id M ha
  refine ⟨postcomp a g ⋙ homMap M ha ha ⋙ L',
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (associatorNatIsoLeft a f g ≪≫ (postcomposing a a a).mapIso i.symm ≪≫
        rightUnitorNatIso a a) _ ≪≫ Functor.leftUnitor _,
    u₀ ≪≫ L'.mapIso j.symm ≪≫ (homMap M ha ha ⋙ L').mapIso i, fun hL hM => ?_⟩
  have : (postcomp a g).IsEquivalence :=
    Functor.IsEquivalence.mk'  (postcomp a f)
      ((rightUnitorNatIso a o).symm ≪≫ (postcomposing a o o).mapIso i'.symm ≪≫
        (associatorNatIsoLeft a g f).symm)
      (associatorNatIsoLeft a f g ≪≫ (postcomposing a a a).mapIso i.symm ≪≫
        rightUnitorNatIso a a)
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ (postcomp a g) _ this
    (@Functor.isEquivalence_trans _ _ _ _ _ _ (homMap M ha ha) _ hM hL)

end Circle

section Theta

variable {H : NUpleSimplicialSpace.{0} 2} {hH : IsCompleteNFoldSegal H} {x : H.Obj}
  {Fl : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : Fl ⟶ H.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ Fl}
  (hx : c ≫ l = H.objPoint x ≫ (curryMap (𝟙 H)).app (op ⦋0⦌))
  {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type} {τ : W _⦋0⦌ ⟶ discreteSpace S}
  {h : IsMarked τ} (M : MarkMap h (isMarked_cells hH)) {a : MarkedBicat h}
  (ha : M.pseudofunctor.obj a = pt hH x)

/-- The arrow of an image of a cell is the image of its arrow. -/
theorem arrow_homMap_map {t t' : a ⟶ a} (η : t ⟶ t') {γ : Δ[1] ⟶ (W.obj (op ⦋1⦌)).obj (op ⦋0⦌)}
    (hη : HoPoint.arrow (hZ := h.isPinned.segal 1) η = (pathArrow γ).map (constMap _)) :
    HoPoint.arrow (hZ := (isMarked_cells hH).isPinned.segal 1) ((homMap M ha ha).map η) =
      (pathArrow (γ ≫ (M.space.app (op ⦋1⦌)).app (op ⦋0⦌))).map (constMap _) := by
  have key : ∀ {b : MarkedBicat (isMarked_cells hH)} (hb : M.pseudofunctor.obj a = b),
      HoPoint.arrow (hZ := (isMarked_cells hH).isPinned.segal 1) ((homMap M hb hb).map η) =
      (pathArrow (γ ≫ (M.space.app (op ⦋1⦌)).app (op ⦋0⦌))).map (constMap _) := by
    rintro b rfl
    refine (IsPinned.arrow_mapCell h.isPinned (isMarked_cells hH).isPinned M.space (hx := rfl)
      (hy := rfl) η).trans ?_
    rw [hη, HoArrow.map_map, ← constMap_naturality, ← HoArrow.map_map, pathArrow_map]
  exact key ha

variable {D₁ D : NUpleSimplicialSpace.{0} 1} (Sm : D₁ ⟶ legsHom l l) (Zm : D₁ ⟶ D)
  {C : Type*} [Category C] (Λ' : hoCat (legsHom l l) ⥤ C) (Λ : hoCat D ⥤ C)
  (εZ : hoCat.map Sm ⋙ Λ' ≅ hoCat.map Zm ⋙ Λ)
  {K : SSet.{0}} (Qr : K ⟶ (W.obj (op ⦋1⦌)).obj (op ⦋0⦌)) (g₁ : K ⟶ D₁.obj (op (zeroIndex 1)))
  {σ : K ⟶ (H.homSpace x x).obj (op (zeroIndex 1))}
  (hσ : σ ≫ objLevel _ ≫ (pairPins H x x).app (op ⦋0⦌) =
    Qr ≫ (M.space.app (op ⦋1⦌)).app (op ⦋0⦌))
  (Hσ : K ⊗ Δ[1] ⟶ (legsHom l l).obj (op (zeroIndex 1)))
  (h₀ : SSet.ι₀ ≫ Hσ = σ ≫ (toLegsHom (𝟙 H) hx hx).app (op (zeroIndex 1)))
  (h₁ : SSet.ι₁ ≫ Hσ = g₁ ≫ Sm.app (op (zeroIndex 1)))
  (f : K _⦋0⦌ → (a ⟶ a)) (hf : ∀ c, (f c).edge = Qr.app (op ⦋0⦌) c)

include hσ h₀ h₁ hf εZ in
set_option maxHeartbeats 800000 in
/-- **The comparison with the values.** -/
theorem exists_movedTheta :
    ∃ θ₀ : ∀ c₀, (homMap M ha ha ⋙ legsLoops hH hx ⋙ Λ').obj (f c₀) ⟶
        Λ.obj (hoCat.mk ((g₁ ≫ Zm.app (op (zeroIndex 1))).app (op ⦋0⦌) c₀)),
      (∀ c₀, IsIso (θ₀ c₀)) ∧
      ∀ (d d' : K _⦋0⦌) (δ : Δ[1] ⟶ K) (_ : intervalVertex 0 ≫ δ = SSet.const d)
        (_ : intervalVertex 1 ≫ δ = SSet.const d') (η : f d ⟶ f d')
        (_ : HoPoint.arrow (hZ := h.isPinned.segal 1) η = (pathArrow (δ ≫ Qr)).map (constMap _))
        (e₀ : intervalVertex 0 ≫ δ ≫ g₁ ≫ Zm.app (op (zeroIndex 1)) =
          SSet.const ((g₁ ≫ Zm.app (op (zeroIndex 1))).app (op ⦋0⦌) d))
        (e₁ : intervalVertex 1 ≫ δ ≫ g₁ ≫ Zm.app (op (zeroIndex 1)) =
          SSet.const ((g₁ ≫ Zm.app (op (zeroIndex 1))).app (op ⦋0⦌) d')),
        (homMap M ha ha ⋙ legsLoops hH hx ⋙ Λ').map η ≫ θ₀ d' =
          θ₀ d ≫ Λ.map (pathHom (δ ≫ g₁ ≫ Zm.app (op (zeroIndex 1))) e₀ e₁) := by
  let N : arrFunctor hH x x ⋙ legsLoops hH hx ≅ hoCat.map (toLegsHom (𝟙 H) hx hx) :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (arrFunctor hH x x).asEquivalence.unitIso.symm _ ≪≫
      Functor.leftUnitor _
  let Qm := Qr ≫ (M.space.app (op ⦋1⦌)).app (op ⦋0⦌)
  let f' := fun c => (homMap M ha ha).obj (f c)
  have hf' : ∀ c, (f' c).edge = Qm.app (op ⦋0⦌) c := fun c =>
    (homMap_obj_edge M ha ha (f c)).trans (congrArg (mapPoint M.space) (hf c))
  let π := fun c => pathTheta (hX := hH) N hσ Hσ h₀ h₁ f' hf' c
  refine ⟨fun c => Λ'.map (π c) ≫ εZ.hom.app (hoCat.mk (show D₁.Obj from g₁.app (op ⦋0⦌) c)),
    fun c => ?_, fun d d' δ u₀ u₁ η hη e₀ e₁ => ?_⟩
  · have : IsIso (π c) := isIso_pathTheta N hσ Hσ h₀ h₁ f' hf' c
    exact IsIso.comp_isIso' (Functor.map_isIso _ _) (Iso.isIso_hom (εZ.app _))
  have hv : ∀ {v : Fin 2} {c}, intervalVertex v ≫ δ = SSet.const c →
      intervalVertex v ≫ δ ≫ g₁ = SSet.const (g₁.app (op ⦋0⦌) c) := fun hc =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g₁) hc).trans (SSet.const_comp _ _))
  have hvS : ∀ {v : Fin 2} {c}, intervalVertex v ≫ δ = SSet.const c →
      intervalVertex v ≫ δ ≫ g₁ ≫ Sm.app (op (zeroIndex 1)) =
        SSet.const ((g₁ ≫ Sm.app (op (zeroIndex 1))).app (op ⦋0⦌) c) := fun hc =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans (SSet.const_comp _ _))
  have key := comp_pathTheta (hX := hH) N hσ Hσ h₀ h₁ f' hf' d d' δ u₀ u₁ ((homMap M ha ha).map η)
    ((arrow_homMap_map M ha η hη).trans (congrArg (fun t => (pathArrow t).map (constMap _))
      (Category.assoc _ _ _))) (hvS u₀) (hvS u₁)
  have hn := εZ.hom.naturality (pathHom (δ ≫ g₁) (hv u₀) (hv u₁))
  simp only [Functor.comp_map] at hn
  rw [map_pathHom Sm (δ ≫ g₁) (hv u₀) (hv u₁)
      ((congrArg (intervalVertex 0 ≫ ·) (Category.assoc _ _ _)).trans (hvS u₀))
      ((congrArg (intervalVertex 1 ≫ ·) (Category.assoc _ _ _)).trans (hvS u₁)),
    map_pathHom Zm (δ ≫ g₁) (hv u₀) (hv u₁)
      ((congrArg (intervalVertex 0 ≫ ·) (Category.assoc _ _ _)).trans e₀)
      ((congrArg (intervalVertex 1 ≫ ·) (Category.assoc _ _ _)).trans e₁)] at hn
  simp only [Category.assoc] at hn
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Λ'.map_comp _ _).symm.trans
    ((congrArg Λ'.map key).trans (Λ'.map_comp _ _)))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (Λ'.map _ ≫ ·) hn).trans
    (Category.assoc _ _ _).symm)

end Theta

end FusionFieldTheory.Handles
