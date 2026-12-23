/-
Moving endomorphisms of arrows along paths and through the model of `Fus`.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.Replacement
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.NonzeroTransfer
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SpanTransfer

/-!
# Transfers of endomorphisms along paths and through the model

The endomorphisms of an arrow correspond to those of an arrow between equivalent objects, and
those of an arrow between images from a full sub-space to those of an arrow in the image.
Whiskering factors move back, the arrows of a factor having the same components, or one preimage
in the model.

* `HigherFusion.exists_path_transfer`: along paths of the ends.
* `HigherFusion.exists_fullSub_transfer`: through a full sub-space, as the model of `Fus` is.
-/

universe u₁ v₁

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading TensorCat
open TensorCat.TCPresentation (homSpaceArrow)
open FusionFieldTheory (Core.exists_pathUple_obj Core.isCompleteNFoldSegal_pathUple)

noncomputable section

namespace HigherFusion

/-- A map of spaces keeps the component of an arrow, isomorphic arrows having the same one. -/
theorem π₀_mk_homSpaceArrow_map {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 3)}
    (hY : IsCompleteNFoldSegal Y)
    (g : X ⟶ Y) {a b : X.Obj} (k : (X.homSpace a b).Obj)
    {l : (Y.homSpace (objMap g a) (objMap g b)).Obj}
    (i : hoCat.mk (objMap (homSpaceMap g a b) k) ≅ hoCat.mk l) :
    SSet.π₀.mk (objMap ((curryMap g).app (op ⦋1⦌)) (objMap (homSpaceArrow X a b) k)) =
      SSet.π₀.mk (objMap (homSpaceArrow Y (objMap g a) (objMap g b)) l) := by
  have h₁ : SSet.π₀.mk (objMap (homSpaceArrow Y (objMap g a) (objMap g b))
        (objMap (homSpaceMap g a b) k)) =
      SSet.π₀.mk (objMap ((curryMap g).app (op ⦋1⦌)) (objMap (homSpaceArrow X a b) k)) :=
    congrArg SSet.π₀.mk (congrArg (fun t => objMap t k) (homSpaceMap_comp_homSpaceArrow g a b))
  have h₂ : SSet.π₀.mk (objMap (homSpaceArrow Y (objMap g a) (objMap g b))
        (objMap (homSpaceMap g a b) k)) =
      SSet.π₀.mk (objMap (homSpaceArrow Y (objMap g a) (objMap g b)) l) :=
    HigherCat.Bridge.π₀_mk_app_eq ((homSpaceArrow Y _ _).app (op (zeroIndex (n + 2))))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hY _ _) _ _).1
        (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hY _ _) i))
  exact h₁.symm.trans h₂

/-- An equivalence on arrows hits every arrow. -/
theorem exists_objMap_iso {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)} (f : X ⟶ Y)
    [(hoCat.map f).IsEquivalence] (l : Y.Obj) :
    ∃ k : X.Obj, Nonempty (hoCat.mk (objMap f k) ≅ hoCat.mk l) :=
  let ⟨k, hk⟩ := hoCat.mk_bijective.2 ((hoCat.map f).objPreimage (hoCat.mk l))
  ⟨k, ⟨(hoCat.map f).mapIso (eqToIso hk) ≪≫ (hoCat.map f).objObjPreimageIso (hoCat.mk l)⟩⟩

/-- **Along paths of the ends.** -/
theorem exists_path_transfer {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X)
    {u u' z z' : X.Obj} (hu : IsEquivalentObj X u u') (hz : IsEquivalentObj X z z')
    (W : (X.homSpace u z).Obj) :
    ∃ (W' : (X.homSpace u' z').Obj) (T : hoCat ((X.homSpace u z).homSpace W W) ⥤
        hoCat ((X.homSpace u' z').homSpace W' W')),
      SSet.π₀.mk (objMap (homSpaceArrow X u' z') W') =
          SSet.π₀.mk (objMap (homSpaceArrow X u z) W) ∧
        T.IsEquivalence ∧ KeepsClasses T ∧
        ∀ {S : Type u₁} [Category.{v₁} S] {y y' : X.Obj}, IsEquivalentObj X y y' →
          ∀ (r' : (X.homSpace u' y').Obj) (π' : (X.homSpace y' z').Obj),
            ∃ (r : (X.homSpace u y).Obj) (π : (X.homSpace y z).Obj),
              SSet.π₀.mk (objMap (homSpaceArrow X u y) r) =
                  SSet.π₀.mk (objMap (homSpaceArrow X u' y') r') ∧
                SSet.π₀.mk (objMap (homSpaceArrow X y z) π) =
                  SSet.π₀.mk (objMap (homSpaceArrow X y' z') π') ∧
                ∀ (G : S ⥤ hoCat ((X.homSpace u z).homSpace W W))
                  (G' : S ⥤ hoCat ((X.homSpace u' z').homSpace W' W')),
                  (∀ s, Nonempty (T.obj (G.obj s) ≅ G'.obj s)) →
                    HasWhiskerFactor hX G' r' π' →
                      HasWhiskerFactor hX G r π := by
  obtain ⟨γ, rfl, rfl⟩ := Core.exists_pathUple_obj hX hu
  obtain ⟨δ, rfl, rfl⟩ := Core.exists_pathUple_obj hX hz
  have hP := Core.isCompleteNFoldSegal_pathUple hX
  have hw : ∀ (i : Fin 2) K, IsWeakEquivalence ((pathUple.ev X i).app K) := fun i K =>
    have : SSet.KanComplex (X.obj K) := hX.2.1 K.unop
    isWeakEquivalence_pathSpace_ev (X.obj K) i
  have h₁ := fun i a b => isEquivalence_map_homSpaceMap hP hX (pathUple.ev X i) (hw i) a b
  have h₂ := fun i a b (k : ((pathUple X).homSpace a b).Obj) =>
    isEquivalence_map_homSpaceMap₂ hP hX (pathUple.ev X i) (hw i) a b k k
  have move : ∀ {a b : (pathUple X).Obj} (k : ((pathUple X).homSpace a b).Obj) {l l'},
      Nonempty (hoCat.mk (objMap (homSpaceMap (pathUple.ev X 0) a b) k) ≅ hoCat.mk l) →
      Nonempty (hoCat.mk (objMap (homSpaceMap (pathUple.ev X 1) a b) k) ≅ hoCat.mk l') →
      SSet.π₀.mk (objMap (homSpaceArrow X _ _) l) = SSet.π₀.mk (objMap (homSpaceArrow X _ _) l') :=
    fun {a b} k {l l'} ⟨i⟩ ⟨i'⟩ => (π₀_mk_homSpaceArrow_map hX _ k i).symm.trans
      ((π₀_mk_pathSpace_ev _ _).trans (π₀_mk_homSpaceArrow_map hX _ k i'))
  have := h₁ 0 γ δ
  have := h₁ 1 γ δ
  obtain ⟨W₀, ⟨j⟩⟩ := exists_objMap_iso (homSpaceMap (pathUple.ev X 0) γ δ) W
  have := h₂ 0 γ δ W₀
  have := h₂ 1 γ δ W₀
  obtain ⟨T, hT, hTk, hback⟩ := exists_span_transfer hP hX hX (pathUple.ev X 0)
    (pathUple.ev X 1) j
  refine ⟨_, T, (move W₀ ⟨j⟩ ⟨Iso.refl _⟩).symm, hT, hTk, fun {S _ y y'} hy r' π' => ?_⟩
  obtain ⟨ε, rfl, rfl⟩ := Core.exists_pathUple_obj hX hy
  have := h₁ 1 γ ε
  have := h₁ 1 ε δ
  obtain ⟨r₀, ⟨i⟩⟩ := exists_objMap_iso (homSpaceMap (pathUple.ev X 1) γ ε) r'
  obtain ⟨π₀, ⟨k⟩⟩ := exists_objMap_iso (homSpaceMap (pathUple.ev X 1) ε δ) π'
  have := h₂ 0 γ ε r₀
  have := h₂ 1 γ ε r₀
  exact ⟨_, _, move r₀ ⟨Iso.refl _⟩ ⟨i⟩, move π₀ ⟨Iso.refl _⟩ ⟨k⟩, fun G G' hG h =>
    hback hG (h.congr i.symm k.symm (Iso.refl _) fun s => by simp)⟩

/-- **Through a full sub-space.** Along two maps out of a space, the first fully faithful and
surjective on arrows, the second with an image that a property of arrows cuts out. -/
theorem exists_fullSub_transfer {n : ℕ} {M X A : NUpleSimplicialSpace.{0} (n + 3)}
    (hM : IsCompleteNFoldSegal M) (hX : IsCompleteNFoldSegal X) (hA : IsCompleteNFoldSegal A)
    (ι : M ⟶ X) (τ : M ⟶ A) (Q : ∀ a b : A.Obj, (A.homSpace a b).Obj → Prop)
    (hι : ∀ a b, (hoCat.map (homSpaceMap ι a b)).IsEquivalence)
    (hτ : ∀ a b, (hoCat.map (homSpaceMap τ a b)).Full ∧ (hoCat.map (homSpaceMap τ a b)).Faithful)
    (hι₂ : ∀ a b (k : (M.homSpace a b).Obj), (endImage ι k).IsEquivalence)
    (hτ₂ : ∀ a b (k : (M.homSpace a b).Obj), (endImage τ k).IsEquivalence)
    (hQ : ∀ a b (k : (M.homSpace a b).Obj), Q _ _ (objMap (homSpaceMap τ a b) k))
    (hQ' : ∀ a b l, Q (objMap τ a) (objMap τ b) l →
      ∃ k, Nonempty (hoCat.mk (objMap (homSpaceMap τ a b) k) ≅ hoCat.mk l))
    {v m : M.Obj} (W : (X.homSpace (objMap ι v) (objMap ι m)).Obj) :
    ∃ (W' : (A.homSpace (objMap τ v) (objMap τ m)).Obj)
      (T : hoCat ((X.homSpace (objMap ι v) (objMap ι m)).homSpace W W) ⥤
        hoCat ((A.homSpace (objMap τ v) (objMap τ m)).homSpace W' W')),
      Q _ _ W' ∧ T.IsEquivalence ∧ KeepsClasses T ∧
        ∀ {S : Type u₁} [Category.{v₁} S] {y : M.Obj}
          (r' : (A.homSpace (objMap τ v) (objMap τ y)).Obj)
          (π' : (A.homSpace (objMap τ y) (objMap τ m)).Obj),
          Q _ _ r' → Q _ _ π' →
          ∃ (r₀ : (M.homSpace v y).Obj) (π : (X.homSpace (objMap ι y) (objMap ι m)).Obj),
            Nonempty (hoCat.mk (objMap (homSpaceMap τ v y) r₀) ≅ hoCat.mk r') ∧
              ∀ (G : S ⥤ hoCat ((X.homSpace (objMap ι v) (objMap ι m)).homSpace W W))
                (G' : S ⥤ hoCat ((A.homSpace (objMap τ v) (objMap τ m)).homSpace W' W')),
                (∀ s, Nonempty (T.obj (G.obj s) ≅ G'.obj s)) →
                  HasWhiskerFactor hA G' r' π' →
                    HasWhiskerFactor hX G (objMap (homSpaceMap ι v y) r₀) π := by
  have := hι v m
  obtain ⟨_, _⟩ := hτ v m
  obtain ⟨W₀, ⟨j⟩⟩ := exists_objMap_iso (homSpaceMap ι v m) W
  have := hι₂ v m W₀
  have := hτ₂ v m W₀
  obtain ⟨T, hT, hTk, hback⟩ := exists_span_transfer hM hX hA ι τ j
  refine ⟨_, T, hQ v m W₀, hT, hTk, fun {S _ y} r' π' hr hπ => ?_⟩
  obtain ⟨r₀, ⟨i⟩⟩ := hQ' _ _ r' hr
  obtain ⟨π₀, ⟨k⟩⟩ := hQ' _ _ π' hπ
  have := hι₂ v y r₀
  have := hτ₂ v y r₀
  exact ⟨r₀, objMap (homSpaceMap ι y m) π₀, ⟨i⟩, fun G G' hG h =>
    hback hG (h.congr i.symm k.symm (Iso.refl _) fun s => by simp)⟩

end HigherFusion

end
