/-
The corner of a pair at the action.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerKuenneth
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairedActions

/-!
# The retract of a paired corner

At the image of a pair the action of the first factor and the retract of the unit of the second,
folded, give a retract along which composition is fully faithful and that whiskering by the pair,
then acting, carries to the endomorphism at the step.

## Main results

* `HigherFusion.exists_pairedCorner`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open HigherFusion.BarResolution

noncomputable section

namespace HigherFusion

/-- A witness and an image of a witness with the same image have the same three arrows there. -/
theorem objMap_homSpaceMap_legs {n : ℕ} {S Y X : NUpleSimplicialSpace.{0} (n + 3)} (a : S ⟶ Y)
    (F : Y ⟶ X) {o₁ o₂ o₃ : S.Obj}
    {q : (Y.compSpace (objMap a o₁) (objMap a o₂) (objMap a o₃)).Obj}
    {t : (S.compSpace o₁ o₂ o₃).Obj}
    (h : objMap (compSpaceMap F (objMap a o₁) (objMap a o₂) (objMap a o₃)) q =
      objMap (compSpaceMap (a ≫ F) o₁ o₂ o₃) t)
    {A : (S.homSpace o₁ o₂).Obj} {B : (S.homSpace o₂ o₃).Obj} {D : (S.homSpace o₁ o₃).Obj}
    (ta : objMap (S.compFirst o₁ o₂ o₃) t = A) (tb : objMap (S.compSecond o₁ o₂ o₃) t = B)
    (td : objMap (S.compComposite o₁ o₂ o₃) t = D) :
    objMap (homSpaceMap (a ≫ F) o₁ o₂) A =
        objMap (homSpaceMap F (objMap a o₁) (objMap a o₂)) (objMap (Y.compFirst _ _ _) q) ∧
      objMap (homSpaceMap (a ≫ F) o₂ o₃) B =
        objMap (homSpaceMap F (objMap a o₂) (objMap a o₃)) (objMap (Y.compSecond _ _ _) q) ∧
      objMap (homSpaceMap (a ≫ F) o₁ o₃) D =
        objMap (homSpaceMap F (objMap a o₁) (objMap a o₃)) (objMap (Y.compComposite _ _ _) q) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (objMap_eq_of_comm (compSpaceMap_comp_compFirst (a ≫ F) o₁ o₂ o₃) ta).symm.trans
      ((congrArg (objMap (X.compFirst _ _ _)) h).symm.trans
        (objMap_eq_of_comm (compSpaceMap_comp_compFirst F _ _ _) rfl))
  · exact (objMap_eq_of_comm (compSpaceMap_comp_compSecond (a ≫ F) o₁ o₂ o₃) tb).symm.trans
      ((congrArg (objMap (X.compSecond _ _ _)) h).symm.trans
        (objMap_eq_of_comm (compSpaceMap_comp_compSecond F _ _ _) rfl))
  · exact (objMap_eq_of_comm (compSpaceMap_comp_compComposite (a ≫ F) o₁ o₂ o₃) td).symm.trans
      ((congrArg (objMap (X.compComposite _ _ _)) h).symm.trans
        (objMap_eq_of_comm (compSpaceMap_comp_compComposite F _ _ _) rfl))

/-- A retract of the class of an image onto a split inclusion, at renamed ends. -/
theorem exists_splitInclusion_congr {m : ℕ} {S V : NUpleSimplicialSpace.{0} (m + 2)} (φ : S ⟶ V)
    (hV : IsCompleteNFoldSegal V) {a b : S.Obj} (u : (S.homSpace a b).Obj) {A A' B : V.Obj}
    (hA : objMap φ a = A) (hA' : objMap φ a = A') (hB' : objMap φ b = B)
    (hy : ∃ y₀, IsSplitInclusion hV y₀ ∧
      ∃ (i : y₀ ⟶ hoCat.mk (objMap (homSpaceMapOfEq φ hA (rfl : objMap φ b = _)) u))
        (r : hoCat.mk (objMap (homSpaceMapOfEq φ hA (rfl : objMap φ b = _)) u) ⟶ y₀),
          i ≫ r = 𝟙 y₀) :
    ∃ y₀, IsSplitInclusion hV y₀ ∧
      ∃ (i : y₀ ⟶ hoCat.mk (objMap (homSpaceMapOfEq φ hA' hB') u))
        (r : hoCat.mk (objMap (homSpaceMapOfEq φ hA' hB') u) ⟶ y₀), i ≫ r = 𝟙 y₀ := by
  subst hA hA' hB'
  exact hy

/-- Squares of actions give a retract that the action carries to the folded step. -/
theorem exists_retract_of_squares {P₁ P₂ Q Q₁ Q₂ R : Type*} [Category P₁] [Category P₂]
    [Category Q] [Category Q₁] [Category Q₂] [Category R] {Φ : P₁ × P₂ ⥤ Q} {Ψ : Q₁ × Q₂ ⥤ R}
    {T₁ : P₁ ⥤ Q₁} {T₂ : P₂ ⥤ Q₂} {T : Q ⥤ R} (J : T₁.prod T₂ ⋙ Ψ ≅ Φ ⋙ T) {q₁ : P₁} {q₂ y : P₂}
    {s₁ : Q₁} {s₂ : Q₂} (j₁ : T₁.obj q₁ ≅ s₁) (j₂ : T₂.obj q₂ ≅ s₂) {i : y ⟶ q₂} {r : q₂ ⟶ y}
    (hir : i ≫ r = 𝟙 y) {s : R} {ε : s ⟶ s} (K : Ψ.obj (s₁, s₂) ≅ s)
    (hK : Ψ.map (Prod.mkHom (𝟙 s₁) (j₂.inv ≫ T₂.map (r ≫ i) ≫ j₂.hom)) ≫ K.hom = K.hom ≫ ε) :
    ∃ (i' : Φ.obj (q₁, y) ⟶ Φ.obj (q₁, q₂)) (r' : Φ.obj (q₁, q₂) ⟶ Φ.obj (q₁, y)),
      i' ≫ r' = 𝟙 _ ∧ ∃ k : T.obj (Φ.obj (q₁, q₂)) ≅ s, T.map (r' ≫ i') ≫ k.hom = k.hom ≫ ε := by
  obtain ⟨k, hk⟩ := exists_iso_map_of_squares J j₁ j₂ (r ≫ i) K hK
  refine ⟨Φ.map (Prod.mkHom (𝟙 q₁) i), Φ.map (Prod.mkHom (𝟙 q₁) r), ?_, k, ?_⟩
  · exact (Φ.map_comp _ _).symm.trans
      ((congrArg Φ.map (Prod.ext (Category.comp_id _) hir)).trans (Φ.map_id _))
  · rw [← Φ.map_comp]
    have hm : Prod.mkHom (𝟙 q₁) r ≫ Prod.mkHom (𝟙 q₁) i = Prod.mkHom (𝟙 q₁) (r ≫ i) :=
      Prod.ext (Category.comp_id _) rfl
    rwa [hm]

/-- The class of the image of an identity is invertible. -/
theorem isIso_homMk_image_idHom {m : ℕ} {S V : NUpleSimplicialSpace.{0} (m + 1)} (φ : S ⟶ V)
    {a : S.Obj} {A A' : V.Obj} (hA : objMap φ a = A) (hA' : objMap φ a = A') :
    IsIso (hoCat.homMk (objMap (homSpaceMapOfEq φ hA hA') (S.idHom a))) := by
  subst hA hA'
  rw [homSpaceMapOfEq_rfl, objMap_homSpaceMap_idHom, hoCat.homMk_idHom]
  infer_instance

variable {n : ℕ} {X S : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  (G : X ⊗ X ⟶ X) (a : S ⟶ X ⊗ X)

set_option maxHeartbeats 1000000 in
/-- **The corner of a pair at the action.** The retract of the unit of the second factor, folded,
gives an endomorphism that the whiskering by the pair, then acting, carries to the step. -/
theorem exists_pairedCorner {o₁ o₂ : S.Obj} {o l : (S.homSpace o₁ o₁).Obj}
    {g d : (S.homSpace o₁ o₂).Obj} {act : ((S.homSpace o₁ o₂).homSpace d g).Obj}
    {η : ((S.homSpace o₁ o₁).homSpace o l).Obj} {r₀ : ((S.homSpace o₁ o₂).homSpace g d).Obj}
    {wt tu : (S.compSpace o₁ o₁ o₂).Obj} (ha : objMap (S.compFirst o₁ o₁ o₂) wt = l)
    (hb : objMap (S.compSecond o₁ o₁ o₂) wt = g) (hd : objMap (S.compComposite o₁ o₁ o₂) wt = d)
    (oa : objMap (S.compFirst o₁ o₁ o₂) tu = o) (ob : objMap (S.compSecond o₁ o₁ o₂) tu = g)
    (od : objMap (S.compComposite o₁ o₁ o₂) tu = g)
    {u₁ : ((S.compSpace o₁ o₁ o₂).homSpace tu wt).Obj}
    (ua : objMap (homSpaceMapOfEq (S.compFirst o₁ o₁ o₂) oa ha) u₁ = η)
    (ub : objMap (homSpaceMapOfEq (S.compSecond o₁ o₁ o₂) ob hb) u₁ =
      (S.homSpace o₁ o₂).idHom g)
    (ud : objMap (homSpaceMapOfEq (S.compComposite o₁ o₁ o₂) od hd) u₁ = r₀)
    (hr : hoCat.homMk r₀ ≫ hoCat.homMk act = 𝟙 (hoCat.mk g))
    {gr : (S.homSpace o₂ o₁).Obj}
    (adj : Bicategory.Adjunction ((readHom hX (a ≫ G) o₁ o₂).obj (hoCat.mk g))
      ((readHom hX (a ≫ G) o₂ o₁).obj (hoCat.mk gr)))
    (ψ : (readHom hX (a ≫ G) o₁ o₁).obj (hoCat.mk l) ≅
      (readHom hX (a ≫ G) o₁ o₂).obj (hoCat.mk g) ≫
        (readHom hX (a ≫ G) o₂ o₁).obj (hoCat.mk gr))
    (hψ : (readHom hX (a ≫ G) o₁ o₂).map (hoCat.homMk act) =
      (readIso hX (a ≫ G) wt ha hb hd).hom ≫
        Bicategory.whiskerRight ψ.hom ((readHom hX (a ≫ G) o₁ o₂).obj (hoCat.mk g)) ≫
          (Bicategory.associator _ _ _).hom ≫
          Bicategory.whiskerLeft ((readHom hX (a ≫ G) o₁ o₂).obj (hoCat.mk g)) adj.counit ≫
            (Bicategory.rightUnitor _).hom)
    {u : X.Obj} (hG : lift (𝟙 X) (toPointShape X ≫ pointMap X u) ≫ G = 𝟙 X) {x : X.Obj}
    (hP : objMap (lift (𝟙 X) (toPointShape X ≫ pointMap X u)) x = objMap a o₁)
    {t : (X.homSpace x x).Obj} {f : ((X ⊗ X).homSpace (objMap a o₁) (objMap a o₁)).Obj}
    (hf : objMap (homSpaceMapOfEq (lift (𝟙 X) (toPointShape X ≫ pointMap X u)) hP hP) t = f)
    {d₂ : ((X ⊗ X).homSpace (objMap a o₁) (objMap a o₂)).Obj}
    (τ : (arrowSpan (hX.tensor hX) (objMap a o₁) (objMap a o₁) (objMap a o₂)).Point f
      (objMap (homSpaceMap a o₁ o₂) g) d₂)
    (hq₁ : objMap (compSpaceMap (fst X X) _ _ _) τ.pt =
      objMap (compSpaceMap (a ≫ fst X X) o₁ o₁ o₂) wt)
    (hq₂ : objMap (compSpaceMap (snd X X) _ _ _) τ.pt =
      objMap (compSpaceMap (a ≫ snd X X) o₁ o₁ o₂) tu)
    {z : (X.homSpace (objMap (a ≫ snd X X) o₁) (objMap (a ≫ snd X X) o₁)).Obj}
    (hz : objMap (homSpaceMap (a ≫ snd X X) o₁ o₁) o = z)
    (hy : ∃ y₀, IsSplitInclusion (isCompleteNFoldSegal_homSpace hX _ _) y₀ ∧
      ∃ (i : y₀ ⟶ hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap (a ≫ snd X X) o₁ o₁) hz
          (rfl : objMap _ l = _)) η))
        (r : hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap (a ≫ snd X X) o₁ o₁) hz
          (rfl : objMap _ l = _)) η) ⟶ y₀), i ≫ r = 𝟙 y₀)
    {s₁ : hoCat ((X.homSpace (objMap (fst X X) (objMap a o₁))
        (objMap (fst X X) (objMap a o₂))).homSpace (objMap (homSpaceMap (fst X X) _ _) d₂)
      (objMap (homSpaceMap (fst X X) _ _) (objMap (homSpaceMap a o₁ o₂) g)))}
    (hs₁ : ∀ eA eT, hoCat.homMk s₁.as =
      hoCat.homMk (objMap (homSpaceMapOfEq (homSpaceMap (a ≫ fst X X) o₁ o₂) eA eT) act))
    {s₂ : hoCat ((X.homSpace (objMap (snd X X) (objMap a o₁))
        (objMap (snd X X) (objMap a o₂))).homSpace (objMap (homSpaceMap (snd X X) _ _) d₂)
      (objMap (homSpaceMap (snd X X) _ _) (objMap (homSpaceMap a o₁ o₂) g)))}
    (hs₂ : ∀ e, hoCat.homMk s₂.as = eqToHom (congrArg hoCat.mk e)) :
    ∃ φ : s₂ ⟶ s₂, ∀ {s : hoCat ((X.homSpace (objMap G (objMap a o₁))
        (objMap G (objMap a o₂))).homSpace (objMap (homSpaceMap G _ _) d₂)
      (objMap (homSpaceMap G _ _) (objMap (homSpaceMap a o₁ o₂) g)))} (ε : s ⟶ s)
      (K : (pairedArrows hX G d₂ (objMap (homSpaceMap a o₁ o₂) g)).obj (s₁, s₂) ≅ s),
      (pairedArrows hX G d₂ (objMap (homSpaceMap a o₁ o₂) g)).map (Prod.mkHom (𝟙 s₁) φ) ≫ K.hom =
        K.hom ≫ ε →
      ∃ (t₁ : (X.homSpace (objMap G (objMap a o₁)) (objMap G (objMap a o₁))).Obj)
        (p₁ : (X.homSpace (objMap G (objMap a o₁)) (objMap G (objMap a o₂))).Obj)
        (τ₁ : SpanPoint
          (X.compFirst (objMap G (objMap a o₁)) (objMap G (objMap a o₁)) (objMap G (objMap a o₂)))
          (X.compSecond (objMap G (objMap a o₁)) (objMap G (objMap a o₁)) (objMap G (objMap a o₂)))
          (X.compComposite (objMap G (objMap a o₁)) (objMap G (objMap a o₁))
            (objMap G (objMap a o₂))) t₁
          (objMap (homSpaceMap G _ _) (objMap (homSpaceMap a o₁ o₂) g)) p₁)
        (e : hoCat ((X.homSpace (objMap G (objMap a o₁)) (objMap G (objMap a o₂))).homSpace p₁
          (objMap (homSpaceMap G _ _) (objMap (homSpaceMap a o₁ o₂) g))))
        (y y₀ : hoCat ((X.homSpace (objMap G (objMap a o₁)) (objMap G (objMap a o₁))).homSpace
          (objMap (homSpaceMap G _ _) f) t₁)) (i : y₀ ⟶ y) (r : y ⟶ y₀), i ≫ r = 𝟙 y₀ ∧
        (∀ (y' : (X.homSpace (objMap G (objMap a o₁)) (objMap G (objMap a o₁))).Obj)
          (q : (X.homSpace (objMap G (objMap a o₁)) (objMap G (objMap a o₂))).Obj)
          (σ : SpanPoint
            (X.compFirst (objMap G (objMap a o₁)) (objMap G (objMap a o₁))
              (objMap G (objMap a o₂)))
            (X.compSecond (objMap G (objMap a o₁)) (objMap G (objMap a o₁))
              (objMap G (objMap a o₂)))
            (X.compComposite (objMap G (objMap a o₁)) (objMap G (objMap a o₁))
              (objMap G (objMap a o₂))) y'
            (objMap (homSpaceMap G _ _) (objMap (homSpaceMap a o₁ o₂) g)) q),
          (moduleAction hX (isCompleteNFoldSegal_homSpace hX _ _) σ τ₁ e).Full ∧
            (moduleAction hX (isCompleteNFoldSegal_homSpace hX _ _) σ τ₁ e).Faithful) ∧
        (∀ s', (compRight (isCompleteNFoldSegal_homSpace hX (objMap G (objMap a o₁))
              (objMap G (objMap a o₁))) s' y₀).Full ∧
            (compRight (isCompleteNFoldSegal_homSpace hX (objMap G (objMap a o₁))
              (objMap G (objMap a o₁))) s' y₀).Faithful) ∧
        ∃ k : (moduleAction hX (isCompleteNFoldSegal_homSpace hX _ _)
            (pointImage (hX.tensor hX) hX G τ) τ₁ e).obj y ≅ s,
          (moduleAction hX (isCompleteNFoldSegal_homSpace hX _ _)
            (pointImage (hX.tensor hX) hX G τ) τ₁ e).map (r ≫ i) ≫ k.hom = k.hom ≫ ε := by
  -- the named images of the letters
  let f₁ := objMap (homSpaceMap a o₁ o₁) l
  let d₁ := objMap (homSpaceMap a o₁ o₂) d
  let τ' : (arrowSpan (hX.tensor hX) (objMap a o₁) (objMap a o₁) (objMap a o₂)).Point f₁
      (objMap (homSpaceMap a o₁ o₂) g) d₁ := readPoint (hX.tensor hX) a wt ha hb hd
  have ev : ∀ (F : X ⊗ X ⟶ X) {x₁ x₂ : S.Obj} (v : (S.homSpace x₁ x₂).Obj),
      objMap (homSpaceMap (a ≫ F) x₁ x₂) v =
        objMap (homSpaceMap F (objMap a x₁) (objMap a x₂)) (objMap (homSpaceMap a x₁ x₂) v) :=
    fun F x₁ x₂ v => congrArg (fun χ => objMap χ v) (homSpaceMap_comp a F x₁ x₂)
  have hA : ∀ q, objMap (compSpaceMap (fst X X) _ _ _) q =
        objMap (compSpaceMap (a ≫ fst X X) o₁ o₁ o₂) wt → _ := fun q h =>
    objMap_homSpaceMap_legs a (fst X X) (q := q) h ha hb hd
  obtain ⟨fA, -, fD⟩ := hA τ.pt hq₁
  obtain ⟨sA, -, sD⟩ := objMap_homSpaceMap_legs a (snd X X) (q := τ.pt) hq₂ oa ob od
  have eA : objMap ((X ⊗ X).compFirst _ _ _) τ.pt = f := τ.fst_eq
  have eD : objMap ((X ⊗ X).compComposite _ _ _) τ.pt = d₂ := τ.third_eq
  rw [eA] at fA sA
  rw [eD] at fD sD
  have hd₁ : objMap (homSpaceMap a o₁ o₂) d = d₁ := rfl
  have hg₁ : objMap (homSpaceMap a o₁ o₂) g = objMap (homSpaceMap a o₁ o₂) g := rfl
  let q₁ := hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap (a ≫ fst X X) o₁ o₁) fA
    (ev (fst X X) l)) ((S.homSpace o₁ o₁).idHom l))
  have hq₁' : IsIso (hoCat.homMk q₁.as) := isIso_homMk_image_idHom _ _ _
  obtain ⟨y₂, hy₂, i₂, r₂, hir⟩ := exists_splitInclusion_congr
    (homSpaceMap (a ≫ snd X X) o₁ o₁) (isCompleteNFoldSegal_homSpace hX _ _) η hz sA
    (ev (snd X X) l) hy
  let q₂ := hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap (a ≫ snd X X) o₁ o₁) sA
    (ev (snd X X) l)) η)
  obtain ⟨j₁⟩ := nonempty_iso_of_homMk_eq (isCompleteNFoldSegal_homSpace hX _ _)
    ((homMk_imageAction_idFst hX (hX.tensor hX) a (fst X X) τ τ' rfl rfl (ev _ l) (ev _ g) (ev _ d)
      ha hb hd rfl fA fD hq₁).trans (hs₁ fD (ev _ g)).symm : 
        hoCat.homMk ((imageAction hX (hX.tensor hX) a (fst X X) τ τ'
            (act := act) hd₁ hg₁).obj q₁).as =
        hoCat.homMk s₁.as)
  obtain ⟨j₂⟩ := nonempty_iso_of_homMk_eq (isCompleteNFoldSegal_homSpace hX _ _)
    ((homMk_imageAction_of_comp_eq_id hX (hX.tensor hX) a (snd X X) τ τ' rfl rfl (ev _ l) (ev _ g)
      (ev _ d) ha hb hd rfl oa ob od ua ub ud hr sA sD hq₂).trans
        (hs₂ (sD.symm.trans (ev _ g))).symm : 
        hoCat.homMk ((imageAction hX (hX.tensor hX) a (snd X X) τ τ'
            (act := act) hd₁ hg₁).obj q₂).as =
        hoCat.homMk s₂.as)
  obtain ⟨J⟩ : Nonempty ((imageAction hX (hX.tensor hX) a (fst X X) τ τ' (act := act) hd₁ hg₁).prod
      (imageAction hX (hX.tensor hX) a (snd X X) τ τ' (act := act) hd₁ hg₁) ⋙
      pairedArrows hX G d₂ (objMap (homSpaceMap a o₁ o₂) g) ≅
        pairedArrows hX G f f₁ ⋙ (imageAction hX (hX.tensor hX) a G τ τ' (act := act) hd₁ hg₁)) :=
    nonempty_pairedArrows_moduleAction hX G τ τ'
      (hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap a o₁ o₂) (rfl : objMap _ d = d₁)
        (rfl : objMap _ g = _)) act))
  refine ⟨j₂.inv ≫
    (imageAction hX (hX.tensor hX) a (snd X X) τ τ' (act := act) hd₁
    hg₁).map (r₂ ≫ i₂) ≫ j₂.hom, fun {s} ε K hK => ?_⟩
  obtain ⟨i', r', hir', k, hk⟩ := exists_retract_of_squares J j₁ j₂ hir K hK
  refine ⟨_, _, pointImage (hX.tensor hX) hX G τ',
    (hoCat.map (homSpaceMap (homSpaceMap G (objMap a o₁) (objMap a o₂)) d₁
      (objMap (homSpaceMap a o₁ o₂) g))).obj
        (hoCat.mk (objMap (homSpaceMapOfEq (homSpaceMap a o₁ o₂) hd₁ hg₁) act)),
    _, _, i', r', hir', fun y' q σ => ?_,
    fun s' => @full_faithful_compRight_pairedArrows _ _ hX G _ hG _ _ hP _ _ _ hf q₁ hq₁' _ hy₂ s',
    k, ?_⟩
  rotate_left
  · dsimp only [imageAction] at hk
    with_reducible exact hk
  have := isEquivalence_imageAction hX (hX.tensor hX) a G τ' rfl rfl (ev G l) (ev G g) (ev G d)
    ha hb hd rfl adj ψ hψ σ
  exact ⟨inferInstance, inferInstance⟩

end HigherFusion

end
