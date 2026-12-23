import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.AdjunctionArrows
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.StrictReading
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.CounitArrows
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.FusionFieldTheory.Dualizable.Zigzag

/-!
# A strict adjunction acts invertibly on its left adjoint

A map out of the walking adjunction into a complete fold Segal space reads as an adjunction in
the homotopy bicategory whose counit gives the action of the monad on the left adjoint. Hence
whiskering by the left adjoint followed by this action is an equivalence of the homotopy
categories of spaces of 2-morphisms.

## Main results

* `HigherFusion.exists_adjunction_of_triangles`: the adjunction read from triangle data.
* `HigherFusion.exists_adjunction_read`: the adjunction read from a strict one.
* `HigherFusion.isEquivalence_whisker_read`: the equivalence at read data.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Bicategory

variable {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- A unit and a counit with invertible zigzags give an adjunction with the same counit. -/
theorem exists_adjunction_counit_eq (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    [IsIso (Bicategory.leftZigzag η ε)] [IsIso (Bicategory.rightZigzag η ε)] :
    ∃ adj : Bicategory.Adjunction f g, adj.counit = ε := by
  obtain ⟨adj, hu⟩ := FusionFieldTheory.Dualizable.nonempty_adjunction_of_isIso_zigzag η ε
  let z : f ⟶ f := (λ_ f).inv ≫ Bicategory.leftZigzag η ε ≫ (ρ_ f).hom
  have : IsIso z := by dsimp only [z]; infer_instance
  have hl : Bicategory.leftZigzag η (FusionFieldTheory.Dualizable.correctedCounit (inv z) ε) =
      (λ_ f).hom ≫ (ρ_ f).inv := by
    rw [FusionFieldTheory.Dualizable.leftZigzag_correctedCounit]
    have e : Bicategory.leftZigzag η ε = (λ_ f).hom ≫ z ≫ (ρ_ f).inv := by simp [z]
    rw [e, Bicategory.leftUnitor_naturality_assoc, IsIso.inv_hom_id_assoc]
  have hc : adj.counit = g ◁ inv z ≫ ε := FusionFieldTheory.Dualizable.counit_eq_of_triangles η _ _
    hl (hu ▸ adj.right_triangle)
  refine ⟨adj.ofIsoLeft (asIso z).symm, ?_⟩
  change g ◁ (asIso z).hom ≫ adj.counit = ε
  rw [hc, asIso_hom, ← Category.assoc, ← Bicategory.whiskerLeft_comp, IsIso.hom_inv_id,
    Bicategory.whiskerLeft_id, Category.id_comp]

/-- An isomorphism after the source of an action is absorbed by the action. -/
theorem whiskerRight_absorb {l : a ⟶ b} {t : a ⟶ a} (ψ : t ⟶ l ≫ g) (κ : l ⟶ l)
    (ε : g ≫ l ⟶ 𝟙 b) :
    (ψ ≫ κ ▷ g) ▷ l ≫ (α_ l g l).hom ≫ l ◁ ε ≫ (ρ_ l).hom =
      ψ ▷ l ≫ (α_ l g l).hom ≫ l ◁ ε ≫ (ρ_ l).hom ≫ κ := by
  rw [Bicategory.comp_whiskerRight, Category.assoc, Bicategory.associator_naturality_left_assoc,
    ← Bicategory.whisker_exchange_assoc, Bicategory.rightUnitor_naturality]

/-- **An adjunction from whiskered units and counits.** Comparisons of the composites of two
1-morphisms, agreeing with the associator, a unit and a counit with whiskered forms whose two
triangle composites are identities give an adjunction; the whiskered counit is the action. -/
theorem exists_adjunction_of_whiskered {t o : a ⟶ a} {w z : b ⟶ b} {fw : a ⟶ b} {gw : b ⟶ a}
    {j : o ≅ 𝟙 a} {k : z ≅ 𝟙 b} {fg : t ≅ f ≫ g} {gf : w ≅ g ≫ f} {tf : fw ≅ t ≫ f}
    {f_gf : fw ≅ f ≫ w} {of' : f ≅ o ≫ f} {fz : f ≅ f ≫ z} {gt : gw ≅ g ≫ t} {gf_g : gw ≅ w ≫ g}
    {go : g ≅ g ≫ o} {zg : g ≅ z ≫ g} {η : o ⟶ t} {ε : w ⟶ z} {ηf : f ⟶ fw} {fε : fw ⟶ f}
    {gη : g ⟶ gw} {εg : gw ⟶ g}
    (A₁ : tf.hom ≫ fg.hom ▷ f ≫ (α_ f g f).hom = f_gf.hom ≫ f ◁ gf.hom)
    (A₂ : gf_g.hom ≫ gf.hom ▷ g ≫ (α_ g f g).hom = gt.hom ≫ g ◁ fg.hom)
    (N₁ : ηf ≫ tf.hom = of'.hom ≫ η ▷ f) (N₂ : fε ≫ fz.hom = f_gf.hom ≫ f ◁ ε)
    (N₃ : gη ≫ gt.hom = go.hom ≫ g ◁ η) (N₄ : εg ≫ zg.hom = gf_g.hom ≫ ε ▷ g)
    (Z₁ : ηf ≫ fε = 𝟙 f) (Z₂ : gη ≫ εg = 𝟙 g) :
    ∃ (adj : Bicategory.Adjunction f g) (ψ : t ≅ f ≫ g), fε = tf.hom ≫ ψ.hom ▷ f ≫
      (α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom := by
  let η₀ := j.inv ≫ η ≫ fg.hom
  let ε₀ := gf.inv ≫ ε ≫ k.hom
  have A₁' : f_gf.hom = tf.hom ≫ fg.hom ▷ f ≫ (α_ f g f).hom ≫ f ◁ gf.inv := by
    rw [reassoc_of% A₁, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
      Category.comp_id]
  have A₂' : gf_g.hom = gt.hom ≫ g ◁ fg.hom ≫ (α_ g f g).inv ≫ gf.inv ▷ g := by
    rw [← reassoc_of% A₂, Iso.hom_inv_id_assoc, ← Bicategory.comp_whiskerRight, Iso.hom_inv_id,
      Bicategory.id_whiskerRight, Category.comp_id]
  have hl : Bicategory.leftZigzag η₀ ε₀ =
      j.inv ▷ f ≫ of'.inv ≫ (ηf ≫ fε) ≫ fz.hom ≫ f ◁ k.hom := by
    rw [Category.assoc, reassoc_of% N₂, A₁']
    simp only [Category.assoc]
    rw [reassoc_of% N₁]
    simp [Bicategory.leftZigzag, bicategoricalComp, η₀, ε₀]
  have hr : Bicategory.rightZigzag η₀ ε₀ =
      g ◁ j.inv ≫ go.inv ≫ (gη ≫ εg) ≫ zg.hom ≫ k.hom ▷ g := by
    rw [Category.assoc, reassoc_of% N₄, A₂']
    simp only [Category.assoc]
    rw [reassoc_of% N₃]
    simp [Bicategory.rightZigzag, bicategoricalComp, η₀, ε₀]
  have : IsIso (Bicategory.leftZigzag η₀ ε₀) := by rw [hl, Z₁]; infer_instance
  have : IsIso (Bicategory.rightZigzag η₀ ε₀) := by rw [hr, Z₂]; infer_instance
  obtain ⟨adj, hadj⟩ := exists_adjunction_counit_eq η₀ ε₀
  let κ : f ≅ f := (ρ_ f).symm ≪≫ Bicategory.whiskerLeftIso f k.symm ≪≫ fz.symm
  refine ⟨adj, fg ≪≫ Bicategory.whiskerRightIso κ g, ?_⟩
  rw [Iso.trans_hom, Bicategory.whiskerRightIso_hom, whiskerRight_absorb, hadj,
    reassoc_of% A₁]
  simp only [κ, ε₀, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc,
    Bicategory.whiskerLeft_hom_inv_assoc]
  rw [← reassoc_of% N₂, Iso.hom_inv_id, Category.comp_id]

end Bicategory

/-- Whiskering on the right by an arrow, followed by its action on the composite with the right
adjoint, is an equivalence. -/
theorem isEquivalence_whiskerSnd_idHom {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {a b c : X.Obj} {f : (X.homSpace a b).Obj}
    {g : (X.homSpace b a).Obj} {y w : (X.homSpace c a).Obj} {p p' o : (X.homSpace c b).Obj}
    (τ : (arrowSpan hX c a b).Point y f p) (τ' : (arrowSpan hX c a b).Point w f p')
    (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj (hoCat.mk g)))
    (ψ : (arrowHom hX c a).obj (hoCat.mk w) ≅
      (arrowHom hX c b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj (hoCat.mk g))
    (e₀ : ((X.homSpace c b).homSpace p' o).Obj)
    (h : (arrowHom hX c b).map (hoCat.homMk e₀) = ((arrowFrame hX c a b).iso τ').hom ≫
      ψ.hom ▷ (arrowHom hX a b).obj (hoCat.mk f) ≫ (α_ _ _ _).hom ≫
        (arrowHom hX c b).obj (hoCat.mk o) ◁ adj.counit ≫ (ρ_ _).hom) :
    ((arrowSpan hX c a b).swap.whiskerFst τ.swap τ'.swap
        (hoCat.mk ((X.homSpace a b).idHom f)) ⋙
      compRight (isCompleteNFoldSegal_homSpace hX c b) p (hoCat.mk e₀)).IsEquivalence := by
  let l := hoCat.mk ((X.homSpace a b).idHom f)
  have hl : hoCat.homMk l.as = 𝟙 _ := hoCat.homMk_idHom f
  have hi : IsIso (hoCat.homMk l.as) := hl ▸ inferInstance
  refine isEquivalence_whiskerSnd_arrows hX τ τ' l adj ψ (hoCat.mk e₀) (h.trans ?_)
  have e : inv ((arrowHom hX a b).map (hoCat.homMk l.as)) = 𝟙 _ :=
    IsIso.inv_eq_of_hom_inv_id (by rw [hl, CategoryTheory.Functor.map_id, Category.id_comp])
  rw [e, Bicategory.whiskerLeft_id, Category.id_comp]

/-- The equivalence of `isEquivalence_whiskerSnd_idHom` at read data. -/
theorem isEquivalence_whisker_read {n : ℕ} {X S : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (σ : S ⟶ X) {x z : S.Obj}
    {l v : (S.homSpace x z).Obj} {g : (S.homSpace z x).Obj} {t : (S.homSpace x x).Obj}
    {w : (S.compSpace x x z).Obj} (wa : objMap (S.compFirst x x z) w = t)
    (wb : objMap (S.compSecond x x z) w = l) (wd : objMap (S.compComposite x x z) w = v)
    {act : ((S.homSpace x z).homSpace v l).Obj}
    (adj : Bicategory.Adjunction ((readHom hX σ x z).obj (hoCat.mk l))
      ((readHom hX σ z x).obj (hoCat.mk g)))
    (ψ : (readHom hX σ x x).obj (hoCat.mk t) ≅
      (readHom hX σ x z).obj (hoCat.mk l) ≫ (readHom hX σ z x).obj (hoCat.mk g))
    (h : (readHom hX σ x z).map (hoCat.homMk act) = (readIso hX σ w wa wb wd).hom ≫
      ψ.hom ▷ (readHom hX σ x z).obj (hoCat.mk l) ≫ (α_ _ _ _).hom ≫
        (readHom hX σ x z).obj (hoCat.mk l) ◁ adj.counit ≫ (ρ_ _).hom)
    {y : (X.homSpace (objMap σ x) (objMap σ x)).Obj}
    {p : (X.homSpace (objMap σ x) (objMap σ z)).Obj}
    (τ : (arrowSpan hX (objMap σ x) (objMap σ x) (objMap σ z)).Point y
      (objMap (homSpaceMap σ x z) l) p) :
    ((arrowSpan hX (objMap σ x) (objMap σ x) (objMap σ z)).swap.whiskerFst τ.swap
        (readPoint hX σ w wa wb wd).swap
        (hoCat.mk ((X.homSpace (objMap σ x) (objMap σ z)).idHom
          (objMap (homSpaceMap σ x z) l))) ⋙
      compRight (isCompleteNFoldSegal_homSpace hX _ _) p
        (hoCat.mk (objMap (homSpaceMap (homSpaceMap σ x z) v l) act))).IsEquivalence :=
  isEquivalence_whiskerSnd_idHom hX τ (readPoint hX σ w wa wb wd) adj ψ _
    ((readHom_map_homMk hX σ act).symm.trans h)

/-- **Triangle data read as an adjunction.** In a space with arrows `l` and `g`, witnesses of
their composites, a unit and a counit with whiskered forms whose two triangle composites are
identities, the readings of `l` and `g` are adjoint, the counit giving the action. -/
theorem exists_adjunction_of_triangles {n : ℕ} {X S : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (σ : S ⟶ X) {x z : S.Obj} {l v : (S.homSpace x z).Obj}
    {g gw : (S.homSpace z x).Obj} {t : (S.homSpace x x).Obj} {c : (S.homSpace z z).Obj}
    {wlg : (S.compSpace x z x).Obj} {wgl : (S.compSpace z x z).Obj}
    {wlc : (S.compSpace x z z).Obj} {wgt : (S.compSpace z x x).Obj}
    {wcg : (S.compSpace z z x).Obj} {wtl : (S.compSpace x x z).Obj}
    {wil : (S.compSpace x x z).Obj} {wlz : (S.compSpace x z z).Obj}
    {wgi : (S.compSpace z x x).Obj} {wzg : (S.compSpace z z x).Obj}
    (lg₁ : objMap (S.compFirst x z x) wlg = l) (lg₂ : objMap (S.compSecond x z x) wlg = g)
    (lg₃ : objMap (S.compComposite x z x) wlg = t)
    (gl₁ : objMap (S.compFirst z x z) wgl = g) (gl₂ : objMap (S.compSecond z x z) wgl = l)
    (gl₃ : objMap (S.compComposite z x z) wgl = c)
    (lc₁ : objMap (S.compFirst x z z) wlc = l) (lc₂ : objMap (S.compSecond x z z) wlc = c)
    (lc₃ : objMap (S.compComposite x z z) wlc = v)
    (gt₁ : objMap (S.compFirst z x x) wgt = g) (gt₂ : objMap (S.compSecond z x x) wgt = t)
    (gt₃ : objMap (S.compComposite z x x) wgt = gw)
    (cg₁ : objMap (S.compFirst z z x) wcg = c) (cg₂ : objMap (S.compSecond z z x) wcg = g)
    (cg₃ : objMap (S.compComposite z z x) wcg = gw)
    (tl₁ : objMap (S.compFirst x x z) wtl = t) (tl₂ : objMap (S.compSecond x x z) wtl = l)
    (tl₃ : objMap (S.compComposite x x z) wtl = v)
    (il₁ : objMap (S.compFirst x x z) wil = S.idHom x)
    (il₂ : objMap (S.compSecond x x z) wil = l) (il₃ : objMap (S.compComposite x x z) wil = l)
    (lz₁ : objMap (S.compFirst x z z) wlz = l) (lz₂ : objMap (S.compSecond x z z) wlz = S.idHom z)
    (lz₃ : objMap (S.compComposite x z z) wlz = l)
    (gi₁ : objMap (S.compFirst z x x) wgi = g) (gi₂ : objMap (S.compSecond z x x) wgi = S.idHom x)
    (gi₃ : objMap (S.compComposite z x x) wgi = g)
    (zg₁ : objMap (S.compFirst z z x) wzg = S.idHom z)
    (zg₂ : objMap (S.compSecond z z x) wzg = g) (zg₃ : objMap (S.compComposite z z x) wzg = g)
    {T : (S.tripleSpace x z x z).Obj} (T₃ : objMap (S.tripleFace₃ x z x z) T = wlg)
    (T₂ : objMap (S.tripleFace₂ x z x z) T = wlc) (T₁ : objMap (S.tripleFace₁ x z x z) T = wtl)
    (T₀ : objMap (S.tripleFace₀ x z x z) T = wgl)
    {T' : (S.tripleSpace z x z x).Obj} (T'₃ : objMap (S.tripleFace₃ z x z x) T' = wgl)
    (T'₂ : objMap (S.tripleFace₂ z x z x) T' = wgt)
    (T'₁ : objMap (S.tripleFace₁ z x z x) T' = wcg)
    (T'₀ : objMap (S.tripleFace₀ z x z x) T' = wlg)
    {η : ((S.homSpace x x).homSpace (S.idHom x) t).Obj}
    {ε : ((S.homSpace z z).homSpace c (S.idHom z)).Obj} {ηl : ((S.homSpace x z).homSpace l v).Obj}
    {act : ((S.homSpace x z).homSpace v l).Obj} {ηg : ((S.homSpace z x).homSpace g gw).Obj}
    {εg : ((S.homSpace z x).homSpace gw g).Obj}
    {u₁ : ((S.compSpace x x z).homSpace wil wtl).Obj}
    (u₁a : objMap (homSpaceMapOfEq (S.compFirst x x z) il₁ tl₁) u₁ = η)
    (u₁b : objMap (homSpaceMapOfEq (S.compSecond x x z) il₂ tl₂) u₁ = (S.homSpace x z).idHom l)
    (u₁d : objMap (homSpaceMapOfEq (S.compComposite x x z) il₃ tl₃) u₁ = ηl)
    {u₂ : ((S.compSpace x z z).homSpace wlc wlz).Obj}
    (u₂a : objMap (homSpaceMapOfEq (S.compFirst x z z) lc₁ lz₁) u₂ = (S.homSpace x z).idHom l)
    (u₂b : objMap (homSpaceMapOfEq (S.compSecond x z z) lc₂ lz₂) u₂ = ε)
    (u₂d : objMap (homSpaceMapOfEq (S.compComposite x z z) lc₃ lz₃) u₂ = act)
    {u₃ : ((S.compSpace z x x).homSpace wgi wgt).Obj}
    (u₃a : objMap (homSpaceMapOfEq (S.compFirst z x x) gi₁ gt₁) u₃ = (S.homSpace z x).idHom g)
    (u₃b : objMap (homSpaceMapOfEq (S.compSecond z x x) gi₂ gt₂) u₃ = η)
    (u₃d : objMap (homSpaceMapOfEq (S.compComposite z x x) gi₃ gt₃) u₃ = ηg)
    {u₄ : ((S.compSpace z z x).homSpace wcg wzg).Obj}
    (u₄a : objMap (homSpaceMapOfEq (S.compFirst z z x) cg₁ zg₁) u₄ = ε)
    (u₄b : objMap (homSpaceMapOfEq (S.compSecond z z x) cg₂ zg₂) u₄ = (S.homSpace z x).idHom g)
    (u₄d : objMap (homSpaceMapOfEq (S.compComposite z z x) cg₃ zg₃) u₄ = εg)
    (hl : hoCat.homMk ηl ≫ hoCat.homMk act = 𝟙 _) (hg : hoCat.homMk ηg ≫ hoCat.homMk εg = 𝟙 _) :
    ∃ (adj : Bicategory.Adjunction ((readHom hX σ x z).obj (hoCat.mk l))
        ((readHom hX σ z x).obj (hoCat.mk g)))
      (ψ : (readHom hX σ x x).obj (hoCat.mk t) ≅
        (readHom hX σ x z).obj (hoCat.mk l) ≫ (readHom hX σ z x).obj (hoCat.mk g)),
      (readHom hX σ x z).map (hoCat.homMk act) = (readIso hX σ wtl tl₁ tl₂ tl₃).hom ≫
        ψ.hom ▷ (readHom hX σ x z).obj (hoCat.mk l) ≫ (α_ _ _ _).hom ≫
          (readHom hX σ x z).obj (hoCat.mk l) ◁ adj.counit ≫ (ρ_ _).hom := by
  have A₁ := readIso_assoc hX σ T T₃ T₂ T₁ T₀ lg₁ lg₂ lg₃ lc₁ lc₂ lc₃ tl₁ tl₂ tl₃ gl₁ gl₂ gl₃
  have A₂ := readIso_assoc hX σ T' T'₃ T'₂ T'₁ T'₀ gl₁ gl₂ gl₃ gt₁ gt₂ gt₃ cg₁ cg₂ cg₃
    lg₁ lg₂ lg₃
  have N₁ := readHom_map_whiskerRight hX σ il₁ il₂ il₃ tl₁ tl₂ tl₃ u₁ u₁a u₁b u₁d
  have N₂ := readHom_map_whiskerLeft hX σ lc₁ lc₂ lc₃ lz₁ lz₂ lz₃ u₂ u₂a u₂b u₂d
  have N₃ := readHom_map_whiskerLeft hX σ gi₁ gi₂ gi₃ gt₁ gt₂ gt₃ u₃ u₃a u₃b u₃d
  have N₄ := readHom_map_whiskerRight hX σ cg₁ cg₂ cg₃ zg₁ zg₂ zg₃ u₄ u₄a u₄b u₄d
  have Z₁ := (CategoryTheory.Functor.map_comp _ _ _).symm.trans
    ((congrArg (readHom hX σ x z).map hl).trans (CategoryTheory.Functor.map_id _ _))
  have Z₂ := (CategoryTheory.Functor.map_comp _ _ _).symm.trans
    ((congrArg (readHom hX σ z x).map hg).trans (CategoryTheory.Functor.map_id _ _))
  obtain ⟨j⟩ := nonempty_readHom_idHom_iso hX σ x
  obtain ⟨k⟩ := nonempty_readHom_idHom_iso hX σ z
  exact exists_adjunction_of_whiskered (j := j) (k := k) A₁ A₂ N₁ N₂ N₃ N₄ Z₁ Z₂

open AdjunctionCells

variable {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X) (ρ : adjunctionShape ⟶ X)
  {wt : (adjunctionShape.compSpace one one two).Obj}
  (ha : objMap (adjunctionShape.compFirst one one two) wt = letter)
  (hb : objMap (adjunctionShape.compSecond one one two) wt = left)
  (hd : objMap (adjunctionShape.compComposite one one two) wt = leftWord)
  (hwt : witnessCell (K := op (zeroIndex 2)) wt = triCell 0 2 3 (by decide) (by decide))

/-- A composable triple of the walking adjunction with named faces. -/
theorem exists_adjunctionTriple {x y z w : adjunctionShape.Obj}
    (c : ((adjunctionShape.curry _⦋3⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (h₀ : shapeVertexAt adjunctionShape 0 c = objAt adjunctionShape x _)
    (h₁ : shapeVertexAt adjunctionShape 1 c = objAt adjunctionShape y _)
    (h₂ : shapeVertexAt adjunctionShape 2 c = objAt adjunctionShape z _)
    (h₃ : shapeVertexAt adjunctionShape 3 c = objAt adjunctionShape w _)
    {t₃ : (adjunctionShape.compSpace x y z).Obj} {t₂ : (adjunctionShape.compSpace x y w).Obj}
    {t₁ : (adjunctionShape.compSpace x z w).Obj} {t₀ : (adjunctionShape.compSpace y z w).Obj}
    (k₃ : ((adjunctionShape.curry.δ (3 : Fin 4)).app (op (zeroIndex 2))).app (op ⦋0⦌) c =
      witnessCell (K := op (zeroIndex 2)) t₃)
    (k₂ : ((adjunctionShape.curry.δ (2 : Fin 4)).app (op (zeroIndex 2))).app (op ⦋0⦌) c =
      witnessCell (K := op (zeroIndex 2)) t₂)
    (k₁ : ((adjunctionShape.curry.δ (1 : Fin 4)).app (op (zeroIndex 2))).app (op ⦋0⦌) c =
      witnessCell (K := op (zeroIndex 2)) t₁)
    (k₀ : ((adjunctionShape.curry.δ (0 : Fin 4)).app (op (zeroIndex 2))).app (op ⦋0⦌) c =
      witnessCell (K := op (zeroIndex 2)) t₀) :
    ∃ T : (adjunctionShape.tripleSpace x y z w).Obj,
      objMap (adjunctionShape.tripleFace₃ x y z w) T = t₃ ∧
      objMap (adjunctionShape.tripleFace₂ x y z w) T = t₂ ∧
      objMap (adjunctionShape.tripleFace₁ x y z w) T = t₁ ∧
      objMap (adjunctionShape.tripleFace₀ x y z w) T = t₀ := by
  obtain ⟨T, hT⟩ := exists_tripleCell_eq (S := adjunctionShape) (x := x) (y := y) (z := z) (w := w)
    c h₀ h₁ h₂ h₃
  exact ⟨T,
    witnessCell_injective hasConstantPaths
      ((witnessCell_tripleFace₃ T).trans ((congrArg _ hT).trans k₃)),
    witnessCell_injective hasConstantPaths
      ((witnessCell_tripleFace₂ T).trans ((congrArg _ hT).trans k₂)),
    witnessCell_injective hasConstantPaths
      ((witnessCell_tripleFace₁ T).trans ((congrArg _ hT).trans k₁)),
    witnessCell_injective hasConstantPaths
      ((witnessCell_tripleFace₀ T).trans ((congrArg _ hT).trans k₀))⟩

omit hX ha hb hd in
/-- The image of the action. -/
abbrev readAction : ((X.homSpace (objMap ρ one) (objMap ρ two)).homSpace
    (objMap (homSpaceMap ρ one two) leftWord) (objMap (homSpaceMap ρ one two) left)).Obj := by
  with_reducible exact objMap (homSpaceMap (homSpaceMap ρ one two) leftWord left) action

omit ha hb hd in
/-- The left adjoint, read in the homotopy bicategory. -/
abbrev readLeft : markedObj hX (objMap ρ one) ⟶ markedObj hX (objMap ρ two) := by
  with_reducible exact (readHom hX ρ one two).obj (hoCat.mk left)

omit ha hb hd in
/-- The right adjoint, read in the homotopy bicategory. -/
abbrev readRight : markedObj hX (objMap ρ two) ⟶ markedObj hX (objMap ρ one) := by
  with_reducible exact (readHom hX ρ two one).obj (hoCat.mk right)

omit ha hb hd in
/-- The letter, read in the homotopy bicategory. -/
abbrev readLetter := (readHom hX ρ one one).obj (hoCat.mk letter)

omit ha hb hd in
/-- The left word, read in the homotopy bicategory. -/
abbrev readLeftWord : markedObj hX (objMap ρ one) ⟶ markedObj hX (objMap ρ two) := by
  with_reducible exact (readHom hX ρ one two).obj (hoCat.mk leftWord)

omit ha hb hd in
/-- The action, read in the homotopy bicategory. -/
abbrev readActionHom : readLeftWord hX ρ ⟶ readLeft hX ρ := by
  with_reducible exact (readHom hX ρ one two).map (hoCat.homMk action)

/-- The image of the witness of the letter and the left adjoint, as an isomorphism. -/
abbrev readActionIso : readLeftWord hX ρ ≅ readLetter hX ρ ≫ readLeft hX ρ := by
  with_reducible exact readIso hX ρ wt ha hb hd

include hwt in
/-- **A strict adjunction is read as an adjunction**, the counit giving the action. -/
theorem exists_adjunction_read :
    ∃ (adj : Bicategory.Adjunction (readLeft hX ρ) (readRight hX ρ))
      (ψ : readLetter hX ρ ≅ readLeft hX ρ ≫ readRight hX ρ),
      readActionHom hX ρ = (readActionIso hX ρ ha hb hd).hom ≫ ψ.hom ▷ readLeft hX ρ ≫
        (α_ _ _ _).hom ≫ readLeft hX ρ ◁ adj.counit ≫ (ρ_ _).hom := by
  -- the cases below are taken for an abstract goal, whose re-checking is cheap
  suffices key : ∀ P : Prop, (_ → P) → P from key _ id
  intro P hP
  have hobt := exists_witness_letter
  obtain ⟨tlg, ctlg, lg₁, lg₂, lg₃⟩ := hobt
  have hobt := exists_witness_counitWord
  obtain ⟨tgl, ctgl, gl₁, gl₂, gl₃⟩ := hobt
  have hobt := exists_witness_leftCounitWord
  obtain ⟨tlw, ctlw, lw₁, lw₂, lw₃⟩ := hobt
  have hobt := exists_witness_rightLetter
  obtain ⟨trt, ctrt, rt₁, rt₂, rt₃⟩ := hobt
  have hobt := exists_witness_counitWordRight
  obtain ⟨twr, ctwr, wr₁, wr₂, wr₃⟩ := hobt
  have hobt := exists_witness_oneLeft
  obtain ⟨t1l, ct1l, ol₁, ol₂, ol₃⟩ := hobt
  have hobt := exists_witness_leftTwo
  obtain ⟨tl2, ctl2, lt₁, lt₂, lt₃⟩ := hobt
  have hobt := exists_witness_rightOne
  obtain ⟨tr1, ctr1, ro₁, ro₂, ro₃⟩ := hobt
  have hobt := exists_witness_twoRight
  obtain ⟨t2r, ct2r, tr₁, tr₂, tr₃⟩ := hobt
  have hobt := exists_adjunctionTriple (x := one) (y := two) (z := one) (w := two)
    ((FreeAdjunctionCell.restrict (a := ⦋4⦌) (b := ⦋0⦌)
      (SimplexCategory.subinterval 0 3 (by decide)) (𝟙 _)
      letters) : ((adjunctionShape.curry _⦋3⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (t₃ := tlg) (t₂ := tlw) (t₁ := wt) (t₀ := tgl)
    (by rw [ctlg]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [ctlw]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [hwt]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [ctgl]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
  obtain ⟨T, T₃, T₂, T₁, T₀⟩ := hobt
  have hobt := exists_adjunctionTriple (x := two) (y := one) (z := two) (w := one)
    ((FreeAdjunctionCell.restrict (a := ⦋4⦌) (b := ⦋0⦌)
      (SimplexCategory.subinterval 1 3 (by decide)) (𝟙 _)
      letters) : ((adjunctionShape.curry _⦋3⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (t₃ := tgl) (t₂ := trt) (t₁ := twr) (t₀ := tlg)
    (by rw [ctgl]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [ctrt]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [ctwr]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [ctlg]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
  obtain ⟨T', T'₃, T'₂, T'₁, T'₀⟩ := hobt
  have hobt := exists_witnessArrow (x := one) (y := one) (z := two)
    (unitLeft :
      (((adjunctionShape.curry _⦋2⦌).curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (t := t1l) (t' := wt)
    (by rw [ct1l]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [hwt]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    ol₁ ha ol₂ hb ol₃ hd
    (a := unit) (b := (adjunctionShape.homSpace one two).idHom left) (d := leftUnit)
    (by
      rw [twoCell_unit]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [twoCell_idHom, homCell_left]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [twoCell_leftUnit]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
  obtain ⟨u₁, u₁a, u₁b, u₁d⟩ := hobt
  have hobt := exists_witnessArrow (x := one) (y := two) (z := two)
    (counitLeft :
      (((adjunctionShape.curry _⦋2⦌).curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (t := tlw) (t' := tl2)
    (by rw [ctlw]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [ctl2]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    lw₁ lt₁ lw₂ lt₂ lw₃ lt₃
    (a := (adjunctionShape.homSpace one two).idHom left) (b := counit) (d := action)
    (by
      rw [twoCell_idHom, homCell_left]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [twoCell_counit]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [twoCell_action]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
  obtain ⟨u₂, u₂a, u₂b, u₂d⟩ := hobt
  have hobt := exists_witnessArrow (x := two) (y := one) (z := one)
    (unitRight :
      (((adjunctionShape.curry _⦋2⦌).curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (t := tr1) (t' := trt)
    (by rw [ctr1]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [ctrt]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    ro₁ rt₁ ro₂ rt₂ ro₃ rt₃
    (a := (adjunctionShape.homSpace two one).idHom right) (b := unit) (d := rightUnit)
    (by
      rw [twoCell_idHom, homCell_right]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [twoCell_unit]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [twoCell_rightUnit]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
  obtain ⟨u₃, u₃a, u₃b, u₃d⟩ := hobt
  have hobt := exists_witnessArrow (x := two) (y := two) (z := one)
    (counitRight :
      (((adjunctionShape.curry _⦋2⦌).curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (t := twr) (t' := t2r)
    (by rw [ctwr]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by rw [ct2r]; exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    wr₁ tr₁ wr₂ tr₂ wr₃ tr₃
    (a := counit) (b := (adjunctionShape.homSpace two one).idHom right) (d := rightCounit)
    (by
      rw [twoCell_counit]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [twoCell_idHom, homCell_right]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [twoCell_rightCounit]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
  obtain ⟨u₄, u₄a, u₄b, u₄d⟩ := hobt
  refine hP ?_
  -- reducibly, so that the numerals of dimensions are compared without unfolding the cells
  with_reducible
    exact exists_adjunction_of_triangles (n := 0) hX ρ lg₁ lg₂ lg₃ gl₁ gl₂ gl₃ lw₁ lw₂ lw₃
      rt₁ rt₂ rt₃ wr₁ wr₂ wr₃ ha hb hd ol₁ ol₂ ol₃ lt₁ lt₂ lt₃ ro₁ ro₂ ro₃ tr₁ tr₂ tr₃ T₃ T₂ T₁
      T₀ T'₃ T'₂ T'₁ T'₀ u₁a u₁b u₁d u₂a u₂b u₂d u₃a u₃b u₃d u₄a u₄b u₄d leftUnit_comp_action
      rightUnit_comp_rightCounit

end HigherFusion
