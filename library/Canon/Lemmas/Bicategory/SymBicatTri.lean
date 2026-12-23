/-
Whiskering and horizontal composition of the cells of symmetric monoidal transformations.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat
import Canon.Lemmas.Bicategory.SymBicatGeneral
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricIdentity
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatTri

open SymBicatGeneral

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M'']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {π : Pentagonator S} {π' : Pentagonator S'} {π'' : Pentagonator S''}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron} {hπ'' : π''.Associahedron}
  {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}
  {ν : TwoUnitors U} {ν' : TwoUnitors U'} {ν'' : TwoUnitors U''}

section Whiskering

/-- The modification law of `Π^{Kθ}` (`postWhiskerTensorMod`). -/
theorem law_post_tensorMod_naturality {G G' : MonoidalHomomorphismData U U'}
    (θ : MonoidalTransformationData G G') (K : MonoidalHomomorphismData U' U'') :
    TensorModNaturality (H₁ := SymBicatComp.compMonoidal G K)
      (H₂ := SymBicatComp.compMonoidal G' K)
      (Pseudofunctor.StrongTrans.postWhisker θ.toStrongTrans K.toPseudofunctor)
      (MonoidalTransformationData.postWhiskerTensorMod θ K) := by
  intro A B A' B' f g
  exact SymBicatComp.core_grid (SymBicatComp.aux2_chiMove K (θ.naturality f) (θ.naturality g))
    (SymBicatComp.core_mapSquare_law K.toPseudofunctor (θ.tensorMod_naturality f g))

/-- The naturality cells of a strong transformation `θ : G ⟶ G'` commute with the images under
`G` and `G'` of an invertible square `n`: the cells of `θ` at the horizontal edges of `n`
conjugate `G.mapSquare n` into `G'.mapSquare n`. -/
theorem aux5_natSquare {B C : Type*} [Bicategory B] [Bicategory C] {G G' : B ⥤ᵖ C}
    (θ : Pseudofunctor.StrongTrans G G') {a b c d : B} {p : a ⟶ b} {x' : b ⟶ d}
    {x : a ⟶ c} {q : c ⟶ d} (n : p ≫ x' ≅ x ≫ q) :
    G.map p ◁ (θ.naturality x').inv ≫ (pasteNat (G.mapSquare n) (θ.naturality q)).hom =
      (pasteNat (θ.naturality p) (G'.mapSquare n)).hom ≫ (θ.naturality x).inv ▷ G'.map q := by
  rw [← cancel_epi (G.map p ◁ (θ.naturality x').hom),
    ← cancel_mono ((θ.naturality x).hom ▷ G'.map q ≫ (α_ _ _ _).hom)]
  simp only [pasteNat, SymBicatComp.aux5_mapSquare_hom, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp, whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight_assoc]
  rw [← θ.naturality_comp, θ.naturality_naturality_assoc, θ.naturality_comp_hom]
  simp

/-- The modification law of `Π^{θF}` (`preWhiskerTensorMod`). -/
theorem law_pre_tensorMod_naturality (F : MonoidalHomomorphismData U U')
    {G G' : MonoidalHomomorphismData U' U''} (θ : MonoidalTransformationData G G') :
    TensorModNaturality (H₁ := SymBicatComp.compMonoidal F G)
      (H₂ := SymBicatComp.compMonoidal F G')
      (Pseudofunctor.StrongTrans.preWhisker F.toPseudofunctor θ.toStrongTrans)
      (MonoidalTransformationData.preWhiskerTensorMod F θ) := by
  intro A B A' B' f g
  exact SymBicatComp.core_grid (θ.tensorMod_naturality (F.map f) (F.map g))
    (aux5_natSquare θ.toStrongTrans (F.χ.hom.naturality (f ×ₘ g)))

/-- The post-whiskering `Kθ : KG ⇒ KG′` as monoidal transformation data (Def. 2.13). -/
def postMTD {G G' : MonoidalHomomorphismData U U'} (θ : MonoidalTransformationData G G')
    (K : MonoidalHomomorphismData U' U'') :
    MonoidalTransformationData (SymBicatComp.compMonoidal G K)
      (SymBicatComp.compMonoidal G' K) where
  toStrongTrans := Pseudofunctor.StrongTrans.postWhisker θ.toStrongTrans K.toPseudofunctor
  tensorMod := MonoidalTransformationData.postWhiskerTensorMod θ K
  tensorMod_naturality := law_post_tensorMod_naturality θ K
  unitMod := MonoidalTransformationData.postWhiskerUnitMod θ K

/-- The pre-whiskering `θF : GF ⇒ G′F` as monoidal transformation data (Def. 2.13). -/
def preMTD (F : MonoidalHomomorphismData U U') {G G' : MonoidalHomomorphismData U' U''}
    (θ : MonoidalTransformationData G G') :
    MonoidalTransformationData (SymBicatComp.compMonoidal F G)
      (SymBicatComp.compMonoidal F G') where
  toStrongTrans := Pseudofunctor.StrongTrans.preWhisker F.toPseudofunctor θ.toStrongTrans
  tensorMod := MonoidalTransformationData.preWhiskerTensorMod F θ
  tensorMod_naturality := law_pre_tensorMod_naturality F θ
  unitMod := MonoidalTransformationData.preWhiskerUnitMod F θ

variable {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}
  {Sm'' : SymmetricMonoidalBicategory S'' π'' hπ'' U'' ν''}

/-- The shape of (BTA1), for plain cells of a bicategory, as an identity between pastings: the
squares `P′`, `N`, `Ms = M⁻¹` on one side and `Bn`, `No`, `P` on the other. -/
theorem aux4_paste_iff {C : Type*} [Bicategory C] {a b d e a' b' d' e' : C}
    {u : a ⟶ d} {x₁ : a ⟶ b} {x₁' : d ⟶ e} {v : b ⟶ e}
    {u' : a' ⟶ d'} {y₁ : a' ⟶ b'} {y₁' : d' ⟶ e'} {v' : b' ⟶ e'}
    {X : a ⟶ a'} {W : b ⟶ b'} {Z : d ⟶ d'} {Z₁ : e ⟶ e'}
    {P : u ≫ x₁' ≅ x₁ ≫ v} {P' : u' ≫ y₁' ≅ y₁ ≫ v'} {Bn : X ≫ u' ≅ u ≫ Z}
    {No : Z ≫ y₁' ≅ x₁' ≫ Z₁} {N : X ≫ y₁ ≅ x₁ ≫ W} {M : v ≫ Z₁ ≅ W ≫ v'}
    {Ms : W ≫ v' ≅ v ≫ Z₁} (hM : Ms.hom = M.inv) :
    X ◁ P'.hom ≫ (pasteNat N Ms).hom = (pasteNat Bn No).hom ≫ P.hom ▷ Z₁ ↔
      X ◁ P'.hom ≫ (α_ _ _ _).inv ≫ N.hom ▷ v' ≫ (α_ _ _ _).hom ≫ x₁ ◁ M.inv =
        (α_ _ _ _).inv ≫ Bn.hom ▷ y₁' ≫ (α_ _ _ _).hom ≫ u ◁ No.hom ≫ (α_ _ _ _).inv ≫
          P.hom ▷ Z₁ ≫ (α_ _ _ _).hom := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, hM]
  constructor
  · intro h
    rw [← cancel_mono (α_ _ _ _).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact h
  · intro h
    rw [reassoc_of% h]
    simp

/-- (BTA1) of `θ` in pasting form: the square `u₂` pasted with `Π` and the inverse naturality
cell of `θ` at the braiding equals the braiding square pasted with `Π`, then `u₁`. -/
theorem aux4_bta1_paste {G G' : SymmetricMonoidalHomomorphismData Sm Sm'}
    (θ : SymmetricMonoidalTransformationData G G') (A B : M) :
    S'.tensorHom (θ.app A) (θ.app B) ◁ (G'.u A B).hom ≫
        (pasteNat (θ.tensorMod A B) (θ.naturality (Sm.braiding.bApp A B)).symm).hom =
      (pasteNat (Sm'.braiding.bNat (θ.app A) (θ.app B)) (θ.tensorMod B A)).hom ≫
        (G.u A B).hom ▷ θ.app (S.tensorObj B A) :=
  (aux4_paste_iff rfl).2 (θ.bta1 A B)

/-- `mapSquare` of the inverse square has the inverse of `mapSquare` as component. -/
theorem aux4_mapSquare_symm_hom {C D : Type*} [Bicategory C] [Bicategory D] (K : C ⥤ᵖ D)
    {a b c d : C} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d} (n : p ≫ x' ≅ x ≫ q) :
    (K.mapSquare n.symm).hom = (K.mapSquare n).inv := by
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    Category.assoc]
  rfl

/-- (BTA1) for the post-whiskering `Kθ`. -/
theorem law_post_bta1 {G G' : SymmetricMonoidalHomomorphismData Sm Sm'}
    (θ : SymmetricMonoidalTransformationData G G')
    (K : SymmetricMonoidalHomomorphismData Sm' Sm'') :
    BTA1 (H₁ := SymBicatComp.compositeData G K) (H₂ := SymBicatComp.compositeData G' K)
      (postMTD θ.toMonoidalTransformationData K.toMonoidalHomomorphismData) := by
  intro A B
  have h := SymBicatComp.core_mapSquare_law K.toPseudofunctor (aux4_bta1_paste θ A B)
  exact (aux4_paste_iff (aux4_mapSquare_symm_hom K.toPseudofunctor _)).1
    (SymBicatComp.core_grid (K.u_naturality (θ.app A) (θ.app B)) h)

/-- The pasting step of (BTA1) for a pre-whiskering: (BTA1) of `θ` at `(FA, FB)` (`hI`) and
the compatibility of `θ`'s naturality cells with the image of `F`'s braid cell (`hII`) paste to
(BTA1) for the composite cells `pasteNat uG ΦG`, `pasteNat uG' ΦG'` of the whiskered data. -/
theorem aux5_bta1_paste {C : Type*} [Bicategory C]
    {X X' Y Y' P P' Q Q' R R' V V' : C}
    {T : X ⟶ X'} {T' : Y ⟶ Y'} {b : X ⟶ Y} {b' : X' ⟶ Y'} {d : X ⟶ P} {d' : X' ⟶ P'}
    {e : P ⟶ P'} {c : Y ⟶ Q} {c' : Y' ⟶ Q'} {e' : Q ⟶ Q'} {β : P ⟶ Q} {β' : P' ⟶ Q'}
    {l : P ⟶ R} {l' : P' ⟶ R'} {t : R ⟶ R'} {k : Q ⟶ V} {k' : Q' ⟶ V'} {t' : V ⟶ V'}
    {m : R ⟶ V} {m' : R' ⟶ V'}
    {uG' : b' ≫ c' ≅ d' ≫ β'} {uG : b ≫ c ≅ d ≫ β} {pAB : T ≫ d' ≅ d ≫ e}
    {pBA : T' ≫ c' ≅ c ≫ e'} {θβ : β ≫ e' ≅ e ≫ β'} {bN : T ≫ b' ≅ b ≫ T'}
    {ΦG : β ≫ k ≅ l ≫ m} {ΦG' : β' ≫ k' ≅ l' ≫ m'} {θk : k ≫ t' ≅ e' ≫ k'}
    {θl : l ≫ t ≅ e ≫ l'} {θm : m ≫ t' ≅ t ≫ m'}
    (hI : T ◁ uG'.hom ≫ (α_ _ _ _).inv ≫ pAB.hom ▷ β' ≫ (α_ _ _ _).hom ≫ d ◁ θβ.inv =
      (α_ _ _ _).inv ≫ bN.hom ▷ c' ≫ (α_ _ _ _).hom ≫ b ◁ pBA.hom ≫ (α_ _ _ _).inv ≫
        uG.hom ▷ e' ≫ (α_ _ _ _).hom)
    (hII : β ◁ θk.inv ≫ (pasteNat ΦG θm).hom = (pasteNat θβ ΦG').hom ≫ θl.inv ▷ m') :
    T ◁ (pasteNat uG' ΦG').hom ≫ (α_ _ _ _).inv ≫ (pasteNat pAB θl.symm).hom ▷ m' ≫
        (α_ _ _ _).hom ≫ (d ≫ l) ◁ θm.inv =
      (α_ _ _ _).inv ≫ bN.hom ▷ (c' ≫ k') ≫ (α_ _ _ _).hom ≫ b ◁ (pasteNat pBA θk.symm).hom ≫
        (α_ _ _ _).inv ≫ (pasteNat uG ΦG).hom ▷ t' ≫ (α_ _ _ _).hom := by
  have hII' : (pasteNat θβ ΦG').hom ≫ θl.inv ▷ m' ≫ (α_ _ _ _).hom ≫ l ◁ θm.inv =
      β ◁ θk.inv ≫ (α_ _ _ _).inv ≫ ΦG.hom ▷ t' ≫ (α_ _ _ _).hom := by
    rw [← reassoc_of% hII]
    simp [pasteNat]
  refine Eq.trans (b := 𝟙 _ ⊗≫ T ◁ uG'.hom ▷ k' ⊗≫
      ((T ≫ d') ◁ ΦG'.hom ≫ pAB.hom ▷ (l' ≫ m')) ⊗≫ d ◁ θl.inv ▷ m' ⊗≫
      (d ≫ l) ◁ θm.inv ⊗≫ 𝟙 _) ?_ ?_
  · simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    bicategory
  rw [whisker_exchange]
  refine Eq.trans (b := 𝟙 _ ⊗≫ T ◁ uG'.hom ▷ k' ⊗≫ pAB.hom ▷ (β' ≫ k') ⊗≫
      d ◁ (θβ.inv ≫ θβ.hom) ▷ k' ⊗≫ (d ≫ e) ◁ ΦG'.hom ⊗≫ d ◁ θl.inv ▷ m' ⊗≫
      (d ≫ l) ◁ θm.inv ⊗≫ 𝟙 _) ?_ ?_
  · rw [Iso.inv_hom_id]
    bicategory
  refine Eq.trans (b := 𝟙 _ ⊗≫
      (T ◁ uG'.hom ≫ (α_ _ _ _).inv ≫ pAB.hom ▷ β' ≫ (α_ _ _ _).hom ≫ d ◁ θβ.inv) ▷ k' ⊗≫
      d ◁ ((pasteNat θβ ΦG').hom ≫ θl.inv ▷ m' ≫ (α_ _ _ _).hom ≫ l ◁ θm.inv) ⊗≫ 𝟙 _) ?_ ?_
  · simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    bicategory
  rw [hI, hII']
  refine Eq.trans (b := 𝟙 _ ⊗≫ bN.hom ▷ (c' ≫ k') ⊗≫ b ◁ pBA.hom ▷ k' ⊗≫
      (uG.hom ▷ (e' ≫ k') ≫ (d ≫ β) ◁ θk.inv) ⊗≫ d ◁ ΦG.hom ▷ t' ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [← whisker_exchange]
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- (BTA1) for the pre-whiskering `θF`. -/
theorem law_pre_bta1 (F : SymmetricMonoidalHomomorphismData Sm Sm')
    {G G' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    (θ : SymmetricMonoidalTransformationData G G') :
    BTA1 (H₁ := SymBicatComp.compositeData F G) (H₂ := SymBicatComp.compositeData F G')
      (preMTD F.toMonoidalHomomorphismData θ.toMonoidalTransformationData) := by
  intro A B
  exact aux5_bta1_paste (θ.bta1 (F.obj A) (F.obj B))
    (aux5_natSquare θ.toStrongTrans (F.u A B))

/-- The post-whiskering `Kθ` as symmetric monoidal transformation data. -/
def postSMTD {G G' : SymmetricMonoidalHomomorphismData Sm Sm'}
    (θ : SymmetricMonoidalTransformationData G G')
    (K : SymmetricMonoidalHomomorphismData Sm' Sm'') :
    SymmetricMonoidalTransformationData (SymBicatComp.compositeData G K)
      (SymBicatComp.compositeData G' K) where
  toMonoidalTransformationData :=
    postMTD θ.toMonoidalTransformationData K.toMonoidalHomomorphismData
  bta1 := law_post_bta1 θ K

/-- The pre-whiskering `θF` as symmetric monoidal transformation data. -/
def preSMTD (F : SymmetricMonoidalHomomorphismData Sm Sm')
    {G G' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    (θ : SymmetricMonoidalTransformationData G G') :
    SymmetricMonoidalTransformationData (SymBicatComp.compositeData F G)
      (SymBicatComp.compositeData F G') where
  toMonoidalTransformationData :=
    preMTD F.toMonoidalHomomorphismData θ.toMonoidalTransformationData
  bta1 := law_pre_bta1 F θ

/-- The horizontal composite `Kθ ≫ θ′H′ : KH ⇒ K′H′` of `θ : H ⇒ H′` and `θ′ : K ⇒ K′`. -/
def hcompSMTD {H H' : SymmetricMonoidalHomomorphismData Sm Sm'}
    {K K' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    (θ : SymmetricMonoidalTransformationData H H')
    (θ' : SymmetricMonoidalTransformationData K K') :
    SymmetricMonoidalTransformationData (SymBicatComp.compositeData H K)
      (SymBicatComp.compositeData H' K') :=
  compData (postSMTD θ K) (preSMTD H' θ')

end Whiskering

section Core

/-- The horizontal composite of `K(1)` and `1` is the identity, for arbitrary cells. -/
theorem core_hcomp_id {B C : Type*} [Bicategory B] [Bicategory C] (K : B ⥤ᵖ C) {a b : B}
    {c : C} (x : a ⟶ b) (y : K.obj b ⟶ c) :
    K.map₂ (𝟙 x) ▷ y ≫ K.map x ◁ 𝟙 y = 𝟙 _ := by
  simp

/-- The horizontal composite of `K(u ≫ u′)` and `v ≫ v′` is the vertical composite of the
horizontal composites, for arbitrary cells. -/
theorem core_hcomp_comp {B C : Type*} [Bicategory B] [Bicategory C] (K : B ⥤ᵖ C) {a b : B}
    {c : C} {x x' x'' : a ⟶ b} {y y' y'' : K.obj b ⟶ c} (u : x ⟶ x') (u' : x' ⟶ x'')
    (v : y ⟶ y') (v' : y' ⟶ y'') :
    K.map₂ (u ≫ u') ▷ y ≫ K.map x'' ◁ (v ≫ v') =
      (K.map₂ u ▷ y ≫ K.map x' ◁ v) ≫ (K.map₂ u' ▷ y' ≫ K.map x'' ◁ v') := by
  rw [K.map₂_comp, comp_whiskerRight, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc]

/-- The naturality identity behind `mapIdApp`, for an arbitrary pseudofunctor `K` and 1-cell
`x`. -/
theorem core_mapId_nat {B C : Type*} [Bicategory B] [Bicategory C] (K : B ⥤ᵖ C) {a b : B}
    (x : a ⟶ b) :
    K.map x ◁ (ρ_ (K.map (𝟙 b)) ≪≫ K.mapId b).hom ≫ (ρ_ (K.map x) ≪≫ (λ_ (K.map x)).symm).hom =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso ((K.mapComp x (𝟙 b)).symm ≪≫
          K.map₂Iso (ρ_ x ≪≫ (λ_ x).symm) ≪≫ K.mapComp (𝟙 a) x) (𝟙 (K.obj b)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (K.map (𝟙 a)) (ρ_ (K.map x) ≪≫ (λ_ (K.map x)).symm) ≪≫
        (α_ _ _ _).symm).hom ≫ (ρ_ (K.map (𝟙 a)) ≪≫ K.mapId a).hom ▷ K.map x := by
  have hρ := K.map₂_right_unitor x
  have hl := K.map₂_left_unitor x
  have hl' : K.map₂ (λ_ x).inv = (λ_ (K.map x)).inv ≫ (K.mapId a).inv ▷ K.map x ≫
      (K.mapComp (𝟙 a) x).inv := by
    rw [← cancel_epi (K.map₂ (λ_ x).hom), ← K.map₂_comp, Iso.hom_inv_id, K.map₂_id, hl]
    simp
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, K.map₂_comp, hρ, hl', Category.assoc]
  simp only [whiskerRight_id, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]
  simp only [← Category.assoc]
  simp only [Category.assoc]
  rw [← cancel_mono ((K.mapId a).inv ▷ K.map x)]
  simp only [Category.assoc]
  bicategory
  simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    id_whiskerRight, Category.id_comp, Category.comp_id, hom_inv_whiskerRight]
  bicategory

/-- The unit-compatibility identity behind `mapIdST`, for an arbitrary pseudofunctor `K` and
1-cells `i`, `k`. -/
theorem core_mapId_unit {B C : Type*} [Bicategory B] [Bicategory C] (K : B ⥤ᵖ C) {u v : B}
    (i : u ⟶ v) {w : C} (k : w ⟶ K.obj u) :
    (k ≫ K.map i) ◁ (ρ_ (K.map (𝟙 v)) ≪≫ K.mapId v).hom ≫ (ρ_ (k ≫ K.map i)).hom =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (α_ k (K.map i) (K.map (𝟙 v)) ≪≫
          whiskerLeftIso k ((K.mapComp i (𝟙 v)).symm ≪≫ K.map₂Iso (ρ_ i))) (𝟙 (K.obj v)) ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso k (ρ_ (K.map i) ≪≫ (λ_ (K.map i)).symm) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ k) (K.map i))).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, K.map₂_right_unitor, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc, whiskerLeft_inv_hom_assoc]
  bicategory

/-- The unit-compatibility identity behind `hcompMod`, for an arbitrary pseudofunctor `K`,
2-cells `m`, `nu`, `nv` and unit cells `e`, `N`, `f` satisfying the hypotheses of Fig. 2.15. -/
theorem core_hcompMod_unit {B C : Type*} [Bicategory B] [Bicategory C] (K : B ⥤ᵖ C)
    {u v v' : B} {i : u ⟶ v} {i' : u ⟶ v'} {x₁ x₂ : v ⟶ v'} (m : x₁ ⟶ x₂)
    (e₁ : i ≫ x₁ ≅ i') (e₂ : i ≫ x₂ ≅ i') (hm : i ◁ m ≫ e₂.hom = e₁.hom)
    {w c c'' : C} {k : w ⟶ K.obj u} {k' : w ⟶ c} {y : c ⟶ c''} {s₁ s₂ : K.obj v' ⟶ c''}
    {t₁ t₂ : K.obj u ⟶ c} (nv : s₁ ⟶ s₂) (nu : t₁ ⟶ t₂) (N₁ : K.map i' ≫ s₁ ≅ t₁ ≫ y)
    (N₂ : K.map i' ≫ s₂ ≅ t₂ ≫ y) (hN : K.map i' ◁ nv ≫ N₂.hom = N₁.hom ≫ nu ▷ y)
    (f₁ : k ≫ t₁ ≅ k') (f₂ : k ≫ t₂ ≅ k') (hf : k ◁ nu ≫ f₂.hom = f₁.hom) :
    (k ≫ K.map i) ◁ (K.map₂ m ▷ s₁ ≫ K.map x₂ ◁ nv) ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (α_ k (K.map i) (K.map x₂) ≪≫
          whiskerLeftIso k ((K.mapComp i x₂).symm ≪≫ K.map₂Iso e₂)) s₂ ≪≫
          (α_ k (K.map i') s₂ ≪≫ whiskerLeftIso k N₂ ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso f₂ y)).hom =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (α_ k (K.map i) (K.map x₁) ≪≫
          whiskerLeftIso k ((K.mapComp i x₁).symm ≪≫ K.map₂Iso e₁)) s₁ ≪≫
          (α_ k (K.map i') s₁ ≪≫ whiskerLeftIso k N₁ ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso f₁ y)).hom := by
  calc _ = (k ≫ K.map i) ◁ K.map₂ m ▷ s₁ ⊗≫ k ◁ ((K.map i ≫ K.map x₂) ◁ nv ≫
          (K.mapComp i x₂).inv ▷ s₂ ≫ K.map₂ e₂.hom ▷ s₂ ≫ N₂.hom) ⊗≫ f₂.hom ▷ y := by
        simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
          whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeft_comp, comp_whiskerRight,
          Category.assoc]
        bicategory
    _ = (k ≫ K.map i) ◁ K.map₂ m ▷ s₁ ⊗≫ k ◁ ((K.mapComp i x₂).inv ▷ s₁ ≫
          K.map₂ e₂.hom ▷ s₁ ≫ (K.map i' ◁ nv ≫ N₂.hom)) ⊗≫ f₂.hom ▷ y := by
        rw [whisker_exchange_assoc, whisker_exchange_assoc]
    _ = (k ≫ K.map i) ◁ K.map₂ m ▷ s₁ ⊗≫ k ◁ ((K.mapComp i x₂).inv ▷ s₁ ≫
          K.map₂ e₂.hom ▷ s₁ ≫ N₁.hom ≫ nu ▷ y) ⊗≫ f₂.hom ▷ y := by
        rw [hN]
    _ = _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
          whiskerRightIso_hom, whiskerLeftIso_hom]
        rw [← hm, ← hf]
        simp only [K.map₂_comp, K.map₂_whisker_left, whiskerLeft_comp, comp_whiskerRight,
          Category.assoc, Iso.inv_hom_id_assoc]
        bicategory

/-- The whiskering identity behind `map₂_whisker_right`, for an arbitrary pseudofunctor `K`:
the horizontal composite of `m`, `n` commutes with the interchange cells built from `N`, `N′`. -/
theorem core_whisker_right {B C : Type*} [Bicategory B] [Bicategory C] (K : B ⥤ᵖ C)
    {a b b' : B} {x₁ y₁ : a ⟶ b} (m : x₁ ⟶ y₁) (x₂ : b ⟶ b') {d d' e : C}
    {t u : K.obj b ⟶ d} {t'' u'' : K.obj b' ⟶ d'} (n : t ⟶ u) (n'' : t'' ⟶ u'') (z : d ⟶ d')
    (s : d' ⟶ e) (Nt : K.map x₂ ≫ t'' ≅ t ≫ z) (Nu : K.map x₂ ≫ u'' ≅ u ≫ z)
    (hN : K.map x₂ ◁ n'' ≫ Nu.hom = Nt.hom ≫ n ▷ z) :
    K.map₂ (m ▷ x₂) ▷ (t'' ≫ s) ≫ K.map (y₁ ≫ x₂) ◁ (n'' ▷ s) =
      (whiskerRightIso (K.mapComp x₁ x₂) (t'' ≫ s) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (K.map x₁) ((α_ _ _ _).symm ≪≫ whiskerRightIso Nt s ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm).hom ≫
        (K.map₂ m ▷ t ≫ K.map y₁ ◁ n) ▷ (z ≫ s) ≫
        (whiskerRightIso (K.mapComp y₁ x₂) (u'' ≫ s) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (K.map y₁) ((α_ _ _ _).symm ≪≫ whiskerRightIso Nu s ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  calc _ = (K.mapComp x₁ x₂).hom ▷ (t'' ≫ s) ⊗≫ (K.map₂ m ▷ K.map x₂) ▷ (t'' ≫ s) ⊗≫
        ((K.mapComp y₁ x₂).inv ▷ (t'' ≫ s) ≫ K.map (y₁ ≫ x₂) ◁ (n'' ▷ s) ≫
          (K.mapComp y₁ x₂).hom ▷ (u'' ≫ s)) ⊗≫ K.map y₁ ◁ Nu.hom ▷ s ⊗≫ 𝟙 _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          K.map₂_whisker_right, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        bicategory
    _ = (K.mapComp x₁ x₂).hom ▷ (t'' ≫ s) ⊗≫ (K.map₂ m ▷ K.map x₂) ▷ (t'' ≫ s) ⊗≫
        (K.map y₁ ≫ K.map x₂) ◁ (n'' ▷ s) ⊗≫ K.map y₁ ◁ Nu.hom ▷ s ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange_assoc, inv_hom_whiskerRight, Category.comp_id]
    _ = (K.mapComp x₁ x₂).hom ▷ (t'' ≫ s) ⊗≫ (K.map₂ m ▷ K.map x₂) ▷ (t'' ≫ s) ⊗≫
        K.map y₁ ◁ (K.map x₂ ◁ n'' ≫ Nu.hom) ▷ s ⊗≫ 𝟙 _ := by
        bicategory
    _ = (K.mapComp x₁ x₂).hom ▷ (t'' ≫ s) ⊗≫ (K.map₂ m ▷ K.map x₂) ▷ (t'' ≫ s) ⊗≫
        K.map y₁ ◁ (Nt.hom ≫ n ▷ z) ▷ s ⊗≫ 𝟙 _ := by
        rw [hN]
    _ = (K.mapComp x₁ x₂).hom ▷ (t'' ≫ s) ⊗≫
        (K.map₂ m ▷ (K.map x₂ ≫ t'') ≫ K.map y₁ ◁ Nt.hom) ▷ s ⊗≫ K.map y₁ ◁ n ▷ z ▷ s ⊗≫
        𝟙 _ := by
        bicategory
    _ = (K.mapComp x₁ x₂).hom ▷ (t'' ≫ s) ⊗≫
        (K.map x₁ ◁ Nt.hom ≫ K.map₂ m ▷ (t ≫ z)) ▷ s ⊗≫ K.map y₁ ◁ n ▷ z ▷ s ⊗≫
        𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        bicategory

/-- The whiskering identity behind `map₂_whisker_left`, for an arbitrary pseudofunctor `K`:
the horizontal composite of `K(x₁ ◁ m)`, `t″ ◁ n` through the interchange cells `N`, `N′`. -/
theorem core_whisker_left {B C : Type*} [Bicategory B] [Bicategory C] (K : B ⥤ᵖ C)
    {a b b' : B} (x₁ : a ⟶ b) {x₂ y₂ : b ⟶ b'} (m : x₂ ⟶ y₂) {d d' e : C}
    {t : K.obj b ⟶ d} {t'' : K.obj b' ⟶ d'} {z w' : d ⟶ d'} (zm : z ⟶ w') {s s' : d' ⟶ e}
    (n : s ⟶ s') (Nx : K.map x₂ ≫ t'' ≅ t ≫ z) (Ny : K.map y₂ ≫ t'' ≅ t ≫ w')
    (hN : K.map₂ m ▷ t'' ≫ Ny.hom = Nx.hom ≫ t ◁ zm) :
    K.map₂ (x₁ ◁ m) ▷ (t'' ≫ s) ≫ K.map (x₁ ≫ y₂) ◁ (t'' ◁ n) =
      (whiskerRightIso (K.mapComp x₁ x₂) (t'' ≫ s) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (K.map x₁) ((α_ _ _ _).symm ≪≫ whiskerRightIso Nx s ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm).hom ≫
        (K.map x₁ ≫ t) ◁ (zm ▷ s ≫ w' ◁ n) ≫
        (whiskerRightIso (K.mapComp x₁ y₂) (t'' ≫ s') ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (K.map x₁) ((α_ _ _ _).symm ≪≫ whiskerRightIso Ny s' ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  calc _ = (K.mapComp x₁ x₂).hom ▷ (t'' ≫ s) ⊗≫ K.map x₁ ◁ K.map₂ m ▷ t'' ▷ s ⊗≫
        ((K.mapComp x₁ y₂).inv ▷ (t'' ≫ s) ≫ K.map (x₁ ≫ y₂) ◁ (t'' ◁ n) ≫
          (K.mapComp x₁ y₂).hom ▷ (t'' ≫ s')) ⊗≫ K.map x₁ ◁ Ny.hom ▷ s' ⊗≫ 𝟙 _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          K.map₂_whisker_left, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        bicategory
    _ = (K.mapComp x₁ x₂).hom ▷ (t'' ≫ s) ⊗≫ K.map x₁ ◁ K.map₂ m ▷ t'' ▷ s ⊗≫
        (K.map x₁ ≫ K.map y₂) ◁ (t'' ◁ n) ⊗≫ K.map x₁ ◁ Ny.hom ▷ s' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange_assoc, inv_hom_whiskerRight, Category.comp_id]
    _ = (K.mapComp x₁ x₂).hom ▷ (t'' ≫ s) ⊗≫ K.map x₁ ◁ K.map₂ m ▷ t'' ▷ s ⊗≫
        K.map x₁ ◁ ((K.map y₂ ≫ t'') ◁ n ≫ Ny.hom ▷ s') ⊗≫ 𝟙 _ := by
        bicategory
    _ = (K.mapComp x₁ x₂).hom ▷ (t'' ≫ s) ⊗≫ K.map x₁ ◁ K.map₂ m ▷ t'' ▷ s ⊗≫
        K.map x₁ ◁ (Ny.hom ▷ s ≫ (t ≫ w') ◁ n) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = (K.mapComp x₁ x₂).hom ▷ (t'' ≫ s) ⊗≫ K.map x₁ ◁ (K.map₂ m ▷ t'' ≫ Ny.hom) ▷ s ⊗≫
        K.map x₁ ◁ (t ≫ w') ◁ n ⊗≫ 𝟙 _ := by
        bicategory
    _ = (K.mapComp x₁ x₂).hom ▷ (t'' ≫ s) ⊗≫ K.map x₁ ◁ (Nx.hom ≫ t ◁ zm) ▷ s ⊗≫
        K.map x₁ ◁ (t ≫ w') ◁ n ⊗≫ 𝟙 _ := by
        rw [hN]
    _ = _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        bicategory

/-- The left unitor identity behind `map₂_left_unitor`, for an arbitrary pseudofunctor `K`. -/
theorem core_left_unitor {B C : Type*} [Bicategory B] [Bicategory C] (K : B ⥤ᵖ C) {a b : B}
    (x : a ⟶ b) {e : C} (s : K.obj b ⟶ e) :
    K.map₂ (λ_ x).hom ▷ (𝟙 (K.obj b) ≫ s) ≫ K.map x ◁ (λ_ s).hom =
      (whiskerRightIso (K.mapComp (𝟙 a) x) (𝟙 _ ≫ s) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (K.map (𝟙 a)) ((α_ _ _ _).symm ≪≫
            whiskerRightIso (ρ_ (K.map x) ≪≫ (λ_ (K.map x)).symm) s ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm).hom ≫
        (ρ_ (K.map (𝟙 a)) ≪≫ K.mapId a).hom ▷ (K.map x ≫ s) ≫ (λ_ (K.map x ≫ s)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    K.map₂_left_unitor, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  bicategory

/-- The right unitor identity behind `map₂_right_unitor`, for an arbitrary pseudofunctor `K`
and strong transformation `σ`. -/
theorem core_right_unitor {B C : Type*} [Bicategory B] [Bicategory C] {K K' : B ⥤ᵖ C}
    (σ : K ⟶ K') {a b : B} (x : a ⟶ b) :
    K.map₂ (ρ_ x).hom ▷ (σ.app b ≫ 𝟙 _) ≫ K.map x ◁ (ρ_ (σ.app b)).hom =
      (whiskerRightIso (K.mapComp x (𝟙 b)) (σ.app b ≫ 𝟙 (K'.obj b)) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (K.map x) ((α_ _ _ _).symm ≪≫
            whiskerRightIso (σ.naturality (𝟙 b)) (𝟙 _) ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm).hom ≫
        (K.map x ≫ σ.app b) ◁ (ρ_ (K'.map (𝟙 b)) ≪≫ K'.mapId b).hom ≫
          (ρ_ (K.map x ≫ σ.app b)).hom := by
  have hnat : (σ.naturality (𝟙 b)).hom = ((K.mapId b).hom ▷ σ.app b ≫ (λ_ _).hom ≫
      (ρ_ _).inv) ≫ σ.app b ◁ (K'.mapId b).inv := by
    rw [← cancel_mono (σ.app b ◁ (K'.mapId b).hom), σ.naturality_id b]
    simp
  calc _ = (K.mapComp x (𝟙 b)).hom ▷ (σ.app b ≫ 𝟙 _) ⊗≫
        K.map x ◁ (K.mapId b).hom ▷ σ.app b ⊗≫ 𝟙 _ := by
        simp only [K.map₂_right_unitor, comp_whiskerRight, Category.assoc]
        bicategory
    _ = (K.mapComp x (𝟙 b)).hom ▷ (σ.app b ≫ 𝟙 _) ⊗≫
        K.map x ◁ (K.mapId b).hom ▷ σ.app b ⊗≫
        K.map x ◁ σ.app b ◁ ((K'.mapId b).inv ≫ (K'.mapId b).hom) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id]
        bicategory
    _ = _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, hnat,
          comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        bicategory

/-- The interchange cell `K(x₁x₂) ≫ (t″ ≫ s) ≅ (K x₁ ≫ t) ≫ (z ≫ s)` from `K`'s composition
cell and a naturality cell `N` (the components of `mapCompApp`). -/
abbrev mcIso {B C : Type*} [Bicategory B] [Bicategory C] (K : B ⥤ᵖ C) {a b c : B}
    (x₁ : a ⟶ b) (x₂ : b ⟶ c) {e e' e'' : C} {t : K.obj b ⟶ e} {t'' : K.obj c ⟶ e'}
    {z : e ⟶ e'} (N : K.map x₂ ≫ t'' ≅ t ≫ z) (s : e' ⟶ e'') :
    K.map (x₁ ≫ x₂) ≫ (t'' ≫ s) ≅ (K.map x₁ ≫ t) ≫ (z ≫ s) :=
  whiskerRightIso (K.mapComp x₁ x₂) (t'' ≫ s) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (K.map x₁) ((α_ _ _ _).symm ≪≫ whiskerRightIso N s ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm

/-- The associativity identity behind `map₂_associator`, in the form with the interchange
cells on the left, for an arbitrary pseudofunctor `K` and strong transformations `σᵢ`. -/
theorem core_associator {B C : Type*} [Bicategory B] [Bicategory C] {K K' K'' K''' : B ⥤ᵖ C}
    (σ₁ : K ⟶ K') (σ₂ : K' ⟶ K'') (σ₃ : K'' ⟶ K''') {a b c d : B} (x₁ : a ⟶ b) (x₂ : b ⟶ c)
    (x₃ : c ⟶ d) :
    K.map₂ (α_ x₁ x₂ x₃).hom ▷ ((σ₁.app d ≫ σ₂.app d) ≫ σ₃.app d) ≫
        K.map (x₁ ≫ x₂ ≫ x₃) ◁ (α_ (σ₁.app d) (σ₂.app d) (σ₃.app d)).hom ≫
        (mcIso K x₁ (x₂ ≫ x₃) (σ₁.naturality (x₂ ≫ x₃)) (σ₂.app d ≫ σ₃.app d)).hom ≫
        (K.map x₁ ≫ σ₁.app b) ◁ (mcIso K' x₂ x₃ (σ₂.naturality x₃) (σ₃.app d)).hom =
      (mcIso K (x₁ ≫ x₂) x₃ ((α_ _ _ _).symm ≪≫ whiskerRightIso (σ₁.naturality x₃) (σ₂.app d) ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso (σ₁.app c) (σ₂.naturality x₃) ≪≫ (α_ _ _ _).symm)
          (σ₃.app d)).hom ≫
        (mcIso K x₁ x₂ (σ₁.naturality x₂) (σ₂.app c)).hom ▷ (K''.map x₃ ≫ σ₃.app d) ≫
        (α_ _ _ _).hom := by
  simp only [mcIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    K.map₂_associator, Pseudofunctor.StrongTrans.naturality_comp_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc (K.mapComp x₁ (x₂ ≫ x₃)).hom
    (α_ (σ₁.app d) (σ₂.app d) (σ₃.app d)).hom, inv_hom_whiskerRight_assoc]
  calc _ = (K.mapComp (x₁ ≫ x₂) x₃).hom ▷ ((σ₁.app d ≫ σ₂.app d) ≫ σ₃.app d) ⊗≫
        ((K.mapComp x₁ x₂).hom ▷ K.map x₃) ▷ ((σ₁.app d ≫ σ₂.app d) ≫ σ₃.app d) ⊗≫
        K.map x₁ ◁ ((K.mapComp x₂ x₃).inv ≫ (K.mapComp x₂ x₃).hom) ▷ σ₁.app d ▷
          (σ₂.app d ≫ σ₃.app d) ⊗≫
        K.map x₁ ◁ K.map x₂ ◁ (σ₁.naturality x₃).hom ▷ (σ₂.app d ≫ σ₃.app d) ⊗≫
        K.map x₁ ◁ (σ₁.naturality x₂).hom ▷ K'.map x₃ ▷ (σ₂.app d ≫ σ₃.app d) ⊗≫
        K.map x₁ ◁ σ₁.app b ◁ ((K'.mapComp x₂ x₃).inv ≫ (K'.mapComp x₂ x₃).hom) ▷
          (σ₂.app d ≫ σ₃.app d) ⊗≫
        K.map x₁ ◁ σ₁.app b ◁ K'.map x₂ ◁ (σ₂.naturality x₃).hom ▷ σ₃.app d ⊗≫ 𝟙 _ := by
        bicategory
    _ = (K.mapComp (x₁ ≫ x₂) x₃).hom ▷ ((σ₁.app d ≫ σ₂.app d) ≫ σ₃.app d) ⊗≫
        (K.mapComp x₁ x₂).hom ▷ (((K.map x₃ ≫ σ₁.app d) ≫ σ₂.app d) ≫ σ₃.app d) ⊗≫
        (K.map x₁ ≫ K.map x₂) ◁ (σ₁.naturality x₃).hom ▷ σ₂.app d ▷ σ₃.app d ⊗≫
        ((K.map x₁ ◁ (σ₁.naturality x₂).hom) ▷ ((K'.map x₃ ≫ σ₂.app d) ≫ σ₃.app d) ≫
          (K.map x₁ ≫ (σ₁.app b ≫ K'.map x₂)) ◁ ((σ₂.naturality x₃).hom ▷ σ₃.app d)) ⊗≫
        𝟙 _ := by
        simp only [Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight]
        bicategory
    _ = (K.mapComp (x₁ ≫ x₂) x₃).hom ▷ ((σ₁.app d ≫ σ₂.app d) ≫ σ₃.app d) ⊗≫
        (K.mapComp x₁ x₂).hom ▷ (((K.map x₃ ≫ σ₁.app d) ≫ σ₂.app d) ≫ σ₃.app d) ⊗≫
        (K.map x₁ ≫ K.map x₂) ◁ (σ₁.naturality x₃).hom ▷ σ₂.app d ▷ σ₃.app d ⊗≫
        ((K.map x₁ ≫ (K.map x₂ ≫ σ₁.app c)) ◁ ((σ₂.naturality x₃).hom ▷ σ₃.app d) ≫
          (K.map x₁ ◁ (σ₁.naturality x₂).hom) ▷ ((σ₂.app c ≫ K''.map x₃) ≫ σ₃.app d)) ⊗≫
        𝟙 _ := by
        rw [← whisker_exchange]
    _ = (K.mapComp (x₁ ≫ x₂) x₃).hom ▷ ((σ₁.app d ≫ σ₂.app d) ≫ σ₃.app d) ⊗≫
        ((K.mapComp x₁ x₂).hom ▷ (((K.map x₃ ≫ σ₁.app d) ≫ σ₂.app d) ≫ σ₃.app d) ≫
          (K.map x₁ ≫ K.map x₂) ◁ ((σ₁.naturality x₃).hom ▷ σ₂.app d ▷ σ₃.app d ⊗≫
            σ₁.app c ◁ (σ₂.naturality x₃).hom ▷ σ₃.app d)) ⊗≫
        K.map x₁ ◁ (σ₁.naturality x₂).hom ▷ ((σ₂.app c ≫ K''.map x₃) ≫ σ₃.app d) ⊗≫
        𝟙 _ := by
        bicategory
    _ = (K.mapComp (x₁ ≫ x₂) x₃).hom ▷ ((σ₁.app d ≫ σ₂.app d) ≫ σ₃.app d) ⊗≫
        (K.map (x₁ ≫ x₂) ◁ ((σ₁.naturality x₃).hom ▷ σ₂.app d ▷ σ₃.app d ⊗≫
            σ₁.app c ◁ (σ₂.naturality x₃).hom ▷ σ₃.app d) ≫
          (K.mapComp x₁ x₂).hom ▷ (σ₁.app c ≫ ((σ₂.app c ≫ K''.map x₃) ≫ σ₃.app d))) ⊗≫
        K.map x₁ ◁ (σ₁.naturality x₂).hom ▷ ((σ₂.app c ≫ K''.map x₃) ≫ σ₃.app d) ⊗≫
        𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- Moving the inverse interchange cells of `map₂_associator` to the other side. -/
theorem core_conj {C : Type*} [Bicategory C] {a b c : C} {P P' Q S₁ S₂ : a ⟶ c}
    {W : a ⟶ b} {R R' : b ⟶ c} (X₁ : P ⟶ P') (X₂ : P' ⟶ Q) (E : P ⟶ S₁) (F : S₁ ⟶ S₂)
    (al : S₂ ⟶ W ≫ R') (H : Q ≅ W ≫ R) (G : R ≅ R')
    (h : X₁ ≫ X₂ ≫ H.hom ≫ W ◁ G.hom = E ≫ F ≫ al) :
    X₁ ≫ X₂ = E ≫ F ≫ al ≫ W ◁ G.inv ≫ H.inv := by
  rw [← Category.assoc F, ← Category.assoc E, ← h]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]

end Core

section Pseudofunctor

variable {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}
  {Sm'' : SymmetricMonoidalBicategory S'' π'' hπ'' U'' ν''}

attribute [local instance] SymBicatGeneral.symBicategory

/-- The underlying modification of the horizontal composite of symmetric monoidal
modifications `m : θ₁ ⇛ θ₂`, `m′ : θ₁′ ⇛ θ₂′`: `Km ▷ θ₁′H′ ≫ Kθ₂ ◁ m′H′`. -/
def hcompModification {H H' : SymmetricMonoidalHomomorphismData Sm Sm'}
    {K K' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    {θ₁ θ₂ : SymmetricMonoidalTransformationData H H'}
    {θ₁' θ₂' : SymmetricMonoidalTransformationData K K'}
    (m : MonoidalModification θ₁.toMonoidalTransformationData θ₂.toMonoidalTransformationData)
        (m' : MonoidalModification θ₁'.toMonoidalTransformationData θ₂'.toMonoidalTransformationData) :
    Pseudofunctor.StrongTrans.Modification (hcompSMTD θ₁ θ₁').toStrongTrans
      (hcompSMTD θ₂ θ₂').toStrongTrans :=
  Pseudofunctor.StrongTrans.Modification.hcomp
    (Pseudofunctor.StrongTrans.Modification.postWhisker m.toModification K.toPseudofunctor)
    (Pseudofunctor.StrongTrans.Modification.preWhisker H'.toPseudofunctor m'.toModification)

/-- Fig. 2.14 is closed under vertical composition of modifications. -/
theorem aux2_vcomp_tensor_comm {H₁ H₂ : MonoidalHomomorphismData U U'}
    {θ θ' θ'' : MonoidalTransformationData H₁ H₂}
    (m : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans)
    (m' : Pseudofunctor.StrongTrans.Modification θ'.toStrongTrans θ''.toStrongTrans)
    (hm : TensorComm θ θ' m) (hm' : TensorComm θ' θ'' m') :
    TensorComm θ θ'' (m.vcomp m') := by
  intro A B
  have h := hm A B
  have h' := hm' A B
  simp only [Pseudofunctor.StrongTrans.Modification.vcomp_app]
  erw [tensor_map₂_prod_comp, comp_whiskerRight, Category.assoc, h', ← Category.assoc, h,
    Category.assoc, whiskerLeft_comp]
  rfl

/-- Fig. 2.14 for the whiskering `m ▷ θ″` of a modification satisfying Fig. 2.14. -/
theorem aux2_whiskerRight_tensor_comm {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}
    {θ θ' : MonoidalTransformationData H₁ H₂}
    (m : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans)
    (hm : TensorComm θ θ' m) (θ'' : MonoidalTransformationData H₂ H₃) :
    TensorComm (compMTD θ θ'') (compMTD θ' θ'')
      (Pseudofunctor.StrongTrans.whiskerRight (F := H₁.toPseudofunctor)
        (G := H₂.toPseudofunctor) (H := H₃.toPseudofunctor) (η := θ.toStrongTrans)
        (θ := θ'.toStrongTrans) (Pseudofunctor.StrongTrans.Hom.of m) θ''.toStrongTrans).as := by
  intro A B
  exact core_whiskerRight_tensor_comm S'.tensor (m.app A, m.app B) (m.app (S.tensorObj A B))
    (θ.tensorMod A B) (θ'.tensorMod A B) (θ''.tensorMod A B) (hm A B)

/-- Fig. 2.14 for the whiskering `θ ◁ m` of a modification satisfying Fig. 2.14. -/
theorem aux2_whiskerLeft_tensor_comm {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}
    (θ : MonoidalTransformationData H₁ H₂) {θ' θ'' : MonoidalTransformationData H₂ H₃}
    (m : Pseudofunctor.StrongTrans.Modification θ'.toStrongTrans θ''.toStrongTrans)
    (hm : TensorComm θ' θ'' m) :
    TensorComm (compMTD θ θ') (compMTD θ θ'')
      (Pseudofunctor.StrongTrans.whiskerLeft (F := H₁.toPseudofunctor)
        (G := H₂.toPseudofunctor) (H := H₃.toPseudofunctor) θ.toStrongTrans
        (θ := θ'.toStrongTrans) (ι := θ''.toStrongTrans)
        (Pseudofunctor.StrongTrans.Hom.of m)).as := by
  intro A B
  exact core_whiskerLeft_tensor_comm S'.tensor (m.app A, m.app B) (m.app (S.tensorObj A B))
    (θ.tensorMod A B) (θ'.tensorMod A B) (θ''.tensorMod A B) (hm A B)

/-- Fig. 2.14 for the post-whiskering `Km : Kθ ⇛ Kθ′` of a modification satisfying
Fig. 2.14. -/
theorem aux2_post_tensor_comm {G G' : MonoidalHomomorphismData U U'}
    {θ θ' : MonoidalTransformationData G G'}
    (m : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans)
    (hm : TensorComm θ θ' m) (K : MonoidalHomomorphismData U' U'') :
    TensorComm (postMTD θ K) (postMTD θ' K)
      (Pseudofunctor.StrongTrans.Modification.postWhisker m K.toPseudofunctor) := by
  intro A B
  exact SymBicatComp.core_pasteNat_natural _ _ _
    (K.χ.hom.naturality_naturality (f := ((θ.app A, θ.app B) : (G.obj A, G.obj B) ⟶
      (G'.obj A, G'.obj B))) (g := (θ'.app A, θ'.app B)) (m.app A, m.app B))
    (SymBicatComp.core_mapSquare_natural K.toPseudofunctor _ _ (hm A B))

/-- Fig. 2.14 for the pre-whiskering `mF : θF ⇛ θ′F` of a modification satisfying
Fig. 2.14. -/
theorem aux2_pre_tensor_comm (F : MonoidalHomomorphismData U U')
    {G G' : MonoidalHomomorphismData U' U''} {θ θ' : MonoidalTransformationData G G'}
    (m : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans)
    (hm : TensorComm θ θ' m) :
    TensorComm (preMTD F θ) (preMTD F θ')
      (Pseudofunctor.StrongTrans.Modification.preWhisker F.toPseudofunctor m) := by
  intro A B
  have h₂ : ∀ {a b : M'} (f : a ⟶ b), m.app a ▷ G'.map f ≫ (θ'.naturality f).inv =
      (θ.naturality f).inv ≫ G.map f ◁ m.app b := by
    intro a b f
    rw [Iso.comp_inv_eq, Category.assoc, m.naturality, Iso.inv_hom_id_assoc]
  exact SymBicatComp.core_pasteNat_natural _ _ _ (hm (F.obj A) (F.obj B))
    (h₂ (F.χ.hom.app (A, B)))

/-- Fig. 2.14 for `hcompModification`. -/
theorem law_hcompMod_tensor_comm {H H' : SymmetricMonoidalHomomorphismData Sm Sm'}
    {K K' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    {θ₁ θ₂ : SymmetricMonoidalTransformationData H H'}
    {θ₁' θ₂' : SymmetricMonoidalTransformationData K K'}
    (m : MonoidalModification θ₁.toMonoidalTransformationData θ₂.toMonoidalTransformationData)
        (m' : MonoidalModification θ₁'.toMonoidalTransformationData θ₂'.toMonoidalTransformationData) :
    TensorComm (hcompSMTD θ₁ θ₁').toMonoidalTransformationData
      (hcompSMTD θ₂ θ₂').toMonoidalTransformationData (hcompModification m m') := by
  exact aux2_vcomp_tensor_comm _ _
    (aux2_whiskerRight_tensor_comm _
      (aux2_post_tensor_comm m.toModification m.tensor_comm K.toMonoidalHomomorphismData) _)
    (aux2_whiskerLeft_tensor_comm _ _
      (aux2_pre_tensor_comm H'.toMonoidalHomomorphismData m'.toModification m'.tensor_comm))

/-- Fig. 2.15 for `hcompModification`. -/
theorem law_hcompMod_unit_comm {H H' : SymmetricMonoidalHomomorphismData Sm Sm'}
    {K K' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    {θ₁ θ₂ : SymmetricMonoidalTransformationData H H'}
    {θ₁' θ₂' : SymmetricMonoidalTransformationData K K'}
    (m : MonoidalModification θ₁.toMonoidalTransformationData θ₂.toMonoidalTransformationData)
        (m' : MonoidalModification θ₁'.toMonoidalTransformationData θ₂'.toMonoidalTransformationData) :
    UnitComm (hcompSMTD θ₁ θ₁').toMonoidalTransformationData
      (hcompSMTD θ₂ θ₂').toMonoidalTransformationData (hcompModification m m') := by
  exact core_hcompMod_unit K.toPseudofunctor (m.app U.unit) θ₁.unitMod θ₂.unitMod m.unit_comm
    (m'.app (H'.obj U.unit)) (m'.app U'.unit) (θ₁'.naturality H'.ι.hom)
    (θ₂'.naturality H'.ι.hom) (m'.naturality H'.ι.hom) θ₁'.unitMod θ₂'.unitMod m'.unit_comm

/-- The horizontal composite of symmetric monoidal modifications (Def. 2.11 on whiskerings). -/
def hcompMod {H H' : SymmetricMonoidalHomomorphismData Sm Sm'}
    {K K' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    {θ₁ θ₂ : SymmetricMonoidalTransformationData H H'}
    {θ₁' θ₂' : SymmetricMonoidalTransformationData K K'}
    (m : MonoidalModification θ₁.toMonoidalTransformationData θ₂.toMonoidalTransformationData)
        (m' : MonoidalModification θ₁'.toMonoidalTransformationData θ₂'.toMonoidalTransformationData) :
    MonoidalModification (hcompSMTD θ₁ θ₁').toMonoidalTransformationData
        (hcompSMTD θ₂ θ₂').toMonoidalTransformationData where
  toModification := hcompModification m m'
  tensor_comm := law_hcompMod_tensor_comm m m'
  unit_comm := law_hcompMod_unit_comm m m'

/-- The components `K(1) ≫ 1 ≅ 1` of the unit cell of the composition pseudofunctor. -/
def mapIdApp (H : SymmetricMonoidalHomomorphismData Sm Sm')
    (K : SymmetricMonoidalHomomorphismData Sm' Sm'') (A : M) :
    (hcompSMTD (idData H) (idData K)).app A ≅ (idData (SymBicatComp.compositeData H K)).app A :=
  ρ_ _ ≪≫ K.mapId _

/-- Naturality of `mapIdApp` (the modification law). -/
theorem law_mapIdApp_naturality (H : SymmetricMonoidalHomomorphismData Sm Sm')
    (K : SymmetricMonoidalHomomorphismData Sm' Sm'') {A B : M} (f : A ⟶ B) :
    (SymBicatComp.compositeData H K).map f ◁ (mapIdApp H K B).hom ≫
        ((idData (SymBicatComp.compositeData H K)).naturality f).hom =
      ((hcompSMTD (idData H) (idData K)).naturality f).hom ≫
        (mapIdApp H K A).hom ▷ (SymBicatComp.compositeData H K).map f := by
  exact core_mapId_nat K.toPseudofunctor (H.map f)

/-- The invertible modification underlying the unit cell of the composition pseudofunctor. -/
def mapIdST (H : SymmetricMonoidalHomomorphismData Sm Sm')
    (K : SymmetricMonoidalHomomorphismData Sm' Sm'') :
    STIso (hcompSMTD (idData H) (idData K)).toMonoidalTransformationData
      (idData (SymBicatComp.compositeData H K)).toMonoidalTransformationData :=
  Pseudofunctor.StrongTrans.isoMk (mapIdApp H K) (law_mapIdApp_naturality H K)

/-- The tensor-compatibility identity behind `mapIdST`, for arbitrary pseudofunctors `T`, `K`,
unit cells `e`, `e′` and a naturality cell `N` satisfying the identity law `hN`. -/
theorem aux1_core_mapId_tensor {C D E : Type*} [Bicategory C] [Bicategory D] [Bicategory E]
    (T : E ⥤ᵖ D) (K : C ⥤ᵖ D) {q : E} {ℓ : q ⟶ q} (e : ℓ ≅ 𝟙 q) {r : C} {t : r ⟶ r}
    (e' : t ≅ 𝟙 r) (x : T.obj q ⟶ K.obj r) (N : T.map ℓ ≫ x ≅ x ≫ K.map t) {X : C}
    (c : r ⟶ X)
    (hN : N.hom ≫ x ◁ (K.map₂ e'.hom ≫ (K.mapId r).hom) =
      (T.map₂ e.hom ≫ (T.mapId q).hom) ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv) :
    T.map₂ (ρ_ ℓ ≪≫ e).hom ▷ (x ≫ K.map c) ≫ (T.mapId q).hom ▷ (x ≫ K.map c) ≫
        (λ_ (x ≫ K.map c) ≪≫ (ρ_ (x ≫ K.map c)).symm).hom =
      ((T.mapComp ℓ (𝟙 q)).hom ▷ (x ≫ K.map c) ≫ (α_ _ _ _).hom ≫
        T.map ℓ ◁ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerRightIso (T.mapId q) x ≪≫ λ_ _ ≪≫ (ρ_ _).symm) (K.map c) ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso x (ρ_ (K.map c) ≪≫ (λ_ (K.map c)).symm).symm ≪≫
          (α_ _ _ _).symm).hom ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso N (K.map c) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso x ((K.mapComp t c).symm ≪≫
            K.map₂Iso (whiskerRightIso e' c ≪≫ λ_ c ≪≫ (ρ_ c).symm) ≪≫ K.mapComp c (𝟙 X)) ≪≫
          (α_ _ _ _).symm).hom ▷ 𝟙 (K.obj X) ≫ (α_ _ _ _).hom) ≫
        (x ≫ K.map c) ◁ (ρ_ (K.map (𝟙 X)) ≪≫ K.mapId X).hom := by
  have hKin : (K.mapComp t c).inv ≫ K.map₂ (e'.hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv) ≫
      (K.mapComp c (𝟙 X)).hom = K.map₂ e'.hom ▷ K.map c ≫ (K.mapId r).hom ▷ K.map c ≫
        (λ_ _).hom ≫ K.map₂ (ρ_ c).inv ≫ (K.mapComp c (𝟙 X)).hom := by
    simp only [K.map₂_comp, K.map₂_whisker_right, K.map₂_left_unitor, Category.assoc,
      Iso.inv_hom_id_assoc]
  have hK : K.map₂ (ρ_ c).inv ≫ (K.mapComp c (𝟙 X)).hom ≫ K.map c ◁ (K.mapId X).hom =
      (ρ_ (K.map c)).inv := by
    rw [← cancel_epi (K.map₂ (ρ_ c).hom), ← Category.assoc, ← K.map₂_comp, Iso.hom_inv_id,
      K.map₂_id, Category.id_comp, K.map₂_right_unitor]
    simp
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom]
  rw [hKin]
  calc _ = (T.mapComp ℓ (𝟙 q)).hom ▷ (x ≫ K.map c) ⊗≫ T.map ℓ ◁ (T.mapId q).hom ▷ x ▷ K.map c
        ⊗≫ T.map₂ e.hom ▷ x ▷ K.map c ⊗≫ (T.mapId q).hom ▷ x ▷ K.map c ⊗≫ 𝟙 _ := by
        simp only [T.map₂_comp, T.map₂_right_unitor, comp_whiskerRight, Category.assoc]
        bicategory
    _ = (T.mapComp ℓ (𝟙 q)).hom ▷ (x ≫ K.map c) ⊗≫ T.map ℓ ◁ (T.mapId q).hom ▷ x ▷ K.map c
        ⊗≫ (N.hom ≫ x ◁ (K.map₂ e'.hom ≫ (K.mapId r).hom)) ▷ K.map c ⊗≫
        x ◁ (K.map₂ (ρ_ c).inv ≫ (K.mapComp c (𝟙 X)).hom ≫ K.map c ◁ (K.mapId X).hom) ⊗≫
        𝟙 _ := by
        rw [hN, hK]
        simp only [comp_whiskerRight, Category.assoc]
        bicategory
    _ = _ := by
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, whiskerRight_id,
          Iso.trans_inv, Iso.symm_inv]
        bicategory

/-- Fig. 2.14 for `mapIdST`. -/
theorem law_mapId_tensor_comm (H : SymmetricMonoidalHomomorphismData Sm Sm')
    (K : SymmetricMonoidalHomomorphismData Sm' Sm'') :
    TensorComm _ _ (mapIdST H K).hom.as := by
  intro A B
  exact aux1_core_mapId_tensor S''.tensor K.toPseudofunctor
    ((K.prod K.toPseudofunctor).mapId (H.obj A, H.obj B)) (S'.tensor.mapId (H.obj A, H.obj B))
    (K.χ.hom.app (H.obj A, H.obj B)) (K.χ.hom.naturality (𝟙 (H.obj A, H.obj B)))
    (H.χ.hom.app (A, B)) (K.χ.hom.naturality_id (H.obj A, H.obj B))

/-- Fig. 2.15 for `mapIdST`. -/
theorem law_mapId_unit_comm (H : SymmetricMonoidalHomomorphismData Sm Sm')
    (K : SymmetricMonoidalHomomorphismData Sm' Sm'') :
    UnitComm _ _ (mapIdST H K).hom.as := by
  exact core_mapId_unit K.toPseudofunctor H.ι.hom K.ι.hom

/-- The components of the composition cell of the composition pseudofunctor:
`K(θ₁θ₂) ≫ θ₁′θ₂′ ≅ (Kθ₁ ≫ θ₁′) ≫ (K′θ₂ ≫ θ₂′)` through `K.mapComp` and the naturality cell
of `θ₁′` at `θ₂`. -/
def mapCompApp {H H' H'' : SymmetricMonoidalHomomorphismData Sm Sm'}
    {K K' K'' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    (θ₁ : SymmetricMonoidalTransformationData H H')
    (θ₂ : SymmetricMonoidalTransformationData H' H'')
    (θ₁' : SymmetricMonoidalTransformationData K K')
    (θ₂' : SymmetricMonoidalTransformationData K' K'') (A : M) :
    (hcompSMTD (compData θ₁ θ₂) (compData θ₁' θ₂')).app A ≅
      (compData (hcompSMTD θ₁ θ₁') (hcompSMTD θ₂ θ₂')).app A :=
  whiskerRightIso (K.mapComp (θ₁.app A) (θ₂.app A)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (θ₁'.naturality (θ₂.app A)) _ ≪≫
      α_ _ _ _) ≪≫ (α_ _ _ _).symm

/-- The naturality identity behind `mapCompApp`, for an arbitrary pseudofunctor `K`, strong
transformations `σ`, `τ` and naturality cells `N₁`, `N₂`. -/
theorem aux1_core_mapComp_nat {C D : Type*} [Bicategory C] [Bicategory D]
    {K K' K'' : C ⥤ᵖ D} (σ : K ⟶ K') (τ : K' ⟶ K'') {h₀ h₁ h₀' h₁' h₀'' h₁'' : C}
    {x : h₀ ⟶ h₁} {y : h₀' ⟶ h₁'} {z : h₀'' ⟶ h₁''} {a : h₀ ⟶ h₀'} {a' : h₁ ⟶ h₁'}
    {b : h₀' ⟶ h₀''} {b' : h₁' ⟶ h₁''} (N₁ : x ≫ a' ≅ a ≫ y) (N₂ : y ≫ b' ≅ b ≫ z) :
    K.map x ◁ (mcIso K a' b' (σ.naturality b') (τ.app h₁'')).hom ≫
      (pasteNat (pasteNat ((K.mapComp x a').symm ≪≫ K.map₂Iso N₁ ≪≫ K.mapComp a y)
          (σ.naturality y))
        (pasteNat ((K'.mapComp y b').symm ≪≫ K'.map₂Iso N₂ ≪≫ K'.mapComp b z)
          (τ.naturality z))).hom =
    (pasteNat ((K.mapComp x (a' ≫ b')).symm ≪≫ K.map₂Iso (pasteNat N₁ N₂) ≪≫
        K.mapComp (a ≫ b) z) (pasteNat (σ.naturality z) (τ.naturality z))).hom ≫
      (mcIso K a b (σ.naturality b) (τ.app h₀'')).hom ▷ K''.map z := by
  have hassoc : ∀ {c₀ c₁ c₂ c₃ : C} (f : c₀ ⟶ c₁) (g : c₁ ⟶ c₂) (h : c₂ ⟶ c₃),
      K.map₂ (α_ f g h).inv = (K.mapComp f (g ≫ h)).hom ≫ K.map f ◁ (K.mapComp g h).hom ≫
        (α_ _ _ _).inv ≫ (K.mapComp f g).inv ▷ K.map h ≫ (K.mapComp (f ≫ g) h).inv := by
    intro c₀ c₁ c₂ c₃ f g h
    rw [← cancel_mono (K.map₂ (α_ f g h).hom), ← K.map₂_comp, Iso.inv_hom_id, K.map₂_id,
      K.map₂_associator]
    simp
  have hE : (K.mapComp x (a' ≫ b')).inv ≫ K.map₂ (pasteNat N₁ N₂).hom ≫
      (K.mapComp (a ≫ b) z).hom ≫ (K.mapComp a b).hom ▷ K.map z =
      (K.map x ◁ (K.mapComp a' b').hom ≫ (α_ _ _ _).inv ≫ ((K.mapComp x a').inv ≫ K.map₂ N₁.hom ≫
          (K.mapComp a y).hom) ▷ K.map b' ≫
          (α_ _ _ _).hom ≫ K.map a ◁ ((K.mapComp y b').inv ≫ K.map₂ N₂.hom ≫
            (K.mapComp b z).hom) ≫ (α_ _ _ _).inv) := by
    simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      K.map₂_comp, hassoc, K.map₂_associator, K.map₂_whisker_right, K.map₂_whisker_left,
      Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight,
      Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  have hN : K.map y ◁ (σ.naturality b').hom ≫ (α_ _ _ _).inv ≫ (σ.naturality y).hom ▷ K'.map b' ≫
      (α_ _ _ _).hom ≫ σ.app h₀' ◁ ((K'.mapComp y b').inv ≫ K'.map₂ N₂.hom ≫ (K'.mapComp b z).hom) =
      (α_ _ _ _).inv ≫ ((K.mapComp y b').inv ≫ K.map₂ N₂.hom ≫ (K.mapComp b z).hom) ▷ σ.app h₁'' ≫
          (α_ _ _ _).hom ≫ K.map b ◁ (σ.naturality z).hom ≫
        (α_ _ _ _).inv ≫ (σ.naturality b).hom ▷ K'.map z ≫ (α_ _ _ _).hom := by
    calc _ = (α_ _ _ _).inv ≫ ((K.mapComp y b').inv ▷ σ.app h₁'' ≫
          (σ.naturality (y ≫ b')).hom ≫ σ.app h₀' ◁ K'.map₂ N₂.hom) ≫
          σ.app h₀' ◁ (K'.mapComp b z).hom := by
          rw [σ.naturality_comp_hom y b']
          simp only [whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc]
          bicategory
      _ = (α_ _ _ _).inv ≫ ((K.mapComp y b').inv ▷ σ.app h₁'' ≫
          K.map₂ N₂.hom ▷ σ.app h₁'' ≫ (σ.naturality (b ≫ z)).hom) ≫
          σ.app h₀' ◁ (K'.mapComp b z).hom := by
          rw [σ.naturality_naturality N₂.hom]
      _ = _ := by
          rw [σ.naturality_comp_hom b z]
          simp only [comp_whiskerRight, Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  calc _ = K.map x ◁ (K.mapComp a' b').hom ▷ (σ.app h₁'' ≫ τ.app h₁'') ⊗≫
        ((K.map x ≫ K.map a') ◁ ((σ.naturality b').hom ▷ τ.app h₁'') ≫
          ((K.mapComp x a').inv ≫ K.map₂ N₁.hom ≫ (K.mapComp a y).hom) ▷ ((σ.app h₁' ≫
            K'.map b') ≫ τ.app h₁'')) ⊗≫
        K.map a ◁ (σ.naturality y).hom ▷ K'.map b' ▷ τ.app h₁'' ⊗≫
        K.map a ◁ σ.app h₀' ◁ ((K'.mapComp y b').inv ≫ K'.map₂ N₂.hom ≫
          (K'.mapComp b z).hom) ▷ τ.app h₁'' ⊗≫
        K.map a ◁ σ.app h₀' ◁ K'.map b ◁ (τ.naturality z).hom ⊗≫
        𝟙 (((K.map a ≫ σ.app h₀') ≫ K'.map b ≫ τ.app h₀'') ≫ K''.map z) := by
        simp only [mcIso, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
          whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, whiskerLeft_comp, comp_whiskerRight,
          Category.assoc]
        bicategory
    _ = K.map x ◁ (K.mapComp a' b').hom ▷ (σ.app h₁'' ≫ τ.app h₁'') ⊗≫
        (((K.mapComp x a').inv ≫ K.map₂ N₁.hom ≫ (K.mapComp a y).hom) ▷ ((K.map b' ≫ σ.app h₁'') ≫
          τ.app h₁'') ≫
          (K.map a ≫ K.map y) ◁ ((σ.naturality b').hom ▷ τ.app h₁'')) ⊗≫
        K.map a ◁ (σ.naturality y).hom ▷ K'.map b' ▷ τ.app h₁'' ⊗≫
        K.map a ◁ σ.app h₀' ◁ ((K'.mapComp y b').inv ≫ K'.map₂ N₂.hom ≫
          (K'.mapComp b z).hom) ▷ τ.app h₁'' ⊗≫
        K.map a ◁ σ.app h₀' ◁ K'.map b ◁ (τ.naturality z).hom ⊗≫
        𝟙 (((K.map a ≫ σ.app h₀') ≫ K'.map b ≫ τ.app h₀'') ≫ K''.map z) := by
        rw [whisker_exchange ((K.mapComp x a').inv ≫ K.map₂ N₁.hom ≫
          (K.mapComp a y).hom) ((σ.naturality b').hom ▷ τ.app h₁'')]
    _ = K.map x ◁ (K.mapComp a' b').hom ▷ (σ.app h₁'' ≫ τ.app h₁'') ⊗≫ ((K.mapComp x a').inv ≫
        K.map₂ N₁.hom ≫ (K.mapComp a y).hom) ▷ K.map b' ▷ σ.app h₁'' ▷ τ.app h₁'' ⊗≫
        K.map a ◁ (K.map y ◁ (σ.naturality b').hom ≫ (α_ _ _ _).inv ≫
          (σ.naturality y).hom ▷ K'.map b' ≫ (α_ _ _ _).hom ≫ σ.app h₀' ◁ ((K'.mapComp y b').inv ≫
            K'.map₂ N₂.hom ≫ (K'.mapComp b z).hom)) ▷ τ.app h₁'' ⊗≫
        K.map a ◁ σ.app h₀' ◁ K'.map b ◁ (τ.naturality z).hom ⊗≫
        𝟙 (((K.map a ≫ σ.app h₀') ≫ K'.map b ≫ τ.app h₀'') ≫ K''.map z) := by
        bicategory
    _ = K.map x ◁ (K.mapComp a' b').hom ▷ (σ.app h₁'' ≫ τ.app h₁'') ⊗≫ ((K.mapComp x a').inv ≫
        K.map₂ N₁.hom ≫ (K.mapComp a y).hom) ▷ K.map b' ▷ σ.app h₁'' ▷ τ.app h₁'' ⊗≫
        K.map a ◁ ((K.mapComp y b').inv ≫ K.map₂ N₂.hom ≫
          (K.mapComp b z).hom) ▷ σ.app h₁'' ▷ τ.app h₁'' ⊗≫
        K.map a ◁ K.map b ◁ (σ.naturality z).hom ▷ τ.app h₁'' ⊗≫
        K.map a ◁ ((σ.naturality b).hom ▷ (K'.map z ≫ τ.app h₁'') ≫
          (σ.app h₀' ≫ K'.map b) ◁ (τ.naturality z).hom) ⊗≫
        𝟙 (((K.map a ≫ σ.app h₀') ≫ K'.map b ≫ τ.app h₀'') ≫ K''.map z) := by
        rw [hN]
        bicategory
    _ = K.map x ◁ (K.mapComp a' b').hom ▷ (σ.app h₁'' ≫ τ.app h₁'') ⊗≫ ((K.mapComp x a').inv ≫
        K.map₂ N₁.hom ≫ (K.mapComp a y).hom) ▷ K.map b' ▷ σ.app h₁'' ▷ τ.app h₁'' ⊗≫
        K.map a ◁ ((K.mapComp y b').inv ≫ K.map₂ N₂.hom ≫
          (K.mapComp b z).hom) ▷ σ.app h₁'' ▷ τ.app h₁'' ⊗≫
        K.map a ◁ K.map b ◁ (σ.naturality z).hom ▷ τ.app h₁'' ⊗≫
        K.map a ◁ ((K.map b ≫ σ.app h₀'') ◁ (τ.naturality z).hom ≫
          (σ.naturality b).hom ▷ (τ.app h₀'' ≫ K''.map z)) ⊗≫
        𝟙 (((K.map a ≫ σ.app h₀') ≫ K'.map b ≫ τ.app h₀'') ≫ K''.map z) := by
        rw [← whisker_exchange]
  calc _ = (α_ _ _ _).inv ≫
        (K.map x ◁ (K.mapComp a' b').hom ≫ (α_ _ _ _).inv ≫ ((K.mapComp x a').inv ≫
          K.map₂ N₁.hom ≫ (K.mapComp a y).hom) ▷ K.map b' ≫
          (α_ _ _ _).hom ≫ K.map a ◁ ((K.mapComp y b').inv ≫ K.map₂ N₂.hom ≫
            (K.mapComp b z).hom) ≫ (α_ _ _ _).inv) ▷ (σ.app h₁'' ≫ τ.app h₁'') ⊗≫ (K.map a ≫
              K.map b) ◁ ((α_ _ _ _).inv ≫ (σ.naturality z).hom ▷ τ.app h₁'' ≫ (α_ _ _ _).hom ≫
          σ.app h₀'' ◁ (τ.naturality z).hom ≫ (α_ _ _ _).inv) ⊗≫
        K.map a ◁ ((σ.naturality b).hom ▷ (τ.app h₀'' ≫ K''.map z) ≫ (α_ _ _ _).hom) ⊗≫
        𝟙 (((K.map a ≫ σ.app h₀') ≫ K'.map b ≫ τ.app h₀'') ≫ K''.map z) := by
        bicategory
    _ = (α_ _ _ _).inv ≫
        ((K.mapComp x (a' ≫ b')).inv ≫ K.map₂ (pasteNat N₁ N₂).hom ≫
          (K.mapComp (a ≫ b) z).hom) ▷ (σ.app h₁'' ≫ τ.app h₁'') ⊗≫
        ((K.mapComp a b).hom ▷ (K.map z ≫ σ.app h₁'' ≫ τ.app h₁'') ≫
          (K.map a ≫ K.map b) ◁ ((α_ _ _ _).inv ≫ (σ.naturality z).hom ▷ τ.app h₁'' ≫
            (α_ _ _ _).hom ≫
          σ.app h₀'' ◁ (τ.naturality z).hom ≫ (α_ _ _ _).inv)) ⊗≫
        K.map a ◁ ((σ.naturality b).hom ▷ (τ.app h₀'' ≫ K''.map z) ≫ (α_ _ _ _).hom) ⊗≫
        𝟙 (((K.map a ≫ σ.app h₀') ≫ K'.map b ≫ τ.app h₀'') ≫ K''.map z) := by
        rw [← hE]
        bicategory
    _ = (α_ _ _ _).inv ≫
        ((K.mapComp x (a' ≫ b')).inv ≫ K.map₂ (pasteNat N₁ N₂).hom ≫
          (K.mapComp (a ≫ b) z).hom) ▷ (σ.app h₁'' ≫ τ.app h₁'') ⊗≫
        (K.map (a ≫ b) ◁ ((α_ _ _ _).inv ≫ (σ.naturality z).hom ▷ τ.app h₁'' ≫ (α_ _ _ _).hom ≫
          σ.app h₀'' ◁ (τ.naturality z).hom ≫ (α_ _ _ _).inv) ≫
            (K.mapComp a b).hom ▷ ((σ.app h₀'' ≫ τ.app h₀'') ≫ K''.map z)) ⊗≫
        K.map a ◁ ((σ.naturality b).hom ▷ (τ.app h₀'' ≫ K''.map z) ≫ (α_ _ _ _).hom) ⊗≫
        𝟙 (((K.map a ≫ σ.app h₀') ≫ K'.map b ≫ τ.app h₀'') ≫ K''.map z) := by
        rw [← whisker_exchange (K.mapComp a b).hom ((α_ _ _ _).inv ≫
          (σ.naturality z).hom ▷ τ.app h₁'' ≫ (α_ _ _ _).hom ≫
          σ.app h₀'' ◁ (τ.naturality z).hom ≫ (α_ _ _ _).inv)]
    _ = _ := by
        simp only [mcIso, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
          whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, whiskerLeft_comp, comp_whiskerRight,
          Category.assoc]
        bicategory

/-- Naturality of `mapCompApp` (the modification law). -/
theorem law_mapCompApp_naturality {H H' H'' : SymmetricMonoidalHomomorphismData Sm Sm'}
    {K K' K'' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    (θ₁ : SymmetricMonoidalTransformationData H H')
    (θ₂ : SymmetricMonoidalTransformationData H' H'')
    (θ₁' : SymmetricMonoidalTransformationData K K')
    (θ₂' : SymmetricMonoidalTransformationData K' K'') {A B : M} (f : A ⟶ B) :
    (SymBicatComp.compositeData H K).map f ◁ (mapCompApp θ₁ θ₂ θ₁' θ₂' B).hom ≫
        ((compData (hcompSMTD θ₁ θ₁') (hcompSMTD θ₂ θ₂')).naturality f).hom =
      ((hcompSMTD (compData θ₁ θ₂) (compData θ₁' θ₂')).naturality f).hom ≫
        (mapCompApp θ₁ θ₂ θ₁' θ₂' A).hom ▷ (SymBicatComp.compositeData H'' K'').map f := by
  exact aux1_core_mapComp_nat θ₁'.toStrongTrans θ₂'.toStrongTrans (θ₁.naturality f)
    (θ₂.naturality f)

/-- The invertible modification underlying the composition cell. -/
def mapCompST {H H' H'' : SymmetricMonoidalHomomorphismData Sm Sm'}
    {K K' K'' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    (θ₁ : SymmetricMonoidalTransformationData H H')
    (θ₂ : SymmetricMonoidalTransformationData H' H'')
    (θ₁' : SymmetricMonoidalTransformationData K K')
    (θ₂' : SymmetricMonoidalTransformationData K' K'') :
    STIso (hcompSMTD (compData θ₁ θ₂) (compData θ₁' θ₂')).toMonoidalTransformationData
      (compData (hcompSMTD θ₁ θ₁') (hcompSMTD θ₂ θ₂')).toMonoidalTransformationData :=
  Pseudofunctor.StrongTrans.isoMk (mapCompApp θ₁ θ₂ θ₁' θ₂')
    (law_mapCompApp_naturality θ₁ θ₂ θ₁' θ₂')

/-- Fig. 2.14 for a family of 2-cells `φ_A : θ_A ⟶ θ'_A`, without naturality. -/
def aux3_TC {H₁ H₂ : MonoidalHomomorphismData U U'} (θ θ' : MonoidalTransformationData H₁ H₂)
    (φ : ∀ A : M, θ.app A ⟶ θ'.app A) : Prop :=
  ∀ A B : M, S'.tensor.map₂ (φ A ×ₘ φ B) ▷ H₂.χ.hom.app (A, B) ≫ (θ'.tensorMod A B).hom =
    (θ.tensorMod A B).hom ≫ H₁.χ.hom.app (A, B) ◁ φ (S.tensorObj A B)

/-- `aux3_TC` is stable under pointwise equality of the families. -/
theorem aux3_TC_congr {H₁ H₂ : MonoidalHomomorphismData U U'}
    {θ θ' : MonoidalTransformationData H₁ H₂} {φ ψ : ∀ A : M, θ.app A ⟶ θ'.app A}
    (e : ∀ A, φ A = ψ A) (h : aux3_TC θ θ' φ) : aux3_TC θ θ' ψ := by
  have : φ = ψ := funext e
  subst this
  exact h

/-- `aux3_TC` for the vertical composite of families. -/
theorem aux3_TC_vcomp {H₁ H₂ : MonoidalHomomorphismData U U'}
    {θ θ' θ'' : MonoidalTransformationData H₁ H₂} {φ : ∀ A : M, θ.app A ⟶ θ'.app A}
    {ψ : ∀ A : M, θ'.app A ⟶ θ''.app A} (hφ : aux3_TC θ θ' φ) (hψ : aux3_TC θ' θ'' ψ) :
    aux3_TC θ θ'' (fun A => φ A ≫ ψ A) := by
  intro A B
  dsimp only
  erw [tensor_map₂_prod_comp, comp_whiskerRight, Category.assoc, hψ A B, ← Category.assoc,
    hφ A B, Category.assoc, whiskerLeft_comp]
  rfl

/-- `aux3_TC` for the whiskering `θ ◁ φ`. -/
theorem aux3_TC_whiskerLeft {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}
    (θ : MonoidalTransformationData H₁ H₂) {θ' θ'' : MonoidalTransformationData H₂ H₃}
    {φ : ∀ A : M, θ'.app A ⟶ θ''.app A} (hφ : aux3_TC θ' θ'' φ) :
    aux3_TC (compMTD θ θ') (compMTD θ θ'') (fun A => θ.app A ◁ φ A) := fun A B =>
  core_whiskerLeft_tensor_comm S'.tensor (φ A, φ B) (φ (S.tensorObj A B))
    (θ.tensorMod A B) (θ'.tensorMod A B) (θ''.tensorMod A B) (hφ A B)

/-- `aux3_TC` for the whiskering `φ ▷ θ''`. -/
theorem aux3_TC_whiskerRight {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}
    {θ θ' : MonoidalTransformationData H₁ H₂} (θ'' : MonoidalTransformationData H₂ H₃)
    {φ : ∀ A : M, θ.app A ⟶ θ'.app A} (hφ : aux3_TC θ θ' φ) :
    aux3_TC (compMTD θ θ'') (compMTD θ' θ'') (fun A => φ A ▷ θ''.app A) := fun A B =>
  core_whiskerRight_tensor_comm S'.tensor (φ A, φ B) (φ (S.tensorObj A B))
    (θ.tensorMod A B) (θ'.tensorMod A B) (θ''.tensorMod A B) (hφ A B)

/-- `aux3_TC` for the associator of composites. -/
theorem aux3_TC_assoc {H₁ H₂ H₃ H₄ : MonoidalHomomorphismData U U'}
    (θ : MonoidalTransformationData H₁ H₂) (θ' : MonoidalTransformationData H₂ H₃)
    (θ'' : MonoidalTransformationData H₃ H₄) :
    aux3_TC (compMTD (compMTD θ θ') θ'') (compMTD θ (compMTD θ' θ''))
      (fun A => (α_ (θ.app A) (θ'.app A) (θ''.app A)).hom) :=
  law_associator_tensor_comm θ θ' θ''

/-- `aux3_TC` for the inverse associator of composites. -/
theorem aux3_TC_assoc_inv {H₁ H₂ H₃ H₄ : MonoidalHomomorphismData U U'}
    (θ : MonoidalTransformationData H₁ H₂) (θ' : MonoidalTransformationData H₂ H₃)
    (θ'' : MonoidalTransformationData H₃ H₄) :
    aux3_TC (compMTD θ (compMTD θ' θ'')) (compMTD (compMTD θ θ') θ'')
      (fun A => (α_ (θ.app A) (θ'.app A) (θ''.app A)).inv) :=
  law_inv_tensor_comm (assocIso θ θ' θ'') (law_associator_tensor_comm θ θ' θ'')

/-- A pseudofunctor carries the composite square of `compTensorMod` to the pasting of the images
of its two squares, through the image of the tensorator. -/
theorem aux3_map_compTM {B C : Type*} [Bicategory B] [Bicategory C] (T : B ⥤ᵖ C)
    {X₀ X₁ X₂ Y₀ Y₁ Y₂ : B} {t₁ : X₀ ⟶ X₁} {t₂ : X₁ ⟶ X₂} {y : X₀ ⟶ X₂} (tens : t₁ ≫ t₂ ≅ y)
    {c₀ : X₀ ⟶ Y₀} {c₁ : X₁ ⟶ Y₁} {c₂ : X₂ ⟶ Y₂} {e₁ : Y₀ ⟶ Y₁} {e₂ : Y₁ ⟶ Y₂}
    (P₁ : t₁ ≫ c₁ ≅ c₀ ≫ e₁) (P₂ : t₂ ≫ c₂ ≅ c₁ ≫ e₂) :
    (T.mapSquare (whiskerRightIso tens.symm c₂ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso t₁ P₂ ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso P₁ e₂ ≪≫ α_ _ _ _)).hom =
      (T.map₂ tens.inv ≫ (T.mapComp t₁ t₂).hom) ▷ T.map c₂ ⊗≫
        T.map t₁ ◁ (T.mapSquare P₂).hom ⊗≫ (T.mapSquare P₁).hom ▷ T.map e₂ ⊗≫
        T.map c₀ ◁ (T.mapComp e₁ e₂).inv := by
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, aux2_map₂_associator_inv, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The pasting identity behind `aux3_post_comp`, for arbitrary cells of a bicategory. -/
theorem aux3_core_post_comp {C : Type*} [Bicategory C]
    {P₀ P₁ P₂ Q₀ Q₁ Q₂ R₀ R₁ R₂ : C} {s₁ : P₀ ⟶ P₁} {s₂ : P₁ ⟶ P₂} {z w : P₀ ⟶ P₂}
    (Φ : z ⟶ w) (tens : s₁ ≫ s₂ ≅ w) {χ₀ : P₀ ⟶ Q₀} {χ₁ : P₁ ⟶ Q₁} {χ₂ : P₂ ⟶ Q₂}
    {kt₁ : Q₀ ⟶ Q₁} {kt₂ : Q₁ ⟶ Q₂} {ky : Q₀ ⟶ Q₂} {kc₀ : Q₀ ⟶ R₀} {kc₁ : Q₁ ⟶ R₁}
    {kc₂ : Q₂ ⟶ R₂} {ke₁ : R₀ ⟶ R₁} {ke₂ : R₁ ⟶ R₂} {ke : R₀ ⟶ R₂}
    (CK₁ : s₁ ≫ χ₁ ≅ χ₀ ≫ kt₁) (CK₂ : s₂ ≫ χ₂ ≅ χ₁ ≫ kt₂) (CK : z ≫ χ₂ ≅ χ₀ ≫ ky)
    (SP₁ : kt₁ ≫ kc₁ ≅ kc₀ ≫ ke₁) (SP₂ : kt₂ ≫ kc₂ ≅ kc₁ ≫ ke₂) (SP : ky ≫ kc₂ ≅ kc₀ ≫ ke)
    (mc : ke ≅ ke₁ ≫ ke₂) (ty : ky ⟶ kt₁ ≫ kt₂)
    (hC : CK.hom ≫ χ₀ ◁ ty = (Φ ≫ tens.inv) ▷ χ₂ ≫ (α_ _ _ _).hom ≫ s₁ ◁ CK₂.hom ≫
      (α_ _ _ _).inv ≫ CK₁.hom ▷ kt₂ ≫ (α_ _ _ _).hom)
    (hM : SP.hom = ty ▷ kc₂ ⊗≫ kt₁ ◁ SP₂.hom ⊗≫ SP₁.hom ▷ ke₂ ⊗≫ kc₀ ◁ mc.inv) :
    Φ ▷ (χ₂ ≫ kc₂) ≫ (whiskerRightIso tens.symm (χ₂ ≫ kc₂) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso s₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso CK₂ kc₂ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso χ₁ SP₂ ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso CK₁ kc₁ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso χ₀ SP₁ ≪≫ (α_ _ _ _).symm) ke₂ ≪≫ α_ _ _ _).hom =
    ((α_ _ _ _).symm ≪≫ whiskerRightIso CK kc₂ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso χ₀ SP ≪≫
      (α_ _ _ _).symm).hom ≫ (χ₀ ≫ kc₀) ◁ mc.hom := by
  symm
  calc _ = 𝟙 (z ≫ χ₂ ≫ kc₂) ⊗≫ CK.hom ▷ kc₂ ⊗≫ χ₀ ◁ SP.hom ⊗≫ (χ₀ ≫ kc₀) ◁ mc.hom ⊗≫
        𝟙 ((χ₀ ≫ kc₀) ≫ ke₁ ≫ ke₂) := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          Category.assoc]
        bicategory
    _ = 𝟙 (z ≫ χ₂ ≫ kc₂) ⊗≫ CK.hom ▷ kc₂ ⊗≫
        χ₀ ◁ (ty ▷ kc₂ ⊗≫ kt₁ ◁ SP₂.hom ⊗≫ SP₁.hom ▷ ke₂ ⊗≫ kc₀ ◁ mc.inv) ⊗≫
        (χ₀ ≫ kc₀) ◁ mc.hom ⊗≫ 𝟙 ((χ₀ ≫ kc₀) ≫ ke₁ ≫ ke₂) := by
        rw [hM]
    _ = 𝟙 (z ≫ χ₂ ≫ kc₂) ⊗≫ (CK.hom ≫ χ₀ ◁ ty) ▷ kc₂ ⊗≫ χ₀ ◁ kt₁ ◁ SP₂.hom ⊗≫
        χ₀ ◁ SP₁.hom ▷ ke₂ ⊗≫ (χ₀ ≫ kc₀) ◁ (mc.inv ≫ mc.hom) ⊗≫ 𝟙 ((χ₀ ≫ kc₀) ≫ ke₁ ≫ ke₂) := by
        bicategory
    _ = 𝟙 (z ≫ χ₂ ≫ kc₂) ⊗≫ (CK.hom ≫ χ₀ ◁ ty) ▷ kc₂ ⊗≫ χ₀ ◁ kt₁ ◁ SP₂.hom ⊗≫
        χ₀ ◁ SP₁.hom ▷ ke₂ ⊗≫ 𝟙 ((χ₀ ≫ kc₀) ≫ ke₁ ≫ ke₂) := by
        rw [Iso.inv_hom_id, whiskerLeft_id]
        bicategory
    _ = 𝟙 (z ≫ χ₂ ≫ kc₂) ⊗≫ ((Φ ≫ tens.inv) ▷ χ₂ ≫ (α_ _ _ _).hom ≫ s₁ ◁ CK₂.hom ≫
        (α_ _ _ _).inv ≫ CK₁.hom ▷ kt₂ ≫ (α_ _ _ _).hom) ▷ kc₂ ⊗≫
        χ₀ ◁ kt₁ ◁ SP₂.hom ⊗≫ χ₀ ◁ SP₁.hom ▷ ke₂ ⊗≫ 𝟙 ((χ₀ ≫ kc₀) ≫ ke₁ ≫ ke₂) := by
        rw [hC]
    _ = 𝟙 (z ≫ χ₂ ≫ kc₂) ⊗≫ Φ ▷ (χ₂ ≫ kc₂) ⊗≫ tens.inv ▷ (χ₂ ≫ kc₂) ⊗≫
        s₁ ◁ CK₂.hom ▷ kc₂ ⊗≫
        (CK₁.hom ▷ (kt₂ ≫ kc₂) ≫ (χ₀ ≫ kt₁) ◁ SP₂.hom) ⊗≫ χ₀ ◁ SP₁.hom ▷ ke₂ ⊗≫
        𝟙 ((χ₀ ≫ kc₀) ≫ ke₁ ≫ ke₂) := by
        bicategory
    _ = 𝟙 (z ≫ χ₂ ≫ kc₂) ⊗≫ Φ ▷ (χ₂ ≫ kc₂) ⊗≫ tens.inv ▷ (χ₂ ≫ kc₂) ⊗≫
        s₁ ◁ CK₂.hom ▷ kc₂ ⊗≫
        ((s₁ ≫ χ₁) ◁ SP₂.hom ≫ CK₁.hom ▷ (kc₁ ≫ ke₂)) ⊗≫ χ₀ ◁ SP₁.hom ▷ ke₂ ⊗≫
        𝟙 ((χ₀ ≫ kc₀) ≫ ke₁ ≫ ke₂) := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        bicategory

/-- `K.mapComp` is monoidal: `K(θ₁θ₂) ⇛ Kθ₁ ≫ Kθ₂`. -/
theorem aux3_post_comp {G G' G'' : MonoidalHomomorphismData U U'}
    (θ₁ : MonoidalTransformationData G G') (θ₂ : MonoidalTransformationData G' G'')
    (K : MonoidalHomomorphismData U' U'') :
    aux3_TC (postMTD (compMTD θ₁ θ₂) K) (compMTD (postMTD θ₁ K) (postMTD θ₂ K))
      (fun A => (K.toPseudofunctor.mapComp (θ₁.app A) (θ₂.app A)).hom) := by
  intro A B
  exact aux3_core_post_comp _ (tensorator S''.tensor _ _ _ _)
    (tensorComparisonNat K.χ.hom (θ₁.app A) (θ₁.app B))
    (tensorComparisonNat K.χ.hom (θ₂.app A) (θ₂.app B))
    (tensorComparisonNat K.χ.hom (θ₁.app A ≫ θ₂.app A) (θ₁.app B ≫ θ₂.app B))
    (K.mapSquare (θ₁.tensorMod A B)) (K.mapSquare (θ₂.tensorMod A B))
    (K.mapSquare (MonoidalTransformationData.compTensorMod θ₁ θ₂ A B))
    (K.mapComp (θ₁.app (S.tensorObj A B)) (θ₂.app (S.tensorObj A B)))
    (K.map₂ (tensorator S'.tensor _ _ _ _).inv ≫ (K.mapComp _ _).hom)
    (K.χ.hom.naturality_comp (θ₁.app A ×ₘ θ₁.app B) (θ₂.app A ×ₘ θ₂.app B))
    (aux3_map_compTM K.toPseudofunctor _ (θ₁.tensorMod A B) (θ₂.tensorMod A B))

/-- The pasting identity behind `aux3_pre_comp`, for arbitrary cells of a bicategory. -/
theorem aux3_core_pre_comp {C : Type*} [Bicategory C] {P₀ P₁ P₂ Q₀ Q₁ Q₂ R₀ R₁ R₂ : C}
    {x₁ : P₀ ⟶ P₁} {x₂ : P₁ ⟶ P₂} {y : P₀ ⟶ P₂} (tens : x₁ ≫ x₂ ≅ y)
    {c₀ : P₀ ⟶ Q₀} {c₁ : P₁ ⟶ Q₁} {c₂ : P₂ ⟶ Q₂} {a₁ : Q₀ ⟶ Q₁} {a₂ : Q₁ ⟶ Q₂}
    {e₀ : Q₀ ⟶ R₀} {e₁ : Q₁ ⟶ R₁} {e₂ : Q₂ ⟶ R₂} {b₁ : R₀ ⟶ R₁} {b₂ : R₁ ⟶ R₂}
    (P₁' : x₁ ≫ c₁ ≅ c₀ ≫ a₁) (P₂' : x₂ ≫ c₂ ≅ c₁ ≫ a₂) (N₁ : e₀ ≫ b₁ ≅ a₁ ≫ e₁)
    (N₂ : e₁ ≫ b₂ ≅ a₂ ≫ e₂) :
    (whiskerRightIso tens.symm (c₂ ≫ e₂) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso x₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso P₂' e₂ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso c₁ N₂.symm ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso P₁' e₁ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso c₀ N₁.symm ≪≫ (α_ _ _ _).symm) b₂ ≪≫ α_ _ _ _).hom =
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso tens.symm c₂ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso x₁ P₂' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso P₁' a₂ ≪≫ α_ _ _ _) e₂ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso c₀ (pasteNat N₁ N₂).symm ≪≫ (α_ _ _ _).symm).hom := by
  calc _ = tens.inv ▷ (c₂ ≫ e₂) ⊗≫ x₁ ◁ P₂'.hom ▷ e₂ ⊗≫
        ((x₁ ≫ c₁) ◁ N₂.inv ≫ P₁'.hom ▷ (e₁ ≫ b₂)) ⊗≫ c₀ ◁ N₁.inv ▷ b₂ ⊗≫ 𝟙 _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        bicategory
    _ = tens.inv ▷ (c₂ ≫ e₂) ⊗≫ x₁ ◁ P₂'.hom ▷ e₂ ⊗≫
        (P₁'.hom ▷ (a₂ ≫ e₂) ≫ (c₀ ≫ a₁) ◁ N₂.inv) ⊗≫ c₀ ◁ N₁.inv ▷ b₂ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
          whiskerLeftIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
          whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        bicategory

/-- The pre-whiskering of a composite is the composite of pre-whiskerings, monoidally. -/
theorem aux3_pre_comp (F : MonoidalHomomorphismData U U')
    {G G' G'' : MonoidalHomomorphismData U' U''}
    (θ₁ : MonoidalTransformationData G G') (θ₂ : MonoidalTransformationData G' G'') :
    aux3_TC (preMTD F (compMTD θ₁ θ₂)) (compMTD (preMTD F θ₁) (preMTD F θ₂))
      (fun A => 𝟙 (θ₁.app (F.obj A) ≫ θ₂.app (F.obj A))) := by
  intro A B
  dsimp only
  erw [tensor_map₂_prod_id, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  exact aux3_core_pre_comp (tensorator S''.tensor _ _ _ _) (θ₁.tensorMod (F.obj A) (F.obj B))
    (θ₂.tensorMod (F.obj A) (F.obj B)) (θ₁.naturality (F.χ.hom.app (A, B)))
    (θ₂.naturality (F.χ.hom.app (A, B)))

/-- The pasting identity behind `aux3_interchange`, for arbitrary cells of a bicategory. -/
theorem aux3_core_interchange {C : Type*} [Bicategory C]
    {X₀ X₁ Y₀ Y₁ Z₀ Z₁ W₀ W₁ V₀ V₁ V₀' V₁' : C}
    {u : X₀ ⟶ X₁} {s₁ : X₁ ⟶ Y₁} {s₀ : X₀ ⟶ Y₀} {u' : Y₀ ⟶ Y₁} {ys yt : X₀ ⟶ Y₁}
    (ts : u ≫ s₁ ≅ ys) (tt : s₀ ≫ u' ≅ yt) (Φ : ys ⟶ yt)
    {χ₀ : X₀ ⟶ Z₀} {χ₁ : X₁ ⟶ Z₁} {χ₀' : Y₀ ⟶ W₀} {χ₁' : Y₁ ⟶ W₁}
    {k₀ : Z₀ ⟶ V₀} {k₁ : Z₁ ⟶ V₁} {k₀' : W₀ ⟶ V₀'} {k₁' : W₁ ⟶ V₁'}
    {tZ₀ : Z₀ ⟶ W₀} {tZ₁ : Z₁ ⟶ W₁} {tV₀ : V₀ ⟶ V₀'} {tV₁ : V₁ ⟶ V₁'}
    {kt : Z₀ ⟶ Z₁} {kt' : W₀ ⟶ W₁} {kθ : V₀ ⟶ V₁} {kθ' : V₀' ⟶ V₁'}
    (P₁ : s₁ ≫ χ₁' ≅ χ₁ ≫ tZ₁) (P₀ : s₀ ≫ χ₀' ≅ χ₀ ≫ tZ₀)
    (CK : u ≫ χ₁ ≅ χ₀ ≫ kt) (CK' : u' ≫ χ₁' ≅ χ₀' ≫ kt')
    (NZ : kt ≫ tZ₁ ≅ tZ₀ ≫ kt') (N₁ : k₁ ≫ tV₁ ≅ tZ₁ ≫ k₁') (N₀ : k₀ ≫ tV₀ ≅ tZ₀ ≫ k₀')
    (Nθ : kθ ≫ tV₁ ≅ tV₀ ≫ kθ') (SK : kt ≫ k₁ ≅ k₀ ≫ kθ) (SK' : kt' ≫ k₁' ≅ k₀' ≫ kθ')
    (TN : u ≫ s₁ ≅ s₀ ≫ u') (hTN : TN.hom = ts.hom ≫ Φ ≫ tt.inv)
    (hT : u ◁ P₁.hom ≫ (pasteNat CK NZ).hom = (pasteNat TN CK').hom ≫ P₀.hom ▷ kt')
    (hS : SK.hom ▷ tV₁ ⊗≫ k₀ ◁ Nθ.hom = 𝟙 ((kt ≫ k₁) ≫ tV₁) ⊗≫ kt ◁ N₁.hom ⊗≫
      NZ.hom ▷ k₁' ⊗≫ tZ₀ ◁ SK'.hom ⊗≫ N₀.inv ▷ kθ' ⊗≫ 𝟙 (k₀ ≫ tV₀ ≫ kθ')) :
    Φ ▷ (χ₁' ≫ k₁') ≫ (whiskerRightIso tt.symm (χ₁' ≫ k₁') ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso s₀ ((α_ _ _ _).symm ≪≫ whiskerRightIso CK' k₁' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso χ₀' SK' ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso P₀ k₀' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso χ₀ N₀.symm ≪≫ (α_ _ _ _).symm) kθ' ≪≫ α_ _ _ _).hom =
    (whiskerRightIso ts.symm (χ₁' ≫ k₁') ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso u ((α_ _ _ _).symm ≪≫ whiskerRightIso P₁ k₁' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso χ₁ N₁.symm ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso CK k₁ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso χ₀ SK ≪≫ (α_ _ _ _).symm) tV₁ ≪≫ α_ _ _ _).hom ≫
      (χ₀ ≫ k₀) ◁ Nθ.hom := by
  symm
  calc _ = ts.inv ▷ (χ₁' ≫ k₁') ⊗≫ u ◁ P₁.hom ▷ k₁' ⊗≫ (u ≫ χ₁) ◁ N₁.inv ⊗≫
        CK.hom ▷ (k₁ ≫ tV₁) ⊗≫ χ₀ ◁ (SK.hom ▷ tV₁ ⊗≫ k₀ ◁ Nθ.hom) ⊗≫ 𝟙 _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        bicategory
    _ = ts.inv ▷ (χ₁' ≫ k₁') ⊗≫ u ◁ P₁.hom ▷ k₁' ⊗≫ (u ≫ χ₁) ◁ N₁.inv ⊗≫
        (CK.hom ▷ (k₁ ≫ tV₁) ≫ (χ₀ ≫ kt) ◁ N₁.hom) ⊗≫ χ₀ ◁ NZ.hom ▷ k₁' ⊗≫
        χ₀ ◁ tZ₀ ◁ SK'.hom ⊗≫ χ₀ ◁ N₀.inv ▷ kθ' ⊗≫ 𝟙 _ := by
        rw [hS]
        bicategory
    _ = ts.inv ▷ (χ₁' ≫ k₁') ⊗≫ u ◁ P₁.hom ▷ k₁' ⊗≫ (u ≫ χ₁) ◁ N₁.inv ⊗≫
        ((u ≫ χ₁) ◁ N₁.hom ≫ CK.hom ▷ (tZ₁ ≫ k₁')) ⊗≫ χ₀ ◁ NZ.hom ▷ k₁' ⊗≫
        χ₀ ◁ tZ₀ ◁ SK'.hom ⊗≫ χ₀ ◁ N₀.inv ▷ kθ' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = ts.inv ▷ (χ₁' ≫ k₁') ⊗≫ u ◁ P₁.hom ▷ k₁' ⊗≫ (u ≫ χ₁) ◁ (N₁.inv ≫ N₁.hom) ⊗≫
        CK.hom ▷ (tZ₁ ≫ k₁') ⊗≫ χ₀ ◁ NZ.hom ▷ k₁' ⊗≫
        χ₀ ◁ tZ₀ ◁ SK'.hom ⊗≫ χ₀ ◁ N₀.inv ▷ kθ' ⊗≫ 𝟙 _ := by
        bicategory
    _ = ts.inv ▷ (χ₁' ≫ k₁') ⊗≫ (u ◁ P₁.hom ≫ (pasteNat CK NZ).hom) ▷ k₁' ⊗≫
        χ₀ ◁ tZ₀ ◁ SK'.hom ⊗≫ χ₀ ◁ N₀.inv ▷ kθ' ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, whiskerLeft_id]
        simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
          whiskerLeftIso_hom, comp_whiskerRight]
        bicategory
    _ = ts.inv ▷ (χ₁' ≫ k₁') ⊗≫ ((pasteNat TN CK').hom ≫ P₀.hom ▷ kt') ▷ k₁' ⊗≫
        χ₀ ◁ tZ₀ ◁ SK'.hom ⊗≫ χ₀ ◁ N₀.inv ▷ kθ' ⊗≫ 𝟙 _ := by
        rw [hT]
    _ = ts.inv ▷ (χ₁' ≫ k₁') ⊗≫ TN.hom ▷ (χ₁' ≫ k₁') ⊗≫ s₀ ◁ CK'.hom ▷ k₁' ⊗≫
        (P₀.hom ▷ (kt' ≫ k₁') ≫ (χ₀ ≫ tZ₀) ◁ SK'.hom) ⊗≫ χ₀ ◁ N₀.inv ▷ kθ' ⊗≫ 𝟙 _ := by
        simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
          whiskerLeftIso_hom, comp_whiskerRight, Category.assoc]
        bicategory
    _ = ts.inv ▷ (χ₁' ≫ k₁') ⊗≫ TN.hom ▷ (χ₁' ≫ k₁') ⊗≫ s₀ ◁ CK'.hom ▷ k₁' ⊗≫
        ((s₀ ≫ χ₀') ◁ SK'.hom ≫ P₀.hom ▷ (k₀' ≫ kθ')) ⊗≫ χ₀ ◁ N₀.inv ▷ kθ' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = (ts.inv ≫ TN.hom) ▷ (χ₁' ≫ k₁') ⊗≫ s₀ ◁ CK'.hom ▷ k₁' ⊗≫
        (s₀ ≫ χ₀') ◁ SK'.hom ⊗≫ P₀.hom ▷ (k₀' ≫ kθ') ⊗≫ χ₀ ◁ N₀.inv ▷ kθ' ⊗≫ 𝟙 _ := by
        bicategory
    _ = (Φ ≫ tt.inv) ▷ (χ₁' ≫ k₁') ⊗≫ s₀ ◁ CK'.hom ▷ k₁' ⊗≫
        (s₀ ≫ χ₀') ◁ SK'.hom ⊗≫ P₀.hom ▷ (k₀' ≫ kθ') ⊗≫ χ₀ ◁ N₀.inv ▷ kθ' ⊗≫ 𝟙 _ := by
        rw [hTN, Iso.inv_hom_id_assoc]
    _ = _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        bicategory

/-- Naturality of a strong transformation `σ` at the square `F.mapSquare P`. -/
theorem aux3_nat_square {B C : Type*} [Bicategory B] [Bicategory C] {F G : B ⥤ᵖ C}
    (σ : Pseudofunctor.StrongTrans F G) {a b c d : B} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c}
    {q : c ⟶ d} (P : p ≫ x' ≅ x ≫ q) :
    (F.mapSquare P).hom ▷ σ.app d ⊗≫ F.map x ◁ (σ.naturality q).hom =
      𝟙 ((F.map p ≫ F.map x') ≫ σ.app d) ⊗≫ F.map p ◁ (σ.naturality x').hom ⊗≫
        (σ.naturality p).hom ▷ G.map x' ⊗≫ σ.app a ◁ (G.mapSquare P).hom ⊗≫
        (σ.naturality x).inv ▷ G.map q ⊗≫ 𝟙 (F.map x ≫ σ.app c ≫ G.map q) := by
  have hn := σ.naturality_naturality P.hom
  rw [Pseudofunctor.StrongTrans.naturality_comp_hom,
    Pseudofunctor.StrongTrans.naturality_comp_hom] at hn
  calc _ = (F.mapComp p x').inv ▷ σ.app d ⊗≫ F.map₂ P.hom ▷ σ.app d ⊗≫
        (F.mapComp x q).hom ▷ σ.app d ⊗≫ F.map x ◁ (σ.naturality q).hom ⊗≫
        ((σ.naturality x).hom ≫ (σ.naturality x).inv) ▷ G.map q ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight]
        simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
          PrelaxFunctor.map₂Iso_hom, comp_whiskerRight]
        bicategory
    _ = (F.mapComp p x').inv ▷ σ.app d ⊗≫ F.map₂ P.hom ▷ σ.app d ⊗≫
        (F.mapComp x q).hom ▷ σ.app d ⊗≫ F.map x ◁ (σ.naturality q).hom ⊗≫
        (σ.naturality x).hom ▷ G.map q ⊗≫
        σ.app a ◁ ((G.mapComp x q).inv ≫ (G.mapComp x q).hom) ⊗≫
        (σ.naturality x).inv ▷ G.map q ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, whiskerLeft_id]
        bicategory
    _ = (F.mapComp p x').inv ▷ σ.app d ⊗≫ (F.map₂ P.hom ▷ σ.app d ≫
        (F.mapComp x q).hom ▷ σ.app d ≫ (α_ _ _ _).hom ≫ F.map x ◁ (σ.naturality q).hom ≫
        (α_ _ _ _).inv ≫ (σ.naturality x).hom ▷ G.map q ≫ (α_ _ _ _).hom ≫
        σ.app a ◁ (G.mapComp x q).inv) ⊗≫ σ.app a ◁ (G.mapComp x q).hom ⊗≫
        (σ.naturality x).inv ▷ G.map q ⊗≫ 𝟙 _ := by
        bicategory
    _ = (F.mapComp p x').inv ▷ σ.app d ⊗≫ (((F.mapComp p x').hom ▷ σ.app d ≫
        (α_ _ _ _).hom ≫ F.map p ◁ (σ.naturality x').hom ≫ (α_ _ _ _).inv ≫
        (σ.naturality p).hom ▷ G.map x' ≫ (α_ _ _ _).hom ≫
        σ.app a ◁ (G.mapComp p x').inv) ≫ σ.app a ◁ G.map₂ P.hom) ⊗≫
        σ.app a ◁ (G.mapComp x q).hom ⊗≫ (σ.naturality x).inv ▷ G.map q ⊗≫ 𝟙 _ := by
        rw [hn]
    _ = ((F.mapComp p x').inv ≫ (F.mapComp p x').hom) ▷ σ.app d ⊗≫
        F.map p ◁ (σ.naturality x').hom ⊗≫ (σ.naturality p).hom ▷ G.map x' ⊗≫
        σ.app a ◁ ((G.mapComp p x').inv ≫ G.map₂ P.hom ≫ (G.mapComp x q).hom) ⊗≫
        (σ.naturality x).inv ▷ G.map q ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]
        simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
          PrelaxFunctor.map₂Iso_hom]

/-- The interchange cell `Kθ ≫ θ′H′ ⇛ θ′H ≫ K′θ` is monoidal. -/
theorem aux3_interchange {G G' : MonoidalHomomorphismData U U'}
    {K K' : MonoidalHomomorphismData U' U''}
    (θ : MonoidalTransformationData G G') (θ' : MonoidalTransformationData K K') :
    aux3_TC (compMTD (postMTD θ K) (preMTD G' θ')) (compMTD (preMTD G θ') (postMTD θ K'))
      (fun A => (θ'.naturality (θ.app A)).hom) := by
  intro A B
  exact aux3_core_interchange (tensorator S''.tensor _ _ _ _) (tensorator S''.tensor _ _ _ _)
    _ (θ'.tensorMod (G'.obj A) (G'.obj B)) (θ'.tensorMod (G.obj A) (G.obj B))
    (tensorComparisonNat K.χ.hom (θ.app A) (θ.app B))
    (tensorComparisonNat K'.χ.hom (θ.app A) (θ.app B))
    (θ'.naturality (S'.tensorHom (θ.app A) (θ.app B)))
    (θ'.naturality (G'.χ.hom.app (A, B))) (θ'.naturality (G.χ.hom.app (A, B)))
    (θ'.naturality (θ.app (S.tensorObj A B))) (K.mapSquare (θ.tensorMod A B))
    (K'.mapSquare (θ.tensorMod A B))
    (S''.tensorNat (θ'.naturality (θ.app A)) (θ'.naturality (θ.app B))) rfl
    (θ'.tensorMod_naturality (θ.app A) (θ.app B))
    (aux3_nat_square θ'.toStrongTrans (θ.tensorMod A B))

/-- Fig. 2.14 for `mapCompST` (the interchange cell is monoidal by `tensorMod_naturality` of
the second factor). -/
theorem law_mapComp_tensor_comm {H H' H'' : SymmetricMonoidalHomomorphismData Sm Sm'}
    {K K' K'' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    (θ₁ : SymmetricMonoidalTransformationData H H')
    (θ₂ : SymmetricMonoidalTransformationData H' H'')
    (θ₁' : SymmetricMonoidalTransformationData K K')
    (θ₂' : SymmetricMonoidalTransformationData K' K'') :
    TensorComm _ _ (mapCompST θ₁ θ₂ θ₁' θ₂').hom.as := by
  have h := aux3_TC_vcomp (aux3_TC_whiskerRight
    (preMTD H''.toMonoidalHomomorphismData
      (compMTD θ₁'.toMonoidalTransformationData θ₂'.toMonoidalTransformationData))
    (aux3_post_comp θ₁.toMonoidalTransformationData θ₂.toMonoidalTransformationData
      K.toMonoidalHomomorphismData))
    (aux3_TC_vcomp (aux3_TC_assoc _ _ _) (aux3_TC_vcomp (aux3_TC_whiskerLeft _
      (aux3_TC_whiskerLeft _ (aux3_pre_comp H''.toMonoidalHomomorphismData
        θ₁'.toMonoidalTransformationData θ₂'.toMonoidalTransformationData)))
    (aux3_TC_vcomp (aux3_TC_whiskerLeft _ (aux3_TC_assoc_inv _ _ _))
    (aux3_TC_vcomp (aux3_TC_whiskerLeft _ (aux3_TC_whiskerRight _
      (aux3_interchange θ₂.toMonoidalTransformationData θ₁'.toMonoidalTransformationData)))
    (aux3_TC_vcomp (aux3_TC_whiskerLeft _ (aux3_TC_assoc _ _ _))
      (aux3_TC_assoc_inv _ _ _))))))
  refine aux3_TC_congr (fun A => ?_) h
  erw [whiskerLeft_id, whiskerLeft_id, Category.id_comp, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, Category.assoc]
  rfl

/-- The unit-compatibility identity behind `mapCompST`, for an arbitrary pseudofunctor `K`,
strong transformations `σ`, `τ` and unit cells `e₁`, `e₂`, `f₁`, `f₂`. -/
theorem aux1_core_mapComp_unit {C D : Type*} [Bicategory C] [Bicategory D]
    {K K' K'' : C ⥤ᵖ D} (σ : K ⟶ K') (τ : K' ⟶ K'') {p q q' q'' : C} (iH : p ⟶ q)
    (a : q ⟶ q') (b : q' ⟶ q'') {iH' : p ⟶ q'} {iH'' : p ⟶ q''} (e₁ : iH ≫ a ≅ iH')
    (e₂ : iH' ≫ b ≅ iH'') {w : D} (k : w ⟶ K.obj p) {k' : w ⟶ K'.obj p}
    {k'' : w ⟶ K''.obj p} (f₁ : k ≫ σ.app p ≅ k') (f₂ : k' ≫ τ.app p ≅ k'') :
    (k ≫ K.map iH) ◁ (mcIso K a b (σ.naturality b) (τ.app q'')).hom ≫
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso ((α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso k ((K.mapComp iH a).symm ≪≫
            K.map₂Iso e₁)) (σ.app q') ≪≫
          (α_ _ _ _ ≪≫ whiskerLeftIso k (σ.naturality iH') ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso f₁ (K'.map iH'))) (K'.map b ≫ τ.app q'') ≪≫
        ((α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso k' ((K'.mapComp iH' b).symm ≪≫
            K'.map₂Iso e₂)) (τ.app q'') ≪≫
          (α_ _ _ _ ≪≫ whiskerLeftIso k' (τ.naturality iH'') ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso f₂ (K''.map iH'')))).hom =
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso k ((K.mapComp iH (a ≫ b)).symm ≪≫
          K.map₂Iso ((α_ _ _ _).symm ≪≫ whiskerRightIso e₁ b ≪≫ e₂)))
          (σ.app q'' ≫ τ.app q'') ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso k ((α_ _ _ _).symm ≪≫
          whiskerRightIso (σ.naturality iH'') (τ.app q'') ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (σ.app p) (τ.naturality iH'') ≪≫ (α_ _ _ _).symm) ≪≫
          (α_ k (σ.app p ≫ τ.app p) (K''.map iH'')).symm ≪≫
          whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso f₁ (τ.app p) ≪≫ f₂)
            (K''.map iH''))).hom := by
  have hassoc : K.map₂ (α_ iH a b).inv = (K.mapComp iH (a ≫ b)).hom ≫
      K.map iH ◁ (K.mapComp a b).hom ≫ (α_ _ _ _).inv ≫ (K.mapComp iH a).inv ▷ K.map b ≫
      (K.mapComp (iH ≫ a) b).inv := by
    rw [← cancel_mono (K.map₂ (α_ iH a b).hom), ← K.map₂_comp, Iso.inv_hom_id, K.map₂_id,
      K.map₂_associator]
    simp
  have hE : (K.mapComp iH (a ≫ b)).inv ≫ K.map₂ ((α_ iH a b).inv ≫ e₁.hom ▷ b ≫ e₂.hom) =
      K.map iH ◁ (K.mapComp a b).hom ≫ (α_ _ _ _).inv ≫ (K.mapComp iH a).inv ▷ K.map b ≫
        K.map₂ e₁.hom ▷ K.map b ≫ (K.mapComp iH' b).inv ≫ K.map₂ e₂.hom := by
    rw [K.map₂_comp, K.map₂_comp, hassoc, K.map₂_whisker_right]
    simp
  have hN : ((K.mapComp iH' b).inv ≫ K.map₂ e₂.hom) ▷ σ.app q'' ≫ (σ.naturality iH'').hom =
      (α_ _ _ _).hom ≫ K.map iH' ◁ (σ.naturality b).hom ≫ (α_ _ _ _).inv ≫
        (σ.naturality iH').hom ▷ K'.map b ≫ (α_ _ _ _).hom ≫
        σ.app p ◁ ((K'.mapComp iH' b).inv ≫ K'.map₂ e₂.hom) := by
    rw [comp_whiskerRight, Category.assoc, σ.naturality_naturality e₂.hom,
      σ.naturality_comp_hom iH' b]
    simp
  calc _ = (k ≫ K.map iH) ◁ (K.mapComp a b).hom ▷ (σ.app q'' ≫ τ.app q'') ⊗≫
        k ◁ ((K.map iH ≫ K.map a) ◁ ((σ.naturality b).hom ▷ τ.app q'') ≫
          ((K.mapComp iH a).inv ≫ K.map₂ e₁.hom) ▷ ((σ.app q' ≫ K'.map b) ≫ τ.app q'')) ⊗≫
        k ◁ (σ.naturality iH').hom ▷ K'.map b ▷ τ.app q'' ⊗≫
        (f₁.hom ▷ ((K'.map iH' ≫ K'.map b) ≫ τ.app q'') ≫
          k' ◁ (((K'.mapComp iH' b).inv ≫ K'.map₂ e₂.hom) ▷ τ.app q'' ≫
            (τ.naturality iH'').hom)) ⊗≫ f₂.hom ▷ K''.map iH'' := by
        simp only [mcIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          PrelaxFunctor.map₂Iso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        bicategory
    _ = (k ≫ K.map iH) ◁ (K.mapComp a b).hom ▷ (σ.app q'' ≫ τ.app q'') ⊗≫
        k ◁ (((K.mapComp iH a).inv ≫ K.map₂ e₁.hom) ▷ ((K.map b ≫ σ.app q'') ≫ τ.app q'') ≫
          K.map iH' ◁ ((σ.naturality b).hom ▷ τ.app q'')) ⊗≫
        k ◁ (σ.naturality iH').hom ▷ K'.map b ▷ τ.app q'' ⊗≫
        ((k ≫ σ.app p) ◁ (((K'.mapComp iH' b).inv ≫ K'.map₂ e₂.hom) ▷ τ.app q'' ≫
            (τ.naturality iH'').hom) ≫ f₁.hom ▷ (τ.app p ≫ K''.map iH'')) ⊗≫
        f₂.hom ▷ K''.map iH'' := by
        rw [whisker_exchange ((K.mapComp iH a).inv ≫ K.map₂ e₁.hom)
          ((σ.naturality b).hom ▷ τ.app q''), ← whisker_exchange f₁.hom
          (((K'.mapComp iH' b).inv ≫ K'.map₂ e₂.hom) ▷ τ.app q'' ≫ (τ.naturality iH'').hom)]
    _ = (k ≫ K.map iH) ◁ (K.mapComp a b).hom ▷ (σ.app q'' ≫ τ.app q'') ⊗≫
        k ◁ ((K.mapComp iH a).inv ≫ K.map₂ e₁.hom) ▷ K.map b ▷ σ.app q'' ▷ τ.app q'' ⊗≫
        k ◁ ((((K.mapComp iH' b).inv ≫ K.map₂ e₂.hom) ▷ σ.app q'' ≫
          (σ.naturality iH'').hom) ▷ τ.app q'') ⊗≫
        k ◁ σ.app p ◁ (τ.naturality iH'').hom ⊗≫ f₁.hom ▷ τ.app p ▷ K''.map iH'' ⊗≫
        f₂.hom ▷ K''.map iH'' := by
        rw [hN]
        bicategory
    _ = _ := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          PrelaxFunctor.map₂Iso_hom]
        rw [hE]
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        bicategory

/-- Fig. 2.15 for `mapCompST`. -/
theorem law_mapComp_unit_comm {H H' H'' : SymmetricMonoidalHomomorphismData Sm Sm'}
    {K K' K'' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    (θ₁ : SymmetricMonoidalTransformationData H H')
    (θ₂ : SymmetricMonoidalTransformationData H' H'')
    (θ₁' : SymmetricMonoidalTransformationData K K')
    (θ₂' : SymmetricMonoidalTransformationData K' K'') :
    UnitComm _ _ (mapCompST θ₁ θ₂ θ₁' θ₂').hom.as := by
  exact aux1_core_mapComp_unit θ₁'.toStrongTrans θ₂'.toStrongTrans H.ι.hom (θ₁.app U.unit)
    (θ₂.app U.unit) θ₁.unitMod θ₂.unitMod K.ι.hom θ₁'.unitMod θ₂'.unitMod

variable (Sm Sm' Sm'') in
/-- The product SymBicat(M, M′) × SymBicat(M′, M″), the source of the composition
pseudofunctor. -/
abbrev Src : Type _ :=
  SymmetricMonoidalHomomorphismData Sm Sm' × SymmetricMonoidalHomomorphismData Sm' Sm''

/-- The composition on objects: `(H, K) ↦ KH` (Def. 2.12). -/
abbrev compObj (p : Src Sm Sm' Sm'') : SymmetricMonoidalHomomorphismData Sm Sm'' :=
  SymBicatComp.compositeData p.1 p.2

/-- The composition on 1-cells: `(θ, θ′) ↦ Kθ ≫ θ′H′`. -/
abbrev compMap {p q : Src Sm Sm' Sm''} (f : p ⟶ q) : compObj p ⟶ compObj q :=
  hcompSMTD f.1 f.2

/-- The composition on 2-cells: the horizontal composite of the whiskered modifications. -/
abbrev compMap₂ {p q : Src Sm Sm' Sm''} {f g : p ⟶ q} (η : f ⟶ g) : compMap f ⟶ compMap g :=
  hcompMod η.1 η.2

/-- The unit cell `F(1_{(H,K)}) ≅ 1_{KH}`. -/
def compMapId (p : Src Sm Sm' Sm'') : compMap (𝟙 p) ≅ 𝟙 (compObj p) :=
  isoOfSTIso (mapIdST p.1 p.2) (law_mapId_tensor_comm p.1 p.2) (law_mapId_unit_comm p.1 p.2)

/-- The composition cell `F(f ≫ g) ≅ F f ≫ F g`. -/
def compMapComp {p q r : Src Sm Sm' Sm''} (f : p ⟶ q) (g : q ⟶ r) :
    compMap (f ≫ g) ≅ compMap f ≫ compMap g :=
  isoOfSTIso (mapCompST f.1 g.1 f.2 g.2) (law_mapComp_tensor_comm f.1 g.1 f.2 g.2)
    (law_mapComp_unit_comm f.1 g.1 f.2 g.2)

/-- `map₂` preserves identities. -/
theorem law_map₂_id {p q : Src Sm Sm' Sm''} (f : p ⟶ q) :
    compMap₂ (𝟙 f) = 𝟙 (compMap f) := by
  refine mod_ext fun A => ?_
  exact core_hcomp_id p.2.toPseudofunctor _ _

/-- `map₂` preserves vertical composites. -/
theorem law_map₂_comp {p q : Src Sm Sm' Sm''} {f g h : p ⟶ q} (η : f ⟶ g) (θ : g ⟶ h) :
    compMap₂ (@CategoryStruct.comp (p ⟶ q) (Bicategory.homCategory p q).toCategoryStruct
      f g h η θ) = compMap₂ η ≫ compMap₂ θ := by
  refine mod_ext fun A => ?_
  exact core_hcomp_comp p.2.toPseudofunctor (η.1.app A) (θ.1.app A) (η.2.app _) (θ.2.app _)

/-- Compatibility of `compMapComp` with left whiskering. -/
theorem law_map₂_whisker_left {p q r : Src Sm Sm' Sm''} (f : p ⟶ q) {g h : q ⟶ r}
    (η : g ⟶ h) :
    compMap₂ (f ◁ η) = (compMapComp f g).hom ≫ compMap f ◁ compMap₂ η ≫
      (compMapComp f h).inv := by
  refine mod_ext fun A => ?_
  exact core_whisker_left p.2.toPseudofunctor (f.1.app A) (η.1.app A) _ (η.2.app _)
    (f.2.naturality _) (f.2.naturality _) (f.2.naturality_naturality _)

/-- Compatibility of `compMapComp` with right whiskering. -/
theorem law_map₂_whisker_right {p q r : Src Sm Sm' Sm''} {f g : p ⟶ q} (η : f ⟶ g)
    (h : q ⟶ r) :
    compMap₂ (η ▷ h) = (compMapComp f h).hom ≫ compMap₂ η ▷ compMap h ≫
      (compMapComp g h).inv := by
  refine mod_ext fun A => ?_
  exact core_whisker_right p.2.toPseudofunctor (η.1.app A) (h.1.app A) (η.2.app _)
    (η.2.app _) _ _ (f.2.naturality _) (g.2.naturality _) (η.2.naturality _)

/-- Compatibility of `compMapComp` with the associator. -/
theorem law_map₂_associator {p q r s : Src Sm Sm' Sm''} (f : p ⟶ q) (g : q ⟶ r)
    (h : r ⟶ s) :
    compMap₂ (α_ f g h).hom = (compMapComp (f ≫ g) h).hom ≫ (compMapComp f g).hom ▷ compMap h ≫
      (α_ (compMap f) (compMap g) (compMap h)).hom ≫ compMap f ◁ (compMapComp g h).inv ≫
      (compMapComp f (g ≫ h)).inv := by
  refine mod_ext fun A => ?_
  exact core_conj _ _ _ _ _ _ _ (core_associator f.2.toStrongTrans g.2.toStrongTrans
    h.2.toStrongTrans (f.1.app A) (g.1.app A) (h.1.app A))

/-- Compatibility of `compMapComp`, `compMapId` with the left unitor. -/
theorem law_map₂_left_unitor {p q : Src Sm Sm' Sm''} (f : p ⟶ q) :
    compMap₂ (λ_ f).hom = (compMapComp (𝟙 p) f).hom ≫ (compMapId p).hom ▷ compMap f ≫
      (λ_ (compMap f)).hom := by
  refine mod_ext fun A => ?_
  exact core_left_unitor p.2.toPseudofunctor (f.1.app A) _

/-- Compatibility of `compMapComp`, `compMapId` with the right unitor. -/
theorem law_map₂_right_unitor {p q : Src Sm Sm' Sm''} (f : p ⟶ q) :
    compMap₂ (ρ_ f).hom = (compMapComp f (𝟙 q)).hom ≫ compMap f ◁ (compMapId q).hom ≫
      (ρ_ (compMap f)).hom := by
  refine mod_ext fun A => ?_
  exact core_right_unitor f.2.toStrongTrans (f.1.app A)

variable (Sm Sm' Sm'') in
/-- The composition pseudofunctor SymBicat(M, M′) × SymBicat(M′, M″) ⥤ᵖ SymBicat(M, M″). -/
def compPseudofunctor : Src Sm Sm' Sm'' ⥤ᵖ SymmetricMonoidalHomomorphismData Sm Sm'' where
  obj := compObj
  map := compMap
  map₂ := compMap₂
  map₂_id := law_map₂_id
  map₂_comp := law_map₂_comp
  mapId := compMapId
  mapComp := compMapComp
  map₂_whisker_left := law_map₂_whisker_left
  map₂_whisker_right := law_map₂_whisker_right
  map₂_associator := law_map₂_associator
  map₂_left_unitor := law_map₂_left_unitor
  map₂_right_unitor := law_map₂_right_unitor

end Pseudofunctor

end SymBicatTri
