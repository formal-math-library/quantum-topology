/-
Monoidal transformations descend along biequivalences.
-/
import Canon.Lemmas.Bicategory.DescendTransformation
import Canon.Lemmas.Bicategory.WhiskeredTransformation
import Canon.Lemmas.FurtherNotions.DeloopingExtension.UnitCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.AdjointNaturality
import Canon.TensorCat.Suspension.CompositeHomomorphism

/-!
# Monoidal transformations descend along biequivalences

Let `P : A → M` be a monoidal homomorphism that is a biequivalence and surjective on objects, and
let `G` and `G'` be monoidal homomorphisms out of `M`. A monoidal transformation between the
composites of `P` with `G` and `G'` is, up to an invertible monoidal modification, the restriction
along `P` of one from `G` to `G'`.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalTransformation.restrict`: the restriction along `P`.

## Main results

* `CategoryTheory.Bicategory.MonoidalTransformationData.mbta1_of_preMTD` and its analogues: the
  restriction reflects the axioms of a monoidal transformation.
* `CategoryTheory.Bicategory.MonoidalTransformation.exists_restrict`: the descent.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory

/-- If a cube pasted with a commuting one commutes, so does the cube. -/
theorem SquareComm.of_pasteNat_cube {C : Type*} [Bicategory C]
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : C}
    {a : a₀ ⟶ a₁} {r : a₁ ⟶ a₂} {l : a₀ ⟶ c₀} {n : c₀ ⟶ a₂} {r₂ : a₂ ⟶ b₀}
    {l₂ : c₀ ⟶ d₀} {n₂ : d₀ ⟶ b₀}
    {a' : b₁ ⟶ b₂} {r' : b₂ ⟶ c₁} {l' : b₁ ⟶ c₂} {n' : c₂ ⟶ c₁} {r₂' : c₁ ⟶ d₁}
    {l₂' : c₂ ⟶ d₂} {n₂' : d₂ ⟶ d₁}
    {m : a₀ ⟶ b₁} {m₁ : a₁ ⟶ b₂} {m₂ : a₂ ⟶ c₁} {m₃ : c₀ ⟶ c₂} {k : b₀ ⟶ d₁} {k₂ : d₀ ⟶ d₂}
    {A : m ≫ a' ≅ a ≫ m₁} {R₁ : m₁ ≫ r' ≅ r ≫ m₂} {L₁ : m ≫ l' ≅ l ≫ m₃}
    {N₁ : m₃ ≫ n' ≅ n ≫ m₂} {R₂ : m₂ ≫ r₂' ≅ r₂ ≫ k} {L₂ : m₃ ≫ l₂' ≅ l₂ ≫ k₂}
    {N₂ : k₂ ≫ n₂' ≅ n₂ ≫ k} {w₁ : a ≫ r ≅ l ≫ n} {w₁' : a' ≫ r' ≅ l' ≫ n'}
    {w₂ : n ≫ r₂ ≅ l₂ ≫ n₂} {w₂' : n' ≫ r₂' ≅ l₂' ≫ n₂'}
    (hr : IsEquivalence r₂')
    (h : SquareComm (pasteNat A (pasteNat R₁ R₂)) (pasteNat (pasteNat L₁ L₂) N₂)
      (pasteNat w₁ w₂).hom (pasteNat w₁' w₂').hom)
    (h₂ : SquareComm (pasteNat N₁ R₂) (pasteNat L₂ N₂) w₂.hom w₂'.hom) :
    SquareComm (pasteNat A R₁) (pasteNat L₁ N₁) w₁.hom w₁'.hom := by
  obtain ⟨s, ⟨i⟩, -⟩ := hr
  have h₃ := SquareComm.of_comp_left (σ := (α_ _ _ _).symm) (σ' := (α_ _ _ _).symm)
    (SquareComm.associator_inv A R₁ R₂) h
  have h₄ : SquareComm (pasteNat (pasteNat L₁ N₁) R₂) (pasteNat (pasteNat L₁ L₂) N₂)
      (α_ _ _ _ ≪≫ whiskerLeftIso l w₂ ≪≫ (α_ _ _ _).symm).hom
      (α_ _ _ _ ≪≫ whiskerLeftIso l' w₂' ≪≫ (α_ _ _ _).symm).hom :=
    (SquareComm.associator_hom _ _ _).comp <| (h₂.whiskerLeft _).comp
      (SquareComm.associator_inv _ _ _)
  exact SquareComm.of_whiskerRight R₂ i.symm (SquareComm.of_comp_right h₄ h₃)

section Modification

/-- A transformation in each of two variables. -/
def pairTrans {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {F F' : B ⥤ᵖ C} (η : F ⟶ F') : F.prod F ⟶ F'.prod F' where
  app X := η.app X.1 ×ₘ η.app X.2
  naturality f := Iso.prod (η.naturality f.1) (η.naturality f.2)
  naturality_naturality ω := Prod.ext (η.naturality_naturality ω.1) (η.naturality_naturality ω.2)
  naturality_id X := Prod.ext (η.naturality_id X.1) (η.naturality_id X.2)
  naturality_comp f g := Prod.ext (η.naturality_comp f.1 g.1) (η.naturality_comp f.2 g.2)

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- Let `P` be surjective on objects and essentially surjective on 1-cells. Invertible 2-cells
between the components of two transformations at the values of `P` that commute with the
1-cells in the image of `P` are part of an invertible modification. -/
theorem exists_isoFamily_of_surjective (P : A ⥤ᵖ B) (hP : Function.Surjective P.obj)
    [∀ a a' : A, (P.mapFunctor a a').EssSurj] {F F' : B ⥤ᵖ C} {θ θ' : F ⟶ F'}
    (e : ∀ a, θ.app (P.obj a) ≅ θ'.app (P.obj a))
    (he : ∀ {a a' : A} (f : a ⟶ a'),
      SquareComm (θ.naturality (P.map f)) (θ'.naturality (P.map f)) (e a).hom (e a').hom) :
    ∃ m : ∀ b, θ.app b ≅ θ'.app b,
      (∀ {b b' : B} (f : b ⟶ b'), SquareComm (θ.naturality f) (θ'.naturality f) (m b).hom
        (m b').hom) ∧ ∀ a, m (P.obj a) = e a := by
  have h (b : B) : ∃ m : θ.app b ≅ θ'.app b, ∀ (a : A) (x : P.obj a ⟶ b),
      SquareComm (θ.naturality x) (θ'.naturality x) (e a).hom m.hom := by
    obtain ⟨a, rfl⟩ := hP b
    exact ⟨e a, fun a' x => Pseudofunctor.StrongTrans.commutes_of_retract
      (Retract.ofIso ((P.mapFunctor a' a).objObjPreimageIso x).symm) (he _)⟩
  choose m hm using h
  have hm' (a : A) : m (P.obj a) = e a := by
    refine Iso.ext (eq_of_whiskerLeft (z := F.map (𝟙 (P.obj a))) (r := 𝟙 _)
      (λ_ _ ≪≫ F.mapId _) ?_)
    exact (cancel_mono _).1 ((hm _ a (𝟙 _)).trans
      (Pseudofunctor.StrongTrans.commutes_id (e a).hom).symm)
  refine ⟨m, fun {b b'} f => ?_, hm'⟩
  obtain ⟨a, rfl⟩ := hP b
  rw [hm']
  exact hm b' a f

end Modification

/-- The tensor cell of a restriction, over plain cells. -/
theorem core_restrictedCell {C : Type*} [Bicategory C] {p p' x x' y y' : C} {t t' : p ⟶ p'}
    {c' : p' ⟶ x'} {g' : x' ⟶ y'} {c : p ⟶ x} {g : x ⟶ y} {n n' : y ⟶ y'} {n₀ : x ⟶ x'}
    (T : t ≅ t') (Θ : t' ≫ c' ≫ g' ≅ (c ≫ g) ≫ n') (m : n ≅ n') (N : g ≫ n ≅ n₀ ≫ g') :
    T.hom ▷ (c' ≫ g') ≫ Θ.hom =
      ((α_ t c' g').inv ≫ ((α_ _ _ _).hom ≫ T.hom ▷ (c' ≫ g') ≫ Θ.hom ≫ (c ≫ g) ◁ m.inv ≫
        (α_ _ _ _).hom ≫ c ◁ N.hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).hom ≫ c ◁ N.inv ≫
          (α_ _ _ _).inv) ≫ (c ≫ g) ◁ m.hom := by
  simp [-comp_whiskerLeft, -whiskerRight_comp]

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

namespace MonoidalTransformationData

variable {SA : TensorAssociator A} {SM : TensorAssociator M} {SD : TensorAssociator D}
  {UA : TensorUnit SA} {UM : TensorUnit SM} {UD : TensorUnit SD}

section Reflect

variable (P : MonoidalHomomorphismData UA UM) {G G' : MonoidalHomomorphismData UM UD}
  (σ : MonoidalTransformationData G G')

/-- A transformation satisfies (MBTA1) if its restriction along a homomorphism that is surjective on
objects does. -/
theorem mbta1_of_preMTD (hP : Function.Surjective P.obj) (h : (SymBicatTri.preMTD P σ).MBTA1) :
    σ.MBTA1 := by
  rw [mbta1_iff_assocCube] at h ⊢
  intro a b c
  obtain ⟨a, rfl⟩ := hP a
  obtain ⟨b, rfl⟩ := hP b
  obtain ⟨c, rfl⟩ := hP c
  have hχ (a b : A) : IsEquivalence (P.χApp a b) := isEquivalence_app P.χ (a, b)
  refine SquareComm.of_pasteNat_cube ?_ ((h a b c).congr_cube
    (eR := (P.compEndRight G a b c).symm) (eR' := (P.compEndRight G' a b c).symm)
    (eL := (P.compEndLeft G a b c).symm) (eL' := (P.compEndLeft G' a b c).symm)
    (SquareComm.inv _ _ (σ.pre_faceRight P a b c)) (SquareComm.inv _ _ (σ.pre_faceLeft P a b c))
    (SquareComm.inv _ _ (P.compωSquare G a b c)) (SquareComm.inv _ _ (P.compωSquare G' a b c)))
    (σ.toStrongTrans.naturality_cube (P.ωSquare a b c))
  exact SymBicatGeneral.isEquivalence_pseudofunctor_map _
    ((SymBicatGeneral.isEquivalence_tensorHom SM (IsEquivalence.id _) (hχ b c)).comp (hχ a _))

/-- A transformation satisfies (MBTA2) if its restriction along a homomorphism that is surjective on
objects does. -/
theorem mbta2_of_preMTD (hP : Function.Surjective P.obj) (h : (SymBicatTri.preMTD P σ).MBTA2) :
    σ.MBTA2 := by
  rw [mbta2_iff_leftUnitCube] at h ⊢
  intro a
  obtain ⟨a, rfl⟩ := hP a
  refine SquareComm.of_pasteNat_cube ?_ ((h a).congr_cube
    (eR := (P.idEndIso G a).symm) (eR' := (P.idEndIso G' a).symm)
    (eL := (P.unitEndLeft G a).symm) (eL' := (P.unitEndLeft G' a).symm)
    (SquareComm.inv _ _ ((SquareComm.leftUnitor_hom _).comp (σ.naturality_symm_mapId _)))
    (SquareComm.inv _ _ (σ.pre_faceUnitLeft P a))
    (SquareComm.inv _ _ (P.compγSquare G a)) (SquareComm.inv _ _ (P.compγSquare G' a)))
    (σ.toStrongTrans.naturality_cube (P.γSquare a))
  exact SymBicatGeneral.isEquivalence_pseudofunctor_map _ (IsEquivalence.id _)

/-- A transformation satisfies (MBTA3) if its restriction along a homomorphism that is surjective on
objects does. -/
theorem mbta3_of_preMTD (hP : Function.Surjective P.obj) (h : (SymBicatTri.preMTD P σ).MBTA3) :
    σ.MBTA3 := by
  rw [mbta3_iff_rightUnitCube] at h ⊢
  intro a
  obtain ⟨a, rfl⟩ := hP a
  refine SquareComm.of_pasteNat_cube ?_ ((h a).congr_cube
    (eR := (P.idEndIso G a).symm) (eR' := (P.idEndIso G' a).symm)
    (eL := (P.unitEndRight G a).symm) (eL' := (P.unitEndRight G' a).symm)
    (SquareComm.inv _ _ ((SquareComm.leftUnitor_hom _).comp (σ.naturality_symm_mapId _)))
    (SquareComm.inv _ _ (σ.pre_faceUnitRight P a))
    (SquareComm.inv _ _ (P.compδEndSquare G a)) (SquareComm.inv _ _ (P.compδEndSquare G' a)))
    (σ.toStrongTrans.naturality_cube (P.δEndSquare a))
  exact SymBicatGeneral.isEquivalence_pseudofunctor_map _ (IsEquivalence.id _)

end Reflect

variable {P : MonoidalHomomorphismData UA UM} {G G' : MonoidalHomomorphismData UM UD}
  (θ : MonoidalTransformationData (SymBicatComp.compMonoidal P G) (SymBicatComp.compMonoidal P G'))
  {η : G.toPseudofunctor ⟶ G'.toPseudofunctor} (m : ∀ a, η.app (P.obj a) ≅ θ.app a)

/-- The comparison with the tensor of a transformation `η` whose components at the values of `P` are
those of `θ`, followed by the comparison of `P`. -/
def restrictedCell (a b : A) :
    (SD.tensorHom (η.app (P.obj a)) (η.app (P.obj b)) ≫ G'.χApp (P.obj a) (P.obj b)) ≫
        G'.map (P.χApp a b) ≅
      (G.χApp (P.obj a) (P.obj b) ≫ η.app (SM.tensorObj (P.obj a) (P.obj b))) ≫
        G'.map (P.χApp a b) :=
  α_ _ _ _ ≪≫ whiskerRightIso (SD.tensorHomIso (m a) (m b)) _ ≪≫ θ.tensorMod a b ≪≫
    whiskerLeftIso _ (m (SA.tensorObj a b)).symm ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (η.naturality (P.χApp a b)) ≪≫ (α_ _ _ _).symm

variable (hm : ∀ {a a' : A} (f : a ⟶ a'),
  SquareComm (η.naturality (P.map f)) (θ.naturality f) (m a).hom (m a').hom)

include hm in
/-- The comparison with the tensor is natural. -/
theorem restrictedCell_squareComm {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b') :
    SquareComm
      (pasteNat (pasteNat (SD.tensorNat (η.naturality (P.map f)) (η.naturality (P.map g)))
          (tensorComparisonNat G'.χ.hom (P.map f) (P.map g)))
        (G'.mapSquare (tensorComparisonNat P.χ.hom f g)))
      (pasteNat (pasteNat (tensorComparisonNat G.χ.hom (P.map f) (P.map g))
          (η.naturality (SM.tensorHom (P.map f) (P.map g))))
        (G'.mapSquare (tensorComparisonNat P.χ.hom f g)))
      (restrictedCell θ m a b).hom (restrictedCell θ m a' b').hom := by
  have h₁ := (SD.tensorNat_squareComm (hm f) (hm g)).whiskerRight
    (tensorComparisonNat (SymBicatComp.compMonoidal P G').χ.hom f g)
  have h₂ := θ.tensorMod_naturality f g
  have h₃ := (SquareComm.inv _ _ (hm (SA.tensorHom f g))).whiskerLeft
    (tensorComparisonNat (SymBicatComp.compMonoidal P G).χ.hom f g)
  have h₄ := (η.naturality_squareComm (tensorComparisonNat P.χ.hom f g)).whiskerLeft
    (tensorComparisonNat G.χ.hom (P.map f) (P.map g))
  exact (SquareComm.associator_hom _ _ _).comp <| h₁.comp <| SquareComm.comp h₂ <| h₃.comp <|
    (SquareComm.associator_hom _ _ _).comp <| h₄.comp (SquareComm.associator_inv _ _ _)

include hm in
/-- The transformation `η` has natural comparisons with the tensor that restrict to those of `θ`. -/
theorem exists_tensorMod_of_comp (hP : Function.Surjective P.obj)
    [∀ a a' : A, (P.toPseudofunctor.mapFunctor a a').EssSurj] :
    ∃ q : ∀ x y, TensorModCell G.χ.hom G'.χ.hom η x y, TensorModNatural η q ∧
      ∀ a b, whiskerRightIso (q (P.obj a) (P.obj b)) (G'.map (P.χApp a b)) =
        restrictedCell θ m a b := by
  have hχ (a b : A) : IsEquivalence (G'.map (P.χApp a b)) :=
    SymBicatGeneral.isEquivalence_pseudofunctor_map _ (isEquivalence_app P.χ (a, b))
  choose q hq using fun a b => (hχ a b).exists_whiskerRight (restrictedCell θ m a b)
  have : ∀ x y : A × A, ((P.toPseudofunctor.prod P.toPseudofunctor).mapFunctor x y).EssSurj :=
    fun x y => ⟨fun f => ⟨(P.toPseudofunctor.mapFunctor x.1 y.1).objPreimage f.1 ×ₘ
      (P.toPseudofunctor.mapFunctor x.2 y.2).objPreimage f.2, ⟨Iso.prod
      ((P.toPseudofunctor.mapFunctor x.1 y.1).objObjPreimageIso f.1)
      ((P.toPseudofunctor.mapFunctor x.2 y.2).objObjPreimageIso f.2)⟩⟩⟩
  obtain ⟨r, hr, hr'⟩ := exists_isoFamily_of_surjective
    (P.toPseudofunctor.prod P.toPseudofunctor)
    (fun x => ⟨((hP x.1).choose, (hP x.2).choose),
      Prod.ext (hP x.1).choose_spec (hP x.2).choose_spec⟩)
    (θ := Pseudofunctor.StrongTrans.postWhisker (pairTrans η) SD.tensor ≫ G'.χ.hom)
    (θ' := G.χ.hom ≫ Pseudofunctor.StrongTrans.preWhisker SM.tensor η)
    (fun a => q a.1 a.2) fun {a a'} f => by
      obtain ⟨r, ⟨i⟩, -⟩ := hχ a'.1 a'.2
      refine SquareComm.of_whiskerRight
        (G'.mapSquare (tensorComparisonNat P.χ.hom f.1 f.2)) i.symm ?_
      have h := restrictedCell_squareComm θ m hm f.1 f.2
      rw [← hq, ← hq] at h
      exact h
  exact ⟨fun x y => r (x, y), fun f g => hr (f ×ₘ g), fun a b =>
    (congrArg (whiskerRightIso · _) (hr' (a, b))).trans (hq a b)⟩

/-- Let `P` be a biequivalence that is surjective on objects. Monoidal transformation data between
composites with `P` that satisfy the axioms are the restriction of data that satisfy them. -/
theorem exists_preMTD_iso (hP : Function.Surjective P.obj)
    (hP' : P.toPseudofunctor.IsBiequivalence) (hθ : θ.IsMonoidalTransformation) :
    ∃ (σ : MonoidalTransformationData G G')
      (e : SymBicatGeneral.STIso (SymBicatTri.preMTD P σ) θ),
      SymBicatGeneral.TensorComm (SymBicatTri.preMTD P σ) θ e.hom.as ∧
      SymBicatGeneral.UnitComm (SymBicatTri.preMTD P σ) θ e.hom.as ∧
      σ.IsMonoidalTransformation ∧
      ((∀ a, IsEquivalence (θ.app a)) → ∀ b, IsEquivalence (σ.app b)) := by
  obtain ⟨η, m, hm, hη⟩ := Pseudofunctor.exists_strongTrans_of_comp P.toPseudofunctor hP'
    (F := G.toPseudofunctor) (G := G'.toPseudofunctor) θ.toStrongTrans
  have := hP'.2
  obtain ⟨q, hq, hq'⟩ := exists_tensorMod_of_comp θ m hm hP
  have hι : IsEquivalence (G'.map P.ι.hom) :=
    SymBicatGeneral.isEquivalence_pseudofunctor_map _ ⟨P.ι.inv, ⟨P.ι.unit⟩, ⟨P.ι.counit⟩⟩
  obtain ⟨u, hu⟩ := hι.exists_whiskerRight (f := G.ι.hom ≫ η.app UM.unit) (g := G'.ι.hom)
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (η.naturality P.ι.hom).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerLeftIso _ (m UA.unit) ≪≫ θ.unitMod)
  let σ : MonoidalTransformationData G G' := ⟨η, q, hq, u⟩
  let e : SymBicatGeneral.STIso (SymBicatTri.preMTD P σ) θ :=
    Pseudofunctor.StrongTrans.isoMk m fun f => hm f
  have ht : SymBicatGeneral.TensorComm (SymBicatTri.preMTD P σ) θ e.hom.as := by
    intro a b
    have h : ((SymBicatTri.preMTD P σ).tensorMod a b).hom =
        (α_ _ _ _).inv ≫ (restrictedCell θ m a b).hom ≫ (α_ _ _ _).hom ≫
          G.χApp (P.obj a) (P.obj b) ◁ (η.naturality (P.χApp a b)).inv ≫ (α_ _ _ _).inv := by
      rw [← hq']
      rfl
    rw [h]
    exact core_restrictedCell (SD.tensorHomIso (m a) (m b)) (θ.tensorMod a b)
      (m (SA.tensorObj a b)) (η.naturality (P.χApp a b))
  have hu' : SymBicatGeneral.UnitComm (SymBicatTri.preMTD P σ) θ e.hom.as := by
    have h : ((SymBicatTri.preMTD P σ).unitMod).hom = (α_ _ _ _).hom ≫
        G.ι.hom ◁ (η.naturality P.ι.hom).hom ≫ (α_ _ _ _).inv ≫
          u.hom ▷ G'.map P.ι.hom := rfl
    unfold SymBicatGeneral.UnitComm
    rw [h, ← whiskerRightIso_hom, hu]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.inv_hom_id_assoc,
      whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]
    rfl
  have h : (SymBicatTri.preMTD P σ).IsMonoidalTransformation :=
    SymBicatGeneral.STIso.isMonoidalTransformation e.symm
      (SymBicatGeneral.law_inv_tensor_comm e ht) (SymBicatGeneral.law_inv_unit_comm e hu') hθ
  exact ⟨σ, e, ht, hu', ⟨σ.mbta1_of_preMTD P hP h.mbta1, σ.mbta2_of_preMTD P hP h.mbta2,
    σ.mbta3_of_preMTD P hP h.mbta3⟩, hη⟩

end MonoidalTransformationData

namespace MonoidalTransformation

variable {MA : MonoidalBicategory A} {MM : MonoidalBicategory M} {MD : MonoidalBicategory D}
  {P : MonoidalHomomorphism MA MM} {G G' : MonoidalHomomorphism MM MD}

/-- The restriction of a monoidal transformation along a monoidal homomorphism. -/
def restrict (P : MonoidalHomomorphism MA MM) (σ : MonoidalTransformation G G') :
    MonoidalTransformation (FurtherNotions.compHomomorphism P G) (FurtherNotions.compHomomorphism P G') :=
  .ofData (SymBicatTri.preMTD P.toMonoidalHomomorphismData σ.toMonoidalTransformationData)
    ⟨MonoidalTransformationData.preMTD_mbta1 _ _ σ.mbta1,
      MonoidalTransformationData.preMTD_mbta2 _ _ σ.mbta2,
      MonoidalTransformationData.preMTD_mbta3 _ _ σ.mbta3⟩

/-- **Descent of monoidal transformations.** Let `P` be a monoidal biequivalence that is surjective
on objects. A monoidal transformation between the composites of `P` with `G` and with `G'` is
isomorphic to the restriction of a monoidal transformation from `G` to `G'`, and the latter has
equivalences as components if the former does. -/
theorem exists_restrict (hP : Function.Surjective P.obj) (hP' : P.toPseudofunctor.IsBiequivalence)
    (θ : MonoidalTransformation (FurtherNotions.compHomomorphism P G)
      (FurtherNotions.compHomomorphism P G')) :
    ∃ (σ : MonoidalTransformation G G')
      (e : SymBicatGeneral.STIso (σ.restrict P).toMonoidalTransformationData
        θ.toMonoidalTransformationData),
      SymBicatGeneral.TensorComm _ _ e.hom.as ∧ SymBicatGeneral.UnitComm _ _ e.hom.as ∧
      ((∀ a, IsEquivalence (θ.app a)) → ∀ b, IsEquivalence (σ.app b)) := by
  obtain ⟨σ, e, ht, hu, hσ, h⟩ := MonoidalTransformationData.exists_preMTD_iso
    (P := P.toMonoidalHomomorphismData) (G := G.toMonoidalHomomorphismData)
    (G' := G'.toMonoidalHomomorphismData) θ.toMonoidalTransformationData hP hP'
    θ.isMonoidalTransformation
  exact ⟨.ofData σ hσ, e, ht, hu, h⟩

end MonoidalTransformation

end CategoryTheory.Bicategory
