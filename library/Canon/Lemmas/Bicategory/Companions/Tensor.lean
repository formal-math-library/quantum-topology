/-
Companion systems with a tensor product.
-/
import Canon.Lemmas.Bicategory.Companions.Coherence
import Canon.Lemmas.Bicategory.Companions.Squares

/-!
# Companions and a tensor product

A tensor product on a bicategory with companions is compatible with them when tight morphisms and
cores have tensor products and the companion of a tensor product is the tensor product of the
companions, coherently.  Then the tensor products of marked 1-morphisms are marked, tensor
products and the comparisons of the tensor pseudofunctor are canonical, and tensor products of
squares are squares.

## Main definitions

* `CategoryTheory.Bicategory.TensorCompanions B`: the data.
-/

universe t s w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- A companion system with a compatible tensor product. -/
structure TensorCompanions (B : Type u) [Bicategory.{w, v} B] extends Companions.{t, s} B where
  /-- The tensor product. -/
  tensor : B × B ⥤ᵖ B
  /-- The tensor product of tight morphisms. -/
  sumTight {a a' b b' : B} :
    Tight a a' → Tight b b' → Tight (tensor.obj (a, b)) (tensor.obj (a', b'))
  sumTight_refl (a b : B) : sumTight (refl a) (refl b) = refl (tensor.obj (a, b))
  sumTight_trans {a a' a'' b b' b'' : B} (φ : Tight a a') (φ' : Tight a' a'') (ψ : Tight b b')
    (ψ' : Tight b' b'') :
    sumTight (trans φ φ') (trans ψ ψ') = trans (sumTight φ ψ) (sumTight φ' ψ')
  /-- The companion of a tensor product is the tensor product of the companions. -/
  sumIso {a a' b b' : B} (φ : Tight a a') (ψ : Tight b b') :
    tensor.map (companion φ ×ₘ companion ψ) ≅ companion (sumTight φ ψ)
  sumIso_id (a b : B) :
    (tensor.mapId (a, b)).hom ≫ (unitIso (tensor.obj (a, b))).hom =
      tensor.map₂ ((unitIso a).hom ×ₘ (unitIso b).hom) ≫ (sumIso (refl a) (refl b)).hom ≫
        eqToHom (congrArg companion (sumTight_refl a b))
  sumIso_comp {a a' a'' b b' b'' : B} (φ : Tight a a') (φ' : Tight a' a'') (ψ : Tight b b')
    (ψ' : Tight b' b'') :
    (tensor.mapComp (companion φ ×ₘ companion ψ) (companion φ' ×ₘ companion ψ')).hom ≫
        (sumIso φ ψ).hom ▷ tensor.map (companion φ' ×ₘ companion ψ') ≫
        companion (sumTight φ ψ) ◁ (sumIso φ' ψ').hom ≫
        (compIso (sumTight φ ψ) (sumTight φ' ψ')).hom =
      tensor.map₂ ((compIso φ φ').hom ×ₘ (compIso ψ ψ').hom) ≫
        (sumIso (trans φ φ') (trans ψ ψ')).hom ≫
        eqToHom (congrArg companion (sumTight_trans φ φ' ψ ψ'))
  /-- The tensor product of cores. -/
  sumCore {a b a' b' c d c' d' : B} {f : a ⟶ b} {f' : a' ⟶ b'} {g : c ⟶ d} {g' : c' ⟶ d'} :
    Core f f' → Core g g' → Core (tensor.map (f ×ₘ g)) (tensor.map (f' ×ₘ g'))
  isOver_sumCore {a b a' b' c d c' d' : B} {f : a ⟶ b} {f' : a' ⟶ b'} {g : c ⟶ d}
    {g' : c' ⟶ d'} {φ : Tight a a'} {ψ : Tight b b'} {φ' : Tight c c'} {ψ' : Tight d d'}
    {p : Core f f'} {q : Core g g'} : IsOver φ ψ p → IsOver φ' ψ' q →
      IsOver (sumTight φ φ') (sumTight ψ ψ') (sumCore p q)
  cell_sumCore {a b a' b' c d c' d' : B} {f : a ⟶ b} {f' : a' ⟶ b'} {g : c ⟶ d}
    {g' : c' ⟶ d'} {φ : Tight a a'} {ψ : Tight b b'} {φ' : Tight c c'} {ψ' : Tight d d'}
    {p : Core f f'} {q : Core g g'} (hp : IsOver φ ψ p) (hq : IsOver φ' ψ' q) :
    tensor.map (f ×ₘ g) ◁ (sumIso ψ ψ').hom ≫
        (cell (sumTight φ φ') (sumTight ψ ψ') (sumCore p q) (isOver_sumCore hp hq)).hom =
      (tensorator tensor f (companion ψ) g (companion ψ')).hom ≫
        tensor.map₂ ((cell φ ψ p hp).hom ×ₘ (cell φ' ψ' q hq).hom) ≫
        (tensorator tensor (companion φ) f' (companion φ') g').inv ≫
        (sumIso φ φ').hom ▷ tensor.map (f' ×ₘ g')

/-- A pseudofunctor carries commuting squares of 2-morphisms to commuting squares. -/
theorem mapComp_naturality {P : Type*} [Bicategory P] {B : Type u} [Bicategory.{w, v} B]
    (F : P ⥤ᵖ B) {a b a' b' : P} {f : a ⟶ b} {g : a' ⟶ b'} {x y : a ⟶ a'} {x' y' : b ⟶ b'}
    (n : f ≫ x' ⟶ x ≫ g) (i : x ⟶ y) (i' : x' ⟶ y') (c : f ≫ y' ⟶ y ≫ g)
    (e : n ≫ i ▷ g = f ◁ i' ≫ c) :
    (F.mapComp f x').inv ≫ F.map₂ n ≫ (F.mapComp x g).hom ≫ F.map₂ i ▷ F.map g =
      F.map f ◁ F.map₂ i' ≫ (F.mapComp f y').inv ≫ F.map₂ c ≫ (F.mapComp y g).hom := by
  have h := congrArg F.map₂ e
  simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right] at h
  rw [← cancel_mono (F.mapComp y g).inv, ← cancel_epi (F.mapComp f x').hom]
  simpa using h

/-- A pseudofunctor carries a globular square to a square between images of identities. -/
theorem mapId_naturality {P : Type*} [Bicategory P] {B : Type u} [Bicategory.{w, v} B]
    (F : P ⥤ᵖ B) {a b : P} {f g : a ⟶ b} (e : f ⟶ g) :
    F.map f ◁ (F.mapId b).hom ≫ (ρ_ (F.map f)).hom ≫ F.map₂ e ≫ (λ_ (F.map g)).inv =
      ((F.mapComp f (𝟙 b)).inv ≫ F.map₂ ((ρ_ f).hom ≫ e ≫ (λ_ g).inv) ≫
        (F.mapComp (𝟙 a) g).hom) ≫ (F.mapId a).hom ▷ F.map g := by
  have h : F.map₂ (λ_ g).inv ≫ (F.mapComp (𝟙 a) g).hom ≫ (F.mapId a).hom ▷ F.map g =
      (λ_ (F.map g)).inv := by
    rw [← cancel_epi (F.map₂ (λ_ g).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id,
      F.map₂_left_unitor]
    simp
  simp [F.map₂_right_unitor, h]

namespace TensorCompanions

variable {B : Type u} [Bicategory.{w, v} B] (K : TensorCompanions.{t, s} B) {a a' a'' b b' b'' : B}

/-- A tensor product of marked 1-morphisms is marked by the tensor product. -/
instance markedTensor (f : a ⟶ a') (g : b ⟶ b') [mf : K.toCompanions.Marked f]
    [mg : K.toCompanions.Marked g] : K.toCompanions.Marked (K.tensor.map (f ×ₘ g)) :=
  ⟨K.sumTight mf.tight mg.tight,
    K.tensor.map₂Iso (Iso.prod mf.iso mg.iso) ≪≫ K.sumIso mf.tight mg.tight⟩

/-- The marking of a tensor product. -/
theorem iso_tensor (f : a ⟶ a') (g : b ⟶ b') [mf : K.toCompanions.Marked f]
    [mg : K.toCompanions.Marked g] :
    (Companions.Marked.iso (K := K.toCompanions) (f := K.tensor.map (f ×ₘ g))).hom =
      K.tensor.map₂ (mf.iso.hom ×ₘ mg.iso.hom) ≫ (K.sumIso mf.tight mg.tight).hom :=
  rfl

/-- A tensor product of canonical 2-morphisms is canonical. -/
instance isCanonical_map₂ {f f' : a ⟶ a'} {g g' : b ⟶ b'} [mf : K.toCompanions.Marked f]
    [mf' : K.toCompanions.Marked f'] [mg : K.toCompanions.Marked g]
    [mg' : K.toCompanions.Marked g'] (η : f ⟶ f') (θ : g ⟶ g')
    [hη : K.toCompanions.IsCanonical η] [hθ : K.toCompanions.IsCanonical θ] :
    K.toCompanions.IsCanonical
      (K.tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ)) := by
  obtain ⟨u, hη⟩ := hη.out
  obtain ⟨u', hθ⟩ := hθ.out
  refine ⟨⟨congrArg₂ K.sumTight u u', ?_⟩⟩
  rw [iso_tensor, iso_tensor, ← PrelaxFunctor.map₂_comp_assoc, prod_comp, hη, hθ, Category.assoc]
  obtain ⟨tf', jf'⟩ := mf'
  obtain ⟨tg', jg'⟩ := mg'
  dsimp only at u u' ⊢
  subst u u'
  simp

/-- A tensor product of canonical isomorphisms is canonical. -/
instance isCanonical_map₂Iso {f f' : a ⟶ a'} {g g' : b ⟶ b'} [K.toCompanions.Marked f]
    [K.toCompanions.Marked f'] [K.toCompanions.Marked g] [K.toCompanions.Marked g'] (e : f ≅ f')
    (e' : g ≅ g') [K.toCompanions.IsCanonical e.hom] [K.toCompanions.IsCanonical e'.hom] :
    K.toCompanions.IsCanonical
      (K.tensor.map₂Iso (Iso.prod e e' : (f ×ₘ g : (a, b) ⟶ (a', b')) ≅ f' ×ₘ g')).hom :=
  isCanonical_map₂ K e.hom e'.hom

/-- The comparison of an identity with the tensor product of identities is canonical. -/
instance isCanonical_mapId (a b : B) :
    @Companions.IsCanonical _ _ K.toCompanions _ _ (K.tensor.map (𝟙 a ×ₘ 𝟙 b))
      (𝟙 (K.tensor.obj (a, b))) _ _ (K.tensor.mapId (a, b)).hom := by
  refine ⟨⟨K.sumTight_refl a b, ?_⟩⟩
  rw [iso_tensor, Category.assoc]
  exact K.sumIso_id a b

/-- The comparison of a composite of tensor products is canonical. -/
instance isCanonical_mapComp (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'')
    [mf : K.toCompanions.Marked f] [mf' : K.toCompanions.Marked f']
    [mg : K.toCompanions.Marked g] [mg' : K.toCompanions.Marked g'] :
    @Companions.IsCanonical _ _ K.toCompanions _ _ (K.tensor.map ((f ≫ f') ×ₘ (g ≫ g')))
      (K.tensor.map (f ×ₘ g) ≫ K.tensor.map (f' ×ₘ g')) _ _
      (K.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom := by
  refine ⟨⟨K.sumTight_trans _ _ _ _, ?_⟩⟩
  have key : K.tensor.map₂
      ((mf.iso.hom ▷ f' ≫ K.companion mf.tight ◁ mf'.iso.hom) ×ₘ
        (mg.iso.hom ▷ g' ≫ K.companion mg.tight ◁ mg'.iso.hom)) =
      (K.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom ≫
        K.tensor.map₂ (mf.iso.hom ×ₘ mg.iso.hom) ▷ K.tensor.map (f' ×ₘ g') ≫
        K.tensor.map (K.companion mf.tight ×ₘ K.companion mg.tight) ◁
          K.tensor.map₂ (mf'.iso.hom ×ₘ mg'.iso.hom) ≫
        (K.tensor.mapComp (K.companion mf.tight ×ₘ K.companion mg.tight)
          (K.companion mf'.tight ×ₘ K.companion mg'.tight)).inv := by
    rw [show ((mf.iso.hom ▷ f' ≫ K.companion mf.tight ◁ mf'.iso.hom) ×ₘ
        (mg.iso.hom ▷ g' ≫ K.companion mg.tight ◁ mg'.iso.hom)) =
      (show (f ×ₘ g : (a, b) ⟶ (a', b')) ⟶
          (K.companion mf.tight ×ₘ K.companion mg.tight) from mf.iso.hom ×ₘ mg.iso.hom) ▷
          (f' ×ₘ g' : (a', b') ⟶ (a'', b'')) ≫
        (K.companion mf.tight ×ₘ K.companion mg.tight : (a, b) ⟶ (a', b')) ◁
          (show (f' ×ₘ g' : (a', b') ⟶ (a'', b'')) ⟶
            (K.companion mf'.tight ×ₘ K.companion mg'.tight) from mf'.iso.hom ×ₘ mg'.iso.hom)
      from rfl]
    rw [PrelaxFunctor.map₂_comp, K.tensor.map₂_whisker_right, K.tensor.map₂_whisker_left]
    simp
  rw [Companions.iso_comp, iso_tensor]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, iso_tensor,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc]
  calc _ = ((K.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom ≫
        K.tensor.map₂ (mf.iso.hom ×ₘ mg.iso.hom) ▷ K.tensor.map (f' ×ₘ g') ≫
        K.tensor.map (K.companion mf.tight ×ₘ K.companion mg.tight) ◁
          K.tensor.map₂ (mf'.iso.hom ×ₘ mg'.iso.hom) ≫
        (K.tensor.mapComp (K.companion mf.tight ×ₘ K.companion mg.tight)
          (K.companion mf'.tight ×ₘ K.companion mg'.tight)).inv) ≫
        ((K.tensor.mapComp (K.companion mf.tight ×ₘ K.companion mg.tight)
          (K.companion mf'.tight ×ₘ K.companion mg'.tight)).hom ≫
        (K.sumIso mf.tight mg.tight).hom ▷
          K.tensor.map (K.companion mf'.tight ×ₘ K.companion mg'.tight) ≫
        K.companion (K.sumTight mf.tight mg.tight) ◁ (K.sumIso mf'.tight mg'.tight).hom ≫
        (K.compIso (K.sumTight mf.tight mg.tight) (K.sumTight mf'.tight mg'.tight)).hom) := by simp; rfl
    _ = _ := by
      rw [← key, K.sumIso_comp]
      simp only [← Category.assoc, ← PrelaxFunctor.map₂_comp, prod_comp]
      simp [Companions.iso_comp]
      rfl

/-- The tensorator of marked 1-morphisms is canonical. -/
instance isCanonical_tensorator (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'')
    [K.toCompanions.Marked f] [K.toCompanions.Marked f'] [K.toCompanions.Marked g]
    [K.toCompanions.Marked g'] :
    K.toCompanions.IsCanonical (tensorator K.tensor f f' g g').hom :=
  @Companions.isCanonical_inv _ _ K.toCompanions _ _ (K.tensor.map ((f ≫ f') ×ₘ (g ≫ g')))
    (K.tensor.map (f ×ₘ g) ≫ K.tensor.map (f' ×ₘ g')) _ _
    (K.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')) (isCanonical_mapComp K f f' g g')

/-- Tensor products of squares are squares on the tensor products of their cores. -/
theorem isSquare_tensor {c c' d d' : B} {f : a ⟶ b} {f' : a' ⟶ b'} {g : c ⟶ d} {g' : c' ⟶ d'}
    {x : a ⟶ a'} {x' : b ⟶ b'} {y : c ⟶ c'} {y' : d ⟶ d'} {mx : K.toCompanions.Marked x}
    {mx' : K.toCompanions.Marked x'} {my : K.toCompanions.Marked y}
    {my' : K.toCompanions.Marked y'}
    {σ : f ≫ x' ≅ x ≫ f'} {τ : g ≫ y' ≅ y ≫ g'} {p : K.Core f f'} {q : K.Core g g'}
    (hσ : K.toCompanions.IsSquare σ p) (hτ : K.toCompanions.IsSquare τ q) :
    K.toCompanions.IsSquare
      (tensorator K.tensor f x' g y' ≪≫
        K.tensor.map₂Iso (Iso.prod σ τ : ((f ≫ x') ×ₘ (g ≫ y') : (a, c) ⟶ (b', d')) ≅
          (x ≫ f') ×ₘ (y ≫ g')) ≪≫ (tensorator K.tensor x f' y g').symm)
      (K.sumCore p q) := by
  obtain ⟨o₁, e₁⟩ := hσ
  obtain ⟨o₂, e₂⟩ := hτ
  refine ⟨K.isOver_sumCore o₁ o₂, ?_⟩
  have key := mapComp_naturality K.tensor (f := f ×ₘ g) (g := f' ×ₘ g') (x := x ×ₘ y)
    (x' := x' ×ₘ y') (σ.hom ×ₘ τ.hom) (_ ×ₘ _) (_ ×ₘ _) (_ ×ₘ _) (Prod.ext e₁ e₂)
  simp only [iso_tensor, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
    tensorator, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv]
  erw [reassoc_of% key, K.cell_sumCore o₁ o₂]
  simp [tensorator]

/-- Tensor products of globular squares are globular squares. -/
theorem isTwoCell_tensor {c d : B} {f f' : a ⟶ b} {g g' : c ⟶ d} {e : f ≅ f'} {e' : g ≅ g'}
    {p : K.Core f f'} {q : K.Core g g'} (hp : K.toCompanions.IsTwoCell e p)
    (hq : K.toCompanions.IsTwoCell e' q) :
    K.toCompanions.IsTwoCell
      (K.tensor.map₂Iso (Iso.prod e e' : (f ×ₘ g : (a, c) ⟶ (b, d)) ≅ f' ×ₘ g'))
      (K.sumCore p q) := by
  refine (isSquare_tensor K hp hq).transport (K.tensor.mapId (a, c)) (K.tensor.mapId (b, d)) ?_
  exact mapId_naturality K.tensor (e.hom ×ₘ e'.hom : (f ×ₘ g : (a, c) ⟶ (b, d)) ⟶ f' ×ₘ g')

end TensorCompanions

end CategoryTheory.Bicategory
