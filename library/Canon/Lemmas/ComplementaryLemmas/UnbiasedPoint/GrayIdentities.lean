/-
Identities in a Gray monoid.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.ComplementaryLemmas.UnbiasedPoint.Identities
import Canon.Lemmas.ComplementaryLemmas.UnbiasedSemistrict.Basic

/-!
# Identities in a Gray monoid

In a symmetric monoidal bicategory on a Gray monoid the tensor product of cells that are identities
is an identity, and so are all constraint cells at such 1-cells.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.UnbiasedPoint

/-- The monoidal part of the symmetric monoidal bicategory `N` is a Gray monoid. -/
class IsGray (N : SymMonBicat.{w, v, u}) [Bicategory.Strict N.carrier] : Prop where
  /-- It is a Gray monoid. -/
  out : IsGrayMonoid N.monoidal.toTensorAssociator N.monoidal.pentagonator N.monoidal.twoUnitors

variable {N : SymMonBicat.{w, v, u}} [Bicategory.Strict N.carrier] [hN : IsGray N]
  {a b c d a' b' c' d' : N.carrier}

instance (f : a ⟶ b) (g : c ⟶ d) [hf : IsId₁ f] [hg : IsId₁ g] :
    IsId₁ (N.monoidal.tensorHom f g) := by
  obtain ⟨rfl, rfl⟩ := hf.out
  obtain ⟨rfl, rfl⟩ := hg.out
  have h : N.monoidal.tensorHom (𝟙 a) (𝟙 c) = 𝟙 (N.monoidal.tensorObj a c) := by
    obtain ⟨e, -⟩ := hN.out.isCubical.1 (a, c)
    exact e
  exact ⟨rfl, h⟩

instance {f f' : a ⟶ b} {g g' : c ⟶ d} (η : f ⟶ f') (θ : g ⟶ g') [hη : IsId₂ η] [hθ : IsId₂ θ] :
    IsId₂ (N.monoidal.tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ)) :=
  ⟨exists_map₂_eqToHom _ (exists_prod_eqToHom hη.out hθ.out)⟩

instance {f f' : a ⟶ b} {g g' : c ⟶ d} (e : f ≅ f') (e' : g ≅ g') [IsId₂ e.hom] [IsId₂ e'.hom] :
    IsId₂ (N.monoidal.tensorHomIso e e').hom :=
  inferInstanceAs (IsId₂ (N.monoidal.tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g')
    (e.hom ×ₘ e'.hom)))

instance (a b : N.carrier) :
    IsId₂ (N.monoidal.tensor.mapId (a, b)).hom := by
  obtain ⟨e, he⟩ := hN.out.isCubical.1 (a, b)
  exact ⟨e, congrArg Iso.hom he⟩

instance (a b : N.carrier) :
    IsId₂ (N.monoidal.tensorIdIso a b).hom :=
  inferInstanceAs (IsId₂ (N.monoidal.tensor.mapId (a, b)).hom)

instance (f : a ⟶ b) (f' : b ⟶ c) (g : a' ⟶ b') (g' : b' ⟶ c') [hf : IsId₁ f'] [hg : IsId₁ g'] :
    IsId₂ (N.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom := by
  obtain ⟨rfl, rfl⟩ := hf.out
  obtain ⟨rfl, rfl⟩ := hg.out
  obtain ⟨e, he⟩ := hN.out.isCubical.2.1 f g (𝟙 b')
  exact ⟨e, congrArg Iso.hom he⟩

instance (f : a ⟶ b) (f' : b ⟶ c) (g : a' ⟶ b') (g' : b' ⟶ c') [IsId₁ f'] [IsId₁ g'] :
    IsId₂ (tensorator N.monoidal.tensor f f' g g').hom :=
  inferInstanceAs (IsId₂ (N.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).inv)

instance {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} (σ : u ≫ x' ≅ x ≫ u')
    (τ : v ≫ y' ≅ y ≫ v') [IsId₂ σ.hom] [IsId₂ τ.hom] [IsId₁ x'] [IsId₁ y'] [IsId₁ u'] [IsId₁ v'] :
    IsId₂ (N.monoidal.tensorNat σ τ).hom := by
  unfold TensorAssociator.tensorNat; infer_instance

instance (a b c : N.carrier) : IsId₁ (N.monoidal.assocApp a b c) :=
  ⟨_, hN.out.assocApp a b c⟩

instance (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    IsId₂ (N.monoidal.assocNat f g h).hom := by
  obtain ⟨e, he⟩ := hN.out.assocNat f g h
  exact ⟨e, congrArg Iso.hom he⟩

instance (a : N.carrier) : IsId₁ (N.monoidal.tensorUnit.lApp a) :=
  ⟨_, hN.out.lApp a⟩

instance (a : N.carrier) : IsId₁ (N.monoidal.tensorUnit.rApp a) :=
  ⟨_, hN.out.rApp a⟩

instance (f : a ⟶ b) : IsId₂ (N.monoidal.tensorUnit.lNat f).hom := by
  obtain ⟨e, he⟩ := hN.out.lNat f
  exact ⟨e, congrArg Iso.hom he⟩

instance (f : a ⟶ b) : IsId₂ (N.monoidal.tensorUnit.rNat f).hom := by
  obtain ⟨e, he⟩ := hN.out.rNat f
  exact ⟨e, congrArg Iso.hom he⟩

/-- The naturality cells of the braiding at identities are identities. -/
instance (f : a ⟶ b) (g : c ⟶ d) [hf : IsId₁ f] [hg : IsId₁ g] :
    IsId₂ (N.symmetric.braiding.bNat f g).hom := by
  obtain ⟨rfl, rfl⟩ := hf.out
  obtain ⟨rfl, rfl⟩ := hg.out
  have h := N.symmetric.braiding.hom.naturality_id (a, c)
  have h₀ : IsId₂ (N.monoidal.tensor.mapId (c, a)).hom := inferInstance
  have h' : IsId₂ (((Bicategory.Prod.swap N.carrier
      N.carrier).toPseudofunctor.comp
        N.monoidal.tensor).mapId (a, c)).hom :=
    ⟨exists_comp_eqToHom (exists_map₂_eqToHom _ ⟨rfl, rfl⟩) h₀.out⟩
  have h₁ : IsId₂ (N.symmetric.braiding.hom.naturality (𝟙 (a, c))).hom := by
    refine IsId₂.of_comp (hθ := ⟨exists_whiskerLeft_eqToHom _ h'.out⟩) _ _ ?_
    rw [h]
    infer_instance
  exact h₁

/-- The tensor product of identities is an identity. -/
instance isId_tensorPowHom : ∀ {n : ℕ} {x y : Fin n → N.carrier} (f : ∀ i, x i ⟶ y i)
    [∀ i, IsId₁ (f i)], IsId₁ (tensorPowHom N.monoidal.toTensorAssociator
      N.monoidal.tensorUnit f)
  | 0, _, _, _, _ => inferInstanceAs (IsId₁ (𝟙 _))
  | n + 1, _, _, f, _ => by
    have := isId_tensorPowHom fun i : Fin n => f i.succ
    exact inferInstanceAs (IsId₁ (N.monoidal.tensorHom (f 0) (tensorPowHom
      N.monoidal.toTensorAssociator N.monoidal.tensorUnit
        fun i => f i.succ)))

end ComplementaryLemmas.UnbiasedPoint
