/-
Symmetric monoidal homomorphism data read as unbundled homomorphism data.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Data
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Homomorphism
import Canon.Lemmas.Bicategory.PrintedUnitAxiom

/-!
# Homomorphisms of symmetric monoidal bicategories as unbundled data

Homomorphism data between bundled symmetric monoidal bicategories give homomorphism data over
the unbundled structures `Canon.Bridge.symMonData`: the comparisons keep their components and
naturality cells, `ω`, `γ` and `u` are inverted, and `δ` becomes the cell for the right unitor
`a ⟶ a ⊗ 1`.

## Main definitions

* `Canon.Bridge.Hom.homData`: the unbundled data of homomorphism data.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge.Hom

/-- Homomorphism data between bundled symmetric monoidal bicategories. -/
abbrev OurData (M : SymMonBicat.{w₁, v₁, u₁}) (N : SymMonBicat.{w₂, v₂, u₂}) :=
  SyllepticMonoidalHomomorphismData M.symmetric.toSyllepticMonoidalBicategory
    N.symmetric.toSyllepticMonoidalBicategory

/-- Homomorphism data over the unbundled structures of two symmetric monoidal bicategories. -/
abbrev TheirData (M : SymMonBicat.{w₁, v₁, u₁}) (N : SymMonBicat.{w₂, v₂, u₂}) :=
  @Canon.SymmetricMonoidalHomomorphismData M.carrier _ (symMonData M) N.carrier _ (symMonData N)

/-- A compatibility of squares stays one when the two 2-cells are inverted. -/
theorem isCompatible_symm {B : Type*} [Bicategory B] {a a' b b' : B} {u u' : a ⟶ b}
    {v v' : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'} (s : f ≫ v ≅ u ≫ g) (t : f ≫ v' ≅ u' ≫ g)
    (p : u ≅ u') (p' : v ≅ v') (h : f ◁ p'.hom ≫ t.hom = s.hom ≫ p.hom ▷ g) :
    f ◁ p'.inv ≫ s.hom = t.hom ≫ p.inv ▷ g := by
  rw [← cancel_epi (f ◁ p'.hom), ← Category.assoc, ← whiskerLeft_comp, ← Category.assoc, h]
  simp

/-- The mate of the image of a square is the image of its mate. -/
theorem mateEquiv_map {B C : Type*} [Bicategory B] [Bicategory C] (F : B ⥤ᵖ C) {c d e f : B}
    {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f} {r₂ : f ⟶ e}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (σ : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂)
        ((F.mapComp g l₂).inv ≫ F.map₂ σ ≫ (F.mapComp l₁ h).hom) =
      (F.mapComp r₁ g).inv ≫ F.map₂ (mateEquiv adj₁ adj₂ σ) ≫ (F.mapComp h r₂).hom := by
  have key := (mateEquiv_eq_iff adj₁ adj₂ σ (Bicategory.mateEquiv adj₁ adj₂ σ)).1 rfl
  rw [Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_apply] at key
  rw [mateEquiv_eq_iff, Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_apply]
  have h := congrArg (fun τ => τ ≫ (F.mapComp l₁ (h ≫ r₂)).hom ≫
    F.map l₁ ◁ (F.mapComp h r₂).hom) (congrArg F.map₂ key)
  have el : F.map₂ (λ_ g).inv = (λ_ (F.map g)).inv ≫ (F.mapId c).inv ▷ F.map g ≫
      (F.mapComp (𝟙 c) g).inv := by
    rw [← cancel_epi (F.map₂ (λ_ g).hom), ← F.map₂_comp, Iso.hom_inv_id, F.map₂_id,
      Pseudofunctor.map₂_left_unitor]
    simp
  have er : F.map₂ (ρ_ g).inv = (ρ_ (F.map g)).inv ≫ F.map g ◁ (F.mapId e).inv ≫
      (F.mapComp g (𝟙 e)).inv := by
    rw [← cancel_epi (F.map₂ (ρ_ g).hom), ← F.map₂_comp, Iso.hom_inv_id, F.map₂_id,
      Pseudofunctor.map₂_right_unitor]
    simp
  have ea : F.map₂ (α_ g l₂ r₂).inv = (F.mapComp g (l₂ ≫ r₂)).hom ≫
      F.map g ◁ (F.mapComp l₂ r₂).hom ≫ (α_ (F.map g) (F.map l₂) (F.map r₂)).inv ≫
        (F.mapComp g l₂).inv ▷ F.map r₂ ≫ (F.mapComp (g ≫ l₂) r₂).inv := by
    rw [← cancel_epi (F.map₂ (α_ g l₂ r₂).hom), ← F.map₂_comp, Iso.hom_inv_id, F.map₂_id,
      Pseudofunctor.map₂_associator]
    simp
  simp [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, el, er, ea] at h
  simpa [Pseudofunctor.mapAdjunction] using h

/-- The law of a strong transformation at a composite, with the comparisons on the other sides. -/
theorem comp_law_transpose {B : Type*} [Bicategory B] {x y x' y' : B} {v : x ⟶ x'} {w : y ⟶ y'}
    {f fc : y ⟶ x} {g gc : y' ⟶ x'} {n : f ≫ v ⟶ w ≫ g} {P : fc ≫ v ⟶ w ≫ gc} (p : f ≅ fc)
    (q : g ≅ gc) (h : n ≫ w ◁ q.hom = p.hom ▷ v ≫ P) :
    p.inv ▷ v ≫ n = P ≫ w ◁ q.inv := by
  calc p.inv ▷ v ≫ n = p.inv ▷ v ≫ (n ≫ w ◁ q.hom) ≫ w ◁ q.inv := by simp
    _ = P ≫ w ◁ q.inv := by rw [h]; simp

/-- The law of a right unit cell, read with the unitor square on the other side. -/
theorem unit_prism_left {C : Type*} [Bicategory C] {p q p₁ q₁ p₂ q₂ y y' : C} {t : p ⟶ q}
    {c₁ : p ⟶ p₁} {c₂ : p₁ ⟶ p₂} {h : p₂ ⟶ y} {d₁ : q ⟶ q₁} {d₂ : q₁ ⟶ q₂} {h' : q₂ ⟶ y'}
    {k : y ⟶ y'} {l : p ⟶ y} {l' : q ⟶ y'} {m : p₁ ⟶ q₁} {n : p₂ ⟶ q₂} (R : t ≫ l' ≅ l ≫ k)
    (e : c₁ ≫ c₂ ≫ h ≅ l) (e' : d₁ ≫ d₂ ≫ h' ≅ l') (T : t ≫ d₁ ≅ c₁ ≫ m)
    (X : m ≫ d₂ ≅ c₂ ≫ n) (S : n ≫ h' ≅ h ≫ k)
    (hyp : t ◁ e'.hom ≫ R.hom = (pasteNat T (pasteNat X S)).hom ≫ e.hom ▷ k) :
    (α_ t (d₁ ≫ d₂) h').inv ≫ (pasteNat T X).hom ▷ h' ≫ (α_ (c₁ ≫ c₂) n h').hom ≫
        (c₁ ≫ c₂) ◁ S.hom ≫ (α_ (c₁ ≫ c₂) h k).inv ≫ ((α_ c₁ c₂ h).hom ≫ e.hom) ▷ k ≫ R.inv =
      t ◁ (𝟙 (d₁ ≫ d₂) ▷ h' ≫ (α_ d₁ d₂ h').hom ≫ e'.hom) := by
  rw [← cancel_mono R.hom]
  simp only [whiskerLeft_comp, id_whiskerRight, Category.id_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, hyp]
  simp [pasteNat]

/-- The inverse cells of a compatibility at a right unit are compatible. -/
theorem unit_prism_right {C : Type*} [Bicategory C] {a b a₁ b₁ a₂ b₂ a₃ b₃ : C} {f : a ⟶ b}
    {u : a ⟶ a₁} {x₁ : a ⟶ a₂} {x₂ : a₂ ⟶ a₃} {x₃ : a₃ ⟶ a₁} {u' : b ⟶ b₁} {y₁ : b ⟶ b₂}
    {y₂ : b₂ ⟶ b₃} {y₃ : b₃ ⟶ b₁} {g₂ : a₂ ⟶ b₂} {g₃ : a₃ ⟶ b₃} {g : a₁ ⟶ b₁}
    (L : f ≫ y₁ ≅ x₁ ≫ g₂) (T : g₂ ≫ y₂ ≅ x₂ ≫ g₃) (X : g₃ ≫ y₃ ≅ x₃ ≫ g) (S : f ≫ u' ≅ u ≫ g)
    (e : u ≅ x₁ ≫ x₂ ≫ x₃) (e' : u' ≅ y₁ ≫ y₂ ≫ y₃)
    (hyp : (α_ f y₁ (y₂ ≫ y₃)).inv ≫ L.hom ▷ (y₂ ≫ y₃) ≫ (α_ x₁ g₂ (y₂ ≫ y₃)).hom ≫
        x₁ ◁ (pasteNat T X).hom ≫ (α_ x₁ (x₂ ≫ x₃) g).inv ≫ e.inv ▷ g ≫ S.inv =
      f ◁ e'.inv) :
    f ◁ e'.hom ≫ (pasteNat L (pasteNat T X)).hom = S.hom ≫ e.hom ▷ g := by
  refine isCompatible_symm (pasteNat L (pasteNat T X)) S e.symm e'.symm ?_
  rw [Iso.symm_hom, Iso.symm_hom, ← hyp]
  simp [pasteNat]

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}

variable (H : OurData M N)

/-- The cell `δ` for the right unitor `a ⟶ a ⊗ 1` is natural. -/
theorem δFig_naturality {a a' : M.carrier} (f : a ⟶ a') :
    H.map f ◁ (H.δFig a').hom ≫
        (pasteNat (N.monoidal.tensorUnit.rInvNat (H.map f))
          (pasteNat (N.monoidal.tensorNat (idNat (H.map f))
              (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
                whiskerLeftIso H.ι.hom (H.mapId M.monoidal.tensorUnit.unit).symm))
            (tensorComparisonNat H.χ.hom f (𝟙 M.monoidal.tensorUnit.unit)))).hom =
      (H.mapSquare (M.monoidal.tensorUnit.rInvNat f)).hom ≫
        (H.δFig a).hom ▷ H.map (M.monoidal.tensorHom f (𝟙 M.monoidal.tensorUnit.unit)) := by
  have hν := mateEquiv_map H.toPseudofunctor (M.monoidal.tensorUnit.rAdjunction a)
    (M.monoidal.tensorUnit.rAdjunction a') (M.monoidal.tensorUnit.rNat f).hom
  rw [M.monoidal.tensorUnit.mateEquiv_rNat] at hν
  have hδ := H.δ_naturality f
  have e := (PrintedUnitAxiom.transposed_iff_printed
    (H.mapAdjunction (M.monoidal.tensorUnit.rAdjunction a))
    (H.mapAdjunction (M.monoidal.tensorUnit.rAdjunction a'))
    (N.monoidal.tensorUnit.rAdjunction (H.obj a)) (N.monoidal.tensorUnit.rAdjunction (H.obj a'))
    (N.monoidal.tensorUnit.rNat (H.map f)) (N.monoidal.tensorUnit.rInvNat (H.map f))
    (N.monoidal.tensorUnit.mateEquiv_rNat (H.map f))
    (pasteNat (N.monoidal.tensorNat (idNat (H.map f))
              (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
                whiskerLeftIso H.ι.hom (H.mapId M.monoidal.tensorUnit.unit).symm))
            (tensorComparisonNat H.χ.hom f (𝟙 M.monoidal.tensorUnit.unit))).hom
    _ _ hν ((α_ _ _ _).hom ≫ (H.δ a).hom) (𝟙 _) ((α_ _ _ _).hom ≫ (H.δ a').hom)).1 ?_
  · erw [whiskerLeft_id, Category.id_comp] at e
    have hi := fun b => (H.toMonoidalHomomorphismData.δFig_inv b).symm
    erw [hi a, hi a'] at e
    refine unit_prism_right (N.monoidal.tensorUnit.rInvNat (H.map f))
      (N.monoidal.tensorNat (idNat (H.map f))
        (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
          whiskerLeftIso H.ι.hom (H.mapId M.monoidal.tensorUnit.unit).symm))
      (tensorComparisonNat H.χ.hom f (𝟙 M.monoidal.tensorUnit.unit))
      (H.mapSquare (M.monoidal.tensorUnit.rInvNat f)) (H.δFig a) (H.δFig a') ?_
    rw [show (H.mapSquare (M.monoidal.tensorUnit.rInvNat f)).inv =
        (H.mapComp _ _).inv ≫ H.map₂ (M.monoidal.tensorUnit.rInvNat f).inv ≫ (H.mapComp _ _).hom from
      Category.assoc _ _ _]
    exact e
  · exact unit_prism_left (N.monoidal.tensorUnit.rNat (H.map f)) (H.δ a) (H.δ a')
      (N.monoidal.tensorNat (idNat (H.map f))
        (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
          whiskerLeftIso H.ι.hom (H.mapId M.monoidal.tensorUnit.unit).symm))
      (tensorComparisonNat H.χ.hom f (𝟙 M.monoidal.tensorUnit.unit))
      (H.mapSquare (M.monoidal.tensorUnit.rNat f)) (H.δ_naturality f)

/-- The unbundled data of homomorphism data. -/
def homData : TheirData M N :=
  letI := symMonData M
  letI := symMonData N
  { toPseudofunctor := H.toPseudofunctor
    tensorComparison := fun a b => appEquiv H.χ (a, b)
    tensorComparisonNat := fun f g => tensorComparisonNat H.χ.hom f g
    unitComparison := H.ι
    associativityCell := fun a b c => (H.ω a b c).symm
    leftUnitCell := fun a => (H.γ a).symm
    rightUnitCell := fun a => H.δFig a
    braidingCell := fun a b => (H.u a b).symm
    tensorComparisonNat_natural := fun {a a' b b' f f₁ g g₁} η θ =>
      H.χ.hom.naturality_naturality (a := (a, b)) (b := (a', b')) (f := f ×ₘ g) (g := f₁ ×ₘ g₁)
        (η ×ₘ θ)
    tensorComparisonNat_id := fun a b => Iso.ext (H.χ.hom.naturality_id (a, b))
    tensorComparisonNat_comp := fun {a a' a'' b b' b''} f f' g g' => Iso.ext
      (comp_law_transpose (((H.toPseudofunctor.prod H.toPseudofunctor).comp N.monoidal.tensor).mapComp
          (f ×ₘ g : (a, b) ⟶ (a', b')) (f' ×ₘ g'))
        ((M.monoidal.tensor.comp H.toPseudofunctor).mapComp (f ×ₘ g : (a, b) ⟶ (a', b')) (f' ×ₘ g'))
        (H.χ.hom.naturality_comp (f ×ₘ g : (a, b) ⟶ (a', b')) (f' ×ₘ g')))
    associativityCell_natural := fun {a a' b b' c c'} f g h => by
      exact isCompatible_symm _ _ (H.ω a b c) (H.ω a' b' c') (H.ω_naturality f g h)
    leftUnitCell_natural := fun {a a'} f => by
      exact isCompatible_symm _ _ (H.γ a) (H.γ a') (H.γ_naturality f)
    rightUnitCell_natural := fun f => δFig_naturality H f
    braidingCell_natural := fun {a a' b b'} f g => by
      exact isCompatible_symm _ _ (H.u a b) (H.u a' b') (H.u_naturality f g) }

end Canon.Bridge.Hom
