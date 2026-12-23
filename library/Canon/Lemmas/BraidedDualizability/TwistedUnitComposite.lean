/-
The tensor product of a braided tensor category as the composite of its regular bimodule
category with itself, with left lineators twisted by a monoidal automorphism of the identity.
-/
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.TwistedIdHom
import Canon.Lemmas.PrTensor.TwistedUnit

/-!
# The tensor product with twisted left lineators

For a monoidal automorphism `τ` of the identity functor of a braided tensor category `A`, the
tensor product presents the regular bimodule category as the composite with itself also when
its left lineators `(x ⊗ a) ⊗ m ≅ x ⊗ (a ⊗ m)` are twisted by `τ_x`. This presentation is the
left unit constraint only if `τ` is the identity.

* `BraidedDualizability.twistedUnitComposite A τ`: the twisted presentation.
* `BraidedDualizability.eq_id_of_twistedUnitComposite`: if natural isomorphisms `a ⊗ m ≅ a ⊗ m`
  take its balancing and both lineators to associators, then `τ` is the identity.
* `BraidedDualizability.twistedRightUnitComposite A τ`,
  `BraidedDualizability.eq_id_of_twistedRightUnitComposite`: the same with the right lineators
  twisted, against the right unit constraint.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] (A : BrTensCat k) (τ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
  [NatTrans.IsMonoidal τ.hom]

/-- The functor `a ↦ a ⊗ m` with its left lineator twisted by `τ`: the identity functor with
twisted lineator followed by tensoring with `m`. -/
@[instance_reducible]
noncomputable def twistedTensorLeftLinear (m : A.carrier) :
    (tensorRight m).LeftLinear A.carrier :=
  letI := PrTensorLemmas.leftLinearIdTwist τ
  letI := BrTensCat.tensorRightLeftLinear A m
  TensorCat.leftLinearComp (C := A.carrier) (𝟭 A.carrier) (tensorRight m)

/-- The tensor product of `A`, with the associator as balancing and as right lineators and the
associator twisted by `τ` as left lineators, as a presentation of the regular bimodule category
as the composite of itself with itself. -/
noncomputable def twistedUnitComposite :
    BimodCatB.Composite (BimodCatB.regular A.toTensCat) (BimodCatB.regular A.toTensCat)
      (BimodCatB.regular A.toTensCat) where
  functor := (BimodCatB.Composite.ofLeftAction (BimodCatB.regular A.toTensCat)).functor
  isRelativeDeligneKellyProduct :=
    (BimodCatB.Composite.ofLeftAction (BimodCatB.regular A.toTensCat)).isRelativeDeligneKellyProduct
  bimoduleStructure := ⟨(twistedTensorLeftLinear A τ,
      fun a => (BimodCatB.Composite.ofLeftAction (BimodCatB.regular A.toTensCat)).rightLinear a), by
    refine ⟨fun (a m : A.carrier) {n n' : A.carrier} (g : n ⟶ n') => ?_,
      fun {m m' : A.carrier} (f : m ⟶ m') (n c : A.carrier) => ?_,
      fun (a m n c : A.carrier) => ?_, fun (a m b n : A.carrier) => ?_,
      fun (m b n c : A.carrier) => ?_⟩
    · change (a ⊗ m) ◁ g ≫ ((τ.hom.app a ▷ m) ▷ n' ≫ (α_ a m n').hom) =
        ((τ.hom.app a ▷ m) ▷ n ≫ (α_ a m n).hom) ≫ a ◁ (m ◁ g)
      rw [whisker_exchange_assoc, Category.assoc, ← associator_naturality_right]
      rfl
    · change f ▷ (n ⊗ c) ≫ (α_ m' n c).inv = (α_ m n c).inv ≫ (f ▷ n) ▷ c
      simp
    · change ((τ.hom.app a ▷ m) ▷ (n ⊗ c) ≫ (α_ a m (n ⊗ c)).hom) ≫ a ◁ (α_ m n c).inv =
        (α_ (a ⊗ m) n c).inv ≫ ((τ.hom.app a ▷ m) ▷ n ≫ (α_ a m n).hom) ▷ c ≫
          (α_ a (m ⊗ n) c).hom
      monoidal
    · change (α_ (a ⊗ m) b n).hom ≫ ((τ.hom.app a ▷ m) ▷ (b ⊗ n) ≫ (α_ a m (b ⊗ n)).hom) =
        (α_ a m b).hom ▷ n ≫ ((τ.hom.app a ▷ (m ⊗ b)) ▷ n ≫ (α_ a (m ⊗ b) n).hom) ≫
          a ◁ (α_ m b n).hom
      monoidal
    · change (α_ m b (n ⊗ c)).hom ≫ m ◁ (α_ b n c).inv ≫ (α_ m (b ⊗ n) c).inv =
        (α_ (m ⊗ b) n c).inv ≫ (α_ m b n).hom ▷ c
      monoidal⟩

omit [NatTrans.IsMonoidal τ.hom] in
/-- If natural isomorphisms `a ⊗ m ≅ a ⊗ m` take the balancing and both lineators of the
twisted presentation to associators, the twist is the identity. -/
theorem eq_id_of_twistedUnitComposite (e : ∀ a m : A.carrier, a ⊗ m ≅ a ⊗ m)
    (hn : ∀ {a a' : A.carrier} (f : a ⟶ a') (m : A.carrier),
      f ▷ m ≫ (e a' m).hom = (e a m).hom ≫ f ▷ m)
    (hn' : ∀ (a : A.carrier) {m m' : A.carrier} (g : m ⟶ m'),
      a ◁ g ≫ (e a m').hom = (e a m).hom ≫ a ◁ g)
    (hb : ∀ a a' m : A.carrier,
      (α_ a a' m).hom ≫ (e a (a' ⊗ m)).hom = (e (a ⊗ a') m).hom ≫ (α_ a a' m).hom)
    (hl : ∀ x a m : A.carrier, ((τ.hom.app x ▷ a) ▷ m ≫ (α_ x a m).hom) ≫ x ◁ (e a m).hom =
      (e (x ⊗ a) m).hom ≫ (α_ x a m).hom)
    (hr : ∀ a m b : A.carrier, (α_ a m b).inv ≫ (e a m).hom ▷ b =
      (e a (m ⊗ b)).hom ≫ (α_ a m b).inv)
    (x : A.carrier) : τ.hom.app x = 𝟙 x := by
  let φ : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier :=
    (λ_ _).inv ≫ (e (𝟙_ A.carrier) (𝟙_ A.carrier)).hom ≫ (λ_ _).hom
  have hφ : IsIso φ := by infer_instance
  -- at a unit object in the first place, `e` is `φ` tensored with the second variable
  have h₁ : ∀ b : A.carrier, (e (𝟙_ A.carrier) b).hom = φ ▷ b := fun b => by
    have h := hn' (𝟙_ A.carrier) (λ_ b).hom
    rw [← Iso.eq_comp_inv, Category.assoc] at h
    calc (e (𝟙_ A.carrier) b).hom
        = (𝟙_ A.carrier) ◁ (λ_ b).inv ≫ (e (𝟙_ A.carrier) (𝟙_ A.carrier ⊗ b)).hom ≫
            (𝟙_ A.carrier) ◁ (λ_ b).hom := by
          rw [← hn' (𝟙_ A.carrier) (λ_ b).hom]
          simp
      _ = (𝟙_ A.carrier) ◁ (λ_ b).inv ≫ ((e (𝟙_ A.carrier) (𝟙_ A.carrier ⊗ b)).hom ≫
            (α_ _ _ b).inv) ≫ (α_ _ _ b).hom ≫ (𝟙_ A.carrier) ◁ (λ_ b).hom := by
          simp
      _ = φ ▷ b := by
          rw [← hr (𝟙_ A.carrier) (𝟙_ A.carrier) b]
          dsimp [φ]
          monoidal
  -- the balancing moves it to the unit object in the second place
  have h₂ : (e x (𝟙_ A.carrier)).hom =
      (λ_ (x ⊗ 𝟙_ A.carrier)).inv ≫ φ ▷ (x ⊗ 𝟙_ A.carrier) ≫ (λ_ (x ⊗ 𝟙_ A.carrier)).hom := by
    calc (e x (𝟙_ A.carrier)).hom
        = ((λ_ x).inv ▷ 𝟙_ A.carrier) ≫ ((e (𝟙_ A.carrier ⊗ x) (𝟙_ A.carrier)).hom ≫
            (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ (λ_ x).hom ▷ 𝟙_ A.carrier := by
          rw [Category.assoc, Iso.hom_inv_id_assoc, ← hn (λ_ x).hom, ← comp_whiskerRight_assoc]
          simp
      _ = _ := by
          rw [← hb (𝟙_ A.carrier) x (𝟙_ A.carrier), h₁]
          monoidal
  -- the left lineators then compare `τ` with the identity
  have h₃ : τ.hom.app x ≫ (ρ_ x).inv ≫ x ◁ φ ≫ (ρ_ x).hom =
      (λ_ x).inv ≫ φ ▷ x ≫ (λ_ x).hom := by
    calc τ.hom.app x ≫ (ρ_ x).inv ≫ x ◁ φ ≫ (ρ_ x).hom
        = (ρ_ x).inv ≫ (ρ_ (x ⊗ 𝟙_ A.carrier)).inv ≫
            (((τ.hom.app x ▷ 𝟙_ A.carrier) ▷ 𝟙_ A.carrier ≫ (α_ x _ _).hom) ≫
              x ◁ (e (𝟙_ A.carrier) (𝟙_ A.carrier)).hom) ≫
              (α_ x _ _).inv ≫ (ρ_ (x ⊗ 𝟙_ A.carrier)).hom ≫ (ρ_ x).hom := by
          rw [h₁]
          monoidal
      _ = (ρ_ x).inv ≫ (ρ_ (x ⊗ 𝟙_ A.carrier)).inv ≫
            ((e (x ⊗ 𝟙_ A.carrier) (𝟙_ A.carrier)).hom ≫ (ρ_ x).hom ▷ 𝟙_ A.carrier) ≫
              (ρ_ x).inv ▷ 𝟙_ A.carrier ≫ (ρ_ (x ⊗ 𝟙_ A.carrier)).hom ≫ (ρ_ x).hom := by
          rw [hl]
          monoidal
      _ = _ := by
          rw [← hn (ρ_ x).hom (𝟙_ A.carrier), h₂]
          monoidal
  rw [PrTensorLemmas.leftUnitor_conj_whiskerRight_eq φ x] at h₃
  have : IsIso ((ρ_ x).inv ≫ x ◁ φ ≫ (ρ_ x).hom) := by infer_instance
  rw [← cancel_mono ((ρ_ x).inv ≫ x ◁ φ ≫ (ρ_ x).hom)]
  exact h₃.trans (Category.id_comp _).symm

/-- The functor `n ↦ m ⊗ n` with its right lineator twisted by `τ`. -/
@[instance_reducible]
noncomputable def twistedTensorRightLinear (m : A.carrier) :
    (tensorLeft m).RightLinear A.carrier :=
  letI := PrTensorLemmas.rightLinearIdTwist τ
  letI : (tensorLeft m).RightLinear A.carrier :=
    TensorCat.rightLinearOfLineator (tensorLeft m) (fun n x => (α_ m n x).symm)
      (fun n {x x'} f => by
        change m ◁ (n ◁ f) ≫ (α_ m n x').inv = (α_ m n x).inv ≫ (m ⊗ n) ◁ f
        monoidal)
      (fun {n n'} f x => by
        change m ◁ (f ▷ x) ≫ (α_ m n' x).inv = (α_ m n x).inv ≫ (m ◁ f) ▷ x
        monoidal)
      (fun n x x' => by
        change (α_ m n (x ⊗ x')).inv ≫ (α_ (m ⊗ n) x x').inv =
          m ◁ (α_ n x x').inv ≫ (α_ m (n ⊗ x) x').inv ≫ (α_ m n x).inv ▷ x'
        monoidal)
      (fun n => by
        change (α_ m n (𝟙_ A.carrier)).inv ≫ (ρ_ (m ⊗ n)).hom = m ◁ (ρ_ n).hom
        monoidal)
  TensorCat.rightLinearComp (C := A.carrier) (𝟭 A.carrier) (tensorLeft m)

/-- The tensor product of `A`, with the associator as balancing and as left lineators and the
associator twisted by `τ` as right lineators, as a presentation of the regular bimodule category
as the composite of itself with itself. -/
noncomputable def twistedRightUnitComposite :
    BimodCatB.Composite (BimodCatB.regular A.toTensCat) (BimodCatB.regular A.toTensCat)
      (BimodCatB.regular A.toTensCat) where
  functor := (BimodCatB.Composite.ofRightAction (BimodCatB.regular A.toTensCat)).functor
  isRelativeDeligneKellyProduct :=
    (BimodCatB.Composite.ofRightAction
      (BimodCatB.regular A.toTensCat)).isRelativeDeligneKellyProduct
  bimoduleStructure := ⟨(fun n => (BimodCatB.Composite.ofRightAction
      (BimodCatB.regular A.toTensCat)).leftLinear n, twistedTensorRightLinear A τ), by
    refine ⟨fun (a m : A.carrier) {n n' : A.carrier} (g : n ⟶ n') => ?_,
      fun {m m' : A.carrier} (f : m ⟶ m') (n c : A.carrier) => ?_,
      fun (a m n c : A.carrier) => ?_, fun (a m b n : A.carrier) => ?_,
      fun (m b n c : A.carrier) => ?_⟩
    · change (a ⊗ m) ◁ g ≫ (α_ a m n').hom = (α_ a m n).hom ≫ a ◁ (m ◁ g)
      simp
    · change f ▷ (n ⊗ c) ≫ (m' ◁ (n ◁ τ.hom.app c) ≫ (α_ m' n c).inv) =
        (m ◁ (n ◁ τ.hom.app c) ≫ (α_ m n c).inv) ≫ (f ▷ n) ▷ c
      rw [← whisker_exchange_assoc, Category.assoc]
      dsimp
      rw [associator_inv_naturality_left]
    · change (α_ a m (n ⊗ c)).hom ≫ a ◁ (m ◁ (n ◁ τ.hom.app c) ≫ (α_ m n c).inv) =
        ((a ⊗ m) ◁ (n ◁ τ.hom.app c) ≫ (α_ (a ⊗ m) n c).inv) ≫ (α_ a m n).hom ▷ c ≫
          (α_ a (m ⊗ n) c).hom
      monoidal
    · change (α_ (a ⊗ m) b n).hom ≫ (α_ a m (b ⊗ n)).hom =
        (α_ a m b).hom ▷ n ≫ (α_ a (m ⊗ b) n).hom ≫ a ◁ (α_ m b n).hom
      monoidal
    · change (α_ m b (n ⊗ c)).hom ≫ m ◁ (α_ b n c).inv ≫
          (m ◁ ((b ⊗ n) ◁ τ.hom.app c) ≫ (α_ m (b ⊗ n) c).inv) =
        ((m ⊗ b) ◁ (n ◁ τ.hom.app c) ≫ (α_ (m ⊗ b) n c).inv) ≫ (α_ m b n).hom ▷ c
      monoidal⟩

omit [NatTrans.IsMonoidal τ.hom] in
/-- If natural isomorphisms `m ⊗ b ≅ m ⊗ b` take the balancing and both lineators of the
presentation with twisted right lineators to associators, the twist is the identity. -/
theorem eq_id_of_twistedRightUnitComposite (e : ∀ m b : A.carrier, m ⊗ b ≅ m ⊗ b)
    (hn : ∀ {m m' : A.carrier} (f : m ⟶ m') (b : A.carrier),
      f ▷ b ≫ (e m' b).hom = (e m b).hom ≫ f ▷ b)
    (hn' : ∀ (m : A.carrier) {b b' : A.carrier} (g : b ⟶ b'),
      m ◁ g ≫ (e m b').hom = (e m b).hom ≫ m ◁ g)
    (hb : ∀ m b b' : A.carrier,
      (α_ m b b').hom ≫ (e m (b ⊗ b')).hom = (e (m ⊗ b) b').hom ≫ (α_ m b b').hom)
    (hl : ∀ a m b : A.carrier, (α_ a m b).hom ≫ a ◁ (e m b).hom =
      (e (a ⊗ m) b).hom ≫ (α_ a m b).hom)
    (hr : ∀ m b x : A.carrier, (m ◁ (b ◁ τ.hom.app x) ≫ (α_ m b x).inv) ≫ (e m b).hom ▷ x =
      (e m (b ⊗ x)).hom ≫ (α_ m b x).inv)
    (x : A.carrier) : τ.hom.app x = 𝟙 x := by
  let φ : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier :=
    (λ_ _).inv ≫ (e (𝟙_ A.carrier) (𝟙_ A.carrier)).hom ≫ (λ_ _).hom
  have hφ : IsIso φ := by infer_instance
  -- at a unit object in the second place, `e` is the first variable tensored with `φ`
  have h₁ : ∀ a : A.carrier, (e a (𝟙_ A.carrier)).hom = a ◁ φ := fun a => by
    calc (e a (𝟙_ A.carrier)).hom
        = (ρ_ a).inv ▷ 𝟙_ A.carrier ≫ ((e (a ⊗ 𝟙_ A.carrier) (𝟙_ A.carrier)).hom ≫
            (α_ a _ _).hom) ≫ (α_ a _ _).inv ≫ (ρ_ a).hom ▷ 𝟙_ A.carrier := by
          rw [Category.assoc, Iso.hom_inv_id_assoc, ← hn (ρ_ a).hom, ← comp_whiskerRight_assoc]
          simp
      _ = a ◁ φ := by
          rw [← hl a (𝟙_ A.carrier) (𝟙_ A.carrier)]
          dsimp [φ]
          monoidal
  -- the balancing moves it to the unit object in the first place
  have h₂ : (e (𝟙_ A.carrier) x).hom =
      (ρ_ (𝟙_ A.carrier ⊗ x)).inv ≫ (𝟙_ A.carrier ⊗ x) ◁ φ ≫
        (ρ_ (𝟙_ A.carrier ⊗ x)).hom := by
    calc (e (𝟙_ A.carrier) x).hom
        = 𝟙_ A.carrier ◁ (ρ_ x).inv ≫ (α_ _ x _).inv ≫ ((α_ _ x _).hom ≫
            (e (𝟙_ A.carrier) (x ⊗ 𝟙_ A.carrier)).hom) ≫ 𝟙_ A.carrier ◁ (ρ_ x).hom := by
          rw [Category.assoc, Iso.inv_hom_id_assoc, ← hn' (𝟙_ A.carrier) (ρ_ x).hom,
            ← MonoidalCategory.whiskerLeft_comp_assoc]
          simp
      _ = _ := by
          rw [hb (𝟙_ A.carrier) x (𝟙_ A.carrier), h₁]
          monoidal
  -- the right lineators then compare `τ` with the identity
  have h₃ : τ.hom.app x ≫ (λ_ x).inv ≫ φ ▷ x ≫ (λ_ x).hom =
      (ρ_ x).inv ≫ x ◁ φ ≫ (ρ_ x).hom := by
    calc τ.hom.app x ≫ (λ_ x).inv ≫ φ ▷ x ≫ (λ_ x).hom
        = (λ_ x).inv ≫ (λ_ (𝟙_ A.carrier ⊗ x)).inv ≫
            ((𝟙_ A.carrier ◁ (𝟙_ A.carrier ◁ τ.hom.app x) ≫ (α_ _ _ x).inv) ≫
              (e (𝟙_ A.carrier) (𝟙_ A.carrier)).hom ▷ x) ≫
              (α_ _ _ x).hom ≫ (λ_ (𝟙_ A.carrier ⊗ x)).hom ≫ (λ_ x).hom := by
          rw [h₁]
          monoidal
      _ = (λ_ x).inv ≫ (λ_ (𝟙_ A.carrier ⊗ x)).inv ≫
            ((e (𝟙_ A.carrier) (𝟙_ A.carrier ⊗ x)).hom ≫ 𝟙_ A.carrier ◁ (λ_ x).hom) ≫
              𝟙_ A.carrier ◁ (λ_ x).inv ≫ (λ_ (𝟙_ A.carrier ⊗ x)).hom ≫ (λ_ x).hom := by
          rw [hr]
          monoidal
      _ = _ := by
          rw [← hn' (𝟙_ A.carrier) (λ_ x).hom, h₂]
          monoidal
  rw [← PrTensorLemmas.leftUnitor_conj_whiskerRight_eq φ x] at h₃
  have : IsIso ((λ_ x).inv ≫ φ ▷ x ≫ (λ_ x).hom) := by infer_instance
  rw [← cancel_mono ((λ_ x).inv ≫ φ ▷ x ≫ (λ_ x).hom)]
  exact h₃.trans (Category.id_comp _).symm

end BraidedDualizability
