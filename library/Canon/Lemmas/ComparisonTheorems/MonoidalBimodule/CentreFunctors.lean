/-
Monoidal functors from a Deligne tensor product to a Drinfeld centre, from their values on the
pairs.
-/
import Canon.Lemmas.BraidedDualizability.ProductExtension.Pair
import Canon.Lemmas.FurtherTheorems.SymmetricCentre.BraidedUnique
import Canon.TensorCat.DrinfeldCenter

/-!
# Functors from a Deligne tensor product to a Drinfeld centre

Let `K : A × B ⥤ E`, `(a, b) ↦ a ⊠ b`, exhibit the linear category `E` as a Deligne tensor product,
and let `P` be an abelian monoidal category whose tensor product is right exact and linear in each
variable. `P` need not be rigid, so its Drinfeld centre need not be abelian and is no target of the
universal property of `E`. Functors from `E` to the centre that are right exact and linear as
functors to `P` are determined by the pairs all the same.

* `eq_of_eq_on_pairs_centre`: natural families of morphisms are determined by the pairs.
* `existsUnique_natIso_centre`: every natural isomorphism on the pairs extends in a unique way.
* `isMonoidal_of_pairs`, `braided_of_pairs`: a natural transformation of monoidal functors is
  monoidal, and a monoidal functor is braided, as soon as it is on the pairs.
* `exists_halfBraidings`: half-braidings on the values of a functor to `P` can be defined on the
  pairs.
* `exists_monoidal_extension`: a monoidal functor of pairs to the centre, right exact and linear in
  each variable as a functor to `P`, extends to a monoidal functor on `E`.
-/

noncomputable section

namespace ComparisonTheorems.MonoidalBimodule

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal FurtherTheorems.SymmetricCentre
open BraidedDualizability.ProductExtension

universe w v u

variable {k : Type w} [Field k]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  {K : A × B ⥤ E}

section Natural

variable (hK : IsDeligneTensorProduct k (Functor.curry.obj K))
  (hL : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
  {G G' : E ⥤ DrinfeldCenter P} (hG : IsRightExactLinear k (G ⋙ DrinfeldCenter.forget P))
  (hG' : IsRightExactLinear k (G' ⋙ DrinfeldCenter.forget P))

include hK hL hG hG'

/-- Two natural families of morphisms between the values of functors from a Deligne tensor product
to a Drinfeld centre are equal if they agree at the pairs. -/
theorem eq_of_eq_on_pairs_centre (a b : ∀ x : E, G.obj x ⟶ G'.obj x)
    (ha : ∀ {x y : E} (f : x ⟶ y), G.map f ≫ a y = a x ≫ G'.map f)
    (hb : ∀ {x y : E} (f : x ⟶ y), G.map f ≫ b y = b x ≫ G'.map f)
    (h : ∀ p : A × B, a (K.obj p) = b (K.obj p)) (x : E) : a x = b x :=
  DrinfeldCenter.hom_ext (eq_of_eq_on_pairs hK hL hG hG'
    (fun x => (DrinfeldCenter.forget P).map (a x)) (fun x => (DrinfeldCenter.forget P).map (b x))
    (fun f => congrArg (DrinfeldCenter.forget P).map (ha f))
    (fun f => congrArg (DrinfeldCenter.forget P).map (hb f))
    (fun p => congrArg (DrinfeldCenter.forget P).map (h p)) x)

/-- A natural isomorphism between the restrictions to the pairs of two functors from a Deligne
tensor product to a Drinfeld centre extends to exactly one natural isomorphism of the functors. -/
theorem existsUnique_natIso_centre (hP : IsRightExactBilinear k (curriedTensor P))
    (θ : K ⋙ G ≅ K ⋙ G') : ∃! α : G ≅ G', Functor.isoWhiskerLeft K α = θ := by
  obtain ⟨α, hα⟩ := exists_natIso_of_pairs hK hL hG hG'
    (Functor.isoWhiskerRight θ (DrinfeldCenter.forget P))
  have hn : ∀ {x z : E} (f : x ⟶ z), (DrinfeldCenter.forget P).map (G.map f) ≫ α.hom.app z =
      α.hom.app x ≫ (DrinfeldCenter.forget P).map (G'.map f) := fun f => α.hom.naturality f
  have hc : ∀ (y : P) (x : E),
      α.hom.app x ▷ y ≫ (DrinfeldCenter.halfBraiding (G'.obj x) y).hom =
        (DrinfeldCenter.halfBraiding (G.obj x) y).hom ≫ y ◁ α.hom.app x := fun y x =>
    eq_of_eq_on_pairs hK hL (G := (G ⋙ DrinfeldCenter.forget P) ⋙ tensorRight y)
      (G' := (G' ⋙ DrinfeldCenter.forget P) ⋙ tensorLeft y)
      (hG.comp (hP.2 y)) (hG'.comp (hP.1 y))
      (fun x => α.hom.app x ▷ y ≫ (DrinfeldCenter.halfBraiding (G'.obj x) y).hom)
      (fun x => (DrinfeldCenter.halfBraiding (G.obj x) y).hom ≫ y ◁ α.hom.app x)
      (fun {x z} f => by
        change (DrinfeldCenter.forget P).map (G.map f) ▷ y ≫ α.hom.app z ▷ y ≫
          (DrinfeldCenter.halfBraiding (G'.obj z) y).hom =
            (α.hom.app x ▷ y ≫ (DrinfeldCenter.halfBraiding (G'.obj x) y).hom) ≫
              y ◁ (DrinfeldCenter.forget P).map (G'.map f)
        rw [← comp_whiskerRight_assoc, hn, comp_whiskerRight, Category.assoc, Category.assoc,
          DrinfeldCenter.halfBraiding_comm])
      (fun {x z} f => by
        change (DrinfeldCenter.forget P).map (G.map f) ▷ y ≫
          (DrinfeldCenter.halfBraiding (G.obj z) y).hom ≫ y ◁ α.hom.app z =
            ((DrinfeldCenter.halfBraiding (G.obj x) y).hom ≫ y ◁ α.hom.app x) ≫
              y ◁ (DrinfeldCenter.forget P).map (G'.map f)
        rw [DrinfeldCenter.halfBraiding_comm_assoc, ← MonoidalCategory.whiskerLeft_comp, hn,
          MonoidalCategory.whiskerLeft_comp, Category.assoc])
      (fun p => by
        simp only [hα]
        exact DrinfeldCenter.halfBraiding_comm (θ.hom.app p) y) x
  let β : G ⟶ G' :=
    { app := fun x => DrinfeldCenter.homMk (α.hom.app x) fun y => hc y x
      naturality := fun _ _ f => DrinfeldCenter.hom_ext (hn f) }
  have : ∀ x, IsIso (β.app x) := fun x =>
    have : IsIso ((DrinfeldCenter.forget P).map (β.app x)) :=
      (inferInstance : IsIso (α.hom.app x))
    isIso_of_reflects_iso (β.app x) (DrinfeldCenter.forget P)
  have : IsIso β := NatIso.isIso_of_isIso_app β
  have hβ : ∀ p, β.app (K.obj p) = θ.hom.app p := fun p => DrinfeldCenter.hom_ext (hα p)
  refine ⟨asIso β, Iso.ext (NatTrans.ext (funext hβ)), fun γ hγ =>
    Iso.ext (NatTrans.ext (funext fun x => ?_))⟩
  exact eq_of_eq_on_pairs_centre hK hL hG hG' _ _ (fun f => γ.hom.naturality f)
    (fun f => β.naturality f)
    (fun p => (congrArg (fun t => t.hom.app p) hγ).trans (hβ p).symm) x

end Natural

section Monoidal

variable [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory E] [K.Monoidal]
  (hK : IsDeligneTensorProduct k (Functor.curry.obj K))
  (hE : IsRightExactBilinear k (curriedTensor E))
  (hL : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
  (hP : IsRightExactBilinear k (curriedTensor P))

include hK hE hL hP

/-- A natural transformation between monoidal functors from a Deligne tensor product to a Drinfeld
centre is monoidal as soon as it is on the pairs. -/
theorem isMonoidal_of_pairs {Φ Φ' : E ⥤ DrinfeldCenter P} [Φ.Monoidal] [Φ'.Monoidal]
    (hΦ : IsRightExactLinear k (Φ ⋙ DrinfeldCenter.forget P))
    (hΦ' : IsRightExactLinear k (Φ' ⋙ DrinfeldCenter.forget P)) (α : Φ ⟶ Φ')
    (h : NatTrans.IsMonoidal (Functor.whiskerLeft K α)) : NatTrans.IsMonoidal α := by
  have h₀ : ∀ p q : A × B, μ Φ (K.obj p) (K.obj q) ≫ α.app (K.obj p ⊗ K.obj q) =
      (α.app (K.obj p) ⊗ₘ α.app (K.obj q)) ≫ μ Φ' (K.obj p) (K.obj q) := fun p q => by
    have h₁ := h.tensor p q
    rw [comp_μ, comp_μ] at h₁
    refine (cancel_mono (Φ'.map (μ K p q))).1 ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (h₁.trans (Category.assoc _ _ _).symm))
    rw [← α.naturality, Category.assoc]
    rfl
  have h₁ : ∀ (p : A × B) (y : E), μ Φ (K.obj p) y ≫ α.app (K.obj p ⊗ y) =
      (α.app (K.obj p) ⊗ₘ α.app y) ≫ μ Φ' (K.obj p) y := fun p y =>
    eq_of_eq_on_pairs_centre hK hL (G := Φ ⋙ tensorLeft (Φ.obj (K.obj p)))
      (G' := tensorLeft (K.obj p) ⋙ Φ') (hΦ.comp (hP.1 _)) ((hE.1 _).comp hΦ')
      (fun y => μ Φ (K.obj p) y ≫ α.app (K.obj p ⊗ y))
      (fun y => (α.app (K.obj p) ⊗ₘ α.app y) ≫ μ Φ' (K.obj p) y)
      (fun {y z} g => by
        change Φ.obj (K.obj p) ◁ Φ.map g ≫ μ Φ (K.obj p) z ≫ α.app (K.obj p ⊗ z) =
          (μ Φ (K.obj p) y ≫ α.app (K.obj p ⊗ y)) ≫ Φ'.map (K.obj p ◁ g)
        rw [μ_natural_right_assoc, Category.assoc, α.naturality])
      (fun {y z} g => by
        change Φ.obj (K.obj p) ◁ Φ.map g ≫ (α.app (K.obj p) ⊗ₘ α.app z) ≫ μ Φ' (K.obj p) z =
          ((α.app (K.obj p) ⊗ₘ α.app y) ≫ μ Φ' (K.obj p) y) ≫ Φ'.map (K.obj p ◁ g)
        rw [whiskerLeft_comp_tensorHom_assoc, α.naturality, ← tensorHom_comp_whiskerLeft_assoc,
          μ_natural_right, Category.assoc])
      (fun q => h₀ p q) y
  refine ⟨?_, fun x y => ?_⟩
  · have h₂ := h.unit
    rw [comp_ε, comp_ε] at h₂
    refine (cancel_mono (Φ'.map (ε K))).1 ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ h₂)
    rw [← α.naturality, Category.assoc]
    rfl
  · exact eq_of_eq_on_pairs_centre hK hL (G := Φ ⋙ tensorRight (Φ.obj y))
      (G' := tensorRight y ⋙ Φ') (hΦ.comp (hP.2 _)) ((hE.2 _).comp hΦ')
      (fun x => μ Φ x y ≫ α.app (x ⊗ y)) (fun x => (α.app x ⊗ₘ α.app y) ≫ μ Φ' x y)
      (fun {x z} f => by
        change Φ.map f ▷ Φ.obj y ≫ μ Φ z y ≫ α.app (z ⊗ y) =
          (μ Φ x y ≫ α.app (x ⊗ y)) ≫ Φ'.map (f ▷ y)
        rw [μ_natural_left_assoc, Category.assoc, α.naturality])
      (fun {x z} f => by
        change Φ.map f ▷ Φ.obj y ≫ (α.app z ⊗ₘ α.app y) ≫ μ Φ' z y =
          ((α.app x ⊗ₘ α.app y) ≫ μ Φ' x y) ≫ Φ'.map (f ▷ y)
        rw [whiskerRight_comp_tensorHom_assoc, α.naturality, ← tensorHom_comp_whiskerRight_assoc,
          μ_natural_left, Category.assoc])
      (fun p => h₁ p y) x

/-- A monoidal functor from a Deligne tensor product to a Drinfeld centre is braided as soon as it
is on the pairs. -/
theorem braided_of_pairs [BraidedCategory A] [BraidedCategory B] [BraidedCategory E]
    (bK : IsProdBraided K) {Φ : E ⥤ DrinfeldCenter P} [Φ.Monoidal]
    (hΦ : IsRightExactLinear k (Φ ⋙ DrinfeldCenter.forget P)) (h : IsProdBraided (K ⋙ Φ))
    (x y : E) : μ Φ x y ≫ Φ.map (β_ x y).hom = (β_ (Φ.obj x) (Φ.obj y)).hom ≫ μ Φ y x := by
  have h₀ : ∀ p q : A × B, μ Φ (K.obj p) (K.obj q) ≫ Φ.map (β_ (K.obj p) (K.obj q)).hom =
      (β_ (Φ.obj (K.obj p)) (Φ.obj (K.obj q))).hom ≫ μ Φ (K.obj q) (K.obj p) := fun p q => by
    have h₁ := h p.1 q.1 p.2 q.2
    rw [comp_μ, comp_μ, Functor.comp_map, Category.assoc, ← Φ.map_comp, bK p.1 q.1 p.2 q.2,
      Φ.map_comp] at h₁
    refine (cancel_mono (Φ.map (μ K q p))).1 ((Category.assoc _ _ _).trans (h₁.trans ?_))
    exact (Category.assoc _ _ _).symm
  have h₁ : ∀ (p : A × B) (y : E), μ Φ (K.obj p) y ≫ Φ.map (β_ (K.obj p) y).hom =
      (β_ (Φ.obj (K.obj p)) (Φ.obj y)).hom ≫ μ Φ y (K.obj p) := fun p y =>
    eq_of_eq_on_pairs_centre hK hL (G := Φ ⋙ tensorLeft (Φ.obj (K.obj p)))
      (G' := tensorRight (K.obj p) ⋙ Φ) (hΦ.comp (hP.1 _)) ((hE.2 _).comp hΦ)
      (fun y => μ Φ (K.obj p) y ≫ Φ.map (β_ (K.obj p) y).hom)
      (fun y => (β_ (Φ.obj (K.obj p)) (Φ.obj y)).hom ≫ μ Φ y (K.obj p))
      (fun {y z} g => by
        change Φ.obj (K.obj p) ◁ Φ.map g ≫ μ Φ (K.obj p) z ≫ Φ.map (β_ (K.obj p) z).hom =
          (μ Φ (K.obj p) y ≫ Φ.map (β_ (K.obj p) y).hom) ≫ Φ.map (g ▷ K.obj p)
        rw [μ_natural_right_assoc, Category.assoc, ← Φ.map_comp, ← Φ.map_comp,
          BraidedCategory.braiding_naturality_right])
      (fun {y z} g => by
        change Φ.obj (K.obj p) ◁ Φ.map g ≫ (β_ (Φ.obj (K.obj p)) (Φ.obj z)).hom ≫
          μ Φ z (K.obj p) = ((β_ (Φ.obj (K.obj p)) (Φ.obj y)).hom ≫ μ Φ y (K.obj p)) ≫
            Φ.map (g ▷ K.obj p)
        rw [BraidedCategory.braiding_naturality_right_assoc, μ_natural_left, Category.assoc])
      (fun q => h₀ p q) y
  exact eq_of_eq_on_pairs_centre hK hL (G := Φ ⋙ tensorRight (Φ.obj y))
    (G' := tensorLeft y ⋙ Φ) (hΦ.comp (hP.2 _)) ((hE.1 _).comp hΦ)
    (fun x => μ Φ x y ≫ Φ.map (β_ x y).hom) (fun x => (β_ (Φ.obj x) (Φ.obj y)).hom ≫ μ Φ y x)
    (fun {x z} f => by
      change Φ.map f ▷ Φ.obj y ≫ μ Φ z y ≫ Φ.map (β_ z y).hom =
        (μ Φ x y ≫ Φ.map (β_ x y).hom) ≫ Φ.map (y ◁ f)
      rw [μ_natural_left_assoc, Category.assoc, ← Φ.map_comp, ← Φ.map_comp,
        BraidedCategory.braiding_naturality_left])
    (fun {x z} f => by
      change Φ.map f ▷ Φ.obj y ≫ (β_ (Φ.obj z) (Φ.obj y)).hom ≫ μ Φ y z =
        ((β_ (Φ.obj x) (Φ.obj y)).hom ≫ μ Φ y x) ≫ Φ.map (y ◁ f)
      rw [BraidedCategory.braiding_naturality_left_assoc, μ_natural_right, Category.assoc])
    (fun p => h₁ p y) x

end Monoidal

section Extension

variable (hK : IsDeligneTensorProduct k (Functor.curry.obj K))
  (hL : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
  (hP : IsRightExactBilinear k (curriedTensor P)) (F : A × B ⥤ Center P)

include hK hL hP in
/-- The values of an extension of the functor underlying a functor of pairs into a Drinfeld centre
carry half-braidings, natural in the object and equal on pairs to the given ones. -/
theorem exists_halfBraidings {e : E ⥤ P} (he : IsRightExactLinear k e)
    (i : K ⋙ e ≅ F ⋙ Center.forget P) :
    ∃ b : ∀ x, HalfBraiding (e.obj x),
      (∀ {x y : E} (f : x ⟶ y) (V : P),
        e.map f ▷ V ≫ ((b y).β V).hom = ((b x).β V).hom ≫ V ◁ e.map f) ∧
      ∀ p V, ((b (K.obj p)).β V).hom = ((conjHalfBraiding (i.app p) (F.obj p).2).β V).hom := by
  let J := fun p => conjHalfBraiding (i.app p) (F.obj p).2
  choose c hc using fun V : P => exists_natIso_of_pairs hK hL (he.comp (hP.2 V)) (he.comp (hP.1 V))
    (NatIso.ofComponents (fun p => (J p).β V) fun {p q} f =>
      conj_square (i.app p) (i.app q) (i.hom.naturality f) ((F.map f).comm V))
  let ψ : ∀ x V, e.obj x ⊗ V ⟶ V ⊗ e.obj x := fun x V => (c V).hom.app x
  have hψ : ∀ {x y : E} (f : x ⟶ y) (V : P), e.map f ▷ V ≫ ψ y V = ψ x V ≫ V ◁ e.map f :=
    fun f V => (c V).hom.naturality f
  have hJ : ∀ p V, ψ (K.obj p) V = ((J p).β V).hom := fun p V => hc V p
  refine ⟨fun x => ⟨fun V => (c V).app x, fun V V' => ?_, fun {V V'} g => ?_⟩, fun f V => hψ f V,
    fun p V => hJ p V⟩
  · exact eq_of_eq_on_pairs hK hL (he.comp (hP.2 (V ⊗ V'))) (he.comp (hP.1 (V ⊗ V')))
      (fun x => ψ x (V ⊗ V'))
      (fun x => (α_ (e.obj x) V V').inv ≫ ψ x V ▷ V' ≫ (α_ V (e.obj x) V').hom ≫
          V ◁ ψ x V' ≫ (α_ V V' (e.obj x)).inv)
      (fun f => hψ f _)
      (fun {x y} f => by
        change e.map f ▷ (V ⊗ V') ≫ (α_ (e.obj y) V V').inv ≫ ψ y V ▷ V' ≫
            (α_ V (e.obj y) V').hom ≫ V ◁ ψ y V' ≫ (α_ V V' (e.obj y)).inv =
          ((α_ (e.obj x) V V').inv ≫ ψ x V ▷ V' ≫ (α_ V (e.obj x) V').hom ≫
            V ◁ ψ x V' ≫ (α_ V V' (e.obj x)).inv) ≫ (V ⊗ V') ◁ e.map f
        simp only [Category.assoc]
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hψ,
          comp_whiskerRight_assoc, associator_naturality_middle_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, hψ,
          MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right])
      (fun p => by
        simp only [hJ]
        exact (J p).monoidal V V') x
  · exact eq_of_eq_on_pairs hK hL (he.comp (hP.2 V)) (he.comp (hP.1 V'))
      (fun x => e.obj x ◁ g ≫ ψ x V') (fun x => ψ x V ≫ g ▷ e.obj x)
      (fun {x y} f => by
        change e.map f ▷ V ≫ e.obj y ◁ g ≫ ψ y V' = (e.obj x ◁ g ≫ ψ x V') ≫ V' ◁ e.map f
        rw [← whisker_exchange_assoc, hψ, Category.assoc])
      (fun {x y} f => by
        change e.map f ▷ V ≫ ψ y V ≫ g ▷ e.obj y = (ψ x V ≫ g ▷ e.obj x) ≫ V' ◁ e.map f
        rw [reassoc_of% (hψ f V), whisker_exchange, Category.assoc])
      (fun p => by
        simp only [hJ]
        exact (J p).naturality g) x

variable [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory E] [K.Monoidal]

include hK hL hP in
/-- A monoidal functor of pairs into a Drinfeld centre, right exact and linear in each variable,
extends to a monoidal functor on a Deligne tensor product. -/
theorem exists_monoidal_extension (hE : IsRightExactBilinear k (curriedTensor E))
    (F : A × B ⥤ DrinfeldCenter P) [m : F.Monoidal]
    (hF : IsRightExactBilinear k (Functor.curry.obj (F ⋙ DrinfeldCenter.forget P))) :
    ∃ (Φ : E ⥤ DrinfeldCenter P) (_ : Φ.Monoidal) (i : K ⋙ Φ ≅ F),
      IsRightExactLinear k (Φ ⋙ DrinfeldCenter.forget P) ∧ NatTrans.IsMonoidal i.hom := by
  let F : A × B ⥤ Center P := F
  let _ : F.Monoidal := m
  obtain ⟨e, he, ⟨i⟩⟩ := exists_comp_iso_of_pairs (T' := F ⋙ Center.forget P) hK hL hF
  obtain ⟨M, hi, hm⟩ := exists_monoidal hK hE hL hP he i
  obtain ⟨b, hb, hbp⟩ := exists_halfBraidings hK hL hP F he i
  let H := Center.liftFunctor e b hb
  let J : ∀ p, H.obj (K.obj p) ⟶ F.obj p := fun p =>
    ⟨i.hom.app p, fun V => (conjHalfBraiding_comm (i.app p) (F.obj p).2 V).trans
      (congrArg (· ≫ V ◁ i.hom.app p) (hbp p V).symm)⟩
  let J' : ∀ p, F.obj p ⟶ H.obj (K.obj p) := fun p =>
    ⟨i.inv.app p, Center.comm_of_inverse (J p) (i.inv.app p) (i.hom_inv_id_app p)
      (i.inv_hom_id_app p)⟩
  have hε₀ : ε e = (ε F).f ≫ i.inv.app _ ≫ e.map (η K) :=
    eq_comp_inv_comp (i.app _) (by rw [← e.map_comp, Functor.Monoidal.ε_η, e.map_id])
      (hi.unit.trans (Category.id_comp (ε F).f))
  have hμ₀ : ∀ p q, μ e (K.obj p) (K.obj q) =
      (i.hom.app p ⊗ₘ i.hom.app q) ≫ (μ F p q).f ≫ i.inv.app (p ⊗ q) ≫ e.map (δ K p q) :=
    fun p q => (eq_comp_inv_comp (i.app _)
      (by rw [← e.map_comp, Functor.Monoidal.μ_δ, e.map_id])
      ((hi.tensor p q).trans (congrArg (_ ≫ ·) (Category.id_comp (μ F p q).f)))).trans
        (Category.assoc _ _ _)
  have hε : ∀ V, ε e ▷ V ≫ ((b (𝟙_ _)).β V).hom =
      ((𝟙_ (Center P)).2.β V).hom ≫ V ◁ ε e := fun V => by
    rw [hε₀]
    exact (ε F ≫ J' _ ≫ H.map (η K)).comm V
  have hμ₁ : ∀ (p : A × B) (y : E) (V : P),
      μ e (K.obj p) y ▷ V ≫ ((b (K.obj p ⊗ y)).β V).hom =
        ((H.obj (K.obj p) ⊗ H.obj y).2.β V).hom ≫ V ◁ μ e (K.obj p) y := fun p y V =>
    eq_of_eq_on_pairs hK hL (G := (e ⋙ tensorLeft (e.obj (K.obj p))) ⋙ tensorRight V)
      (G' := (tensorLeft (K.obj p) ⋙ e) ⋙ tensorLeft V)
      ((he.comp (hP.1 _)).comp (hP.2 V)) (((hE.1 _).comp he).comp (hP.1 V))
      (fun y => μ e (K.obj p) y ▷ V ≫ ((b (K.obj p ⊗ y)).β V).hom)
      (fun y => ((H.obj (K.obj p) ⊗ H.obj y).2.β V).hom ≫ V ◁ μ e (K.obj p) y)
      (fun {y z} g => by
        change (e.obj (K.obj p) ◁ e.map g) ▷ V ≫ μ e (K.obj p) z ▷ V ≫
          ((b (K.obj p ⊗ z)).β V).hom = (μ e (K.obj p) y ▷ V ≫ ((b (K.obj p ⊗ y)).β V).hom) ≫
            V ◁ e.map (K.obj p ◁ g)
        rw [← comp_whiskerRight_assoc, μ_natural_right, comp_whiskerRight_assoc, hb,
          Category.assoc])
      (fun {y z} g => crossing_comp_square ((H.obj (K.obj p) ◁ H.map g).comm V)
        (μ_natural_right e (K.obj p) g))
      (fun q => by
        change μ e (K.obj p) (K.obj q) ▷ V ≫ _ = _ ≫ V ◁ μ e (K.obj p) (K.obj q)
        rw [hμ₀]
        exact ((J p ⊗ₘ J q) ≫ μ F p q ≫ J' (p ⊗ q) ≫ H.map (δ K p q)).comm V) y
  have hμ : ∀ (x y : E) (V : P), μ e x y ▷ V ≫ ((b (x ⊗ y)).β V).hom =
      ((H.obj x ⊗ H.obj y).2.β V).hom ≫ V ◁ μ e x y := fun x y V =>
    eq_of_eq_on_pairs hK hL (G := (e ⋙ tensorRight (e.obj y)) ⋙ tensorRight V)
      (G' := (tensorRight y ⋙ e) ⋙ tensorLeft V)
      ((he.comp (hP.2 _)).comp (hP.2 V)) (((hE.2 _).comp he).comp (hP.1 V))
      (fun x => μ e x y ▷ V ≫ ((b (x ⊗ y)).β V).hom)
      (fun x => ((H.obj x ⊗ H.obj y).2.β V).hom ≫ V ◁ μ e x y)
      (fun {x z} f => by
        change (e.map f ▷ e.obj y) ▷ V ≫ μ e z y ▷ V ≫ ((b (z ⊗ y)).β V).hom =
          (μ e x y ▷ V ≫ ((b (x ⊗ y)).β V).hom) ≫ V ◁ e.map (f ▷ y)
        rw [← comp_whiskerRight_assoc, μ_natural_left, comp_whiskerRight_assoc, hb,
          Category.assoc])
      (fun {x z} f => crossing_comp_square ((H.map f ▷ H.obj y).comm V) (μ_natural_left e f y))
      (fun p => hμ₁ p y V) x
  let mH : H.Monoidal := Center.liftFunctorMonoidal e b hb hε hμ
  let ι : K ⋙ H ≅ F := NatIso.ofComponents (fun p =>
      { hom := J p, inv := J' p
        hom_inv_id := Center.ext _ _ (i.hom_inv_id_app p)
        inv_hom_id := Center.ext _ _ (i.inv_hom_id_app p) })
    (fun f => Center.ext _ _ (i.hom.naturality f))
  have hι : NatTrans.IsMonoidal ι.hom :=
    { unit := Center.ext _ _ (hi.unit.trans (Category.id_comp (ε F).f))
      tensor := fun p q => Center.ext _ _
        ((hi.tensor p q).trans (congrArg (_ ≫ ·) (Category.id_comp (μ F p q).f))) }
  exact ⟨H, mH, ι, he, hι⟩

end Extension

end ComparisonTheorems.MonoidalBimodule

end
