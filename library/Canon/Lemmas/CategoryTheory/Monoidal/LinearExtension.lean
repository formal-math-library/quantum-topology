/-
Linearity of extended evaluations, as used to find duals in rigid symmetric monoidal categories.
-/
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Linearity of extended evaluations

Let `Pre` be a monoidal functor of symmetric monoidal categories, which in the application is
restriction of functors along an exterior product, and let `T` and `S` be monoidal endofunctors
that commute with it, in the application restriction along translations.  An evaluation
`a ⊗ G ⟶ M₁` below gives a transformation `L : a ⊗ H ⟶ M` and a linearity map `ℓ : T H ⟶ a ⊗ H`
above, and these are compatible with the linearity of `M` as soon as `Pre` is injective on the
maps concerned.

The second result is the triangle that this compatibility gives: it makes the composite
coevaluation and evaluation satisfy one triangle identity up to an automorphism.

## Main results

* `CategoryTheory.exists_linear_lifts`: the compatible lifts.
* `CategoryTheory.isIso_leftTriangle_of_linear`: the triangle.
* `CategoryTheory.exists_exactPairing_of_isIso_leftTriangle`: an invertible triangle gives a dual
  once idempotents split.
-/

universe v v' u u'

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A compatible pair of lifts of an evaluation along a monoidal functor. -/
theorem exists_linear_lifts {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [SymmetricCategory B] {K : Type u'} [Category.{v'} K] [MonoidalCategory K]
    [SymmetricCategory K] (Pre : B ⥤ K) [Pre.Braided] (T : B ⥤ B) [T.Monoidal]
    (S : K ⥤ K) [S.Braided] (w : T ⋙ Pre ⟶ Pre ⋙ S) [NatTrans.IsMonoidal w]
    {a M H : B} {a' N G M₁ : K} (ct : T.obj a ≅ a) (c : Pre.obj a ≅ a') (cs : S.obj a' ≅ a')
    (hw : w.app a ≫ S.map c.hom ≫ cs.hom = Pre.map ct.hom ≫ c.hom)
    (φH : Pre.obj H ≅ N ⊗ G) (φM : Pre.obj M ≅ N ⊗ M₁) (ev : a' ⊗ G ⟶ M₁)
    (ζ : S.obj N ≅ a' ⊗ N) (g : S.obj G ≅ G) (m₁ : S.obj M₁ ≅ M₁)
    (hev : μ S a' G ≫ S.map ev ≫ m₁.hom = (cs.hom ⊗ₘ g.hom) ≫ ev)
    (ψ : T.obj M ⟶ a ⊗ M)
    (hψ : Pre.map ψ ≫ δ Pre a M ≫ (c.hom ⊗ₘ φM.hom) =
      w.app M ≫ S.map φM.hom ≫ δ S N M₁ ≫ (ζ.hom ⊗ₘ m₁.hom) ≫ (α_ a' N M₁).hom)
    (surjL : Function.Surjective fun x : a ⊗ H ⟶ M => Pre.map x)
    (surjl : Function.Surjective fun x : T.obj H ⟶ a ⊗ H => Pre.map x)
    (inj : Function.Injective fun x : a ⊗ T.obj H ⟶ a ⊗ M => Pre.map x) :
    ∃ (L : a ⊗ H ⟶ M) (l : T.obj H ⟶ a ⊗ H),
      μ Pre a H ≫ Pre.map L ≫ φM.hom = (c.hom ⊗ₘ φH.hom) ≫ (α_ a' N G).inv ≫
        (β_ a' N).hom ▷ G ≫ (α_ N a' G).hom ≫ N ◁ ev ∧
      a ◁ l ≫ (α_ a a H).inv ≫ (β_ a a).hom ▷ H ≫ (α_ a a H).hom ≫ a ◁ L =
        ct.inv ▷ T.obj H ≫ μ T a H ≫ T.map L ≫ ψ := by
  obtain ⟨L, hL : Pre.map L = _⟩ := surjL (δ Pre a H ≫ (c.hom ⊗ₘ φH.hom) ≫ (α_ a' N G).inv ≫
    (β_ a' N).hom ▷ G ≫ (α_ N a' G).hom ≫ N ◁ ev ≫ φM.inv)
  obtain ⟨l, hl : Pre.map l = _⟩ := surjl (w.app H ≫ S.map φH.hom ≫ δ S N G ≫
    (ζ.hom ⊗ₘ g.hom) ≫ (α_ a' N G).hom ≫ (c.inv ⊗ₘ φH.inv) ≫ μ Pre a H)
  have hL' : μ Pre a H ≫ Pre.map L ≫ φM.hom = (c.hom ⊗ₘ φH.hom) ≫ (α_ a' N G).inv ≫
        (β_ a' N).hom ▷ G ≫ (α_ N a' G).hom ≫ N ◁ ev := by
    rw [hL]; simp
  refine ⟨L, l, hL', inj ?_⟩
  rw [← cancel_mono (δ Pre a M ≫ (c.hom ⊗ₘ φM.hom)), ← cancel_epi (μ Pre a (T.obj H))]
  simp only [Functor.map_comp, Category.assoc]
  rw [hψ]
  have hwμ : μ Pre (T.obj a) (T.obj H) ≫ Pre.map (μ T a H) ≫ w.app (a ⊗ H) =
      (w.app a ⊗ₘ w.app H) ≫ μ S (Pre.obj a) (Pre.obj H) ≫ S.map (μ Pre a H) := by
    simpa using NatTrans.IsMonoidal.tensor (τ := w) a H
  have hwL := w.naturality L
  simp only [Functor.comp_obj, Functor.comp_map] at hwL
  have hcoh : μ Pre a (T.obj H) ≫ Pre.map (a ◁ l ≫ (α_ a a H).inv ≫ (β_ a a).hom ▷ H ≫
      (α_ a a H).hom ≫ a ◁ L) ≫ δ Pre a M ≫ (c.hom ⊗ₘ φM.hom) =
        (c.hom ⊗ₘ (w.app H ≫ S.map φH.hom ≫ δ S N G ≫ (ζ.hom ⊗ₘ g.hom))) ≫
          (α_ a' (a' ⊗ N) G).inv ≫ (β_ a' (a' ⊗ N)).hom ▷ G ≫ (α_ (a' ⊗ N) a' G).hom ≫
            (a' ⊗ N) ◁ ev ≫ (α_ a' N M₁).hom := by
    have hswap : ∀ {X Y Z : B}, μ Pre X (Y ⊗ Z) ≫ Pre.map ((α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫
        (α_ Y X Z).hom) = Pre.obj X ◁ δ Pre Y Z ≫ (α_ _ _ _).inv ≫
          (β_ (Pre.obj X) (Pre.obj Y)).hom ▷ Pre.obj Z ≫ (α_ _ _ _).hom ≫
            Pre.obj Y ◁ μ Pre X Z ≫ μ Pre Y (X ⊗ Z) := by
      intro X Y Z
      rw [Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_associator_inv,
        Functor.Monoidal.map_whiskerRight, Functor.map_braiding, Functor.Monoidal.map_associator]
      simp only [Category.assoc, comp_whiskerRight, Functor.Monoidal.μ_δ_assoc,
        Functor.Monoidal.whiskerRight_μ_δ_assoc]
    have hleft : ∀ {X Y Z : B} (u : Y ⟶ Z),
        μ Pre X Y ≫ Pre.map (X ◁ u) = Pre.obj X ◁ Pre.map u ≫ μ Pre X Z :=
      fun u => (Functor.LaxMonoidal.μ_natural_right Pre _ u).symm
    simp only [Functor.map_comp, Category.assoc] at hswap ⊢
    rw [reassoc_of% hleft l, reassoc_of% hswap (X := a) (Y := a) (Z := H), reassoc_of% hleft L,
      Functor.Monoidal.μ_δ_assoc, tensorHom_def' c.hom φM.hom,
      ← MonoidalCategory.whiskerLeft_comp_assoc (Pre.obj a) (μ Pre a H),
      ← MonoidalCategory.whiskerLeft_comp_assoc (Pre.obj a) _ φM.hom, Category.assoc, hL', hl]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hconj : ∀ {A A' P P' : K} (x : A ≅ A') (f : P ≅ P'),
        A ◁ (x.inv ⊗ₘ f.inv) ≫ (α_ A A P).inv ≫ (β_ A A).hom ▷ P ≫ (α_ A A P).hom ≫
            A ◁ (x.hom ⊗ₘ f.hom) =
          x.hom ▷ (A' ⊗ P') ≫ (α_ A' A' P').inv ≫ (β_ A' A').hom ▷ P' ≫ (α_ A' A' P').hom ≫
            x.inv ▷ (A' ⊗ P') := by
      intro A A' P P' x f
      have h₁ : A ◁ (x.inv ⊗ₘ f.inv) =
          x.hom ▷ (A' ⊗ P') ≫ (x.inv ⊗ₘ (x.inv ⊗ₘ f.inv)) := by
        simp [tensorHom_def, ← comp_whiskerRight_assoc]
      have h₂ : A ◁ (x.hom ⊗ₘ f.hom) =
          (x.hom ⊗ₘ (x.hom ⊗ₘ f.hom)) ≫ x.inv ▷ (A' ⊗ P') := by
        simp [tensorHom_def']
      rw [h₁, Category.assoc, associator_inv_naturality_assoc]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality,
        h₂, ← associator_naturality_assoc, tensorHom_comp_tensorHom_assoc]
      simp
    simp only [Functor.Monoidal.whiskerLeft_μ_δ_assoc]
    rw [reassoc_of% hconj c φH, tensorHom_def' c.hom]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)))
    rw [← MonoidalCategory.whiskerLeft_comp_assoc (Pre.obj a) (α_ a' N G).inv,
      ← MonoidalCategory.whiskerLeft_comp_assoc (Pre.obj a) _ (α_ N a' G).hom,
      ← MonoidalCategory.whiskerLeft_comp_assoc (Pre.obj a) _ (N ◁ ev),
      ← whisker_exchange_assoc c.inv, ← comp_whiskerRight, Iso.inv_hom_id,
      id_whiskerRight, Category.comp_id, whisker_exchange_assoc c.hom]
    refine congrArg (_ ≫ ·) ?_
    rw [BraidedCategory.braiding_tensor_right_hom]
    monoidal
  simp only [Functor.map_comp, Category.assoc] at hcoh
  rw [hcoh]
  rw [reassoc_of% hwL]
  have hSswap : ∀ {X Y Z : K}, μ S X (Y ⊗ Z) ≫ S.map ((α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫
      (α_ Y X Z).hom) = S.obj X ◁ δ S Y Z ≫ (α_ _ _ _).inv ≫
        (β_ (S.obj X) (S.obj Y)).hom ▷ S.obj Z ≫ (α_ _ _ _).hom ≫
          S.obj Y ◁ μ S X Z ≫ μ S Y (X ⊗ Z) := by
    intro X Y Z
    rw [Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_associator_inv,
      Functor.Monoidal.map_whiskerRight, Functor.map_braiding, Functor.Monoidal.map_associator]
    simp only [Category.assoc, comp_whiskerRight, Functor.Monoidal.μ_δ_assoc,
      Functor.Monoidal.whiskerRight_μ_δ_assoc]
  simp only [Functor.map_comp] at hSswap
  have hS := congrArg S.map hL'
  simp only [Functor.map_comp] at hS
  have hsrc : μ Pre a (T.obj H) ≫ Pre.map (ct.inv ▷ T.obj H) =
      Pre.map ct.inv ▷ Pre.obj (T.obj H) ≫ μ Pre (T.obj a) (T.obj H) :=
    (μ_natural_left Pre ct.inv (T.obj H)).symm
  have hc : Pre.map ct.inv ≫ w.app a ≫ S.map c.hom = c.hom ≫ cs.inv := by
    rw [← cancel_mono cs.hom]
    simp [hw, ← Functor.map_comp_assoc]
  rw [reassoc_of% hsrc, reassoc_of% hwμ, reassoc_of% hS,
    ← Functor.LaxMonoidal.μ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    ← tensorHom_id (Pre.map ct.inv), tensorHom_comp_tensorHom_assoc, Category.id_comp, hc,
    reassoc_of% hSswap (X := a') (Y := N) (Z := G), ← reassoc_of% μ_natural_right S N ev,
    Functor.Monoidal.μ_δ_assoc, ← id_tensorHom (S.obj a') (δ S N G),
    tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have hmid : S.obj N ◁ μ S a' G ≫ S.obj N ◁ S.map ev ≫ (ζ.hom ⊗ₘ m₁.hom) =
      (ζ.hom ⊗ₘ (cs.hom ⊗ₘ g.hom)) ≫ (a' ⊗ N) ◁ ev := by
    rw [← id_tensorHom, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hev]
    simp
  rw [reassoc_of% hmid, ← associator_naturality_assoc, ← tensorHom_id (β_ (S.obj a') _).hom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, ← BraidedCategory.braiding_naturality,
    show ((cs.hom ⊗ₘ ζ.hom) ≫ (β_ a' (a' ⊗ N)).hom ⊗ₘ g.hom) =
      ((cs.hom ⊗ₘ ζ.hom) ⊗ₘ g.hom) ≫ (β_ a' (a' ⊗ N)).hom ▷ G by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]]
  simp only [Category.assoc]
  rw [← associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc]
  simp

/-- The triangle of a linear evaluation. -/
theorem isIso_leftTriangle_of_linear {A : Type u} [Category.{v} A] [MonoidalCategory A]
    [SymmetricCategory A] {a b : A} {hp hq mp mq md : A} (ε : md ⟶ 𝟙_ A)
    (Lp : a ⊗ hp ⟶ mp) (Lq : a ⊗ hq ⟶ mq) (Ld : a ⊗ b ⟶ md) (l : hq ⟶ a ⊗ b)
    (Hf : hp ⟶ hq) (Mf : mp ⟶ mq) (ψ : mq ⟶ a ⊗ md) (e : 𝟙_ A ⟶ hp)
    (nat : a ◁ Hf ≫ Lq = Lp ≫ Mf)
    (lin : a ◁ l ≫ (α_ a a b).inv ≫ (β_ a a).hom ▷ b ≫ (α_ a a b).hom ≫ a ◁ Ld = Lq ≫ ψ)
    (hiso : IsIso (a ◁ e ≫ Lp ≫ Mf ≫ ψ ≫ a ◁ ε)) :
    IsIso ((λ_ a).inv ≫ (e ≫ Hf ≫ l) ▷ a ≫ (α_ a b a).hom ≫ a ◁ ((β_ b a).hom ≫ Ld ≫ ε)) := by
  have key : ∀ (x : 𝟙_ A ⟶ a ⊗ b) (y : a ⊗ b ⟶ 𝟙_ A),
      (λ_ a).inv ≫ x ▷ a ≫ (α_ a b a).hom ≫ a ◁ ((β_ b a).hom ≫ y) =
        (ρ_ a).inv ≫ a ◁ x ≫ (α_ a a b).inv ≫ (β_ a a).hom ▷ b ≫ (α_ a a b).hom ≫ a ◁ y := by
    intro x y
    have h : (λ_ a).inv ≫ x ▷ a = (ρ_ a).inv ≫ a ◁ x ≫ (β_ a (a ⊗ b)).hom := by
      rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
      simp
    rw [reassoc_of% h, BraidedCategory.braiding_tensor_right_hom]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc a (β_ a b).hom (β_ b a).hom,
      SymmetricCategory.symmetry]
    simp
  rw [key]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% lin, reassoc_of% nat]
  exact (isIso_comp_left_iff (ρ_ a).inv _).2 hiso

/-- A coevaluation and an evaluation with one invertible triangle composite give a dual, once
idempotents split. -/
theorem exists_exactPairing_of_isIso_leftTriangle {A : Type u} [Category.{v} A]
    [MonoidalCategory A] [IsIdempotentComplete A] {a b : A} (η : 𝟙_ A ⟶ a ⊗ b)
    (ε : b ⊗ a ⟶ 𝟙_ A) [IsIso ((λ_ a).inv ≫ η ▷ a ≫ (α_ a b a).hom ≫ a ◁ ε)] :
    ∃ b' : A, Nonempty (ExactPairing a b') := by
  let T : a ⟶ a := ((λ_ a).inv ≫ η ▷ a ≫ (α_ a b a).hom ≫ a ◁ ε) ≫ (ρ_ a).hom
  let η' : 𝟙_ A ⟶ a ⊗ b := η ≫ inv T ▷ b
  have hT : η' ▷ a ⊗≫ a ◁ ε = (λ_ a).hom ≫ (ρ_ a).inv := by
    calc
      η' ▷ a ⊗≫ a ◁ ε = η ▷ a ⊗≫ ((inv T) ▷ (b ⊗ a) ≫ a ◁ ε) := by
        simp only [η']; monoidal
      _ = (η ▷ a ⊗≫ a ◁ ε) ≫ inv T ▷ 𝟙_ A := by
        rw [← whisker_exchange]; monoidal
      _ = (λ_ a).hom ≫ (T ≫ inv T) ≫ (ρ_ a).inv := by
        simp only [T]; monoidal
      _ = _ := by simp
  let Q : b ⟶ b := (ρ_ b).inv ≫ (b ◁ η' ⊗≫ ε ▷ b) ≫ (λ_ b).hom
  have hQε : Q ▷ a ≫ ε = ε := by
    calc
      Q ▷ a ≫ ε = 𝟙 _ ⊗≫ b ◁ η' ▷ a ⊗≫ (ε ▷ (b ⊗ a) ≫ 𝟙_ A ◁ ε) ⊗≫ 𝟙 _ := by
        simp only [Q]; monoidal
      _ = 𝟙 _ ⊗≫ b ◁ (η' ▷ a ⊗≫ a ◁ ε) ⊗≫ ε ▷ 𝟙_ A ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [hT]; monoidal
  have hQ : Q ≫ Q = Q := by
    calc
      Q ≫ Q = 𝟙 _ ⊗≫ ((Q ▷ 𝟙_ A) ≫ b ◁ η') ⊗≫ ε ▷ b ⊗≫ 𝟙 _ := by
        simp only [Q]; monoidal
      _ = 𝟙 _ ⊗≫ b ◁ η' ⊗≫ (Q ▷ a ≫ ε) ▷ b ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [hQε]; simp only [Q]; monoidal
  obtain ⟨b', i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split b Q hQ
  refine ⟨b', ⟨{
    coevaluation' := η' ≫ a ◁ p
    evaluation' := i ▷ a ≫ ε
    coevaluation_evaluation' := ?_
    evaluation_coevaluation' := ?_ }⟩⟩
  · calc
      _ = 𝟙 _ ⊗≫ b' ◁ η' ⊗≫ ((b' ⊗ a) ◁ p ≫ (i ▷ a) ▷ b') ⊗≫ ε ▷ b' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (b' ◁ η' ≫ i ▷ (a ⊗ b)) ⊗≫ ((b ⊗ a) ◁ p ≫ ε ▷ b') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = (ρ_ b').hom ≫ (i ≫ Q ≫ p) ≫ (λ_ b').inv := by
        rw [whisker_exchange, whisker_exchange]; simp only [Q]; monoidal
      _ = _ := by rw [← hpi]; simp [reassoc_of% hip]
  · calc
      _ = 𝟙 _ ⊗≫ η' ▷ a ⊗≫ a ◁ ((p ≫ i) ▷ a ≫ ε) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η' ▷ a ⊗≫ a ◁ ε) ⊗≫ 𝟙 _ := by rw [hpi, hQε]; monoidal
      _ = _ := by rw [hT]; monoidal

end CategoryTheory
