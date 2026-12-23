/-
Two discs that are glued along an annulus.
-/
import Canon.Lemmas.FactorizationHomology.AnnulusLoops

/-!
# Two discs that are glued along an annulus

A braided category `A` acts on itself, and the two copies of `A` are the categories of two discs.  A
disc `a` that is carried round the boundary of one of them runs round all that lies in the other,
and it turns on its way.  So a functor on `A` respects the loops if they become trivial.

* `Supplements.AnnulusTensor.discLoop s`: the loops, where `s` turns the disc.
* `Supplements.AnnulusTensor.map_discLoop_iff`: the functors that respect the loops.
* `Supplements.AnnulusTensor.postcompBalanced_postcomp`: a universal balanced functor over `A`
  followed by a localization, as a universal one that respects loops.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalRightAction PrTensor TensorCat
open FactorizationHomology.Bridge (leftActionOfRight)
open scoped MonoidalLeftAction

noncomputable section

namespace Supplements.AnnulusTensor

attribute [local instance] leftActionOfRight

section Discs

variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] (s : ∀ a : A, a ≅ a)

/-- The disc `a` is turned by `s` and carried round `m` against the double braiding. -/
def discLoop (m a : A) : m ⊗ a ≅ m ⊗ a :=
  whiskerLeftIso m (s a) ≪≫ (β_ m a ≪≫ β_ a m).symm

/-- The loops of a disc are natural in what they enclose. -/
theorem whiskerRight_discLoop {m m' : A} (f : m ⟶ m') (a : A) :
    f ▷ a ≫ (discLoop s m' a).hom = (discLoop s m a).hom ≫ f ▷ a := by
  change f ▷ a ≫ m' ◁ (s a).hom ≫ (β_ m' a ≪≫ β_ a m').inv =
    (m ◁ (s a).hom ≫ (β_ m a ≪≫ β_ a m).inv) ≫ f ▷ a
  rw [← whisker_exchange_assoc]
  simp

/-- The loop of `a` round `m`, moved to the other disc, differs from the loop of `a` there by the
loop of `a` round everything. -/
theorem discLoop_comp_assoc (m a n : A) : (discLoop s m a).hom ⊵ₗ n ≫ (αₗ m a n).hom =
    (α_ n m a).inv ≫ (discLoop s (n ⊗ m) a).hom ≫ (α_ n m a).hom ≫ (αₗ m a n).hom ≫
      m ⊴ₗ (β_ n a ≪≫ β_ a n).hom := by
  have h : n ◁ (β_ m a ≪≫ β_ a m).inv ≫ (αₗ m a n).hom = (α_ n m a).inv ≫
      (β_ (n ⊗ m) a ≪≫ β_ a (n ⊗ m)).inv ≫ (α_ n m a).hom ≫ (αₗ m a n).hom ≫
        (β_ n a ≪≫ β_ a n).hom ▷ m := by
    change n ◁ (β_ m a ≪≫ β_ a m).inv ≫ n ◁ (β_ m a).hom ≫ (α_ n a m).inv = (α_ n m a).inv ≫
      (β_ (n ⊗ m) a ≪≫ β_ a (n ⊗ m)).inv ≫ (α_ n m a).hom ≫
        (n ◁ (β_ m a).hom ≫ (α_ n a m).inv) ≫ (β_ n a ≪≫ β_ a n).hom ▷ m
    simp
  change n ◁ (m ◁ (s a).hom ≫ (β_ m a ≪≫ β_ a m).inv) ≫ (αₗ m a n).hom = (α_ n m a).inv ≫
    ((n ⊗ m) ◁ (s a).hom ≫ (β_ (n ⊗ m) a ≪≫ β_ a (n ⊗ m)).inv) ≫ (α_ n m a).hom ≫
      (αₗ m a n).hom ≫ (β_ n a ≪≫ β_ a n).hom ▷ m
  rw [whiskerLeft_comp, Category.assoc, h, Category.assoc, associator_inv_naturality_right_assoc]

/-- A functor on the discs respects the loops on both sides if it makes them trivial. -/
theorem map_discLoop_iff {L : Type*} [Category* L] (H : A ⥤ L) :
    (∀ m a n : A, H.map ((discLoop s m a).hom ⊵ₗ n) ≫ H.map (αₗ m a n).hom =
      H.map (αₗ m a n).hom ≫ H.map (m ⊴ₗ (β_ n a ≪≫ β_ a n).hom)) ↔
    ∀ m a : A, H.map (discLoop s m a).hom = 𝟙 _ := by
  have h (m a n : A) : H.map ((discLoop s m a).hom ⊵ₗ n) ≫ H.map (αₗ m a n).hom =
      H.map (αₗ m a n).hom ≫ H.map (m ⊴ₗ (β_ n a ≪≫ β_ a n).hom) ↔
      H.map (discLoop s (n ⊗ m) a).hom = 𝟙 _ := by
    let e : (n ⊗ m) ⊗ a ≅ m ⊙ₗ (a ⊙ₗ n) := α_ n m a ≪≫ αₗ m a n ≪≫
      ⟨m ⊴ₗ (β_ n a ≪≫ β_ a n).hom, m ⊴ₗ (β_ n a ≪≫ β_ a n).inv, by simp, by simp⟩
    have h₁ : (discLoop s m a).hom ⊵ₗ n ≫ (αₗ m a n).hom =
        (α_ n m a).inv ≫ (discLoop s (n ⊗ m) a).hom ≫ e.hom := discLoop_comp_assoc s m a n
    have h₂ : (αₗ m a n).hom ≫ m ⊴ₗ (β_ n a ≪≫ β_ a n).hom = (α_ n m a).inv ≫ e.hom := by
      simp [e]
    rw [← Functor.map_comp, ← Functor.map_comp, h₁, h₂, Functor.map_comp,
      Functor.map_comp _ (α_ n m a).inv e.hom, cancel_epi, Functor.map_comp,
      ← cancel_mono (H.map e.hom), Category.id_comp]
  simp only [h]
  refine ⟨fun h' m a => ?_, fun h' m a n => h' _ _⟩
  have h₁ := congrArg H.map (whiskerRight_discLoop s (λ_ m).hom a)
  rw [Functor.map_comp, Functor.map_comp, h', Category.id_comp] at h₁
  exact (cancel_epi (H.map ((λ_ m).hom ▷ a))).1 (h₁.trans (Category.comp_id _).symm)

end Discs

section Localization

variable {k : Type w} [Field k] {A : Type (w + 1)} [Category.{w} A] [MonoidalCategory A]
  [BraidedCategory A]
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalRightAction A N]
  {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
  {Q : Type (w + 1)} [Category.{w} Q] [Preadditive Q] [Linear k Q]
  {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]
  {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a} {E : BraidedModuleCategory A N}

/-- A balanced functor that is isomorphic to one that respects the loops does so too. -/
theorem map_comp_balancing_of_iso {F F' : BalancedFunctor k A M N L} (φ : F ≅ F')
    (h : ∀ m a n, (F.functor.map (Γ m a).hom).app n ≫ (F.balancing m a n).hom =
      (F.balancing m a n).hom ≫ (F.functor.obj m).map (E.aut n a).inv) (m : M) (a : A) (n : N) :
    (F'.functor.map (Γ m a).hom).app n ≫ (F'.balancing m a n).hom =
      (F'.balancing m a n).hom ≫ (F'.functor.obj m).map (E.aut n a).inv := by
  let e := BalancedFunctor.functorIso φ
  have h₁ : (F.balancing m a n).hom ≫ (e.hom.app m).app (n ⊙ᵣ a) =
      (e.hom.app (m ⊙ᵣ a)).app n ≫ (F'.balancing m a n).hom := φ.hom.comm m a n
  have h₂ : (F.functor.map (Γ m a).hom).app n ≫ (e.hom.app (m ⊙ᵣ a)).app n =
      (e.hom.app (m ⊙ᵣ a)).app n ≫ (F'.functor.map (Γ m a).hom).app n :=
    congrArg (fun t => t.app n) (e.hom.naturality (Γ m a).hom)
  rw [← cancel_epi ((e.hom.app (m ⊙ᵣ a)).app n), ← reassoc_of% h₂, ← h₁, reassoc_of% (h m a n),
    ← reassoc_of% h₁]
  exact congrArg _ ((e.hom.app m).naturality (E.aut n a).inv)

/-- Let `B` be a universal balanced functor over `A`, with values in `P`, and let `Z` be a
cocontinuous localization of `P` through which a functor factors if it respects the loops.  Then `B`
followed by `Z` is universal among the balanced functors that respect the loops. -/
theorem postcompBalanced_postcomp {B : BalancedFunctor k A M N P}
    (hB : IsRelativeDeligneKellyProduct k B) [IsLocallyPresentable.{w} L] {Z : P ⥤ Q}
    (hZ : IsCocontinuousLinear k Z) [((Functor.whiskeringLeft P Q L).obj Z).Full]
    [((Functor.whiskeringLeft P Q L).obj Z).Faithful]
    (h : IsCocontinuousBilinear k (B.postcomp Z hZ.isRightExactLinear).functor)
    (hL : ∀ H : P ⥤ L, IsCocontinuousLinear k H → ((∀ m a n,
      H.map ((B.functor.map (Γ m a).hom).app n) ≫ H.map (B.balancing m a n).hom =
        H.map (B.balancing m a n).hom ≫ H.map ((B.functor.obj m).map (E.aut n a).inv)) ↔
      ∃ G : Q ⥤ L, IsCocontinuousLinear k G ∧ Nonempty (Z ⋙ G ≅ H))) :
    (postcompBalanced k L (B.postcomp Z hZ.isRightExactLinear) h).Full ∧
      (postcompBalanced k L (B.postcomp Z hZ.isRightExactLinear) h).Faithful ∧
        ∀ F, (postcompBalanced k L (B.postcomp Z hZ.isRightExactLinear) h).essImage F ↔
          ∀ (m : M) (a : A) (n : N),
            (F.obj.functor.map (Γ m a).hom).app n ≫ (F.obj.balancing m a n).hom =
              (F.obj.balancing m a n).hom ≫ (F.obj.functor.obj m).map (E.aut n a).inv := by
  let C : (cocontinuousLinear k Q L).FullSubcategory ⥤ (cocontinuousLinear k P L).FullSubcategory :=
    ObjectProperty.lift _ ((cocontinuousLinear k Q L).ι ⋙ (Functor.whiskeringLeft P Q L).obj Z)
      fun G => hZ.comp k G.property
  let Φ := postcompBalanced k L B hB.isCocontinuousBilinear
  have i : C ⋙ (cocontinuousLinear k P L).ι ≅
      (cocontinuousLinear k Q L).ι ⋙ (Functor.whiskeringLeft P Q L).obj Z := Iso.refl _
  have e : C ⋙ Φ ≅ postcompBalanced k L (B.postcomp Z hZ.isRightExactLinear) h := Iso.refl _
  have := hB.isEquivalence L
  have := Functor.Full.of_comp_faithful_iso i
  have := Functor.Faithful.of_comp_iso i
  refine ⟨Functor.Full.of_iso e, Functor.Faithful.of_iso e, fun F => ⟨?_, fun hF => ?_⟩⟩
  · rintro ⟨G, ⟨φ⟩⟩
    exact map_comp_balancing_of_iso ((cocontinuousBalanced k A M N L).ι.mapIso φ)
      ((hL (Z ⋙ G.obj) (hZ.comp k G.property)).2 ⟨G.obj, G.property, ⟨Iso.refl _⟩⟩)
  · obtain ⟨H, ⟨φ⟩⟩ := Functor.EssSurj.mem_essImage Φ F
    obtain ⟨G, hG, ⟨ψ⟩⟩ := (hL H.obj H.property).1
      (map_comp_balancing_of_iso ((cocontinuousBalanced k A M N L).ι.mapIso φ.symm) hF)
    exact ⟨⟨G, hG⟩, ⟨e.symm.app _ ≪≫ Φ.mapIso (ObjectProperty.isoMk _ ψ) ≪≫ φ⟩⟩

end Localization

end Supplements.AnnulusTensor

end
