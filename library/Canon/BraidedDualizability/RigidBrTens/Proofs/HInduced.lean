/-
Composites of 3-morphisms along an object exist.
-/
import Canon.BraidedDualizability.Base.Proofs.CenteredHom
import Canon.BraidedDualizability.RigidBrTens.Proofs.HCompositeForward
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.Horizontal

/-!
# Functors induced on composites along an object

Two centered bimodule functors induce a centered bimodule functor between composites of their
sources and of their targets along the middle braided tensor category: read in the other
part of the library the composites are horizontal compositions, along which a functor extends.

* `BraidedDualizability.exists_isHInducedFunctor`: the induced functor exists.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.13.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

open Canon.Bridge.PrTensorCells

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal brBraided bimoduleCategory carrier_monoidalPreadditive
  carrier_monoidalLinear leftFunctorMonoidal rightFunctorMonoidal algLeftMonoidal algRightMonoidal
  PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CenteredBimod.leftAction PrTensor.CenteredBimod.rightAction
  PrTensor.CentralAlg.Composite.monoidal

/-- Two pairs of inverse morphisms cancel in the two variables of a bifunctor. -/
theorem map_pair_cancel {K L V : Type*} [Category K] [Category L] [Category V] (T : K ⥤ L ⥤ V)
    {m m' : K} {f : m ⟶ m'} {f' : m' ⟶ m} (hf : f ≫ f' = 𝟙 m) {n n' : L} {g : n ⟶ n'}
    {g' : n' ⟶ n} (hg : g ≫ g' = 𝟙 n) :
    ((T.map f).app n ≫ (T.obj m').map g) ≫ (T.map f').app n' ≫ (T.obj m).map g' =
      𝟙 ((T.obj m).obj n) := by
  rw [Category.assoc, NatTrans.naturality_assoc, ← Functor.map_comp, hg,
    CategoryTheory.Functor.map_id, Category.comp_id, ← NatTrans.comp_app, ← Functor.map_comp, hf,
    CategoryTheory.Functor.map_id, NatTrans.id_app]

/-- A square of lineators, read through the inverses. -/
theorem lineator_back {K : Type*} [Category K] {s a b d x y y' z : K} {μ : a ⟶ b}
    {δ : b ⟶ a} {hl : b ⟶ d} {hl' : d ⟶ b} {e' : d ⟶ s} {xe : a ⟶ x} {l : z ≅ x} {p : z ⟶ y}
    {q : y ⟶ s} {p' : s ⟶ y'} {q' : y' ⟶ z} (w : μ ≫ hl ≫ e' = xe ≫ l.inv ≫ p ≫ q)
    (hδ : δ ≫ μ = 𝟙 b) (hh : hl' ≫ hl = 𝟙 d) (hD : (p ≫ q) ≫ p' ≫ q' = 𝟙 z) :
    hl' ≫ δ ≫ xe = e' ≫ p' ≫ q' ≫ l.hom := by
  have e : xe = μ ≫ hl ≫ e' ≫ p' ≫ q' ≫ l.hom := by
    rw [reassoc_of% w]
    simp only [Category.assoc] at hD
    rw [reassoc_of% hD, Iso.inv_hom_id, Category.comp_id]
  rw [e, reassoc_of% hδ, reassoc_of% hh]

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M M' : PrTensor.CenteredBimod C₁ D₁}
  {N N' : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q Q' : PrTensor.CenteredBimod CC DD}

/-- Any two centered bimodule functors induce a centered bimodule functor between composites
along the middle braided tensor category. -/
theorem exists_isHInducedFunctor (c : PrTensor.CenteredBimod.HComposite M N cC cD Q)
    (c' : PrTensor.CenteredBimod.HComposite M' N' cC cD Q') (F : M ⟶ M') (G : N ⟶ N') :
    ∃ H : Q ⟶ Q', PrTensor.CenteredBimod.IsHInducedFunctor c c' F G H := by
  obtain ⟨H, ⟨φ⟩⟩ := Canon.exists_isHorizontallyInduced (hcompositeForward c)
    (hcompositeForward c') (centeredHom F) (centeredHom G)
  refine ⟨centeredHomBack H, φ.iso, fun {m m' n n'} f g => φ.naturality f g,
    fun m a n => φ.balance m a n, fun c₁ c₂ m n => ?_, fun m n d₁ d₂ => ?_⟩
  · refine lineator_back (φ.leftAction (c₁, c₂) m n)
      (Functor.LeftLinear.δₗ_comp_μₗ H.functor.toFunctor _ _)
      ((H.functor.toFunctor.map_comp _ _).symm.trans ((congrArg _ (Iso.hom_inv_id _)).trans
        (H.functor.toFunctor.map_id _))) ?_
    exact map_pair_cancel c'.functor.functor (Functor.LeftLinear.μₗ_comp_δₗ _ _ _)
      (Functor.LeftLinear.μₗ_comp_δₗ _ _ _)
  · refine lineator_back (φ.rightAction m n (d₁, d₂))
      (Functor.RightLinear.δᵣ_comp_μᵣ H.functor.toFunctor _ _)
      ((H.functor.toFunctor.map_comp _ _).symm.trans ((congrArg _ (Iso.hom_inv_id _)).trans
        (H.functor.toFunctor.map_id _))) ?_
    exact map_pair_cancel c'.functor.functor (Functor.RightLinear.μᵣ_comp_δᵣ _ _ _)
      (Functor.RightLinear.μᵣ_comp_δᵣ _ _ _)

end BraidedDualizability
