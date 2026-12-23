import Canon.Lemmas.Bimod.TensorPi
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# A bimodule with a dual over a finite algebra is finite

Let `A` be an algebra of a monoidal category and `M`, `N` two `A`-`A`-bimodules forming an exact
pairing in the monoidal category of bimodules under `⊗_A`.

* `Bimod.id_eq_of_exactPairing`: if a morphism `t : 𝟙 ⟶ M ⊗ N` lifts the coevaluation at the unit
  of `A` through the quotient morphism `M ⊗ N ⟶ M ⊗_A N`, the identity of the underlying object
  of `M` factors as `m ↦ t ⊗ m ↦ M ⊗ ev ↦ action`.
* `Bimod.finite_of_exactPairing`: over a field `k`, if `A` is finite-dimensional then so is the
  underlying vector space of `M`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits MonObj

namespace Bimod

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Bookkeeping for `Bimod.id_eq_of_exactPairing`: an identity morphism rewritten through a
zigzag identity and five commuting squares. -/
theorem id_eq_of_squares {D : Type*} [Category D]
    {MX IM AM' AM P1 P2 P3 Q1 Q2 Q3 Q4 Q5 : D}
    (l : MX ⟶ IM) (l' : IM ⟶ MX) (uη : IM ⟶ AM') (πAM : AM' ⟶ AM) (lu : AM ⟶ MX)
    (ruinv : MX ⟶ P3) (wR : AM ⟶ P1) (as : P1 ⟶ P2) (wL : P2 ⟶ P3)
    (ru : P3 ⟶ MX) (tM : IM ⟶ Q1) (πMN : Q1 ⟶ Q2) (ηM : AM' ⟶ Q2) (π2 : Q2 ⟶ P1) (a : Q1 ⟶ Q3)
    (Mπ : Q3 ⟶ Q4) (π3 : Q4 ⟶ P2) (Mε : Q4 ⟶ Q5) (π4 : Q5 ⟶ P3) (act : Q5 ⟶ MX)
    (hl : l ≫ l' = 𝟙 MX) (hu : uη ≫ πAM ≫ lu = l') (hr : ruinv ≫ ru = 𝟙 MX)
    (hz : wR ≫ as ≫ wL = lu ≫ ruinv)
    (e1 : πAM ≫ wR = ηM ≫ π2) (e0 : uη ≫ ηM = tM ≫ πMN) (e2 : πMN ≫ π2 ≫ as = a ≫ Mπ ≫ π3)
    (e3 : π3 ≫ wL = Mε ≫ π4) (e4 : π4 ≫ ru = act) :
    𝟙 MX = l ≫ tM ≫ a ≫ Mπ ≫ Mε ≫ act := by
  have h : 𝟙 MX = l ≫ uη ≫ πAM ≫ (wR ≫ as ≫ wL) ≫ ru := by
    rw [hz, Category.assoc, hr, Category.comp_id, hu, hl]
  rw [h]
  simp only [Category.assoc]
  rw [reassoc_of% e1, reassoc_of% e0, reassoc_of% e2, reassoc_of% e3, e4]

attribute [local instance] Bimod.monBicategory

variable {A : Mon C} (M N : EndMonoidal A) [ExactPairing M N]

/-- The second zigzag identity of an exact pairing of bimodules, on underlying morphisms. -/
theorem whiskerRight_coevaluation_associator_whiskerLeft_evaluation :
    (whiskerRight (η_ M N) M).hom ≫ (associatorBimod M N M).hom.hom ≫
        (whiskerLeft M (ε_ M N)).hom =
      (leftUnitorBimod M).hom.hom ≫ (rightUnitorBimod M).inv.hom :=
  congrArg Bimod.Hom.hom (ExactPairing.evaluation_coevaluation M N)

/-- A bimodule `M` with a right dual `N`: if `t : 𝟙 ⟶ M ⊗ N` lifts the coevaluation at the unit
of the algebra through the quotient morphism `M ⊗ N ⟶ M ⊗_A N`, the identity of the underlying
object of `M` factors through `t ⊗ M`, the evaluation and the right action. -/
theorem id_eq_of_exactPairing (t : 𝟙_ C ⟶ M.X ⊗ N.X)
    (ht : t ≫ tensorπ M N = η[A.X] ≫ (η_ M N).hom) :
    𝟙 M.X = (λ_ M.X).inv ≫ t ▷ M.X ≫ (α_ M.X N.X M.X).hom ≫
      M.X ◁ tensorπ N M ≫ M.X ◁ (ε_ M N).hom ≫ M.actRight := by
  exact id_eq_of_squares (λ_ M.X).inv (λ_ M.X).hom (η[A.X] ▷ M.X) (tensorπ (regular A) M)
    (leftUnitorBimod M).hom.hom (rightUnitorBimod M).inv.hom _ _ _ (rightUnitorBimod M).hom.hom
    (t ▷ M.X) (tensorπ M N ▷ M.X) ((η_ M N).hom ▷ M.X) (tensorπ (M.tensorBimod N) M) _ _
    (tensorπ M (N.tensorBimod M)) _ (tensorπ M (regular A)) _
    (Iso.inv_hom_id _)
    ((congrArg (η[A.X] ▷ M.X ≫ ·) (tensorπ_leftUnitor_hom M)).trans M.one_actLeft)
    (congrArg Bimod.Hom.hom (rightUnitorBimod M).inv_hom_id)
    (whiskerRight_coevaluation_associator_whiskerLeft_evaluation M N)
    (tensorπ_whiskerRight_hom (η_ M N) M)
    ((comp_whiskerRight (η[A.X]) ((η_ M N).hom) M.X).symm.trans
      ((congrArg (fun f => f ▷ M.X) ht.symm).trans (comp_whiskerRight t (tensorπ M N) M.X)))
    (tensorπ_tensorπ_associator_hom M N M) (tensorπ_whiskerLeft_hom M (ε_ M N))
    (tensorπ_rightUnitor_hom M)

end General

section ModuleCat

variable {k : Type w} [Field k]
  [∀ X : ModuleCat.{w} k, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] Bimod.monBicategory

/-- Over a field, a bimodule over a finite-dimensional algebra that has a dual for the tensor
product over the algebra is finite-dimensional. -/
theorem finite_of_exactPairing {A : Mon (ModuleCat.{w} k)} [Module.Finite k A.X]
    (M N : EndMonoidal A) [ExactPairing M N] : Module.Finite k M.X := by
  have hsurj : Function.Surjective (tensorπ M N).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨x, hx⟩ := hsurj ((η_ M N).hom.hom ((η[A.X]).hom (1 : k)))
  let t : 𝟙_ (ModuleCat.{w} k) ⟶ M.X ⊗ N.X := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
  have ht : t ≫ tensorπ M N = η[A.X] ≫ (η_ M N).hom := by
    ext
    simp [t, hx]
    rfl
  have hid := id_eq_of_exactPairing M N t ht
  let G : (M.X ⊗ N.X) ⊗ M.X ⟶ M.X :=
    (α_ M.X N.X M.X).hom ≫ M.X ◁ tensorπ N M ≫ M.X ◁ (ε_ M N).hom ≫ M.actRight
  have hm : ∀ m : M.X, m = G.hom (TensorProduct.tmul k x m) := by
    intro m
    have h := congrArg (fun f => f.hom m) hid
    have ht1 : t.hom (1 : k) = x := one_smul k x
    change m = G.hom (TensorProduct.tmul k (t.hom 1) m) at h
    rw [ht1] at h
    exact h
  have key : ∀ y : TensorProduct k M.X N.X, ∃ W : Submodule k M.X, W.FG ∧
      ∀ m : M.X, G.hom (TensorProduct.tmul k y m) ∈ W := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨⊥, Submodule.fg_bot, fun m => by simp⟩
    | tmul a b =>
      refine ⟨LinearMap.range (M.actRight.hom ∘ₗ TensorProduct.mk k M.X A.X a), ?_, fun m => ?_⟩
      · rw [LinearMap.range_eq_map]
        exact (Module.Finite.fg_top).map _
      · exact ⟨(ε_ M N).hom.hom ((tensorπ N M).hom (TensorProduct.tmul k b m)), rfl⟩
    | add y z hy hz =>
      obtain ⟨W1, h1, h1'⟩ := hy
      obtain ⟨W2, h2, h2'⟩ := hz
      exact ⟨W1 ⊔ W2, h1.sup h2, fun m => by
        rw [TensorProduct.add_tmul, map_add]
        exact Submodule.add_mem_sup (h1' m) (h2' m)⟩
  obtain ⟨W, hW, hW'⟩ := key x
  have hWtop : W = ⊤ := eq_top_iff.mpr fun m _ => by rw [hm m]; exact hW' m
  exact ⟨hWtop ▸ hW⟩

end ModuleCat

end Bimod
