/-
The selection by loops at the halves of a cap of the evaluation.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.EvaluationDual
import Canon.FusionFieldTheory.Proofs.Boundary.RegularSelectedLoops
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularSimple

/-!
# The selection by loops at a cap

In a reading, let `c` be a left adjoint of the evaluation of `Vec_G^ω` and `u`, `u'` halves
between `c` and the regular boundary whose classes in the composite are a simple object and a
functional of dimension one at one line, as are those of a cap with trivial zigzag. When loops
absorb translations by pairs with second degree `g` at images of the halves and act as `G`, the
actions carried back select an invertible endomorphism of `c` through which all fixed
transformations into the composite of the halves factor, and span its endomorphisms.

* `FusionFieldTheory.Boundary.exists_selected_cap_loops`: **the selection at a cap.**
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat TensorCat.FinBimodCat
  TensorCat.VecG MonoidalOpposite
open FusionFieldTheory.Dualizable (HomTransfer)
open scoped Bicategory CategoryTheory.MonoidalCategory.MonoidalRightAction

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {k : Type} [Field k] [PerfectField k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} [IsSemisimple (VecG.finTensorCat k ω).carrier]
  {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁] (R : Dualizable.TCReading k B₁)
  {c : FinBimodCat k (vect k) E} {Q : FinBimodCat k (vect k) (vect k)}
  (cQ : Composite (vectRegular E) P.evaluation Q)
  {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂] {p : Fin 2 → B₂}
  (Φ : HomTransfer ![c, vectRegular E] p) {u : c ⟶ vectRegular E} {u' : vectRegular E ⟶ c}

/-- **The selection at a cap.** If the classes of `u` and `u'` under adjunctions with the
evaluation are simple, respectively one-dimensional at one line only, and loops absorbing
translations by pairs with second degree `g` act as `G` at images of `u` and `u'`,
exactly one invertible endomorphism of `c` has a non-zero transformation into `u ≫ u'` fixed by
all the actions carried back, and these span the endomorphisms of `u ≫ u'`. -/
theorem exists_selected_cap_loops [Fintype G] (hG : (Fintype.card G : k) ≠ 0)
    (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (hC : ∀ S : (VecG.finTensorCat k ω).carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (adj : R.one c ⊣ R.one P.evaluation) (adj' : R.one P.evaluation ⊣ R.one c)
    {τ : FinBimodCat.regular (vect k) ⟶ Q}
    (ht : adj.unit ≫ R.two u ▷ R.one P.evaluation =
      (R.unit _).inv ≫ R.two τ ≫ (R.comp cQ).inv)
    [Simple (τ.toFunctor.obj (𝟙_ (vect k).carrier))]
    {L : Q ⟶ FinBimodCat.regular (vect k)}
    (hu : R.two u' ▷ R.one P.evaluation ≫ adj'.counit =
      (R.comp cQ).hom ≫ R.two L ≫ (R.unit _).hom) (z : G)
    (hz : finrank k ((show FGModuleCat.{0} k from
      L.toFunctor.obj ((unitTensor cQ).obj (single k ω z)))) = 1)
    (hz' : ∀ g : G, g ≠ z → finrank k ((show FGModuleCat.{0} k from
      L.toFunctor.obj ((unitTensor cQ).obj (single k ω g)))) = 0)
    {f : G → (vectRegular E ⟶ vectRegular E)} (h : G → G)
    (ef : ∀ g, (f g).toFunctor.obj (𝟙_ E.carrier) ≅
      P.functor.obj (single k ω (h g), mop (single k ω g)))
    {β : p 0 ⟶ p 1} {ε : p 1 ⟶ p 0} {t : G → (p 1 ⟶ p 1)}
    (eu : (Φ.equiv 0 1).functor.obj u ≅ β) (eu' : (Φ.equiv 1 0).functor.obj u' ≅ ε)
    (θ : ∀ g, (Φ.equiv 1 1).functor.obj (f g) ≅ t g)
    (φ : ∀ g, β ≫ t g ⟶ β) (ψ : ∀ g, ε ⟶ t g ≫ ε) [∀ g, IsIso (φ g)] [∀ g, IsIso (ψ g)]
    (hmul : ∀ g g', (β ◁ ψ g ≫ (Bicategory.associator _ _ _).inv ≫ φ g ▷ ε) ≫
        (β ◁ ψ g' ≫ (Bicategory.associator _ _ _).inv ≫ φ g' ▷ ε) =
      β ◁ ψ (g * g') ≫ (Bicategory.associator _ _ _).inv ≫ φ (g * g') ▷ ε) :
    ∃ A : G → (u ≫ u' ⟶ u ≫ u'),
      (∀ g, (Φ.equiv 0 0).functor.map (A g) =
        ((Φ.compIso (i := 0) (j := 1) (l := 0) u u').inv ≫
          eu.hom ▷ (Φ.equiv 1 0).functor.obj u' ≫ β ◁ eu'.hom) ≫
          (β ◁ ψ g ≫ (Bicategory.associator _ _ _).inv ≫ φ g ▷ ε) ≫
            β ◁ eu'.inv ≫ eu.inv ▷ (Φ.equiv 1 0).functor.obj u' ≫
              (Φ.compIso (i := 0) (j := 1) (l := 0) u u').hom) ∧
      (∀ χ : u ≫ u' ⟶ u ≫ u', ∃ r : G → k, χ = ∑ g, r g • A g) ∧
      ∃ (j j' : c ⟶ c) (σ : j ⟶ u ≫ u'), Nonempty (j ≫ j' ≅ 𝟙 c) ∧
        Nonempty (j' ≫ j ≅ 𝟙 c) ∧ σ ≠ 0 ∧ (∀ g, σ ≫ A g = σ) ∧
        ∀ (i : c ⟶ c) (τ : i ⟶ u ≫ u'), (∀ g, τ ≫ A g = τ) → ∃ ρ : i ⟶ j, ρ ≫ σ = τ := by
  have : IsSemisimple E.carrier := hE.2.1.toIsSemisimple
  obtain ⟨hcs, o, hgen, hne, hend, hc⟩ := exists_generator_of_adjunction P R hE hs hC adj
  have hc' : ∀ b, ∃ a,
      Nonempty (o ⊙ᵣ P.functor.obj (single k ω a, mop (single k ω b)) ≅ o) :=
    fun b => (hc b).imp fun _ h => h.1
  obtain ⟨L₀, x, ⟨adjL⟩, ⟨eL⟩⟩ := exists_leftAdjoint_of_simple_class P R hc' hgen cQ adj ht
  obtain ⟨y, ⟨ey⟩⟩ := exists_obj_unit_iso_of_simple_class P R hc' hgen cQ adj' hu z hz hz'
  exact exists_selected_regular_loops P hc Φ hG hgen hne hend adjL x y eL ey h ef eu eu' θ φ ψ hmul

end FusionFieldTheory.Boundary
