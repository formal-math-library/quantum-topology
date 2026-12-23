/-
Loops of one colour as loops of Kirby colour, and the laws of that value.
-/
import Canon.Homfly.GraphBasis.Proofs.Closed.BlowDown
import Canon.Homfly.GraphBasis.Proofs.Closed.LoopColours
import Canon.Homfly.GraphBasis.Proofs.Closed.Reverse
import Canon.Lyubashenko.Proofs.Bichrome.SurgeryLaws
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum

/-!
# The value with loops of Kirby colour

Fix a colour `ρ`.  The Kirby value of a closed graph in space reads each loop of colour `ρ` as the
sum of the simple classes weighted by their dimensions.  In a modular category whose simple objects
have scalar endomorphisms it obeys the laws of red loops, with the two Gauss sums as factors.

## Main definitions

* `SkeinStructure.GraphBasis.kirbyValue`

## Main results

* `SkeinStructure.GraphBasis.kirbyValue_withLoops`: added loops are summed over.
* `SkeinStructure.GraphBasis.redLaws_kirbyValue`: the laws of red loops.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open Canon Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel
open scoped Manifold ContDiff

namespace SkeinStructure.GraphBasis

universe w v u

variable {C : Type u} [Category.{v} C]

open scoped Classical in
/-- The graph whose loops of colour `ρ` have the colours `f`. -/
def recolour [MonoidalCategory C] [RightRigidCategory C] [Limits.HasZeroMorphisms C]
    (G : ClosedGraph C) (ρ : C) (f : {i // G.1.loopColour i = ρ} → SimpleClass C) :
    ClosedGraph C :=
  setLoopColours G fun i =>
    if h : G.1.loopColour i = ρ then (f ⟨i, h⟩).rep else G.1.loopColour i

variable (k : Type w) [Field k] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]
  [Fintype (SimpleClass C)]

open scoped Classical in
/-- The value of a closed graph with the loops of colour `ρ` read in the Kirby colour. -/
def kirbyValue (ρ : C) (G : ClosedGraph C) : k :=
  ∑ f : {i // G.1.loopColour i = ρ} → SimpleClass C,
    (∏ i, qdim k (f i).rep) * value k (recolour G ρ f)

variable {k}

/-- Isotopic graphs have one Kirby value. -/
theorem kirbyValue_eq_of_isIsotopic (ρ : C) {G G' : ClosedGraph C} (h : G.IsIsotopic G') :
    kirbyValue k ρ G = kirbyValue k ρ G' := by
  classical
  obtain ⟨e, he, hiso⟩ := exists_setLoopColours_isIsotopic h
  let ε : {i // G.1.loopColour i = ρ} ≃ {i // G'.1.loopColour i = ρ} :=
    e.subtypeEquiv fun i => by rw [he]
  refine Fintype.sum_equiv (ε.arrowCongr (Equiv.refl _)) _ _ fun f => ?_
  refine congrArg₂ (· * ·) (Fintype.prod_equiv ε _ _ fun i => ?_) ?_
  · simp
  · refine (congrArg (fun a => value k (setLoopColours G a)) (funext fun i => ?_)).trans
      (value_eq_of_isIsotopic (k := k) (hiso _))
    by_cases hi : G.1.loopColour i = ρ
    · have hi' : G'.1.loopColour (e i) = ρ := (he i).trans hi
      simp [hi, hi', ε, Equiv.subtypeEquiv]
    · have hi' : ¬ G'.1.loopColour (e i) = ρ := fun h => hi ((he i).symm.trans h)
      simp [hi, he i]

open scoped Classical in
/-- **Loops added in the colour `ρ` are summed over.** -/
theorem kirbyValue_withLoops (ρ : C) (G : ClosedGraph C)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hd : Disjoint L.image G.1.image) :
    kirbyValue k ρ (withLoops G L (fun _ => ρ) hd) =
      ∑ f : {i // G.1.loopColour i = ρ} → SimpleClass C, (∏ i, qdim k (f i).rep) *
        valueWithLoops k (recolour G ρ f) L (fun s : SimpleClass C => s.rep)
          (fun _ s => qdim k s.rep) := by
  classical
  let P : Fin (L.numComponents + G.1.numLoops) → Prop := fun i =>
    Fin.append (fun _ => ρ) G.1.loopColour i = ρ
  let φ : Fin L.numComponents ⊕ {j // G.1.loopColour j = ρ} → {i // P i} :=
    Sum.elim (fun i => ⟨i.castAdd _, Fin.append_left _ _ i⟩)
      (fun j => ⟨j.1.natAdd _, (Fin.append_right _ _ j.1).trans j.2⟩)
  have hφ : Function.Bijective φ := by
    constructor
    · rintro (i | i) (j | j) h <;> have h' := congrArg (fun x : {i // P i} => x.1.1) h <;>
        simp only [φ, Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd, Fin.val_natAdd] at h'
      · exact congrArg _ (Fin.ext h')
      · omega
      · omega
      · exact congrArg _ (Subtype.ext (Fin.ext (by omega)))
    · rintro ⟨i, hi⟩
      induction i using Fin.addCases with
      | left i => exact ⟨.inl i, rfl⟩
      | right j => exact ⟨.inr ⟨j, (Fin.append_right _ _ j).symm.trans hi⟩, rfl⟩
  let ε := Equiv.ofBijective φ hφ
  have hd' : ∀ f : {i // G.1.loopColour i = ρ} → SimpleClass C,
      Disjoint L.image (recolour G ρ f).1.image := fun f =>
    (image_setLoopColours G _).symm ▸ hd
  have hrhs : ∀ f : {i // G.1.loopColour i = ρ} → SimpleClass C,
      valueWithLoops k (recolour G ρ f) L (fun s : SimpleClass C => s.rep)
          (fun _ s => qdim k s.rep) =
        ∑ g : Fin L.numComponents → SimpleClass C, (∏ i, qdim k (g i).rep) *
          value k (withLoops (recolour G ρ f) L (fun i => (g i).rep) (hd' f)) :=
    fun f => valueWithLoops_of_disjoint (G := recolour G ρ f) (hd' f) _ _
  simp only [hrhs, Finset.mul_sum]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ((ε.symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun F => ?_
  change {i // P i} → SimpleClass C at F
  show _ = (∏ i, qdim k (F (φ (.inr i))).rep) * ((∏ i, qdim k (F (φ (.inl i))).rep) *
    value k (withLoops (recolour G ρ fun j => F (φ (.inr j))) L (fun i => (F (φ (.inl i))).rep)
      (hd' _)))
  rw [← mul_assoc, mul_comm (∏ i, qdim k (F (φ (.inr i))).rep)]
  refine congrArg₂ (· * ·) ?_ (congrArg (value k) ?_)
  · exact (Fintype.prod_equiv ε (fun x => qdim k (F (φ x)).rep) _ fun x => rfl).symm.trans
      (Fintype.prod_sum_type _)
  · refine Eq.trans (congrArg (setLoopColours (withLoops G L (fun _ => ρ) hd)) ?_)
      (setLoopColours_withLoops G L (fun _ => ρ) (fun i => (F (φ (.inl i))).rep) _ hd)
    refine funext fun i => ?_
    change Fin (L.numComponents + G.1.numLoops) at i
    induction i using Fin.addCases with
    | left i =>
      refine Eq.trans ?_ (Fin.append_left _ _ i).symm
      exact dif_pos (Fin.append_left (fun _ => ρ) G.1.loopColour i)
    | right j =>
      refine Eq.trans ?_ (Fin.append_right _ _ j).symm
      by_cases hj : G.1.loopColour j = ρ
      · refine Eq.trans ?_ (dif_pos hj).symm
        exact dif_pos ((Fin.append_right (fun _ => ρ) G.1.loopColour j).trans hj)
      · refine Eq.trans ?_ (dif_neg hj).symm
        exact (dif_neg fun h => hj ((Fin.append_right (fun _ => ρ) _ j).symm.trans h)).trans
          (Fin.append_right (fun _ => ρ) G.1.loopColour j)

section Modular

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

open Limits in
/-- A fusion category has infinitely many objects. -/
theorem infinite_obj_of_isFusionCategory [IsFusionCategory k C] : Infinite C := by
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  refine Infinite.of_injective (fun n : ℕ => ⨁ fun _ : Fin n => 𝟙_ C) fun a b h => ?_
  have hdim : ∀ n : ℕ, Module.finrank k (𝟙_ C ⟶ ⨁ fun _ : Fin n => 𝟙_ C) = n := by
    intro n
    have h1 : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := IsFusionCategory.finrank_end_unit
    have : FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C) := Module.finite_of_finrank_eq_succ h1
    let e : (𝟙_ C ⟶ ⨁ fun _ : Fin n => 𝟙_ C) ≃ₗ[k] (Fin n → (𝟙_ C ⟶ 𝟙_ C)) :=
      { toFun := fun f j => f ≫ biproduct.π _ j
        invFun := fun f => biproduct.lift f
        map_add' := fun f g => funext fun j => Preadditive.add_comp _ _ _ _ _ _
        map_smul' := fun c f => funext fun j => Linear.smul_comp _ _ _ _ _ _
        left_inv := fun f => biproduct.hom_ext _ _ fun j => biproduct.lift_π _ j
        right_inv := fun f => funext fun j => biproduct.lift_π _ j }
    rw [e.finrank_eq, Module.finrank_pi_fintype k, h1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  rw [← hdim a, ← hdim b]
  exact congrArg (fun X : C => Module.finrank k (𝟙_ C ⟶ X)) h

variable [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

/-- **Loops of Kirby colour obey the laws of red loops.** -/
theorem redLaws_kirbyValue (ρ : C) :
    RedLaws (kirbyValue k ρ) ρ (fun _ => True) (gaussSum k C) (gaussSumInv k C) where
  adm_congr _ _ := trivial
  adm_carried _ _ _ := trivial
  adm_withLoops _ _ _ := trivial
  value_congr h _ := kirbyValue_eq_of_isIsotopic ρ h
  value_reverse G L s hd hd' _ := by
    classical
    have := infinite_obj_of_isFusionCategory k (C := C)
    rw [redLoops, redLoops, kirbyValue_withLoops, kirbyValue_withLoops]
    exact Finset.sum_congr rfl fun f _ => congrArg _
      (valueWithLoops_reverse (recolour G ρ f) L s hd hd')
  blowDown R R' ε hε K hK hcirc hf hwall hR hd _ := by
    classical
    obtain ⟨e, he, hcar⟩ := exists_setLoopColours_isCarriedBy hR
    rw [redLoops, kirbyValue_withLoops, kirbyValue, Finset.mul_sum]
    let η : {i // R.1.loopColour i = ρ} ≃ {i // R'.1.loopColour i = ρ} :=
      e.subtypeEquiv fun i => by rw [he]
    refine Fintype.sum_equiv (η.arrowCongr (Equiv.refl _)) _ _ fun f => ?_
    change {i // R.1.loopColour i = ρ} → SimpleClass C at f
    have hf' : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (-ε)) (recolour R ρ f).1
        (recolour R' ρ (f ∘ η.symm)).1 := by
      have h := hcar fun i =>
        if h : R'.1.loopColour i = ρ then (f (η.symm ⟨i, h⟩)).rep else R'.1.loopColour i
      rw [show recolour R ρ f = setLoopColours R ((fun i =>
        if h : R'.1.loopColour i = ρ then (f (η.symm ⟨i, h⟩)).rep else R'.1.loopColour i) ∘ e) from
          congrArg (setLoopColours R) (funext fun i => ?_)]
      · exact h
      by_cases hi : R.1.loopColour i = ρ
      · simp [hi, (he i).trans hi, η, Equiv.subtypeEquiv]
      · have hi' : ¬ R'.1.loopColour (e i) = ρ := fun h => hi ((he i).symm.trans h)
        simp [hi, he i]
    rw [valueWithLoops_blowDown (recolour R ρ f) _ ε hε K hK hcirc hf hwall hf', ← mul_assoc,
      mul_comm (∏ i, qdim k (f i).rep), mul_assoc]
    exact congrArg₂ (· * ·) (by simp [circleFactor, signFactor])
      (congrArg₂ (· * ·) (Fintype.prod_equiv η _ _ fun i => by simp) rfl)
  dp_ne_zero := gaussSum_ne_zero IsModularCategory.isUnit_sMatrix
  dm_ne_zero := gaussSumInv_ne_zero IsModularCategory.isUnit_sMatrix

end Modular

end SkeinStructure.GraphBasis

end
