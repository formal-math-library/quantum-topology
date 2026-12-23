/-
The pairing of loops through loops.
-/
import Canon.Homfly.GraphBasis.Proofs.Count.RingBend
import Canon.Other.Proofs.Lemmas.Category.Modular.DimensionNonzero
import Canon.Other.Proofs.Lemmas.Category.Modular.HandleLoop

/-!
# Loops through loops pair without degeneracy

In a modular category, a combination of morphisms into the feet of a lower loop that vanishes
against every upper loop through it is zero: bending gives a double braiding, and summed in the
Kirby colour against the dual of one colour this cuts out that colour alone.  The same holds with
strands on both sides, and so with any number of loops side by side.

## Main definitions

* `SkeinStructure.GraphBasis.lowerLoops n a`, `upperLoops n b`, `linksMap n a b`: the feet and the
  links of `n` loops.

## Main results

* `SkeinStructure.GraphBasis.eq_zero_of_forall_sum_comp_ringMap`
* `SkeinStructure.GraphBasis.eq_zero_of_forall_sum_comp_linksMap`
-/

open CategoryTheory MonoidalCategory
open Canon (PivotalCategory pivotalEvaluation rightPartialTrace kirbyLoop qdim)

namespace SkeinStructure.GraphBasis

universe w v u

section Loops

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The feet of `n` loops from below. -/
def lowerLoops : (n : ℕ) → (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | n + 1, a => (((a 0)ᘁ : C) ⊗ a 0) ⊗ lowerLoops n (Fin.tail a)

/-- The feet of `n` loops from above. -/
def upperLoops : (n : ℕ) → (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | n + 1, b => (b 0 ⊗ ((b 0)ᘁ : C)) ⊗ upperLoops n (Fin.tail b)

/-- The colours of `n` loops from below and of `n` loops from above, hole by hole. -/
def loopPairs : (n : ℕ) → (a b : Fin n → C) → List (C × C)
  | 0, _, _ => []
  | n + 1, a, b => (a 0, b 0) :: loopPairs n (Fin.tail a) (Fin.tail b)

open RibbonDiagramB in
/-- The lower row of the pairs of colours is the feet of the loops from below. -/
theorem obj_lowerRow_loopPairs : ∀ (n : ℕ) (a b : Fin n → C),
    obj (lowerRow (loopPairs n a b)) = lowerLoops n a
  | 0, _, _ => rfl
  | n + 1, a, b => congrArg ((((a 0)ᘁ : C) ⊗ a 0) ⊗ ·) (obj_lowerRow_loopPairs n _ (Fin.tail b))

open RibbonDiagramB in
/-- The upper row of the pairs of colours is the feet of the loops from above. -/
theorem obj_upperRow_loopPairs : ∀ (n : ℕ) (a b : Fin n → C),
    obj (upperRow (loopPairs n a b)) = upperLoops n b
  | 0, _, _ => rfl
  | n + 1, a, b => congrArg ((b 0 ⊗ ((b 0)ᘁ : C)) ⊗ ·) (obj_upperRow_loopPairs n (Fin.tail a) _)

variable [BraidedCategory C]

/-- `n` loops from above through `n` loops from below. -/
def linksMap : (n : ℕ) → (a b : Fin n → C) → (lowerLoops n a ⟶ upperLoops n b)
  | 0, _, _ => 𝟙 _
  | n + 1, a, b => ringMap (a 0) (b 0) ⊗ₘ linksMap n (Fin.tail a) (Fin.tail b)

/-- The links of all holes are the links of the loops of their colours. -/
theorem ringsMap_loopPairs : ∀ (n : ℕ) (a b : Fin n → C),
    ringsMap (loopPairs n a b) = eqToHom (obj_lowerRow_loopPairs n a b) ≫ linksMap n a b ≫
      eqToHom (obj_upperRow_loopPairs n a b).symm
  | 0, _, _ => by
    show 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  | n + 1, a, b => by
    have h : ∀ {A A' B B' M N : C} (g : M ⟶ N) (p : A = A') (q : B' = B) (f : A' ⟶ B'),
        g ⊗ₘ (eqToHom p ≫ f ≫ eqToHom q) =
          eqToHom (congrArg (M ⊗ ·) p) ≫ (g ⊗ₘ f) ≫ eqToHom (congrArg (N ⊗ ·) q) := by
      intro A A' B B' M N g p q f
      subst p q
      simp
    exact (congrArg (ringMap (a 0) (b 0) ⊗ₘ ·)
      (ringsMap_loopPairs n (Fin.tail a) (Fin.tail b))).trans (h _ _ _ _)

end Loops

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- The bent link is natural in the upper colour. -/
theorem encircledEval_naturality (l : C) {W W' : C} (f : W ⟶ W') :
    ((lᘁ : C) ⊗ l) ◁ f ≫ encircledEval l W' = encircledEval l W ≫ f := by
  have hM : l ◁ f ≫ (β_ l W').hom ≫ (β_ W' l).hom = ((β_ l W).hom ≫ (β_ W l).hom) ≫ l ◁ f := by
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (lᘁ : C) ◁ (l ◁ f ≫ (β_ l W').hom ≫ (β_ W' l).hom) ⊗≫
        ε_ l (lᘁ : C) ▷ W' ⊗≫ 𝟙 _ := by
        rw [encircledEval]; monoidal
    _ = 𝟙 _ ⊗≫ (lᘁ : C) ◁ ((β_ l W).hom ≫ (β_ W l).hom) ⊗≫
        (((lᘁ : C) ⊗ l) ◁ f ≫ ε_ l (lᘁ : C) ▷ W') ⊗≫ 𝟙 _ := by
        rw [hM]; monoidal
    _ = _ := by
        rw [whisker_exchange, encircledEval]; monoidal

variable [PivotalCategory C]

/-- Conjugated by a further strand `Y` and closed in a loop, the bent link puts the loop round
`l ⊗ Y`. -/
theorem rightPartialTrace_encircledEval (l Y a : C) :
    rightPartialTrace a ((α_ ((lᘁ : C) ⊗ l) Y a).hom ≫ ((lᘁ : C) ⊗ l) ◁ (β_ Y a).hom ≫
        (α_ ((lᘁ : C) ⊗ l) a Y).inv ≫ encircledEval l a ▷ Y ≫ (β_ a Y).hom) =
      (α_ (lᘁ : C) l Y).hom ≫
        (lᘁ : C) ◁ rightPartialTrace a ((β_ (l ⊗ Y) a).hom ≫ (β_ a (l ⊗ Y)).hom) ≫
        (α_ (lᘁ : C) l Y).inv ≫ ε_ l (lᘁ : C) ▷ Y ≫ (λ_ Y).hom := by
  rw [← Canon.rightPartialTrace_whiskerLeft, ← Canon.rightPartialTrace_naturality]
  refine congrArg (rightPartialTrace a) ?_
  rw [Canon.monodromy_tensor_left, encircledEval]
  calc _ = 𝟙 _ ⊗≫ (lᘁ : C) ◁ l ◁ (β_ Y a).hom ⊗≫
        (lᘁ : C) ◁ ((β_ l a).hom ≫ (β_ a l).hom) ▷ Y ⊗≫
        (ε_ l (lᘁ : C) ▷ (a ⊗ Y) ≫ 𝟙_ C ◁ (β_ a Y).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [← whisker_exchange]; monoidal

end Braided

section Modular

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsModularCategory k C]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Fintype (Canon.SimpleClass C)]
  {ι : Type*} [Fintype ι] {V : ι → C} (e : ι ≃ Canon.SimpleClass C) (he : ∀ i, V i ≅ (e i).rep)

include k e he in
/-- **A combination that vanishes against all loops through a loop is zero.** -/
theorem eq_zero_of_forall_sum_comp_ringMap {Z : C} (x : ∀ i, Z ⟶ (V i)ᘁ ⊗ V i)
    (hx : ∀ j, ∑ i, x i ≫ ringMap (V i) (V j) = 0) (i₀ : ι) : x i₀ = 0 := by
  classical
  have := Canon.simple_unit k (C := C)
  set s := e i₀ with hs
  let Y : C := (s.repᘁ : C)
  have hE : ∀ t : Canon.SimpleClass C, ∑ i, x i ▷ t.rep ≫ encircledEval (V i) t.rep = 0 := by
    intro t
    obtain ⟨j, rfl⟩ := e.surjective t
    have h := congrArg (fun f => (f ▷ V j ≫ (α_ (V j) (V j)ᘁ (V j)).hom ≫
      V j ◁ ε_ (V j) (V j)ᘁ ≫ (ρ_ (V j)).hom) ≫ (he j).hom) (hx j)
    simp only [sum_whiskerRight, Preadditive.sum_comp, comp_whiskerRight, Category.assoc,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at h
    simp only [← Category.assoc (ringMap _ _ ▷ _), ← Category.assoc (α_ (V j) _ _).hom,
      ← Category.assoc (V j ◁ _)] at h
    rw [← cancel_epi (Z ◁ (he j).hom), Limits.comp_zero, Preadditive.comp_sum, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [whisker_exchange_assoc, encircledEval_naturality, ← ringMap_bend]
    simp only [Category.assoc]
  have hsum : ∑ i, x i ▷ Y ≫ (α_ _ (V i) Y).hom ≫
      ((V i)ᘁ : C) ◁ kirbyLoop k (V i ⊗ Y) ≫ (α_ _ (V i) Y).inv ≫
        ε_ (V i) ((V i)ᘁ : C) ▷ Y ≫ (λ_ Y).hom = 0 := by
    have h : ∀ i (t : Canon.SimpleClass C),
        x i ▷ Y ≫ (α_ _ (V i) Y).hom ≫ ((V i)ᘁ : C) ◁ rightPartialTrace t.rep
            ((β_ (V i ⊗ Y) t.rep).hom ≫ (β_ t.rep (V i ⊗ Y)).hom) ≫
          (α_ _ (V i) Y).inv ≫ ε_ (V i) ((V i)ᘁ : C) ▷ Y ≫ (λ_ Y).hom =
        rightPartialTrace t.rep ((α_ Z Y t.rep).hom ≫ Z ◁ (β_ Y t.rep).hom ≫
          (α_ Z t.rep Y).inv ≫ (x i ▷ t.rep ≫ encircledEval (V i) t.rep) ▷ Y ≫
            (β_ t.rep Y).hom) := fun i t => by
      rw [← rightPartialTrace_encircledEval]
      have := Canon.rightPartialTrace_naturality (W := t.rep) (x i ▷ Y)
        ((α_ _ Y t.rep).hom ≫ _ ◁ (β_ Y t.rep).hom ≫ (α_ _ t.rep Y).inv ≫
          encircledEval (V i) t.rep ▷ Y ≫ (β_ t.rep Y).hom) (𝟙 Y)
      simp only [id_whiskerRight, Category.comp_id] at this
      rw [← this]
      refine congrArg (rightPartialTrace t.rep) ?_
      calc _ = 𝟙 _ ⊗≫ (x i ▷ (Y ⊗ t.rep) ≫ _ ◁ (β_ Y t.rep).hom) ⊗≫
            encircledEval (V i) t.rep ▷ Y ≫ (β_ t.rep Y).hom := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    simp only [kirbyLoop, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
      Linear.smul_comp, Preadditive.comp_sum, Linear.comp_smul, h]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hlin : ∀ y : ι → (Z ⊗ t.rep ⟶ t.rep),
        rightPartialTrace t.rep ((α_ Z Y t.rep).hom ≫ Z ◁ (β_ Y t.rep).hom ≫
          (α_ Z t.rep Y).inv ≫ (∑ i, y i) ▷ Y ≫ (β_ t.rep Y).hom) =
        ∑ i, rightPartialTrace t.rep ((α_ Z Y t.rep).hom ≫ Z ◁ (β_ Y t.rep).hom ≫
          (α_ Z t.rep Y).inv ≫ y i ▷ Y ≫ (β_ t.rep Y).hom) := fun y => by
      simp [rightPartialTrace, sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp]
    rw [← Finset.smul_sum, ← hlin, hE t]
    simp [rightPartialTrace]
  rw [Fintype.sum_eq_single i₀ fun i hi => ?_] at hsum
  swap
  · have : Subsingleton (𝟙_ C ⟶ V i ⊗ Y) := by
      have hne : ∀ f : (e i₀).rep ⟶ (e i).rep, f = 0 := fun f => by
        by_contra hf
        have := isIso_of_hom_simple hf
        exact hi (e.injective (Canon.SimpleClass.eq_of_iso (asIso f)).symm)
      have : Subsingleton (𝟙_ C ⊗ (e i₀).rep ⟶ V i) := ⟨fun f g => by
        rw [← cancel_epi (λ_ (e i₀).rep).inv, ← cancel_mono (he i).hom,
          hne (((λ_ (e i₀).rep).inv ≫ f) ≫ (he i).hom),
          hne (((λ_ (e i₀).rep).inv ≫ g) ≫ (he i).hom)]⟩
      exact (tensorRightHomEquiv (𝟙_ C) (e i₀).rep Y (V i)).symm.subsingleton
    simp [Canon.kirbyLoop_eq_zero (k := k) _ this]
  obtain ⟨u⟩ : Nonempty (V i₀ ≅ s.rep) := ⟨he i₀⟩
  have hK : kirbyLoop k (V i₀ ⊗ Y) = (Canon.sphericalDim k C / qdim k s.rep) •
      ((u.hom ▷ Y ≫ pivotalEvaluation s.rep) ≫ η_ s.rep (s.repᘁ : C) ≫ u.inv ▷ Y) := by
    rw [← cancel_mono (u.hom ▷ Y), ← Canon.kirbyLoop_naturality (k := k),
      Canon.kirbyLoop_tensor_rightDual, Linear.comp_smul, Linear.smul_comp, Category.assoc,
      Category.assoc, Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      Category.comp_id]
  have hc : Canon.sphericalDim k C / qdim k s.rep ≠ 0 :=
    div_ne_zero (Canon.sphericalDim_ne_zero_of_isModularCategory (k := k))
      (Canon.qdim_ne_zero (k := k) s.rep (id_nonzero _))
  have hz : ((V i₀)ᘁ : C) ◁ (η_ s.rep (s.repᘁ : C) ≫ u.inv ▷ Y) ≫ (α_ _ (V i₀) Y).inv ≫
      ε_ (V i₀) ((V i₀)ᘁ : C) ▷ Y ≫ (λ_ Y).hom =
      (ρ_ _).hom ≫ rightAdjointMate u.inv := by
    simp [rightAdjointMate, Y]
  rw [hK, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    smul_eq_zero_iff_right hc, MonoidalCategory.whiskerLeft_comp, Category.assoc, hz] at hsum
  have hg : (x i₀ ≫ _ ◁ u.hom) ≫ _ ◁ (PivotalCategory.pivotalIso s.rep).hom = 0 := by
    apply (tensorRightHomEquiv Z (Y : C) (Yᘁ : C) ((V i₀)ᘁ : C)).symm.injective
    have : IsIso (rightAdjointMate u.inv) :=
      ⟨rightAdjointMate u.hom, by rw [← comp_rightAdjointMate, u.hom_inv_id, rightAdjointMate_id],
        by rw [← comp_rightAdjointMate, u.inv_hom_id, rightAdjointMate_id]⟩
    rw [← cancel_mono (rightAdjointMate u.inv)]
    simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk, MonoidalPreadditive.zero_whiskerRight,
      Limits.zero_comp]
    rw [← hsum]
    simp [pivotalEvaluation, Y]
  rwa [← Limits.zero_comp (f := _ ◁ (PivotalCategory.pivotalIso s.rep).hom), cancel_mono,
    ← Limits.zero_comp (f := _ ◁ u.hom), cancel_mono] at hg

include k e he in
/-- The same with strands on both sides. -/
theorem eq_zero_of_forall_sum_comp_whiskered {Z R Q : C}
    (x : ∀ i, Z ⟶ R ⊗ (((V i)ᘁ : C) ⊗ V i) ⊗ Q)
    (hx : ∀ j, ∑ i, x i ≫ R ◁ (ringMap (V i) (V j) ▷ Q) = 0) (i₀ : ι) : x i₀ = 0 := by
  let T : ∀ {M : C}, (Z ⟶ R ⊗ M ⊗ Q) → (((Rᘁ : C) ⊗ Z) ⊗ (ᘁQ : C) ⟶ M) := fun {M} f =>
    (tensorRightHomEquiv _ (ᘁQ : C) Q M).symm ((tensorLeftHomEquiv Z R (Rᘁ : C) (M ⊗ Q)).symm f)
  have hT : ∀ {M N : C} (f : Z ⟶ R ⊗ M ⊗ Q) (g : M ⟶ N),
      T f ≫ g = T (f ≫ R ◁ (g ▷ Q)) := fun f g => by
    apply (tensorRightHomEquiv _ (ᘁQ : C) Q _).injective
    apply (tensorLeftHomEquiv Z R (Rᘁ : C) _).injective
    simp only [T, tensorRightHomEquiv_naturality, tensorLeftHomEquiv_naturality,
      Equiv.apply_symm_apply]
  have h := eq_zero_of_forall_sum_comp_ringMap k e he (fun i => T (x i)) (fun j => by
    simp only [hT]
    have : ∀ y : ι → (Z ⟶ R ⊗ (V j ⊗ ((V j)ᘁ : C)) ⊗ Q), ∑ i, T (y i) = T (∑ i, y i) :=
      fun y => by
        simp [T, tensorRightHomEquiv, tensorLeftHomEquiv, whiskerLeft_sum, sum_whiskerRight,
          Preadditive.comp_sum, Preadditive.sum_comp]
    rw [this, hx]
    simp [T, tensorRightHomEquiv, tensorLeftHomEquiv]) i₀
  have h' : T (x i₀) = T 0 := h.trans (by simp [T, tensorRightHomEquiv, tensorLeftHomEquiv])
  exact (tensorLeftHomEquiv _ _ _ _).symm.injective
    ((tensorRightHomEquiv _ _ _ _).symm.injective h')

include k e he in
/-- **A combination that vanishes against all loops through `n` loops is zero.** -/
theorem eq_zero_of_forall_sum_comp_linksMap : ∀ {n : ℕ} {Z R : C}
    (f : ∀ a : Fin n → ι, Z ⟶ R ⊗ lowerLoops n fun i => V (a i)),
    (∀ b : Fin n → ι, ∑ a, f a ≫ R ◁ linksMap n (fun i => V (a i)) (fun i => V (b i)) = 0) →
    ∀ a, f a = 0
  | 0, Z, R, f, hf, a => by
    have h := hf a
    rw [Fintype.sum_subsingleton _ a] at h
    exact (show f a = f a ≫ R ◁ 𝟙 (lowerLoops 0 fun i => V (a i)) by simp).trans h
  | n + 1, Z, R, f, hf, a => by
    induction a using Fin.consCases with
    | cons a₀ a' =>
    let g : ∀ (i : ι) (c : Fin n → ι),
        Z ⟶ R ⊗ (((V i)ᘁ : C) ⊗ V i) ⊗ lowerLoops n fun m => V (c m) :=
      fun i c => f (Fin.cons i c)
    refine eq_zero_of_forall_sum_comp_whiskered k e he (fun i => g i a') (fun j => ?_) a₀
    have hy := eq_zero_of_forall_sum_comp_linksMap
      (R := R ⊗ V j ⊗ ((V j)ᘁ : C))
      (fun c => (∑ i, g i c ≫ R ◁ (ringMap (V i) (V j) ▷ _)) ≫ (α_ R _ _).inv) (fun b => by
        have h : ∑ c : Fin n → ι, ∑ i, g i c ≫ R ◁ (ringMap (V i) (V j) ⊗ₘ
            linksMap n (fun m => V (c m)) fun m => V (b m)) = 0 := by
          have h := hf (Fin.cons j b)
          rw [← Equiv.sum_comp (Fin.consEquiv fun _ => ι), Fintype.sum_prod_type,
            Finset.sum_comm] at h
          exact h
        have h' := congrArg (fun F => F ≫ (α_ R _ _).inv) h
        simp only [Preadditive.sum_comp, Limits.zero_comp] at h'
        rw [← h']
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp]
        simp) a'
    simpa using hy

omit [Fintype (Canon.SimpleClass C)] in
include k in
/-- A morphism out of the unit that vanishes against every functional is zero. -/
theorem eq_zero_of_forall_comp_eq_zero {X : C} (φ : 𝟙_ C ⟶ X)
    (h : ∀ g : X ⟶ 𝟙_ C, φ ≫ g = 0) : φ = 0 := by
  classical
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  rw [← Canon.StateSum.sum_traceScalar_smul (Module.Free.chooseBasis k (𝟙_ C ⟶ X)) φ]
  exact Finset.sum_eq_zero fun i _ => by rw [h, map_zero, zero_smul]

include k e he in
/-- **The pairing of fillings with `n` loops against closings with `n` loops is left
non-degenerate.** -/
theorem eq_zero_of_forall_sum_pairing {n : ℕ} {R : C}
    (f : ∀ a : Fin n → ι, 𝟙_ C ⟶ R ⊗ lowerLoops n fun i => V (a i))
    (hf : ∀ (b : Fin n → ι) (g : R ⊗ upperLoops n (fun i => V (b i)) ⟶ 𝟙_ C),
      ∑ a, f a ≫ R ◁ linksMap n (fun i => V (a i)) (fun i => V (b i)) ≫ g = 0) (a : Fin n → ι) :
    f a = 0 :=
  eq_zero_of_forall_sum_comp_linksMap k e he f (fun b => eq_zero_of_forall_comp_eq_zero k _
    fun g => by simpa only [Preadditive.sum_comp, Category.assoc] using hf b g) a

end Modular

end SkeinStructure.GraphBasis
