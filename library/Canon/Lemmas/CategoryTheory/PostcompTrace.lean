import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.TensorCat.Deligne
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Trace

/-!
# Traces of post-composition on spaces of morphisms

In a category that is linear over a field `k`, an endomorphism `b` of an object `W` acts on
each space of morphisms `s ⟶ W` by `x ↦ x ≫ b` (`CategoryTheory.Linear.rightComp`).  This file
computes the trace of this linear map in the situations that occur for free modules over an
algebra `𝟙 ⊕ X` in a Deligne product:

* `trace_rightComp_eq_of_linearEquiv`: the trace is carried along a linear isomorphism of the
  spaces of morphisms that intertwines the two post-compositions;
* `trace_rightComp_eq_of_iso`: it is unchanged when `s`, `W` and `b` are replaced by isomorphic
  data;
* `trace_rightComp_map`: it is preserved by a full and faithful linear functor;
* `trace_rightComp_of_isBilimit`: it is additive over a direct sum decomposition of `W` that `b`
  respects;
* `trace_rightComp_whiskerRight`: for `L ⊗ L ≅ 𝟙`, the trace of `b ▷ L` on `s ⟶ W ⊗ L` is the
  trace of `b` on `s ⊗ L ⟶ W`;
* `TensorCat.IsDeligneProduct.trace_rightComp`: for a Deligne product `T`, the trace of
  `T (b₁, b₂)` on `T (s₁, s₂) ⟶ T (W₁, W₂)` is the product of the traces of `b₁` and `b₂`.
-/

universe w v v' u u'

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.Linear

variable {k : Type w} [Field k]

section Transfer

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]

/-- If a linear isomorphism `Φ` between two spaces of morphisms `s ⟶ W` and `s' ⟶ W'`
carries post-composition with `b` to post-composition with `b'`, then the two post-compositions
have the same trace. -/
theorem trace_rightComp_eq_of_linearEquiv {s W : C} {s' W' : D} (b : W ⟶ W) (b' : W' ⟶ W')
    (Φ : (s ⟶ W) ≃ₗ[k] (s' ⟶ W')) (h : ∀ x, Φ (x ≫ b) = Φ x ≫ b') :
    LinearMap.trace k (s ⟶ W) (rightComp k s b) =
      LinearMap.trace k (s' ⟶ W') (rightComp k s' b') := by
  rw [← LinearMap.trace_conj' (rightComp k s b) Φ]
  congr 1
  ext y
  rw [LinearEquiv.conj_apply_apply, rightComp_apply, rightComp_apply, h,
    LinearEquiv.apply_symm_apply]

/-- The trace of post-composition with `b` on `s ⟶ W` does not change when `s` and `W` are
replaced by isomorphic objects and `b` by the corresponding endomorphism. -/
theorem trace_rightComp_eq_of_iso {s s' W W' : C} (a : s ≅ s') (c : W ≅ W') (b : W ⟶ W)
    (b' : W' ⟶ W') (h : b ≫ c.hom = c.hom ≫ b') :
    LinearMap.trace k (s ⟶ W) (rightComp k s b) =
      LinearMap.trace k (s' ⟶ W') (rightComp k s' b') :=
  trace_rightComp_eq_of_linearEquiv b b' (homCongr k a c) fun x => by
    rw [homCongr_apply, homCongr_apply, Category.assoc, Category.assoc, Category.assoc, h,
      Category.assoc]

/-- A full and faithful linear functor preserves the trace of post-composition. -/
theorem trace_rightComp_map (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (s : C) {W : C} (b : W ⟶ W) :
    LinearMap.trace k (F.obj s ⟶ F.obj W) (rightComp k (F.obj s) (F.map b)) =
      LinearMap.trace k (s ⟶ W) (rightComp k s b) :=
  (trace_rightComp_eq_of_linearEquiv b (F.map b)
    (LinearEquiv.ofBijective (F.mapLinearMap k (X := s) (Y := W))
      ⟨F.map_injective, F.map_surjective⟩) fun x => F.map_comp x b).symm

/-- The trace of post-composition with the identity is the dimension of the space of
morphisms. -/
theorem trace_rightComp_id (s W : C) [Module.Finite k (s ⟶ W)] :
    LinearMap.trace k (s ⟶ W) (rightComp k s (𝟙 W)) = (Module.finrank k (s ⟶ W) : k) := by
  rw [← LinearMap.trace_id k (s ⟶ W)]
  congr 1
  ext x
  rw [rightComp_apply, Category.comp_id, LinearMap.id_apply]

/-- The trace of post-composition is additive over a direct sum decomposition of the target:
if `W` is the biproduct of `W₁` and `W₂` and the endomorphism `b` of `W` restricts to `b₁` on
`W₁` and to `b₂` on `W₂`, then the trace of `b` on `s ⟶ W` is the sum of the traces of `b₁` on
`s ⟶ W₁` and of `b₂` on `s ⟶ W₂`. -/
theorem trace_rightComp_of_isBilimit {W₁ W₂ : C} (c : BinaryBicone W₁ W₂) (hc : c.IsBilimit)
    (s : C) [Module.Finite k (s ⟶ W₁)] [Module.Finite k (s ⟶ W₂)] (b : c.pt ⟶ c.pt)
    (b₁ : W₁ ⟶ W₁) (b₂ : W₂ ⟶ W₂) (h₁ : b ≫ c.fst = c.fst ≫ b₁) (h₂ : b ≫ c.snd = c.snd ≫ b₂) :
    LinearMap.trace k (s ⟶ c.pt) (rightComp k s b) =
      LinearMap.trace k (s ⟶ W₁) (rightComp k s b₁) +
        LinearMap.trace k (s ⟶ W₂) (rightComp k s b₂) := by
  have htot : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt := IsBilimit.binary_total hc
  let Φ : (s ⟶ c.pt) ≃ₗ[k] (s ⟶ W₁) × (s ⟶ W₂) :=
    { toFun := fun x => (x ≫ c.fst, x ≫ c.snd)
      map_add' := fun x y => by rw [Preadditive.add_comp, Preadditive.add_comp, Prod.mk_add_mk]
      map_smul' := fun r x => by
        rw [Linear.smul_comp, Linear.smul_comp, RingHom.id_apply, Prod.smul_mk]
      invFun := fun p => p.1 ≫ c.inl + p.2 ≫ c.inr
      left_inv := fun x => by
        change (x ≫ c.fst) ≫ c.inl + (x ≫ c.snd) ≫ c.inr = x
        rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, htot, Category.comp_id]
      right_inv := fun p => by
        change ((p.1 ≫ c.inl + p.2 ≫ c.inr) ≫ c.fst, (p.1 ≫ c.inl + p.2 ≫ c.inr) ≫ c.snd) = p
        rw [Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
          Category.assoc, Category.assoc, c.inl_fst, c.inr_fst, c.inl_snd, c.inr_snd,
          Category.comp_id, Category.comp_id, comp_zero, comp_zero, add_zero, zero_add] }
  rw [← LinearMap.trace_prodMap' (rightComp k s b₁) (rightComp k s b₂),
    ← LinearMap.trace_conj' (rightComp k s b) Φ]
  congr 1
  refine LinearMap.ext fun p => ?_
  rw [LinearEquiv.conj_apply_apply]
  change (((p.1 ≫ c.inl + p.2 ≫ c.inr) ≫ b) ≫ c.fst, ((p.1 ≫ c.inl + p.2 ≫ c.inr) ≫ b) ≫ c.snd) =
    (p.1 ≫ b₁, p.2 ≫ b₂)
  rw [Category.assoc, Category.assoc, h₁, h₂, Preadditive.add_comp, Preadditive.add_comp,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, c.inl_fst_assoc,
    c.inr_fst_assoc, c.inl_snd_assoc, c.inr_snd_assoc, zero_comp, zero_comp, comp_zero, comp_zero,
    add_zero, zero_add]

end Transfer

section Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- For an exact pairing of `Y` and `Y'`, the trace of post-composition with `b ▷ Y'` on
`s ⟶ W ⊗ Y'` is the trace of post-composition with `b` on `s ⊗ Y ⟶ W`. -/
theorem trace_rightComp_whiskerRight_of_exactPairing (Y Y' : C) [ExactPairing Y Y'] (s : C)
    {W : C} (b : W ⟶ W) :
    LinearMap.trace k (s ⟶ W ⊗ Y') (rightComp k s (b ▷ Y')) =
      LinearMap.trace k (s ⊗ Y ⟶ W) (rightComp k (s ⊗ Y) b) := by
  let Ψ : (s ⊗ Y ⟶ W) ≃ₗ[k] (s ⟶ W ⊗ Y') :=
    { tensorRightHomEquiv s Y Y' W with
      map_add' := fun f g => by
        change (ρ_ s).inv ≫ s ◁ η_ Y Y' ≫ (α_ s Y Y').inv ≫ (f + g) ▷ Y' =
          (ρ_ s).inv ≫ s ◁ η_ Y Y' ≫ (α_ s Y Y').inv ≫ f ▷ Y' +
            (ρ_ s).inv ≫ s ◁ η_ Y Y' ≫ (α_ s Y Y').inv ≫ g ▷ Y'
        rw [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, Preadditive.comp_add,
          Preadditive.comp_add]
      map_smul' := fun r f => by
        change (ρ_ s).inv ≫ s ◁ η_ Y Y' ≫ (α_ s Y Y').inv ≫ (r • f) ▷ Y' =
          r • ((ρ_ s).inv ≫ s ◁ η_ Y Y' ≫ (α_ s Y Y').inv ≫ f ▷ Y')
        rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.comp_smul,
          Linear.comp_smul] }
  exact (trace_rightComp_eq_of_linearEquiv b (b ▷ Y') Ψ fun x =>
    tensorRightHomEquiv_naturality x b).symm

/-- For an object `L` with `L ⊗ L ≅ 𝟙`, the trace of post-composition with `b ▷ L` on
`s ⟶ W ⊗ L` is the trace of post-composition with `b` on `s ⊗ L ⟶ W`. -/
theorem trace_rightComp_whiskerRight {L : C} (e : L ⊗ L ≅ 𝟙_ C) (s : C) {W : C} (b : W ⟶ W) :
    LinearMap.trace k (s ⟶ W ⊗ L) (rightComp k s (b ▷ L)) =
      LinearMap.trace k (s ⊗ L ⟶ W) (rightComp k (s ⊗ L) b) := by
  obtain ⟨p, -, -⟩ := ExactPairing.exists_of_tensorIso e.symm e
  exact trace_rightComp_whiskerRight_of_exactPairing L L s b

end Monoidal

end CategoryTheory.Linear

namespace TensorCat

open CategoryTheory.Linear TensorProduct

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type*} [Category.{v} E] [Preadditive E] [Linear k E]

/-- For a Deligne product `T : C × D ⥤ E`, the trace of post-composition with `T (b₁, b₂)` on
the morphisms `T (s₁, s₂) ⟶ T (W₁, W₂)` is the product of the traces of post-composition with
`b₁` on `s₁ ⟶ W₁` and with `b₂` on `s₂ ⟶ W₂`. -/
theorem IsDeligneProduct.trace_rightComp {T : C × D ⥤ E} (hT : IsDeligneProduct k T)
    (s₁ : C) {W₁ : C} (s₂ : D) {W₂ : D} [Module.Finite k (s₁ ⟶ W₁)] [Module.Finite k (s₂ ⟶ W₂)]
    (b₁ : W₁ ⟶ W₁) (b₂ : W₂ ⟶ W₂) :
    LinearMap.trace k (T.obj (s₁, s₂) ⟶ T.obj (W₁, W₂))
        (rightComp k (T.obj (s₁, s₂)) (T.map (Prod.mkHom b₁ b₂))) =
      LinearMap.trace k (s₁ ⟶ W₁) (rightComp k s₁ b₁) *
        LinearMap.trace k (s₂ ⟶ W₂) (rightComp k s₂ b₂) := by
  obtain ⟨e, he⟩ := hT.exists_homEquiv s₁ W₁ s₂ W₂
  rw [← LinearMap.trace_tensorProduct' (rightComp k s₁ b₁) (rightComp k s₂ b₂),
    ← LinearMap.trace_conj' _ e]
  congr 1
  refine LinearMap.ext fun y => ?_
  obtain ⟨t, rfl⟩ := e.surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, rightComp_apply]
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, zero_comp]
  | tmul f g =>
    rw [TensorProduct.map_tmul, he, he, rightComp_apply, rightComp_apply, ← T.map_comp]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, Preadditive.add_comp, hx, hy]

/-- For a Deligne product `T : C × D ⥤ E`, the dimension of the space of morphisms
`T (s₁, s₂) ⟶ T (W₁, W₂)` is the product of the dimensions of `s₁ ⟶ W₁` and `s₂ ⟶ W₂`. -/
theorem IsDeligneProduct.finrank_hom_obj {T : C × D ⥤ E} (hT : IsDeligneProduct k T)
    (s₁ W₁ : C) (s₂ W₂ : D) :
    Module.finrank k (T.obj (s₁, s₂) ⟶ T.obj (W₁, W₂)) =
      Module.finrank k (s₁ ⟶ W₁) * Module.finrank k (s₂ ⟶ W₂) := by
  obtain ⟨e, -⟩ := hT.exists_homEquiv s₁ W₁ s₂ W₂
  rw [← e.finrank_eq, Module.finrank_tensorProduct]

/-- For a Deligne product `T : C × D ⥤ E`, the space of morphisms `T (s₁, s₂) ⟶ T (W₁, W₂)` is
finite dimensional when `s₁ ⟶ W₁` and `s₂ ⟶ W₂` are. -/
theorem IsDeligneProduct.finite_hom {T : C × D ⥤ E} (hT : IsDeligneProduct k T)
    (s₁ W₁ : C) (s₂ W₂ : D) [Module.Finite k (s₁ ⟶ W₁)] [Module.Finite k (s₂ ⟶ W₂)] :
    Module.Finite k (T.obj (s₁, s₂) ⟶ T.obj (W₁, W₂)) := by
  obtain ⟨e, -⟩ := hT.exists_homEquiv s₁ W₁ s₂ W₂
  exact Module.Finite.equiv e

end TensorCat
