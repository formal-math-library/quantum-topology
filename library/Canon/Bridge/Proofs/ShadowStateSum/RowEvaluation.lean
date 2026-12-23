import Canon.Bridge.Proofs.ShadowStateSum.RowWord
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Evaluation

/-!
# The value of a row of blocks joined by bundles

Summed over the colours of the meridians, weighted by their dimensions, a closed joint is the
dimension times the sum, over a basis of the vectors of its bundle, of the dual functional on the
first side beside the basis vector, seen through the caps, on the second. As crossings of whole
bundles do not see functionals, the word is then the dimension to the number of joints times the
sum over these bases of the product of the closed blocks.

## Main definitions

* `Canon.ShadowRow.mirrorFunctional`: a vector of a bundle as a functional on the bundle turned
  half round.
* `Canon.ShadowRow.sideFunctional`: functionals and vectors of the joints on their sides.

## Main results

* `Canon.ShadowRow.endScalar_blocks_closeRow`
* `Canon.ShadowRow.sum_qdim_mul_eval_word`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

open SlicedTangle StateSum
open ChainMail (closeEnds closeRow closeRow_append closeRowMultilinear sortBundles
  eqToHom_comp_self comp_eqToHom_eqToHom_comp eval_tensor_closeEnds)

universe v u w w' z t s

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- A vector of a bundle as a functional on the bundle turned half round, by the nested caps. -/
def mirrorFunctional {r : List (TangleEnd κ)} (f : 𝟙_ C ⟶ endsObject F r) :
    endsObject F (dualEnds r) ⟶ 𝟙_ C :=
  (λ_ (endsObject F (dualEnds r))).inv ≫ f ▷ endsObject F (dualEnds r) ≫
    (tensorListAppendIso (endObject F) r (dualEnds r)).inv ≫
      (nestedCaps (Coupon := Coupon) r).eval F G

/-- A map through the unit round the first bundle, then the caps, is a functional beside the
mirror of a vector. -/
theorem padRight_comp_nestedCaps {r : List (TangleEnd κ)} (φ : endsObject F r ⟶ 𝟙_ C)
    (f : 𝟙_ C ⟶ endsObject F r) :
    padRight F (φ ≫ f) (dualEnds r) ≫ (nestedCaps (Coupon := Coupon) r).eval F G =
      closeEnds F φ (mirrorFunctional F G f) := by
  have key : ∀ {S T U : C} (φ : S ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ U) (n : U ⊗ T ⟶ 𝟙_ C),
      (φ ≫ f) ▷ T ≫ n = (φ ⊗ₘ ((λ_ T).inv ≫ f ▷ T ≫ n)) ≫ (λ_ (𝟙_ C)).hom := by
    intro S T U φ f n
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality, Iso.hom_inv_id_assoc,
      comp_whiskerRight_assoc]
  simp only [padRight, closeEnds, mirrorFunctional, Category.assoc]
  exact congrArg (_ ≫ ·) (key φ f _)

variable {σ : Type z} [Fintype σ] [DecidableEq σ] {ν : Type t} [Fintype ν]
  (ends : σ → List (TangleEnd κ))

/-- Functionals and vectors of the joints on their sides: the functional on the first side, the
mirror of the vector on the second. -/
def sideFunctional (u : ∀ c, endsObject F (ends c) ⟶ 𝟙_ C)
    (f : ∀ c, 𝟙_ C ⟶ endsObject F (ends c)) :
    ∀ x : σ × Bool, endsObject F (sideEnds ends x) ⟶ 𝟙_ C
  | (c, true) => u c
  | (c, false) => mirrorFunctional F G (f c)

/-- The two bundles of a joint on one line. -/
abbrev pairEnds (c : σ) : List (TangleEnd κ) := sideEnds ends (c, true) ++ sideEnds ends (c, false)

/-- The functional of the two bundles of a joint closed round a meridian of colour `dc c`. -/
def capValue (dc : σ → κ) (c : σ) : endsObject F (pairEnds ends c) ⟶ 𝟙_ C :=
  padRight F (rightPartialTrace (F (dc c))
      ((β_ (endsObject F (ends c)) (F (dc c))).hom ≫ (β_ (F (dc c)) (endsObject F (ends c))).hom))
      (dualEnds (ends c)) ≫
    (nestedCaps (Coupon := Coupon) (ends c)).eval F G

omit [Fintype σ] [DecidableEq σ] in
/-- The ends of a row of joints are those of their sides. -/
theorem flatMap_pairEnds (cs : List σ) :
    cs.flatMap (pairEnds ends) = (cs.flatMap jointSides).flatMap (sideEnds ends) :=
  ChainMail.flatMap_pairs _ (fun c => (c, true)) (fun c => (c, false)) cs

omit [Fintype σ] [DecidableEq σ] in
/-- The caps evaluate to the functionals of the joints, side by side. -/
theorem eval_caps (dc : σ → κ) : ∀ cs : List σ,
    (caps ends dc cs : SlicedTangle κ Coupon _ _).eval F G =
      eqToHom (congrArg (endsObject F) (flatMap_pairEnds ends cs).symm) ≫
        closeRow F (pairEnds ends) (capValue F G ends dc) cs
  | [] => (eval_id F G []).trans (Category.id_comp _).symm
  | c :: cs => by
    have hs : (jointSides c).flatMap (sideEnds ends) = pairEnds ends c := by
      simp [jointSides, pairEnds]
    have h : (jointCaps ends dc c : SlicedTangle κ Coupon _ _).eval F G =
        eqToHom (congrArg (endsObject F) hs) ≫ capValue F G ends dc c := by
      rw [jointCaps, eval_copy, eqToHom_refl, Category.comp_id, capValue]
      refine congrArg (eqToHom _ ≫ ·) ((eval_comp F G _ _).trans ?_)
      rw [eval_whiskerRight, ChainMail.eval_meridian]
      rfl
    rw [caps, eval_copy, eqToHom_refl, Category.comp_id, SlicedTangle.tensor, eval_comp,
      eval_whiskerRight, eval_whiskerLeft, h]
    rw [ChainMail.padLeft_nil, eval_caps dc cs]
    refine (congrArg (eqToHom _ ≫ ·) ((ChainMail.padRight_closeEnds F _ _).trans
      ((ChainMail.closeEnds_eqToHom_left F hs _ _).trans (congrArg (_ ≫ ·)
        (ChainMail.closeEnds_eqToHom F (flatMap_pairEnds ends cs).symm _ _))))).trans ?_
    rw [eqToHom_trans_assoc, eqToHom_trans_assoc]
    rfl

variable {k : Type s} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  (blockSides : ν → List (σ × Bool))
  (block : ∀ w, SlicedTangle κ Coupon [] ((blockSides w).flatMap (sideEnds ends)))

omit [Fintype σ] [DecidableEq σ] [Fintype ν] in
/-- The blocks of a list closed side by side have the product of the values of the closed
blocks. -/
theorem endScalar_blocks_closeRow (φ : ∀ x, endsObject F (sideEnds ends x) ⟶ 𝟙_ C) :
    ∀ ws : List ν, endScalar k (X := 𝟙_ C) ((blocks ends blockSides block ws).eval F G ≫
      closeRow F (sideEnds ends) φ (ws.flatMap blockSides)) =
        (ws.map fun w => endScalar k (X := 𝟙_ C)
          ((block w).eval F G ≫ closeRow F (sideEnds ends) φ (blockSides w))).prod
  | [] => (congrArg (endScalar k) (Category.id_comp _)).trans endScalar_id
  | w :: ws => by
    have e : closeRow F (sideEnds ends) φ ((w :: ws).flatMap blockSides) =
      eqToHom (congrArg (endsObject F) List.flatMap_append) ≫
        closeEnds F (closeRow F (sideEnds ends) φ (blockSides w))
          (closeRow F (sideEnds ends) φ (ws.flatMap blockSides)) := by
      rw [closeRow_append, eqToHom_trans_assoc]
      exact (eqToHom_comp_self _ _).symm
    rw [blocks, eval_copy, e]
    simp only [eqToHom_refl, Category.id_comp]
    rw [List.map_cons, List.prod_cons, ← endScalar_blocks_closeRow φ ws, ← endScalar_comp]
    refine congrArg (endScalar k) ?_
    refine (comp_eqToHom_eqToHom_comp _ _ _ _).trans ?_
    exact eval_tensor_closeEnds F G _ _ _ _

end Ribbon

section Modular

variable {k : Type s} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ a : SimpleClass C, HasScalarEnd_o k a.rep] [Fintype (SimpleClass C)]
  [DecidableEq (SimpleClass C)] {Coupon : List (TangleEnd C) → List (TangleEnd C) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd C)⦄, Coupon s t →
    (endsObject (fun X : C => X) s ⟶ endsObject (fun X : C => X) t))
  {σ : Type z} [Fintype σ] [DecidableEq σ] {ν : Type t} [Fintype ν]
  (ends : σ → List (TangleEnd C)) (blockSides : ν → List (σ × Bool))
  (block : ∀ w, SlicedTangle C Coupon [] ((blockSides w).flatMap (sideEnds ends)))
  (hperm : (blockRow blockSides).Perm (capRow σ))

/-- The Kirby loop round the first bundle of a joint, then the caps, is the dimension times the
sum over a basis of the vectors of the bundle. -/
theorem kirbyLoop_nestedCaps {r : List (TangleEnd C)} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      Module.Basis ι k (𝟙_ C ⟶ endsObject (fun X : C => X) r)) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    padRight (fun X : C => X) (kirbyLoop k (endsObject (fun X : C => X) r)) (dualEnds r) ≫
        (nestedCaps (Coupon := Coupon) r).eval (fun X : C => X) G =
      sphericalDim k C • ∑ i, closeEnds (fun X : C => X) (traceDual b i)
        (mirrorFunctional (fun X : C => X) G (b i)) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  simp only [← padRight_comp_nestedCaps, kirbyLoop_eq _ b, padRight,
    MonoidalLinear.smul_whiskerRight, sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp,
    Linear.comp_smul, Linear.smul_comp]
  rfl

open Classical in
/-- **The value of the row**: summed over the colours of its meridians, it is the dimension to the
number of joints times the sum over bases of the vectors of the joints of the product of the
closed blocks. -/
theorem sum_qdim_mul_eval_word {ι : σ → Type*} [∀ c, Fintype (ι c)] [∀ c, DecidableEq (ι c)]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      ∀ c, Module.Basis (ι c) k (𝟙_ C ⟶ endsObject (fun X : C => X) (ends c))) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    ∑ g : σ → SimpleClass C, (∏ c, qdim k (g c).rep) * endScalar k (X := 𝟙_ C)
        ((word ends blockSides block (fun c => (g c).rep) hperm).eval (fun X => X) G) =
      sphericalDim k C ^ Fintype.card σ * ∑ p : ∀ c, ι c, ∏ w, endScalar k (X := 𝟙_ C)
        ((block w).eval (fun X => X) G ≫ closeRow (fun X => X) (sideEnds ends)
          (sideFunctional (fun X => X) G ends (fun c => traceDual (b c) (p c))
            (fun c => b c (p c))) (blockSides w)) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  let I : C → C := fun X => X
  let S := sphericalDim k C
  let E := pairEnds ends
  let L := (Finset.univ : Finset σ).toList
  let q : ∀ c : σ, SimpleClass C → (endsObject I (E c) ⟶ 𝟙_ C) :=
    fun c a => qdim k a.rep • capValue I G ends (fun _ => a.rep) c
  let Q := fun (p : ∀ c, ι c) =>
    sideFunctional I G ends (fun c => traceDual (b c) (p c)) (fun c => b c (p c))
  let P : ∀ c, ι c → (endsObject I (E c) ⟶ 𝟙_ C) := fun c i =>
    closeEnds I (traceDual (b c) i) (mirrorFunctional I G (b c i))
  have hone : ∀ c, ∑ a, q c a = S • ∑ i, P c i := by
    intro c
    refine Eq.trans ?_ (kirbyLoop_nestedCaps G (b c))
    simp only [q, capValue, kirbyLoop, padRight, sum_whiskerRight,
      MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp,
      Linear.comp_smul, Linear.smul_comp]
    rfl
  have hrow : closeRowMultilinear (k := k) I E (fun c => ∑ a, q c a) =
      S ^ Fintype.card σ •
        ∑ p : ∀ c, ι c, eqToHom (congrArg (endsObject I) (flatMap_pairEnds ends L)) ≫
          closeRow I (sideEnds ends) (Q p) (L.flatMap jointSides) := by
    simp only [hone]
    rw [MultilinearMap.map_smul_univ, MultilinearMap.map_sum, Finset.prod_const,
      Finset.card_univ]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    exact ChainMail.closeRow_pairs I (sideEnds ends) (fun c => (c, true)) (fun c => (c, false))
      (Q p) L
  let d₁ : 𝟙_ C ⟶ endsObject I ((blockRow blockSides).flatMap (sideEnds ends)) :=
    (blocks ends blockSides block Finset.univ.toList).eval I G
  let d₂ : endsObject I ((blockRow blockSides).flatMap (sideEnds ends)) ⟶
      endsObject I ((capRow σ).flatMap (sideEnds ends)) := (sortBundles
    (sideEnds ends) (blockRow blockSides) (capRow σ) hperm : SlicedTangle C Coupon _ _).eval I G
  let Z : (σ → SimpleClass C) → (𝟙_ C ⟶ 𝟙_ C) := fun g =>
    (word ends blockSides block (fun c => (g c).rep) hperm).eval I G
  have hword : ∀ g : σ → SimpleClass C, (∏ c, qdim k (g c).rep) • Z g =
      d₁ ≫ d₂ ≫ eqToHom (congrArg (endsObject I) (flatMap_pairEnds ends L).symm) ≫
        closeRowMultilinear (k := k) I E (fun c => q c (g c)) := by
    intro g
    have e : Z g = d₁ ≫ d₂ ≫ eqToHom (congrArg (endsObject I) (flatMap_pairEnds ends L).symm) ≫
        closeRowMultilinear (k := k) I E
          (fun c => capValue I G ends (fun _ => (g c).rep) c) := by
      refine (eval_comp I G _ _).trans ?_
      refine congrArg (d₁ ≫ ·) ((eval_comp I G _ _).trans ?_)
      exact congrArg (d₂ ≫ ·) (eval_caps I G ends _ L)
    rw [e]
    simp only [q]
    rw [MultilinearMap.map_smul_univ, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]
  have hsum : ∑ g : σ → SimpleClass C, (∏ c, qdim k (g c).rep) • Z g =
      S ^ Fintype.card σ • ∑ p, d₁ ≫ closeRow I (sideEnds ends) (Q p) (blockRow blockSides) := by
    simp only [hword, ← Preadditive.comp_sum]
    rw [← MultilinearMap.map_sum, hrow]
    simp only [Linear.comp_smul, Preadditive.comp_sum]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => congrArg (d₁ ≫ ·) ?_)
    refine (congrArg (d₂ ≫ ·) ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _))).trans ?_
    exact ChainMail.eval_sortBundles_comp_closeRow I (sideEnds ends) (Q p) G _ _ _
  have hscalar := congrArg (endScalar k (X := 𝟙_ C)) hsum
  simp only [endScalar_sum, endScalar_smul] at hscalar
  refine hscalar.trans (congrArg _ (Finset.sum_congr rfl fun p _ => ?_))
  refine (endScalar_blocks_closeRow (k := k) I G ends blockSides block (Q p) _).trans ?_
  exact Finset.prod_map_toList _ _

end Modular

end Canon.ShadowRow
