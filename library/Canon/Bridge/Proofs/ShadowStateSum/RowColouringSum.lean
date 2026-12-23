import Canon.Bridge.Proofs.ShadowStateSum.RowEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRedirect

/-!
# The weighted sum of the word of a row

The strands of the bundles carry the labels of the triangles, each joint has one more label for
its meridian, and these are the components of the link. The weighted sum over the colourings of
the components is then the dimension to the number of joints times a sum over the colours of the
triangles: the product of their dimensions times the sum over bases of the vectors of the joints
of the product of the closed blocks. Each triangle may weigh its colour by a factor, such as
that of a change of its framing.

## Main results

* `Canon.ShadowRow.sum_weight_mul_eval_word`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

open SlicedTangle StateSum
open ChainMail (closeRow)

universe v u s z t r

variable {k : Type s} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ a : SimpleClass C, HasScalarEnd_o k a.rep] [Fintype (SimpleClass C)]
  {σ : Type z} [Fintype σ] [DecidableEq σ] {ν : Type t} [Fintype ν]
  {R : Type r} (ends : σ → List (TangleEnd R)) (blockSides : ν → List (σ × Bool))
  (block : ∀ w, SlicedTangle R (NoCoupon R) [] ((blockSides w).flatMap (sideEnds ends)))

/-- Words of rows with equal bundles and the same slices in each block are equal. -/
theorem word_congr {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    {ends₁ ends₂ : σ → List (TangleEnd κ)} (he : ends₁ = ends₂)
    {block₁ : ∀ w, SlicedTangle κ Coupon [] ((blockSides w).flatMap (sideEnds ends₁))}
    {block₂ : ∀ w, SlicedTangle κ Coupon [] ((blockSides w).flatMap (sideEnds ends₂))}
    (hblock : ∀ w, (block₁ w).slices = (block₂ w).slices) (dc : σ → κ)
    (hperm : (blockRow blockSides).Perm (capRow σ)) :
    word ends₁ blockSides block₁ dc hperm = word ends₂ blockSides block₂ dc hperm := by
  subst he
  rw [show block₁ = block₂ from funext fun w => SlicedTangle.ext (hblock w)]

/-- New colours twice are the composed new colours. -/
theorem colourStrands_colourStrands_slice {α β γ : Type*}
    {Coupon : List (TangleEnd γ) → List (TangleEnd γ) → Type*} (f : α → β) (g : β → γ)
    (x : Slice α (NoCoupon α)) :
    Slice.colourStrands (Coupon := Coupon) g
        (Slice.colourStrands (Coupon := NoCoupon β) f x) =
      Slice.colourStrands (g ∘ f) x := by
  obtain ⟨l, y, q⟩ := x
  cases y with
  | coupon box => exact nomatch box
  | _ => simp [Slice.colourStrands, Generator.colourStrands, Prod.map_def, Function.comp_def]

open Classical in
/-- **The weighted sum of the word of a row**, for given bases of the vectors of the joints in
each colouring of the triangles and a weight of the colour of each triangle. -/
theorem sum_weight_mul_eval_word [Fintype R] (wt : R → SimpleClass C → k) {m : ℕ} (ec : R → Fin m)
    (dc : σ → Fin m) (hb : Function.Bijective (Sum.elim ec dc))
    (hperm : (blockRow blockSides).Perm (capRow σ))
    {ι : (R → SimpleClass C) → σ → Type*} [∀ j c, Fintype (ι j c)]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      ∀ j c, Module.Basis (ι j c) k
        (𝟙_ C ⟶ endsObject (fun X : C => X) (newEnds ends (fun e => (j e).rep) c))) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    ∑ f : Fin m → SimpleClass C, (∏ i, qdim k (f i).rep) * (∏ e, wt e (f (ec e))) *
        endScalar k (X := 𝟙_ C)
          ((word (newEnds ends ec) blockSides (newBlock ends blockSides ec block) dc hperm :
              SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).eval
            (fun i => (f i).rep) (noCouponMap fun i => (f i).rep)) =
      sphericalDim k C ^ Fintype.card σ * ∑ j : R → SimpleClass C,
        (∏ e, qdim k (j e).rep) * (∏ e, wt e (j e)) *
        ∑ p : ∀ c, ι j c, ∏ w, endScalar k (X := 𝟙_ C)
          ((newBlock ends blockSides (fun e => (j e).rep) block w :
              SlicedTangle C (NoCoupon C) [] _).eval (fun X => X) (noCouponMap fun X : C => X) ≫
            closeRow (fun X => X) (sideEnds (newEnds ends fun e => (j e).rep))
              (sideFunctional (fun X => X) (noCouponMap fun X : C => X)
                (newEnds ends fun e => (j e).rep) (fun c => traceDual (b j c) (p c))
                (fun c => b j c (p c))) (blockSides w)) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  let E := Equiv.ofBijective _ hb
  let Φ : ((R → SimpleClass C) × (σ → SimpleClass C)) ≃ (Fin m → SimpleClass C) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (E.arrowCongr (Equiv.refl _))
  have hΦ₁ : ∀ j g e, Φ (j, g) (ec e) = j e := fun j g e => by
    have : E.symm (ec e) = Sum.inl e := E.symm_apply_eq.2 rfl
    simp [Φ, Equiv.sumArrowEquivProdArrow, this]
  have hΦ₂ : ∀ j g c, Φ (j, g) (dc c) = g c := fun j g c => by
    have : E.symm (dc c) = Sum.inr c := E.symm_apply_eq.2 rfl
    simp [Φ, Equiv.sumArrowEquivProdArrow, this]
  have key : ∀ j g, (∏ i, qdim k (Φ (j, g) i).rep) * endScalar k (X := 𝟙_ C)
      ((word (newEnds ends ec) blockSides (newBlock ends blockSides ec block) dc hperm :
          SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).eval
        (fun i => (Φ (j, g) i).rep) (noCouponMap fun i => (Φ (j, g) i).rep)) =
      (∏ e, qdim k (j e).rep) * ((∏ c, qdim k (g c).rep) * endScalar k (X := 𝟙_ C)
        ((word (newEnds ends fun e => (j e).rep) blockSides
            (newBlock ends blockSides (fun e => (j e).rep) block) (fun c => (g c).rep) hperm :
          SlicedTangle C (NoCoupon C) [] []).eval (fun X => X) (noCouponMap fun X => X))) := by
    intro j g
    rw [← mul_assoc]
    refine congrArg₂ (· * ·) ?_ (congrArg (endScalar k (X := 𝟙_ C)) ?_)
    · rw [← Fintype.prod_equiv E (fun x => qdim k (Φ (j, g) (E x)).rep) _ fun x => rfl,
        Fintype.prod_sum_type]
      simp [E, hΦ₁, hΦ₂]
    · refine (eval_colourStrands (fun i => (Φ (j, g) i).rep) (fun X => X) _).symm.trans ?_
      rw [colourStrands_word, show (fun i => (Φ (j, g) i).rep) ∘ dc = fun c => (g c).rep from
        funext fun c => congrArg SimpleClass.rep (hΦ₂ j g c)]
      have he : (fun i => (Φ (j, g) i).rep) ∘ ec = fun e => (j e).rep :=
        funext fun e => congrArg SimpleClass.rep (hΦ₁ j g e)
      refine congrArg (fun d : SlicedTangle C (NoCoupon C) [] [] =>
        d.eval (fun X => X) (noCouponMap fun X => X)) (word_congr blockSides ?_ (fun w => ?_) _ _)
      · funext c
        simp [newEnds, ← he, Function.comp_def, Prod.map_def]
      · simp only [newBlock, SlicedTangle.copy, SlicedTangle.colourStrands, List.map_map]
        exact congrArg (fun f => List.map f (block w).slices)
          (funext fun x => (colourStrands_colourStrands_slice _ _ x).trans (by rw [he]))
  rw [← Equiv.sum_comp Φ, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hΦ₁, mul_right_comm (b := ∏ e, wt e (j e)), key, ← Finset.sum_mul, ← Finset.mul_sum]
  refine (congrArg (fun t => (∏ e, qdim k (j e).rep) * t * ∏ e, wt e (j e))
    (sum_qdim_mul_eval_word (k := k) (noCouponMap fun X : C => X) _ blockSides
      (newBlock ends blockSides (fun e => (j e).rep) block) hperm (b j))).trans ?_
  ring

end Canon.ShadowRow
