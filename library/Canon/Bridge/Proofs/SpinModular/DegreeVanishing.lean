import Canon.Bridge.Proofs.SpinModular.Grading
import Canon.Bridge.Proofs.SpinModular.InvertibleComponent
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory

/-!
# Degrees that are not solutions contribute nothing

In a graded modular category whose braiding classes have degree zero and twist `χ c`, shifting the
colour of one component by a braiding class multiplies the value of a link by a character of the
linking of the degrees.  So the colourings of given degrees `g` sum to zero unless
`∑ j, l_ij g_j = l_ii c` for all components `i`.

## Main results

* `Canon.SpinModular.IsBraidingClass.braiding_self`
* `Canon.SpinModular.endScalar_eval_shiftClass`
* `Canon.SpinModular.sum_degree_eval_eq_zero`
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace Canon.SpinModular

open SlicedTangle (NoCoupon noCouponMap)

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)]
  {G : Type*} [AddCommGroup G] [Finite G] {deg : SimpleClass C → G} {χ : AddChar G ℂ}
  {j : SimpleClass C} (hS : IsUnit (sMatrix ℂ C)) (h : IsDegree ℂ deg)

include hS h

omit [Finite G] in
/-- The self-braiding of a braiding class is its twist divided by its dimension. -/
theorem IsBraidingClass.braiding_self (hj : IsBraidingClass deg χ j) :
    (β_ j.rep j.rep).hom =
      (twistScalar ℂ j.rep / qdim ℂ j.rep) • 𝟙 (j.rep ⊗ j.rep) := by
  have := (hj.isInvertibleObject hS h).simple_tensor j.rep
  have hd := qdim_simple_ne_zero (k := ℂ) j.rep
  rw [← endScalar_eq_iff]
  refine mul_right_cancel₀ (mul_ne_zero hd hd) ?_
  have h1 := endScalar_catTrace_braiding (k := ℂ) j.rep
  rw [← endScalar_smul_id (k := ℂ) (β_ j.rep j.rep).hom, catTrace_smul, endScalar_smul,
    catTrace_id] at h1
  rw [← qdim_tensor]
  refine h1.trans ?_
  rw [qdim_tensor]
  field_simp

variable {F : SpatialFramedLink}
  {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
  (hd : d.IsNumberedDiagram)

include hd

omit [Finite G] in
/-- **Shifting the class of one component.** -/
theorem endScalar_eval_shiftClass (hj : IsBraidingClass deg χ j)
    (hi : IsInvertibleObject j.rep) (i : Fin F.numComponents)
    (f : Fin F.numComponents → SimpleClass C) :
    endScalar ℂ (X := 𝟙_ C) (d.eval (fun l => (Function.update f i (shiftClass hi (f i)) l).rep)
        (noCouponMap fun l => (Function.update f i (shiftClass hi (f i)) l).rep)) =
      qdim ℂ j.rep * twistScalar ℂ j.rep ^ F.framingNumber i *
        χ (∑ l, F.linkingMatrix i l • deg (f l)) *
        endScalar ℂ (X := 𝟙_ C) (d.eval (fun l => (f l).rep) (noCouponMap fun l => (f l).rep)) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ (C := C)
  have hd0 := qdim_simple_ne_zero (k := ℂ) j.rep
  have hne : ∀ a : G, χ a ≠ 0 := fun a => (IsUnit.map χ.toMonoidHom (Group.isUnit _)).ne_zero
  rw [endScalar_eval_update_tensor
      (div_ne_zero (twistScalar_ne_zero j.rep) hd0) (hj.braiding_self hS h) (hj.qdim_sq hS h) i hd
      (fun l => (f l).rep) (fun l => χ (deg (f l))) (fun l => hne _)
      (fun l => hj.braiding_comp_braiding hS h (f l))
      (fun l => (Function.update f i (shiftClass hi (f i)) l).rep)
      (by simpa using nonempty_shiftClass_iso hi (f i))
      (fun l hl => ⟨eqToIso (congrArg SimpleClass.rep (Function.update_of_ne hl _ _))⟩),
    div_mul_cancel₀ _ hd0]
  refine congrArg (fun z : ℂ => qdim ℂ j.rep * twistScalar ℂ j.rep ^ F.framingNumber i * z * _) ?_
  classical
  induction (Finset.univ : Finset (Fin F.numComponents)) using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, AddChar.map_add_eq_mul, ih,
      AddChar.map_zsmul_eq_zpow]

open scoped Classical in
/-- **Degree vanishing.** The colourings of degrees `g` sum to zero unless `g` solves the linking
equations. -/
theorem sum_degree_eval_eq_zero (J : AddChar G ℂ → SimpleClass C)
    (hJ : ∀ χ, IsBraidingClass deg χ (J χ)) (c : G) (hd0 : ∀ χ, deg (J χ) = 0)
    (hθ : ∀ χ, twistScalar ℂ (J χ).rep = χ c) (g : Fin F.numComponents → G)
    (i : Fin F.numComponents)
    (hg : ∑ l, F.linkingMatrix i l • g l + F.framingNumber i • c ≠ 0) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin F.numComponents → SimpleClass C =>
        ∀ l, deg (f l) = g l), (∏ l, qdim ℂ (f l).rep) *
      endScalar ℂ (X := 𝟙_ C) (d.eval (fun l => (f l).rep) (noCouponMap fun l => (f l).rep)) =
    0 := by
  obtain ⟨χ, hχ⟩ : ∃ χ : AddChar G ℂ,
      χ (∑ l, F.linkingMatrix i l • g l + F.framingNumber i • c) ≠ 1 := by
    by_contra! hc
    exact hg (AddChar.forall_apply_eq_zero.1 hc)
  have hi := (hJ χ).isInvertibleObject hS h
  set σ : (Fin F.numComponents → SimpleClass C) → (Fin F.numComponents → SimpleClass C) :=
    fun f => Function.update f i (shiftClass hi (f i)) with hσ
  have hbij := bijective_shiftClass hi
  have hdeg : ∀ f, (∀ l, deg (σ f l) = g l) ↔ ∀ l, deg (f l) = g l := fun f => by
    refine forall_congr' fun l => ?_
    by_cases hl : l = i
    · subst hl; simp [hσ, deg_shiftClass h hi, hd0]
    · simp [hσ, hl]
  set S := ∑ f ∈ Finset.univ.filter (fun f : Fin F.numComponents → SimpleClass C =>
        ∀ l, deg (f l) = g l), (∏ l, qdim ℂ (f l).rep) *
      endScalar ℂ (X := 𝟙_ C) (d.eval (fun l => (f l).rep) (noCouponMap fun l => (f l).rep))
    with hSdef
  have key : χ (∑ l, F.linkingMatrix i l • g l + F.framingNumber i • c) * S = S := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_bij (fun f _ => σ f) (fun f hf => ?_) (fun f _ f' _ e => ?_)
      (fun f hf => ?_) fun f hf => ?_
    · rw [Finset.mem_filter] at hf ⊢
      exact ⟨Finset.mem_univ _, (hdeg f).2 hf.2⟩
    · funext l
      by_cases hl : l = i
      · subst hl
        exact hbij.injective (by simpa [hσ] using congrFun e l)
      · simpa [hσ, hl] using congrFun e l
    · obtain ⟨a, ha⟩ := hbij.surjective (f i)
      have hf' : σ (Function.update f i a) = f := by
        funext l
        by_cases hl : l = i <;> simp [hσ, hl, ha]
      rw [Finset.mem_filter] at hf
      exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hdeg _).1 (fun l => by rw [hf']; exact hf.2 l)⟩, hf'⟩
    · rw [Finset.mem_filter] at hf
      have hprod : ∏ l, qdim ℂ (σ f l).rep =
          qdim ℂ (J χ).rep * ∏ l, qdim ℂ (f l).rep := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (fun l => qdim ℂ (f l).rep) (Finset.mem_univ i), ← mul_assoc,
          ← qdim_shiftClass hi]
        refine congrArg₂ (· * ·) (by simp [hσ]) (Finset.prod_congr rfl fun l hl => ?_)
        simp [hσ, Finset.ne_of_mem_erase hl]
      rw [hprod, hσ, endScalar_eval_shiftClass hS h hd (hJ χ) hi i f, hθ,
        Finset.sum_congr rfl fun l _ => congrArg (F.linkingMatrix i l • ·) (hf.2 l),
        AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow χ (F.framingNumber i) c]
      linear_combination -((∏ l, qdim ℂ (f l).rep) * χ (∑ l, F.linkingMatrix i l • g l) *
        χ c ^ F.framingNumber i * endScalar ℂ (X := 𝟙_ C)
          (d.eval (fun l => (f l).rep) (noCouponMap fun l => (f l).rep))) * (hJ χ).qdim_sq hS h
  by_contra hS0
  exact hχ (mul_right_cancel₀ hS0 (key.trans (one_mul _).symm))

end Canon.SpinModular

end
