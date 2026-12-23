import Canon.Lemmas.ComplementaryLemmas.Soergel.Demazure
import Canon.Lemmas.RepresentationTheory.Soergel.BottSamelsonGrading
import Canon.Lemmas.RepresentationTheory.Soergel.RankTwo

/-!
# The 6-valent vertex of type `A₂`

For simple reflections `s`, `t` with `m_st = 3` there is exactly one bimodule map
`B_s B_t B_s → B_t B_s B_t` of degree zero with `1 ↦ 1`, and the 1-tensor does not generate
`B_s B_t B_s`.
-/

open Module TensorProduct
open CoxeterSystem (braidWord)

namespace ComplementaryLemmas

namespace SixValent

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

/-- Two simple reflections of type `A₂` with a fundamental weight `x` of the first. -/
structure Pair (s t : B) (x : Dual k h) : Prop where
  /-- The root of the first reflection is surjective. -/
  surj_left : Function.Surjective (P.root s)
  /-- The root of the second reflection is surjective. -/
  surj_right : Function.Surjective (P.root t)
  /-- The entry `⟨α_s^∨, α_t⟩` of the Cartan matrix. -/
  root_right : P.root t (P.coroot s) = -1
  /-- The entry `⟨α_t^∨, α_s⟩` of the Cartan matrix. -/
  root_left : P.root s (P.coroot t) = -1
  /-- The weight on the first coroot. -/
  weight_left : x (P.coroot s) = 1
  /-- The weight on the second coroot. -/
  weight_right : x (P.coroot t) = 0

variable {s t : B} {x : Dual k h}

/-- The weight `x₁ = x`. -/
noncomputable abbrev x₁ (_ : Pair P s t x) : SymPol k h := SymmetricAlgebra.ι k _ x

/-- The weight `x₂ = x - α_s`. -/
noncomputable abbrev x₂ (_ : Pair P s t x) : SymPol k h :=
  SymmetricAlgebra.ι k _ x - SymmetricAlgebra.ι k _ (P.root s)

/-- The weight `x₃ = x - α_s - α_t`. -/
noncomputable abbrev x₃ (_ : Pair P s t x) : SymPol k h :=
  SymmetricAlgebra.ι k _ x - SymmetricAlgebra.ι k _ (P.root s) - SymmetricAlgebra.ι k _ (P.root t)

variable {P}
variable (H : Pair P s t x)

include H in
theorem act_left : P.polyAction cs (cs.simple s) (x₁ P H) = x₂ P H ∧
    P.polyAction cs (cs.simple s) (x₂ P H) = x₁ P H ∧
    P.polyAction cs (cs.simple s) (x₃ P H) = x₃ P H := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [x₁, x₂, x₃, map_sub, polyAction_simple_linear, H.weight_left, H.root_right,
    P.root_coroot, one_smul, two_smul, neg_smul] <;> ring

include H in
theorem act_right : P.polyAction cs (cs.simple t) (x₁ P H) = x₁ P H ∧
    P.polyAction cs (cs.simple t) (x₂ P H) = x₃ P H ∧
    P.polyAction cs (cs.simple t) (x₃ P H) = x₂ P H := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [x₁, x₂, x₃, map_sub, polyAction_simple_linear, H.weight_right, H.root_left,
    P.root_coroot, zero_smul, one_smul, two_smul, neg_smul] <;> ring

/-- Polynomials invariant under the first reflection. -/
theorem mem_left : x₁ P H + x₂ P H ∈ P.invariantSubalgebra cs s ∧
    x₁ P H * x₂ P H ∈ P.invariantSubalgebra cs s ∧ x₃ P H ∈ P.invariantSubalgebra cs s := by
  obtain ⟨a1, a2, a3⟩ := act_left cs H
  refine ⟨?_, ?_, ?_⟩ <;> refine (AlgHom.mem_equalizer _ _ _).mpr ?_
  · rw [map_add, a1, a2, add_comm]; rfl
  · rw [map_mul, a1, a2, mul_comm]; rfl
  · exact a3

/-- Polynomials invariant under the second reflection. -/
theorem mem_right : x₁ P H ∈ P.invariantSubalgebra cs t ∧
    x₂ P H * x₃ P H ∈ P.invariantSubalgebra cs t := by
  obtain ⟨b1, b2, b3⟩ := act_right cs H
  refine ⟨(AlgHom.mem_equalizer _ _ _).mpr b1, (AlgHom.mem_equalizer _ _ _).mpr ?_⟩
  rw [map_mul, b2, b3, mul_comm]; rfl

/-- The polynomials invariant under both reflections. -/
noncomputable abbrev invariants (P : M.Realization k h) (s t : B) : Subalgebra k (SymPol k h) :=
  P.invariantSubalgebra cs s ⊓ P.invariantSubalgebra cs t

/-- The elementary symmetric polynomials in `x₁, x₂, x₃` are invariant. -/
theorem symm_mem : x₁ P H + x₂ P H + x₃ P H ∈ invariants cs P s t ∧
    x₁ P H * x₂ P H + x₁ P H * x₃ P H + x₂ P H * x₃ P H ∈ invariants cs P s t ∧
    x₁ P H * x₂ P H * x₃ P H ∈ invariants cs P s t := by
  obtain ⟨a1, a2, a3⟩ := act_left cs H
  obtain ⟨b1, b2, b3⟩ := act_right cs H
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> refine (AlgHom.mem_equalizer _ _ _).mpr ?_ <;>
  simp only [map_add, map_mul, a1, a2, a3, b1, b2, b3, AlgHom.id_apply] <;> ring

/-- A linear form that vanishes on both coroots is invariant. -/
theorem linear_mem {ξ : Dual k h} (h1 : ξ (P.coroot s) = 0) (h2 : ξ (P.coroot t) = 0) :
    SymmetricAlgebra.ι k _ ξ ∈ invariants cs P s t := by
  refine ⟨(AlgHom.mem_equalizer _ _ _).mpr ?_, (AlgHom.mem_equalizer _ _ _).mpr ?_⟩ <;>
  simp [polyAction_simple_linear, h1, h2]

/-- A subring that contains the common invariants and `x₁` contains the invariants of `t`. -/
theorem mem_of_mem_invariant (S : Subring (SymPol k h)) (hS : ∀ f ∈ invariants cs P s t, f ∈ S)
    (hx : x₁ P H ∈ S) {f : SymPol k h} (hf : f ∈ P.invariantSubalgebra cs t) : f ∈ S := by
  obtain ⟨b1, b2, b3⟩ := act_right cs H
  obtain ⟨e1, e2, -⟩ := symm_mem cs H
  let T : Subring (SymPol k h) := S ⊓ (P.invariantSubalgebra cs t).toSubring
  have hT : ∀ f ∈ invariants cs P s t, f ∈ T := fun f hf ↦ ⟨hS f hf, hf.2⟩
  have hxT : x₁ P H ∈ T := ⟨hx, (AlgHom.mem_equalizer _ _ _).mpr b1⟩
  have hp : x₂ P H + x₃ P H ∈ T := by
    have := sub_mem (hT _ e1) hxT
    rwa [show x₁ P H + x₂ P H + x₃ P H - x₁ P H = x₂ P H + x₃ P H by ring] at this
  have hq : x₂ P H * x₃ P H ∈ T := by
    have := sub_mem (hT _ e2) (mul_mem hxT hp)
    rwa [show x₁ P H * x₂ P H + x₁ P H * x₃ P H + x₂ P H * x₃ P H -
      x₁ P H * (x₂ P H + x₃ P H) = x₂ P H * x₃ P H by ring] at this
  have key (f : SymPol k h) : ∃ a ∈ T, ∃ b ∈ T, f = a + x₂ P H * b := by
    induction f using SymmetricAlgebra.induction with
    | algebraMap r =>
      exact ⟨_, hT _ (Subalgebra.algebraMap_mem _ r), 0, zero_mem _, by ring⟩
    | ι ξ =>
      let c := ξ (P.coroot s)
      let d := ξ (P.coroot t)
      have hd (e : k) : algebraMap k (SymPol k h) e ∈ T := hT _ (Subalgebra.algebraMap_mem _ e)
      refine ⟨SymmetricAlgebra.ι k _ (ξ - (c + d) • x - d • (x - P.root s)) +
        algebraMap k (SymPol k h) (c + d) * x₁ P H, add_mem (hT _ (linear_mem cs ?_ ?_))
          (mul_mem (hd _) hxT), algebraMap k (SymPol k h) d, hd _, ?_⟩
      · simp [H.weight_left, P.root_coroot, c, d]
        ring
      · simp [H.weight_right, H.root_left, c, d]
      · simp only [map_sub, map_smul, Algebra.smul_def, x₁, x₂]
        ring
    | mul f g hf hg =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hf
      obtain ⟨a', ha', b', hb', rfl⟩ := hg
      refine ⟨a * a' - x₂ P H * x₃ P H * (b * b'), sub_mem (mul_mem ha ha')
        (mul_mem hq (mul_mem hb hb')), a * b' + a' * b + (x₂ P H + x₃ P H) * (b * b'),
        add_mem (add_mem (mul_mem ha hb') (mul_mem ha' hb)) (mul_mem hp (mul_mem hb hb')), ?_⟩
      ring
    | add f g hf hg =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hf
      obtain ⟨a', ha', b', hb', rfl⟩ := hg
      exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by ring⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := key f
  have ha' : P.polyAction cs (cs.simple t) a = a := (AlgHom.mem_equalizer _ _ _).mp ha.2
  have hb' : P.polyAction cs (cs.simple t) b = b := (AlgHom.mem_equalizer _ _ _).mp hb.2
  have hab : P.polyAction cs (cs.simple t) (a + x₂ P H * b) = a + x₂ P H * b :=
    (AlgHom.mem_equalizer _ _ _).mp hf
  rw [map_add, map_mul, ha', hb', b2] at hab
  have hb0 : b = 0 := root_mul_eq_zero P H.surj_right (by linear_combination -hab)
  rw [hb0, mul_zero, add_zero]
  exact ha.1

section Middle

variable {A : Type*} [CommRing A] (α δ : SymPol k h →+* A)

/-- The value `x₁ + x₂ - x₃'` of the vertex at `x₁` in the second factor. -/
noncomputable def valueOne : A := α (x₁ P H) + α (x₂ P H) - δ (x₃ P H)

/-- The value of the vertex at `x₁` in the second and in the third factor. -/
noncomputable def valueTwo : A :=
  (α (x₁ P H) + α (x₂ P H)) * valueOne H α δ - α (x₁ P H) * α (x₂ P H)

/-- The part of `f` without `x₁`, in the decomposition `R = R^s ⊕ x₁ R^s`. -/
noncomputable def part (f : SymPol k h) : SymPol k h := f - x₁ P H * P.demazureOperator s f

/-- The vertex on the two middle factors. -/
noncomputable def middle (b c : SymPol k h) : A :=
  α (part H b) * δ (part H c) +
    valueOne H α δ * (α (P.demazureOperator s b) * δ (part H c) +
      α (part H b) * δ (P.demazureOperator s c)) +
    valueTwo H α δ * (α (P.demazureOperator s b) * δ (P.demazureOperator s c))

include H in
/-- The part without `x₁` is linear over the invariants of `s`. -/
theorem part_mul {f : SymPol k h} (hf : f ∈ P.invariantSubalgebra cs s) (g : SymPol k h) :
    part H (f * g) = f * part H g := by
  rw [part, part, demazure_mul_of_mem P cs H.surj_left hf]
  ring

/-- The vertex is linear over the invariants of `s` on the left. -/
theorem middle_mul_left {f : SymPol k h} (hf : f ∈ P.invariantSubalgebra cs s) (b c : SymPol k h) :
    middle H α δ (f * b) c = α f * middle H α δ b c := by
  simp only [middle, part_mul cs H hf, demazure_mul_of_mem P cs H.surj_left hf, map_mul]
  ring

/-- The vertex is linear over the invariants of `s` on the right. -/
theorem middle_mul_right {f : SymPol k h} (hf : f ∈ P.invariantSubalgebra cs s) (b c : SymPol k h) :
    middle H α δ b (f * c) = δ f * middle H α δ b c := by
  simp only [middle, part_mul cs H hf, demazure_mul_of_mem P cs H.surj_left hf, map_mul]
  ring

/-- The weight `x₁` passes through the middle tensor sign. -/
theorem middle_weight (hαδ : ∀ f ∈ invariants cs P s t, α f = δ f) (b c : SymPol k h) :
    middle H α δ (x₁ P H * b) c = middle H α δ b (x₁ P H * c) := by
  obtain ⟨e1, e2, e3⟩ := symm_mem cs H
  have E1 := hαδ _ e1
  have E2 := hαδ _ e2
  have E3 := hαδ _ e3
  simp only [map_add, map_mul] at E1 E2 E3
  have hd (f : SymPol k h) : P.demazureOperator s (x₁ P H * f) =
      part H f + (x₁ P H + x₂ P H) * P.demazureOperator s f := by
    rw [demazure_mul P cs H.surj_left, demazure_linear P cs H.surj_left, H.weight_left, map_one,
      (act_left cs H).1, part]
    ring
  have hp (f : SymPol k h) : part H (x₁ P H * f) = -(x₁ P H * x₂ P H * P.demazureOperator s f) := by
    rw [part, hd, part]
    ring
  simp only [middle, hd, hp, map_add, map_mul, map_neg, valueTwo, valueOne]
  linear_combination α (P.demazureOperator s b) * δ (P.demazureOperator s c) *
    (((α (x₁ P H) + α (x₂ P H)) ^ 2 - α (x₁ P H) * α (x₂ P H)) * E1 -
      (α (x₁ P H) + α (x₂ P H)) * E2 + E3) +
    α (part H b) * δ (P.demazureOperator s c) * ((α (x₁ P H) + α (x₂ P H)) * E1 - E2)

/-- An invariant of `t` passes through the middle tensor sign. -/
theorem middle_balanced (hαδ : ∀ f ∈ invariants cs P s t, α f = δ f) {f : SymPol k h}
    (hf : f ∈ P.invariantSubalgebra cs t) (b c : SymPol k h) :
    middle H α δ (f * b) c = middle H α δ b (f * c) := by
  have hadd (b b' c : SymPol k h) :
      middle H α δ (b + b') c = middle H α δ b c + middle H α δ b' c := by
    simp only [middle, part, map_add, map_sub, map_mul]; ring
  have hadd' (b c c' : SymPol k h) :
      middle H α δ b (c + c') = middle H α δ b c + middle H α δ b c' := by
    simp only [middle, part, map_add, map_sub, map_mul]; ring
  have hneg (b c : SymPol k h) : middle H α δ (-b) c = -middle H α δ b c := by
    simp only [middle, part, map_neg, map_sub, map_mul]; ring
  have hneg' (b c : SymPol k h) : middle H α δ b (-c) = -middle H α δ b c := by
    simp only [middle, part, map_neg, map_sub, map_mul]; ring
  let S : Subring (SymPol k h) :=
    { carrier := {f | ∀ b c, middle H α δ (f * b) c = middle H α δ b (f * c)}
      one_mem' := fun b c ↦ by rw [one_mul, one_mul]
      zero_mem' := fun b c ↦ by simp [middle, part]
      mul_mem' := fun {f g} hf hg b c ↦ by
        rw [mul_assoc, hf, hg, mul_left_comm, mul_assoc]
      add_mem' := fun {f g} hf hg b c ↦ by
        rw [add_mul, add_mul, hadd, hadd', hf, hg]
      neg_mem' := fun {f} hf b c ↦ by
        rw [neg_mul, neg_mul, hneg, hneg', hf] }
  refine mem_of_mem_invariant cs H S (fun f hf b c ↦ ?_) (middle_weight cs H α δ hαδ) hf b c
  rw [middle_mul_left cs H α δ hf.1, middle_mul_right cs H α δ hf.1, hαδ f hf]

end Middle

/-- The vertex on `R ⊗ R ⊗ R ⊗ R`: a linear map that respects the tensor signs of `B_s B_t B_s`. -/
theorem exists_linearMap {A : Type*} [CommRing A] [Algebra k A]
    (α δ : SymPol k h →+* A)
    (hα : ∀ r : k, α (algebraMap k _ r) = algebraMap k A r)
    (hαδ : ∀ f ∈ invariants cs P s t, α f = δ f) :
    ∃ F : (⨂[k] _ : Fin ([s, t, s].length + 1), SymmetricAlgebra k (Dual k h)) →ₗ[k] A,
      (∀ g, F (PiTensorProduct.tprod k g) = α (g 0) * middle H α δ (g 1) (g 2) * δ (g 3)) ∧
      ∀ y ∈ P.bottSamelsonIdeal cs [s, t, s], F y = 0 := by
  have hadd (b b' c : SymPol k h) :
      middle H α δ (b + b') c = middle H α δ b c + middle H α δ b' c := by
    simp only [middle, part, map_add, map_sub, map_mul]; ring
  have hadd' (b c c' : SymPol k h) :
      middle H α δ b (c + c') = middle H α δ b c + middle H α δ b c' := by
    simp only [middle, part, map_add, map_sub, map_mul]; ring
  have hk (r : k) : algebraMap k (SymPol k h) r ∈ invariants cs P s t :=
    Subalgebra.algebraMap_mem _ r
  have hα' (r : k) (f : SymPol k h) : α (r • f) = r • α f := by
    rw [Algebra.smul_def, map_mul, hα, Algebra.smul_def]
  have hδ' (r : k) (f : SymPol k h) : δ (r • f) = r • δ f := by
    rw [Algebra.smul_def, map_mul, ← hαδ _ (hk r), hα, Algebra.smul_def]
  have hsmul (r : k) (b c : SymPol k h) : middle H α δ (r • b) c = r • middle H α δ b c := by
    rw [Algebra.smul_def, middle_mul_left cs H _ _ (hk r).1, hα, Algebra.smul_def]
  have hsmul' (r : k) (b c : SymPol k h) : middle H α δ b (r • c) = r • middle H α δ b c := by
    rw [Algebra.smul_def, middle_mul_right cs H _ _ (hk r).1, ← hαδ _ (hk r), hα, Algebra.smul_def]
  let F₀ : MultilinearMap k (fun _ : Fin 4 ↦ SymmetricAlgebra k (Dual k h)) A :=
    MultilinearMap.mk' (fun g ↦ α (g 0) * middle H α δ (g 1) (g 2) * δ (g 3))
      (fun g i x y ↦ by fin_cases i <;> simp [hadd, hadd', add_mul, mul_add])
      (fun g i c x ↦ by fin_cases i <;> simp [hsmul, hsmul', hα', hδ'])
  let F : (⨂[k] _ : Fin ([s, t, s].length + 1), SymmetricAlgebra k (Dual k h)) →ₗ[k] A :=
    PiTensorProduct.lift F₀
  have hF (g : Fin ([s, t, s].length + 1) → SymmetricAlgebra k (Dual k h)) :
      F (PiTensorProduct.tprod k g) = α (g 0) * middle H α δ (g 1) (g 2) * δ (g 3) :=
    PiTensorProduct.lift.tprod (φ := F₀) g
  refine ⟨F, hF, fun y hy ↦ ?_⟩
  suffices h : ∀ a, F (a * y) = 0 by rw [← one_mul y]; exact h 1
  induction hy using Submodule.span_induction with
  | zero => intro a; rw [mul_zero, map_zero]
  | add x y _ _ hx hy => intro a; rw [mul_add, map_add, hx, hy, add_zero]
  | smul c x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  | mem y hy =>
    obtain ⟨i, f, hf, rfl⟩ := hy
    intro a
    induction a using PiTensorProduct.induction_on with
    | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
    | smul_tprod r g =>
      have hm (g' : Fin ([s, t, s].length + 1) → SymmetricAlgebra k (Dual k h)) :
          r • PiTensorProduct.tprod k g * PiTensorProduct.tprod k g' =
            r • PiTensorProduct.tprod k (g * g') := by
        have := PiTensorProduct.smul_tprod_mul_smul_tprod r 1 g g'
        rwa [one_smul, mul_one] at this
      rw [mul_sub, map_sub, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
        hm, hm, map_smul, map_smul, hF, hF, sub_eq_zero]
      refine congrArg (r • ·) ?_
      change Fin 3 at i
      fin_cases i
      · change α (g 0 * f) * middle H α δ (g 1 * 1) (g 2 * 1) * δ (g 3 * 1) =
          α (g 0 * 1) * middle H α δ (g 1 * f) (g 2 * 1) * δ (g 3 * 1)
        rw [mul_comm (g 1) f, middle_mul_left cs H α δ hf]
        simp only [mul_one, map_mul]
        ring
      · change α (g 0 * 1) * middle H α δ (g 1 * f) (g 2 * 1) * δ (g 3 * 1) =
          α (g 0 * 1) * middle H α δ (g 1 * 1) (g 2 * f) * δ (g 3 * 1)
        simp only [mul_one]
        rw [mul_comm (g 1) f, mul_comm (g 2) f, middle_balanced cs H α δ hαδ hf]
      · change α (g 0 * 1) * middle H α δ (g 1 * 1) (g 2 * f) * δ (g 3 * 1) =
          α (g 0 * 1) * middle H α δ (g 1 * 1) (g 2 * 1) * δ (g 3 * f)
        rw [mul_comm (g 2) f, middle_mul_right cs H α δ hf]
        simp only [mul_one, map_mul]
        ring

include cs in
/-- The middle part of the vertex on `1 ⊗ 1`. -/
theorem middle_one {A : Type*} [CommRing A] (α δ : SymPol k h →+* A) :
    middle H α δ 1 1 = 1 := by
  have h1 : P.demazureOperator s 1 = 0 :=
    demazure_eq_zero P cs H.surj_left (one_mem (P.invariantSubalgebra cs s))
  simp [middle, part, h1]

include cs in
/-- The middle part of the vertex on `x₁ ⊗ 1`. -/
theorem middle_weight_one {A : Type*} [CommRing A] (α δ : SymPol k h →+* A) :
    middle H α δ (x₁ P H) 1 = valueOne H α δ := by
  have h1 : P.demazureOperator s 1 = 0 :=
    demazure_eq_zero P cs H.surj_left (one_mem (P.invariantSubalgebra cs s))
  have hx : P.demazureOperator s (x₁ P H) = 1 := by
    rw [demazure_linear P cs H.surj_left, H.weight_left, map_one]
  simp [middle, part, h1, hx]

/-- An element of `R ⊗ R` acts on `B_w` by multiplication. -/
theorem tmul_smul_eq (w : List B) (f g : SymPol k h) (m : P.BottSamelson cs w) :
    (f ⊗ₜ[k] g : SymPol k h ⊗[k] SymPol k h) • m =
      P.bottSamelsonHom cs w 0 f * P.bottSamelsonHom cs w (Fin.last _) g * m := by
  refine congrArg (fun a : P.BottSamelson cs w ↦ a * m) ?_
  exact (congrArg (Ideal.Quotient.mk (P.bottSamelsonIdeal cs w))
    (Algebra.TensorProduct.productMap_apply_tmul _ _ f g)).trans (map_mul _ _ _)

/-- `B_w` is spanned by the pure tensors. -/
theorem bottSamelson_induction {w : List B} {p : P.BottSamelson cs w → Prop}
    (hadd : ∀ x y, p x → p y → p (x + y))
    (htprod : ∀ g, p (Ideal.Quotient.mk (P.bottSamelsonIdeal cs w) (PiTensorProduct.tprod k g)))
    (m : P.BottSamelson cs w) : p m := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m
  induction a using PiTensorProduct.induction_on with
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  | smul_tprod r g =>
    have := htprod (Function.update g 0 (r • g 0))
    rwa [MultilinearMap.map_update_smul, Function.update_eq_self] at this

include cs in
/-- The vertex keeps the degree, for any family `D` of homogeneous pieces. -/
theorem middle_mem {A : Type*} [CommRing A] (α δ : SymPol k h →+* A)
    (D : ℕ → AddSubgroup A) (hD : ∀ m n, ∀ a ∈ D m, ∀ b ∈ D n, a * b ∈ D (m + n))
    (hα : ∀ n, ∀ f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n, α f ∈ D n)
    (hδ : ∀ n, ∀ f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n, δ f ∈ D n) {p q : ℕ}
    {b c : SymPol k h} (hb : b ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ p)
    (hc : c ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ q) :
    middle H α δ b c ∈ D (p + q) := by
  have hι (ξ : Dual k h) : SymmetricAlgebra.ι k _ ξ ∈
      LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ 1 := by
    rw [pow_one]; exact LinearMap.mem_range_self _ _
  have hx1 := hι x
  have hx2 := sub_mem hx1 (hι (P.root s))
  have hx3 := sub_mem hx2 (hι (P.root t))
  have hv1 : valueOne H α δ ∈ D 1 := sub_mem (add_mem (hα 1 _ hx1) (hα 1 _ hx2)) (hδ 1 _ hx3)
  have hv2 : valueTwo H α δ ∈ D 2 := sub_mem (hD 1 1 _ (add_mem (hα 1 _ hx1) (hα 1 _ hx2)) _ hv1)
    (hD 1 1 _ (hα 1 _ hx1) _ (hα 1 _ hx2))
  have hcases {n : ℕ} {f : SymPol k h}
      (hf : f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n) :
      P.demazureOperator s f = 0 ∨ ∃ m, n = m + 1 ∧
        P.demazureOperator s f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ m := by
    cases n with
    | zero =>
      rw [pow_zero, Submodule.mem_one] at hf
      obtain ⟨r, rfl⟩ := hf
      exact .inl (demazure_eq_zero P cs H.surj_left (Subalgebra.algebraMap_mem _ r))
    | succ m => exact .inr ⟨m, rfl, demazure_mem_pow P cs H.surj_left hf⟩
  have hpart {n : ℕ} {f : SymPol k h}
      (hf : f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n) :
      part H f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n := by
    refine sub_mem hf ?_
    obtain h0 | ⟨m, rfl, h0⟩ := hcases hf
    · rw [h0, mul_zero]; exact zero_mem _
    · rw [pow_succ']; exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) h0
  have hone {n : ℕ} {f : SymPol k h}
      (hf : f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n) :
      valueOne H α δ * α (P.demazureOperator s f) ∈ D n ∧
        valueOne H α δ * δ (P.demazureOperator s f) ∈ D n := by
    obtain h0 | ⟨m, rfl, h0⟩ := hcases hf
    · rw [h0, map_zero, map_zero, mul_zero]; exact ⟨zero_mem _, zero_mem _⟩
    · rw [add_comm]; exact ⟨hD _ _ _ hv1 _ (hα _ _ h0), hD _ _ _ hv1 _ (hδ _ _ h0)⟩
  refine add_mem (add_mem (hD _ _ _ (hα _ _ (hpart hb)) _ (hδ _ _ (hpart hc))) ?_) ?_
  · rw [mul_add, ← mul_assoc, mul_left_comm]
    exact add_mem (hD _ _ _ (hone hb).1 _ (hδ _ _ (hpart hc)))
      (hD _ _ _ (hα _ _ (hpart hb)) _ (hone hc).2)
  · obtain h0 | ⟨m, rfl, h0⟩ := hcases hb
    · rw [h0, map_zero, zero_mul, mul_zero]; exact zero_mem _
    obtain h1 | ⟨n, rfl, h1⟩ := hcases hc
    · rw [h1, map_zero, mul_zero, mul_zero]; exact zero_mem _
    rw [show m + 1 + (n + 1) = 2 + (m + n) by ring]
    exact hD _ _ _ hv2 _ (hD _ _ _ (hα _ _ h0) _ (hδ _ _ h1))

include H in
/-- The 6-valent vertex `B_s B_t B_s → B_t B_s B_t`. -/
theorem exists_vertex :
    ∃ f : P.BottSamelson cs [s, t, s] →ₗ[SymPol k h ⊗[k] SymPol k h] P.BottSamelson cs [t, s, t],
    f 1 = 1 ∧ f (P.bottSamelsonHom cs [s, t, s] 1 (x₁ P H)) = valueOne H
        (P.bottSamelsonHom cs [t, s, t] 0) (P.bottSamelsonHom cs [t, s, t] (Fin.last _)) ∧
      ∀ i, ∀ y ∈ P.bottSamelsonGrading cs [s, t, s] i,
        f y ∈ P.bottSamelsonGrading cs [t, s, t] i := by
  let α := P.bottSamelsonHom cs [t, s, t] 0
  let δ := P.bottSamelsonHom cs [t, s, t] (Fin.last _)
  let _ : Algebra k (P.BottSamelson cs [t, s, t]) := (α.comp (algebraMap k _)).toAlgebra
  have hαδ : ∀ f ∈ invariants cs P s t, α f = δ f := fun f hf ↦
    (P.bottSamelsonHom_eq cs (w := [t, s, t]) 0 hf.2).trans
      ((P.bottSamelsonHom_eq cs (w := [t, s, t]) 1 hf.1).trans
        (P.bottSamelsonHom_eq cs (w := [t, s, t]) 2 hf.2))
  obtain ⟨F, hF, hF0⟩ := exists_linearMap cs H α δ (fun _ ↦ rfl) hαδ
  let f₀ : P.BottSamelson cs [s, t, s] →+ P.BottSamelson cs [t, s, t] :=
    QuotientAddGroup.lift (P.bottSamelsonIdeal cs [s, t, s]).toAddSubgroup F.toAddMonoidHom hF0
  have hf₀ (g) : f₀ (Ideal.Quotient.mk _ (PiTensorProduct.tprod k g)) =
      α (g 0) * middle H α δ (g 1) (g 2) * δ (g 3) := hF g
  have hsmul (c : SymPol k h ⊗[k] SymPol k h) (m : P.BottSamelson cs [s, t, s]) :
      f₀ (c • m) = c • f₀ m := by
    induction c using TensorProduct.induction_on with
    | zero =>
      exact (congrArg f₀ (zero_smul (SymPol k h ⊗[k] SymPol k h) m)).trans
        ((map_zero f₀).trans (zero_smul (SymPol k h ⊗[k] SymPol k h) (f₀ m)).symm)
    | add a b ha hb =>
      refine (congrArg f₀ (add_smul a b m)).trans ((map_add f₀ _ _).trans ?_)
      exact (congrArg₂ (· + ·) ha hb).trans (add_smul a b _).symm
    | tmul a b =>
      refine (congrArg f₀ (tmul_smul_eq cs _ a b m)).trans
        (.trans ?_ (tmul_smul_eq cs _ a b _).symm)
      induction m using bottSamelson_induction with
      | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
      | htprod g =>
        have hg : P.bottSamelsonHom cs [s, t, s] 0 a *
            P.bottSamelsonHom cs [s, t, s] (Fin.last _) b *
              Ideal.Quotient.mk _ (PiTensorProduct.tprod k g) =
            Ideal.Quotient.mk _ (PiTensorProduct.tprod k
              (Pi.mulSingle 0 a * Pi.mulSingle (Fin.last _) b * g)) := by
          rw [← PiTensorProduct.tprod_mul_tprod, ← PiTensorProduct.tprod_mul_tprod]
          rw [map_mul, map_mul]
          rfl
        refine (congrArg f₀ hg).trans ((hf₀ _).trans
          (.trans ?_ (congrArg (α a * δ b * ·) (hf₀ g)).symm))
        change α (a * 1 * g 0) * middle H α δ (1 * 1 * g 1) (1 * 1 * g 2) * δ (1 * b * g 3) =
          α a * δ b * (α (g 0) * middle H α δ (g 1) (g 2) * δ (g 3))
        simp only [mul_one, one_mul, map_mul]
        ring
  refine ⟨{ f₀ with map_smul' := hsmul }, ?_, ?_, fun i y hy ↦ ?_⟩
  · refine (hf₀ 1).trans ?_
    simp only [Pi.one_apply, map_one, one_mul, mul_one]
    exact middle_one cs H α δ
  · refine (hf₀ (Pi.mulSingle 1 (x₁ P H))).trans ?_
    change α 1 * middle H α δ (x₁ P H) 1 * δ 1 = _
    rw [map_one, map_one, one_mul, mul_one, middle_weight_one cs H]
  · change f₀ y ∈ _
    induction hy using AddSubgroup.closure_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
    | mem y hy =>
      obtain ⟨g, n, hg, rfl, rfl⟩ := hy
      rw [hf₀]
      let D (n : ℕ) := P.bottSamelsonGrading cs [t, s, t] (2 * n - 3)
      have hD (m n : ℕ) (a) (ha : a ∈ D m) (b) (hb : b ∈ D n) : a * b ∈ D (m + n) := by
        have h := P.mul_mem_bottSamelsonGrading cs ha hb
        rwa [show 2 * (m : ℤ) - 3 + (2 * n - 3) + ([t, s, t].length : ℤ) =
          2 * ((m + n : ℕ) : ℤ) - 3 by push_cast [List.length_cons, List.length_nil]; ring] at h
      have hα (n : ℕ) (f : SymPol k h)
          (hf : f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n) :
          α f ∈ D n := P.bottSamelsonSingle_mem_grading cs [t, s, t] 0 hf
      have hδ (n : ℕ) (f : SymPol k h)
          (hf : f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n) :
          δ f ∈ D n := P.bottSamelsonSingle_mem_grading cs [t, s, t] (Fin.last _) hf
      have h := hD _ _ _ (hD _ _ _ (hα _ _ (hg 0)) _
        (middle_mem cs H α δ D hD hα hδ (hg 1) (hg 2))) _ (hδ _ _ (hg 3))
      have hn : 2 * ((n 0 + (n 1 + n 2) + n 3 : ℕ) : ℤ) - 3 =
          2 * ∑ j, (n j : ℤ) - ([s, t, s].length : ℤ) := by
        rw [show ∑ j, (n j : ℤ) = n 0 + n 1 + n 2 + n 3 from Fin.sum_univ_four _]
        push_cast [List.length_cons, List.length_nil]
        ring
      rwa [← hn]

/-- The 1-tensor does not generate `B_s B_t B_s`, as soon as `s` moves its own root. -/
theorem span_one_ne_top (s t : B)
    (hs : P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ (P.root s)) ≠
      SymmetricAlgebra.ι k _ (P.root s)) :
    Submodule.span (SymPol k h ⊗[k] SymPol k h) {(1 : P.BottSamelson cs [s, t, s])} ≠ ⊤ := by
  intro htop
  let σ : SymPol k h →+* SymmetricAlgebra k (Dual k h) :=
    (P.polyAction cs (cs.simple s)).toRingHom
  have hσ (f : SymPol k h) (hf : f ∈ P.invariantSubalgebra cs s) : f = σ f :=
    ((AlgHom.mem_equalizer _ _ _).mp hf).symm
  obtain ⟨φ, hφ⟩ := P.exists_bottSamelson_ringHom cs (w := [s, t, s])
    (fun _ ↦ RingHom.id (SymmetricAlgebra k (Dual k h))) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  obtain ⟨ψ, hψ⟩ := P.exists_bottSamelson_ringHom cs (w := [s, t, s])
    (![RingHom.id _, σ, σ, RingHom.id _] : Fin 4 → SymPol k h →+* _)
    (fun i c ↦ by
      have hc : σ (algebraMap k _ c) = algebraMap k _ c := AlgHom.commutes _ c
      change Fin 4 at i
      fin_cases i
      exacts [rfl, hc, hc, rfl])
    (fun i f hf ↦ by
      change Fin 3 at i
      fin_cases i
      exacts [hσ f hf, rfl, (hσ f hf).symm])
  have key (m : P.BottSamelson cs [s, t, s])
      (hm : m ∈ Submodule.span (SymPol k h ⊗[k] SymPol k h) {1}) :
      φ m = ψ m := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
    induction c using TensorProduct.induction_on with
    | zero =>
      have h0 := zero_smul (SymPol k h ⊗[k] SymPol k h) (1 : P.BottSamelson cs [s, t, s])
      exact (congrArg φ h0).trans (.trans (by rw [map_zero, map_zero]) (congrArg ψ h0).symm)
    | add a b ha hb =>
      have h0 := add_smul a b (1 : P.BottSamelson cs [s, t, s])
      refine (congrArg φ h0).trans (.trans ?_ (congrArg ψ h0).symm)
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) (ha (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
        (hb (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    | tmul a b =>
      have h0 := tmul_smul_eq cs _ a b (1 : P.BottSamelson cs [s, t, s])
      refine (congrArg φ h0).trans (.trans ?_ (congrArg ψ h0).symm)
      rw [map_mul, map_mul, map_mul, map_mul, map_one, map_one]
      exact congrArg (· * 1) (congrArg₂ (· * ·) ((hφ 0 a).trans (hψ 0 a).symm)
        ((hφ (Fin.last _) b).trans (hψ (Fin.last _) b).symm))
  have h := key (P.bottSamelsonSingle cs [s, t, s] 1 (SymmetricAlgebra.ι k _ (P.root s)))
    (htop ▸ Submodule.mem_top)
  rw [hφ, hψ] at h
  exact hs h.symm

/-- The part without `x₁` is invariant. -/
theorem part_mem (f : SymPol k h) : part H f ∈ P.invariantSubalgebra cs s := by
  refine (AlgHom.mem_equalizer _ _ _).mpr ?_
  have h1 := root_mul_demazure P cs s f
  have h2 : P.polyAction cs (cs.simple s) (P.demazureOperator s f) = P.demazureOperator s f :=
    (AlgHom.mem_equalizer _ _ _).mp (demazure_mem P cs H.surj_left f)
  rw [part, map_sub, map_mul, h2, (act_left cs H).1, AlgHom.id_apply]
  linear_combination h1

include H in
/-- A bimodule map from `B_s B_t B_s` is determined by its values at the 1-tensor and at the weight
`x₁` in the second factor. -/
theorem ext_of_generators {w : List B}
    {f g : P.BottSamelson cs [s, t, s] →ₗ[SymPol k h ⊗[k] SymPol k h] P.BottSamelson cs w}
    (h1 : f 1 = g 1) (hx : f (P.bottSamelsonHom cs [s, t, s] 1 (x₁ P H)) =
      g (P.bottSamelsonHom cs [s, t, s] 1 (x₁ P H))) : f = g := by
  let a := P.bottSamelsonHom cs [s, t, s] 0
  let b := P.bottSamelsonHom cs [s, t, s] 1
  let c := P.bottSamelsonHom cs [s, t, s] 2
  let d := P.bottSamelsonHom cs [s, t, s] (Fin.last _)
  have hsmul (p q : SymPol k h) (m : P.BottSamelson cs [s, t, s]) (hm : f m = g m) :
      f (a p * d q * m) = g (a p * d q * m) := by
    have h0 := tmul_smul_eq cs _ p q m
    exact (congrArg f h0).symm.trans ((f.map_smul _ _).trans ((congrArg _ hm).trans
      ((g.map_smul _ _).symm.trans (congrArg g h0))))
  have hab (p : SymPol k h) (hp : p ∈ P.invariantSubalgebra cs s) : b p = a p :=
    (P.bottSamelsonHom_eq cs (w := [s, t, s]) 0 hp).symm
  have hbc (p : SymPol k h) (hp : p ∈ P.invariantSubalgebra cs t) : c p = b p :=
    (P.bottSamelsonHom_eq cs (w := [s, t, s]) 1 hp).symm
  have hcd (p : SymPol k h) (hp : p ∈ P.invariantSubalgebra cs s) : c p = d p :=
    P.bottSamelsonHom_eq cs (w := [s, t, s]) 2 hp
  let E : AddSubgroup (P.BottSamelson cs [s, t, s]) :=
    { carrier := {m | f m = g m}
      zero_mem' := (map_zero f).trans (map_zero g).symm
      add_mem' := fun {x y} hx hy ↦ (map_add f x y).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add g x y).symm)
      neg_mem' := fun {x} hx ↦ (map_neg f x).trans ((congrArg (-·) hx).trans (map_neg g x).symm) }
  refine LinearMap.ext fun m ↦ ?_
  change m ∈ E
  induction m using bottSamelson_induction with
  | hadd x y hx hy => exact add_mem hx hy
  | htprod v =>
    have hv : Ideal.Quotient.mk _ (PiTensorProduct.tprod k v) =
        a (v 0) * b (v 1) * c (v 2) * d (v 3) :=
      (P.mk_tprod_eq_prod cs _ v).trans (Fin.prod_univ_four _)
    let p (i : Fin 4) := part H (v i)
    let q (i : Fin 4) := P.demazureOperator s (v i)
    have hpq (i : Fin 4) : v i = p i + x₁ P H * q i := by simp only [p, q, part]; ring
    have hp (i : Fin 4) : p i ∈ P.invariantSubalgebra cs s := part_mem cs H (v i)
    have hq (i : Fin 4) : q i ∈ P.invariantSubalgebra cs s := demazure_mem P cs H.surj_left (v i)
    obtain ⟨hs1, hs2, -⟩ := mem_left cs H
    have ht1 := (mem_right cs H).1
    have hu : b (x₁ P H) * b (x₁ P H) =
        a (x₁ P H + x₂ P H) * b (x₁ P H) - a (x₁ P H * x₂ P H) := by
      rw [← hab _ hs1, ← hab _ hs2, ← map_mul b, ← map_mul b, ← map_sub b]
      exact congrArg b (by ring)
    have hb : b (v 1) = a (p 1) + b (x₁ P H) * a (q 1) := by
      rw [hpq, map_add, map_mul, hab _ (hp 1), hab _ (hq 1)]
    have hc : c (v 2) = d (p 2) + b (x₁ P H) * d (q 2) := by
      rw [hpq, map_add, map_mul, hbc _ ht1, hcd _ (hp 2), hcd _ (hq 2)]
    have h1 (y z : SymPol k h) : a y * d z * 1 ∈ E := hsmul y z 1 h1
    have hx (y z : SymPol k h) : a y * d z * b (x₁ P H) ∈ E := hsmul y z _ hx
    have key := sub_mem (add_mem (add_mem (add_mem (h1 (v 0 * p 1) (p 2 * v 3))
      (hx (v 0 * q 1) (p 2 * v 3))) (hx (v 0 * p 1) (q 2 * v 3)))
      (hx (v 0 * q 1 * (x₁ P H + x₂ P H)) (q 2 * v 3)))
      (h1 (v 0 * q 1 * (x₁ P H * x₂ P H)) (q 2 * v 3))
    rw [hv, hb, hc]
    convert key using 1
    simp only [map_mul] at hu ⊢
    linear_combination a (v 0) * a (q 1) * d (q 2) * d (v 3) * hu

/-- A sum of polynomials in single factors of `B_t B_s B_t` that commutes with `x₃` is zero. -/
theorem eq_zero_of_single {y : Fin 4 → SymPol k h}
    (hy : (P.bottSamelsonHom cs [t, s, t] (Fin.last _) (x₃ P H) -
      P.bottSamelsonHom cs [t, s, t] 0 (x₃ P H)) *
        ∑ j : Fin 4, P.bottSamelsonHom cs [t, s, t] j (y j) = 0) :
    ∑ j : Fin 4, P.bottSamelsonHom cs [t, s, t] j (y j) = 0 := by
  let σ : SymmetricAlgebra k (Dual k h) →+* SymmetricAlgebra k (Dual k h) :=
    (P.polyAction cs (cs.simple s)).toRingHom
  let τ : SymmetricAlgebra k (Dual k h) →+* SymmetricAlgebra k (Dual k h) :=
    (P.polyAction cs (cs.simple t)).toRingHom
  have hσ (f) (hf : f ∈ P.invariantSubalgebra cs s) : σ f = f := (AlgHom.mem_equalizer _ _ _).mp hf
  have hτ (f) (hf : f ∈ P.invariantSubalgebra cs t) : τ f = f := (AlgHom.mem_equalizer _ _ _).mp hf
  have hσc (c) : σ (algebraMap k _ c) = algebraMap k _ c := AlgHom.commutes _ c
  have hτc (c) : τ (algebraMap k _ c) = algebraMap k _ c := AlgHom.commutes _ c
  have hσσ (f) : σ (σ f) = f := polyAction_simple_simple P cs s f
  have hττ (f) : τ (τ f) = f := polyAction_simple_simple P cs t f
  -- the localisation at a triple of ring maps
  have hloc (β : Fin 4 → SymmetricAlgebra k (Dual k h) →+* SymmetricAlgebra k (Dual k h))
      (h0 : β 0 = RingHom.id _) (hc : ∀ i c, β i (algebraMap k _ c) = algebraMap k _ c)
      (h1 : ∀ f ∈ P.invariantSubalgebra cs t, β 0 f = β 1 f)
      (h2 : ∀ f ∈ P.invariantSubalgebra cs s, β 1 f = β 2 f)
      (h3 : ∀ f ∈ P.invariantSubalgebra cs t, β 2 f = β 3 f) :
      (β 3 (x₃ P H) - x₃ P H) * (y 0 + β 1 (y 1) + β 2 (y 2) + β 3 (y 3)) = 0 := by
    obtain ⟨φ, hφ⟩ := P.exists_bottSamelson_ringHom cs (w := [t, s, t]) β
      (fun i c ↦ (hc i c).trans (hc 0 c).symm) (fun i f hf ↦ by
        change Fin 3 at i
        fin_cases i
        exacts [h1 f hf, h2 f hf, h3 f hf])
    have hφ' (i f) : φ (P.bottSamelsonHom cs [t, s, t] i f) = β i f := hφ i f
    have h := congrArg φ hy
    rw [map_mul, map_sub, map_sum, map_zero, Fin.sum_univ_four, hφ', hφ', hφ', hφ', hφ', hφ'] at h
    simpa [h0] using h
  have hα (z : SymPol k h) (hz : (x₂ P H - x₃ P H) * z = 0) : z = 0 :=
    root_mul_eq_zero P H.surj_right (by rw [← hz]; simp only [x₂, x₃]; ring)
  have h3 : τ (x₃ P H) = x₂ P H := (act_right cs H).2.2
  have E1 : y 0 + τ (y 1) + τ (y 2) + τ (y 3) = 0 :=
    hα _ (h3 ▸ hloc ![.id _, τ, τ, τ] rfl (by
      intro i c; fin_cases i; exacts [rfl, hτc c, hτc c, hτc c])
      (fun f hf ↦ (hτ f hf).symm) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  have E4 : y 0 + y 1 + y 2 + τ (y 3) = 0 :=
    hα _ (h3 ▸ hloc ![.id _, .id _, .id _, τ] rfl (by
      intro i c; fin_cases i; exacts [rfl, rfl, rfl, hτc c])
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun f hf ↦ (hτ f hf).symm))
  have hτσc (c) : τ (σ (algebraMap k _ c)) = algebraMap k _ c := by rw [hσc, hτc]
  have h2 : τ (σ (x₃ P H)) = x₂ P H := (congrArg τ (act_left cs H).2.2).trans h3
  have E2 : y 0 + τ (y 1) + τ (σ (y 2)) + τ (σ (y 3)) = 0 :=
    hα _ (h2 ▸ hloc ![.id _, τ, τ.comp σ, τ.comp σ] rfl (by
      intro i c; fin_cases i; exacts [rfl, hτc c, hτσc c, hτσc c])
      (fun f hf ↦ (hτ f hf).symm) (fun f hf ↦ congrArg τ (hσ f hf).symm) (fun _ _ ↦ rfl))
  have h1 : τ (σ (τ (x₃ P H))) = x₁ P H := by
    rw [h3]
    exact (congrArg τ (act_left cs H).2.1).trans (act_right cs H).1
  have E3 : y 0 + τ (y 1) + τ (σ (y 2)) + τ (σ (τ (y 3))) = 0 := by
    have h := congrArg τ (h1 ▸ hloc ![.id _, τ, τ.comp σ, (τ.comp σ).comp τ] rfl (by
      intro i c
      fin_cases i
      exacts [rfl, hτc c, hτσc c, (congrArg (fun z ↦ τ (σ z)) (hτc c)).trans (hτσc c)])
      (fun f hf ↦ (hτ f hf).symm) (fun f hf ↦ congrArg τ (hσ f hf).symm)
      (fun f hf ↦ congrArg (fun z ↦ τ (σ z)) (hτ f hf).symm))
    rw [map_mul, map_sub, map_zero, h3, show τ (x₁ P H) = x₁ P H from (act_right cs H).1] at h
    rw [← hττ (_ + _)]
    refine (congrArg τ (root_mul_eq_zero P H.surj_left (.trans ?_ h))).trans (map_zero τ)
    congr 1
    simp only [x₂]
    ring
  have F3 : τ (y 3) = y 3 := by
    have h : τ (σ (τ (y 3))) = τ (σ (y 3)) := by linear_combination E3 - E2
    have h' := congrArg (fun z ↦ σ (τ z)) h
    rwa [hττ, hττ, hσσ, hσσ] at h'
  have F2 : σ (y 2 + y 3) = y 2 + y 3 := by
    have h : τ (σ (y 2 + y 3)) = τ (y 2 + y 3) := by
      simp only [map_add]; linear_combination E2 - E1
    have h' := congrArg τ h
    rwa [hττ, hττ] at h'
  have F1 : τ (y 1 + y 2 + y 3) = y 1 + y 2 + y 3 := by
    simp only [map_add]; linear_combination E1 - E4 + F3
  let q (j : Fin 4) := P.bottSamelsonHom cs [t, s, t] j
  have G3 : q 2 (y 3) = q 3 (y 3) :=
    P.bottSamelsonHom_eq cs (w := [t, s, t]) 2 ((AlgHom.mem_equalizer _ _ _).mpr F3)
  have G2 : q 1 (y 2 + y 3) = q 2 (y 2 + y 3) :=
    P.bottSamelsonHom_eq cs (w := [t, s, t]) 1 ((AlgHom.mem_equalizer _ _ _).mpr F2)
  have G1 : q 0 (y 1 + y 2 + y 3) = q 1 (y 1 + y 2 + y 3) :=
    P.bottSamelsonHom_eq cs (w := [t, s, t]) 0 ((AlgHom.mem_equalizer _ _ _).mpr F1)
  have G0 : q 0 (y 0 + y 1 + y 2 + y 3) = 0 := by rw [← F3, E4, map_zero]
  change ∑ j : Fin 4, q j (y j) = 0
  rw [Fin.sum_univ_four]
  simp only [map_add] at G0 G1 G2
  linear_combination G0 - G1 - G2 - G3

/-- The elements of polynomial degree one are sums of polynomials in single factors. -/
theorem exists_eq_sum_single {w : List B} {v : P.BottSamelson cs w}
    (hv : v ∈ P.bottSamelsonGrading cs w (2 - w.length)) :
    ∃ y : Fin (w.length + 1) → SymPol k h, v = ∑ j, P.bottSamelsonHom cs w j (y j) := by
  induction hv using AddSubgroup.closure_induction with
  | zero => exact ⟨0, by simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨y + y', by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]⟩
  | neg x _ hx =>
    obtain ⟨y, rfl⟩ := hx
    exact ⟨-y, by simp only [Pi.neg_apply, map_neg, Finset.sum_neg_distrib]⟩
  | mem x hx =>
    obtain ⟨f, n, hf, hn, rfl⟩ := hx
    have hn1 : ∑ j, n j = 1 := by
      have : ((∑ j, n j : ℕ) : ℤ) = 1 := by push_cast; omega
      exact_mod_cast this
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra! h0
      simp [h0] at hn1
    have hj (j) (hj : j ≠ i) : P.bottSamelsonHom cs w j (f j) = P.bottSamelsonHom cs w i (f j) := by
      have hnj : n j = 0 := by
        have h1 := Finset.add_sum_erase Finset.univ n (Finset.mem_univ i)
        have h2 := Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        omega
      have h0 := hf j
      rw [hnj, pow_zero, Submodule.mem_one] at h0
      obtain ⟨c, hc⟩ := h0
      rw [← hc, P.bottSamelsonHom_algebraMap, P.bottSamelsonHom_algebraMap cs w i]
    refine ⟨Pi.single i (∏ j, f j), ?_⟩
    rw [P.mk_tprod_eq_prod, Finset.sum_eq_single i
      (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero])
      (fun h ↦ (h (Finset.mem_univ i)).elim), Pi.single_eq_same, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    obtain rfl | hji := eq_or_ne j i
    exacts [rfl, hj j hji]

/-- A bimodule map commutes with the multiplication by outer factors. -/
theorem map_mul_mul {v w : List B}
    (f : P.BottSamelson cs v →ₗ[SymPol k h ⊗[k] SymPol k h] P.BottSamelson cs w) (p q : SymPol k h)
    (m : P.BottSamelson cs v) :
    f (P.bottSamelsonHom cs v 0 p * P.bottSamelsonHom cs v (Fin.last _) q * m) =
      P.bottSamelsonHom cs w 0 p * P.bottSamelsonHom cs w (Fin.last _) q * f m :=
  (congrArg f (tmul_smul_eq cs v p q m)).symm.trans
    ((f.map_smul _ _).trans (tmul_smul_eq cs w p q (f m)))

include H in
/-- The 6-valent vertex is the only bimodule map of degree zero with its value at the 1-tensor. -/
theorem vertex_unique
    {f g : P.BottSamelson cs [s, t, s] →ₗ[SymPol k h ⊗[k] SymPol k h] P.BottSamelson cs [t, s, t]}
    (h1 : f 1 = g 1)
    (hf : ∀ i, ∀ y ∈ P.bottSamelsonGrading cs [s, t, s] i,
      f y ∈ P.bottSamelsonGrading cs [t, s, t] i)
    (hg : ∀ i, ∀ y ∈ P.bottSamelsonGrading cs [s, t, s] i,
      g y ∈ P.bottSamelsonGrading cs [t, s, t] i) : f = g := by
  let q (j : Fin 4) := P.bottSamelsonHom cs [s, t, s] j
  let q' (j : Fin 4) := P.bottSamelsonHom cs [t, s, t] j
  let u := q 1 (x₁ P H)
  have hu : u ∈ P.bottSamelsonGrading cs [s, t, s] (2 - ([t, s, t].length : ℤ)) :=
    P.bottSamelsonSingle_mem_grading cs [s, t, s] 1 (n := 1)
      (by rw [pow_one]; exact LinearMap.mem_range_self _ _)
  refine ext_of_generators cs H h1 (sub_eq_zero.mp ?_)
  obtain ⟨y, hy⟩ := exists_eq_sum_single cs (sub_mem (hf _ u hu) (hg _ u hu))
  change f u - g u = 0
  rw [hy]
  refine eq_zero_of_single cs H ?_
  refine (congrArg _ hy.symm).trans ?_
  change (q' 3 (x₃ P H) - q' 0 (x₃ P H)) * (f u - g u) = 0
  have hrel : q 0 1 * q 3 (x₃ P H) * u = q 0 (x₃ P H) * q 3 1 * u +
      (q 0 1 * q 3 ((x₁ P H + x₂ P H) * x₃ P H) * 1 -
        q 0 ((x₁ P H + x₂ P H) * x₃ P H) * q 3 1 * 1) := by
    obtain ⟨a1, -, a3⟩ := mem_left cs H
    obtain ⟨b1, b2⟩ := mem_right cs H
    have e1 : q 1 (x₂ P H * x₃ P H) = q 2 (x₂ P H * x₃ P H) :=
      P.bottSamelsonHom_eq cs (w := [s, t, s]) 1 b2
    have e2 : q 0 (x₁ P H + x₂ P H) = q 1 (x₁ P H + x₂ P H) :=
      P.bottSamelsonHom_eq cs (w := [s, t, s]) 0 a1
    have e3 : q 0 (x₃ P H) = q 1 (x₃ P H) := P.bottSamelsonHom_eq cs (w := [s, t, s]) 0 a3
    have e4 : q 2 (x₁ P H + x₂ P H) = q 3 (x₁ P H + x₂ P H) :=
      P.bottSamelsonHom_eq cs (w := [s, t, s]) 2 a1
    have e5 : q 2 (x₃ P H) = q 3 (x₃ P H) := P.bottSamelsonHom_eq cs (w := [s, t, s]) 2 a3
    have e6 : q 1 (x₁ P H) = q 2 (x₁ P H) := P.bottSamelsonHom_eq cs (w := [s, t, s]) 1 b1
    simp only [map_one, map_add (q _), map_mul (q _), one_mul, mul_one, u] at e1 e2 e4 ⊢
    linear_combination e2 * q 0 (x₃ P H) + q 1 (x₂ P H) * e3 + e1 + e4 * q 3 (x₃ P H) +
      e6 * q 3 (x₃ P H) + q 2 (x₂ P H) * e5
  have hmap (f : P.BottSamelson cs [s, t, s] →ₗ[SymPol k h ⊗[k] SymPol k h]
      P.BottSamelson cs [t, s, t]) : q' 0 1 * q' 3 (x₃ P H) * f u = q' 0 (x₃ P H) * q' 3 1 * f u +
      (q' 0 1 * q' 3 ((x₁ P H + x₂ P H) * x₃ P H) * f 1 -
        q' 0 ((x₁ P H + x₂ P H) * x₃ P H) * q' 3 1 * f 1) := by
    refine (map_mul_mul cs f _ _ _).symm.trans ((congrArg f hrel).trans ((map_add f _ _).trans ?_))
    refine congrArg₂ (· + ·) (map_mul_mul cs f _ _ _) ((map_sub f _ _).trans ?_)
    exact congrArg₂ (· - ·) (map_mul_mul cs f _ _ _) (map_mul_mul cs f _ _ _)
  have hf' := hmap f
  have hg' := hmap g
  rw [h1] at hf'
  simp only [map_one, one_mul, mul_one] at hf' hg'
  linear_combination hf' - hg'

include H in
/-- Without the condition on degrees the value at the 1-tensor does not determine a bimodule map
`B_s B_t B_s → B_t B_s B_t`. -/
theorem exists_ne_of_one [Nontrivial k] :
    ∃ f g : P.BottSamelson cs [s, t, s] →ₗ[SymPol k h ⊗[k] SymPol k h] P.BottSamelson cs [t, s, t],
      f 1 = 1 ∧ g 1 = 1 ∧ f ≠ g := by
  obtain ⟨f, h1, hv, -⟩ := exists_vertex cs H
  let u := P.bottSamelsonHom cs [s, t, s] 1 (x₁ P H)
  let d : P.BottSamelson cs [s, t, s] →ₗ[SymPol k h ⊗[k] SymPol k h] P.BottSamelson cs [t, s, t] :=
    { toFun m := f (m * u) - f u * f m
      map_add' m n := by rw [add_mul, map_add, map_add]; ring
      map_smul' c m := by
        have h : f (c • m * u) = c • f (m * u) :=
          (congrArg f (mul_assoc _ m u)).trans (f.map_smul c (m * u))
        have h' : f u * f (c • m) = c • (f u * f m) :=
          (congrArg (f u * ·) (f.map_smul c m)).trans (mul_left_comm (f u) _ (f m))
        rw [h, h', RingHom.id_apply, smul_sub] }
  have hd (m) : d m = f (m * u) - f u * f m := rfl
  refine ⟨f, f + d, h1, ?_, fun hfd ↦ ?_⟩
  · rw [LinearMap.add_apply, hd, h1, one_mul, mul_one, sub_self, add_zero]
  · have h0 : f (u * u) = f u * f u := by
      rw [← sub_eq_zero, ← hd, ← add_eq_left (a := f u), ← LinearMap.add_apply, ← hfd]
    let q := P.bottSamelsonHom cs [s, t, s]
    obtain ⟨e1, e2, -⟩ := mem_left cs H
    have e1 : q 0 (x₁ P H + x₂ P H) = q 1 (x₁ P H + x₂ P H) :=
      P.bottSamelsonHom_eq cs (w := [s, t, s]) 0 e1
    have e2 : q 0 (x₁ P H * x₂ P H) = q 1 (x₁ P H * x₂ P H) :=
      P.bottSamelsonHom_eq cs (w := [s, t, s]) 0 e2
    have hu : u * u = q 0 (x₁ P H + x₂ P H) * q (Fin.last _) 1 * u -
        q 0 (x₁ P H * x₂ P H) * q (Fin.last _) 1 * 1 := by
      rw [e1, e2, map_one, map_add, map_mul]
      ring
    obtain ⟨φ, hφ⟩ := P.exists_bottSamelson_ringHom cs (w := [t, s, t])
      (fun _ ↦ RingHom.id (SymmetricAlgebra k (Dual k h))) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    have hφ' (i f) : φ (P.bottSamelsonHom cs [t, s, t] i f) = f := hφ i f
    have hfu : φ (f u) = x₁ P H + x₂ P H - x₃ P H := by
      rw [hv, valueOne, map_sub, map_add, hφ', hφ', hφ']
    have h2 := congrArg φ ((congrArg f hu).symm.trans h0)
    have h3 : f (q 0 (x₁ P H + x₂ P H) * q (Fin.last _) 1 * u -
        q 0 (x₁ P H * x₂ P H) * q (Fin.last _) 1 * 1) =
      P.bottSamelsonHom cs [t, s, t] 0 (x₁ P H + x₂ P H) *
          P.bottSamelsonHom cs [t, s, t] (Fin.last _) 1 * f u -
        P.bottSamelsonHom cs [t, s, t] 0 (x₁ P H * x₂ P H) *
          P.bottSamelsonHom cs [t, s, t] (Fin.last _) 1 * f 1 :=
      (map_sub f _ _).trans (congrArg₂ (· - ·) (map_mul_mul cs f _ _ _) (map_mul_mul cs f _ _ _))
    rw [h3, h1, map_sub φ, map_mul φ, map_mul φ, map_mul φ, map_mul φ, map_mul φ, hφ', hφ', hφ',
      hfu, map_one] at h2
    have h4 : x₁ P H - x₃ P H = 0 := root_mul_eq_zero P H.surj_right (by
      simp only [x₁, x₂, x₃] at h2 ⊢
      linear_combination -h2)
    have h5 := congrArg (SymmetricAlgebra.lift (Dual.eval k h (P.coroot s))) h4
    simp only [x₁, x₃, map_sub, map_zero, SymmetricAlgebra.lift_ι_apply, Dual.eval_apply,
      P.root_coroot, H.root_right] at h5
    exact one_ne_zero (α := k) (by linear_combination h5)

end SixValent

section RankTwo

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 2) W)

open CoxeterMatrix.Realization (rankTwo)

/-- The two reflections of `ℚ³` satisfy the braid relation of length three. -/
theorem braidWord_A_two {s t : Fin 2} (hst : s ≠ t) :
    braidWord (CoxeterMatrix.A 2) s t = [t, s, t] := by
  fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | rfl

/-- Both reflections of `ℚ³` have a fundamental weight. -/
theorem exists_pair {s t : Fin 2} (hst : s ≠ t) : ∃ x, SixValent.Pair rankTwo s t x := by
  have hs (i : Fin 2) : Function.Surjective (rankTwo.root i) := fun c ↦
    ⟨Pi.single i.castSucc c, by fin_cases i <;> simp [rankTwo]⟩
  let p (i : Fin 3) : Dual ℚ (Fin 3 → ℚ) := LinearMap.proj i
  refine ⟨if s = 0 then p 0 else -p 2, hs s, hs t, ?_, ?_, ?_, ?_⟩ <;>
  fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | simp [rankTwo, p]

/-- The 6-valent vertex of type `A₂`: a bimodule map of degree zero between the Bott–Samelson
bimodules of the two braid words, with `1 ↦ 1`. -/
theorem exists_sixValent {s t : Fin 2} (hst : s ≠ t) :
    ∃ f : rankTwo.BottSamelson cs (braidWord (CoxeterMatrix.A 2) s t) →ₗ[
        SymmetricAlgebra ℚ (Dual ℚ (Fin 3 → ℚ)) ⊗[ℚ] SymmetricAlgebra ℚ (Dual ℚ (Fin 3 → ℚ))]
        rankTwo.BottSamelson cs (braidWord (CoxeterMatrix.A 2) t s),
      f 1 = 1 ∧ ∀ i, ∀ y ∈ rankTwo.bottSamelsonGrading cs (braidWord (CoxeterMatrix.A 2) s t) i,
        f y ∈ rankTwo.bottSamelsonGrading cs (braidWord (CoxeterMatrix.A 2) t s) i := by
  obtain ⟨x, H⟩ := exists_pair hst.symm
  rw [braidWord_A_two hst, braidWord_A_two hst.symm]
  obtain ⟨f, h1, -, h⟩ := SixValent.exists_vertex cs H
  exact ⟨f, h1, h⟩

/-- The 6-valent vertex of type `A₂` is the only bimodule map of degree zero with its value at the
1-tensor. -/
theorem sixValent_unique {s t : Fin 2} (hst : s ≠ t)
    {f g : rankTwo.BottSamelson cs (braidWord (CoxeterMatrix.A 2) s t) →ₗ[
        SymmetricAlgebra ℚ (Dual ℚ (Fin 3 → ℚ)) ⊗[ℚ] SymmetricAlgebra ℚ (Dual ℚ (Fin 3 → ℚ))]
      rankTwo.BottSamelson cs (braidWord (CoxeterMatrix.A 2) t s)} (h1 : f 1 = g 1)
    (hf : ∀ i, ∀ y ∈ rankTwo.bottSamelsonGrading cs (braidWord (CoxeterMatrix.A 2) s t) i,
      f y ∈ rankTwo.bottSamelsonGrading cs (braidWord (CoxeterMatrix.A 2) t s) i)
    (hg : ∀ i, ∀ y ∈ rankTwo.bottSamelsonGrading cs (braidWord (CoxeterMatrix.A 2) s t) i,
      g y ∈ rankTwo.bottSamelsonGrading cs (braidWord (CoxeterMatrix.A 2) t s) i) : f = g := by
  obtain ⟨x, H⟩ := exists_pair hst.symm
  revert f g
  rw [braidWord_A_two hst, braidWord_A_two hst.symm]
  exact SixValent.vertex_unique cs H

/-- Without the condition on degrees there are several bimodule maps between the Bott–Samelson
bimodules of the two braid words of type `A₂` with `1 ↦ 1`. -/
theorem exists_sixValent_ne {s t : Fin 2} (hst : s ≠ t) :
    ∃ f g : rankTwo.BottSamelson cs (braidWord (CoxeterMatrix.A 2) s t) →ₗ[
        SymmetricAlgebra ℚ (Dual ℚ (Fin 3 → ℚ)) ⊗[ℚ] SymmetricAlgebra ℚ (Dual ℚ (Fin 3 → ℚ))]
      rankTwo.BottSamelson cs (braidWord (CoxeterMatrix.A 2) t s),
      f 1 = 1 ∧ g 1 = 1 ∧ f ≠ g := by
  obtain ⟨x, H⟩ := exists_pair hst.symm
  rw [braidWord_A_two hst, braidWord_A_two hst.symm]
  exact SixValent.exists_ne_of_one cs H

/-- The 1-tensor does not generate the Bott–Samelson bimodule of a braid word of type `A₂`. -/
theorem span_one_braidWord_ne_top {s t : Fin 2} (hst : s ≠ t) :
    Submodule.span
        (SymmetricAlgebra ℚ (Dual ℚ (Fin 3 → ℚ)) ⊗[ℚ] SymmetricAlgebra ℚ (Dual ℚ (Fin 3 → ℚ)))
      {(1 : rankTwo.BottSamelson cs (braidWord (CoxeterMatrix.A 2) s t))} ≠ ⊤ := by
  rw [braidWord_A_two hst]
  refine SixValent.span_one_ne_top cs t s fun h ↦ ?_
  have h' := congrArg (SymmetricAlgebra.lift (Dual.eval ℚ _ (rankTwo.coroot t))) h
  norm_num [polyAction_simple_linear, rankTwo.root_coroot] at h'

end RankTwo

end ComplementaryLemmas
