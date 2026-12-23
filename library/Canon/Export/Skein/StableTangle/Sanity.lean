/-
Tests for stable Temperley–Lieb tangles.
-/
import Canon.Export.Skein.StableTangle
import Canon.Lemmas.Export.Skein.StableTangleInjective
import Canon.Lemmas.TemperleyLieb.GramForm
import Canon.Lemmas.TemperleyLieb.SequenceAction
import Canon.Lemmas.TemperleyLieb.TLBasic

/-!
# Tests for stable tangles

* Property. Stacking becomes the product, a through-strand on the right is not seen, the
  identities become `1`, the algebra is the union of the images of the `TL n`, and it has the
  universal property of their direct limit.
* Example. At loop value `2` stable tangles act on functions of two-coloured sequences, the
  tangle of a diagram by its colouring matrix on the first places.
* Non-example. The cup-cap on two strands is not the unit; different diagrams of one size stay
  different.
* Value. The shift of a morphism puts a strand on its left and moves the turnback off its place.
-/

namespace Export.StableTangleSanity

open TemperleyLiebB Export.StableTangle

universe u

section Laws

variable {k : Type u} [CommRing k] {δ : k}

/-- The tangle of a diagram is that of its basis vector. -/
theorem of_single {n : ℕ} (a : Diagram n n) (r : k) :
    of k δ n (Finsupp.single a r) = r • ofDiagram k δ a := by
  simp [of]

/-- The turnback on two strands becomes its tangle, with no strand on its left. -/
theorem of_turnback : of ℤ 2 2 (Finsupp.single (Diagram.cupCap 0 Nat.one_lt_two) 1) =
    ofDiagram ℤ 2 (Diagram.cupCap 0 Nat.one_lt_two) :=
  (of_single _ _).trans (one_smul _ _)

/-- In a product of turnbacks on three strands the left factor lies above. -/
theorem turnback_mul_turnback :
    ofDiagram ℤ 2 (Diagram.cupCap 1 (by omega) : Diagram 3 3) *
        ofDiagram ℤ 2 (Diagram.cupCap 0 (by omega) : Diagram 3 3) =
      ofDiagram ℤ 2 ((Diagram.cupCap 0 (by omega) : Diagram 3 3).comp
        (Diagram.cupCap 1 (by omega))) := by
  rw [ofDiagram_mul, show (Diagram.cupCap 0 (by omega) : Diagram 3 3).loops
    (Diagram.cupCap 1 (by omega)) = 0 by decide, pow_zero]
  exact one_smul _ _

/-- Composition becomes the product, the later morphism on the left. -/
theorem of_compose {n : ℕ} (x y : Diagram n n →₀ k) :
    of k δ n (compose δ x y) = of k δ n y * of k δ n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂, mul_add]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂, add_mul]
    | single b s =>
      rw [compose_single_single, of_single, of_single, of_single, smul_mul_smul_comm,
        ofDiagram_mul, smul_smul, mul_comm r s]

/-- A through-strand on the right is not seen. -/
theorem of_tensorLin_strand {n : ℕ} (x : Diagram n n →₀ k) :
    of k δ (n + 1) (tensorLin x (Finsupp.single (Diagram.id 1) 1)) = of k δ n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    rw [tensorLin_single_single, of_single, of_single, mul_one, ofDiagram_tensor_id]

/-- The identity on any number of strands is the unit. -/
theorem ofDiagram_id (n : ℕ) : ofDiagram k δ (Diagram.id n) = 1 := by
  induction n with
  | zero => exact ofDiagram_id_zero
  | succ n ih =>
    rw [← Diagram.tensor_id n 1, ofDiagram_tensor_id]
    exact ih

/-- The unit of a Temperley–Lieb algebra becomes the unit. -/
theorem of_one (n : ℕ) : of k δ n (1 : TL k δ n) = 1 := by
  rw [TL.one_def]
  exact (of_single _ _).trans (by rw [one_smul, ofDiagram_id])

/-- The image of the algebra on `n` strands lies in that on any larger number. -/
theorem exists_of_eq_of_le {n N : ℕ} (h : n ≤ N) (x : Diagram n n →₀ k) :
    ∃ y : Diagram N N →₀ k, of k δ N y = of k δ n x := by
  induction h with
  | refl => exact ⟨x, rfl⟩
  | step _ ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨_, (of_tensorLin_strand y).trans hy⟩

/-- The algebra of stable tangles is the union of the images of the Temperley–Lieb algebras. -/
theorem exists_of_eq (x : StableTangle k δ) :
    ∃ (n : ℕ) (y : Diagram n n →₀ k), of k δ n y = x := by
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k δ) x
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨0, Finsupp.single (Diagram.id 0) r, ?_⟩
    rw [of_single, ofDiagram_id_zero, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rfl
  | grade1 d => exact ⟨d.1, Finsupp.single d.2 1, (of_single _ _).trans (one_smul _ _)⟩
  | mul a b ha hb =>
    obtain ⟨m, y, hy⟩ := ha
    obtain ⟨n, z, hz⟩ := hb
    obtain ⟨y', hy'⟩ := exists_of_eq_of_le (δ := δ) (le_max_left m n) y
    obtain ⟨z', hz'⟩ := exists_of_eq_of_le (δ := δ) (le_max_right m n) z
    exact ⟨_, compose δ z' y', by rw [of_compose, hy', hz', hy, hz, map_mul]; rfl⟩
  | add a b ha hb =>
    obtain ⟨m, y, hy⟩ := ha
    obtain ⟨n, z, hz⟩ := hb
    obtain ⟨y', hy'⟩ := exists_of_eq_of_le (δ := δ) (le_max_left m n) y
    obtain ⟨z', hz'⟩ := exists_of_eq_of_le (δ := δ) (le_max_right m n) z
    exact ⟨_, y' + z', by rw [map_add, hy', hz', hy, hz, map_add]; rfl⟩

/-- It is the direct limit of the Temperley–Lieb algebras: maps of algebras from all of them that
agree along the strands added on the right are those of one map from it, and only one. -/
theorem existsUnique_lift (A : Type u) [Ring A] [Algebra k A] (f : ∀ n, TL k δ n →ₐ[k] A)
    (hf : ∀ n x, f (n + 1) (TL.addStrand k δ n x) = f n x) :
    ∃! g : StableTangle k δ →ₐ[k] A, ∀ n (x : TL k δ n), g (of k δ n x) = f n x := by
  let g : StableTangle k δ →ₐ[k] A := RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k fun d : Σ n : ℕ, Diagram n n => f d.1 (TL.basis k δ d.1 d.2), by
      intro x y h
      cases h with
      | comp a b =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
        rw [← map_mul, TL.basis_mul_basis, map_smul]
      | strand a =>
        simp only [FreeAlgebra.lift_ι_apply]
        rw [← TL.addStrand_basis]
        exact hf _ _
      | empty =>
        simp only [FreeAlgebra.lift_ι_apply, map_one]
        rw [TL.basis_id, map_one]⟩
  have hg : ∀ n (x : TL k δ n), g (of k δ n x) = f n x := by
    intro n x
    have of_basis : ∀ a : Diagram n n, of k δ n (TL.basis k δ n a) = ofDiagram k δ a := fun a => by
      rw [TL.basis_apply]
      exact (of_single a 1).trans (one_smul _ _)
    let L : TL k δ n →ₗ[k] StableTangle k δ := of k δ n
    suffices h : g.toLinearMap ∘ₗ L = (f n).toLinearMap from LinearMap.congr_fun h x
    refine (TL.basis k δ n).ext fun a => ?_
    refine (congrArg g (of_basis a)).trans ?_
    exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  refine ⟨g, hg, fun g' hg' => AlgHom.ext fun x => ?_⟩
  obtain ⟨n, y, rfl⟩ := exists_of_eq x
  exact (hg' n y).trans (hg n y).symm

/-- The shift puts a strand on the left of a diagram. -/
theorem shift_ofDiagram {n : ℕ} (a : Diagram n n) :
    shift k δ (ofDiagram k δ a) = ofDiagram k δ ((Diagram.id 1).tensor a) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The shift of a morphism is the morphism beside a strand on its left. -/
theorem shift_of {n : ℕ} (x : Diagram n n →₀ k) :
    shift k δ (of k δ n x) =
      of k δ (1 + n) (tensorLin (Finsupp.single (Diagram.id 1) 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single a r =>
    rw [tensorLin_single_single, of_single, of_single, one_mul, map_smul, shift_ofDiagram]

/-- The units become the unit also at loop value `1` over the integers. -/
theorem of_one_int : ∀ n, of ℤ 1 n (1 : TL ℤ 1 n) = 1 := fun n => of_one n

/-- The Temperley–Lieb algebras embed in the stable tangles, for every loop value. -/
theorem of_injective (n : ℕ) : Function.Injective (of k δ n) :=
  stableTangle_of_injective n

/-- The stable tangles on `n` strands have the `n`-th Catalan number as their rank. -/
theorem finrank_range_of [Nontrivial k] (n : ℕ) :
    Module.finrank k (LinearMap.range (of k δ n)) = catalan n :=
  finrank_range_stableTangle_of n

/-- Reflection in a horizontal line, the adjoint, is an involution of all stable tangles that
reverses products. -/
theorem exists_adjoint : ∃ s : StableTangle k δ →ₗ[k] StableTangle k δ,
    (∀ x y, s (x * y) = s y * s x) ∧ (∀ x, s (s x) = x) ∧
      ∀ n (x : TL k δ n), s (of k δ n x) = of k δ n (TL.flip x) := by
  let f : ∀ n, TL k δ n →ₐ[k] (StableTangle k δ)ᵐᵒᵖ := fun n =>
    AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ of k δ n ∘ₗ
        (TL.flip (k := k) (δ := δ) (n := n)).toLinearMap)
      (congrArg MulOpposite.op ((congrArg (of k δ n) (show TL.flip (1 : TL k δ n) = 1 by
        rw [← TL.basis_id, TL.flip_basis, Diagram.flip_id])).trans (of_one n)))
      fun x y => congrArg MulOpposite.op
        ((congrArg (of k δ n) (TL.flip_mul x y)).trans (stableTangle_of_mul _ _))
  have hf : ∀ n (x : TL k δ n), f n x = MulOpposite.op (of k δ n (TL.flip x)) := fun _ _ => rfl
  obtain ⟨g, hg, -⟩ := existsUnique_lift _ f fun n x => by
    rw [hf, hf]
    refine congrArg MulOpposite.op ((congrArg (of k δ (n + 1)) ?_).trans
      (stableTangle_of_addStrand (TL.flip x)))
    induction x using TL.induction_on with
    | zero => simp only [map_zero]; rfl
    | basis a =>
      rw [TL.addStrand_basis, TL.flip_basis, TL.flip_basis, TL.addStrand_basis,
        Diagram.flip_tensor, Diagram.flip_id]
    | add x y hx hy => simp only [map_add, hx, hy]; rfl
    | smul r x hx => simp only [map_smul, hx]; rfl
  have hs : ∀ n (x : TL k δ n), (g (of k δ n x)).unop = of k δ n (TL.flip x) := fun n x =>
    congrArg MulOpposite.unop (hg n x)
  refine ⟨(MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ g.toLinearMap, fun x y => ?_,
    fun x => ?_, hs⟩
  · exact (congrArg MulOpposite.unop (map_mul g x y)).trans (MulOpposite.unop_mul _ _)
  · obtain ⟨n, y, rfl⟩ := exists_of_eq x
    exact (congrArg (fun z => (g z).unop) (hs n y)).trans
      ((hs n (TL.flip y)).trans (congrArg (of k δ n) (TL.flip_flip (δ := δ) y)))

/-- The shift is injective. -/
theorem shift_injective : Function.Injective (shift k δ) :=
  Export.shift_injective

/-- The shift is not onto: the turnback on the first two strands is not a shift. -/
theorem turnback_notMem_range_shift [Nontrivial k] :
    of k δ 2 (TL.gen k δ 0 (Nat.lt_succ_self 1)) ∉ Set.range (shift k δ) :=
  Export.turnback_notMem_range_shift

end Laws

section Model

/-- The sequence that begins with `X` and goes on as `W`. -/
abbrev splice {m : ℕ} (X : Fin m → Bool) (W : ℕ → Bool) : ℕ → Bool :=
  prependColours X W

/-- Functions on two-coloured sequences. -/
abbrev Seq : Type := (ℕ → Bool) → ℤ

/-- A diagram acts by its colouring matrix on the first places of a sequence. -/
noncomputable abbrev act {m n : ℕ} (a : Diagram m n) : Module.End ℤ Seq :=
  sequenceAction Bool ℤ a

theorem act_apply {m n : ℕ} (a : Diagram m n) (φ : Seq) (Z : ℕ → Bool) :
    act a φ Z = ∑ X : Fin m → Bool,
      (colMatrix Bool a.1 X (fun i => Z i) : ℤ) * φ (splice X fun i => Z (n + i)) :=
  rfl

theorem splice_left {m : ℕ} (X : Fin m → Bool) (W : ℕ → Bool) :
    (fun i : Fin m => splice X W i) = X :=
  prependColours_left X W

theorem splice_right {m : ℕ} (X : Fin m → Bool) (W : ℕ → Bool) :
    (fun i => splice X W (m + i)) = W :=
  prependColours_right X W

theorem act_comp {l m p : ℕ} (a : Diagram l m) (b : Diagram m p) :
    act b * act a = (2 : ℤ) ^ a.loops b • act (a.comp b) :=
  sequenceAction_mul a b

theorem act_strand {m n : ℕ} (a : Diagram m n) : act (a.tensor (Diagram.id 1)) = act a :=
  sequenceAction_tensor_id a

theorem act_empty : act (Diagram.id 0) = 1 :=
  sequenceAction_id_zero

/-- The action of stable tangles at loop value `2`. -/
noncomputable def action : StableTangle ℤ 2 →ₐ[ℤ] Module.End ℤ Seq :=
  RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ fun x : Σ n : ℕ, Diagram n n => act x.2, by
    intro x y h
    cases h with
    | comp a b => simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, act_comp]
    | strand a => simp only [FreeAlgebra.lift_ι_apply, act_strand]
    | empty => simp only [FreeAlgebra.lift_ι_apply, map_one, act_empty]⟩

theorem action_ofDiagram {n : ℕ} (a : Diagram n n) : action (ofDiagram ℤ 2 a) = act a :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℤ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- At loop value `2` different diagrams of one size give different stable tangles. -/
theorem ofDiagram_injective {n : ℕ} :
    Function.Injective (ofDiagram ℤ 2 : Diagram n n → StableTangle ℤ 2) := fun a b h =>
  sequenceAction_injective
    ((action_ofDiagram a).symm.trans ((congrArg action h).trans (action_ofDiagram b)))

/-- The cup-cap on two strands is not the unit. -/
theorem turnback_ne_one : ofDiagram ℤ 2 (Diagram.cupCap 0 Nat.one_lt_two) ≠ 1 := by
  rw [← ofDiagram_id (k := ℤ) (δ := 2) 2]
  exact fun h => absurd (ofDiagram_injective h) (by decide)

/-- The turnback and the shifted turnback are different. -/
theorem shift_turnback_ne :
    shift ℤ 2 (ofDiagram ℤ 2 (Diagram.cupCap 0 Nat.one_lt_two)) ≠
      ofDiagram ℤ 2 (Diagram.cupCap 0 Nat.one_lt_two) := by
  rw [shift_ofDiagram, ← ofDiagram_tensor_id (k := ℤ) (δ := 2) (Diagram.cupCap 0 _)]
  exact fun h => absurd (ofDiagram_injective (n := 3) h) (by decide)

end Model

end Export.StableTangleSanity
