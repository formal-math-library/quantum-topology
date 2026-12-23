/-
The Temperley–Lieb algebras embed in the algebra of stable tangles.
-/
import Canon.Lemmas.Export.Skein.StableTangleAlgebra
import Canon.Lemmas.TemperleyLieb.Count
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram
import Canon.Lemmas.TemperleyLieb.MinimalIdeal
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# The Temperley–Lieb algebras embed in the stable tangles

Adding a strand on the right is injective, so the Temperley–Lieb algebras embed in their direct
limit, and the stable tangles map onto it.  Hence different diagrams on `n` strands stay linearly
independent as stable tangles, over every ring and for every loop value.  The strand shift is
injective too, but the turnback on the first two strands is not a shift.

## Main definition

* `Export.toStrandLimit`: stable tangles as elements of the direct limit.

## Main results

* `Export.stableTangle_of_injective`, `Export.linearIndependent_ofDiagram`,
  `Export.finrank_range_stableTangle_of`
* `Export.exists_stableTangle_of_eq`: every stable tangle comes from a Temperley–Lieb algebra.
* `Export.shift_injective`, `Export.turnback_notMem_range_shift`
-/

open TemperleyLiebB

noncomputable section

namespace Export

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- A diagram is determined by the diagram with a strand on its right. -/
theorem tensor_strand_injective (n : ℕ) :
    Function.Injective fun a : Diagram n n => a.tensor (Diagram.id 1) := by
  intro a b h
  refine Diagram.ext (funext fun w => ?_)
  have h1 : tensorPartner a.1 (idPartner 1) = tensorPartner b.1 (idPartner 1) :=
    congrArg Subtype.val h
  have h2 := congrFun h1 (tensorEquiv n n 1 1 (Sum.inl w))
  rw [tensorPartner_apply, tensorPartner_apply, Sum.map_inl, Sum.map_inl] at h2
  exact Sum.inl_injective ((tensorEquiv n n 1 1).injective h2)

/-- Adding a strand on the right is injective. -/
theorem addStrandHom_injective (n : ℕ) : Function.Injective (TL.addStrandHom k δ n) := by
  let L : TL k δ (n + 1) →ₗ[k] TL k δ n := (TL.basis k δ (n + 1)).constr k
    (Function.extend (fun a : Diagram n n => a.tensor (Diagram.id 1)) (TL.basis k δ n) 0)
  have h : L ∘ₗ (TL.addStrandHom k δ n).toLinearMap = LinearMap.id :=
    (TL.basis k δ n).ext fun a => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, TL.addStrandHom_apply,
        TL.addStrand_basis, Module.Basis.constr_basis]
      exact (tensor_strand_injective n).extend_apply _ _ a
  exact Function.LeftInverse.injective (g := L) (LinearMap.congr_fun h)

variable (k δ) in
/-- The inclusion of the algebra on `m` strands in that on `n` strands, for `m ≤ n`. -/
def addStrands (m n : ℕ) (h : m ≤ n) : TL k δ m →ₐ[k] TL k δ n :=
  Nat.leRecOn h (fun {n} f => (TL.addStrandHom k δ n).comp f) (AlgHom.id k (TL k δ m))

/-- One strand more. -/
theorem addStrands_succ {m n : ℕ} (h : m ≤ n) :
    addStrands k δ m (n + 1) (h.trans n.le_succ) =
      (TL.addStrandHom k δ n).comp (addStrands k δ m n h) :=
  Nat.leRecOn_succ h _

/-- The inclusions are injective. -/
theorem addStrands_injective (m n : ℕ) (h : m ≤ n) : Function.Injective (addStrands k δ m n h) := by
  induction h with
  | refl => exact fun x y e => by simpa [addStrands, Nat.leRecOn_self] using e
  | step h ih =>
    rw [addStrands_succ h, AlgHom.coe_comp]
    exact (addStrandHom_injective _).comp ih

/-- The inclusions compose. -/
instance : DirectedSystem (fun n => TL k δ n) (fun m n h => addStrands k δ m n h) where
  map_self m x := by simp [addStrands, Nat.leRecOn_self]
  map_map l m n hlm hmn x := by
    induction hmn with
    | refl => simp [addStrands, Nat.leRecOn_self]
    | step h ih =>
      rw [addStrands_succ h, addStrands_succ (hlm.trans h), AlgHom.comp_apply, AlgHom.comp_apply,
        ih]

variable (k δ) in
/-- The direct limit of the Temperley–Lieb algebras. -/
abbrev StrandLimit : Type u := DirectLimit (fun n => TL k δ n) (addStrands k δ)

instance : Algebra k (StrandLimit k δ) := Algebra.ofModule smul_mul_assoc mul_smul_comm

variable (k δ) in
/-- Stable tangles as elements of the direct limit. -/
def toStrandLimit : StableTangle k δ →ₐ[k] StrandLimit k δ :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k fun x : Σ n : ℕ, Diagram n n => ⟦⟨x.1, TL.basis k δ x.1 x.2⟩⟧, by
      intro x y h
      cases h with
      | comp a b =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
        rw [DirectLimit.mul_def, TL.basis_mul_basis, DirectLimit.smul_def]
      | @strand n a =>
        simp only [FreeAlgebra.lift_ι_apply]
        have h : addStrands k δ n (n + 1) n.le_succ (TL.basis k δ n a) =
            TL.addStrand k δ n (TL.basis k δ n a) := by
          rw [addStrands_succ le_rfl]
          simp [addStrands, Nat.leRecOn_self, TL.addStrandHom_apply]
        rw [← TL.addStrand_basis, ← h]
        exact DirectLimit.mk_apply (f := addStrands k δ) n (n + 1) _ n.le_succ
      | empty =>
        simp only [FreeAlgebra.lift_ι_apply, map_one]
        rw [TL.basis_id, DirectLimit.one_def 0]⟩

/-- The stable tangle of an element of the algebra on `n` strands is its class in the limit. -/
theorem toStrandLimit_of {n : ℕ} (x : TL k δ n) :
    toStrandLimit k δ (StableTangle.of k δ n x) = ⟦⟨n, x⟩⟧ := by
  induction x using TL.induction_on with
  | zero => exact (map_zero _).trans (DirectLimit.zero_def n)
  | basis a =>
    rw [stableTangle_of_basis]
    exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  | add x y hx hy =>
    refine ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).trans ?_
    rw [hx, hy, DirectLimit.add_def]
  | smul r x hx =>
    refine ((congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)).trans ?_
    rw [hx, DirectLimit.smul_def]

/-- **The Temperley–Lieb algebras embed in the stable tangles**, over every ring and for every
loop value. -/
theorem stableTangle_of_injective (n : ℕ) : Function.Injective (StableTangle.of k δ n) := by
  intro x y h
  refine DirectLimit.mk_injective (addStrands k δ) addStrands_injective n ?_
  exact ((toStrandLimit_of x).symm.trans (congrArg _ h)).trans (toStrandLimit_of y)

/-- Different diagrams on `n` strands are linearly independent stable tangles. -/
theorem linearIndependent_ofDiagram [Nontrivial k] (n : ℕ) :
    LinearIndependent k fun a : Diagram n n => StableTangle.ofDiagram k δ a := by
  simp only [← stableTangle_of_basis]
  exact (TL.basis k δ n).linearIndependent.map' (StableTangle.of k δ n)
    (LinearMap.ker_eq_bot.2 (stableTangle_of_injective n))

/-- The stable tangles from `n` strands are a free module whose rank is a Catalan number. -/
theorem finrank_range_stableTangle_of [Nontrivial k] (n : ℕ) :
    Module.finrank k (LinearMap.range (StableTangle.of k δ n)) = catalan n := by
  rw [LinearMap.finrank_range_of_inj (stableTangle_of_injective n),
    Module.finrank_finsupp_self, card_diagram_self]

/-- Every stable tangle comes from a Temperley–Lieb algebra, and from all larger ones. -/
theorem exists_stableTangle_of_eq (x : StableTangle k δ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ y : TL k δ n, StableTangle.of k δ n y = x := by
  have up : ∀ {N : ℕ} {z : StableTangle k δ}, (∃ y : TL k δ N, StableTangle.of k δ N y = z) →
      ∀ n, N ≤ n → ∃ y : TL k δ n, StableTangle.of k δ n y = z := fun h n hn => by
    induction hn with
    | refl => exact h
    | step _ ih =>
      obtain ⟨y, hy⟩ := ih
      exact ⟨_, (stableTangle_of_addStrand y).trans hy⟩
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k (StableTangle.Rel k δ) x
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨0, up ⟨r • (1 : TL k δ 0), ((map_smul (StableTangle.of k δ 0) r (1 : TL k δ 0)).trans
      (congrArg (r • ·) (stableTangle_of_one 0))).trans ?_⟩⟩
    exact (Algebra.algebraMap_eq_smul_one r).symm.trans (AlgHom.commutes _ r).symm
  | grade1 d => exact ⟨d.1, up ⟨TL.basis k δ d.1 d.2, stableTangle_of_basis _⟩⟩
  | mul a b ha hb =>
    obtain ⟨M, hM⟩ := ha
    obtain ⟨N, hN⟩ := hb
    refine ⟨max M N, fun n hn => ?_⟩
    obtain ⟨y, hy⟩ := hM n ((le_max_left _ _).trans hn)
    obtain ⟨z, hz⟩ := hN n ((le_max_right _ _).trans hn)
    exact ⟨y * z, (stableTangle_of_mul y z).trans
      ((congrArg₂ (· * ·) hy hz).trans (map_mul _ _ _).symm)⟩
  | add a b ha hb =>
    obtain ⟨M, hM⟩ := ha
    obtain ⟨N, hN⟩ := hb
    refine ⟨max M N, fun n hn => ?_⟩
    obtain ⟨y, hy⟩ := hM n ((le_max_left _ _).trans hn)
    obtain ⟨z, hz⟩ := hN n ((le_max_right _ _).trans hn)
    exact ⟨y + z, (map_add (StableTangle.of k δ n) y z).trans
      ((congrArg₂ (· + ·) hy hz).trans (map_add _ _ _).symm)⟩

/-- The shift puts a strand on the left. -/
theorem shift_stableTangle_of {n : ℕ} (x : Diagram n n →₀ k) :
    StableTangle.shift k δ (StableTangle.of k δ n x) = StableTangle.of k δ (1 + n)
      (Finsupp.mapDomain (fun a : Diagram n n => (Diagram.id 1).tensor a) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂, Finsupp.mapDomain_add]
  | single a r =>
    rw [Finsupp.mapDomain_single]
    have h : ∀ {m : ℕ} (b : Diagram m m), StableTangle.of k δ m (Finsupp.single b r) =
        r • StableTangle.ofDiagram k δ b := fun b => by simp [StableTangle.of]
    rw [h, h, map_smul]
    exact congrArg (r • ·) ((RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans
      (FreeAlgebra.lift_ι_apply _ _))

/-- **The shift is injective.** -/
theorem shift_injective : Function.Injective (StableTangle.shift k δ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨n, hn⟩ := exists_stableTangle_of_eq x
  obtain ⟨y, rfl⟩ := hn n le_rfl
  have h := stableTangle_of_injective (1 + n)
    (((shift_stableTangle_of y).symm.trans hx).trans (map_zero _).symm)
  have h0 : y = 0 := Finsupp.mapDomain_injective (Diagram.tensor_right_injective _)
    (h.trans Finsupp.mapDomain_zero.symm)
  rw [h0]
  exact map_zero _

/-- The first turnback on any number of strands. -/
theorem stableTangle_of_gen_zero {n : ℕ} (h : 0 + 1 < n) :
    StableTangle.of k δ n (TL.gen k δ 0 h) =
      StableTangle.of k δ 2 (TL.gen k δ 0 (Nat.lt_succ_self 1)) := by
  induction n, (show 2 ≤ n by omega) using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    exact ((congrArg _ (TL.addStrand_gen 0 hn).symm).trans (stableTangle_of_addStrand _)).trans
      (ih hn)

/-- A diagram with a strand on its left does not join its first two ends. -/
theorem strand_tensor_ne_cupCap {n : ℕ} (a : Diagram n n) (h : 0 + 1 < 1 + n) :
    (Diagram.id 1).tensor a ≠ Diagram.cupCap 0 h := fun e => by
  have h1 := tensorPartner_apply (idPartner 1) a.1 (Sum.inl (Sum.inl 0))
  rw [tensorEquiv_inl_inl] at h1
  exact Sum.inr_ne_inl ((h1.trans (tensorEquiv_inl_inr 0)).symm.trans
    ((congrFun (congrArg Subtype.val e) (Sum.inl (Fin.castAdd n 0))).trans
      (cupCapPartner_inl_left 0 h)))

/-- **The shift is not onto**: the turnback on the first two strands is not a shift. -/
theorem turnback_notMem_range_shift [Nontrivial k] :
    StableTangle.of k δ 2 (TL.gen k δ 0 (Nat.lt_succ_self 1)) ∉
      Set.range (StableTangle.shift k δ) := by
  rintro ⟨x, hx⟩
  obtain ⟨N, hN⟩ := exists_stableTangle_of_eq x
  obtain ⟨y, rfl⟩ := hN (N + 1) N.le_succ
  have hlt : 0 + 1 < 1 + (N + 1) := by omega
  have h := stableTangle_of_injective (1 + (N + 1)) (((shift_stableTangle_of y).symm.trans hx).trans
    (stableTangle_of_gen_zero hlt).symm)
  rw [TL.gen_eq, TL.basis_apply] at h
  refine zero_ne_one ((Finsupp.mapDomain_of_notMem_range y (Diagram.cupCap 0 hlt) ?_).symm.trans
    ((DFunLike.congr_fun h _).trans Finsupp.single_eq_same))
  rintro ⟨a, ha⟩
  exact strand_tensor_ne_cupCap (n := N + 1) a hlt ha

end Export
