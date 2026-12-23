import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.GrayCategory.CubeDiagrams
import Canon.Models.GrayCubeModels
import Canon.Models.GrayCubePairModels

open CategoryTheory MonoidalCategory PivotalCategory Computad
open scoped TensorProduct DirectSum

noncomputable section

namespace GrayCategoryCubeSanity

open CategoryTheory.GrayCategory

variable (𝒢 : GrayCategory.{0, 0, 0, 0}) (k : Type) [Field k]
  [∀ a b (f g : 𝒢.Hom a b), Preadditive (f ⟶ g)] [∀ a b (f g : 𝒢.Hom a b), Linear k (f ⟶ g)]

/-- Inserting the identity diagram into the second inner boundary changes nothing. -/
theorem insert_id_second (D : 𝒢.CubeDiagrams.{0}) {X Y Z : 𝒢.Cube} (Γ : D.Diagram [Y, Z] X) :
    HEq (D.insert Γ ⟨1, by simp⟩ (D.id Z)) Γ :=
  D.insert_id Γ ⟨1, by simp⟩

/-- Reordering by `σ` and then by `σ⁻¹` gives back the diagram (reordering is a group action). -/
theorem perm_perm_inv (D : 𝒢.CubeDiagrams.{0}) {L : List 𝒢.Cube} {X : 𝒢.Cube}
    (Γ : D.Diagram L X) (σ : Equiv.Perm (Fin L.length))
    (τ : Equiv.Perm (Fin (List.ofFn (L.get ∘ σ)).length))
    (hτ : ∀ (a : Fin (List.ofFn (L.get ∘ σ)).length) (b : Fin L.length), (a : ℕ) = b →
      (τ a : ℕ) = σ⁻¹ b) :
    HEq (D.perm (D.perm Γ σ) τ) Γ := by
  refine (D.perm_mul Γ σ τ σ⁻¹ hτ).trans ?_
  rw [mul_inv_cancel]
  exact D.perm_one Γ

/-- Functoriality at the unit: evaluating the identity diagram with the identity diagram inserted
returns the decoration. -/
theorem eval_insert_id_id (D : 𝒢.CubeDiagrams.{0}) (E : CubeEvaluation 𝒢 k D) (X : 𝒢.Cube)
    (φ : ∀ a : Fin 1, ([X].get a).bottom ⟶ ([X].get a).top) :
    E.eval (D.insert (D.id X) ⟨0, Nat.one_pos⟩ (D.id X)) φ = φ 0 := by
  rw [E.eval_insert (D.id X) ⟨0, Nat.one_pos⟩ (D.id X) φ φ
    (Fin.cases (motive := fun a => ([X].get a).bottom ⟶ ([X].get a).top)
      (E.eval (D.id X) φ) fun a => a.elim0)
    (fun a b hab => by
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      simp only [Nat.zero_add] at hab
      subst hab
      exact HEq.rfl)
    (fun a _ h _ => absurd h (Nat.not_lt_zero _))
    (fun a _ h _ => absurd a.2 (by
      simp only [List.length_singleton] at h ⊢
      omega)) rfl]
  exact (E.eval_id X _).trans (E.eval_id X φ)

end GrayCategoryCubeSanity

namespace GrayCategoryCubeSanity

open GrayCubeModels

/-- The coloured operad, on the decorated cubes of `endGray ℚ`, of multilinear operations on
their 3-morphism spaces (each `ℚ`): an operation `∏ᵢ ℚ → ℚ` is `(xᵢ) ↦ c ∏ᵢ xᵢ`, recorded by its
weight `c`. The identity diagram has weight `1`, insertion multiplies weights, and reordering
the inner boundaries keeps the weight (the product is symmetric).

This example is not taken from the source. The interface models
Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Remark 3.14, p. 42, where
composition of diagrams is given by insertion. -/
def scalarDiagrams : CategoryTheory.GrayCategory.CubeDiagrams.{0, 0, 0, 0, 0} endGrayQ where
  Diagram _ _ := ℚ
  id _ := (1 : ℚ)
  insert Γ _ Δ := (Γ * Δ : ℚ)
  perm Γ _ := Γ
  id_insert Δ := heq_of_eq (one_mul (Δ : ℚ))
  insert_id Γ _ := heq_of_eq (mul_one (Γ : ℚ))
  insert_assoc Γ _ Δ _ Θ _ _ Θ' hΘ := heq_of_eq (by
    have h : (Θ' : ℚ) = Θ := eq_of_heq hΘ
    change (Γ * Δ * Θ' : ℚ) = Γ * (Δ * Θ)
    rw [h, mul_assoc])
  insert_comm Γ _ _ _ Δ Θ _ _ Δ' hΔ _ _ Θ' hΘ := heq_of_eq (by
    have h₁ : (Δ' : ℚ) = Δ := eq_of_heq hΔ
    have h₂ : (Θ' : ℚ) = Θ := eq_of_heq hΘ
    change (Γ * Θ * Δ' : ℚ) = Γ * Δ * Θ'
    rw [h₁, h₂, mul_right_comm])
  perm_one _ := HEq.rfl
  perm_mul _ _ _ _ _ := HEq.rfl
  insert_perm _ _ _ _ _ _ _ := HEq.rfl
  perm_insert Γ _ _ _ _ Δ Δ' hΔ _ _ _ := heq_of_eq (by
    have h : (Δ : ℚ) = Δ' := eq_of_heq hΔ
    change (Γ * Δ : ℚ) = Γ * Δ'
    rw [h])

/-- Insertion in `scalarDiagrams` is not trivial: inserting a diagram of weight `2` into one of
weight `3` gives weight `6`. -/
theorem scalarDiagrams_insert_two_three :
    (scalarDiagrams.insert (L := [cubeNotTrue]) (M := [cubeNotTrue]) (X := cubeNotTrue)
      (3 : ℚ) ⟨0, Nat.one_pos⟩ (2 : ℚ) : ℚ) = (6 : ℚ) := by
  change (3 : ℚ) * 2 = 6
  norm_num

/-- An evaluation of the interface on `scalarDiagrams` over `endGray ℚ`: a diagram of weight `c`
with inner cubes `X₁, …, Xₙ` sends the 3-morphisms `(xᵢ)` in its inner cubes to `c ∏ᵢ xᵢ`, a
3-morphism of the outer cube; the identity diagram evaluates to its decoration.

This example is not taken from the source. The interface models
Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Remark 3.14, p. 42, which
describes the evaluation of diagrams. -/
def scalarEvaluation : CategoryTheory.GrayCategory.CubeEvaluation endGrayQ ℚ scalarDiagrams where
  eval {L} {_} Γ := (show ℚ from Γ) • MultilinearMap.mkPiAlgebra ℚ (Fin L.length) ℚ
  eval_id X φ := by
    change (1 : ℚ) • (∏ i : Fin 1, (φ i : ℚ)) = φ 0
    simp
  eval_insert {L} {M} {_} Γ i Δ φ χ ψ hχ hψ hψ' hψi := by
    change ((show ℚ from Γ) * (show ℚ from Δ)) • (∏ a, (φ a : ℚ)) =
      (show ℚ from Γ) • ∏ a, (ψ a : ℚ)
    have hψi' : (ψ i : ℚ) = (show ℚ from Δ) * ∏ b, (χ b : ℚ) := hψi
    rw [smul_eq_mul, smul_eq_mul, mul_assoc]
    congr 1
    exact prod_insert_reindex (n := L.length)
      (len := (L.take i ++ M ++ L.drop (i + 1)).length)
      i i.2 (by simp; omega) (fun a => (φ a : ℚ)) (fun b => (χ b : ℚ)) (fun a => (ψ a : ℚ))
      (show ℚ from Δ)
      (fun a b h => eq_of_heq (hχ a b h)) (fun a a' h h' => eq_of_heq (hψ a a' h h'))
      (fun a a' h h' => eq_of_heq (hψ' a a' h h')) hψi'
  eval_perm {L} {_} Γ σ φ ψ hψ := by
    change (show ℚ from Γ) • (∏ a, (φ a : ℚ)) = (show ℚ from Γ) • ∏ a, (ψ a : ℚ)
    congr 1
    have hlen : (List.ofFn (L.get ∘ σ)).length = L.length := List.length_ofFn
    refine (Fintype.prod_equiv (finCongr hlen) (fun a => (φ a : ℚ))
      (fun c => (ψ (σ c) : ℚ)) fun a => ?_).trans (Equiv.prod_comp σ fun c => (ψ c : ℚ))
    exact eq_of_heq (hψ a (σ (finCongr hlen a)) (finCongr hlen a) rfl rfl)

/-- `scalarEvaluation` is injective on diagrams: a diagram is recovered from its evaluation at
the identity 3-morphisms `1`. -/
theorem scalarEvaluation_eval_injective {L : List (CategoryTheory.GrayCategory.Cube endGrayQ)}
    {X : CategoryTheory.GrayCategory.Cube endGrayQ} :
    Function.Injective fun Γ : scalarDiagrams.Diagram L X => scalarEvaluation.eval Γ := by
  intro Γ Δ h
  have h1 := congrArg (fun F => F fun _ => (1 : ℚ)) h
  change (show ℚ from Γ) * ∏ _ : Fin L.length, (1 : ℚ) =
    (show ℚ from Δ) * ∏ _ : Fin L.length, (1 : ℚ) at h1
  rw [Finset.prod_const_one] at h1
  exact (mul_one (show ℚ from Γ)).symm.trans (h1.trans (mul_one (show ℚ from Δ)))

/-- At `scalarEvaluation`: the field `eval_id` read at `cubeNotTrue` (it holds for every term),
and a computed value: the diagram of weight `3` with one inner cube sends `x` to `3 x`. -/
theorem scalarEvaluation_id_cubeNotTrue (x : ℚ) :
    scalarEvaluation.eval (scalarDiagrams.id cubeNotTrue) (fun _ => x) = x ∧
      scalarEvaluation.eval (L := [cubeNotTrue]) (X := cubeNotTrue) (3 : ℚ) (fun _ => x) =
        3 * x := by
  refine ⟨scalarEvaluation.eval_id cubeNotTrue _, ?_⟩
  change (3 : ℚ) * ∏ _ : Fin 1, x = 3 * x
  simp

/-- Separation of `scalarEvaluation` from the degenerate evaluation on record (one diagram per
arity, evaluating to the bare product): two diagrams with the same inner cubes evaluate
differently, at the 3-morphism `1`. -/
theorem scalarEvaluation_separates :
    scalarEvaluation.eval (L := [cubeNotTrue]) (X := cubeNotTrue) (2 : ℚ) (fun _ => (1 : ℚ)) ≠
      scalarEvaluation.eval (L := [cubeNotTrue]) (X := cubeNotTrue) (1 : ℚ) (fun _ => (1 : ℚ)) := by
  change (2 : ℚ) * ∏ _ : Fin 1, (1 : ℚ) ≠ 1 * ∏ _ : Fin 1, (1 : ℚ)
  norm_num

/-- The height operad on the decorated cubes of `endGray ℚ`: a diagram with `n` inner cubes is a
height vector `Heights n` for them, independently of the colours of the cubes. The identity
diagram is `Heights.one`, insertion is `Heights.ins` (the inserted heights are shifted by the
height of the slot), and reordering the inner cubes is `Heights.perm`.

The interface models Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs,
Remark 3.14, p. 42. -/
def heightDiagrams : CategoryTheory.GrayCategory.CubeDiagrams.{0, 0, 0, 0, 0} endGrayQ where
  Diagram L _ := Heights L.length
  id _ := Heights.one
  insert {L} {M} {_} Γ i Δ := Γ.ins i i.2 Δ (by simp; omega)
  perm {L} {_} Γ σ := Γ.perm σ (by simp)
  id_insert {M} {_} Δ := heights_heq (by simp) (insFun_zero_left Δ.1 M.length Δ.2)
  insert_id {L} {_} Γ i := heights_heq (by
      have hi := i.2
      simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton]
      omega) (insFun_zero_right Γ.1 i)
  insert_assoc {L} {M} {N} {_} Γ i Δ j Θ k hk Θ' hΘ := heights_heq (by
      have hi := i.2
      have hj := j.2
      have hk' := k.2
      simp only [List.length_append, List.length_take, List.length_drop] at hk' ⊢
      omega) (by
      have hj := j.2
      have e : Θ'.1 = Θ.1 := congrArg Subtype.val (eq_of_heq hΘ)
      change insFun (insFun Γ.1 Δ.1 i M.length) Θ'.1 k N.length =
        insFun Γ.1 (insFun Δ.1 Θ.1 j N.length) i (M.take j ++ N ++ M.drop (j + 1)).length
      rw [e, hk, insFun_assoc _ _ _ _ _ _ _ hj]
      congr 1
      simp only [List.length_append, List.length_take, List.length_drop]
      omega)
  insert_comm {L} {M} {N} {_} Γ i j hij Δ Θ i' hi' Δ' hΔ j' hj' Θ' hΘ := heights_heq (by
      have hi := i.2
      have hj := j.2
      simp only [List.length_append, List.length_take, List.length_drop]
      omega) (by
      have e₁ : Δ'.1 = Δ.1 := congrArg Subtype.val (eq_of_heq hΔ)
      have e₂ : Θ'.1 = Θ.1 := congrArg Subtype.val (eq_of_heq hΘ)
      change insFun (insFun Γ.1 Θ.1 j N.length) Δ'.1 i' M.length =
        insFun (insFun Γ.1 Δ.1 i M.length) Θ'.1 j' N.length
      rw [e₁, e₂, hi', show (j' : ℕ) = j + M.length - 1 by omega]
      exact insFun_comm _ _ _ _ _ _ _ hij)
  perm_one {L} {_} Γ := heights_heq (by simp) (permFun_one Γ.1 Γ.2)
  perm_mul {L} {_} Γ σ τ τ₀ hτ := heights_heq (by simp) (permFun_mul (by simp) Γ.1 σ τ₀ τ hτ)
  insert_perm {L} {M} {_} Γ i Δ τ ρ hρ hρ' := heights_heq (by
      have hi := i.2
      simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn]) (by
      change insFun Γ.1 (permFun Δ.1 τ) i (List.ofFn (M.get ∘ τ)).length =
        permFun (insFun Γ.1 Δ.1 i M.length) ρ
      rw [List.length_ofFn]
      exact insFun_permFun Γ.1 Δ.1 i i.2 (by simp; omega) Γ.2 τ ρ hρ hρ')
  perm_insert {L} {M} {_} Γ σ i j hj Δ Δ' hΔ ρ hρ hρ' := heights_heq (by
      have hi := i.2
      have hj := j.2
      simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn] at hi ⊢
      omega) (by
      have hi : (i : ℕ) < L.length := by simpa using i.2
      have e : Δ.1 = Δ'.1 := congrArg Subtype.val (eq_of_heq hΔ)
      change insFun (permFun Γ.1 σ) Δ.1 i M.length = permFun (insFun Γ.1 Δ'.1 j M.length) ρ
      rw [e]
      exact permFun_insFun Γ.1 Δ'.1 σ i hi j hj (by have := j.2; simp; omega) ρ hρ hρ')

/-- First assertion at the model ("Composition is insertion of", CMS Rem. 3.14, printed and pdf
page 42), computed: a diagram with inner cubes `L` is a height
vector with `|L|` entries, and insertion adds the height of the slot to the inserted heights:
the two-hole diagram with heights `(1, 2)` inserted into the second hole of the two-hole diagram
with heights `(0, 5)` is the three-hole diagram with heights `(0, 6, 7)`. -/
theorem heightDiagrams_insert_apply (Γ Δ : heightDiagrams.Diagram [cubeNotTrue, cubeNotTrue]
      cubeNotTrue) (hΓ : Γ.1 0 = 0 ∧ Γ.1 1 = 5) (hΔ : Δ.1 0 = 1 ∧ Δ.1 1 = 2) :
    (heightDiagrams.insert Γ ⟨1, by simp⟩ Δ).1 0 = 0 ∧
      (heightDiagrams.insert Γ ⟨1, by simp⟩ Δ).1 1 = 6 ∧
      (heightDiagrams.insert Γ ⟨1, by simp⟩ Δ).1 2 = 7 := by
  change insFun Γ.1 Δ.1 1 2 0 = 0 ∧ insFun Γ.1 Δ.1 1 2 1 = 6 ∧ insFun Γ.1 Δ.1 1 2 2 = 7
  simp only [insFun]
  norm_num [hΓ.1, hΓ.2, hΔ.1, hΔ.2]

/-- The two-hole diagram of `heightDiagrams` with heights `(0, 1)`. -/
def heightsZeroOne : heightDiagrams.Diagram [cubeNotTrue, cubeNotTrue] cubeNotTrue :=
  ⟨fun a => if a = 1 then 1 else 0, fun a ha => by
    simp only [List.length_cons, List.length_nil] at ha
    exact if_neg (by omega)⟩

/-- Separation of `heightDiagrams` from the degenerate terms on record: its diagram types are not
singletons (unlike the punctured-cube operad at `pointGray ℚ`), and reordering the inner cubes
is not trivial (unlike `scalarDiagrams`): swapping the two holes of the diagram with heights
`(0, 1)` changes the height in slot `0`. -/
theorem heightDiagrams_perm_swap_ne :
    (heightDiagrams.perm heightsZeroOne (Equiv.swap 0 1)).1 0 ≠ heightsZeroOne.1 0 := by
  change permFun heightsZeroOne.1 (Equiv.swap (0 : Fin 2) 1) 0 ≠ heightsZeroOne.1 0
  simp [permFun, heightsZeroOne]

/-- The field `insert_assoc` read at `heightDiagrams` in arity one (it holds for every term of
`CubeDiagrams`; not counted): inserting `Δ` into the first hole of
`Γ` and then `Θ` into the resulting first hole is inserting `Θ` into `Δ` first. -/
theorem heightDiagrams_insert_assoc_first
    (Γ Δ Θ : heightDiagrams.Diagram [cubeNotTrue] cubeNotTrue) :
    HEq (heightDiagrams.insert (heightDiagrams.insert Γ ⟨0, by simp⟩ Δ) ⟨0, by simp⟩ Θ)
      (heightDiagrams.insert Γ ⟨0, by simp⟩ (heightDiagrams.insert Δ ⟨0, by simp⟩ Θ)) :=
  heightDiagrams.insert_assoc Γ ⟨0, by simp⟩ Δ ⟨0, by simp⟩ Θ ⟨0, by simp⟩ rfl Θ HEq.rfl

/-- Pairs of a weight and a height vector with the same number of entries, equal componentwise,
are equal. -/
theorem weighted_heq {m n : ℕ} (h : m = n) {Γ : ℚ × Heights m} {Δ : ℚ × Heights n}
    (h₁ : Γ.1 = Δ.1) (h₂ : Γ.2.1 = Δ.2.1) : HEq Γ Δ := by
  subst h
  exact heq_of_eq (Prod.ext h₁ (Subtype.ext h₂))

/-- The weighted height operad on the decorated cubes of `endGray ℚ`: a diagram with inner cubes
`X₁, …, Xₙ` is a weight `c ∈ ℚ` together with the heights `(h₁, …, hₙ)` of its inner cubes;
insertion multiplies weights and shifts the inserted heights by the height of the slot, and
reordering permutes the heights and keeps the weight. It is the product of `scalarDiagrams` and
`heightDiagrams`, the carrier on which `weightedHeightEvaluation` evaluates.

This example is not taken from the source. The interface models
Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Remark 3.14, p. 42, where
composition of diagrams is given by insertion. -/
def weightedHeightDiagrams :
    CategoryTheory.GrayCategory.CubeDiagrams.{0, 0, 0, 0, 0} endGrayQ where
  Diagram L _ := ℚ × Heights L.length
  id _ := ((1 : ℚ), Heights.one)
  insert {L} {M} {_} Γ i Δ := (Γ.1 * Δ.1, Γ.2.ins i i.2 Δ.2 (by simp; omega))
  perm {L} {_} Γ σ := (Γ.1, Γ.2.perm σ (by simp))
  id_insert {M} {_} Δ :=
    weighted_heq (by simp) (one_mul Δ.1) (insFun_zero_left Δ.2.1 M.length Δ.2.2)
  insert_id {L} {_} Γ i := weighted_heq (by
      have hi := i.2
      simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton]
      omega) (mul_one Γ.1) (insFun_zero_right Γ.2.1 i)
  insert_assoc {L} {M} {N} {_} Γ i Δ j Θ k hk Θ' hΘ := weighted_heq (by
      have hi := i.2
      have hj := j.2
      have hk' := k.2
      simp only [List.length_append, List.length_take, List.length_drop] at hk' ⊢
      omega) (by
      have e : Θ' = Θ := eq_of_heq hΘ
      change Γ.1 * Δ.1 * Θ'.1 = Γ.1 * (Δ.1 * Θ.1)
      rw [e, mul_assoc]) (by
      have hj := j.2
      have e : Θ'.2.1 = Θ.2.1 := congrArg (fun x => x.2.1) (eq_of_heq hΘ)
      change insFun (insFun Γ.2.1 Δ.2.1 i M.length) Θ'.2.1 k N.length =
        insFun Γ.2.1 (insFun Δ.2.1 Θ.2.1 j N.length) i (M.take j ++ N ++ M.drop (j + 1)).length
      rw [e, hk, insFun_assoc _ _ _ _ _ _ _ hj]
      congr 1
      simp only [List.length_append, List.length_take, List.length_drop]
      omega)
  insert_comm {L} {M} {N} {_} Γ i j hij Δ Θ i' hi' Δ' hΔ j' hj' Θ' hΘ := weighted_heq (by
      have hi := i.2
      have hj := j.2
      simp only [List.length_append, List.length_take, List.length_drop]
      omega) (by
      have e₁ : Δ' = Δ := eq_of_heq hΔ
      have e₂ : Θ' = Θ := eq_of_heq hΘ
      change Γ.1 * Θ.1 * Δ'.1 = Γ.1 * Δ.1 * Θ'.1
      rw [e₁, e₂, mul_right_comm]) (by
      have e₁ : Δ'.2.1 = Δ.2.1 := congrArg (fun x => x.2.1) (eq_of_heq hΔ)
      have e₂ : Θ'.2.1 = Θ.2.1 := congrArg (fun x => x.2.1) (eq_of_heq hΘ)
      change insFun (insFun Γ.2.1 Θ.2.1 j N.length) Δ'.2.1 i' M.length =
        insFun (insFun Γ.2.1 Δ.2.1 i M.length) Θ'.2.1 j' N.length
      rw [e₁, e₂, hi', show (j' : ℕ) = j + M.length - 1 by omega]
      exact insFun_comm _ _ _ _ _ _ _ hij)
  perm_one {L} {_} Γ := weighted_heq (by simp) rfl (permFun_one Γ.2.1 Γ.2.2)
  perm_mul {L} {_} Γ σ τ τ₀ hτ :=
    weighted_heq (by simp) rfl (permFun_mul (by simp) Γ.2.1 σ τ₀ τ hτ)
  insert_perm {L} {M} {_} Γ i Δ τ ρ hρ hρ' := weighted_heq (by
      have hi := i.2
      simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn])
      rfl (by
      change insFun Γ.2.1 (permFun Δ.2.1 τ) i (List.ofFn (M.get ∘ τ)).length =
        permFun (insFun Γ.2.1 Δ.2.1 i M.length) ρ
      rw [List.length_ofFn]
      exact insFun_permFun Γ.2.1 Δ.2.1 i i.2 (by simp; omega) Γ.2.2 τ ρ hρ hρ')
  perm_insert {L} {M} {_} Γ σ i j hj Δ Δ' hΔ ρ hρ hρ' := weighted_heq (by
      have hi := i.2
      have hj := j.2
      simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn] at hi ⊢
      omega) (by
      have e : Δ = Δ' := eq_of_heq hΔ
      change Γ.1 * Δ.1 = Γ.1 * Δ'.1
      rw [e]) (by
      have hi : (i : ℕ) < L.length := by simpa using i.2
      have e : Δ.2.1 = Δ'.2.1 := congrArg (fun x => x.2.1) (eq_of_heq hΔ)
      change insFun (permFun Γ.2.1 σ) Δ.2.1 i M.length =
        permFun (insFun Γ.2.1 Δ'.2.1 j M.length) ρ
      rw [e]
      exact permFun_insFun Γ.2.1 Δ'.2.1 σ i hi j hj (by have := j.2; simp; omega) ρ hρ hρ')

/-- An evaluation in the sense of the interface `CubeEvaluation` on `weightedHeightDiagrams` over
`endGray ℚ` (not the source's `evalG`; degenerate: it is `scalarEvaluation` along the projection
to the weight, it ignores the heights, and every space of 3-morphisms is `ℚ`): a diagram of
weight `c` with inner cubes `X₁, …, Xₙ` (at any heights) sends the 3-morphisms `(xᵢ)` in its
inner cubes to `c ∏ᵢ xᵢ`; it is unital, turns insertion into substitution, and is invariant
under reordering, which moves the heights of the inner cubes.

This example is not taken from the source. The interface models
Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Remark 3.14, p. 42, which
describes the evaluation of diagrams. -/
def weightedHeightEvaluation :
    CategoryTheory.GrayCategory.CubeEvaluation endGrayQ ℚ weightedHeightDiagrams where
  eval {L} {_} Γ :=
    (show ℚ × Heights L.length from Γ).1 • MultilinearMap.mkPiAlgebra ℚ (Fin L.length) ℚ
  eval_id X φ := by
    change (1 : ℚ) • (∏ i : Fin 1, (φ i : ℚ)) = φ 0
    simp
  eval_insert {L} {M} {_} Γ i Δ φ χ ψ hχ hψ hψ' hψi := by
    change ((show ℚ × Heights L.length from Γ).1 * (show ℚ × Heights M.length from Δ).1) •
        (∏ a, (φ a : ℚ)) = (show ℚ × Heights L.length from Γ).1 • ∏ a, (ψ a : ℚ)
    have hψi' : (ψ i : ℚ) = (show ℚ × Heights M.length from Δ).1 * ∏ b, (χ b : ℚ) := hψi
    rw [smul_eq_mul, smul_eq_mul, mul_assoc]
    congr 1
    exact prod_insert_reindex (n := L.length)
      (len := (L.take i ++ M ++ L.drop (i + 1)).length)
      i i.2 (by simp; omega) (fun a => (φ a : ℚ)) (fun b => (χ b : ℚ)) (fun a => (ψ a : ℚ))
      (show ℚ × Heights M.length from Δ).1
      (fun a b h => eq_of_heq (hχ a b h)) (fun a a' h h' => eq_of_heq (hψ a a' h h'))
      (fun a a' h h' => eq_of_heq (hψ' a a' h h')) hψi'
  eval_perm {L} {_} Γ σ φ ψ hψ := by
    change (show ℚ × Heights L.length from Γ).1 • (∏ a, (φ a : ℚ)) =
      (show ℚ × Heights L.length from Γ).1 • ∏ a, (ψ a : ℚ)
    congr 1
    have hlen : (List.ofFn (L.get ∘ σ)).length = L.length := List.length_ofFn
    refine (Fintype.prod_equiv (finCongr hlen) (fun a => (φ a : ℚ))
      (fun c => (ψ (σ c) : ℚ)) fun a => ?_).trans (Equiv.prod_comp σ fun c => (ψ c : ℚ))
    exact eq_of_heq (hψ a (σ (finCongr hlen a)) (finCongr hlen a) rfl rfl)

/-- The two-hole diagram of `weightedHeightDiagrams` of weight `2` with heights `(0, 1)`. -/
def weightedTwoZeroOne :
    weightedHeightDiagrams.Diagram [cubeNotTrue, cubeNotTrue] cubeNotTrue :=
  ((2 : ℚ), heightsZeroOne)

/-- A computed value of `weightedHeightEvaluation`: the diagram of weight `2` with inner cubes
at heights `(0, 1)` sends the 3-morphisms `(3, 5)` to `30`; swapping its two inner cubes moves
their heights (the reordered diagram is a different diagram); the statement does not evaluate
the reordered diagram, and the evaluation does not read the heights. -/
theorem weightedHeightEvaluation_swap :
    weightedHeightEvaluation.eval weightedTwoZeroOne (fun i => (![3, 5] : Fin 2 → ℚ) i) =
        (30 : ℚ) ∧
      (weightedHeightDiagrams.perm weightedTwoZeroOne (Equiv.swap 0 1)).2.1 0 ≠
        weightedTwoZeroOne.2.1 0 := by
  refine ⟨?_, ?_⟩
  · change (2 : ℚ) * ∏ i : Fin 2, (![3, 5] : Fin 2 → ℚ) i = 30
    rw [Fin.prod_univ_two]
    norm_num
  · change permFun heightsZeroOne.1 (Equiv.swap (0 : Fin 2) 1) 0 ≠ heightsZeroOne.1 0
    simp [permFun, heightsZeroOne]

/-- `weightedHeightEvaluation` reads the weight, as `scalarEvaluation` does
(`scalarEvaluation_separates`; no separation from it): diagrams with the same inner cubes and the
same heights but different weights evaluate differently at the 3-morphisms `1`. -/
theorem weightedHeightEvaluation_separates :
    weightedHeightEvaluation.eval weightedTwoZeroOne (fun _ => (1 : ℚ)) ≠
      weightedHeightEvaluation.eval
        (((1 : ℚ), heightsZeroOne) :
          weightedHeightDiagrams.Diagram [cubeNotTrue, cubeNotTrue] cubeNotTrue)
        (fun _ => (1 : ℚ)) := by
  change (2 : ℚ) * ∏ _ : Fin 2, (1 : ℚ) ≠ 1 * ∏ _ : Fin 2, (1 : ℚ)
  norm_num

/-- At `weightedHeightEvaluation`, exchanging the two inner cubes of `weightedTwoZeroOne` never
changes the evaluation: the separation `pairHeightEvaluation_perm_ne` fails here. -/
theorem weightedHeightEvaluation_perm_eq (f : ℕ → ℚ) :
    weightedHeightEvaluation.eval (weightedHeightDiagrams.perm weightedTwoZeroOne (Equiv.swap 0 1))
        (fun i => f i) =
      weightedHeightEvaluation.eval weightedTwoZeroOne (fun i => f i) := by
  rw [weightedHeightEvaluation.eval_perm weightedTwoZeroOne (Equiv.swap 0 1) (fun i => f i)
    (fun b => f (Equiv.swap (0 : Fin 2) 1 b)) (fun a b c hc hb => by
      subst hb
      refine heq_of_eq (congrArg f ?_)
      change (a : ℕ) = (Equiv.swap (0 : Fin 2) 1 (Equiv.swap (0 : Fin 2) 1 c) : ℕ)
      rw [Equiv.swap_apply_self]
      exact hc.symm)]
  change (2 : ℚ) * ∏ i : Fin 2, f (Equiv.swap (0 : Fin 2) 1 i) = 2 * ∏ i : Fin 2, f i
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right,
    mul_comm (f _)]

end GrayCategoryCubeSanity

namespace GrayCategoryCubeSanity

open GrayCubeModels GrayCubePairModels

/-- The height operad on the decorated cubes of `pairGray ℚ`: a diagram with `n` inner cubes is
a height vector `Heights n`. As for `heightDiagrams`, the identity diagram is `Heights.one`,
insertion is `Heights.ins` and reordering the inner cubes is `Heights.perm`.

The interface models Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs,
Remark 3.14, p. 42. -/
def pairHeightDiagrams : CategoryTheory.GrayCategory.CubeDiagrams.{0, 0, 0, 0, 0} pairGrayQ where
  Diagram L _ := Heights L.length
  id _ := Heights.one
  insert {L} {M} {_} Γ i Δ := Γ.ins i i.2 Δ (by simp; omega)
  perm {L} {_} Γ σ := Γ.perm σ (by simp)
  id_insert {M} {_} Δ := heights_heq (by simp) (insFun_zero_left Δ.1 M.length Δ.2)
  insert_id {L} {_} Γ i := heights_heq (by
      have hi := i.2
      simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton]
      omega) (insFun_zero_right Γ.1 i)
  insert_assoc {L} {M} {N} {_} Γ i Δ j Θ k hk Θ' hΘ := heights_heq (by
      have hi := i.2
      have hj := j.2
      have hk' := k.2
      simp only [List.length_append, List.length_take, List.length_drop] at hk' ⊢
      omega) (by
      have hj := j.2
      have e : Θ'.1 = Θ.1 := congrArg Subtype.val (eq_of_heq hΘ)
      change insFun (insFun Γ.1 Δ.1 i M.length) Θ'.1 k N.length =
        insFun Γ.1 (insFun Δ.1 Θ.1 j N.length) i (M.take j ++ N ++ M.drop (j + 1)).length
      rw [e, hk, insFun_assoc _ _ _ _ _ _ _ hj]
      congr 1
      simp only [List.length_append, List.length_take, List.length_drop]
      omega)
  insert_comm {L} {M} {N} {_} Γ i j hij Δ Θ i' hi' Δ' hΔ j' hj' Θ' hΘ := heights_heq (by
      have hi := i.2
      have hj := j.2
      simp only [List.length_append, List.length_take, List.length_drop]
      omega) (by
      have e₁ : Δ'.1 = Δ.1 := congrArg Subtype.val (eq_of_heq hΔ)
      have e₂ : Θ'.1 = Θ.1 := congrArg Subtype.val (eq_of_heq hΘ)
      change insFun (insFun Γ.1 Θ.1 j N.length) Δ'.1 i' M.length =
        insFun (insFun Γ.1 Δ.1 i M.length) Θ'.1 j' N.length
      rw [e₁, e₂, hi', show (j' : ℕ) = j + M.length - 1 by omega]
      exact insFun_comm _ _ _ _ _ _ _ hij)
  perm_one {L} {_} Γ := heights_heq (by simp) (permFun_one Γ.1 Γ.2)
  perm_mul {L} {_} Γ σ τ τ₀ hτ := heights_heq (by simp) (permFun_mul (by simp) Γ.1 σ τ₀ τ hτ)
  insert_perm {L} {M} {_} Γ i Δ τ ρ hρ hρ' := heights_heq (by
      have hi := i.2
      simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn]) (by
      change insFun Γ.1 (permFun Δ.1 τ) i (List.ofFn (M.get ∘ τ)).length =
        permFun (insFun Γ.1 Δ.1 i M.length) ρ
      rw [List.length_ofFn]
      exact insFun_permFun Γ.1 Δ.1 i i.2 (by simp; omega) Γ.2 τ ρ hρ hρ')
  perm_insert {L} {M} {_} Γ σ i j hj Δ Δ' hΔ ρ hρ hρ' := heights_heq (by
      have hi := i.2
      have hj := j.2
      simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn] at hi ⊢
      omega) (by
      have hi : (i : ℕ) < L.length := by simpa using i.2
      have e : Δ.1 = Δ'.1 := congrArg Subtype.val (eq_of_heq hΔ)
      change insFun (permFun Γ.1 σ) Δ.1 i M.length = permFun (insFun Γ.1 Δ'.1 j M.length) ρ
      rw [e]
      exact permFun_insFun Γ.1 Δ'.1 σ i hi j hj (by have := j.2; simp; omega) ρ hρ hρ')

/-- An evaluation in the sense of the interface `CubeEvaluation` on `pairHeightDiagrams` over
`pairGray ℚ`, whose spaces of 3-morphisms are `ℚ × ℚ`: a diagram with inner cubes at heights
`(h₁, …, hₙ)` sends the 3-morphisms `(xᵢ)` to `∏ᵢ τ^{hᵢ} xᵢ`, where `τ` exchanges the two
factors of `ℚ × ℚ`. It reads the heights (through their parity), and reordering the inner cubes
changes it (`pairHeightEvaluation_perm_ne`), so `eval_perm` moves the factors. It is not the
source's `evalG`.

This example is not taken from the source. The interface models
Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Remark 3.14, p. 42, which
describes the evaluation of diagrams. -/
def pairHeightEvaluation :
    CategoryTheory.GrayCategory.CubeEvaluation pairGrayQ ℚ pairHeightDiagrams where
  eval {L} {_} Γ := twistEval (show Heights L.length from Γ).1
  eval_id X φ := by
    change ∏ i : Fin 1, twist 0 (φ i : ℚ × ℚ) = φ 0
    simp [twist_zero]
  eval_insert {L} {M} {_} Γ i Δ φ χ ψ hχ hψ hψ' hψi := by
    have hψi' : (ψ i : ℚ × ℚ) =
        ∏ b : Fin M.length, twist ((show Heights M.length from Δ).1 b) (χ b) := hψi
    exact prod_insert_reindex_ring (R := ℚ × ℚ) (n := L.length)
      (len := (L.take i ++ M ++ L.drop (i + 1)).length) i i.2 (by simp; omega)
      (fun a => twist (insFun (show Heights L.length from Γ).1
        (show Heights M.length from Δ).1 i M.length a) (φ a))
      (fun b => twist ((show Heights L.length from Γ).1 i +
        (show Heights M.length from Δ).1 b) (χ b))
      (fun a => twist ((show Heights L.length from Γ).1 a) (ψ a))
      (fun a b h => by
        have e : (φ a : ℚ × ℚ) = χ b := eq_of_heq (hχ a b h)
        have hb := b.2
        simp only [insFun, if_neg (show ¬ (a : ℕ) < i by omega),
          if_pos (show (a : ℕ) < i + M.length by omega), show (a : ℕ) - i = b by omega]
        exact congrArg _ e)
      (fun a a' h h' => by
        have e : (φ a' : ℚ × ℚ) = ψ a := eq_of_heq (hψ a a' h h')
        simp only [insFun, h', if_pos h]
        exact congrArg _ e)
      (fun a a' h h' => by
        have e : (φ a' : ℚ × ℚ) = ψ a := eq_of_heq (hψ' a a' h h')
        simp only [insFun, if_neg (show ¬ (a' : ℕ) < i by omega),
          if_neg (show ¬ (a' : ℕ) < i + M.length by omega),
          show (a' : ℕ) + 1 - M.length = a by omega]
        exact congrArg _ e)
      (by
        change twist ((show Heights L.length from Γ).1 i) (ψ i) = _
        rw [hψi', map_prod]
        exact Finset.prod_congr rfl fun b _ => twist_twist _ _ _)
  eval_perm {L} {_} Γ σ φ ψ hψ := by
    have hlen : (List.ofFn (L.get ∘ σ)).length = L.length := List.length_ofFn
    refine (Fintype.prod_equiv (finCongr hlen)
      (fun a => twist (permFun (show Heights L.length from Γ).1 σ a) (φ a))
      (fun c => twist ((show Heights L.length from Γ).1 (σ c)) (ψ (σ c))) fun a => ?_).trans
      (Equiv.prod_comp σ fun c => twist ((show Heights L.length from Γ).1 c) (ψ c))
    have e : (φ a : ℚ × ℚ) = ψ (σ (finCongr hlen a)) :=
      eq_of_heq (hψ a (σ (finCongr hlen a)) (finCongr hlen a) rfl rfl)
    have ha : (a : ℕ) < L.length := (finCongr hlen a).2
    simp only [permFun, dif_pos ha]
    exact congrArg _ e

/-- Identification of `pairHeightEvaluation`: a diagram with heights `h` sends `(xᵢ)` to the
product of the `xᵢ` with even `hᵢ` and of the `xᵢ` with their two entries exchanged for odd
`hᵢ`. -/
theorem pairHeightEvaluation_apply {L : List (CategoryTheory.GrayCategory.Cube pairGrayQ)}
    {X : CategoryTheory.GrayCategory.Cube pairGrayQ} (Γ : pairHeightDiagrams.Diagram L X)
    (x : Fin L.length → ℚ × ℚ) :
    pairHeightEvaluation.eval Γ x =
      ∏ i : Fin L.length, if Even (Γ.1 i) then x i else (x i).swap := by
  change ∏ i : Fin L.length, twist (Γ.1 i) (x i) = _
  exact Finset.prod_congr rfl fun i _ => twist_apply _ _

/-- The two-hole diagram of `pairHeightDiagrams` with heights `(0, 1)`. -/
def pairZeroOne : pairHeightDiagrams.Diagram [cubePair, cubePair] cubePair :=
  ⟨fun a => if a = 1 then 1 else 0, fun a ha => by
    simp only [List.length_cons, List.length_nil] at ha
    exact if_neg (by omega)⟩

/-- First assertion at `pairHeightEvaluation`, computed: the diagram with inner cubes at heights
`(0, 1)` sends the 3-morphisms `(a, b)` and `(c, d)` to `(a d, b c)`; the second entry is
exchanged because its height is odd, so the evaluation reads the heights. -/
theorem pairHeightEvaluation_zeroOne (a b c d : ℚ) :
    pairHeightEvaluation.eval pairZeroOne (fun i => (![(a, b), (c, d)] : Fin 2 → ℚ × ℚ) i) =
      (a * d, b * c) := by
  change ∏ i : Fin 2, twist (pairZeroOne.1 i) ((![(a, b), (c, d)] : Fin 2 → ℚ × ℚ) i) =
    (a * d, b * c)
  rw [Fin.prod_univ_two, twist_apply, twist_apply]
  simp [pairZeroOne]

/-- The 3-morphism `(1, 0)` in slot `0` and `(0, 1)` in every other slot. -/
def pairPick (n : ℕ) : ℚ × ℚ := if n = 0 then (1, 0) else (0, 1)

/-- Separation of `pairHeightEvaluation` from `weightedHeightEvaluation`: exchanging the two
inner cubes of the diagram with heights `(0, 1)` changes its evaluation at `((1, 0), (0, 1))`;
at `weightedHeightEvaluation` the exchange never changes the evaluation
(`weightedHeightEvaluation_perm_eq`). -/
theorem pairHeightEvaluation_perm_ne :
    pairHeightEvaluation.eval (pairHeightDiagrams.perm pairZeroOne (Equiv.swap 0 1))
        (fun i => pairPick i) ≠
      pairHeightEvaluation.eval pairZeroOne (fun i => pairPick i) := by
  rw [pairHeightEvaluation.eval_perm pairZeroOne (Equiv.swap 0 1) (fun i => pairPick i)
    (fun b => pairPick (Equiv.swap (0 : Fin 2) 1 b)) (fun a b c hc hb => by
      subst hb
      refine heq_of_eq (congrArg pairPick ?_)
      change (a : ℕ) = (Equiv.swap (0 : Fin 2) 1 (Equiv.swap (0 : Fin 2) 1 c) : ℕ)
      rw [Equiv.swap_apply_self]
      exact hc.symm)]
  change ∏ i : Fin 2, twist (pairZeroOne.1 i) (pairPick (Equiv.swap (0 : Fin 2) 1 i)) ≠
    ∏ i : Fin 2, twist (pairZeroOne.1 i) (pairPick i)
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right]
  simp [pairZeroOne, pairPick, twist_apply]

/-- The two-hole diagram of `pairHeightDiagrams` with heights `(0, 0)`. -/
def pairZeroZero : pairHeightDiagrams.Diagram [cubePair, cubePair] cubePair :=
  ⟨fun _ => 0, fun _ _ => rfl⟩

/-- `pairHeightEvaluation` reads the heights: the two-hole diagrams with heights `(0, 0)` and
`(0, 1)` evaluate differently at `((1, 0), (0, 1))`. -/
theorem pairHeightEvaluation_reads_heights :
    pairHeightEvaluation.eval pairZeroZero (fun i => pairPick i) ≠
      pairHeightEvaluation.eval pairZeroOne (fun i => pairPick i) := by
  change ∏ i : Fin 2, twist 0 (pairPick i) ≠ ∏ i : Fin 2, twist (pairZeroOne.1 i) (pairPick i)
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp [pairZeroOne, pairPick, twist_apply]

end GrayCategoryCubeSanity

namespace GrayCategoryCubeSanity

open GrayCubeModels

/-- Height vectors carrying a statement about their colours are equal when their heights are
equal, across equal lengths (the two statements, both proved, are the same proposition). -/
theorem mono_heq {m n : ℕ} (h : m = n) {P Q : Prop} {Γ : {_x : Heights m // P}}
    {Δ : {_x : Heights n // Q}} (hf : Γ.1.1 = Δ.1.1) : HEq Γ Δ := by
  subst h
  obtain rfl : P = Q := propext ⟨fun _ => Δ.2, fun _ => Γ.2⟩
  exact heq_of_eq (Subtype.ext (Subtype.ext hf))

/-- The heights of two height vectors carrying statements about their colours agree when the
vectors agree through `HEq`. -/
theorem mono_val_of_heq {n : ℕ} {P Q : Prop} {Γ : {_x : Heights n // P}}
    {Δ : {_x : Heights n // Q}} (h : HEq Γ Δ) : Γ.1.1 = Δ.1.1 := by
  obtain rfl : P = Q := propext ⟨fun _ => Δ.2, fun _ => Γ.2⟩
  exact congrArg (fun x => x.1.1) (eq_of_heq h)

/-- The one-colour height operad on the decorated cubes of `endGray ℚ`: a diagram from the inner
cubes `L` to the outer cube `X` is a height vector for `L`, and exists only when every inner cube
is `X`. Insertion and reordering are those of `heightDiagrams`. Unlike `heightDiagrams` it reads
the colours: no diagram has an inner cube `Y ≠ X`; one case is proved
(`monoDiagrams_isEmpty`). Not Gray category diagrams.

This example is not taken from the source. The interface models
Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Remark 3.14, p. 42, where
composition of diagrams is given by insertion. -/
def monoDiagrams : CategoryTheory.GrayCategory.CubeDiagrams.{0, 0, 0, 0, 0} endGrayQ where
  Diagram L X := {x : Heights L.length // ∀ Y ∈ L, Y = X}
  id X := ⟨Heights.one, fun _ hY => List.mem_singleton.mp hY⟩
  insert {L} {M} {X} Γ i Δ := ⟨Γ.1.ins i i.2 Δ.1 (by simp; omega), fun Y hY => by
      have hi : L.get i = X := Γ.2 _ (List.get_mem L i)
      rcases List.mem_append.mp hY with hY | hY
      · rcases List.mem_append.mp hY with hY | hY
        · exact Γ.2 Y (List.mem_of_mem_take hY)
        · exact (Δ.2 Y hY).trans hi
      · exact Γ.2 Y (List.mem_of_mem_drop hY)⟩
  perm {L} {X} Γ σ := ⟨Γ.1.perm σ (by simp), fun Y hY => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hY
      exact Γ.2 _ (List.get_mem L _)⟩
  id_insert {M} {_} Δ := mono_heq (by simp) (insFun_zero_left Δ.1.1 M.length Δ.1.2)
  insert_id {L} {_} Γ i := mono_heq (by
      have hi := i.2
      simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton]
      omega) (insFun_zero_right Γ.1.1 i)
  insert_assoc {L} {M} {N} {_} Γ i Δ j Θ k hk Θ' hΘ := mono_heq (by
      have hi := i.2
      have hj := j.2
      have hk' := k.2
      simp only [List.length_append, List.length_take, List.length_drop] at hk' ⊢
      omega) (by
      have hj := j.2
      have e : Θ'.1.1 = Θ.1.1 := mono_val_of_heq hΘ
      change insFun (insFun Γ.1.1 Δ.1.1 i M.length) Θ'.1.1 k N.length =
        insFun Γ.1.1 (insFun Δ.1.1 Θ.1.1 j N.length) i (M.take j ++ N ++ M.drop (j + 1)).length
      rw [e, hk, insFun_assoc _ _ _ _ _ _ _ hj]
      congr 1
      simp only [List.length_append, List.length_take, List.length_drop]
      omega)
  insert_comm {L} {M} {N} {_} Γ i j hij Δ Θ i' hi' Δ' hΔ j' hj' Θ' hΘ := mono_heq (by
      have hi := i.2
      have hj := j.2
      simp only [List.length_append, List.length_take, List.length_drop]
      omega) (by
      have e₁ : Δ'.1.1 = Δ.1.1 := mono_val_of_heq hΔ
      have e₂ : Θ'.1.1 = Θ.1.1 := mono_val_of_heq hΘ
      change insFun (insFun Γ.1.1 Θ.1.1 j N.length) Δ'.1.1 i' M.length =
        insFun (insFun Γ.1.1 Δ.1.1 i M.length) Θ'.1.1 j' N.length
      rw [e₁, e₂, hi', show (j' : ℕ) = j + M.length - 1 by omega]
      exact insFun_comm _ _ _ _ _ _ _ hij)
  perm_one {L} {_} Γ := mono_heq (by simp) (permFun_one Γ.1.1 Γ.1.2)
  perm_mul {L} {_} Γ σ τ τ₀ hτ :=
    mono_heq (by simp) (permFun_mul (by simp) Γ.1.1 σ τ₀ τ hτ)
  insert_perm {L} {M} {_} Γ i Δ τ ρ hρ hρ' := mono_heq (by
      have hi := i.2
      simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn]) (by
      change insFun Γ.1.1 (permFun Δ.1.1 τ) i (List.ofFn (M.get ∘ τ)).length =
        permFun (insFun Γ.1.1 Δ.1.1 i M.length) ρ
      rw [List.length_ofFn]
      exact insFun_permFun Γ.1.1 Δ.1.1 i i.2 (by simp; omega) Γ.1.2 τ ρ hρ hρ')
  perm_insert {L} {M} {_} Γ σ i j hj Δ Δ' hΔ ρ hρ hρ' := mono_heq (by
      have hi := i.2
      have hj := j.2
      simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn] at hi ⊢
      omega) (by
      have hi : (i : ℕ) < L.length := by simpa using i.2
      have e : Δ.1.1 = Δ'.1.1 := mono_val_of_heq hΔ
      change insFun (permFun Γ.1.1 σ) Δ.1.1 i M.length = permFun (insFun Γ.1.1 Δ'.1.1 j M.length) ρ
      rw [e]
      exact permFun_insFun Γ.1.1 Δ'.1.1 σ i hi j hj (by have := j.2; simp; omega) ρ hρ hρ')

/-- The decorated cube of `endGray ℚ` with the 2-morphism `not` on both faces. -/
def cubeNotNot : CategoryTheory.GrayCategory.Cube endGrayQ where
  a := PUnit.unit
  b := PUnit.unit
  f := ⟨⟩
  g := ⟨⟩
  bottom := notCell
  top := notCell

/-- The cubes `cubeNotTrue` and `cubeNotNot` are different: their top faces differ at `true`. -/
theorem cubeNotTrue_ne_cubeNotNot : cubeNotTrue ≠ cubeNotNot := fun h => by
  have e := congrArg (fun c : CategoryTheory.GrayCategory.Cube endGrayQ =>
    (show EndHom ℚ from c.top).toFun true) h
  simp [cubeNotTrue, cubeNotNot, notCell, trueCell] at e

/-- Separation of `monoDiagrams` from `heightDiagrams` (whose diagram types depend only on the
number of inner cubes, so that the same type is inhabited): there is no one-hole diagram of
`monoDiagrams` from `cubeNotNot` to `cubeNotTrue`. -/
theorem monoDiagrams_isEmpty : IsEmpty (monoDiagrams.Diagram [cubeNotNot] cubeNotTrue) :=
  ⟨fun Γ => cubeNotTrue_ne_cubeNotNot (Γ.2 cubeNotNot (List.mem_singleton_self _)).symm⟩

/-- At `heightDiagrams` the same diagram type is inhabited (by the zero heights): the separation
`monoDiagrams_isEmpty` fails there. -/
theorem heightDiagrams_nonempty : Nonempty (heightDiagrams.Diagram [cubeNotNot] cubeNotTrue) :=
  ⟨Heights.one⟩

/-- First assertion at `monoDiagrams` ("Composition is insertion of", CMS Rem. 3.14, printed and
pdf page 42), computed: inserting the one-hole diagram at height `2` into the one-hole diagram
at height `3` gives the one-hole diagram at height `5`. -/
theorem monoDiagrams_insert_apply
    (Γ Δ : monoDiagrams.Diagram [cubeNotTrue] cubeNotTrue) (hΓ : Γ.1.1 0 = 3)
    (hΔ : Δ.1.1 0 = 2) :
    (monoDiagrams.insert Γ ⟨0, by simp⟩ Δ).1.1 0 = 5 := by
  change insFun Γ.1.1 Δ.1.1 0 1 0 = 5
  simp only [insFun]
  norm_num [hΓ, hΔ]

end GrayCategoryCubeSanity

