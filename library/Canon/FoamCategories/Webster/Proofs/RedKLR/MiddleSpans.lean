import Canon.FoamCategories.Webster.Proofs.RedKLR.PairPass
import Canon.FoamCategories.Webster.Proofs.RedKLR.SlideMove
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# What is killed in a part lies in the right ideals with that part

What is killed below juxtaposed parts, or in a part in the middle, is spanned by what is killed in
the parts, times anything. Words and sequences of the middle are those at the positions behind the
first part.

## Main results

* `FloerLinks.Webster.RedKLR.juxtaposeKilled_le`, `FloerLinks.Webster.RedKLR.middleKilled_le`:
  the spans.
* `FloerLinks.Webster.RedKLR.inMiddle_crossingWord_mul`: words in the middle.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν₁ ν₂ ν₃ : I →₀ ℕ}

/-- What is killed in one of two juxtaposed parts lies in a span with the diagrams with one of
the parts killed. -/
theorem juxtaposeKilled_le {ν ν' : I →₀ ℕ} {X : Submodule k (KLRAlgebra P ν)}
    {Y : Submodule k (KLRAlgebra P ν')} {S : Submodule k (KLRAlgebra P (ν + ν'))}
    (hX : ∀ a ∈ X, ∀ b r, juxtapose P ν ν' (a ⊗ₜ b) * r ∈ S)
    (hY : ∀ a, ∀ b ∈ Y, ∀ r, juxtapose P ν ν' (a ⊗ₜ b) * r ∈ S) :
    juxtaposeKilled X Y ≤ S := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨c, r, hc, rfl⟩
  rw [← LinearMap.mem_ker, TensorProduct.map_ker (LinearMap.exact_subtype_mkQ _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
    (Submodule.mkQ_surjective _)] at hc
  obtain ⟨c₁, ⟨a₁, rfl⟩, c₂, ⟨a₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
  clear hc
  rw [SetLike.mem_coe, map_add, add_mul]
  refine add_mem ?_ ?_
  · induction a₁ using TensorProduct.induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [map_add, add_mul]; exact add_mem ha ha'
    | tmul a b => exact hY a _ b.2 r
  · induction a₂ using TensorProduct.induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [map_add, add_mul]; exact add_mem ha ha'
    | tmul a b => exact hX _ a.2 b r

/-- What is killed in the middle is spanned by killed diagrams in the middle above any. -/
theorem middleKilled_le {ν₁ ν₂ ν₃ : I →₀ ℕ} {X : Submodule k (KLRAlgebra P ν₂)}
    {S : Submodule k (KLRAlgebra P (ν₁ + (ν₂ + ν₃)))}
    (h : ∀ a ∈ X, ∀ r, inMiddle ν₁ ν₃ a * r ∈ S) : middleKilled ν₁ ν₃ X ≤ S := by
  refine juxtaposeKilled_le (fun a ha b r => ?_) fun a b hb r => ?_
  · rw [Submodule.mem_bot] at ha
    simp [ha]
  let T : Submodule k (KLRAlgebra P (ν₂ + ν₃)) :=
    { carrier := {b | ∀ a r, juxtapose P ν₁ (ν₂ + ν₃) (a ⊗ₜ b) * r ∈ S}
      add_mem' := fun {b b'} hb hb' a r => by
        rw [TensorProduct.tmul_add, map_add, add_mul]; exact add_mem (hb a r) (hb' a r)
      zero_mem' := fun a r => by simp
      smul_mem' := fun c b hb a r => by
        rw [TensorProduct.tmul_smul, map_smul, smul_mul_assoc]; exact S.smul_mem c (hb a r) }
  refine juxtaposeKilled_le (S := T) (fun d hd e r' a r => ?_) (fun d e he r' a r => ?_) hb a r
  · have e1 : juxtapose P ν₁ (ν₂ + ν₃) (a ⊗ₜ (juxtapose P ν₂ ν₃ (d ⊗ₜ e) * r')) =
        inMiddle ν₁ ν₃ d *
          juxtapose P ν₁ (ν₂ + ν₃) (a ⊗ₜ (juxtapose P ν₂ ν₃ (1 ⊗ₜ e) * r')) := by
      rw [inMiddle, ← juxtapose_mul_mul, ← mul_assoc, ← juxtapose_mul_mul]
      simp only [one_mul, mul_one]
    rw [e1, mul_assoc]
    exact h d hd _
  · rw [Submodule.mem_bot] at he
    simp [he]

/-- What is killed below two parts lies above the unit of the two. -/
theorem concatUnit_mul_mem_juxtaposeKilled {A : Submodule k (Canon.KLR.KLRAlgebra P ν₁)}
    {B : Submodule k (Canon.KLR.KLRAlgebra P ν₂)} {y : Canon.KLR.KLRAlgebra P (ν₁ + ν₂)}
    (hy : y ∈ juxtaposeKilled A B) :
    Canon.KLR.concatUnit P ν₁ ν₂ * y ∈ juxtaposeKilled A B := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, r, hc, rfl⟩ := hy
    exact Submodule.subset_span ⟨c, r, hc, by
      rw [← mul_assoc, Canon.KLR.concatUnit_mul_juxtapose]⟩
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul a y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hy

variable (ν₁ ν₃) in
/-- The diagrams in the middle, as a linear map. -/
def inMiddleMap :
    Canon.KLR.KLRAlgebra P ν₂ →ₗ[k] Canon.KLR.KLRAlgebra P (ν₁ + (ν₂ + ν₃)) where
  toFun := inMiddle ν₁ ν₃
  map_add' u v := by simp only [inMiddle, TensorProduct.add_tmul, map_add, TensorProduct.tmul_add]
  map_smul' a u := by
    simp only [inMiddle, ← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul,
      RingHom.id_apply]

/-- Its values. -/
@[simp]
theorem inMiddleMap_apply (u : Canon.KLR.KLRAlgebra P ν₂) :
    inMiddleMap ν₁ ν₃ u = inMiddle ν₁ ν₃ u :=
  rfl

/-- A sequence in the middle, with all sequences beside it. -/
theorem inMiddle_e (T : Canon.KLR.Seq ν₂) :
    inMiddle ν₁ ν₃ (Canon.KLR.e P T) = ∑ s : Canon.KLR.Seq ν₁, ∑ q : Canon.KLR.Seq ν₃,
      Canon.KLR.e P (s.append (T.append q)) := by
  rw [inMiddle, ← Canon.KLR.sum_e P (ν := ν₁), TensorProduct.sum_tmul, map_sum,
    ← Canon.KLR.sum_e P (ν := ν₃)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [TensorProduct.tmul_sum, map_sum, Canon.KLR.juxtapose_e]

/-- The crossings of a word inside the middle are those at the positions behind the first part. -/
theorem inMiddle_crossingWord_mul : ∀ (w : List ℕ), (∀ a ∈ w, a + 1 < Canon.KLR.size ν₂) →
    ∀ u : Canon.KLR.KLRAlgebra P ν₂, inMiddle ν₁ ν₃ (crossingWord P ν₂ w * u) =
      crossingWord P _ (w.map (Canon.KLR.size ν₁ + ·)) * inMiddle ν₁ ν₃ u
  | [], _, u => by simp [crossingWord]
  | a :: w, h, u => by
    rw [List.map_cons, Canon.KLR.crossingWord_cons, Canon.KLR.crossingWord_cons, mul_assoc,
      inMiddle, Canon.KLR.juxtapose_tau_mul _ (h a (by simp)), Canon.KLR.juxtapose_mul_tau,
      ← inMiddle, inMiddle_crossingWord_mul w (fun b hb => h b (by simp [hb])) u, mul_assoc]

/-- The positions of a pass start where it starts. -/
theorem map_passLetters (m : ℕ) : ∀ (o n : ℕ),
    (passLetters o n).map (m + ·) = passLetters (m + o) n
  | o, 0 => rfl
  | o, n + 1 => by
    rw [FloerLinks.Webster.RedKLR.passLetters_succ, List.map_cons, map_passLetters m o n,
      FloerLinks.Webster.RedKLR.passLetters_succ,
      Nat.add_assoc]


end FloerLinks.Webster.RedKLR

end
