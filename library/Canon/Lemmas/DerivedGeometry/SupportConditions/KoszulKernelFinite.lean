import Canon.Lemmas.DerivedGeometry.EtaleLift.KoszulOperators
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The Koszul complex of a finite module is finite over the base

For contraction and wedge operators on a module `E` over `S` and elements `x` generating `S` as
an algebra over `B`, the homology of the Koszul differential `∑ xᵢ cᵢ` is killed by the `xᵢ` and
by the annihilator of `E`. So it is a finite module over `B` when `E` is finite over a noetherian
`S`: the Koszul kernel of a finite graded module over a polynomial algebra is coherent.
-/

namespace DerivedGeometry.SupportConditions

variable {B S E : Type*} [CommRing B] [CommRing S] [Algebra B S] [AddCommGroup E] [Module S E]
  [Module B E] [IsScalarTower B S E] {n : ℕ}

/-- The homology of the Koszul differential of all the elements. -/
abbrev koszulHomology (K : KoszulOperators E n (1 : S)) (x : Fin n → S) : Type _ :=
  LinearMap.ker (K.d x n) ⧸ (LinearMap.range (K.d x n)).submoduleOf (LinearMap.ker (K.d x n))

variable (K : KoszulOperators E n (1 : S)) (x : Fin n → S)

/-- The elements kill the Koszul homology. -/
theorem smul_koszulHomology_eq_zero (j : Fin n) (h : koszulHomology K x) : x j • h = 0 := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine ⟨K.w j z, ?_⟩
  have := K.d_w_of_lt x j.isLt z
  rw [LinearMap.mem_ker.mp hz, map_zero, add_zero, mul_one] at this
  exact this

/-- What kills the module kills the Koszul homology. -/
theorem smul_koszulHomology_eq_zero_of_annihilator {s : S} (hs : s ∈ Module.annihilator S E)
    (h : koszulHomology K x) : s • h = 0 := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨0, by rw [map_zero]; exact (Module.mem_annihilator.mp hs z).symm⟩

/-- The Koszul homology of a finite module is finite over the base. -/
theorem finite_koszulHomology [IsNoetherianRing S] [Module.Finite S E]
    (hx : Algebra.adjoin B (Set.range x) = ⊤) : Module.Finite B (koszulHomology K x) := by
  have hact : ∀ s : S, ∃ b : B, ∀ h : koszulHomology K x, s • h = b • h := fun s => by
    induction hx.ge (Algebra.mem_top (R := B) (x := s)) using Algebra.adjoin_induction with
    | mem s hs =>
      obtain ⟨j, rfl⟩ := hs
      exact ⟨0, fun h => by rw [smul_koszulHomology_eq_zero K x j h, zero_smul]⟩
    | algebraMap b => exact ⟨b, fun h => by rw [algebraMap_smul]⟩
    | add s t _ _ hs ht =>
      obtain ⟨a, ha⟩ := hs
      obtain ⟨b, hb⟩ := ht
      exact ⟨a + b, fun h => by rw [add_smul, ha, hb, add_smul]⟩
    | mul s t _ _ hs ht =>
      obtain ⟨a, ha⟩ := hs
      obtain ⟨b, hb⟩ := ht
      exact ⟨a * b, fun h => by rw [mul_smul, hb, ha, mul_smul]⟩
  obtain ⟨g, hg⟩ := Module.Finite.fg_top (R := S) (M := koszulHomology K x)
  refine ⟨⟨g, top_unique fun h _ => ?_⟩⟩
  induction hg.ge (Submodule.mem_top (R := S) (x := h)) using Submodule.span_induction with
  | mem h hh => exact Submodule.subset_span hh
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ (ha Submodule.mem_top) (hb Submodule.mem_top)
  | smul s a _ ha =>
    obtain ⟨b, hb⟩ := hact s
    rw [hb]
    exact Submodule.smul_mem _ b (ha Submodule.mem_top)

end DerivedGeometry.SupportConditions
