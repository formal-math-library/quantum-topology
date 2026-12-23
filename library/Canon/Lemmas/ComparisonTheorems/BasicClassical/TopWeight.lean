/-
An odd weight that is extreme for an `sl₂`-triple of the even part.
-/
import Canon.Lemmas.ComparisonTheorems.BasicClassical.OddWeightSpace
import Canon.Lemmas.Algebra.Lie.Sl2Eigenvector

/-!
# Odd weights that are extreme for an `sl₂`-triple

Let `g` be a finite-dimensional simple Lie superalgebra metrized by `B`, with a reductive even
part that is not commutative, and `T` an even torus.  Take an `sl₂`-triple `h`, `e`, `f` of a root
`β` of the even part.  Among the odd weights `α` choose one for which `α h` is maximal.  Then
`α h ≠ 0`, the element `e` kills the odd vectors of weight `α`, and `f` kills those of weight `-α`.

## Main definitions

* `ComparisonTheorems.BasicClassical.IsTopWeight g T α β e f h`: these properties of `α`.

## Main results

* `ComparisonTheorems.BasicClassical.IsEvenTorus.exists_isTopWeight`: existence of such a weight.
-/

open LieSuperalgebraB

namespace ComparisonTheorems.BasicClassical

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]

/-- The linear form `α` on `T` is an **extreme odd weight** for the `sl₂`-triple made of the even
vectors `e` of weight `β`, `f` of weight `-β` and `h = [e, f]` in `T`: it is an odd weight, `α h` is
not zero, `e` kills the odd vectors of weight `α`, and `f` kills those of weight `-α`. -/
structure IsTopWeight (g : LieSuperalgebraB K L) (T : Submodule K L) (α β : Module.Dual K T)
    (e f : L) (h : T) : Prop where
  /-- The raising element is even. -/
  e_mem : e ∈ g.part 0
  /-- The raising element has weight `β`. -/
  e_mem_weightSpace : e ∈ g.weightSpace T β
  /-- The lowering element is even. -/
  f_mem : f ∈ g.part 0
  /-- The lowering element has weight `-β`. -/
  f_mem_weightSpace : f ∈ g.weightSpace T (-β)
  /-- The bracket of the two. -/
  bracket_e_f : g.bracket e f = h
  /-- The normalisation of the triple. -/
  apply_h : β h = 2
  /-- There is an odd vector of weight `α`. -/
  exists_ne_zero : ∃ x ∈ g.part 1, x ∈ g.weightSpace T α ∧ x ≠ 0
  /-- The weight does not vanish on `h`. -/
  apply_ne_zero : α h ≠ 0
  /-- The raising element kills the odd vectors of weight `α`. -/
  bracket_e_eq_zero : ∀ x ∈ g.part 1, x ∈ g.weightSpace T α → g.bracket e x = 0
  /-- The lowering element kills the odd vectors of weight `-α`. -/
  bracket_f_eq_zero : ∀ y ∈ g.part 1, y ∈ g.weightSpace T (-α) → g.bracket f y = 0

variable [CharZero K] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {T : Submodule K L}

/-- Even vectors `e` of weight `β` and `f` of weight `-β` with `[e, f] = t` in the torus and
`β t = 2` form an `sl₂`-triple. -/
theorem IsEvenTorus.isSl2Triple (hT : IsEvenTorus g T) {β : Module.Dual K T} {e f : L} {t : T}
    (he : e ∈ g.part 0) (heβ : e ∈ g.weightSpace T β) (hf : f ∈ g.part 0)
    (hfβ : f ∈ g.weightSpace T (-β)) (hef : g.bracket e f = t) (ht : β t = 2) :
    IsSl2Triple (⟨t, hT.le_part_zero t.2⟩ : g.part 0) ⟨e, he⟩ ⟨f, hf⟩ := by
  refine ⟨fun h0 => ?_, Subtype.ext hef, Subtype.ext ?_, Subtype.ext ?_⟩
  · have h2 : (t : L) = 0 := congrArg (fun a : g.part 0 => (a : L)) h0
    rw [ZeroMemClass.coe_eq_zero.mp h2, map_zero] at ht
    exact two_ne_zero ht.symm
  · change g.bracket (t : L) e = ((2 • (⟨e, he⟩ : g.part 0) : g.part 0) : L)
    rw [heβ t, ht, Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat]
  · change g.bracket (t : L) f = ((-(2 • (⟨f, hf⟩ : g.part 0)) : g.part 0) : L)
    rw [hfβ t, LinearMap.neg_apply, ht, Submodule.coe_neg, Submodule.coe_smul_of_tower,
      ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, neg_smul]

variable [FiniteDimensional K L]

/-- A simple metrized Lie superalgebra with an odd part that is not zero has an extreme odd weight
for every root `β` of the even part. -/
theorem IsEvenTorus.exists_isTopWeight (hT : IsEvenTorus g T) (h : g.IsMetrized B)
    (hs : g.IsSimple) (h1 : g.part 1 ≠ ⊥) {β : Module.Dual K T} (hβ : β ≠ 0) {e : L}
    (he : e ∈ g.part 0) (heβ : e ∈ g.weightSpace T β) (he0 : e ≠ 0) :
    ∃ (α : Module.Dual K T) (f : L) (t : T), IsTopWeight g T α β e f t := by
  obtain ⟨f, hf, hfβ, t, hef, ht⟩ := hT.exists_triple β hβ e he heβ he0
  have htri := hT.isSl2Triple he heβ hf hfβ hef ht
  -- the values of the odd weights on `t` are integers
  let W : Set (Module.Dual K T) := {α | ∃ x ∈ g.part 1, x ∈ g.weightSpace T α ∧ x ≠ 0}
  have hWfin : W.Finite := (g.finite_setOf_weightSpace_ne_bot T).subset fun α hα hbot => by
    obtain ⟨x, -, hxα, hx0⟩ := hα
    rw [hbot, Submodule.mem_bot] at hxα
    exact hx0 hxα
  have hWneg : ∀ α ∈ W, -α ∈ W := by
    rintro α ⟨x, hx, hxα, hx0⟩
    obtain ⟨y, hy, hyα, hxy⟩ := hT.exists_form_ne_zero h hx hxα hx0
    exact ⟨y, hy, hyα, fun h0 => hxy (by rw [h0, map_zero])⟩
  have hint : ∀ α ∈ W, ∃ n : ℤ, α t = n := by
    rintro α ⟨x, -, hxα, hx0⟩
    exact htri.exists_int_of_lie_h (R := K) (M := L) hx0 (hxα t)
  choose! m hm using hint
  -- one of them is not zero
  obtain ⟨α₀, hα₀, hα₀t⟩ : ∃ α ∈ W, α t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h2 : ∀ v : L, g.bracket (t : L) v ∈ g.part 0 := by
      intro v
      have hv : v ∈ ⨆ α : Module.Dual K T, g.weightSpace T α := by
        rw [hT.iSup_weightSpace]
        exact Submodule.mem_top
      refine Submodule.iSup_induction _ (motive := fun v => g.bracket (t : L) v ∈ g.part 0) hv
        (fun α w hw => ?_) (by rw [map_zero]; exact zero_mem _)
        fun y z hy hz => by rw [map_add]; exact add_mem hy hz
      obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ :=
        Submodule.mem_sup.mp (weightSpace_le_inf_part_sup_inf_part hT.le_part_zero α hw)
      have h3 : g.bracket (t : L) w₁ = 0 := by
        by_cases hw0 : w₁ = 0
        · rw [hw0, map_zero]
        · rw [hw₁.1 t, hcon α ⟨w₁, hw₁.2, hw₁.1, hw0⟩, zero_smul]
      rw [map_add, h3, add_zero]
      simpa using g.bracket_mem 0 0 _ w₀ (hT.le_part_zero t.2) hw₀.2
    have h4 : (t : L) = 0 := by
      refine eq_zero_of_forall_bracket_part_one_eq_zero hs h1 (hT.le_part_zero t.2) fun x hx => ?_
      have h5 : g.bracket (t : L) x ∈ g.part 0 ⊓ g.part 1 :=
        ⟨h2 x, by simpa using g.bracket_mem 0 1 _ x (hT.le_part_zero t.2) hx⟩
      rwa [g.isCompl.inf_eq_bot, Submodule.mem_bot] at h5
    rw [ZeroMemClass.coe_eq_zero.mp h4, map_zero] at ht
    exact two_ne_zero ht.symm
  -- take a maximal one
  obtain ⟨α, hα, hmax⟩ := Set.exists_max_image W m hWfin ⟨α₀, hα₀⟩
  have hpos : 0 < m α := by
    have h2 : m α₀ ≠ 0 := fun h0 => hα₀t (by rw [hm α₀ hα₀, h0, Int.cast_zero])
    have h3 : m (-α₀) = -m α₀ := by
      have h4 := hm (-α₀) (hWneg α₀ hα₀)
      rw [LinearMap.neg_apply, hm α₀ hα₀, ← Int.cast_neg] at h4
      exact (Int.cast_injective h4).symm
    rcases lt_or_gt_of_ne h2 with h5 | h5
    · have h6 := hmax _ (hWneg α₀ hα₀)
      lia
    · exact lt_of_lt_of_le h5 (hmax α₀ hα₀)
  have hnot : β + α ∉ W := fun h2 => by
    have h3 := hm _ h2
    rw [LinearMap.add_apply, ht, hm α hα] at h3
    have h4 : m (β + α) = 2 + m α := by exact_mod_cast h3.symm
    have h5 := hmax _ h2
    lia
  refine ⟨α, f, t, he, heβ, hf, hfβ, hef, ht, hα, fun h0 => ?_, fun x hx hxα => ?_,
    fun y hy hyα => ?_⟩
  · rw [hm α hα] at h0
    exact hpos.ne' (by exact_mod_cast h0)
  · by_contra hne
    exact hnot ⟨_, by simpa using g.bracket_mem 0 1 e x he hx,
      g.bracket_mem_weightSpace hT.le_part_zero heβ hxα, hne⟩
  · by_contra hne
    have h2 : -β + -α ∈ W := ⟨_, by simpa using g.bracket_mem 0 1 f y hf hy,
      g.bracket_mem_weightSpace hT.le_part_zero hfβ hyα, hne⟩
    have h3 := hWneg _ h2
    rw [neg_add, neg_neg, neg_neg] at h3
    exact hnot h3

end ComparisonTheorems.BasicClassical
