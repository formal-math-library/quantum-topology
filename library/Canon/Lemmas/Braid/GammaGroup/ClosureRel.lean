/-
Knots that are closures of two braids differing by a pure braid deep in the lower central series.
-/
import Canon.Lemmas.Braid.PureStabilisation
import Canon.Lemmas.Braid.SkeinUniqueness
import Canon.Lemmas.Vassiliev.Fundamental.BraidValue
import Mathlib.GroupTheory.Nilpotent

/-!
# The relation `R_n` between closures of braids

Two knots are related by `Braid.ClosureGammaRel n` when they are closures of braids `b` and
`p * b` on the same number of strands, where `p` is a pure braid in the term `γ_n` of the lower
central series of the pure braid group. This file proves that the relation is an equivalence
relation that contains isotopy.

Reflexivity is Alexander's theorem and symmetry is immediate. For transitivity let `N(β)` be the
set of the closures of the braids `g * β` with `g` in `γ_n` (`Braid.IsGammaClosure`). It does
not change under conjugation of `β` and it grows under stabilisation, but it may shrink under
destabilisation, so Markov's theorem is not enough as it stands. A *growth step*
(`Braid.GrowthStep`) is a conjugation, or a conjugation followed by a stabilisation and a
conjugation. Growth steps have the diamond property (`Braid.GrowthStep.diamond`), by an
identity between braids on two more strands (`Braid.growth_diamond_identity`), hence Markov
equivalent braids grow to a common braid (`Braid.MarkovEquiv.join_growthStep`), and `N` is
monotone along growth steps (`Braid.GrowthStep.isGammaClosure`).

## Main definitions and statements

* `Braid.ClosureGammaRel n`: the relation `R_n` between knots in `ℝ³`.
* `Braid.ClosureGammaRel.of_isotopic`: isotopic knots are related.
* `Braid.ClosureGammaRel.equivalence`: `R_n` is an equivalence relation.
-/

open scoped Manifold

namespace Braid

open BraidGroup

/-- The relation `R_n` between knots: they are closures of two braids `b` and `p * b` on the same
number of strands, where `p` lies in the term `γ_n` of the lower central series of the pure braid
group (numbered from 1, so it is Mathlib's term `n - 1`). -/
def ClosureGammaRel (n : ℕ)
    (K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∃ (N : ℕ) (b p : BraidGroup N), p ∈ (PureBraidGroup N).lowerCentralSeries (n - 1) ∧
    IsClosure b K₁ ∧ IsClosure (p * b) K₂

/-! ### The lower central series of the pure braid groups -/

/-- Adding a strand to a pure braid in a term of the lower central series of the pure braid group
gives a braid in the same term. -/
theorem BraidGroup.inclSucc_mem_lowerCentralSeries {n d : ℕ} {g : BraidGroup n}
    (hg : g ∈ (PureBraidGroup n).lowerCentralSeries d) :
    inclSucc n g ∈ (PureBraidGroup (n + 1)).lowerCentralSeries d := by
  have h1 : (PureBraidGroup n).map (inclSucc n) ≤ PureBraidGroup (n + 1) := by
    rintro _ ⟨x, hx, rfl⟩
    exact PureBraidGroup.inclSucc_mem hx
  have h2 := Subgroup.lowerCentralSeries_mono d h1
  simp only [← Subgroup.map_lowerCentralSeries] at h2
  exact h2 (Subgroup.mem_map_of_mem _ hg)

/-! ### The identity behind the diamond property -/

/-- Conjugating a generator or its inverse by its neighbour, from the braid relation. -/
private theorem inv_mul_ite_mul_of_braid {G : Type*} [Group G] {S t : G}
    (h : S * t * S = t * S * t) (e : Bool) :
    t⁻¹ * (if e then S else S⁻¹) * t = S * (if e then t else t⁻¹) * S⁻¹ := by
  have h1 : t⁻¹ * S * t = S * t * S⁻¹ :=
    calc t⁻¹ * S * t = t⁻¹ * (S * t * S) * S⁻¹ := by group
      _ = t⁻¹ * (t * S * t) * S⁻¹ := by rw [h]
      _ = S * t * S⁻¹ := by group
  cases e
  · have h2 := congrArg (·⁻¹) h1
    simpa [mul_assoc] using h2
  · simpa using h1

/-- The second consequence of the braid relation used in the diamond property. -/
private theorem inv_mul_inv_mul_ite_mul_mul_of_braid {G : Type*} [Group G] {S t : G}
    (h : S * t * S = t * S * t) (e : Bool) :
    t⁻¹ * S⁻¹ * (if e then t else t⁻¹) * S * t = if e then S else S⁻¹ := by
  have h1 : t⁻¹ * S⁻¹ * t * S * t = S :=
    calc t⁻¹ * S⁻¹ * t * S * t = t⁻¹ * S⁻¹ * (t * S * t) := by group
      _ = t⁻¹ * S⁻¹ * (S * t * S) := by rw [h]
      _ = S := by group
  cases e
  · have h2 := congrArg (·⁻¹) h1
    simpa [mul_assoc] using h2
  · simpa using h1

/-- **The identity behind the diamond property of growth steps.** In a group let `t` commute
with `A` and `B`, and let `s₁`, `t₁`, `t₂`, `s₂` be such that `t⁻¹ s₁ t = S t₁ S⁻¹` and
`t⁻¹ S⁻¹ t₂ S t = s₂`. Then `B s₁ · (S A)⁻¹ t₂ (S A)` is a conjugate of
`A B A⁻¹ s₂ · c⁻¹ t₁ c` with `c = S⁻¹ A⁻¹ s₂`. For braids `A`, `B` on `l` strands read on
`l + 2` strands, `S` and `t` the last two generators and `s₁`, `t₁` and `s₂`, `t₂` powers
`S^ε`, `t^ε` and `S^ε'`, `t^ε'` with exponents `±1`, the first braid is a stabilisation of
`B S^ε` up to conjugation and the second one is a stabilisation of `A B A⁻¹ S^ε'` up to
conjugation. -/
theorem growth_diamond_identity {G : Type*} [Group G] {S t A B s₁ t₁ t₂ s₂ : G}
    (hA : Commute t A) (hB : Commute t B) (h1 : t⁻¹ * s₁ * t = S * t₁ * S⁻¹)
    (h2 : t⁻¹ * S⁻¹ * t₂ * S * t = s₂) :
    B * s₁ * ((S * A)⁻¹ * t₂ * (S * A)) =
      (A⁻¹ * t) * (A * B * A⁻¹ * s₂ * ((S⁻¹ * A⁻¹ * s₂)⁻¹ * t₁ * (S⁻¹ * A⁻¹ * s₂))) *
        (A⁻¹ * t)⁻¹ := by
  have hAB : t⁻¹ * (A * B) * t = A * B := (hA.mul_right hB).inv_mul_cancel
  have hAi : t⁻¹ * A⁻¹ * t = A⁻¹ := hA.inv_right.inv_mul_cancel
  have key : t⁻¹ * A * (B * s₁ * ((S * A)⁻¹ * t₂ * (S * A))) * A⁻¹ * t =
      A * B * A⁻¹ * s₂ * ((S⁻¹ * A⁻¹ * s₂)⁻¹ * t₁ * (S⁻¹ * A⁻¹ * s₂)) :=
    calc t⁻¹ * A * (B * s₁ * ((S * A)⁻¹ * t₂ * (S * A))) * A⁻¹ * t
        = (t⁻¹ * (A * B) * t) * (t⁻¹ * s₁ * t) * (t⁻¹ * A⁻¹ * t) *
            (t⁻¹ * S⁻¹ * t₂ * S * t) := by group
      _ = A * B * (S * t₁ * S⁻¹) * A⁻¹ * s₂ := by rw [hAB, h1, hAi, h2]
      _ = A * B * A⁻¹ * s₂ * ((S⁻¹ * A⁻¹ * s₂)⁻¹ * t₁ * (S⁻¹ * A⁻¹ * s₂)) := by group
  rw [← key]
  group

/-! ### Growth steps -/

/-- A **growth step** between braids with any numbers of strands: a conjugation, or a conjugation
followed by a stabilisation (one more strand, and the last generator or its inverse) and a
conjugation. -/
inductive GrowthStep : (Σ n, BraidGroup n) → (Σ n, BraidGroup n) → Prop
  | conj {n : ℕ} (a b : BraidGroup n) : GrowthStep ⟨n, b⟩ ⟨n, a * b * a⁻¹⟩
  | stab {n : ℕ} (e : Bool) (u : BraidGroup (n + 2)) (v b : BraidGroup (n + 1)) :
      GrowthStep ⟨n + 1, b⟩ ⟨n + 2, u * (inclSucc (n + 1) (v * b * v⁻¹) *
        (if e then σ (n := n + 2) (Fin.last n) else (σ (n := n + 2) (Fin.last n))⁻¹)) * u⁻¹⟩

/-- A growth step with a stabilisation, with the braid that is reached given up to equality. -/
theorem GrowthStep.stab_of_eq {n : ℕ} (e : Bool) (u : BraidGroup (n + 2))
    (v b : BraidGroup (n + 1)) {c : BraidGroup (n + 2)}
    (hc : u * (inclSucc (n + 1) (v * b * v⁻¹) *
      (if e then σ (n := n + 2) (Fin.last n) else (σ (n := n + 2) (Fin.last n))⁻¹)) * u⁻¹ = c) :
    GrowthStep ⟨n + 1, b⟩ ⟨n + 2, c⟩ :=
  hc ▸ GrowthStep.stab e u v b

/-- A conjugation, with the braid that is reached given up to equality. -/
theorem GrowthStep.conj_of_eq {n : ℕ} (a b : BraidGroup n) {c : BraidGroup n}
    (hc : a * b * a⁻¹ = c) : GrowthStep ⟨n, b⟩ ⟨n, c⟩ :=
  hc ▸ GrowthStep.conj a b

/-- A growth step after a conjugation is a growth step. -/
theorem GrowthStep.of_conj {n : ℕ} (a b : BraidGroup n) {z : Σ n, BraidGroup n}
    (h : GrowthStep ⟨n, b⟩ z) : GrowthStep ⟨n, a * b * a⁻¹⟩ z := by
  cases h with
  | conj a' _ => exact GrowthStep.conj_of_eq (a' * a⁻¹) _ (by group)
  | stab e u v _ =>
    refine GrowthStep.stab_of_eq e u (v * a⁻¹) _ ?_
    have hconj : ∀ c, v * a⁻¹ * (a * c * a⁻¹) * (v * a⁻¹)⁻¹ = v * c * v⁻¹ := fun c => by group
    rw [hconj]

/-- The image of a power `±1` under the map that adds a strand. -/
private theorem inclSucc_ite (n : ℕ) (e : Bool) (g : BraidGroup n) :
    inclSucc n (if e then g else g⁻¹) = if e then inclSucc n g else (inclSucc n g)⁻¹ := by
  cases e <;> simp

/-- **The diamond property of growth steps**: two braids reached from one braid by growth steps
grow, in at most one step each, to one braid. -/
theorem GrowthStep.diamond {x y z : Σ n, BraidGroup n} (hy : GrowthStep x y)
    (hz : GrowthStep x z) :
    ∃ d, Relation.ReflGen GrowthStep y d ∧ Relation.ReflTransGen GrowthStep z d := by
  cases hy with
  | conj a b =>
    exact ⟨z, Relation.ReflGen.single (hz.of_conj a), Relation.ReflTransGen.refl⟩
  | @stab m e u v b =>
    cases hz with
    | conj a _ =>
      exact ⟨_, Relation.ReflGen.refl,
        Relation.ReflTransGen.single ((GrowthStep.stab e u v b).of_conj a)⟩
    | stab e' u' v' _ =>
      -- the two last generators of the braid group on `m + 3` strands
      set s : BraidGroup (m + 2) := σ (n := m + 2) (Fin.last m) with hs
      set t : BraidGroup (m + 3) := σ (n := m + 3) (Fin.last (m + 1)) with ht
      set S : BraidGroup (m + 3) := inclSucc (m + 2) s with hS
      have hSσ : S = σ (n := m + 3) (Fin.last m).castSucc := inclSucc_σ_castSucc (m + 1) _
      have hbr : S * t * S = t * S * t := by
        rw [hSσ, ht]
        exact σ_braid (by simp)
      -- the braids on `m + 1` strands, read on `m + 3` strands
      set β : BraidGroup (m + 1) := v * b * v⁻¹ with hβ
      set a : BraidGroup (m + 1) := v' * v⁻¹ with ha
      set A : BraidGroup (m + 3) := inclSucc (m + 2) (inclSucc (m + 1) a) with hA
      set B : BraidGroup (m + 3) := inclSucc (m + 2) (inclSucc (m + 1) β) with hB
      have hβ' : v' * b * v'⁻¹ = a * β * a⁻¹ := by rw [ha, hβ]; group
      have hcA : Commute t A := commute_σ_last_inclSucc_inclSucc (m + 1) a
      have hcB : Commute t B := commute_σ_last_inclSucc_inclSucc (m + 1) β
      have key := growth_diamond_identity hcA hcB (inv_mul_ite_mul_of_braid hbr e)
        (inv_mul_inv_mul_ite_mul_mul_of_braid hbr e')
      refine ⟨⟨m + 3, B * (if e then S else S⁻¹) *
        ((S * A)⁻¹ * (if e' then t else t⁻¹) * (S * A))⟩, Relation.ReflGen.single ?_,
        Relation.ReflTransGen.single ?_⟩
      · refine GrowthStep.stab_of_eq e' (S * A)⁻¹ (s * inclSucc (m + 1) a * u⁻¹) _ ?_
        simp only [map_mul, map_inv, inclSucc_ite, ← hS, ← hA, ← hB, ← ht]
        group
      · rw [key]
        refine GrowthStep.stab_of_eq e
          (A⁻¹ * t * (S⁻¹ * A⁻¹ * (if e' then S else S⁻¹))⁻¹)
          (s⁻¹ * (inclSucc (m + 1) a)⁻¹ * (if e' then s else s⁻¹) * u'⁻¹) _ ?_
        rw [hβ']
        simp only [map_mul, map_inv, inclSucc_ite, ← hS, ← hA, ← hB, ← ht]
        group

/-- Braids that grow from one braid grow to one braid. -/
theorem GrowthStep.join_equivalence :
    Equivalence (Relation.Join (Relation.ReflTransGen GrowthStep)) :=
  Relation.equivalence_join_reflTransGen fun _ _ _ hy hz => hy.diamond hz

/-- Markov equivalent braids grow to one braid. -/
theorem MarkovEquiv.join_growthStep {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y) :
    Relation.Join (Relation.ReflTransGen GrowthStep) x y := by
  have hstab : ∀ x y : Σ n, BraidGroup n, IsStabilisation x y → GrowthStep x y := by
    rintro ⟨n, b⟩ y hxy
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hxy.fst_pos; simp only at this; omega⟩
    rcases (isStabilisation_succ_iff b y).1 hxy with rfl | rfl
    · exact GrowthStep.stab_of_eq true 1 1 b (by simp)
    · exact GrowthStep.stab_of_eq false 1 1 b (by simp)
  induction h with
  | rel x y hxy =>
    rcases hxy with ⟨α, rfl⟩ | hxy | hxy
    · obtain ⟨n, b⟩ := x
      exact ⟨_, Relation.ReflTransGen.single (GrowthStep.conj_of_eq α⁻¹ b (by simp)),
        Relation.ReflTransGen.refl⟩
    · exact ⟨y, Relation.ReflTransGen.single (hstab x y hxy), Relation.ReflTransGen.refl⟩
    · exact ⟨x, Relation.ReflTransGen.refl, Relation.ReflTransGen.single (hstab y x hxy)⟩
  | refl x => exact GrowthStep.join_equivalence.refl x
  | symm x y _ ih => exact GrowthStep.join_equivalence.symm ih
  | trans x y z _ _ ih₁ ih₂ => exact GrowthStep.join_equivalence.trans ih₁ ih₂

/-! ### Closures up to the lower central series -/

/-- `IsGammaClosure d x K` says that the knot `K` is a closure of a braid `g * β`, where `β` is
the braid `x` and `g` lies in the term `d` (numbered from 0) of the lower central series of the
pure braid group. -/
def IsGammaClosure (d : ℕ) (x : Σ n, BraidGroup n)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∃ g ∈ (PureBraidGroup x.1).lowerCentralSeries d, IsClosure (g * x.2) K

/-- The closures up to the lower central series are kept by a growth step. -/
theorem GrowthStep.isGammaClosure {x y : Σ n, BraidGroup n} (h : GrowthStep x y) {d : ℕ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsGammaClosure d x K) : IsGammaClosure d y K := by
  obtain ⟨g, hg, hgK⟩ := hK
  cases h with
  | @conj n a b =>
    refine ⟨a * g * a⁻¹, Subgroup.Normal.conj_mem inferInstance g hg a, ?_⟩
    have e : a * g * a⁻¹ * (a * b * a⁻¹) = a * (g * b) * a⁻¹ := by group
    simp only
    rw [e]
    exact hgK.conj a
  | @stab n e u v b =>
    have hg' : u * inclSucc (n + 1) (v * g * v⁻¹) * u⁻¹ ∈
        (PureBraidGroup (n + 2)).lowerCentralSeries d :=
      Subgroup.Normal.conj_mem inferInstance _
        (inclSucc_mem_lowerCentralSeries (Subgroup.Normal.conj_mem inferInstance g hg v)) u
    refine ⟨_, hg', ?_⟩
    have h1 := ((hgK.conj v).stabilise (Fin.last n) rfl e).conj u
    have e1 : v * (g * b) * v⁻¹ = v * g * v⁻¹ * (v * b * v⁻¹) := by group
    rw [e1, map_mul] at h1
    simp only
    convert h1 using 1
    group

/-- The closures up to the lower central series are kept along growth steps. -/
theorem IsGammaClosure.of_reflTransGen {x y : Σ n, BraidGroup n}
    (h : Relation.ReflTransGen GrowthStep x y) {d : ℕ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsGammaClosure d x K) : IsGammaClosure d y K := by
  induction h with
  | refl => exact hK
  | tail _ hyz ih => exact hyz.isGammaClosure ih

/-! ### The equivalence relation -/

/-- Isotopic knots are related. -/
theorem ClosureGammaRel.of_isotopic (n : ℕ)
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : ClosureGammaRel n K K' := by
  obtain ⟨N, b, hb⟩ := Vassiliev.exists_isClosure_knot K
  refine ⟨N, b, 1, one_mem _, hb, ?_⟩
  rw [one_mul]
  exact hb.of_isotopic h

/-- The relation `R_n` is reflexive. -/
theorem ClosureGammaRel.refl (n : ℕ)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ClosureGammaRel n K K :=
  ClosureGammaRel.of_isotopic n (Knot.Link.IsotopicB.refl K)

/-- The relation `R_n` is symmetric. -/
theorem ClosureGammaRel.symm {n : ℕ}
    {K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : ClosureGammaRel n K₁ K₂) : ClosureGammaRel n K₂ K₁ := by
  obtain ⟨N, b, p, hp, h₁, h₂⟩ := h
  refine ⟨N, p * b, p⁻¹, inv_mem hp, h₂, ?_⟩
  rwa [inv_mul_cancel_left]

/-- The relation `R_n` is transitive: by Markov's theorem the two braids that close to the
middle knot are Markov equivalent, so they grow to one braid, and the closures up to the lower
central series are kept along the way. -/
theorem ClosureGammaRel.trans {n : ℕ}
    {K₁ K₂ K₃ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : ClosureGammaRel n K₁ K₂) (h' : ClosureGammaRel n K₂ K₃) : ClosureGammaRel n K₁ K₃ := by
  obtain ⟨N, b, p, hp, h₁, h₂⟩ := h
  obtain ⟨M, b', p', hp', h₂', h₃⟩ := h'
  have hmarkov : MarkovEquiv ⟨N, p * b⟩ ⟨M, b'⟩ :=
    markovEquiv_of_equivalent_closures (Vassiliev.one_le_of_isClosure h₂)
      (Vassiliev.one_le_of_isClosure h₂') h₂ h₂' (Knot.Link.Equivalent.refl K₂)
  obtain ⟨⟨L, c⟩, hc, hc'⟩ := hmarkov.join_growthStep
  have hK₁ : IsGammaClosure (n - 1) ⟨N, p * b⟩ K₁ :=
    ⟨p⁻¹, inv_mem hp, by rwa [inv_mul_cancel_left]⟩
  have hK₃ : IsGammaClosure (n - 1) ⟨M, b'⟩ K₃ := ⟨p', hp', h₃⟩
  obtain ⟨g₁, hg₁, hc₁⟩ := hK₁.of_reflTransGen hc
  obtain ⟨g₃, hg₃, hc₃⟩ := hK₃.of_reflTransGen hc'
  refine ⟨L, g₁ * c, g₃ * g₁⁻¹, mul_mem hg₃ (inv_mem hg₁), hc₁, ?_⟩
  have e : g₃ * g₁⁻¹ * (g₁ * c) = g₃ * c := by group
  rw [e]
  exact hc₃

/-- **`R_n` is an equivalence relation**: reflexive by Alexander's theorem, transitive by
Markov's theorem and the confluence of conjugations and stabilisations. -/
theorem ClosureGammaRel.equivalence (n : ℕ) : Equivalence (ClosureGammaRel n) :=
  ⟨ClosureGammaRel.refl n, ClosureGammaRel.symm, ClosureGammaRel.trans⟩

end Braid
