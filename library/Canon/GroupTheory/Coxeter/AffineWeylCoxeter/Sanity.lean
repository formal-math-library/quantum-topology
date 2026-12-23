import Canon.GroupTheory.Coxeter.AffineWeylCoxeter
import Canon.GroupTheory.Coxeter.Bruhat
import Canon.GroupTheory.Coxeter.Bruhat.Widening.FurtherChecks
import Canon.Lemmas.RootSystem.AffineWeylRankOne
import Canon.Lemmas.RootSystem.AffineWeylRankTwo
import Canon.Lemmas.RootSystem.HighestRootUnique

/-!
# Tests for the Coxeter system of the affine Weyl group

The highest root of the definition is unique, every element of `Ŝ` is a simple reflection, `Ŝ`
generates the affine Weyl group, and two Coxeter systems of the affine Weyl group for one base
have the same simple reflections and the same length function.

For the root system of type `A₁` in the line, with the roots `±1` and the coroots `±2`, the affine
Weyl group consists of the maps `x ↦ ±x + 2k`. With the reflections `x ↦ -x` and `x ↦ 2 - x`, in
the end points of the alcove `(0, 1)`, it is the Coxeter system of the base `{α}`; with the
reflections `x ↦ -x` and `x ↦ -2 - x` it is the Coxeter system of the base `{-α}` and not of the
base `{α}`. The translation `x ↦ x + 2` has length `2`.

For the root system of type `B₂` in the plane, with simple roots `α₁` (long) and `α₂` (short), the
highest root is the long root `γ = α₁ + 2 α₂`, which is not simple and is not the highest short
root `α₁ + α₂`. A Coxeter system on the affine Weyl group is the Coxeter system of the affine Weyl
group exactly when its simple reflections are `s_{α₁,0}`, `s_{α₂,0}` and `s_{γ,1}`; these are
computed in coordinates, the products of two of them have the orders `4`, `4` and `2` of the
diagram of type `C̃₂`, and the reflections `s_{α₁,1}`, `s_{α₂,1}` and `s_{α₁+α₂,1}` are not simple.

The definition is the alcove Coxeter system `RootPairing.IsAlcoveCoxeterSystem` with the highest
root no longer a parameter.
-/

namespace RootPairing

section General

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [Finite ι] [CharZero R] [P.IsReduced] [P.IsIrreducible]
  {b : P.Base} {B B' : Type*} {C : CoxeterMatrix B} {C' : CoxeterMatrix B'}
  {cs : CoxeterSystem C P.flip.affineWeylGroup} {cs' : CoxeterSystem C' P.flip.affineWeylGroup}

/-- The highest root of the Coxeter system of the affine Weyl group is unique. -/
theorem Base.IsAffineWeylCoxeterSystem.existsUnique_highestRoot
    (h : b.IsAffineWeylCoxeterSystem cs) :
    ∃! γ, ∀ j, P.root γ - P.root j ∈ AddSubmonoid.closure (P.root '' b.support) := by
  obtain ⟨γ, hγ, -⟩ := h
  exact ⟨γ, hγ, fun γ' hγ' => b.eq_of_forall_root_sub_mem_closure hγ' hγ⟩

/-- The reflection `s_{α,0}` in a simple root `α` of the base is a simple reflection of the
Coxeter system of the affine Weyl group. -/
theorem Base.IsAffineWeylCoxeterSystem.exists_simple_eq (h : b.IsAffineWeylCoxeterSystem cs)
    {i : ι} (hi : i ∈ b.support) :
    ∃ s, (cs.simple s : N ≃ᵃ[R] N) = P.flip.affineReflection i 0 := by
  obtain ⟨γ, -, hS⟩ := h
  have : P.flip.affineReflection i 0 ∈ Set.range fun s => (cs.simple s : N ≃ᵃ[R] N) := by
    rw [hS]
    exact Or.inl ⟨i, hi, rfl⟩
  exact this

/-- The set `Ŝ` of the reflections `s_{α,0}` in the simple roots and of the reflection `s_{γ,1}`
in the highest root generates the affine Weyl group. -/
theorem Base.IsAffineWeylCoxeterSystem.exists_closure_eq (h : b.IsAffineWeylCoxeterSystem cs) :
    ∃ γ, (∀ j, P.root γ - P.root j ∈ AddSubmonoid.closure (P.root '' b.support)) ∧
      Subgroup.closure ((fun i => P.flip.affineReflection i 0) '' b.support ∪
        {P.flip.affineReflection γ 1}) = P.flip.affineWeylGroup := by
  obtain ⟨γ, hγ, hS⟩ := h
  refine ⟨γ, hγ, ?_⟩
  rw [← hS]
  have h1 : Set.range (fun s => (cs.simple s : N ≃ᵃ[R] N)) =
      P.flip.affineWeylGroup.subtype '' Set.range cs.simple := by
    rw [← Set.range_comp]
    rfl
  rw [h1, ← MonoidHom.map_closure, cs.subgroup_closure_range_simple, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]

/-- Two Coxeter systems of the affine Weyl group for one base have the same simple reflections:
the Coxeter system is determined by the base up to the labelling of the simple reflections. -/
theorem Base.IsAffineWeylCoxeterSystem.range_simple_eq (h : b.IsAffineWeylCoxeterSystem cs)
    (h' : b.IsAffineWeylCoxeterSystem cs') : Set.range cs.simple = Set.range cs'.simple := by
  obtain ⟨γ, hγ, hS⟩ := h
  obtain ⟨γ', hγ', hS'⟩ := h'
  obtain rfl : γ = γ' := b.eq_of_forall_root_sub_mem_closure hγ hγ'
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨s, rfl⟩
    have hs : (cs.simple s : N ≃ᵃ[R] N) ∈ Set.range fun s' => (cs'.simple s' : N ≃ᵃ[R] N) := by
      rw [hS', ← hS]
      exact ⟨s, rfl⟩
    obtain ⟨s', hs'⟩ := hs
    exact ⟨s', Subtype.ext hs'⟩
  · rintro _ ⟨s, rfl⟩
    have hs : (cs'.simple s : N ≃ᵃ[R] N) ∈ Set.range fun s' => (cs.simple s' : N ≃ᵃ[R] N) := by
      rw [hS, ← hS']
      exact ⟨s, rfl⟩
    obtain ⟨s', hs'⟩ := hs
    exact ⟨s', Subtype.ext hs'⟩

/-- Two Coxeter systems of the affine Weyl group for one base have the same length function. -/
theorem Base.IsAffineWeylCoxeterSystem.length_eq (h : b.IsAffineWeylCoxeterSystem cs)
    (h' : b.IsAffineWeylCoxeterSystem cs') (w : P.flip.affineWeylGroup) :
    cs.length w = cs'.length w :=
  le_antisymm
    (CoxeterSystem.length_le_of_range_simple_subset cs' cs (h.range_simple_eq h').ge w)
    (CoxeterSystem.length_le_of_range_simple_subset cs cs' (h.range_simple_eq h').le w)

/-- A Coxeter system on the affine Weyl group is the Coxeter system of the affine Weyl group for
a base exactly when it is an alcove Coxeter system for the base and some root. -/
theorem Base.isAffineWeylCoxeterSystem_iff_exists_isAlcoveCoxeterSystem :
    b.IsAffineWeylCoxeterSystem cs ↔ ∃ γ, P.IsAlcoveCoxeterSystem b γ cs :=
  Iff.rfl

end General

section RankOne

open AffineWeylRankOne

/-- The affine Weyl group of the root system of type `A₁` in the line, with the reflections
`x ↦ -x` and `x ↦ 2 - x`, of infinite dihedral type, is the Coxeter system of the affine Weyl
group for the base `{α}`. -/
theorem Base.isAffineWeylCoxeterSystem_rankOne : a1Base.IsAffineWeylCoxeterSystem coxeterSystem :=
  ⟨1, root_one_sub_mem, range_coxeterSystem_simple⟩

/-- With the reflections `x ↦ -x` and `x ↦ -2 - x` as simple reflections, the affine Weyl group
of the root system of type `A₁` in the line is not the Coxeter system of the affine Weyl group
for the base `{α}`: the reflection `s_{α,1}`, which is `x ↦ 2 - x`, is not simple. -/
theorem Base.not_isAffineWeylCoxeterSystem_rankOne_conj :
    ¬ a1Base.IsAffineWeylCoxeterSystem conjSystem := by
  rintro ⟨γ, hγ, hS⟩
  obtain rfl : γ = 1 := a1Base.eq_of_forall_root_sub_mem_closure hγ root_one_sub_mem
  exact affineReflection_one_one_notMem_range_conjSystem (by rw [hS]; exact Or.inr rfl)

/-- With the reflections `x ↦ -x` and `x ↦ -2 - x` as simple reflections, the affine Weyl group
of the root system of type `A₁` in the line is the Coxeter system of the affine Weyl group for the
opposite base `{-α}`, whose highest root is `-α`. -/
theorem Base.isAffineWeylCoxeterSystem_rankOne_neg :
    a1BaseNeg.IsAffineWeylCoxeterSystem conjSystem :=
  ⟨-1, root_neg_one_sub_mem, range_conjSystem_simple_neg⟩

/-- For the root system of type `A₁` in the line the simple reflections of the Coxeter system of
the affine Weyl group are `x ↦ -x` and `x ↦ 2 - x`, the reflections in the end points of the
alcove `(0, 1)`. -/
theorem Base.IsAffineWeylCoxeterSystem.rankOne_simple_apply {B : Type*} {C : CoxeterMatrix B}
    {cs : CoxeterSystem C a1.flip.affineWeylGroup} (h : a1Base.IsAffineWeylCoxeterSystem cs)
    (s : B) :
    (∀ x : ℝ, (cs.simple s : ℝ ≃ᵃ[ℝ] ℝ) x = -x) ∨
      ∀ x : ℝ, (cs.simple s : ℝ ≃ᵃ[ℝ] ℝ) x = 2 - x := by
  obtain ⟨γ, hγ, hS⟩ := h
  obtain rfl : γ = 1 := a1Base.eq_of_forall_root_sub_mem_closure hγ root_one_sub_mem
  have hs : (cs.simple s : ℝ ≃ᵃ[ℝ] ℝ) ∈ (fun u => a1.flip.affineReflection u 0) '' a1Base.support ∪
      {a1.flip.affineReflection 1 1} := by
    rw [← hS]
    exact ⟨s, rfl⟩
  rcases hs with ⟨u, -, hu⟩ | hs
  · refine Or.inl fun x => ?_
    rw [← hu]
    show a1.flip.affineReflection u 0 x = -x
    rw [flip_affineReflection_apply]
    simp
  · refine Or.inr fun x => ?_
    rw [Set.mem_singleton_iff.mp hs, flip_affineReflection_apply]
    simp

/-- For the root system of type `A₁` in the line the translation `x ↦ x + 2` by the coroot has
length `2` in the Coxeter system of the affine Weyl group: it is the product of the two simple
reflections, and it is neither the identity nor a simple reflection. -/
theorem Base.IsAffineWeylCoxeterSystem.rankOne_length_translation {B : Type*}
    {C : CoxeterMatrix B} {cs : CoxeterSystem C a1.flip.affineWeylGroup}
    (h : a1Base.IsAffineWeylCoxeterSystem cs) (w : a1.flip.affineWeylGroup)
    (hw : ∀ x : ℝ, (w : ℝ ≃ᵃ[ℝ] ℝ) x = x + 2) : cs.length w = 2 := by
  have hsimple := h.rankOne_simple_apply
  obtain ⟨γ, hγ, hS⟩ := h
  obtain rfl : γ = 1 := a1Base.eq_of_forall_root_sub_mem_closure hγ root_one_sub_mem
  obtain ⟨a, ha⟩ : ∃ a, (cs.simple a : ℝ ≃ᵃ[ℝ] ℝ) = a1.flip.affineReflection 1 1 := by
    have : a1.flip.affineReflection 1 1 ∈ Set.range fun s => (cs.simple s : ℝ ≃ᵃ[ℝ] ℝ) := by
      rw [hS]
      exact Or.inr rfl
    exact this
  obtain ⟨c, hc⟩ : ∃ c, (cs.simple c : ℝ ≃ᵃ[ℝ] ℝ) = a1.flip.affineReflection 1 0 := by
    have : a1.flip.affineReflection 1 0 ∈ Set.range fun s => (cs.simple s : ℝ ≃ᵃ[ℝ] ℝ) := by
      rw [hS]
      exact Or.inl ⟨1, Finset.mem_singleton_self 1, rfl⟩
    exact this
  have hw' : w = cs.simple a * cs.simple c := Subtype.ext (AffineEquiv.ext fun x => by
    rw [Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, ha, hc, hw,
      flip_affineReflection_apply, flip_affineReflection_apply]
    push_cast
    ring)
  have hle : cs.length w ≤ 2 := by
    rw [hw']
    exact (cs.length_mul_le _ _).trans (by rw [cs.length_simple, cs.length_simple])
  have h0 : cs.length w ≠ 0 := fun h0 => by
    have h2 := hw 0
    rw [cs.length_eq_zero_iff.mp h0] at h2
    norm_num at h2
  have hne : cs.length w ≠ 1 := fun hne => by
    obtain ⟨s, rfl⟩ := cs.length_eq_one_iff.mp hne
    rcases hsimple s with hx | hx
    · have := hw 0
      rw [hx] at this
      norm_num at this
    · have := hw 1
      rw [hx] at this
      norm_num at this
  omega

end RankOne

section RankTwo

open RationalRootPairing AffineWeylRankTwo

variable {B : Type*} {C : CoxeterMatrix B} {cs : CoxeterSystem C b2.flip.affineWeylGroup}

/-- For the root system of type `B₂`, with simple roots `α₁` (long) and `α₂` (short), a Coxeter
system on the affine Weyl group is the Coxeter system of the affine Weyl group exactly when its
simple reflections are `s_{α₁,0}`, `s_{α₂,0}` and `s_{γ,1}` for the long root `γ = α₁ + 2 α₂`:
the highest root is not a simple root and is not the highest short root `α₁ + α₂`. -/
theorem Base.isAffineWeylCoxeterSystem_rankTwo_iff :
    b2Base.IsAffineWeylCoxeterSystem cs ↔
      Set.range (fun s => (cs.simple s : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ))) =
        {b2.flip.affineReflection 0 0, b2.flip.affineReflection 1 0,
          b2.flip.affineReflection 3 1} := by
  constructor
  · rintro ⟨γ, hγ, hS⟩
    obtain rfl : γ = 3 := b2Base.eq_of_forall_root_sub_mem_closure hγ root_three_sub_mem
    rw [hS, image_support_union_eq]
  · intro h
    exact ⟨3, root_three_sub_mem, by rw [h, image_support_union_eq]⟩

/-- The root system of type `B₂` in coordinates: the simple roots are `α₁ = (1, 0)` and
`α₂ = (0, 1)`, with the coroots `(2, -1)` and `(-2, 2)`, and the long root `γ = α₁ + 2 α₂` has the
coroot `(0, 1)`. In the Coxeter system of the affine Weyl group the reflection
`x ↦ x - (⟨γ, x⟩ - 1) γ^∨` in the highest root `γ` is simple. -/
theorem Base.IsAffineWeylCoxeterSystem.rankTwo_highestRoot
    (h : b2Base.IsAffineWeylCoxeterSystem cs) :
    (b2Base.support = {0, 1} ∧ b2.root 0 = ![1, 0] ∧ b2.root 1 = ![0, 1] ∧
      b2.root 3 = ![1, 2] ∧ b2.coroot 0 = ![2, -1] ∧ b2.coroot 1 = ![-2, 2] ∧
      b2.coroot 3 = ![0, 1]) ∧
    ∃ s : B, ∀ x : Fin 2 → ℚ,
      (cs.simple s : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ)) x = x - (x 0 + 2 * x 1 - 1) • ![0, 1] := by
  have hS := Base.isAffineWeylCoxeterSystem_rankTwo_iff.mp h
  obtain ⟨h1, h2, h3, -, h5, h6, h7, -, h9⟩ := b2_values
  obtain ⟨c, hc⟩ : b2.flip.affineReflection 3 1 ∈
      Set.range fun s => (cs.simple s : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ)) := by
    rw [hS]
    exact Or.inr (Or.inr rfl)
  exact ⟨⟨h1, h2, h3, h5, h6, h7, h9⟩, c, fun x =>
    (DFunLike.congr_fun hc x).trans (flip_affineReflection_three_one_eq_sub x)⟩

/-- The root system of type `B₂` in coordinates: the simple roots are `α₁ = (1, 0)` and
`α₂ = (0, 1)`, with the coroots `(2, -1)` and `(-2, 2)`, and the short root `β = α₁ + α₂` has the
coroot `(2, 0)`. In the Coxeter system of the affine Weyl group the reflection
`x ↦ x - (⟨β, x⟩ - 1) β^∨` in the highest short root `β` is not simple. -/
theorem Base.IsAffineWeylCoxeterSystem.rankTwo_highestShortRoot
    (h : b2Base.IsAffineWeylCoxeterSystem cs) :
    (b2Base.support = {0, 1} ∧ b2.root 0 = ![1, 0] ∧ b2.root 1 = ![0, 1] ∧
      b2.root 2 = ![1, 1] ∧ b2.coroot 0 = ![2, -1] ∧ b2.coroot 1 = ![-2, 2] ∧
      b2.coroot 2 = ![2, 0]) ∧
    ∀ s : B, ¬ ∀ x : Fin 2 → ℚ,
      (cs.simple s : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ)) x = x - (x 0 + x 1 - 1) • ![2, 0] := by
  have hS := Base.isAffineWeylCoxeterSystem_rankTwo_iff.mp h
  obtain ⟨h1, h2, h3, h4, -, h6, h7, h8, -⟩ := b2_values
  refine ⟨⟨h1, h2, h3, h4, h6, h7, h8⟩, fun s hs => ?_⟩
  refine flip_affineReflection_one_notMem (i := 2) (Or.inr (Or.inr rfl)) ?_
  rw [← hS]
  exact ⟨s, AffineEquiv.ext fun x => by rw [hs, flip_affineReflection_two_one_eq_sub]⟩

/-- For the root system of type `B₂` the reflections `s_{α₁,1}` and `s_{α₂,1}` in the simple
roots and the reflection `s_{β,1}` in the highest short root `β = α₁ + α₂` (the roots of the
indices `0`, `1` and `2`) are not simple reflections of the Coxeter system of the affine Weyl
group. -/
theorem Base.IsAffineWeylCoxeterSystem.rankTwo_simple_ne
    (h : b2Base.IsAffineWeylCoxeterSystem cs) {i : Fin 8} (hi : i = 0 ∨ i = 1 ∨ i = 2) (s : B) :
    (cs.simple s : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ)) ≠ b2.flip.affineReflection i 1 := by
  intro hs
  refine flip_affineReflection_one_notMem hi ?_
  rw [← Base.isAffineWeylCoxeterSystem_rankTwo_iff.mp h, ← hs]
  exact ⟨s, rfl⟩

/-- For the root system of type `B₂`, in the coordinates dual to the simple roots, the simple
reflections of the Coxeter system of the affine Weyl group are the three maps
`(x₀, x₁) ↦ (-x₀, x₀ + x₁)`, `(x₀, x₁) ↦ (x₀ + 2 x₁, -x₁)` and `(x₀, x₁) ↦ (x₀, 1 - x₀ - x₁)`,
the reflections in the walls `x₀ = 0`, `x₁ = 0` and `x₀ + 2 x₁ = 1` of an alcove. -/
theorem Base.IsAffineWeylCoxeterSystem.rankTwo_simple_apply
    (h : b2Base.IsAffineWeylCoxeterSystem cs) (s : B) :
    (∀ x : Fin 2 → ℚ, (cs.simple s : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ)) x = ![-x 0, x 0 + x 1]) ∨
      (∀ x : Fin 2 → ℚ,
        (cs.simple s : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ)) x = ![x 0 + 2 * x 1, -x 1]) ∨
      ∀ x : Fin 2 → ℚ, (cs.simple s : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ)) x = ![x 0, 1 - x 0 - x 1] := by
  have hs : (cs.simple s : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ)) ∈
      ({b2.flip.affineReflection 0 0, b2.flip.affineReflection 1 0,
        b2.flip.affineReflection 3 1} : Set ((Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ))) := by
    rw [← Base.isAffineWeylCoxeterSystem_rankTwo_iff.mp h]
    exact ⟨s, rfl⟩
  rcases hs with hs | hs | hs
  · exact Or.inl fun x => by rw [hs, flip_affineReflection_zero_zero]
  · exact Or.inr (Or.inl fun x => by rw [hs, flip_affineReflection_one_zero])
  · exact Or.inr (Or.inr fun x => by rw [Set.mem_singleton_iff.mp hs,
      flip_affineReflection_three_one])

/-- For the root system of type `B₂` the Coxeter system of the affine Weyl group has the diagram
of type `C̃₂`: for its simple reflections `a = s_{α₁,0}`, `b = s_{α₂,0}` and `c = s_{γ,1}` the
products `ab` and `bc` have order `4` and the product `ac` has order `2`. -/
theorem Base.IsAffineWeylCoxeterSystem.rankTwo_orderOf
    (h : b2Base.IsAffineWeylCoxeterSystem cs) :
    ∃ a b c : B,
      (cs.simple a : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ)) = b2.flip.affineReflection 0 0 ∧
      (cs.simple b : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ)) = b2.flip.affineReflection 1 0 ∧
      (cs.simple c : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ)) = b2.flip.affineReflection 3 1 ∧
      orderOf (cs.simple a * cs.simple b) = 4 ∧ orderOf (cs.simple b * cs.simple c) = 4 ∧
      orderOf (cs.simple a * cs.simple c) = 2 := by
  have hS := Base.isAffineWeylCoxeterSystem_rankTwo_iff.mp h
  obtain ⟨a, ha⟩ : b2.flip.affineReflection 0 0 ∈
      Set.range fun s => (cs.simple s : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ)) := by
    rw [hS]
    exact Or.inl rfl
  obtain ⟨b, hb⟩ : b2.flip.affineReflection 1 0 ∈
      Set.range fun s => (cs.simple s : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ)) := by
    rw [hS]
    exact Or.inr (Or.inl rfl)
  obtain ⟨c, hc⟩ : b2.flip.affineReflection 3 1 ∈
      Set.range fun s => (cs.simple s : (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ)) := by
    rw [hS]
    exact Or.inr (Or.inr rfl)
  refine ⟨a, b, c, ha, hb, hc, ?_, ?_, ?_⟩
  · rw [← Subgroup.orderOf_coe, Subgroup.coe_mul]
    exact (congrArg orderOf (congrArg₂ (· * ·) ha hb)).trans orderOf_zero_mul_one
  · rw [← Subgroup.orderOf_coe, Subgroup.coe_mul]
    exact (congrArg orderOf (congrArg₂ (· * ·) hb hc)).trans orderOf_one_mul_three
  · rw [← Subgroup.orderOf_coe, Subgroup.coe_mul]
    exact (congrArg orderOf (congrArg₂ (· * ·) ha hc)).trans orderOf_zero_mul_three

end RankTwo

end RootPairing
