import Canon.Algebra.Homology.ChainComplex.Basic
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Canon.Aliases.CategoryG

open CategoryTheory

universe u v

namespace HomologicalComplex

/-- The `ℤ`-graded chain complex of abelian groups with `ℤ` in every degree, the
differential `X_1 → X_0` multiplication by `3`, and every other differential zero. -/
noncomputable def sanityThreeMul : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d i j := if i = 1 ∧ j = 0 then ModuleCat.ofHom ((3 : ℤ) • LinearMap.id) else 0
  shape i j h := by
    simp only [ComplexShape.down_Rel] at h
    rw [if_neg (by omega)]
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.down_Rel] at hij hjk
    by_cases h : i = 1 ∧ j = 0
    · rw [if_neg (show ¬(j = 1 ∧ k = 0) by omega), Limits.comp_zero]
    · rw [if_neg h, Limits.zero_comp]

/-- The differential `X_1 → X_0` of `sanityThreeMul` is multiplication by `3`. -/
lemma sanityThreeMul_d_one_zero :
    sanityThreeMul.d 1 0 = ModuleCat.ofHom ((3 : ℤ) • LinearMap.id) := by
  exact if_pos (c := (1 : ℤ) = 1 ∧ (0 : ℤ) = 0) (e := 0) ⟨rfl, rfl⟩

/-- Every other differential of `sanityThreeMul` is zero. -/
lemma sanityThreeMul_d_eq_zero (i j : ℤ) (h : ¬(i = 1 ∧ j = 0)) : sanityThreeMul.d i j = 0 := by
  change (if i = 1 ∧ j = 0 then _ else _) = _
  exact if_neg h

/-- The integer `n` as a cycle of `sanityThreeMul` in degree `0`, which is a cycle because
the differential `X_0 → X_{-1}` is zero. -/
def sanityCycleZero (n : ℤ) : sanityThreeMul.cycleSubmodule 0 :=
  ⟨n, by
    unfold HomologicalComplex.cycleSubmodule
    rw [sanityThreeMul_d_eq_zero 0 _ (fun h => absurd h.1 (by norm_num))]
    exact LinearMap.mem_ker.2 rfl⟩

/-- In `ℤ →[3] ℤ` (degrees `1 → 0`) there are no nonzero cycles in degree `1`: `Z_1 = ker(×3) = 0`.
This fails if cycles are taken as the kernel of the differential *into* degree `i` (the
cochain direction), which is zero here, giving `Z_1 = ℤ`.
See more: May, A Concise Course in Algebraic Topology, §12.1, unnumbered, prose (p. 91).
Catalogue: ht-def-cycles-and-boundaries-sanity-1. -/
theorem cycleSubmodule_sanityThreeMul_one : sanityThreeMul.cycleSubmodule 1 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  unfold HomologicalComplex.cycleSubmodule at hx
  rw [ChainComplex.next, sub_self, sanityThreeMul_d_one_zero, LinearMap.mem_ker] at hx
  change (3 : ℤ) * (show ℤ from x) = 0 at hx
  rw [Submodule.mem_bot]
  change (show ℤ from x) = 0
  omega

/-- In `ℤ →[3] ℤ` (degrees `1 → 0`), `3` is a boundary in degree `0` and `1` is not: `B_0 = 3ℤ`.
This fails if boundaries are taken as the image of the differential *leaving* degree `i`.
See more: May, A Concise Course in Algebraic Topology, §12.1, unnumbered, prose (p. 91).
Catalogue: ht-def-cycles-and-boundaries-sanity-2. -/
theorem boundarySubmodule_sanityThreeMul_zero :
    (show sanityThreeMul.X 0 from (3 : ℤ)) ∈ sanityThreeMul.boundarySubmodule 0 ∧
      (show sanityThreeMul.X 0 from (1 : ℤ)) ∉ sanityThreeMul.boundarySubmodule 0 := by
  unfold HomologicalComplex.boundarySubmodule
  rw [ChainComplex.prev, zero_add, sanityThreeMul_d_one_zero]
  refine ⟨⟨(1 : ℤ), ?_⟩, ?_⟩
  · change (3 : ℤ) * 1 = 3
    norm_num
  · rintro ⟨y, hy⟩
    change (3 : ℤ) * (show ℤ from y) = 1 at hy
    omega

/-- Every boundary is a cycle, `B_i(X) ⊆ Z_i(X)`, because `d_i ∘ d_{i+1} = 0`.
See more: May, A Concise Course in Algebraic Topology, §12.1, unnumbered, prose (p. 91).
Catalogue: ht-def-cycles-and-boundaries-sanity-3. -/
theorem boundarySubmodule_le_cycleSubmodule {R : Type u} [Ring R] {ι : Type*}
    {c : ComplexShape ι} (X : HomologicalComplex (ModuleCat.{v} R) c) (i : ι) :
    X.boundarySubmodule i ≤ X.cycleSubmodule i := by
  intro x hx
  unfold HomologicalComplex.boundarySubmodule at hx
  unfold HomologicalComplex.cycleSubmodule
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx
  exact LinearMap.mem_ker.2
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (X.d_comp_d (c.prev i) i (c.next i))) y)

/-- Agreement with Mathlib: the image of Mathlib's abstract cycles `X.cycles i` under the
inclusion `X.iCycles i : X.cycles i ⟶ X.X i` is the cycle submodule `Z_i(X)`.
See more: May, A Concise Course in Algebraic Topology, §12.1, unnumbered, prose (p. 91).
Catalogue: ht-def-cycles-and-boundaries-sanity-4. -/
theorem range_iCycles_eq_cycleSubmodule {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
    (X : HomologicalComplex (ModuleCat.{v} R) c) (i : ι) :
    LinearMap.range (X.iCycles i).hom = X.cycleSubmodule i := by
  apply le_antisymm
  · intro x hx
    obtain ⟨z, rfl⟩ := LinearMap.mem_range.1 hx
    unfold HomologicalComplex.cycleSubmodule
    exact LinearMap.mem_ker.2
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (X.iCycles_d i (c.next i))) z)
  · intro x hx
    unfold HomologicalComplex.cycleSubmodule at hx
    exact ⟨(X.sc i).moduleCatCyclesIso.inv ⟨x, hx⟩,
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (X.sc i).moduleCatCyclesIso_inv_iCycles)
        ⟨x, hx⟩⟩

/-- Degenerate case: for an `ℕ`-indexed chain complex (the sources' convention `X_i = 0` for
`i < 0`), every element of `X_0` is a cycle, `Z_0(X) = X_0`, because the differential leaving
degree `0` is `X.d 0 0 = 0`.
See more: May, A Concise Course in Algebraic Topology, §12.1, unnumbered, prose (p. 91).
Catalogue: ht-def-cycles-and-boundaries-sanity-5. -/
theorem cycleSubmodule_nat_zero {R : Type u} [Ring R]
    (X : ChainComplex (ModuleCat.{v} R) ℕ) : X.cycleSubmodule 0 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  unfold HomologicalComplex.cycleSubmodule
  rw [ChainComplex.next_nat_zero, X.shape 0 0 (by simp)]
  exact LinearMap.mem_ker.2 rfl

/-- In `ℤ →[3] ℤ` (degrees `1 → 0`), the degree-`0` cycles `1` and `4` are homologous: their
difference `-3` is a boundary. This fails if ⸢homologous⸣ uses `x + y` (here `5 ∉ 3ℤ`).
See more: May, A Concise Course in Algebraic Topology, §12.1, unnumbered, prose (p. 91).
Catalogue: ht-def-homologous-sanity-1. -/
theorem homologous_sanityCycleZero_one_four :
    Homologous (sanityCycleZero 1) (sanityCycleZero 4) := by
  unfold HomologicalComplex.Homologous HomologicalComplex.boundarySubmodule
  rw [ChainComplex.prev, zero_add, sanityThreeMul_d_one_zero]
  refine ⟨(-1 : ℤ), ?_⟩
  change (3 : ℤ) * (-1) = 1 - 4
  norm_num

/-- Non-instance: in `ℤ →[3] ℤ` (degrees `1 → 0`), the degree-`0` cycles `1` and `2` are not
homologous, since `-1 ∉ 3ℤ`. This fails if ⸢homologous⸣ uses `x + y` (`3 ∈ 3ℤ`), or drops the
boundary condition (every difference of cycles is a cycle).
See more: May, A Concise Course in Algebraic Topology, §12.1, unnumbered, prose (p. 91).
Catalogue: ht-def-homologous-sanity-2. -/
theorem not_homologous_sanityCycleZero_one_two :
    ¬ Homologous (sanityCycleZero 1) (sanityCycleZero 2) := by
  unfold HomologicalComplex.Homologous HomologicalComplex.boundarySubmodule
  rw [ChainComplex.prev, zero_add, sanityThreeMul_d_one_zero]
  rintro ⟨y, hy⟩
  change (3 : ℤ) * (show ℤ from y) = 1 - 2 at hy
  omega

/-- ⸢Homologous⸣ is an equivalence relation on the cycles `Z_i(X)` of any complex of modules.
See more: May, A Concise Course in Algebraic Topology, §12.1, unnumbered, prose (p. 91).
Catalogue: ht-def-homologous-sanity-3. -/
theorem homologous_equivalence {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
    (X : HomologicalComplex (ModuleCat.{v} R) c) (i : ι) :
    Equivalence (fun x y : X.cycleSubmodule i => Homologous x y) := by
  refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h₁ h₂ => ?_⟩
  · show (x : X.X i) - x ∈ X.boundarySubmodule i
    rw [sub_self]
    exact zero_mem _
  · show (y : X.X i) - x ∈ X.boundarySubmodule i
    rw [← neg_sub]
    exact neg_mem h
  · show (x : X.X i) - z ∈ X.boundarySubmodule i
    rw [← sub_add_sub_cancel (x : X.X i) y z]
    exact add_mem h₁ h₂

end HomologicalComplex

/-- Test for chain homotopy (Mathlib's `Homotopy`): two chain maps that differ by `d s + s d`
for a family `s_i : X_i → Y_{i+1}` are chain homotopic. `Homotopy.nullHomotopicMap' s` is the map
`d s + s d`. The case `s = 0` is the zero morphism homotopic to itself.
See more: May, A Concise Course in Algebraic Topology, §12.2, unnumbered, prose (p. 92).
Original citation: Hatcher, Algebraic Topology, p. 113.
See more: Stacks Project, Tag 010W; Boardman, The Cone Operator in Singular Homology; Lurie, Kerodon,
Definition 2.5.0.5.
Original citation: May, Ponto, More Concise Algebraic Topology, §18.1.
See more: Stacks Project, Homological Algebra, Section 13, before Lemma 13.1.
See more: Segal, Equivariant K-theory, p. 148, unnumbered.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §4.1.1, unnumbered.
Original citation: Milne, Class Field Theory, p. 94.
See more: Stacks Project, Homological Algebra, Section 13; Boardman, The Cone Operator in Singular
Homology; Lurie, Kerodon, Definition 2.5.0.5.
Catalogue: ht-def-chain-homotopy-sanity-1. -/
theorem Homotopy.nonempty_nullHomotopicMap'_add {V : Type*} [Category V] [Preadditive V]
    {ι : Type*} {c : ComplexShape ι} {X Y : HomologicalComplex V c}
    (s : ∀ i j, c.Rel j i → (X.X i ⟶ Y.X j)) (g : X ⟶ Y) :
    Nonempty (Homotopy (Homotopy.nullHomotopicMap' s + g) g) :=
  ⟨((Homotopy.nullHomotopy' s).add (Homotopy.refl g)).trans (Homotopy.ofEq (zero_add g))⟩

namespace AliasAgreement.CategoryG
universe w
open CategoryTheory Limits MonoidalCategory Simplicial

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-chain-complex. -/
theorem chainComplex_agreement (R : Type u) [CommRing R] :
    (∀ (X : ℤ → ModuleCat.{u} R) (d : ∀ n, X (n + 1) ⟶ X n)
      (sq : ∀ n, d (n + 1) ≫ d n = 0) (n : ℤ),
      (ChainComplex.of X d sq).X n = X n ∧ (ChainComplex.of X d sq).d (n + 1) n = d n) ∧
    ∀ K : HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℤ),
      (∀ i : ℤ, K.d (i + 1) i ≫ K.d i (i - 1) = 0) ∧
      ∀ i j : ℤ, j + 1 ≠ i → K.d i j = 0 := by
  first
  | exact Aliases.CategoryG.chainComplex_agreement
      (R := R)
  | exact Aliases.CategoryG.chainComplex_agreement
      (R := R) ..
  | (apply Aliases.CategoryG.chainComplex_agreement <;> assumption)

end AliasAgreement.CategoryG
