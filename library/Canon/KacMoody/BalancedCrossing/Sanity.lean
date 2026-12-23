/-
Tests for the balanced crossings of the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.BalancedCrossing
import Canon.KacMoody.Grading
import Canon.Lemmas.KacMoody.SidewaysCrossing

/-!
# Tests for the balanced crossings

The tests are about `KacMoody.U.IsBalancedCrossing` of `Canon/KacMoody/BalancedCrossing.lean`.

* Both sideways crossings of two colours at a weight are balanced crossings, also for two
  equal colours.
* A balanced crossing goes between the two orders of an upward strand and a downward strand:
  from `E_j F_i` to `F_i E_j` or back. So its source and target are different, and identities,
  the crossing of two upward strands, a dot, the cups and the caps are not balanced crossings.
* For given colours and a given weight there are exactly two balanced crossings, one in each
  direction: a 2-morphism from `E_j F_i 1_λ` to `F_i E_j 1_λ` is a balanced crossing exactly
  when it is the first sideways crossing, and one from `F_i E_j 1_λ` to `E_j F_i 1_λ` exactly
  when it is the second.
* For two different colours the two balanced crossings are inverse to each other, so neither
  carries a scalar such as a bubble parameter of the weight.
* A balanced crossing has degree zero for the grading `KacMoody.U.grading` of `U`: the degrees
  of the cup, of the crossing and of the cap add up to zero.
* For `sl₂ × sl₂` over a field there is a balanced crossing from `E_2 F_1 1_λ` to
  `F_1 E_2 1_λ` at the weight `λ = (1, -1)` that is not zero, and the zero 2-morphism between
  these 1-morphisms is not a balanced crossing: the tensor product of the two-dimensional
  representations of the two factors (`Canon/Lemmas/KacMoody/TwoColour.lean`) gives a linear
  form on the 2-morphisms that is `1` on the sideways crossing.
* The same representations, with any scalars `ξ` for the dots and `s` for the crossings of
  upward strands, give a balanced crossing from `E_2 F_1` to `F_1 E_2` at `(1, -1)` the scalar
  `s_12` of the upward crossing of which it is the bending, and one back the scalar `s_21`. So
  the crossing is bent with the sign `+1` and carries no dot: its opposite and its composite
  with a dot have other scalars.
-/

namespace KacMoody.BalancedCrossingSanity

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Basic

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The sideways crossing from `E_j F_i 1_λ` to `F_i E_j 1_λ` is a balanced crossing, for all
colours `i` and `j`. -/
theorem isBalancedCrossing_fst (i j : I) (lam nu : X) (hν : lam - α i + α j = nu) :
    U.IsBalancedCrossing k α h Q c (U.sidewaysCrossings k α h Q c i j lam nu hν).1 :=
  .fst i j lam nu hν

/-- The sideways crossing from `F_i E_j 1_λ` to `E_j F_i 1_λ` is a balanced crossing, for all
colours `i` and `j`. -/
theorem isBalancedCrossing_snd (i j : I) (lam nu : X) (hν : lam - α i + α j = nu) :
    U.IsBalancedCrossing k α h Q c (U.sidewaysCrossings k α h Q c i j lam nu hν).2 :=
  .snd i j lam nu hν

/-- The two strands may have the same colour: both sideways crossings between `E_i F_i 1_λ` and
`F_i E_i 1_λ` are balanced crossings. -/
theorem isBalancedCrossing_self (i : I) (lam : X) :
    U.IsBalancedCrossing k α h Q c
        (U.sidewaysCrossings k α h Q c i i lam lam (sub_add_cancel lam (α i))).1 ∧
      U.IsBalancedCrossing k α h Q c
        (U.sidewaysCrossings k α h Q c i i lam lam (sub_add_cancel lam (α i))).2 :=
  ⟨.fst i i lam lam _, .snd i i lam lam _⟩

variable {k α h Q c}

/-- A balanced crossing goes between the two orders of an upward strand and a downward strand:
for some colours `i` and `j`, either from the word `E_j F_i` to the word `F_i E_j` or from
`F_i E_j` to `E_j F_i`. -/
theorem IsBalancedCrossing.val {a b : U k α h Q c} {f g : a ⟶ b} {φ : f ⟶ g}
    (hφ : U.IsBalancedCrossing k α h Q c φ) :
    ∃ i j : I, (f.1 = [(1, j), (-1, i)] ∧ g.1 = [(-1, i), (1, j)]) ∨
      (f.1 = [(-1, i), (1, j)] ∧ g.1 = [(1, j), (-1, i)]) := by
  cases hφ with
  | fst i j lam nu hν => exact ⟨i, j, Or.inl ⟨rfl, rfl⟩⟩
  | snd i j lam nu hν => exact ⟨i, j, Or.inr ⟨rfl, rfl⟩⟩

/-- The source and the target of a balanced crossing are different 1-morphisms. -/
theorem IsBalancedCrossing.ne {a b : U k α h Q c} {f g : a ⟶ b} {φ : f ⟶ g}
    (hφ : U.IsBalancedCrossing k α h Q c φ) : f ≠ g := by
  rintro rfl
  obtain ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := IsBalancedCrossing.val hφ
  · rw [h1] at h2
    simp at h2
  · rw [h1] at h2
    simp at h2

/-- An identity 2-morphism is not a balanced crossing. -/
theorem not_isBalancedCrossing_id {a b : U k α h Q c} (f : a ⟶ b) :
    ¬ U.IsBalancedCrossing k α h Q c (𝟙 f) :=
  fun hφ => IsBalancedCrossing.ne hφ rfl

variable (k α h Q c)

/-- The crossing of two upward strands is not a balanced crossing. -/
theorem not_isBalancedCrossing_cross (i j : I) (lam : X) :
    ¬ U.IsBalancedCrossing k α h Q c (U.cross k α h Q c i j lam) := by
  intro hφ
  obtain ⟨i', j', ⟨h1, -⟩ | ⟨h1, -⟩⟩ := IsBalancedCrossing.val hφ
  · replace h1 : [((1 : ℤˣ), i), (1, j)] = [(1, j'), (-1, i')] := h1
    simp at h1
  · replace h1 : [((1 : ℤˣ), i), (1, j)] = [(-1, i'), (1, j')] := h1
    simp at h1

/-- A dot on an upward strand is not a balanced crossing. -/
theorem not_isBalancedCrossing_dot (i : I) (lam : X) :
    ¬ U.IsBalancedCrossing k α h Q c (U.dot k α h Q c i lam) := by
  intro hφ
  obtain ⟨i', j', ⟨h1, -⟩ | ⟨h1, -⟩⟩ := IsBalancedCrossing.val hφ
  · replace h1 : [((1 : ℤˣ), i)] = [(1, j'), (-1, i')] := h1
    simp at h1
  · replace h1 : [((1 : ℤˣ), i)] = [(-1, i'), (1, j')] := h1
    simp at h1

/-- The cups and caps of the two dualities are not balanced crossings. -/
theorem not_isBalancedCrossing_cup_cap (i : I) (lam : X) :
    ¬ U.IsBalancedCrossing k α h Q c (U.unit k α h Q c i lam) ∧
      ¬ U.IsBalancedCrossing k α h Q c (U.counit k α h Q c i lam) ∧
      ¬ U.IsBalancedCrossing k α h Q c (U.lunit k α h Q c i lam) ∧
      ¬ U.IsBalancedCrossing k α h Q c (U.lcounit k α h Q c i lam) := by
  refine ⟨fun hφ => ?_, fun hφ => ?_, fun hφ => ?_, fun hφ => ?_⟩
  · obtain ⟨i', j', ⟨h1, -⟩ | ⟨h1, -⟩⟩ := IsBalancedCrossing.val hφ
    · replace h1 : ([] : List (Letter I)) = [(1, j'), (-1, i')] := h1
      simp at h1
    · replace h1 : ([] : List (Letter I)) = [(-1, i'), (1, j')] := h1
      simp at h1
  · obtain ⟨i', j', ⟨-, h2⟩ | ⟨-, h2⟩⟩ := IsBalancedCrossing.val hφ
    · replace h2 : ([] : List (Letter I)) = [(-1, i'), (1, j')] := h2
      simp at h2
    · replace h2 : ([] : List (Letter I)) = [(1, j'), (-1, i')] := h2
      simp at h2
  · obtain ⟨i', j', ⟨h1, -⟩ | ⟨h1, -⟩⟩ := IsBalancedCrossing.val hφ
    · replace h1 : ([] : List (Letter I)) = [(1, j'), (-1, i')] := h1
      simp at h1
    · replace h1 : ([] : List (Letter I)) = [(-1, i'), (1, j')] := h1
      simp at h1
  · obtain ⟨i', j', ⟨-, h2⟩ | ⟨-, h2⟩⟩ := IsBalancedCrossing.val hφ
    · replace h2 : ([] : List (Letter I)) = [(-1, i'), (1, j')] := h2
      simp at h2
    · replace h2 : ([] : List (Letter I)) = [(1, j'), (-1, i')] := h2
      simp at h2

variable {k α h Q c}

/-- A balanced crossing whose source is the word `E_j F_i`, from the weight `lam` to the weight
`nu`, is the first sideways crossing of the colours `i`, `j` at `lam`. -/
theorem IsBalancedCrossing.heq_fst {a b : U k α h Q c} {f g : a ⟶ b} {φ : f ⟶ g}
    (hφ : U.IsBalancedCrossing k α h Q c φ) (i j : I) (lam nu : X) (hν : lam - α i + α j = nu)
    (ha : a = U.obj k α h Q c lam) (hb : b = U.obj k α h Q c nu)
    (hf : f.1 = [(1, j), (-1, i)]) :
    HEq φ (U.sidewaysCrossings k α h Q c i j lam nu hν).1 := by
  cases hφ with
  | fst i' j' lam' nu' hν' =>
    have h1 : lam' = lam := congrArg Subtype.val ha
    have h2 : nu' = nu := congrArg Subtype.val hb
    subst h1 h2
    have h3 : [((1 : ℤˣ), j'), (-1, i')] = [(1, j), (-1, i)] := hf
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h3
    obtain ⟨rfl, rfl⟩ := h3
    rfl
  | snd i' j' lam' nu' hν' =>
    have h3 : [((-1 : ℤˣ), i'), (1, j')] = [(1, j), (-1, i)] := hf
    simp only [List.cons.injEq, Prod.mk.injEq] at h3
    exact absurd h3.1.1 (by decide)

/-- A balanced crossing whose source is the word `F_i E_j`, from the weight `lam` to the weight
`nu`, is the second sideways crossing of the colours `i`, `j` at `lam`. -/
theorem IsBalancedCrossing.heq_snd {a b : U k α h Q c} {f g : a ⟶ b} {φ : f ⟶ g}
    (hφ : U.IsBalancedCrossing k α h Q c φ) (i j : I) (lam nu : X) (hν : lam - α i + α j = nu)
    (ha : a = U.obj k α h Q c lam) (hb : b = U.obj k α h Q c nu)
    (hf : f.1 = [(-1, i), (1, j)]) :
    HEq φ (U.sidewaysCrossings k α h Q c i j lam nu hν).2 := by
  cases hφ with
  | fst i' j' lam' nu' hν' =>
    have h3 : [((1 : ℤˣ), j'), (-1, i')] = [(-1, i), (1, j)] := hf
    simp only [List.cons.injEq, Prod.mk.injEq] at h3
    exact absurd h3.1.1 (by decide)
  | snd i' j' lam' nu' hν' =>
    have h1 : lam' = lam := congrArg Subtype.val ha
    have h2 : nu' = nu := congrArg Subtype.val hb
    subst h1 h2
    have h3 : [((-1 : ℤˣ), i'), (1, j')] = [(-1, i), (1, j)] := hf
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h3
    obtain ⟨rfl, rfl⟩ := h3
    rfl

variable (k α h Q c)

/-- For two colours and a weight there is exactly one balanced crossing from `E_j F_i 1_λ` to
`F_i E_j 1_λ`: the first sideways crossing. -/
theorem isBalancedCrossing_iff_eq_fst (i j : I) (lam nu : X) (hν : lam - α i + α j = nu)
    (φ : U.F k α h Q c i lam (lam - α i) rfl ≫ U.E k α h Q c j (lam - α i) nu hν ⟶
      U.E k α h Q c j lam (lam + α j) rfl ≫
        U.F k α h Q c i (lam + α j) nu (by rw [← hν]; abel)) :
    U.IsBalancedCrossing k α h Q c φ ↔ φ = (U.sidewaysCrossings k α h Q c i j lam nu hν).1 :=
  ⟨fun hφ => eq_of_heq (IsBalancedCrossing.heq_fst hφ i j lam nu hν rfl rfl rfl),
    fun hφ => hφ ▸ .fst i j lam nu hν⟩

/-- For two colours and a weight there is exactly one balanced crossing from `F_i E_j 1_λ` to
`E_j F_i 1_λ`: the second sideways crossing. -/
theorem isBalancedCrossing_iff_eq_snd (i j : I) (lam nu : X) (hν : lam - α i + α j = nu)
    (φ : U.E k α h Q c j lam (lam + α j) rfl ≫
        U.F k α h Q c i (lam + α j) nu (by rw [← hν]; abel) ⟶
      U.F k α h Q c i lam (lam - α i) rfl ≫ U.E k α h Q c j (lam - α i) nu hν) :
    U.IsBalancedCrossing k α h Q c φ ↔ φ = (U.sidewaysCrossings k α h Q c i j lam nu hν).2 :=
  ⟨fun hφ => eq_of_heq (IsBalancedCrossing.heq_snd hφ i j lam nu hν rfl rfl rfl),
    fun hφ => hφ ▸ .snd i j lam nu hν⟩

/-- For two different colours a balanced crossing from `E_j F_i 1_λ` to `F_i E_j 1_λ` and one back
are inverse to each other, whatever the bubble parameters. -/
theorem comp_eq_id_of_isBalancedCrossing (i j : I) (hij : i ≠ j) (lam nu : X)
    (hν : lam - α i + α j = nu)
    (φ : U.F k α h Q c i lam (lam - α i) rfl ≫ U.E k α h Q c j (lam - α i) nu hν ⟶
      U.E k α h Q c j lam (lam + α j) rfl ≫
        U.F k α h Q c i (lam + α j) nu (by rw [← hν]; abel))
    (ψ : U.E k α h Q c j lam (lam + α j) rfl ≫
        U.F k α h Q c i (lam + α j) nu (by rw [← hν]; abel) ⟶
      U.F k α h Q c i lam (lam - α i) rfl ≫ U.E k α h Q c j (lam - α i) nu hν)
    (hφ : U.IsBalancedCrossing k α h Q c φ) (hψ : U.IsBalancedCrossing k α h Q c ψ) :
    φ ≫ ψ = 𝟙 _ ∧ ψ ≫ φ = 𝟙 _ := by
  rw [(isBalancedCrossing_iff_eq_fst k α h Q c i j lam nu hν φ).1 hφ,
    (isBalancedCrossing_iff_eq_snd k α h Q c i j lam nu hν ψ).1 hψ]
  have hR : ∀ lam x y, extendedRel k α h c lam x y ⊆
      coreRel k α Q lam x y ∪ extendedRel k α h c lam x y := fun _ _ _ => Set.subset_union_right
  constructor
  · have hmem : sigma k α lam j i * sigma' k α lam j i - 1 ∈
        extendedRel k α h c lam [(1, j), (-1, i)] [(1, j), (-1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨j, i, hij.symm, rfl, rfl, rfl⟩))))))))
    exact cell_eq_cell_iff.2 (mem_ideal_of_mem (hR _ _ _ hmem)
      (extendedRel_subset_cells h c lam _ _ hmem))
  · have hmem : sigma' k α lam j i * sigma k α lam j i - 1 ∈
        extendedRel k α h c lam [(-1, i), (1, j)] [(-1, i), (1, j)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨j, i, hij.symm, rfl, rfl, rfl⟩)))))))))
    exact cell_eq_cell_iff.2 (mem_ideal_of_mem (hR _ _ _ hmem)
      (extendedRel_subset_cells h c lam _ _ hmem))

end Basic

section Degree

variable {k : Type w} [CommRing k] {α : I → X} {h : I → X →+ ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- A balanced crossing has degree zero for the grading of `U`, in which a crossing of two
upward strands of colours `i`, `j` has degree `-(i · j)` and the cups and caps of colour `i`
at the weight `λ` have the degrees `d_i (1 ± ⟨h_i, λ⟩)`. -/
theorem IsBalancedCrossing.mem_deg_zero {a b : U k α h Q c} {f g : a ⟶ b} {φ : f ⟶ g}
    (hφ : U.IsBalancedCrossing k α h Q c φ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    φ ∈ Grading.deg f g 0 := by
  cases hφ with
  | fst i j lam nu hν =>
    exact mk_mem_grading_deg _ _ _ (sigma_mem_homogeneousPart (leftDeg C h) hα lam j i)
  | snd i j lam nu hν =>
    exact mk_mem_grading_deg _ _ _ (sigma'_mem_homogeneousPart hα lam j i)

end Degree

section Example

/-- The first sideways crossing of the two colours of `sl₂ × sl₂` at the weight `(1, -1)` is
sent to `1` by the linear form of the tensor product of the two-dimensional representations of
the two factors. -/
theorem characterU_sidewaysCrossings_fst (k : Type w) [Field k]
    (hc : ∀ (lam : ℤ × ℤ) (i j : Bool),
      (((fun _ _ => 1 : ℤ × ℤ → Bool → kˣ) (lam + TwoColour.root j) i : kˣ) : k) =
        (if i = j then 1 else 1) * ((fun _ _ => 1 : ℤ × ℤ → Bool → kˣ) lam i : kˣ)) :
    TwoColour.characterU (fun _ => 0) (fun _ _ => 1) (1 : k) (one_mul 1) (fun _ _ => 1) hc _ _
      (U.sidewaysCrossings k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1)
        false true (1, -1) (-1, 1) rfl).1 = 1 := by
  refine (character_cell (TwoColour.charHom_U (fun _ => 0) (fun _ _ => 1) (1 : k) (one_mul 1)
    (fun _ _ => 1) hc) ?_ ?_ _).trans ?_
  · exact TwoColour.supported_EF true false (by decide)
  · exact TwoColour.supported_FE true false (by decide)
  · exact TwoColour.charHom_sigma _ _ _ _ _ true false (by decide)

/-- In the 2-category of Khovanov and Lauda of `sl₂ × sl₂` over a field (two colours, weights
`ℤ × ℤ`, simple roots `(2, 0)` and `(0, 2)`, simple coroots the two coordinates, the matrix `Q`
with `1` off the diagonal, bubble parameters `1`) there is a balanced crossing from
`E_2 F_1 1_λ` to `F_1 E_2 1_λ` at the weight `λ = (1, -1)` that is not zero. -/
theorem exists_isBalancedCrossing_ne_zero (k : Type w) [Field k] :
    ∃ φ : U.F k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) false (1, -1)
          ((1, -1) - TwoColour.root false) rfl ≫
        U.E k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) true
          ((1, -1) - TwoColour.root false) (-1, 1) rfl ⟶
        U.E k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) true (1, -1)
          ((1, -1) + TwoColour.root true) rfl ≫
        U.F k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) false
          ((1, -1) + TwoColour.root true) (-1, 1) rfl,
      U.IsBalancedCrossing k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) φ ∧
        φ ≠ 0 := by
  have hc : ∀ (lam : ℤ × ℤ) (i j : Bool),
      (((fun _ _ => 1 : ℤ × ℤ → Bool → kˣ) (lam + TwoColour.root j) i : kˣ) : k) =
        (if i = j then 1 else 1) * ((fun _ _ => 1 : ℤ × ℤ → Bool → kˣ) lam i : kˣ) := by
    intro lam i j
    simp
  refine ⟨_, .fst false true (1, -1) (-1, 1) rfl, fun h0 => ?_⟩
  have h1 := congrArg (TwoColour.characterU (fun _ => 0) (fun _ _ => 1) (1 : k) (one_mul 1)
    (fun _ _ => 1) hc _ _) h0
  rw [map_zero, characterU_sidewaysCrossings_fst k hc] at h1
  exact one_ne_zero h1

/-- In the same 2-category the zero 2-morphism from `E_2 F_1 1_λ` to `F_1 E_2 1_λ` at the
weight `λ = (1, -1)` is not a balanced crossing. -/
theorem not_isBalancedCrossing_zero (k : Type w) [Field k] :
    ¬ U.IsBalancedCrossing k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1)
      (0 : U.F k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) false (1, -1)
          ((1, -1) - TwoColour.root false) rfl ≫
        U.E k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) true
          ((1, -1) - TwoColour.root false) (-1, 1) rfl ⟶
        U.E k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) true (1, -1)
          ((1, -1) + TwoColour.root true) rfl ≫
        U.F k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) false
          ((1, -1) + TwoColour.root true) (-1, 1) rfl) := by
  have hc : ∀ (lam : ℤ × ℤ) (i j : Bool),
      (((fun _ _ => 1 : ℤ × ℤ → Bool → kˣ) (lam + TwoColour.root j) i : kˣ) : k) =
        (if i = j then 1 else 1) * ((fun _ _ => 1 : ℤ × ℤ → Bool → kˣ) lam i : kˣ) := by
    intro lam i j
    simp
  intro h0
  have h1 := congrArg (TwoColour.characterU (fun _ => 0) (fun _ _ => 1) (1 : k) (one_mul 1)
    (fun _ _ => 1) hc _ _)
    ((isBalancedCrossing_iff_eq_fst k TwoColour.root TwoColour.coroot (TwoColour.Q 1)
      (fun _ _ => 1) false true (1, -1) (-1, 1) rfl 0).1 h0)
  rw [map_zero, characterU_sidewaysCrossings_fst k hc] at h1
  exact zero_ne_one h1

/-- In `U` of `sl₂ × sl₂`, for any scalars `ξ i` of the dots and `s i j` of the crossings of two
upward strands with `s_12 s_21 = 1`, every balanced crossing from `E_2 F_1 1_λ` to `F_1 E_2 1_λ`
at `λ = (1, -1)` is sent to `s_12`: the bending contributes no sign and no dot. -/
theorem IsBalancedCrossing.characterU_fst (k : Type w) [Field k] (ξ : Bool → k)
    (s : Bool → Bool → k) (hs : s false true * s true false = 1)
    (hc : ∀ (lam : ℤ × ℤ) (i j : Bool),
      (((fun _ _ => 1 : ℤ × ℤ → Bool → kˣ) (lam + TwoColour.root j) i : kˣ) : k) =
        (if i = j then 1 else 1) * ((fun _ _ => 1 : ℤ × ℤ → Bool → kˣ) lam i : kˣ))
    (φ : U.F k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) false (1, -1)
          ((1, -1) - TwoColour.root false) rfl ≫
        U.E k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) true
          ((1, -1) - TwoColour.root false) (-1, 1) rfl ⟶
        U.E k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) true (1, -1)
          ((1, -1) + TwoColour.root true) rfl ≫
        U.F k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) false
          ((1, -1) + TwoColour.root true) (-1, 1) rfl)
    (hφ : U.IsBalancedCrossing k TwoColour.root TwoColour.coroot (TwoColour.Q 1)
      (fun _ _ => 1) φ) :
    TwoColour.characterU ξ s 1 hs (fun _ _ => 1) hc _ _ φ = s false true := by
  rw [(isBalancedCrossing_iff_eq_fst k _ _ _ _ false true (1, -1) (-1, 1) rfl φ).1 hφ]
  refine (character_cell (TwoColour.charHom_U ξ s 1 hs (fun _ _ => 1) hc) ?_ ?_ _).trans ?_
  · exact TwoColour.supported_EF true false (by decide)
  · exact TwoColour.supported_FE true false (by decide)
  · exact TwoColour.charHom_sigma _ _ _ _ _ true false (by decide)

/-- In the same 2-category, every balanced crossing from `F_1 E_2 1_λ` to `E_2 F_1 1_λ` at
`λ = (1, -1)` is sent to `s_21`, the scalar of the upward crossing `E_2 E_1 → E_1 E_2`. -/
theorem IsBalancedCrossing.characterU_snd (k : Type w) [Field k] (ξ : Bool → k)
    (s : Bool → Bool → k) (hs : s false true * s true false = 1)
    (hc : ∀ (lam : ℤ × ℤ) (i j : Bool),
      (((fun _ _ => 1 : ℤ × ℤ → Bool → kˣ) (lam + TwoColour.root j) i : kˣ) : k) =
        (if i = j then 1 else 1) * ((fun _ _ => 1 : ℤ × ℤ → Bool → kˣ) lam i : kˣ))
    (φ : U.E k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) true (1, -1)
          ((1, -1) + TwoColour.root true) rfl ≫
        U.F k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) false
          ((1, -1) + TwoColour.root true) (-1, 1) rfl ⟶
        U.F k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) false (1, -1)
          ((1, -1) - TwoColour.root false) rfl ≫
        U.E k TwoColour.root TwoColour.coroot (TwoColour.Q 1) (fun _ _ => 1) true
          ((1, -1) - TwoColour.root false) (-1, 1) rfl)
    (hφ : U.IsBalancedCrossing k TwoColour.root TwoColour.coroot (TwoColour.Q 1)
      (fun _ _ => 1) φ) :
    TwoColour.characterU ξ s 1 hs (fun _ _ => 1) hc _ _ φ = s true false := by
  rw [(isBalancedCrossing_iff_eq_snd k _ _ _ _ false true (1, -1) (-1, 1) rfl φ).1 hφ]
  refine (character_cell (TwoColour.charHom_U ξ s 1 hs (fun _ _ => 1) hc) ?_ ?_ _).trans ?_
  · exact TwoColour.supported_FE true false (by decide)
  · exact TwoColour.supported_EF true false (by decide)
  · simp [sigma', gen, layerVal, Gen.dom, Gen.cod, Gen.cross, Gen.lunit, Gen.lcounit, Gen.extra,
      TwoColour.val, TwoColour.valLeft, leftDom, leftCod, act, TwoColour.root,
      TwoColour.support, wordAct, U.obj]

end Example

end KacMoody.BalancedCrossingSanity
