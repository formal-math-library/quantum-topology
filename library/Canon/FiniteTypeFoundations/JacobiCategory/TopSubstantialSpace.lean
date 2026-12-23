import Canon.FiniteTypeFoundations.JacobiCategory.Parts

/-!
# The space of top-substantial series

The morphisms `g → f` of the category of top-substantial Jacobi diagrams of Cheptea, Habiro and
Massuyeau: the series on the colours `1⁺, …, g⁺` and `1⁻, …, f⁻` in which no strut joins two
colours `i⁺`. Here `Sum.inl i` is the colour `(i+1)⁺` and `Sum.inr j` the colour `(j+1)⁻`.

## Main definitions

* `topSubstantial k g f`, `TsA k g f`: the top-substantial series from `g` to `f`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable {k : Type u} [CommRing k] {C C' : Type}

namespace DiagramSpace

theorem recolour_mem_substantialPart {T : Set C} {T' : Set C'} (u : C → C') (hu : u ⁻¹' T' ⊆ T)
    {x : DiagramSpace k C} (hx : x ∈ substantialPart k T) :
    recolour k u x ∈ substantialPart k T' := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, m, G, c, hG, rfl⟩ := hx
    rw [recolour_of]
    exact of_mem_substantialPart fun l l' h hl => hG l l' h ⟨hu hl.1, hu hl.2⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- A strut whose ends are not both coloured in `T` is `T`-substantial. -/
theorem strut_mem_substantialPart {T : Set C} {a b : C} (h : ¬(a ∈ T ∧ b ∈ T)) :
    strut k a b ∈ substantialPart k T := by
  refine of_mem_substantialPart fun (l : Fin 2) l' hl hT => ?_
  have hne : l ≠ l' := fun e => SmallDiagram.strut.graph.pair_ne _ (hl.trans (by rw [e]))
  fin_cases l <;> fin_cases l' <;> simp_all

theorem one_mem_substantialPart (T : Set C) :
    (1 : DiagramSpace k C) ∈ substantialPart k T :=
  of_mem_substantialPart fun l => l.elim0

theorem mul_mem_substantialPart {T : Set C} {x y : DiagramSpace k C}
    (hx : x ∈ substantialPart k T) (hy : y ∈ substantialPart k T) :
    x * y ∈ substantialPart k T := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, m, G, c, hG, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n', m', H, d, hH, rfl⟩ := hy
      rw [of_mul_of]
      refine of_mem_substantialPart fun l l' h hl => ?_
      rcases l with a | b
      · have h' : Diagram.sumEquiv (Fin n) (Fin n') (Fin m) (Fin m') (Sum.inl (G.pair (Sum.inr a))) = Sum.inr l' := by
          rw [← h, ← Diagram.sum_pair_inl G H]; rfl
        rcases hp : G.pair (Sum.inr a) with ⟨v, i⟩ | a' <;> rw [hp] at h'
        · exact Sum.inl_ne_inr h'
        · rw [Diagram.sumEquiv_inl_inr, Sum.inr.injEq] at h'
          subst h'
          exact hG a a' hp hl
      · have h' : Diagram.sumEquiv (Fin n) (Fin n') (Fin m) (Fin m') (Sum.inr (H.pair (Sum.inr b))) = Sum.inr l' := by
          rw [← h, ← Diagram.sum_pair_inr G H]; rfl
        rcases hp : H.pair (Sum.inr b) with ⟨v, i⟩ | b' <;> rw [hp] at h'
        · exact Sum.inl_ne_inr h'
        · rw [Diagram.sumEquiv_inr_inr, Sum.inr.injEq] at h'
          subst h'
          exact hH b b' hp hl
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

end DiagramSpace

namespace JacobiSeries

theorem recolour_mem_substantial {T : Set C} {T' : Set C'} (u : C → C') (hu : u ⁻¹' T' ⊆ T)
    {x : JacobiSeries k C} (hx : x ∈ substantial k T) :
    recolour k u x ∈ substantial k T' := by
  rw [mem_substantial] at hx ⊢
  intro n
  rw [recolour, GradedCompletion.component_map]
  exact DiagramSpace.recolour_mem_substantialPart u hu (hx n)

theorem one_mem_substantial (T : Set C) : (1 : JacobiSeries k C) ∈ substantial k T := by
  rw [mem_substantial]
  intro d
  rw [GradedCompletion.component_one]
  split_ifs
  · exact DiagramSpace.one_mem_substantialPart T
  · exact Submodule.zero_mem _

theorem mul_mem_substantial {T : Set C} {x y : JacobiSeries k C} (hx : x ∈ substantial k T)
    (hy : y ∈ substantial k T) : x * y ∈ substantial k T := by
  rw [mem_substantial] at hx hy ⊢
  intro d
  rw [GradedCompletion.component_mul]
  exact Submodule.sum_mem _ fun p _ => DiagramSpace.mul_mem_substantialPart (hx _) (hy _)

/-- A homogeneous series is substantial when its term is. -/
theorem ofHomogeneous_mem_substantial {T : Set C} (n : ℕ) {x : DiagramSpace k C}
    {hn : x ∈ DiagramSpace.degreePart k C n} (hx : x ∈ DiagramSpace.substantialPart k T) :
    GradedCompletion.ofHomogeneous (DiagramSpace.degreePart k C) n ⟨x, hn⟩ ∈ substantial k T := by
  refine mem_substantial.mpr fun d => ?_
  rw [GradedCompletion.component_ofHomogeneous]
  split_ifs
  · exact hx
  · exact Submodule.zero_mem _

theorem exp_mem_substantial [Algebra ℚ k] {T : Set C} {x : JacobiSeries k C}
    (hx : x ∈ substantial k T) : GradedCompletion.exp x ∈ substantial k T := by
  have hpow : ∀ n : ℕ, x ^ n ∈ substantial k T := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact one_mem_substantial T
    | succ n ih => rw [pow_succ]; exact mul_mem_substantial ih hx
  rw [mem_substantial]
  intro d
  show PowerSeries.coeff d (GradedCompletion.exp x : PowerSeries (DiagramSpace k C)) ∈ _
  rw [GradedCompletion.exp, PowerSeries.coeff_mk]
  refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
  have h := mem_substantial.mp (hpow n) d
  rwa [GradedCompletion.component_apply, SubmonoidClass.coe_pow] at h

end JacobiSeries

/-! ### The morphisms of the category of top-substantial diagrams -/

variable (k)

/-- The space `ᵗˢA(g, f)` of top-substantial series from `g` to `f`: the series of Jacobi diagrams
on the colours `1⁺, …, g⁺, 1⁻, …, f⁻` in which no diagram has a strut with both ends coloured in
`{1⁺, …, g⁺}`. It is a subspace of the series, so it has their addition and scalars.

See more: chm-functorial-lmo-invariant p.21
Convention: `Sum.inl i` is the colour `(i+1)⁺` and `Sum.inr j` the colour `(j+1)⁻`; any commutative ring, the source's being the rational numbers. -/
def topSubstantial (g f : ℕ) : Submodule k (JacobiSeries k (Fin g ⊕ Fin f)) :=
  JacobiSeries.substantial k (Set.range Sum.inl)

/-- The type of top-substantial series from `g` to `f`, the morphisms `g → f` of `ᵗˢA`. -/
abbrev TsA (g f : ℕ) : Type _ := ↥(topSubstantial k g f)

end FiniteTypeFoundations

end
