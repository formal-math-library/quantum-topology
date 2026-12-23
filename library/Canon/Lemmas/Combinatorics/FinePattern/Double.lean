/-
Two copies of a pattern, one for each side of a surface.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Ideal

/-!
# The two sides of a surface

A cut surface gives the same pattern on both of its sides. Two copies of a graph keep square
freeness and convex boundaries, so the two sides are attached at once.

## Main definitions and results

* `FinePattern.bothSides`, `FinePattern.bothSides_squareFree`, `FinePattern.bothSides_mono`.
* `FinePattern.isConvexBoundary_bothSides`, `FinePattern.isLabelling_bothSides`.
-/

universe u v w

namespace FinePattern

variable {P : Type u} {X : Type w}

/-- Two copies of a graph. -/
def bothSides (H : SimpleGraph P) : SimpleGraph (P × Bool) where
  Adj a b := a.2 = b.2 ∧ H.Adj a.1 b.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

/-- The successor on both sides. -/
def bothPerm (σ : Equiv.Perm X) : Equiv.Perm (X × Bool) :=
  σ.prodCongr (Equiv.refl Bool)

@[simp] theorem bothPerm_apply (σ : Equiv.Perm X) (x : X × Bool) :
    bothPerm σ x = (σ x.1, x.2) := rfl

theorem bothSides_mono {H H' : SimpleGraph P} (h : H ≤ H') : bothSides H ≤ bothSides H' :=
  fun _ _ hab => ⟨hab.1, h hab.2⟩

/-- Two copies of a square-free graph are square-free. -/
theorem bothSides_squareFree {H : SimpleGraph P} (hH : H.SquareFree) :
    (bothSides H).SquareFree := by
  rintro ⟨a, i⟩ ⟨b, j⟩ ⟨c, k⟩ ⟨d, l⟩ ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ⟨e₃, h₃⟩ ⟨-, h₄⟩ hac hbd
  simp only at e₁ e₂ e₃
  subst e₁ e₂ e₃
  exact (hH h₁ h₂ h₃ h₄ (fun e => hac (Prod.ext e rfl))
    (fun e => hbd (Prod.ext e rfl))).imp
    (fun h => ⟨rfl, h⟩) (fun h => ⟨rfl, h⟩)

/-- A convex boundary is convex on both sides. -/
theorem isConvexBoundary_bothSides {H : SimpleGraph P} {b : X → P} {σ : Equiv.Perm X}
    (h : IsConvexBoundary H b σ) :
    IsConvexBoundary (bothSides H) (fun x => (b x.1, x.2)) (bothPerm σ) where
  injective x y e := Prod.ext (h.injective (congrArg Prod.fst e))
    (congrArg (fun p : P × Bool => p.2) e)
  apply_ne x e := h.apply_ne x.1 (congrArg Prod.fst e)
  apply_apply_ne x e := h.apply_apply_ne x.1 (congrArg Prod.fst e)
  apply_apply_apply_ne x e := h.apply_apply_apply_ne x.1 (congrArg Prod.fst e)
  adj_iff := by
    rintro ⟨x, i⟩ ⟨y, j⟩
    simp only [bothPerm_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨e, hadj⟩
      exact ((h.adj_iff x y).1 hadj).imp (fun h' => ⟨h', e.symm⟩) (fun h' => ⟨h', e⟩)
    · rintro (⟨e, e'⟩ | ⟨e, e'⟩)
      · exact ⟨e'.symm, (h.adj_iff x y).2 (.inl e)⟩
      · exact ⟨e', (h.adj_iff x y).2 (.inr e)⟩
  mem_range := by
    rintro ⟨x, i⟩ ⟨y, j⟩ ⟨q, k⟩ hxy hn ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    simp only at e₁ e₂
    subst e₁ e₂
    obtain ⟨z, hz⟩ := h.mem_range x y q (fun e => hxy (by rw [e]))
      (fun e => hn ⟨rfl, e⟩) h₁ h₂
    exact ⟨(z, _), Prod.ext hz rfl⟩

/-- Labellings of the two sides make one of both. -/
theorem isLabelling_bothSides {T : Type v} {G : SimpleGraph T} {σ : Equiv.Perm X}
    {l : X × Bool → T} (h : ∀ i, IsLabelling G σ (fun x => l (x, i))) :
    IsLabelling G (bothPerm σ) l where
  eq_or_adj x := (h x.2).eq_or_adj x.1
  gap x := (h x.2).gap x.1
  no_return x := (h x.2).no_return x.1

end FinePattern
