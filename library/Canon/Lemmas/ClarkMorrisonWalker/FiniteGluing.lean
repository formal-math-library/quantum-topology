/-
Surfaces given by finite tables and the checking of their gluings.
-/
import Canon.Lemmas.ClarkMorrisonWalker.SplitSlide

/-!
# Surfaces given by tables

Between small smoothings a surface is a table: the seam at each mark, the region and the boundary
curve of each piece of boundary, and Euler characteristics and dots.  That a table is a surface,
and that two surfaces glue to a third, are then finitely many equations, which the kernel checks.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedSurface.ofTable`: the surface of a table.
* `ClarkMorrisonWalker.DisorientedSurface.comp_isHomeomorphic_of_check`: gluing, by checks.
-/

noncomputable section

namespace ClarkMorrisonWalker

open Sum Relation

variable {S T U : DisorientedSmoothing}

/-- Two points are at most two steps of a relation, in either direction, apart. -/
def Nearby {α : Type*} (r : α → α → Prop) (a b : α) : Prop :=
  a = b ∨ r a b ∨ r b a ∨ ∃ c, (r a c ∨ r c a) ∧ (r c b ∨ r b c)

instance {α : Type*} [Fintype α] [DecidableEq α] (r : α → α → Prop) [DecidableRel r] (a b : α) :
    Decidable (Nearby r a b) :=
  inferInstanceAs (Decidable (a = b ∨ r a b ∨ r b a ∨ ∃ c, (r a c ∨ r c a) ∧ (r c b ∨ r b c)))

/-- Nearby points have one class. -/
theorem Nearby.eqvGen {α : Type*} {r : α → α → Prop} {a b : α} (h : Nearby r a b) :
    EqvGen r a b := by
  have one : ∀ {x y}, r x y ∨ r y x → EqvGen r x y := fun h =>
    h.elim (.rel _ _) fun h => .symm _ _ (.rel _ _ h)
  rcases h with rfl | h | h | ⟨c, h₁, h₂⟩
  exacts [.refl _, .rel _ _ h, .symm _ _ (.rel _ _ h), .trans _ _ _ (one h₁) (one h₂)]

instance {Z : Type} (seamOf : EndMark S T → Z) [Fintype (S.Source × Bool)]
    [Fintype (T.Source × Bool)] [DecidableEq (BoundaryPiece S T Z)] :
    DecidableRel (IntervalStep seamOf) := fun p q => by unfold IntervalStep; infer_instance

instance (f : DisorientedSurface S T) (g : DisorientedSurface T U) [Fintype T.Mark]
    [DecidableEq f.Seam] [DecidableEq g.Seam] : DecidableRel (f.SeamJoined g) := fun a b => by
  unfold DisorientedSurface.SeamJoined; infer_instance

instance (f : DisorientedSurface S T) (g : DisorientedSurface T U) [Fintype T.Mark]
    [Fintype T.Circle] [DecidableEq f.Region] [DecidableEq g.Region] :
    DecidableRel (f.RegionJoined g) := fun a b => by
  unfold DisorientedSurface.RegionJoined; infer_instance

/-- The check that a table is a surface: intervals keep regions and curves, every piece is near
the representative of its curve, the Euler characteristics are those of regions of genus zero,
and a seam has no end or two, an entry and an exit. -/
def IsTable {Z K C : Type} [Fintype C] [DecidableEq K] (seamOf : EndMark S T → Z)
    (regionOf : BoundaryPiece S T Z → K) (euler : K → ℤ) (curve : BoundaryPiece S T Z → C)
    (rep : C → BoundaryPiece S T Z) : Prop :=
  ((∀ x : S.Source × Bool, regionOf (sidePiece seamOf (inl (inl x.1)) x.2) =
        regionOf (sidePiece seamOf (inl (inr (S.interval x).1)) (S.interval x).2) ∧
      curve (sidePiece seamOf (inl (inl x.1)) x.2) =
        curve (sidePiece seamOf (inl (inr (S.interval x).1)) (S.interval x).2)) ∧
    ∀ x : T.Source × Bool, regionOf (sidePiece seamOf (inr (inl x.1)) x.2) =
        regionOf (sidePiece seamOf (inr (inr (T.interval x).1)) (T.interval x).2) ∧
      curve (sidePiece seamOf (inr (inl x.1)) x.2) =
        curve (sidePiece seamOf (inr (inr (T.interval x).1)) (T.interval x).2)) ∧
  (∀ c, curve (rep c) = c) ∧ (∀ p, Nearby (IntervalStep seamOf) p (rep (curve p))) ∧
  (∀ r, euler r + ((Finset.univ.filter fun c => regionOf (rep c) = r).card : ℤ) = 2) ∧
  ∀ z, (∀ m, seamOf m ≠ z) ∨ ∃ a b : EndMark S T,
    a.isEntry = true ∧ b.isEntry = false ∧ ∀ m, seamOf m = z ↔ m = a ∨ m = b

namespace DisorientedSurface

/-- The surface of a table. -/
@[reducible]
def ofTable {Z K C : Type} [Finite Z] [Finite K] [Fintype C] [DecidableEq K]
    (seamOf : EndMark S T → Z) (regionOf : BoundaryPiece S T Z → K) (euler : K → ℤ)
    (curve : BoundaryPiece S T Z → C) (rep : C → BoundaryPiece S T Z)
    (h : IsTable seamOf regionOf euler curve rep) : DisorientedSurface S T where
  Seam := Z
  Region := K
  seamOf := seamOf
  regionOf := regionOf
  regionOf_step p q hpq := by
    rcases hpq with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    exacts [(h.1.1 x).1, (h.1.2 x).1]
  euler := euler
  dots _ := 0
  seam_ends := h.2.2.2.2
  exists_genus r := by
    have hs : ∀ p q, IntervalStep seamOf p q → regionOf p = regionOf q := fun p q hpq => by
      rcases hpq with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      exacts [(h.1.1 x).1, (h.1.2 x).1]
    have hc : ∀ p q, IntervalStep seamOf p q → curve p = curve q := fun p q hpq => by
      rcases hpq with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      exacts [(h.1.1 x).2, (h.1.2 x).2]
    refine ⟨0, ?_⟩
    rw [natCard_curves hs curve rep hc h.2.1 (fun p => (h.2.2.1 p).eqvGen) r,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    linarith [h.2.2.2.1 r]

/-- The checks that two surfaces glue to a third along given maps of seams and regions. -/
def IsGluing [Fintype (T.Source × Bool)] (f : DisorientedSurface S T) (g : DisorientedSurface T U)
    (M : DisorientedSurface S U) [Fintype f.Region] [Fintype g.Region] [DecidableEq M.Region]
    (φ : f.Seam ⊕ g.Seam → M.Seam) (φ' : M.Seam → f.Seam ⊕ g.Seam)
    (ψ : f.Region ⊕ g.Region → M.Region) (ψ' : M.Region → f.Region ⊕ g.Region) : Prop :=
  ((∀ m : T.Mark, φ (inl (f.seamOf (inr m))) = φ (inr (g.seamOf (inl m)))) ∧
    (∀ c, ψ (inl (f.regionOf (inr (inl c)))) = ψ (inr (g.regionOf (inl c)))) ∧
    ∀ (m : T.Mark) i, ψ (inl (f.regionOf (sidePiece f.seamOf (inr m) i))) =
      ψ (inr (g.regionOf (sidePiece g.seamOf (inl m) i)))) ∧
  ((∀ z, φ (φ' z) = z) ∧ (∀ r, ψ (ψ' r) = r) ∧
    (∀ a, Nearby (f.SeamJoined g) a (φ' (φ a))) ∧
    ∀ a, Nearby (f.RegionJoined g) a (ψ' (ψ a))) ∧
  ((∀ m, φ (inl (f.seamOf (inl m))) = M.seamOf (inl m)) ∧
    (∀ m, φ (inr (g.seamOf (inr m))) = M.seamOf (inr m)) ∧
    (∀ c, ψ (inl (f.regionOf (inl c))) = M.regionOf (inl c)) ∧
    (∀ c, ψ (inr (g.regionOf (inr (inl c)))) = M.regionOf (inr (inl c))) ∧
    (∀ z i, ψ (inl (f.regionOf (inr (inr (z, i))))) = M.regionOf (inr (inr (φ (inl z), i)))) ∧
    ∀ z i, ψ (inr (g.regionOf (inr (inr (z, i))))) = M.regionOf (inr (inr (φ (inr z), i)))) ∧
  ((∀ r, M.euler r = (∑ a, if ψ (inl a) = r then f.euler a else 0) +
      (∑ a, if ψ (inr a) = r then g.euler a else 0) -
        ∑ x : T.Source × Bool,
          if ψ (inl (f.regionOf (sidePiece f.seamOf (inr (inl x.1)) x.2))) = r then 1 else 0) ∧
    ∀ r, M.dots r = (∑ a, if ψ (inl a) = r then f.dots a else 0) +
      ∑ a, if ψ (inr a) = r then g.dots a else 0)

/-- **Gluing by checks.** -/
theorem comp_isHomeomorphic_of_check [Fintype (T.Source × Bool)] {f : DisorientedSurface S T}
    {g : DisorientedSurface T U} {M : DisorientedSurface S U} [Fintype f.Region]
    [Fintype g.Region] [DecidableEq M.Region] {φ : f.Seam ⊕ g.Seam → M.Seam}
    {φ' : M.Seam → f.Seam ⊕ g.Seam} {ψ : f.Region ⊕ g.Region → M.Region}
    {ψ' : M.Region → f.Region ⊕ g.Region} (h : IsGluing f g M φ φ' ψ ψ') :
    (f.comp g).IsHomeomorphic M := by
  obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅, h₆, h₇⟩, ⟨h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩, h₁₄, h₁₅⟩ := h
  refine comp_isHomeomorphic_of φ φ' ψ ψ' h₁ h₂ h₃ h₄ h₅ (fun a => Quot.eqvGen_sound (h₆ a).eqvGen)
    (fun a => Quot.eqvGen_sound (h₇ a).eqvGen) h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ (fun r => ?_) fun r => ?_
  · convert h₁₄ r
  · convert h₁₅ r

end DisorientedSurface

end ClarkMorrisonWalker

end
