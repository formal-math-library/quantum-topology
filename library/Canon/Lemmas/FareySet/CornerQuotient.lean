import Canon.Surface.IdealTriangulation
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Sym.Sym2
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Order.Circular
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# The triangles covered by the corners of a triangulation of a cyclic set

A group `G` acts on a set `C`, and some triples of points of `C` are singled out as *corners*:
the triple `(v, x, y)` is the corner at `v` of a triangle with vertices `v`, `x`, `y`, and `vx`
is its first side.  The corners are permuted by the group and by the passage to the next corner
of the same triangle, `(v, x, y) ↦ (x, y, v)`, and every corner has a label, the label of its
first side.  This file shows that, when no element of the group rotates a triangle and a label
is carried by at most two corners modulo the group, the corners modulo the group are the corners
of finitely many triangles whose sides carry the labels, each label once or twice: the data from
which a surface is glued (`Surface.IdealRealization`).

It is stated without any structure on the triples, so that it applies to the pairs of cusps of
a cyclically ordered set that are labelled by a function, whatever laws that function is known
to satisfy.

## Main results

* `Finite.exists_equiv_prod_fin_three`: a finite set with a fixed point free map of order three
  is a product with `Fin 3`.
* `FareySet.exists_cornerQuotient`: the triangles, their side labelling and the map from the
  corners onto the corners of the triangles.
* `FareySet.exists_surface_of_corners`: for a labelling of the pairs of points of a cyclically
  ordered set, an ideal triangulation of a surface whose faces are covered by the triangles of
  labelled pairs.
-/

/-- A finite set with a fixed point free map of order three is a product with `Fin 3`, the map
becoming the shift of the second coordinate. -/
theorem Finite.exists_equiv_prod_fin_three {Q : Type*} [Finite Q] (ρ : Q → Q)
    (h3 : ∀ x, ρ (ρ (ρ x)) = x) (hfree : ∀ x, ρ x ≠ x) :
    ∃ (n : ℕ) (e : Q ≃ Fin n × Fin 3), ∀ x, e (ρ x) = ((e x).1, (e x).2 + 1) := by
  classical
  have hfree2 : ∀ x, ρ (ρ x) ≠ x := fun x h => hfree x (by
    have := congrArg ρ h
    rw [h3] at this
    exact this.symm)
  let s : Setoid Q :=
    { r := fun x y => y = x ∨ y = ρ x ∨ y = ρ (ρ x)
      iseqv :=
        { refl := fun x => Or.inl rfl
          symm := by
            rintro x y (rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (h3 x).symm)
            · exact Or.inr (Or.inl (h3 x).symm)
          trans := by
            rintro x y z (rfl | rfl | rfl) (rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl (h3 x)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl (h3 x)
            · exact Or.inr (Or.inl (by rw [h3])) } }
  have hfin : Finite (Quotient s) := Quotient.finite s
  let d : Quotient s × Fin 3 → Q := fun p => ρ^[p.2.val] (Quotient.out p.1)
  have hmk : ∀ (x : Q) (k : Fin 3), (Quotient.mk s (ρ^[k.val] x)) = Quotient.mk s x := by
    intro x k
    apply Quotient.sound
    show x = ρ^[k.val] x ∨ x = ρ (ρ^[k.val] x) ∨ x = ρ (ρ (ρ^[k.val] x))
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (h3 x).symm)
    · exact Or.inr (Or.inl (h3 x).symm)
  have hd_inj : Function.Injective d := by
    rintro ⟨y, k⟩ ⟨y', k'⟩ h
    have hy : y = y' := by
      have h1 := congrArg (Quotient.mk s) h
      simp only [d] at h1
      rw [hmk, hmk, Quotient.out_eq, Quotient.out_eq] at h1
      exact h1
    subst hy
    have hk : k = k' := by
      simp only [d] at h
      generalize Quotient.out y = z at h
      fin_cases k <;> fin_cases k' <;> simp only [Function.iterate_zero, Function.iterate_succ,
        Function.comp_apply, id_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue] at h ⊢
      · exact absurd h.symm (hfree z)
      · exact absurd h.symm (hfree2 z)
      · exact absurd h (hfree z)
      · exact absurd h.symm (hfree (ρ z))
      · exact absurd h (hfree2 z)
      · exact absurd h (hfree (ρ z))
    rw [hk]
  have hd_surj : Function.Surjective d := by
    intro x
    have hx : s.r (Quotient.out (Quotient.mk s x)) x := Quotient.exact (Quotient.out_eq _)
    rcases hx with h | h | h
    · exact ⟨(Quotient.mk s x, 0), h.symm⟩
    · exact ⟨(Quotient.mk s x, 1), h.symm⟩
    · exact ⟨(Quotient.mk s x, 2), h.symm⟩
  let E : Quotient s × Fin 3 ≃ Q := Equiv.ofBijective d ⟨hd_inj, hd_surj⟩
  let eY : Quotient s ≃ Fin (Nat.card (Quotient s)) := Finite.equivFin _
  refine ⟨Nat.card (Quotient s), E.symm.trans (eY.prodCongr (Equiv.refl _)), fun x => ?_⟩
  obtain ⟨⟨y, k⟩, rfl⟩ := E.surjective x
  have hE : ∀ p, E p = d p := fun p => rfl
  have hrot : ρ (E (y, k)) = E (y, k + 1) := by
    rw [hE, hE]
    simp only [d]
    fin_cases k
    · rfl
    · rfl
    · exact h3 _
  rw [hrot]
  simp

/-- A type that maps to a finite type with at most two points in every fibre is finite. -/
theorem Finite.of_forall_eq_or_eq {α β : Type*} [Finite β] (f : α → β)
    (h : ∀ x y z, f x = f y → f y = f z → x = y ∨ y = z ∨ x = z) : Finite α := by
  have hfin : (f ⁻¹' (Set.univ : Set β)).Finite := by
    refine Set.Finite.preimage' Set.finite_univ fun b _ => ?_
    by_cases h0 : ∃ x₀ x₁, f x₀ = b ∧ f x₁ = b ∧ x₀ ≠ x₁
    · obtain ⟨x₀, x₁, h0, h1, hne⟩ := h0
      refine (Set.toFinite {x₀, x₁}).subset fun z hz => ?_
      have hz' : f z = b := hz
      rcases h x₀ x₁ z (h0.trans h1.symm) (h1.trans hz'.symm) with h' | h' | h'
      · exact absurd h' hne
      · exact Or.inr h'.symm
      · exact Or.inl h'.symm
    · push Not at h0
      exact Set.Subsingleton.finite fun x hx y hy => h0 x y hx hy
  rw [Set.preimage_univ] at hfin
  exact Set.finite_univ_iff.mp hfin

namespace FareySet

/-- **The triangles covered by a system of corners.**  Let a group `G` act on a set `C`, let `K`
be a non-empty set of triples of points of `C`, the corners, which is stable under the passage
`(v, x, y) ↦ (x, y, v)` to the next corner, and let every corner have a label in the finite set
`ι`, invariant under the group.  Suppose that no element of the group maps a
corner to the next one, that of three corners with the same label two are in the same orbit,
and that every label is used.  Then there are a number `n` of triangles, a labelling `side` of
their sides in which every label is one or two sides, and a map `π` of the triples to the
corners `(f, k)` of the triangles such that, on the corners: the label of a corner is the label
of the side `k` of the triangle `f`; the next corner goes to `(f, k + 1)`; every `(f, k)` is
reached; and two corners have the same image exactly when an element of the group maps the
first to the second. -/
theorem exists_cornerQuotient {G C ι : Type*} [Group G] [MulAction G C] [Finite ι]
    (K : Set (C × C × C)) (lab : C × C × C → Option ι) (hne : K.Nonempty)
    (hrot : ∀ v x y, (v, x, y) ∈ K → (x, y, v) ∈ K)
    (hlab : ∀ (g : G) p, p ∈ K → lab (g • p) = lab p)
    (hsome : ∀ p ∈ K, (lab p).isSome = true)
    (hfree : ∀ (g : G) v x y, (v, x, y) ∈ K → g • (v, x, y) ≠ (x, y, v))
    (htwo : ∀ p ∈ K, ∀ q ∈ K, ∀ r ∈ K, lab p = lab q → lab q = lab r →
      (∃ g : G, g • p = q) ∨ (∃ g : G, g • q = r) ∨ (∃ g : G, g • p = r))
    (hsurj : ∀ i : ι, ∃ p ∈ K, lab p = some i) :
    ∃ (n : ℕ) (side : Fin n → Fin 3 → ι) (π : C × C × C → Fin n × Fin 3),
      (∀ i, ∃ f k, side f k = i) ∧
      (∀ p q r : Fin n × Fin 3, side p.1 p.2 = side q.1 q.2 →
        side q.1 q.2 = side r.1 r.2 → p = q ∨ q = r ∨ p = r) ∧
      (∀ p ∈ K, lab p = some (side (π p).1 (π p).2)) ∧
      (∀ v x y, (v, x, y) ∈ K → π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)) ∧
      (∀ c, ∃ p ∈ K, π p = c) ∧
      ∀ p ∈ K, ∀ p' ∈ K, (π p = π p' ↔ ∃ g : G, g • p = p') := by
  classical
  -- corners modulo the group
  let s : Setoid K :=
    { r := fun p q => ∃ g : G, g • (p : C × C × C) = q
      iseqv :=
        { refl := fun p => ⟨1, one_smul _ _⟩
          symm := by
            rintro p q ⟨g, h⟩
            exact ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩
          trans := by
            rintro p q r ⟨g, h⟩ ⟨g', h'⟩
            exact ⟨g' * g, by rw [mul_smul, h, h']⟩ } }
  let rotK : K → K := fun p => ⟨(p.1.2.1, p.1.2.2, p.1.1), hrot _ _ _ p.2⟩
  let rot : Quotient s → Quotient s := Quotient.map rotK (by
    rintro ⟨⟨v, x, y⟩, hp⟩ ⟨⟨v', x', y'⟩, hq⟩ ⟨g, h⟩
    refine ⟨g, ?_⟩
    simp only [Prod.smul_mk, Prod.mk.injEq] at h
    simp only [rotK, Prod.smul_mk, Prod.mk.injEq]
    exact ⟨h.2.1, h.2.2, h.1⟩)
  have hrot3 : ∀ c, rot (rot (rot c)) = c := by
    intro c
    induction c using Quotient.inductionOn with
    | _ p => rfl
  have hrotne : ∀ c, rot c ≠ c := by
    intro c
    induction c using Quotient.inductionOn with
    | _ p =>
      intro h
      obtain ⟨g, hg⟩ := Quotient.exact h
      obtain ⟨⟨v, x, y⟩, hp⟩ := p
      refine hfree g⁻¹ v x y hp ?_
      have hg' : g • (x, y, v) = (v, x, y) := hg
      rw [← hg', inv_smul_smul]
  let olab : Quotient s → Option ι := Quotient.lift (fun p : K => lab p) (by
    rintro p q ⟨g, h⟩
    show lab p = lab q
    rw [← h, hlab g _ p.2])
  have holab : ∀ c, (olab c).isSome = true := by
    intro c
    induction c using Quotient.inductionOn with
    | _ p => exact hsome p p.2
  let qlab : Quotient s → ι := fun c => (olab c).get (holab c)
  have hqlab : ∀ p : K, lab p = some (qlab (Quotient.mk s p)) := fun p =>
    (Option.some_get _).symm
  have hq2 : ∀ a b c : Quotient s, qlab a = qlab b → qlab b = qlab c →
      a = b ∨ b = c ∨ a = c := by
    intro a b c hab hbc
    induction a using Quotient.inductionOn with
    | _ p =>
      induction b using Quotient.inductionOn with
      | _ q =>
        induction c using Quotient.inductionOn with
        | _ r =>
          have h1 : lab p = lab q := by rw [hqlab p, hqlab q, hab]
          have h2 : lab q = lab r := by rw [hqlab q, hqlab r, hbc]
          rcases htwo p p.2 q q.2 r r.2 h1 h2 with ⟨g, hg⟩ | ⟨g, hg⟩ | ⟨g, hg⟩
          · exact Or.inl (Quotient.sound ⟨g, hg⟩)
          · exact Or.inr (Or.inl (Quotient.sound ⟨g, hg⟩))
          · exact Or.inr (Or.inr (Quotient.sound ⟨g, hg⟩))
  have hfin : Finite (Quotient s) := Finite.of_forall_eq_or_eq qlab hq2
  obtain ⟨n, e, he⟩ := Finite.exists_equiv_prod_fin_three rot hrot3 hrotne
  obtain ⟨p₀, hp₀⟩ := hne
  let side : Fin n → Fin 3 → ι := fun f k => qlab (e.symm (f, k))
  let π : C × C × C → Fin n × Fin 3 := fun p =>
    if h : p ∈ K then e (Quotient.mk s ⟨p, h⟩) else e (Quotient.mk s ⟨p₀, hp₀⟩)
  have hπ : ∀ (p : C × C × C) (h : p ∈ K), π p = e (Quotient.mk s ⟨p, h⟩) := fun p h => dif_pos h
  have hside : ∀ c : Quotient s, side (e c).1 (e c).2 = qlab c := by
    intro c
    show qlab (e.symm ((e c).1, (e c).2)) = _
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
  refine ⟨n, side, π, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨p, hp, hi⟩ := hsurj i
    refine ⟨(e (Quotient.mk s ⟨p, hp⟩)).1, (e (Quotient.mk s ⟨p, hp⟩)).2, ?_⟩
    rw [hside]
    exact Option.some_injective _ ((hqlab ⟨p, hp⟩).symm.trans hi)
  · intro p q r hpq hqr
    rcases hq2 (e.symm p) (e.symm q) (e.symm r) hpq hqr with h | h | h
    · exact Or.inl (e.symm.injective h)
    · exact Or.inr (Or.inl (e.symm.injective h))
    · exact Or.inr (Or.inr (e.symm.injective h))
  · intro p hp
    rw [hπ p hp, hside]
    exact hqlab ⟨p, hp⟩
  · intro v x y hp
    rw [hπ _ hp, hπ _ (hrot v x y hp), ← he]
    rfl
  · intro c
    obtain ⟨⟨p, hp⟩, hc⟩ := Quotient.exists_rep (e.symm c)
    refine ⟨p, hp, ?_⟩
    rw [hπ p hp, hc, e.apply_symm_apply]
  · intro p hp p' hp'
    rw [hπ p hp, hπ p' hp']
    constructor
    · intro h
      exact Quotient.exact (e.injective h)
    · rintro ⟨g, hg⟩
      exact congrArg e (Quotient.sound ⟨g, hg⟩)

variable {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C]

/-- An action that preserves the cyclic order preserves the strict cyclic order. -/
theorem sbtw_smul_of_btw_smul
    (hbtw : ∀ (g : G) (a b c : C), btw a b c → btw (g • a) (g • b) (g • c))
    (g : G) {a b c : C} (h : sbtw a b c) : sbtw (g • a) (g • b) (g • c) := by
  rw [sbtw_iff_btw_not_btw] at h ⊢
  refine ⟨hbtw g a b c h.1, fun h' => h.2 ?_⟩
  have := hbtw g⁻¹ _ _ _ h'
  simpa using this

/-- **The surface covered by a triangulation of a cyclic set.**  Let a group `G` act on a
cyclically ordered set `C`, preserving the order, so that an element other than the identity
fixes at most one point and has infinite order, and let `label` give an index in the finite set
`ι` to some unordered pairs of points, invariantly, two pairs with the same index being
translates of each other.  Call a triple `(v, x, y)` a corner when its points occur in this
order counterclockwise and its three pairs have indices.  Suppose that there is a corner, that a
corner is determined by its first two points, and that every index is the index of the first
side `vx` of some corner.  Then the corners cover the faces of an ideal triangulation `T₀` of a
space `S`: there is a map `π` from the triples to the sides of the faces of `T₀` under which the
first side of a corner has the index of its image, the next corner of a triangle goes to the
next side of the same face, every side of every face is reached, and two corners have the same
image exactly when an element of the group maps one to the other. -/
theorem exists_surface_of_corners [Finite ι] (label : Sym2 C → Option ι)
    (hbtw : ∀ (g : G) (a b c : C), btw a b c → btw (g • a) (g • b) (g • c))
    (hfix : ∀ (g : G) (a b : C), a ≠ b → g • a = a → g • b = b → g = 1)
    (htors : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1)
    (hsmul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (horbit : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
      ∃ g : G, Sym2.map (fun x => g • x) s = t)
    (hne : ∃ v x y : C, sbtw v x y ∧ (label s(v, x)).isSome ∧ (label s(x, y)).isSome ∧
      (label s(y, v)).isSome)
    (hunique : ∀ v x y y' : C,
      (sbtw v x y ∧ (label s(v, x)).isSome ∧ (label s(x, y)).isSome ∧ (label s(y, v)).isSome) →
      (sbtw v x y' ∧ (label s(v, x)).isSome ∧ (label s(x, y')).isSome ∧
        (label s(y', v)).isSome) → y = y')
    (hsurj : ∀ i : ι, ∃ v x y : C, (sbtw v x y ∧ (label s(v, x)).isSome ∧
      (label s(x, y)).isSome ∧ (label s(y, v)).isSome) ∧ label s(v, x) = some i) :
    ∃ (S : Type) (_ : TopologicalSpace S) (n : ℕ)
      (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3),
      (∀ v x y : C, (sbtw v x y ∧ (label s(v, x)).isSome ∧ (label s(x, y)).isSome ∧
          (label s(y, v)).isSome) →
        label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2)) ∧
      (∀ v x y : C, (sbtw v x y ∧ (label s(v, x)).isSome ∧ (label s(x, y)).isSome ∧
          (label s(y, v)).isSome) →
        π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)) ∧
      (∀ c : Fin n × Fin 3, ∃ v x y : C, (sbtw v x y ∧ (label s(v, x)).isSome ∧
        (label s(x, y)).isSome ∧ (label s(y, v)).isSome) ∧ π (v, x, y) = c) ∧
      ∀ v x y v' x' y' : C,
        (sbtw v x y ∧ (label s(v, x)).isSome ∧ (label s(x, y)).isSome ∧
          (label s(y, v)).isSome) →
        (sbtw v' x' y' ∧ (label s(v', x')).isSome ∧ (label s(x', y')).isSome ∧
          (label s(y', v')).isSome) →
        (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')) := by
  classical
  let K : Set (C × C × C) := {p | sbtw p.1 p.2.1 p.2.2 ∧ (label s(p.1, p.2.1)).isSome ∧
    (label s(p.2.1, p.2.2)).isSome ∧ (label s(p.2.2, p.1)).isSome}
  let lab : C × C × C → Option ι := fun p => label s(p.1, p.2.1)
  have hlabel : ∀ (g : G) (a b : C), label s(g • a, g • b) = label s(a, b) := fun g a b => by
    have h := hsmul g s(a, b)
    rwa [Sym2.map_mk] at h
  have hK : ∀ (g : G) (v x y : C), (v, x, y) ∈ K → (g • v, g • x, g • y) ∈ K := by
    rintro g v x y ⟨h1, h2, h3, h4⟩
    refine ⟨sbtw_smul_of_btw_smul hbtw g h1, ?_, ?_, ?_⟩
    · show (label s(g • v, g • x)).isSome = true
      rw [hlabel]
      exact h2
    · show (label s(g • x, g • y)).isSome = true
      rw [hlabel]
      exact h3
    · show (label s(g • y, g • v)).isSome = true
      rw [hlabel]
      exact h4
  have hmk : ∀ {a b c d : C} {i : ι}, label s(a, b) = some i → label s(c, d) = some i →
      ∃ g : G, (g • a = c ∧ g • b = d) ∨ (g • a = d ∧ g • b = c) := by
    intro a b c d i h1 h2
    obtain ⟨g, hg⟩ := horbit s(a, b) s(c, d) i h1 h2
    refine ⟨g, ?_⟩
    rw [Sym2.map_mk, Sym2.eq_iff] at hg
    exact hg
  -- two corners whose first sides have the same index
  have hpair : ∀ v x y v' x' y' : C, (v, x, y) ∈ K → (v', x', y') ∈ K →
      label s(v, x) = label s(v', x') →
      ∃ g : G, g • (v, x, y) = (v', x', y') ∨ (g • v = x' ∧ g • x = v') := by
    intro v x y v' x' y' hp hq h
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hp.2.1
    obtain ⟨g, hg | hg⟩ := hmk hi (h ▸ hi)
    · refine ⟨g, Or.inl ?_⟩
      have h1 := hK g v x y hp
      rw [hg.1, hg.2] at h1
      have h2 : g • y = y' := hunique v' x' (g • y) y' h1 hq
      rw [Prod.smul_mk, Prod.smul_mk, hg.1, hg.2, h2]
    · exact ⟨g, Or.inr hg⟩
  obtain ⟨n, side, π, h1, h2, h3, h4, h5, h6⟩ := exists_cornerQuotient (G := G) K lab
    (by
      obtain ⟨v, x, y, h⟩ := hne
      exact ⟨(v, x, y), h⟩)
    (by
      rintro v x y ⟨h1, h2, h3, h4⟩
      exact ⟨h1.cyclic_left, h3, h4, h2⟩)
    (by
      rintro g ⟨v, x, y⟩ -
      exact hlabel g v x)
    (by
      rintro ⟨v, x, y⟩ hp
      exact hp.2.1)
    (by
      rintro g v x y hp hg
      simp only [Prod.smul_mk, Prod.mk.injEq] at hg
      obtain ⟨e1, e2, e3⟩ := hg
      have hs : sbtw v x y := hp.1
      have hvx : v ≠ x := by
        rintro rfl
        exact sbtw_irrefl_left hs
      have f1 : g ^ 3 • v = v := by
        rw [pow_succ, pow_succ, pow_one, mul_smul, mul_smul, e1, e2, e3]
      have f2 : g ^ 3 • x = x := by
        rw [pow_succ, pow_succ, pow_one, mul_smul, mul_smul, e2, e3, e1]
      have hg1 : g = 1 := htors g 3 (by norm_num) (hfix _ v x hvx f1 f2)
      rw [hg1, one_smul] at e1
      exact hvx e1)
    (by
      rintro ⟨v, x, y⟩ hp ⟨v', x', y'⟩ hq ⟨v'', x'', y''⟩ hr hpq hqr
      obtain ⟨g, hg | hg⟩ := hpair v x y v' x' y' hp hq hpq
      · exact Or.inl ⟨g, hg⟩
      · obtain ⟨g', hg' | hg'⟩ := hpair v'' x'' y'' v' x' y' hr hq hqr.symm
        · refine Or.inr (Or.inl ⟨g'⁻¹, ?_⟩)
          rw [← hg', inv_smul_smul]
        · refine Or.inr (Or.inr ⟨g'⁻¹ * g, ?_⟩)
          have e1 : (g'⁻¹ * g) • v = v'' := by
            rw [mul_smul, hg.1, ← hg'.1, inv_smul_smul]
          have e2 : (g'⁻¹ * g) • x = x'' := by
            rw [mul_smul, hg.2, ← hg'.2, inv_smul_smul]
          have e3 := hK (g'⁻¹ * g) v x y hp
          rw [e1, e2] at e3
          have e4 : (g'⁻¹ * g) • y = y'' := hunique v'' x'' _ y'' e3 hr
          rw [Prod.smul_mk, Prod.smul_mk, e1, e2, e4])
    (by
      intro i
      obtain ⟨v, x, y, hc, hi⟩ := hsurj i
      exact ⟨(v, x, y), hc, hi⟩)
  refine ⟨Surface.IdealRealization side, inferInstance, n,
    ⟨side, inferInstance, h1, h2, Homeomorph.refl _⟩, π, ?_, ?_, ?_, ?_⟩
  · intro v x y hc
    exact h3 (v, x, y) hc
  · intro v x y hc
    exact h4 v x y hc
  · intro c
    obtain ⟨⟨v, x, y⟩, hp, hc⟩ := h5 c
    exact ⟨v, x, y, hp, hc⟩
  · intro v x y v' x' y' hc hc'
    exact h6 (v, x, y) hc (v', x', y') hc'

end FareySet
