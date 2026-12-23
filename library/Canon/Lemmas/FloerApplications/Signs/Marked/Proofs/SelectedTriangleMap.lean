/-
Lemmas only: the signed triangle map of a selection of classes.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SignedEnds

/-!
# The signed count of selected triangles

In a triple diagram that is not admissible the classes of index zero through three corners need not
be finite in number, but those of a selection that splicing neither leaves nor enters can be, for
instance those with a prescribed multiplicity at a further point.  When the signs of the broken
configurations over each class of index one add up to zero, the signed count of the selected rigid
triangles through a cycle at the middle vertex commutes with the signed differentials (Ozsváth and
Szabó, Theorem 8.12, class by class and with signs).

## Main results

* `FarFloer.Signs.blockedDifferential_empty_pair_apply`: the entries of the signed hat
  differential of a pair.
* `FarFloer.Signs.exists_selectedTriangleMap`: the chain map.
* `FarFloer.Signs.nonempty_of_finsum_triangleSign_ne_zero`,
  `FarFloer.Signs.isUnit_finsum_triangleSign`: its entries.
-/

open Set Function Finsupp HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.ContactIndependence
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {n : ℕ} {N : MultiDiagram n}

/-- The entries of the signed hat differential of a pair are the signed sums over the counted
discs. -/
theorem blockedDifferential_empty_pair_apply {a b : Fin n} (hab : a ≠ b)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
    (os : CoherentOrientation 𝒥 (torus (range ∘ N.curve a)) (torus (range ∘ N.curve b)))
    (J : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))
    (p q : N.Generator a b) [Finite (N.DiscPoints J p q)] :
    blockedDifferential (D := N.pair a b hab) ∅ os J (single p 1) q =
      ∑ᶠ O : N.DiscPoints J p q, os.diskSign J O.1.1 O.2.1 :=
  (blockedDifferential_pair_apply ∅ hab os J p q).trans
    (finsum_eq_of_bijective Subtype.val
      ⟨Subtype.val_injective, fun O => ⟨⟨O, fun u hu => absurd hu (Finset.notMem_empty u)⟩, rfl⟩⟩
      fun _ => rfl)

variable {i j l : Fin n}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
  {G : Set ↥(torus (range ∘ N.curve i) ∩ torus (range ∘ N.curve j))}
  {o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G}
  {K : EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
  {S : ∀ x y v, N.TriClass (i := i) (j := j) (l := l) x y v → Prop}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include hij hjl hil in
/-- The signed ends of all classes give those of the classes of an invariant selection: over a
selected class a broken configuration has a selected triangle. -/
theorem finsum_breakingSign_selected_eq_zero (hS : N.IsSpliceInvariant S)
    (h : HasSignedBreakings o K) {x : N.Generator i j} {y : N.Generator j l}
    {v : N.Generator i l} (k : N.TriClass x y v) :
    ∑ᶠ t : {t // N.breakingClass Jab Jbc Jac S 0 (N.ModuliPoints K)
        (x := x) (y := y) (v := v) t = k},
      configurationSign (fun _ _ O => oab.diskSign Jab O.1.1 O.2.1)
        (fun _ _ O => obc.diskSign Jbc O.1.1 O.2.1) (fun _ _ O => oac.diskSign Jac O.1.1 O.2.1)
        (fun _ _ _ A => o.triangleSign K A.1.1 A.2.1) (fun x => (-1) ^ (o.degree x).val)
        x y v t.1 = 0 := by
  rcases isEmpty_or_nonempty {t // N.breakingClass Jab Jbc Jac S 0 (N.ModuliPoints K)
      (x := x) (y := y) (v := v) t = k} with _ | ⟨⟨t₀, ht₀⟩⟩
  · exact finsum_of_isEmpty _
  obtain ⟨hkw, hki, hkS⟩ := ht₀ ▸ N.selected_breakingClass hij hjl hil hS t₀
  let fgt : ∀ x y v, N.TrianglePoints S 0 (N.ModuliPoints K) x y v →
      N.TrianglePoints (fun _ _ _ _ => True) 0 (N.ModuliPoints K) x y v :=
    fun _ _ _ A => ⟨⟨A.1.1, A.1.2.1, A.1.2.2.1, trivial⟩, A.2⟩
  let incl : N.TriangleBreakings Jab Jbc Jac S 0 (N.ModuliPoints K) x y v →
      N.TriangleBreakings Jab Jbc Jac (fun _ _ _ _ => True) 0 (N.ModuliPoints K) x y v :=
    Sum.map
      (Sum.map (fun t => ⟨t.1, t.2.1, fgt _ _ _ t.2.2⟩) fun t => ⟨t.1, t.2.1, fgt _ _ _ t.2.2⟩)
      fun t => ⟨t.1, fgt _ _ _ t.2.1, t.2.2⟩
  have hclass : ∀ t, N.breakingClass Jab Jbc Jac (fun _ _ _ _ => True) 0 (N.ModuliPoints K)
      (incl t) = N.breakingClass Jab Jbc Jac S 0 (N.ModuliPoints K) t := by
    rintro ((_ | _) | _) <;> rfl
  refine Eq.trans ?_ (h x y v k hkw (by simpa using hki))
  refine finsum_eq_of_bijective (fun t => ⟨incl t.1, (hclass t.1).trans t.2⟩)
    ⟨fun t t' he => ?_, fun t => ?_⟩ fun t => ?_
  · refine Subtype.ext ((Sum.map_injective.2 ⟨Sum.map_injective.2 ⟨?_, ?_⟩, ?_⟩)
      (congrArg Subtype.val he)) <;>
    · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (eq_of_heq e)
      first
        | obtain rfl := e₁
          obtain ⟨⟨ψ, _⟩, p⟩ := c
          obtain ⟨⟨ψ', _⟩, p'⟩ := c'
          cases e₂
          rfl
        | obtain rfl := e₂
          obtain ⟨⟨ψ, _⟩, p⟩ := b
          obtain ⟨⟨ψ', _⟩, p'⟩ := b'
          cases e₁
          rfl
  · obtain ⟨((⟨x', O, ⟨⟨ψ, hw, hi, -⟩, p⟩⟩ | ⟨y', O, ⟨⟨ψ, hw, hi, -⟩, p⟩⟩) |
      ⟨v', ⟨⟨ψ, hw, hi, -⟩, p⟩, O⟩), ht⟩ := t <;> subst ht
    · exact ⟨⟨.inl (.inl ⟨x', O, ⟨⟨ψ, hw, hi, (hS.first x x' y v O.1.1 ψ O.1.2.1).1 hkS⟩, p⟩⟩),
        rfl⟩, rfl⟩
    · exact ⟨⟨.inl (.inr ⟨y', O, ⟨⟨ψ, hw, hi, (hS.second x y y' v O.1.1 ψ O.1.2.1).1 hkS⟩, p⟩⟩),
        rfl⟩, rfl⟩
    · exact ⟨⟨.inr ⟨v', ⟨⟨ψ, hw, hi, (hS.third x y v' v ψ O.1.1 O.1.2.1).1 hkS⟩, p⟩, O⟩,
        rfl⟩, rfl⟩
  · obtain ⟨((_ | _) | _), _⟩ := t <;> rfl

variable [∀ x x', Finite (N.DiscPoints Jab (i := i) (j := j) x x')]
  [∀ y y', Finite (N.DiscPoints Jbc (i := j) (j := l) y y')]
  [∀ v v', Finite (N.DiscPoints Jac (i := i) (j := l) v v')]
  [∀ x y v, Finite (N.TrianglePoints S 0 (N.ModuliPoints K) x y v)]

/-- **The signed map of the selected triangles.**  If the signs of the ends add up to zero, the
selection is invariant and `θ` is a cycle, the signed count of the selected triangles through `θ`
commutes with the signed differentials. -/
theorem exists_selectedTriangleMap (hS : N.IsSpliceInvariant S) (h : HasSignedBreakings o K)
    {θ : N.Generator j l}
    (hθ : blockedDifferential (D := N.pair j l hjl) ∅ obc Jbc (single θ 1) = 0) :
    ∃ P : (N.Generator i j →₀ ℤ) →ₗ[ℤ] (N.Generator i l →₀ ℤ),
      (∀ x v, P (single x 1) v = ∑ᶠ t : N.TrianglePoints S 0 (N.ModuliPoints K) x θ v,
        o.triangleSign K t.1.1 t.2.1) ∧
      blockedDifferential (D := N.pair i l hil) ∅ oac Jac ∘ₗ P =
        P ∘ₗ blockedDifferential (D := N.pair i j hij) ∅ oab Jab := by
  classical
  have : Finite (N.Generator i j) := (N.pair i j hij).finite_generator
  have : Finite (N.Generator j l) := (N.pair j l hjl).finite_generator
  have : Finite (N.Generator i l) := (N.pair i l hil).finite_generator
  have := Fintype.ofFinite (N.Generator i j)
  have := Fintype.ofFinite (N.Generator j l)
  have := Fintype.ofFinite (N.Generator i l)
  let cnt : N.Generator i j → N.Generator j l → N.Generator i l → ℤ := fun x y v =>
    ∑ᶠ t : N.TrianglePoints S 0 (N.ModuliPoints K) x y v, o.triangleSign K t.1.1 t.2.1
  let P : (N.Generator i j →₀ ℤ) →ₗ[ℤ] (N.Generator i l →₀ ℤ) :=
    linearCombination ℤ fun x => equivFunOnFinite.symm fun v => cnt x θ v
  have hP : ∀ x v, P (single x 1) v = cnt x θ v := fun x v => by simp [P]
  refine ⟨P, hP, chainMap_of_signed_entries _ (blockedDifferential (D := N.pair j l hjl) ∅ obc Jbc)
    _ cnt (fun x => (-1) ^ (o.degree x).val) ?_ hθ P fun x v => ?_⟩
  · exact fun x y v => signedEntries_of_configurations (DA := N.DiscPoints Jab)
      (DB := N.DiscPoints Jbc) (DC := N.DiscPoints Jac)
      (N := N.TrianglePoints S 0 (N.ModuliPoints K))
      (s := fun _ _ _ t => o.triangleSign K t.1.1 t.2.1) (fun x => (-1) ^ (o.degree x).val)
      (fun p q => blockedDifferential_empty_pair_apply hij oab Jab p q)
      (fun p q => blockedDifferential_empty_pair_apply hjl obc Jbc p q)
      (fun p q => blockedDifferential_empty_pair_apply hil oac Jac p q) (fun _ _ _ => rfl)
      (fun t => N.breakingClass Jab Jbc Jac S 0 (N.ModuliPoints K) t)
      (finsum_breakingSign_selected_eq_zero hij hjl hil hS h)
  · rw [hP]
    simp [single_apply]

omit [∀ x x', Finite (N.DiscPoints Jab (i := i) (j := j) x x')]
  [∀ y y', Finite (N.DiscPoints Jbc (i := j) (j := l) y y')]
  [∀ v v', Finite (N.DiscPoints Jac (i := i) (j := l) v v')]
  [∀ x y v, Finite (N.TrianglePoints S 0 (N.ModuliPoints K) x y v)]

/-- A non-zero signed count has a triangle. -/
theorem nonempty_of_finsum_triangleSign_ne_zero {x : N.Generator i j} {y : N.Generator j l}
    {v : N.Generator i l}
    (h : ∑ᶠ t : N.TrianglePoints S 0 (N.ModuliPoints K) x y v,
      o.triangleSign K t.1.1 t.2.1 ≠ 0) :
    Nonempty (N.TrianglePoints S 0 (N.ModuliPoints K) x y v) :=
  not_isEmpty_iff.1 fun _ => h (finsum_of_isEmpty _)

/-- **Units.**  One triangle with a sign counts as a unit. -/
theorem isUnit_finsum_triangleSign {x : N.Generator i j} {y : N.Generator j l}
    {v : N.Generator i l}
    (hone : Nat.card (N.TrianglePoints S 0 (N.ModuliPoints K) x y v) = 1)
    (hsign : ∀ (ψ : N.TriClass x y v), IsWFreeTriangle N.w ψ →
      IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ 0 →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K ψ, ∃ ε, o.HasTriangleSign K ψ u ε) :
    IsUnit (∑ᶠ t : N.TrianglePoints S 0 (N.ModuliPoints K) x y v,
      o.triangleSign K t.1.1 t.2.1) := by
  obtain ⟨_, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1 hone
  rw [finsum_eq_single _ t fun t' h => absurd (Subsingleton.elim t' t) h]
  exact Int.isUnit_iff.2 (triangleSign_eq_one_or o (hsign _ t.1.2.1 t.1.2.2.1 _ t.2.2))

end FarFloer.Signs

end
