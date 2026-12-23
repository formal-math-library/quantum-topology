/-
Gluing spatial refinements of a diagram in the Burnside category.
-/
import Canon.Lemmas.Burnside.CoherentRelative

/-!
# Gluing spatial refinements

Let `F` be a strictly unitary lax 2-functor from a category `C` to the Burnside category. The
collections of little boxes of a spatial refinement of `F` on the chains form a coherent
family, and they determine the collections on all sequences of composable morphisms.

Let a set of objects of `C` contain the source of every morphism whose target it contains.
Spatial refinements of `F` of the same dimension can then be glued: there is a spatial
refinement with the little boxes of a first one on the sequences that end in the set, with the
little boxes of a second one on the sequences that start outside the set, and with the little
boxes of a third one on the sequences between the objects in a relation whose chains consist
of one morphism. The little boxes on the other sequences that lead from the set to its
complement are chosen by the inductive construction of a coherent family.

## Main definitions

* `Burnside.SpatialRefinement.chainBoxes R n`: the collections of little boxes of `R` on the
  chains of length at most `n`.

## Main results

* `Burnside.SpatialRefinement.coherent_chainBoxes`: they form a coherent family.
* `Burnside.SpatialRefinement.boxes_eq_of_chains`: two spatial refinements with the same little
  boxes on the chains between objects in a given relation have the same little boxes on all
  sequences between such objects.
* `Burnside.SpatialRefinement.boxes_lower_upper_of_length_red_eq_zero`: a sequence of
  identities has the full boxes.
* `Burnside.exists_spatialRefinement_glue`: gluing spatial refinements.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory BoxMap HomotopyCoherentDiagram

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}

namespace SpatialRefinement

variable (R : SpatialRefinement F k)

/-- The collections of little boxes of a spatial refinement on the chains of length at most
`n`. -/
def chainBoxes (n : ℕ) : BoxFamily F k n :=
  fun _ _ p _ t => R.boxes p fun j => t j

/-- The collections of little boxes of a spatial refinement on the chains form a coherent
family. -/
theorem coherent_chainBoxes (n : ℕ) : Coherent F k (R.chainBoxes n) := by
  refine ⟨fun x y p hp => ?_, fun x y p hp t t' h => ?_, ?_, ?_⟩
  · exact (R.boxes p).continuous.comp (continuous_pi fun j => continuous_apply _)
  · exact congrArg (R.boxes p) (funext fun j => h j (by have := j.2; omega))
  · rintro x z P hP t e ⟨y, p, q, hp, hq, h, ht, rfl⟩
    subst h
    exact boxes_zero_comp_of_noIdentity R.boxes (fun p f g q t _ ht => R.boxes_zero p f g q t ht)
      p q t hp.1 hq.1 (Nat.pos_iff_ne_zero.1 hp.2.1) (Nat.pos_iff_ne_zero.1 hq.2.1) ht
  · rintro w z' P hP t e ⟨x, y, z, p, f, g, q, hP', h, ht, rfl⟩
    subst h
    exact R.boxes_one p f g q t ht

/-- The collection of little boxes of a sequence of composable morphisms in a spatial
refinement is that of the sequence without its identities. -/
theorem boxes_eq_boxes_red {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) :
    R.boxes p (fun j => t j) =
      relabel (castHom F (composePath_red p)) (R.boxes (red p) fun l => par t p l) :=
  boxes_eq_red R.boxes (fun q t => R.boxes_id_first q t)
    (fun p q t hp hq => R.boxes_id_middle p q t hp hq) (fun p t => R.boxes_id_last p t) p t

/-- Two spatial refinements have the same collection of little boxes on a sequence with no
morphism. -/
theorem boxes_eq_of_length_eq_zero (R' : SpatialRefinement F k) :
    ∀ {x y : C} (q : Quiver.Path x y), q.length = 0 →
      ∀ s : Fin (q.length - 1) → unitInterval, R.boxes q s = R'.boxes q s
  | _, _, .nil, _, s => (R.boxes_nil _ s).trans (R'.boxes_nil _ s).symm
  | _, _, .cons _ _, h, _ => absurd h (Nat.succ_ne_zero _)

/-- **The little boxes on the chains determine the little boxes.** Let the sequences of
composable non-identity morphisms of `C` have length at most `m`, and let `T` be a relation
between the objects of `C`. Two spatial refinements with the same collections of little boxes
on the chains from `x` to `y` for all `x` and `y` with `T x y` have the same collections on all
sequences of composable morphisms from `x` to `y` for such `x` and `y`. -/
theorem boxes_eq_of_chains {m : ℕ} (hC : ChainLengthLE C m) (R' : SpatialRefinement F k)
    (T : C → C → Prop)
    (h : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), IsChain m p → T x y →
      ∀ t : ℕ → unitInterval, R.boxes p (fun j => t j) = R'.boxes p fun j => t j)
    {x y : C} (P : Quiver.Path x y) (hT : T x y) : R.boxes P = R'.boxes P := by
  refine ContinuousMap.ext fun s => ?_
  obtain ⟨t, rfl⟩ := exists_eq_restrict s
  rw [R.boxes_eq_boxes_red P t, R'.boxes_eq_boxes_red P t]
  by_cases h0 : 0 < (red P).length
  · rw [h (red P) (hC.isChain (noIdentity_red P) h0) hT (par t P)]
  · rw [R.boxes_eq_of_length_eq_zero R' (red P) (by omega)]

/-- The collection of little boxes of a sequence of composable morphisms that are all
identities consists of the full boxes. -/
theorem boxes_lower_upper_of_length_red_eq_zero {x y : C} (p : Quiver.Path x y)
    (h : (red p).length = 0) (s : Fin (p.length - 1) → unitInterval)
    (a : (F.map (composePath p).toLoc).carrier) :
    (R.boxes p s).lower a = 0 ∧ (R.boxes p s).upper a = 1 := by
  have key : ∀ {x y : C} (q : Quiver.Path x y), q.length = 0 →
      ∀ (s : Fin (q.length - 1) → unitInterval) (b : (F.map (composePath q).toLoc).carrier),
        (R.boxes q s).lower b = 0 ∧ (R.boxes q s).upper b = 1 := by
    intro x y q hq s b
    cases q with
    | nil =>
      rw [R.boxes_nil]
      exact ⟨rfl, rfl⟩
    | cons _ _ => exact absurd hq (Nat.succ_ne_zero _)
  obtain ⟨t, rfl⟩ := exists_eq_restrict s
  rw [R.boxes_eq_boxes_red p t]
  exact key (red p) h _ _

end SpatialRefinement

/-- A set of objects that contains the source of every morphism whose target it contains
contains the first object of every sequence of composable morphisms whose last object it
contains. -/
theorem of_path_of_forall_hom {c : C → Prop} (hc : ∀ ⦃x y : C⦄, (x ⟶ y) → c y → c x) :
    ∀ {x y : C}, Quiver.Path x y → c y → c x
  | _, _, .nil, h => h
  | _, _, .cons p f, h => of_path_of_forall_hom hc p (hc f h)

/-- **Gluing spatial refinements.** Let the sequences of composable non-identity morphisms
of `C` have length at most `m ≤ k`, let `c` be a set of objects of `C` that contains the source
of every morphism whose target it contains, and let `V` be a relation from objects in `c` to
objects outside `c` such that a sequence of composable non-identity morphisms between related
objects has at most one morphism. For three `k`-dimensional spatial refinements `R₁`, `R₀` and
`Rv` of `F` there is a `k`-dimensional spatial refinement of `F` that has the collections of
little boxes of `R₁` on the sequences of composable morphisms that end in `c`, those of `R₀` on
the sequences that start outside `c`, and those of `Rv` on the sequences between related
objects. -/
theorem exists_spatialRefinement_glue {m : ℕ} (hC : ChainLengthLE C m) (hk : m ≤ k)
    (c : C → Prop) (hc : ∀ ⦃x y : C⦄, (x ⟶ y) → c y → c x) (V : C → C → Prop)
    (hV : ∀ ⦃x y : C⦄, V x y → c x ∧ ¬ c y)
    (hVl : ∀ ⦃x y z : C⦄, (x ⟶ y) → (y ⟶ z) → V x z → ¬ c y → V x y)
    (hVr : ∀ ⦃x y z : C⦄, (x ⟶ y) → (y ⟶ z) → V x z → c y → V y z)
    (hV1 : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), NoIdentity p → V x y → p.length ≤ 1)
    (R₁ R₀ Rv : SpatialRefinement F k) :
    ∃ R : SpatialRefinement F k,
      (∀ ⦃x y : C⦄ (P : Quiver.Path x y), c y → R.boxes P = R₁.boxes P) ∧
      (∀ ⦃x y : C⦄ (P : Quiver.Path x y), ¬ c x → R.boxes P = R₀.boxes P) ∧
      ∀ ⦃x y : C⦄ (P : Quiver.Path x y), V x y → R.boxes P = Rv.boxes P := by
  classical
  have hpath : ∀ {x y : C}, Quiver.Path x y → c y → c x := of_path_of_forall_hom hc
  let Q : ∀ ⦃x y : C⦄, Quiver.Path x y → Prop := fun x y _ => V x y ∨ c y ∨ ¬ c x
  have hQ : PathClosed Q := by
    refine ⟨fun x y z p q h => ?_, fun x y z p q h => ?_, fun w x y z z' p f g q h => h⟩
    · rcases h with h | h | h
      · by_cases hy : c y
        · exact Or.inr (Or.inl hy)
        · exact Or.inl (hVl (composePath p) (composePath q) h hy)
      · exact Or.inr (Or.inl (hpath q h))
      · exact Or.inr (Or.inr h)
    · rcases h with h | h | h
      · by_cases hy : c y
        · exact Or.inl (hVr (composePath p) (composePath q) h hy)
        · exact Or.inr (Or.inr hy)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr fun hy => h (hpath p hy))
  let E₀ : BoxFamily F k m := fun x y p hp t =>
    if V x y then Rv.chainBoxes m p hp t
    else if c y then R₁.chainBoxes m p hp t else R₀.chainBoxes m p hp t
  have hv : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hp : IsChain m p), V x y →
      E₀ p hp = Rv.chainBoxes m p hp := fun x y p hp h => funext fun t => if_pos h
  have h₁ : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hp : IsChain m p), c y →
      E₀ p hp = R₁.chainBoxes m p hp := fun x y p hp hy => funext fun t =>
    (if_neg fun h => (hV h).2 hy).trans (if_pos hy)
  have h₀ : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hp : IsChain m p), ¬ c x →
      E₀ p hp = R₀.chainBoxes m p hp := fun x y p hp hx => funext fun t =>
    (if_neg fun h => hx (hV h).1).trans (if_neg fun hy => hx (hpath p hy))
  have hE₀ : CoherentOn Q E₀ := by
    refine ⟨fun x y p hp _ => ?_, fun x y p hp _ t t' h => ?_, ?_, ?_⟩
    · by_cases hxy : V x y
      · rw [hv p hp hxy]
        exact (Rv.coherent_chainBoxes m).continuous p hp
      · by_cases hy : c y
        · rw [h₁ p hp hy]
          exact (R₁.coherent_chainBoxes m).continuous p hp
        · have hfun : E₀ p hp = R₀.chainBoxes m p hp := funext fun t =>
            (if_neg hxy).trans (if_neg hy)
          rw [hfun]
          exact (R₀.coherent_chainBoxes m).continuous p hp
    · by_cases hxy : V x y
      · rw [hv p hp hxy]
        exact (Rv.coherent_chainBoxes m).dep p hp t t' h
      · by_cases hy : c y
        · rw [h₁ p hp hy]
          exact (R₁.coherent_chainBoxes m).dep p hp t t' h
        · have hfun : E₀ p hp = R₀.chainBoxes m p hp := funext fun t =>
            (if_neg hxy).trans (if_neg hy)
          rw [hfun]
          exact (R₀.coherent_chainBoxes m).dep p hp t t' h
    · rintro x z P hP hQP t e ⟨y, p, q, hp, hq, h, ht, rfl⟩
      rcases hQP with hxz | hz | hx
      · have h1 := hV1 P hP.1 hxz
        have hlen := congrArg Quiver.Path.length h
        rw [Quiver.Path.length_comp] at hlen
        have := hp.2.1
        have := hq.2.1
        omega
      · rw [h₁ P hP hz, h₁ q hq hz, h₁ p hp (hpath q hz)]
        exact (R₁.coherent_chainBoxes m).zero' P p q hP hp hq h t ht
      · rw [h₀ P hP hx, h₀ q hq fun hy => hx (hpath p hy), h₀ p hp hx]
        exact (R₀.coherent_chainBoxes m).zero' P p q hP hp hq h t ht
    · rintro w z' P hP hQP t e ⟨x, y, z, p, f, g, q, hP', h, ht, rfl⟩
      rcases hQP with hxz | hz | hx
      · have h1 := hV1 P hP.1 hxz
        have hlen := congrArg Quiver.Path.length h
        simp only [Quiver.Path.length_comp, Quiver.Path.length_cons,
          Quiver.Path.length_toPath] at hlen
        omega
      · rw [h₁ P hP hz, h₁ _ hP' hz]
        exact (R₁.coherent_chainBoxes m).one' P p f g q hP hP' h t ht
      · rw [h₀ P hP hx, h₀ _ hP' hx]
        exact (R₀.coherent_chainBoxes m).one' P p f g q hP hP' h t ht
  obtain ⟨R, hR⟩ := exists_spatialRefinement_of_coherentOn hC hk hQ hE₀
  refine ⟨R, fun x y P hy => ?_, fun x y P hx => ?_, fun x y P hxy => ?_⟩
  · refine R.boxes_eq_of_chains hC R₁ (fun _ y => c y) (fun x y p hp hy t => ?_) P hy
    rw [hR p hp (Or.inr (Or.inl hy)) t, h₁ p hp hy]
    rfl
  · refine R.boxes_eq_of_chains hC R₀ (fun x _ => ¬ c x) (fun x y p hp hx t => ?_) P hx
    rw [hR p hp (Or.inr (Or.inr hx)) t, h₀ p hp hx]
    rfl
  · refine R.boxes_eq_of_chains hC Rv V (fun x y p hp hxy t => ?_) P hxy
    rw [hR p hp (Or.inl hxy) t, hv p hp hxy]
    rfl

end Burnside
