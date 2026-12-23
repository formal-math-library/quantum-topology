/-
Families of elements of a cube-shaped diagram in the Burnside category that are closed under
the correspondences of the edges.
-/
import Canon.Burnside.Bicategory
import Canon.Burnside.Cube
import Canon.Lemmas.Burnside.ChainLength
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic

/-!
# Closure under the edges of the cube

Let `F` be a diagram of the shape of the cube `2^n` in the Burnside category, that is, a lax
2-functor defined on the cube which is strictly unitary, and let `Q v` be a set of elements of
`F v` for every vertex `v`.  An element `t` of
the correspondence of a morphism `v ⟶ w` leads from its source in `F v` to its target in `F w`.
A morphism of the cube is a composite of edges, and the composition bijections of `F` write `t`
as a chain of elements of the correspondences of these edges.  So a family that the edges do
not lead out of is one that no morphism leads out of, and it is enough to test closure
properties on the edges, where the values of a functor are usually known.

The statements are relative to a family `P` that contains `Q` and is convex: the middle of a
composable pair lies in `P` when its two ends do.

## Main results

* `Burnside.Cube.source_eq_target_of_endo`: an element of the correspondence of an endomorphism
  has equal source and target.
* `Burnside.Cube.target_mem_of_edges`: a family closed in `P` under the correspondences of the
  edges, from sources to targets, is closed in `P` under those of all morphisms.
* `Burnside.Cube.source_mem_of_edges`: the same from targets to sources.
* `Burnside.Cube.convex_diff_of_target_mem`, `Burnside.Cube.convex_diff_of_source_mem`: the
  complement, in a convex family, of a family closed in it is convex.
-/

universe u

open CategoryTheory Function

namespace Burnside

namespace Cube

variable {n : ℕ} (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u})

/-- An element of a correspondence that is equal to an identity correspondence has equal source
and target. -/
theorem source_eq_target_of_eq_id {X : FiniteSet.{u}} (A : Correspondence X X)
    (h : A = Correspondence.id X) (t : A.carrier) : A.source t = A.target t := by
  subst h
  rfl

/-- An element of the correspondence that `F` gives to a morphism from a vertex to itself has
equal source and target. -/
theorem source_eq_target_of_endo (v : Cube n) (f : v ⟶ v) (t : (F.map f.toLoc).carrier) :
    (F.map f.toLoc).source t = (F.map f.toLoc).target t :=
  source_eq_target_of_eq_id _ (F.map_id ⟨v⟩) t

/-- A vertex from which a morphism leads to a different vertex has a coordinate `1` that is `0`
at the other vertex. -/
theorem exists_coord_of_ne {v w : Cube n} (f : v ⟶ w) (h : v ≠ w) :
    ∃ i, v.vertex i = true ∧ w.vertex i = false := by
  by_contra hno
  apply h
  obtain ⟨vv⟩ := v
  obtain ⟨ww⟩ := w
  congr 1
  funext i
  have hle : ww i ≤ vv i := f.down.down i
  by_contra hne
  have key : ∀ a b : Bool, b ≤ a → ¬ a = b → a = true ∧ b = false := by decide
  exact hno ⟨i, key _ _ hle hne⟩

/-- Changing a coordinate `1` of a vertex to `0` lowers the number of coordinates `1`. -/
theorem weight_update_lt {v : Cube n} {i : Fin n} (hi : v.vertex i = true) :
    weight (⟨update v.vertex i false⟩ : Cube n) < weight v := by
  unfold weight
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, by simpa using hi, by simp⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_cases hki : k = i
    · subst hki
      simp at hk
    · rwa [update_of_ne hki] at hk

section Closed

variable {F}
variable {P Q : ∀ v : Cube n, Set (F.obj ⟨v⟩).carrier}

/-- **Closure under the edges, forwards.**  Let `Q ⊆ P` be families of elements of a diagram
`F` on the cube, `P` convex.  If no element of the correspondence of an edge leads from `Q` to
an element of `P` outside `Q`, then no element of the correspondence of any morphism does. -/
theorem target_mem_of_edges (hQP : ∀ v, Q v ⊆ P v)
    (hconv : ∀ {u v w : Cube n} (f : u ⟶ v) (g : v ⟶ w)
      (p : (F.map f.toLoc ≫ F.map g.toLoc).carrier), (F.map f.toLoc).source p.1.2 ∈ P u →
      (F.map g.toLoc).target p.1.1 ∈ P w → (F.map f.toLoc).target p.1.2 ∈ P v)
    (hedge : ∀ (s : Fin n → Bool) (c : Fin n), s c = false →
      ∀ (f : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨⟨s⟩⟩) (t : (F.map f).carrier),
        (F.map f).source t ∈ Q ⟨update s c true⟩ → (F.map f).target t ∈ P ⟨s⟩ →
          (F.map f).target t ∈ Q ⟨s⟩)
    {v w : Cube n} (f : v ⟶ w) (t : (F.map f.toLoc).carrier)
    (hs : (F.map f.toLoc).source t ∈ Q v) (ht : (F.map f.toLoc).target t ∈ P w) :
    (F.map f.toLoc).target t ∈ Q w := by
  -- the hypothesis on edges, for an edge whose upper vertex is only known up to equality
  have hedge' : ∀ (v u : Cube n) (c : Fin n), u.vertex c = false →
      v.vertex = update u.vertex c true → ∀ (g : v ⟶ u) (t : (F.map g.toLoc).carrier),
      (F.map g.toLoc).source t ∈ Q v → (F.map g.toLoc).target t ∈ P u →
        (F.map g.toLoc).target t ∈ Q u := by
    rintro ⟨vv⟩ ⟨uu⟩ c hu hv g t h1 h2
    dsimp only at hu hv
    subst hv
    exact hedge uu c hu g.toLoc t h1 h2
  induction hm : weight v using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    by_cases hvw : v = w
    · subst hvw
      rw [← source_eq_target_of_endo F v f t]
      exact hs
    · obtain ⟨i, hvi, hwi⟩ := exists_coord_of_ne f hvw
      let u : Cube n := ⟨update v.vertex i false⟩
      have g : v ⟶ u := ⟨⟨fun k => by
        show update v.vertex i false k ≤ v.vertex k
        by_cases hk : k = i
        · subst hk
          rw [update_self]
          exact Bool.false_le _
        · rw [update_of_ne hk]⟩⟩
      have h : u ⟶ w := ⟨⟨fun k => by
        show w.vertex k ≤ update v.vertex i false k
        by_cases hk : k = i
        · subst hk
          rw [update_self, hwi]
        · rw [update_of_ne hk]
          exact f.down.down k⟩⟩
      let p : (F.map g.toLoc ≫ F.map h.toLoc).carrier :=
        (F.mapComp g.toLoc h.toLoc).toEquiv.symm t
      have hpt : (F.mapComp g.toLoc h.toLoc).toEquiv p = t := Equiv.apply_symm_apply _ _
      have hsrc : (F.map g.toLoc).source p.1.2 = (F.map f.toLoc).source t := by
        rw [← hpt]
        exact ((F.mapComp g.toLoc h.toLoc).source_comm p).symm
      have htgt : (F.map h.toLoc).target p.1.1 = (F.map f.toLoc).target t := by
        rw [← hpt]
        exact ((F.mapComp g.toLoc h.toLoc).target_comm p).symm
      have hmidP : (F.map g.toLoc).target p.1.2 ∈ P u :=
        hconv g h p (hsrc ▸ hQP v hs) (htgt ▸ ht)
      have hvu : v.vertex = update u.vertex i true := by
        show v.vertex = update (update v.vertex i false) i true
        rw [update_idem, ← hvi, update_eq_self]
      have hmidQ : (F.map g.toLoc).target p.1.2 ∈ Q u :=
        hedge' v u i (update_self i false v.vertex) hvu g p.1.2 (hsrc ▸ hs) hmidP
      have key := ih (weight u) (hm ▸ weight_update_lt hvi) h p.1.1 (p.2 ▸ hmidQ)
        (htgt ▸ ht) rfl
      rw [htgt] at key
      exact key

/-- The number of coordinates `0` of a vertex. -/
def coweight (v : Cube n) : ℕ := (Finset.univ.filter fun i => v.vertex i = false).card

/-- Changing a coordinate `0` of a vertex to `1` lowers the number of coordinates `0`. -/
theorem coweight_update_lt {v : Cube n} {i : Fin n} (hi : v.vertex i = false) :
    coweight (⟨update v.vertex i true⟩ : Cube n) < coweight v := by
  unfold coweight
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, by simpa using hi, by simp⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_cases hki : k = i
    · subst hki
      simp at hk
    · rwa [update_of_ne hki] at hk

/-- **Closure under the edges, backwards.**  Let `Q ⊆ P` be families of elements of a diagram
`F` on the cube, `P` convex.  If no element of the correspondence of an edge leads to `Q` from
an element of `P` outside `Q`, then no element of the correspondence of any morphism does. -/
theorem source_mem_of_edges (hQP : ∀ v, Q v ⊆ P v)
    (hconv : ∀ {u v w : Cube n} (f : u ⟶ v) (g : v ⟶ w)
      (p : (F.map f.toLoc ≫ F.map g.toLoc).carrier), (F.map f.toLoc).source p.1.2 ∈ P u →
      (F.map g.toLoc).target p.1.1 ∈ P w → (F.map f.toLoc).target p.1.2 ∈ P v)
    (hedge : ∀ (s : Fin n → Bool) (c : Fin n), s c = false →
      ∀ (f : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨⟨s⟩⟩) (t : (F.map f).carrier),
        (F.map f).target t ∈ Q ⟨s⟩ → (F.map f).source t ∈ P ⟨update s c true⟩ →
          (F.map f).source t ∈ Q ⟨update s c true⟩)
    {v w : Cube n} (f : v ⟶ w) (t : (F.map f.toLoc).carrier)
    (ht : (F.map f.toLoc).target t ∈ Q w) (hs : (F.map f.toLoc).source t ∈ P v) :
    (F.map f.toLoc).source t ∈ Q v := by
  induction hm : coweight w using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    by_cases hvw : v = w
    · subst hvw
      rw [source_eq_target_of_endo F v f t]
      exact ht
    · obtain ⟨i, hvi, hwi⟩ := exists_coord_of_ne f hvw
      let u : Cube n := ⟨update w.vertex i true⟩
      have g : v ⟶ u := ⟨⟨fun k => by
        show update w.vertex i true k ≤ v.vertex k
        by_cases hk : k = i
        · subst hk
          rw [update_self, hvi]
        · rw [update_of_ne hk]
          exact f.down.down k⟩⟩
      have h : u ⟶ w := ⟨⟨fun k => by
        show w.vertex k ≤ update w.vertex i true k
        by_cases hk : k = i
        · subst hk
          rw [update_self]
          exact Bool.le_true _
        · rw [update_of_ne hk]⟩⟩
      let p : (F.map g.toLoc ≫ F.map h.toLoc).carrier :=
        (F.mapComp g.toLoc h.toLoc).toEquiv.symm t
      have hpt : (F.mapComp g.toLoc h.toLoc).toEquiv p = t := Equiv.apply_symm_apply _ _
      have hsrc : (F.map g.toLoc).source p.1.2 = (F.map f.toLoc).source t := by
        rw [← hpt]
        exact ((F.mapComp g.toLoc h.toLoc).source_comm p).symm
      have htgt : (F.map h.toLoc).target p.1.1 = (F.map f.toLoc).target t := by
        rw [← hpt]
        exact ((F.mapComp g.toLoc h.toLoc).target_comm p).symm
      have hmidP : (F.map g.toLoc).target p.1.2 ∈ P u :=
        hconv g h p (hsrc ▸ hs) (htgt ▸ hQP w ht)
      have hmidQ : (F.map h.toLoc).source p.1.1 ∈ Q u := by
        obtain ⟨ww⟩ := w
        exact hedge ww i hwi h.toLoc p.1.1 (htgt ▸ ht) (p.2 ▸ hmidP)
      have key := ih (coweight u) (hm ▸ coweight_update_lt hwi) g p.1.2 (p.2 ▸ hmidQ)
        (hsrc ▸ hs) rfl
      rw [hsrc] at key
      exact key

/-- The complement, in a convex family, of a family closed forwards in it is convex. -/
theorem convex_diff_of_target_mem
    (hconv : ∀ {u v w : Cube n} (f : u ⟶ v) (g : v ⟶ w)
      (p : (F.map f.toLoc ≫ F.map g.toLoc).carrier), (F.map f.toLoc).source p.1.2 ∈ P u →
      (F.map g.toLoc).target p.1.1 ∈ P w → (F.map f.toLoc).target p.1.2 ∈ P v)
    (hclosed : ∀ {v w : Cube n} (f : v ⟶ w) (t : (F.map f.toLoc).carrier),
      (F.map f.toLoc).source t ∈ Q v → (F.map f.toLoc).target t ∈ P w →
        (F.map f.toLoc).target t ∈ Q w)
    {u v w : Cube n} (f : u ⟶ v) (g : v ⟶ w) (p : (F.map f.toLoc ≫ F.map g.toLoc).carrier)
    (hs : (F.map f.toLoc).source p.1.2 ∈ P u \ Q u)
    (ht : (F.map g.toLoc).target p.1.1 ∈ P w \ Q w) :
    (F.map f.toLoc).target p.1.2 ∈ P v \ Q v :=
  ⟨hconv f g p hs.1 ht.1, fun hmid => ht.2 (hclosed g p.1.1 (p.2 ▸ hmid) ht.1)⟩

/-- The complement, in a convex family, of a family closed backwards in it is convex. -/
theorem convex_diff_of_source_mem
    (hconv : ∀ {u v w : Cube n} (f : u ⟶ v) (g : v ⟶ w)
      (p : (F.map f.toLoc ≫ F.map g.toLoc).carrier), (F.map f.toLoc).source p.1.2 ∈ P u →
      (F.map g.toLoc).target p.1.1 ∈ P w → (F.map f.toLoc).target p.1.2 ∈ P v)
    (hclosed : ∀ {v w : Cube n} (f : v ⟶ w) (t : (F.map f.toLoc).carrier),
      (F.map f.toLoc).target t ∈ Q w → (F.map f.toLoc).source t ∈ P v →
        (F.map f.toLoc).source t ∈ Q v)
    {u v w : Cube n} (f : u ⟶ v) (g : v ⟶ w) (p : (F.map f.toLoc ≫ F.map g.toLoc).carrier)
    (hs : (F.map f.toLoc).source p.1.2 ∈ P u \ Q u)
    (ht : (F.map g.toLoc).target p.1.1 ∈ P w \ Q w) :
    (F.map f.toLoc).target p.1.2 ∈ P v \ Q v :=
  ⟨hconv f g p hs.1 ht.1, fun hmid => hs.2 (hclosed f p.1.2 hmid hs.1)⟩

end Closed

end Cube

end Burnside
