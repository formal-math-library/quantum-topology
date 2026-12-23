/-
Generators of a vertex group of a groupoid made of cyclic pieces and edges.
-/
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Vertex groups of graphs of cyclic groups

In a groupoid let there be disjoint sets of objects, each joined by chosen morphisms whose loops
are the powers of one loop, and finitely many edges between objects of these sets.  The loops at
an object that are composed of chosen morphisms, edges and inverses lie in a subgroup with one
generator more than there are edges: along a spanning tree each piece gives one generator, and
so does each edge outside the tree.

## Main results

* `CategoryTheory.Groupoid.exists_generators_of_cyclic_pieces`
-/

open Set

namespace CategoryTheory.Groupoid

universe v u

variable {G : Type u} [Groupoid.{v} G]

/-- A loop, carried to `a` along `g`. -/
private def carry {a b : G} (g : a ⟶ b) : End b →* End a where
  toFun f := g ≫ f ≫ inv g
  map_one' := by simp [End.one_def]
  map_mul' f h := by simp [End.mul_def]

/-- **Loops composed of the morphisms of disjoint cyclic pieces and of finitely many edges
between them lie in a subgroup with one generator more than there are edges.** -/
theorem exists_generators_of_cyclic_pieces {ι κ : Type*} [Finite κ] (A : ι → Set G)
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (x y : κ → G) (δ : ∀ e, x e ⟶ y e)
    (hx : ∀ e, x e ∈ ⋃ i, A i) (hy : ∀ e, y e ∈ ⋃ i, A i)
    (M : ∀ ⦃u v : G⦄, (u ⟶ v) → Prop)
    (hcomp : ∀ ⦃u v w : G⦄ (f : u ⟶ v) (g : v ⟶ w), M f → M g → M (f ≫ g))
    (hinv : ∀ ⦃u v : G⦄ (f : u ⟶ v), M f → M (inv f))
    (hmem : ∀ ⦃u v : G⦄ (f : u ⟶ v), M f → ∃ i, u ∈ A i ∧ v ∈ A i)
    (hconn : ∀ i, ∀ u ∈ A i, ∀ v ∈ A i, ∃ f : u ⟶ v, M f)
    (hcyc : ∀ i, ∀ u ∈ A i, ∃ c : End u, ∀ f : End u, M f → f ∈ Subgroup.zpowers c)
    {a : G} (ha : a ∈ ⋃ i, A i) :
    ∃ s : Finset (End a), s.card ≤ Nat.card κ + 1 ∧ ∃ Q : ∀ ⦃u v : G⦄, (u ⟶ v) → Prop,
      (∀ ⦃u v : G⦄ (f : u ⟶ v), M f → Q f) ∧ (∀ e, Q (δ e)) ∧
      (∀ ⦃u v : G⦄ (f : u ⟶ v), Q f → Q (inv f)) ∧
      (∀ ⦃u v w : G⦄ (f : u ⟶ v) (g : v ⟶ w), Q f → Q g → Q (f ≫ g)) ∧
      ∀ f : End a, Q f → f ∈ Subgroup.closure (s : Set (End a)) := by
  classical
  cases nonempty_fintype κ
  have inv_eq : ∀ f : End a, f⁻¹ = inv f := fun _ => rfl
  have same : ∀ ⦃u : G⦄ ⦃i j : ι⦄, u ∈ A i → u ∈ A j → i = j := fun u i j hi hj =>
    by_contra fun h => disjoint_left.1 (hA h) hi hj
  let Inv : Finset κ → Finset (End a) → ∀ U : Set G, (∀ u ∈ U, a ⟶ u) → Prop := fun S s U φ =>
    s.card ≤ S.card + 1 ∧ (∃ h : a ∈ U, (φ a h : End a) ∈ Subgroup.closure (s : Set (End a))) ∧
      (∀ i, ∀ u ∈ A i, u ∈ U → A i ⊆ U) ∧
      (∀ ⦃u v : G⦄ (f : u ⟶ v), M f → ∀ hu hv,
        (φ u hu ≫ f ≫ inv (φ v hv) : End a) ∈ Subgroup.closure (s : Set (End a))) ∧
      ∀ e ∈ S, ∃ hu hv,
        (φ (x e) hu ≫ δ e ≫ inv (φ (y e) hv) : End a) ∈ Subgroup.closure (s : Set (End a))
  -- a piece reached along a morphism
  have piece : ∀ (i : ι) {b : G} (hb : b ∈ A i) (g : a ⟶ b), ∃ (c : End a)
      (φ : ∀ u ∈ A i, a ⟶ u), (∀ u hu, ∃ m : b ⟶ u, M m ∧ φ u hu = g ≫ m) ∧
      ∀ ⦃u v : G⦄ (f : u ⟶ v), M f → ∀ hu hv,
        (φ u hu ≫ f ≫ inv (φ v hv) : End a) ∈ Subgroup.zpowers c := by
    intro i b hb g
    choose m hm using hconn i b hb
    obtain ⟨c, hc⟩ := hcyc i b hb
    refine ⟨carry g c, fun u hu => g ≫ m u hu, fun u hu => ⟨_, hm u hu, rfl⟩,
      fun u v f hf hu hv => ?_⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hc (m u hu ≫ f ≫ inv (m v hv))
      (hcomp _ _ (hm u hu) (hcomp _ _ hf (hinv _ (hm v hv)))))
    refine (Subgroup.mem_zpowers_iff (G := End a)).2
      ⟨k, ((map_zpow (carry g) c k).symm.trans (congrArg (carry g) hk)).trans ?_⟩
    simp [carry]
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 ha
  obtain ⟨c₀, φ₀, hφ₀, hM₀⟩ := piece i₀ hi₀ (𝟙 a)
  -- the data grow until no edge is left at the pieces reached
  suffices key : ∀ n, ∀ S s U φ, Inv S s U φ → Fintype.card κ - S.card = n → ∃ S s U φ,
      Inv S s U φ ∧ ∀ e ∉ S, x e ∉ U ∧ y e ∉ U by
    have hzc : ∀ z ∈ Subgroup.zpowers c₀, z ∈ Subgroup.closure (({c₀} : Finset (End a)) : Set _) := by
      intro z hz
      rwa [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure]
    have h0 : Inv ∅ {c₀} (A i₀) φ₀ := by
      refine ⟨by simp, ⟨hi₀, hzc _ ?_⟩, fun i u hi hu => by rw [same hi hu],
        fun u v f hf hu hv => hzc _ (hM₀ f hf hu hv), by simp⟩
      obtain ⟨m, hm, hme⟩ := hφ₀ a hi₀
      have h := hM₀ m hm hi₀ hi₀
      simpa [hme] using h
    obtain ⟨S, s, U, φ, ⟨hs, ⟨haU, hφa⟩, hsat, hM, hS⟩, hout⟩ := key _ _ _ _ _ h0 rfl
    refine ⟨s, ?_, fun u v f => (u ∈ U ↔ v ∈ U) ∧ ∀ hu hv,
      (φ u hu ≫ f ≫ inv (φ v hv) : End a) ∈ Subgroup.closure (s : Set (End a)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card]
      exact hs.trans (Nat.add_le_add_right (Finset.card_le_univ S) 1)
    · intro u v f hf
      obtain ⟨i, hu, hv⟩ := hmem f hf
      exact ⟨⟨fun h => hsat i u hu h hv, fun h => hsat i v hv h hu⟩, hM f hf⟩
    · intro e
      by_cases he : e ∈ S
      · obtain ⟨hu, hv, h⟩ := hS e he
        exact ⟨iff_of_true hu hv, fun _ _ => h⟩
      · exact ⟨iff_of_false (hout e he).1 (hout e he).2, fun hu => absurd hu (hout e he).1⟩
    · rintro u v f ⟨hiff, hf⟩
      refine ⟨hiff.symm, fun hv hu => ?_⟩
      have h := inv_mem (hf hu hv)
      rw [inv_eq] at h
      simpa using h
    · rintro u v w f g ⟨hiff, hf⟩ ⟨hiff', hg⟩
      refine ⟨hiff.trans hiff', fun hu hw => ?_⟩
      have h := mul_mem (hg (hiff.1 hu) hw) (hf hu (hiff.1 hu))
      rw [End.mul_def] at h
      simpa using h
    · rintro f ⟨-, hf⟩
      have h := mul_mem (mul_mem hφa (hf haU haU)) (inv_mem hφa)
      rw [End.mul_def, End.mul_def, inv_eq] at h
      simpa using h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  rintro S s U φ hI hn
  obtain ⟨hs, ⟨haU, hφa⟩, hsat, hM, hS⟩ := hI
  by_cases hdone : ∀ e ∉ S, x e ∉ U ∧ y e ∉ U
  · exact ⟨S, s, U, φ, ⟨hs, ⟨haU, hφa⟩, hsat, hM, hS⟩, hdone⟩
  simp only [not_forall] at hdone
  obtain ⟨e, he, hxy⟩ := hdone
  rw [not_and_or, not_not, not_not] at hxy
  have hlt : Fintype.card κ - (insert e S).card < n := by
    have := Finset.card_le_univ (insert e S)
    rw [Finset.card_insert_of_notMem he] at this ⊢
    omega
  have hcard : ∀ c : End a, (insert c s).card ≤ (insert e S).card + 1 := fun c => by
    rw [Finset.card_insert_of_notMem he]
    exact (Finset.card_insert_le c s).trans (by omega)
  have hle : ∀ (c z : End a), z ∈ Subgroup.closure (s : Set (End a)) →
      z ∈ Subgroup.closure ((insert c s : Finset (End a)) : Set (End a)) := fun c z hz =>
    Subgroup.closure_mono (by simp) hz
  by_cases hboth : x e ∈ U ∧ y e ∈ U
  · -- an edge outside the tree
    obtain ⟨hu, hv⟩ := hboth
    refine ih _ hlt _ (insert (φ (x e) hu ≫ δ e ≫ inv (φ (y e) hv)) s) U φ ⟨hcard _,
      ⟨haU, hle _ _ hφa⟩, hsat, fun u v f hf hu' hv' => hle _ _ (hM f hf hu' hv'),
      Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨hu, hv, Subgroup.subset_closure (by simp)⟩,
        fun e' he' => ?_⟩⟩ rfl
    obtain ⟨hu', hv', h⟩ := hS e' he'
    exact ⟨hu', hv', hle _ _ h⟩
  -- an edge of the tree, to a new piece
  obtain ⟨u₀, v₀, f₀, hu₀, hv₀, hv₀A, hor⟩ : ∃ (u₀ v₀ : G) (f₀ : u₀ ⟶ v₀), u₀ ∈ U ∧ v₀ ∉ U ∧
      v₀ ∈ ⋃ i, A i ∧ ∀ (V : Set G) (φ' : ∀ u ∈ V, a ⟶ u) (H : Subgroup (End a)),
        (∃ hu hv, (φ' u₀ hu ≫ f₀ ≫ inv (φ' v₀ hv) : End a) ∈ H) →
          ∃ hu hv, (φ' (x e) hu ≫ δ e ≫ inv (φ' (y e) hv) : End a) ∈ H := by
    by_cases hu : x e ∈ U
    · exact ⟨x e, y e, δ e, hu, fun h => hboth ⟨hu, h⟩, hy e, fun _ _ _ h => h⟩
    · refine ⟨y e, x e, inv (δ e), hxy.resolve_left hu, hu, hx e, ?_⟩
      rintro V φ' H ⟨hv', hu', h⟩
      refine ⟨hu', hv', ?_⟩
      have := inv_mem h
      rw [inv_eq] at this
      simpa using this
  obtain ⟨j, hj⟩ := mem_iUnion.1 hv₀A
  obtain ⟨c, φ₁, hφ₁, hM₁⟩ := piece j hj (φ u₀ hu₀ ≫ f₀)
  let φ' : ∀ u ∈ U ∪ A j, a ⟶ u := fun u hu =>
    if h : u ∈ U then φ u h else φ₁ u (hu.resolve_left h)
  have hnew : ∀ u ∈ A j, u ∉ U := fun u hu h => hv₀ (hsat j u hu h hj)
  have hc : ∀ z ∈ Subgroup.zpowers c,
      z ∈ Subgroup.closure ((insert c s : Finset (End a)) : Set (End a)) := fun z hz => by
    rw [Subgroup.zpowers_eq_closure] at hz
    exact Subgroup.closure_mono (by simp) hz
  refine ih _ hlt _ (insert c s) (U ∪ A j) φ' ⟨hcard c, ⟨Or.inl haU, ?_⟩, ?_, ?_,
    Finset.forall_mem_insert _ _ _ |>.2 ⟨hor _ φ' _ ⟨Or.inl hu₀, Or.inr hj, ?_⟩,
      fun e' he' => ?_⟩⟩ rfl
  · simpa [φ', haU] using hle c _ hφa
  · rintro i u hi (hu | hu)
    · exact (hsat i u hi hu).trans subset_union_left
    · rw [same hi hu]
      exact subset_union_right
  · intro u v f hf hu hv
    obtain ⟨i, hiu, hiv⟩ := hmem f hf
    by_cases hU : u ∈ U
    · have hV := hsat i u hiu hU hiv
      simpa [φ', hU, hV] using hle c _ (hM f hf hU hV)
    · have hV : v ∉ U := fun h => hU (hsat i v hiv h hiu)
      simpa [φ', hU, hV] using hc _ (hM₁ f hf (hu.resolve_left hU) (hv.resolve_left hV))
  · obtain ⟨m, hm, hme⟩ := hφ₁ v₀ hj
    have h := inv_mem (hc _ (hM₁ m hm hj hj))
    rw [inv_eq] at h
    simpa [φ', hu₀, hv₀, hme] using h
  · obtain ⟨hu', hv', h⟩ := hS e' he'
    exact ⟨Or.inl hu', Or.inl hv', by simpa [φ', hu', hv'] using hle c _ h⟩

end CategoryTheory.Groupoid
