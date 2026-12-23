import Canon.Lemmas.FareySet.CombingConfluence
import Canon.Lemmas.FareySet.CombingTermination
import Canon.Lemmas.Holonomy.CombingPotential
import Mathlib.Logic.Relation

/-!
# Holonomy of diagonal exchanges

Suppose that every ideal triangulation `T` of a Farey set carries an object `ob T` of a category,
every diagonal exchange an isomorphism `flip T T' i`, and every re-indexing an isomorphism
`re T T' α`. This file proves that these isomorphisms extend in exactly one way to a family of
isomorphisms `Φ T T'` between the objects of any two triangulations, compatible with composition,
as soon as they satisfy the following relations: the re-indexing isomorphisms compose, a diagonal
exchange followed by the diagonal exchange back is the identity, diagonal exchanges commute with
re-indexing, diagonal exchanges in distant edges commute, and the five diagonal exchanges of a
pentagon compose to the transposition of two indices.

The proof combs the triangulations towards a base triangulation
(`FareySet.IdealTriangulation.Combing`) and applies the existence of a potential on a combed
graph (`CombingPotential.HolonomyGraph.IsCombed.existsUnique_family`).

## Main definitions and results

* `FareySet.IdealTriangulation.FlipRelations`: the relations.
* `FareySet.IdealTriangulation.Combing.existsUnique_holonomy`: the extension theorem, for a
  combing whose steps terminate.
* `FareySet.IdealTriangulation.existsUnique_holonomy`: the extension theorem, for a surface with
  finitely many edges.
* `FareySet.IdealTriangulation.exists_reflTransGen_isFlip`: on a surface with finitely many
  edges, any two triangulations are joined by a chain of diagonal exchanges, up to a re-indexing.
* `FareySet.IdealTriangulation.exists_reflTransGen_isFlip_label`: the same for a triangulation
  of a surface and a triangulation of another surface with the same Farey set.
-/

open CategoryTheory

namespace FareySet

namespace IdealTriangulation

universe u₁ u₂ u₃ v w

variable {S : Type*} [TopologicalSpace S] {G : Type u₁} {C : Type u₂} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type u₃}

variable [DecidableEq ι] {𝒞 : Type v} [Category.{w} 𝒞]

/-- The relations between isomorphisms `flip T T' i` attached to the diagonal exchanges and
isomorphisms `re T T' α` attached to the re-indexings of ideal triangulations: the re-indexing
isomorphisms compose; a diagonal exchange and the diagonal exchange back are inverse to each
other; diagonal exchanges commute with re-indexing; diagonal exchanges in two distant edges
commute; and around a pentagon cut by lifts of the edges `i` and `k`, the diagonal exchanges in
`k`, `i` followed by the transposition of `i` and `k` agree with the diagonal exchanges in `i`,
`k`, `i`. -/
structure FlipRelations (ob : IdealTriangulation G p cusp ι → 𝒞)
    (flip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i → (ob T ≅ ob T'))
    (re : ∀ (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι), T' = T.reindex α →
      (ob T ≅ ob T')) : Prop where
  /-- The re-indexing isomorphisms compose. -/
  re_trans : ∀ (T T' T'' : IdealTriangulation G p cusp ι) (α β : Equiv.Perm ι)
    (h : T' = T.reindex α) (h' : T'' = T'.reindex β) (h'' : T'' = T.reindex (α * β)),
    re T T' α h ≪≫ re T' T'' β h' = re T T'' (α * β) h''
  /-- A diagonal exchange and the diagonal exchange back are inverse to each other. -/
  flip_symm : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i)
    (h' : T'.IsFlip T i), flip T T' i h ≪≫ flip T' T i h' = Iso.refl _
  /-- Diagonal exchanges commute with re-indexing. -/
  flip_reindex : ∀ (T T' U U' : IdealTriangulation G p cusp ι) (i : ι) (α : Equiv.Perm ι)
    (h : T.IsFlip T' i) (hU : U = T.reindex α) (hU' : U' = T'.reindex α)
    (h' : U.IsFlip U' (α.symm i)),
    re T U α hU ≪≫ flip U U' (α.symm i) h' = flip T T' i h ≪≫ re T' U' α hU'
  /-- Diagonal exchanges in two distant edges commute. -/
  flip_distant : ∀ (T T₁ T₂ T₁₂ : IdealTriangulation G p cusp ι) (i k : ι) (h₁ : T.IsFlip T₁ k)
    (h₂ : T.IsFlip T₂ i) (h₁₂ : T₁.IsFlip T₁₂ i) (h₂₁ : T₂.IsFlip T₁₂ k), k ≠ i →
    T.Distant i k → flip T T₁ k h₁ ≪≫ flip T₁ T₁₂ i h₁₂ = flip T T₂ i h₂ ≪≫ flip T₂ T₁₂ k h₂₁
  /-- The pentagon relation. -/
  flip_pentagon : ∀ (T T₁ T₂ T₂₁ P P' : IdealTriangulation G p cusp ι) (i k : ι)
    (p₁ p₂ p₃ p₄ p₅ : C) (h₁ : T.IsFlip T₁ k) (h₂ : T.IsFlip T₂ i) (h₁₂ : T₁.IsFlip P i)
    (h₂₁ : T₂.IsFlip T₂₁ k) (hP : P' = P.reindex (Equiv.swap i k)) (h₃ : T₂₁.IsFlip P' i),
    k ≠ i → T.IsPentagonOf i k p₁ p₂ p₃ p₄ p₅ →
    flip T T₁ k h₁ ≪≫ flip T₁ P i h₁₂ ≪≫ re P P' (Equiv.swap i k) hP =
      flip T T₂ i h₂ ≪≫ flip T₂ T₂₁ k h₂₁ ≪≫ flip T₂₁ P' i h₃

namespace Combing

/-- The graph of ideal triangulations and diagonal exchanges, with the holonomies given by
`flip`, the transports given by `re`, and the steps of the combing `D`. -/
noncomputable abbrev holonomyGraph (D : Combing G p cusp ι) (ob : IdealTriangulation G p cusp ι → 𝒞)
    (flip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i → (ob T ≅ ob T'))
    (re : ∀ (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι), T' = T.reindex α →
      (ob T ≅ ob T')) :
    CombingPotential.HolonomyGraph (IdealTriangulation G p cusp ι) 𝒞 where
  ob := ob
  Adj T T' := ∃ i, T.IsFlip T' i
  hol T T' h := flip T T' h.choose h.choose_spec
  Sim T T' := ∃ α : Equiv.Perm ι, T' = T.reindex α
  tr T T' h := re T T' h.choose h.choose_spec
  Step := D.Step
  base := D.base

variable (D : Combing G p cusp ι) {ob : IdealTriangulation G p cusp ι → 𝒞}
  {flip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i → (ob T ≅ ob T')}
  {re : ∀ (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι), T' = T.reindex α →
    (ob T ≅ ob T')}

omit [DecidableEq ι] in
/-- The holonomy of an edge of the graph is the isomorphism of the diagonal exchange. -/
theorem holonomyGraph_hol {T T' : IdealTriangulation G p cusp ι} {i : ι} (hf : T.IsFlip T' i)
    (h : ∃ i, T.IsFlip T' i) :
    (D.holonomyGraph ob flip re).hol T T' h = flip T T' i hf := by
  have key : ∀ (i' : ι) (hf' : T.IsFlip T' i'), flip T T' i' hf' = flip T T' i hf := by
    intro i' hf'
    obtain rfl := hf'.index_unique hf
    rfl
  exact key _ h.choose_spec

omit [DecidableEq ι] in
/-- The transport between two triangulations is the isomorphism of the re-indexing. -/
theorem holonomyGraph_tr {T T' : IdealTriangulation G p cusp ι} {α : Equiv.Perm ι}
    (hα : T' = T.reindex α) (h : ∃ α : Equiv.Perm ι, T' = T.reindex α) :
    (D.holonomyGraph ob flip re).tr T T' h = re T T' α hα := by
  have key : ∀ (α' : Equiv.Perm ι) (hα' : T' = T.reindex α'), re T T' α' hα' = re T T' α hα := by
    intro α' hα'
    obtain rfl := (reindex_eq_reindex_iff T α' α).mp (hα'.symm.trans hα)
    rfl
  exact key _ h.choose_spec

/-- The graph of ideal triangulations is combed, provided the isomorphisms of the diagonal
exchanges and of the re-indexings satisfy the relations and steps terminate. -/
theorem isCombed_holonomyGraph (hR : FlipRelations ob flip re)
    (hWF : WellFounded fun T' T : IdealTriangulation G p cusp ι => D.Step T T') :
    (D.holonomyGraph ob flip re).IsCombed := by
  have sim_refl : ∀ T : IdealTriangulation G p cusp ι, ∃ α : Equiv.Perm ι, T = T.reindex α :=
    fun T => ⟨1, (reindex_one T).symm⟩
  have re_one : ∀ (T : IdealTriangulation G p cusp ι) (h : T = T.reindex 1),
      re T T 1 h = Iso.refl _ := by
    intro T h
    have h1 := hR.re_trans T T T 1 1 h h (by rw [mul_one]; exact h)
    have h2 : re T T (1 * 1) (by rw [mul_one]; exact h) = re T T 1 h := by
      congr 1
    rw [h2] at h1
    ext
    have h3 : (re T T 1 h).hom ≫ (re T T 1 h).hom = 𝟙 _ ≫ (re T T 1 h).hom := by
      rw [Category.id_comp, ← Iso.trans_hom, h1]
    exact (cancel_mono _).mp h3
  refine
    { sim_symm := ?_
      tr_trans := ?_
      step_adj := ?_
      step_unique := ?_
      step_wf := hWF
      normal_sim := ?_
      step_sim := ?_
      hol_symm := ?_
      local_confluence := ?_ }
  · rintro T T' ⟨α, rfl⟩
    exact ⟨α⁻¹, by rw [reindex_reindex, mul_inv_cancel, reindex_one]⟩
  · rintro T T' T'' h₁ h₂ h₃
    obtain ⟨α, hα⟩ := id h₁
    obtain ⟨β, hβ⟩ := id h₂
    have hαβ : T'' = T.reindex (α * β) := by rw [hβ, hα, reindex_reindex]
    rw [D.holonomyGraph_tr hα, D.holonomyGraph_tr hβ, D.holonomyGraph_tr hαβ]
    exact hR.re_trans T T' T'' α β hα hβ hαβ
  · rintro T T' ⟨j, u, v, k, -, -, -, hf⟩
    exact ⟨k, hf⟩
  · intro T T₁ T₂ h h'
    exact step_unique h h'
  · intro T hT
    have hno : ∀ j, ¬ D.Missing T j := by
      intro j hj
      obtain ⟨U', hU'⟩ := D.exists_step T ⟨j, hj⟩
      exact hT U' hU'
    obtain ⟨α, hα⟩ := exists_reindex_of_not_missing hno
    exact ⟨α⁻¹, by rw [hα, reindex_reindex, mul_inv_cancel, reindex_one]⟩
  · rintro T U T₁ hsim hab hstep
    obtain ⟨α, hα⟩ := id hsim
    obtain ⟨i, hf⟩ := id hab
    have hf' : U.IsFlip (T₁.reindex α) (α.symm i) := by
      rw [hα]
      exact hf.reindex α
    have hstep' : D.Step U (T₁.reindex α) := by
      rw [hα]
      exact hstep.reindex α
    refine ⟨T₁.reindex α, ⟨α.symm i, hf'⟩, ⟨α, rfl⟩, hstep', ?_⟩
    rw [D.holonomyGraph_tr hα, D.holonomyGraph_hol hf', D.holonomyGraph_hol hf,
      D.holonomyGraph_tr rfl]
    exact hR.flip_reindex T T₁ U (T₁.reindex α) i α hf hα rfl hf'
  · rintro T T' h h'
    obtain ⟨i, hf⟩ := id h
    rw [D.holonomyGraph_hol hf, D.holonomyGraph_hol hf.symm]
    exact hR.flip_symm T T' i hf hf.symm
  · rintro T T' h
    obtain ⟨i, hf⟩ := id h
    rcases local_confluence (D := D) hf with hs | hs | hs | hs
    · exact Or.inl hs
    · exact Or.inr (Or.inl hs)
    · obtain ⟨k, T₁, T₁', hki, hdist, hs₁, hs₁', h₁, h₁', h₁₂⟩ := hs
      refine Or.inr (Or.inr (Or.inl ⟨T₁, T₁', T₁', hs₁, hs₁', ⟨k, h₁⟩, ⟨k, h₁'⟩, ⟨i, h₁₂⟩,
        sim_refl T₁', ?_⟩))
      rw [D.holonomyGraph_hol h₁, D.holonomyGraph_hol h₁₂, D.holonomyGraph_hol hf,
        D.holonomyGraph_hol h₁', D.holonomyGraph_tr (reindex_one T₁').symm, re_one,
        Iso.trans_refl]
      exact hR.flip_distant T T₁ T' T₁' i k h₁ hf h₁₂ h₁' hki hdist
    · obtain ⟨k, T₁, T₁', P, p₁, p₂, p₃, p₄, p₅, hki, hp, hs₁, hs₁', h₁, h₁', hP, hP', hstep⟩ :=
        hs
      refine Or.inr (Or.inr (Or.inr ⟨T₁, T₁', P, P.reindex (Equiv.swap i k), hs₁, hs₁',
        ⟨k, h₁⟩, ⟨k, h₁'⟩, ⟨i, hP⟩, ⟨i, hP'⟩, ⟨Equiv.swap i k, rfl⟩, hstep, ?_⟩))
      rw [D.holonomyGraph_hol h₁, D.holonomyGraph_hol hP, D.holonomyGraph_hol hf,
        D.holonomyGraph_hol h₁', D.holonomyGraph_hol hP', D.holonomyGraph_tr rfl]
      exact hR.flip_pentagon T T₁ T' T₁' P _ i k p₁ p₂ p₃ p₄ p₅ h₁ hf hP h₁' rfl hP' hki hp

/-- Isomorphisms attached to the diagonal exchanges and to the re-indexings of ideal
triangulations that satisfy the relations extend in exactly one way to a family of isomorphisms
between the objects of any two triangulations that is compatible with composition. Here the
triangulations are combed by `D`, and steps are assumed to terminate. -/
theorem existsUnique_holonomy (hR : FlipRelations ob flip re)
    (hWF : WellFounded fun T' T : IdealTriangulation G p cusp ι => D.Step T T') :
    ∃! Φ : ∀ T T' : IdealTriangulation G p cusp ι, ob T ≅ ob T',
      (∀ T T' T'', Φ T T' ≪≫ Φ T' T'' = Φ T T'') ∧
      (∀ T T' i (h : T.IsFlip T' i), Φ T T' = flip T T' i h) ∧
      (∀ T T' α (h : T' = T.reindex α), Φ T T' = re T T' α h) := by
  have hC := (D.isCombed_holonomyGraph hR hWF).existsUnique_family
  refine (existsUnique_congr fun Φ => ?_).mp hC
  refine and_congr Iff.rfl (and_congr ⟨fun h T T' i hf => ?_, fun h T T' hadj => ?_⟩
    ⟨fun h T T' α hα => ?_, fun h T T' hsim => ?_⟩)
  · rw [h T T' ⟨i, hf⟩, D.holonomyGraph_hol hf]
  · obtain ⟨i, hf⟩ := id hadj
    rw [h T T' i hf, D.holonomyGraph_hol hf]
  · rw [h T T' ⟨α, hα⟩, D.holonomyGraph_tr hα]
  · obtain ⟨α, hα⟩ := id hsim
    rw [h T T' α hα, D.holonomyGraph_tr hα]

end Combing

variable {ob : IdealTriangulation G p cusp ι → 𝒞}
  {flip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i → (ob T ≅ ob T')}
  {re : ∀ (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι), T' = T.reindex α →
    (ob T ≅ ob T')}

/-- Isomorphisms attached to the diagonal exchanges and to the re-indexings of the ideal
triangulations of a surface with finitely many edges that satisfy the relations extend in
exactly one way to a family of isomorphisms between the objects of any two triangulations that is
compatible with composition. -/
theorem existsUnique_holonomy [Finite ι] (hR : FlipRelations ob flip re) :
    ∃! Φ : ∀ T T' : IdealTriangulation G p cusp ι, ob T ≅ ob T',
      (∀ T T' T'', Φ T T' ≪≫ Φ T' T'' = Φ T T'') ∧
      (∀ T T' i (h : T.IsFlip T' i), Φ T T' = flip T T' i h) ∧
      (∀ T T' α (h : T' = T.reindex α), Φ T T' = re T T' α h) := by
  by_cases hne : Nonempty (IdealTriangulation G p cusp ι)
  · obtain ⟨T₀⟩ := hne
    obtain ⟨D, -⟩ := exists_combing T₀
    exact D.existsUnique_holonomy hR D.step_wellFounded
  · rw [not_nonempty_iff] at hne
    exact ⟨fun T => isEmptyElim T, ⟨fun T => isEmptyElim T, fun T => isEmptyElim T,
      fun T => isEmptyElim T⟩, fun Φ _ => funext fun T => isEmptyElim T⟩

end IdealTriangulation

end FareySet

/-!
## Connectivity of the graph of diagonal exchanges

On a surface with finitely many edges, any two ideal triangulations are joined by a finite chain
of diagonal exchanges, up to a re-indexing of the edges: combing a triangulation towards another
one terminates, and ends at a re-indexing of it.  The triangulation towards which one combs may
be a triangulation of another surface with the same Farey set; the chain then ends at a
triangulation of the first surface with the same labelled pairs of cusps.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S'] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C] {ι : Type*}
variable {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {E' : Type*} [TopologicalSpace E'] [MulAction G E']
  [SimplyConnectedSpace E'] {p' : E' → S'} {cusp' : C → Filter E'}
variable [Finite ι]

/-- Any ideal triangulation of a surface `S` is joined by a chain of diagonal exchanges to a
triangulation of `S` that has the labelled pairs of cusps of a re-indexing of any given
triangulation `T₀` of a surface `S'` with the same Farey set. -/
theorem exists_reflTransGen_isFlip_label (T : IdealTriangulation G p cusp ι)
    (T₀ : IdealTriangulation G p' cusp' ι) :
    ∃ (α : Equiv.Perm ι) (T' : IdealTriangulation G p cusp ι),
      Relation.ReflTransGen (fun U U' : IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) T T' ∧
        ∀ s, T'.label s = (T₀.reindex α).label s := by
  obtain ⟨D, rfl⟩ := exists_combing T₀
  induction T using (D.step_wellFounded (S := S)).induction with
  | _ T ih =>
    by_cases hm : ∃ j, D.Missing T j
    · obtain ⟨T₁, hs⟩ := D.exists_step T hm
      obtain ⟨α, T', hα, hl⟩ := ih T₁ hs
      obtain ⟨j, u, v, k, -, -, -, hf⟩ := id hs
      exact ⟨α, T', Relation.ReflTransGen.head ⟨k, hf⟩ hα, hl⟩
    · obtain ⟨α, hα⟩ := Combing.exists_perm_label_eq_of_not_missing fun j hj => hm ⟨j, hj⟩
      exact ⟨α, T, Relation.ReflTransGen.refl, hα⟩

/-- Any ideal triangulation is joined to a re-indexing of any other one by a chain of diagonal
exchanges. -/
theorem exists_reflTransGen_isFlip (T T₀ : IdealTriangulation G p cusp ι) :
    ∃ α : Equiv.Perm ι,
      Relation.ReflTransGen (fun U U' : IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) T
        (T₀.reindex α) := by
  obtain ⟨α, T', h, hl⟩ := exists_reflTransGen_isFlip_label T T₀
  obtain rfl : T' = T₀.reindex α := ext_label (funext hl)
  exact ⟨α, h⟩

end IdealTriangulation

end FareySet
