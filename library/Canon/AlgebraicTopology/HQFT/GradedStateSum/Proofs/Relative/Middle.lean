/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Uniqueness.Compatible
import Canon.Bridge.Proofs.Stellar.PLHomeomorph
import Canon.Lemmas.HQFT.StateSum.Closed.CarriedDegree
import Canon.Lemmas.HQFT.StateSum.Relative.Collared
import Canon.Lemmas.SimplicialComplex.SingularManifold

/-!
# A common subdivision of two fillings of one cobordism

Let two fillings be joined by a piecewise-linear homeomorphism under which their triangulations
are homotopic relative to the boundary, and let a common subdivision be carried in both.  Then a
simplex of the subdivision lies over a simplex of the bases in the one filling exactly when it
does in the other, and the degrees at chosen vertices of the carriers differ by a gauge that is
trivial over the bases.

* `HQFT.StateSum.Filling.biUnion_carrier_subset_iff`: the two fillings agree over the bases.
* `HQFT.StateSum.Filling.exists_gauge_deg_of_subdivision`: the gauge.
-/

open Set AbstractSimplicialComplex
open Canon.Stellar (Label carrier carrier_nonempty baseFaces Carried verts)
open scoped Manifold

universe u w' v'

noncomputable section

namespace HQFT.StateSum

/-- The holonomy along a point with homotopic paths at it is trivial. -/
theorem holonomy_refl_cast {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
    (φ : FundamentalGroup.Concat X x ≃* G) {M : Type*} [TopologicalSpace M] (g : C(M, X))
    {a b : M} (h : a = b) (γa : Path (g a) x) (γb : Path (g b) x) {p₀ : X} (ha : p₀ = g a)
    (hb : p₀ = g b) (hγ : (γa.cast ha rfl).Homotopic (γb.cast hb rfl)) :
    holonomy φ g γa γb ((Path.refl a).cast rfl h.symm) = 1 := by
  subst h ha
  exact (holonomy_congr φ g (.refl _) hγ.symm (.refl _)).trans (holonomy_refl φ g γa)

/-- A map of realisations that renames the points of a common subcomplex carries the points over
one of its faces to the renamed ones. -/
theorem support_apply_iff {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
    {T₀ : TriangulationB N} {T T' : TriangulationB M}
    {ι : Fin T₀.numVertices → Fin T.numVertices} {ι' : Fin T₀.numVertices → Fin T'.numVertices}
    (hι : Function.Injective ι) (hι' : Function.Injective ι')
    (hmem : ∀ s ∈ T₀.complex.faces, s.image ι ∈ T.complex.faces)
    (hmem' : ∀ s ∈ T₀.complex.faces, s.image ι' ∈ T'.complex.faces)
    {c : C(T.complex.stdRealization, T'.complex.stdRealization)} (hc : Function.Injective c)
    (happly : ∀ (y : T₀.complex.stdRealization) (z : T.complex.stdRealization)
      (z' : T'.complex.stdRealization),
      (∀ v, (z : Fin T.numVertices → ℝ) (ι v) = (y : Fin T₀.numVertices → ℝ) v) →
      (∀ v, (z' : Fin T'.numVertices → ℝ) (ι' v) = (y : Fin T₀.numVertices → ℝ) v) → c z = z')
    {s : Finset (Fin T₀.numVertices)} (hs : s ∈ T₀.complex.faces)
    (z : T.complex.stdRealization) :
    ((∀ i, (z : Fin T.numVertices → ℝ) i ≠ 0 → i ∈ s.image ι) ↔
      ∀ i, (c z : Fin T'.numVertices → ℝ) i ≠ 0 → i ∈ s.image ι') ∧
    ((∀ i, (z : Fin T.numVertices → ℝ) i ≠ 0 → i ∈ s.image ι) →
      ∀ v, (c z : Fin T'.numVertices → ℝ) (ι' v) = (z : Fin T.numVertices → ℝ) (ι v)) := by
  have down : ∀ {T₁ : TriangulationB M} {ι₁ : Fin T₀.numVertices → Fin T₁.numVertices},
      Function.Injective ι₁ → ∀ z : T₁.complex.stdRealization,
        (∀ i, (z : Fin T₁.numVertices → ℝ) i ≠ 0 → i ∈ s.image ι₁) →
        ∃ y : T₀.complex.stdRealization, (∀ v, v ∉ s → (y : Fin T₀.numVertices → ℝ) v = 0) ∧
          ∀ v, (z : Fin T₁.numVertices → ℝ) (ι₁ v) = (y : Fin T₀.numVertices → ℝ) v := by
    intro T₁ ι₁ h₁ z hz
    have h0 : ∀ v, v ∉ s → (z : Fin T₁.numVertices → ℝ) (ι₁ v) = 0 := fun v hv =>
      by_contra fun h => hv (h₁.mem_finset_image.1 (hz _ h))
    refine ⟨⟨fun v => (z : Fin T₁.numVertices → ℝ) (ι₁ v), closedFace_subset_realization _ hs
      ⟨⟨fun v => (realization_subset_stdSimplex _ z.2).1 _, ?_⟩, h0⟩⟩, h0, fun _ => rfl⟩
    rw [← (realization_subset_stdSimplex _ z.2).2]
    refine Finset.sum_of_injOn ι₁ h₁.injOn (fun _ _ => Finset.mem_univ _) (fun i _ hi => ?_)
      fun _ _ => rfl
    by_contra h
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (hz i h)
    exact hi ⟨v, Finset.mem_coe.2 (Finset.mem_univ v), rfl⟩
  have up : ∀ {T₁ : TriangulationB M} {ι₁ : Fin T₀.numVertices → Fin T₁.numVertices},
      Function.Injective ι₁ → (∀ r ∈ T₀.complex.faces, r.image ι₁ ∈ T₁.complex.faces) →
      ∀ y : T₀.complex.stdRealization, (∀ v, v ∉ s → (y : Fin T₀.numVertices → ℝ) v = 0) →
        ∃ z : T₁.complex.stdRealization,
          (∀ v, (z : Fin T₁.numVertices → ℝ) (ι₁ v) = (y : Fin T₀.numVertices → ℝ) v) ∧
            ∀ i, (z : Fin T₁.numVertices → ℝ) i ≠ 0 → i ∈ s.image ι₁ := by
    intro T₁ ι₁ h₁ h₁mem y hy
    obtain ⟨z, hz⟩ := exists_extend_mem_stdRealization h₁ h₁mem y
    refine ⟨z, fun v => by rw [hz, h₁.extend_apply], fun i hi => ?_⟩
    by_cases h : ∃ v, ι₁ v = i
    · obtain ⟨v, rfl⟩ := h
      rw [hz, h₁.extend_apply] at hi
      exact Finset.mem_image_of_mem _ (by_contra fun hv => hi (hy v hv))
    · exact absurd (by rw [hz, Function.extend_apply' _ _ _ h]; rfl) hi
  refine ⟨⟨fun hz => ?_, fun hz => ?_⟩, fun hz v => ?_⟩
  · obtain ⟨y, hy, hzy⟩ := down hι z hz
    obtain ⟨z', hz', hsupp⟩ := up hι' hmem' y hy
    rw [happly y z z' hzy hz']
    exact hsupp
  · obtain ⟨y, hy, hzy⟩ := down hι' (c z) hz
    obtain ⟨z₀, hz₀, hsupp⟩ := up hι hmem y hy
    rw [hc ((happly y z₀ (c z) hz₀ hzy)).symm]
    exact hsupp
  · obtain ⟨y, hy, hzy⟩ := down hι z hz
    obtain ⟨z', hz', -⟩ := up hι' hmem' y hy
    rw [happly y z z' hzy hz', hz', hzy]

namespace Filling

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{u} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} {F F' : Filling W m₀ m₁}

/-- The places of the vertices of a simplex of the bases form a face and keep their order. -/
theorem image_baseMap_mem (F : Filling W m₀ m₁) {σ : Finset (BaseVertex m₀ m₁)}
    (hσ : σ ∈ (baseUnion m₀ m₁).faces) :
    σ.image F.baseMap ∈ F.T.complex.faces ∧
      ∀ v ∈ σ, ∀ w ∈ σ, v ≤ w → F.baseMap v ≤ F.baseMap w := by
  rcases hσ with hσ | hσ <;> obtain ⟨s, hs, rfl⟩ := PreAbstractSimplicialComplex.mem_faces_map.1 hσ
  all_goals
    rw [Finset.image_image]
    refine ⟨by first | exact F.mem₀ s hs | exact F.mem₁ s hs, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    simp only [Sum.Lex.inl_le_inl_iff, Sum.Lex.inr_le_inr_iff] at hab
    rcases hab.lt_or_eq with hlt | rfl
    · first
        | exact (F.lt₀ a b hlt (m₀.T.down_closed _ hs _ (Finset.insert_subset ha
            (Finset.singleton_subset_iff.2 hb)) (Finset.insert_nonempty _ _))).le
        | exact (F.lt₁ a b hlt (m₁.T.down_closed _ hs _ (Finset.insert_subset ha
            (Finset.singleton_subset_iff.2 hb)) (Finset.insert_nonempty _ _))).le
    · exact le_rfl

variable {c : C(F.T.complex.stdRealization, F'.T.complex.stdRealization)}
  (hH : ContinuousMap.HomotopicRel (F.T.toHomeomorph : C(F.T.complex.stdRealization, W.W))
    ((F'.T.toHomeomorph : C(F'.T.complex.stdRealization, W.W)).comp c)
    (F.T.toHomeomorph ⁻¹' (𝓡∂ 3).boundary W.W))
include hH

/-- Over the bases a map relative to the boundary is the renaming of the vertices. -/
theorem support_apply_iff_baseUnion (hc : Function.Injective c)
    {σ : Finset (BaseVertex m₀ m₁)} (hσ : σ ∈ (baseUnion m₀ m₁).faces)
    (z : F.T.complex.stdRealization) :
    ((∀ i, (z : Fin F.T.numVertices → ℝ) i ≠ 0 → i ∈ σ.image F.baseMap) ↔
      ∀ i, (c z : Fin F'.T.numVertices → ℝ) i ≠ 0 → i ∈ σ.image F'.baseMap) ∧
    ((∀ i, (z : Fin F.T.numVertices → ℝ) i ≠ 0 → i ∈ σ.image F.baseMap) → ∀ v ∈ σ,
      (c z : Fin F'.T.numVertices → ℝ) (F'.baseMap v) =
        (z : Fin F.T.numVertices → ℝ) (F.baseMap v)) := by
  rcases hσ with hσ | hσ <;> obtain ⟨s, hs, rfl⟩ := PreAbstractSimplicialComplex.mem_faces_map.1 hσ
  · obtain ⟨h₁, h₂⟩ := support_apply_iff F.injective₀ F'.injective₀ F.mem₀ F'.mem₀ hc
      (F.apply_eq_of_homotopicRel₀ F' hH) hs z
    simp only [Finset.image_image, Function.comp_def, baseMap_inl, Finset.forall_mem_image]
    exact ⟨h₁, fun h v _ => h₂ h v⟩
  · obtain ⟨h₁, h₂⟩ := support_apply_iff F.injective₁ F'.injective₁ F.mem₁ F'.mem₁ hc
      (F.apply_eq_of_homotopicRel₁ F' hH) hs z
    simp only [Finset.image_image, Function.comp_def, baseMap_inr, Finset.forall_mem_image]
    exact ⟨h₁, fun h v _ => h₂ h v⟩

/-- A vertex of a base has one place in the cobordism and one path in both fillings, and is
carried to itself. -/
theorem baseMap_vertex {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
    (v : BaseVertex m₀ m₁) :
    F.T.vertex (F.baseMap v) ∈ (𝓡∂ 3).boundary W.W ∧
      c (F.T.complex.vertex (F.baseMap v)) = F'.T.complex.vertex (F'.baseMap v) ∧
      ∃ h : F.T.vertex (F.baseMap v) = F'.T.vertex (F'.baseMap v),
        holonomy φ W.charMap (F.path _) (F'.path _) ((Path.refl _).cast rfl h.symm) = 1 := by
  classical
  induction v using Lex.rec with
  | h v =>
    rcases v with a | a
    · have hv := vertex_eq_apply (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) F.apply₀
        F.injective₀ a
      have hv' := vertex_eq_apply (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) F'.apply₀
        F'.injective₀ a
      refine ⟨?_, F.apply_eq_of_homotopicRel₀ F' hH (m₀.T.complex.vertex a) _ _
        (fun v => ?_) (fun v => ?_), hv.trans hv'.symm, ?_⟩
      · rw [baseMap_inl, hv, ← W.range_union]
        exact Or.inl (mem_range_self _)
      · simp [vertex_apply, F.injective₀.eq_iff]
      · simp [vertex_apply, F'.injective₀.eq_iff]
      · obtain ⟨h, hp⟩ := F.path₀ a
        obtain ⟨h', hp'⟩ := F'.path₀ a
        exact holonomy_refl_cast φ W.charMap (hv.trans hv'.symm) _ _ h h' (hp.trans hp'.symm)
    · have hv := vertex_eq_apply (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) F.apply₁
        F.injective₁ a
      have hv' := vertex_eq_apply (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) F'.apply₁
        F'.injective₁ a
      refine ⟨?_, F.apply_eq_of_homotopicRel₁ F' hH (m₁.T.complex.vertex a) _ _
        (fun v => ?_) (fun v => ?_), hv.trans hv'.symm, ?_⟩
      · rw [baseMap_inr, hv, ← W.range_union]
        exact Or.inr (mem_range_self _)
      · simp [vertex_apply, F.injective₁.eq_iff]
      · simp [vertex_apply, F'.injective₁.eq_iff]
      · obtain ⟨h, hp⟩ := F.path₁ a
        obtain ⟨h', hp'⟩ := F'.path₁ a
        exact holonomy_refl_cast φ W.charMap (hv.trans hv'.symm) _ _ h h' (hp.trans hp'.symm)

variable {g : Canon.PLHomeomorph F.T.complex F'.T.complex}
  (hc : ∀ y, (c y : Fin F'.T.numVertices → ℝ) = g.toFun y)
  {A : Set (Finset (Label (Fin F.T.numVertices)))}
  {e : Label (Fin F.T.numVertices) → Label (Fin F'.T.numVertices)}
  {p : Label (Fin F.T.numVertices) → Fin F.T.numVertices → ℝ}
  (hA : Carried carrier (baseFaces F.T.complex) A)
  (hpos : ∀ x ∈ verts A, p x ∈ Canon.closedSimplex (carrier x) ∧
    g.toFun (p x) ∈ Canon.closedSimplex (carrier (e x)))
  (hsupp : ∀ x ∈ verts A, (∀ w, w ∈ carrier x ↔ p x w ≠ 0) ∧
    ∀ v, v ∈ carrier (e x) ↔ g.toFun (p x) v ≠ 0)
include hc hA hpos hsupp

omit hH hc hsupp in
/-- The point of a vertex of the subdivision lies in the complex. -/
theorem point_mem_realization {y : Label (Fin F.T.numVertices)} (hy : y ∈ verts A) :
    carrier y ∈ F.T.complex.faces ∧ p y ∈ F.T.complex.stdRealization := by
  obtain ⟨s, hs, hys⟩ := hy
  have hsub := Finset.subset_biUnion_of_mem (carrier : Label (Fin F.T.numVertices) → _) hys
  have hm : s.biUnion carrier ∈ F.T.complex.faces :=
    (Set.mem_insert_iff.1 (hA s hs)).resolve_left
      ((carrier_nonempty y).mono hsub).ne_empty
  have hcy := F.T.down_closed _ hm _ hsub (carrier_nonempty y)
  exact ⟨hcy, closedFace_subset_realization _ hcy (hpos y ⟨s, hs, hys⟩).1⟩

/-- A simplex of the subdivision lies over a simplex of the bases in one filling exactly when it
does in the other. -/
theorem biUnion_carrier_subset_iff {a : Finset (Label (Fin F.T.numVertices))} (ha : a ∈ A)
    {σ : Finset (BaseVertex m₀ m₁)} (hσ : σ ∈ (baseUnion m₀ m₁).faces) :
    (a.image e).biUnion carrier ⊆ σ.image F'.baseMap ↔
      a.biUnion carrier ⊆ σ.image F.baseMap := by
  have hinj : Function.Injective c := fun y z h => Subtype.ext <| by
    rw [← g.leftInvOn y.2, ← g.leftInvOn z.2, ← hc, ← hc, h]
  simp only [Finset.image_biUnion, Finset.biUnion_subset]
  refine forall₂_congr fun y hy => ?_
  have hyA : y ∈ verts A := ⟨a, ha, hy⟩
  have h := (support_apply_iff_baseUnion hH hinj hσ
    ⟨p y, (point_mem_realization hA hpos hyA).2⟩).1
  rw [hc] at h
  simp only [← (hsupp y hyA).1, ← (hsupp y hyA).2] at h
  exact h.symm

/-- The degrees of the two fillings at the least vertices of the carriers differ by a gauge that
is trivial over the bases. -/
theorem exists_gauge_deg_of_subdivision {G : Type w'} [Group G]
    (φ : FundamentalGroup.Concat X x ≃* G)
    (hA' : Carried carrier (baseFaces F'.T.complex) (Finset.image e '' A))
    (haff : ∀ s ∈ A, ∀ a : Label (Fin F.T.numVertices) → ℝ, (∀ x ∈ s, 0 ≤ a x) →
      ∑ x ∈ s, a x = 1 → g.toFun (∑ x ∈ s, a x • p x) = ∑ x ∈ s, a x • g.toFun (p x)) :
    ∃ l : Label (Fin F.T.numVertices) → G,
      (∀ y, ∀ σ ∈ (baseUnion m₀ m₁).faces, carrier y ⊆ σ.image F.baseMap → l y = 1) ∧
      ∀ s ∈ A, ∀ y ∈ s, ∀ z ∈ s,
        F'.deg φ ((carrier (e y)).min' (carrier_nonempty _))
            ((carrier (e z)).min' (carrier_nonempty _)) =
          l z * F.deg φ ((carrier y).min' (carrier_nonempty _))
            ((carrier z).min' (carrier_nonempty _)) * (l y)⁻¹ := by
  classical
  obtain ⟨Hr⟩ := id hH
  have hinj : Function.Injective c := fun y z h => Subtype.ext <| by
    rw [← g.leftInvOn y.2, ← g.leftInvOn z.2, ← hc, ← hc, h]
  have hmem' : ∀ {y}, y ∈ verts A → carrier (e y) ∈ F'.T.complex.faces := by
    rintro y ⟨s, hs, hys⟩
    have hsub := Finset.subset_biUnion_of_mem
      (carrier : Label (Fin F'.T.numVertices) → _) (Finset.mem_image_of_mem e hys)
    exact F'.T.down_closed _ ((Set.mem_insert_iff.1 (hA' _ ⟨s, hs, rfl⟩)).resolve_left
      ((carrier_nonempty _).mono hsub).ne_empty) _ hsub (carrier_nonempty _)
  let U := verts A ⊕ {q : Fin F.T.numVertices × Fin F'.T.numVertices //
    c (F.T.complex.vertex q.1) = F'.T.complex.vertex q.2}
  let fa : U → Fin F.T.numVertices :=
    Sum.elim (fun y => (carrier y.1).min' (carrier_nonempty _)) fun q => q.1.1
  let fb : U → Fin F'.T.numVertices :=
    Sum.elim (fun y => (carrier (e y.1)).min' (carrier_nonempty _)) fun q => q.1.2
  let fp : U → F.T.complex.stdRealization :=
    Sum.elim (fun y => ⟨p y.1, (point_mem_realization hA hpos y.2).2⟩)
      fun q => F.T.complex.vertex q.1.1
  have hsingle : ∀ {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {i : Fin n} {s : Finset (Fin n)},
      i ∈ s → (K.vertex i : Fin n → ℝ) ∈ closedFace s := fun {n K i s} hi => by
    rw [coe_vertex]
    exact single_mem_closedFace hi
  obtain ⟨l, hl, hone⟩ := exists_gauge_edgeDegree_of_homotopy φ (T := F'.T) (T' := F.T)
    Hr.toHomotopy W.charMap F.path F'.path fa fb fp (by
      rintro (⟨y, hy⟩ | ⟨q, hq⟩)
      · refine ⟨carrier y, (point_mem_realization hA hpos hy).1, carrier (e y), hmem' hy,
          Finset.min'_mem _ _, Finset.min'_mem _ _, (hpos y hy).1, ?_⟩
        rw [hc]
        exact (hpos y hy).2
      · refine ⟨{q.1}, F.T.singleton_mem _, {q.2}, F'.T.singleton_mem _, Finset.mem_singleton_self _,
          Finset.mem_singleton_self _, hsingle (Finset.mem_singleton_self _), ?_⟩
        show (c (F.T.complex.vertex q.1) : Fin F'.T.numVertices → ℝ) ∈ _
        rw [hq]
        exact hsingle (Finset.mem_singleton_self _))
  refine ⟨fun y => if hy : y ∈ verts A then l (Sum.inl ⟨y, hy⟩) else 1, fun y σ hσ hsub => ?_,
    fun s hs y hy z hz => ?_⟩
  · dsimp only
    split_ifs with hyA
    swap
    · rfl
    obtain ⟨hface, hmono⟩ := F.image_baseMap_mem hσ
    obtain ⟨hface', hmono'⟩ := F'.image_baseMap_mem hσ
    let z₀ : F.T.complex.stdRealization := ⟨p y, (point_mem_realization hA hpos hyA).2⟩
    obtain ⟨hiff, hval⟩ := support_apply_iff_baseUnion hH hinj hσ z₀
    have hz₀ : ∀ i, p y i ≠ 0 → i ∈ σ.image F.baseMap := fun i hi =>
      hsub (((hsupp y hyA).1 i).2 hi)
    let t := σ.filter fun v => p y (F.baseMap v) ≠ 0
    have ht : carrier y = t.image F.baseMap := by
      ext i
      rw [(hsupp y hyA).1 i, Finset.mem_image]
      refine ⟨fun hi => ?_, fun ⟨v, hv, hvi⟩ => hvi ▸ (Finset.mem_filter.1 hv).2⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hz₀ i hi)
      exact ⟨v, Finset.mem_filter.2 ⟨hv, hi⟩, rfl⟩
    have ht' : carrier (e y) = t.image F'.baseMap := by
      ext i
      rw [(hsupp y hyA).2 i, ← hc z₀, Finset.mem_image]
      refine ⟨fun hi => ?_, ?_⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hiff.1 hz₀ i hi)
        rw [hval hz₀ v hv] at hi
        exact ⟨v, Finset.mem_filter.2 ⟨hv, hi⟩, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        rw [hval hz₀ v (Finset.mem_filter.1 hv).1]
        exact (Finset.mem_filter.1 hv).2
    have htne : t.Nonempty := Finset.image_nonempty.1 (ht ▸ carrier_nonempty y)
    have hmin : ∀ {N : Type} [LinearOrder N] (f : BaseVertex m₀ m₁ → N) (r : Finset N)
        (hr : r.Nonempty), r = t.image f → (∀ v ∈ σ, ∀ w ∈ σ, v ≤ w → f v ≤ f w) →
        r.min' hr = f (t.min' htne) := by
      intro N _ f r hr hrt hf
      subst hrt
      refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.min'_mem _ _)))
        (Finset.le_min' _ _ _ fun i hi => ?_)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      exact hf _ (Finset.mem_filter.1 (Finset.min'_mem t htne)).1 _ (Finset.mem_filter.1 hv).1
        (Finset.min'_le _ _ hv)
    set v₀ := t.min' htne with hv₀
    have hv₀σ : v₀ ∈ σ := (Finset.mem_filter.1 (Finset.min'_mem t htne)).1
    obtain ⟨hbd, hcv, hVV, hhol⟩ := baseMap_vertex hH φ v₀
    let qv : U := Sum.inr ⟨(F.baseMap v₀, F'.baseMap v₀), hcv⟩
    let qy : U := Sum.inl ⟨y, hyA⟩
    have hfa : fa qy = F.baseMap v₀ := hmin _ _ _ ht hmono
    have hfb : fb qy = F'.baseMap v₀ := hmin _ _ _ ht' hmono'
    have hface₀ : (z₀ : Fin F.T.numVertices → ℝ) ∈ closedFace (σ.image F.baseMap) :=
      closedFace_mono hsub (hpos y hyA).1
    have hpair := hl qv qy ⟨σ.image F.baseMap, hface, σ.image F'.baseMap, hface',
      ⟨Finset.mem_image_of_mem _ hv₀σ, hfa ▸ Finset.mem_image_of_mem _ hv₀σ⟩,
      ⟨Finset.mem_image_of_mem _ hv₀σ, hfb ▸ Finset.mem_image_of_mem _ hv₀σ⟩,
      ⟨hsingle (Finset.mem_image_of_mem _ hv₀σ), hface₀⟩, fun w hw => by
        have hw' : (w : Fin F.T.numVertices → ℝ) ∈ closedFace (σ.image F.baseMap) :=
          (convex_closedFace _).segment_subset (hsingle (Finset.mem_image_of_mem _ hv₀σ)) hface₀ hw
        refine ⟨(realization_subset_stdSimplex _ (c w).2), fun i hi => ?_⟩
        by_contra h
        exact hi ((support_apply_iff_baseUnion hH hinj hσ w).1.1
          (fun j hj => mem_of_mem_closedFace_of_ne_zero hw' hj) i h)⟩
    rw [hfa, hfb, show fa qv = F.baseMap v₀ from rfl, show fb qv = F'.baseMap v₀ from rfl,
      edgeDegree_self, edgeDegree_self, mul_one] at hpair
    have hq : l qv = 1 := by
      exact (hone qv hVV rfl hcv fun t => Hr.eq_fst t hbd).trans
        ((congrArg (·⁻¹) hhol).trans inv_one)
    rw [hq, inv_one, mul_one] at hpair
    exact hpair.symm
  · have hyA : y ∈ verts A := ⟨s, hs, hy⟩
    have hzA : z ∈ verts A := ⟨s, hs, hz⟩
    simp only [dif_pos hyA, dif_pos hzA]
    have hys := Finset.subset_biUnion_of_mem (carrier : Label (Fin F.T.numVertices) → _) hy
    have hzs := Finset.subset_biUnion_of_mem (carrier : Label (Fin F.T.numVertices) → _) hz
    have hys' := Finset.subset_biUnion_of_mem (carrier : Label (Fin F'.T.numVertices) → _)
      (Finset.mem_image_of_mem e hy)
    have hzs' := Finset.subset_biUnion_of_mem (carrier : Label (Fin F'.T.numVertices) → _)
      (Finset.mem_image_of_mem e hz)
    refine hl (Sum.inl ⟨y, hyA⟩) (Sum.inl ⟨z, hzA⟩) ⟨s.biUnion carrier,
      (Set.mem_insert_iff.1 (hA s hs)).resolve_left ((carrier_nonempty y).mono hys).ne_empty,
      (s.image e).biUnion carrier,
      (Set.mem_insert_iff.1 (hA' _ ⟨s, hs, rfl⟩)).resolve_left
        ((carrier_nonempty _).mono hys').ne_empty,
      ⟨hys (Finset.min'_mem _ _), hzs (Finset.min'_mem _ _)⟩,
      ⟨hys' (Finset.min'_mem _ _), hzs' (Finset.min'_mem _ _)⟩,
      ⟨closedFace_mono hys (hpos y hyA).1, closedFace_mono hzs (hpos z hzA).1⟩, ?_⟩
    rintro w ⟨a, b, ha, hb, hab, hw⟩
    let r : Label (Fin F.T.numVertices) → ℝ := fun x =>
      (if x = y then a else 0) + if x = z then b else 0
    have hsum : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (f : Label (Fin F.T.numVertices) → E),
        ∑ x ∈ s, r x • f x = a • f y + b • f z := fun f => by
      simp [r, add_smul, ite_smul, Finset.sum_add_distrib, hy, hz]
    have hw' : (w : Fin F.T.numVertices → ℝ) = ∑ x ∈ s, r x • p x := (hsum p).symm ▸ hw.symm
    rw [hc, hw', haff s hs r (fun x _ => add_nonneg (by split_ifs <;> simp [ha])
      (by split_ifs <;> simp [hb])) (by simp [r, Finset.sum_add_distrib, hy, hz, hab]), hsum]
    exact convex_closedFace _ (closedFace_mono hys' (hpos y hyA).2)
      (closedFace_mono hzs' (hpos z hzA).2) ha hb hab

end Filling

end HQFT.StateSum

end
