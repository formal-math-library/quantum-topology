/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.Endpoint
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.Lift
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.Middle

/-!
# Completed sums of fillings in labels and across a common subdivision

A filling is renamed by labels with carriers without change of the completed sum, and across a
common subdivision of two fillings that are homotopic relative to the boundary a gauge trivial
over the bases carries the degrees of one filling to those of the other.

## Main results

* `HQFT.StateSum.Filling.hasBaseDegrees`: the degrees of a filling.
* `HQFT.StateSum.Filling.completedSum_baseLabel`: the names by labels.
* `HQFT.StateSum.Filling.exists_completedSum_subdivision`: across a common subdivision.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open PreAbstractSimplicialComplex.CollarVertex
open Canon.Stellar (Label carrier carrier_nonempty baseLabel baseFaces Carried IsComplex verts)
open StateSum (gaugeDeg IsFlatOn)
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

/-- The least vertex of the carrier of a label. -/
def minVertex {N : Type*} [LinearOrder N] (y : Label N) : N :=
  (carrier y).min' (carrier_nonempty y)

theorem minVertex_mem {N : Type*} [LinearOrder N] (y : Label N) : minVertex y ∈ carrier y :=
  Finset.min'_mem _ _

theorem minVertex_congr {N : Type*} [LinearOrder N] {y z : Label N}
    (h : carrier y = carrier z) : minVertex y = minVertex z := by
  simp only [minVertex, h]

theorem minVertex_baseLabel {N : Type*} [LinearOrder N] (v : N) : minVertex (baseLabel v) = v :=
  Finset.mem_singleton.1 (minVertex_mem (baseLabel v))

/-- At the union of two carriers the least vertex is one of theirs. -/
theorem minVertex_eq_or_eq {N : Type*} [LinearOrder N] {u v w : Label N}
    (h : carrier w = carrier u ∪ carrier v) :
    minVertex w = minVertex u ∨ minVertex w = minVertex v := by
  rcases Finset.mem_union.1 (h ▸ minVertex_mem w) with hu | hv
  · exact Or.inl (le_antisymm
      (Finset.min'_le _ _ (h ▸ Finset.mem_union_left _ (minVertex_mem u)))
      (Finset.min'_le _ _ hu))
  · exact Or.inr (le_antisymm
      (Finset.min'_le _ _ (h ▸ Finset.mem_union_right _ (minVertex_mem v)))
      (Finset.min'_le _ _ hv))

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}

namespace Filling

variable {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ) (F : Filling W m₀ m₁)

/-- On the bases the degrees of two fillings agree. -/
theorem deg_baseMap_eq (F' : Filling W m₀ m₁) {u v : BaseVertex m₀ m₁}
    (h : ({u, v} : Finset _) ∈ (baseUnion m₀ m₁).faces) :
    F.deg φ (F.baseMap u) (F.baseMap v) = F'.deg φ (F'.baseMap u) (F'.baseMap v) := by
  rcases h with h | h <;> obtain ⟨s, hs, he⟩ := mem_faces_map.1 h <;>
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (show u ∈ s.image _ by rw [he]; simp) <;>
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (show v ∈ s.image _ by rw [he]; simp)
  all_goals
    have hab := mem_faces_of_subset (t := {a, b}) hs
      (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)) (Finset.insert_nonempty _ _)
  · simp only [baseMap_inl, F.deg_ι₀ φ hab, F'.deg_ι₀ φ hab]
  · simp only [baseMap_inr, F.deg_ι₁ φ hab, F'.deg_ι₁ φ hab]

/-- The degrees of a filling are degrees on its bases. -/
theorem hasBaseDegrees :
    HasBaseDegrees φ F.baseMap (baseFaces F.T.complex) (F.deg φ) where
  flat M hM := by
    rcases hM with rfl | hM
    · exact fun a ha => absurd ha (Finset.notMem_empty a)
    · exact F.isFlatOn_deg φ hM
  mem σ hσ := Or.inr (F.image_baseMap_mem hσ).1
  deg₀ u v _ h := F.deg_ι₀ φ h
  deg₁ u v _ h := F.deg_ι₁ φ h

/-- Naming the vertices of a filling by labels matches the carriers. -/
theorem biUnion_carrier_baseLabel (a : Finset (Fin F.T.numVertices)) :
    (a.image baseLabel).biUnion carrier = a.biUnion singleton := by
  rw [Finset.image_biUnion]
  exact Finset.biUnion_congr rfl fun v _ => Canon.Stellar.carrier_baseLabel v

/-- The completion below the labelled complex of a filling. -/
theorem collaredCompletion_baseLabel :
    collaredCompletion (baseUnion m₀ m₁)
        (F.T.complex.toPreAbstractSimplicialComplex.map baseLabel) carrier F.baseMap =
      (collaredCompletion (baseUnion m₀ m₁) F.T.complex.toPreAbstractSimplicialComplex singleton
        F.baseMap).map (mapTopTop baseLabel) :=
  collaredCompletion_map fun a _ σ _ => by rw [F.biUnion_carrier_baseLabel]

/-- **Naming the vertices of a filling by labels keeps the completed sum.** -/
theorem completedSum_baseLabel (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {κ : WithTop (CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices)) → ℕ}
    (hκ : IsCollarCode κ)
    {κ' : WithTop (CollarVertex (BaseVertex m₀ m₁) (Label (Fin F.T.numVertices))) → ℕ}
    (hκ' : IsCollarCode κ') {l : Fin F.T.numVertices → G} {l' : Label (Fin F.T.numVertices) → G}
    (hl : ∀ v, l' (baseLabel v) = l v)
    (hK : (collaredCompletion (baseUnion m₀ m₁) F.T.complex.toPreAbstractSimplicialComplex
      singleton F.baseMap).IsSingularManifold)
    {P : Set (Fin 4 → WithTop (CollarVertex (BaseVertex m₀ m₁) (Fin F.T.numVertices)))}
    (hP : (collaredCompletion (baseUnion m₀ m₁) F.T.complex.toPreAbstractSimplicialComplex
      singleton F.baseMap).IsOrientation P)
    (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) :
    completedSum φ R F.baseMap (F.deg φ) minVertex carrier κ' c₀ c₁
        (F.T.complex.toPreAbstractSimplicialComplex.map baseLabel) l'
        ((mapTopTop baseLabel ∘ ·) '' P) =
      completedSum φ R F.baseMap (F.deg φ) id singleton κ c₀ c₁
        F.T.complex.toPreAbstractSimplicialComplex l P := by
  refine completedSum_map φ R hκ hD (F.hasBaseDegrees φ) (fun v => Finset.mem_singleton_self v)
    (fun a ha => ⟨a, Or.inr ha, by simp⟩) hκ' Canon.Stellar.baseLabel_injective.injOn
    (fun a _ σ _ => by rw [F.biUnion_carrier_baseLabel]) (fun a b _ => ?_) hK hP c₀ c₁
  cases a <;> cases b <;>
    simp [liftDeg, gaugeDeg, topGauge, mapTop, project, hl, minVertex_baseLabel]

variable {F} {F' : Filling W m₀ m₁}
  {c : C(F.T.complex.stdRealization, F'.T.complex.stdRealization)}
  {g : Canon.PLHomeomorph F.T.complex F'.T.complex}
  (hH : ContinuousMap.HomotopicRel (F.T.toHomeomorph : C(F.T.complex.stdRealization, W.W))
    ((F'.T.toHomeomorph : C(F'.T.complex.stdRealization, W.W)).comp c)
    (F.T.toHomeomorph ⁻¹' (𝓡∂ 3).boundary W.W))
  (hc : ∀ y, (c y : Fin F'.T.numVertices → ℝ) = g.toFun y)
  {A : Set (Finset (Label (Fin F.T.numVertices)))}
  {e : Label (Fin F.T.numVertices) → Label (Fin F'.T.numVertices)}
  {p : Label (Fin F.T.numVertices) → Fin F.T.numVertices → ℝ}
  (hA : Carried carrier (baseFaces F.T.complex) A)
  (hpos : ∀ x ∈ verts A, p x ∈ Canon.closedSimplex (carrier x) ∧
    g.toFun (p x) ∈ Canon.closedSimplex (carrier (e x)))
  (hsupp : ∀ x ∈ verts A, (∀ w, w ∈ carrier x ↔ p x w ≠ 0) ∧
    ∀ v, v ∈ carrier (e x) ↔ g.toFun (p x) v ≠ 0)
  (hcx : IsComplex A)
include hH hc hA hpos hsupp hcx

/-- A vertex of the subdivision over a simplex of the bases has the same least vertex in both
fillings. -/
theorem exists_minVertex_eq {y : Label (Fin F.T.numVertices)} (hy : y ∈ verts A)
    {σ : Finset (BaseVertex m₀ m₁)} (hσ : σ ∈ (baseUnion m₀ m₁).faces)
    (hsub : carrier y ⊆ σ.image F.baseMap) :
    ∃ v ∈ σ, minVertex y = F.baseMap v ∧ minVertex (e y) = F'.baseMap v := by
  classical
  obtain ⟨s, hs, hys⟩ := hy
  have hyA : ({y} : Finset _) ∈ A := hcx.mono hs (Finset.singleton_subset_iff.2 hys)
  have hiff : ∀ τ ⊆ σ, τ.Nonempty →
      (carrier (e y) ⊆ τ.image F'.baseMap ↔ carrier y ⊆ τ.image F.baseMap) := fun τ hτ hne => by
    simpa using biUnion_carrier_subset_iff hH hc hA hpos hsupp hyA
      (mem_faces_of_subset hσ hτ hne)
  have hsub' : carrier (e y) ⊆ σ.image F'.baseMap :=
    (hiff σ subset_rfl ((baseUnion m₀ m₁).isRelLowerSet_faces hσ).1).2 hsub
  let t := σ.filter fun v => F.baseMap v ∈ carrier y
  let t' := σ.filter fun v => F'.baseMap v ∈ carrier (e y)
  have ht : carrier y = t.image F.baseMap := by
    refine subset_antisymm (fun i hi => ?_) (Finset.image_subset_iff.2 fun v hv =>
      (Finset.mem_filter.1 hv).2)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hsub hi)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, hi⟩)
  have ht' : carrier (e y) = t'.image F'.baseMap := by
    refine subset_antisymm (fun i hi => ?_) (Finset.image_subset_iff.2 fun v hv =>
      (Finset.mem_filter.1 hv).2)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hsub' hi)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, hi⟩)
  have htne : t.Nonempty := Finset.image_nonempty.1 (ht ▸ carrier_nonempty y)
  have hte : carrier (e y) = t.image F'.baseMap := by
    refine subset_antisymm ((hiff t (Finset.filter_subset _ _) htne).2 ht.le) ?_
    have h' := (hiff t' (Finset.filter_subset _ _)
      (Finset.image_nonempty.1 (ht' ▸ carrier_nonempty (e y)))).1 ht'.le
    rw [ht']
    refine Finset.image_subset_image fun v hv => ?_
    obtain ⟨w, hw, he⟩ := Finset.mem_image.1 (h' (Finset.mem_filter.1 hv).2)
    exact F.baseMap_injective he ▸ hw
  refine ⟨t.min' htne, (Finset.mem_filter.1 (Finset.min'_mem t htne)).1, ?_, ?_⟩
  · obtain ⟨v, hv, hve⟩ := Finset.mem_image.1 (ht ▸ minVertex_mem y)
    refine le_antisymm (Finset.min'_le _ _ (ht ▸ Finset.mem_image_of_mem _ (t.min'_mem htne))) ?_
    rw [← hve]
    exact (F.image_baseMap_mem hσ).2 _ (Finset.mem_filter.1 (t.min'_mem htne)).1 _
      (Finset.mem_filter.1 hv).1 (t.min'_le _ hv)
  · obtain ⟨v, hv, hve⟩ := Finset.mem_image.1 (hte ▸ minVertex_mem (e y))
    refine le_antisymm (Finset.min'_le _ _ (hte ▸ Finset.mem_image_of_mem _ (t.min'_mem htne))) ?_
    rw [← hve]
    exact (F'.image_baseMap_mem hσ).2 _ (Finset.mem_filter.1 (t.min'_mem htne)).1 _
      (Finset.mem_filter.1 hv).1 (t.min'_le _ hv)

variable (hA' : Carried carrier (baseFaces F'.T.complex) (Finset.image e '' A))
  (haff : ∀ s ∈ A, ∀ a : Label (Fin F.T.numVertices) → ℝ, (∀ x ∈ s, 0 ≤ a x) →
    ∑ x ∈ s, a x = 1 → g.toFun (∑ x ∈ s, a x • p x) = ∑ x ∈ s, a x • g.toFun (p x))
include hA' haff

/-- **Across a common subdivision** every sum of the second filling at a gauge trivial over the
bases is one of the first filling. -/
theorem exists_completedSum_subdivision (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (he : Set.InjOn e (verts A))
    {κ : WithTop (CollarVertex (BaseVertex m₀ m₁) (Label (Fin F.T.numVertices))) → ℕ}
    (hκ : IsCollarCode κ)
    {κ' : WithTop (CollarVertex (BaseVertex m₀ m₁) (Label (Fin F'.T.numVertices))) → ℕ}
    (hκ' : IsCollarCode κ')
    (hK : (collaredCompletion (baseUnion m₀ m₁) (generated A) carrier
      F.baseMap).IsSingularManifold)
    {P : Set (Fin 4 → WithTop (CollarVertex (BaseVertex m₀ m₁) (Label (Fin F.T.numVertices))))}
    (hP : (collaredCompletion (baseUnion m₀ m₁) (generated A) carrier F.baseMap).IsOrientation P)
    {c₀ : m₀.Col φ R} {c₁ : m₁.Col φ R} {S : k}
    (hS : S ∈ completedSums φ R F'.baseMap (F'.deg φ) minVertex carrier κ' c₀ c₁
      ((generated A).map e) ((mapTopTop e ∘ ·) '' P)) :
    S ∈ completedSums φ R F.baseMap (F.deg φ) minVertex carrier κ c₀ c₁ (generated A) P := by
  classical
  obtain ⟨l', hl', rfl⟩ := hS
  obtain ⟨l₀, hone, hmid⟩ :=
    exists_gauge_deg_of_subdivision hH hc hA hpos hsupp φ hA' haff
  have hvert : ∀ {v}, v ∈ (generated A).vertices → v ∈ verts A :=
    fun h => Canon.Stellar.vertices_generated_subset h
  let l : Label (Fin F.T.numVertices) → G := fun y =>
    if y ∈ verts A then l' (e y) * l₀ y else 1
  have hbase : ∀ y ∈ verts A, ∀ σ ∈ (baseUnion m₀ m₁).faces,
      carrier y ⊆ σ.image F.baseMap → carrier (e y) ⊆ σ.image F'.baseMap := by
    rintro y ⟨s, hs, hys⟩ σ hσ hy
    simpa using (biUnion_carrier_subset_iff hH hc hA hpos hsupp
      (hcx.mono hs (Finset.singleton_subset_iff.2 hys)) hσ).2 (by simpa using hy)
  refine ⟨l, fun y σ hσ hy => ?_, (completedSum_map φ R hκ hD (F.hasBaseDegrees φ)
    (fun v => minVertex_mem v) (fun a ha => ⟨_, hA a ((mem_generated hcx).1 ha).2, subset_rfl⟩)
    hκ' (fun a ha b hb => he (hvert ha) (hvert hb)) (fun a ha σ hσ =>
      biUnion_carrier_subset_iff hH hc hA hpos hsupp ((mem_generated hcx).1 ha).2 hσ)
    (fun a b hab => ?_) hK hP c₀ c₁).symm⟩
  · simp only [l]
    split_ifs with hyA
    · rw [hone y σ hσ hy, mul_one]
      exact hl' _ σ hσ (hbase y hyA σ hσ hy)
    · rfl
  -- the degrees of an edge of the cylinder
  let L₀ : CollarVertex (BaseVertex m₀ m₁) (Label (Fin F.T.numVertices)) → G := topGauge l₀
  have htopA : ∀ v, top v ∈ ({a, b} : Finset _) → v ∈ verts A := fun v hv =>
    hvert (subset_vertices_of_mem ((mem_collared.1 hab).2.1.resolve_left
      (Finset.ne_empty_of_mem (mem_topPart.2 hv))) (mem_topPart.2 hv))
  suffices key : F'.deg φ (project F'.baseMap (mapTop minVertex (mapTop e a)))
      (project F'.baseMap (mapTop minVertex (mapTop e b))) =
        L₀ b * F.deg φ (project F.baseMap (mapTop minVertex a))
          (project F.baseMap (mapTop minVertex b)) * (L₀ a)⁻¹ by
    have hg : ∀ z ∈ ({a, b} : Finset _),
        topGauge l z = topGauge l' (mapTop e z) * L₀ z := fun z hz => by
      rcases z with v | u | σ
      · simp [topGauge, mapTop, l, L₀, htopA v hz]
      · simp [topGauge, mapTop, L₀]
      · simp [topGauge, mapTop, L₀]
    simp only [liftDeg, gaugeDeg, key, hg a (by simp), hg b (by simp)]
    group
  by_cases htops : ∀ z ∈ ({a, b} : Finset _), ∃ v, z = top v
  · obtain ⟨y, rfl⟩ := htops a (by simp)
    obtain ⟨z, rfl⟩ := htops b (by simp)
    have hyz : ({y, z} : Finset _) ∈ A := by
      have h := (mem_collared.1 hab).2.1.resolve_left
        (Finset.ne_empty_of_mem (mem_topPart.2 (Finset.mem_insert_self _ _)))
      refine hcx.mono ((mem_generated hcx).1 h).2 ?_
      simp [Finset.insert_subset_iff]
    exact hmid _ hyz y (by simp) z (by simp)
  -- otherwise the edge lies over a simplex of the bases
  obtain ⟨σ, hσ, hσz⟩ : ∃ σ ∈ (baseUnion m₀ m₁).faces, ∀ z ∈ ({a, b} : Finset _),
      (∀ v, z = top v → carrier v ⊆ σ.image F.baseMap) ∧ (∀ u, z = bottom u → u ∈ σ) ∧
        ∀ τ, z = centre τ → τ.1 ⊆ σ := by
    obtain ⟨-, -, ⟨hb0, hC0⟩ | ⟨hC, hB, -, hle⟩⟩ := mem_collared.1 hab
    · refine absurd (fun z hz => ?_) htops
      rcases z with v | u | τ
      · exact ⟨v, rfl⟩
      · exact absurd hb0 (Finset.ne_empty_of_mem (mem_bottomPart.2 hz))
      · exact absurd hC0 (Finset.ne_empty_of_mem (mem_centrePart.2 hz))
    rcases (centrePart ({a, b} : Finset _)).eq_empty_or_nonempty with h0 | hne
    · obtain hb | ⟨hnt, hbL⟩ := hB
      · refine absurd (fun z hz => ?_) htops
        rcases z with v | u | τ
        · exact ⟨v, rfl⟩
        · exact absurd hb (Finset.ne_empty_of_mem (mem_bottomPart.2 hz))
        · exact absurd h0 (Finset.ne_empty_of_mem (mem_centrePart.2 hz))
      refine ⟨_, hbL, fun z hz => ⟨fun v hv => absurd ⟨v, mem_topPart.2 (hv ▸ hz)⟩ hnt,
        fun u hu => mem_bottomPart.2 (hu ▸ hz),
        fun τ hτ => absurd h0 (Finset.ne_empty_of_mem (mem_centrePart.2 (hτ ▸ hz)))⟩⟩
    · obtain ⟨σ, hσ, hmax⟩ :=
        Finset.exists_max_image (centrePart ({a, b} : Finset _)) (fun σ => σ.1.card) hne
      refine ⟨σ.1, (hC σ hσ).1, fun z hz => ⟨fun v hv => ?_,
        fun u hu => (hle σ hσ).1 (mem_bottomPart.2 (hu ▸ hz)), fun τ hτ => ?_⟩⟩
      · exact (Finset.subset_biUnion_of_mem carrier (mem_topPart.2 (hv ▸ hz))).trans (hle σ hσ).2
      · rcases (hC σ hσ).2 τ (mem_centrePart.2 (hτ ▸ hz)) with h | h
        · exact (Finset.eq_of_subset_of_card_le h (hmax τ (mem_centrePart.2 (hτ ▸ hz)))).ge
        · exact h
  have hw : ∀ z ∈ ({a, b} : Finset _), ∃ w ∈ σ, L₀ z = 1 ∧
      project F.baseMap (mapTop minVertex z) = F.baseMap w ∧
      project F'.baseMap (mapTop minVertex (mapTop e z)) = F'.baseMap w := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hσz z hz
    rcases z with v | u | τ
    · obtain ⟨w, hw, hw₁, hw₂⟩ :=
        exists_minVertex_eq hH hc hA hpos hsupp hcx (htopA v hz) hσ (h1 v rfl)
      exact ⟨w, hw, hone v σ hσ (h1 v rfl), hw₁, hw₂⟩
    · exact ⟨u, h2 u rfl, rfl, rfl, rfl⟩
    · exact ⟨τ.1.min' τ.2, h3 τ rfl (Finset.min'_mem _ _), rfl, rfl, rfl⟩
  obtain ⟨wa, hwa, hLa, hFa, hFa'⟩ := hw a (by simp)
  obtain ⟨wb, hwb, hLb, hFb, hFb'⟩ := hw b (by simp)
  rw [hFa, hFa', hFb, hFb', hLa, hLb, one_mul, inv_one, mul_one]
  exact F'.deg_baseMap_eq φ F (mem_faces_of_subset hσ
    (Finset.insert_subset hwa (Finset.singleton_subset_iff.2 hwb)) (Finset.insert_nonempty _ _))

end Filling

end HQFT.StateSum

end
