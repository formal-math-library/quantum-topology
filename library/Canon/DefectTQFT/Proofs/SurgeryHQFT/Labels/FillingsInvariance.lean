/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Fillings
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Invariance

/-!
# Invariant quantities on full fillings

A quantity of oriented triangulations with degrees that is invariant under changes has the same
value on all full fillings of the same marks.

## Main results

* `HQFT.StateSum.Filling.IsFull.eq_of_isChangeInvariant`: the value is the same.
-/

open scoped Manifold ContDiff Topology
open Set Function AbstractSimplicialComplex DefectTQFT DefectTQFT.Away
open Canon.Stellar (baseFaces push)

noncomputable section

namespace HQFT.StateSum.Filling

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
  (κ : FundamentalGroup.Concat X x ≃* G) {W : XCobordism.{0} X x 2} {m₀ : Mark x W.xBase₀}
  {m₁ : Mark x W.xBase₁} {α : Sort*}

open Classical in
/-- **Full fillings have one value.** -/
theorem IsFull.eq_of_isChangeInvariant
    {v : ∀ T : TriangulationB W.W, (T.Simplex 3 → ℤˣ) →
      (Fin T.numVertices → Fin T.numVertices → G) → α}
    (hv : IsChangeInvariant (d := 2) W.orientation.toOrientation v)
    {F F' : Filling W m₀ m₁} (hF : F.IsFull) (hF' : F'.IsFull) :
    v F'.T F'.sign (F'.deg κ) = v F.T F.sign (F.deg κ) := by
  set S := m₀.T.sum m₁.T with hS
  let B := DefectTQFT.SurgeryHQFT.cobordismBordism W
  -- names that agree on the bases
  set φ : Fin F.T.numVertices ↪ ℕ := Fin.valEmbedding with hφ
  let g : Fin F'.T.numVertices → ℕ := Function.extend F'.baseVertex
    (fun u => (F.baseVertex u : ℕ)) fun v => F.T.numVertices + v
  have hg : Injective g := by
    intro a b h
    by_cases ha : ∃ u, F'.baseVertex u = a
    · obtain ⟨u, rfl⟩ := ha
      by_cases hb : ∃ w, F'.baseVertex w = b
      · obtain ⟨w, rfl⟩ := hb
        simp only [g, F'.injective_baseVertex.extend_apply] at h
        exact congrArg _ (F.injective_baseVertex (Fin.ext h))
      · simp only [g, F'.injective_baseVertex.extend_apply, Function.extend_apply' _ _ _ hb] at h
        omega
    · by_cases hb : ∃ w, F'.baseVertex w = b
      · obtain ⟨w, rfl⟩ := hb
        simp only [g, F'.injective_baseVertex.extend_apply, Function.extend_apply' _ _ _ ha] at h
        omega
      · simp only [g, Function.extend_apply' _ _ _ ha, Function.extend_apply' _ _ _ hb] at h
        exact Fin.ext (by omega)
  let φ' : Fin F'.T.numVertices ↪ ℕ := ⟨g, hg⟩
  have hbase : ∀ u, φ (F.baseVertex u) = φ' (F'.baseVertex u) := fun u => by
    show (F.baseVertex u : ℕ) = g (F'.baseVertex u)
    simp only [g, F'.injective_baseVertex.extend_apply]
  -- degrees on the names
  have hdeg : ∀ {T : TriangulationB W.W} (η : Fin T.numVertices ↪ ℕ)
      (h : Fin T.numVertices → Fin T.numVertices → G),
      ∃ D : Option ℕ → Option ℕ → G, ∀ a b, D (some (η a)) (some (η b)) = h a b := fun {T} η h => by
    refine ⟨fun a b => if e : (∃ i, some (η i) = a) ∧ ∃ j, some (η j) = b then
      h e.1.choose e.2.choose else 1, fun a b => ?_⟩
    have e : (∃ i, some (η i) = some (η a)) ∧ ∃ j, some (η j) = some (η b) :=
      ⟨⟨a, rfl⟩, b, rfl⟩
    simp only [dif_pos e]
    rw [η.injective (Option.some_injective _ e.1.choose_spec),
      η.injective (Option.some_injective _ e.2.choose_spec)]
  obtain ⟨D, hD⟩ := hdeg φ (F.deg κ)
  obtain ⟨D', hD'⟩ := hdeg φ' (F'.deg κ)
  obtain ⟨C, C', hC, -, hCb, hCb', hch⟩ := hF.labelledChain κ hF' φ φ'
    (fun u => by simpa using hbase (Fin.castAdd _ u))
    (fun u => by simpa using hbase (Fin.natAdd _ u))
    (fun a b _ => hD a b) fun a b _ => hD' a b
  set P : Finset ℕ := Finset.univ.image (φ ∘ F.baseVertex)
  let p : NamedTriangulation W.W ℕ := ⟨F.T, φ⟩
  let p' : NamedTriangulation W.W ℕ := ⟨F'.T, φ'⟩
  have hfin := isFiniteComplex_coned (P := (P : Set ℕ)) p.isFiniteComplex_faces
  have happex : ∀ {t : Finset ℕ}, t ∈ apexFaces (coned (P : Set ℕ) p.faces) ↔
      t ∈ p.faces ∧ t ⊆ P := fun {t} => by
    have e : Finset.eraseNone (insert none (t.image some)) = t := by
      ext
      simp
    show _ ∈ coned _ _ ↔ _
    rw [mem_coned, e]
    exact ⟨fun h => ⟨h.1, Finset.coe_subset.1 (h.2 (Finset.mem_insert_self _ _))⟩,
      fun h => ⟨h.1, fun _ => Finset.coe_subset.2 h.2⟩⟩
  -- the boundary is spanned by the vertices of the bases
  have hBV : IsBoundaryVertexSet (m := 2) F.T (Finset.univ.image F.baseVertex) :=
    isBoundaryVertexSet_range
      (DefectTQFT.boundary_eq_endsCollar B) F.injective_baseVertex
      (fun s => ⟨hF s, F.image_baseVertex_mem⟩) F.apply_baseVertex
  have hsupp : ∀ z, InFaces (apexFaces (coned (P : Set ℕ) p.faces)) (p.coord z) →
      ∀ i, (z : Fin F.T.numVertices → ℝ) i ≠ 0 → ∃ u, F.baseVertex u = i := by
    rintro z ⟨t, ht, -, hsupp, -⟩ i hi
    have hit : φ i ∈ P := (happex.1 ht).2 (by_contra fun h => hi ((p.coord_name z i).symm.trans
      (hsupp _ h)))
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hit
    exact ⟨u, φ.injective hu⟩
  have hbd : ∀ z, p.T.toHomeomorph z ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
      InFaces (apexFaces (coned (P : Set ℕ) p.faces)) (p.coord z) := fun z => by
    refine (hBV z).trans ⟨fun h => ?_, fun h i hi => ?_⟩
    · obtain ⟨t, ht, hiff, h0, hsum⟩ := (p.inFaces_coord z).exists_support p.isFiniteComplex_faces
      refine ⟨t, happex.2 ⟨ht, fun v hv => ?_⟩, h0, fun v hv => not_not.1 (mt (hiff v).2 hv), hsum⟩
      obtain ⟨i, hi⟩ : ∃ i, φ i = v := by
        by_contra hne
        exact (hiff v).1 hv (Function.extend_apply' (f := p.name) _ _ v hne)
      obtain ⟨u, -, hu⟩ := Finset.mem_image.1 (h i ((p.coord_name z i) ▸ hi.symm ▸ (hiff v).1 hv))
      exact Finset.mem_image.2 ⟨u, Finset.mem_univ u, (congrArg φ hu).trans hi⟩
    · obtain ⟨u, rfl⟩ := hsupp z h i hi
      exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have hlinks : SphereLinks none (2 + 1 + 1) (coned (P : Set ℕ) p.faces) := by
    have h := sphereLinks_coned_rename F.isOfClass hBV φ
    rwa [Finset.image_image] at h
  have hnone : {none} ∈ coned (P : Set ℕ) p.faces :=
    ⟨by simpa using p.isFiniteComplex_faces.empty_mem, fun _ => by simp⟩
  refine Eq.trans ?_ (Eq.trans (IsChangeInvariant.eq_of_labelledChain hv (p := p) (p' := p')
    hch hfin hlinks hnone base_coned.symm base_coned.symm (isTopCycle_coe hC) ?_ hbd ?_ ?_
    F.isFundamentalCycle
    ?_ F'.isFundamentalCycle ?_) ?_)
  · exact congrArg (v F'.T F'.sign) (funext fun a => funext fun b => (hD' a b).symm)
  · exact isFlatOff_of_eq_edgeDegree (P := P) κ φ F.path fun a b _ => hD a b
  · -- the two fillings are equal on the bases
    intro z z' hz e
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 z.2
    let y : Fin S.numVertices → ℝ := fun u => (z : Fin F.T.numVertices → ℝ) (F.baseVertex u)
    let t := Finset.univ.filter fun u => y u ≠ 0
    have hy : ∀ u, 0 ≤ y u := fun u => hzs.1.1 _
    have hsum : ∑ u, y u = 1 := by
      refine Eq.trans ?_ hzs.1.2
      show ∑ u, (z : Fin F.T.numVertices → ℝ) (F.baseVertex u) = _
      rw [← Finset.sum_image (f := (z : Fin F.T.numVertices → ℝ)) F.injective_baseVertex.injOn]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by_contra fun h => hi ?_
      obtain ⟨u, rfl⟩ := hsupp z hz i h
      exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
    have ht : t ∈ S.faces := hF t <| F.T.down_closed s hs _
      (Finset.image_subset_iff.2 fun u hu => by_contra fun h =>
        (Finset.mem_filter.1 hu).2 (hzs.2 _ h))
      (Finset.Nonempty.image (Finset.nonempty_iff_ne_empty.2 fun h0 => by
        have : ∀ u, y u = 0 := fun u => by_contra fun hu =>
          Finset.notMem_empty u (h0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩)
        simp [this] at hsum) _)
    let y' : S.complex.stdRealization :=
      ⟨y, mem_iUnion₂.2 ⟨t, ht, ⟨hy, hsum⟩, fun u hu => by simpa [t] using hu⟩⟩
    exact (F.apply_baseVertex y' z fun u => rfl).trans (F'.apply_baseVertex y' z' fun u => by
      show _ = (z : Fin F.T.numVertices → ℝ) (F.baseVertex u)
      exact (p'.coord_name z' _).symm.trans ((congrArg _ (hbase u).symm).trans
        ((congrFun e.symm _).trans (p.coord_name z _)))).symm
  · -- the same order on the edges of the bases
    intro i j i' j' hi hj hB hij
    obtain ⟨hface, hsub⟩ := happex.1 hB
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 (hsub (Finset.mem_insert_self _ _))
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1
      (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    obtain rfl := φ.injective hu
    obtain rfl := φ.injective hw
    obtain rfl := φ'.injective ((hbase u).symm.trans hi)
    obtain rfl := φ'.injective ((hbase w).symm.trans hj)
    have huw : ({u, w} : Finset _) ∈ S.faces := hF _ <| by
      obtain ⟨t, ht, he⟩ := hface
      have he' : t.image φ = ({u, w} : Finset _).image (φ ∘ F.baseVertex) :=
        (show t.image φ = _ from he).trans (by
          rw [Finset.image_insert, Finset.image_singleton]; rfl)
      rw [← Finset.image_image] at he'
      rw [← Finset.image_injective φ.injective he']
      refine ht.resolve_left fun h0 => ?_
      subst h0
      exact Finset.notMem_empty u (((Finset.image_eq_empty.1 (Finset.image_eq_empty.1
        (he'.symm.trans (Finset.image_empty _))) : ({u, w} : Finset _) = ∅)) ▸
          Finset.mem_insert_self u {w})
    rcases (m₀.T.mem_sum_faces m₁.T).1 huw with ⟨t, ht, et⟩ | ⟨t, ht, et⟩
    all_goals
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (et.symm ▸ Finset.mem_insert_self u {w})
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1
        (et.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      have hab : ∀ {a' b'}, a' ∈ t → b' ∈ t → ({a', b'} : Finset _) ⊆ t := fun h h' =>
        Finset.insert_subset h (Finset.singleton_subset_iff.2 h')
    · simp only [baseVertex_castAdd] at hij ⊢
      have h := fun {a' b'} (h : a' ∈ t) (h' : b' ∈ t) =>
        m₀.T.down_closed _ ht _ (hab h h') (Finset.insert_nonempty _ _)
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact F'.lt₀ a b hlt (h ha hb)
      · exact absurd hij (lt_irrefl _)
      · exact absurd (F.lt₀ b a hgt (h hb ha)) hij.not_gt
    · simp only [baseVertex_natAdd] at hij ⊢
      have h := fun {a' b'} (h : a' ∈ t) (h' : b' ∈ t) =>
        m₁.T.down_closed _ ht _ (hab h h') (Finset.insert_nonempty _ _)
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact F'.lt₁ a b hlt (h ha hb)
      · exact absurd hij (lt_irrefl _)
      · exact absurd (F.lt₁ b a hgt (h hb ha)) hij.not_gt
  · funext f
    exact (baseChain_apply C f).symm.trans (DFunLike.congr_fun hCb f)
  · funext f
    exact (baseChain_apply C' f).symm.trans (DFunLike.congr_fun hCb' f)
  · exact congrArg (v F.T F.sign) (funext fun a => funext fun b => hD a b)

end HQFT.StateSum.Filling

end
