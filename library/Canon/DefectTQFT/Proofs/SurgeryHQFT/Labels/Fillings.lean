/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.BordismUniqueness
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.FullBoundary
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism

/-!
# Full fillings of the same marks are joined by moves

A filling is full when its vertices at the bases span only the simplices of the bases. The
completions of two full fillings of the same marks, named alike at the bases, are joined by
bistellar moves that keep the bases, gauges that are trivial there and renamings, carrying the
signs and the degrees of the fillings.

## Main definitions

* `HQFT.StateSum.Filling.baseVertex`: the vertices of both bases together.
* `HQFT.StateSum.Filling.IsFull`: full fillings.

## Main results

* `HQFT.StateSum.Filling.IsFull.labelledChain`: the chain.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold AbstractSimplicialComplex TriangulationB DefectTQFT DefectTQFT.Away
open Canon.Stellar (baseFaces push IsCycle)
open DefectTQFT.SurgeryHQFT (cobordismBordism cobordismBordism_inCollar cobordismBordism_outCollar)

noncomputable section

namespace HQFT.StateSum

/-- A map is a local diffeomorphism at a point of an open piece if it is one on the piece. -/
private theorem isLocalDiffeomorphAt_of_section {E₁ E₂ H₁ H₂ N N' A : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I : ModelWithCorners ℝ E₁ H₁} {K : ModelWithCorners ℝ E₂ H₂} {n : WithTop ℕ∞}
    [TopologicalSpace N] [ChartedSpace H₁ N] [TopologicalSpace N'] [ChartedSpace H₁ N']
    [TopologicalSpace A] [ChartedSpace H₂ A] {i : N' → N} {r : N → N'} {F : N → A} {f : N' → A}
    {y : N'} (hi : ContMDiff I I n i) (hr : ContMDiff I I n r) (hri : ∀ w, r (i w) = w)
    (ho : IsOpenMap i) (hF : ∀ w, F (i w) = f w) (h : IsLocalDiffeomorphAt I K n f y) :
    IsLocalDiffeomorphAt I K n F (i y) := by
  obtain ⟨Φ, hy, hΦ⟩ := h
  have hir : ∀ z ∈ Set.range i, i (r z) = z := by
    rintro _ ⟨w, rfl⟩
    rw [hri]
  have hs : ∀ w ∈ Φ.source, r (i w) ∈ Φ.source := fun w hw => by
    rw [hri]
    exact hw
  exact ⟨{
    toFun := fun z => Φ.toFun (r z)
    invFun := fun a => i (Φ.invFun a)
    source := Set.range i ∩ r ⁻¹' Φ.source
    target := Φ.target
    map_source' := fun z hz => Φ.map_source' (show r z ∈ Φ.source from hz.2)
    map_target' := fun a ha => ⟨Set.mem_range_self _, hs _ (Φ.map_target' ha)⟩
    left_inv' := fun z hz =>
      (congrArg i (Φ.left_inv' (show r z ∈ Φ.source from hz.2))).trans (hir z hz.1)
    right_inv' := fun a ha => (congrArg Φ.toFun (hri _)).trans (Φ.right_inv' ha)
    open_source := ho.isOpen_range.inter (Φ.open_source.preimage hr.continuous)
    open_target := Φ.open_target
    contMDiffOn_toFun := Φ.contMDiffOn_toFun.comp hr.contMDiffOn fun z hz => hz.2
    contMDiffOn_invFun := hi.comp_contMDiffOn Φ.contMDiffOn_invFun },
    ⟨Set.mem_range_self y, hs y hy⟩,
    fun z (hz : z ∈ Set.range i ∩ r ⁻¹' Φ.source) =>
      (congrArg F (hir z hz.1)).symm.trans
        ((hF (r z)).trans (hΦ (show r z ∈ Φ.source from hz.2)))⟩

/-- Two collars that are local diffeomorphisms make one of the disjoint union. -/
private theorem isLocalDiffeomorph_elimCollar {E₁ E₂ E₃ H₁ H₂ H₃ P M M' A : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    {I : ModelWithCorners ℝ E₁ H₁} {J : ModelWithCorners ℝ E₂ H₂}
    {K : ModelWithCorners ℝ E₃ H₃} {n : WithTop ℕ∞}
    [TopologicalSpace P] [ChartedSpace H₂ P] [TopologicalSpace M] [ChartedSpace H₁ M]
    [TopologicalSpace M'] [ChartedSpace H₁ M'] [TopologicalSpace A] [ChartedSpace H₃ A]
    {f : P × M → A} {g : P × M' → A} (hf : IsLocalDiffeomorph (J.prod I) K n f)
    (hg : IsLocalDiffeomorph (J.prod I) K n g) :
    IsLocalDiffeomorph (J.prod I) K n (DefectTQFT.elimCollar f g) := by
  rintro ⟨p, a | a⟩
  · exact isLocalDiffeomorphAt_of_section (y := (p, a)) (f := f)
      (i := (Prod.map id Sum.inl : P × M → P × (M ⊕ M')))
      (r := (Prod.map id (Sum.elim id fun _ => a) : P × (M ⊕ M') → P × M))
      (ContMDiff.prodMap contMDiff_id ContMDiff.inl)
      (ContMDiff.prodMap contMDiff_id (ContMDiff.sumElim contMDiff_id contMDiff_const))
      (fun _ => rfl) (IsOpenMap.prodMap IsOpenMap.id isOpenMap_inl) (fun _ => rfl) (hf (p, a))
  · exact isLocalDiffeomorphAt_of_section (y := (p, a)) (f := g)
      (i := (Prod.map id Sum.inr : P × M' → P × (M ⊕ M')))
      (r := (Prod.map id (Sum.elim (fun _ => a) id) : P × (M ⊕ M') → P × M'))
      (ContMDiff.prodMap contMDiff_id ContMDiff.inr)
      (ContMDiff.prodMap contMDiff_id (ContMDiff.sumElim contMDiff_const contMDiff_id))
      (fun _ => rfl) (IsOpenMap.prodMap IsOpenMap.id isOpenMap_inr) (fun _ => rfl) (hg (p, a))

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- Two paths to the base point homotopic to a third close the constant path trivially. -/
theorem holonomy_cast_refl {M : Type*} [TopologicalSpace M] {G : Type*} [Group G]
    (κ : FundamentalGroup.Concat X x ≃* G) (g : C(M, X)) {a b : M} (e : a = b)
    {γa : Path (g a) x} {γb : Path (g b) x} {y : X} {p : Path y x}
    (ha : ∃ h : y = g a, (γa.cast h rfl).Homotopic p)
    (hb : ∃ h : y = g b, (γb.cast h rfl).Homotopic p) :
    holonomy κ g γa γb ((Path.refl a).cast rfl e.symm) = 1 := by
  subst e
  obtain ⟨rfl, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact (holonomy_congr κ g (.refl _) (ha.trans hb.symm).symm (.refl _)).trans
    (holonomy_refl κ g γa)

namespace Filling

variable {W : XCobordism.{0} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
  (F : Filling W m₀ m₁)

/-- The vertices of both bases together. -/
def baseVertex : Fin (m₀.T.numVertices + m₁.T.numVertices) → Fin F.T.numVertices :=
  Fin.addCases (motive := fun _ => Fin F.T.numVertices) F.ι₀ F.ι₁

@[simp]
theorem baseVertex_castAdd (v : Fin m₀.T.numVertices) :
    F.baseVertex (Fin.castAdd m₁.T.numVertices v) = F.ι₀ v :=
  Fin.addCases_left v

@[simp]
theorem baseVertex_natAdd (v : Fin m₁.T.numVertices) :
    F.baseVertex (Fin.natAdd m₀.T.numVertices v) = F.ι₁ v :=
  Fin.addCases_right v

/-- A filling is full if its vertices at the bases span only simplices of the bases. -/
def IsFull : Prop :=
  ∀ s, s.image F.baseVertex ∈ F.T.faces → s ∈ (m₀.T.sum m₁.T).faces

/-- The vertices of the bases are distinct. -/
theorem injective_baseVertex : Injective F.baseVertex := by
  intro u v h
  induction u using Fin.addCases with
  | left a =>
    induction v using Fin.addCases with
    | left b => simp only [baseVertex_castAdd] at h; rw [F.injective₀ h]
    | right b =>
      simp only [baseVertex_castAdd, baseVertex_natAdd] at h
      exact absurd h (F.ι₀_ne_ι₁ a b)
  | right a =>
    induction v using Fin.addCases with
    | left b =>
      simp only [baseVertex_castAdd, baseVertex_natAdd] at h
      exact absurd h.symm (F.ι₀_ne_ι₁ b a)
    | right b => simp only [baseVertex_natAdd] at h; rw [F.injective₁ h]

/-- The simplices of the bases are simplices. -/
theorem image_baseVertex_mem {s : Finset (Fin (m₀.T.numVertices + m₁.T.numVertices))}
    (hs : s ∈ (m₀.T.sum m₁.T).faces) : s.image F.baseVertex ∈ F.T.faces := by
  rcases (m₀.T.mem_sum_faces m₁.T).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · rw [Finset.image_image]
    exact (Finset.image_congr fun v _ => F.baseVertex_castAdd v).symm ▸ F.mem₀ t ht
  · rw [Finset.image_image]
    exact (Finset.image_congr fun v _ => F.baseVertex_natAdd v).symm ▸ F.mem₁ t ht

/-- The bases sit at the bottoms of the collars. -/
theorem apply_baseVertex (y : (m₀.T.sum m₁.T).complex.stdRealization)
    (z : F.T.complex.stdRealization)
    (h : ∀ v, (z : Fin F.T.numVertices → ℝ) (F.baseVertex v) = y.1 v) :
    F.T.toHomeomorph z =
      DefectTQFT.elimCollar (cobordismBordism W).inCollar (cobordismBordism W).outCollar
        (halfLineMk 0, (m₀.T.sum m₁.T).toHomeomorph y) := by
  classical
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
  rcases (m₀.T.mem_sum_faces m₁.T).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · let p : m₀.T.complex.stdRealization :=
      ⟨_, mem_iUnion₂.2 ⟨t, ht, (comp_mem_closedFace_image (Fin.castAdd_injective _ _) hy).1⟩⟩
    rw [m₀.T.sum_toHomeomorph_of_castAdd m₁.T p y fun v => rfl]
    exact (F.apply₀ p z fun v => (congrArg z.1 (F.baseVertex_castAdd v).symm).trans (h _)).trans
      (cobordismBordism_inCollar W _).symm
  · let p : m₁.T.complex.stdRealization :=
      ⟨_, mem_iUnion₂.2 ⟨t, ht, (comp_mem_closedFace_image (Fin.natAdd_injective _ _) hy).1⟩⟩
    rw [m₀.T.sum_toHomeomorph_of_natAdd m₁.T p y fun v => rfl]
    exact (F.apply₁ p z fun v => (congrArg z.1 (F.baseVertex_natAdd v).symm).trans (h _)).trans
      (cobordismBordism_outCollar W _).symm

variable {F} {F' : Filling W m₀ m₁} {G : Type*} [Group G]
  (κ : FundamentalGroup.Concat X x ≃* G)

/-- The paths of two fillings of the same marks agree on the bases. -/
theorem holonomy_baseVertex (u : Fin (m₀.T.numVertices + m₁.T.numVertices)) :
    ∃ e : F.T.vertex (F.baseVertex u) = F'.T.vertex (F'.baseVertex u),
      holonomy κ W.charMap (F.path (F.baseVertex u)) (F'.path (F'.baseVertex u))
        ((Path.refl _).cast rfl e.symm) = 1 := by
  induction u using Fin.addCases with
  | left a =>
    rw [F.baseVertex_castAdd, F'.baseVertex_castAdd]
    have e : F.T.vertex (F.ι₀ a) = F'.T.vertex (F'.ι₀ a) :=
      (vertex_eq_apply (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) F.apply₀ F.injective₀
        a).trans (vertex_eq_apply (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) F'.apply₀
        F'.injective₀ a).symm
    exact ⟨e, holonomy_cast_refl κ _ e (F.path₀ a) (F'.path₀ a)⟩
  | right a =>
    rw [F.baseVertex_natAdd, F'.baseVertex_natAdd]
    have e : F.T.vertex (F.ι₁ a) = F'.T.vertex (F'.ι₁ a) :=
      (vertex_eq_apply (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) F.apply₁ F.injective₁
        a).trans (vertex_eq_apply (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) F'.apply₁
        F'.injective₁ a).symm
    exact ⟨e, holonomy_cast_refl κ _ e (F.path₁ a) (F'.path₁ a)⟩

/-- The degrees of two fillings of the same marks agree on the bases. -/
theorem deg_baseVertex {u v : Fin (m₀.T.numVertices + m₁.T.numVertices)}
    (huv : {u, v} ∈ (m₀.T.sum m₁.T).faces) :
    F'.deg κ (F'.baseVertex u) (F'.baseVertex v) = F.deg κ (F.baseVertex u) (F.baseVertex v) := by
  classical
  rcases (m₀.T.mem_sum_faces m₁.T).1 huv with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
  all_goals
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (e.symm ▸ Finset.mem_insert_self u {v})
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1
      (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have hab : ({a, b} : Finset _) ⊆ t :=
      Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)
  · have h := m₀.T.down_closed _ ht _ hab (Finset.insert_nonempty _ _)
    rw [F.baseVertex_castAdd, F.baseVertex_castAdd, F'.baseVertex_castAdd,
      F'.baseVertex_castAdd, F.deg_ι₀ κ h, F'.deg_ι₀ κ h]
  · have h := m₁.T.down_closed _ ht _ hab (Finset.insert_nonempty _ _)
    rw [F.baseVertex_natAdd, F.baseVertex_natAdd, F'.baseVertex_natAdd,
      F'.baseVertex_natAdd, F.deg_ι₁ κ h, F'.deg_ι₁ κ h]

open Classical in
/-- **Full fillings of the same marks.** Their completions, with their signs and degrees, are
joined. -/
theorem IsFull.labelledChain (hF : F.IsFull) (hF' : F'.IsFull) {V : Type} [DecidableEq V]
    [Infinite V] (φ : Fin F.T.numVertices ↪ V) (φ' : Fin F'.T.numVertices ↪ V)
    (h₀ : ∀ u, φ (F.ι₀ u) = φ' (F'.ι₀ u)) (h₁ : ∀ u, φ (F.ι₁ u) = φ' (F'.ι₁ u))
    {D D' : Option V → Option V → G}
    (hD : ∀ v w, {v, w} ∈ F.T.faces → D (some (φ v)) (some (φ w)) = F.deg κ v w)
    (hD' : ∀ v w, {v, w} ∈ F'.T.faces → D' (some (φ' v)) (some (φ' w)) = F'.deg κ v w) :
    ∃ C C' : (Fin (2 + 1 + 1) → Option V) →₀ ℤ,
      IsCycle (coned (↑(Finset.univ.image (φ ∘ F.baseVertex)))
        (Pachner.rename φ (baseFaces F.T.complex))) C ∧
      IsCycle (coned (↑(Finset.univ.image (φ ∘ F.baseVertex)))
        (Pachner.rename φ' (baseFaces F'.T.complex))) C' ∧
      baseChain C = push φ (signedTuples F.T F.sign) ∧
      baseChain C' = push φ' (signedTuples F'.T F'.sign) ∧
      LabelledChain none
        (coned (↑(Finset.univ.image (φ ∘ F.baseVertex)))
          (Pachner.rename φ (baseFaces F.T.complex)), ⇑C, D)
        (coned (↑(Finset.univ.image (φ ∘ F.baseVertex)))
          (Pachner.rename φ' (baseFaces F'.T.complex)), ⇑C', D') :=
  let B := cobordismBordism W
  labelledChain_of_fullBoundary κ (m := 2) 
    (Y := (toClosedSurface W.xBase₀).carrier ⊕ (toClosedSurface W.xBase₁).carrier) (by norm_num)
    (isLocalDiffeomorph_elimCollar B.isLocalDiffeomorph_inCollar B.isLocalDiffeomorph_outCollar)
    (injective_endsCollar B) (boundary_eq_endsCollar B)
    (isOfClass_sum m₀.isOfClass m₁.isOfClass) F.isOfClass F'.isOfClass
    F.injective_baseVertex F'.injective_baseVertex
    (fun s => ⟨hF s, F.image_baseVertex_mem⟩) (fun s => ⟨hF' s, F'.image_baseVertex_mem⟩)
    F.apply_baseVertex F'.apply_baseVertex φ φ'
    (fun u => by
      induction u using Fin.addCases with
      | left a => rw [F.baseVertex_castAdd, F'.baseVertex_castAdd]; exact h₀ a
      | right b => rw [F.baseVertex_natAdd, F'.baseVertex_natAdd]; exact h₁ b)
    F.isFundamentalCycle F'.isFundamentalCycle F.path F'.path (holonomy_baseVertex κ)
    (fun _ _ huv => deg_baseVertex κ huv) hD hD'

end Filling

end HQFT.StateSum

end
