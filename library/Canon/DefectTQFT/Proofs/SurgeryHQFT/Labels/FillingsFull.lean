/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.FillingsInvariance
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.StarInvariance

/-!
# Invariant quantities on all fillings

Starring a simplex off the bases gives a filling of the same marks, with a path at the centre
through a vertex of the simplex, and keeps every quantity that is invariant under changes.
Starring the simplices that spoil fullness one after another gives a full filling, so invariant
quantities have one value on all fillings of the same marks.

## Main definitions

* `HQFT.StateSum.Filling.baseFaceSet`: the simplices of the bases in a filling.

## Main results

* `HQFT.StateSum.Filling.exists_isFull`: a full filling with the same value.
* `HQFT.StateSum.Filling.eq_of_isChangeInvariant`: the value is the same on all fillings.
-/

open scoped Manifold ContDiff Topology
open Finset Function AbstractSimplicialComplex DefectTQFT Manifold
open DefectTQFT.SurgeryHQFT (cobordismBordism)

noncomputable section

namespace HQFT.StateSum

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
  (κ : FundamentalGroup.Concat X x ≃* G)

/-- The degrees of the edges are flat on every face. -/
theorem isFlatOn_fillingDegree {M : Type*} [TopologicalSpace M] (T : TriangulationB M) (g : C(M, X))
    (γ : ∀ v, Path (g (T.vertex v)) x) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    _root_.StateSum.IsFlatOn (edgeDegree κ T g γ) (s : Set (Fin T.numVertices)) :=
  fun a ha b hb c hc => edgeDegree_trans κ T g γ <| T.down_closed _ hs _
    (by simp [insert_subset_iff, mem_coe.1 ha, mem_coe.1 hb, mem_coe.1 hc]) (insert_nonempty _ _)

namespace Filling

variable {W : XCobordism.{0} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
  (F : Filling W m₀ m₁)

/-- The simplices of the bases, in a filling. -/
def baseFaceSet : Set (Finset (Fin F.T.numVertices)) :=
  (fun s => s.image F.baseVertex) '' (m₀.T.sum m₁.T).faces

/-- The simplices that spoil fullness: their vertices lie in the bases, they do not. -/
def badFaces : Set (Finset (Fin F.T.numVertices)) :=
  {t | t ∈ F.T.faces ∧ (∀ w ∈ t, ∃ u, F.baseVertex u = w) ∧ t ∉ F.baseFaceSet}

/-- A filling without such simplices is full. -/
theorem isFull_of_badFaces_eq_empty (h : F.badFaces = ∅) : F.IsFull := by
  intro s hs
  by_contra hn
  refine Set.eq_empty_iff_forall_notMem.1 h _ ⟨hs, fun w hw => ?_, ?_⟩
  · obtain ⟨u, -, rfl⟩ := mem_image.1 hw
    exact ⟨u, rfl⟩
  · rintro ⟨r, hr, e⟩
    exact hn (image_injective F.injective_baseVertex e ▸ hr)

/-- The simplices of the bases form the boundary. -/
theorem isBoundarySet_baseFaceSet : IsBoundarySet (m := 2) F.T F.baseFaceSet := by
  classical
  intro y
  obtain ⟨hback, hfwd⟩ := exists_point_of_injective (S := m₀.T.sum m₁.T) (L := F.T.complex)
    F.injective_baseVertex fun r hr => F.image_baseVertex_mem hr
  show F.T.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ _
  rw [show (𝓡∂ (2 + 1)).boundary W.W = _ from
    boundary_eq_endsCollar (cobordismBordism W)]
  constructor
  · rintro ⟨⟨t, p⟩, ht, hx⟩
    obtain ⟨z, rfl⟩ := (m₀.T.sum m₁.T).toHomeomorph.surjective p
    obtain ⟨y', hy', r, hr, hs⟩ := hfwd z
    have ht0 : halfLineMk 0 = t := by
      have h0 : halfLineCoord t = 0 := ht
      rw [← h0]
      exact halfLineMk_coord t
    obtain rfl : y' = y := F.T.toHomeomorph.injective
      ((F.apply_baseVertex z y' hy').trans (by rw [ht0]; exact hx))
    exact hs ▸ ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, hs⟩
    obtain ⟨z, hz⟩ := hback y r hr hs.symm
    exact ⟨_, halfLineCoord_mk_of_nonneg le_rfl, (F.apply_baseVertex z y hz).symm⟩

open Classical in
/-- **Starring a simplex that spoils fullness.** -/
theorem exists_starred {α : Sort*}
    {v : ∀ T : TriangulationB W.W, (T.Simplex 3 → ℤˣ) →
      (Fin T.numVertices → Fin T.numVertices → G) → α}
    (hv : IsChangeInvariant (d := 2) W.orientation.toOrientation v) (hne : F.badFaces.Nonempty) :
    ∃ F' : Filling W m₀ m₁, F'.badFaces.ncard < F.badFaces.ncard ∧
      v F'.T F'.sign (F'.deg κ) = v F.T F.sign (F.deg κ) := by
  obtain ⟨f, hf, hfv, hend⟩ := hne
  have h2 : 1 < f.card := by
    by_contra h
    obtain ⟨w, rfl⟩ := card_eq_one.1
      (le_antisymm (not_lt.1 h) (F.T.nonempty_of_mem f hf).card_pos)
    obtain ⟨u, rfl⟩ := hfv w (mem_singleton_self w)
    exact hend ⟨{u}, (m₀.T.sum m₁.T).singleton_mem u, image_singleton _ _⟩
  have hfne : f.Nonempty := card_pos.1 (by omega)
  set T₁ := starTriangulation F.T f hf h2
  -- the simplices of the bases stay
  have hkeep : ∀ t ∈ F.baseFaceSet, t.image Fin.castSucc ∈ T₁.faces := by
    rintro _ ⟨r, hr, rfl⟩
    have htT := F.image_baseVertex_mem hr
    have e : oldPart ((r.image F.baseVertex).image Fin.castSucc) = r.image F.baseVertex := by
      ext i
      simp [mem_oldPart]
    refine (mem_starComplex (K := F.T.complex) (f := f) (hf := hf) (h2 := h2)).2
      ⟨(F.T.nonempty_of_mem _ htT).image _, fun h => hend ?_, ?_⟩
    · exact F.isBoundarySet_baseFaceSet.mem_of_subset htT ⟨r, hr, rfl⟩ (e ▸ h) hfne
    · rw [if_neg (by simp [Fin.castSucc_ne_last]), e]
      exact Or.inr htT
  -- the vertices
  have hold : ∀ i : Fin F.T.numVertices, T₁.vertex i.castSucc = F.T.vertex i := fun i =>
    congrArg F.T.toHomeomorph <| Subtype.ext <| funext fun w =>
      (starHomeomorph_apply_castSucc (hf := hf) (h2 := h2) (ι := id) injective_id
        (y := Pi.single i 1) (by simp) _ (fun w => by
          show ((starComplex F.T.complex f hf h2).vertex i.castSucc).1 w.castSucc = _
          rw [coe_vertex]
          simp [Pi.single_apply]) w).trans (congrFun (coe_vertex (K := F.T.complex) i) w).symm
  obtain ⟨i₀, hi₀⟩ := hfne
  let c := starHomeomorph F.T.complex f hf h2
    ((starComplex F.T.complex f hf h2).vertex (Fin.last _))
  have hc : c.1 ∈ closedFace f := by
    have h := stellarMap_mem_closedFace (f := f) ⟨i₀, hi₀⟩ (S := {Fin.last _})
      (single_mem_closedFace (mem_singleton_self (Fin.last F.T.numVertices)))
    rw [show carrierFace f {Fin.last F.T.numVertices} = f by
      ext i
      simp [carrierFace, mem_oldPart, Fin.castSucc_ne_last]] at h
    show stellarMap f _ ∈ _
    rwa [coe_vertex]
  have hline : ∀ t : unitInterval,
      (1 - (t : ℝ)) • c.1 + (t : ℝ) • (F.T.complex.vertex i₀ : Fin F.T.numVertices → ℝ) ∈
        F.T.complex.stdRealization := fun t => by
    rw [coe_vertex]
    exact closedFace_subset_realization F.T.complex hf (convex_closedFace f hc
      (single_mem_closedFace hi₀) (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _))
  let newPath : Path (W.charMap (T₁.vertex (Fin.last _))) x :=
    (((F.T.complex.linePath c (F.T.complex.vertex i₀) hline).map
      F.T.toHomeomorph.continuous).map W.charMap.continuous).trans (F.path i₀)
  let path₁ : ∀ u, Path (W.charMap (T₁.vertex u)) x :=
    fun (u : Fin (F.T.numVertices + 1)) =>
      Fin.lastCases (motive := fun u => Path (W.charMap (T₁.vertex u)) x) newPath
        (fun i => (F.path i).cast (congrArg W.charMap (hold i)) rfl) u
  have hpath : ∀ i : Fin F.T.numVertices,
      path₁ i.castSucc = (F.path i).cast (congrArg W.charMap (hold i)) rfl := fun i =>
    Fin.lastCases_castSucc (motive := fun u => Path (W.charMap (T₁.vertex u)) x) ..
  -- the degrees
  have hdeg : ∀ a b, {a, b} ∈ F.T.faces → {a.castSucc, b.castSucc} ∈ T₁.faces →
      edgeDegree κ T₁ W.charMap path₁ a.castSucc b.castSucc = F.deg κ a b := by
    intro a b h h₁
    refine (edgeDegree_of_mem κ T₁ W.charMap path₁ h₁).trans
      (Eq.trans ?_ (edgeDegree_of_mem κ F.T W.charMap F.path h).symm)
    refine congrArg _ (holonomy_comp κ (ContinuousMap.id W.W) W.charMap (hold a) (hold b)
      (F.path a) (F.path b) _ _ ⟨(congrArg W.charMap (hold a)).symm, ?_⟩
      ⟨(congrArg W.charMap (hold b)).symm, ?_⟩ (F.T.edgePath h) (T₁.edgePath h₁) fun t => ?_)
    · rw [hpath]
      exact .refl _
    · rw [hpath]
      exact .refl _
    refine congrArg F.T.toHomeomorph <| Subtype.ext <| funext fun w => ?_
    refine starHomeomorph_apply_castSucc (hf := hf) (h2 := h2) (ι := id) injective_id
      (y := ((F.T.complex.linePath (F.T.complex.vertex a) (F.T.complex.vertex b)
        (F.T.segment_vertex_mem_realization h) t : F.T.complex.stdRealization) :
          Fin F.T.numVertices → ℝ)) ?_ _ (fun w => ?_) w
    · obtain ⟨s, -, hs⟩ := Set.mem_iUnion₂.1
        (F.T.complex.linePath _ _ (F.T.segment_vertex_mem_realization h) t).2
      exact hs.1.2
    · show (1 - (t : ℝ)) * ((starComplex F.T.complex f hf h2).vertex a.castSucc).1 w.castSucc +
          (t : ℝ) * ((starComplex F.T.complex f hf h2).vertex b.castSucc).1 w.castSucc =
        (1 - (t : ℝ)) * (F.T.complex.vertex a).1 w + (t : ℝ) * (F.T.complex.vertex b).1 w
      rw [coe_vertex, coe_vertex, coe_vertex, coe_vertex]
      simp [Pi.single_apply]
  -- the signs
  obtain ⟨ε₁, hε₁, hval⟩ := hv.exists_eq_starTriangulation (by norm_num) F.isOfClass
    F.isBoundarySet_baseFaceSet hf h2 hend F.isFundamentalCycle (F.deg κ)
    (fun s hs => isFlatOn_fillingDegree κ F.T W.charMap F.path hs)
    (edgeDegree κ T₁ W.charMap path₁)
    (fun s hs => isFlatOn_fillingDegree κ T₁ W.charMap path₁ hs) hdeg
  have hsum : ∀ {k : ℕ} {K : AbstractSimplicialComplex (Fin k)} (y : K.stdRealization),
      ∑ w, (y : Fin k → ℝ) w = 1 := fun {k K} y => by
    obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 y.2
    exact hy.1.2
  let F' : Filling W m₀ m₁ :=
    { T := T₁
      isOfClass := isOfClass_starTriangulation F.isOfClass hf h2
      sign := ε₁
      isFundamentalCycle := hε₁
      ι₀ := fun w => (F.ι₀ w).castSucc
      ι₁ := fun w => (F.ι₁ w).castSucc
      injective₀ := (Fin.castSucc_injective _).comp F.injective₀
      injective₁ := (Fin.castSucc_injective _).comp F.injective₁
      lt₀ := fun a b hab h => Fin.castSucc_lt_castSucc_iff.2 (F.lt₀ a b hab h)
      lt₁ := fun a b hab h => Fin.castSucc_lt_castSucc_iff.2 (F.lt₁ a b hab h)
      mem₀ := fun s hs => by
        have h' := hkeep _ ⟨_, (m₀.T.mem_sum_faces m₁.T).2 (Or.inl ⟨s, hs, rfl⟩), rfl⟩
        rw [image_image, image_image] at h'
        exact (image_congr fun w _ => congrArg Fin.castSucc (F.baseVertex_castAdd w)) ▸ h'
      mem₁ := fun s hs => by
        have h' := hkeep _ ⟨_, (m₀.T.mem_sum_faces m₁.T).2 (Or.inr ⟨s, hs, rfl⟩), rfl⟩
        rw [image_image, image_image] at h'
        exact (image_congr fun w _ => congrArg Fin.castSucc (F.baseVertex_natAdd w)) ▸ h'
      apply₀ := fun y y' h => F.apply₀ y (starHomeomorph F.T.complex f hf h2 y')
        (starHomeomorph_apply_castSucc F.injective₀ (hsum y) y' h)
      apply₁ := fun y y' h => F.apply₁ y (starHomeomorph F.T.complex f hf h2 y')
        (starHomeomorph_apply_castSucc F.injective₁ (hsum y) y' h)
      path := path₁
      path₀ := fun w => by
        obtain ⟨e, he⟩ := F.path₀ w
        refine ⟨e.trans (congrArg W.charMap (hold _)).symm, ?_⟩
        rw [hpath]
        exact he
      path₁ := fun w => by
        obtain ⟨e, he⟩ := F.path₁ w
        refine ⟨e.trans (congrArg W.charMap (hold _)).symm, ?_⟩
        rw [hpath]
        exact he }
  refine ⟨F', ?_, hval⟩
  -- fewer simplices spoil fullness
  have hbv : ∀ u, F'.baseVertex u = (F.baseVertex u).castSucc := fun u => by
    induction u using Fin.addCases with
    | left a =>
      exact (F'.baseVertex_castAdd a).trans
        (congrArg Fin.castSucc (F.baseVertex_castAdd a).symm)
    | right b =>
      exact (F'.baseVertex_natAdd b).trans
        (congrArg Fin.castSucc (F.baseVertex_natAdd b).symm)
  have hlast : ∀ t : Finset (Fin (F.T.numVertices + 1)), t ∈ F'.badFaces → Fin.last _ ∉ t :=
    fun t ht hl => by
      obtain ⟨u, hu⟩ := ht.2.1 _ hl
      exact Fin.castSucc_ne_last _ ((hbv u).symm.trans hu)
  refine lt_of_le_of_lt ?_ (Set.ncard_sdiff_singleton_lt_of_mem
    (show f ∈ F.badFaces from ⟨hf, hfv, hend⟩) (Set.toFinite _))
  refine Set.ncard_le_ncard_of_injOn oldPart (fun t ht => ?_) (fun t ht t' ht' e => ?_)
    (Set.toFinite _)
  · have hl := hlast t ht
    obtain ⟨-, hft, hm⟩ := (mem_starComplex (hf := hf) (h2 := h2)).1 ht.1
    rw [if_neg hl] at hm
    refine ⟨⟨hm.resolve_left ?_, fun w hw => ?_, fun h => ht.2.2 ?_⟩, fun h => hft ?_⟩
    · intro h0
      refine (F'.T.nonempty_of_mem t ht.1).ne_empty ?_
      rw [← image_oldPart hl, h0, image_empty]
      rfl
    · obtain ⟨u, hu⟩ := ht.2.1 _ (mem_oldPart.1 hw)
      exact ⟨u, Fin.castSucc_injective _ ((hbv u).symm.trans hu)⟩
    · obtain ⟨r, hr, e⟩ := h
      refine ⟨r, hr, ?_⟩
      rw [← image_oldPart hl, ← e]
      exact (image_congr fun u _ => hbv u).trans image_image.symm
    · exact (Set.mem_singleton_iff.1 h).ge
  · exact (image_oldPart (hlast t ht)).symm.trans
      ((congrArg (fun s => s.image Fin.castSucc) e).trans (image_oldPart (hlast t' ht')))

/-- Every filling has the value of a full filling. -/
theorem exists_isFull {α : Sort*}
    {v : ∀ T : TriangulationB W.W, (T.Simplex 3 → ℤˣ) →
      (Fin T.numVertices → Fin T.numVertices → G) → α}
    (hv : IsChangeInvariant (d := 2) W.orientation.toOrientation v) :
    ∃ F' : Filling W m₀ m₁, F'.IsFull ∧ v F'.T F'.sign (F'.deg κ) = v F.T F.sign (F.deg κ) := by
  induction h : F.badFaces.ncard using Nat.strong_induction_on generalizing F with
  | _ k ih =>
    rcases F.badFaces.eq_empty_or_nonempty with he | hne
    · exact ⟨F, F.isFull_of_badFaces_eq_empty he, rfl⟩
    · obtain ⟨F₁, hlt, e₁⟩ := F.exists_starred κ hv hne
      obtain ⟨F₂, hfull, e₂⟩ := ih _ (h ▸ hlt) F₁ rfl
      exact ⟨F₂, hfull, e₂.trans e₁⟩

/-- **Fillings of the same marks have one value.** -/
theorem eq_of_isChangeInvariant {α : Sort*}
    {v : ∀ T : TriangulationB W.W, (T.Simplex 3 → ℤˣ) →
      (Fin T.numVertices → Fin T.numVertices → G) → α}
    (hv : IsChangeInvariant (d := 2) W.orientation.toOrientation v) (F' : Filling W m₀ m₁) :
    v F'.T F'.sign (F'.deg κ) = v F.T F.sign (F.deg κ) := by
  obtain ⟨F₁, h₁, e₁⟩ := F.exists_isFull κ hv
  obtain ⟨F₂, h₂, e₂⟩ := F'.exists_isFull κ hv
  exact e₂.symm.trans ((IsFull.eq_of_isChangeInvariant κ hv h₁ h₂).trans e₁)

end Filling

end HQFT.StateSum

end
