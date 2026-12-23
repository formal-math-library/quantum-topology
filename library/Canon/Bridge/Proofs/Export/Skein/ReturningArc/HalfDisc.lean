/-
The half-disc under a returning component of a diagram.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.Disc
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.Isolated
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.Straighten
import Canon.Bridge.Proofs.MullerBasisProof.HalfDisc.Arc
import Canon.Skein.SimpleTangleDiagram

/-!
# The half-disc under a returning arc

An embedded component arc of a diagram, on edges that are lines, that can be moved into its
edge past nothing else of the diagram lies over a half-disc in an open set free of the other
components.

## Main statement

* `Export.exists_halfDisc_of_isTrivialArcOf`: the half-disc.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff unitInterval

namespace Export

/-- An affine interval is the range of an embedded line. -/
theorem exists_isEmbedding_range_eq_Ioo {a b : ℝ} (h : a < b) :
    ∃ g : ℝ → ℝ, IsEmbedding g ∧ range g = Ioo a b := by
  refine ⟨fun s => a + (b - a) * Real.sigmoid s, ?_, ?_⟩
  · have hr : range (fun s => a + (b - a) * Real.sigmoid s) = Ioo a b := by
      rw [show (fun s => a + (b - a) * Real.sigmoid s) =
        (fun y => a + y) ∘ (fun y => (b - a) * y) ∘ Real.sigmoid from rfl, range_comp, range_comp,
        Real.range_sigmoid, image_mul_left_Ioo (sub_pos.2 h), image_const_add_Ioo]
      simp
    exact StrictMono.isEmbedding_of_ordConnected
      ((Real.sigmoid_strictMono.const_mul (sub_pos.2 h)).const_add a) (hr ▸ ordConnected_Ioo)
  · rw [show (fun s => a + (b - a) * Real.sigmoid s) =
      (fun y => a + y) ∘ (fun y => (b - a) * y) ∘ Real.sigmoid from rfl, range_comp, range_comp,
      Real.range_sigmoid, image_mul_left_Ioo (sub_pos.2 h), image_const_add_Ioo]
    simp

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The points of a surface under the other components of a diagram. -/
def otherShadows {n m : ℕ} (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (i : Fin m) :
    Set F :=
  ⋃ κ ∈ ({Sum.inr i}ᶜ : Set (Fin n ⊕ Fin m)),
    Skein.coreShadow c a κ '' Skein.coreDomain n m κ

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- The shadow of a component of a diagram is compact. -/
theorem isCompact_image_coreShadow
    (h : Skein.IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (κ : Fin n ⊕ Fin m) :
    IsCompact (Skein.coreShadow c a κ '' Skein.coreDomain n m κ) := by
  rcases κ with k | j
  · have hc : Continuous fun t : ℝ => (c k (t, 0)).1 :=
      continuous_fst.comp ((h.1.1.1.1 k).continuous.comp (by fun_prop))
    have hp : Periodic (fun t : ℝ => (c k (t, 0)).1) 1 := fun t =>
      congrArg Prod.fst (h.1.1.1.2.1 k t 0)
    rw [show Skein.coreShadow c a (.inl k) '' Skein.coreDomain n m (.inl k) =
      (fun t : ℝ => (c k (t, 0)).1) '' Icc 0 1 from ?_]
    · exact isCompact_Icc.image hc
    · refine (image_mono Ico_subset_Icc_self).antisymm ?_
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simpa [Skein.coreShadow] using (hp 0).symm⟩
      · exact ⟨t, ⟨ht.1, h1⟩, rfl⟩
  · exact isCompact_Icc.image_of_continuousOn (continuous_fst.comp_continuousOn
      ((h.1.1.2.1 j).continuousOn.comp (by fun_prop) fun t ht => ⟨ht, by simp⟩))

/-- The other shadows form a closed set. -/
theorem isClosed_otherShadows [T2Space F]
    (h : Skein.IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (i : Fin m) :
    IsClosed (otherShadows c a i) :=
  (toFinite _).isClosed_biUnion fun κ _ => (isCompact_image_coreShadow h κ).isClosed

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [SecondCountableTopology F]

/-- **The half-disc under a returning component.**  No band crosses the component. -/
theorem exists_halfDisc_of_isTrivialArcOf {T : Skein.StatedSurfaceTangle (𝓡∂ 2) F}
    (hline : ∀ p ∈ T.1.1, p.1 ∈ (𝓡∂ 2).boundary F → ∃ β : ℝ → F, IsEmbedding β ∧
      (∀ s, β s ∈ (𝓡∂ 2).boundary F) ∧
      range β = connectedComponentIn ((𝓡∂ 2).boundary F) p.1)
    {st : Fin m → Bool → ℤˣ} (h : Skein.IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hT : T.1 = (Skein.bandSystemSet c a, Skein.bandEnds a st))
    {γ : I → F} (hγ : IsEmbedding γ) (h0 : γ 0 ∈ (𝓡∂ 2).boundary F)
    (h1 : γ 1 ∈ (𝓡∂ 2).boundary F)
    (hcomp : range γ = connectedComponentIn (Prod.fst '' T.1.1) (γ 0))
    (htriv : Skein.IsTrivialArcOf (𝓡∂ 2) (Prod.fst '' T.1.1) γ) :
    ∃ (i : Fin m) (ψ : EuclideanHalfSpace 2 → F),
      (∀ κ, ∀ t ∈ Skein.coreDomain n m κ, ∀ t' ∈ Icc (0 : ℝ) 1,
        Skein.coreShadow c a κ t = Skein.coreShadow c a (.inr i) t' → κ = .inr i ∧ t = t') ∧
      Continuous ψ ∧
      InjOn ψ Skein.standardHalfDisc ∧ MapsTo ψ Skein.standardHalfDisc (otherShadows c a i)ᶜ ∧
      (∀ p, ψ p ∈ (𝓡∂ 2).boundary F ↔ p.1 0 = 0) ∧
      ψ '' Skein.cornerCurve = (fun t => (a i (t, 0)).1) '' Icc 0 1 := by
  set D := Prod.fst '' T.1.1 with hDdef
  have hB : T.1.1 = Skein.bandSystemSet c a := congrArg Prod.fst hT
  have hD : ∀ z, z ∈ D → ∃ κ, ∃ t ∈ Skein.coreDomain n m κ, Skein.coreShadow c a κ t = z := by
    rintro z ⟨p, hp, rfl⟩
    exact exists_shadow_eq h (hB ▸ hp)
  have hDmem : ∀ κ, ∀ t ∈ Skein.coreDomain n m κ, Skein.coreShadow c a κ t ∈ D := fun κ t ht =>
    ⟨(Skein.coreShadow c a κ t, (Sum.elim c a κ (t, 0)).2),
      hB.symm ▸ h.mem_bandSystemSet_iff.2 ⟨κ, t, ht, rfl,
        Skein.IsDiagramPosition.core_mem_coreFibre κ t⟩, rfl⟩
  have hb : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ((a j (t, 0)).1 ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1) :=
    fun j t ht => (Skein.TangleStack.mem_boundary_prod_real_iff (p := a j (t, 0))).symm.trans
      (h.1.1.2.2.2.2.1 j (t, 0) ⟨ht, by simp⟩)
  -- the component
  have hγ0D : γ 0 ∈ D := connectedComponentIn_subset _ _ (hcomp.subset (mem_range_self 0))
  obtain ⟨κ, t₀, ht₀, hκ⟩ := hD _ hγ0D
  rcases κ with k | i
  · exfalso
    have hint : (c k (t₀, 0)).1 ∈ (𝓡∂ 2).interior F :=
      Skein.isInteriorPoint_prod_real_iff.1 (h.1.1.1.2.2.2.2 k t₀ 0 (by simp))
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hint
      (show Skein.coreShadow c a (.inl k) t₀ ∈ _ from hκ ▸ h0)
  have hinj := fun κ t (ht : t ∈ Skein.coreDomain n m κ) t' ht' e =>
    eq_of_coreShadow_eq_of_range_eq h hDmem hγ hcomp ht₀ hκ (κ := κ) (t' := t') ht ht' e
  set x : ℝ → F := fun t => (a i (t, 0)).1 with hx
  set K := x '' Icc 0 1
  set O := otherShadows c a i
  have hxc : ContinuousOn x (Icc 0 1) := continuous_fst.comp_continuousOn
    ((h.1.1.2.1 i).continuousOn.comp (by fun_prop) fun t ht => ⟨ht, by simp⟩)
  have hKO : Disjoint K O := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ hz
    obtain ⟨κ, hκ', t', ht', e⟩ := mem_iUnion₂.1 hz
    exact hκ' (hinj κ t' ht' t ht e).1
  have hDsub : D ⊆ K ∪ O := fun z hz => by
    obtain ⟨κ, t, ht, rfl⟩ := hD z hz
    by_cases hk : κ = .inr i
    · subst hk; exact .inl ⟨t, ht, rfl⟩
    · exact .inr (mem_iUnion₂.2 ⟨κ, hk, t, ht, rfl⟩)
  have hγK : range γ = K := by
    rw [hcomp]
    refine subset_antisymm ?_ ((isPreconnected_Icc.image x hxc).subset_connectedComponentIn
      ⟨t₀, ht₀, hκ⟩ (image_subset_iff.2 fun t ht => hDmem (.inr i) t ht))
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_connectedComponentIn (F := D) (x := γ 0)) K O
      (isCompact_Icc.image_of_continuousOn hxc).isClosed (isClosed_otherShadows h i)
      ((connectedComponentIn_subset _ _).trans hDsub)
      (by rw [hKO.inter_eq, inter_empty]) with hs | hs
    · exact hs
    · exact absurd (hs (mem_connectedComponentIn hγ0D)) (hKO.notMem_of_mem_left ⟨t₀, ht₀, hκ⟩)
  have hγO : ∀ t, γ t ∉ O := fun t => hKO.notMem_of_mem_left (hγK ▸ mem_range_self t)
  -- the homotopy in the complement
  obtain ⟨H, hH, hH0, hHe, hHD, x₁, hH1⟩ := htriv
  have hHO : ∀ p, H p ∉ O := fun p hp => by
    obtain ⟨κ, hκ', t, ht, e⟩ := mem_iUnion₂.1 hp
    obtain ⟨u, hu⟩ := hHD p (e ▸ hDmem κ t ht)
    exact hγO u (hu ▸ hp)
  -- the edge
  have hends : ∀ z : I, γ z ∈ (𝓡∂ 2).boundary F → γ z = x 0 ∨ γ z = x 1 := fun z hz => by
    obtain ⟨t, ht, e⟩ := hγK.subset (mem_range_self z)
    rcases (hb i t ht).1 (show x t ∈ _ from e ▸ hz) with rfl | rfl
    exacts [.inl e.symm, .inr e.symm]
  have hγ01 : γ 0 ≠ γ 1 := fun e => zero_ne_one (hγ.injective e)
  have hedge : x 1 ∈ connectedComponentIn ((𝓡∂ 2).boundary F) (x 0) ∧
      connectedComponentIn ((𝓡∂ 2).boundary F) (x 0) =
        connectedComponentIn ((𝓡∂ 2).boundary F) x₁ := by
    have e0 := connectedComponentIn_eq ((hHe 1).1 ▸ hH1 0)
    have e1 := connectedComponentIn_eq ((hHe 1).2 ▸ hH1 1)
    rcases hends 0 h0 with g0 | g0 <;> rcases hends 1 h1 with g1 | g1
    · exact absurd (g0.trans g1.symm) hγ01
    · rw [g0] at e0; rw [g1] at e1
      exact ⟨by rw [← e0, e1]; exact mem_connectedComponentIn (g1 ▸ h1), e0.symm⟩
    · rw [g0] at e0; rw [g1] at e1
      exact ⟨by rw [← e1, e0]; exact mem_connectedComponentIn (g0 ▸ h0), e1.symm⟩
    · exact absurd (g0.trans g1.symm) hγ01
  have hpmem : ∀ t ∈ Icc (0 : ℝ) 1, a i (t, 0) ∈ T.1.1 := fun t ht =>
    hB.symm ▸ .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨ht, by simp⟩⟩)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨β, hβ, hβb, hβr⟩ := hline _ (hpmem 0 h01.1) ((hb i 0 h01.1).2 (.inl rfl))
  -- an interval of the edge around the final path
  have hH1β : ∀ t : I, H (1, t) ∈ range β := fun t => by
    rw [hβr]; exact hedge.2 ▸ hH1 t
  set l : I → ℝ := fun t => hβ.toHomeomorph.symm ⟨H (1, t), hH1β t⟩
  have hl : Continuous l :=
    hβ.toHomeomorph.symm.continuous.comp ((hH.comp (by fun_prop)).subtype_mk _)
  have hβl : ∀ t, β (l t) = H (1, t) := fun t =>
    congrArg Subtype.val (hβ.toHomeomorph.apply_symm_apply ⟨H (1, t), hH1β t⟩)
  have hlr : IsCompact (range l) := isCompact_range hl
  obtain ⟨lo, hlo, hlo'⟩ := hlr.exists_isLeast (range_nonempty l)
  obtain ⟨hi, hhi, hhi'⟩ := hlr.exists_isGreatest (range_nonempty l)
  have hsub : Icc lo hi ⊆ β ⁻¹' Oᶜ := by
    intro s hs
    obtain ⟨t, rfl⟩ := (isPreconnected_range hl).ordConnected.out hlo hhi hs
    show β (l t) ∈ Oᶜ
    rw [hβl t]
    exact hHO _
  obtain ⟨δ, hδ, hδs⟩ := isCompact_Icc.exists_thickening_subset_open
    ((isClosed_otherShadows h i).isOpen_compl.preimage hβ.continuous) hsub
  obtain ⟨g, hg, hgr⟩ := exists_isEmbedding_range_eq_Ioo
    (show lo - δ < hi + δ by linarith [hlo' hhi])
  have hgO : ∀ s, β (g s) ∉ O := fun s => by
    have hs : g s ∈ Ioo (lo - δ) (hi + δ) := hgr ▸ mem_range_self s
    refine hδs (Metric.mem_thickening_iff.2 ⟨max lo (min (g s) hi), ⟨le_max_left _ _,
      max_le (hlo' hhi) (min_le_right _ _)⟩, ?_⟩)
    rw [Real.dist_eq, abs_lt]
    have := hlo' hhi
    rcases max_choice lo (min (g s) hi) with e | e <;> rcases min_choice (g s) hi with e' | e' <;>
      rw [e] <;> (try rw [e']) <;> constructor <;>
      linarith [hs.1, hs.2, le_max_right lo (min (g s) hi), le_max_left lo (min (g s) hi),
        min_le_left (g s) hi, min_le_right (g s) hi]
  -- the half-disc in the complement
  let W : TopologicalSpace.Opens F := ⟨Oᶜ, (isClosed_otherShadows h i).isOpen_compl⟩
  let γW : Path (⟨γ 0, hγO 0⟩ : W) ⟨γ 1, hγO 1⟩ :=
    { toFun := fun t => ⟨γ t, hγO t⟩
      continuous_toFun := hγ.continuous.subtype_mk _
      source' := rfl
      target' := rfl }
  let ρ : Path (⟨γ 0, hγO 0⟩ : W) ⟨γ 1, hγO 1⟩ :=
    { toFun := fun t => ⟨H (1, t), hHO _⟩
      continuous_toFun := (hH.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (hHe 1).1
      target' := Subtype.ext (hHe 1).2 }
  have hhom : γW.Homotopic ρ := ⟨
    { toFun := fun p => ⟨H p, hHO p⟩
      continuous_toFun := hH.subtype_mk _
      map_zero_left := fun t => Subtype.ext (hH0 t)
      map_one_left := fun t => rfl
      prop' := fun s t ht => by
        rcases ht with rfl | ht
        · exact Subtype.ext ((hHe s).1)
        · rw [mem_singleton_iff] at ht
          subst ht
          exact Subtype.ext ((hHe s).2) }⟩
  have hbW : ∀ z : W, z ∈ (𝓡∂ 2).boundary W ↔ (z : F) ∈ (𝓡∂ 2).boundary F := fun z =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val
  obtain ⟨ψ, hψ, hψi, hψb, hψα⟩ := Skein.isTrivialArc_of_homotopic_boundary (M := W)
    (γ := γW) (ρ := ρ) (β := fun s => ⟨β (g s), hgO s⟩)
    (fun t t' e => hγ.injective (congrArg Subtype.val e))
    (fun t => by
      rw [hbW]
      refine ⟨fun ht => ?_, ?_⟩
      · rcases hends t ht with g | g <;> rcases hends 0 h0 with g0 | g0 <;>
          rcases hends 1 h1 with g1 | g1
        all_goals first
          | exact absurd (g0.trans g1.symm) hγ01
          | exact .inl (hγ.injective (g.trans g0.symm))
          | exact .inr (hγ.injective (g.trans g1.symm))
      · rintro (rfl | rfl)
        exacts [h0, h1])
    ((hβ.comp hg).codRestrict (Oᶜ : Set F) hgO) (fun s => (hbW _).2 (hβb _))
    (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨s, hs⟩ : l t ∈ range g := hgr ▸
        ⟨by linarith [hlo' (mem_range_self t)], by linarith [hhi' (mem_range_self t)]⟩
      exact ⟨s, Subtype.ext (show β (g s) = H (1, t) by rw [hs, hβl])⟩) hhom
  refine ⟨i, fun p => (ψ p : F), hinj, continuous_subtype_val.comp hψ,
    fun p hp q hq e => hψi hp hq (Subtype.ext e), fun p _ => (ψ p).2,
    fun p => (hbW _).symm.trans (hψb p), ?_⟩
  show (Subtype.val ∘ ψ) '' Skein.cornerCurve = K
  rw [image_comp, hψα, ← range_comp, ← hγK]
  rfl

end Export

end
