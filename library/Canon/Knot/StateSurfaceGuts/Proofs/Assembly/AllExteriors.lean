/-
The exteriors adapted to one surface give one cut manifold.
-/
import Canon.Bridge.Proofs.Manifold3.CornerCollar
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Pared
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.TubeLifts
import Canon.Lemmas.SkeinStructure.StateSurface.ExteriorManifold
import Canon.Lemmas.SkeinStructure.StateSurface.ExteriorTransfer
import Canon.Lemmas.StatementNotions.StateSurfaceGuts.OuterCollar
import Canon.Lemmas.StatementNotions.StateSurfaceGuts.TubeCutPairs

/-!
# One cut manifold for all adapted exteriors

Two exteriors of a link adapted to one surface, cut along the surface, are homeomorphic by a map
that respects the parts over the surface.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_homeomorph_cut`
* `StatementNotions.StateSurfaceGuts.exists_homeomorph_cut_allAStateSurface`
-/

open Set Filter Topology TopManifold Manifold3 Manifold3.SideSpace SkeinStructure Metric
open SkeinStructure.StateSurface
open scoped unitInterval Manifold

noncomputable section

namespace StatementNotions.StateSurfaceGuts

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F E E' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The space of sides of the surface in an adapted exterior is the exterior of tubes cut along the
surface, and the annuli over the tubes are prolonged by bicollars. -/
theorem exists_isTubeCut (hE : L.IsExteriorAdaptedTo F E) {Z : Set E} (hZ : Z = Subtype.val ⁻¹' F)
    (hS : IsClosed Z) (hflat : ∀ x ∈ Z, ∃ e, IsSideChart Z e ∧ x ∈ e.source) :
    ∃ (T : (Fin n × Circle) × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (A : (Fin n × Circle) × Icc (-1 : ℝ) 1 → SideSpace Z)
      (a : (Fin n × Circle) × ℝ → boundary 3 (SideSpace Z)),
      IsTubeCut 3 F T (fun x : SideSpace Z => (proj x).1) A ∧
      IsOpenEmbedding a ∧ (∀ z : (Fin n × Circle) × Icc (-1 : ℝ) 1, (a (z.1, z.2)).1 = A z) ∧
      T '' {a | a.2 = 0} = L.carrier := by
  have hM := isTopologicalManifold_exterior hE
  have := hM.t2Space
  have := compactSpace_exterior hE
  have hch := exists_sideChart hM hS hflat
  have hπ := isCutAlongSurface_proj hM hS hflat
  have hX := isTopologicalManifold hch
  have := compactSpace hch
  have := hX.t2Space
  obtain ⟨ν, u, T₀, hν, hcore, hdisj, hray, hEeq, hT₀, hT₀i, hgraph⟩ := exists_boundaryTori hE
  have hB := Tubes.boundary_eq_iUnion_range hν hdisj hEeq hT₀
  obtain ⟨A₀, hA₀, hA₀r, hA₀d, hπA, hAP⟩ := Guts.exists_parabolicAnnuli hM hS hflat hπ T₀ u hT₀i hB
    (hZ ▸ hgraph)
  have hBX := boundary_eq_of_isCutAlongSurface hM hS hflat hπ
  -- the tubes, turned so that the surface lies over the positive real ray
  let T : (Fin n × Circle) × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun a =>
    ν a.1.1 (a.1.2, u a.1.1 a.1.2 * a.2)
  let A : (Fin n × Circle) × Icc (-1 : ℝ) 1 → SideSpace Z := fun z =>
    A₀ z.1.1 (z.1.2, ⟨Real.arccos z.2 / Real.pi, by
      have := Real.arccos_nonneg z.2
      positivity, (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩)
  have heq : ∀ {i j : Fin n} {a b : Circle × ℂ}, ν i a = ν j b → i = j ∧ a = b := by
    intro i j a b hab
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, (hν i).injective hab⟩
    · exact ((disjoint_left.1 (hdisj hij)) (mem_range_self a) (hab ▸ mem_range_self b)).elim
  have hTc : Continuous T := by
    have h1 : Continuous (Function.uncurry fun (i : Fin n) (q : Circle × ℂ) =>
        ν i (q.1, u i q.1 * q.2)) :=
      continuous_prod_of_discrete_left.2 fun i => (hν i).continuous.comp (by fun_prop)
    exact h1.comp (f := fun a : (Fin n × Circle) × ℂ => (a.1.1, a.1.2, a.2)) (by fun_prop)
  have hTi : Function.Injective T := by
    rintro ⟨⟨i, z⟩, w⟩ ⟨⟨j, z'⟩, w'⟩ h
    obtain ⟨rfl, h1⟩ := heq h
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h1
    exact Prod.ext rfl (mul_left_cancel₀ (Circle.coe_ne_zero _) h2)
  have hTF : ∀ a, ‖a.2‖ ≤ 1 → (T a ∈ F ↔ a.2 = (‖a.2‖ : ℂ)) := by
    rintro ⟨⟨i, z⟩, w⟩ hw
    have h1 : ‖(u i z : ℂ) * w‖ = ‖w‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
    refine (hray i z (u i z * w) (h1.le.trans hw)).trans ?_
    rw [h1, mul_comm]
    exact mul_left_inj' (Circle.coe_ne_zero _)
  have hTE : E = (T '' {a | ‖a.2‖ < 1})ᶜ := by
    rw [hEeq, compl_inj_iff]
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, ⟨z, w⟩, hw, rfl⟩
      refine ⟨((i, z), (u i z : ℂ)⁻¹ * w), ?_, ?_⟩
      · show ‖(u i z : ℂ)⁻¹ * w‖ < 1
        rwa [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
      · show ν i (z, u i z * ((u i z : ℂ)⁻¹ * w)) = _
        rw [mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
    · rintro ⟨⟨⟨i, z⟩, w⟩, hw, rfl⟩
      refine ⟨i, (z, u i z * w), ?_, rfl⟩
      show ‖(u i z : ℂ) * w‖ < 1
      rwa [norm_mul, Circle.norm_coe, one_mul]
  have hAc : Continuous A := by
    have h1 : Continuous (Function.uncurry A₀) :=
      continuous_prod_of_discrete_left.2 fun i => (hA₀ i).continuous
    exact h1.comp (f := fun z : (Fin n × Circle) × Icc (-1 : ℝ) 1 =>
      (z.1.1, z.1.2, (⟨Real.arccos z.2 / Real.pi, by
        have := Real.arccos_nonneg z.2
        positivity, (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩ : I))) (by fun_prop)
  have hAi : Function.Injective A := by
    rintro ⟨⟨i, z⟩, x⟩ ⟨⟨j, z'⟩, x'⟩ h
    obtain rfl : i = j := by
      by_contra hij
      have hm : ∀ a, A a ∈ range (A₀ a.1.1) := fun a => mem_range_self _
      exact disjoint_left.1 (hA₀d hij) (hm ((i, z), x)) (h ▸ hm ((j, z'), x'))
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 ((hA₀ i).injective h)
    refine Prod.ext rfl (Subtype.ext (Real.arccos_injOn x.2 x'.2 ?_))
    exact (div_left_inj' Real.pi_ne_zero).1 (congrArg Subtype.val h2)
  have hpA : ∀ z, (proj (A z)).1 = T (z.1, ⟨z.2, √(1 - (z.2 : ℝ) ^ 2)⟩ ^ 2) := by
    rintro ⟨⟨i, z⟩, x⟩
    rw [hπA, hT₀]
    refine congrArg (fun w => ν i (z, w)) ?_
    simp only [Circle.coe_mul, Circle.coe_exp]
    refine congrArg (fun w => (u i z : ℂ) * w) ?_
    have h1 : ((2 * Real.pi * (Real.arccos x / Real.pi) : ℝ) : ℂ) * Complex.I =
        (2 : ℕ) * (Real.arccos x * Complex.I) := by
      rw [show 2 * Real.pi * (Real.arccos x / Real.pi) = 2 * Real.arccos x by
        field_simp]
      push_cast
      ring
    rw [h1, Complex.exp_nat_mul, Complex.exp_mul_I]
    refine congrArg (fun w => w ^ 2) (Complex.ext ?_ ?_)
    · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arccos x.2.1 x.2.2]
    · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_arccos]
  have hrA : range A = proj ⁻¹' boundary 3 E := by
    rw [hB, preimage_iUnion]
    simp only [← hA₀r]
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨⟨⟨i, z⟩, x⟩, rfl⟩
      exact ⟨i, mem_range_self _⟩
    · rintro ⟨i, ⟨z, t⟩, rfl⟩
      have ht : Real.pi * t ∈ Icc 0 Real.pi :=
        ⟨mul_nonneg Real.pi_pos.le t.2.1, mul_le_of_le_one_right Real.pi_pos.le t.2.2⟩
      refine ⟨((i, z), ⟨Real.cos (Real.pi * t), Real.neg_one_le_cos _, Real.cos_le_one _⟩), ?_⟩
      refine congrArg (fun t => A₀ i (z, t)) (Subtype.ext ?_)
      show Real.arccos (Real.cos (Real.pi * t)) / Real.pi = t
      rw [Real.arccos_cos ht.1 ht.2, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  obtain ⟨-, -, hpc, hps, hpi, -, hp2, -⟩ := id hπ
  have hcut : IsTubeCut 3 F T (fun x : SideSpace Z => (proj x).1) A := by
    refine ⟨hTc, hTi, hTF, continuous_subtype_val.comp hpc, ?_, fun y => ?_, ?_, ?_, hAc, hAi, hpA,
      ?_⟩
    · rw [← hTE]
      ext y
      exact ⟨fun ⟨x, hx⟩ => hx ▸ (proj x).2, fun hy => (hps ⟨y, hy⟩).imp fun x hx =>
        congrArg Subtype.val hx⟩
    · by_cases hy : y ∈ E
      · have h1 : (fun x : SideSpace Z => (proj x).1) ⁻¹' {y} = proj ⁻¹' {⟨y, hy⟩} := by
          ext x
          exact (Subtype.ext_iff (a1 := proj x) (a2 := ⟨y, hy⟩)).symm
        rw [h1]
        by_cases hyZ : (⟨y, hy⟩ : E) ∈ Z
        · exact finite_of_ncard_ne_zero (by rw [hp2 _ hyZ]; norm_num)
        · refine Set.Subsingleton.finite fun x hx x' hx' => hpi ?_ ?_ (hx.trans hx'.symm)
          · exact fun h => hyZ (hx ▸ h)
          · exact fun h => hyZ (hx' ▸ h)
      · convert finite_empty using 1
        exact eq_empty_of_forall_notMem fun x hx => hy (hx ▸ (proj x).2)
    · subst hZ
      exact fun x hx x' hx' h => hpi hx hx' (Subtype.ext h)
    · subst hZ
      exact hS.preimage hpc
    · subst hZ
      rw [hrA, hBX]
      rfl
  -- the collar of the edges of the annuli in the part over the surface
  have hPB : ∀ G : overSurface Z, G.1 ∈ boundary 3 (SideSpace Z) := fun G => hBX ▸ Or.inl G.2
  have hAB : ∀ z, A z ∈ boundary 3 (SideSpace Z) := fun z =>
    hBX ▸ Or.inr (hrA.subset (mem_range_self z))
  let P : Set (boundary 3 (SideSpace Z)) := {b | b.1 ∈ overSurface Z}
  let A' : (Fin n × Circle) × Icc (-1 : ℝ) 1 → boundary 3 (SideSpace Z) := fun z => ⟨A z, hAB z⟩
  have hrA' : ∀ b, b ∈ range A' ↔ b.1 ∈ overBoundary Z := fun b => by
    rw [overBoundary, ← hrA]
    exact exists_congr fun z => Subtype.ext_iff
  have := isCompact_iff_compactSpace.1 (isClosed_overSurface hS).isCompact
  obtain ⟨k, hk, hk0, -⟩ := exists_boundary_collar (isTopologicalManifold_overSurface hch hS)
    (B := {G : overSurface Z | G.1 ∈ overBoundary Z}) (mem_boundary_overSurface_iff hch)
  let h₁ : P ≃ₜ overSurface Z :=
    { toFun := fun b => ⟨b.1.1, b.2⟩
      invFun := fun G => ⟨⟨G.1, hPB G⟩, G.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let h₂ : {b : P // (b : boundary 3 (SideSpace Z)) ∈ range A'} ≃ₜ
      {G : overSurface Z | G.1 ∈ overBoundary Z} :=
    { toFun := fun b => ⟨⟨b.1.1.1, b.1.2⟩, (hrA' b.1.1).1 b.2⟩
      invFun := fun G => ⟨⟨⟨G.1.1, hPB G.1⟩, G.1.2⟩, (hrA' ⟨G.1.1, hPB G.1⟩).2 G.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨a, ha, haA⟩ := exists_prolonged_annulus (P := P) (A := A')
    ((isClosed_overSurface hS).preimage continuous_subtype_val) (hAc.subtype_mk _)
    (fun z z' h => hAi (congrArg Subtype.val h))
    (fun b => (hBX.subset b.2).imp id fun hb => (hrA' b).2 hb)
    (fun z => by
      have h := hcut.annulus_mem_iff z
      subst hZ
      exact h)
    (k := h₁.symm ∘ k ∘ Prod.map h₂ id)
    (h₁.symm.isOpenEmbedding.comp (hk.comp (h₂.isOpenEmbedding.prodMap .id)))
    (fun b => congrArg h₁.symm (hk0 (h₂ b)))
  refine ⟨T, A, a, hcut, ha, fun z => congrArg Subtype.val (haA z), ?_⟩
  ext y
  rw [Knot.Link.carrier, mem_iUnion]
  constructor
  · rintro ⟨⟨⟨i, z⟩, w⟩, hw : w = 0, rfl⟩
    refine ⟨i, (hcore i).subset ⟨(z, u i z * w), ?_, rfl⟩⟩
    rw [mem_ofPred_eq, hw, mul_zero]
  · rintro ⟨i, hy⟩
    obtain ⟨⟨z, w⟩, hw : w = 0, rfl⟩ := (hcore i).superset hy
    refine ⟨((i, z), 0), rfl, ?_⟩
    show ν i (z, u i z * 0) = _
    rw [mul_zero, hw]

/-- **One cut manifold for all adapted exteriors.**  Two exteriors adapted to one surface, cut along
the surface, are homeomorphic with their parts over the surface. -/
theorem exists_homeomorph_cut (hE : L.IsExteriorAdaptedTo F E) (hE' : L.IsExteriorAdaptedTo F E')
    (hS : IsClosed (Subtype.val ⁻¹' F : Set E)) (hS' : IsClosed (Subtype.val ⁻¹' F : Set E'))
    (hflat : ∀ x ∈ (Subtype.val ⁻¹' F : Set E),
      ∃ e, IsSideChart (Subtype.val ⁻¹' F : Set E) e ∧ x ∈ e.source)
    (hflat' : ∀ x ∈ (Subtype.val ⁻¹' F : Set E'),
      ∃ e, IsSideChart (Subtype.val ⁻¹' F : Set E') e ∧ x ∈ e.source)
    {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {π : X → E} {π' : X' → E'}
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' F) π)
    (hπ' : IsCutAlongSurface (Subtype.val ⁻¹' F) π') :
    ∃ e : X ≃ₜ X', e '' (π ⁻¹' (Subtype.val ⁻¹' F)) = π' ⁻¹' (Subtype.val ⁻¹' F) := by
  have hM := isTopologicalManifold_exterior hE
  have hM' := isTopologicalManifold_exterior hE'
  have := hM.t2Space
  have := hM'.t2Space
  have := compactSpace_exterior hE
  have := compactSpace_exterior hE'
  have hch := exists_sideChart hM hS hflat
  have hch' := exists_sideChart hM' hS' hflat'
  have := compactSpace hch
  have := compactSpace hch'
  have hX := isTopologicalManifold hch
  have hX' := isTopologicalManifold hch'
  obtain ⟨T, A, a, hcut, ha, haA, hc⟩ := exists_isTubeCut hE rfl hS hflat
  obtain ⟨T', A', a', hcut', ha', haA', hc'⟩ := exists_isTubeCut hE' rfl hS' hflat'
  obtain ⟨e, he⟩ := exists_homeomorph_of_isTubeCut hX hX' hcut hcut' (hc.trans hc'.symm) ha ha' haA
    haA' (fun x W hW => by
      obtain ⟨V, hV, hx, hVW, hc⟩ := exists_nhds_isPreconnected_sdiff_boundary hX x hW
      exact ⟨V, hV.mem_nhds hx, hVW, hc⟩) fun x W hW => by
      obtain ⟨V, hV, hx, hVW, hc⟩ := exists_nhds_isPreconnected_sdiff_boundary hX' x hW
      exact ⟨V, hV.mem_nhds hx, hVW, hc⟩
  obtain ⟨h, hh⟩ := exists_homeomorph_sideSpace hM hS hflat hπ
  obtain ⟨h', hh'⟩ := exists_homeomorph_sideSpace hM' hS' hflat' hπ'
  refine ⟨h.trans (e.trans h'.symm), ?_⟩
  have h1 : π ⁻¹' (Subtype.val ⁻¹' F) = h ⁻¹' ((fun x => (proj x).1) ⁻¹' F) := by
    ext x
    simp only [mem_preimage, hh]
  have h2 : π' ⁻¹' (Subtype.val ⁻¹' F) = h' ⁻¹' ((fun x => (proj x).1) ⁻¹' F) := by
    ext x
    simp only [mem_preimage, hh']
  rw [h1, h2, ← he]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨h x, hx, (h'.apply_symm_apply _).symm⟩
  · rintro ⟨q, hq, hy⟩
    refine ⟨h.symm q, ?_, ?_⟩
    · rwa [mem_preimage, h.apply_symm_apply]
    · rw [Homeomorph.trans_apply, h.apply_symm_apply, Homeomorph.trans_apply, hy,
        h'.symm_apply_apply]

/-- Two exteriors adapted to an all-A state surface, cut along the surface, are homeomorphic with
their parts over the surface. -/
theorem exists_homeomorph_cut_allAStateSurface {n : ℕ} {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : D.IsAllAStateSurface L F)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E)
    (hE' : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E')
    {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {π : X → E} {π' : X' → E'}
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π)
    (hπ' : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π') :
    ∃ e : X ≃ₜ X', e '' (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) =
      π' ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)) :=
  exists_homeomorph_cut hE hE' (isClosed_exterior_allAStateSurface hF)
    (isClosed_exterior_allAStateSurface hF) (exists_sideChart_allAStateSurface hF hE)
    (exists_sideChart_allAStateSurface hF hE') hπ hπ'

end StatementNotions.StateSurfaceGuts
