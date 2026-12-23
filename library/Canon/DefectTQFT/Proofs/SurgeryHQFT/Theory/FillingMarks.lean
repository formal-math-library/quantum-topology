/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.BoundaryTriples
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Graph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingData
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Marks
import Canon.Lemmas.HQFT.StateSum.Degree

/-!
# The marked points of a filling

The free faces of the system of a filling are the triangles of its two marks, and at their
barycentres the dual graph ends at the marked points, with their colours, signs and framings.

## Main results

* `DefectTQFT.SurgeryHQFT.marksMatch_fillingData`: the marked points match.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open AbstractSimplicialComplex Filter
open scoped Manifold ContDiff Topology

universe w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{0} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} (F : Filling W m₀ m₁)

/-- The ordering of a tetrahedron that puts a face first, and its sign. -/
theorem exists_cornerPerm (j : Fin 4) : ∃ π : Equiv.Perm (Fin 4),
    (∀ i : Fin 3, π i.castSucc = j.succAbove i) ∧ π 3 = j ∧
      Equiv.Perm.sign π = if DualModel.isUpper j then 1 else -1 := by
  fin_cases j
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, by decide, by decide, by decide⟩
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by decide, by decide, by decide⟩
  · exact ⟨Equiv.swap 2 3, by decide, by decide, by decide⟩
  · exact ⟨1, by decide, by decide, by decide⟩

section Base

variable {M : XManifold.{0} X x 2} {m : Mark x M} {ι : Fin m.T.numVertices → Fin F.T.numVertices}
  (hι : Function.Injective ι) (hlt : ∀ u v, u < v → {u, v} ∈ m.T.faces → ι u < ι v)

include hlt in
/-- Equal triangles have the same vertices in the same order. -/
theorem vertex_eq_of_image_eq {t : m.T.Simplex 2} {s : F.T.Simplex 3} {j : Fin 4}
    (h : t.1.image ι = (s.face j).1) (i : Fin 3) :
    s.vertex (j.succAbove i) = ι (t.vertex i) := by
  rw [← s.vertex_face j i]
  refine (congrFun (Finset.orderEmbOfFin_unique (s.face j).2.2
    (f := fun i => ι (t.vertex i)) (fun i => h ▸ Finset.mem_image_of_mem ι
      (Finset.orderEmbOfFin_mem _ _ i)) fun a b hab => hlt _ _ (t.vertex.strictMono hab)
      ((m.T.complex.isRelLowerSet_faces t.2.1).2
        (by simp [Finset.insert_subset_iff, TriangulationB.Simplex.vertex,
          Finset.orderEmbOfFin_mem]) (Finset.insert_nonempty _ _))) i).symm

include hι in
/-- The ordered triangle of a free face begins a negatively ordered tetrahedron exactly when the
sign of its ordering there is that of the tetrahedron reversed. -/
theorem exists_signedOrdering_iff (hbase : ∀ s ∈ m.T.faces, s.image ι ∈ F.baseComplex.faces)
    {t : m.T.Simplex 2} {s : F.T.Simplex 3} {j : Fin 4}
    (hv : ∀ i, s.vertex (j.succAbove i) = ι (t.vertex i)) {π : Equiv.Perm (Fin 4)}
    (hlast : π 3 = j) (ρ : Equiv.Perm (Fin 4))
    (hρ : ρ 3 = 3) {r : Fin 3 → Fin m.T.numVertices}
    (hr : ∀ i : Fin 3, ι (r i) = s.vertex (π (ρ i.castSucc))) :
    (∃ d, (![ι (r 0), ι (r 1), ι (r 2), d] : Fin 4 → _) ∈
        F.T.signedOrderings fun s => -F.sign s) ↔
      Equiv.Perm.sign π * Equiv.Perm.sign ρ = -F.sign s := by
  classical
  have he : (![ι (r 0), ι (r 1), ι (r 2), s.vertex j] : Fin 4 → _) = s.vertex ∘ (π * ρ) := by
    funext i
    fin_cases i
    · exact hr 0
    · exact hr 1
    · exact hr 2
    · simp [hρ, hlast]
  rw [← map_mul]
  constructor
  · rintro ⟨d, s', π', hd, hs'⟩
    have hface : t.1.image ι = (s.face j).1 := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun v hv' => ?_)
        (by rw [(s.face j).2.2, Finset.card_image_of_injective _ hι, t.2.2])
      obtain ⟨i, rfl⟩ : v ∈ Set.range t.vertex := by
        rw [TriangulationB.Simplex.vertex, Finset.range_orderEmbOfFin]; exact hv'
      rw [← hv i]
      exact Finset.mem_erase.2 ⟨fun e => Fin.succAbove_ne j i (s.vertex.injective e),
        Finset.orderEmbOfFin_mem _ _ _⟩
    have hall : ∀ i : Fin 3, ι (r i) ∈ t.1.image ι := fun i => by
      rw [hr i, hface]
      refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.orderEmbOfFin_mem _ _ _⟩
      have h3 := ρ.injective ((π.injective ((s.vertex.injective e).trans hlast.symm)).trans hρ.symm)
      exact absurd (congrArg Fin.val h3) (ne_of_lt i.isLt)
    obtain ⟨a, ha⟩ := F.exists_unique_apex (hbase _ t.2.1)
      (by rw [Finset.card_image_of_injective _ hι, t.2.2])
    have hs : s.vertex j = a := (ha _).1
      ⟨hface ▸ fun h => (Finset.mem_erase.1 h).1 rfl, by
        rw [hface]
        show insert (s.vertex j) (s.1.erase (s.vertex j)) ∈ F.T.faces
        rw [Finset.insert_erase (show s.vertex j ∈ s.1 from Finset.orderEmbOfFin_mem _ _ _)]
        exact s.2.1⟩
    have himg : Finset.univ.image (![ι (r 0), ι (r 1), ι (r 2), d] : Fin 4 → _) = s'.1 := by
      rw [hd, ← Finset.image_image, Finset.image_univ_equiv]
      exact Finset.image_orderEmbOfFin_univ _ _
    have hsub : t.1.image ι ⊆ Finset.univ.image fun i : Fin 3 => ι (r i) := by
      refine (Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ => hall i) ?_).ge
      rw [Finset.card_image_of_injective _ hι, t.2.2,
        Finset.card_image_of_injective _ fun a b hab => ?_]
      · simp
      · exact Fin.castSucc_injective _ (ρ.injective (π.injective (s.vertex.injective
          ((hr a).symm.trans (hab.trans (hr b))))))
    have hdmem : insert d (t.1.image ι) ∈ F.T.faces := by
      refine (F.T.complex.isRelLowerSet_faces s'.2.1).2 (Finset.insert_subset ?_ ?_)
        (Finset.insert_nonempty _ _)
      · exact himg ▸ Finset.mem_image.2 ⟨3, Finset.mem_univ _, rfl⟩
      · intro v hv'
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hsub hv')
        exact himg ▸ Finset.mem_image.2 ⟨i.castSucc, Finset.mem_univ _, by fin_cases i <;> rfl⟩
    have hdnot : d ∉ t.1.image ι := fun hmem => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hsub hmem)
      have e : s'.vertex (π' i.castSucc) = s'.vertex (π' 3) := by
        rw [← Function.comp_apply (f := s'.vertex) (g := π'), ← hd]
        refine Eq.trans ?_ ((show _ = d from hi).trans (congrFun hd 3))
        fin_cases i <;> rfl
      exact absurd (congrArg Fin.val (π'.injective (s'.vertex.injective e))) (ne_of_lt i.isLt)
    obtain rfl : d = s.vertex j := ((ha d).1 ⟨hdnot, hdmem⟩).trans hs.symm
    have hmem : s.vertex ∘ (π * ρ) ∈ F.T.signedOrderings fun s => -F.sign s :=
      he ▸ ⟨s', π', hd, hs'⟩
    exact (TriangulationB.vertex_comp_mem_signedOrderings_iff _ s _).1 hmem
  · exact fun h => ⟨s.vertex j,
      he.symm ▸ (TriangulationB.vertex_comp_mem_signedOrderings_iff _ s _).2 h⟩

/-- Around the barycentre, the face of a filling at a triangle of a base is a once differentiable
parametrisation of that triangle, through the curve of the triangle. -/
theorem exists_faceGerm {incl : M.M → W.W} (hι : Function.Injective ι)
    (happly : ∀ (y : m.T.complex.stdRealization) (y' : F.T.complex.stdRealization),
      (∀ v, (y' : Fin F.T.numVertices → ℝ) (ι v) = (y : Fin m.T.numVertices → ℝ) v) →
        F.T.toHomeomorph y' = incl (m.T.toHomeomorph y))
    {a : Fin (fillingSystem F).card × Fin 4} {t : m.T.Simplex 2}
    (hv : ∀ i, (fillingTet F a.1).vertex (a.2.succAbove i) = ι (t.vertex i)) :
    ∃ σ : ℝ × ℝ → M.M, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 σ 0 ∧
      Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ 0) ∧
      (∀ᶠ z : ℝ × ℝ in 𝓝 0,
        (fillingSystem F).chart a.1 (TetraSystem.inward a.2 z.1 z.2 0) = incl (σ z)) ∧
      ∀ s, σ (Real.sin (3 * s / 2) / 3, 0) = triangleCurve m t s := by
  classical
  obtain ⟨g, hg, hgc, hinj⟩ := m.isOfClass.2 t.1 t.2.1
  let A : (Fin 3 → ℝ) →L[ℝ] (Fin m.T.numVertices → ℝ) :=
    LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ t.vertex)
  let σ : ℝ × ℝ → M.M := fun z => g (A (TetraSystem.faceWeights z.1 z.2))
  have hU : ∀ᶠ z : ℝ × ℝ in 𝓝 0, |z.1| < 1 / 6 ∧ |z.2| < 1 / 6 :=
    eventually_abs_lt (by norm_num)
  have hmem : ∀ z : ℝ × ℝ, |z.1| < 1 / 6 → |z.2| < 1 / 6 →
      A (TetraSystem.faceWeights z.1 z.2) ∈ closedFace t.1 := fun z h₁ h₂ =>
    map_mem_closedFace t.vertex (Finset.orderEmbOfFin_mem _ _)
      ⟨_, TetraSystem.faceWeights_mem h₁ h₂⟩
  have h0 : |(0 : ℝ × ℝ).1| < 1 / 6 ∧ |(0 : ℝ × ℝ).2| < 1 / 6 := hU.self_of_nhds
  set U : Set (ℝ × ℝ) := {z | |z.1| < 1 / 6 ∧ |z.2| < 1 / 6} with hUdef
  let D₀ : ℝ × ℝ →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ,
    ContinuousLinearMap.snd ℝ ℝ ℝ,
    -(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)]
  have hw : (fun z : ℝ × ℝ => TetraSystem.faceWeights z.1 z.2) =
      fun z => (fun _ => (1 / 3 : ℝ)) + D₀ z := by
    funext z i
    fin_cases i <;> simp [TetraSystem.faceWeights, D₀]
    ring
  have haff : HasFDerivAt (fun z : ℝ × ℝ => A (TetraSystem.faceWeights z.1 z.2)) (A.comp D₀) 0 := by
    rw [show (fun z : ℝ × ℝ => A (TetraSystem.faceWeights z.1 z.2)) =
      fun z => A (fun _ => 1 / 3) + A.comp D₀ z from funext fun z => by
        rw [congrFun hw z, map_add]; rfl]
    exact ((A.comp D₀).hasFDerivAt (x := (0 : ℝ × ℝ))).const_add _
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin m.T.numVertices → ℝ) 1
      fun z : ℝ × ℝ => A (TetraSystem.faceWeights z.1 z.2) := by
    refine ContDiff.contMDiff (A.contDiff.comp ?_)
    rw [hw]
    exact contDiff_const.add D₀.contDiff
  refine ⟨σ, (hgc.comp hsm.contMDiffOn fun z hz => hmem z hz.1 hz.2).contMDiffAt
    (s := U) hU, ?_, ?_, fun s => ?_⟩
  · have hy := hmem 0 h0.1 h0.2
    have hL := ((hgc _ hy).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
    have hσ := hL.comp (0 : ℝ × ℝ) (f := fun z : ℝ × ℝ => A (TetraSystem.faceWeights z.1 z.2))
      (haff.hasMFDerivAt.hasMFDerivWithinAt (s := U)) fun z hz => hmem z hz.1 hz.2
    have hσ' := hσ.hasMFDerivAt hU
    rw [show σ = g ∘ fun z : ℝ × ℝ => A (TetraSystem.faceWeights z.1 z.2) from rfl, hσ'.mfderiv]
    set L := mfderivWithin 𝓘(ℝ, Fin m.T.numVertices → ℝ) (𝓡 2) g (closedFace t.1)
      (A (TetraSystem.faceWeights (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2)) with hLdef
    let Φ : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((show (Fin m.T.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) from L).comp
        (A.comp D₀)).toLinearMap
    have key : Function.Injective Φ := by
      refine (injective_iff_map_eq_zero Φ).2 fun v hv0 => ?_
      have hsum : ∑ i, D₀ v i = 0 := by
        simp [D₀, Fin.sum_univ_three]
      have hAv : A (D₀ v) = 0 := by
        refine hinj _ hy L hL _ (fun i hi => ?_) ?_ hv0
        · show FunOnFinite.linearMap ℝ ℝ t.vertex (D₀ v) i = 0
          rw [FunOnFinite.linearMap_apply_apply]
          refine Finset.sum_eq_zero fun b hb => absurd ?_ hi
          rw [← (Finset.mem_filter.1 hb).2]
          exact Finset.orderEmbOfFin_mem _ _ _
        · show ∑ i, FunOnFinite.linearMap ℝ ℝ t.vertex (D₀ v) i = 0
          simp only [FunOnFinite.linearMap_apply_apply]
          rw [Finset.sum_fiberwise Finset.univ]
          exact hsum
      have hD : ∀ i, D₀ v i = 0 := fun i => by
        have h := congrFun hAv (t.vertex i)
        show D₀ v i = 0
        have e : A (D₀ v) (t.vertex i) = D₀ v i := by
          show FunOnFinite.linearMap ℝ ℝ t.vertex (D₀ v) (t.vertex i) = _
          rw [FunOnFinite.linearMap_apply_apply]
          exact Finset.sum_eq_single i (fun b hb hne => absurd
            (t.vertex.injective (Finset.mem_filter.1 hb).2) hne) fun h => absurd (by simp) h
        exact e.symm.trans h
      exact Prod.ext (by simpa [D₀] using hD 0) (by simpa [D₀] using hD 1)
    exact ⟨key, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ)
      (by simp)).1 key⟩
  · filter_upwards [hU] with z hz
    rw [TetraSystem.chart_inward_face _ a hz.1 hz.2, fillingSystem_cell]
    refine (happly ⟨_, m.T.complex.map_mem_realization t.vertex t.2.1
      (Finset.orderEmbOfFin_mem _ _) ⟨_, TetraSystem.faceWeights_mem hz.1 hz.2⟩⟩ _ fun v => ?_).trans
      (congrArg incl (hg ⟨_, _⟩ (hmem z hz.1 hz.2)).symm)
    show (stdSimplex.map (fillingTet F a.1).vertex (stdSimplex.map a.2.succAbove _) :
      Fin F.T.numVertices → ℝ) (ι v) =
        (stdSimplex.map t.vertex _ : Fin m.T.numVertices → ℝ) v
    rw [stdSimplex.map_comp_apply, stdSimplex.map_coe, stdSimplex.map_coe,
      FunOnFinite.linearMap_apply_apply, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_congr (Finset.filter_congr fun i _ => by
      rw [Function.comp_apply, hv, hι.eq_iff]) fun _ _ => rfl
  · have e : TetraSystem.faceWeights (Real.sin (3 * s / 2) / 3) 0 = (segment s : Fin 3 → ℝ) := by
      funext i
      show _ = ![_, _, _] i
      fin_cases i <;> simp [TetraSystem.faceWeights] <;> ring
    show g (A (TetraSystem.faceWeights (Real.sin (3 * s / 2) / 3) 0)) = t.toSingular (segment s)
    rw [e]
    exact hg ⟨_, _⟩ (map_mem_closedFace t.vertex (Finset.orderEmbOfFin_mem _ _) (segment s))

/-- Around the barycentre, the face of a filling at a triangle of a base is that triangle. -/
theorem exists_slice {incl : M.M → W.W} (hincl : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ incl)
    (hι : Function.Injective ι)
    (happly : ∀ (y : m.T.complex.stdRealization) (y' : F.T.complex.stdRealization),
      (∀ v, (y' : Fin F.T.numVertices → ℝ) (ι v) = (y : Fin m.T.numVertices → ℝ) v) →
        F.T.toHomeomorph y' = incl (m.T.toHomeomorph y))
    {a : Fin (fillingSystem F).card × Fin 4} {t : m.T.Simplex 2}
    (hv : ∀ i, (fillingTet F a.1).vertex (a.2.succAbove i) = ι (t.vertex i)) :
    (fillingSystem F).chart a.1 (TetraSystem.inward a.2 0 0 0) = incl (triangleCurve m t 0) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3)
          (fun z : ℝ × ℝ => (fillingSystem F).chart a.1 (TetraSystem.inward a.2 z.1 z.2 0)) 0
          ((1 / 2 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 2) (𝓡∂ 3) incl (triangleCurve m t 0)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleCurve m t) 0 (1 : ℝ)) := by
  classical
  obtain ⟨σ, hσc, -, hface, hcur⟩ := exists_faceGerm F hι happly hv
  have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ 0 := hσc.mdifferentiableAt one_ne_zero
  let κ : ℝ → ℝ × ℝ := fun s => (Real.sin (3 * s / 2) / 3, 0)
  have hκ : HasDerivAt κ ((1 / 2 : ℝ), (0 : ℝ)) 0 := by
    have h : HasDerivAt (fun s : ℝ => Real.sin (3 * s / 2)) (3 / 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 3).div_const 2).sin
    exact ((h.div_const 3).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).congr_deriv (by norm_num)
  have hκ0 : κ 0 = 0 := by simp [κ]
  have hcurve : triangleCurve m t = σ ∘ κ := funext fun s => (hcur s).symm
  have hface' : (fun z : ℝ × ℝ => (fillingSystem F).chart a.1
      (TetraSystem.inward a.2 z.1 z.2 0)) =ᶠ[𝓝 0] incl ∘ σ := hface
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleCurve m t) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ 0 ((1 / 2 : ℝ), (0 : ℝ)) := by
    have hσ' : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ (κ 0) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ 0) := by
      rw [hκ0]; exact hσ.hasMFDerivAt
    have h := hσ'.comp (0 : ℝ) hκ.hasFDerivAt.hasMFDerivAt
    rw [← hcurve] at h
    rw [h.mfderiv]
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ 0
      (ContinuousLinearMap.toSpanSingleton ℝ ((1 / 2 : ℝ), (0 : ℝ)) (1 : ℝ)) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hp : triangleCurve m t 0 = σ 0 := by rw [hcurve, Function.comp_apply, hκ0]
  refine ⟨hp ▸ hface.self_of_nhds, ?_⟩
  rw [hface'.mfderiv_eq, mfderiv_comp (0 : ℝ × ℝ) (hincl.mdifferentiable (by simp) _) hσ, hd, hp]
  rfl

end Base

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  {γ : Grading G C} (φ : FundamentalGroup.Concat X x ≃* G)
  (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding C)
  (hN : ∀ {Y : C}, γ.component 1 Y → N.mem Y)

/-- A free face of a filling is a triangle of one of the marks, vertex by vertex. -/
theorem exists_base_triangle {a : Fin (fillingSystem F).card × Fin 4}
    (hm : (fillingSystem F).mate a = none) :
    (∃ t : m₀.T.Simplex 2, ∀ i,
      (fillingTet F a.1).vertex (a.2.succAbove i) = F.ι₀ (t.vertex i)) ∨
    ∃ t : m₁.T.Simplex 2, ∀ i,
      (fillingTet F a.1).vertex (a.2.succAbove i) = F.ι₁ (t.vertex i) := by
  classical
  have hp : TetraSystem.partner F.T (fillingTet F a.1, a.2) = none := Option.map_eq_none_iff.1 hm
  have hb := (TetraSystem.partner_eq_none_iff F.T (fillingTet F a.1, a.2)).1 hp
  rcases (F.barycentre_mem_boundary_iff (t := ((fillingTet F a.1).face a.2).1) _
    ((fillingTet F a.1).face a.2).2.2).1 hb with
    ⟨s, hs, e⟩ | ⟨s, hs, e⟩
  · have h3 : s.card = 3 := by
      rw [← Finset.card_image_of_injective s F.injective₀]
      exact (congrArg Finset.card e).trans ((fillingTet F a.1).face a.2).2.2
    exact Or.inl ⟨⟨s, hs, h3⟩, vertex_eq_of_image_eq F F.lt₀ e⟩
  · have h3 : s.card = 3 := by
      rw [← Finset.card_image_of_injective s F.injective₁]
      exact (congrArg Finset.card e).trans ((fillingTet F a.1).face a.2).2.2
    exact Or.inr ⟨⟨s, hs, h3⟩, vertex_eq_of_image_eq F F.lt₁ e⟩

/-- A triangle of a base of a filling is a free face. -/
theorem exists_free_face {M : XManifold.{0} X x 2} {m : Mark x M}
    {ι : Fin m.T.numVertices → Fin F.T.numVertices} (hι : Function.Injective ι)
    (hlt : ∀ u v, u < v → {u, v} ∈ m.T.faces → ι u < ι v)
    (hbase : ∀ s ∈ m.T.faces, s.image ι ∈ F.baseComplex.faces) (t : m.T.Simplex 2) :
    ∃ a, (fillingSystem F).mate a = none ∧
      ∀ i, (fillingTet F a.1).vertex (a.2.succAbove i) = ι (t.vertex i) := by
  classical
  have hf : t.1.image ι ∈ F.T.faces := F.baseComplex_le (hbase _ t.2.1)
  have h3 : (t.1.image ι).card = 3 := by rw [Finset.card_image_of_injective _ hι, t.2.2]
  obtain ⟨q, hq, hsub, h4⟩ := F.T.exists_tetrahedron_superset hf
  let s : F.T.Simplex 3 := ⟨q, hq, h4⟩
  obtain ⟨v, hvq, hv⟩ : ∃ v ∈ q, v ∉ t.1.image ι := by
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    omega
  obtain ⟨j, rfl⟩ : v ∈ Set.range s.vertex := by
    rw [TriangulationB.Simplex.vertex, Finset.range_orderEmbOfFin]; exact hvq
  have e : t.1.image ι = (s.face j).1 :=
    Finset.eq_of_subset_of_card_le
      (fun w hw => Finset.mem_erase.2 ⟨fun h => hv (h ▸ hw), hsub hw⟩)
      (by rw [h3, (s.face j).2.2])
  have hb : F.T.barycentre (s.face j).1 (s.face j).2.1 ∈ (𝓡∂ 3).boundary W.W :=
    (F.barycentre_mem_boundary_iff _ (s.face j).2.2).2 (e ▸ hbase _ t.2.1)
  have hs : fillingTet F ((Fintype.equivFin (F.T.Simplex 3)) s) = s :=
    Equiv.symm_apply_apply _ _
  refine ⟨((Fintype.equivFin (F.T.Simplex 3)) s, j), ?_, fun i => ?_⟩
  · refine Option.map_eq_none_iff.2 ?_
    show TetraSystem.partner F.T (fillingTet F _, j) = none
    rw [hs]
    exact (TetraSystem.partner_eq_none_iff F.T (s, j)).2 hb
  · simp only [hs]
    exact vertex_eq_of_image_eq F hlt e i

/-- **The marked points of a filling are the free ends of its dual graph.** -/
theorem marksMatch_fillingData (W : WeightedXCobordism X x) {a : Mark x W.base₀.toXManifold}
    {b : Mark x W.base₁.toXManifold} (F : Filling W.toXCobordism a b) :
    TetraSystem.DualData.MarksMatch (S := markSurface φ c W.base₀ a)
      (S' := markSurface φ c W.base₁ b) (W := cobordismBordism W.toXCobordism)
      ((fillingLabelling φ F).data c N hN) := by
  classical
  have hedge : ∀ {M : XManifold.{0} X x 2} (m : Mark x M) (t : m.T.Simplex 2) (u v : Fin 3),
      ({t.vertex u, t.vertex v} : Finset _) ∈ m.T.faces := fun m t u v =>
    (m.T.complex.isRelLowerSet_faces t.2.1).2
      (by simp [Finset.insert_subset_iff, TriangulationB.Simplex.vertex, Finset.orderEmbOfFin_mem])
      (Finset.insert_nonempty _ _)
  have hframe : ∀ {M : XManifold.{0} X x 2} {m : Mark x M}
      {ι : Fin m.T.numVertices → Fin F.T.numVertices} {incl : M.M → W.toXCobordism.W}
      (c' : EuclideanHalfSpace 1 × M.M → W.toXCobordism.W),
      ContMDiff (𝓡 2) (𝓡∂ 3) ∞ incl → Function.Injective ι →
      (∀ (y : m.T.complex.stdRealization) (y' : F.T.complex.stdRealization),
        (∀ v, (y' : Fin F.T.numVertices → ℝ) (ι v) = (y : Fin m.T.numVertices → ℝ) v) →
          F.T.toHomeomorph y' = incl (m.T.toHomeomorph y)) →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c' →
      (∀ y, c' (Manifold.halfLineMk 0, y) = incl y) →
      ∀ (e : Fin (fillingSystem F).card × Fin 4) (t : m.T.Simplex 2),
      (∀ i, (fillingTet F e.1).vertex (e.2.succAbove i) = ι (t.vertex i)) →
        TetraSystem.legFrame (V := cobordismBordism W.toXCobordism) (fillingSystem F) e 1 =
          CGP.collarFlow (F := toClosedSurface M) c' (triangleCurve m t 0)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleCurve m t) 0 (1 : ℝ)) 0 := by
    intro M m ι incl c' hincl hι happly hc hbot e t hv
    obtain rfl : (fun y => c' (Manifold.halfLineMk 0, y)) = incl := funext hbot
    obtain ⟨h₁, h₂⟩ := exists_slice F hincl hι happly hv
    refine (TetraSystem.legFrame_one .rfl).trans (Manifold.tangentBundle_ext h₁ ?_)
    exact h₂.trans (CGP.collarFlow_snd (F := toClosedSurface M) (c := c') hc _ _ _).symm
  refine ⟨fun e he => ?_, ?_, ?_⟩
  · obtain ⟨π, hπ, hlast, hsign⟩ := exists_cornerPerm e.2
    rcases exists_base_triangle F he with ⟨t, hv⟩ | ⟨t, hv⟩
    · refine Or.inl ⟨markPoint φ c a t, ⟨t, rfl⟩, ?_, ?_,
        hframe (cobordismBordism W.toXCobordism).inCollar W.toXCobordism.contMDiff₀ F.injective₀
          F.apply₀ (cobordismBordism W.toXCobordism).isLocalDiffeomorph_inCollar
          (cobordismBordism_inCollar W.toXCobordism) e t hv⟩
      · simp only [markPoint, Labelling.data, faceColour]
        refine triangleColour_congr c ?_ ?_ ?_ _ _ <;>
          (simp only [fillingLabelling, hv]; exact (F.deg_ι₀ φ (hedge a t _ _)).symm)
      · have key := (F.mem_negativeTriangles₀_iff t.vertex).symm.trans
          ((and_iff_right ((Finset.image_orderEmbOfFin_univ t.1 t.2.2).symm ▸ t.2.1)).trans
            (exists_signedOrdering_iff F F.injective₀
              (fun s hs => F.mem_baseComplex.2 (Or.inl ⟨s, hs, rfl⟩)) hv hlast 1 rfl
              (r := t.vertex) fun i => by simpa [hπ] using (hv i).symm))
        rw [hsign, map_one, mul_one] at key
        show decide _ = !((F.sign (fillingTet F e.1) == -1) == DualModel.isUpper e.2)
        refine Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ((not_congr key).trans ?_))
        rcases Int.units_eq_one_or (F.sign (fillingTet F e.1)) with h | h <;>
          cases DualModel.isUpper e.2 <;> rw [h] <;> decide
    · refine Or.inr ⟨markPoint φ c b t, ⟨t, rfl⟩, ?_, ?_,
        hframe (cobordismBordism W.toXCobordism).outCollar W.toXCobordism.contMDiff₁ F.injective₁
          F.apply₁ (cobordismBordism W.toXCobordism).isLocalDiffeomorph_outCollar
          (cobordismBordism_outCollar W.toXCobordism) e t hv⟩
      · simp only [markPoint, Labelling.data, faceColour]
        refine triangleColour_congr c ?_ ?_ ?_ _ _ <;>
          (simp only [fillingLabelling, hv]; exact (F.deg_ι₁ φ (hedge b t _ _)).symm)
      · have hswap : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 :=
          Equiv.Perm.sign_swap (by decide)
        have himg : Finset.univ.image (⇑t.vertex ∘ ⇑(Equiv.swap (0 : Fin 3) 1)) ∈ b.T.faces := by
          rw [← Finset.image_image, Finset.image_univ_equiv,
            show Finset.univ.image t.vertex = t.1 from Finset.image_orderEmbOfFin_univ _ _]
          exact t.2.1
        have key := (F.mem_negativeTriangles₁_iff (⇑t.vertex ∘ ⇑(Equiv.swap (0 : Fin 3) 1))).symm.trans
          ((and_iff_right himg).trans
            (exists_signedOrdering_iff F F.injective₁
              (fun s hs => F.mem_baseComplex.2 (Or.inr ⟨s, hs, rfl⟩)) hv hlast
              (Equiv.swap 0 1) (by decide) (r := ⇑t.vertex ∘ ⇑(Equiv.swap (0 : Fin 3) 1)) fun i => by
                rw [Function.comp_apply, ← hv, ← hπ]
                fin_cases i <;> rfl))
        rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, Equiv.swap_mul_self, Equiv.Perm.coe_one,
          Function.comp_id] at key
        rw [hsign, hswap] at key
        show decide _ = ((F.sign (fillingTet F e.1) == -1) == DualModel.isUpper e.2)
        refine Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ((not_congr key).trans ?_))
        rcases Int.units_eq_one_or (F.sign (fillingTet F e.1)) with h | h <;>
          cases DualModel.isUpper e.2 <;> rw [h] <;> decide
  · rintro p ⟨t, rfl⟩
    obtain ⟨e, he, hv⟩ := exists_free_face F F.injective₀ F.lt₀
      (fun s hs => F.mem_baseComplex.2 (Or.inl ⟨s, hs, rfl⟩)) t
    refine ⟨e, he, ?_⟩
    exact congrArg Bundle.TotalSpace.proj (hframe (cobordismBordism W.toXCobordism).inCollar
      W.toXCobordism.contMDiff₀ F.injective₀ F.apply₀
      (cobordismBordism W.toXCobordism).isLocalDiffeomorph_inCollar
      (cobordismBordism_inCollar W.toXCobordism) e t hv)
  · rintro p ⟨t, rfl⟩
    obtain ⟨e, he, hv⟩ := exists_free_face F F.injective₁ F.lt₁
      (fun s hs => F.mem_baseComplex.2 (Or.inr ⟨s, hs, rfl⟩)) t
    refine ⟨e, he, ?_⟩
    exact congrArg Bundle.TotalSpace.proj (hframe (cobordismBordism W.toXCobordism).outCollar
      W.toXCobordism.contMDiff₁ F.injective₁ F.apply₁
      (cobordismBordism W.toXCobordism).isLocalDiffeomorph_outCollar
      (cobordismBordism_outCollar W.toXCobordism) e t hv)

end DefectTQFT.SurgeryHQFT

end
