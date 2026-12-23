/-
The crossings of a traced graph pushed to the barycentres.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.ShownGraph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FacePush
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Traced

/-!
# Crossings at the barycentres

The pushes at the faces change the coordinates of a traced graph by shears that keep the depths,
fix the planes and the sheets.  So a graph traced in the charts of a system is traced in those of
a changed system with all crossings at the barycentres.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_push_traced`: the changed system.
-/

open Set Filter Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum
open FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

/-- A shear along the plane keeps the determinant with a direction of the plane. -/
theorem det3_shear_of_snd_eq_zero {s : ℝ × ℝ × ℝ} (hs : s.2.2 = 0) (c : ℝ × ℝ × ℝ)
    (hc : c.2.2 = 0) (α : ℝ) (d f : ℝ × ℝ × ℝ) :
    det3 (d - (α * d.2.2) • c) s (f - (α * f.2.2) • c) = det3 d s f := by
  simp [det3, hs, hc]
  ring

/-- Subtracting a multiple of a vector in coordinates along a leg. -/
theorem legCoord_sub_smul (j : Fin 4) (y e : ℝ × ℝ × ℝ) (r : ℝ) :
    legCoord j (y - r • e) = legCoord j y - r • (legVector j).symm e := by
  have e0 : ∀ x, legCoord j x = (legVector j).symm (x - legPoint j 0) := fun x => by
    conv_rhs => rw [← legPoint_legCoord j x, legPoint_eq_legVector]
    simp
  rw [e0, e0, ← map_smul, ← map_sub]
  congr 1
  abel

/-- The sheets lie in the planes of the faces. -/
theorem sheet_snd_eq_zero (j : Fin 4) : (sheet j).2.2 = 0 := by
  fin_cases j <;> rfl

/-- A direction of the plane of a face has no depth. -/
theorem legVector_symm_faceVector_snd (j : Fin 4) (x : ℝ × ℝ) :
    ((legVector j).symm (faceVector j (x.1, x.2, 0))).2.2 = 0 := by
  have h := legCoord_sub_smul j (faceDiffeo j (x.1, x.2, 0)) (faceVector j (x.1, x.2, 0)) 1
  rw [one_smul, one_smul, faceDiffeo_eq_add, add_sub_cancel_right, ← faceDiffeo_eq_add] at h
  have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h
  simp only [Prod.snd_sub] at h2
  rw [show (legCoord j (faceDiffeo j 0)).2.2 = 0 by
      show bary (faceDiffeo j 0) j = 0
      simp [bary_faceDiffeo_self],
    show (legCoord j (faceDiffeo j (x.1, x.2, 0))).2.2 = 0 by
      show bary (faceDiffeo j (x.1, x.2, 0)) j = 0
      simp [bary_faceDiffeo_self]] at h2
  linarith

/-- A point of the plane of a face. -/
theorem faceDiffeo_symm_plane (j : Fin 4) {p : ℝ × ℝ × ℝ} (hp : bary p j = 0) :
    p = faceDiffeo j (((faceDiffeo j).symm p).1, ((faceDiffeo j).symm p).2.1, 0) := by
  conv_lhs => rw [← (faceDiffeo j).apply_symm_apply p]
  refine congrArg _ (Prod.ext rfl (Prod.ext rfl ?_))
  show 4 * bary p j = 0
  rw [hp, mul_zero]

/-- The closed tetrahedron has unique derivatives. -/
theorem uniqueDiffOn_closedTetrahedron : UniqueDiffOn ℝ closedTetrahedron := by
  have hconv : Convex ℝ closedTetrahedron := by
    intro p hp q hq a b ha hb hab
    have hb' : ∀ i, bary (a • p + b • q) i = a * bary p i + b * bary q i := fun i => by
      fin_cases i <;> simp [bary] <;> linear_combination (-1 / 4 : ℝ) * hab
    exact ⟨fun i => by rw [hb']; exact add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)),
      sum_bary _⟩
  refine uniqueDiffOn_convex hconv ⟨0, mem_interior.2 ⟨openTetrahedron, fun p hp =>
    ⟨fun i => (hp i).le, sum_bary p⟩, isOpen_openTetrahedron, fun i => ?_⟩⟩
  fin_cases i <;> simp [bary]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}

variable {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {z n : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}
  {μ : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ}

/-- The ribbon at a crossing to a common face is in the open cube, and so has a chart. -/
theorem IsTracedBy.nonempty_nhd {T : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier}
    (_h : IsTracedBy G ribbonAt couponAt T κ z n v μ) (a : Fin (orbifoldSystem t).card × Fin 4) :
    G.nhd.Nonempty := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  let c := couponAt.symm (orbifoldTet t a.1)
  exact ⟨_, G.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, _, h0, rfl⟩),
    G.diagram.plaque_mem_openCube c _ h0⟩⟩

/-- A trace ends in its quarter on the closed tetrahedron. -/
theorem IsLegTrace.mem_quarterRegion {K : Set (ℝ × ℝ × ℝ)} {j : Fin 4} {l : ℝ}
    {z n : ℝ → ℝ × ℝ × ℝ} (h : IsLegTrace K j l z n)
    (hend : ∀ m, 0 < bary (z l) (j.succAbove m)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) l) :
    z u ∈ quarterRegion j ∧ z u ∈ closedTetrahedron := by
  have hpos : ∀ m, 0 < bary (z u) (j.succAbove m) := fun m => by
    rcases lt_or_eq_of_le hu.2 with h' | rfl
    exacts [h.mem u ⟨hu.1, h'⟩ _, hend m]
  refine ⟨⟨hpos, h.quarter u hu⟩, fun i => ?_, sum_bary _⟩
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
  · rcases lt_or_eq_of_le hu.2 with h' | rfl
    exacts [(h.mem u ⟨hu.1, h'⟩ _).le, h.finish.ge]
  · exact (hpos m).le

section

variable {c c' : ℝ × ℝ × ℝ → W.carrier}
  {p : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)}

/-- The derivatives of a diffeomorphism and of its inverse cancel. -/
theorem fderiv_symm_fderiv_apply
    (p : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) (q y : ℝ × ℝ × ℝ) :
    fderiv ℝ p.symm (p q) (fderiv ℝ p q y) = y := by
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp q
    (p.symm.contMDiff.contDiff.differentiable (by simp) _)
    (p.contMDiff.contDiff.differentiable (by simp) q), show p.symm ∘ p = id from
      funext p.symm_apply_apply, fderiv_id]
  rfl

/-- The derivative of a chart in pushed coordinates, at a pushed point. -/
theorem mfderiv_push_apply {q : ℝ × ℝ × ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c q)
    (hc' : c' =ᶠ[𝓝 (p q)] c ∘ p.symm) (y : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c' (p q) (fderiv ℝ p q y) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c q y := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c (p.symm (p q)) := by
    rwa [Diffeomorph.symm_apply_apply]
  rw [hc'.mfderiv_eq, mfderiv_comp (p q) h1
    (p.symm.contMDiff.contDiff.differentiable (by simp) _).mdifferentiableAt, mfderiv_eq_fderiv]
  show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c (p.symm (p q)))
    (fderiv ℝ p.symm (p q) (fderiv ℝ p q y)) = _
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c (p.symm (p q)))
    (fderiv_symm_fderiv_apply p q y)).trans ?_
  exact congrArg (fun x : ℝ × ℝ × ℝ => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c x :
    (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) y) (p.symm_apply_apply q)

/-- A chart with bijective derivatives has such derivatives in pushed coordinates. -/
theorem bijective_mfderivWithin_push
    (hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 c closedTetrahedron)
    (hbij : ∀ q ∈ closedTetrahedron, Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      c closedTetrahedron q))
    (hmaps : MapsTo p.symm closedTetrahedron closedTetrahedron)
    (hc' : EqOn c' (c ∘ p.symm) closedTetrahedron) {q : ℝ × ℝ × ℝ} (hq : q ∈ closedTetrahedron) :
    Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c' closedTetrahedron q) := by
  have hd := p.symm.contMDiff.contDiff.differentiable (by simp) q
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) closedTetrahedron q :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_closedTetrahedron q hq)
  rw [mfderivWithin_congr hc' (hc' hq), mfderivWithin_comp q
    ((hc _ (hmaps hq)).mdifferentiableWithinAt one_ne_zero)
    hd.mdifferentiableAt.mdifferentiableWithinAt hmaps hu]
  refine (hbij _ (hmaps hq)).comp ?_
  rw [mfderivWithin_eq_mfderiv hu hd.mdifferentiableAt, mfderiv_eq_fderiv]
  have e : ∀ y, fderiv ℝ p (p.symm q) (fderiv ℝ p.symm q y) = y :=
    fderiv_symm_fderiv_apply p.symm q
  refine ⟨LeftInverse.injective e, fun y => ⟨fderiv ℝ p (p.symm q) y, ?_⟩⟩
  have h := fderiv_symm_fderiv_apply p (p.symm q) y
  rwa [p.apply_symm_apply] at h

end

/-- **A traced graph in pushed coordinates.**  Pushes along the planes of the faces that fix the
squares and are, near the traces, shears that keep the depths. -/
theorem IsTracedBy.push {T T' : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier}
    (hT : IsTracedBy G ribbonAt couponAt T κ z n v μ)
    (hC1 : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (T a) closedTetrahedron)
    (hend : ∀ a m, 0 < bary (z a (v a)) (a.2.succAbove m))
    {p : Fin (orbifoldSystem t).card →
      (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)}
    (hclosed : ∀ a, ∀ q ∈ closedTetrahedron, p a q ∈ closedTetrahedron)
    (hopen : ∀ a, ∀ q ∈ openTetrahedron, p a q ∈ openTetrahedron)
    (hchart : ∀ a, EqOn (T' a) (T a ∘ (p a).symm) closedTetrahedron)
    (hfix : ∀ a, ∀ q ∈ κ a '' unitSquare, p a q = q)
    {x : Fin (orbifoldSystem t).card × Fin 4 → ℝ × ℝ}
    {φ : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ}
    (hform : ∀ a, ContDiff ℝ ∞ (φ a) ∧ ∀ q ∈ z a '' Icc 0 (v a), p a.1 q ∈ quarterRegion a.2 ∧
      (∀ᶠ y in 𝓝 q, p a.1 y =
        y - φ a (bary y a.2) • faceVector a.2 ((x a).1, (x a).2, 0)) ∧
      ((∀ᶠ y in 𝓝 q, p a.1 y = y) ∨ ∀ q' ∈ κ a.1 '' unitSquare, bary q a.2 < bary q' a.2)) :
    IsTracedBy G ribbonAt couponAt T' κ (fun a l => p a.1 (z a l))
      (fun a l => fderiv ℝ (p a.1) (z a l) (n a l)) v μ := by
  have hsd : ∀ a, ContDiff ℝ ∞ (p a) := fun a => (p a).contMDiff.contDiff
  have hsub : openTetrahedron ⊆ closedTetrahedron := fun x hx => ⟨fun i => (hx i).le, sum_bary x⟩
  have hmf : ∀ a, ∀ q ∈ openTetrahedron, ∀ y,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T' a) (p a q) (fderiv ℝ (p a) q y) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a) q y := fun a q hq =>
    mfderiv_push_apply (((hC1 a).contMDiffAt (mem_of_superset
      (isOpen_openTetrahedron.mem_nhds hq) hsub)).mdifferentiableAt one_ne_zero)
      (eventually_of_mem (isOpen_openTetrahedron.mem_nhds (hopen a q hq)) fun x hx =>
        hchart a (hsub hx))
  have h0I : ∀ a, (0 : ℝ) ∈ Icc (0 : ℝ) (v a) := fun a => ⟨le_rfl, (hT.isLegTrace a).pos.le⟩
  have hvI : ∀ a, v a ∈ Icc (0 : ℝ) (v a) := fun a => ⟨(hT.isLegTrace a).pos.le, le_rfl⟩
  refine ⟨hT.contDiffOn, hT.mem, hT.upright, fun h a q hq' => ?_, fun a => ?_, hT.crossing,
    hT.free, hT.parameter, hT.parameter_eq, fun h a l hl hμ => ?_, fun h a l hl => ?_,
    fun h a l hl => ?_⟩
  · have hsq : (q.1, if (orbifoldSystem t).positive a then q.2 else 1 - q.2) ∈ unitSquare := by
      refine ⟨hq'.1, ?_⟩
      show (if (orbifoldSystem t).positive a then q.2 else 1 - q.2) ∈ Icc (0 : ℝ) 1
      split
      · exact hq'.2
      · exact ⟨by linarith [hq'.2.2], by linarith [hq'.2.1]⟩
    rw [hT.coupon h a q hq', hchart a ⟨fun i => (hT.mem a _ hsq i).le, sum_bary _⟩]
    show _ = T a ((p a).symm _)
    conv_rhs => rw [← hfix a _ (mem_image_of_mem _ hsq), Diffeomorph.symm_apply_apply]
  · obtain ⟨hφ, hZ⟩ := hform a
    set j := a.2
    set c : ℝ × ℝ × ℝ := (legVector j).symm (faceVector j ((x a).1, (x a).2, 0))
    have hc : c.2.2 = 0 := legVector_symm_faceVector_snd j (x a)
    have htr := hT.isLegTrace a
    have hzI : ∀ u ∈ Icc (0 : ℝ) (v a), z a u ∈ z a '' Icc 0 (v a) := fun u hu =>
      mem_image_of_mem _ hu
    have hcoord : ∀ u ∈ Icc (0 : ℝ) (v a), ∀ᶠ y in 𝓝 (z a u),
        legCoord j (p a.1 y) = legCoord j y - φ a ((legCoord j y).2.2) • c := fun u hu => by
      filter_upwards [(hZ _ (hzI u hu)).2.1] with y hy
      rw [hy, legCoord_sub_smul]
      rfl
    have hτ : ∀ u ∈ Icc (0 : ℝ) (v a),
        (legCoord j (p a.1 (z a u))).2.2 = (legCoord j (z a u)).2.2 := fun u hu => by
      rw [(hcoord u hu).self_of_nhds]
      simp [hc]
    have hz0 : ∀ᶠ y in 𝓝 (z a 0), p a.1 y = y :=
      (hZ _ (hzI 0 (h0I a))).2.2.resolve_right fun h' => lt_irrefl _ (h' _ htr.start)
    have hzd : ∀ u ∈ Icc (0 : ℝ) (v a),
        DifferentiableWithinAt ℝ (fun s => legCoord j (z a s)) (Icc 0 (v a)) u := fun u hu =>
      (((contDiff_legCoord j).of_le (by simp)).comp_contDiffOn htr.contDiffOn).differentiableOn
        one_ne_zero u hu
    have hvel : ∀ u ∈ Icc (0 : ℝ) (v a),
        derivWithin (fun s => legCoord j (p a.1 (z a s))) (Icc 0 (v a)) u =
          derivWithin (fun s => legCoord j (z a s)) (Icc 0 (v a)) u -
            (deriv (φ a) (legCoord j (z a u)).2.2 *
              (derivWithin (fun s => legCoord j (z a s)) (Icc 0 (v a)) u).2.2) • c := by
      intro u hu
      have hev : (fun s => legCoord j (p a.1 (z a s))) =ᶠ[𝓝[Icc 0 (v a)] u]
          fun s => legCoord j (z a s) - φ a (legCoord j (z a s)).2.2 • c :=
        (htr.contDiffOn.continuousOn u hu).eventually (hcoord u hu)
      rw [hev.derivWithin_eq (hcoord u hu).self_of_nhds]
      have hud := uniqueDiffOn_Icc htr.pos u hu
      have h1 := (hzd u hu).hasDerivWithinAt
      have h2 := ((hφ.differentiable (by simp) _).hasDerivAt.comp_hasDerivWithinAt u
        (h1.snd.snd)).smul_const c
      exact (h1.sub h2).derivWithin hud
    have hfr : ∀ u ∈ Ico (0 : ℝ) (v a),
        fderiv ℝ (legCoord j) (p a.1 (z a u)) (fderiv ℝ (p a.1) (z a u) (n a u)) =
          fderiv ℝ (legCoord j) (z a u) (n a u) -
            (deriv (φ a) (legCoord j (z a u)).2.2 *
              (fderiv ℝ (legCoord j) (z a u) (n a u)).2.2) • c := by
      intro u hu
      rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp _
        ((contDiff_legCoord j).differentiable (by simp) _) ((hsd a.1).differentiable (by simp) _),
        Filter.EventuallyEq.fderiv_eq (f₁ := legCoord j ∘ p a.1)
          (f := fun y => legCoord j y - φ a (legCoord j y).2.2 • c)
          (hcoord u (Ico_subset_Icc_self hu))]
      have h1 := ((contDiff_legCoord j).differentiable (by simp) (z a u)).hasFDerivAt
      have h2 := ((hφ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt (z a u)
        h1.snd.snd).smul_const c
      refine (congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L (n a u))
        (h1.sub h2).fderiv).trans ?_
      rfl
    refine ⟨htr.pos, ((hsd a.1).of_le (by simp)).comp_contDiffOn htr.contDiffOn,
      (((hsd a.1).continuous_fderiv (by simp)).comp_continuousOn
        (htr.contDiffOn.continuousOn.mono Ico_subset_Icc_self)).clm_apply
          htr.continuousOn_framing,
      fun u hu => hopen a.1 _ (htr.mem u hu), ?_, ?_,
      fun u hu => (hZ _ (hzI u hu)).1.2,
      fun u hu => ?_, fun u hu => ?_, ?_, fun u hu q hq' e => ?_⟩
    · show p a.1 (z a 0) ∈ _
      rw [hz0.self_of_nhds]
      exact htr.start
    · show (legCoord j (p a.1 (z a (v a)))).2.2 = 0
      rw [hτ _ (hvI a)]
      exact htr.finish
    · rw [hvel u hu]
      simpa [hc] using htr.approach u hu
    · rw [hvel u (Ico_subset_Icc_self hu), hfr u hu,
        det3_shear_of_snd_eq_zero (sheet_snd_eq_zero j) c hc]
      exact htr.framed u hu
    · have hev : (fun s => legCoord j (p a.1 (z a s))) =ᶠ[𝓝[Icc 0 (v a)] 0]
          fun s => legCoord j (z a s) :=
        ((htr.contDiffOn.continuousOn 0 (h0I a)).eventually hz0).mono fun s hs =>
          congrArg (legCoord j) hs
      rw [hev.derivWithin_eq (by rw [hz0.self_of_nhds])]
      exact htr.frontUp
    · rcases (hZ _ (hzI u hu)).2.2 with h' | h'
      · rw [h'.self_of_nhds] at e ⊢
        rcases htr.beside u hu q hq' e with ⟨h0, hp⟩ | h''
        · exact Or.inl ⟨h0, by rw [hp]; exact hz0.self_of_nhds.symm⟩
        · exact Or.inr h''
      · refine Or.inr fun q' hq'' => ?_
        rw [hτ u hu]
        exact h' q' hq''
  · rw [← hT.point h a l hl hμ, hchart a.1 (hclosed a.1 _
      ((hT.isLegTrace a).mem_quarterRegion (hend a) hl).2)]
    show T a.1 ((p a.1).symm (p a.1 (z a l))) = _
    rw [Diffeomorph.symm_apply_apply]
  · obtain ⟨r, hr, e⟩ := hT.velocity h a l hl
    refine ⟨r, hr, ?_⟩
    have hd : derivWithin (fun s => p a.1 (z a s)) (Icc 0 (v a)) l =
        fderiv ℝ (p a.1) (z a l) (derivWithin (z a) (Icc 0 (v a)) l) :=
      (((hsd a.1).differentiable (by simp) (z a l)).hasFDerivAt.comp_hasDerivWithinAt l
        (((hT.isLegTrace a).contDiffOn.differentiableOn one_ne_zero) l
          (Ico_subset_Icc_self hl)).hasDerivWithinAt).derivWithin
            (uniqueDiffOn_Icc (hT.isLegTrace a).pos l (Ico_subset_Icc_self hl))
    exact ((congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T' a.1)
      (p a.1 (z a l))) hd).trans (hmf a.1 _ ((hT.isLegTrace a).mem l hl) _)).trans e
  · exact (hmf a.1 _ ((hT.isLegTrace a).mem l hl) _).trans (hT.framing h a l hl)

/-- **A traced graph with the crossings at the barycentres.** -/
theorem exists_push_traced (hG : IsDualShape t G ribbonAt couponAt)
    (hC1 : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 ((orbifoldSystem t).chart a)
      closedTetrahedron)
    (hbij : ∀ a, ∀ p ∈ closedTetrahedron, Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      ((orbifoldSystem t).chart a) closedTetrahedron p))
    (hT : IsTracedBy G ribbonAt couponAt (orbifoldSystem t).chart κ z n v μ)
    (hend : ∀ a m, 0 < bary (z a (v a)) (a.2.succAbove m))
    (hfree : ∀ a, (orbifoldSystem t).mate a = none → z a (v a) = faceDiffeo a.2 0) :
    ∃ (P : W.carrier ≃ₜ W.carrier)
      (hP : P '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier)
      (z' n' : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ),
      (∀ x ∈ (𝓡∂ (2 + 1)).boundary W.carrier, P x = x) ∧
      (∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (((orbifoldSystem t).map P hP).chart a)
        closedTetrahedron) ∧
      (∀ a, ∀ p ∈ closedTetrahedron, Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
        (((orbifoldSystem t).map P hP).chart a) closedTetrahedron p)) ∧
      (∀ k, ∃ q ∈ openTetrahedron,
        ((orbifoldSystem t).map P hP).chart k =ᶠ[𝓝 q] (orbifoldSystem t).chart k) ∧
      IsTracedBy G ribbonAt couponAt ((orbifoldSystem t).map P hP).chart κ z' n' v μ ∧
      ∀ a, z' a (v a) = faceDiffeo a.2 0 := by
  classical
  let T := orbifoldSystem t
  have hvI : ∀ a, v a ∈ Icc (0 : ℝ) (v a) := fun a => ⟨(hT.isLegTrace a).pos.le, le_rfl⟩
  have h0I : ∀ a, (0 : ℝ) ∈ Icc (0 : ℝ) (v a) := fun a => ⟨le_rfl, (hT.isLegTrace a).pos.le⟩
  have hq : ∀ a, ∀ u ∈ Icc (0 : ℝ) (v a),
      z a u ∈ quarterRegion a.2 ∧ z a u ∈ closedTetrahedron := fun a _ hu =>
    (hT.isLegTrace a).mem_quarterRegion (hend a) hu
  let x : Fin T.card × Fin 4 → ℝ × ℝ := fun a =>
    (((faceDiffeo a.2).symm (z a (v a))).1, ((faceDiffeo a.2).symm (z a (v a))).2.1)
  have hxz : ∀ a, z a (v a) = faceDiffeo a.2 ((x a).1, (x a).2, 0) := fun a =>
    faceDiffeo_symm_plane a.2 (hT.isLegTrace a).finish
  have hx : ∀ a, x a ∈ faceRegion a.2 := fun a => by
    show faceDiffeo a.2 ((x a).1, (x a).2, 0) ∈ quarterRegion a.2
    rw [← hxz]
    exact (hq a _ (hvI a)).1
  -- glued faces have one crossing
  have hpair : ∀ a b, T.mate a = some b → x a = x b := by
    intro a b hab
    have hn := hT.nonempty_nhd a
    obtain ⟨hab1, hva⟩ := (hT.crossing a).2 b hab
    have hvb : v b < 1 := ((hT.crossing b).2 a (T.mate_symm a b hab)).2
    have hμa : μ a (v a) < 1 := by rw [(hT.parameter a).2.2.2]; exact hva
    have hμb : μ b (v b) < 1 := by rw [(hT.parameter b).2.2.2]; exact hvb
    have ea := hT.point hn a (v a) (hvI a) hμa
    have eb := hT.point hn b (v b) (hvI b) hμb
    rw [(hT.parameter b).2.2.2, (legParam_mate hG.hasDualLegs hab 0).1,
      (legParam_mate hG.hasDualLegs hab _).2,
      show 1 - v b = v a by linarith] at eb
    rw [(hT.parameter a).2.2.2, ← eb] at ea
    have hsa : z a (v a) ∈ openStar := ⟨(hq a _ (hvI a)).2, fun i i' hi hi' => by
      rw [eq_of_bary_eq_zero (hq a _ (hvI a)).1 hi, eq_of_bary_eq_zero (hq a _ (hvI a)).1 hi']⟩
    rcases T.eq_of_chart_eq_chart hsa (hq b _ (hvI b)).2 ea with ⟨e1, e2⟩ | ⟨j, j', hm, hj, hj', he⟩
    · exfalso
      have hj : a.2 ≠ b.2 := fun e => T.mate_ne a (by rw [hab, ← Prod.ext e1 e])
      exact hj (eq_of_bary_eq_zero (hq b _ (hvI b)).1 (e2 ▸ (hT.isLegTrace a).finish))
    · obtain rfl := eq_of_bary_eq_zero (hq a _ (hvI a)).1 hj
      obtain rfl := eq_of_bary_eq_zero (hq b _ (hvI b)).1 hj'
      show (((faceDiffeo a.2).symm (z a (v a))).1, ((faceDiffeo a.2).symm (z a (v a))).2.1) =
        (((faceDiffeo b.2).symm (z b (v b))).1, ((faceDiffeo b.2).symm (z b (v b))).2.1)
      show (bary (z a (v a)) (a.2.succAbove 0) + bary (z a (v a)) a.2 / 3 - 1 / 3,
          bary (z a (v a)) (a.2.succAbove 1) + bary (z a (v a)) a.2 / 3 - 1 / 3) =
        (bary (z b (v b)) (b.2.succAbove 0) + bary (z b (v b)) b.2 / 3 - 1 / 3,
          bary (z b (v b)) (b.2.succAbove 1) + bary (z b (v b)) b.2 / 3 - 1 / 3)
      rw [he 0, he 1, hj, hj']
  have hzc : ∀ a, IsCompact (z a '' Icc 0 (v a)) := fun a =>
    isCompact_Icc.image_of_continuousOn (hT.isLegTrace a).contDiffOn.continuousOn
  have hKc : ∀ a, IsCompact (κ a '' unitSquare) := fun a =>
    (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).image_of_continuousOn
      (hT.contDiffOn a).continuousOn
  obtain ⟨p, φ, hcomp, hKfix, hfix0, hform⟩ := exists_facePushes hx hpair
    (K := fun a => κ a '' unitSquare)
    hKc (fun a => image_subset_iff.2 (hT.mem a)) (Z := fun a => z a '' Icc 0 (v a)) hzc
    (fun a => by rintro _ ⟨u, hu, rfl⟩; exact hq a u hu) fun a q hq' h0 => by
      obtain ⟨u, hu, rfl⟩ := hq'
      rcases lt_or_eq_of_le hu.2 with h' | rfl
      exacts [absurd h0 ((hT.isLegTrace a).mem u ⟨hu.1, h'⟩ _).ne', hxz a]
  obtain ⟨P, hP, hPc⟩ := exists_systemChange (T := T) hcomp
  have hchart : ∀ a, EqOn ((T.map P hP).chart a) (T.chart a ∘ (p a).symm) closedTetrahedron :=
    fun a q hq' => (chart_map T P hP a q).trans (hPc a q hq')
  have hmaps : ∀ a, MapsTo (p a).symm closedTetrahedron closedTetrahedron := fun a q hq' =>
    (hcomp.mem a q).2 hq'
  have hmaps' : ∀ a q, q ∈ closedTetrahedron → p a q ∈ closedTetrahedron := fun a q hq' => by
    refine (hcomp.mem a _).1 ?_
    show (p a).symm (p a q) ∈ _
    rwa [Diffeomorph.symm_apply_apply]
  have hopen : ∀ a, ∀ q ∈ openTetrahedron, p a q ∈ openTetrahedron := fun a q hq' i => by
    have hc := hmaps' a q ⟨fun i => (hq' i).le, sum_bary q⟩
    refine lt_of_le_of_ne (hc.1 i) fun h0 => ?_
    by_cases hs : p a q ∈ openStar
    · have := (hcomp.face a i _ hs).2 h0.symm
      change bary ((p a).symm (p a q)) i = 0 at this
      rw [Diffeomorph.symm_apply_apply] at this
      exact (hq' i).ne' this
    · have := hcomp.edge a _ hc hs
      change (p a).symm (p a q) = p a q at this
      rw [Diffeomorph.symm_apply_apply] at this
      exact (hq' i).ne' (this ▸ h0.symm)
  have hsd' : ∀ a, ContDiff ℝ ∞ (p a).symm := fun a => (p a).symm.contMDiff.contDiff
  refine ⟨P, hP, fun a l => p a.1 (z a l), fun a l => fderiv ℝ (p a.1) (z a l) (n a l),
    fun w hw => ?_, fun a => ?_, fun a q hq' => ?_, fun k => ?_, ?_, fun a => ?_⟩
  · obtain ⟨b, y, rfl⟩ := T.cell_surjective w
    have e : bary (∑ i, y i • vertex i) = ⇑y := bary_combination _ y.2.2
    have hm : (∑ i, y i • vertex i) ∈ closedTetrahedron := by
      show bary _ ∈ stdSimplex ℝ (Fin 4)
      rw [e]
      exact y.2
    have hy : T.chart b (∑ i, y i • vertex i) = T.cell b y :=
      (T.chart_of_mem hm).trans (congrArg (T.cell b) (Subtype.ext e))
    rw [← hy] at hw ⊢
    rw [hPc b _ hm]
    congr 1
    by_cases hs : (∑ i, y i • vertex i) ∈ openStar
    · obtain ⟨j, hj, hj'⟩ := (T.chart_mem_iff hs).1 hw
      have h0 : x (b, j) = 0 := by
        show (((faceDiffeo j).symm (z (b, j) (v (b, j)))).1,
          ((faceDiffeo j).symm (z (b, j) (v (b, j)))).2.1) = 0
        rw [hfree (b, j) hj', Diffeomorph.symm_apply_apply]
        rfl
      show (p b).symm _ = _
      conv_lhs => rw [← hfix0 (b, j) h0 _ hj, Diffeomorph.symm_apply_apply]
    · exact hcomp.edge b _ hm hs
  · exact ((hC1 a).comp (((hsd' a).of_le (by simp)).contMDiff.contMDiffOn) (hmaps a)).congr
      (hchart a)
  · exact bijective_mfderivWithin_push (hC1 a) (hbij a) (hmaps a) (hchart a) hq'
  · -- at the start of a trace nothing is moved
    have htr := hT.isLegTrace (k, 0)
    have hz0 : ∀ᶠ y in 𝓝 (z (k, 0) 0), p k y = y :=
      ((hform (k, 0)).2.2 _ (mem_image_of_mem _ (h0I (k, 0)))).2.2.resolve_right fun h' =>
        lt_irrefl _ (h' _ htr.start)
    have hzo := htr.mem 0 ⟨le_rfl, htr.pos⟩
    refine ⟨_, hzo, ?_⟩
    filter_upwards [hz0, isOpen_openTetrahedron.mem_nhds hzo] with y hy hyo
    rw [hchart k ⟨fun i => (hyo i).le, sum_bary y⟩, Function.comp_apply]
    conv_lhs => rw [← hy, Diffeomorph.symm_apply_apply]
  · exact hT.push hC1 hend hmaps' hopen hchart hKfix fun a => ⟨(hform a).1, (hform a).2.2⟩
  · obtain ⟨-, hφ1, hZ⟩ := hform a
    show p a.1 (z a (v a)) = _
    rw [(hZ _ ⟨_, hvI a, rfl⟩).2.1.self_of_nhds, (hT.isLegTrace a).finish, hφ1.self_of_nhds,
      one_smul, hxz a, faceDiffeo_eq_add]
    abel

end FieldTheoryResults.Orbifold.Rigidity

end
