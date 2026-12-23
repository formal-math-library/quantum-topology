/-
The points and the orientation of parametrised walls.
-/
import Canon.DefectTQFT.RTDefect.Clauses
import Canon.Lemmas.DefectTQFT.RTDefect.SphereWallParametrisation
import Canon.Lemmas.FurtherTheory.RTDefect.BarycentricChange
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace

/-!
# Parametrised walls

* `Checks.WallPoints.range_eq_of_isWallParametrisation`: the middle of a parametrisation of walls
  is the union of the walls.
* `Checks.WallPoints.not_isWallParametrisation_opposite`: the sphere with the other orientation
  does not parametrise the spherical wall.
-/

open Set AbstractSimplicialComplex
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect FieldTheoryResults.RTDefect
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsWallParametrisation)

noncomputable section

universe u

namespace Checks.WallPoints

variable {D : DefectData.{u} 3} {S T : DefectSurface D} {M : DefectCobordism S T}
  {F : BordismB.ClosedOrientedManifold 2} {Φ : F.carrier × ℝ → M.toBordismB.carrier}

open Classical in
/-- The middle of a parametrisation of walls is the union of the walls. -/
theorem range_eq_of_isWallParametrisation (h : IsWallParametrisation M F Φ) :
    range (fun p => Φ (p, 0)) =
      bordismSpace M '' {q | ∃ x, M.shape.complex.labelAt q = some ⟨2, x⟩} := by
  obtain ⟨-, T₀, w, -, hw, hfaces, hcover, hmap, -⟩ := h
  have hu : Function.Injective fun a => M.vertex (w a) := M.isRealisation.2.1.comp hw
  -- a point `q` of the complex and a point `y` of the surface with the same weights agree
  have key : ∀ (q : M.shape.complex.Space) (y : ↥(⋃ s ∈ T₀.faces, closedFace s)),
      (∀ a, q.1 (M.vertex (w a)) = (y : Fin T₀.numVertices → ℝ) a) →
        bordismSpace M q = Φ (T₀.toHomeomorph y, 0) := fun q y hqy =>
    (hmap y (readCoords M.isRealisation q) hqy).symm
  refine Subset.antisymm ?_ ?_
  · rintro - ⟨p, rfl⟩
    obtain ⟨y, rfl⟩ := T₀.toHomeomorph.surjective p
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    set t := s.filter fun a => (y : Fin T₀.numVertices → ℝ) a ≠ 0
    have hy0 : ∀ a ∉ t, (y : Fin T₀.numVertices → ℝ) a = 0 := fun a ha => by
      by_contra h0
      exact ha (Finset.mem_filter.2 ⟨by_contra fun h' => h0 (hys.2 a h'), h0⟩)
    have hsum : ∑ a ∈ t, (y : Fin T₀.numVertices → ℝ) a = 1 :=
      (Finset.sum_subset (Finset.subset_univ t) fun a _ ha => hy0 a ha).trans hys.1.2
    have hne : t.Nonempty := Finset.nonempty_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    obtain ⟨x, hx⟩ := ((hfaces t).1 (T₀.down_closed s hs _ (Finset.filter_subset _ _) hne)).2
    let g : ℕ → ℝ := fun v =>
      ∑ a ∈ t, if M.vertex (w a) = v then (y : Fin T₀.numVertices → ℝ) a else 0
    have hg : ∀ a, g (M.vertex (w a)) = (y : Fin T₀.numVertices → ℝ) a := fun a => by
      simp only [g, hu.eq_iff (a := _) (b := a), Finset.sum_ite_eq']
      split_ifs with ha
      exacts [rfl, (hy0 a ha).symm]
    have hg0 : ∀ v ∉ t.image fun a => M.vertex (w a), g v = 0 := fun v hv =>
      Finset.sum_eq_zero fun a ha => if_neg fun e => hv (Finset.mem_image.2 ⟨a, ha, e⟩)
    let q : M.shape.complex.Space := ⟨g, mem_points_of_mem_faces (mem_faces.2 (by rw [hx]; rfl))
      (fun v => Finset.sum_nonneg fun a _ => by split_ifs; exacts [hys.1.1 a, le_rfl]) hg0
      (by rw [Finset.sum_image fun _ _ _ _ e => hu e, ← hsum]
          exact Finset.sum_congr rfl fun a _ => hg a)⟩
    refine ⟨q, ⟨x, ?_⟩, key q y hg⟩
    rw [labelAt, ← hx]
    congr 1
    ext v
    rw [← ne_zero_iff_mem_support]
    refine ⟨fun hv => by_contra fun h => hv (hg0 v h), fun hv => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    exact (hg a).trans_ne (Finset.mem_filter.1 ha).2
  · rintro - ⟨q, ⟨x, hq⟩, rfl⟩
    set t := Finset.univ.filter fun a => M.vertex (w a) ∈ M.shape.complex.support q.1
    have hts : t.image (fun a => M.vertex (w a)) = M.shape.complex.support q.1 := by
      ext p
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
        exact (Finset.mem_filter.1 ha).2
      · obtain ⟨a, rfl⟩ := hcover _ x hq (Finset.mem_coe.2 hp)
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ a, hp⟩)
    have h0 : ∀ a ∉ t, q.1 (M.vertex (w a)) = 0 := fun a ha => eq_zero_of_support_subset q
      subset_rfl fun h => ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩)
    have hne : t.Nonempty := Finset.image_nonempty.1 (hts ▸ nonempty_of_mem_faces q.2.2.2.1)
    exact ⟨_, (key q ⟨fun a => q.1 (M.vertex (w a)), mem_biUnion
      ((hfaces t).2 ⟨hne, x, hts.symm ▸ hq⟩) ⟨⟨fun a => q.2.1 _, by
        rw [← Finset.sum_subset (Finset.subset_univ t) fun a _ ha => h0 a ha,
          ← Finset.sum_image (f := q.1) fun _ _ _ _ e => hu e, hts]
        exact sum_eq_one _ q (Finset.filter_subset _ _) subset_rfl⟩, h0⟩⟩ fun _ => rfl).symm⟩

open BordismB Manifold in
/-- The 2-sphere with the other orientation. -/
def oppositeSphere : ClosedOrientedManifold 2 :=
  { ClosedOrientedManifold.sphere 2 with
    orientation := -(ClosedOrientedManifold.sphere 2).orientation }

/-- The thickening of the equator with its sides exchanged. -/
def oppositeThickening (p : oppositeSphere.carrier × ℝ) : (BordismB.sphere 2).carrier :=
  equatorThickening (p.1, -p.2)

open BordismB in
open scoped Manifold ContDiff in
/-- With its sides exchanged it thickens the sphere with the other orientation. -/
theorem isThickening_opposite :
    IsThickening (BordismB.sphere 2).orientation oppositeThickening := by
  have hneg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Neg.neg : ℝ → ℝ) := contDiff_neg.contMDiff
  have hr : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (Prod.map id Neg.neg :
      (ClosedOrientedManifold.sphere 2).carrier × ℝ → _ × ℝ) := contMDiff_id.prodMap hneg
  have key : ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
      ((-(ClosedOrientedManifold.sphere 2).orientation).prod
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation)).PreservesAt
        (BordismB.sphere 2).orientation (equatorThickening ∘ Prod.map id Neg.neg) (x, 0) := by
    intro x
    have h1 := contMDiff_equatorThickening.2 x
    have h2 := Manifold.Orientation.PreservesAt.prodMap (p := (x, (0 : ℝ)))
      ((-(ClosedOrientedManifold.sphere 2).orientation).preservesAt_id x)
      (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg 0)
        neg_one_lt_zero lineOrientation) mdifferentiableAt_id (hneg.mdifferentiableAt (by simp))
    rw [Manifold.Orientation.neg_prod_neg] at h2
    refine Manifold.Orientation.PreservesAt.comp ?_ h2
      (contMDiff_equatorThickening.1.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))
    rwa [Prod.map_apply, neg_zero]
  refine ⟨contMDiff_equatorThickening.1.comp hr, fun x y h => ?_, key⟩
  simp only [oppositeThickening, neg_zero] at h
  exact equatorThickening_injective h

/-- The orientation of a parametrised wall is that of its stratum: with the other one the sphere
does not parametrise the wall of the round sphere. -/
theorem not_isWallParametrisation_opposite {x : D.Label 2} {a b : D.Label 3}
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) (n : ℤ) :
    ¬ IsWallParametrisation (wallCobordism hx n) oppositeSphere oppositeThickening := by
  rintro ⟨-, T₀, w, -, hw, hfaces, hcover, hmap, hsign⟩
  have hlab : (wallCobordism hx n).shape.complex.label {0, 2, 4} = some ⟨2, x⟩ :=
    (label_wallBordism_eq_iff hx).2 ⟨by decide, rfl⟩
  have hv : ∀ j : Fin 3, ∃ a, (wallCobordism hx n).vertex (w a) = 2 * (j : ℕ) := fun j =>
    hcover _ x hlab (by fin_cases j <;> simp)
  choose c hc using hv
  have him : Finset.univ.image (fun j => (wallCobordism hx n).vertex (w (c j))) = {0, 2, 4} := by
    simp only [hc]
    decide
  have hmono : StrictMono fun j => (wallCobordism hx n).vertex (w (c j)) := fun i j hij => by
    simp only [hc]
    omega
  have hface : Finset.univ.image c ∈ T₀.faces := (hfaces _).2 ⟨⟨c 0, by simp⟩, x, by
    rw [Finset.image_image]
    exact him.symm ▸ hlab⟩
  have h1 := hsign c hmono hface
  have h2 := hasSimplexSign_equator hx n Fin.castSucc (by decide)
  rw [him] at h1
  rw [show Finset.univ.image (fun j : Fin 3 => 2 * (equatorVertex j.castSucc : ℕ)) = {0, 2, 4} by
    decide] at h2
  have h3 : HasSimplexSign (Manifold.sphereTriangulation 2) (-Manifold.sphereOrientation 2)
      Fin.castSucc ((wallCobordism hx n).shape.complex.orient {0, 2, 4}) := by
    refine FurtherTheory.RTDefect.hasSimplexSign_of_barycentric h1 (Fin.castSucc_injective 3)
      (show (Finset.univ.image (Fin.castSucc : Fin 3 → Fin 4)).Nonempty ∧ _ ≠ Finset.univ by
        decide) 1 (fun i j => ?_) (fun i => by simp [Matrix.one_apply])
      (fun b b' hm hm' hb => equatorThickening_injective ?_) ?_
    · rw [Matrix.one_apply]
      split_ifs <;> norm_num
    · obtain rfl : b' = b := stdSimplex.ext (funext fun j => by simpa [Matrix.one_apply] using hb j)
      have happ : ∀ {l m n : ℕ} (f : Fin l → Fin m) {g : Fin m → Fin n}, Function.Injective g →
          ∀ (y : stdSimplex ℝ (Fin l)) p,
            stdSimplex.map (g ∘ f) y (g p) = stdSimplex.map f y p := by
        intro l m n f g hg y p
        classical
        simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, hg.eq_iff]
      have hwc : w ∘ c = equatorVertex ∘ Fin.castSucc := funext fun j =>
        Fin.ext (Nat.eq_of_mul_eq_mul_left two_pos (hc j))
      have hz : ({0, 1, 2} : Finset (Fin 6)) ∈ SuspensionSphere.complex.faces := by
        simp only [SuspensionSphere.complex, Set.mem_ofPred_eq]
        decide
      refine (toHomeomorph_equator _ ⟨_, SuspensionSphere.complex.map_mem_realization
        (equatorVertex ∘ Fin.castSucc) hz (by decide) b'⟩ (happ _ (by decide) b')).trans ?_
      refine (hmap ⟨_, hm'⟩ _ fun a => ?_).symm.trans
        (congrArg (fun t : ℝ => equatorThickening (_, t)) neg_zero)
      exact (congrArg (fun f => (stdSimplex.map f b' : Fin 6 → ℝ) (w a)) hwc.symm).trans
        (happ c hw b' a)
    · rw [Matrix.det_one, mul_one, ← Int.cast_mul, Int.units_coe_mul_self]
      norm_num
  obtain ⟨-, _, G, hG, hGp⟩ := h2
  obtain ⟨-, _, G', hG', hGp'⟩ := h3
  obtain rfl : G = G' := funext fun t => (hG t).trans (hG' t).symm
  have ht : (WithLp.toLp 2 fun _ => 1 / 3 : EuclideanSpace ℝ (Fin 2)) ∈
      TriangulationB.openSimplex 2 :=
    ⟨fun i => by norm_num, by show ∑ _i : Fin 2, (1 / (3 : ℝ)) < 1; norm_num⟩
  split_ifs at hGp hGp' <;> exact (hGp ⟨_, ht⟩).not_neg (hGp' ⟨_, ht⟩)

end Checks.WallPoints

end
