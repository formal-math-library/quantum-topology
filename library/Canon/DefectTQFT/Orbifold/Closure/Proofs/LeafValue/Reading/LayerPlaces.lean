/-
The places of the legs and coupons of the layers in a reading.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Reading.LayerMembers

/-!
# The layers in a reading

A reading of the band that holds every member of the separated collar above one half holds the
places of the legs there, and with them their velocities with all scalings.

## Main results

* `FurtherProofs.Orbifold.LayerSeparation.exists_layerSquares`: the squares of the coupons of
  the layers in a lens, apart from each other.
* `FurtherProofs.Orbifold.LayerSeparation.legPlace_mem`: the places of the legs.
* `FurtherProofs.Orbifold.LayerSeparation.legShown`, `sewShown`: legs and crossings shown with
  all scalings.
-/

open Set Filter Function Topology RibbonGraphB Manifold CategoryTheory MonoidalCategory DGGPR
open DefectTQFT FieldTheoryResults.Orbifold
open Canon.HandlebodyProfile (edge)
open scoped Manifold ContDiff Topology

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

namespace LayerSeparation

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ} {P : LayerPosition A N Ks ε η r₀}
  (S : LayerSeparation P d w₁ w₂ σ)

/-- **The squares of the coupons of the layers in a lens**, descending in time and apart. -/
theorem exists_layerSquares (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    (hflat : ∀ (x : RegionIndex g) (p : ℝ × ℝ × ℝ) (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)),
      (layerScreen (regionAbove x) p).1 = 0 → |(layerScreen (regionAbove x) p).2.1| ≤ 1 / 20 →
        ∀ᶠ u in 𝓝 (referenceTriangle g N x
          (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge)
    {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl) {t m : ℝ} (ht : t < m) :
    ∃ f : RegionIndex g × Bool → ℝ × ℝ → ℝ × ℝ × ℝ,
      (∀ i, ContDiff ℝ ∞ (f i)) ∧
      (∀ i, ∀ q ∈ unitSquare, f i q = lensPlace (referenceChart g N) t m
          (bandMap hc (S.map ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK i.1 i.2) q))).1 ∧
        f i q ∈ lensPlace (referenceChart g N) t m '' openRounded g ∧
        Function.Injective (fderiv ℝ (f i) q) ∧ (fderiv ℝ (f i) q (0, 1)).2.2 < 0) ∧
      ∀ i i', range (unitSquare.domRestrict (f i)) = range (unitSquare.domRestrict (f i')) →
        i = i' := by
  choose f hfC hfq using fun i : RegionIndex g × Bool =>
    S.exists_descending_layerSquare hN hflat hc ht i.1 i.2
  refine ⟨f, hfC, hfq, fun i i' hr => ?_⟩
  have h0 : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ unitSquare := by
    constructor <;> exact ⟨by norm_num, by norm_num⟩
  obtain ⟨⟨p, hp⟩, hpe⟩ := hr.subset (mem_range_self ⟨_, h0⟩)
  change f i' p = f i (1 / 2, 1 / 2) at hpe
  rw [(hfq i' p hp).1, (hfq i _ h0).1] at hpe
  set T := doubleCollar hδ hK
  have hin : ∀ (s : Fin T.card) (p' : ℝ × ℝ), p' ∈ unitSquare →
      (bandMap hc (S.map (T.plaque s p'))).1 ∈ openRounded g := fun s p' hp' => by
    by_contra hn
    have h1 := (bandMap_notMem_openRounded_iff hc _).1 hn
    set z := S.map (T.plaque s p')
    have hz : cylinderLevel (atomSurface g).surface
        (BordismB.cylinderDiffeomorph (atomSurface g).surface z) = z :=
      (BordismB.cylinderDiffeomorph (atomSurface g).surface).injective
        (SurfacePattern.cylinderDiffeomorph_level (S := (atomSurface g).surface) _)
    have hbd : z ∈ S.map ''
        (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier := by
      rw [S.map_boundary, ← hz]
      exact (cylinderLevel_mem_boundary_iff _ _).2 (.inr h1)
    obtain ⟨w, hw, ew⟩ := hbd
    rw [S.map.injective ew] at hw
    exact disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary
      (T.plaque_mem_interior s hp') hw
  have heq := S.map.injective (injective_bandMap hc (Subtype.ext
    (hK.injOn_lensPlace ht (hin _ p hp) (hin _ _ h0) hpe)))
  have hq := T.plaque_coord_mem (layerTetrahedron hδ hK i.1 i.2) h0
  have hmem := mem_of_chart_mem_cellPart (T := T)
    (s := {layerTetrahedron hδ hK i'.1 i'.2}) (t := layerTetrahedron hδ hK i.1 i.2)
    (DualModel.square_mem_openTetrahedron hq)
    (show T.plaque (layerTetrahedron hδ hK i.1 i.2) (1 / 2, 1 / 2) ∈ _ from
      heq ▸ chart_mem_cellPart _ (mem_singleton _) _)
  exact injective_layerTetrahedron hδ hK (mem_singleton_iff.1 hmem :)

variable {k : Type w} [Field k] {Cat : Type u} [Category.{v} Cat] [Preadditive Cat] [Linear k Cat]
  [MonoidalCategory Cat] [BraidedCategory Cat] [RightRigidCategory Cat]
  [MonoidalPreadditive Cat] [MonoidalLinear k Cat] {θ : 𝟭 Cat ≅ 𝟭 Cat}
  {D : SpecialOrbifoldDatum k θ} {v : Fin A.system.card → Fin 4 → Fin 4 → ℕ}

/-- The first leg at a common face leaves it, or its mate does. -/
theorem exists_outgoing {a b : Fin (doubleCollar hδ hK).card × Fin 4}
    (h : (doubleCollar hδ hK).mate a = some b) :
    ∃ a' b', (doubleCollar hδ hK).mate a' = some b' ∧
      (doubleCollar hδ hK).outgoing a' = true ∧ P.legPlace a' 1 = P.legPlace a 1 := by
  cases ho : (doubleCollar hδ hK).outgoing a
  · refine ⟨b, a, (doubleCollar hδ hK).mate_symm a b h, ?_, ?_⟩
    · simpa [ho] using (doubleCollar hδ hK).outgoing_mate h
    · rw [P.legPlace_mate h 1]
      norm_num
  · exact ⟨a, b, h, ho, rfl⟩

/-- **The places of the legs from one half on** are in every set that holds the members there. -/
theorem legPlace_mem {W : Set (BordismB.cylinder (atomSurface g).surface).carrier}
    (hW : ∀ s ∈ (datumData D ((doubleCollar hδ hK).map S.map S.map_boundary) v).innerFigure.1,
      1 / 2 ≤ ((BordismB.cylinderDiffeomorph (atomSurface g).surface s.1).1 : ℝ) →
      ((BordismB.cylinderDiffeomorph (atomSurface g).surface s.1).1 : ℝ) < 1 → s.1 ∈ W)
    (a : Fin (doubleCollar hδ hK).card × Fin 4) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h₁ : 1 / 2 ≤ S.legHeight a u) (h₂ : S.legHeight a u < 1) :
    S.move (P.legPlace a u) ∈ W := by
  rcases hu.2.lt_or_eq with hu' | rfl
  · have hm := S.legMember_mem D v a ⟨hu.1, hu'⟩ one_pos one_pos 0
    rw [S.move_legPlace a hu'.le]
    simp only [LayerSeparation.legHeight, S.move_legPlace a hu'.le] at h₁ h₂
    exact hW _ hm h₁ h₂
  rcases hm : (doubleCollar hδ hK).mate a with _ | b
  · exfalso
    have hbd := S.legPlace_one_free hm
    rw [show S.move (P.legPlace a 1) = cylinderLevel (atomSurface g).surface
      (BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move (P.legPlace a 1))) from
      (BordismB.cylinderDiffeomorph (atomSurface g).surface).injective
        (SurfacePattern.cylinderDiffeomorph_level (S := (atomSurface g).surface) _).symm,
      cylinderLevel_mem_boundary_iff] at hbd
    simp only [LayerSeparation.legHeight] at h₁ h₂
    rcases hbd with h | h <;> linarith
  obtain ⟨a', b', h, ho, e⟩ := exists_outgoing (P := P) hm
  have e1 : S.move (P.legPlace a 1) =
      ((doubleCollar hδ hK).map S.map S.map_boundary).sew a' b' 0 := by
    rw [← e, S.move_legPlace_sew h (by norm_num) (by norm_num), sub_self, mul_zero]
    rfl
  simp only [LayerSeparation.legHeight, e1] at h₁ h₂
  rw [e1]
  exact hW _ (S.sewMember_mem D v h ho one_pos one_pos 0) h₁ h₂

variable {place : (BordismB.cylinder (atomSurface g).surface).carrier → ℝ × ℝ × ℝ}
  {F₁ : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × Cat)}
  (hshow : ∀ (F : ℝ × ℝ × ℝ → (BordismB.cylinder (atomSurface g).surface).carrier)
    (x v₁ v₂ : ℝ × ℝ × ℝ), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F x →
    1 / 2 ≤ ((BordismB.cylinderDiffeomorph (atomSurface g).surface (F x)).1 : ℝ) →
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface (F x)).1 : ℝ) < 1 →
    (⟨F x, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F x v₁,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F x v₂, D.T⟩ :
      Σ x : (BordismB.cylinder (atomSurface g).surface).carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × Cat) ∈
      (datumData D ((doubleCollar hδ hK).map S.map S.map_boundary) v).innerFigure.1 →
    DifferentiableAt ℝ (fun y => place (F y)) x ∧
    (place (F x), fderiv ℝ (fun y => place (F y)) x v₁, fderiv ℝ (fun y => place (F y)) x v₂,
      D.T) ∈ F₁)
include hshow

/-- **A leg is shown with all scalings.** -/
theorem legShown (a : Fin (doubleCollar hδ hK).card × Fin 4) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (h₁ : 1 / 2 ≤ S.legHeight a u) (h₂ : S.legHeight a u < 1) (α β m : ℝ) (hα : 0 < α)
    (hβ : 0 < β) :
    (place (S.move (P.legPlace a u)),
      (α * outward ((doubleCollar hδ hK).positive a.1 == DualModel.isUpper a.2)) •
        deriv (fun t => place (S.move (P.legPlace a t))) u,
      β • fderiv ℝ (fun p => place (S.move (P.map ((doubleCollar hδ hK).chart a.1 p))))
        (DualModel.leg a.2 u) (DualModel.legFraming a.2 u) +
        m • deriv (fun t => place (S.move (P.legPlace a t))) u, D.T) ∈ F₁ := by
  set F := ((doubleCollar hδ hK).map S.map S.map_boundary).chart a.1 with hF
  have hpl : S.move (P.legPlace a u) = F (DualModel.leg a.2 u) := S.move_legPlace a hu.2.le
  have hFd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F (DualModel.leg a.2 u) :=
    (S.regular.chart_regular a.1 _
      (.inr (mem_iUnion.2 ⟨a.2, mem_image_of_mem _ hu⟩))).1.contMDiffAt.mdifferentiableAt (by simp)
  simp only [LayerSeparation.legHeight, hpl] at h₁ h₂
  obtain ⟨hdiff, hmem⟩ := hshow F _ _ _ hFd h₁ h₂ (S.legMember_mem D v a hu hα hβ m)
  have hder : deriv (fun t => place (S.move (P.legPlace a t))) u =
      fderiv ℝ (fun y => place (F y)) (DualModel.leg a.2 u) (deriv (DualModel.leg a.2) u) := by
    have h := hdiff.hasFDerivAt.comp_hasDerivAt u
      ((DualModel.contDiff_leg a.2).differentiable (by simp) u).hasDerivAt
    refine (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Iio_mem_nhds hu.2] with t ht
    exact congrArg place (S.move_legPlace a ht.le)
  have hFfun : (fun p => place (S.move (P.map ((doubleCollar hδ hK).chart a.1 p)))) =
      fun y => place (F y) := by
    rw [hF, S.chart_separated]
  rw [map_smul, map_add, map_smul, map_smul] at hmem
  rw [hder, hFfun, hpl]
  exact hmem

/-- **A crossing is shown with all scalings.** -/
theorem sewShown {a b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hab : (doubleCollar hδ hK).mate a = some b) (ho : (doubleCollar hδ hK).outgoing a = true)
    (h₁ : 1 / 2 ≤ S.legHeight a 1) (h₂ : S.legHeight a 1 < 1) (α β m : ℝ) (hα : 0 < α)
    (hβ : 0 < β) :
    (place (S.move (P.legPlace a 1)),
      α • deriv (fun t => place (S.move (P.legPlace a t))) 1,
      β • fderiv ℝ (fun y => place (S.move (P.map ((doubleCollar hδ hK).sew a b y))))
        0 (1, 0, 0) + m • deriv (fun t => place (S.move (P.legPlace a t))) 1, D.T) ∈ F₁ := by
  set F := ((doubleCollar hδ hK).map S.map S.map_boundary).sew a b with hF
  have hpl : S.move (P.legPlace a 1) = F 0 := by
    rw [S.move_legPlace_sew hab (by norm_num) (by norm_num), sub_self, mul_zero]
    rfl
  have hFd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F 0 :=
    (S.regular.sew_regular a b hab).contMDiffAt.mdifferentiableAt (by simp)
  simp only [LayerSeparation.legHeight, hpl] at h₁ h₂
  obtain ⟨hdiff, hmem⟩ := hshow F _ _ _ hFd h₁ h₂
    (S.sewMember_mem D v hab ho (mul_pos hα (show (0 : ℝ) < 17 / 20 by norm_num)) hβ
      (m * (17 / 20)))
  have hder : deriv (fun t => place (S.move (P.legPlace a t))) 1 =
      (17 / 20 : ℝ) • fderiv ℝ (fun y => place (F y)) 0 (0, 0, 1) := by
    have hline : HasDerivAt (fun t : ℝ => ((((0 : ℝ), (0 : ℝ), 17 / 20 * (t - 1))) : ℝ × ℝ × ℝ))
        ((17 / 20 : ℝ) • ((0, 0, 1) : ℝ × ℝ × ℝ)) 1 := by
      simpa using (hasDerivAt_const (1 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_const _ (0 : ℝ)).prodMk
        (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (17 / 20 : ℝ)))
    have h0 : (((0 : ℝ), (0 : ℝ), 17 / 20 * ((1 : ℝ) - 1)) : ℝ × ℝ × ℝ) = 0 := by simp
    have h := (h0.symm ▸ hdiff.hasFDerivAt : HasFDerivAt (fun y => place (F y))
      (fderiv ℝ (fun y => place (F y)) 0) (0, 0, 17 / 20 * ((1 : ℝ) - 1))).comp_hasDerivAt
        (1 : ℝ) hline
    rw [map_smul] at h
    refine (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioo_mem_nhds (show (4 / 5 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 6 / 5 by norm_num)] with t ht
    exact congrArg place (S.move_legPlace_sew hab ht.1.le ht.2.le)
  have hFfun : (fun y => place (S.move (P.map ((doubleCollar hδ hK).sew a b y)))) =
      fun y => place (F y) := by
    rw [hF, S.sew_separated]
  rw [map_smul, map_add, map_smul, map_smul] at hmem
  rw [hder, hFfun, hpl, smul_smul, smul_smul]
  exact hmem

end LayerSeparation

end FurtherProofs.Orbifold

end
