import Canon.Bridge.Proofs.Slope.CableSurface.Components
import Canon.Bridge.Proofs.Slope.CableSurface.Copies
import Canon.Bridge.Proofs.Slope.CableSurface.Euler
import Canon.Bridge.Proofs.Slope.CableSurface.Injective
import Canon.Bridge.Proofs.Slope.CableSurface.Straighten
import Canon.Bridge.Proofs.Slope.CableSurface.Trace

/-!
# Surfaces in the exterior of a cable

A two-sided injective surface of slope `r` in the exterior of a knotted companion, with
`p ≠ q r`, gives one of slope `q ^ 2 r` in the exterior of the `(p, q)`-cable: `2 q` parallel
copies continued by a pair of levels. Its ratio is `q x - (q - 1) |p - q r|` for the ratio `x` of
the surface, and it has no sphere components when the surface has none.

## Main results

* `Canon.CableSurface.exists_cableSurface`
-/

noncomputable section

open Set Topology
open scoped Real
open Canon.TorusExamples (expPair continuous_expPair)
open Canon.ConnectedSumSurface Canon.ConnectedSumSurface.LineSurface

namespace Canon.CableSurface

/-- A connected set that is homeomorphic to the sphere has no boundary. -/
theorem manifoldBoundary_eq_empty_of_homeomorph_sphere {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : manifoldBoundary 2 X = ∅ := by
  have h : manifoldBoundary 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = ∅ :=
    manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace
  rw [← image_manifoldBoundary e.symm, h, image_empty]

/-- Components of a product with a discrete space are components of the factor. -/
theorem nonempty_homeomorph_component_prod {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology B] (z : A × B) :
    Nonempty (connectedComponent z ≃ₜ connectedComponent z.1) := by
  have h : connectedComponent z = (fun a => (a, z.2)) '' connectedComponent z.1 := by
    rw [connectedComponent_prod, connectedComponent_eq_singleton z.2, prod_singleton]
  exact ⟨(Homeomorph.setCongr h).trans ((isEmbedding_prodMkLeft z.2).homeomorphImage _).symm⟩

/-- A homeomorphism carries components to components. -/
theorem nonempty_homeomorph_component {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (a : A) : Nonempty (connectedComponent a ≃ₜ connectedComponent (e a)) := by
  refine ⟨(e.image _).trans (Homeomorph.setCongr ?_)⟩
  rw [← connectedComponentIn_univ, e.image_connectedComponentIn (mem_univ a), image_univ,
    e.surjective.range_eq, connectedComponentIn_univ]

variable {τ₀ τ : SolidTorus → SphereThree} {f : Circle × ℂ → SphereThree}
  (hf : IsOpenEmbedding f) (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2)) {p : ℤ} {q : ℕ}
  (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ))

/-- An injective surface of slope `r ≠ p / q` of a knotted companion gives an injective surface of
slope `q ^ 2 r` and ratio `q x - (q - 1) |p - q r|` in the exterior of the cable. -/
theorem exists_cableSurface (h₀ : IsTube τ₀) (hτ : IsTube τ)
    (ho₀ : IsOrientationPreservingTube τ₀) (ho : IsOrientationPreservingTube τ)
    (hn₀ : IsSeifertFramed τ₀) (hn : IsSeifertFramed τ) (hK : tubeCore τ = tubeCore τ₀)
    (hT : IsPi1Injective (range (hτ.isTubeFamily.boundaryTorus ())))
    {S : Set (knotExterior τ₀)} {r : ℚ} (hS : IsProperlyEmbeddedSurface S) (h2 : IsTwoSided S)
    (hinj : IsPi1Injective S) (hb : IsBoundaryPi1Injective S)
    (hne : (h₀.isTubeFamily.boundaryTorus () ⁻¹' S).Nonempty)
    (hrep : ∀ x ∈ h₀.isTubeFamily.boundaryTorus () ⁻¹' S,
      (Slope.ofRat (r : OnePoint ℚ)).IsRepresentedBy
        (connectedComponentIn (h₀.isTubeFamily.boundaryTorus () ⁻¹' S) x))
    (hsph : ∀ y : S, IsEmpty
      (connectedComponent y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {χ : ℤ} (hχ : HasEulerChar S χ) (hr : (p : ℚ) ≠ q * r) :
    ∃ F : Set (knotExterior (cableTube τ p q (one_le_two.trans hq))),
      IsProperlyEmbeddedSurface F ∧ IsPi1Injective F ∧ IsBoundaryPi1Injective F ∧
      (∀ x ∈ F, ∃ e : OpenPartialHomeomorph
        (knotExterior (cableTube τ p q (one_le_two.trans hq))) (EuclideanHalfSpace 3),
        x ∈ e.source ∧ ∀ w ∈ e.source, w ∈ F ↔ (e w).1 2 = 0) ∧
      ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () ⁻¹'
        F).Nonempty ∧
      (∀ x ∈
          (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () ⁻¹' F,
        (Slope.ofRat (((q : ℚ) ^ 2 * r : ℚ) : OnePoint ℚ)).IsRepresentedBy
          (connectedComponentIn
            ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () ⁻¹'
              F) x)) ∧
      (∀ y : F, IsEmpty
        (connectedComponent y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      ∃ χ' : ℤ, HasEulerChar F χ' ∧
        (χ' : ℚ) / ((numBoundaryCircles (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq) F : ℚ) *
            ((q : ℚ) ^ 2 * r).den) =
          q * ((χ : ℚ) / ((numBoundaryCircles h₀ S : ℚ) * r.den)) -
            (q - 1) * |(p : ℚ) - q * r| := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  set n := r.den * numBoundaryCircles h₀ S with hndef
  let β : C(ℝ, ℝ) := ⟨fun u => r * u - π / ((n : ℝ) * (2 * q : ℕ)), by fun_prop⟩
  obtain ⟨n', hn0, hn', hline₀⟩ := exists_lineSurface h₀ hτ ho₀ ho hn₀ hn hK hS h2 hinj hb hne
    hrep β fun u => by simp only [β, ContinuousMap.coe_mk]; ring
  obtain rfl : n' = n := hn'
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : Even (2 * q) := even_two_mul q
  have h8 : (0 : ℝ) < 1 / (8 * (2 * q : ℕ)) := by positivity
  obtain ⟨P₀, ht₀, hshape₀, hslope₀, hnum₀, hreach₀, hspeed₀, ⟨e₀⟩, hS₀, hinj₀, hb₀⟩ :=
    hline₀ (1 / 2 - 1 / (8 * (2 * q : ℕ))) (by
      have : 1 / (8 * ((2 * q : ℕ) : ℝ)) ≤ 1 / 8 := by
        gcongr
        push_cast
        linarith
      linarith) (by linarith)
  have hX : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hbd : manifoldBoundary 3 (knotExterior τ) = range P₀.torus :=
    (hτ.manifoldBoundary_knotExterior hX).trans (congrArg range (funext ht₀).symm)
  obtain ⟨κ₀, hκ₀, hκP⟩ := exists_productCopies P₀ hS₀ hbd (fun z hz => by
    rw [hnum₀]; exact hspeed₀ z hz) hinj₀ hb₀ hL (by omega) hreach₀
  set κ := min κ₀ (π / 2 / (q * n))
  have hκ : 0 < κ := lt_min hκ₀ (by positivity)
  have hκ' : q * n * κ ≤ π / 2 := by
    have := min_le_right κ₀ (π / 2 / (q * n))
    calc (q : ℝ) * n * κ ≤ q * n * (π / 2 / (q * n)) := by gcongr
      _ = π / 2 := by field_simp
  obtain ⟨P, hPt, -, hshape, hnum, hreach, hspeed, hP, ⟨e⟩, hinjP, hbP⟩ :=
    hκP κ ⟨hκ, min_le_left _ _⟩
  set c := r.num * numBoundaryCircles h₀ S with hcdef
  set k := p * n - q * c with hkdef
  have hrc : (r : ℚ) * n = c := by
    rw [hndef, hcdef]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hkQ : (k : ℚ) = n * ((p : ℚ) - q * r) := by
    rw [hkdef]
    push_cast
    rw [← hrc]
    ring
  have hk : k ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero, eq_comm, mul_eq_zero, sub_eq_zero] at hkQ
    exact hkQ.elim (fun h => hn0.ne' (by exact_mod_cast h)) hr
  have hkR : (k : ℝ) - p * n = -(q * n * r) := by
    have : ((k : ℚ) : ℝ) = ((n * ((p : ℚ) - q * r) : ℚ) : ℝ) := by rw [hkQ]
    push_cast at this
    linarith
  have hPts : ∀ z, P.torus z = hτ.isTubeFamily.boundaryTorus () z := fun z => by rw [hPt, ht₀]
  have hPshape : ∀ u, P.shape u = r * u := fun u => by
    rw [hshape, hshape₀, hnum₀]
    simp [β]
  have hPnum : (P.num : ℝ) = 2 * q * n := by
    rw [hnum, hnum₀]
    push_cast
    ring
  have hexp : Function.Surjective expPair := fun z =>
    ⟨((z.1 : ℂ).arg, (z.2 : ℂ).arg), Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)⟩
  have hout : ∀ w : ℝ × ℝ, outerValue p q k n (expPair w) =
      Circle.exp (q * n * (w.2 - r * w.1)) := fun w => by
    show Circle.exp w.1 ^ _ * Circle.exp w.2 ^ _ = _
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    congr 1
    push_cast
    linear_combination w.1 * hkR
  have hline : ∀ z, P.torus z ∈ P.carrier ↔ outerValue p q k n z ^ 2 = 1 := fun z => by
    obtain ⟨w, rfl⟩ := hexp z
    rw [P.mem_iff, hout, ← Circle.exp_natCast_mul, Circle.exp_eq_one]
    refine exists_congr fun j => ?_
    rw [hPshape, hPnum]
    push_cast
    field_simp
    constructor <;> intro h <;> linarith
  have hspeed' : ∀ z, P.torus z ∈ P.carrier →
      P.speed z = ((outerValue p q k n z : Circle) : ℂ).re * κ := fun z hz => by
    obtain ⟨w, rfl⟩ := hexp z
    obtain ⟨j, hj⟩ := (P.mem_iff w).1 hz
    rw [show w = P.linePoint j w.1 from Prod.ext rfl hj, hspeed, hout]
    simp only [LineSurface.linePoint, ContinuousMap.coe_mk, hPshape, hPnum, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re]
    rw [← Real.cos_int_mul_pi]
    congr 2
    field_simp
    ring
  set F := continued k n hf hfτ hq hpq P
  obtain ⟨hFp, -, hFflat⟩ :=
    isProperlyEmbeddedSurface_continued hf hfτ hq hpq P hτ hPts hline hκ hκ' hk hn0 hspeed'
      hreach hP
  have hFinj := isPi1Injective_continued hf hfτ hq hpq P hτ hPts hline hT hk hbP hP hFp.isSurface
    hinjP
  have hFb := isBoundaryPi1Injective_continued hf hfτ hq hpq P hτ hPts hline hT hk hbP hP
    hFp.isSurface hFp
  obtain ⟨hFne, hFrep, hFcirc⟩ := trace_continued hf hfτ hq hpq P hτ hPts hline (c := c) hn0
    (r := r) (by rw [eq_div_iff (by exact_mod_cast hn0.ne'), hrc]) hkdef
  refine ⟨F, hFp, hFinj, hFb, hFflat, hFne, hFrep, fun y => ⟨fun g => ?_⟩, _,
    hasEulerChar_continued hf hfτ hq hpq P hτ hPts hline hk hn0
      (hasEulerChar_productCopies (hχ.of_homeomorph e₀) e), ?_⟩
  · have hι := isEmbedding_fromCompanion (τ := τ) (p := p) hq1
    have hι₂ := isEmbedding_fromSpace hf hfτ hq1 hpq
    by_cases hmeet : ∃ v ∈ levelPair p q k n, ∃ hv : fromSpace hf hfτ hq1 hpq v ∈ F,
        (⟨_, hv⟩ : F) ∈ connectedComponent y
    · obtain ⟨v, hv, hvF, hvy⟩ := hmeet
      obtain ⟨v', hv', x, hx⟩ :=
        exists_innerTorus_mem_connectedComponent hq1 hpq hk (⟨v, hv⟩ : levelPair p q k n)
      let ι : levelPair p q k n → F := fun u =>
        ⟨fromSpace hf hfτ hq1 hpq u.1, Or.inr ⟨_, u.2, rfl⟩⟩
      have hι' : Continuous ι := (hι₂.continuous.comp continuous_subtype_val).subtype_mk _
      have hu : ι v' ∈ connectedComponent y := by
        rw [connectedComponent_eq hvy]
        exact (isPreconnected_connectedComponent.image ι hι'.continuousOn
          ).subset_connectedComponent ⟨_, mem_connectedComponent, rfl⟩ ⟨_, hv', rfl⟩
      have hub : ι v' ∈ manifoldBoundary 2 F := by
        have : ((ι v' : F) : knotExterior (cableTube τ p q hq1)) ∈
            Subtype.val '' manifoldBoundary 2 F := by
          rw [hFp.boundary_eq]
          refine ⟨(ι v').2, ?_⟩
          rw [(isTube_cableTube hq1 hf hfτ hpq).manifoldBoundary_knotExterior hX]
          exact ⟨x, (boundaryTorus_eq_fromSpace hf hfτ hq hpq x).trans (congrArg _ hx)⟩
        obtain ⟨_, h, e'⟩ := this
        exact Subtype.ext e' ▸ h
      have := hFp.isSurface.locallyPathConnectedSpace
      have hopen : IsOpenEmbedding (Subtype.val : connectedComponent y → F) :=
        isOpen_connectedComponent.isOpenEmbedding_subtypeVal
      have hC : (⟨ι v', hu⟩ : connectedComponent y) ∈ manifoldBoundary 2 (connectedComponent y) :=
        (mem_manifoldBoundary_iff_of_isOpenEmbedding hopen _).1 hub
      exact (manifoldBoundary_eq_empty_of_homeomorph_sphere g).le hC
    · obtain ⟨_, (⟨x, hx, rfl⟩ | ⟨v, hv, rfl⟩)⟩ := y
      swap
      · exact hmeet ⟨v, hv, _, mem_connectedComponent⟩
      let ι : P.carrier → F := fun u => ⟨fromCompanion hq1 u.1, Or.inl ⟨_, u.2, rfl⟩⟩
      have hιe : IsEmbedding ι := IsEmbedding.subtypeVal.of_comp_iff.1
        (hι.comp IsEmbedding.subtypeVal)
      have hrange : connectedComponent (ι ⟨x, hx⟩) ⊆ range ι := fun u hu => by
        rcases u.2 with ⟨u', hu', e'⟩ | ⟨v, hv, e'⟩
        · exact ⟨⟨u', hu'⟩, Subtype.ext e'⟩
        · exact absurd ⟨v, hv, e' ▸ u.2, by simpa [e'] using hu⟩ hmeet
      have himage : ι '' connectedComponent (⟨x, hx⟩ : P.carrier) =
          connectedComponent (ι ⟨x, hx⟩) := by
        refine Subset.antisymm ((isPreconnected_connectedComponent.image _
          hιe.continuous.continuousOn).subset_connectedComponent
            ⟨_, mem_connectedComponent, rfl⟩) ?_
        conv_lhs => rw [← image_preimage_eq_of_subset hrange]
        refine image_mono (IsPreconnected.subset_connectedComponent ?_ mem_connectedComponent)
        rw [← hιe.isInducing.isPreconnected_image, image_preimage_eq_of_subset hrange]
        exact isPreconnected_connectedComponent
      have : Finite (copyLevels (2 * q)) := (finite_copyLevels _).to_subtype
      obtain ⟨g₁⟩ := nonempty_homeomorph_component e.symm (⟨x, hx⟩ : P.carrier)
      obtain ⟨g₂⟩ := nonempty_homeomorph_component_prod (e.symm (⟨x, hx⟩ : P.carrier))
      obtain ⟨g₃⟩ := nonempty_homeomorph_component e₀.symm (e.symm (⟨x, hx⟩ : P.carrier)).1
      exact (hsph _).false (g₃.symm.trans (g₂.symm.trans (g₁.symm.trans
        ((hιe.homeomorphImage _).trans ((Homeomorph.setCongr himage).trans g)))))
  · have hn0' : (n : ℚ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [show ((numBoundaryCircles (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq)
        (continued k n hf hfτ hq hpq P) : ℚ) * ((q : ℚ) ^ 2 * r).den) = 2 * n by
          exact_mod_cast hFcirc,
      show (numBoundaryCircles h₀ S : ℚ) * r.den = n by rw [hndef]; push_cast; ring]
    push_cast
    rw [hkQ, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2),
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
    field_simp
    ring

end Canon.CableSurface

end
