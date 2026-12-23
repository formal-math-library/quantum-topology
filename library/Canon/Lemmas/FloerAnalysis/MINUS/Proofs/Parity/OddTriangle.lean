/-
An odd number of triangles of one exponent at a pushed triple.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.HS.NearbyFamilies
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SmallTriangleLimit
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.TriangleRegions
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.RegularInputs
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericPaths
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.PositiveDiscs
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm

/-!
# One exponent with an odd number of triangles

On a diagram whose three families are a pushed triple, the classes at the corners of the small
triangles with multiplicity zero off them have one domain, so they are the classes of one exponent
at the marked points.  The complex structure has one triangle in them, an immersed product of
index zero, so at regular paths near it some regular family has an odd number of triangles of that
exponent.

## Main results

* `FloerAnalysis.MinusParity.eq_of_zero_offTriangles`: the classes have one domain.
* `FloerAnalysis.MinusParity.triangleExponent_eq_iff`: they are the classes of one exponent.
* `FloerAnalysis.MinusParity.exists_odd_triangles`: the odd count.
-/

noncomputable section

open Set Function Filter Topology Metric Complex HeegaardFloer Manifold3
open scoped Manifold ContDiff Real ENNReal

namespace FloerAnalysis.MinusParity

variable {D : MultiDiagram 3} {θ : ℝ} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {g : Fin D.d → D.Surface → ℝ × ℝ}
  (h : IsPushedTriple θ (D.curve 0) (D.curve 1) (D.curve 2) G g)
  (hw : range D.w ⊆ offTriangles D θ G)
include h hw

/-- **One domain.**  Two classes between the same corners with multiplicity zero off the triangles
have the same multiplicities off the circles. -/
theorem eq_of_zero_offTriangles {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2}
    {ψ ψ' : D.TriClass x y v} (hψ : ∀ q ∈ offTriangles D θ G, IsTriangleMultiplicity q ψ 0)
    (hψ' : ∀ q ∈ offTriangles D θ G, IsTriangleMultiplicity q ψ' 0) {p : D.Surface}
    (hp : p ∉ ⋃ l, familySet D.curve l) {n n' : ℤ} (hn : IsTriangleMultiplicity p ψ n)
    (hn' : IsTriangleMultiplicity p ψ' n') : n = n' := by
  obtain ⟨N, hNc, halt, hN⟩ := D.exists_triangleDomain_of_class (by decide) (by decide)
    (by decide) ψ
  obtain ⟨N', hN'c, halt', hN'⟩ := D.exists_triangleDomain_of_class (by decide) (by decide)
    (by decide) ψ'
  have hzero : ∀ q ∈ offTriangles D θ G, N q - N' q = 0 := fun q hq => by
    rw [← (hN q hq.2 0).1 (hψ q hq), ← (hN' q hq.2 0).1 (hψ' q hq), sub_zero]
  have hper : D.IsMultiPeriodicDomain fun q => N q - N' q :=
    D.isMultiPeriodicDomain_of_alternating (hNc.sub hN'c) (fun m => hzero _ (hw (mem_range_self m)))
      fun a b q κ δ Ψ hab hd => by
        linear_combination mul_left_cancel₀ two_ne_zero ((halt a b q κ δ Ψ hab hd).trans
          (halt' a b q κ δ Ψ hab hd).symm)
  have := eq_zero_of_eq_zero_offTriangles h hper hzero hp
  rw [(hN p hp n).1 hn, (hN' p hp n').1 hn']
  exact sub_eq_zero.1 this

/-- **One exponent.**  Among the classes that are non-negative at the marked points, those of
multiplicity zero off the triangles are the classes of the exponent of one of them. -/
theorem triangleExponent_eq_iff (Δ : MultiAnalyticData D) {m : ℕ} {w : Fin m → D.Surface}
    (hwr : range w = Δ.marked) {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2}
    {ψ₀ ψ : D.TriClass x y v} (hψ₀ : ∀ q ∈ offTriangles D θ G, IsTriangleMultiplicity q ψ₀ 0)
    (h₀ : ∀ a n, IsTriangleMultiplicity (w a) ψ₀ n → 0 ≤ n)
    (hnn : ∀ a n, IsTriangleMultiplicity (w a) ψ n → 0 ≤ n) :
    Degeneration.triangleExponent (D.curve 0) (D.curve 1) (D.curve 2) w ψ =
        Degeneration.triangleExponent (D.curve 0) (D.curve 1) (D.curve 2) w ψ₀ ↔
      ∀ q ∈ offTriangles D θ G, IsTriangleMultiplicity q ψ 0 := by
  obtain ⟨N₀, hN₀c, -, hN₀⟩ := D.exists_triangleDomain_of_class (by decide) (by decide)
    (by decide) ψ₀
  obtain ⟨N, hNc, -, hN⟩ := D.exists_triangleDomain_of_class (by decide) (by decide)
    (by decide) ψ
  have hoff : ∀ a, w a ∉ ⋃ l, familySet D.curve l := fun a =>
    Δ.marked_finite_and_off.2 _ (hwr ▸ mem_range_self a)
  have hN0 : ∀ a, 0 ≤ N (w a) := fun a => hnn a _ ((hN _ (hoff a) _).2 rfl)
  have hN00 : ∀ a, 0 ≤ N₀ (w a) := fun a => h₀ a _ ((hN₀ _ (hoff a) _).2 rfl)
  have hex : Degeneration.triangleExponent (D.curve 0) (D.curve 1) (D.curve 2) w ψ =
        Degeneration.triangleExponent (D.curve 0) (D.curve 1) (D.curve 2) w ψ₀ ↔
      ∀ a, N (w a) = N₀ (w a) := by
    rw [Finsupp.ext_iff]
    refine forall_congr' fun a => ?_
    rw [Degeneration.triangleExponent, Degeneration.triangleExponent,
      Degeneration.exponentOf_eq (n := fun b => N (w b)) fun b r => hN _ (hoff b) r,
      Degeneration.exponentOf_eq (n := fun b => N₀ (w b)) fun b r => hN₀ _ (hoff b) r]
    have := hN0 a
    have := hN00 a
    omega
  rw [hex]
  refine ⟨fun heq q hq => (hN q hq.2 0).2 ?_, fun hz a =>
    eq_of_zero_offTriangles h hw hz hψ₀ (hoff a) ((hN _ (hoff a) _).2 rfl)
      ((hN₀ _ (hoff a) _).2 rfl)⟩
  obtain ⟨z, hz, hzc⟩ := Δ.meetsEveryRegion q hq.2
  obtain ⟨a, rfl⟩ := hwr.superset hz
  have hsub := connectedComponentIn_subset (⋃ l, familySet D.curve l)ᶜ q
  rw [(isPreconnected_connectedComponentIn.constant (hNc.mono hsub)
    (mem_connectedComponentIn hq.2) hzc), heq a,
    ← (isPreconnected_connectedComponentIn.constant (hN₀c.mono hsub)
      (mem_connectedComponentIn hq.2) hzc)]
  exact (hN₀ q hq.2 0).1 (hψ₀ q hq)

/-- **The odd count.**  There are regular paths and a regular family with an odd number of
triangles of one exponent at the corners of the small triangles. -/
theorem exists_odd_triangles [Fact (1 ≤ (3 : ℝ≥0∞))] (Δ : MultiAnalyticData D) {m : ℕ}
    {w : Fin m → D.Surface} (hwr : range w = Δ.marked) :
    ∃ (J : Fin 3 → Fin 3 → D.PathOn) (K : D.FamilyOn) (x : D.Generator 0 1)
      (y : D.Generator 1 2) (v : D.Generator 0 2) (k : Fin m →₀ ℕ),
      Δ.IsRegularPath 3 0 1 (by decide) (J 0 1) ∧ Δ.IsRegularPath 3 1 2 (by decide) (J 1 2) ∧
      Δ.IsRegularPath 3 0 2 (by decide) (J 0 2) ∧ Δ.IsRegularFamily 3 J 0 1 2 K ∧
      x.1 = SymmetricProductSpace.mk (fun k => G k (0, 0)) ∧
      y.1 = SymmetricProductSpace.mk (fun k => G k (θ, 0)) ∧
      v.1 = SymmetricProductSpace.mk (fun k => G k (0, -θ)) ∧
      (Nat.card {t : Degeneration.Triangle (D.curve 0) (D.curve 1) (D.curve 2) K x y v //
        Degeneration.triangleExponent (D.curve 0) (D.curve 1) (D.curve 2) w t.1.1 = k} :
          ZMod 2) ≠ 0 := by
  classical
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨Φ, Ψ, φ, x, y, v, u₀, h₀, hreg, hside₁, hside₂, hx, hy, hv, hu, hindex, hmult, huniq⟩ :=
    exists_triangle_offTriangles h
  set ψ₀ : D.TriClass x y v := Quot.mk _ ⟨u₀, h₀⟩
  set P := offTriangles D θ G
  have hoff := Δ.marked_finite_and_off
  have hoffP : ∀ q ∈ P, ∀ k, q ∉ range (D.curve 0 k) ∧ q ∉ range (D.curve 1 k) ∧
      q ∉ range (D.curve 2 k) := fun q hq k =>
    ⟨D.notMem_circle hq.2 0 k, D.notMem_circle hq.2 1 k, D.notMem_circle hq.2 2 k⟩
  have hwm : ∀ a, w a ∈ Δ.marked := fun a => hwr ▸ mem_range_self a
  -- the triangle of the complex structure is not negative
  have hfam₀ := Δ.isTriangleFamily_complexStructure 0 1 2
  have h₀nn : ∀ a n, IsTriangleMultiplicity (w a) ψ₀ n → 0 ≤ n := fun a n hn => by
    obtain ⟨c, -, hmem⟩ : u₀ ∈ _ := huniq.superset rfl
    obtain ⟨h₁, rfl, -⟩ := id hmem
    exact (Δ.multiplicity_nonneg_of_triangle hfam₀ hmem (hoff.2 _ (hwm a)) hn).1
  -- the classes are bounded
  obtain ⟨N₀, -, -, hN₀⟩ := D.exists_triangleDomain_of_class h01 h12 h02 ψ₀
  have hbd : ∃ M : ℕ, ∀ c : D.TriClass x y v, (∀ q ∈ P, IsTriangleMultiplicity q c 0) →
      (∀ z ∈ Δ.marked, ∀ n, IsTriangleMultiplicity z c n → 0 ≤ n) →
      ∀ z ∈ Δ.marked, ∀ n, IsTriangleMultiplicity z c n → n ≤ (M : ℤ) :=
    ⟨∑ z ∈ hoff.1.toFinset, (N₀ z).toNat, fun c hc _ z hz n hn => by
      rw [eq_of_zero_offTriangles h hw hc hmult (hoff.2 z hz) hn ((hN₀ z (hoff.2 z hz) _).2 rfl)]
      exact (Int.self_le_toNat _).trans (Int.ofNat_le.2 (Finset.single_le_sum
        (f := fun z => (N₀ z).toNat) (fun _ _ => Nat.zero_le _) (hoff.1.mem_toFinset.2 hz)))⟩
  -- the regions
  choose σa σb σc La Lb Lc e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 using
    fun k => (hreg k).directions
  have hdisj := h.pairwise_disjoint
  have hR := fun k => h.isTriangleRegion (hreg k)
  have hD₀ : (⋃ k, smallTriangle θ G k)ᶜ ⊆ closure P :=
    compl_subset_closure_offTriangles fun k =>
      ((hreg k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        (hreg k).region.inv_continuousOn).isClosed
  obtain ⟨hreg₁, hreg₂, hreg₃⟩ :=
    MultiAnalyticData.meetsEveryRegion_smallTriangles h12 hR hdisj hside₁ hside₂ hD₀
  -- the counts near the complex structure
  have hcs := Δ.isNearlySymmetricPathFor_complexStructurePath
  obtain ⟨_, hd⟩ := Δ.exists_isNearlySymmetric
  have hsrc : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ (φ k).source := fun k z hz =>
    (hreg k).subset_source ((hreg k).region.inv_mapsTo hz)
  have hback : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, (φ k).symm (φ k (Ψ k z)) = Ψ k z :=
    fun k z hz => (φ k).left_inv (hsrc k z hz)
  have he : ∀ k (t : ℝ), Ψ k (exp (t * I)) = (φ k).symm (φ k (Ψ k (exp (t * I)))) := fun k t =>
    (hback k _ (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le)).symm
  have himg : ∀ k, ((φ k).symm ∘ fun z => φ k (Ψ k z)) '' closedBall 0 1 ⊆
      smallTriangle θ G k := fun k => image_subset_iff.2 fun z hz =>
    Eq.subst (motive := fun q => q ∈ smallTriangle θ G k) (hback k z hz).symm
      ((hreg k).region.inv_mapsTo hz)
  let S : D.FamilyOn → Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun K => {u | ∃ c : D.TriClass x y v, (∀ q ∈ P, IsTriangleMultiplicity q c 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) c μ ↔
        μ = 0) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c}
  obtain ⟨O, hO, hgen⟩ := exists_nhds_forall_generic (hd 0 1).1 (hd 1 2).1
    (Q := fun K => Odd (S K).ncard) fun J hJ hlim L hL hLlim =>
      Δ.eventually_odd_immersedTriangle h01 h12 h02 hp hp'
        (Δ.hasTriangleFredholm h01 h12 h02 hcs hcs hcs hp hp' 1)
        (Δ.hasTriangleFredholmIndex h01 h12 h02 hcs hcs hcs hp hp' 1) h₀ hw hoffP huniq hJ hlim
        hL hLlim (w := fun k z => φ k (Ψ k z))
        (fun k => isImmersedChart_of_mem_maximalAtlas (hreg k).mem_maximalAtlas)
        (fun k => (φ k).continuousOn.comp (hreg k).region.inv_continuousOn (hsrc k))
        (fun k z hz => (φ k).map_source (hsrc k z hz))
        (fun k k' hkk => (hdisj hkk).mono (himg k) (himg k'))
        (fun z => (hu z).trans (congrArg _ (funext fun k => (hback k z z.2).symm)))
        (Δ.hasPositiveDiscsAt_of_meetsEveryRegion h01 hreg₁ x)
        (Δ.hasPositiveDiscsAt_of_meetsEveryRegion h12 hreg₂ y)
        (Δ.hasPositiveDiscsAt_of_meetsEveryRegion h02 hreg₃ v) hbd 1 1 1
        (σa := fun t k => σa k t) (σb := fun t k => σb k t) (σc := fun t k => σc k t)
        (La := fun t k => La k t) (Lb := fun t k => Lb k t) (Lc := fun t k => Lc k t)
        (fun t ht k => (e1 k t ht).trans (he k t)) (fun t ht k => (e2 k t ht).trans (he k t))
        (fun t ht k => (e3 k t ht).trans (he k t)) e4 e5 e6
        (fun t ht k => e7 k t ht) (fun t ht k => e8 k t ht) (fun t ht k => e9 k t ht)
        (mx := fun _ => 1) (my := fun _ => 0) (mv := fun _ => 1)
        (fun k => by simpa using e10 k) (fun k => by simpa using e11 k)
        (fun k => by simpa using e12 k) fun _ => rfl
  -- regular paths near the complex structure and a regular family
  obtain ⟨J₁, hJ₁O, -, hJ₁⟩ := (Δ.pairData 0 1 h01).exists_generic_near_complexStructure
    (Δ.holdsForGenericPath_isRegularPath hp hp' h01) hO
  obtain ⟨J₂, hJ₂O, -, hJ₂⟩ := (Δ.pairData 1 2 h12).exists_generic_near_complexStructure
    (Δ.holdsForGenericPath_isRegularPath hp hp' h12) hO
  obtain ⟨J₃, hJ₃O, -, hJ₃⟩ := (Δ.pairData 0 2 h02).exists_generic_near_complexStructure
    (Δ.holdsForGenericPath_isRegularPath hp hp' h02) hO
  let J : Fin 3 → Fin 3 → D.PathOn := fun i j => if i = 0 then (if j = 1 then J₁ else J₃) else J₂
  have hgenreg : HoldsForGenericTriangleFamily (range ∘ D.curve 0) (range ∘ D.curve 1)
      (range ∘ D.curve 2) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃
      (fun K => Δ.IsRegularFamily 3 J 0 1 2 K) := by
    intro T hT
    obtain ⟨hex, U, hU, hdU, hUP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles h01 h12
      h02 hJ₁.path hJ₂.path hJ₃.path hp hp'
      (fun T _ => Δ.hasTriangleCoefficients h01 h12 _ _ _ T)
      (fun T _ => Δ.hasTriangleFredholm h01 h12 h02 hJ₁.path hJ₂.path hJ₃.path hp hp' T) T hT
    exact ⟨hex, U, hU, hdU, fun L hL => ⟨hUP L hL, T, hT, L.2⟩⟩
  obtain ⟨K, hK, hodd⟩ := hgen J₁ hJ₁O J₂ hJ₂O J₃ hJ₃O hJ₁.path hJ₂.path hJ₃.path _ hgenreg
  obtain ⟨hregK, T, hT, hfam⟩ := id hK
  refine ⟨J, K, x, y, v, Degeneration.triangleExponent (D.curve 0) (D.curve 1) (D.curve 2) w ψ₀,
    hJ₁, hJ₂, hJ₃, hK, hx, hy, hv, ?_⟩
  -- the triangles of the exponent are those counted
  let f : {t : Degeneration.Triangle (D.curve 0) (D.curve 1) (D.curve 2) K x y v //
      Degeneration.triangleExponent (D.curve 0) (D.curve 1) (D.curve 2) w t.1.1 =
        Degeneration.triangleExponent (D.curve 0) (D.curve 1) (D.curve 2) w ψ₀} →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) := fun t => t.1.2.1
  have hf : Injective f := by
    rintro ⟨⟨⟨c, hc⟩, ⟨u, hu'⟩⟩, ht⟩ ⟨⟨⟨c', hc'⟩, ⟨u', hu''⟩⟩, ht'⟩ (e : u = u')
    subst e
    obtain ⟨-, rfl, -⟩ := id hu'
    obtain ⟨-, rfl, -⟩ := id hu''
    rfl
  have hnn : ∀ {c : D.TriClass x y v} {u}, u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c →
      ∀ a n, IsTriangleMultiplicity (w a) c n → 0 ≤ n := fun hu a n hn =>
    (Δ.multiplicity_nonneg_of_triangle hfam hu (hoff.2 _ (hwm a)) hn).1
  have hrange : range f = S K := by
    ext u
    refine ⟨?_, fun ⟨c, hc, hμ, hmem⟩ => ⟨⟨⟨⟨c, (hμ 0).2 rfl⟩, ⟨u, hmem⟩⟩,
      (triangleExponent_eq_iff h hw Δ hwr hmult h₀nn (hnn hmem)).2 hc⟩, rfl⟩⟩
    rintro ⟨⟨⟨⟨c, hc⟩, ⟨u, hu'⟩⟩, ht⟩, rfl⟩
    exact ⟨c, (triangleExponent_eq_iff h hw Δ hwr hmult h₀nn (hnn hu')).1 ht, fun μ =>
      ⟨fun hμ => (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve 0) (D.isCurveFamily_curve 1)
        (D.isCurveFamily_curve 2) (D.transverse 0 1 h01) (D.transverse 1 2 h12)
        (D.transverse 0 2 h02) c).unique hμ hc, fun e => e ▸ hc⟩, hu'⟩
  rw [← Nat.card_range_of_injective hf, hrange, Nat.card_coe_set_eq]
  exact (ZMod.natCast_eq_one_iff_odd.2 hodd).trans_ne one_ne_zero

end FloerAnalysis.MinusParity

end
