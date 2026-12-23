/-
One holomorphic triangle near a product of small triangles.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount

/-!
# Exact counts at small triangles

Near the complex structure the rigid triangles next to a product of small triangles are one, not
only oddly many: the product is regular, so each nearby family has one triangle close to it, and
compactness leaves no other.  Over the integers such a count is a unit.

## Main results

* `FarFloer.Signs.eventually_ncard_immersedTriangle`: immersed factors.
* `FarFloer.Signs.eventually_ncard_translateTriangle`,
  `FarFloer.Signs.eventually_ncard_translateTriangle_of_positive`: the regions of a translate.
-/

noncomputable section

open Set Filter Metric Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.MultiAnalyticData
open scoped Manifold ContDiff Topology ENNReal Real

namespace FarFloer.Signs

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hfred : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
      (complexStructurePath _) 1 p)
  (hindexF : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _)
      (complexStructurePath _) (complexStructurePath _) 1 p)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {D₀ : Set D.Surface}
  {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (h₀ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x.1 y.1 v.1 u₀)
  (hw : range D.w ⊆ D₀)
  (hoff : ∀ q ∈ D₀, ∀ k, q ∉ range (D.curve i k) ∧ q ∉ range (D.curve j k) ∧
    q ∉ range (D.curve l k))
  (huniq : {w | ∃ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
    w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun _ => StandardDisk.smulI 0) c} = {u₀})
  {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
  (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (complexStructurePath _)))
  {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hfam : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (F n))
  (hF : Tendsto F atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)))

include hij hjl hil hp hp' hfred hindexF h₀ hw hoff huniq hJ hlim hfam hF in
/-- **One triangle at a product of immersed triangles.**  Let the factors be immersed with disjoint
images and turn like triangles with straight sides, and let the classes of multiplicity zero at
`D₀` be bounded.  Then eventually these classes have one triangle of index zero all together. -/
theorem eventually_ncard_immersedTriangle {h : Fin D.d → ℂ → D.Surface} {O : Fin D.d → Set ℂ}
    {χ : Fin D.d → ℂ → OpenPartialHomeomorph D.Surface ℂ} {w : Fin D.d → ℂ → ℂ}
    (hχ : ∀ k, IsImmersedChart (h k) (O k) (χ k))
    (hwc : ∀ k, ContinuousOn (w k) (closedBall 0 1))
    (hwO : ∀ k, MapsTo (w k) (closedBall 0 1) (O k))
    (hdisjw : Pairwise (Function.onFun Disjoint fun k => (h k ∘ w k) '' closedBall 0 1))
    (huw : ∀ z, u₀ z = SymmetricProductSpace.mk fun k => h k (w k z))
    (hpos₁ : D.HasPositiveDiscsAt D₀ x) (hpos₂ : D.HasPositiveDiscsAt D₀ y)
    (hpos₃ : D.HasPositiveDiscsAt D₀ v)
    (hbd : ∃ M : ℕ, ∀ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) →
      (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z c m → 0 ≤ m) →
      ∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z c m → m ≤ (M : ℤ))
    (πa πb πc : Equiv.Perm (Fin D.d))
    {σa σb σc : ℝ → Fin D.d → Circle} {La Lb Lc : ℝ → Fin D.d → ℝ}
    (hσa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k,
      D.curve i (πa k) (σa t k) = h k (w k (exp (t * I))))
    (hσc : ∀ t ∈ Icc (π / 2) π, ∀ k, D.curve l (πc k) (σc t k) = h k (w k (exp (t * I))))
    (hσb : ∀ t ∈ Icc π (3 * π / 2), ∀ k, D.curve j (πb k) (σb t k) = h k (w k (exp (t * I))))
    (hLac : ∀ k, ContinuousOn (fun t => La t k) (Icc (-(π / 2)) (π / 2)))
    (hLcc : ∀ k, ContinuousOn (fun t => Lc t k) (Icc (π / 2) π))
    (hLbc : ∀ k, ContinuousOn (fun t => Lb t k) (Icc π (3 * π / 2)))
    (hLa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (D.curve i (πa k)) (σa t k)) =
        exp ((2 * La t k : ℝ) * I))
    (hLc : ∀ t ∈ Icc (π / 2) π, ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (D.curve l (πc k)) (σc t k)) =
        exp ((2 * Lc t k : ℝ) * I))
    (hLb : ∀ t ∈ Icc π (3 * π / 2), ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (D.curve j (πb k)) (σb t k)) =
        exp ((2 * Lb t k : ℝ) * I))
    {mx my mv : Fin D.d → ℤ}
    (hmx : ∀ k, Lb (3 * π / 2) k - La (-(π / 2)) k + mx k * π ∈ Ioo 0 π)
    (hmy : ∀ k, Lc π k - Lb π k + my k * π ∈ Ioo 0 π)
    (hmv : ∀ k, Lc (π / 2) k - La (π / 2) k + mv k * π ∈ Ioo 0 π)
    (hm : ∀ k, mv k = mx k + my k) :
    ∀ᶠ n in atTop, {u | ∃ c : D.TriClass x y v,
      (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ ↔
        μ = 0) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c}.ncard = 1 := by
  have hindex : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (Quot.mk _ ⟨u₀, h₀⟩ : D.TriClass x y v) 0 :=
    isTriangleIndex_immersedTriangle (α := D.curve i) (β := D.curve j) (γ := D.curve l) hχ hwc
      hwO hdisjw huw h₀ (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l)
      πa πb πc hσa hσc hσb hLac hLcc hLbc hLa hLc hLb hmx hmy hmv hm
  obtain ⟨c, hc, hmem⟩ : u₀ ∈ _ := huniq.superset rfl
  obtain ⟨h₁, rfl, -⟩ := id hmem
  set J₀ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 :=
    ⟨fun _ => complexStructure (SymmetricProductSpace D.Surface D.d),
      Δ.isTriangleFamily_complexStructure i j l⟩
  have hcs := Δ.isNearlySymmetricPathFor_complexStructurePath
  have hsm := Δ.isSmoothTriangle_of_mem hij hjl hil hcs hcs hcs (J := J₀) hmem
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ :=
    Δ.hasTriangleCharts hij hjl hil hcs hcs hcs hp' 1 J₀ x.1 y.1 v.1 u₀ hsm
  obtain ⟨M, γ, Z, hE⟩ := hΦ.exists_isEndReduction 1
  have hco₀ := Δ.isPuncturedCoeff_family hij hjl J₀.2 hΦ hE
  have hsq : ∀ z ∈ puncturedTriangle, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), J₀.1 z q (J₀.1 z q w) = -w := fun z hz =>
    (J₀.2.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have hball : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  have hzeroξ := puncturedMap_eq_zero_of_section hΦ (J := fun _ : EuclideanSpace ℝ (Fin 0) => J₀.1)
    (c := 0) (fun z hz => hsq z (hball hz)) hsm.2.1 hsm.2.2 hξ
  have hd₀ := ((Punctured.contDiffOn_puncturedMap hp hp' hco₀).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (mem_puncturedDomain_of_isTriangleSection hΦ.radius_pos
        (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ))).differentiableAt (by simp)
  have hFred := hfred J₀ x.1 y.1 v.1 u₀ hsm Φ Ψ V W ρ R hΦ ξ hξ
  have hInd := hindexF J₀ x.1 y.1 v.1 u₀ hsm h₀ 0 hindex Φ Ψ V W ρ R hΦ ξ hξ
  rw [fderiv_comp_inr_eq_slice hd₀] at hFred hInd
  have hbij := bijective_fderiv_slice_productTriangle (α := D.curve i) (β := D.curve j)
    (γ := D.curve l) hp hp' hχ hwc hwO hdisjw (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) πa πb πc hσa hσc hσb hLac hLcc hLbc hLa hLc hLb hmx hmy hmv hm
    hΦ hco₀ huw hξ hzeroξ hFred hInd
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨U, hU, hev⟩ := Δ.exists_nhds_eventually_existsUnique_triangle hij hjl hil he hp hp' hJ
    hfam (F₀ := J₀.1) hΦ hco₀ (fun n => Δ.isPuncturedCoeff_family hij hjl (hfam n) hΦ hE)
    (fun r hr ε hε => (hE.eventually_coefficients_close_of_tendsto hΦ (J := F) (J₀ := J₀.1)
        (fun n x₀ => contDiffOn_coefficients_family (hfam n).1 x₀)
        (fun x₀ => contDiffOn_coefficients_family J₀.2.1 x₀)
        (fun n z hz => ((hfam n).2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) hsq
        (fun n => (hfam n).2.2.1) J₀.2.2.2.1 (fun n => (hfam n).2.2.2.1) J₀.2.2.2.2.1
        (fun n => (hfam n).2.2.2.2) J₀.2.2.2.2.2 (fun n => (hJ n 1).1) hcs.1 hF (hlim 1)
        (0 : EuclideanSpace ℝ (Fin 0)) hr hε).mono fun n hn q hq w hw =>
          And.intro (hn q hq w hw).1 (And.intro (hn q hq w hw).2.2.1
            (And.intro (hn q hq w hw).2.1 (hn q hq w hw).2.2.2)))
    h₀ hξ hzeroξ hbij
  filter_upwards [hev, Δ.eventually_near_triangle h₀ hij hjl hil hw hoff hpos₁ hpos₂ hpos₃ hbd
    huniq hJ hfam hF hU] with n ⟨w, hw', hone⟩ hnear
  refine Set.ncard_eq_one.2 ⟨w, Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, hc, fun μ =>
    ⟨fun hμ => (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) _).unique hμ hindex,
      fun hμ => hμ ▸ hindex⟩, hw'.2⟩, fun u' hu' => ?_⟩⟩
  obtain ⟨c', hc', -, hu''⟩ := hu'
  obtain ⟨hmem', rfl⟩ := hnear c' hc' u' hu''
  exact hone u' ⟨hmem', hu''⟩

end FarFloer.Signs

namespace FarFloer.Signs

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n}

/-- **One triangle at the regions of a translate**, when the discs at the vertices are seen at the
test points. -/
theorem eventually_ncard_translateTriangle_of_positive (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindexF : HasTriangleFredholmIndex (range ∘ N.curve i) (range ∘ N.curve j)
      (range ∘ N.curve l) Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _)
        (complexStructurePath _) (complexStructurePath _) 1 p)
    (τ : Equiv.Perm (Fin N.d)) (K E : Fin N.d → Set N.Surface) (Φ : Fin N.d → N.Surface → ℂ)
    (Ψ : Fin N.d → ℂ → N.Surface) (χ : Fin N.d → OpenPartialHomeomorph N.Surface ℂ)
    (x : N.Generator i j) (y : N.Generator j l) (v : N.Generator i l) (P : Set N.Surface)
    (hR : ∀ k, HS.IsTranslateRegion (circleSet (N.curve i)) (N.curve i k) (N.curve j (τ k))
      (N.curve l (τ k)) (K k) (E k) (Φ k) (Ψ k) (χ k))
    (hdisj : Pairwise (onFun Disjoint K))
    (hother : ∀ k, ∀ q ∈ K k, q ∈ circleSet (N.curve j) ∪ circleSet (N.curve l) →
      q ∈ range (N.curve j (τ k)) ∪ range (N.curve l (τ k)))
    (hx : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-I))
    (hy : y.1 = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hv : v.1 = SymmetricProductSpace.mk fun k => Ψ k I)
    (hw : range N.w ⊆ P) (hdense : (⋃ k, K k)ᶜ ⊆ closure P)
    (hoff : ∀ q ∈ P, q ∉ circleSet (N.curve i) ∪ circleSet (N.curve j) ∪ circleSet (N.curve l))
    (hPK : ∀ q ∈ P, ∀ k, q ∉ K k) (hadm : N.IsAdmissible)
    (hpos₁ : N.HasPositiveDiscsAt P x) (hpos₂ : N.HasPositiveDiscsAt P y)
    (hpos₃ : N.HasPositiveDiscsAt P v)
    (J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (complexStructurePath _)))
    (L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))
    (hL : ∀ n, IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (L n))
    (hLlim : Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace N.Surface N.d))) :
    ∀ᶠ m in atTop, {u | ∃ ψ : TriangleClass (torus (range ∘ N.curve i))
        (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) x.1 y.1 v.1,
      (∀ q ∈ P, IsTriangleMultiplicity q ψ 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ μ ↔
        μ = 0) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) (L m) ψ}.ncard = 1 := by
  obtain ⟨u, h, hu, -, -, huniq⟩ := HS.exists_translateTriangle (N.isCurveFamily_curve i)
    (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) τ hR hdisj hother hx hy hv hdense hoff hPK
  choose σa σb σc La Lb Lc e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 using
    fun k => (hR k).directions
  have hsrc : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ (χ k).source := fun k z hz =>
    (hR k).subset_source ((hR k).region.inv_mapsTo hz)
  have hback : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, (χ k).symm (χ k (Ψ k z)) = Ψ k z :=
    fun k z hz => (χ k).left_inv (hsrc k z hz)
  have hex : ∀ k (t : ℝ), Ψ k (exp (t * I)) = (χ k).symm (χ k (Ψ k (exp (t * I)))) := fun k t =>
    (hback k _ (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le)).symm
  have himg : ∀ k, ((χ k).symm ∘ fun z => χ k (Ψ k z)) '' closedBall 0 1 ⊆ K k := fun k =>
    image_subset_iff.2 fun z hz =>
      Eq.subst (motive := fun q => q ∈ K k) (hback k z hz).symm ((hR k).region.inv_mapsTo hz)
  exact eventually_ncard_immersedTriangle Δ hij hjl hil hp hp' hfred
    hindexF h hw
    (fun q hq k => ⟨fun hm => hoff q hq (Or.inl (Or.inl (mem_iUnion.2 ⟨k, hm⟩))),
      fun hm => hoff q hq (Or.inl (Or.inr (mem_iUnion.2 ⟨k, hm⟩))),
      fun hm => hoff q hq (Or.inr (mem_iUnion.2 ⟨k, hm⟩))⟩)
    huniq hJ hlim hL hLlim (w := fun k z => χ k (Ψ k z))
    (fun k => isImmersedChart_of_mem_maximalAtlas (hR k).mem_maximalAtlas)
    (fun k => (χ k).continuousOn.comp (hR k).region.inv_continuousOn (hsrc k))
    (fun k z hz => (χ k).map_source (hsrc k z hz))
    (fun k k' hkk => (hdisj hkk).mono (himg k) (himg k'))
    (fun z => (hu z).trans (congrArg _ (funext fun k => (hback k z z.2).symm)))
    hpos₁ hpos₂ hpos₃ (Δ.exists_bound_of_isAdmissible hadm hij hjl hil hw
      x y v) 1 τ τ
    (σa := fun t k => σa k t) (σb := fun t k => σb k t) (σc := fun t k => σc k t)
    (La := fun t k => La k t) (Lb := fun t k => Lb k t) (Lc := fun t k => Lc k t)
    (fun t ht k => (e1 k t ht).trans (hex k t)) (fun t ht k => (e2 k t ht).trans (hex k t))
    (fun t ht k => (e3 k t ht).trans (hex k t)) e4 e5 e6
    (fun t ht k => e7 k t ht) (fun t ht k => e8 k t ht) (fun t ht k => e9 k t ht)
    (mx := fun _ => 1) (my := fun _ => 0) (mv := fun _ => 1)
    (fun k => by simpa using e10 k) (fun k => by simpa using e11 k) (fun k => by simpa using e12 k)
    fun _ => rfl

end FarFloer.Signs

namespace FarFloer.Signs

variable {N : MultiDiagram 4} (Δ : MultiAnalyticData N)

/-- **One triangle at the regions of a small translate.** -/
theorem eventually_ncard_translateTriangle {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindexF : HasTriangleFredholmIndex (range ∘ N.curve 0) (range ∘ N.curve 1)
      (range ∘ N.curve 3) Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _)
        (complexStructurePath _) (complexStructurePath _) 1 p)
    (τ : Equiv.Perm (Fin N.d)) (K E : Fin N.d → Set N.Surface) (Φ : Fin N.d → N.Surface → ℂ)
    (Ψ : Fin N.d → ℂ → N.Surface) (χ : Fin N.d → OpenPartialHomeomorph N.Surface ℂ)
    (x : N.Generator 0 1) (y : N.Generator 1 3) (v : N.Generator 0 3) (P : Set N.Surface)
    (hR : ∀ k, HS.IsTranslateRegion (circleSet (N.curve 0)) (N.curve 0 k) (N.curve 1 (τ k))
      (N.curve 3 (τ k)) (K k) (E k) (Φ k) (Ψ k) (χ k))
    (hdisj : Pairwise (onFun Disjoint K))
    (hother : ∀ k, ∀ q ∈ K k, q ∈ circleSet (N.curve 1) ∪ circleSet (N.curve 3) →
      q ∈ range (N.curve 1 (τ k)) ∪ range (N.curve 3 (τ k)))
    (hx : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-I))
    (hy : y.1 = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hv : v.1 = SymmetricProductSpace.mk fun k => Ψ k I)
    (hw : range N.w ⊆ P) (hdense : (⋃ k, K k)ᶜ ⊆ closure P)
    (hoff : ∀ q ∈ P, q ∉ circleSet (N.curve 0) ∪ circleSet (N.curve 1) ∪ circleSet (N.curve 3))
    (hPK : ∀ q ∈ P, ∀ k, q ∉ K k) (hadm : N.IsAdmissible)
    (hreg₁ : MeetsEveryRegion (range ∘ N.curve 0) (range ∘ N.curve 1) P)
    (hreg₂ : MeetsEveryRegion (range ∘ N.curve 1) (range ∘ N.curve 3) P)
    (hreg₃ : MeetsEveryRegion (range ∘ N.curve 0) (range ∘ N.curve 3) P)
    (J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (complexStructurePath _)))
    (L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))
    (hL : ∀ n, IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (L n))
    (hLlim : Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace N.Surface N.d))) :
    ∀ᶠ n in atTop, {u | ∃ ψ : TriangleClass (torus (range ∘ N.curve 0))
        (torus (range ∘ N.curve 1)) (torus (range ∘ N.curve 3)) x.1 y.1 v.1,
      (∀ q ∈ P, IsTriangleMultiplicity q ψ 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 3) ψ μ ↔
        μ = 0) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) (L n) ψ}.ncard = 1 := by
  exact eventually_ncard_translateTriangle_of_positive Δ (by decide) (by decide) (by decide) hp hp'
    hfred hindexF τ K E Φ Ψ χ x y v P hR hdisj hother hx hy hv hw hdense hoff hPK hadm
    (Δ.hasPositiveDiscsAt_of_meetsEveryRegion (by decide) hreg₁ x)
    (Δ.hasPositiveDiscsAt_of_meetsEveryRegion (by decide) hreg₂ y)
    (Δ.hasPositiveDiscsAt_of_meetsEveryRegion (by decide) hreg₃ v) J hJ hlim L hL hLlim

end FarFloer.Signs

end
