/-
An odd number of triangles near a product of small triangles along families near the complex
structure.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandDirections
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegions
import Canon.Lemmas.FloerAnalysis.HS.ProductRegular
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SmallTriangleLimit
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.FamilyEndCloseness
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBounds
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePersistence
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.PositiveDiscs

/-!
# The count at a product of small triangles

Let the triangles of `Sym^d(j)` in the classes of multiplicity zero at `D₀` be one product of
small triangles.  When the linearised equation of a triangle is Fredholm with the index of the
class, this product is regular, so along families that tend to the complex structure together
with their paths at the vertices each has exactly one triangle of its class near it, and the
compactness leaves no others: the rigid triangles at `D₀` are eventually odd in number.

## Main results

* `FloerAnalysis.MultiAnalyticData.isPuncturedCoeff_family`: the coefficients of one family, with
  ends that the chart family alone decides.
* `FloerAnalysis.MultiAnalyticData.eventually_odd_immersedTriangle`: the odd count at immersed
  factors, from a bound on the classes.
* `FloerAnalysis.MultiAnalyticData.eventually_odd_productTriangle`: the odd count in an admissible
  diagram at small triangles.
* `FloerAnalysis.MultiAnalyticData.eventually_odd_edgeTurns`: for triangles with straight sides.
* `FloerAnalysis.MultiAnalyticData.eventually_odd_translateTriangle`: for the regions of a small
  translate.
-/

noncomputable section

open Set Filter Metric Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Topology ENNReal Real

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include hij hjl in
/-- **The coefficients of one family.**  In a chart family along a triangle a family over the
triangle has coefficients of the equation, with ends that the chart family alone decides. -/
theorem isPuncturedCoeff_family
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {T : ℝ} {F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T F)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
    {ρ R M : ℝ} {γ : ℝ → ℝ × ℝ} {Z : Set (ℝ × ℝ)}
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v Φ Ψ V W ρ R)
    (hE : IsEndReduction Φ ρ R T M γ Z) :
    Punctured.IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (M + 1)
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F) := by
  refine hE.isPuncturedCoeff h (J := fun _ : EuclideanSpace ℝ (Fin 0) => F) isOpen_univ
    (fun x₀ => (contDiffOn_coefficients_family hF.1 x₀).comp contDiff_snd.contDiffOn
      fun q hq => hq.2)
    (fun c _ z hz q w => (hF.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ q w)
    (fun _ _ => hF.2.2.1) (fun _ _ => hF.2.2.2.1) (fun _ _ => hF.2.2.2.2) ?_
  exact fun Tk hTk c _ z hz q hq => Δ.exists_straightening hij hjl (hF.2.1 z hz).1.2 hTk hq

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hfred : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
      (complexStructurePath _) 1 p)
  (hindexF : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _)
      (complexStructurePath _) (complexStructurePath _) 1 p)
  {K A B : Fin D.d → Set D.Surface} {Φk : Fin D.d → D.Surface → ℂ}
  {Ψk : Fin D.d → ℂ → D.Surface} {φ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ}
  (hR : ∀ k, IsTriangleRegion (K k) (A k) (B k) (Φk k) (Ψk k))
  (hdisj : Pairwise (Function.onFun Disjoint K))
  (hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface) (hK : ∀ k, K k ⊆ (φ k).source)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {D₀ : Set D.Surface}
  {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (h₀ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x.1 y.1 v.1 u₀)
  (hu : ∀ z, u₀ z = SymmetricProductSpace.mk fun k => Ψk k z)
  (hadm : D.IsAdmissible) (hw : range D.w ⊆ D₀)
  (hoff : ∀ q ∈ D₀, ∀ k, q ∉ range (D.curve i k) ∧ q ∉ range (D.curve j k) ∧
    q ∉ range (D.curve l k))
  (hreg₁ : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve j) D₀)
  (hreg₂ : MeetsEveryRegion (range ∘ D.curve j) (range ∘ D.curve l) D₀)
  (hreg₃ : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve l) D₀)
  (huniq : {w | ∃ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
    w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun _ => StandardDisk.smulI 0) c} = {u₀})
  {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
  (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (complexStructurePath _)))
  {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hfam : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (F n))
  (hF : Tendsto F atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)))

omit hR hdisj hφ hK hu hadm hreg₁ hreg₂ hreg₃ in
include hij hjl hil hp hp' hfred hindexF h₀ hw hoff huniq hJ hlim hfam hF in
/-- **The count at a product of immersed triangles.**  The `k`-th factor is the map of an
immersed chart after `w k`, the factors have disjoint images, the directions along the sides have
the continuous arguments `La`, `Lb`, `Lc`, with shifts at the vertices that add up as for straight
sides, the classes of multiplicity zero at `D₀` are bounded at the marked points and the discs
with an end at a vertex are seen at `D₀`.  Then eventually their triangles of index zero are odd
in number. -/
theorem eventually_odd_immersedTriangle {h : Fin D.d → ℂ → D.Surface} {O : Fin D.d → Set ℂ}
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
    ∀ᶠ n in atTop, Odd {u | ∃ c : D.TriClass x y v,
      (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ ↔
        μ = 0) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c}.ncard := by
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
  refine Δ.eventually_odd_triangles_of_bound h₀ hij hjl hil hw hoff hpos₁ hpos₂ hpos₃ hbd huniq
    hc hindex
    hJ hfam hF hU (hev.mono fun n hn => ?_)
  obtain ⟨w, hw', hone⟩ := hn
  rw [show {u ∈ U | u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n)
      (Quot.mk _ ⟨u₀, h₀⟩ : D.TriClass x y v)} = {w} from
    Set.eq_singleton_iff_unique_mem.2 ⟨hw', hone⟩, Set.ncard_singleton]
  exact odd_one

include hij hjl hil hp hp' hfred hindexF hR hdisj hφ hK h₀ hu hadm hw hoff hreg₁ hreg₂ hreg₃ huniq
  hJ hlim hfam hF in
/-- **The count at a product of small triangles.**  The directions along the sides have the
continuous arguments `La`, `Lb`, `Lc`, with shifts at the vertices that add up as for straight
sides.  Then eventually the triangles of index zero in the classes of multiplicity zero at `D₀`
are odd in number. -/
theorem eventually_odd_productTriangle (πa πb πc : Equiv.Perm (Fin D.d))
    {σa σb σc : ℝ → Fin D.d → Circle} {La Lb Lc : ℝ → Fin D.d → ℝ}
    (hσa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k,
      D.curve i (πa k) (σa t k) = Ψk k (exp (t * I)))
    (hσc : ∀ t ∈ Icc (π / 2) π, ∀ k, D.curve l (πc k) (σc t k) = Ψk k (exp (t * I)))
    (hσb : ∀ t ∈ Icc π (3 * π / 2), ∀ k, D.curve j (πb k) (σb t k) = Ψk k (exp (t * I)))
    (hLac : ∀ k, ContinuousOn (fun t => La t k) (Icc (-(π / 2)) (π / 2)))
    (hLcc : ∀ k, ContinuousOn (fun t => Lc t k) (Icc (π / 2) π))
    (hLbc : ∀ k, ContinuousOn (fun t => Lb t k) (Icc π (3 * π / 2)))
    (hLa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k,
      turn (chartVelocity (φ k) (D.curve i (πa k)) (σa t k)) = exp ((2 * La t k : ℝ) * I))
    (hLc : ∀ t ∈ Icc (π / 2) π, ∀ k,
      turn (chartVelocity (φ k) (D.curve l (πc k)) (σc t k)) = exp ((2 * Lc t k : ℝ) * I))
    (hLb : ∀ t ∈ Icc π (3 * π / 2), ∀ k,
      turn (chartVelocity (φ k) (D.curve j (πb k)) (σb t k)) = exp ((2 * Lb t k : ℝ) * I))
    {mx my mv : Fin D.d → ℤ}
    (hmx : ∀ k, Lb (3 * π / 2) k - La (-(π / 2)) k + mx k * π ∈ Ioo 0 π)
    (hmy : ∀ k, Lc π k - Lb π k + my k * π ∈ Ioo 0 π)
    (hmv : ∀ k, Lc (π / 2) k - La (π / 2) k + mv k * π ∈ Ioo 0 π)
    (hm : ∀ k, mv k = mx k + my k) :
    ∀ᶠ n in atTop, Odd {u | ∃ c : D.TriClass x y v,
      (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ ↔
        μ = 0) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c}.ncard := by
  have hsrc : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψk k z ∈ (φ k).source := fun k z hz =>
    hK k ((hR k).inv_mapsTo hz)
  have hback : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, (φ k).symm (φ k (Ψk k z)) = Ψk k z :=
    fun k z hz => (φ k).left_inv (hsrc k z hz)
  have he : ∀ k (t : ℝ), Ψk k (exp (t * I)) = (φ k).symm (φ k (Ψk k (exp (t * I)))) := fun k t =>
    (hback k _ (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le)).symm
  have himg : ∀ k, ((φ k).symm ∘ fun z => φ k (Ψk k z)) '' closedBall 0 1 ⊆ K k := fun k =>
    image_subset_iff.2 fun z hz =>
      Eq.subst (motive := fun q => q ∈ K k) (hback k z hz).symm ((hR k).inv_mapsTo hz)
  exact Δ.eventually_odd_immersedTriangle hij hjl hil hp hp' hfred hindexF h₀ hw hoff
    huniq hJ hlim hfam hF (w := fun k z => φ k (Ψk k z))
    (fun k => isImmersedChart_of_mem_maximalAtlas (hφ k))
    (fun k => (φ k).continuousOn.comp (hR k).inv_continuousOn (hsrc k))
    (fun k z hz => (φ k).map_source (hsrc k z hz))
    (fun k k' hkk => (hdisj hkk).mono (himg k) (himg k'))
    (fun z => (hu z).trans (congrArg _ (funext fun k => (hback k z z.2).symm)))
    (Δ.hasPositiveDiscsAt_of_meetsEveryRegion hij hreg₁ x)
    (Δ.hasPositiveDiscsAt_of_meetsEveryRegion hjl hreg₂ y)
    (Δ.hasPositiveDiscsAt_of_meetsEveryRegion hil hreg₃ v)
    (Δ.exists_bound_of_isAdmissible hadm hij hjl hil hw x y v) πa πb πc
    (fun t ht k => (hσa t ht k).trans (he k t)) (fun t ht k => (hσc t ht k).trans (he k t))
    (fun t ht k => (hσb t ht k).trans (he k t)) hLac hLcc hLbc hLa hLc hLb hmx hmy hmv hm

include hij hjl hil hp hp' hfred hindexF hR hdisj hφ hK h₀ hu hadm hw hoff hreg₁ hreg₂ hreg₃ huniq
  hJ hlim hfam hF in
/-- **The count at triangles with straight sides**: every factor turns as such a triangle. -/
theorem eventually_odd_edgeTurns {σa σb σc : Fin D.d → ℝ → Circle}
    {La Lb Lc : Fin D.d → ℝ → ℝ}
    (he : ∀ k, Isotopy.IsEdgeTurns (φ k) (Ψk k) (D.curve i k) (D.curve j k) (D.curve l k)
      (σa k) (σb k) (σc k) (La k) (Lb k) (Lc k)) :
    ∀ᶠ n in atTop, Odd {u | ∃ c : D.TriClass x y v,
      (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ ↔
        μ = 0) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c}.ncard :=
  Δ.eventually_odd_productTriangle hij hjl hil hp hp' hfred hindexF hR hdisj hφ hK h₀ hu hadm hw
    hoff hreg₁ hreg₂ hreg₃ huniq hJ hlim hfam hF 1 1 1
    (σa := fun t k => σa k t) (σb := fun t k => σb k t) (σc := fun t k => σc k t)
    (La := fun t k => La k t) (Lb := fun t k => Lb k t) (Lc := fun t k => Lc k t)
    (fun t ht k => (he k).param_a t ht) (fun t ht k => (he k).param_c t ht)
    (fun t ht k => (he k).param_b t ht) (fun k => (he k).cont_a) (fun k => (he k).cont_c)
    (fun k => (he k).cont_b) (fun t ht k => (he k).turn_a t ht) (fun t ht k => (he k).turn_c t ht)
    (fun t ht k => (he k).turn_b t ht) (mx := 0) (my := 0) (mv := 0)
    (fun k => by simpa using (he k).vertex_x) (fun k => by simpa using (he k).vertex_y)
    (fun k => by simpa using (he k).vertex_v) fun k => by simp

end FloerAnalysis.MultiAnalyticData

namespace FloerAnalysis.MultiAnalyticData

variable {N : MultiDiagram 4} (Δ : MultiAnalyticData N)

/-- **The count at the regions of a small translate**: the odd count that the small maps of band
steps and slides use. -/
theorem eventually_odd_translateTriangle {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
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
    ∀ᶠ n in atTop, Odd {u | ∃ ψ : TriangleClass (torus (range ∘ N.curve 0))
        (torus (range ∘ N.curve 1)) (torus (range ∘ N.curve 3)) x.1 y.1 v.1,
      (∀ q ∈ P, IsTriangleMultiplicity q ψ 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 3) ψ μ ↔
        μ = 0) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) (L n) ψ}.ncard := by
  obtain ⟨u, h, hu, -, -, huniq⟩ := HS.exists_translateTriangle (N.isCurveFamily_curve 0)
    (N.isCurveFamily_curve 1) (N.isCurveFamily_curve 3) τ hR hdisj hother hx hy hv hdense hoff hPK
  choose σa σb σc La Lb Lc e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 using
    fun k => (hR k).directions
  exact Δ.eventually_odd_productTriangle (by decide) (by decide) (by decide) hp hp' hfred hindexF
    (fun k => (hR k).region) hdisj (fun k => (hR k).mem_maximalAtlas)
    (fun k => (hR k).subset_source) h hu hadm hw
    (fun q hq k => ⟨fun hm => hoff q hq (Or.inl (Or.inl (mem_iUnion.2 ⟨k, hm⟩))),
      fun hm => hoff q hq (Or.inl (Or.inr (mem_iUnion.2 ⟨k, hm⟩))),
      fun hm => hoff q hq (Or.inr (mem_iUnion.2 ⟨k, hm⟩))⟩)
    hreg₁ hreg₂ hreg₃ huniq hJ hlim hL hLlim 1 τ τ
    (σa := fun t k => σa k t) (σb := fun t k => σb k t) (σc := fun t k => σc k t)
    (La := fun t k => La k t) (Lb := fun t k => Lb k t) (Lc := fun t k => Lc k t)
    (fun t ht k => e1 k t ht) (fun t ht k => e2 k t ht) (fun t ht k => e3 k t ht) e4 e5 e6
    (fun t ht k => e7 k t ht) (fun t ht k => e8 k t ht) (fun t ht k => e9 k t ht)
    (mx := fun _ => 1) (my := fun _ => 0) (mv := fun _ => 1)
    (fun k => by simpa using e10 k) (fun k => by simpa using e11 k) (fun k => by simpa using e12 k)
    fun _ => rfl

end FloerAnalysis.MultiAnalyticData

end
