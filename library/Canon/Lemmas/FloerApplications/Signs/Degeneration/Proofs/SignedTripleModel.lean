/-
Lemmas only: small product triangles of cut systems give cancelling signed counts.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.BandPairVanishing
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.ClassBreakings
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedSquare
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedVanishing
import Canon.Lemmas.FloerApplications.Signs.Degeneration.SignedTriangle
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.Systems
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.TriangleLaws
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs

/-!
# Signed triangle models of three systems

Three cut systems whose lines follow one another counterclockwise at their common tuple give a
pushed triple, a diagram of three families with one basepoint, and regular paths and a regular
family on it with an odd number of triangles of one exponent.  A system of orientations of tamed
triangles gives these triangles signs and makes the signs over every class of index one cancel, so
the signed degeneration counts at the three corners add up.

## Main results

* `FarFloer.Signs.Degeneration.exists_signed_realisations`: the triangle law.
* `FarFloer.Signs.Degeneration.signedFull_eq_zero`: the signed count of a diagram with one
  basepoint vanishes.
-/

open Set Function Metric HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs.Degeneration

open FloerAnalysis.MinusParity in
/-- **The triangle law of the signed count**: a small product triangle has realisations with
systems whose counts add up. -/
theorem exists_signed_realisations
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] [ConnectedSpace F] {n : ℕ} (hn : 0 < n)
    (o : Canon.ManifoldOrientation (𝓡 2) F) (C : Target)
    (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface) (he : IsPositive o e)
    (hC : _root_.Surface.IsOfType C.Surface n 0 0)
    (α β γ : Fin n → Canon.SimpleClosedCurve (𝓡 2) F) (Z : Fin n → F)
    (hab : IsTransversePair α β Z) (hbc : IsTransversePair β γ Z) (hac : IsTransversePair α γ Z)
    (hpts : ∀ i j k, (α i).range ∩ (β j).range ∩ (γ k).range ⊆ range Z)
    (hturn : HasOneTurn o α β γ Z) :
    ∃ (R : Realisation (fun C a b J => IsDiagramPath C a b J) o α β Z)
      (R₁ : Realisation (fun C a b J => IsDiagramPath C a b J) o β γ Z)
      (R₂ : Realisation (fun C a b J => IsDiagramPath C a b J) o α γ Z)
      (s : TamedSystem R.a R.b) (s₁ : TamedSystem R₁.a R₁.b) (s₂ : TamedSystem R₂.a R₂.b)
      (u v : ℤ), IsUnit u ∧ IsUnit v ∧
      signedFull R₂.a R₂.b s₂ R₂.J R₂.x =
        u * signedFull R.a R.b s R.J R.x + v * signedFull R₁.a R₁.b s₁ R₁.J R₁.x := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨e₁, e₂, a, b, c, θ, G, g, he₁, he₂, ha, hb, hc, hA, hB, hB₁, hC₁, hA₂, hC₂, xab, xbc,
    xac, ca, cb, cc, hempty, -, hP, z₀, z₁, z₂⟩ := exists_pushedTriple he hab hbc hac hpts hturn
  have hθ := hP.pos
  set w₀ := G ⟨0, hn⟩ (-θ, θ)
  have hwa : w₀ ∉ ⋃ j, range (a j) := fun hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    have := ((hP.mem_first _ j _).1 hj).2
    simp at this
    linarith
  have hwb : w₀ ∉ ⋃ j, range (b j) := fun hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    have := ((hP.mem_second _ j _).1 hj).2
    simp at this
    linarith
  have hwc : w₀ ∉ ⋃ j, range (c j) := fun hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    have := ((hP.mem_third _ j (-θ, θ) ⟨le_rfl, by dsimp only; linarith⟩).1 hj).2
    simp at this
    linarith
  have key : ∀ i j l s : Fin 3, i ≠ j → j ≠ l → i ≠ l → s = i ∨ s = j ∨ s = l := by decide
  let D : MultiDiagram 3 :=
    { two_le := by norm_num
      genus := n
      k := 1
      d := n
      d_add_one := rfl
      d_pos := hn
      Surface := C.Surface
      isOfType := hC
      curve := ![a, b, c]
      w := fun _ => w₀
      curve_isSmoothEmbedding := fun i => by fin_cases i; exacts [ha, hb, hc]
      curve_disjoint := fun i => by
        fin_cases i
        exacts [hA.isCurveFamily.disjoint, hB.isCurveFamily.disjoint, hC₁.isCurveFamily.disjoint]
      transverse := fun i j hij => by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
        exacts [xab, xac, MOV.crosses_symm xab, xbc, MOV.crosses_symm xac, MOV.crosses_symm xbc]
      no_triple_point := fun i j l hij hjl hil k₁ k₂ k₃ =>
        eq_empty_iff_forall_notMem.2 fun q ⟨⟨h1, h2⟩, h3⟩ => by
          have hmem : ∀ s, ∃ k, q ∈ range (![a, b, c] s k) := fun s => by
            rcases key i j l s hij hjl hil with rfl | rfl | rfl
            exacts [⟨k₁, h1⟩, ⟨k₂, h2⟩, ⟨k₃, h3⟩]
          obtain ⟨p₁, q₁⟩ := hmem 0
          obtain ⟨p₂, q₂⟩ := hmem 1
          obtain ⟨p₃, q₃⟩ := hmem 2
          exact (hempty p₁ p₂ p₃).le ⟨⟨q₁, q₂⟩, q₃⟩
      w_injective := fun s t _ => Subsingleton.elim s t
      w_notMem := fun _ i => by fin_cases i; exacts [hwa, hwb, hwc]
      component := fun i p hp => by
        refine ⟨0, ?_, fun m _ => Subsingleton.elim m 0⟩
        fin_cases i
        · show w₀ ∈ connectedComponentIn (⋃ j, range (a j))ᶜ p
          rwa [ca.isPreconnected.connectedComponentIn hp]
        · show w₀ ∈ connectedComponentIn (⋃ j, range (b j))ᶜ p
          rwa [cb.isPreconnected.connectedComponentIn hp]
        · show w₀ ∈ connectedComponentIn (⋃ j, range (c j))ᶜ p
          rwa [cc.isPreconnected.connectedComponentIn hp] }
  have hP' : IsPushedTriple θ (D.curve 0) (D.curve 1) (D.curve 2) G g := hP
  have hw : range D.w ⊆ offTriangles D θ G := by
    rintro _ ⟨-, rfl⟩
    refine ⟨fun hm => ?_, ?_⟩
    · obtain ⟨k, q, hq, hk⟩ := mem_iUnion.1 hm
      have e' := congrArg (g k) hk
      obtain rfl : k = ⟨0, hn⟩ := by_contra fun hne =>
        disjoint_left.1 (hP.disjoint hne) ⟨q, hk⟩ (mem_range_self _)
      rw [hP.left_inv, hP.left_inv] at e'
      subst e'
      linarith [(mem_of_mem_wedge hθ hq).1.1]
    · exact hP'.notMem_familySet ⟨le_rfl, by dsimp only; linarith⟩
        (by dsimp only; linarith) (by dsimp only; linarith) (by dsimp only; linarith)
  obtain ⟨Δ⟩ := D.nonempty_multiAnalyticData
  obtain ⟨q, w, -, hwr⟩ := Δ.marked_finite_and_off.1.fin_param
  have h3 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨J, K, x, y, v, k, hJ₁, hJ₂, hJ₃, hK, hx, hy, hv, hodd⟩ :=
    exists_odd_triangles hP' hw Δ hwr
  obtain ⟨m, em, hem⟩ := Δ.exists_isStripTarget
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  -- a system of tamed triangles, read on the paths of the data
  have hang : ∀ i k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.curve i k (Circle.exp θ) :=
    fun i k => (D.curve_isSmoothEmbedding i k).contMDiff.comp contMDiff_circleExp
  obtain ⟨Oab, Obc, Oac, hO⟩ := hasTamedTriangleSystems D.Surface D.d (D.curve 0) (D.curve 1)
    (D.curve 2) hn (D.no_triple_point 0 1 2 h01 h12 h02) (D.isCurveFamily_curve 0)
    (D.isCurveFamily_curve 1) (D.isCurveFamily_curve 2) (D.transverse 0 1 h01)
    (D.transverse 1 2 h12) (D.transverse 0 2 h02) (hang 0) (hang 1) (hang 2)
  have t₁ := fun P (h : (Δ.pairData 0 1 h01).IsPath P) => isTamedPath_of_isPath h
  have t₂ := fun P (h : (Δ.pairData 1 2 h12).IsPath P) => isTamedPath_of_isPath h
  have t₃ := fun P (h : (Δ.pairData 0 2 h02).IsPath P) => isTamedPath_of_isPath h
  obtain ⟨G', ⟨O⟩⟩ := hO _ _ _ (t₁ _ hJ₁.path) (t₂ _ hJ₂.path) (t₃ _ hJ₃.path)
  let Or := (restrictTriangle O t₁ t₂ t₃).restrict (G' := ∅) subset_rfl fun _ hx => hx.elim
  obtain ⟨-, T, -, hfam⟩ := id hK
  have hK𝒦 : IsTamedTriangleFamily (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))
      (torus (range ∘ D.curve 2)) K :=
    isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve 0) (D.isCurveFamily_curve 1)
      (D.isCurveFamily_curve 2) (hang 0) (hang 1) (hang 2) hfam
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨met⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  have hfred := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholm h01 h12 h02 hJ₁.path hJ₂.path hJ₃.path h3 h3' T
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex h01 h12 h02 hJ₁.path hJ₂.path hJ₃.path h3 h3' T
  have : Subsingleton (Fin D.k) := Fin.subsingleton_one
  have hcharts := Δ.hasBoundedCharts_of_isRegularFamily (0 : Fin 1) h01 h12 h02 h3 h3' hJ₁ hJ₂ hJ₃
    hindex hK met hem le_rfl
  have hin := Δ.triangleInputs_of_charts h01 h12 h02 h3 h3' hJ₁ hJ₂ hJ₃ hfred hindex hK rfl hwr
    met hem hcharts
  have hs := hasSignedClassBreakings_of_charts Δ h01 h12 h02 h3 h3' hJ₁ hJ₂ hJ₃ hK rfl met hem
    hcharts Or hK𝒦
  have : Finite (D.Generator 0 1) := (D.pair 0 1 h01).finite_generator
  have : Finite (D.Generator 1 2) := (D.pair 1 2 h12).finite_generator
  have : Finite (D.Generator 0 2) := (D.pair 0 2 h02).finite_generator
  have := hin.finite x y v k
  have hsum := signedFull_add_eq_of_triangles (D.isCurveFamily_curve 0) (D.isCurveFamily_curve 1)
    (D.isCurveFamily_curve 2) (D.transverse 0 1 h01) (D.transverse 1 2 h12)
    (D.transverse 0 2 h02)
    ((Δ.pairData 0 1 h01).squareInputs h3 h3' hJ₁.path hJ₁.isMinusRegular rfl hwr)
    ((Δ.pairData 1 2 h12).squareInputs h3 h3' hJ₂.path hJ₂.isMinusRegular rfl hwr)
    ((Δ.pairData 0 2 h02).squareInputs h3 h3' hJ₃.path hJ₃.isMinusRegular rfl hwr)
    (hasSignedPairs_of_isMinusRegular (Δ.pairData 0 1 h01) rfl h3 h3' hJ₁.path
      hJ₁.isMinusRegular (fun _ h => h) _)
    (hasSignedPairs_of_isMinusRegular (Δ.pairData 1 2 h12) rfl h3 h3' hJ₂.path
      hJ₂.isMinusRegular (fun _ h => h) _)
    (hasSignedPairs_of_isMinusRegular (Δ.pairData 0 2 h02) rfl h3 h3' hJ₃.path
      hJ₃.isMinusRegular (fun _ h => h) _)
    hin hs (x := x) (y := y) (v := v) k
    (finsum_ne_zero_of_odd (fun t => triangleSign_eq_one_or Or
      (exists_hasTriangleSign_of_isRegularFamily Δ h01 h12 h02 h3 h3' hJ₁ hJ₂ hJ₃ hK Or hK𝒦
        t.1.1.2 t.1.2.2))
      (Nat.not_even_iff_odd.1 fun he => hodd (ZMod.natCast_eq_zero_iff_even.2 he)))
  have hread := fun {i j : Fin 3} (hij : i ≠ j) (hJ : (Δ.pairData i j hij).IsPath (J i j))
      (o : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)))
      (o' : TamedSystem (D.curve i) (D.curve j)) z =>
    signedFull_eq_of_orientations (Δ.pairData i j hij) hJ (fun _ h => h)
      (fun _ h => isTamedPath_of_isPath h) o o' z
  have hsum' := (congrArg₂ (· + ·) (hread h01 hJ₁.path _ Oab x)
    (hread h12 hJ₂.path _ Obc y)).trans (hsum.trans (hread h02 hJ₃.path _ Oac v).symm)
  exact ⟨⟨C, e, he, a, b, hA, hB, xab, J 0 1,
      .intro (D.pair 0 1 h01) rfl (Δ.pairData 0 1 h01) _ hJ₁.path hJ₁.isMinusRegular, x,
      hx.trans (congrArg SymmetricProductSpace.mk (funext fun i => (z₀ i).symm))⟩,
    ⟨C, e₁, he₁, b, c, hB₁, hC₁, xbc, J 1 2,
      .intro (D.pair 1 2 h12) rfl (Δ.pairData 1 2 h12) _ hJ₂.path hJ₂.isMinusRegular, y,
      hy.trans (congrArg SymmetricProductSpace.mk (funext fun i => (z₁ i).symm))⟩,
    ⟨C, e₂, he₂, a, c, hA₂, hC₂, xac, J 0 2,
      .intro (D.pair 0 2 h02) rfl (Δ.pairData 0 2 h02) _ hJ₃.path hJ₃.isMinusRegular, v,
      hv.trans (congrArg SymmetricProductSpace.mk (funext fun i => (z₂ i).symm))⟩,
    Oab, Obc, Oac, 1, 1, isUnit_one, isUnit_one, hsum'.symm.trans
      (congrArg₂ (· + ·) (one_mul _).symm (one_mul _).symm)⟩

/-- **The signed degeneration count of a diagram with one basepoint vanishes**, for every system
of orientations. -/
theorem signedFull_eq_zero [Fact (1 ≤ (3 : ℝ≥0∞))] {D : PointedDiagram} (hk : D.k = 1)
    (A : AnalyticData D) {J : D.target.Path D.d} (hJ : A.IsPath J) (hreg : D.IsMinusRegular 3 J)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (x : D.Generator) : signedFull D.lower D.upper o J x = 0 :=
  signedFull_eq_zero_of_triangleLaw exists_signed_realisations hk A hJ hreg h𝒥 o x

end FarFloer.Signs.Degeneration

end
