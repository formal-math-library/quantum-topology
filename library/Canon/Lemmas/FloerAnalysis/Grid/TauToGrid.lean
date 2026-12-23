/-
A value of the τ-invariant is the grid τ-invariant.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Grid.GradingUnique
import Canon.Lemmas.FloerAnalysis.Grid.OneGeneratorTau
import Canon.Lemmas.FloerAnalysis.Grid.RegionBasepoints
import Canon.Lemmas.FloerAnalysis.Grid.SurfaceDiagram
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# A value of τ is the grid τ-invariant

A value of `τ(K)` is read on some doubly pointed diagram with data whose marked points need not
contain the basepoints.  After the basepoint is moved to the marked point of its region the data
are analytic data, so independence of the data compares the diagram with data containing both
points, for which the comparison with a grid diagram applies.

The theorems that this rests on are hypotheses: the comparison with the grid diagram, the classes
joining the generators, admissibility, and independence of the data.

## Main results

* `FloerAnalysis.Grid.exists_areEquivalent_grid`: generic paths of data whose points meet the
  region of the basepoint give a hat complex equivalent to that of the grid diagram.
* `FloerAnalysis.Grid.isHatTau_of_isTau`: a value of `τ(K)` is `τ(G)`.
-/

open Set HeegaardFloer KnotFloer
open GridConcordance (tildeComplex wPower shiftComplex)
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

/-- Moving the basepoints inside their regions keeps equivalences of hat complexes. -/
theorem areEquivalent_of_moveBasepoints (D : PointedDiagram) (w' : Fin D.k → D.Surface)
    (hw' : ∀ i, w' i ∈
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i))
    {J J' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {z z' : Finset D.Surface}
    (h : AreHatEquivalent (moveBasepoints D w' hw') J z (moveBasepoints D w' hw') J' z') :
    AreHatEquivalent D J z D J' z' := by
  have hp : ∀ {I I' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
      {u u' : Finset D.Surface},
      HasFilteredPartners (moveBasepoints D w' hw') I u (moveBasepoints D w' hw') I' u' →
        HasFilteredPartners D I u D I' u' := by
    intro I I' u u' hu hv
    obtain ⟨hv', ⟨B, hB⟩, hall⟩ := hu ((vanishesOnPeriodic_moveBasepoints D w' hw' u).2 hv)
    refine ⟨(vanishesOnPeriodic_moveBasepoints D w' hw' u').1 hv', ⟨B, (isLevel_moveBasepoints D w' hw' u B).1 hB⟩, fun B hB => ?_⟩
    obtain ⟨B', hB', e⟩ := hall B ((isLevel_moveBasepoints D w' hw' u B).2 hB)
    rw [hatDifferential_moveBasepoints D w' hw' I, hatDifferential_moveBasepoints D w' hw' I',
      hasDegreeDifference_moveBasepoints D w' hw'] at e
    exact ⟨B', (isLevel_moveBasepoints D w' hw' u' B').1 hB', e⟩
  refine ⟨?_, hp h.2.1, hp h.2.2⟩
  have e := h.1
  rw [hatDifferential_moveBasepoints D w' hw' J, hatDifferential_moveBasepoints D w' hw' J',
    hasDegreeDifference_moveBasepoints D w' hw'] at e
  exact e

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}
  {G : Diagram (m + 1)}
  (hcmp : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
    ∀ data : AnalyticData D, data.HoldsForGenericPath fun J =>
      ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
        IsHatComplex D J (Set.finite_range z).toFinset C ∧
        (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
        (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
  (hindep : ∀ (D D' : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface), D.IsPointedDiffeomorphism D' e →
    D.IsAdmissible → ∀ (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) →
      AreHatEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding))
  (hadm : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K →
    D.IsAdmissible ∧ D.VanishesOnPeriodic (Set.finite_range z).toFinset)

include hcmp hindep hadm in
/-- **The comparison at generic paths of given data.** -/
theorem exists_areEquivalent_grid (D : PointedDiagram) (hk : D.k = 1)
    (z : Fin D.k → D.Surface) (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K)
    (A : NearlySymmetricData D) (hA : Disjoint (closure A.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    A.HoldsForGenericPath fun J => ∃ (J' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
        (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
      IsHatComplex D J' (Set.finite_range z).toFinset C ∧
        (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ) ∧
        AreHatEquivalent D J (Set.finite_range z).toFinset D J' (Set.finite_range z).toFinset := by
  obtain ⟨hD, hz⟩ := hadm D z hk hK
  set Z := (Set.finite_range z).toFinset
  obtain ⟨w', hw'A, hw'⟩ := exists_marked_mem_region D A
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D
  obtain ⟨A₃, hA₃, hV₃, -, -⟩ := A.exists_refinement A₀.toNearlySymmetricData
  have hcl₃ : Disjoint (closure A₃.nearDiagonal)
      (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) := by
    rw [hV₃, closure_union]
    exact disjoint_union_left.2 ⟨hA, A₀.disjoint_closure⟩
  let D' := moveBasepoints D w' hw'
  let a : AnalyticData D' :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      isData := A.isData
      meetsEveryRegion := A.meetsEveryRegion
      disjoint_closure := hA
      w_mem := hw'A }
  let a₃ : AnalyticData D' :=
    { marked := A₃.marked
      nearDiagonal := A₃.nearDiagonal
      metric := A₃.metric
      isData := A₃.isData
      meetsEveryRegion := A₃.meetsEveryRegion
      disjoint_closure := hcl₃
      w_mem := fun i => hA₃.symm ▸ Or.inl (hw'A i) }
  let d₃ : AnalyticData D :=
    { A₃ with disjoint_closure := hcl₃, w_mem := fun i => hA₃.symm ▸ Or.inr (A₀.w_mem i) }
  have hid : Z.map (Diffeomorph.refl 𝓘(ℝ, ℂ) D'.Surface ∞).toEquiv.toEmbedding = Z := by
    ext
    simp
  obtain ⟨P, P₃, hP, hP₃, he⟩ := hindep D' D' (Diffeomorph.refl 𝓘(ℝ, ℂ) D'.Surface ∞)
    (BP.isPointedDiffeomorphism_refl D') ((isAdmissible_moveBasepoints D w' hw').2 hD) a a₃ Z
    fun p hp i => ⟨fun h => hz.mem_offCurves hp (Or.inl (mem_iUnion.2 ⟨i, h⟩)),
      fun h => hz.mem_offCurves hp (Or.inr (mem_iUnion.2 ⟨i, h⟩))⟩
  -- one path of the refined data serves both properties
  have hboth : A₃.HoldsForGenericPath fun J => ∀ b : Bool, bif b then P₃ J else
      ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ), IsHatComplex D J Z C ∧
        (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
        (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ) :=
    A₃.holdsForGenericPath_forall fun b => by
      cases b
      · exact hcmp D z hk hK hD d₃
      · exact hP₃
  obtain ⟨J', -, -, hJ'⟩ := A₃.exists_generic_near_complexStructure hboth Filter.univ_mem
  obtain ⟨C, μ, κ, hC, -, e⟩ := hJ' false
  obtain ⟨U, hU, hUd, hUP⟩ := hP
  refine ⟨U, hU, hUd, fun J hJ => ⟨J', C, μ, κ, hC, e, areEquivalent_of_moveBasepoints D w' hw' ?_⟩⟩
  have h := he _ J' (hUP J hJ) (hJ' true)
  rw [hid] at h
  exact h

variable
  (hconn : ∀ D : PointedDiagram, D.k = 1 → D.IsDiagramOf (Manifold.sphereOrientation 3 :
      Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
    ∀ x y : D.Generator,
      ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ),
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ c)
  (hzero : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    (a b : Fin 0 → Set S) (w z : S),
    IsKnotFilteredComplex.IsDiagramOf a b w z K → G.IsHatTau 0)

include hcmp hindep hadm hconn hzero in
/-- **A value of `τ(K)` is `τ(G)`.** -/
theorem isHatTau_of_isTau (hG : G.Presents K') {t : ℤ} (h : IsTau K t) : G.IsHatTau t := by
  classical
  obtain ⟨S, _, _, _, _, d, a, b, w, z, B, V, η, hdiag, hB, hV, hT, hpath⟩ := h
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have := subsingleton_torus_inter_zero a b
    obtain ⟨J₀, hdata, -⟩ := id hT
    obtain ⟨U, -, hU, hUP⟩ := hpath
    have : Nonempty (nearlySymmetricPaths SymmetricProductSpace.mk V η
        {F | IsNearlySymmetric a b B V η F}) :=
      ⟨⟨_, ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdata.2.2.2.1 η,
        fun _ _ => ⟨hdata, ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdata.2.2.2.1 η⟩⟩⟩
    obtain ⟨J, hJU⟩ := hU.nonempty
    have hJ := hUP J hJU
    rw [ofPath_eq_zero_of_subsingleton hJ]
    exact hzero S a b w z hdiag
  obtain ⟨H₁, H₂, α, β, ι, hknot, hc, ha, hb⟩ := hdiag
  -- the diagram on the Riemann surface
  have hw : ι ∘ ![w] = ![ι w] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hz : ι ∘ ![z] = ![ι z] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [← hw] at hc hknot
  rw [← hz] at hknot
  obtain ⟨la, lb, -, hl, -⟩ := PointedDiagram.exists_lifts_of_isComplex hc
  have hι := hc.complexStructure.isEmbedding.injective
  obtain rfl : a = range ∘ la := funext fun k => by
    rw [ha, show α k = ι ∘ la k from funext fun u => ((hl k u).1).symm, range_comp,
      preimage_image_eq _ hι]
    rfl
  obtain rfl : b = range ∘ lb := funext fun k => by
    rw [hb, show β k = ι ∘ lb k from funext fun u => ((hl k u).2).symm, range_comp,
      preimage_image_eq _ hι]
    rfl
  let D := PointedDiagram.ofComplex (w' := ![w]) hc hd hl fun _ => rfl
  let A : NearlySymmetricData D := ⟨B, V, η, hT.elim fun _ h => h.1, hB⟩
  have hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) ![z] K :=
    isKnotDiagramOf_ofComplex hc hd hl (fun _ => rfl) hknot
  have hgen : A.HoldsForGenericPath fun J => ∀ i : Bool, bif i then
      IsTau.OfPath (range ∘ la) (range ∘ lb) w z J t else
      ∃ (J' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
          TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
          (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
        IsHatComplex D J' (Set.finite_range ![z]).toFinset C ∧
          (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ) ∧
          AreHatEquivalent D J (Set.finite_range ![z]).toFinset D J'
            (Set.finite_range ![z]).toFinset :=
    A.holdsForGenericPath_forall fun i => by
      cases i
      · exact exists_areEquivalent_grid hcmp hindep hadm D rfl ![z] hK A hV
      · exact hpath
  obtain ⟨J, -, -, hJ⟩ := A.exists_generic_near_complexStructure hgen Filter.univ_mem
  obtain ⟨M, A', hMA, ht⟩ := hJ true
  obtain ⟨J', C, μ, κ, hC, e, heq⟩ := hJ false
  have : Subsingleton (Fin D.k) := inferInstanceAs (Subsingleton (Fin 1))
  have hvp := (hadm D ![z] rfl hK).2
  have hconnD := hconn D rfl (by obtain ⟨X, Y, i, hi, -⟩ := hK; exact ⟨X, Y, i, hi⟩)
  have hZ : (Set.finite_range ![z]).toFinset = {z} :=
    finite_range_toFinset_eq (D := D) (0 : Fin 1) ![z]
  rw [hZ] at hC heq hvp
  exact (isLeastLevel_iff_isHatTau (D := D) (0 : Fin 1) hG hC e heq hvp hvp hconnD hconnD
    hMA t).1 ht

end FloerAnalysis.Grid
