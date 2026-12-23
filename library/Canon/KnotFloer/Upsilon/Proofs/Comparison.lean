/-
Υ of a knot from the comparison of CF⁻ with the grid complex.
-/
import Canon.Algebra.Module.GradedModule.GradedTensor
import Canon.KnotFloer.Upsilon
import Canon.KnotFloer.Upsilon.Proofs.GridComplex
import Canon.KnotFloer.Upsilon.Proofs.LevelClass
import Canon.Lemmas.FloerAnalysis.Grid.GridLinkDiagram
import Canon.Lemmas.FloerAnalysis.Grid.OneGeneratorTau
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.KnotDiagramData
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.KnotPointedDiagram
import Canon.Lemmas.FloerAnalysis.Grid.SurfaceDiagram
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.DiagramParts
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.UnmarkedSquare
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.OneGenerator
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.KnotFloer.Upsilon.DataCompact
import Canon.Lemmas.KnotFloer.Upsilon.Function

/-!
# Υ on grid diagrams, from the comparison theorem

The theorem of Manolescu, Ozsváth and Sarkar compares `CF⁻` of a doubly pointed diagram of a knot
with the grid complex.  It carries the classes that define `Υ` to the classes of the levels of the
grid complex, and makes the gradings unique.  So every diagram and generic path gives one
function, piecewise linear and zero at zero, and `-Υ(t) / 2` is the least level with a class of
any grid diagram of the knot.

The comparison is the only hypothesis.

## Main results

* `KnotFloer.IsUpsilon.exists_isFunctionOfComplex_of_hasLevelClass_iff`: the function of a complex
  whose classes are those of a grid diagram.
* `KnotFloer.IsUpsilon.holdsForGenericPath_levelClass`: the classes at a generic path of data.
* `KnotFloer.IsUpsilon.exists_isData`: every knot has data, given the comparison.
* `KnotFloer.isUpsilon_agreement_of_comparison`: the agreement with grid diagrams.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace KnotFloer

namespace IsUpsilon

/-- **The function of a complex whose classes are the level classes of a grid diagram of a knot**:
it is piecewise linear, zero at zero, and minus twice the least level of a class. -/
theorem exists_isFunctionOfComplex_of_hasLevelClass_iff {G : Type} [Finite G]
    {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))} {M : G → ℤ} {A : G → Fin 1 → ℚ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℕ}
    {H : Grid.Diagram n} (hH : H.Presents K) (μ : Fin n)
    (hiff : ∀ t : ℝ, 0 < t → t ≤ 2 → ∀ s,
      IsUpsilon.HasClassBelow δ M A t s ↔ H.HasLevelClass μ t s) :
    ∃ f, IsUpsilon.IsFunctionOfComplex δ M A f ∧ f ∈ piecewiseLinearFunctions 0 2 ∧
      f ⟨0, left_mem_Icc.2 zero_le_two⟩ = 0 ∧
      ∀ t : Icc (0 : ℝ) 2, 0 < (t : ℝ) →
        IsLeast {s | H.HasLevelClass μ t s} (-(f t) / 2) := by
  obtain ⟨c, hc, hd⟩ := (hiff 2 two_pos le_rfl _).2
    (Grid.hasLevelClass_fourBallGenus two_pos le_rfl hH μ)
  obtain ⟨f, hf, -⟩ := existsUnique_isFunctionOfComplex A
    ⟨c, Finsupp.supported_mono (fun e (he : _ ∧ _) => he.1) hc, hd⟩
  have hleast : ∀ t : Icc (0 : ℝ) 2, 0 < (t : ℝ) →
      IsLeast {s | H.HasLevelClass μ t s} (-(f t) / 2) := fun t ht => by
    rw [← show {s | IsUpsilon.HasClassBelow δ M A t s} = {s | H.HasLevelClass μ t s} from
      Set.ext fun s => hiff t ht t.2.2 s]
    exact hf t
  have hpl := hf.mem_piecewiseLinearFunctions
  refine ⟨f, hf, hpl, ?_, hleast⟩
  -- `|f t| ≤ t g` for `0 < t`, and `f` is continuous
  set g : ℝ := (Knot.fourBallGenus K : ℝ)
  have hb : ∀ t : Icc (0 : ℝ) 2, 0 < (t : ℝ) → |f t| ≤ (t : ℝ) * g := fun t ht => by
    have h1 := (hleast t ht).2 (Grid.hasLevelClass_fourBallGenus ht t.2.2 hH μ)
    have h2 := Grid.neg_fourBallGenus_le_of_hasLevelClass ht t.2.2 hH (hleast t ht).1
    rw [abs_le]
    constructor <;> linarith
  have hcl : ∀ t : Icc (0 : ℝ) 2, (t : ℝ) ∈ closure (Ioc (0 : ℝ) 2) := fun t => by
    rw [closure_Ioc two_ne_zero.symm]
    exact t.2
  have h0 : |f ⟨0, left_mem_Icc.2 zero_le_two⟩| ≤ 0 * g := by
    refine ContinuousWithinAt.closure_le (s := {t : Icc (0 : ℝ) 2 | 0 < (t : ℝ)})
      (f := fun t => |f t|) (g := fun t => (t : ℝ) * g) ?_
      hpl.1.abs.continuousWithinAt (by fun_prop) fun t ht => hb t ht
    rw [closure_subtype]
    convert hcl ⟨0, left_mem_Icc.2 zero_le_two⟩ using 2
    ext x
    exact ⟨fun ⟨t, ht, htx⟩ => htx ▸ ⟨ht, t.2.2⟩,
      fun hx => ⟨⟨x, hx.1.le, hx.2⟩, hx.1, rfl⟩⟩
  simpa using h0

end IsUpsilon

/- The comparison theorem for knots: the clauses on diagrams and triples and the two parts. -/
variable (hgrid : ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {n : ℕ}
    (G : Grid.Diagram n) (start : Fin 1 → Fin n), G.PresentsAt start K →
  (∃ (g : ℕ) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (α β : Fin (g + 1 - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w z : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsLinkDiagram g 1 H₁ H₂ α β w z K ∧
      (∀ i, w i ∈ range (K i) ∧ z i ∈ range (K i)) ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) ∧
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
        (_ : IsManifold 𝓘(ℂ) ω S) (ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g 1 H₁ H₂ α β w ι) ∧
    ∀ (g : ℕ) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (α β : Fin (g + 1 - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w z : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsLinkDiagram g 1 H₁ H₂ α β w z K →
      (∀ i, w i ∈ range (K i) ∧ z i ∈ range (K i)) →
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) →
      (∀ i j s t, α i s = β j t → ∃ ε, Manifold3.IsHeegaardCrossing
        (Manifold.sphereOrientation 3) H₁ H₂ (α i) (β j) s t ε) →
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
        (ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (a b : Fin (g + 1 - 1) → Circle → S) (w' z' : Fin 1 → S),
        IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g 1 H₁ H₂ α β w ι →
        (∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) →
        (∀ i, ι (w' i) = w i ∧ ι (z' i) = z i) →
        (∃ (B : Set S) (W : Set (SymmetricProductSpace S (g + 1 - 1)))
          (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
            fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
          (∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B W η J₀) ∧
          MeetsEveryRegion (range ∘ a) (range ∘ b) B ∧
          Disjoint (closure W) (torus (range ∘ a) ∪ torus (range ∘ b))) ∧
        ∀ (B : Set S) (W : Set (SymmetricProductSpace S (g + 1 - 1)))
          (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
            fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
          ∀ hT : (∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B W η J₀),
          MeetsEveryRegion (range ∘ a) (range ∘ b) B →
          Disjoint (closure W) (torus (range ∘ a) ∪ torus (range ∘ b)) →
          HoldsForGenericPath hT fun J =>
            ∃ (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ)
              (A : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → Fin 1 → ℚ),
              ∃ hMA : IsGrading (range ∘ a) (range ∘ b) w' z' J id M A,
              (2 ≤ n → ∀ (d : ℤ) (s : G.Component → ℚ),
                Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
                  GradedModule.GradedTensor (ZMod 2)
                    (fun p : ℤ × (Fin 1 → ℚ) =>
                      hatLinkHomology (range ∘ a) (range ∘ b) w' z' J hMA p.1 p.2)
                    (fun p : ℤ × (Fin 1 → ℚ) =>
                      HeegaardFloer.vSpacePower (fun _ : Fin 1 => n - 1) p.1 p.2)
                    (d, fun i => s (G.comp (start i))))) ∧
              letI := (MvPolynomial.rename start : MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2]
                MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
              Grid.FilteredQuasiIsomorphic
                (fun i : Fin 1 => Pi.single (G.comp (start i)) (1 : ℚ))
                (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
                (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
                  (MvPolynomial (Fin 1) (ZMod 2)))
                ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
                  (MvPolynomial (Fin 1) (ZMod 2)))
                (maslovPiece M)
                (fun s => alexanderLevel id A fun i => s (G.comp (start i)))
                (minusDifferential (range ∘ a) (range ∘ b) w' J))

namespace IsUpsilon

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}
  {G : _root_.Grid.Diagram (m + 2)}

include hgrid in
/-- **The comparison at a generic path of any data**: normalised gradings exist, they are unique,
and the classes below a level are the level classes of the grid diagram. -/
theorem holdsForGenericPath_levelClass {i : Fin (m + 2)} (hG : G.PresentsAt (fun _ => i) K)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
    {a b : Fin d → Set S} {w z : S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
    {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : IsUpsilon.IsData a b w z B V η K) :
    HoldsForGenericPath h.2.2.2 fun J =>
      Finite ↥(torus a ∩ torus b) ∧ ∃ M A,
        IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J id M A ∧
        (∀ t : ℝ, 0 < t → t ≤ 2 → ∀ s,
          IsUpsilon.HasClassBelow (minusDifferential a b (fun _ : Fin 1 => w) J) M A t s ↔
            G.HasLevelClass i t s) ∧
        ∀ M' A', IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J id M' A' →
          M' = M ∧ A' = A := by
  classical
  have : CompactSpace S := h.compactSpace
  obtain ⟨hdiag, hB, hV, hT⟩ := h
  obtain ⟨H₁, H₂, α, β, ι, hknot, hc, ha, hb⟩ := hdiag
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
  obtain ⟨hL, hmem⟩ := FloerAnalysis.Grid.isLinkDiagram_of_isKnotDiagram hknot
  have hwz : ∀ j : Fin 1, ι ((fun _ : Fin 1 => w) j) = ![ι w] j ∧
      ι ((fun _ : Fin 1 => z) j) = ![ι z] j := fun j => by
    rw [Subsingleton.elim j 0]
    exact ⟨rfl, rfl⟩
  have hpt : ∀ j, ![ι w] j ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β) :=
    fun j => hc.isPointed.basepoint_mem j
  have hadm := Link.isAdmissibleDiagram_of_linked Diag.isNull_sphere_three hc.isPointed 0
    fun j => by
      obtain rfl := Subsingleton.elim j 0
      exact ⟨_, _, hpt 0, hpt 0,
        mem_connectedComponentIn ⟨(hpt 0).1, fun h => (hpt 0).2 (Or.inl h)⟩,
        mem_connectedComponentIn ⟨(hpt 0).1, fun h => (hpt 0).2 (Or.inr h)⟩,
        mem_connectedComponentIn ⟨(hpt 0).1, fun h => (hpt 0).2 (Or.inl h)⟩,
        mem_connectedComponentIn ⟨(hpt 0).1, fun h => (hpt 0).2 (Or.inr h)⟩⟩
  have hgen := ((hgrid K G (fun _ => i) hG).2 d H₁ H₂ α β ![ι w] ![ι z] hL
    (fun j => Subsingleton.elim (0 : Fin 1) j ▸ hmem j) hadm hc.exists_crossing S ι la lb
    (fun _ => w) (fun _ => z) hc hl hwz).2 B V η hT hB hV
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- no circles: one generator
    have hsub : Subsingleton ↥(torus (range ∘ la) ∩ torus (range ∘ lb)) :=
      FloerAnalysis.Grid.subsingleton_torus_inter_zero _ _
    obtain ⟨U, hU, hUd, hUP⟩ := hgen
    refine ⟨U, hU, hUd, fun J hJ => ⟨inferInstance, ?_⟩⟩
    obtain ⟨M, A, hMA, -, hroof⟩ := hUP J hJ
    obtain ⟨h0, -, hM0, hA0⟩ := MinusLaws.eq_zero_of_subsingleton hMA
    refine ⟨M, A, hMA, fun t ht ht2 => hasClassBelow_iff_hasLevelClass hG.presents i
      (fun s c _ => ?_) (fun e c _ => ?_) (fun c _ x _ => ?_) hroof ht ht2, fun M' A' h' => ?_⟩
    · rw [h0]; exact Submodule.zero_mem _
    · rw [h0]; exact AddSubgroup.zero_mem _
    · rw [h0]; rfl
    · obtain ⟨-, -, hM', hA'⟩ := MinusLaws.eq_zero_of_subsingleton h'
      exact ⟨funext fun x => (hM' x).trans (hM0 x).symm,
        funext fun x => (hA' x).trans (hA0 x).symm⟩
  -- the diagram on the Riemann surface
  have hd' : 0 < d + 1 - 1 := by omega
  have hknot' : Manifold3.IsKnotDiagram d 1 H₁ H₂ α β ![ι w]
      (ι ∘ fun _ : Fin 1 => z) K := by
    rwa [show (ι ∘ fun _ : Fin 1 => z) = ![ι z] from funext fun j => (hwz j).2]
  let D := PointedDiagram.ofComplex (w' := fun _ => w) hc hd' hl fun j => (hwz j).1
  let P : NearlySymmetricData D := ⟨B, V, η, hT.elim fun _ h => h.1, hB⟩
  have hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) (fun _ => z) K :=
    FloerAnalysis.Grid.isKnotDiagramOf_ofComplex hc hd' hl (fun j => (hwz j).1) hknot'
  have : Subsingleton (Fin D.k) := inferInstanceAs (Subsingleton (Fin 1))
  have hvp : D.VanishesOnPeriodic (Set.finite_range fun _ : Fin D.k => z).toFinset :=
    FloerAnalysis.Grid.vanishesOnPeriodic_of_isKnotDiagramOf_sphere rfl hK
  have hoff : z ∈ offCurves (range ∘ la) (range ∘ lb) :=
    PointedDiagram.VanishesOnPeriodic.mem_offCurves hvp
      ((Set.Finite.mem_toFinset _).2 ⟨(0 : Fin 1), rfl⟩)
  have hpath : P.HoldsForGenericPath fun J => P.IsPath J :=
    ⟨univ, IsGδ.univ, dense_univ, fun J _ => J.2.1⟩
  have hsq := Link.holdsForGenericPath_sq_single_eq (D := D) (0 : Fin 1) P hV rfl hK
  obtain ⟨U, hU, hUd, hUP⟩ := hgen.and_of_compactSpace (hpath.and_of_compactSpace hsq)
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨⟨M, A, hMA, htilde, hroof⟩, hJp, hJsq⟩ := hUP J hJ
  have hfin : Finite ↥(torus (range ∘ la) ∩ torus (range ∘ lb)) := D.finite_generator
  obtain ⟨hLv, hMv⟩ := differential_mem (D := D) P hoff hJp hMA
  refine ⟨hfin, M, A, hMA, fun t ht ht2 => hasClassBelow_iff_hasLevelClass hG.presents i
    hLv hMv (sq_single_eq_zero_of_cycle hJsq) hroof ht ht2, fun M' A' h' => ?_⟩
  exact eq_of_tensor hG.presents (D := D) (i₀ := (0 : Fin 1)) hK hoff hMA (htilde (by omega)) h'

omit m G

include hgrid in
/-- **Every knot has data for Υ**, given the comparison theorem. -/
theorem exists_isData
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (a b : Fin d → Set S) (w z : S) (B : Set S)
      (V : Set (SymmetricProductSpace S d))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      IsUpsilon.IsData a b w z B V η K := by
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨start, hs⟩ := Grid.Diagram.presents_iff_exists_presentsAt.1 hG
  obtain ⟨⟨g, H₁, H₂, α, β, w, z, hd, hwz, hadm, S, _, _, _, ι, hc⟩, hall⟩ :=
    hgrid K G start hs
  have hι := hc.complexStructure.isEmbedding
  have : T2Space S := hι.t2Space
  have : RiemannSurface S := { toIsManifold := inferInstance, toT2Space := inferInstance }
  obtain ⟨la, lb, w', hl, hw⟩ := FloerAnalysis.PointedDiagram.exists_lifts_of_isComplex hc
  have : Nonempty S := ⟨w' 0⟩
  have hz : z 0 ∈ range ι := by
    rw [hc.complexStructure.range_eq]
    exact (hd.carrier_inter.superset (Or.inr (mem_range_self 0))).2
  obtain ⟨z₀, hz₀⟩ := hz
  obtain ⟨⟨B, V, η, hT, hB, hV⟩, -⟩ := hall g H₁ H₂ α β w z hd hwz hadm hc.exists_crossing S ι
    la lb w' (fun _ => z₀) hc hl fun i => ⟨hw i, by rw [Fin.fin_one_eq_zero i]; exact hz₀⟩
  have hwe : (![ι (w' 0)] : Fin 1 → _) = w := funext fun i => by
    rw [Fin.fin_one_eq_zero i]; exact hw 0
  have hze : (![ι z₀] : Fin 1 → _) = z := funext fun i => by
    rw [Fin.fin_one_eq_zero i]; exact hz₀
  refine ⟨S, _, _, _, _, g, range ∘ la, range ∘ lb, w' 0, z₀, B, V, η,
    ⟨H₁, H₂, α, β, ι, ?_, ?_, fun k => ?_, fun k => ?_⟩, hB, hV, hT⟩
  · rw [hwe, hze]
    exact ⟨hd.isPointed, fun i => by
      obtain ⟨c, c', h⟩ := hd.crosses i
      rw [Fin.fin_one_eq_zero c, Fin.fin_one_eq_zero c'] at h
      exact h, hd.disjoint_basepoints, hd.carrier_inter, hd.lower_arcs, hd.upper_arcs⟩
  · rw [hwe]
    exact hc
  · rw [show α k = ι ∘ la k from funext fun u => ((hl k u).1).symm, range_comp,
      preimage_image_eq _ hι.injective]
    rfl
  · rw [show β k = ι ∘ lb k from funext fun u => ((hl k u).2).symm, range_comp,
      preimage_image_eq _ hι.injective]
    rfl

end IsUpsilon

include hgrid in
/-- **The agreement of `Υ` with grid diagrams**, given the comparison theorem. -/
theorem isUpsilon_agreement_of_comparison
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {n : ℕ}
    (G : Grid.Diagram n) (μ : Fin n) (hG : G.Presents K) :
    (∃ f, IsUpsilon K f) ∧ ∀ f, IsUpsilon K f →
      f ∈ piecewiseLinearFunctions 0 2 ∧ f ⟨0, left_mem_Icc.2 zero_le_two⟩ = 0 ∧
        ∀ t : Icc (0 : ℝ) 2, 0 < (t : ℝ) →
          IsLeast {s | G.HasLevelClass μ t s} (-(f t) / 2) := by
  obtain ⟨start, hs⟩ := Grid.Diagram.presents_iff_exists_presentsAt.1 hG
  obtain ⟨i, rfl⟩ : ∃ i, start = fun _ : Fin 1 => i :=
    ⟨start 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  -- one column serves for every column
  have hμ : ∀ t : ℝ, 0 < t → t ≤ 2 → ∀ s, G.HasLevelClass i t s ↔ G.HasLevelClass μ t s :=
    fun t ht ht2 s => Grid.hasLevelClass_iff_of_presents ht ht2 hG hG i μ s
  obtain ⟨S, i₁, i₂, i₃, i₄, d, a, b, w, z, B, V, η, hdata⟩ :=
    IsUpsilon.exists_isData hgrid K
  have hgen := IsUpsilon.holdsForGenericPath_levelClass hgrid hs hdata
  obtain ⟨J, hfin, M, A, -, hcl, -⟩ := hgen.exists_path
  obtain ⟨f, -, -, hf0, hfl⟩ :=
    IsUpsilon.exists_isFunctionOfComplex_of_hasLevelClass_iff hG μ
      fun t ht ht2 s => (hcl t ht ht2 s).trans (hμ t ht ht2 s)
  refine ⟨⟨f, ⟨S, i₁, i₂, i₃, i₄, d, a, b, w, z, B, V, η, hdata⟩, ?_⟩, fun g hg => ?_⟩
  · intro S' j₁ j₂ j₃ j₄ d' a' b' w' z' B' V' η' h'
    obtain ⟨U, hU, hUd, hP⟩ := IsUpsilon.holdsForGenericPath_levelClass hgrid hs h'
    refine ⟨U, hU, hUd, fun J' hJ' => ?_⟩
    obtain ⟨hfin', M', A', hMA', hcl', -⟩ := hP J' hJ'
    obtain ⟨f', hf', -, hf0', hfl'⟩ :=
      IsUpsilon.exists_isFunctionOfComplex_of_hasLevelClass_iff hG μ
        fun t ht ht2 s => (hcl' t ht ht2 s).trans (hμ t ht ht2 s)
    refine ⟨M', A', hMA', ?_⟩
    convert hf'
    funext t
    rcases t.2.1.eq_or_lt with ht | ht
    · rw [show t = ⟨0, left_mem_Icc.2 zero_le_two⟩ from Subtype.ext ht.symm, hf0, hf0']
    · linarith [(hfl t ht).unique (hfl' t ht)]
  · have := hdata.compactSpace
    obtain ⟨J', ⟨M₁, A₁, hMA₁, hg₁⟩, hfin₁, M₂, A₂, -, hcl₂, huniq⟩ :=
      ((hg.2 S i₁ i₂ i₃ i₄ d a b w z B V η hdata).and_of_compactSpace hgen).exists_path
    obtain ⟨rfl, rfl⟩ := huniq M₁ A₁ hMA₁
    obtain ⟨f₁, hf₁, hpl, h0, hl⟩ :=
      IsUpsilon.exists_isFunctionOfComplex_of_hasLevelClass_iff hG μ
        fun t ht ht2 s => (hcl₂ t ht ht2 s).trans (hμ t ht ht2 s)
    rw [hg₁.unique hf₁]
    exact ⟨hpl, h0, hl⟩

end KnotFloer
