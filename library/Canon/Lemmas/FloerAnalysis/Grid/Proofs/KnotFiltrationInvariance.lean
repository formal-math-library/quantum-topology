/-
The knot filtration on doubly pointed diagrams has one filtered type: reduction to the inputs.
-/
import Canon.GridConcordance.Invariance.Statements
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.Agreement
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.KnotHatModel
import Canon.Lemmas.Grid.PresentationExists

/-!
# Invariance of the knot filtration, from its inputs

The filtered type is that of the hat complex of the grid diagrams of the knot.  A generic path on
any doubly pointed diagram has finite and transversal moduli spaces, and a copy of its hat complex
that is filtered chain homotopy equivalent to the grid one; so it has a knot-filtered complex of
that type, whose normalisations are those proved for grid diagrams.

## Main results

* `FloerAnalysis.Grid.holdsForGenericPath_isHolomorphicHatComplex`: one diagram of positive genus.
* `FloerAnalysis.Grid.exists_hatComplex_invariant_of`: the invariance theorem from its inputs.
-/

open Set HeegaardFloer GridConcordance
open _root_.Grid (Diagram)
open Metric (sphere)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

variable (hnice : ∀ (D : PointedDiagram) (A : AnalyticData D),
    Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
    A.HoldsForGenericPath fun J => ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
            (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
          (¬ (D.genus = 2 ∧ D.k = 1) →
            Odd (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 φ).ncard) ∧
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
              x.1 y.1) (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
            (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ = ∅))
  (hBP : ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : PointedDiagram) (z : Fin D.k → D.Surface),
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
    ∀ (data : AnalyticData D) (D' : PointedDiagram), D'.k = 1 →
    ∀ z' : Fin D'.k → D'.Surface,
    D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K → D'.IsAdmissible →
    ∀ data' : AnalyticData D',
    ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' →
        (∃ C, IsHatComplex D J (Set.finite_range z).toFinset C) ∧
        (∃ C', IsHatComplex D' J' (Set.finite_range z').toFinset C' ∧
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
          ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
        ∀ C C', IsHatComplex D J (Set.finite_range z).toFinset C →
          IsHatComplex D' J' (Set.finite_range z').toFinset C' →
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
          ∃ μ a : ℤ,
            C.Equivalent (shift (C'.tensor (vPower (D.k - 1))) μ a) ∧
            (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + μ) (s + a) ≃ₗ[ZMod 2]
              GradedModule.GradedTensor (ZMod 2)
                (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => D.k - 1) p.1
                  fun _ => (p.2 : ℚ)) (e, s))) ∧
            ∀ e : ℤ, Nonempty (degreeHomology C (e + μ) ≃ₗ[ZMod 2]
              degreeHomology (vPower (D.k - 1)) e))
  (hindep : ∀ (D D' : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface), D.IsPointedDiffeomorphism D' e →
    D.IsAdmissible → ∀ (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) →
      AreHatEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding))
  (hfin : ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → ∀ A : NearlySymmetricData D,
      Disjoint (closure A.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) →
      A.HoldsForGenericPath (IsKnotFilteredComplex.HasFiniteModuli SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper)))
  (htr : ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → ∀ A : NearlySymmetricData D,
      Disjoint (closure A.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) →
      A.HoldsForGenericPath (IsKnotFilteredComplex.HasTransverseModuli SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper)))

include hnice hBP hindep hfin htr in
/-- **One diagram of positive genus.**  For a generic path the knot-filtered complex of the
diagram exists and has the filtered type of the hat complex of the knot. -/
theorem holdsForGenericPath_isHolomorphicHatComplex
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C₀ : GridConcordance.FilteredComplex} (h₀ : IsHatKnotComplex K C₀)
    (D : PointedDiagram) (hk : D.k = 1) (z : Fin D.k → D.Surface)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (i₀ : Fin D.k)
    (hdiag : IsKnotFilteredComplex.IsDiagramOf (range ∘ D.lower) (range ∘ D.upper) (D.w i₀)
      (z i₀) K) (A : NearlySymmetricData D)
    (hA : Disjoint (closure A.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    A.HoldsForGenericPath fun J => ∃ C : GridConcordance.FilteredComplex,
      IsHolomorphicHatComplex (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) (z i₀) J K C ∧
        C.Equivalent C₀ := by
  obtain ⟨n, G₀, hG₀⟩ := h₀.1
  obtain ⟨m, rfl⟩ := hG₀.exists_add_two
  have hindex := fun D x y φ => existsUnique_isMaslovIndex_and_index_formula_proved D x y φ
  obtain ⟨hG, hcmp⟩ := exists_gridComparison hG₀ hindex hnice (hBP K)
  have : Subsingleton (Fin D.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
  have hgen : A.HoldsForGenericPath fun J => ∀ i : Fin 3, ![
      ∃ C : GridConcordance.FilteredComplex,
        IsHatComplex D J (Set.finite_range z).toFinset C ∧ IsHatKnotComplex K C,
      IsKnotFilteredComplex.HasFiniteModuli SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) J,
      IsKnotFilteredComplex.HasTransverseModuli SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) J] i :=
    A.holdsForGenericPath_forall fun i => by
      fin_cases i
      · exact holdsForGenericPath_exists_isHatKnotComplex hG hcmp hindep h₀ D hk z hK A hA
      · exact hfin K D z hk hK A hA
      · exact htr K D z hk hK A hA
  obtain ⟨U, hU, hUd, hUP⟩ := hgen
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨C, hC, hCK⟩ := hUP J hJ 0
  rw [finite_range_toFinset_eq i₀ z] at hC
  exact ⟨C, isHolomorphicHatComplex_of_isHatKnotComplex i₀ hC hCK hdiag (hUP J hJ 1) (hUP J hJ 2),
    hCK.equivalent h₀⟩

variable (hzero : ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (S : Type)
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    (a b : Fin 0 → Set S) (w z : S) (B : Set S) (V : Set (SymmetricProductSpace S 0))
    (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
    IsKnotFilteredComplex.IsDiagramOf a b w z K →
      ∀ hT : ∃ J₀, IsNearlySymmetric a b B V η J₀,
        ∀ C₀ : GridConcordance.FilteredComplex, IsHatKnotComplex K C₀ →
          HoldsForGenericPath hT fun J =>
            ∃ C, IsHolomorphicHatComplex a b w z J K C ∧ C.Equivalent C₀)

include hnice hBP hindep hfin htr hzero in
/-- **Invariance of the knot filtration and of `τ`, from the inputs.** -/
theorem exists_hatComplex_invariant_of
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ C₀ : GridConcordance.FilteredComplex,
      (∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
        (_ : Nonempty S) (d : ℕ) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin d → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (w z : S) (B : Set S)
        (V : Set (SymmetricProductSpace S d))
        (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
        Manifold3.IsKnotDiagram d 1 H₁ H₂ α β ![ι w] ![ι z] K ∧
          IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) d 1 H₁ H₂ α β ![ι w] ι ∧
          MeetsEveryRegion (fun k => ι ⁻¹' Set.range (α k)) (fun k => ι ⁻¹' Set.range (β k)) B ∧
          Disjoint (closure V) (torus (fun k => ι ⁻¹' Set.range (α k)) ∪
            torus fun k => ι ⁻¹' Set.range (β k)) ∧
          ∃ J₀, IsNearlySymmetric (fun k => ι ⁻¹' Set.range (α k))
            (fun k => ι ⁻¹' Set.range (β k)) B V η J₀) ∧
      (∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
        (d : ℕ) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin d → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (a b : Fin d → Set S) (w z : S)
        (B : Set S)
        (V : Set (SymmetricProductSpace S d))
        (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
        K.IsotopicB K' → Manifold3.IsKnotDiagram d 1 H₁ H₂ α β ![ι w] ![ι z] K' →
          IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) d 1 H₁ H₂ α β ![ι w] ι →
          (∀ k, a k = ι ⁻¹' Set.range (α k)) → (∀ k, b k = ι ⁻¹' Set.range (β k)) →
          MeetsEveryRegion a b B → Disjoint (closure V) (torus a ∪ torus b) →
            ∀ hT : ∃ J₀, IsNearlySymmetric a b B V η J₀,
              HoldsForGenericPath hT fun J =>
                ∃ C, IsHolomorphicHatComplex a b w z J K' C ∧ C.Equivalent C₀) ∧
      Monotone C₀.filtration ∧
      (∃ m₀ m₁ : ℤ, (∀ k ≤ m₀, C₀.filtration k = ⊥) ∧ ∀ k, m₁ ≤ k → C₀.filtration k = ⊤) ∧
      Alexander.IsNormalizedAlexanderPolynomial K.complement C₀.eulerCharacteristic ∧
      Module.finrank (ZMod 2) (LinearMap.ker C₀.d) =
        Module.finrank (ZMod 2) (LinearMap.range C₀.d) + 1 ∧
      (∃! m : ℤ,
        IsLeast {k | _root_.FilteredComplex.inducedFiltration C₀.d C₀.filtration k ≠ ⊥} m) ∧
      (∃! m : ℤ, KnotFloer.IsTau K m) ∧
      (∀ m : ℤ, KnotFloer.IsTau K m ↔
        IsLeast {k | _root_.FilteredComplex.inducedFiltration C₀.d C₀.filtration k ≠ ⊥} m) ∧
      ∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℤ),
        K.IsotopicB K' → KnotFloer.IsTau K m → KnotFloer.IsTau K' m := by
  classical
  obtain ⟨n, G, -, hG⟩ := _root_.Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG
  have htau : ∀ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsHatKnotComplex K' C₀ → ∀ m : ℤ, KnotFloer.IsTau K' m ↔
        IsLeast {k | _root_.FilteredComplex.inducedFiltration C₀.d C₀.filtration k ≠ ⊥} m := by
    intro K' h m
    obtain ⟨n', G', hG'⟩ := h.1
    exact ((exists_isHatTau_and_isTau_iff_of hnice (hBP K') hindep G' hG').2 m).trans
      (h.isHatTau_iff hG' m)
  obtain ⟨t, ht⟩ : ∃ t, IsLeast
      {k | _root_.FilteredComplex.inducedFiltration C₀.d C₀.filtration k ≠ ⊥} t := by
    obtain ⟨t, ht⟩ := (exists_isHatTau_and_isTau_iff_of hnice (hBP K) hindep G hG).1
    exact ⟨t, (h₀.isHatTau_iff hG t).1 ht⟩
  refine ⟨C₀, ?_, ?_, GridConcordance.FilteredComplex.monotone_filtration C₀, ?_,
    h₀.isNormalizedAlexanderPolynomial, h₀.finrank_ker_d, ⟨t, ht, fun m hm => hm.unique ht⟩,
    ⟨t, (htau K h₀ t).2 ht, fun m hm => ((htau K h₀ m).1 hm).unique ht⟩, htau K h₀,
    fun K' m hiso hm =>
      (htau K' (isHatKnotComplex_of_isotopic h₀ hiso) m).2 ((htau K h₀ m).1 hm)⟩
  · -- a diagram with data
    obtain ⟨D, z, hk, -, -, hdiag, ⟨A⟩⟩ := Diag.exists_tauData K
    let i₀ : Fin D.k := ⟨0, by omega⟩
    obtain ⟨H₁, H₂, α, β, ι, hknot, hc, ha, hb⟩ := hdiag i₀
    have hae : range ∘ D.lower = fun k => ι ⁻¹' Set.range (α k) := funext ha
    have hbe : range ∘ D.upper = fun k => ι ⁻¹' Set.range (β k) := funext hb
    exact ⟨D.Surface, inferInstance, inferInstance, inferInstance, inferInstance, D.d, H₁, H₂, α,
      β, ι, D.w i₀, z i₀, A.marked, A.nearDiagonal, A.metric, hknot, hc,
      hae ▸ hbe ▸ A.meetsEveryRegion, hae ▸ hbe ▸ A.disjoint_closure,
      hae ▸ hbe ▸ A.exists_isNearlySymmetric⟩
  · -- every diagram
    intro K' S _ _ _ _ d H₁ H₂ α β ι a b w z B V η hiso hknot hc ha hb hB hV hT
    have h' := isHatKnotComplex_of_isotopic h₀ hiso
    have hdiag : IsKnotFilteredComplex.IsDiagramOf a b w z K' :=
      ⟨H₁, H₂, α, β, ι, hknot, hc, ha, hb⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact hzero K' S a b w z B V η hdiag hT C₀ h'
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
    exact holdsForGenericPath_isHolomorphicHatComplex hnice hBP hindep hfin htr h' D rfl ![z]
      (isKnotDiagramOf_ofComplex hc hd hl (fun _ => rfl) hknot) (0 : Fin 1) hdiag A hV
  · -- the filtration is bounded
    have : Fintype C₀.Generator := Fintype.ofFinite _
    obtain ⟨b₀, hb₀⟩ := (Set.finite_range C₀.level).bddBelow
    obtain ⟨b₁, hb₁⟩ := (Set.finite_range C₀.level).bddAbove
    refine ⟨b₀ - 1, b₁, fun k hk => eq_bot_iff.2 fun v hv => ?_,
      fun k hk => eq_top_iff.2 fun v _ => (Finsupp.mem_supported _ v).2 fun x _ =>
        (hb₁ (mem_range_self x)).trans hk⟩
    refine (Submodule.mem_bot _).2 (Finsupp.support_eq_empty.1
      (Finset.eq_empty_of_forall_notMem fun x hx => ?_))
    have h1 : C₀.level x ≤ k := (Finsupp.mem_supported _ v).1 hv hx
    have h2 : b₀ ≤ C₀.level x := hb₀ (mem_range_self x)
    omega

end FloerAnalysis.Grid

end
