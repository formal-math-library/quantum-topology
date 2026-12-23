/-
Minus knot Floer homology of a knot is minus grid homology.
-/
import Canon.KnotFloer.TorsionCobordism.Proofs.MinusRoof
import Canon.KnotFloer.Upsilon.Proofs.Agreement
import Canon.Lemmas.MixedLemmas.KnotFloer.Reversal

/-!
# Minus knot Floer homology is minus grid homology

The theorem of Manolescu, Ozsváth and Sarkar compares the complex `CF⁻` of a Heegaard diagram of a
knot, filtered by the second basepoint, with the filtered grid complex.  The associated graded
complexes are `CFK⁻` and the complex of minus grid homology, so their homologies agree, for every
diagram, complex structure and triple, at a generic path.

## Main results

* `MixedLemmas.KnotFloer.holdsForGenericPath_nonempty_linearEquiv`: the agreement at a generic path.
-/

open Set Metric HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace MixedLemmas.KnotFloer

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The square of the differential vanishes** at a generic path of every triple of a diagram of a
knot in the three-sphere. -/
theorem holdsForGenericPath_comp_self_eq_zero {D : PointedDiagram} (hk : D.k = 1) (i₀ : Fin D.k)
    {z : Fin D.k → D.Surface} (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K)
    (A : NearlySymmetricData D)
    (hA : Disjoint (closure A.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    A.HoldsForGenericPath fun J =>
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J ∘ₗ
        minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J = 0 := by
  let P := Link.LinkPointed.ofKnot D hk i₀ z
  have hP := ((Link.LinkPointed.isDiagramOfLink_ofKnot hk i₀ hK).isComparable
    (Grid.isAdmissible_of_isKnotDiagramOf_sphere hk hK)).isValid
  exact P.holdsForGenericPath_of_good A hA
    (fun w J => minusDifferential (range ∘ D.lower) (range ∘ D.upper) w J ∘ₗ
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) w J = 0)
    (fun w' hw' J h => by
      rwa [Link.minusDifferential_eq_of_mem_region D P.w w' P.w_mem_offCurves hw' J] at h)
    fun w' hw' a J hJ =>
      hJ.differential_comp_self_of_one MinusParity.systemInputs (hP.moved P w' hw')

/-- **The agreement at a generic path**: for every diagram, complex structure and triple the
homology of `CFK⁻` is minus grid homology of the reversed knot. -/
theorem holdsForGenericPath_nonempty_linearEquiv {n : ℕ} {G : _root_.Grid.Diagram n} {i : Fin n}
    (hG : G.PresentsAt (fun _ => i) K) {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {w z : S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : _root_.KnotFloer.IsUpsilon.IsData a b z w B V η K) :
    HoldsForGenericPath h.2.2.2 fun J =>
      Nonempty (G.markedMinusHomology (ZMod 2) (fun _ => 1) ![i] ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        _root_.Grid.endHomology (IsMinusHomology.differential a b w z J)) := by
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
  have hwz : ∀ j : Fin 1, ι ((fun _ : Fin 1 => z) j) = ![ι z] j ∧
      ι ((fun _ : Fin 1 => w) j) = ![ι w] j := fun j => by
    rw [Subsingleton.elim j 0]
    exact ⟨rfl, rfl⟩
  have hpt : ∀ j, ![ι z] j ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β) :=
    fun j => hc.isPointed.basepoint_mem j
  have hadm := Link.isAdmissibleDiagram_of_linked Diag.isNull_sphere_three hc.isPointed 0
    fun j => by
      obtain rfl := Subsingleton.elim j 0
      exact ⟨_, _, hpt 0, hpt 0,
        mem_connectedComponentIn ⟨(hpt 0).1, fun h => (hpt 0).2 (Or.inl h)⟩,
        mem_connectedComponentIn ⟨(hpt 0).1, fun h => (hpt 0).2 (Or.inr h)⟩,
        mem_connectedComponentIn ⟨(hpt 0).1, fun h => (hpt 0).2 (Or.inl h)⟩,
        mem_connectedComponentIn ⟨(hpt 0).1, fun h => (hpt 0).2 (Or.inr h)⟩⟩
  have hgen := ((gridHomology_equiv_hatHomologyTensorV_and_filteredQuasiIsomorphic_proved K le_rfl G
    (fun _ => i) hG).2 d H₁ H₂ α β ![ι z] ![ι w] hL
      (fun j => Subsingleton.elim (0 : Fin 1) j ▸ hmem j) hadm hc.exists_crossing S ι la lb
      (fun _ => z) (fun _ => w) hc hl hwz).2 B V η hT hB hV
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- no circles: one generator
    have hsub : Subsingleton ↥(torus (range ∘ la) ∩ torus (range ∘ lb)) :=
      FloerAnalysis.Grid.subsingleton_torus_inter_zero _ _
    obtain ⟨U, hU, hUd, hUP⟩ := hgen
    refine ⟨U, hU, hUd, fun J hJ => ?_⟩
    obtain ⟨M, A, hMA, -, hroof⟩ := hUP J hJ
    obtain ⟨h0, -, -, -⟩ := MinusLaws.eq_zero_of_subsingleton hMA
    refine nonempty_linearEquiv_of_filteredQuasiIsomorphic hG.presents.comp_eq i hMA ?_
      (fun s c _ => ?_) ?_ hroof
    · rintro (hw | hw) <;> exact (Set.mem_iUnion.1 hw).elim fun k _ => k.elim0
    · rw [h0]; exact Submodule.zero_mem _
    · rw [h0]; rfl
  -- the diagram on the Riemann surface
  have hd' : 0 < d + 1 - 1 := by omega
  have hknot' : Manifold3.IsKnotDiagram d 1 H₁ H₂ α β ![ι z]
      (ι ∘ fun _ : Fin 1 => w) K := by
    rwa [show (ι ∘ fun _ : Fin 1 => w) = ![ι w] from funext fun j => (hwz j).2]
  let D := PointedDiagram.ofComplex (w' := fun _ => z) hc hd' hl fun j => (hwz j).1
  let P : NearlySymmetricData D := ⟨B, V, η, hT.elim fun _ h => h.1, hB⟩
  have hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) (fun _ => w) K :=
    FloerAnalysis.Grid.isKnotDiagramOf_ofComplex hc hd' hl (fun j => (hwz j).1) hknot'
  have hvp : D.VanishesOnPeriodic (Set.finite_range fun _ : Fin D.k => w).toFinset :=
    FloerAnalysis.Grid.vanishesOnPeriodic_of_isKnotDiagramOf_sphere rfl hK
  have hoff : w ∈ offCurves (range ∘ la) (range ∘ lb) :=
    PointedDiagram.VanishesOnPeriodic.mem_offCurves hvp
      ((Set.Finite.mem_toFinset _).2 ⟨(0 : Fin 1), rfl⟩)
  have hpath : P.HoldsForGenericPath fun J => P.IsPath J :=
    ⟨univ, IsGδ.univ, dense_univ, fun J _ => J.2.1⟩
  have hsq := holdsForGenericPath_comp_self_eq_zero (D := D) rfl (0 : Fin 1) hK P hV
  obtain ⟨U, hU, hUd, hUP⟩ := hgen.and_of_compactSpace (hpath.and_of_compactSpace hsq)
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨⟨M, A, hMA, -, hroof⟩, hJp, hJsq⟩ := hUP J hJ
  have hfin : Finite ↥(torus (range ∘ la) ∩ torus (range ∘ lb)) := D.finite_generator
  exact nonempty_linearEquiv_of_filteredQuasiIsomorphic hG.presents.comp_eq i hMA hoff
    (_root_.KnotFloer.IsUpsilon.differential_mem (D := D) P hoff hJp hMA).1 hJsq hroof

/-- **Minus knot Floer homology is minus grid homology.** -/
theorem isMinusHomology_iff {n : ℕ} {G : _root_.Grid.Diagram n} {c : Fin n}
    (hG : G.PresentsAt ![c] K) (H : ModuleCat.{0} (MvPolynomial (Fin 1) (ZMod 2))) :
    IsMinusHomology K H ↔ Nonempty (H ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      G.markedMinusHomology (ZMod 2) (fun _ => 1) ![c]) := by
  obtain ⟨n', G', c', hG'⟩ := _root_.KnotFloer.exists_presentsAt K.reverse
  obtain ⟨e⟩ := nonempty_linearEquiv_of_presentsAt_reverse hG hG'
  have hc' : G'.PresentsAt (fun _ => c') K.reverse := by
    convert hG' using 1
    exact funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  constructor
  · rintro ⟨S, _, _, _, _, d, a, b, w, z, B, V, η, hdiag, hB, hV, hT, hH⟩
    have hdata : _root_.KnotFloer.IsUpsilon.IsData a b z w B V η K.reverse :=
      ⟨isDiagramOf_reverse hdiag, hB, hV, hT⟩
    have : CompactSpace S := hdata.compactSpace
    obtain ⟨J, ⟨f⟩, ⟨g⟩⟩ :=
      (hH.and_of_compactSpace (holdsForGenericPath_nonempty_linearEquiv hc' hdata)).exists_path
    exact ⟨f.trans (g.symm.trans e.symm)⟩
  · rintro ⟨f⟩
    obtain ⟨⟨u, ⟨S, _, _, _, _, d, a, b, w, z, B, V, η, hdiag, hB, hV, hT⟩, -⟩, -⟩ :=
      _root_.KnotFloer.isUpsilon_agreement K G c hG.presents
    refine ⟨S, _, _, _, _, d, a, b, w, z, B, V, η, hdiag, hB, hV, hT, ?_⟩
    obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_nonempty_linearEquiv hc'
      (show _root_.KnotFloer.IsUpsilon.IsData a b z w B V η K.reverse from
        ⟨isDiagramOf_reverse hdiag, hB, hV, hT⟩)
    exact ⟨U, hU, hUd, fun J hJ => (hUP J hJ).map fun g => f.trans (e.trans g)⟩

/-- **Every knot has a minus knot Floer homology.** -/
theorem exists_isMinusHomology
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ H, IsMinusHomology K H := by
  obtain ⟨n, G, c, hG⟩ := _root_.KnotFloer.exists_presentsAt K
  exact ⟨_, (isMinusHomology_iff hG _).2 ⟨LinearEquiv.refl _ _⟩⟩

variable {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {H H' : ModuleCat.{0} (MvPolynomial (Fin 1) (ZMod 2))}

/-- The torsion order of a knot is that of its minus knot Floer homology. -/
theorem torsionOrder_eq_of_isMinusHomology (h : IsMinusHomology K H) :
    _root_.KnotFloer.torsionOrder K =
      Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) H := by
  obtain ⟨n, G, c, hG⟩ := _root_.KnotFloer.exists_presentsAt K
  obtain ⟨e⟩ := (isMinusHomology_iff hG _).1 h
  rw [_root_.KnotFloer.torsionOrder_eq_of_presentsAt hG,
    Module.powTorsionOrder_congr_linearEquiv e]

/-- Isomorphic modules are at the same distance. -/
theorem powRangeDistance_le_of_linearEquiv {R : Type*} [CommRing R] {v : R} {M M' N N' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] (e : M ≃ₗ[R] M') (f : N ≃ₗ[R] N') :
    Module.powRangeDistance v M N ≤ Module.powRangeDistance v M' N' := by
  refine Module.powRangeDistance_triangle.trans (max_le ?_
    (Module.powRangeDistance_triangle.trans (max_le le_rfl ?_)))
  · rw [Module.powRangeDistance_eq_zero_of_linearEquiv e]
    exact zero_le
  · rw [Module.powRangeDistance_eq_zero_of_linearEquiv f.symm]
    exact zero_le

/-- The torsion distance of two knots is that of their minus knot Floer homologies. -/
theorem torsionDistance_eq_of_isMinusHomology (h : IsMinusHomology K H)
    (h' : IsMinusHomology K' H') :
    _root_.KnotFloer.torsionDistance K K' =
      Module.powRangeDistance (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) H H' := by
  obtain ⟨n, G, c, hG⟩ := _root_.KnotFloer.exists_presentsAt K
  obtain ⟨n', G', c', hG'⟩ := _root_.KnotFloer.exists_presentsAt K'
  obtain ⟨e⟩ := (isMinusHomology_iff hG _).1 h
  obtain ⟨e'⟩ := (isMinusHomology_iff hG' _).1 h'
  rw [_root_.KnotFloer.torsionDistance_eq_of_presentsAt hG hG']
  exact le_antisymm (powRangeDistance_le_of_linearEquiv e.symm e'.symm)
    (powRangeDistance_le_of_linearEquiv e e')

end MixedLemmas.KnotFloer
