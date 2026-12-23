/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.DataChange
import Canon.Lemmas.FloerApplications.Based.CONT.Family.LocalEquivalence
import Canon.Lemmas.FloerApplications.Based.ISO.Chain
import Canon.Lemmas.FloerAnalysis.CONT.ComplexStructurePath

/-!
# A path of complex structures, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.ComplexStructurePath`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

/-- A generic path is a path of the data with the property. -/
theorem NearlySymmetricData.holdsForGenericPath_isPath_and {D : BasedDiagram}
    (A : NearlySymmetricData D)
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P) : A.HoldsForGenericPath fun J => A.IsPath J ∧ P J := by
  obtain ⟨G, hG, hd, hGP⟩ := hP
  exact ⟨G, hG, hd, fun J hJ => ⟨J.2.1, hGP J hJ⟩⟩

variable (Reg : ∀ D : BasedDiagram,
  EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop)
  (hgen : ∀ D : BasedDiagram, D.IsAdmissible → ∀ A : AnalyticData D,
    A.HoldsForGenericPath (Reg D))
  (hsame : ∀ D : BasedDiagram, D.IsAdmissible → ∀ (A : AnalyticData D) J J', A.IsPath J →
    A.IsPath J' → Reg D J → Reg D J' → ∀ z : Finset D.Surface,
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) →
        AreHatEquivalent D J z D J' z)

namespace Beltrami.Deformation

open FloerAnalysis.Beltrami
open FloerAnalysis.Beltrami.Deformation

variable {D₀ : BasedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Deformation D₀.Surface S')

/-- The further points at every parameter are off the circles. -/
theorem notMem_range_of_mem_pointsAt {z : Finset D₀.Surface}
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D₀.lower i) ∧ p ∉ range (D₀.upper i)) (t : ℝ)
    {p : (Beltrami.Deformation.diagramAt F t).Surface} (hp : p ∈ Beltrami.Deformation.pointsAt F z
      t) (i : Fin D₀.d) :
    p ∉ range ((Beltrami.Deformation.diagramAt F t).lower i) ∧ p ∉ range
      ((Beltrami.Deformation.diagramAt F t).upper i) := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
  constructor <;> rintro ⟨s, hs⟩
  · exact (hz q hq i).1 ⟨s, (F.toBase t).symm.injective hs⟩
  · exact (hz q hq i).2 ⟨s, (F.toBase t).symm.injective hs⟩

include hgen hsame in
/-- **Equivalence along a deformation.**  If at parameters near a given one some path with the
property has a complex equivalent to that of a given one there, then paths with the property at
any two parameters have equivalent complexes. -/
theorem areEquivalent_of_local (hD : D₀.IsAdmissible) (A₀ : AnalyticData D₀)
    {z : Finset D₀.Surface}
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D₀.lower i) ∧ p ∉ range (D₀.upper i))
    (hlocal : ∀ t₀ J₀, (Beltrami.Deformation.dataAt F A₀ t₀).IsPath J₀ → Reg
      (Beltrami.Deformation.diagramAt F t₀) J₀ →
      ∀ᶠ t in 𝓝 t₀, ∃ J, (Beltrami.Deformation.dataAt F A₀ t).IsPath J ∧ Reg
        (Beltrami.Deformation.diagramAt F t) J ∧
        AreHatEquivalent (Beltrami.Deformation.diagramAt F t₀) J₀ (Beltrami.Deformation.pointsAt F
          z t₀)
          (Beltrami.Deformation.diagramAt F t) J (Beltrami.Deformation.pointsAt F z t))
    (t t' : ℝ) {J J'} (hJ : (Beltrami.Deformation.dataAt F A₀ t).IsPath J) (hJr : Reg
      (Beltrami.Deformation.diagramAt F t) J)
    (hJ' : (Beltrami.Deformation.dataAt F A₀ t').IsPath J') (hJr' : Reg
      (Beltrami.Deformation.diagramAt F t') J') :
    AreHatEquivalent (Beltrami.Deformation.diagramAt F t) J (Beltrami.Deformation.pointsAt F z t)
      (Beltrami.Deformation.diagramAt F t') J' (Beltrami.Deformation.pointsAt F z t') := by
  let R : ℝ → ℝ → Prop := fun s s' => ∀ K K', (Beltrami.Deformation.dataAt F A₀ s).IsPath K →
    Reg (Beltrami.Deformation.diagramAt F s) K → (Beltrami.Deformation.dataAt F A₀ s').IsPath K' →
      Reg (Beltrami.Deformation.diagramAt F s') K' →
      AreHatEquivalent (Beltrami.Deformation.diagramAt F s) K (Beltrami.Deformation.pointsAt F z s)
        (Beltrami.Deformation.diagramAt F s') K' (Beltrami.Deformation.pointsAt F z s')
  have hsame' : ∀ s, R s s := fun s K K' hK hKr hK' hKr' =>
    hsame _ (Beltrami.Deformation.isAdmissible_diagramAt F hD s) (Beltrami.Deformation.dataAt F A₀
      s) K K' hK hK' hKr hKr' _
      fun p hp i => Beltrami.Deformation.notMem_range_of_mem_pointsAt F hz s hp i
  have hex : ∀ s, ∃ K, (Beltrami.Deformation.dataAt F A₀ s).IsPath K ∧ Reg
    (Beltrami.Deformation.diagramAt F s) K := fun s => by
    obtain ⟨K, -, hK, hKr⟩ := (Beltrami.Deformation.dataAt F A₀
      s).exists_generic_near_complexStructure
      (hgen _ (Beltrami.Deformation.isAdmissible_diagramAt F hD s) _) univ_mem
    exact ⟨K, hK, hKr⟩
  have hsymm : ∀ s s', R s s' → R s' s := fun s s' h K K' hK hKr hK' hKr' =>
    (h K' K hK' hKr' hK hKr).symm
  have htrans : ∀ s s' s'', R s s' → R s' s'' → R s s'' :=
    fun s s' s'' h h' K K' hK hKr hK' hKr' => by
      obtain ⟨L, hL, hLr⟩ := hex s'
      exact (h K L hK hKr hL hLr).trans (h' L K' hL hLr hK' hKr')
  have hnear : ∀ s, ∀ᶠ s' in 𝓝 s, R s s' := fun s => by
    obtain ⟨L, hL, hLr⟩ := hex s
    filter_upwards [hlocal s L hL hLr] with s' ⟨L', hL', hLr', he⟩ K K' hK hKr hK' hKr'
    exact ((hsame' s K L hK hKr hL hLr).trans he).trans (hsame' s' L' K' hL' hLr' hK' hKr')
  have huniv : {s | R t s} = univ := IsClopen.eq_univ ⟨⟨?_⟩, ?_⟩ ⟨t, hsame' t⟩
  · exact (show t' ∈ {s | R t s} from huniv ▸ mem_univ t') J J' hJ hJr hJ' hJr'
  · refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    filter_upwards [hnear s] with s' hs' h
    exact hs (htrans _ _ _ h (hsymm _ _ hs'))
  · exact isOpen_iff_mem_nhds.2 fun s hs => (hnear s).mono fun s' => htrans _ _ _ hs

end Beltrami.Deformation

include hgen hsame

/-- Paths with the property for two choices of data have equivalent complexes. -/
theorem areEquivalent_of_two_data {D : BasedDiagram} (hD : D.IsAdmissible)
    (A A' : AnalyticData D) {z : Finset D.Surface}
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) {J J'}
    (hJ : A.IsPath J) (hJr : Reg D J) (hJ' : A'.IsPath J') (hJr' : Reg D J') :
    AreHatEquivalent D J z D J' z :=
  A.rel_of_two_data A' (Reg D)
    (R := fun K L => AreHatEquivalent D K z D L z) (fun _ _ _ h h' => h.trans h')
    (fun K L hK hL hKr hLr => hsame D hD A K L hK hL hKr hLr z hz)
    (fun K L hK hL hKr hLr => hsame D hD A' K L hK hL hKr hLr z hz)
    (fun A'' _ => hgen D hD A'') hJ hJr hJ' hJr'

/-- An end of the deformation: paths with the property on a diagram biholomorphic to the end have
complexes equivalent to those at the end. -/
theorem exists_areEquivalent_of_biholomorph {E D : BasedDiagram}
    {σ : E.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface}
    (hl : range (fun i => range (σ ∘ E.lower i)) = range (range ∘ D.lower))
    (hu : range (fun i => range (σ ∘ E.upper i)) = range (range ∘ D.upper))
    (hw : σ '' range E.w = range D.w) (hD : D.IsAdmissible) (hE : E.IsAdmissible)
    (A : AnalyticData D) (B : AnalyticData E) {zE : Finset E.Surface} {z : Finset D.Surface}
    (hzE : ∀ p ∈ zE, ∀ i, p ∉ range (E.lower i) ∧ p ∉ range (E.upper i))
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i))
    (hσ : zE.map σ.toEquiv.toEmbedding = z) :
    ∃ K, B.IsPath K ∧ Reg E K ∧
      ∀ J, A.IsPath J → Reg D J → AreHatEquivalent E K zE D J z := by
  obtain ⟨A', -, hA'⟩ := Transport.exists_analyticData_map hl hu hw B
  have h1 := hA' _ (B.holdsForGenericPath_isPath_and (hgen E hE B))
  obtain ⟨L, ⟨hL, hLr⟩, K, ⟨hK, hKr⟩, -, hKL⟩ :=
    A'.toNearlySymmetricData.exists_of_holdsForGenericPath
      (A'.holdsForGenericPath_isPath_and (hgen D hD A')) h1
  refine ⟨K, hK, hKr, fun J hJ hJr => ?_⟩
  have h2 := hKL E K zE zE (hsame E hE B K K hK hK hKr hKr zE hzE)
  rw [hσ] at h2
  exact h2.trans (areEquivalent_of_two_data Reg hgen hsame hD A' A hz hL hLr hJ hJr)

/-- **Independence of the complex structure from local equivalence.**  For an orientation
preserving diffeomorphism of based diagrams whose deformation satisfies local equivalence,
generic paths of any data on the two diagrams give equivalent hat complexes. -/
theorem areEquivalentForGenericPaths_of_local (D D' : BasedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (he : D.IsPointedDiffeomorphism D' e)
    (hD : D.IsAdmissible) (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i))
    (hlocal : ∀ (F : Beltrami.Deformation D.Surface D'.Surface) t₀ J₀,
      (Beltrami.Deformation.dataAt F A t₀).IsPath J₀ → Reg (Beltrami.Deformation.diagramAt F t₀) J₀
        →
      ∀ᶠ t in 𝓝 t₀, ∃ J, (Beltrami.Deformation.dataAt F A t).IsPath J ∧ Reg
        (Beltrami.Deformation.diagramAt F t) J ∧
        AreHatEquivalent (Beltrami.Deformation.diagramAt F t₀) J₀ (Beltrami.Deformation.pointsAt F
          z t₀)
          (Beltrami.Deformation.diagramAt F t) J (Beltrami.Deformation.pointsAt F z t)) :
    AreHatEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding) := by
  set F := Beltrami.Deformation.ofDiffeomorph e he.1 with hF
  have h0 : F.weight 0 = 0 := Real.smoothTransition.zero
  have h1 : F.weight 1 = 1 := Real.smoothTransition.one
  obtain ⟨σ₀, hσ₀, hl₀, hu₀, hw₀⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_zero F h0
  obtain ⟨σ₁, hσ₁, hl₁, hu₁, hw₁⟩ :=
    Beltrami.Deformation.exists_biholomorph_diagramAt_one e he h1
  have hD₁ : D'.IsAdmissible :=
    Transport.isAdmissible_map hl₁ hu₁ hw₁ (Beltrami.Deformation.isAdmissible_diagramAt F hD 1)
  have hz₁ : ∀ p ∈ z.map e.toEquiv.toEmbedding, ∀ i,
      p ∉ range (D'.lower i) ∧ p ∉ range (D'.upper i) := by
    intro p hp i
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
    constructor
    · intro hmem
      obtain ⟨j, hj⟩ : range (D'.lower i) ∈ range fun j => range (e ∘ D.lower j) :=
        he.2.1.symm ▸ mem_range_self i
      obtain ⟨s, hs⟩ := hj.symm ▸ hmem
      exact (hz q hq j).1 ⟨s, e.injective hs⟩
    · intro hmem
      obtain ⟨j, hj⟩ : range (D'.upper i) ∈ range fun j => range (e ∘ D.upper j) :=
        he.2.2.1.symm ▸ mem_range_self i
      obtain ⟨s, hs⟩ := hj.symm ▸ hmem
      exact (hz q hq j).2 ⟨s, e.injective hs⟩
  have hoff := fun t p hp i => Beltrami.Deformation.notMem_range_of_mem_pointsAt F hz t (p := p) hp
    i
  obtain ⟨K₀, hK₀, hK₀r, hend₀⟩ := exists_areEquivalent_of_biholomorph Reg hgen hsame hl₀ hu₀
    hw₀ hD (Beltrami.Deformation.isAdmissible_diagramAt F hD 0) A (Beltrami.Deformation.dataAt F A
      0) (hoff 0) hz (by
      rw [Beltrami.Deformation.pointsAt, Finset.map_map]
      conv_rhs => rw [← z.map_refl]
      exact congrArg z.map (Embedding.ext fun q => (hσ₀ _).trans
        ((F.toBase 0).apply_symm_apply q)))
  obtain ⟨K₁, hK₁, hK₁r, hend₁⟩ := exists_areEquivalent_of_biholomorph Reg hgen hsame hl₁ hu₁
    hw₁ hD₁ (Beltrami.Deformation.isAdmissible_diagramAt F hD 1) A' (Beltrami.Deformation.dataAt F
      A 1) (hoff 1) hz₁ (by
      rw [Beltrami.Deformation.pointsAt, Finset.map_map]
      exact congrArg z.map (Embedding.ext fun q => (hσ₁ _).trans
        (congrArg e ((F.toBase 1).apply_symm_apply q))))
  refine ⟨_, _, A.holdsForGenericPath_isPath_and (hgen D hD A),
    A'.holdsForGenericPath_isPath_and (hgen D' hD₁ A'), fun J J' hJ hJ' => ?_⟩
  exact ((hend₀ J hJ.1 hJ.2).symm.trans
    (Beltrami.Deformation.areEquivalent_of_local (F := F) Reg hgen hsame hD A hz (hlocal F) 0 1 hK₀
      hK₀r hK₁ hK₁r)).trans
    (hend₁ J' hJ'.1 hJ'.2)

end FarFloer.Based
