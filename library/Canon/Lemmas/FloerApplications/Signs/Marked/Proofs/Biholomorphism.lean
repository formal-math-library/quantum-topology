/-
Lemmas only: biholomorphic marked diagrams have the same groups of the levels.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Dispatch
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Sutured.BiholomorphismHomology
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.ModelCycle

/-!
# Biholomorphisms and the groups of the levels

Having the same groups of the levels composes.  A biholomorphism of the surfaces that carries
circles, basepoints and further points to those of a second diagram carries any data of the first
to data of the second, and pulls systems and levels back with the same groups of levels.  So the
first diagram has the same groups as the second whenever the second has those of itself for any
two data.

## Main results

* `FarFloer.Signs.HasSameLineGroups.trans`: composition.
* `FarFloer.Signs.exists_biholomorph_counts`: data, paths and systems along a biholomorphism.
* `FarFloer.Signs.hasSameLineGroups_of_biholomorph`: biholomorphisms.
-/

open Set HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.BP
  FloerAnalysis.Transport
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- Having the same groups of the levels composes. -/
theorem HasSameLineGroups.trans {P Q R : MarkedDiagram} (h : HasSameLineGroups P Q)
    (h' : HasSameLineGroups Q R) : HasSameLineGroups P R := fun A A'' => by
  obtain ⟨A'⟩ := Diag.nonempty_analyticData Q.1
  obtain ⟨Good, G₁, hG, hG₁, hiso⟩ := h A A'
  obtain ⟨G₂, Good'', hG₂, hG'', hiso'⟩ := h' A' A''
  obtain ⟨I, hI⟩ := A'.toNearlySymmetricData.exists_of_generic
    (A'.toNearlySymmetricData.holdsForGenericPath_forall
      (P := fun b : Bool => if b then G₁ else G₂) fun b => by cases b <;> assumption)
  have hI₁ : G₁ I := by simpa using hI true
  have hI₂ : G₂ I := by simpa using hI false
  refine ⟨Good, Good'', hG, hG'', fun J J'' hJ hJ'' o'' L'' hL'' => ?_⟩
  obtain ⟨o', L', κ', hL', e'⟩ := hiso' I J'' hI₂ hJ'' o'' L'' hL''
  obtain ⟨o, L, κ, hL, e⟩ := hiso J I hJ hI₁ o' L' hL'
  refine ⟨o, L, κ' + κ, hL, fun b => ?_⟩
  rw [← add_assoc]
  exact ⟨(e (b + κ')).some.trans (e' b).some⟩

variable {E D : PointedDiagram} {σ : E.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface}

/-- **Data, paths and systems along a biholomorphism.**  For generic paths of any data of `E` the
image is a given generic path of some data of `D`, and every system of orientations there has one
on `E` with the same signed counts between corresponding generators, which have corresponding
levels and degrees. -/
theorem exists_biholomorph_counts
    (hl : range (fun i => range (σ ∘ E.lower i)) = range (range ∘ D.lower))
    (hu : range (fun i => range (σ ∘ E.upper i)) = range (range ∘ D.upper))
    (hw : σ '' range E.w = range D.w) {zE : Finset E.Surface} {z : Finset D.Surface}
    (hσ : zE.map σ.toEquiv.toEmbedding = z) (A : AnalyticData E) :
    ∃ A₁ : AnalyticData D, ∀ Good₁, A₁.HoldsForGenericPath Good₁ → A.HoldsForGenericPath fun J =>
      ∃ J₁, Good₁ J₁ ∧ ∀ o₁ : CoherentOrientation {J | A₁.IsPath J} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)),
        ∃ (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ E.lower))
            (torus (range ∘ E.upper))) (g : E.Generator ≃ D.Generator),
          (∀ L : D.Generator → ℤ, D.IsLevel z L → E.IsLevel zE (L ∘ g)) ∧
          (∀ x y m, E.HasDegreeDifference x y m → D.HasDegreeDifference (g x) (g y) m) ∧
          ∀ x y, o₁.signedCount J₁ (g x) (g y) (IsBlockedClass D z (g x) (g y)) =
            o.signedCount J x y (IsBlockedClass E zE x y) := by
  subst hσ
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D
  have hdd : d' = E.d := by
    have hi : Function.Injective fun i => range (σ ∘ E.lower i) := fun i i' hii' =>
      injective_range_of_disjoint E.lower_disjoint ((show Function.Injective (⇑σ) from
        σ.injective).image_injective (by
        simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := exists_equiv_of_range_eq hi (injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hdd
  obtain ⟨π, ha⟩ := exists_perm_of_range_eq (show Function.Injective (⇑σ) from σ.injective)
    E.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := exists_perm_of_range_eq (show Function.Injective (⇑σ) from σ.injective)
    E.upper_disjoint hud' hu
  obtain ⟨τ, hτ⟩ := exists_equiv_of_range_eq (f := σ ∘ E.w) (f' := w')
    (σ.injective.comp E.w_injective) hwi' (by rw [range_comp]; exact hw)
  obtain ⟨T, hm, hV, hg⟩ := _root_.Sutured.SurfaceFloerData.exists_map ha hb
    ({ A.toNearlySymmetricData with
      exists_isNearlySymmetric := A.exists_isNearlySymmetric
      exists_compact := ⟨univ, isCompact_univ, fun p ⟨_, h⟩ => absurd trivial h⟩
      disjoint_closure := A.disjoint_closure } :
      _root_.Sutured.SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper))
  let A₁ : AnalyticData _ :=
    { marked := T.marked
      nearDiagonal := T.nearDiagonal
      metric := T.metric
      isData := T.exists_isNearlySymmetric.choose_spec.1
      meetsEveryRegion := T.meetsEveryRegion
      disjoint_closure := T.disjoint_closure
      w_mem := fun m => hm.ge ⟨E.w (τ m), A.w_mem _, (hτ m).symm⟩ }
  refine ⟨A₁, fun Good₁ hG₁ => ?_⟩
  set Φ := realDiffeomorph (symMap (d := E.d) σ) with hΦ
  have hPi : ∀ J ∈ {J | A.IsPath J}, Intertwines Φ J (pullbackPath Φ.symm J) :=
    fun J _ => (intertwines_pullbackPath Φ.symm J).symm
  have hP : MapsTo (pullbackPath Φ.symm) {J | A.IsPath J} {J | A₁.IsPath J} := fun J hJ => by
    show IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric _
    rw [hV]
    exact isNearlySymmetricPathFor_symMap hg (hPi J hJ) hJ
  have hPc : ContinuousOn (pullbackPath Φ.symm) {J | A.IsPath J} := fun J hJ =>
    (tendsto_pullbackPath Φ.symm hJ.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  -- the image of a generic path is generic
  have hback : ∀ k, range (E.lower k) = σ.symm '' range (lo' (π.symm k)) := eq_symm_image ha
  have hback' : ∀ k, range (E.upper k) = σ.symm '' range (up' (ρ.symm k)) := eq_symm_image hb
  have hmb : A.marked = σ.symm '' T.marked := by rw [hm]; simp [image_image]
  have hVb : A.nearDiagonal = symMap σ.symm '' T.nearDiagonal := by
    rw [hV, image_image]
    exact ((image_congr fun x _ => (symMap σ).symm_apply_apply x).trans
      (image_id' A.nearDiagonal)).symm
  obtain ⟨t, ht, htd, htG⟩ := holdsForGenericPath_symMap (σ := σ.symm) hback hback' hmb hVb
    hg.symm A₁.exists_isNearlySymmetric A.exists_isNearlySymmetric
    (P := Good₁) (P' := fun J => Good₁ (pullbackPath Φ.symm J))
    (fun J₁ J hint hJ₁ => eq_pullbackPath hint ▸ hJ₁) hG₁
  refine ⟨t, ht, htd, fun J hJ => ⟨_, htG J hJ, fun o₁ => ?_⟩⟩
  have hα := Sutured.image_torus_symMap (σ := σ) ha
  have hβ := Sutured.image_torus_symMap (σ := σ) hb
  let g := Sutured.intersectionImage hα hβ
  refine ⟨Sutured.pullbackOrientation hα hβ hP hPc hPi o₁, g, fun L hL x y => ?_,
    fun x y m hm => ?_, fun x y => ?_⟩
  · exact (level_iff (σ := σ) ha hb zE x y _ (fun i => ⟨τ i, hτ i⟩) fun j =>
      ⟨τ.symm j, by rw [hτ, τ.apply_symm_apply]; rfl⟩).1 (hL (g x) (g y))
  · exact (degree_iff (σ := σ) ha hb τ hτ x y m).2 hm
  refine Sutured.signedCount_pullback hα hβ hP hPc hPi o₁ J.2.1 fun φ => ?_
  refine and_congr (forall_congr' fun μ => imp_congr_left
    (isMaslovIndex_classMap_iff ha hb φ μ)) (and_congr ⟨fun h i n => ?_, fun h i n => ?_⟩ ?_)
  · have hi : w' (τ.symm i) = σ (E.w i) := by rw [hτ, τ.apply_symm_apply]; rfl
    exact (isClassMultiplicity_classMap_iff ha hb (E.w i) φ n).symm.trans (hi ▸ h (τ.symm i) n)
  · have hi : w' i = σ (E.w (τ i)) := hτ i
    show IsClassMultiplicity (range ∘ lo') (range ∘ up') (w' i) _ n ↔ n = 0
    rw [hi]
    exact (isClassMultiplicity_classMap_iff ha hb (E.w (τ i)) φ n).trans (h (τ i) n)
  · rw [Finset.forall_mem_map]
    exact forall₂_congr fun p _ => forall_congr' fun n =>
      iff_congr (isClassMultiplicity_classMap_iff ha hb p φ n) Iff.rfl

/-- **A biholomorphic diagram has the same groups of the levels.** -/
theorem hasSameLineGroups_of_biholomorph
    (hl : range (fun i => range (σ ∘ E.lower i)) = range (range ∘ D.lower))
    (hu : range (fun i => range (σ ∘ E.upper i)) = range (range ∘ D.upper))
    (hw : σ '' range E.w = range D.w) {zE : Finset E.Surface} {z : Finset D.Surface}
    (hσ : zE.map σ.toEquiv.toEmbedding = z) (hsame : HasSameLineGroups ⟨D, z⟩ ⟨D, z⟩) :
    HasSameLineGroups ⟨E, zE⟩ ⟨D, z⟩ := fun A A' => by
  obtain ⟨A₁, hA₁⟩ := exists_biholomorph_counts hl hu hw hσ A
  obtain ⟨Good₁, Good', hG₁, hG', hiso⟩ := hsame A₁ A'
  refine ⟨_, Good', hA₁ Good₁ hG₁, hG', fun J J' ⟨J₁, hJ₁, hJ⟩ hJ' o' L' hL' => ?_⟩
  obtain ⟨o₁, L₁, κ, hL₁, e⟩ := hiso J₁ J' hJ₁ hJ' o' L' hL'
  obtain ⟨o, g, hlev, -, hcount⟩ := hJ o₁
  refine ⟨o, L₁ ∘ g, κ, hlev L₁ hL₁, fun b => ?_⟩
  have h := nonempty_lineGroup_addEquiv_of_entries (P := ⟨E, zE⟩) (Q := ⟨D, z⟩) (o := o) (o' := o₁)
    (J := J) (J' := J₁) (hlev L₁ hL₁) hL₁ g (fun _ => 1) (κ := 0) (fun _ => (add_zero _).symm)
    (fun x y => by simpa using hcount x y) (b + κ)
  rw [add_zero] at h
  exact ⟨h.some.trans (e b).some⟩

end FarFloer.Signs

end
