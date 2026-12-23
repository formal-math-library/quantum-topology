/-
Lemmas only: diffeomorphic marked diagrams have partners.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.LocalPartners
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Diffeomorphism

/-!
# Diffeomorphisms and partners

An orientation preserving diffeomorphism of marked diagrams gives a deformation of the complex
structure with ends biholomorphic to the two diagrams.  Along it nearby diagrams have partners for
each other.  So, as the line is connected, admissible marked diagrams that are diffeomorphic have
partners for each other.

## Main results

* `ComparisonTheorems.HatHomology.hasPartners_of_biholomorph`: biholomorphic diagrams.
* `ComparisonTheorems.HatHomology.hasPartners_of_isPointedDiffeomorphism`: diffeomorphic diagrams.
-/

open Set Function Filter HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Transport FarFloer.Based FarFloer.Sutured
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {E D : BasedDiagram} {σ : E.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface}

/-- **Partners on a biholomorphic diagram.** -/
theorem hasPartners_of_biholomorph
    (hl : range (fun i => range (σ ∘ E.lower i)) = range (range ∘ D.lower))
    (hu : range (fun i => range (σ ∘ E.upper i)) = range (range ∘ D.upper))
    (hw : σ '' range E.w = range D.w) {zE : Finset E.Surface} {z : Finset D.Surface}
    (hz : zE.map σ.toEquiv.toEmbedding = z) (hpath : IsPathIndependent ⟨D, z⟩) :
    HasPartners ⟨E, zE⟩ ⟨D, z⟩ := by
  subst hz
  obtain ⟨g', k', d', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D
  have hdd : d' = E.d := by
    have hi : Injective fun i => range (σ ∘ E.lower i) := fun i i' hii' =>
      injective_range_of_disjoint E.lower_disjoint ((show Injective (⇑σ) from
        σ.injective).image_injective (by simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := exists_equiv_of_range_eq hi (injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hdd
  obtain ⟨π, ha⟩ := exists_perm_of_range_eq (show Injective (⇑σ) from σ.injective)
    E.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := exists_perm_of_range_eq (show Injective (⇑σ) from σ.injective)
    E.upper_disjoint hud' hu
  obtain ⟨τ, hτ⟩ := exists_equiv_of_range_eq (f := σ ∘ E.w) (f' := w')
    (σ.injective.comp E.w_injective) hwi' (by rw [range_comp]; exact hw)
  intro A A' o'
  obtain ⟨T, hm, hV, hg⟩ := _root_.Sutured.SurfaceFloerData.exists_map ha hb
    ({ A.toNearlySymmetricData with
      exists_isNearlySymmetric := A.exists_isNearlySymmetric
      exists_compact := ⟨univ, isCompact_univ, fun p ⟨_, h⟩ => absurd trivial h⟩
      disjoint_closure := A.disjoint_closure } :
      _root_.Sutured.SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper))
  let A₁ : FarFloer.Based.AnalyticData _ :=
    { marked := T.marked
      nearDiagonal := T.nearDiagonal
      metric := T.metric
      isData := T.exists_isNearlySymmetric.choose_spec.1
      meetsEveryRegion := T.meetsEveryRegion
      disjoint_closure := T.disjoint_closure
      w_mem := fun m => hm.ge ⟨E.w (τ m), A.w_mem _, (hτ m).symm⟩ }
  obtain ⟨o₁, ho₁⟩ := hpath A₁ A' o'
  set Φ := realDiffeomorph (symMap (d := E.d) σ) with hΦ
  have hPi : ∀ J ∈ {J | A.IsPath J}, Intertwines Φ J (pullbackPath Φ.symm J) :=
    fun J _ => (intertwines_pullbackPath Φ.symm J).symm
  have hP : MapsTo (pullbackPath Φ.symm) {J | A.IsPath J} {J | A₁.IsPath J} := fun J hJ => by
    show IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric _
    rw [hV]
    exact isNearlySymmetricPathFor_symMap hg (hPi J hJ) hJ
  have hPc : ContinuousOn (pullbackPath Φ.symm) {J | A.IsPath J} := fun J hJ =>
    (tendsto_pullbackPath Φ.symm hJ.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  have hα := image_torus_symMap (σ := σ) ha
  have hβ := image_torus_symMap (σ := σ) hb
  -- the classes correspond
  have hmatch : MatchesClasses ⟨E, zE⟩ ⟨⟨g', k', E.d, hd0', S', hS', lo', up', w', hls', hus', hld',
      hud', htr', hwi', hwn', hlc', huc'⟩, zE.map σ.toEquiv.toEmbedding⟩
      (intersectionImage hα hβ) := fun x y φ μ f hμ hf => by
    have hsum : ∑ i, (f ∘ σ.symm) (w' i) = ∑ i, f (E.w i) := by
      rw [← τ.sum_comp]
      exact Finset.sum_congr rfl fun i _ => congrArg f
        ((congrArg σ.symm (hτ i)).trans (σ.symm_apply_apply _))
    refine ⟨classMap ha hb x.1 y.1 φ, μ, f ∘ σ.symm, (isMaslovIndex_classMap_iff ha hb φ μ).2 hμ,
      fun q hq n => ?_, congrArg (μ - 2 * ·) hsum,
      congrArg₂ (· - ·) (by simp [Finset.sum_map]) hsum⟩
    obtain ⟨p, rfl⟩ := σ.surjective q
    have hc : ∀ {c : Fin E.d → Set E.Surface} {c' : Fin E.d → Set S'} {κ : Equiv.Perm (Fin E.d)},
        (∀ k, c' k = σ '' c (κ k)) → p ∈ curveUnion c → σ p ∈ curveUnion c' :=
          fun {c c' κ} h hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      refine mem_iUnion.2 ⟨κ.symm i, ?_⟩
      rw [h, κ.apply_symm_apply]
      exact mem_image_of_mem σ hi
    have hp : p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper) :=
      fun hp => hq (hp.imp (hc ha) (hc hb))
    exact (isClassMultiplicity_classMap_iff ha hb p φ n).trans ((hf p hp n).trans (by simp))
  have hmb : A.marked = σ.symm '' T.marked := by rw [hm]; simp [image_image]
  have hVb : A.nearDiagonal = symMap σ.symm '' T.nearDiagonal := by
    rw [hV, image_image]
    exact ((image_congr fun x _ => (symMap σ).symm_apply_apply x).trans
      (image_id' A.nearDiagonal)).symm
  refine ⟨pullbackOrientation hα hβ hP hPc hPi o₁, fun N' => ⟨N'.comap hmatch,
    NearlySymmetricData.HoldsForGenericPath.mono (ho₁ N') fun J' hJ' => ?_⟩⟩
  have hG : A.HoldsForGenericPath fun J =>
      N'.HaveSameGroups o' J' N' o₁ (pullbackPath Φ.symm J) :=
    holdsForGenericPath_symMap (σ := σ.symm) (eq_symm_image ha) (eq_symm_image hb) hmb hVb
      hg.symm A₁.exists_isNearlySymmetric A.exists_isNearlySymmetric
      (fun _ J hint hJ₁ => eq_pullbackPath hint ▸ hJ₁) hJ'
  refine NearlySymmetricData.HoldsForGenericPath.mono hG.and_isPath fun J ⟨e, hJ⟩ U hU m => ?_
  refine ⟨(e U hU m).some.trans (N'.haveSameGroups_comap hmatch
    (o := pullbackOrientation hα hβ hP hPc hPi o₁) (o' := o₁) (J := J) 1 (fun x y => ?_) U hU
      m).some⟩
  rw [Pi.one_apply, Pi.one_apply, Units.val_one, one_mul, one_mul]
  refine signedCount_pullback hα hβ hP hPc hPi o₁ hJ fun φ => ?_
  refine and_congr (forall_congr' fun μ => iff_congr
    (isMaslovIndex_classMap_iff ha hb φ μ) Iff.rfl) ⟨fun h i n => ?_, fun h i n => ?_⟩
  · have hi : w' (τ.symm i) = σ (E.w i) := by rw [hτ, τ.apply_symm_apply]; rfl
    exact (isClassMultiplicity_classMap_iff ha hb (E.w i) φ n).symm.trans (hi ▸ h (τ.symm i) n)
  · have hi : w' i = σ (E.w (τ i)) := hτ i
    show IsClassMultiplicity (range ∘ lo') (range ∘ up') (w' i) _ n ↔ n = 0
    rw [hi]
    exact (isClassMultiplicity_classMap_iff ha hb (E.w (τ i)) φ n).trans (h (τ i) n)

/-- Back along a biholomorphism the families of circles correspond. -/
private theorem range_range_comp_symm (τ : E.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface) {n n' : ℕ}
    {a : Fin n → Circle → E.Surface} {a' : Fin n' → Circle → D.Surface}
    (h : range (fun i => range (τ ∘ a i)) = range (range ∘ a')) :
    range (fun i => range (τ.symm ∘ a' i)) = range (range ∘ a) := by
  rw [show (fun i => range (τ.symm ∘ a' i)) = (τ.symm '' ·) ∘ (range ∘ a') from
    funext fun i => range_comp _ _, range_comp, ← h, ← range_comp]
  refine congrArg range (funext fun i => ?_)
  simp only [Function.comp_apply]
  rw [← range_comp]
  exact congrArg range (funext fun u => τ.symm_apply_apply (a i u))

/-- Biholomorphic marked diagrams have partners for each other. -/
theorem hasPartners_pair_of_biholomorph
    (hl : range (fun i => range (σ ∘ E.lower i)) = range (range ∘ D.lower))
    (hu : range (fun i => range (σ ∘ E.upper i)) = range (range ∘ D.upper))
    (hw : σ '' range E.w = range D.w) {zE : Finset E.Surface} {z : Finset D.Surface}
    (hz : zE.map σ.toEquiv.toEmbedding = z) (hE : IsPathIndependent ⟨E, zE⟩)
    (hD : IsPathIndependent ⟨D, z⟩) :
    HasPartners ⟨E, zE⟩ ⟨D, z⟩ ∧ HasPartners ⟨D, z⟩ ⟨E, zE⟩ := by
  refine ⟨hasPartners_of_biholomorph hl hu hw hz hD, hasPartners_of_biholomorph (σ := σ.symm)
    (range_range_comp_symm σ hl) (range_range_comp_symm σ hu) ?_ ?_ hE⟩
  · rw [← hw, image_image]
    simp
  · rw [← hz, Finset.map_map]
    convert Finset.map_refl
    ext p
    exact σ.symm_apply_apply p

/-- **Diffeomorphic marked diagrams have partners for each other**, if they are admissible and the
marks lie off the circles. -/
theorem hasPartners_of_isPointedDiffeomorphism {P Q : MarkedDiagram}
    (e : P.1.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.1.Surface) (hP : P.1.IsAdmissible)
    (hQ : Q.1.IsAdmissible) (he : P.1.IsPointedDiffeomorphism Q.1 e)
    (hz : P.2.map e.toEquiv.toEmbedding = Q.2)
    (hoff : ∀ p ∈ P.2, p ∉ (⋃ i, range (P.1.lower i)) ∪ ⋃ j, range (P.1.upper j)) :
    HasPartners P Q ∧ HasPartners Q P := by
  have hoff' : ∀ q ∈ Q.2, q ∉ (⋃ i, range (Q.1.lower i)) ∪ ⋃ j, range (Q.1.upper j) := by
    rw [← hz]
    intro q hq h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hq
    have back : ∀ {n n'} {a : Fin n → Circle → P.1.Surface} {a' : Fin n' → Circle → Q.1.Surface},
        range (fun i => range (e ∘ a i)) = range (range ∘ a') → e p ∈ ⋃ i, range (a' i) →
          p ∈ ⋃ i, range (a i) := fun {n n' a a'} h hi => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hi
      obtain ⟨j, hj⟩ := h.ge ⟨i, rfl⟩
      obtain ⟨s, hs⟩ := hj.ge hi
      exact mem_iUnion.2 ⟨j, s, e.injective hs⟩
    exact hoff p hp (h.imp (back he.2.1) (back he.2.2.1))
  set F := Beltrami.Deformation.ofDiffeomorph e he.1
  obtain ⟨σ₀, hσ₀, hl₀, hu₀, hw₀⟩ :=
    FarFloer.Based.Beltrami.Deformation.exists_biholomorph_diagramAt_zero F (t := 0)
      Real.smoothTransition.zero
  obtain ⟨σ₁, hσ₁, hl₁, hu₁, hw₁⟩ :=
    FarFloer.Based.Beltrami.Deformation.exists_biholomorph_diagramAt_one e he (t := 1)
      Real.smoothTransition.one
  have hself : ∀ t, IsPathIndependent (markedAt F P.2 t) := fun t => isPathIndependent
    (FarFloer.Based.Beltrami.Deformation.isAdmissible_diagramAt F hP t)
    (notMem_of_mem_pointsAt F P.2 hoff t)
  let R : ℝ → ℝ → Prop := fun s t =>
    HasPartners (markedAt F P.2 s) (markedAt F P.2 t) ∧
      HasPartners (markedAt F P.2 t) (markedAt F P.2 s)
  have htrans : ∀ {a b c}, R a b → R b c → R a c := fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩
  have hnear := eventually_hasPartners F P.2 hP hoff
  have hz₀ : (FarFloer.Based.Beltrami.Deformation.pointsAt F P.2 0).map σ₀.toEquiv.toEmbedding =
      P.2 := by
    refine (Finset.map_map _ _ _).trans ?_
    convert Finset.map_refl
    ext p
    exact (hσ₀ _).trans ((F.toBase 0).apply_symm_apply p)
  have hz₁ : (FarFloer.Based.Beltrami.Deformation.pointsAt F P.2 1).map σ₁.toEquiv.toEmbedding =
      Q.2 := by
    refine (Finset.map_map _ _ _).trans ((congrArg P.2.map (Embedding.ext fun p => ?_)).trans hz)
    exact (hσ₁ _).trans (congrArg e ((F.toBase 1).apply_symm_apply p))
  obtain ⟨a₀, b₀⟩ := hasPartners_pair_of_biholomorph hl₀ hu₀ hw₀ hz₀ (hself 0)
    (isPathIndependent hP hoff)
  obtain ⟨a₁, b₁⟩ := hasPartners_pair_of_biholomorph hl₁ hu₁ hw₁ hz₁ (hself 1)
    (isPathIndependent hQ hoff')
  have huniv : {s | R 0 s} = univ :=
    IsClopen.eq_univ ⟨⟨?_⟩, ?_⟩ ⟨0, (hnear 0).self_of_nhds⟩
  · obtain ⟨h, h'⟩ : R 0 1 := huniv.ge (mem_univ (1 : ℝ))
    exact ⟨(b₀.trans h).trans a₁, (b₁.trans h').trans a₀⟩
  · refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    filter_upwards [hnear s] with t ht h
    exact hs (htrans h ⟨ht.2, ht.1⟩)
  · exact isOpen_iff_mem_nhds.2 fun s hs => (hnear s).mono fun t ht => htrans hs ht

end ComparisonTheorems.HatHomology

end
