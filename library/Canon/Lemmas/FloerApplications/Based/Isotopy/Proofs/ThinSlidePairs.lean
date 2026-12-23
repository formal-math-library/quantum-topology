/-
Lemmas only: a thin slide keeps the hat groups, from signed triangle maps and units.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.OneBasepoint
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinSlide
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Pair
import Canon.Lemmas.FloerApplications.Signs.Slide.Matched
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCore

/-!
# Thin slides and hat groups

Let the lower circles of a based diagram miss the arc of a slide and have a witness at the
basepoints.  For small parameters their generators with the thin family are translates and pairs.
When the hat counts square to zero on generic paths and, near the complex structure, the pairs
carry units and signed triangle maps have units on the translates, such a map is bijective in
homology.  So, with one basepoint, a thin slide keeps the hat groups, and with isotopies every
handleslide does
(Ozsváth and Szabó, Section 9.2; Juhász, Holomorphic discs and sutured manifolds, Theorem 7.2).

## Main definitions

* `FarFloer.Based.HasThinSlidePairs`: the units on the pairs.
* `FarFloer.Based.HasThinSlideMaps`: the signed triangle maps.

## Main results

* `FarFloer.Based.isThinSlideInvariant_hasSameHatGroups`: thin slides.
* `FarFloer.Based.isSlideInvariant_hasSameHatGroups`: slides of upper circles.
-/

open Set Function Filter Topology Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy (IsCircleWitness)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isAdmissible_withCircles
  IsThinSlideInvariant IsSlideInvariant IsMoveRelation isSlideInvariant_of_thin OneBasepoint
  oneBasepoint_of_ne)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam IsThinTranslates IsWindowData IsTranslateBy
  exists_matchedSlide thinCorners)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

section

variable {D : BasedDiagram} {K : Set D.Surface} (B : SlideFrame D.Surface D.d K) (ν η : ℝ)
  {a : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
  (hc : IsDiagramFamily D (thinFamily B ν η))
  (hac : CurveFamily.Crosses a (thinFamily B ν η))

/-- Units of the signed hat count near the complex structure from the copy of a first point on
the kept circle and the translate of a second to the translate of the first and the copy of the
second, where the first comes before. -/
def HasSlidePairUnits (T T' : D.Surface → D.Surface) (before : D.Surface → D.Surface → Prop) :
    Prop :=
  ∀ A : AnalyticData (withCircles ha hc hac),
    ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{J | A.IsPath J}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      HasOrbitSigns A J → ∀ (o : Systems A) (r : Fin D.d → D.Surface) (j₀ j₁ : Fin D.d),
        (∀ j, r j ∈ range (a j) ∩ circleSet B.coreCurve) → j₀ ≠ j₁ →
        r j₀ ∈ range (B.coreCurve B.kept) → r j₁ ∈ range (B.coreCurve B.kept) →
        before (r j₀) (r j₁) →
        ∀ y y' : ↥(univ : Set (withCircles ha hc hac).Generator),
          y.1.1 = SymmetricProductSpace.mk (update (T ∘ r) j₀ (T' (r j₀))) →
          y'.1.1 = SymmetricProductSpace.mk (update (T ∘ r) j₁ (T' (r j₁))) →
            IsUnit (hatSigned o J (single y 1) y')

end

/-- **The units on the pairs of thin slides.**  With a witness off the circles, which miss
the corners of the thin slide, for translates and
copies in given neighbourhoods of the crossings and small parameters, one of every two pairs of
points on the kept circle comes before and carries units. -/
def HasThinSlidePairs : Prop :=
  ∀ (D : BasedDiagram) (K : Set D.Surface) (B : SlideFrame D.Surface D.d K)
    (a : Fin D.d → Circle → D.Surface) (ha : IsDiagramFamily D a)
    (Tw : Set D.Surface), IsDiagramFamily D B.coreCurve →
    CurveFamily.Crosses a B.coreCurve → range D.w ⊆ K → Tw ⊆ K →
    IsCircleWitness (range D.w) Tw a B.coreCurve →
    Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) →
    Disjoint (thinCorners B) (circleSet a) →
    ∃ (N : D.Surface → Set D.Surface) (before : D.Surface → D.Surface → Prop),
      (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) ∧
      (∀ u ∈ circleSet a ∩ range (B.coreCurve B.kept),
        ∀ v ∈ circleSet a ∩ range (B.coreCurve B.kept), u ≠ v → (before u v ↔ ¬ before v u)) ∧
      ∀ (Q Kw : Set D.Surface) (circ : D.Surface → Fin D.d) (lo hi : D.Surface → ℝ)
        (ch : D.Surface → OpenPartialHomeomorph (univ : Set D.Surface) ℂ)
        (q : D.Surface → ZMod 4 → D.Surface), IsWindowData a B.coreCurve Q Kw circ lo hi ch q →
        ∃ ν₁ > 0, ∀ ν ∈ Ioo 0 ν₁, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ T T',
          IsThinTranslates B ν η a Kw circ lo hi N T T' →
            ∀ (hc : IsDiagramFamily D (thinFamily B ν η))
              (hac : CurveFamily.Crosses a (thinFamily B ν η)),
              IsCircleWitness (range D.w) Tw a (thinFamily B ν η) →
                HasSlidePairUnits B ν η ha hc hac T T' before

/-- **The signed triangle maps of thin slides.**  With one basepoint and a witness off the circles,
for translates in given neighbourhoods of the crossings and small parameters, some generator of
the circles before the slide and the thin family has, for some data, signed chain maps near the
complex structure with units on the translates, from and to a system of the other diagram for
each system. -/
def HasThinSlideMaps : Prop :=
  ∀ (D : BasedDiagram) (K : Set D.Surface) (B : SlideFrame D.Surface D.d K)
    (a : Fin D.d → Circle → D.Surface) (ha : IsDiagramFamily D a)
    (hcore : IsDiagramFamily D B.coreCurve) (hx : CurveFamily.Crosses a B.coreCurve)
    (Tw : Set D.Surface), D.k = 1 → range D.w ⊆ K → Tw ⊆ K →
    IsCircleWitness (range D.w) Tw a B.coreCurve →
    Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) →
    Disjoint (thinCorners B) (circleSet a) →
    ∃ N : D.Surface → Set D.Surface,
      (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) ∧
      ∀ (Q Kw : Set D.Surface) (circ : D.Surface → Fin D.d) (lo hi : D.Surface → ℝ)
        (ch : D.Surface → OpenPartialHomeomorph (univ : Set D.Surface) ℂ)
        (q : D.Surface → ZMod 4 → D.Surface), IsWindowData a B.coreCurve Q Kw circ lo hi ch q →
        ∃ ν₁ > 0, ∀ ν ∈ Ioo 0 ν₁, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ T T',
          IsThinTranslates B ν η a Kw circ lo hi N T T' →
            ∀ (hc : IsDiagramFamily D (thinFamily B ν η))
              (hac : CurveFamily.Crosses a (thinFamily B ν η)),
              IsCircleWitness (range D.w) Tw a (thinFamily B ν η) →
                ∃ θ, θ ∈ torus (range ∘ B.coreCurve) ∧ θ ∈ torus (range ∘ thinFamily B ν η) ∧
                  ∃ (A : AnalyticData (withCircles ha hc hac))
                    (A' : AnalyticData (withCircles ha hcore hx)),
                    (∀ o' : Systems A', ∃ o : Systems A,
                      HasNearHatMaps o o' θ (IsTranslateBy a T)) ∧
                    ∀ o : Systems A, ∃ o' : Systems A',
                      HasNearHatMaps o o' θ (IsTranslateBy a T)

variable (hsame : ∀ P : BasedDiagram, P.IsAdmissible → HasSameHatGroups P P)
  (hsq : ∀ P : BasedDiagram, P.IsAdmissible → HasHatSquareZero P)
  (hpairs : HasThinSlidePairs) (hmaps : HasThinSlideMaps)

include hsame hsq hpairs hmaps in
/-- **A thin slide keeps the hat groups** of diagrams with one basepoint. -/
theorem isThinSlideInvariant_hasSameHatGroups :
    IsThinSlideInvariant (OneBasepoint HasSameHatGroups) := by
  classical
  intro D K B a ha hcore hx Tw hwK _ hTK harc hcorners hthin hwit
  have hseg : segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ B.window :=
    FarFloer.Signs.segment_subset_window B
  have hcoreK : Disjoint K (circleSet B.coreCurve) := disjoint_iUnion_right.2 fun l => by
    rw [B.range_coreCurve l]
    refine disjoint_left.2 ?_
    rintro x hxK ⟨θ, rfl⟩
    exact B.isBandFamily_shell.notMem l (θ, 0) (by simp) hxK
  have hw₀ := hwit _ hcore hcoreK
  have hR : (withCircles ha hcore hx).IsAdmissible := isAdmissible_withCircles ha hcore hx hw₀
  obtain ⟨N₁, before, hN₁, htotal, hunits⟩ :=
    hpairs D K B a ha Tw hcore hx hwK hTK hw₀ harc hcorners
  have hwoff : range D.w ⊆ (univ \ (circleSet a ∪ circleSet B.coreCurve)) \
      B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨trivial, (withCircles ha hcore hx).w_notMem i⟩, fun hc =>
      disjoint_left.1 B.disjoint_avoid (image_mono hseg hc) (hwK (mem_range_self i))⟩
  have hmatch := fun (N : D.Surface → Set D.Surface)
      (hN : ∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) =>
    exists_matchedSlide (B := B) (withCircles ha hcore hx).isCurveFamily_lower
      ha.isSmoothEmbedding (withCircles ha hcore hx).isCurveFamily_upper hx harc
      (finite_range D.w) hwoff hR hN before htotal
  by_cases hk : D.k = 1
  swap
  · obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, ν₀, hν₀, hmatched⟩ := hmatch N₁ hN₁
    obtain ⟨η, P, _, _, H, -⟩ := (hmatched _ ⟨half_pos hν₀, half_lt_self hν₀⟩).exists
    exact ⟨_, η, P, hthin _ η P, H.crosses, oneBasepoint_of_ne rfl hk⟩
  obtain ⟨N₂, hN₂, htriangles⟩ := hmaps D K B a ha hcore hx Tw hk hwK hTK hw₀ harc hcorners
  obtain ⟨Q, Kw, circ, lo, hi, ch, q, -, -, hfar, -, -, -, -, ν₀, hν₀, hmatched⟩ :=
    hmatch _ fun p hp => inter_mem (hN₁ p hp) (hN₂ p hp)
  obtain ⟨ν₁, hν₁, hunits⟩ := hunits Q Kw circ lo hi ch q hfar
  obtain ⟨ν₂, hν₂, htriangles⟩ := htriangles Q Kw circ lo hi ch q hfar
  obtain ⟨ν, hν⟩ := exists_between (lt_min hν₀ (lt_min hν₁ hν₂))
  obtain ⟨η, ⟨⟨P, T, T', H, E, _, pos, j₀, j₁, e, hpos, hposx, hpair, hel, her₀, her₁, hcrit⟩,
    hunit⟩, hmap⟩ :=
    (((hmatched ν ⟨hν.1, hν.2.trans_le (min_le_left _ _)⟩).and
      (hunits ν ⟨hν.1, hν.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)).and
      (htriangles ν ⟨hν.1, hν.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩)).exists
  have hc : IsDiagramFamily D (thinFamily B ν η) := hthin ν η P
  have hcK : Disjoint K (circleSet (thinFamily B ν η)) := disjoint_iUnion_right.2 fun l =>
    ((FarFloer.Signs.thinFamilyAt_spec P (right_mem_Icc.2 zero_le_one)).1 l).2.symm
  have hw₁ := hwit _ hc hcK
  have hRc : (withCircles ha hc H.crosses).IsAdmissible :=
    isAdmissible_withCircles ha hc H.crosses hw₁
  obtain ⟨θ, hθb, -, A, A', hforth, hback⟩ :=
    hmap T T' (H.mono fun _ => inter_subset_right) hc H.crosses hw₁
  refine ⟨ν, η, P, hc, H.crosses, rfl, fun _ => ?_⟩
  -- the generators as types
  set LQ := Finsupp.domLCongr (R := ℤ) (M := ℤ)
    (Equiv.Set.univ (withCircles ha hcore hx).Generator) with hLQ
  set LP := Finsupp.domLCongr (R := ℤ) (M := ℤ)
    (Equiv.Set.univ (withCircles ha hc H.crosses).Generator) with hLP
  have hLQs : ∀ x, LQ.symm (single x 1) = single ⟨x, mem_univ x⟩ 1 := fun x => by
    simp [hLQ, Finsupp.domLCongr_symm]
  have hLPs : ∀ x, LP.symm (single x 1) = single ⟨x, mem_univ x⟩ 1 := fun x => by
    simp [hLP, Finsupp.domLCongr_symm]
  have hLPa : ∀ f y, LP f y = f ⟨y, mem_univ y⟩ := fun f y => by
    simp [hLP, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]
  have hkey : ∀ (o : Systems A) (o' : Systems A'), HasNearHatMaps o o' θ (IsTranslateBy a T) →
      HasMapPairs A A' o o' := by
    intro o o' hnear Good Good' hG hG'
    obtain ⟨J, J', hJ, -, ⟨hgJ, hsJ, hdJ⟩, ⟨hgJ', -, hdJ'⟩, hnJ, -, F, hFsupp, hcomm, hFunit⟩ :=
      hnear _ _ (holdsForGenericPath_orbitSigns_square (hsq _ hRc) A hG)
        (holdsForGenericPath_orbitSigns_square (hsq _ hR) A' hG') _ (fun _ => True)
        (hunit T T' (H.mono fun _ => inter_subset_left) hc H.crosses hw₁ A)
        (Eventually.of_forall fun _ => trivial)
    refine ⟨J, J', hgJ, hgJ', F, hcomm, ?_⟩
    obtain ⟨hi', hs'⟩ := hcrit ℤ (LQ.toLinearMap ∘ₗ hatSigned o' J' ∘ₗ LQ.symm.toLinearMap)
      (LP.toLinearMap ∘ₗ hatSigned o J ∘ₗ LP.symm.toLinearMap)
      (LP.toLinearMap ∘ₗ F ∘ₗ LQ.symm.toLinearMap)
      (LinearMap.ext fun v => by
        simpa using congrArg LQ (LinearMap.congr_fun (hdJ' o') (LQ.symm v)))
      (LinearMap.ext fun v => by
        simpa using congrArg LP (LinearMap.congr_fun (hdJ o) (LP.symm v)))
      (LinearMap.ext fun v => by
        simpa using congrArg LP (LinearMap.congr_fun hcomm (LQ.symm v)))
      (fun x => by
        simpa [hLQs, hLPa] using hFunit ⟨x, mem_univ x⟩ ⟨e (.inl x), mem_univ _⟩
          ⟨pos (.inl x), fun k => (hpos _ k).1, hposx x, (hel x).symm⟩)
      (fun m => by
        obtain ⟨hne, h₀, h₁, hbefore⟩ := hpair m
        simpa [hLPs, hLPa] using hnJ hsJ o _ _ _ (hpos _) hne h₀ h₁ hbefore
          ⟨e (.inr (.inl m)), mem_univ _⟩ ⟨e (.inr (.inr m)), mem_univ _⟩ (her₀ m) (her₁ m))
      (fun x y h => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hLQs, hLPa] at h
        obtain ⟨f, hdom, hfw, hnn⟩ := hFsupp _ _ h
        exact ⟨θ, f, hdom, hθb, hfw, hnn⟩)
      fun y y' h => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hLPs, hLPa] at h
        obtain ⟨φ, f, hf, hfw, hnn⟩ := exists_domain_of_hatSigned_ne_zero A hJ o h
        exact ⟨φ, f, hf, hfw, fun v hv => hnn v fun hv' =>
          hv'.elim (fun h' => hv.1.2 (Or.inl h')) hv.2⟩
    refine ⟨fun v hv hFv => ?_, fun v hv => ?_⟩
    · obtain ⟨u, hu⟩ := hFv
      obtain ⟨u', hu'⟩ := hi' (LQ v) (by simp [hv]) ⟨LP u, by simp [hu]⟩
      exact ⟨LQ.symm u', LQ.injective (by simpa using hu')⟩
    · obtain ⟨u', hu', w, hw⟩ := hs' (LP v) (by simp [hv])
      refine ⟨LQ.symm u', by simpa using hu', LP.symm w, LP.injective ?_⟩
      simpa [map_sub] using hw
  exact hasSameHatGroups_of_mapPairs (hsame _ hRc) (hsame _ hR) A A'
    (fun o' => (hforth o').imp fun o ho => hkey o o' ho)
    fun o => (hback o).imp fun o' ho => hkey o o' ho

include hsame hsq hpairs hmaps in
/-- **Slides of upper circles keep the hat groups.** -/
theorem isSlideInvariant_hasSameHatGroups
    (hR : IsMoveRelation HasSameHatGroups) : IsSlideInvariant (OneBasepoint HasSameHatGroups) :=
  isSlideInvariant_of_thin hR.oneBasepoint
    (isThinSlideInvariant_hasSameHatGroups hsame hsq hpairs hmaps)

end FarFloer.Based

end
