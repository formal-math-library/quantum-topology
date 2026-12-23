/-
Isomorphic homology in a flavour along diffeomorphisms, on strong domain antichains.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.MultiplicityBound
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PathIndependence
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusDiffeomorphism

/-!
# Every flavour under diffeomorphisms

On a set of generators closed under classes with a strong domain antichain the multiplicities at
the basepoint are bounded, so counts that agree up to the bound agree in all multiplicities, and
continuation gives isomorphic homologies in every flavour between regular paths.  Hence the
homology of every flavour is unchanged along a deformation of the complex structure, where counts
up to each multiplicity persist, and under diffeomorphisms (Ozsváth and Szabó, Holomorphic disks,
Theorem 7.1 and Lemma 4.14).

## Main definitions

* `FloerAnalysis.FlavourLevels.AreLevelEquivalentOn f D S D' S'`: isomorphic homology in `f`.
* `FloerAnalysis.FlavourLevels.IsBoundedStage N D S`: one basepoint, closed, antichain and bound.

## Main results

* `FloerAnalysis.FlavourLevels.isStepRelation_levelIso`: the argument along deformations applies.
* `FloerAnalysis.FlavourLevels.areLevelEquivalentOn_of_isPointedDiffeomorphism`: diffeomorphisms.
-/

open Set Function HeegaardFloer FloerAnalysis.SymFamily
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FloerAnalysis.FlavourLevels

/-- Isomorphic homology in the flavour `f`. -/
def levelIso (f : Flavour) : CountRelation := fun _ _ _ _ c c' =>
  Nonempty (levelHomology c f.levels ≃ₗ[(ZMod 2)[X]] levelHomology c' f.levels)

/-- At regular paths of any data the homologies of the sets in the flavour `f` are isomorphic. -/
abbrev AreLevelEquivalentOn (f : Flavour) (D : PointedDiagram) (S : Set D.Generator)
    (D' : PointedDiagram) (S' : Set D'.Generator) : Prop :=
  HoldsAtRegularPaths (levelIso f) D S D' S'

/-- Isomorphism is symmetric and transitive. -/
theorem isCountRelation_levelIso (f : Flavour) : IsCountRelation (levelIso f) where
  symm := fun ⟨e⟩ => ⟨e.symm⟩
  trans _ _ _ := fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩

/-- One basepoint, a set closed under classes with a strong domain antichain and the bound `N`. -/
structure IsBoundedStage (N : ℕ) (D : PointedDiagram) (S : Set D.Generator) : Prop where
  /-- One basepoint. -/
  k_eq : D.k = 1
  /-- Closed under classes. -/
  closed : IsClassClosed D S
  /-- A strong domain antichain. -/
  antichain : HasStrongDomainAntichain D S
  /-- The bound. -/
  bound : HasMultiplicityBound N D S

/-- **Coefficients with finite support that a bijection carries to each other have isomorphic
homology in every flavour.** -/
theorem levelIso_of_eq {G G' : Type} [Finite G] [Finite G'] {c : G → G → ℤ → ZMod 2}
    {c' : G' → G' → ℤ → ZMod 2} (hc : HasFiniteSupport c) (hc' : HasFiniteSupport c')
    (e : G ≃ G') (h : ∀ x y (n : ℤ), 0 ≤ n → c' (e x) (e y) n = c x y n)
    {P : G → G → ℤ → Prop} {P' : G' → G' → ℤ → Prop} (f : Flavour) :
    levelIso f G G' P P' c c' := by
  have hneg : ∀ x y n, n < 0 → mapCoeff (ZMod 2) e x y n = 0 := fun x y n hn => by
    simp [mapCoeff, hn.ne]
  refine nonempty_linearEquiv_of_triangular (e := e) (E := fun _ : G' => (0 : ℕ)) hc hc'
    ⟨hneg, fun x y => (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_⟩
    (funext fun x => funext fun y => funext fun n => ?_)
    ⟨fun x => by simp [mapCoeff], fun x y n hn => Or.inl ?_⟩ f
  · by_contra h0
    exact hn (by simp [mapCoeff, show n ≠ 0 from h0])
  · rcases lt_or_ge n 0 with h0 | h0
    · rw [convolve_of_neg _ _ _ _ h0, convolve_of_neg _ _ _ _ h0]
    · rw [convolve_mapCoeff_left _ _ _ _ h0, convolve_mapCoeff_right _ _ _ _ h0,
        ← h x (e.symm y) n h0, e.apply_symm_apply]
  · by_contra hne
    refine hn ?_
    simp only [mapCoeff]
    exact if_neg fun ⟨h1, h2⟩ => hne ⟨h1.symm, h2⟩

/-- **Counts that agree up to the bound give isomorphic homology.** -/
theorem levelIso_setCount_of_eq {N : ℕ} {D D' : PointedDiagram} {S : Set D.Generator}
    {S' : Set D'.Generator} (hS : IsBoundedStage N D S) (hS' : IsBoundedStage N D' S')
    {A : AnalyticData D} {A' : AnalyticData D'} {J : PlusPath D} {J' : PlusPath D'}
    (hJ : IsPlusRegular A J) (hJ' : IsPlusRegular A' J') (e : S ≃ S') (m : Fin D.k)
    (m' : Fin D'.k) (h : ∀ x y (n : ℤ), 0 ≤ n → n ≤ N →
      setCount D' m' J' S' (e x) (e y) n = setCount D m J S x y n) (f : Flavour) :
    levelIso f S S' (setDegree D S) (setDegree D' S') (setCount D m J S)
      (setCount D' m' J' S') := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have := D.finite_generator
  have := D'.finite_generator
  refine levelIso_of_eq
    (A.hasFiniteSupport_setCount (by norm_num) ENNReal.ofNat_ne_top hS.k_eq m
      hS.antichain hJ.1 hJ.2)
    (A'.hasFiniteSupport_setCount (by norm_num) ENNReal.ofNat_ne_top hS'.k_eq m' hS'.antichain
      hJ'.1 hJ'.2) e (fun x y n h0 => ?_) f
  rcases le_or_gt n (N : ℤ) with hn | hn
  · exact h x y n h0 hn
  · rw [hS.bound.setCount_eq_zero hS.k_eq hS.antichain hJ m x y hn,
      hS'.bound.setCount_eq_zero hS'.k_eq hS'.antichain hJ' m' (e x) (e y) hn]

/-- **Independence of data and path**, in every flavour. -/
theorem areLevelEquivalentOn_refl {D : PointedDiagram} (hk : D.k = 1) {S : Set D.Generator}
    (hS : IsClassClosed D S) (hanti : HasStrongDomainAntichain D S) (f : Flavour) :
    AreLevelEquivalentOn f D S D S := by
  intro A A' J J' hJ hJ' m m'
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  rw [Subsingleton.elim m' m]
  exact A.rel_of_two_data A' (fun K => D.IsMinusRegular 3 K)
    (R := fun K K' => levelIso f S S (setDegree D S) (setDegree D S) (setCount D m K S)
      (setCount D m K' S))
    (fun _ _ _ ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩)
    (fun K K' h h' hr hr' => A.nonempty_levelHomology_equiv_of_strongAntichain hp
      ENNReal.ofNat_ne_top hk m h hr h' hr' hanti hS f)
    (fun K K' h h' hr hr' => A'.nonempty_levelHomology_equiv_of_strongAntichain hp
      ENNReal.ofNat_ne_top hk m h hr h' hr' hanti hS f)
    (fun B _ => by
      obtain ⟨G, hG, hGd, hGP⟩ := AnalyticData.holdsForGenericPath_isMinusRegular
        B hp ENNReal.ofNat_ne_top
      exact ⟨G, hG, hGd, fun K hK => (hGP K hK).2⟩) hJ.1 hJ.2 hJ'.1 hJ'.2

/-- **The argument along deformations applies** to isomorphic homology on bounded stages. -/
theorem isStepRelation_levelIso (f : Flavour) (N : ℕ) :
    IsStepRelation (levelIso f) N (IsBoundedStage N) where
  isCountRelation := isCountRelation_levelIso f
  refl h := areLevelEquivalentOn_refl h.k_eq h.closed h.antichain f
  of_eq {D D' S S'} hS hS' {A A' J J'} hJ hJ' e m m' _ h :=
    levelIso_setCount_of_eq hS hS' hJ hJ' e m m' h f
  antichain h := h.antichain.hasDomainAntichain
  deformed {D S} h {T} _ _ _ F t :=
    ⟨h.k_eq, isClassClosed_deformedSet F h.closed t,
      h.antichain.pushforward _ _ (mem_iff_pushGenerator_mem_deformedSet F S t),
      h.bound.pushforward _ _ (mem_iff_pushGenerator_mem_deformedSet F S t)⟩

/-- **A diffeomorphism gives isomorphic homology in every flavour** on a set closed under classes
with a strong domain antichain and its image. -/
theorem areLevelEquivalentOn_of_isPointedDiffeomorphism {D D' : PointedDiagram} (hk : D.k = 1)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (he : D.IsPointedDiffeomorphism D' e) {V : Set D.Generator} {V' : Set D'.Generator}
    (hV : IsClassClosed D V) (hV' : IsClassClosed D' V') (hanti : HasStrongDomainAntichain D V)
    (hanti' : HasStrongDomainAntichain D' V') (himg : IsImageSet e V V') (f : Flavour) :
    AreLevelEquivalentOn f D V D' V' := by
  obtain ⟨σ, -, -, -, hw⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one e he
    (show (Beltrami.Deformation.ofDiffeomorph e he.1).weight 1 = 1 from Real.smoothTransition.one)
  obtain ⟨N, hN⟩ := hanti.exists_hasMultiplicityBound
  obtain ⟨N', hN'⟩ := hanti'.exists_hasMultiplicityBound
  have up : ∀ {E : PointedDiagram} {U : Set E.Generator} {L : ℕ}, L ≤ max N N' →
      HasMultiplicityBound L E U → HasMultiplicityBound (max N N') E U :=
    fun hL h x hx y hy φ g hμ hg hg0 i => (h x hx y hy φ g hμ hg hg0 i).trans (by exact_mod_cast hL)
  exact (isStepRelation_levelIso f (max N N')).holdsAtRegularPaths_of_isPointedDiffeomorphism
    hasPlusPersistence hk e he ⟨hk, hV, hanti, up (le_max_left _ _) hN⟩
    ⟨(k_eq_of_image_range_eq σ.injective hw).trans hk, hV', hanti', up (le_max_right _ _) hN'⟩ himg

end FloerAnalysis.FlavourLevels

end
