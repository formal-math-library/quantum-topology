/-
Pointed diagrams that a biholomorphism of their surfaces matches.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.ALG.RelativeGradingLaws
import Canon.Lemmas.FloerAnalysis.CONT.Transport.NearlySymmetric
import Canon.HeegaardFloer.Holomorphic.Flavour
import Canon.Lemmas.Manifold3.DiagramTransport

/-!
# Diagrams matched by a biholomorphism

A biholomorphism of the surfaces of two pointed diagrams that carries the lower circles, the
upper circles and the basepoints of the one onto those of the other as sets carries admissibility
and filtrations, and carries data and generic paths to data and paths with equivalent complexes.
The circles may be numbered and parametrised differently.

## Main results

* `FloerAnalysis.Transport.exists_perm_of_range_eq`: equal sets of circles differ by a numbering.
* `FloerAnalysis.Transport.vanishesOnPeriodic_map`, `FloerAnalysis.Transport.isAdmissible_map`.
* `FloerAnalysis.Transport.exists_analyticData_map`,
  `FloerAnalysis.Transport.exists_areEquivalentForGenericPaths_map`: transported data and paths.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer Set Filter

namespace FloerAnalysis.Transport

/-- Two injective families with the same members differ by a numbering. -/
theorem exists_equiv_of_range_eq {ι ι' T : Type*} {f : ι → T} {f' : ι' → T}
    (hf : Function.Injective f) (hf' : Function.Injective f') (h : range f = range f') :
    ∃ τ : ι' ≃ ι, ∀ i, f' i = f (τ i) :=
  ⟨(Equiv.ofInjective f' hf').trans ((Equiv.setCongr h.symm).trans (Equiv.ofInjective f hf).symm),
    fun i => (Equiv.apply_ofInjective_symm hf ⟨f' i, h ▸ mem_range_self i⟩).symm⟩

/-- Disjoint circles are distinct as sets. -/
theorem injective_range_of_disjoint {ι T : Type*} {γ : ι → Circle → T}
    (h : Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i'))) :
    Function.Injective fun i => range (γ i) := by
  intro i i' hii'
  by_contra hne
  have h1 : Disjoint (range (γ i)) (range (γ i)) := by
    have h2 : Disjoint (range (γ i)) (range (γ i')) := h hne
    rwa [show range (γ i') = range (γ i) from hii'.symm] at h2
  exact (range_nonempty (γ i)).ne_empty (disjoint_self.1 h1)

/-- Circles with the same images up to `σ` are renumberings. -/
theorem exists_perm_of_range_eq {T T' : Type*} {σ : T → T'} (hσ : Function.Injective σ) {d : ℕ} {γ : Fin d → Circle → T}
    {γ' : Fin d → Circle → T'}
    (hγ : Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i')))
    (hγ' : Pairwise fun i i' => Disjoint (range (γ' i)) (range (γ' i')))
    (h : range (fun i => range (σ ∘ γ i)) = range (range ∘ γ')) :
    ∃ π : Equiv.Perm (Fin d), ∀ k, (range ∘ γ') k = σ '' (range ∘ γ) (π k) := by
  have hi : Function.Injective fun i => range (σ ∘ γ i) := fun i i' hii' =>
    injective_range_of_disjoint hγ (hσ.image_injective (by
      simpa only [range_comp] using hii'))
  obtain ⟨π, hπ⟩ := exists_equiv_of_range_eq hi (injective_range_of_disjoint hγ') h
  exact ⟨π, fun k => (hπ k).trans (range_comp σ _)⟩

section Relations

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d : ℕ} {σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}
  {π ρ : Equiv.Perm (Fin d)} (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k))
  {l l' : ℕ} {w : Fin l → S} {w' : Fin l' → S'} (τ : Fin l' ≃ Fin l)
  (hw : ∀ i, w' i = σ (w (τ i)))

include ha hb hw in
/-- The relative degrees of generators and of their images agree. -/
theorem degree_iff (x y : ↥(torus a ∩ torus b)) (m : ℤ) :
    (∃ (φ : WhitneyClass (torus a') (torus b') (symMap σ x.1) (symMap σ y.1)) (μ : ℤ)
        (nw : Fin l' → ℤ), IsMaslovIndex a' b' φ μ ∧
          (∀ i, IsClassMultiplicity a' b' (w' i) φ (nw i)) ∧ m = maslovDifference μ nw) ↔
      ∃ (φ : WhitneyClass (torus a) (torus b) x.1 y.1) (μ : ℤ) (nw : Fin l → ℤ),
        IsMaslovIndex a b φ μ ∧ (∀ i, IsClassMultiplicity a b (w i) φ (nw i)) ∧
          m = maslovDifference μ nw := by
  constructor
  · rintro ⟨φ', μ, nw, hμ, hn, hm⟩
    obtain ⟨φ, rfl⟩ := (classMap ha hb x.1 y.1).surjective φ'
    refine ⟨φ, μ, nw ∘ τ.symm, (isMaslovIndex_classMap_iff ha hb φ μ).1 hμ, fun i => ?_, ?_⟩
    · have h := hn (τ.symm i)
      rw [hw, τ.apply_symm_apply] at h
      exact (isClassMultiplicity_classMap_iff ha hb _ φ _).1 h
    · rw [hm, maslovDifference, maslovDifference, ← τ.symm.sum_comp nw]
      rfl
  · rintro ⟨φ, μ, nw, hμ, hn, hm⟩
    refine ⟨classMap ha hb x.1 y.1 φ, μ, nw ∘ τ, (isMaslovIndex_classMap_iff ha hb φ μ).2 hμ,
      fun i => ?_, ?_⟩
    · rw [hw]
      exact (isClassMultiplicity_classMap_iff ha hb _ φ _).2 (hn (τ i))
    · rw [hm, maslovDifference, maslovDifference, ← τ.sum_comp nw]
      rfl

include ha hb in
/-- The differences of levels of generators and of their images agree. -/
theorem level_iff (z : Finset S) (x y : ↥(torus a ∩ torus b)) {Γ : Type*} [AddGroupWithOne Γ]
    (r : Γ) (hw : ∀ i, ∃ j, w' i = σ (w j)) (hw' : ∀ j, ∃ i, w' i = σ (w j)) :
    (∀ (φ : WhitneyClass (torus a') (torus b') (symMap σ x.1) (symMap σ y.1)) (c : ℤ)
        (n : S' → ℤ), (∀ i, IsClassMultiplicity a' b' (w' i) φ c) →
        (∀ p ∈ z.map σ.toEquiv.toEmbedding, IsClassMultiplicity a' b' p φ (n p)) →
        r = ((∑ p ∈ z.map σ.toEquiv.toEmbedding, (n p - c) : ℤ) : Γ)) ↔
      ∀ (φ : WhitneyClass (torus a) (torus b) x.1 y.1) (c : ℤ) (n : S → ℤ),
        (∀ i, IsClassMultiplicity a b (w i) φ c) →
        (∀ p ∈ z, IsClassMultiplicity a b p φ (n p)) → r = ((∑ p ∈ z, (n p - c) : ℤ) : Γ) := by
  constructor
  · intro h φ c n hc hn
    have key := h (classMap ha hb x.1 y.1 φ) c (n ∘ σ.symm) (fun i => ?_) ?_
    · rw [Finset.sum_map] at key
      simpa using key
    · obtain ⟨j, hj⟩ := hw i
      rw [hj]
      exact (isClassMultiplicity_classMap_iff ha hb _ φ _).2 (hc j)
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
      simpa using (isClassMultiplicity_classMap_iff ha hb q φ _).2 (hn q hq)
  · intro h φ' c n hc hn
    obtain ⟨φ, rfl⟩ := (classMap ha hb x.1 y.1).surjective φ'
    have key := h φ c (n ∘ σ) (fun j => ?_) fun p hp => ?_
    · rw [Finset.sum_map]
      exact key
    · obtain ⟨i, hi⟩ := hw' j
      exact (isClassMultiplicity_classMap_iff ha hb _ φ _).1 (hi ▸ hc i)
    · exact (isClassMultiplicity_classMap_iff ha hb p φ _).1
        (hn _ (Finset.mem_map_of_mem _ hp))

end Relations

variable {D D' : PointedDiagram} {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface}
  (hl : range (fun i => range (σ ∘ D.lower i)) = range (range ∘ D'.lower))
  (hu : range (fun i => range (σ ∘ D.upper i)) = range (range ∘ D'.upper))
  (hw : σ '' range D.w = range D'.w)

/-- The union of the circles of a matched family is the image of the union. -/
theorem circleSet_eq_image {T T' : Type*} {σ : T → T'} {d d' : ℕ} {γ : Fin d → Circle → T}
    {γ' : Fin d' → Circle → T'}
    (h : range (fun i => range (σ ∘ γ i)) = range (range ∘ γ')) :
    Manifold3.circleSet γ' = σ '' Manifold3.circleSet γ := by
  simp only [Manifold3.circleSet, image_iUnion, ← range_comp]
  rw [← sUnion_range, ← sUnion_range, h]
  rfl

include hl in
/-- The inverse matches the circles backwards. -/
theorem range_symm_eq :
    range (fun i => range (σ.symm ∘ D'.lower i)) = range (range ∘ D.lower) := by
  have h := congrArg (fun F : Set (Set D'.Surface) => (σ.symm '' ·) '' F) hl
  rw [← range_comp, ← range_comp] at h
  have h1 : ((σ.symm '' ·) ∘ fun i => range (σ ∘ D.lower i)) = range ∘ D.lower :=
    funext fun i => by simp [← range_comp, Function.comp_def]
  have h2 : ((σ.symm '' ·) ∘ (range ∘ D'.lower)) = fun i => range (σ.symm ∘ D'.lower i) :=
    funext fun i => by simp [← range_comp]
  rw [h1, h2] at h
  exact h.symm

include hl hu hw

/-- A periodic domain of the second diagram gives one of the first. -/
theorem isPeriodicDomain_comp {P : D'.Surface → ℤ}
    (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D'.lower)
      (Manifold3.circleSet D'.upper) (range D'.w) P) :
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
      (range D.w) (P ∘ σ) := by
  refine Manifold3.IsPeriodicDomain.comp
    (show Topology.IsEmbedding (⇑σ) from σ.toHomeomorph.isEmbedding) ?_
  rw [image_univ, (show Function.Surjective (⇑σ) from σ.surjective).range_eq, ← circleSet_eq_image hl, ← circleSet_eq_image hu, hw]
  exact hP

/-- Admissibility is carried. -/
theorem isAdmissible_map (hD : D.IsAdmissible) : D'.IsAdmissible := by
  intro P hP h0 y hy
  have hmem : ∀ x, x ∈ univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) ↔
      σ x ∈ univ \ (Manifold3.circleSet D'.lower ∪ Manifold3.circleSet D'.upper) := fun x => by
    simp [circleSet_eq_image hl, circleSet_eq_image hu]
  obtain ⟨x, rfl⟩ := σ.surjective y
  exact hD (P ∘ σ) (isPeriodicDomain_comp hl hu hw hP) (fun x hx => h0 _ ((hmem x).1 hx)) x
    ((hmem x).2 hy)

/-- A filtering set of points is carried to a filtering set. -/
theorem vanishesOnPeriodic_map {z : Finset D.Surface} (hz : D.VanishesOnPeriodic z) :
    D'.VanishesOnPeriodic (z.map σ.toEquiv.toEmbedding) := fun P hP => by
  rw [Finset.sum_map]
  exact hz _ (isPeriodicDomain_comp hl hu hw hP)

omit hl hu hw in
/-- A bijection of generators that carries differential, degrees and levels carries the relatively
graded complex. -/
theorem isRelativelyGradedComplex_of_equiv {G G' : Type*} (e : G ≃ G')
    {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop} {A : G → ℤ}
    {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {deg' : G' → G' → ℤ → Prop} {A' : G' → ℤ}
    (hd : ∀ v, d' (Finsupp.domLCongr (R := ZMod 2) e v) = Finsupp.domLCongr (R := ZMod 2) e (d v))
    (hdeg : ∀ x y m, deg' (e x) (e y) m ↔ deg x y m) (hA : ∀ x, A' (e x) = A x)
    (h : IsRelativelyGradedComplex d deg A) : IsRelativelyGradedComplex d' deg' A' := by
  have hs : ∀ x, ∀ y' ∈ (d' (Finsupp.single (e x) 1)).support,
      ∃ y, e y = y' ∧ y ∈ (d (Finsupp.single x 1)).support := by
    intro x y' hy'
    rw [← Finsupp.domLCongr_single (R := ZMod 2) e x 1, hd, Finsupp.mem_support_iff] at hy'
    refine ⟨e.symm y', e.apply_symm_apply y', Finsupp.mem_support_iff.2 ?_⟩
    simpa [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
      using hy'
  refine ⟨?_, exists_grading_of_laws (fun x => ?_) (fun x y m => ?_) (fun x y z m n => ?_),
    fun x y hy => ?_, fun x y hy => ?_,
    h.exists_level_le.imp fun _ hs => e.surjective.forall.2 fun x => (hA x).trans_le (hs x)⟩
  · refine LinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) e).surjective v
    rw [LinearMap.comp_apply, hd, hd]
    simpa using congrArg (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) e)
      (LinearMap.congr_fun h.d_comp_d u)
  · obtain ⟨x, rfl⟩ := e.surjective x
    exact (hdeg x x 0).2 (h.deg_self x)
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hdeg, hdeg]
    exact h.deg_symm x y m
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [hdeg, hdeg, hdeg]
    exact h.deg_add x y z m n
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl, hy'⟩ := hs x y hy
    exact (hdeg x y 1).2 (h.deg_of_mem_support x y hy')
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl, hy'⟩ := hs x y hy
    rw [hA, hA]
    exact h.level_le_of_mem_support x y hy'

omit hl hu hw in
/-- An equivalence with a complex is one with each of its copies. -/
theorem areFilteredHomotopyEquivalent_of_equiv {H G G' : Type*} (e : G ≃ G')
    {δ : (H →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)} {degH : H → H → ℤ → Prop} {B : H → ℤ}
    {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop} {A : G → ℤ}
    {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {deg' : G' → G' → ℤ → Prop} {A' : G' → ℤ}
    (hd : ∀ v, d' (Finsupp.domLCongr (R := ZMod 2) e v) = Finsupp.domLCongr (R := ZMod 2) e (d v))
    (hdeg : ∀ x y m, deg' (e x) (e y) m ↔ deg x y m) (hA : ∀ x, A' (e x) = A x)
    (h : AreFilteredHomotopyEquivalent δ degH B d deg A) :
    AreFilteredHomotopyEquivalent δ degH B d' deg' A' := by
  refine h.trans (AreFilteredHomotopyEquivalent.of_generatorEquiv h.2.1
    (isRelativelyGradedComplex_of_equiv e hd hdeg hA h.2.1) e (fun x y m => (hdeg x y m).symm) hA
    fun x => ?_)
  rw [← Finsupp.domLCongr_single (R := ZMod 2) e x 1, hd]
  simp [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

/-- **Transported data.**  Analytic data of a diagram give analytic data of a diagram matched with
it by a biholomorphism such that, when `P` holds for a generic path, a generic path of the new
data is the image of one with `P`; the two then have the same counts of discs at corresponding
points and equivalent complexes: any complex equivalent to that of the first is equivalent to that
of the second. -/
theorem exists_analyticData_map (A : AnalyticData D) :
    ∃ A' : AnalyticData D', A'.marked = σ '' A.marked ∧ ∀ P, A.HoldsForGenericPath P →
      A'.HoldsForGenericPath fun J' => ∃ J, P J ∧
        (∃ g : D.Generator ≃ D'.Generator,
          (∀ (h : D'.d = D.d) (x : D.Generator) (q : Fin D.d → D.Surface),
            x.1 = SymmetricProductSpace.mk q →
              (g x).1 = SymmetricProductSpace.mk fun i => σ (q (Fin.cast h i))) ∧
          ∀ x y (p : D.Surface) (n : ℤ),
          levelCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) (σ p) J'
              (g x).1 (g y).1 n =
            levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p J
              x.1 y.1 n) ∧ ∀ (D₀ : PointedDiagram) J₀
        (z₀ : Finset D₀.Surface) (z : Finset D.Surface),
        AreHatEquivalent D₀ J₀ z₀ D J z →
          AreHatEquivalent D₀ J₀ z₀ D' J' (z.map σ.toEquiv.toEmbedding) := by
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  have hdd : d' = D.d := by
    have hi : Function.Injective fun i => range (σ ∘ D.lower i) := fun i i' hii' =>
      injective_range_of_disjoint D.lower_disjoint ((show Function.Injective (⇑σ) from σ.injective).image_injective (by
        simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := exists_equiv_of_range_eq hi (injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hdd
  obtain ⟨π, ha⟩ := exists_perm_of_range_eq (show Function.Injective (⇑σ) from σ.injective) D.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := exists_perm_of_range_eq (show Function.Injective (⇑σ) from σ.injective) D.upper_disjoint hud' hu
  obtain ⟨τ, hτ⟩ := exists_equiv_of_range_eq (f := σ ∘ D.w) (f' := w')
    (σ.injective.comp D.w_injective) hwi' (by rw [range_comp]; exact hw)
  obtain ⟨g, hg⟩ := exists_isImageMetric σ A.metric
  have hU : (⋃ k, range (lo' k) ∪ range (up' k)) =
      σ '' ⋃ k, range (D.lower k) ∪ range (D.upper k) := by
    simp only [iUnion_union_distrib, image_union]
    exact congrArg₂ (· ∪ ·) (circleSet_eq_image hl) (circleSet_eq_image hu)
  refine ⟨⟨⟨σ '' A.marked, symMap σ '' A.nearDiagonal, g,
    (exists_isNearlySymmetric_symMap ha hb rfl rfl hg A.exists_isNearlySymmetric).elim
      fun _ h => h.1,
    fun x hx => ?_⟩, ?_, fun m => ?_⟩, rfl, fun P hP => ?_⟩
  · obtain ⟨y, rfl⟩ := σ.surjective x
    obtain ⟨q, hq, hqy⟩ := A.meetsEveryRegion y fun hy => hx (hU ▸ mem_image_of_mem σ hy)
    refine ⟨σ q, mem_image_of_mem σ hq, ?_⟩
    change σ q ∈ connectedComponentIn (⋃ k, range (lo' k) ∪ range (up' k))ᶜ (σ y)
    rw [hU, ← image_compl_eq (show Function.Bijective (⇑σ) from σ.toEquiv.bijective),
      ← BordismB.image_connectedComponentIn_of_isEmbedding
        (show Topology.IsEmbedding (⇑σ) from σ.toHomeomorph.isEmbedding) rfl]
    exact mem_image_of_mem σ hqy
  · rw [show closure (symMap σ '' A.nearDiagonal) = symMap σ '' closure A.nearDiagonal from
      ((symMap (d := D.d) σ).toHomeomorph.image_closure _).symm, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ (hxT | hxT)
    · exact Set.disjoint_left.1 A.disjoint_closure hx
        (Or.inl ((symMap σ).symm_apply_apply x ▸ mapsTo_symMap_symm ha hxT))
    · exact Set.disjoint_left.1 A.disjoint_closure hx
        (Or.inr ((symMap σ).symm_apply_apply x ▸ mapsTo_symMap_symm hb hxT))
  · exact ⟨D.w (τ m), A.w_mem _, (hτ m).symm⟩
  refine holdsForGenericPath_symMap ha hb rfl rfl hg A.exists_isNearlySymmetric _
    (fun J J' hJJ hPJ => ⟨J, hPJ, ⟨generatorMap ha hb, fun _ x q hq => by
        rw [coe_generatorMap, hq, symMap_mk]; rfl, fun x y p n => ?_⟩,
      fun D₀ J₀ z₀ z h => ?_⟩) hP
  · rw [levelCount, levelCount]
    refine if_congr Iff.rfl rfl ?_
    have hmatch := matchesDisks_classMap ha hb hJJ
    exact ComplexTransport.diskCount_eq_of_matchesDisks hmatch x y fun φ =>
      and_congr (forall_congr' fun μ => imp_congr ((hmatch x y φ).1 μ) Iff.rfl)
        (forall_congr' fun k => iff_congr (isClassMultiplicity_classMap_iff ha hb p φ k) Iff.rfl)
  set e := generatorMap ha hb with he
  have hd : ∀ v, hatFloerDifferential SymmetricProductSpace.mk (range ∘ lo') (range ∘ up') w' w'
      J' (Finsupp.domLCongr (R := ZMod 2) e v) = Finsupp.domLCongr (R := ZMod 2) e
        (D.hatDifferential J v) :=
    hatFloerDifferential_conj ha hb hJJ (by rw [union_self, union_self]; exact hw)
  have hex : ∀ i, ∃ j, w' i = σ (D.w j) := fun i => ⟨τ i, hτ i⟩
  have hex' : ∀ j, ∃ i, w' i = σ (D.w j) := fun j =>
    ⟨τ.symm j, by rw [hτ, τ.apply_symm_apply]; rfl⟩
  refine ⟨areFilteredHomotopyEquivalent_of_equiv e hd (degree_iff ha hb τ hτ) (fun _ => rfl) h.1,
    fun hz₀ => ?_, fun hz => ?_⟩
  · obtain ⟨hv, hex₀, hpart⟩ := h.2.1 hz₀
    refine ⟨vanishesOnPeriodic_map hl hu hw hv, hex₀, fun B hB => ?_⟩
    obtain ⟨L, hL, hBL⟩ := hpart B hB
    refine ⟨L ∘ e.symm, fun x' y' => ?_, areFilteredHomotopyEquivalent_of_equiv e hd
      (degree_iff ha hb τ hτ) (fun x => by simp) hBL⟩
    obtain ⟨x, rfl⟩ := e.surjective x'
    obtain ⟨y, rfl⟩ := e.surjective y'
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact (level_iff ha hb z x y _ hex hex').2 (hL x y)
  · have hzD : D.VanishesOnPeriodic z := fun P hP => by
      have h1 := hz (P ∘ σ.symm) ?_
      · rw [Finset.sum_map] at h1
        simpa using h1
      · refine Manifold3.IsPeriodicDomain.comp
          (show Topology.IsEmbedding (⇑σ.symm) from σ.symm.toHomeomorph.isEmbedding) ?_
        have e1 : ∀ s, σ.symm '' (σ '' s) = s := fun s => by simp [image_image]
        rw [image_univ, (show Function.Surjective (⇑σ.symm) from σ.symm.surjective).range_eq, circleSet_eq_image hl, circleSet_eq_image hu,
          ← hw, e1, e1, e1]
        exact hP
    obtain ⟨hv, ⟨L, hL⟩, hpart⟩ := h.2.2 hzD
    refine ⟨hv, ⟨L ∘ e.symm, fun x' y' => ?_⟩, fun L' hL' => ?_⟩
    · obtain ⟨x, rfl⟩ := e.surjective x'
      obtain ⟨y, rfl⟩ := e.surjective y'
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact (level_iff ha hb z x y _ hex hex').2 (hL x y)
    · obtain ⟨B, hB, hLB⟩ := hpart (L' ∘ e) fun x y =>
        (level_iff ha hb z x y _ hex hex').1 (hL' (e x) (e y))
      exact ⟨B, hB, (areFilteredHomotopyEquivalent_of_equiv e hd (degree_iff ha hb τ hτ)
        (fun _ => rfl) hLB.symm).symm⟩

/-- **Equivalence for generic paths is carried** to the transported data. -/
theorem exists_areEquivalentForGenericPaths_map (A : AnalyticData D) :
    ∃ A' : AnalyticData D', A'.marked = σ '' A.marked ∧
      ∀ (D₀ : PointedDiagram) (A₀ : AnalyticData D₀) (z₀ : Finset D₀.Surface)
        (z : Finset D.Surface), AreHatEquivalentForGenericPaths A₀ z₀ A z →
          AreHatEquivalentForGenericPaths A₀ z₀ A' (z.map σ.toEquiv.toEmbedding) := by
  obtain ⟨A', hm, hgen⟩ := exists_analyticData_map hl hu hw A
  refine ⟨A', hm, fun D₀ A₀ z₀ z ⟨P₀, P, hP₀, hP, h⟩ => ?_⟩
  exact ⟨P₀, _, hP₀, hgen P hP, fun J₀ J' hJ₀ ⟨J, hJ, _, hconj⟩ =>
    hconj D₀ J₀ z₀ z (h J₀ J hJ₀ hJ)⟩

end FloerAnalysis.Transport
