/-
The space of classes and its measure for the ergodicity theorem of compact connected groups.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.CentralMeasure
import Canon.Goldman.Ergodicity.Proofs.MappingClass
import Canon.Goldman.Ergodicity.Statements
import Canon.Lemmas.Goldman.Ergodicity.Density
import Canon.Lemmas.Goldman.Ergodicity.LiouvilleInvariance
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Goldman.Symplectic.QuotientForm

/-!
# The classes with central centraliser and their measure

All that the ergodicity theorem of Pickrell and Xia asserts before it speaks of components: the
classes form a compact space, those with central centraliser are open and dense and form a
manifold, the pairing is symplectic there, and its Liouville measure is unique, invariant under
mapping classes and, up to null sets, independent of the form.

## Main results

* `Goldman.CompactErgodicity.centralLocus_space`: the space and the manifold.
* `Goldman.CompactErgodicity.centralLocus_measure`: the pairing and the measure.
* `Goldman.CompactErgodicity.isOpen_image_mk_measure_ne_zero`: classes of open sets of
  representations.
-/

open MeasureTheory Set LieGroup.ChartCalculus
open CharacterVariety (HomConj outAction)
open Homeomorph (MappingClassGroup)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman.CompactErgodicity

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
  (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  (hsymm : B.IsSymm) (hpos : ∀ X, X ≠ 0 → 0 < B X X)
  (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
    (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y)

omit [CompleteSpace E] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] in
include hsymm hpos hinv in
/-- An invariant inner product on the Lie algebra, as a continuous form on the model space. -/
theorem exists_continuousForm :
    ∃ Bc : E →L[ℝ] E →L[ℝ] ℝ, (∀ X Y, Bc X Y = B X Y) ∧
      (∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b) ∧
      (∀ a b : E, Bc a b = Bc b a) ∧ (∀ a : E, a ≠ 0 → 0 < Bc a a) ∧
      ∀ a, (∀ b, Bc a b = 0) → a = 0 := by
  let Bl : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := B
  refine ⟨LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ Bl),
    fun _ _ => rfl, fun k a b => (congrArg₂ (fun s t : E => Bl s t) (adRepresentation_apply k a)
      (adRepresentation_apply k b)).symm.trans (hinv k a b),
    fun a b => hsymm.eq a b, fun a ha => hpos a ha, fun a ha => ?_⟩
  by_contra hne
  exact (hpos a hne).ne' (ha a)

omit [PathConnectedSpace S] in
include hS in
/-- The evaluation of a representative of the fundamental class on a cocycle is a non-zero
multiple of the sum over the handles, and it kills coboundaries. -/
theorem exists_evaluation (hg : 2 ≤ g) {c} (hc : IsFundamentalGroupCycle oS x c)
    (e : FundamentalGroup.Concat S x ≃* SurfaceGroup g) :
    (∀ h : FundamentalGroup.Concat S x → ℝ, ∑ ab ∈ c.support,
      (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0) ∧
    ∃ r : ℝ, r ≠ 0 ∧ ∀ f : FundamentalGroup.Concat S x → FundamentalGroup.Concat S x → ℝ,
      (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
        r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b) := by
  obtain ⟨r, hr, hval⟩ := exists_forall_linearCombination_eq_handleSum oS ℝ hS (by omega) e
  refine ⟨fun h => ?_, r, hr, fun f hf hf1 => by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul] using hval c hc f hf hf1⟩
  have h0 := hc.linearCombination_coboundary oS hS h
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul] using h0

include oS hS hg hsymm hpos hinv in
/-- **The space of classes**: compact, with the classes of central centraliser open, dense and
the smooth quotient, and with the mapping classes acting by homeomorphisms. -/
theorem centralLocus_space :
    let U := centralLocus (FundamentalGroup.Concat S x) G
    letI : TopologicalSpace (HomConj (FundamentalGroup.Concat S x) G) := homConjTopology _ _
    let d := (2 * g - 2) * Module.finrank ℝ E +
      2 * Module.finrank ℝ (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    IsCompact (Set.univ : Set (HomConj (FundamentalGroup.Concat S x) G)) ∧
    IsOpen (HomConj.mk '' U) ∧ Dense (HomConj.mk '' U) ∧
    (∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) M) (_ : IsManifold (𝓡 d) ∞ M) (p : U → M),
      IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) ∧
    (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f →
      IsHomeomorph (outAction (G := G)
        (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f)))) ∧
    (∃ c, IsFundamentalGroupCycle oS x c) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let _ := homTopology (FundamentalGroup.Concat S x) G
  let _ := homConjTopology (FundamentalGroup.Concat S x) G
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨Bc, hBc, hB, hsym, hposc, hnd⟩ := exists_continuousForm B hsymm hpos hinv
  obtain ⟨c, hc⟩ := exists_isFundamentalGroupCycle oS (x := x) hS
  obtain ⟨hcyc, r, hr, hval⟩ := exists_evaluation oS g hS x hg hc e
  refine ⟨isCompact_univ_homConj _ G, isOpen_image_centralLocus (E := E), dense_closure.1
    ((dense_image_minimalInfinitesimalCentralizer Bc hB hsym hposc hg e).mono
      (image_minimal_subset_closure_centralLocus e B hBc hB hsym hnd hcyc hr hval hg hposc)),
    ?_, fun f _ => isHomeomorph_outAction _, ⟨c, hc⟩⟩
  have hUo := isOpen_centralLocus_of_compact (E := E) (G := G) (FundamentalGroup.Concat S x)
  have hq := exists_isSmoothQuotient_orbitSpaceDim (E := E) (centralLocus _ G) hUo
    (fun k φ hφ => conjHom_mem_centralLocus k hφ)
    (actsFreelyProperlyModCenter_of_subset_centralLocus subset_rfl
      fun k _ hφ => conjHom_mem_centralLocus k hφ) e Bc hB hsym hnd centralLocus_subset_minimal
  rwa [orbitSpaceDim_eq (E := E) (G := G) (g := g) (by omega)] at hq

omit [CompleteSpace E] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] in
include hS hg hsymm hpos hinv in
/-- **The pairing and its measure** on the classes with central centraliser. -/
theorem centralLocus_measure {c} (hc : IsFundamentalGroupCycle oS x c) :
    let U := centralLocus (FundamentalGroup.Concat S x) G
    letI : TopologicalSpace (HomConj (FundamentalGroup.Concat S x) G) := homConjTopology _ _
    letI : MeasurableSpace (HomConj (FundamentalGroup.Concat S x) G) := borel _
    (∀ φ ∈ U, ∀ u : groupCohomology.cocycles₁
          (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ)),
        cupPairing 𝓘(ℝ, E) B φ c u u = 0 ∧
        ((∀ v : groupCohomology.cocycles₁
            (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ)),
            cupPairing 𝓘(ℝ, E) B φ c u v = 0) ↔
          ∃ X, ∀ γ, u γ = LieGroup.adRepresentation 𝓘(ℝ, E) G (φ γ) X - X)) ∧
    ∃ ν : Measure (HomConj (FundamentalGroup.Concat S x) G),
      IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν ∧
      (∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν' → ν' = ν) ∧
      (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f →
        ν.map (outAction (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f))) = ν) ∧
      (∀ B' : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G), B'.IsSymm →
        (∀ X, X ≠ 0 → 0 < B' X X) →
        (∀ (h : G) X Y, B' (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
          (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B' X Y) →
        ∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) B' c U ν' → ∀ A, ν' A = 0 ↔ ν A = 0) := by
  intro U
  let _ := homTopology (FundamentalGroup.Concat S x) G
  let _ := homConjTopology (FundamentalGroup.Concat S x) G
  let _ : MeasurableSpace (HomConj (FundamentalGroup.Concat S x) G) := borel _
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨Bc, hBc, hB, hsym, hposc, hnd⟩ := exists_continuousForm B hsymm hpos hinv
  obtain ⟨hcyc, r, hr, hval⟩ := exists_evaluation oS g hS x hg hc e
  have hUo : IsOpen U := isOpen_centralLocus_of_compact (E := E) (FundamentalGroup.Concat S x)
  have hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G _ := centralLocus_subset_minimal
  have hsymp : ∀ φ ∈ U, IsSymplecticPairingAt 𝓘(ℝ, E) B c φ := fun φ _ u => by
    have hu := cocycleValues_mul u
    refine ⟨?_, fun h => ?_, ?_⟩
    · rw [cupPairing_eq_cupSum B Bc hBc]
      have h1 := cupSum_swap hB hsym hu hu hcyc
      linarith
    · exact (exists_coboundary_of_forall_cupSum_eq_zero hB hsym hu e hr hval hnd fun w hw => by
          obtain ⟨v, rfl⟩ := exists_cocycleValues_eq hw
          rw [← cupPairing_eq_cupSum B Bc hBc]
          exact h v).imp fun X hX γ => (hX γ).trans
            (congrArg (fun z : E => z - @id E X) (adRepresentation_apply (φ γ) X).symm)
    · rintro ⟨X, hX⟩ v
      rw [cupPairing_eq_cupSum B Bc hBc, show cocycleValues φ u =
          fun γ => chartAd 𝓘(ℝ, E) (φ γ) (@id E X) - @id E X from funext fun γ => (hX γ).trans
            (congrArg (fun z : E => z - @id E X) (adRepresentation_apply (φ γ) X))]
      exact cupSum_coboundary_left hB (cocycleValues_mul v) hcyc _
  obtain ⟨ν, hν, huniq⟩ :=
    exists_unique_isLiouvilleMeasure e hBc hB hsym hnd hcyc hUW hUo hsymp
  refine ⟨hsymp, ν, hν, huniq, fun f hf => ?_, fun B' hsymm' hpos' hinv' ν' hν' A => ?_⟩
  · obtain ⟨α, hα⟩ := QuotientGroup.mk_surjective
      (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f))
    rw [← hα]
    refine huniq _ (hν.map_outAction e hBc hB hsym hnd hUW α (fun φ => ?_) fun φ hφ u v hu hv => ?_)
    · have h : ∀ (ψ : FundamentalGroup.Concat S x →* G)
          (β : MulAut (FundamentalGroup.Concat S x)) (k : G),
          (MulAut.conj k).toMonoidHom.comp (ψ.comp β.toMonoidHom) = ψ.comp β.toMonoidHom ↔
            (MulAut.conj k).toMonoidHom.comp ψ = ψ := fun ψ β k => by
        simp only [← MonoidHom.comp_assoc]
        exact MonoidHom.cancel_right β.surjective
      exact forall_congr' fun k => by rw [h]
    · obtain ⟨u', rfl⟩ := exists_cocycleValues_eq hu
      obtain ⟨v', rfl⟩ := exists_cocycleValues_eq hv
      have key : ∀ (ψ : FundamentalGroup.Concat S x →* G) (p q : FundamentalGroup.Concat S x → E),
          cupPairing 𝓘(ℝ, E) B ψ c p q = cupSum Bc ψ c p q := fun ψ p q => by
        refine Finset.sum_congr rfl fun ab _ => ?_
        dsimp only
        rw [zsmul_eq_mul, hBc]
        exact congrArg (fun z : E => (c ab : ℝ) * B _ z) (adRepresentation_apply (ψ ab.1) _)
      rw [← key, ← key]
      exact hc.cupPairing_mappingClass hS B hinv f hf α hα.symm φ u' v'
  · obtain ⟨Bc', hBc', hB', hsym', -, hnd'⟩ := exists_continuousForm B' hsymm' hpos' hinv'
    exact ⟨measure_eq_zero_of_measure_eq_zero e B' hBc' hB' hsym' hnd' hcyc hr hval hUW hUo B
        hB hsym hnd hν' hν,
      measure_eq_zero_of_measure_eq_zero e B hBc hB hsym hnd hcyc hr hval hUW hUo B'
        hB' hsym' hnd' hν hν'⟩

include hS hg hsymm hpos hinv in
/-- **Classes of open sets of representations** form open sets, which are not null when they are
not empty. -/
theorem isOpen_image_mk_measure_ne_zero {c}
    (hc : IsFundamentalGroupCycle oS x c)
    {ν : letI : TopologicalSpace (HomConj (FundamentalGroup.Concat S x) G) := homConjTopology _ _
      @Measure (HomConj (FundamentalGroup.Concat S x) G) (borel _)}
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus (FundamentalGroup.Concat S x) G) ν)
    {N : Set (FundamentalGroup.Concat S x →* G)}
    (hN : IsOpen[homTopology (FundamentalGroup.Concat S x) G] N) :
    IsOpen[homConjTopology (FundamentalGroup.Concat S x) G] (HomConj.mk '' N) ∧
      (N.Nonempty → ν (HomConj.mk '' N) ≠ 0) := by
  let _ := homTopology (FundamentalGroup.Concat S x) G
  let _ := homConjTopology (FundamentalGroup.Concat S x) G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hopen : IsOpen (HomConj.mk '' N) := isOpen_image_mk hN
  refine ⟨hopen, fun ⟨φ₀, h₀⟩ => ?_⟩
  obtain ⟨_, -, hdense, -⟩ := centralLocus_space oS g hS hg x B hsymm hpos hinv
  obtain ⟨_, hzy, φ, hφ, rfl⟩ := hdense.inter_open_nonempty _ hopen ⟨_, φ₀, h₀, rfl⟩
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨Bc, hBc, hB, hsym, -, hnd⟩ := exists_continuousForm B hsymm hpos hinv
  obtain ⟨hcyc, r, hr, hval⟩ := exists_evaluation oS g hS x hg hc e
  exact measure_ne_zero_of_isOpen e B hBc hB hsym hnd hcyc hr hval hν hopen hφ hzy

end Goldman.CompactErgodicity
