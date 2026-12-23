/-
The moduli theorem: proof.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Moduli.Statements
import Canon.Lemmas.Gauge.FlatHolonomy.ModuliHomeomorph
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliSpace
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliCohomology
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliHomeomorph
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.OrbifoldReduction
import Canon.Lemmas.Goldman.Parabolic.RelativeFundamentalClass
import Canon.Lemmas.Surface.StandardGenerators.Basic

/-!
# Moduli spaces of flat connections as quasi-Hamiltonian reductions: proof

## Main results

* `LieGroup.moduliOfFlatConnections_eq_reducedSpace_proved`.
-/

open Function
open scoped Manifold ContDiff commutatorElement

universe u

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G] [ConnectedSpace G]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [CompactSpace G]
  [ConnectedSpace G] in
/-- Holonomies vary smoothly if those of generators do. -/
theorem contMDiff_hom_apply {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {W : Type*} [TopologicalSpace W]
    [ChartedSpace K W] {π ι : Type*} [Group π] {s : ι → π} {φ : W → π →* G}
    (hs : Surjective (FreeGroup.lift s)) (hφ : ∀ i, ContMDiff J I ∞ fun w => φ w (s i)) (γ : π) :
    ContMDiff J I ∞ fun w => φ w γ := by
  obtain ⟨w, rfl⟩ := hs γ
  induction w using FreeGroup.induction_on with
  | C1 => simpa using contMDiff_const (c := (1 : G))
  | of i => simpa using hφ i
  | inv_of i hi => simpa only [map_inv] using hi.inv
  | mul p q hp hq => simpa only [map_mul, Pi.mul_def] using hp.mul hq

/-- The moduli spaces of flat connections as reductions, proved.

Route: the source cites Alekseev, Malkin and Meinrenken. Their examples, the conjugacy classes and
the fused double, are `LieGroup.exists_isQuasiHamiltonian_conjugacyClass` and
`LieGroup.isQuasiHamiltonian_double`; their fusion theorem is
`LieGroup.isQuasiHamiltonian_fusionProduct`, and applied repeatedly it gives the product of fused
doubles and classes, `LieGroup.exists_moduliSpace`. That its reduced space is the space of classes
of homomorphisms, by the holonomies along the generators, is
`LieGroup.exists_reducedSpace_homeomorph`, and that these are the flat connections up to gauge
equivalence is `FlatConnection.exists_homeomorph_boundaryHolonomyModuli`; their reduction theorem at
a regular value is `LieGroup.IsQuasiHamiltonian.exists_symplecticOrbifoldAtlas`, where slices of the
locally free action (`LieGroup.IsQuasiHamiltonian.injective_infinitesimalAt`) give the charts with
the pulled back form.

Departures: they compare this form with that of Atiyah and Bott by integrals along the boundary of
the surface cut open; here it is, on tangent vectors of the level set, the pairing of parabolic
cocycles on the relative fundamental class, which extends Goldman's for closed surfaces
(`LieGroup.moduli_cohomology_clauses`). The cup product is evaluated on the chain of the relation,
any relative fundamental cycle giving the same value
(`Surface.IsStandardGeneratorSystem.parabolicCupPairing_eq`), and the boundary loops are oriented
alike because the arcs of one embedded disc see them with one sign
(`Surface.CompactOriented.exists_simpleGenerators`). The classes are factors of the fusion product
from the start, so the space of connections with a base point on each boundary circle, its reduction
at the classes and the orbits of the loop group over the classes do not occur. The quasi-Poisson
version of Alekseev, Kosmann-Schwarzbach and Meinrenken and Safronov's derived one, which the source
cites too, are not needed. -/
theorem moduliOfFlatConnections_eq_reducedSpace_proved (m : OrthogonalStructure I G)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {g r : ℕ} (κ : Fin r → G)
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (σ : Surface.CompactOriented S g r) (x : S) :
    (∃ (a b : Fin g → FundamentalGroup.Concat S x) (ℓ : Fin r → FundamentalGroup.Concat S x),
      Surface.IsStandardGeneratorSystem σ.orientation x a b ℓ) ∧
    ∀ (a b : Fin g → FundamentalGroup.Concat S x) (ℓ : Fin r → FundamentalGroup.Concat S x),
      Surface.IsStandardGeneratorSystem σ.orientation x a b ℓ →
      (∃ z, Goldman.IsRelativeFundamentalGroupCycle σ.orientation x ℓ z) ∧
      let P := (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))
      letI : MulAction G P := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
      let Φ : P → G := fun p =>
        (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod * (List.ofFn fun j => (p.2 j).1).prod
      ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) P) (_ : IsManifold (𝓡 k) ∞ P)
        (ν : (p : P) → TangentSpace (𝓡 k) p [⋀^Fin 2]→L[ℝ] ℝ),
        m.IsSurfaceFusionForm (𝓡 k) ν ∧ IsQuasiHamiltonian (𝓡 k) m ν Φ ∧
        letI := Goldman.homConjTopology (FundamentalGroup.Concat S x) G
        let C : Fin r → ConjClasses G := fun j => ConjClasses.mk (κ j)
        let 𝓜 := FlatConnection.boundaryGaugeModuli.{u} (𝓡∂ 2) I ℓ C
        ∃ (e : reducedSpace Φ 1 ≃ₜ 𝓜) (hol : 𝓜 ≃ₜ FlatConnection.boundaryHolonomyModuli ℓ C),
          (∀ (p : {p : P // Φ p = 1}) (φ : FundamentalGroup.Concat S x →* G),
            (∀ i, φ (a i) = (p.1.1 i).1 ∧ φ (b i) = (p.1.1 i).2) →
            (∀ j, φ (ℓ j) = (p.1.2 j).1) → (e (Quotient.mk _ p)).1.HasHolonomy x φ) ∧
          (∀ A φ, A.1.HasHolonomy x φ ↔ (hol A).1 = CharacterVariety.HomConj.mk φ) ∧
          (Manifold.IsRegularValueOn (𝓡 k) I Φ 1 Set.univ →
            ∃ (n : ℕ) (A : SymplecticOrbifoldAtlas n (reducedSpace Φ 1)),
              IsReducedAtlas (𝓡 k) Φ 1 ν A ∧
              ∀ z, Goldman.IsRelativeFundamentalGroupCycle σ.orientation x ℓ z →
                Goldman.IsAtiyahBottGoldmanAtlas I A m a b ℓ z (hol ∘ e)) := by
  have := σ.isOfType.t2Space
  have := σ.isOfType.compactSpace
  have := σ.isOfType.connectedSpace
  refine ⟨σ.exists_isStandardGeneratorSystem x,
    fun a b ℓ hgen => ⟨⟨_, hgen.isRelativeFundamentalGroupCycle⟩, ?_⟩⟩
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  obtain ⟨k, cs, hk, τ, h₁, h₂, h₃, hsur, hrange, h₄, h₅⟩ := exists_moduliSpace (g := g) m hm κ
  let _ := Goldman.homConjTopology (FundamentalGroup.Concat S x) G
  have hpres := hgen.isPresentedBySurfaceRelation
  obtain ⟨e, he⟩ := exists_reducedSpace_homeomorph hpres κ
  obtain ⟨γ, hγ, hdisj, hunion, harcs⟩ := hgen.exists_boundaryLoops
  have hℓ : FlatConnection.RunsRoundBoundary (𝓡∂ 2) ℓ := by
    refine ⟨by simp, σ.orientation, γ, fun j => ?_, hdisj, hunion, harcs⟩
    obtain ⟨hsmooth, hperiod, hinj, -, -, hpos⟩ := hγ j
    exact ⟨hsmooth, hperiod, hinj, hpos⟩
  obtain ⟨hol, hhol⟩ := FlatConnection.exists_homeomorph_boundaryHolonomyModuli.{u} (n := 2)
    (I := I) hℓ fun j => ConjClasses.mk (κ j)
  have hhe : hol ∘ e.trans hol.symm = e := funext fun q => hol.apply_symm_apply (e q)
  refine ⟨k, cs, hk, _, ⟨⟨h₁, h₂, h₃⟩, τ, h₄, rfl⟩, h₅, e.trans hol.symm, hol,
    fun p φ h h' => (hhol _ φ).2 ((congrArg Subtype.val (congrFun hhe _)).trans (he p φ h h')),
    hhol, fun hreg => ?_⟩
  rw [hhe]
  let P := (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))
  let act : MulAction G P := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
  let _ : SMul G P := act.toSemigroupAction.toSMul
  have : ContMDiffSMul I (𝓡 k) ∞ G P := h₅.contMDiffSMul
  obtain ⟨n, A, hA⟩ := h₅.exists_symplecticOrbifoldAtlas hm hreg
  refine ⟨n, A, {
    t2Space := A.t2Space
    exists_mem_domain := A.exists_mem_domain
    contMDiff_smul := A.contMDiff_smul
    compatible := A.compatible
    exists_proj := fun c hc => (hA c hc).1
    exists_lift := fun c hc => ?_
    eq_pullback := fun c => (hA c.1 c.2).2.1 }, fun z hz => ⟨e.isOpenEmbedding, fun c hc => ?_⟩⟩
  · obtain ⟨-, -, f, hf, hπ, hρ, -⟩ := hA c hc
    exact ⟨f, hf, hπ, hρ⟩
  obtain ⟨-, hlift, f, hf, hπ, -, hw⟩ := hA c hc
  have hex : ∀ w, ∃ φ : FundamentalGroup.Concat S x →* G,
      ∀ i, φ (Sum.elim (Sum.elim a b) ℓ i) = Sum.elim
        (Sum.elim (fun i => ((f w).1.1 i).1) fun i => ((f w).1.1 i).2)
        (fun j => ((f w).1.2 j).1) i := fun w => hpres.exists_hom (f w).2
  choose φ hφ using hex
  have hφ₁ : ∀ w i, φ w (a i) = ((f w).1.1 i).1 ∧ φ w (b i) = ((f w).1.1 i).2 := fun w i =>
    ⟨hφ w (Sum.inl (Sum.inl i)), hφ w (Sum.inl (Sum.inr i))⟩
  have hφ₂ : ∀ w j, φ w (ℓ j) = ((f w).1.2 j).1 := fun w j => hφ w (Sum.inr j)
  refine ⟨φ, fun w => ?_, ?_⟩
  · exact (he (f w) (φ w) (hφ₁ w) (hφ₂ w)).symm.trans (congrArg (fun q => (e q).1) (hπ w))
  have key := fun w => moduli_cohomology_clauses m (M := P) (ab := fun i p => p.1 i)
    (c := fun j p => (p.2 j).1) h₁ h₂ h₃ hsur hrange h₄ (fun h p i => rfl) (fun h p j => rfl)
    σ hgen (hf.mdifferentiable (by simp) w) hφ₁ hφ₂
    (fun v ξ hv => (hw w).1 v ξ (adjointRep_one ξ) hv.symm) fun y hy => by
      obtain ⟨ξ, v, hv⟩ := (hw w).2 y ((congrArg (mfderiv I I _ _) hy).trans (map_zero _))
      exact ⟨v, ξ, hv.trans (add_comm _ _)⟩
  have := σ.isOfType.t2Space
  have := σ.isOfType.compactSpace
  refine ⟨⟨hpres, hgen.sub_relatorChain_mem_boundaries₂ hz⟩,
    ⟨fun γ => contMDiff_hom_apply hpres.1 (fun i => ?_) γ, fun w v => ?_⟩, fun w v z hz' => ?_,
    fun w U hU => (key w).2.1 U hU.1 hU.2, fun w v v' ξ hξ => ?_⟩
  · rcases i with (i | i) | j
    · exact (funext fun w => (hφ₁ w i).1) ▸ contMDiff_fst.comp ((h₁ i).comp hf)
    · exact (funext fun w => (hφ₁ w i).2) ▸ contMDiff_snd.comp ((h₁ i).comp hf)
    · exact (funext fun w => hφ₂ w j) ▸ (h₂ j).comp hf
  · exact ⟨((key w).2.2 v v).1, ((key w).2.2 v v).2.1⟩
  · exact (key w).1 v ⟨z, hz'⟩
  · rw [hlift f hf hπ]
    exact ((key w).2.2 v v').2.2 z ξ hz hξ

end LieGroup

end
