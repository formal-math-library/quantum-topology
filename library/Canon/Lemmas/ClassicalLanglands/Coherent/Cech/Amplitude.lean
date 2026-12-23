import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Comparison
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.DimensionVanishing
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Resolution
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.KrullDimension

/-!
# The amplitude of cohomology from the dimension of the fibres

The Čech complex of a quasi-coherent module on a Noetherian separated scheme of dimension `≤ d`
is exact above degree `d`. The base change of a proper scheme over `A` to a residue field at a
maximal ideal has the dimension of the fibre, so the Čech complex is exact above `d` modulo every
maximal ideal.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry

/-- A pullback along a closed point `Spec k ⟶ Spec A` has the dimension of the fibre there. -/
theorem topologicalKrullDim_le_of_isPullback_closedPoint {A k : CommRingCat.{u}}
    {X X' : Scheme.{u}} {f : X ⟶ Spec A} {φ : A ⟶ k} {g : X' ⟶ X} {f' : X' ⟶ Spec k}
    (h : IsPullback g f' f (Spec.map φ)) (hk : IsField k) (hφ : Function.Surjective φ)
    {d : WithBot ℕ∞} (hd : ∀ s : Spec A, topologicalKrullDim (f.fiber s) ≤ d) :
    topologicalKrullDim X' ≤ d := by
  have : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective φ hφ
  have hg : IsClosedImmersion g := MorphismProperty.of_isPullback h.flip this
  have := hk.isDomain
  let p : Spec k := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k)
  have hp : ∀ q : Spec k, q = p := fun q ↦ PrimeSpectrum.ext <| by
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨y, hy⟩ := hk.mul_inv_cancel hx0
    exact q.isPrime.one_notMem (hy ▸ q.asIdeal.mul_mem_right y hx)
  let s : Spec A := Spec.map φ p
  have hrange : Set.range g = f ⁻¹' {s} := by
    have hs : Set.range (Spec.map φ) = {s} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨p, rfl⟩, ?_⟩
      rintro _ ⟨q, rfl⟩
      rw [hp q]
    rw [← hs, ← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      h.isoPullback.hom.surjective.range_eq, Set.image_univ, Scheme.Pullback.range_fst]
  let e : X' ≃ₜ f.fiber s :=
    (g.isEmbedding.toHomeomorph.trans (.setCongr hrange)).trans (f.fiberHomeo s).symm
  rw [IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph]
  exact hd s

namespace Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) {ι : Type} [LinearOrder ι]
  [Fintype ι] {U : ι → X.Opens}

/-- The Čech complex of a quasi-coherent module on a Noetherian separated scheme is exact above
the dimension. -/
theorem exactAt_cechModuleComplex_of_topologicalKrullDim_le [IsNoetherian X] [X.IsSeparated]
    (M : X.Modules) [M.IsQuasicoherent] (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    {d : ℕ} (hd : topologicalKrullDim X ≤ d) {i : ℤ} (hi : (d : ℤ) < i) :
    (cechModuleComplex f U M).ExactAt i := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, ((n + 1 : ℕ) : ℤ) = i := ⟨i.toNat - 1, by omega⟩
  have hterm (k : ℕ) : ((cechComplex U M).X k).IsAcyclicOn ⊤ :=
    isAcyclicOn_pi fun s : FinsetComplex.Simplex ι k ↦ by
      have hs := isAffineOpen_finsetInf haff (Finset.card_pos.mp (by omega : 0 < s.1.card))
      exact isAcyclicOn_extendOpen hs M (by simpa using hs)
  have := (exact_cechAugmentation M hU).2
  have hex := (forall_openCohomology_eq_zero_iff (cechAugmentation U M)
    (cechAugmentation_comp_d U M) (exact_cechAugmentation M hU).1 (exact_cechComplex M hU)
    hterm n).1 (openCohomology_top_eq_zero_of_topologicalKrullDim_le M hd (by omega))
  have hS : (((sectionsFunctor f).mapHomologicalComplex _).obj (cechComplex U M)).ExactAt
      (n + 1) := by
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    exact fun x hx ↦ hex x hx
  exact ((HomologicalComplex.extend_exactAt_iff _ ComplexShape.embeddingUpNat rfl).2 hS).of_iso
    ((HomologicalComplex.mapExtendIso (sectionsFunctor f) (cechComplex U M)
      ComplexShape.embeddingUpNat).symm ≪≫ sectionsCechIso f U M)

/-- On the base change of a proper scheme to a closed point, the Čech complex of the pulled back
module is exact above the dimension of the fibres. -/
theorem exactAt_cechModuleComplex_closedPoint [IsProper f] {k : CommRingCat.{u}} {φ : A ⟶ k}
    {X' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ Spec k} (h : IsPullback g f' f (Spec.map φ))
    (hk : IsField k) (hφ : Function.Surjective φ) {d : ℕ}
    (hd : ∀ s : Spec A, topologicalKrullDim (f.fiber s) ≤ d) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i)) {i : ℤ} (hi : (d : ℤ) < i) :
    (cechModuleComplex f' (fun j ↦ g ⁻¹ᵁ U j) ((pullback g).obj M)).ExactAt i := by
  let : Field k := hk.toField
  have : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective φ hφ
  have : IsClosedImmersion g := MorphismProperty.of_isPullback h.flip this
  have : IsProper f' := MorphismProperty.of_isPullback h inferInstance
  have : IsNoetherianRing k := inferInstance
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian f'
  have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace f'
  have : IsNoetherian X' := {}
  have : X'.IsSeparated := ⟨terminal.comp_from f' ▸ inferInstance⟩
  have := isQuasicoherent_pullback_obj g M
  exact exactAt_cechModuleComplex_of_topologicalKrullDim_le f' ((pullback g).obj M)
    (by rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top])
    (fun j ↦ (haff j).preimage g)
    (topologicalKrullDim_le_of_isPullback_closedPoint h hk hφ hd) hi

end Scheme.Modules

end AlgebraicGeometry
