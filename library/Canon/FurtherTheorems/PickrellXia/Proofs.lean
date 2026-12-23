/-
Ergodicity of pointed mapping classes on representations in a compact connected Lie group: proof.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact
import Canon.Lemmas.FurtherTheorems.PickrellXia.BasedHomeomorphisms
import Canon.Lemmas.FurtherTheorems.PickrellXia.MeasureClass
import Canon.Lemmas.FurtherTheorems.PickrellXia.NullSets
import Canon.Lemmas.FurtherTheorems.PickrellXia.Proofs.ClassesToRepresentations
import Canon.Lemmas.Surface.KernelCovering
import Canon.FurtherTheorems.PickrellXia.Statements

/-!
# Ergodicity on the space of representations: proof

## Main results

* `FurtherTheorems.PickrellXia.mappingClassGroup_ergodic_representations_proved`
-/

open Set Filter MeasureTheory Function LieGroup.ChartCalculus TopologicalSpace Goldman
open Goldman.CompactErgodicity
open CharacterVariety (HomConj outAction)
open Homeomorph (MappingClassGroup)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FurtherTheorems.PickrellXia

/-- Pointed mapping classes keep the null sets and the components of the representations; the
components are open and not null, and an invariant Borel subset of a component is null or has a null
complement there. -/
theorem null_or_null_diff_of_forall_image_eq
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Type u} [TopologicalSpace K] [T2Space K] [CompactSpace K] [ConnectedSpace K]
    [ChartedSpace E K] [Group K] [LieGroup 𝓘(ℝ, E) ∞ K] :
    letI : TopologicalSpace (FundamentalGroup.Concat S x →* K) := Goldman.homTopology _ _
    letI : MeasurableSpace (FundamentalGroup.Concat S x →* K) := borel _
    let act (f : Surface.HomeoMod oS {x}) (φ : FundamentalGroup.Concat S x →* K) :=
      φ.comp (fundamentalGroupAction oS x f⁻¹).toMonoidHom
    (∀ f A, IsLebesgueNull 𝓘(ℝ, E) (act f '' A) ↔ IsLebesgueNull 𝓘(ℝ, E) A) ∧
    ∀ φ : FundamentalGroup.Concat S x →* K,
      (∀ f, act f '' connectedComponent φ = connectedComponent φ) ∧
      ¬ IsLebesgueNull 𝓘(ℝ, E) (connectedComponent φ) ∧
      ∀ A ⊆ connectedComponent φ, MeasurableSet A → (∀ f, act f '' A = A) →
        IsLebesgueNull 𝓘(ℝ, E) A ∨ IsLebesgueNull 𝓘(ℝ, E) (connectedComponent φ \ A) := by
  let _ := homTopology (FundamentalGroup.Concat S x) K
  let _ : MeasurableSpace (FundamentalGroup.Concat S x →* K) := borel _
  let _ := homConjTopology (FundamentalGroup.Concat S x) K
  let _ : MeasurableSpace (HomConj (FundamentalGroup.Concat S x) K) := borel _
  intro act
  have : T2Space S := hS.t2Space
  have : PathConnectedSpace S := hS.pathConnectedSpace
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) K :=
    LieGroup.of_le (n := ∞) (by simpa using ENat.LEInfty.out (m := 3))
  have : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨Bc, hB, hsym, hpos⟩ := exists_invariant_pos E K
  let B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) K) := Bc.toBilinForm
  have hBinv : ∀ (h : K) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) K h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) K h Y) = B X Y := fun h X Y =>
    (congrArg₂ (fun s t : E => Bc s t) (adRepresentation_apply h X)
      (adRepresentation_apply h Y)).trans (hB h X Y)
  have hact : ∀ f h φ, act f (act h φ) = act (f * h) φ := fun f h φ => by
    simp only [act, mul_inv_rev, map_mul]
    rfl
  have hone : ∀ φ, act 1 φ = φ := fun φ => by
    simp only [act, inv_one, map_one]
    rfl
  have himg : ∀ {A : Set (FundamentalGroup.Concat S x →* K)}, (∀ f, ∀ φ ∈ A, act f φ ∈ A) →
      ∀ f, act f '' A = A := fun {A} h f =>
    (image_subset_iff.2 (h f)).antisymm fun φ hφ =>
      ⟨act f⁻¹ φ, h _ _ hφ, by rw [hact, mul_inv_cancel, hone]⟩
  -- mapping classes keep the components
  have hcomp : ∀ φ f, ∀ ρ ∈ connectedComponent φ, act f ρ ∈ connectedComponent φ := by
    intro φ f ρ hρ
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective f
    rw [← preimage_connectedComponent_mk] at hρ ⊢
    rw [mem_preimage, ← image_connectedComponent_outAction x E K oS hS (by omega) f f.2.1]
    refine ⟨_, hρ, ?_⟩
    rw [toOuterMulAut_mk_eq, outAction_mk, ← map_inv]
  obtain ⟨-, -, -, -, -, ⟨z, hz⟩, herg⟩ :=
    mappingClassGroup_ergodic_of_compact_connected_proved oS g hS hg x B ⟨hsym⟩ hpos hBinv
  obtain ⟨-, ν, hν, -, -, -, herg⟩ := herg z hz
  refine ⟨fun f A => isLebesgueNull_image_comp_iff _ A, fun φ => ?_⟩
  have hopen : IsOpen (connectedComponent φ) := by
    rw [← preimage_connectedComponent_mk]
    exact (isOpen_connectedComponent g hS hg x B ⟨hsym⟩ hpos hBinv _).preimage
      continuous_coinduced_rng
  refine ⟨himg (hcomp φ), not_isLebesgueNull_of_isOpen hg e hopen ⟨φ, mem_connectedComponent⟩,
    fun A hAC hA hAinv => ?_⟩
  have hAact : ∀ f, ∀ ρ ∈ A, act f ρ ∈ A := fun f ρ hρ => hAinv f ▸ mem_image_of_mem _ hρ
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have : BorelSpace (FundamentalGroup.Concat S x →* K) := ⟨rfl⟩
  have := secondCountableTopology_of_compact E K
  let μ : Measure K := Measure.haarMeasure ⊤
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  -- the representations with almost all conjugates in the set
  let T : Set (FundamentalGroup.Concat S x →* K) := {ρ | ∀ᵐ k ∂μ, conjHom k ρ ∈ A}
  have hTconj : ∀ k, ∀ ρ ∈ T, conjHom k ρ ∈ T := fun k ρ hρ => by
    filter_upwards [(quasiMeasurePreserving_mul_right μ k).ae hρ] with l hl
    rwa [← conjHom_mul]
  have hTact : ∀ f, ∀ ρ ∈ T, act f ρ ∈ T := fun f ρ hρ =>
    Eventually.mono (f := ae μ) hρ fun k hk => hAact f _ hk
  have hC : HomConj.mk '' connectedComponent φ = connectedComponent (HomConj.mk φ) := by
    rw [← preimage_connectedComponent_mk]
    exact image_preimage_eq _ Quot.mk_surjective
  have hTC : HomConj.mk '' T ⊆ connectedComponent (HomConj.mk φ) := by
    rintro _ ⟨ρ, hρ, rfl⟩
    obtain ⟨k, hk⟩ := Eventually.exists (f := ae μ) hρ
    rw [← hC, homConj_mk_eq_iff.2 ⟨k, rfl⟩]
    exact mem_image_of_mem _ (hAC hk)
  have h := herg (HomConj.mk φ) |>.2.2 (HomConj.mk '' T) hTC
    (measurableSet_classes e (measurableSet_setOf_ae_conj_mem μ hA) hTconj) fun f hf => by
      obtain ⟨f, hf⟩ := exists_toOuterMulAut_eq oS x hf
      rw [hf, image_image]
      simp only [outAction_mk, ← map_inv]
      exact (image_image HomConj.mk (act f) T).symm.trans (congrArg _ (himg hTact f))
  obtain ⟨hcyc, r, hr, hval⟩ := exists_evaluation oS g hS x hg hz e
  have key := null_or_conull_of_classes e B (fun _ _ => rfl) hB hsym hpos hg hcyc hν hr hval μ hA
    hopen.measurableSet (fun k ρ hρ => by
      rw [← preimage_connectedComponent_mk] at hρ ⊢
      rwa [mem_preimage, ← homConj_mk_eq_iff.2 ⟨k, rfl⟩])
    (fun γ ρ hρ => by
      obtain ⟨f, hf⟩ := exists_fundamentalGroupAction_eq_conj oS x γ
      have := hAact f⁻¹ ρ hρ
      simpa only [act, inv_inv, hf] using this)
    (hC ▸ h)
  have hnull : ∀ {A : Set (FundamentalGroup.Concat S x →* K)} {n : ℕ}
      {V : Opens (EuclideanSpace ℝ (Fin n))} {ψ : V → (FundamentalGroup.Concat S x →* K)},
      Subtype.val '' (ψ ⁻¹' A) ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) ∩ extendParam ψ ⁻¹' A := by
    rintro A n V ψ _ ⟨y, hy, rfl⟩
    exact ⟨y.2, by rwa [mem_preimage, extendParam_coe]⟩
  exact key.imp (fun h n V ψ hψ hs => measure_mono_null hnull (h n V ψ hψ hs))
    fun h n V ψ hψ hs => measure_mono_null hnull (h n V ψ hψ hs)

/-- **Ergodicity on the representation variety** (Pickrell–Xia).

Route: the paper proves this theorem first, by sewing, and notes the ergodicity on the classes of
representations as a corollary.  The library has carried out the sewing on the classes
(`Goldman.mappingClassGroup_ergodic_of_compact_connected_proved`), so here the theorem is deduced
from the corollary.
* Every inner automorphism of the fundamental group comes from a push of the base point
  (`FurtherTheorems.PickrellXia.exists_fundamentalGroupAction_eq_conj`).  So an invariant set `A` is
  invariant under composition with inner automorphisms, that is, under conjugation of a
  representation by its own values.
* Almost every representation has values that generate with the centre a dense subgroup
  (`FurtherTheorems.PickrellXia.measure_setOf_not_dense_eq_zero`).  Then almost all of its conjugates
  lie in `A`, or almost all lie outside (`FurtherTheorems.PickrellXia.ae_conj_mem_or_notMem`).
* The classes of the representations with almost all conjugates in `A` form a measurable set
  (`FurtherTheorems.PickrellXia.measurableSet_classes`), which all mapping classes keep, as each has a
  representative that fixes the base point (`FurtherTheorems.PickrellXia.exists_toOuterMulAut_eq`).  It
  is null or conull in the component.
* Conjugating in a smooth parametrisation and exchanging the integrals carries this back to `A`
  (`FurtherTheorems.PickrellXia.null_or_conull_of_classes`).

The components are invariant as those of the classes are
(`Goldman.CompactErgodicity.image_connectedComponent_outAction`), and they are open, so they are not
null (`FurtherTheorems.PickrellXia.not_isLebesgueNull_of_isOpen`). -/
theorem mappingClassGroup_ergodic_representations_proved
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Type u} [TopologicalSpace K] [T2Space K] [CompactSpace K] [ConnectedSpace K]
    [ChartedSpace E K] [Group K] [LieGroup 𝓘(ℝ, E) ∞ K] :
    letI : TopologicalSpace (FundamentalGroup.Concat S x →* K) := Goldman.homTopology _ _
    letI : MeasurableSpace (FundamentalGroup.Concat S x →* K) := borel _
    letI : MulAction (Surface.HomeoMod oS {x}) (FundamentalGroup.Concat S x →* K) :=
      representationAction oS x K
    ∀ φ : FundamentalGroup.Concat S x →* K,
      ¬ IsLebesgueNull 𝓘(ℝ, E) (connectedComponent φ) ∧
      IsErgodicOn (Surface.HomeoMod oS {x}) (IsLebesgueNull 𝓘(ℝ, E)) (connectedComponent φ) := by
  let _ := homTopology (FundamentalGroup.Concat S x) K
  let _ : MeasurableSpace (FundamentalGroup.Concat S x →* K) := borel _
  have : BorelSpace (FundamentalGroup.Concat S x →* K) := ⟨rfl⟩
  let _ := representationAction oS x K
  intro φ
  have : T2Space S := hS.t2Space
  have : PathConnectedSpace S := hS.pathConnectedSpace
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨μ, hμ, hN⟩ := exists_measure_isLebesgueNull_iff (E := E) (G := K) e
  obtain ⟨hnull, h⟩ := null_or_null_diff_of_forall_image_eq oS g hS hg x (E := E) (K := K)
  obtain ⟨himg, hne, herg⟩ := h φ
  exact ⟨hne, ⟨μ, inferInstance, hN⟩, isClosed_connectedComponent.measurableSet, hnull, himg,
    fun A hAC hA hinv => herg A hAC hA hinv⟩

end FurtherTheorems.PickrellXia
