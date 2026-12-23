/-
Mapping classes keep every component of the space of classes of representations.
-/
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Goldman.Ergodicity.Proofs.Compact.ExpSurjective
import Canon.Goldman.Ergodicity.Proofs.Compact.TwistPath
import Canon.Lemmas.Goldman.Ergodicity.MappingClass
import Canon.Lemmas.Surface.AnnulusDualMap
import Canon.Lemmas.Surface.ExtendedMappingClass
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.HumphriesSystem.Proofs

/-!
# Mapping classes keep the components

For a compact connected Lie group `G` the mapping classes of a closed oriented surface keep every
connected component of `Hom(π, G)/G`: Dehn twists generate, and the action of a twist is joined to
the identity by a path of representations, as every element of `G` lies on a one-parameter
subgroup.  The fibres of the product of commutators need not be known to be connected for this.

## Main results

* `Goldman.CompactErgodicity.image_connectedComponent_outAction`: components are invariant.
-/

open Set Topology
open CharacterVariety (HomConj outAction)
open Homeomorph (MappingClassGroup)
open scoped Manifold ContDiff

noncomputable section

namespace Goldman.CompactErgodicity

section Stabiliser

variable {π G : Type*} [Group π] [Group G]

/-- The action of a product is the composite of the actions. -/
private theorem outAction_mul (σ τ : OuterMulAut π) (y : HomConj π G) :
    outAction (σ * τ) y = outAction σ (outAction τ y) := by
  induction σ using QuotientGroup.induction_on with | H α => ?_
  induction τ using QuotientGroup.induction_on with | H β => ?_
  obtain ⟨φ, rfl⟩ : ∃ φ, HomConj.mk φ = y := ⟨_, Quotient.out_eq y⟩
  rw [← QuotientGroup.mk_mul, outAction_mk, outAction_mk, outAction_mk, mul_inv_rev]
  rfl

variable (π G) in
/-- The outer classes that move no class of representations out of its component. -/
private def componentStabiliser [TopologicalSpace G] : Subgroup (OuterMulAut π) :=
  letI := homConjTopology π G
  { carrier := {σ | ∀ y : HomConj π G, connectedComponent (outAction σ y) = connectedComponent y}
    one_mem' := fun y => by
      obtain ⟨φ, rfl⟩ : ∃ φ, HomConj.mk φ = y := ⟨_, Quotient.out_eq y⟩
      rw [← QuotientGroup.mk_one, outAction_mk, inv_one]
      rfl
    mul_mem' := fun {σ τ} hσ hτ y => by rw [outAction_mul, hσ, hτ]
    inv_mem' := fun {σ} hσ y => by
      rw [← hσ (outAction σ⁻¹ y), ← outAction_mul, mul_inv_cancel]
      obtain ⟨φ, rfl⟩ : ∃ φ, HomConj.mk φ = y := ⟨_, Quotient.out_eq y⟩
      rw [← QuotientGroup.mk_one, outAction_mk, inv_one]
      rfl }

/-- Classes that keep components map each component onto itself. -/
private theorem image_connectedComponent_of_mem [TopologicalSpace G] {σ : OuterMulAut π}
    (h : σ ∈ componentStabiliser π G) (y : HomConj π G) :
    letI := homConjTopology π G
    outAction σ '' connectedComponent y = connectedComponent y := by
  let := homConjTopology π G
  refine Subset.antisymm ?_ fun z hz => ⟨outAction σ⁻¹ z, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [connectedComponent_eq hz, ← h z]
    exact mem_connectedComponent
  · rw [connectedComponent_eq hz, ← inv_mem h z]
    exact mem_connectedComponent
  · obtain ⟨φ, rfl⟩ : ∃ φ, HomConj.mk φ = z := ⟨_, Quotient.out_eq z⟩
    rw [← outAction_mul, mul_inv_cancel, ← QuotientGroup.mk_one, outAction_mk, inv_one]
    rfl

end Stabiliser

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [PathConnectedSpace S] (x : S)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

variable (E G) in
include E in
/-- A diffeomorphism in the class of a Dehn twist can be chosen to keep every component. -/
private theorem exists_twist_mem_componentStabiliser {o : Manifold.Orientation (𝓡 2) S} {c : Set S}
    {φ : Surface.Mod o (∅ : Set S)} (h : Surface.IsDehnTwist o ∅ c φ) :
    ∃ d : Surface.diffeoGroup o (∅ : Set S), QuotientGroup.mk d = φ ∧
      (d : S ≃ₜ S).toOuterMulAut x ∈ componentStabiliser (FundamentalGroup.Concat S x) G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨e, d, he, hsm, hor, -, -, hde, hdo, hd⟩ := h
  have hopen : IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) :=
    Surface.isOpen_image_annulus_band hsm
      (Surface.AnnulusExtension.bijective_mfderiv_of_preserves hor)
      ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)) fun _ hp => hp
  have hroot : ∀ l : G, ∃ γ : C(ℝ, G), γ 0 = 1 ∧ γ 1 = l ∧ ∀ t, Commute l (γ t) := fun l => by
    obtain ⟨-, γ, hc, h0, hadd, h1, -⟩ := exists_oneParameter_through (E := E) l
    exact ⟨⟨γ, hc⟩, h0, h1, fun t => by
      rw [← h1]; exact (hadd 1 t).symm.trans ((congrArg γ (add_comm 1 t)).trans (hadd t 1))⟩
  refine ⟨d, hd, inv_mem_iff.1 fun y => ?_⟩
  let := homConjTopology (FundamentalGroup.Concat S x) G
  obtain ⟨ρ, rfl⟩ : ∃ ρ, HomConj.mk ρ = y := ⟨_, Quotient.out_eq y⟩
  obtain ⟨γ, Φ, a, b, hcont, h0, h1⟩ :=
    exists_path_of_twist (d : S ≃ₜ S) he hopen hde hdo hroot ρ
  rw [Homeomorph.toOuterMulAut_eq_mk x _ γ, ← QuotientGroup.mk_inv, outAction_mk, inv_inv]
  have hmk : ∀ (k : G) (ψ : FundamentalGroup.Concat S x →* G),
      HomConj.mk ((MulAut.conj k).toMonoidHom.comp ψ) = HomConj.mk ψ := fun k ψ =>
    (Quotient.sound (s := CharacterVariety.homConjSetoid _ _) ⟨k, rfl⟩).symm
  let := homTopology (FundamentalGroup.Concat S x) G
  have hpath : Continuous fun t => HomConj.mk (Φ t) :=
    (continuous_coinduced_rng (f := HomConj.mk)).comp
      (continuous_induced_rng.2 (continuous_pi hcont))
  have hsub := (isPreconnected_range hpath).subset_connectedComponent (x := HomConj.mk ρ)
    ⟨0, (congrArg HomConj.mk h0).trans (hmk a ρ)⟩
  exact (connectedComponent_eq (hsub ⟨1, (congrArg HomConj.mk h1).trans (hmk b _)⟩)).symm

variable (E G) in
include E in
/-- **Mapping classes keep the components.**  An orientation-preserving homeomorphism of a closed
oriented surface of genus `g ≥ 1` maps every connected component of the space of classes of
representations in a compact connected Lie group onto itself. -/
theorem image_connectedComponent_outAction (oS : Manifold.Orientation (𝓡 2) S) {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (f : S ≃ₜ S)
    (hf : oS.HomeomorphPreserves oS f) (y : HomConj (FundamentalGroup.Concat S x) G) :
    letI := homConjTopology (FundamentalGroup.Concat S x) G
    outAction (MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f)) ''
      connectedComponent y = connectedComponent y := by
  have := hS.compactSpace
  refine image_connectedComponent_of_mem ?_ y
  rw [MappingClassGroup.toOuterMulAut_mk]
  -- the outer class of a diffeomorphism depends only on its mapping class
  let Γ : Surface.diffeoGroup oS (∅ : Set S) →* OuterMulAut (FundamentalGroup.Concat S x) :=
    MonoidHom.mk' (fun d => (d : S ≃ₜ S).toOuterMulAut x) fun a b =>
      Homeomorph.toOuterMulAut_mul x a b
  have hΓ : ∀ {a b : S ≃ₜ S} {K : Subgroup (S ≃ₜ S)}, Homeomorph.IsotopicThrough K a b →
      a.toOuterMulAut x = b.toOuterMulAut x := fun {a b K} h => by
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
    exact Homeomorph.toOuterMulAut_of_isotopicThrough x (Homeomorph.isotopicThrough_iff.2
      ⟨F, h0, h1, fun t => (hF t).imp fun k hk => ⟨Subgroup.mem_top k, hk.2⟩⟩)
  let Λ : Surface.Mod oS (∅ : Set S) →* OuterMulAut (FundamentalGroup.Concat S x) :=
    QuotientGroup.lift _ Γ fun d hd =>
      (hΓ (Surface.SmoothIsotopicThrough.isotopicThrough hd)).trans (map_one Γ)
  obtain ⟨n, c, T, hT, hgen⟩ :=
    Surface.exists_closure_dehnTwists_eq_top_proved (⟨oS, hS⟩ : Surface.ClosedOriented S g) hg
  have hle : Subgroup.closure (range T) ≤
      (componentStabiliser (FundamentalGroup.Concat S x) G).comap Λ := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨d, hd, hmem⟩ := exists_twist_mem_componentStabiliser x E G (hT i).2
    rw [← hd]
    exact hmem
  obtain ⟨d, hd, hfd⟩ := Surface.exists_mem_diffeoGroup_isotopicThrough oS
    (Surface.mem_homeoGroup_empty hf)
  rw [hΓ hfd]
  exact hle (hgen ▸ Subgroup.mem_top (QuotientGroup.mk (⟨d, hd⟩ : Surface.diffeoGroup oS ∅)))

end Goldman.CompactErgodicity
