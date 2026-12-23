/-
Zero surgeries whose group has a finitely generated commutator subgroup fibre over the circle.
-/
import Canon.Lemmas.Knot.FibreCommutator
import Canon.Lemmas.Manifold3.DehnSurgeryManifold
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Bundle
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold3.Stallings.Proofs
import Canon.FurtherNotions.ZeroSurgery.Proofs.BundleClass
import Canon.Surgery.ZeroSurgery.Proofs.Irreducible

/-!
# Fibring the zero surgery

Let `W` be the zero surgery on a knot of the 3-sphere that is not the unknot.  By Stallings'
theorem `W` fibres over the circle with a closed surface as fibre as soon as the commutator subgroup
of its fundamental group is finitely generated.  This holds if the knot is fibred, and also if `W`
is the total space of a locally trivial bundle over the circle with any space as fibre.

## Main results

* `ComparisonTheorems.ZeroSurgery.isFibredOverCircle_of_fg_commutator`
* `ComparisonTheorems.ZeroSurgery.isFibredOverCircle_of_isFibred`
* `ComparisonTheorems.ZeroSurgery.isFibredOverCircle_of_isFiberBundle`
-/

open Metric Set Knot
open scoped Manifold ContDiff

universe u

namespace ComparisonTheorems.ZeroSurgery

/-- A commutator subgroup of order two is not the kernel of a homomorphism onto `ℤ`. -/
theorem isEmpty_mulEquiv_zmod_two_of_ker_eq_commutator {G : Type*} [Group G]
    {φ : G →* Multiplicative ℤ} (hφ : φ.ker = commutator G) :
    ¬ Nonempty (φ.ker ≃* Multiplicative (ZMod 2)) := by
  rintro ⟨ε⟩
  have h2 : ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u = v := by decide
  have hcen : φ.ker ≤ Subgroup.center G := fun a ha => Subgroup.mem_center_iff.2 fun b => by
    rcases eq_or_ne a 1 with rfl | h1
    · simp
    have hb : b * a * b⁻¹ ∈ φ.ker := φ.normal_ker.conj_mem a ha b
    have h : ε ⟨_, hb⟩ = ε ⟨a, ha⟩ := h2 _ _
      (fun h => h1 (by simpa using congrArg Subtype.val (ε.map_eq_one_iff.1 h)))
      fun h => h1 (congrArg Subtype.val (ε.map_eq_one_iff.1 h))
    exact mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (ε.injective h))
  have hcomm : φ.ker = ⊥ := by
    rw [hφ, commutator_eq_bot_iff_center_eq_top, Subgroup.eq_top_iff']
    exact fun a => Subgroup.mem_center_iff.2 fun b =>
      (φ.isMulCommutative_of_isCyclic_of_ker_le_center hcen).is_comm.comm b a
  have hone : ∀ a : φ.ker, a = 1 := fun a => Subtype.ext (Subgroup.mem_bot.1 (hcomm.le a.2))
  exact absurd (ε.symm.injective ((hone (ε.symm (.ofAdd 1))).trans (hone (ε.symm 1)).symm))
    (by decide)

/-- The image of a finitely generated commutator subgroup under a surjective homomorphism is
finitely generated. -/
theorem fg_commutator_of_surjective {G G' : Type*} [Group G] [Group G'] {f : G →* G'}
    (hf : Function.Surjective f) (h : (commutator G).FG) : (commutator G').FG := by
  have : Group.FG ↥(commutator G) := (Group.fg_iff_subgroup_fg _).2 h
  rw [commutator_def, ← Subgroup.map_top_of_surjective f hf, ← Subgroup.map_commutator,
    ← commutator_def, ← Group.fg_iff_subgroup_fg]
  exact Group.fg_of_surjective (f.subgroupMap_surjective _)

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
  {W : Type u} [TopologicalSpace W]

/-- **The zero surgery on a nontrivial knot fibres over the circle** with a compact connected
surface as fibre if the commutator subgroup of its fundamental group is finitely generated. -/
theorem isFibredOverCircle_of_fg_commutator (hK : ¬ K.IsotopicB unknot.toSphere)
    (hT : T.IsZeroFramed) (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) {x : W}
    (h : (commutator (FundamentalGroup W x)).FG) : Manifold3.IsFibredOverCircle W := by
  -- a smooth model, over the half-space
  obtain ⟨-, N, _, _, _, -, -, ⟨e⟩⟩ :=
    hW.exists_isOrientedDehnSurgery_knot (Manifold.sphereOrientation 3)
  have hN := hW.of_homeomorph e
  obtain ⟨_, _⟩ := hN.compactSpace_and_t2Space
  have := hN.pathConnectedSpace_of_sphere
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  let M := Manifold.OverHalfSpace 3 N
  let d : N ≃ₜ M := (Manifold.OverHalfSpace.diffeomorph 3 N ∞).toHomeomorph
  have hM : Manifold3.IsIrreducible M :=
    (isIrreducible_of_isDehnSurgery_proved K hK T hT M (hN.of_homeomorph d)).1
  let y : M := d (e x)
  have hy : (commutator (FundamentalGroup M y)).FG :=
    (MulEquiv.ofBijective (FundamentalGroup.map ((e.trans d : W ≃ₜ M) : C(W, M)) x)
      (FundamentalGroup.map_homeomorph_bijective (e.trans d) x)).fg_commutator h
  -- the class onto the integers
  obtain ⟨E⟩ := (hN.of_homeomorph d).nonempty_abelianization_mulEquiv_zmod
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0) y
  let E' : Abelianization (FundamentalGroup M y) ≃* Multiplicative ℤ := E
  let φ : FundamentalGroup M y →* Multiplicative ℤ := E'.toMonoidHom.comp Abelianization.of
  have hφ : Function.Surjective φ := E'.surjective.comp QuotientGroup.mk_surjective
  have hker : φ.ker = commutator (FundamentalGroup M y) := by
    rw [← Abelianization.ker_of]
    ext a
    exact map_eq_one_iff E' E'.injective
  obtain ⟨p, hp, ⟨hC, hC', ⟨cs⟩⟩, -⟩ :=
    Manifold3.exists_smoothSurfaceBundle_fiber_fundamentalGroup_proved hM y φ hφ (hker ▸ hy)
      (isEmpty_mulEquiv_zmod_two_of_ker_eq_commutator hker)
  -- the fibres are homeomorphic to the one over the base point
  have := isCompact_iff_compactSpace.1 hC
  have := isConnected_iff_connectedSpace.1 hC'
  have htriv : ∀ b : Circle, ∃ t : Bundle.Trivialization (p ⁻¹' {b}) p, b ∈ t.baseSet := fun b => by
    obtain ⟨F, _, _, _, t, hb, -, -⟩ := hp b
    obtain ⟨t', ht'⟩ := t.exists_preimage_singleton hb
    exact ⟨t', ht' ▸ hb⟩
  have hfib : Bundle.IsFiberBundle (p ⁻¹' {p y}) p := fun b => by
    obtain ⟨t, ht⟩ := htriv b
    obtain ⟨θ⟩ := Bundle.Trivialization.nonempty_homeomorph_fiber htriv b (p y)
    exact ⟨t.transFiberHomeomorph θ, ht⟩
  exact FurtherTheorems.ZeroSurgery.isFibredOverCircle_of_isFiberBundle
    (TopManifold.isTopologicalManifold_of_compactSpace
      fun x => ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩)
    (p := p.comp ((e.trans d : W ≃ₜ M) : C(W, M)))
    (FurtherTheorems.ZeroSurgery.isFiberBundle_comp hfib (e.trans d))

/-- The zero surgery on a fibred knot other than the unknot fibres over the circle. -/
theorem isFibredOverCircle_of_isFibred (hK : ¬ K.IsotopicB unknot.toSphere)
    (hT : T.IsZeroFramed) (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W)
    (h : IsFibred K) : Manifold3.IsFibredOverCircle W := by
  obtain ⟨_, N, _, _, _, _, ⟨_, -, f, g, _, _, hf, -, -, hg, ho, hcov, hdet, hglue⟩, ⟨e⟩⟩ :=
    hW.exists_isOrientedDehnSurgery_knot (Manifold.sphereOrientation 3)
  have := K.pathConnectedSpace_complement_knot
  obtain ⟨y⟩ : Nonempty K.complement := inferInstance
  have hsurj := Manifold3.SurgeryData.map_surjective hf.isEmbedding hg
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (ho i x)) hcov hdet hglue y
  refine isFibredOverCircle_of_fg_commutator hK hT hW (x := e.symm (f y)) ?_
  exact (MulEquiv.ofBijective (FundamentalGroup.map (e.symm : C(N, W)) (f y))
    (FundamentalGroup.map_homeomorph_bijective e.symm _)).fg_commutator
      (fg_commutator_of_surjective hsurj (h.fg_commutator y))

/-- If the zero surgery on a nontrivial knot is the total space of a locally trivial bundle over
the circle, with any space as fibre, then it is fibred over the circle with a compact connected
surface as fibre. -/
theorem isFibredOverCircle_of_isFiberBundle (hK : ¬ K.IsotopicB unknot.toSphere)
    (hT : T.IsZeroFramed) (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W)
    {Φ : Type*} [TopologicalSpace Φ] {p : C(W, Circle)} (hp : Bundle.IsFiberBundle Φ p) :
    Manifold3.IsFibredOverCircle W := by
  obtain ⟨_⟩ := hW.nonempty_chartedSpace
  obtain ⟨_, _⟩ := hW.compactSpace_and_t2Space
  have := hW.pathConnectedSpace_of_sphere
  obtain ⟨x⟩ : Nonempty W := inferInstance
  obtain ⟨h1, h2⟩ := fg_ker_of_isFiberBundle (𝓡 3) hp x
  obtain ⟨E⟩ := hW.nonempty_abelianization_mulEquiv_zmod
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0) x
  let E' : Abelianization (FundamentalGroup W x) ≃* Multiplicative ℤ := E
  have : IsCyclic (Abelianization (FundamentalGroup W x)) :=
    isCyclic_of_surjective E'.symm E'.symm.surjective
  exact isFibredOverCircle_of_fg_commutator hK hT hW (ker_eq_commutator_of_ne_one h1 ▸ h2)

end ComparisonTheorems.ZeroSurgery
