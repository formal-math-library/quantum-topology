/-
The mapping classes of a closed surface on the stabiliser of the surface word.
-/
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Casson.Morita.Proofs.Core.ClosedRealisation
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerPart
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.InnerWords
import Canon.Lemmas.FundamentalGroup.HomeomorphAut
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Surface.JohnsonFiltration
import Canon.Surface.TorelliGroup

/-!
# The mapping classes of the closed surface in the word model

In a marking at any point the stabiliser of the surface word maps to the mapping class group of
a closed surface by the classes of the inducing diffeomorphisms, with the automorphisms that are
inner modulo the word as kernel.  When the map is onto, a class lies
in the Torelli group exactly when its automorphisms act trivially on the classes, and in the term
`M(k)` read in outer automorphisms exactly when one of its automorphisms is trivial modulo the
term of the lower central series and the word.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_markingClasses`: the homomorphism and its kernel.
* `FiniteTypeFoundations.MoritaCore.apply_mem_torelliGroup_iff`: the Torelli group.
* `FiniteTypeFoundations.MoritaCore.mem_outerJohnsonFiltration_iff_exists`: the filtration.
-/

open Set Function AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)
open JohnsonKernel (Realises wordClosure)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

variable {g : ℕ}

/-- A marking moved along a path induces the same automorphisms. -/
theorem induces_changeBase {X F : Type*} [TopologicalSpace X] [Group F] {x y : X} {f : X ≃ₜ X}
    {θ : F →* FundamentalGroup X x} {φ : MulAut F} (q : Path x y) (hf : f.Induces θ φ) :
    f.Induces ((fundamentalGroupMulEquivOfPath q).toMonoidHom.comp θ) φ := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨(q.symm.map f.continuous).trans (p.trans q), fun z => ?_⟩
  show fundamentalGroupMulEquivOfPath q (θ (φ z)) = fundamentalGroupMulEquivOfPath _
    (FundamentalGroup.map (f : C(X, X)) y (fundamentalGroupMulEquivOfPath q (θ z)))
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
  refine Eq.trans ?_ (FundamentalGroup.fundamentalGroupMulEquivOfPath_trans _ _ _).symm
  rw [← Path.map_symm]
  refine Eq.trans ?_ (congrArg _
    (FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply _ _).symm)
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hp]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S)

/-- **The mapping classes in a marking.**  The classes of the diffeomorphisms inducing the
automorphisms of the stabiliser form a homomorphism, with the automorphisms that are inner modulo
the word as kernel, and every inducing diffeomorphism has the value as its class. -/
theorem exists_markingClasses (hg : 2 ≤ g) (hS : Surface.IsOfType S g 0 0) {x : S}
    {η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S x} (hsurj : Surjective η)
    (hker : η.ker = wordClosure g) :
    ∃ Φ : wordStabilizer g →* Surface.Mod o (∅ : Set S),
      (∀ α : wordStabilizer g, ∃ f : Surface.diffeoGroup o (∅ : Set S),
        Φ α = QuotientGroup.mk f ∧ (f : S ≃ₜ S).Induces η (α : Aut g)) ∧
      (∀ α, Φ α = 1 ↔ ∃ w, Realises α w) ∧
      ∀ (α : wordStabilizer g) (f : Surface.diffeoGroup o (∅ : Set S)),
        (f : S ≃ₜ S).Induces η (α : Aut g) → Φ α = QuotientGroup.mk f := by
  classical
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.connectedSpace
  have := hS.pathConnectedSpace
  let Sg : Surface.ClosedOriented S g := ⟨o, hS⟩
  let θb := QuotientGroup.kerLift η
  have hθb : Bijective θb := ⟨QuotientGroup.kerLift_injective η, fun a => by
    obtain ⟨z, rfl⟩ := hsurj a
    exact ⟨QuotientGroup.mk z, rfl⟩⟩
  have hone : ∀ (f : Surface.diffeoGroup o (∅ : Set S)) (w : FreeGroup (Fin g ⊕ Fin g)),
      (f : S ≃ₜ S).Induces η (MulAut.conj w) →
      (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = 1 := fun f w hf => by
    refine (Sg.bijective_toHomeoMod (by omega)).1 ?_
    show Surface.toHomeoMod o _ = Surface.toHomeoMod o _
    rw [map_one, Surface.toHomeoMod_mk]
    refine Sg.mk_eq_one_of_induces_one (by omega) hθb ?_
    obtain ⟨p, hp⟩ := hf.conj_mul w⁻¹
    refine ⟨p, fun z => ?_⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    have h := hp z
    rw [← map_mul MulAut.conj, inv_mul_cancel, map_one MulAut.conj] at h
    exact h
  have hex : ∀ α : wordStabilizer g, ∃ f : Surface.diffeoGroup o (∅ : Set S),
      (f : S ≃ₜ S).Induces η (α : Aut g) := fun α => by
    obtain ⟨f, hf⟩ := exists_induces Sg (by omega) hsurj hker α
    obtain ⟨d, hd, hiso⟩ := Surface.exists_mem_diffeoGroup_isotopicThrough Sg.orientation f.2
    exact ⟨⟨d, hd⟩, hf.of_homotopic (hiso.elim fun H => ⟨H.toHomotopy.symm⟩)⟩
  choose F hF using hex
  have huniq : ∀ (α : wordStabilizer g) (f : Surface.diffeoGroup o (∅ : Set S)),
      (f : S ≃ₜ S).Induces η (α : Aut g) →
      (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk (F α) := fun α f hf => by
    have h1 : ∀ f : Surface.diffeoGroup o (∅ : Set S), (f : S ≃ₜ S).Induces η (α : Aut g) →
        (QuotientGroup.mk (F α⁻¹) : Surface.Mod o (∅ : Set S)) * QuotientGroup.mk f = 1 :=
      fun f hf => hone (F α⁻¹ * f) 1 (by
        rw [map_one MulAut.conj, ← inv_mul_cancel (α : Aut g)]
        exact (hF α⁻¹).mul hf)
    exact mul_left_cancel ((h1 f hf).trans (h1 _ (hF α)).symm)
  let Φ : wordStabilizer g →* Surface.Mod o (∅ : Set S) :=
    MonoidHom.mk' (fun α => QuotientGroup.mk (F α)) fun α β =>
      (huniq _ (F α * F β) ((hF α).mul (hF β))).symm
  refine ⟨Φ, fun α => ⟨F α, rfl, hF α⟩, fun α => ⟨fun h => ?_, ?_⟩,
    fun α f hf => (huniq α f hf).symm⟩
  · have h' : Surface.toHomeoMod o (QuotientGroup.mk (F α)) = Surface.toHomeoMod o 1 :=
      congrArg (Surface.toHomeoMod o) h
    rw [map_one, Surface.toHomeoMod_mk, ← QuotientGroup.mk_one] at h'
    obtain ⟨p, hp⟩ := (hF α).of_homotopic (g := 1)
      (Surface.HomeoMod.mk_eq_mk_iff.1 h').homotopic.symm
    obtain ⟨q, hq⟩ := (Homeomorph.induces_one (θ := η) (X := S))
    obtain ⟨w, hw⟩ := hsurj (FundamentalGroup.fromPath (.mk (q.symm.trans p)))
    refine ⟨w, fun z => ?_⟩
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv,
      hw, ← MulAut.conj_apply, ← FundamentalGroup.fundamentalGroupMulEquivOfPath_loop,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      show η z = fundamentalGroupMulEquivOfPath q
        (FundamentalGroup.map ((1 : S ≃ₜ S) : C(S, S)) x (η z)) from hq z,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
    exact (hp z).symm
  · rintro ⟨w, hw⟩
    refine hone (F α) w ?_
    obtain ⟨p, hp⟩ := hF α
    refine ⟨p, fun z => ?_⟩
    rw [← hp, MonoidHom.eq_iff, hker, MulAut.conj_apply]
    rw [← QuotientGroup.eq, JohnsonKernel.realises_iff.1 hw z]
    rfl

variable {o} {x₀ : S} {η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S x₀}
  {Φ : wordStabilizer g →* Surface.Mod o (∅ : Set S)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- In a marking, membership in a term of the series is membership up to the word. -/
theorem map_mem_lowerCentralSeries_iff (hsurj : Surjective η) (hker : η.ker = wordClosure g)
    (k : ℕ) (z : FreeGroup (Fin g ⊕ Fin g)) :
    η z ∈ (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries k ↔
      z ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries k ⊔ wordClosure g := by
  rw [← hker, ← Subgroup.comap_map_eq, Subgroup.mem_comap, Subgroup.map_lowerCentralSeries,
    Subgroup.map_top_of_surjective _ hsurj]

/-- The surface word is a product of commutators. -/
theorem wordClosure_le_commutator (g : ℕ) :
    wordClosure g ≤ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 :=
  Subgroup.normalClosure_le_normal (singleton_subset_iff.2
    (JohnsonKernel.mem_commutator_of_cl_eq_zero cl_surfaceRelator))

/-- **The Torelli group is the image of what acts trivially on the classes.** -/
theorem apply_mem_torelliGroup_iff (hsurj : Surjective η) (hker : η.ker = wordClosure g)
    (hind : ∀ α : wordStabilizer g, ∃ f : Surface.diffeoGroup o (∅ : Set S),
      Φ α = QuotientGroup.mk f ∧ (f : S ≃ₜ S).Induces η (α : Aut g))
    [PathConnectedSpace S] (α : wordStabilizer g) :
    Φ α ∈ Surface.torelliGroup o ↔ classMatrix (α : Aut g) = 1 := by
  let ψ : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  obtain ⟨f, hf, p, hp⟩ := hind α
  have hmove : ∀ z, Hurewicz.loopClass ψ x₀ (Additive.ofMul (η ((α : Aut g) z))) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ((f : S ≃ₜ S) : C(S, S)))).hom
          (Hurewicz.loopClass ψ x₀ (Additive.ofMul (η z))) := fun z => by
    rw [hp]
    refine (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath ψ p (Additive.ofMul
      (FundamentalGroup.map ((f : S ≃ₜ S) : C(S, S)) x₀ (η z)))).trans ?_
    exact (Hurewicz.loopClass_map ψ ((f : S ≃ₜ S) : C(S, S)) x₀
      (Additive.ofMul (η z))).symm
  have hiff : ∀ z, cl ((α : Aut g) z) = cl z ↔
      Hurewicz.loopClass ψ x₀ (Additive.ofMul (η ((α : Aut g) z))) =
        Hurewicz.loopClass ψ x₀ (Additive.ofMul (η z)) := fun z => by
    have h2 : Hurewicz.loopClass ψ x₀ (Additive.ofMul (η ((α : Aut g) z))) =
        Hurewicz.loopClass ψ x₀ (Additive.ofMul (η z)) ↔
        η ((α : Aut g) z * z⁻¹) ∈ commutator (FundamentalGroup S x₀) := by
      rw [← Hurewicz.loopClass_eq_zero_iff ψ, map_mul, map_inv, ofMul_mul, ofMul_inv, map_add,
        map_neg, add_neg_eq_zero]
    rw [h2, show commutator (FundamentalGroup S x₀) =
        (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries 1 from rfl,
      map_mem_lowerCentralSeries_iff hsurj hker,
      sup_eq_left.2 (wordClosure_le_commutator g)]
    refine ⟨fun h => JohnsonKernel.mem_commutator_of_cl_eq_zero (by
      rw [cl_mul, cl_inv, h, add_neg_cancel]), fun h => ?_⟩
    have := (Subgroup.commutator_le.2 fun u _ v _ =>
      (MonoidHom.mem_ker (f := MonoidHom.mk' (fun u => Multiplicative.ofAdd (cl u)) fun u v =>
        congrArg Multiplicative.ofAdd (cl_mul u v))).2 (congrArg Multiplicative.ofAdd
          (cl_commutator u v)) :
      commutator (FreeGroup (Fin g ⊕ Fin g)) ≤ _) h
    rw [MonoidHom.mem_ker] at this
    simpa [cl_mul, cl_inv, add_neg_eq_zero] using congrArg Multiplicative.toAdd this
  rw [hf]
  constructor
  · intro h
    refine Matrix.ext_of_mulVec_single fun a => ?_
    rw [Matrix.one_mulVec, ← cl_of, ← cl_apply, hiff, hmove]
    have h' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ((f : S ≃ₜ S) : C(S, S))) = 𝟙 _ :=
      congrArg Iso.hom (show Surface.torelliGroup.action o (QuotientGroup.mk f) = 1 from h)
    rw [h']
    rfl
  · intro h
    show Surface.torelliGroup.action o (QuotientGroup.mk f) = 1
    refine Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun c => ?_))
    obtain ⟨y, rfl⟩ := Hurewicz.loopClass_surjective ψ x₀ c
    obtain ⟨z, hz⟩ := hsurj y.toMul
    show (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom ((f : S ≃ₜ S) : C(S, S)))).hom _ = _
    rw [show y = Additive.ofMul (η z) from (congrArg Additive.ofMul hz).symm, ← hmove]
    exact (hiff z).1 (by rw [cl_apply, h, Matrix.one_mulVec])

/-- The terms of the series in the group of loops with the opposite product. -/
private theorem op_mem_lowerCentralSeries_iff {G : Type*} [Group G] (k : ℕ) (u : G) :
    MulOpposite.op u ∈ (⊤ : Subgroup Gᵐᵒᵖ).lowerCentralSeries k ↔
      u ∈ (⊤ : Subgroup G).lowerCentralSeries k := by
  rw [← Subgroup.map_top_of_surjective (MulEquiv.inv' G).toMonoidHom (MulEquiv.inv' G).surjective,
    ← Subgroup.map_lowerCentralSeries]
  exact (Subgroup.mem_map_equiv (f := MulEquiv.inv' G)).trans inv_mem_iff

/-- **The filtration read in outer automorphisms in the word model.** -/
theorem mem_outerJohnsonFiltration_iff_exists (hg : 2 ≤ g) (hsurj : Surjective η)
    (hker : η.ker = wordClosure g) (hΦ : Surjective Φ)
    (hind : ∀ α : wordStabilizer g, ∃ f : Surface.diffeoGroup o (∅ : Set S),
      Φ α = QuotientGroup.mk f ∧ (f : S ≃ₜ S).Induces η (α : Aut g))
    (hΦker : ∀ α, Φ α = 1 ↔ ∃ w, Realises α w) (k : ℕ) (φ : Surface.Mod o (∅ : Set S)) :
    φ ∈ Surface.outerJohnsonFiltration o x₀ k ↔ ∃ α : wordStabilizer g, Φ α = φ ∧
      ∀ z, (α : Aut g) z * z⁻¹ ∈
        (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries k ⊔ wordClosure g := by
  set L := (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries k with hL
  have key : ∀ (f : Surface.diffeoGroup o (∅ : Set S)) (γ : Path ((f : S ≃ₜ S) x₀) x₀),
      QuotientGroup.map _ _ ((f : S ≃ₜ S).mulAutFundamentalGroup γ).toMonoidHom
          (Group.lowerCentralSeries_le_comap _ k) = MonoidHom.id _ ↔
        ∀ u, fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map ((f : S ≃ₜ S) : C(S, S)) x₀ u) * u⁻¹ ∈ L := fun f γ => by
    refine ⟨fun h u => ?_, fun h => QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun y => ?_)⟩
    · have h1 := QuotientGroup.eq.1 (DFunLike.congr_fun h (QuotientGroup.mk (MulOpposite.op u)))
      rw [MulEquiv.coe_toMonoidHom] at h1
      have h2 := inv_mem ((op_mem_lowerCentralSeries_iff k
        (u * (fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map ((f : S ≃ₜ S) : C(S, S)) x₀ u))⁻¹)).1 h1)
      rwa [mul_inv_rev, inv_inv] at h2
    · refine QuotientGroup.eq.2 ?_
      rw [← MulOpposite.op_unop ((_ : FundamentalGroup.Concat S x₀)⁻¹ * y),
        op_mem_lowerCentralSeries_iff, MulOpposite.unop_mul, MulOpposite.unop_inv,
        ← inv_mem_iff, mul_inv_rev, inv_inv]
      exact h y.unop
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  constructor
  · rintro ⟨f, γ, rfl, h⟩
    rw [key] at h
    obtain ⟨α, hα⟩ := hΦ (QuotientGroup.mk f)
    obtain ⟨f', hf', hfind⟩ := hind α
    have hiso := congrArg (Surface.toHomeoMod o) (hα.symm.trans hf')
    rw [Surface.toHomeoMod_mk, Surface.toHomeoMod_mk] at hiso
    obtain ⟨p, hp⟩ := hfind.of_homotopic (Surface.HomeoMod.mk_eq_mk_iff.1 hiso).homotopic
    obtain ⟨c, hc⟩ := hsurj (FundamentalGroup.fromPath (.mk (p.symm.trans γ)))
    obtain ⟨β, -, hβ⟩ : c ∈ JohnsonKernel.realisedWords (⊤ : Subgroup (wordStabilizer (n + 1))) :=
      JohnsonKernel.realisedWords_top n ▸ Subgroup.mem_top c
    refine ⟨β * α, by rw [map_mul, (hΦker β).2 ⟨c, hβ⟩, one_mul, hα], fun z => ?_⟩
    rw [← map_mem_lowerCentralSeries_iff hsurj hker, map_mul, map_inv]
    have e : η ((β : Aut (n + 1)) ((α : Aut (n + 1)) z)) =
        η (c * (α : Aut (n + 1)) z * c⁻¹) := by
      rw [MonoidHom.eq_iff, hker, ← QuotientGroup.eq]
      exact (JohnsonKernel.realises_iff.1 hβ ((α : Aut (n + 1)) z)).trans rfl |>.symm
    rw [Subgroup.coe_mul, MulAut.mul_apply, e, map_mul, map_mul, map_inv, hc,
      ← MulAut.conj_apply, ← FundamentalGroup.fundamentalGroupMulEquivOfPath_loop,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hp,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
    exact h (η z)
  · rintro ⟨α, rfl, h⟩
    obtain ⟨f, hf, p, hp⟩ := hind α
    refine ⟨f, p, hf.symm, (key f p).2 fun u => ?_⟩
    obtain ⟨z, rfl⟩ := hsurj u
    rw [← hp, ← map_inv, ← map_mul, hL, map_mem_lowerCentralSeries_iff hsurj hker]
    exact h z

end FiniteTypeFoundations.MoritaCore
