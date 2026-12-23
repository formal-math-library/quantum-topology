/-
Skeins of a thickened surface that vanish in space are null in the other part of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Stacking
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Action
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Basic

/-!
# Null skeins seen in space

The operator of a skein on a state space of standard handlebodies is computed in an embedding of
the thickened surface into `ℝ³`: the collar, restricted to a band of heights whose closure stays
inside the handlebodies.  A skein that vanishes in all embeddings, beside all links outside, is
therefore a null skein.

## Main results

* `QuantumRep.mem_nullSkeinIdeal_of_forall_unionMap_eq_zero`: such a skein is null.
-/

open Set Function Module
open scoped Manifold ContDiff
open Skein.OtherBridge

noncomputable section

namespace QuantumRep

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [Fact (finrank ℝ E = 2)]

/-- A skein of a surface is null when its image in the thickening by the line vanishes in every
orientation preserving embedding into space, beside every link of an open set outside the
image. -/
theorem mem_nullSkeinIdeal_of_forall_unionMap_eq_zero (o : Manifold.Orientation I F) (A : ℂˣ)
    {x : Canon.SkeinAlgebra o.toOther ℂ A}
    (hx : ∀ (j : F × ℝ → EuclideanSpace ℝ (Fin 3)) (hj : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ j)
      (hji : Injective j) (hjo : Canon.IsOrientationPreserving
        (Skein.thickenedOrientation o).toOther (Manifold.Orientation.euclidean 3).toOther j)
      (K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hK : Disjoint K.image (range j))
      (U : Set (EuclideanSpace ℝ (Fin 3))), IsOpen U → K.image ⊆ U → Disjoint (range j) U →
      Canon.SkeinModule.unionMap ℂ A hj hji hjo K hK (thickeningModuleEquiv o ℂ A x) = 0) :
    x ∈ Canon.QuantumRep.nullSkeinIdeal o.toOther ℂ A := by
  refine (Canon.QuantumRep.mem_nullSkeinIdeal _ ℂ A).2 fun G genera c hc e he hei heo =>
    Submodule.linearMap_qext _ (Canon.SkeinModule.hom_ext fun K₀ => ?_)
  let half : Canon.openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let J : Canon.Skein.Subinterval :=
    ⟨5 / 8, 7 / 8, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨K', hK', hK'dis⟩ := hc.exists_vector_eq_disjoint (R := ℂ) (A := A) half K₀
  let top : Set (G.carrier × Canon.openUnitInterval) :=
    univ ×ˢ {t : Canon.openUnitInterval | (5 / 8 : ℝ) ≤ t ∧ (t : ℝ) ≤ 7 / 8}
  have htop : IsCompact top := by
    refine isCompact_univ.prod ?_
    rw [Subtype.isCompact_iff]
    convert isCompact_Icc (a := (5 / 8 : ℝ)) (b := 7 / 8) using 1
    ext u
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv,
      fun hu => ⟨⟨u, by linarith [hu.1], by linarith [hu.2]⟩, hu, rfl⟩⟩
  have htoph : ∀ p ∈ top, half < p.2 := fun p hp => by
    show (1 / 2 : ℝ) < p.2
    linarith [hp.2.1]
  let lift : F × Canon.openUnitInterval → G.carrier × Canon.openUnitInterval :=
    fun p => (e p.1, J.toFun p.2)
  have hlift : ∀ p, lift p ∈ top := fun p =>
    ⟨mem_univ _, (J.lo_lt_toFun p.2).le, (J.toFun_lt_hi p.2).le⟩
  have hvs := Canon.Skein.Subinterval.contMDiff_vmap I (M := F) J
  have hvo := Canon.Skein.isOrientationPreserving_vmap o.toOther J
  have hth := Canon.Skein.contMDiff_thicken (I := I) (J := 𝓡 2) he
  have htho := Canon.Skein.isOrientationPreserving_thicken he heo
  let i₁ : F × Canon.openUnitInterval → Canon.standardHandlebodyUnion genera :=
    c ∘ Prod.map e id ∘ J.vmap F
  have hi₁ : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ i₁ := hc.contMDiff.comp (hth.comp hvs)
  have hi₁i : Injective i₁ :=
    hc.injective.comp ((hei.prodMap injective_id).comp J.vmap_injective)
  have hi₁o : Canon.IsOrientationPreserving (Canon.Skein.thickeningOrientation o.toOther)
      (Canon.standardHandlebodyOrientation genera) i₁ :=
    hc.isOrientationPreserving.comp
      (htho.comp hvo (hth.mdifferentiable (by simp)) (hvs.mdifferentiable (by simp)))
      (hc.contMDiff.mdifferentiable (by simp)) ((hth.comp hvs).mdifferentiable (by simp))
  have hK'i : Disjoint K'.image (range i₁) := hK'dis.mono_right <| by
    rintro _ ⟨p, rfl⟩
    exact ⟨lift p, ⟨mem_univ _, (htoph _ (hlift p)).le⟩, rfl⟩
  -- the vector of the image of `K₀` is given by a linear map
  let Q : Canon.SkeinAlgebra o.toOther ℂ A →ₗ[ℂ]
      Canon.SkeinModule (Canon.standardHandlebodyOrientation genera) ℂ A :=
    Canon.SkeinModule.unionMap ℂ A hi₁ hi₁i hi₁o K' hK'i
  have hvec : ∀ z : Canon.SkeinAlgebra o.toOther ℂ A,
      Canon.bhmvRepresentation ℂ A hc (Canon.SkeinAlgebra.inducedMap ℂ A he hei heo z)
          (Canon.bhmvStateSpace.vector ℂ A K') =
        Submodule.Quotient.mk (Q z) := by
    intro z
    induction z using Canon.SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, Submodule.Quotient.mk_add]
    | hmk r L =>
      simp only [map_smul, LinearMap.smul_apply, Submodule.Quotient.mk_smul]
      congr 1
      set L' := L.map hvs J.vmap_injective (Canon.Skein.Subinterval.injective_mfderiv_vmap I J)
      conv_lhs => rw [← Canon.SkeinAlgebra.mk_eq_of_isIsotopic o.toOther ℂ A
          (Canon.FramedLink.isIsotopic_map_vmap J L),
        Canon.SkeinAlgebra.inducedMap_mk]
      have hL'' : (L'.map hth (hei.prodMap injective_id) htho.injective_mfderiv).image ⊆
          univ ×ˢ Ioi half := by
        rw [Canon.FramedLink.image_map, Canon.FramedLink.image_map]
        rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
        exact ⟨mem_univ _, htoph _ (hlift p)⟩
      refine (Canon.isTQFTOperator_bhmvRepresentation ℂ A hc _ half K' hL'' hK'dis ?_).trans ?_
      · rw [Canon.FramedLink.image_map, Canon.FramedLink.image_map, Canon.FramedLink.image_map]
        refine hK'i.symm.mono_left ?_
        rintro _ ⟨_, ⟨_, ⟨p, -, rfl⟩, rfl⟩, rfl⟩
        exact ⟨p, rfl⟩
      · refine congrArg Submodule.Quotient.mk ?_
        rw [show Q (Canon.SkeinAlgebra.mk o.toOther ℂ A L) =
            Canon.SkeinModule.unionMap ℂ A hi₁ hi₁i hi₁o K' hK'i (Canon.SkeinModule.mk _ ℂ A L)
          from rfl, Canon.SkeinModule.unionMap_mk]
        refine Canon.SkeinModule.mk_eq_mk_of_isIsotopic
          (Canon.FramedLink.isIsotopic_of_support_eq ?_)
        simp only [Canon.FramedLink.support_union, Canon.FramedLink.support_map, L', image_image,
          i₁]
        congr 1
        refine image_congr fun v _ => ?_
        rw [tangentMap_comp_at _ (hc.contMDiff.mdifferentiableAt (by simp))
            ((hth.comp hvs).mdifferentiableAt (by simp)),
          tangentMap_comp_at _ (hth.mdifferentiableAt (by simp))
            (hvs.mdifferentiableAt (by simp))]
  change Canon.bhmvRepresentation ℂ A hc (Canon.SkeinAlgebra.inducedMap ℂ A he hei heo x)
    (Canon.bhmvStateSpace.vector ℂ A K₀) = 0
  rw [hK', hvec, Submodule.Quotient.mk_eq_zero, Canon.mem_pairingRadical]
  intro Ko hKo
  -- the band of heights in space
  have hval := contMDiff_subtype_val (I := 𝓡 3) (n := (∞ : ℕ∞ω))
    (U := Canon.standardHandlebodyUnion genera)
  have hvalo : Canon.IsOrientationPreserving (Canon.standardHandlebodyOrientation genera)
      (Manifold.Orientation.euclidean 3).toOther Subtype.val := by
    rw [Manifold.Orientation.toOther_euclidean]
    exact Canon.isOrientationPreserving_standardHandlebodyOrientation genera
  let j : F × ℝ → EuclideanSpace ℝ (Fin 3) := Subtype.val ∘ i₁ ∘ toThickening
  have hj : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ j :=
    hval.comp (hi₁.comp contMDiff_toThickening)
  have hji : Injective j :=
    Subtype.val_injective.comp (hi₁i.comp toThickening_injective)
  have hjo : Canon.IsOrientationPreserving (Skein.thickenedOrientation o).toOther
      (Manifold.Orientation.euclidean 3).toOther j :=
    hvalo.comp (hi₁o.comp (isOrientationPreserving_toThickening o)
      (hi₁.mdifferentiable (by simp)) (contMDiff_toThickening.mdifferentiable (by simp)))
      (hval.mdifferentiable (by simp))
      ((hi₁.comp contMDiff_toThickening).mdifferentiable (by simp))
  let S : Set (EuclideanSpace ℝ (Fin 3)) := Subtype.val '' (c '' top)
  have hS : IsClosed S :=
    ((htop.image hc.contMDiff.continuous).image continuous_subtype_val).isClosed
  have hjS : range j ⊆ S := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, ⟨lift (toThickening p), hlift _, rfl⟩, rfl⟩
  let K'' := (K'.map hval Subtype.val_injective hvalo.injective_mfderiv).union Ko
    (Canon.FramedLink.disjoint_image_map _ _ _ _ hKo)
  have hK''S : K''.image ⊆ Sᶜ := by
    rw [Canon.FramedLink.image_union, Canon.FramedLink.image_map]
    rintro q (⟨u, hu, rfl⟩ | hq) ⟨_, ⟨p, hp, rfl⟩, hpe⟩
    · refine Set.disjoint_left.1 hK'dis hu ⟨p, ⟨mem_univ _, (htoph p hp).le⟩, ?_⟩
      exact Subtype.val_injective hpe
    · exact Set.disjoint_left.1 hKo hq ⟨_, hpe⟩
  have hK''j : Disjoint K''.image (range j) :=
    (disjoint_compl_left).mono hK''S hjS
  let T : Canon.SkeinAlgebra o.toOther ℂ A →ₗ[ℂ]
      Canon.SkeinModule (Manifold.Orientation.euclidean 3).toOther ℂ A :=
    (Canon.SkeinModule.unionMap ℂ A hj hji hjo K'' hK''j).comp
      (thickeningModuleEquiv o ℂ A).toLinearMap
  have key : ∀ z : Canon.SkeinAlgebra o.toOther ℂ A, T z =
        Canon.SkeinModule.unionMap ℂ A hval Subtype.val_injective hvalo Ko hKo (Q z) := by
    intro z
    induction z using Canon.SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hmk r L =>
      simp only [map_smul]
      congr 1
      show Canon.SkeinModule.unionMap ℂ A hj hji hjo K'' hK''j
          (Canon.SkeinModule.map ℂ A contMDiff_fromThickening fromThickening_injective
            (isOrientationPreserving_fromThickening o) (Canon.SkeinModule.mk _ ℂ A L)) =
        Canon.SkeinModule.unionMap ℂ A hval Subtype.val_injective hvalo Ko hKo
          (Canon.SkeinModule.unionMap ℂ A hi₁ hi₁i hi₁o K' hK'i (Canon.SkeinModule.mk _ ℂ A L))
      rw [Canon.SkeinModule.map_mk, Canon.SkeinModule.unionMap_mk, Canon.SkeinModule.unionMap_mk,
        Canon.SkeinModule.unionMap_mk]
      refine Canon.SkeinModule.mk_eq_mk_of_isIsotopic
        (Canon.FramedLink.isIsotopic_of_support_eq ?_)
      simp only [Canon.FramedLink.support_union, Canon.FramedLink.support_map, K'', image_image,
        image_union, union_assoc]
      congr 1
      refine image_congr fun v _ => ?_
      rw [← tangentMap_comp_at v (hj.mdifferentiableAt (by simp))
          (contMDiff_fromThickening.mdifferentiableAt (by simp)),
        ← tangentMap_comp_at v (hval.mdifferentiableAt (by simp))
          (hi₁.mdifferentiableAt (by simp))]
      congr 2
      funext p
      simp [j]
  have h0 : T x = 0 := hx j hj hji hjo K'' hK''j _ hS.isOpen_compl hK''S
    (disjoint_compl_right.mono_left hjS)
  rw [key] at h0
  revert h0
  generalize hvalo = hv
  revert hv
  rw [Manifold.Orientation.toOther_euclidean]
  exact fun _ h0 => h0

end QuantumRep
