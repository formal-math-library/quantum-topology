import Canon.Other.Proofs.Lemmas.QuantumGroup.SingularGeneration

/-!
# Singular generation at the parameter one

Over a local principal ideal domain of characteristic zero with residue field of characteristic
zero, weight representations at the parameter one are singularly generated.  The statement for
parameters off roots of unity is `Canon.WeightRepresentation.isSingularlyGenerated_of_residue`;
here complete reducibility over the field of fractions is that of the Lie algebra.

## Main results

* `Bridge.HadicWeight.isSingularlyGenerated_one`
-/

noncomputable section

open Canon Canon.WeightRepresentation IsLocalRing

open scoped TensorProduct

namespace Bridge.HadicWeight

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
  (V : WeightRepresentation R (1 : Sˣ))

variable {V} in
/-- The singular vectors of the subrepresentation that the singular vectors generate generate
it. -/
theorem lowerSpan_toRepresentation_eq_top :
    lowerSpan (V.singularSpan Set.univ).toRepresentation.F
      ((V.singularSpan Set.univ).toRepresentation.singularSet Set.univ) = ⊤ := by
  let U := V.singularSpan Set.univ
  let L := U.toRepresentation
  have key : U.toSubmodule ≤
      (lowerSpan L.F (L.singularSet Set.univ)).map U.toSubmodule.subtype := by
    refine lowerSpan_le ?_ ?_
    · rintro y ⟨ν, hν, hy⟩
      obtain ⟨hyw, hyE⟩ := mem_singular.1 hy
      exact ⟨⟨y, mem_lowerSpan_of_mem ⟨ν, hν, hy⟩⟩, mem_lowerSpan_of_mem
        ⟨ν, hν, mem_singular.2 ⟨hyw, fun i => Subtype.ext (hyE i)⟩⟩, rfl⟩
    · rintro i _ ⟨y, hy, rfl⟩
      exact ⟨_, map_mem_lowerSpan i hy, rfl⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, e⟩ := key x.2
  rwa [Subtype.ext e] at hy

/-- **Weight representations at one over a local principal ideal domain of characteristic zero
are singularly generated.** -/
theorem isSingularlyGenerated_one [IsLocalRing S] [CharZero S] [CharZero (ResidueField S)]
    (hD : D.IsFiniteType) : IsSingularlyGenerated V := by
  let K := FractionRing S
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective S K)
  have hK : IsSingularlyGenerated (V.baseChange K) :=
    isSingularlyGenerated_of_retraction _ hD fun W => W.exists_retraction_one hD (map_one _)
  refine ⟨?_, fun μ => V.disjoint_of_baseChange hK μ⟩
  let k := ResidueField S
  let U := V.singularSpan Set.univ
  let L := U.toRepresentation
  have hL : IsSingularlyGenerated (L.baseChange k) :=
    isSingularlyGenerated_of_retraction _ hD fun W => W.exists_retraction_one hD (map_one _)
  let ι := mapBaseChange k U.incl
  -- the reduction of the inclusion of `U` is injective, as it is so on singular vectors
  have hinj : Function.Injective ι.toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hN
    obtain ⟨ν, y, hy, hys, hy0⟩ := (L.baseChange k).exists_mem_singular hD
      (N := LinearMap.ker ι.toLinearMap)
      (fun μ x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [map_weightProj ι.toLinearMap ι.map_mem, hx, map_zero])
      (fun i x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [ι.comm_E, hx, map_zero]) hN
    obtain ⟨z, rfl⟩ := TensorProduct.mk_surjective S L.space k residue_surjective y
    obtain ⟨s, hs, a, ha, hsa⟩ := Submodule.mem_sup.1 (L.weightProj_mem_sup ν
      ((lowerSpan_toRepresentation_eq_top (V := V)).symm ▸ Submodule.mem_top (x := z)))
    have hz : (1 : k) ⊗ₜ[S] z = 1 ⊗ₜ s + 1 ⊗ₜ a := by
      rw [← TensorProduct.tmul_add, hsa, ← L.weightProj_baseChange_tmul k]
      exact ((L.baseChange k).weightProj_self (mem_singular.1 hys).1).symm
    -- the part in the image of the lowerings is singular, hence vanishes
    have ha0 : (1 : k) ⊗ₜ[S] a = 0 := Submodule.disjoint_def.1 (hL.disjoint ν) _
      (eq_sub_of_add_eq' hz.symm ▸ sub_mem hys (L.tmul_mem_singular k hs))
      (L.tmul_mem_lowerImage k ha)
    rw [ha0, add_zero] at hz
    -- the singular vectors of `V` are a direct summand
    obtain ⟨P, hP⟩ := singular_exists_isCompl V ν
    let g : V.space →ₗ[S] L.space := Submodule.inclusion (fun x hx =>
      mem_lowerSpan_of_mem ⟨ν, Set.mem_univ ν, hx⟩ : singular V ν ≤ U.toSubmodule) ∘ₗ
        (singular V ν).projectionOnto P hP
    have hs' : (s : V.space) ∈ singular V ν := mem_singular.2
      ⟨(mem_singular.1 hs).1, fun i => congrArg Subtype.val ((mem_singular.1 hs).2 i)⟩
    have hg : g s.1 = s := by
      have e : (singular V ν).projectionOnto P hP s.1 = ⟨s.1, hs'⟩ :=
        Submodule.projectionOnto_apply_left hP ⟨s.1, hs'⟩
      simp only [g, LinearMap.comp_apply, e]
      rfl
    have h0 : (1 : k) ⊗ₜ[S] (s : V.space) = 0 := by
      have := LinearMap.mem_ker.1 hy
      rwa [TensorProduct.mk_apply, hz] at this
    refine hy0 (hz.trans ?_)
    rw [← hg, ← LinearMap.baseChange_tmul g, h0, map_zero]
  have hfin : Module.finrank k (k ⊗[S] L.space) = Module.finrank k (k ⊗[S] V.space) := by
    rw [Module.finrank_baseChange, Module.finrank_baseChange]
    exact V.finrank_singularSpan hK
  refine IsLocalRing.map_tensorProduct_mk_eq_top.1 (eq_top_iff.2 fun x _ => ?_)
  obtain ⟨y, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj x
  obtain ⟨z, rfl⟩ := TensorProduct.mk_surjective S L.space k residue_surjective y
  exact ⟨z.1, z.2, rfl⟩

end Bridge.HadicWeight

end
