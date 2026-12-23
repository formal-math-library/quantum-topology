/-
Parabolic subgroups and isomorphisms of groups.
-/
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.LanglandsSatake.ReductiveIso

/-!
# Parabolic subgroups and isomorphisms of groups

An isomorphism of affine groups carries parabolic subgroups to parabolic subgroups.

## Main results

* `HopfAlgebra.IsParabolic.comp_bialgEquiv`
-/

universe u

open WithConv LanglandsSatake

namespace HopfAlgebra

open IsOppositeBorelPair

variable {k : Type u} [Field k] {A B H : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] [CommRing H] [HopfAlgebra k H]

/-- A smooth connected subgroup stays one along an isomorphism of groups. -/
theorem IsOppositeBorelPair.IsSmoothConnected.comap (e : A ≃ₐc[k] B) {J : Ideal B}
    (hJ : IsSmoothConnected k J) : IsSmoothConnected k (J.comap (e.toAlgEquiv : A →ₐ[k] B)) := by
  obtain ⟨h₁, h₂, h₃⟩ := hJ
  let q : (A ⧸ J.comap (e.toAlgEquiv : A →ₐ[k] B)) ≃ₐ[k] B ⧸ J :=
    Ideal.quotientEquivAlg _ J e.toAlgEquiv
      (Ideal.map_comap_of_surjective _ e.toAlgEquiv.surjective J).symm
  exact ⟨isHopfIdeal_comap e h₁, Algebra.Smooth.of_equiv q.symm,
    (PrimeSpectrum.homeomorphOfRingEquiv q.toRingEquiv).connectedSpace_iff.2 h₃⟩

/-- The points of a subgroup stay solvable along an isomorphism of groups. -/
theorem isSolvable_pointsOn_comap (e : A ≃ₐc[k] B) {J : Ideal B}
    (hJ : Group.IsSolvable (pointsOn k J)) :
    Group.IsSolvable (pointsOn k (J.comap (e.toAlgEquiv : A →ₐ[k] B))) := by
  let T : WithConv (A →ₐ[k] k) →* WithConv (B →ₐ[k] k) :=
    { toFun g := toConv (g.ofConv.comp (e.symm.toAlgEquiv : B →ₐ[k] A))
      map_one' := WithConv.ofConv_injective (comp_one e)
      map_mul' := comp_mul e }
  have hT : Function.Injective (Units.map T) := Units.map_injective fun g h hgh =>
    WithConv.ofConv_injective ((AlgHom.cancel_right e.symm.toAlgEquiv.surjective).1
      (WithConv.toConv_injective hgh))
  have hle : pointsOn k (J.comap (e.toAlgEquiv : A →ₐ[k] B)) ≤
      (pointsOn k J).comap (Units.map T) := by
    refine (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure fun a ha => hg _ ?_
    change e.toAlgEquiv (e.toAlgEquiv.symm a) ∈ J
    rwa [AlgEquiv.apply_symm_apply]
  let f : pointsOn k (J.comap (e.toAlgEquiv : A →ₐ[k] B)) →* pointsOn k J :=
    ((Units.map T).comp (Subgroup.subtype _)).codRestrict _ fun g => hle g.2
  exact Group.isSolvable_of_isSolvable_injective (f := f) fun g h hgh =>
    Subtype.ext (hT (congrArg Subtype.val hgh))

/-- **A parabolic subgroup stays parabolic along an isomorphism of groups.** -/
theorem IsParabolic.comp_bialgEquiv [IsAlgClosed k] {π : B →ₐc[k] H} (hπ : IsParabolic π)
    (e : A ≃ₐc[k] B) : IsParabolic (π.comp (e : A →ₐc[k] B)) := by
  obtain ⟨hs, J, ⟨⟨h₁, h₂⟩, hJ⟩, hle⟩ := hπ
  refine ⟨hs.comp e.surjective, J.comap (e.toAlgEquiv : A →ₐ[k] B),
    ⟨⟨h₁.comap e, isSolvable_pointsOn_comap e h₂⟩, fun I ⟨hI₁, hI₂⟩ hI a ha => ?_⟩,
    fun a ha => hle ha⟩
  have h : e a ∈ I.comap (e.symm.toAlgEquiv : B →ₐ[k] A) :=
    hJ ⟨hI₁.comap e.symm, isSolvable_pointsOn_comap e.symm hI₂⟩ (fun b hb => ?_) ha
  · exact (e.toAlgEquiv.symm_apply_apply a) ▸ h
  · have := hI hb
    exact (e.toAlgEquiv.apply_symm_apply b) ▸ this

end HopfAlgebra
