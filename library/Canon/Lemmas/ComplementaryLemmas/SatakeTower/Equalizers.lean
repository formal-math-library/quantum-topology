import Canon.Lemmas.ComplementaryLemmas.SatakeTower.ComoduleTransfer
import Canon.Lemmas.ComplementaryLemmas.SatakeTower.Diagonalizable
import Canon.Lemmas.ComplementaryLemmas.SatakeTower.TrivialGroup

/-!
# Representations of a diagonalizable group: split equalizers and coequalizers

Two maps of comodules over a diagonalizable group, on finitely generated projective modules, have an
equalizer if the equalizer of the underlying maps of modules is a direct summand, and likewise for
coequalizers.
-/

open CategoryTheory HopfAlgebra Limits TensorProduct

noncomputable section

namespace ComplementaryLemmas.SatakeTower

variable {Λ : Type} [CommRing Λ] {H : Type} [CommRing H] [HopfAlgebra Λ H] {W : Type} [Group W]
  {ι : Type*} {b : Module.Basis ι Λ H} (hb : ∀ i, IsGroupLikeElem Λ (b i))

variable (b) in
/-- The coaction with given parts of weight `i ∈ S`. -/
def coactOfWeights {E : Rep.{0} Λ W} (q : ι → (E ⟶ E)) (S : Finset ι) : E →ₗ[Λ] E ⊗[Λ] H :=
  ∑ i ∈ S, (TensorProduct.mk Λ E H).flip (b i) ∘ₗ (q i).hom.toLinearMap

/-- The coaction with parts `q i` sends `v` to the sum of the elements `q i v ⊗ b i`. -/
theorem coactOfWeights_apply {E : Rep.{0} Λ W} (q : ι → (E ⟶ E)) (S : Finset ι) (v : E) :
    coactOfWeights b q S v = ∑ i ∈ S, (q i).hom v ⊗ₜ b i := by
  rw [coactOfWeights, LinearMap.sum_apply]
  rfl

/-- The coaction with given parts commutes with the action of `W`. -/
theorem coactOfWeights_ρ {E : Rep.{0} Λ W} (q : ι → (E ⟶ E)) (S : Finset ι) (w : W) :
    coactOfWeights b q S ∘ₗ E.ρ w =
      TensorProduct.map (E.ρ w) ((1 : W →* (H ≃ₐ[Λ] H)) w).toLinearMap ∘ₗ coactOfWeights b q S := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coactOfWeights_apply, coactOfWeights_apply,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.map_tmul, Rep.hom_comm_apply]
  rfl

section Sub

variable (M : Comod Λ H W) {E : Rep.{0} Λ W} {S : Finset ι}
  (hS : ∑ k ∈ S, weightHom b M k = 𝟙 M.V) {q : ι → (E ⟶ E)}

include hb hS in
/-- The coaction is the sum of the weight parts. -/
theorem coact_eq_sum (v : M.V) :
    M.comodule.coact v = ∑ k ∈ S, weightPart b M.comodule k v ⊗ₜ b k := by
  have h : ∑ k ∈ S, weightPart b M.comodule k v = v :=
    (rep_sum_apply S _ v).symm.trans (congrArg (fun t => t.hom v) hS)
  conv_lhs => rw [← h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => coact_weightPart hb M.comodule k v

include hb hS in
/-- A map to a comodule that is compatible with the weight parts is compatible with the
coactions. -/
theorem coact_comp_of_weights {i : E ⟶ M.V} (hq : ∀ k, q k ≫ i = i ≫ weightHom b M k) :
    M.comodule.coact ∘ₗ i.hom.toLinearMap =
      i.hom.toLinearMap.rTensor H ∘ₗ coactOfWeights b q S := by
  refine LinearMap.ext fun v => ?_
  refine (coact_eq_sum hb M hS (i.hom v)).trans ?_
  rw [LinearMap.comp_apply, coactOfWeights_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (· ⊗ₜ b k) (congrArg (fun t => t.hom v) (hq k)).symm

include hb hS in
/-- A map from a comodule that is compatible with the weight parts is compatible with the
coactions. -/
theorem comp_coact_of_weights {π : M.V ⟶ E} (hq : ∀ k, π ≫ q k = weightHom b M k ≫ π) :
    coactOfWeights b q S ∘ₗ π.hom.toLinearMap =
      π.hom.toLinearMap.rTensor H ∘ₗ M.comodule.coact := by
  refine LinearMap.ext fun v => ?_
  refine Eq.trans ?_ (congrArg (π.hom.toLinearMap.rTensor H) (coact_eq_sum hb M hS v)).symm
  rw [LinearMap.comp_apply, coactOfWeights_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (· ⊗ₜ b k) (congrArg (fun t => t.hom v) (hq k))

end Sub

section Exact

variable [TopologicalSpace Λ] [IsTopologicalRing Λ] [TopologicalSpace W]
  {A B : ContinuousComodule Λ W (1 : W →* (H ≃ₐ[Λ] H))} {f g : A ⟶ B} {E : Rep.{0} Λ W}
include hb

/-- Two maps of comodules have an equalizer if that of the underlying maps of representations is a
direct summand. -/
theorem hasEqualizer_of_isSplitMono {i : E ⟶ A.obj.V} (h : i ≫ f.hom.1 = i ≫ g.hom.1)
    (hi : IsLimit (Fork.ofι i h)) {r : A.obj.V ⟶ E} (hir : i ≫ r = 𝟙 E) : HasEqualizer f g := by
  have : Module.Finite Λ A.obj.V := A.property.1
  obtain ⟨S, -, hS⟩ := exists_finset_weightHom hb A.obj
  have hk (k : ι) : (i ≫ weightHom b A.obj k) ≫ f.hom.1 = (i ≫ weightHom b A.obj k) ≫ g.hom.1 := by
    rw [Category.assoc, Category.assoc, ← weightHom_comp, ← weightHom_comp, reassoc_of% h]
  have hq (k : ι) : Fork.IsLimit.lift hi _ (hk k) ≫ i = i ≫ weightHom b A.obj k :=
    Fork.IsLimit.lift_ι' hi _ _
  have hα := coact_comp_of_weights hb A.obj hS hq
  have hr : r.hom.toLinearMap ∘ₗ i.hom.toLinearMap = LinearMap.id :=
    LinearMap.ext fun v => congrArg (fun t => t.hom v) hir
  let E' : ContinuousComodule Λ W (1 : W →* (H ≃ₐ[Λ] H)) :=
    ⟨{ V := E
       comodule := comoduleOfRetract A.obj.comodule hα hr
       equivariant := coactOfWeights_ρ _ S },
      mem_continuousObjects_of_retract i r hir A.property⟩
  let i' : E' ⟶ A := ObjectProperty.homMk ⟨i, hα⟩
  have hi' : i' ≫ f = i' ≫ g := ObjectProperty.hom_ext _ (Subtype.ext h)
  refine ⟨⟨Fork.ofι i' hi', Fork.IsLimit.mk' _ fun s => ?_⟩⟩
  have hs : s.ι.hom.1 ≫ f.hom.1 = s.ι.hom.1 ≫ g.hom.1 :=
    congrArg (fun t => t.hom.1) s.condition
  have ht := Fork.IsLimit.lift_ι' hi _ hs
  refine ⟨ObjectProperty.homMk ⟨Fork.IsLimit.lift hi _ hs, ?_⟩,
    ObjectProperty.hom_ext _ (Subtype.ext ht), fun {m} hm =>
      ObjectProperty.hom_ext _ (Subtype.ext (Fork.IsLimit.hom_ext hi ?_))⟩
  · exact coact_comp_of_retract hr hα (congrArg (fun t => t.hom.toLinearMap) ht) s.ι.hom.2
  · exact (congrArg (fun t => t.hom.1) hm).trans ht.symm

/-- Two maps of comodules have a coequalizer if that of the underlying maps of representations is a
direct summand. -/
theorem hasCoequalizer_of_isSplitEpi {π : B.obj.V ⟶ E} (h : f.hom.1 ≫ π = g.hom.1 ≫ π)
    (hπ : IsColimit (Cofork.ofπ π h)) {r : E ⟶ B.obj.V} (hr : r ≫ π = 𝟙 E) :
    HasCoequalizer f g := by
  have : Module.Finite Λ B.obj.V := B.property.1
  obtain ⟨S, -, hS⟩ := exists_finset_weightHom hb B.obj
  have hk (k : ι) : f.hom.1 ≫ weightHom b B.obj k ≫ π = g.hom.1 ≫ weightHom b B.obj k ≫ π := by
    rw [← Category.assoc, ← Category.assoc, weightHom_comp, weightHom_comp, Category.assoc,
      Category.assoc, h]
  have hq (k : ι) : π ≫ Cofork.IsColimit.desc hπ _ (hk k) = weightHom b B.obj k ≫ π :=
    Cofork.IsColimit.π_desc' hπ _ _
  have hα := comp_coact_of_weights hb B.obj hS hq
  have hs : Function.Surjective π.hom.toLinearMap := fun v =>
    ⟨r.hom v, congrArg (fun t => t.hom v) hr⟩
  let E' : ContinuousComodule Λ W (1 : W →* (H ≃ₐ[Λ] H)) :=
    ⟨{ V := E
       comodule := comoduleOfSurjective B.obj.comodule hα hs
       equivariant := coactOfWeights_ρ _ S },
      mem_continuousObjects_of_retract r π hr B.property⟩
  let π' : B ⟶ E' := ObjectProperty.homMk ⟨π, hα⟩
  have hπ' : f ≫ π' = g ≫ π' := ObjectProperty.hom_ext _ (Subtype.ext h)
  refine ⟨⟨Cofork.ofπ π' hπ', Cofork.IsColimit.mk' _ fun s => ?_⟩⟩
  have hs' : f.hom.1 ≫ s.π.hom.1 = g.hom.1 ≫ s.π.hom.1 :=
    congrArg (fun t => t.hom.1) s.condition
  have ht := Cofork.IsColimit.π_desc' hπ _ hs'
  refine ⟨ObjectProperty.homMk ⟨Cofork.IsColimit.desc hπ _ hs', ?_⟩,
    ObjectProperty.hom_ext _ (Subtype.ext ht), fun {m} hm =>
      ObjectProperty.hom_ext _ (Subtype.ext (Cofork.IsColimit.hom_ext hπ ?_))⟩
  · exact coact_comp_of_surjective hs hα (congrArg (fun t => t.hom.toLinearMap) ht) s.π.hom.2
  · exact (congrArg (fun t => t.hom.1) hm).trans ht.symm

end Exact

end ComplementaryLemmas.SatakeTower
