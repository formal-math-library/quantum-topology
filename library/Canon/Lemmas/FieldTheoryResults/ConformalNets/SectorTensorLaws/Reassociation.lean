/-
Moving the brackets in tensor products of three algebras and of three spaces.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Over
import Canon.Lemmas.VonNeumann.SpatialTensor.Assoc

/-!
# Reassociation of tensor products of algebras and spaces

Threefold products bracketed in the two ways are isomorphic by exactly one map that keeps the
three factors, and this map commutes with whatever acts factor by factor. The unitary moving the
brackets of three spaces intertwines two representations that act factor by factor.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isReassociationMap`: existence for algebras.
* `FieldTheoryResults.ConformalNets.IsReassociationMap.natural`: naturality and, with identities,
  uniqueness.
* `FieldTheoryResults.ConformalNets.exists_isReassociationOperator`: the unitary.
* `FieldTheoryResults.ConformalNets.IsReassociationOperator.intertwines`: it intertwines.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section Algebras

variable {M N O T U P P' M₁ N₁ O₁ T₁ U₁ P₁ P₁' : VonNeumannAlgCat.{0}}
  {ι : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}
  {π : NormalStarAlgHom P.alg (spatialTensor T.alg O.alg)}
  {κ : NormalStarAlgHom U.alg (spatialTensor N.alg O.alg)}
  {π' : NormalStarAlgHom P'.alg (spatialTensor M.alg U.alg)}
  {ι₁ : NormalStarAlgHom T₁.alg (spatialTensor M₁.alg N₁.alg)}
  {π₁ : NormalStarAlgHom P₁.alg (spatialTensor T₁.alg O₁.alg)}
  {κ₁ : NormalStarAlgHom U₁.alg (spatialTensor N₁.alg O₁.alg)}
  {π₁' : NormalStarAlgHom P₁'.alg (spatialTensor M₁.alg U₁.alg)}

/-- **Threefold products bracketed in the two ways are isomorphic**, keeping the three factors. -/
theorem exists_isReassociationMap (hι : Function.Bijective ι.toStarAlgHom)
    (hπ : Function.Bijective π.toStarAlgHom) (hκ : Function.Bijective κ.toStarAlgHom)
    (hπ' : Function.Bijective π'.toStarAlgHom) :
    ∃ Φ : NormalStarAlgHom P.alg P'.alg,
      Function.Bijective Φ.toStarAlgHom ∧ IsReassociationMap ι π κ π' Φ := by
  obtain ⟨j, hj, hj'⟩ := π'.exists_inverse hπ'
  have hforth : ∀ w, π' (j w) = w := fun w => congrArg (fun f => f w) hj'
  obtain ⟨e, he, hl, hm, hr⟩ := exists_reassociate ι hι κ hκ π hπ
  exact ⟨j.comp e, (Function.bijective_iff_has_inverse.2
      ⟨π', fun w => hforth w, fun w => congrArg (fun f => f w) hj⟩).comp he,
    fun x a p ha hp => (hforth _).trans (hl x a p ha hp),
    fun y a p b ha hp hb => (hforth _).trans (hm y a p b ha hp hb),
    fun z p b hp hb => (hforth _).trans (hr z p b hp hb), hι, hπ, hκ, hπ'⟩

/-- **Reassociations commute with maps that act factor by factor.** -/
theorem IsReassociationMap.natural {p : Prop} (hι₁ : Function.Bijective ι₁.toStarAlgHom)
    (hπ₁ : Function.Bijective π₁.toStarAlgHom) (hκ₁ : Function.Bijective κ₁.toStarAlgHom)
    (hπ' : Function.Bijective π'.toStarAlgHom) {μ : M₁.Elements → M.Elements}
    {ν : N₁.Elements → N.Elements} {ω : O₁.Elements → O.Elements}
    {l : T₁.Elements → T.Elements} {n : U₁.Elements → U.Elements}
    {m : P₁.Elements →ₗ[ℂ] P.Elements} {m' : P₁'.Elements →ₗ[ℂ] P'.Elements}
    (hm : IsOrientedHom p m) (hm' : IsOrientedHom p m')
    (hl : (∀ z x, ι₁ z = leftFactor _ x → ι (l z) = leftFactor _ (μ x)) ∧
      ∀ z y, ι₁ z = rightFactor _ y → ι (l z) = rightFactor _ (ν y))
    (hn : (∀ z y, κ₁ z = leftFactor _ y → κ (n z) = leftFactor _ (ν y)) ∧
      ∀ z w, κ₁ z = rightFactor _ w → κ (n z) = rightFactor _ (ω w))
    (hμ : (∀ z a, π₁ z = leftFactor _ a → π (m z) = leftFactor _ (l a)) ∧
      ∀ z w, π₁ z = rightFactor _ w → π (m z) = rightFactor _ (ω w))
    (hμ' : (∀ z x, π₁' z = leftFactor _ x → π' (m' z) = leftFactor _ (μ x)) ∧
      ∀ z b, π₁' z = rightFactor _ b → π' (m' z) = rightFactor _ (n b))
    {Φ : NormalStarAlgHom P.alg P'.alg} {Φ₁ : NormalStarAlgHom P₁.alg P₁'.alg}
    (hΦ : IsReassociationMap ι π κ π' Φ) (hΦ₁ : IsReassociationMap ι₁ π₁ κ₁ π₁' Φ₁)
    (z : P₁.Elements) : Φ (m z) = m' (Φ₁ z) := by
  obtain ⟨j, hj, hj'⟩ := π₁.exists_inverse hπ₁
  have hforth : ∀ w, π₁ (j w) = w := fun w => congrArg (fun f => f w) hj'
  let i : NormalStarAlgHom T₁.alg P₁.alg := j.comp (leftFactorHom T₁.alg O₁.alg)
  have hi : ∀ a, π₁ (i a) = leftFactor _ a := fun a => hforth _
  have hL := (IsOrientedHom.of_hom (M := P) (N := P') Φ).comp hm
    ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩
  have hR := hm'.comp (IsOrientedHom.of_hom (M := P₁) (N := P₁') Φ₁)
    ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩
  have hiff : p ↔ (p ↔ True) := ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩
  have hleft := (hL.comp (IsOrientedHom.of_hom (M := T₁) (N := P₁) i) hiff).ext_of_tensor
    (hR.comp (IsOrientedHom.of_hom (M := T₁) (N := P₁) i) hiff) ι₁ hι₁
    (fun a x ha => hπ'.1 <| (hΦ.1 _ _ _ (hl.1 a x ha) (hμ.1 _ a (hi a))).trans
      (hμ'.1 _ _ (hΦ₁.1 x a _ ha (hi a))).symm)
    fun a y ha => hπ'.1 <| by
      obtain ⟨b, hb⟩ := hκ₁.2 (leftFactor _ y)
      exact (hΦ.2 _ _ _ _ (hl.2 a y ha) (hμ.1 _ a (hi a)) (hn.1 b y hb)).trans
        (hμ'.2 _ _ (hΦ₁.2 y a _ b ha (hi a) hb)).symm
  refine LinearMap.congr_fun (hL.ext_of_tensor hR π₁ hπ₁ (fun z a hz => ?_)
    fun z w hz => hπ'.1 ?_) z
  · rw [show z = i a from hπ₁.1 (hz.trans (hi a).symm)]
    exact LinearMap.congr_fun hleft a
  · obtain ⟨b, hb⟩ := hκ₁.2 (rightFactor _ w)
    exact (hΦ.3 _ _ _ (hμ.2 z w hz) (hn.2 b w hb)).trans
      (hμ'.2 _ _ (hΦ₁.3 w z b hz hb)).symm

/-- The reassociation is unique. -/
theorem IsReassociationMap.hom_eq (hι : Function.Bijective ι.toStarAlgHom)
    (hπ : Function.Bijective π.toStarAlgHom) (hκ : Function.Bijective κ.toStarAlgHom)
    (hπ' : Function.Bijective π'.toStarAlgHom) {Φ Ψ : NormalStarAlgHom P.alg P'.alg}
    (hΦ : IsReassociationMap ι π κ π' Φ) (hΨ : IsReassociationMap ι π κ π' Ψ) : Φ = Ψ :=
  NormalStarAlgHom.ext fun z => hΦ.natural hι hπ hκ hπ' (μ := id) (ν := id) (ω := id) (l := id)
    (n := id) (IsOrientedHom.of_hom (M := P) (N := P) (NormalStarAlgHom.id P.alg))
    (IsOrientedHom.of_hom (M := P') (N := P') (NormalStarAlgHom.id P'.alg))
    ⟨fun _ _ h => h, fun _ _ h => h⟩ ⟨fun _ _ h => h, fun _ _ h => h⟩
    ⟨fun _ _ h => h, fun _ _ h => h⟩ ⟨fun _ _ h => h, fun _ _ h => h⟩ hΨ z

end Algebras

section Operators

variable {H K E L G X Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace L] [CompleteSpace G] in
/-- Two unitaries have a tensor product that is a unitary. -/
theorem exists_tensorUnitary (u : H ≃ₗᵢ[ℂ] K) (w : L ≃ₗᵢ[ℂ] G) :
    ∃ m : HilbertTensor H L ≃ₗᵢ[ℂ] HilbertTensor K G,
      ∀ x y, m (tensorVector x y) = tensorVector (u x) (w y) :=
  HilbertTensor.exists_isometryEquiv
    (LinearMap.mk₂ ℂ (fun x y => tensorVector (u x) (w y))
      (fun x x' y => by rw [map_add, add_tensorVector])
      (fun c x y => by rw [map_smul, smul_tensorVector])
      (fun x y y' => by rw [map_add, tensorVector_add])
      (fun c x y => by rw [map_smul, tensorVector_smul]))
    (fun x x' y y' => by
      show inner ℂ (tensorVector (u x) (w y)) (tensorVector (u x') (w y')) = _
      rw [inner_tensorVector, u.inner_map_map, w.inner_map_map])
    (HilbertTensor.dense_span.mono (Submodule.span_mono (by
      rintro _ ⟨p, rfl⟩
      refine ⟨(u.symm p.1, w.symm p.2), ?_⟩
      show tensorVector (u (u.symm p.1)) (w (w.symm p.2)) = _
      rw [u.apply_symm_apply, w.apply_symm_apply])))

variable {u : L ≃ₗᵢ[ℂ] HilbertTensor H K} {v : X ≃ₗᵢ[ℂ] HilbertTensor L E}
  {u' : G ≃ₗᵢ[ℂ] HilbertTensor K E} {v' : Y ≃ₗᵢ[ℂ] HilbertTensor H G}

omit [CompleteSpace L] [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace E] in
/-- **The unitary that moves the brackets**, between spaces identified with tensor products. -/
theorem exists_isReassociationOperator :
    ∃ c : X ≃ₗᵢ[ℂ] Y,
      IsReassociationOperator u v u' v' c.toLinearIsometry.toContinuousLinearMap := by
  obtain ⟨e, he⟩ := HilbertTensor.exists_assoc H K E
  obtain ⟨m, hm⟩ := exists_tensorUnitary u (LinearIsometryEquiv.refl ℂ E)
  obtain ⟨n, hn⟩ := exists_tensorUnitary (LinearIsometryEquiv.refl ℂ H) u'.symm
  refine ⟨((v.trans (m.trans (e.trans n))).trans v'.symm), fun ξ η ζ => ?_⟩
  show v' (v'.symm (n (e (m (v (v.symm (tensorVector (u.symm (tensorVector ξ η)) ζ))))))) = _
  rw [v'.apply_symm_apply, v.apply_symm_apply, hm, u.apply_symm_apply]
  exact (congrArg n (he ξ η ζ)).trans (hn _ _)

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace E] [CompleteSpace L] [CompleteSpace G]
  [CompleteSpace X] [CompleteSpace Y] in
/-- A map out of a threefold product is fixed by its values on products of three vectors. -/
theorem ext_threefold {S S' : X →L[ℂ] Y}
    (h : ∀ ξ η ζ, S (v.symm (tensorVector (u.symm (tensorVector ξ η)) ζ)) =
      S' (v.symm (tensorVector (u.symm (tensorVector ξ η)) ζ))) : S = S' := by
  have key : S ∘L v.symm.toLinearIsometry.toContinuousLinearMap =
      S' ∘L v.symm.toLinearIsometry.toContinuousLinearMap := by
    refine HilbertTensor.ext fun l ζ => ?_
    let ι : L →L[ℂ] HilbertTensor L E := (tensorCLM (H := L) (K := E)).flip ζ
    have h' : (S ∘L v.symm.toLinearIsometry.toContinuousLinearMap) ∘L ι ∘L
        u.symm.toLinearIsometry.toContinuousLinearMap =
        (S' ∘L v.symm.toLinearIsometry.toContinuousLinearMap) ∘L ι ∘L
        u.symm.toLinearIsometry.toContinuousLinearMap := HilbertTensor.ext fun ξ η => h ξ η ζ
    have h'' := DFunLike.congr_fun h' (u l)
    change S (v.symm (ι (u.symm (u l)))) = S' (v.symm (ι (u.symm (u l)))) at h''
    rwa [u.symm_apply_apply] at h''
  refine ContinuousLinearMap.ext fun x => ?_
  have h' := DFunLike.congr_fun key (v x)
  change S (v.symm (v x)) = S' (v.symm (v x)) at h'
  rwa [v.symm_apply_apply] at h'

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace E] [CompleteSpace L] [CompleteSpace G] in
/-- **The unitary moving the brackets intertwines** two representations of threefold products of
algebras that act factor by factor. -/
theorem IsReassociationOperator.intertwines {M N O T U P P' : VonNeumannAlgCat.{0}}
    {ι : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}
    {π : NormalStarAlgHom P.alg (spatialTensor T.alg O.alg)}
    {κ : NormalStarAlgHom U.alg (spatialTensor N.alg O.alg)}
    {π' : NormalStarAlgHom P'.alg (spatialTensor M.alg U.alg)}
    (hι : Function.Bijective ι.toStarAlgHom) (hπ : Function.Bijective π.toStarAlgHom)
    (hκ : Function.Bijective κ.toStarAlgHom) {Φ : NormalStarAlgHom P.alg P'.alg}
    (hΦ : IsReassociationMap ι π κ π' Φ) {r : M.alg.toStarSubalgebra → (H →L[ℂ] H)}
    {s : N.alg.toStarSubalgebra → (K →L[ℂ] K)} {t : O.alg.toStarSubalgebra → (E →L[ℂ] E)}
    {fT : T.alg.toStarSubalgebra → (L →L[ℂ] L)} {fU : U.alg.toStarSubalgebra → (G →L[ℂ] G)}
    (f : P.alg.toStarSubalgebra →⋆ₐ[ℂ] (X →L[ℂ] X)) (hf : IsNormalMap fun z => f z)
    (g : P'.alg.toStarSubalgebra →⋆ₐ[ℂ] (Y →L[ℂ] Y)) (hg : IsNormalMap fun z => g z)
    {c : X →L[ℂ] Y} (hc : IsReassociationOperator u v u' v' c)
    (hu : ∀ a w, (∀ x, ι a = leftFactor _ x → u (fT a w) = leftAmp (r x) (u w)) ∧
      ∀ y, ι a = rightFactor _ y → u (fT a w) = rightAmp (s y) (u w))
    (hv : ∀ z w, (∀ a, π z = leftFactor _ a → v (f z w) = leftAmp (fT a) (v w)) ∧
      ∀ o, π z = rightFactor _ o → v (f z w) = rightAmp (t o) (v w))
    (hu' : ∀ b w, (∀ y, κ b = leftFactor _ y → u' (fU b w) = leftAmp (s y) (u' w)) ∧
      ∀ o, κ b = rightFactor _ o → u' (fU b w) = rightAmp (t o) (u' w))
    (hv' : ∀ z w, (∀ x, π' z = leftFactor _ x → v' (g z w) = leftAmp (r x) (v' w)) ∧
      ∀ b, π' z = rightFactor _ b → v' (g z w) = rightAmp (fU b) (v' w))
    (z : P.alg.toStarSubalgebra) : c ∘L f z = g (Φ z) ∘L c := by
  obtain ⟨j, hj, hj'⟩ := π.exists_inverse hπ
  let i : NormalStarAlgHom T.alg P.alg := j.comp (leftFactorHom T.alg O.alg)
  have hi : ∀ a, π (i a) = leftFactor _ a := fun a => congrArg (fun f => f (leftFactor O.alg a)) hj'
  have hL : ∀ a, c ∘L f (i a) = g (Φ (i a)) ∘L c :=
    comp_eq_comp_of_factors ι hι (f.comp i.toStarAlgHom) (hf.comp i)
      (g.comp (Φ.comp i).toStarAlgHom) (hg.comp (Φ.comp i)) c
      (fun a x ha => ext_threefold (u := u) (v := v) fun ξ η ζ => v'.injective <| by
        show v' (c (f (i a) _)) = v' (g (Φ (i a)) (c _))
        rw [show f (i a) (v.symm (tensorVector (u.symm (tensorVector ξ η)) ζ)) =
            v.symm (tensorVector (u.symm (tensorVector (r x ξ) η)) ζ) from v.injective (by
          rw [(hv _ _).1 a (hi a), v.apply_symm_apply, v.apply_symm_apply, leftAmp_tensorVector,
            show fT a (u.symm (tensorVector ξ η)) = u.symm (tensorVector (r x ξ) η) from
              u.injective (by rw [(hu _ _).1 x ha, u.apply_symm_apply, u.apply_symm_apply,
                leftAmp_tensorVector])]), hc, (hv' _ _).1 x (hΦ.1 x a _ ha (hi a)), hc,
          leftAmp_tensorVector])
      fun a y ha => ext_threefold (u := u) (v := v) fun ξ η ζ => v'.injective <| by
        obtain ⟨b, hb⟩ := hκ.2 (leftFactor _ y)
        show v' (c (f (i a) _)) = v' (g (Φ (i a)) (c _))
        rw [show f (i a) (v.symm (tensorVector (u.symm (tensorVector ξ η)) ζ)) =
            v.symm (tensorVector (u.symm (tensorVector ξ (s y η))) ζ) from v.injective (by
          rw [(hv _ _).1 a (hi a), v.apply_symm_apply, v.apply_symm_apply, leftAmp_tensorVector,
            show fT a (u.symm (tensorVector ξ η)) = u.symm (tensorVector ξ (s y η)) from
              u.injective (by rw [(hu _ _).2 y ha, u.apply_symm_apply, u.apply_symm_apply,
                rightAmp_tensorVector])]), hc, (hv' _ _).2 b (hΦ.2 y a _ b ha (hi a) hb), hc,
          rightAmp_tensorVector]
        exact congrArg (tensorVector ξ) (u'.injective (by
          rw [(hu' _ _).1 y hb, u'.apply_symm_apply, u'.apply_symm_apply,
            leftAmp_tensorVector])).symm
  refine comp_eq_comp_of_factors π hπ f hf (g.comp Φ.toStarAlgHom) (hg.comp Φ) c
    (fun z a hz => ?_) (fun z o hz => ?_) z
  · rw [show z = i a from hπ.1 (hz.trans (hi a).symm)]
    exact hL a
  · obtain ⟨b, hb⟩ := hκ.2 (rightFactor _ o)
    refine ext_threefold (u := u) (v := v) fun ξ η ζ => v'.injective ?_
    show v' (c (f z _)) = v' (g (Φ z) (c _))
    rw [show f z (v.symm (tensorVector (u.symm (tensorVector ξ η)) ζ)) =
        v.symm (tensorVector (u.symm (tensorVector ξ η)) (t o ζ)) from v.injective (by
      rw [(hv _ _).2 o hz, v.apply_symm_apply, v.apply_symm_apply, rightAmp_tensorVector]),
      hc, (hv' _ _).2 b (hΦ.3 o z b hz hb), hc, rightAmp_tensorVector]
    exact congrArg (tensorVector ξ) (u'.injective (by
      rw [(hu' _ _).2 o hb, u'.apply_symm_apply, u'.apply_symm_apply,
        rightAmp_tensorVector])).symm

end Operators

end FieldTheoryResults.ConformalNets
