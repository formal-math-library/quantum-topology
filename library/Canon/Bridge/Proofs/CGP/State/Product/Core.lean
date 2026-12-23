/-
The product of the pants of this library and that of the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Cylinder.Decorations
import Canon.Bridge.Proofs.CGP.State.Product.UnionState
import Canon.CGP.GradedStateSpace
import Canon.Lemmas.CGP.Pants.Existence
import Canon.Lemmas.CGP.Union.Exists

/-!
# The product of the pants in the two parts of the library

Under a monoidal translation, with cobordisms from the images of the spheres `Ŝ_k` to the grading
spheres, the disjoint union map followed by the reordering and the pants is the product of the
other part of the library times the scalar by which the images of the pants act.

## Main results

* `CGP.IsMonoidalTranslation.exists_isPantsProduct`.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Canon.DecoratedCobordism (IsComposite isDiffeomorphic_refl isComposite_identityCylinder
  isComposite_identityCylinder_left isDisjointUnion_disjointSum ActsAs)
open Canon.DecoratedSurface (Relabelling gradingSphere)

namespace CGP.IsMonoidalTranslation

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther} {P : Canon.StatePairing r}
  (hF : IsMonoidalTranslation F) (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r)
  (J : ∀ k : ℤ, Canon.DecoratedCobordism (sphere r k).toOther (gradingSphere r (-k)))

/-- A vector of `V(S ⊔ Ŝ_k)` in the other part of the library: its class there, read in the union and carried
by the cobordism of the sphere. -/
def spherePart (S : DecoratedSurface r) (k : ℤ) :
    StateSpace r (S.sum (sphere r k)) →ₗ[ℂ]
      Canon.decoratedStateSpace P (S.toOther.disjointUnion (gradingSphere r (-k))) :=
  hP.inducedMap hr (S.toOther.identityCylinder.disjointSum (J k)) ∘ₗ
    hP.relabelSpace hr (S.toOtherSum (sphere r k)) ∘ₗ
      (hF.toIsTranslation.equiv hP hr (S.sum (sphere r k))).toLinearMap

variable {S T : DecoratedSurface r} {k l j : ℤ} {c : ℂ}
  (hcyl : ∀ {A B : DecoratedSurface r} (M : DecoratedCobordism A B)
    (φ : A.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B.surface.carrier), M.IsMappingCylinder φ →
      ∀ L : Relabelling A.toOther B.toOther, L.toDiffeomorph = φ →
        (F M).IsDiffeomorphic (A.toOther.identityCylinder.relabel L))
  (hJ : ∀ B : Canon.DecoratedSurface r,
    Function.Injective (hP.inducedMap hr (B.identityCylinder.disjointSum (J j))))
  (hpants : ∀ (h : j = k + l) (p : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)),
    p.IsPants k l j h → ∀ Q : Canon.DecoratedCobordism
        ((gradingSphere r (-k)).disjointUnion (gradingSphere r (-l))) (gradingSphere r (-j)),
      Q.IsPants (-k) (-l) → ∀ K L,
        IsComposite ((F p).relabelIn ((sphere r k).toOtherSum (sphere r l)).symm) (J j) K →
          IsComposite ((J k).disjointSum (J l)) Q L → ActsAs P c K L)

include hF hP hr hcyl hJ hpants in
/-- **The product of the pants.**  The map `P^⊔_{(k,l)}` exists, and it is `c` times the product
of the other part of the library in the degrees `k` and `l`, read in the union of the two surfaces. -/
theorem exists_isPantsProduct (h : j = k + l)
    {Pt : Canon.gradedStateSpace P S.toOther ⊗[ℂ] Canon.gradedStateSpace P T.toOther →ₗ[ℂ]
      Canon.gradedStateSpace P (S.toOther.disjointUnion T.toOther)}
    (hPt : Canon.SendsToProducts P S.toOther T.toOther Pt) :
    ∃ p, IsPantsProduct S T k l j h p ∧ ∀ x y,
      DirectSum.lof ℂ ℤ (fun m ↦ Canon.decoratedStateSpace P
          ((S.toOther.disjointUnion T.toOther).disjointUnion (gradingSphere r (-m)))) j
        (hP.relabelSpace hr ((S.toOtherSum T).sum (Relabelling.refl (gradingSphere r (-j))))
          (hF.spherePart hP hr J (S.sum T) j (p x y))) =
        c • Pt (DirectSum.lof ℂ ℤ _ k (hF.spherePart hP hr J S k x) ⊗ₜ[ℂ]
          DirectSum.lof ℂ ℤ _ l (hF.spherePart hP hr J T l y)) := by
  subst h
  have hT := hF.toIsTranslation
  have he : ∀ (U E : DecoratedSurface r) [IsEmpty E.surface.carrier]
      (M : DecoratedCobordism E U), hT.equiv hP hr U (StateSpace.of M) =
        Canon.universalSpace.vector (P U.toOther) (Translation.state F M) :=
    fun U E _ M ↦ hT.equiv_mk hP hr M
  obtain ⟨u, β, ρ, hu, hβ, hρ, huρ⟩ := IsTranslation.exists_isUnionMap hP hr
    (S := S.sum (sphere r k)) (T := T.sum (sphere r l)) (he _) (he _) (he _)
    hF.isDiffeomorphic_state_sum
  obtain ⟨β₁, hβ₁⟩ := hP.exists_unionProduct
    (Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr)
    (S.toOther.disjointUnion (sphere r k).toOther) (T.toOther.disjointUnion (sphere r l).toOther)
  obtain ⟨β₂, hβ₂⟩ := hP.exists_unionProduct
    (Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr)
    (S.toOther.disjointUnion (gradingSphere r (-k)))
    (T.toOther.disjointUnion (gradingSphere r (-l)))
  -- the relabellings
  let A := (sphere r k).toOther
  let B := (sphere r l).toOther
  let tS := S.toOtherSum (sphere r k)
  let tT := T.toOtherSum (sphere r l)
  let t₁ := (S.sum (sphere r k)).toOtherSum (T.sum (sphere r l))
  let tU := (S.sum T).toOtherSum ((sphere r k).sum (sphere r l))
  let tJ := (S.sum T).toOtherSum (sphere r (k + l))
  let tST := S.toOtherSum T
  let tAB := (sphere r k).toOtherSum (sphere r l)
  let σ := Relabelling.sumFour S.toOther T.toOther A B
  let L₀ := t₁.trans ((tS.sum tT).trans (σ.trans ((tST.sum tAB).symm.trans tU.symm)))
  have hL₀ : ∀ x, L₀.toDiffeomorph x = sumMiddleSwap S (sphere r k) T (sphere r l) x := by
    rintro ((x | x) | (x | x)) <;> rfl
  -- the reordering
  have hRmap : ∀ R : DecoratedCobordism ((S.sum (sphere r k)).sum (T.sum (sphere r l)))
      ((S.sum T).sum ((sphere r k).sum (sphere r l))),
      R.IsMappingCylinder (sumMiddleSwap S (sphere r k) T (sphere r l)) →
        hP.inducedMap hr (F R) = hP.relabelSpace hr L₀ := fun R hRc ↦
    hP.inducedMap_congr hr (hcyl R _ hRc L₀ (Diffeomorph.ext hL₀))
  -- the union of the identity and the pants, carried by the sphere
  obtain ⟨Q, hQ⟩ := Canon.DecoratedCobordism.exists_isPants_degrees r (-k) (-l) (-(k + l))
    (by ring)
  obtain ⟨L, hL⟩ := Canon.DecoratedCobordism.exists_isComposite ((J k).disjointSum (J l)) Q
  have hXmap : ∀ (I : DecoratedCobordism (S.sum T) (S.sum T))
      (p : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r (k + l)))
      (X : DecoratedCobordism ((S.sum T).sum ((sphere r k).sum (sphere r l)))
        ((S.sum T).sum (sphere r (k + l)))),
      I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (S.sum T).surface.carrier ∞) →
        p.IsPants k l (k + l) rfl → I.IsDisjointUnion p X → ∀ z,
          hP.inducedMap hr ((S.sum T).toOther.identityCylinder.disjointSum (J (k + l)))
              (hP.relabelSpace hr tJ (hP.inducedMap hr (F X) z)) =
            c • hP.relabelSpace hr (tST.symm.sum (Relabelling.refl (gradingSphere r (-(k + l)))))
              (hP.inducedMap hr ((S.toOther.disjointUnion T.toOther).identityCylinder.disjointSum L)
                (hP.relabelSpace hr (tST.sum tAB) (hP.relabelSpace hr tU z))) := by
    intro I p X hI hp hX z
    obtain ⟨K, hK⟩ := Canon.DecoratedCobordism.exists_isComposite
      ((F p).relabelIn tAB.symm) (J (k + l))
    have h₁ : hP.relabelSpace hr tJ (hP.inducedMap hr (F X) z) =
        hP.inducedMap hr ((F I).disjointSum (F p)) (hP.relabelSpace hr tU z) := by
      rw [← LinearMap.comp_apply, ← hP.inducedMap_relabel hr,
        hP.inducedMap_congr hr (hF.union hX), hP.inducedMap_relabelIn hr, LinearMap.comp_apply]
    have h₂ : ((F I).disjointSum (F p)).IsDiffeomorphic
        ((S.sum T).toOther.identityCylinder.disjointSum (F p)) :=
      (hF.identity hI).disjointSum (isDiffeomorphic_refl _)
    obtain ⟨K₀, hK₀⟩ := Canon.DecoratedCobordism.exists_isComposite (F p) (J (k + l))
    have hK' : (K₀.relabelIn tAB.symm).IsDiffeomorphic K :=
      ((hK₀.relabelIn Canon.DecoratedCobordism.exists_isComposite
        (fun _ _ _ _ h h' ↦ h.isDiffeomorphic h')
        (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
          IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄)
        isComposite_identityCylinder_left tAB.symm).isDiffeomorphic hK)
    have h₃ : ∀ w, hP.inducedMap hr ((S.sum T).toOther.identityCylinder.disjointSum K₀) w =
        hP.relabelSpace hr (tST.symm.sum (Relabelling.refl _))
          (hP.inducedMap hr ((S.toOther.disjointUnion T.toOther).identityCylinder.disjointSum K)
            (hP.relabelSpace hr (tST.sum tAB) w)) := fun w ↦ by
      rw [← hP.inducedMap_disjointSum_relabelIn hr, ← hP.inducedMap_disjointSum_relabel hr]
      exact (LinearMap.congr_fun (hP.inducedMap_congr hr
        ((((Canon.DecoratedCobordism.isDiffeomorphic_relabel_identityCylinder
            (fun _ _ _ _ h h' ↦ h.isDiffeomorphic h') isComposite_identityCylinder_left
              tST).symm.relabel tST.symm).trans
          (Canon.DecoratedCobordism.isDiffeomorphic_relabel_symm _ tST).symm).disjointSum
        ((Canon.DecoratedCobordism.isDiffeomorphic_relabel_of_eq _ _ fun _ ↦ rfl).trans
          ((hK'.symm.relabelIn tAB).trans
            ((Canon.DecoratedCobordism.isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
              ((Canon.DecoratedCobordism.isDiffeomorphic_relabelIn_congr _
                (L' := Relabelling.refl _) fun x ↦ tAB.toDiffeomorph.symm_apply_apply x).trans
                (Canon.DecoratedCobordism.isDiffeomorphic_relabelIn_refl _))))))) w).symm
    rw [h₁, hP.inducedMap_congr hr h₂,
      hP.inducedMap_disjointSum_comp hr (isComposite_identityCylinder _) hK₀, h₃,
      (hpants rfl p hp Q hQ K L hK hL).inducedMap_eq hr hP, LinearMap.smul_apply, map_smul]
  obtain ⟨R, hR⟩ := DecoratedCobordism.exists_isMappingCylinder_sumMiddleSwap S (sphere r k) T
    (sphere r l)
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (S.sum T)
  obtain ⟨p, hp⟩ := Pants.exists_isPants r k l (k + l) rfl
  obtain ⟨X, hX⟩ := I.exists_isDisjointUnion p
  have hg : ∀ {U V : DecoratedSurface r} (M : DecoratedCobordism U V),
      IsStateMap M ((hT.equiv hP hr V).symm.toLinearMap ∘ₗ hP.inducedMap hr (F M) ∘ₗ
        (hT.equiv hP hr U).toLinearMap) := fun M ↦
    hT.isStateMap_conj (he _) (he _) (hP.isStateSpaceMap_inducedMap hr _)
  let g₁ := (hT.equiv hP hr ((S.sum T).sum ((sphere r k).sum (sphere r l)))).symm.toLinearMap ∘ₗ
    hP.inducedMap hr (F R) ∘ₗ
      (hT.equiv hP hr ((S.sum (sphere r k)).sum (T.sum (sphere r l)))).toLinearMap
  let g₂ := (hT.equiv hP hr ((S.sum T).sum (sphere r (k + l)))).symm.toLinearMap ∘ₗ
    hP.inducedMap hr (F X) ∘ₗ
      (hT.equiv hP hr ((S.sum T).sum ((sphere r k).sum (sphere r l)))).toLinearMap
  refine ⟨u.compr₂ (g₂ ∘ₗ g₁),
    ⟨u, g₁, g₂, hu, ⟨R, hR⟩, fun R' hR' ↦ ?_, ⟨I, p, X, hI, hp, hX⟩, fun I' p' X' hI' hp' hX' ↦ ?_,
      fun x y ↦ rfl⟩, fun x y ↦ ?_⟩
  · have e := hg R'
    rwa [hRmap R' hR', ← hRmap R hR] at e
  · have e : hP.inducedMap hr (F X') = hP.inducedMap hr (F X) := LinearMap.ext fun z ↦ by
      have key := (hXmap I' p' X' hI' hp' hX' z).trans (hXmap I p X hI hp hX z).symm
      have key' := hJ _ key
      have key'' := congrArg (hP.relabelSpace hr tJ.symm) key'
      rwa [hP.relabelSpace_apply_symm hr, hP.relabelSpace_apply_symm hr] at key''
    have e' := hg X'
    rwa [e] at e'
  -- the formula
  simp only [spherePart, g₁, g₂, LinearMap.compr₂_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, huρ]
  generalize hT.equiv hP hr (S.sum (sphere r k)) x = a
  generalize hT.equiv hP hr (T.sum (sphere r l)) y = b
  rw [hXmap I p X hI hp hX, hRmap R hR]
  have hρ' : ρ (β a b) = hP.relabelSpace hr t₁.symm (β a b) := by
    refine LinearMap.congr_fun (LinearMap.ext_on_range Canon.universalSpace.span_vector
      fun W ↦ ?_) (β a b)
    rw [hρ, hP.relabelSpace_vector]
  have hσ : ∀ w, hP.relabelSpace hr (tST.sum tAB) (hP.relabelSpace hr tU
      (hP.relabelSpace hr L₀ (hP.relabelSpace hr t₁.symm w))) =
      hP.relabelSpace hr σ (hP.relabelSpace hr (tS.sum tT) w) := fun w ↦ by
    simp only [L₀, ← hP.relabelSpace_relabelSpace hr, hP.relabelSpace_symm_apply hr]
  have hnat : hP.relabelSpace hr (tS.sum tT) (β a b) =
      β₁ (hP.relabelSpace hr tS a) (hP.relabelSpace hr tT b) := by
    simp only [Canon.IsStatePairing.relabelSpace]
    rw [← hP.unionProduct_natural hr hβ hβ₁, hP.inducedMap_disjointSum_relabel hr,
      ← hP.inducedMap_congr hr
        (Canon.DecoratedSurface.isDisjointUnion_identityCylinder _ _).isDiffeomorphic_disjointSum,
      hP.inducedMap_identityCylinder hr, LinearMap.id_apply]
    rfl
  have hback : ∀ w, hP.relabelSpace hr (tST.sum (Relabelling.refl (gradingSphere r (-(k + l)))))
      (hP.relabelSpace hr (tST.symm.sum (Relabelling.refl _)) w) = w := fun w ↦ by
    rw [hP.relabelSpace_relabelSpace, hP.relabelSpace_of_eq hr]
    · rfl
    · rintro (x | x)
      exacts [congrArg Sum.inl (tST.toDiffeomorph.apply_symm_apply x), rfl]
  rw [hρ', hσ, hnat, map_smul, hback, map_smul]
  refine congrArg (c • ·) ?_
  let σ' := Relabelling.sumFour S.toOther T.toOther (gradingSphere r (-k)) (gradingSphere r (-l))
  let IS := (S.toOther.disjointUnion T.toOther).identityCylinder
  have hspheres : ∀ w, hP.inducedMap hr (IS.disjointSum ((J k).disjointSum (J l)))
      (hP.relabelSpace hr σ w) = hP.relabelSpace hr σ' (hP.inducedMap hr
        ((S.toOther.identityCylinder.disjointSum (J k)).disjointSum
          (T.toOther.identityCylinder.disjointSum (J l))) w) := fun w ↦ by
    rw [← LinearMap.comp_apply, ← hP.inducedMap_relabelIn hr, ← LinearMap.comp_apply,
      ← hP.inducedMap_relabel hr]
    exact (LinearMap.congr_fun (hP.inducedMap_congr hr
      ((Canon.DecoratedCobordism.isDiffeomorphic_relabel_sumFour _ _ _ _).trans
        (((Canon.DecoratedSurface.isDisjointUnion_identityCylinder _ _).isDiffeomorphic_disjointSum.symm.disjointSum
            (isDiffeomorphic_refl _)).relabelIn _))) w).symm
  rw [← hP.inducedMap_disjointSum_comp hr (isComposite_identityCylinder _) hL, hspheres,
    hP.unionProduct_natural hr hβ₁ hβ₂]
  generalize hP.inducedMap hr _ (hP.relabelSpace hr tS a) = a'
  generalize hP.inducedMap hr _ (hP.relabelSpace hr tT b) = b'
  let V := fun n : ℤ ↦ Canon.decoratedStateSpace P
    ((S.toOther.disjointUnion T.toOther).disjointUnion (gradingSphere r (-n)))
  suffices key : (β₂.compr₂ (DirectSum.lof ℂ ℤ V (k + l) ∘ₗ
      hP.inducedMap hr (IS.disjointSum Q) ∘ₗ hP.relabelSpace hr σ')) =
      ((TensorProduct.mk ℂ _ _).compl₁₂ (DirectSum.lof ℂ ℤ _ k) (DirectSum.lof ℂ ℤ _ l)).compr₂ Pt
    from LinearMap.congr_fun (LinearMap.congr_fun key a') b'
  refine LinearMap.ext_on_range Canon.universalSpace.span_vector fun W ↦
    LinearMap.ext_on_range Canon.universalSpace.span_vector fun W' ↦ ?_
  have hC := @Canon.DecoratedCobordism.exists_isComposite r _
  have hU : ∀ {S T U : Canon.DecoratedSurface r} (M : Canon.DecoratedCobordism S T)
      (N : Canon.DecoratedCobordism T U) K K', IsComposite M N K → IsComposite M N K' →
        K.IsDiffeomorphic K' := fun _ _ _ _ h h' ↦ h.isDiffeomorphic h'
  have hA : ∀ {R S T U : Canon.DecoratedSurface r} (M : Canon.DecoratedCobordism R S)
      (N : Canon.DecoratedCobordism S T) (L : Canon.DecoratedCobordism T U) MN NL K K',
      IsComposite M N MN → IsComposite MN L K → IsComposite N L NL → IsComposite M NL K' →
        K.IsDiffeomorphic K' := fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
    IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄
  obtain ⟨X₁, hX₁⟩ := Canon.exists_isProductState hC
    (Canon.DecoratedCobordism.exists_isPants_degrees r) W W'
  obtain ⟨X₀, hX₀⟩ := hC ((W.disjointSum W').changeEmptyIn (B := Canon.DecoratedSurface.empty r))
    ((IS.disjointSum Q).relabelIn σ')
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, TensorProduct.mk_apply]
  rw [hβ₂ W W' _ (isDisjointUnion_disjointSum W W'), hPt k l W W' X₁ hX₁, LinearMap.comp_apply,
    ← hP.inducedMap_relabelIn hr, hP.inducedMap_vector hr hX₀]
  exact congrArg _ (hP.vector_eq_union_exchange hC hU hA isComposite_identityCylinder_left
    (Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr)
    (hP.vector_eq_of_isPants (Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr))
    hQ hX₁ hX₀).symm

end CGP.IsMonoidalTranslation

end
