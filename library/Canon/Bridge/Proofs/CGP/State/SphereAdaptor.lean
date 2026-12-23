/-
The adaptors between the marked spheres of the two parts of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Pants.Proportional
import Canon.Bridge.Proofs.CGP.State.SphereAdaptor.Exchange
import Canon.Bridge.Proofs.CGP.State.SphereAdaptor.Rows
import Canon.Lemmas.QuantumGroup.UnrolledProjective

/-!
# Adaptors between the marked spheres

The image of the sphere of degree `k` of this library and the grading sphere of degree `-k` are
spheres of rows with isomorphic lines of ends, so cobordisms between them compose to the identity
in one order; as endomorphisms of grading spheres act as scalars, they do in the other as well.

## Main definitions

* `CGP.sphereAdaptor`, `CGP.sphereAdaptorInv`: the adaptor and its inverse.

## Main results

* `CGP.actsAs_sphereAdaptor`, `CGP.actsAs_sphereAdaptorInv`: both composites act as identities.
* `CGP.exists_linearEquiv_sphereAdaptor`: beside any surface the adaptor gives an isomorphism.
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

private theorem compositeUnique {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U) (K K' : DecoratedCobordism S U) (h : IsComposite M N K)
    (h' : IsComposite M N K') : K.IsDiffeomorphic K' :=
  h.isDiffeomorphic h'

private theorem compositeAssoc {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S)
    (N : DecoratedCobordism S T) (L : DecoratedCobordism T U) (MN : DecoratedCobordism R T)
    (NL : DecoratedCobordism S U) (K K' : DecoratedCobordism R U) (h₁ : IsComposite M N MN)
    (h₂ : IsComposite MN L K) (h₃ : IsComposite N L NL) (h₄ : IsComposite M NL K') :
    K.IsDiffeomorphic K' :=
  IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄

/-- Spheres of rows whose lines have a morphism with a left inverse, and surfaces relabelled to
them: cobordisms between the surfaces with a composite that acts as the identity. -/
theorem SphereRow.exists_actsAs_identity_relabel {T U : DecoratedSurface r} (R R' : SphereRow r)
    (hplace : ∀ j, R.place j = CouponBall.legAxis R.ends.length j)
    (hplace' : ∀ j, R'.place j = CouponBall.legAxis R'.ends.length j)
    (hdeg : ∀ j g, UnrolledWeightModule.weightDegree g (R.ends.get j).1 → g = R.degree j)
    (hdeg' : ∀ j g, UnrolledWeightModule.weightDegree g (R'.ends.get j).1 → g = R'.degree j)
    (hproj : ∃ e ∈ R.ends, Projective e.1) (L : Relabelling T R.sphere)
    (L' : Relabelling U R'.sphere) (p : endsObject id R.ends ⟶ endsObject id R'.ends)
    (q : endsObject id R'.ends ⟶ endsObject id R.ends) (hpq : p ≫ q = 𝟙 _) :
    ∃ (A : DecoratedCobordism T U) (G : DecoratedCobordism U T),
      ¬ 4 ∣ r → ∀ P : StatePairing r, IsStatePairing P → ∀ K, IsComposite A G K →
        ActsAs P 1 K T.identityCylinder := by
  obtain ⟨A, G, h⟩ := R.exists_actsAs_identity R' hplace hplace' hdeg hdeg' hproj p q hpq
  refine ⟨(A.relabelIn L).relabel L'.symm, (G.relabelIn L').relabel L.symm,
    fun hr P hP K hK => ?_⟩
  have hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U), ∃ K, IsComposite M N K := exists_isComposite
  have hL : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
      IsComposite S.identityCylinder M M := isComposite_identityCylinder_left
  have hZ := existsUnique_isZValue_of_not_dvd hr
  obtain ⟨M, hM⟩ := hC A G
  have e : (((G.relabelIn L').relabel L.symm).relabelIn L'.symm).IsDiffeomorphic
      (G.relabel L.symm) :=
    (isDiffeomorphic_relabelIn_relabel _ _ _).symm.trans
      (((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
        ((isDiffeomorphic_relabelIn_congr G (L' := Relabelling.refl _)
          fun x ↦ L'.toDiffeomorph.apply_symm_apply x).trans
          (isDiffeomorphic_relabelIn_refl G))).relabel _)
  have h₁ : IsComposite (A.relabelIn L) (G.relabel L.symm) ((M.relabel L.symm).relabelIn L) :=
    (hM.relabel L.symm).relabelIn hC compositeUnique compositeAssoc hL L
  have h₂ : IsComposite ((A.relabelIn L).relabel L'.symm) ((G.relabelIn L').relabel L.symm)
      ((M.relabel L.symm).relabelIn L) :=
    (h₁.of_isDiffeomorphic (isDiffeomorphic_refl _) e.symm
      (isDiffeomorphic_refl _)).relabel_left _
  have hid : ((R.sphere.identityCylinder.relabel L.symm).relabelIn L).IsDiffeomorphic
      T.identityCylinder :=
    ((isDiffeomorphic_relabel_identityCylinder compositeUnique hL L.symm).relabelIn L).trans
      ((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
        ((isDiffeomorphic_relabelIn_congr T.identityCylinder (L' := Relabelling.refl _)
          fun x ↦ L.toDiffeomorph.symm_apply_apply x).trans (isDiffeomorphic_relabelIn_refl _)))
  have hact : ActsAs P 1 ((M.relabel L.symm).relabelIn L) T.identityCylinder := by
    have := ((ActsAs.relabelIn hC compositeUnique compositeAssoc hL hP hZ
      (ActsAs.comp_right hC compositeUnique compositeAssoc hP hZ (h hr P hP M hM)
        (isComposite_relabel_identityCylinder M L.symm)
        (isComposite_relabel_identityCylinder _ L.symm)) L).trans hC
      (hid.actsAs compositeUnique hP hZ))
    rwa [one_mul] at this
  have := ((hK.isDiffeomorphic h₂).actsAs compositeUnique hP hZ).trans hC hact
  rwa [one_mul] at this

/-- When every endomorphism of a surface `U` acts as a scalar, a cobordism to it with a left
inverse is invertible, if some cobordism out of it to the same surface has one too. -/
theorem DecoratedCobordism.actsAs_identity_of_scalar (hr : ¬ 4 ∣ r) {P : StatePairing r}
    (hP : IsStatePairing P) {T U : DecoratedSurface r} {A : DecoratedCobordism T U}
    {G : DecoratedCobordism U T} {A' : DecoratedCobordism U T} {G' : DecoratedCobordism T U}
    (h : ∀ K, IsComposite A G K → ActsAs P 1 K T.identityCylinder)
    (h' : ∀ K, IsComposite A' G' K → ActsAs P 1 K U.identityCylinder)
    (hscalar : ∀ F : DecoratedCobordism U U, ∃ c : ℂ, ActsAs P c F U.identityCylinder)
    {F : DecoratedCobordism U U} (hF : IsComposite G A F) :
    ActsAs P 1 F U.identityCylinder := by
  have hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U), ∃ K, IsComposite M N K := exists_isComposite
  have hL : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
      IsComposite S.identityCylinder M M := isComposite_identityCylinder_left
  have hZ := existsUnique_isZValue_of_not_dvd hr
  obtain ⟨c, hc⟩ := hscalar F
  rcases eq_or_ne c 1 with rfl | hne
  · exact hc
  obtain ⟨K, hK⟩ := hC A G
  obtain ⟨Y, hY⟩ := hC K A
  have h₁ : ActsAs P 1 Y A :=
    ActsAs.comp_right hC compositeUnique compositeAssoc hP hZ (h K hK) hY (hL A)
  have h₂ : ActsAs P c Y A :=
    ActsAs.comp_left hC compositeUnique compositeAssoc hP hZ hc
      (hK.assoc hC compositeAssoc hY hF) (isComposite_identityCylinder A)
  have hA₀ : ActsAs P 0 A A := fun B W X X' hX hX' => by
    obtain ⟨Z, hZ'⟩ := hC W (B.identityCylinder.disjointSum Y)
    have e := (h₁ hZ' hX').symm.trans (h₂ hZ' hX')
    rw [one_smul] at e
    have h0 : universalSpace.vector (P (B.disjointUnion U)) X' = 0 := by
      have : (1 - c) • universalSpace.vector (P (B.disjointUnion U)) X' = 0 := by
        rw [sub_smul, one_smul, ← e, sub_self]
      exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.symm)
    rw [zero_smul, hP.vector_eq compositeUnique hZ hX hX', h0]
  have hT : ActsAs P 0 T.identityCylinder T.identityCylinder := by
    have := ((h K hK).symm one_ne_zero).trans hC
      (ActsAs.comp_right hC compositeUnique compositeAssoc hP hZ hA₀ hK hK)
    rw [mul_zero] at this
    exact this.of_zero hC
  obtain ⟨K', hK'⟩ := hC A' G'
  have hU : ActsAs P 0 U.identityCylinder U.identityCylinder := by
    have := ((h' K' hK').symm one_ne_zero).trans hC
      (ActsAs.comp_right hC compositeUnique compositeAssoc hP hZ
        (ActsAs.comp_left hC compositeUnique compositeAssoc hP hZ hT
          (isComposite_identityCylinder A') (isComposite_identityCylinder A')) hK' hK')
    rw [mul_zero] at this
    exact this.of_zero hC
  intro B W X X' hX hX'
  rw [hc hX hX', hU hX' hX', zero_smul, smul_zero, smul_zero]

end Canon

namespace CGP

open Canon (DecoratedCobordism)
open Canon.DecoratedCobordism (IsComposite ActsAs)
open Canon.DecoratedSurface (gradingSphere)
open SphereAdaptor QuantumGroup.UnrolledSl2

variable (r : ℕ) [r.AtLeastTwo] (k : ℤ)

private theorem exists_invertible :
    ∃ (A : DecoratedCobordism (sphere r k).toOther (gradingSphere r (-k)))
      (G : DecoratedCobordism (gradingSphere r (-k)) (sphere r k).toOther),
      ¬ 4 ∣ r → ∀ P : Canon.StatePairing r, Canon.IsStatePairing P →
        (∀ K, IsComposite A G K → ActsAs P 1 K (sphere r k).toOther.identityCylinder) ∧
        ∀ K, IsComposite G A K → ActsAs P 1 K (gradingSphere r (-k)).identityCylinder := by
  obtain ⟨R, hends, hplace, hdeg, ⟨L⟩⟩ := exists_imageRow (r := r) k
  obtain ⟨R', hends', hplace', hdeg', ⟨L'⟩⟩ := Canon.SphereRow.exists_gradingRow (r := r) (-k)
    (Canon.CouponBall.strictMono_legAxis (Canon.UnrolledWeightModule.gradingEnds r (-k)).length)
  have hp' : ∀ j, R'.place j = Canon.CouponBall.legAxis R'.ends.length j := fun j => by
    rw [hplace' j]
    simp only [Canon.CouponBall.legAxis, Canon.Skein.radialPlace, Fin.val_cast, hends']
  obtain ⟨f⟩ := nonempty_endsObject_iso (r := r) k
  have hV : Projective (Canon.UnrolledWeightModule.highestWeightModule r (0 : ℂ)) := by
    rw [← Bridge.toOtherObj_typicalModule, Bridge.projective_toOtherObj_iff]
    exact WeightModuleB.projective_typicalModule (Or.inr ⟨0, by simp⟩)
  have hproj : ∃ e ∈ R.ends, Projective e.1 := by
    refine ⟨(_, false), ?_, hV⟩
    rw [hends, imageEnds]
    split_ifs <;> exact List.mem_cons_self
  have hproj' : ∃ e ∈ R'.ends, Projective e.1 := by
    refine ⟨(_, false), ?_, hV⟩
    rw [hends', gradingEnds_eq]
    split_ifs <;> exact List.mem_cons_self
  let g : Canon.endsObject id R.ends ≅ Canon.endsObject id R'.ends :=
    eqToIso (congrArg _ hends) ≪≫ f ≪≫ eqToIso (congrArg _ hends'.symm)
  obtain ⟨A, G, h⟩ := R.exists_actsAs_identity_relabel R' hplace hp' hdeg hdeg' hproj L L'.symm
    g.hom g.inv g.hom_inv_id
  obtain ⟨A', G', h'⟩ := R'.exists_actsAs_identity_relabel R hp' hplace hdeg' hdeg hproj' L'.symm L
    g.inv g.hom g.inv_hom_id
  exact ⟨A, G, fun hr P hP => ⟨h hr P hP, fun K hK =>
    DecoratedCobordism.actsAs_identity_of_scalar hr hP (h hr P hP) (h' hr P hP)
      (hP.exists_actsAs_identityCylinder hr) hK⟩⟩

/-- The adaptor from the image of the sphere of degree `k` to the grading sphere of degree
`-k`. -/
def sphereAdaptor : DecoratedCobordism (sphere r k).toOther (gradingSphere r (-k)) :=
  (exists_invertible r k).choose

/-- The inverse of the adaptor. -/
def sphereAdaptorInv : DecoratedCobordism (gradingSphere r (-k)) (sphere r k).toOther :=
  (exists_invertible r k).choose_spec.choose

variable {r k} {P : Canon.StatePairing r}

/-- The adaptor followed by its inverse acts as the identity. -/
theorem actsAs_sphereAdaptor (hr : ¬ 4 ∣ r) (hP : Canon.IsStatePairing P) {K}
    (hK : IsComposite (sphereAdaptor r k) (sphereAdaptorInv r k) K) :
    ActsAs P 1 K (sphere r k).toOther.identityCylinder :=
  ((exists_invertible r k).choose_spec.choose_spec hr P hP).1 K hK

/-- The inverse followed by the adaptor acts as the identity. -/
theorem actsAs_sphereAdaptorInv (hr : ¬ 4 ∣ r) (hP : Canon.IsStatePairing P) {K}
    (hK : IsComposite (sphereAdaptorInv r k) (sphereAdaptor r k) K) :
    ActsAs P 1 K (gradingSphere r (-k)).identityCylinder :=
  ((exists_invertible r k).choose_spec.choose_spec hr P hP).2 K hK

open Canon.DecoratedCobordism Canon.DecoratedSurface in
private theorem comp_eq_id
    {S T B : Canon.DecoratedSurface r} {A : DecoratedCobordism S T} {G : DecoratedCobordism T S}
    (h : ∀ K, IsComposite A G K → ActsAs P 1 K S.identityCylinder) {f g}
    (hf : Canon.IsStateSpaceMap P (B.identityCylinder.disjointSum A) f)
    (hg : Canon.IsStateSpaceMap P (B.identityCylinder.disjointSum G) g) :
    g.comp f = LinearMap.id := by
  refine LinearMap.ext_on_range Canon.universalSpace.span_vector fun W => ?_
  obtain ⟨X, hX⟩ := exists_isComposite W (B.identityCylinder.disjointSum A)
  obtain ⟨Y, hY⟩ := exists_isComposite X (B.identityCylinder.disjointSum G)
  obtain ⟨K, hK⟩ := exists_isComposite A G
  have hAG : IsComposite (B.identityCylinder.disjointSum A) (B.identityCylinder.disjointSum G)
      (B.identityCylinder.disjointSum K) :=
    (isComposite_identityCylinder B.identityCylinder).disjointUnion hK
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _)
  have hid : IsComposite W (B.identityCylinder.disjointSum S.identityCylinder) W :=
    (isComposite_identityCylinder W).of_isDiffeomorphic (isDiffeomorphic_refl _)
      (isDisjointUnion_identityCylinder B S).isDiffeomorphic_disjointSum (isDiffeomorphic_refl _)
  rw [LinearMap.comp_apply, (hf W).2 X hX, (hg X).2 Y hY,
    h K hK (hX.assoc (fun M N => exists_isComposite M N)
      (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ =>
        IsComposite.isDiffeomorphic_assoc (fun h h' => h.isDiffeomorphic h') h₁ h₂ h₃ h₄) hY hAG)
      hid, one_smul, LinearMap.id_apply]

open Canon.DecoratedCobordism Canon.DecoratedSurface in
/-- **Beside any surface the adaptor gives an isomorphism of the state spaces.** -/
theorem exists_linearEquiv_sphereAdaptor (hr : ¬ 4 ∣ r) (hP : Canon.IsStatePairing P) (k : ℤ)
    (B : Canon.DecoratedSurface r) :
    ∃ e : Canon.decoratedStateSpace P (B.disjointUnion (sphere r k).toOther) ≃ₗ[ℂ]
        Canon.decoratedStateSpace P (B.disjointUnion (gradingSphere r (-k))),
      Canon.IsStateSpaceMap P (B.identityCylinder.disjointSum (sphereAdaptor r k))
        e.toLinearMap := by
  obtain ⟨f, hf⟩ := Canon.IsStatePairing.exists_isStateSpaceMap hP
    (existsUnique_isZValue_of_not_dvd hr) (fun _ _ _ _ h h' => h.isDiffeomorphic h')
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ =>
      IsComposite.isDiffeomorphic_assoc (fun h h' => h.isDiffeomorphic h') h₁ h₂ h₃ h₄)
    (B.identityCylinder.disjointSum (sphereAdaptor r k))
  obtain ⟨g, hg⟩ := Canon.IsStatePairing.exists_isStateSpaceMap hP
    (existsUnique_isZValue_of_not_dvd hr) (fun _ _ _ _ h h' => h.isDiffeomorphic h')
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ =>
      IsComposite.isDiffeomorphic_assoc (fun h h' => h.isDiffeomorphic h') h₁ h₂ h₃ h₄)
    (B.identityCylinder.disjointSum (sphereAdaptorInv r k))
  exact ⟨LinearEquiv.ofLinearMap f g
    (comp_eq_id (fun _ h => actsAs_sphereAdaptorInv hr hP h) hg hf)
    (comp_eq_id (fun _ h => actsAs_sphereAdaptor hr hP h) hf hg), hf⟩

end CGP

end
