/-
The modular conjugations fix the `1 ⊠ 1` isomorphism up to a sign.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Unique
import Canon.Lemmas.VonNeumann.StandardForm.Basic

/-!
# The modular conjugations fix the `1 ⊠ 1` isomorphism up to a sign

The reflection of a circle in its horizontal axis is the modular conjugation of a vacuum sector. It
fuses: the reflection of `ξ ⊠ η` is `J ξ ⊠ J η`. Unitary isomorphisms from the fusion of two vacuum
sectors to the vacuum sector of the fused defect that respect it differ by a sign on each central
summand of the algebra of the fused defect. So the positive cones decide these signs and nothing
else, and a single product of positive vectors is enough to decide them.

## Main definitions

* `AdditionalLemmas.ConformalNets.RespectsConjugations`: morphisms that respect the conjugations.

## Main results

* `AdditionalLemmas.ConformalNets.respectsConjugations_hom`: the `1 ⊠ 1` isomorphism does.
* `AdditionalLemmas.ConformalNets.RespectsConjugations.exists_sign`: there is one up to signs.
* `AdditionalLemmas.ConformalNets.RespectsConjugations.eq_or_eq_neg`: up to one sign if the algebra
  of the fused defect is a factor.
* `AdditionalLemmas.ConformalNets.RespectsConjugations.eq_hom`: one positive product decides the signs.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace AdditionalLemmas.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section StandardForm

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (S : StandardForm M) {c : M.toStarSubalgebra}

/-- A central element acts on a standard space from the right as it does from the left. -/
theorem right_eq_rep_of_commute (hc : ∀ x, Commute c x) (v : S.space) :
    (S.right c).unop v = S.rep c v :=
  DFunLike.congr_fun (S.right_of_mem_center c <| mem_commutant_iff.2 fun x hx =>
    congrArg Subtype.val (hc ⟨x, hx⟩).eq.symm) v

/-- **An isometry that commutes with both actions on a standard space and with the modular
conjugation is a sign on each central summand**: it is the action of a central element that is
self-adjoint and has square one. -/
theorem exists_rep_eq_of_commute {z : S.space ≃ₗᵢ[ℂ] S.space}
    (hl : ∀ x v, z (S.rep x v) = S.rep x (z v))
    (hr : ∀ y v, z ((S.right y).unop v) = (S.right y).unop (z v))
    (hJ : ∀ v, z (S.J v) = S.J (z v)) :
    ∃ c : M.toStarSubalgebra, (∀ v, S.rep c v = z v) ∧ (∀ x, Commute c x) ∧ IsSelfAdjoint c ∧
      c * c = 1 := by
  obtain ⟨c, hc⟩ := S.mem_range_rep (z.toContinuousLinearEquiv : S.space →L[ℂ] S.space)
    fun g hg => by
      obtain ⟨y, rfl⟩ := (S.mem_commutant g).1 hg
      exact ContinuousLinearMap.ext fun v => (hr y v).symm
  have hz : ∀ v, S.rep c v = z v := fun v => DFunLike.congr_fun hc v
  have hcomm : ∀ x, Commute c x := fun x => S.rep_injective <| ContinuousLinearMap.ext fun v => by
    rw [S.rep_mul_apply, S.rep_mul_apply, hz, hz, hl]
  have hs : IsSelfAdjoint c := S.rep_injective <| ContinuousLinearMap.ext fun v => by
    have h := right_eq_rep_of_commute S hcomm (S.J v)
    rw [S.right_apply, S.J_J, hz, hJ] at h
    rw [hz, ← S.J.injective h]
  refine ⟨c, hz, hcomm, hs, S.rep_injective <| ContinuousLinearMap.ext fun v =>
    ext_inner_left ℂ fun w => ?_⟩
  have e : ContinuousLinearMap.adjoint (S.rep c) = S.rep c := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, hs.star_eq]
  rw [S.rep_mul_apply, map_one, ← ContinuousLinearMap.adjoint_inner_left, e, hz, hz,
    z.inner_map_map]
  rfl

/-- **A sign on the central summands that keeps one separating vector of the cone in the cone
is `1`.** -/
theorem eq_one_of_rep_mem_cone (hcomm : ∀ x, Commute c x) (hs : IsSelfAdjoint c) (h1 : c * c = 1)
    {v : S.space} (hv : v ∈ S.cone) (hcv : S.rep c v ∈ S.cone)
    (hsep : ∀ x : M.toStarSubalgebra, (∀ y, Commute x y) → S.rep x v = 0 → x = 0) : c = 1 := by
  let q : M.toStarSubalgebra := 1 - c
  have hq : ∀ y, Commute q y := fun y => (Commute.one_left y).sub_left (hcomm y)
  have hqs : IsSelfAdjoint q := (IsSelfAdjoint.one _).sub hs
  have hadj : ∀ x y : S.space, ⟪S.rep q x, y⟫_ℂ = ⟪x, S.rep q y⟫_ℂ := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, hqs.star_eq]
  have hm := S.rep_right_mem_cone hqs hv
  rw [right_eq_rep_of_commute S hq] at hm
  have h := hcv
  rw [S.cone_eq] at h
  have h' := h _ hm
  rw [← hadj, ← S.rep_mul_apply, ← (hcomm q).eq, show c * q = -q by rw [mul_sub, mul_one, h1,
    neg_sub], map_neg, neg_apply, inner_neg_left, inner_self_eq_norm_sq_to_K] at h'
  have h0 : -‖S.rep q v‖ ^ 2 = 0 := le_antisymm (neg_nonpos.2 (sq_nonneg _))
    (Complex.zero_le_real.1 (by push_cast; exact h'))
  exact (sub_eq_zero.1 (hsep q hq (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (neg_eq_zero.1 h0))))).symm

end StandardForm

variable {O : Operations} {A B C : FiniteNet}

section Boundary

variable {D E : Defect A B} {X Y : DefectSector D E}
  {T : (⟨A, B, D, E, X⟩ : SectorObj) ⟶ ⟨A, B, D, E, Y⟩}

/-- A morphism of sectors over the identity of the upper defect commutes with its action. -/
theorem comp_upper (hu : SectorObj.upperFunctor.map T = 𝟙 (⟨A, B, D⟩ : DefectObj)) (I h x) :
    T.toCLM ∘L X.sector.upper I h x = Y.sector.upper I h x ∘L T.toCLM :=
  (T.comm_upper I h x).trans <| congrArg (fun y => Y.sector.upper I h y ∘L T.toCLM)
    (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hu :)

/-- A morphism of sectors over the identity of the lower defect commutes with its action. -/
theorem comp_lower (hl : SectorObj.lowerFunctor.map T = 𝟙 (⟨A, B, E⟩ : DefectObj)) (I h x) :
    T.toCLM ∘L X.sector.lower I h x = Y.sector.lower I h x ∘L T.toCLM :=
  (T.comm_lower I h x).trans <| congrArg (fun y => Y.sector.lower I h y ∘L T.toCLM)
    (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hl :)

end Boundary

variable {D : Defect A B} {E : Defect B C}
  {f : (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
    ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩}
  {R : (O.middle B).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity B)).space}

/-- The vector `ξ ⊠ η` of the fusion of the vacuum sectors of `D` and `E`. -/
abbrev vacuumProduct (O : Operations) (D : Defect A B) (E : Defect B C)
    (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
    (η : (O.vacuum E).sector.space) : (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space :=
  (O.horizontalFusion (O.vacuum D) (O.vacuum E)).iso
    ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.tmul ξ η)

/-- The modular conjugation of the vacuum sector of `D`, the reflection of the circle in its
horizontal axis. -/
abbrev vacuumJ (O : Operations) (D : Defect A B) (v : (O.vacuum D).sector.space) :
    (O.vacuum D).sector.space :=
  O.vacuumIso D ((O.standard D).J ((O.vacuumIso D).symm v))

/-- `f` respects the modular conjugations of the vacuum sectors: it carries `ξ' ⊠ J η` to the
conjugate of the image of `ξ ⊠ η`, where `ξ'` is the conjugate of `ξ` over the conjugation that the
quarter turn `R` puts on the middle space. -/
def RespectsConjugations (O : Operations) (D : Defect A B) (E : Defect B C)
    (R : (O.middle B).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity B)).space)
    (f : (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
      ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩) : Prop :=
  ∀ (ξ ξ' : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
    (η : (O.vacuum E).sector.space),
    (∀ v, ξ'.1 (R.symm ((O.standard (Defect.identity B)).J (R v))) = vacuumJ O D (ξ.1 v)) →
      f.toCLM (vacuumProduct O D E ξ' (vacuumJ O E η)) =
        vacuumJ O (O.comp D E) (f.toCLM (vacuumProduct O D E ξ η))

/-- The conjugate of a bounded vector exists, and the `1 ⊠ 1` isomorphism respects it. -/
theorem exists_conj (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C)
    (hR : IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) R)
    (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
    (η : (O.vacuum E).sector.space) :
    ∃ ξ' : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule,
      (∀ v, ξ'.1 (R.symm ((O.standard (Defect.identity B)).J (R v))) = vacuumJ O D (ξ.1 v)) ∧
        (Ω.hom D E).toCLM (vacuumProduct O D E ξ' (vacuumJ O E η)) =
          vacuumJ O (O.comp D E) ((Ω.hom D E).toCLM (vacuumProduct O D E ξ η)) := by
  obtain ⟨c, hc, hp, e⟩ := (Ω.isPositiveUnitary D E).exists_presentation hR
  obtain ⟨c', hc', hp', hd, hJ⟩ := Operations.exists_turnedPresentation D E hR
    (O.horizontalFusion (O.vacuum D) (O.vacuum E)).product
  have key : ∀ ξ η, (Ω.hom D E).toCLM (vacuumProduct O D E ξ η) =
      c' ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.tmul ξ η) := fun ξ η =>
    (e _).trans (hp.unique (O.isBimoduleUnitary_vacuumIso (O.comp D E)) hp' hd ξ η)
  obtain ⟨ξ', h₁, h₂⟩ := hJ ξ η
  refine ⟨ξ', h₁, ?_⟩
  rw [key, key]
  exact h₂

/-- **The `1 ⊠ 1` isomorphism respects the modular conjugations.** -/
theorem respectsConjugations_hom (Ω : VacuumFusion O) (D : Defect A B) (E : Defect B C)
    (hR : IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) R) :
    RespectsConjugations O D E R (Ω.hom D E) := fun ξ ξ' η h => by
  obtain ⟨ξ'', h', e⟩ := exists_conj Ω D E hR ξ η
  obtain rfl : ξ' = ξ'' := Subtype.ext <| ContinuousLinearMap.ext fun v => by
    have hv : R.symm ((O.standard (Defect.identity B)).J
        (R (R.symm ((O.standard (Defect.identity B)).J (R v))))) = v := by
      rw [R.apply_symm_apply, StandardForm.J_J, R.symm_apply_apply]
    rw [← hv]
    exact (h _).trans (h' _).symm
  exact e

/-- **An isomorphism from the fusion of two vacuum sectors that respects the modular conjugations is
the `1 ⊠ 1` isomorphism up to a sign on each central summand.** -/
theorem RespectsConjugations.exists_sign (hf : RespectsConjugations O D E R f) (Ω : VacuumFusion O)
    (hR : IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) R)
    (hu : SectorObj.upperFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj))
    (hW : ∃ W : (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp D E)).sector.space, ∀ v, f.toCLM v = W v) :
    ∃ c : ((O.comp D E).net.alg BiInterval.standard).alg.toStarSubalgebra,
      (∀ x, Commute c x) ∧ IsSelfAdjoint c ∧ c * c = 1 ∧
        ∀ v, (O.vacuumIso (O.comp D E)).symm (f.toCLM v) = (O.standard (O.comp D E)).rep c
          ((O.vacuumIso (O.comp D E)).symm ((Ω.hom D E).toCLM v)) := by
  obtain ⟨W, hW⟩ := hW
  obtain ⟨W', hW'⟩ := Ω.exists_unitary D E
  obtain ⟨hu', hl'⟩ := Ω.hom_boundary D E
  obtain ⟨huL, huR⟩ := O.isBimoduleUnitary_vacuumIso (O.comp D E)
  let S := O.standard (O.comp D E)
  let u := O.vacuumIso (O.comp D E)
  let z₀ : (O.vacuum (O.comp D E)).sector.space ≃ₗᵢ[ℂ] (O.vacuum (O.comp D E)).sector.space :=
    W'.symm.trans W
  let z : S.space ≃ₗᵢ[ℂ] S.space := u.trans (z₀.trans u.symm)
  have comm : ∀ {a : (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space →L[ℂ]
      (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space}
      {b : (O.vacuum (O.comp D E)).sector.space →L[ℂ] (O.vacuum (O.comp D E)).sector.space},
      (Ω.hom D E).toCLM ∘L a = b ∘L (Ω.hom D E).toCLM → f.toCLM ∘L a = b ∘L f.toCLM →
        ∀ v, z₀ (b v) = b (z₀ v) := fun {a b} h₁ h₂ v => by
    obtain ⟨w, rfl⟩ := W'.surjective v
    refine (congrArg z₀ ((congrArg b (hW' w).symm).trans
      ((DFunLike.congr_fun h₁ w).symm.trans (hW' _)))).trans ?_
    refine (congrArg W (W'.symm_apply_apply _)).trans ((hW _).symm.trans
      ((DFunLike.congr_fun h₂ w).trans ?_))
    exact congrArg b ((hW w).trans (congrArg W (W'.symm_apply_apply w).symm))
  have hz : ∀ w, z (u.symm ((Ω.hom D E).toCLM w)) = u.symm (f.toCLM w) := fun w => by
    show u.symm (W (W'.symm (u (u.symm _)))) = _
    rw [u.apply_symm_apply, hW', W'.symm_apply_apply, hW]
  have hzl : ∀ x v, z (S.rep x v) = S.rep x (z v) := fun x v => u.injective <| by
    refine (u.apply_symm_apply _).trans ((congrArg z₀ (huL x v)).trans
      ((comm (comp_upper hu' _ _ _) (comp_upper hu _ _ _) _).trans ?_))
    exact (congrArg _ (u.apply_symm_apply _).symm).trans (huL x _).symm
  have hzr : ∀ y v, z ((S.right y).unop v) = (S.right y).unop (z v) := fun y v => u.injective <| by
    refine (u.apply_symm_apply _).trans ((congrArg z₀ (huR y v)).trans
      ((comm (comp_lower hl' _ _ _) (comp_lower hl _ _ _) _).trans ?_))
    exact (congrArg _ (u.apply_symm_apply _).symm).trans (huR y _).symm
  have hzJ : ∀ v, z (S.J v) = S.J (z v) := by
    let V : (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space ≃ₗᵢ[ℂ] S.space := W'.trans u.symm
    let P : (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space ≃ₗᵢ[ℂ] S.space :=
      V.trans (S.J.trans (z.trans S.J))
    have e : (P.toContinuousLinearEquiv : _ →L[ℂ] S.space) = (V.trans z).toContinuousLinearEquiv :=
      HorizontalFusion.ext_tmul (O.horizontalFusion (O.vacuum D) (O.vacuum E)) fun ξ η => by
        obtain ⟨ξ', h₁, h₂⟩ := exists_conj Ω D E hR ξ η
        show S.J (z (S.J (u.symm (W' _)))) = z (u.symm (W' _))
        rw [← hW', hz, ← u.symm_apply_eq.2 h₂, hz, u.symm_apply_eq.2 (hf ξ ξ' η h₁), S.J_J]
    intro v
    obtain ⟨w, rfl⟩ := V.surjective v
    exact S.J.injective ((DFunLike.congr_fun e w).trans (S.J_J _).symm)
  obtain ⟨c, hc, hcomm, hs, h1⟩ := exists_rep_eq_of_commute S hzl hzr hzJ
  exact ⟨c, hcomm, hs, h1, fun v => ((hc _).trans (hz v)).symm⟩

/-- **If the algebra of the fused defect is a factor**, an isomorphism that respects the modular
conjugations is the `1 ⊠ 1` isomorphism or its negative. -/
theorem RespectsConjugations.eq_or_eq_neg (hf : RespectsConjugations O D E R f)
    (Ω : VacuumFusion O)
    (hR : IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) R)
    (hu : SectorObj.upperFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj))
    (hW : ∃ W : (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp D E)).sector.space, ∀ v, f.toCLM v = W v)
    (hF : ((O.comp D E).net.alg BiInterval.standard).alg.IsFactor) :
    f = Ω.hom D E ∨ ∀ v, f.toCLM v = -(Ω.hom D E).toCLM v := by
  obtain ⟨c, hc, -, h1, h⟩ := hf.exists_sign Ω hR hu hl hW
  have hm : c.1 ∈ Set.range (algebraMap ℂ _) := hF.inter_commutant ▸ ⟨c.2,
    mem_commutant_iff.2 fun x hx => congrArg Subtype.val (hc ⟨x, hx⟩).eq.symm⟩
  obtain ⟨a, ha⟩ := hm
  have hca : c = a • 1 := Subtype.ext (ha.symm.trans (Algebra.algebraMap_eq_smul_one a))
  obtain ⟨hu', hl'⟩ := Ω.hom_boundary D E
  have key : ∀ s : ℂ, c = s • 1 → ∀ v, f.toCLM v = s • (Ω.hom D E).toCLM v := fun s hs v =>
    (O.vacuumIso (O.comp D E)).symm.injective <| by
      rw [h, hs, map_smul, map_one, map_smul]
      rfl
  have one : c = 1 → f = Ω.hom D E := fun hc1 =>
    Operations.sectorHom_eq (hu.trans hu'.symm) (hl.trans hl'.symm) fun v =>
      (key 1 (hc1.trans (one_smul ℂ _).symm) v).trans (one_smul ℂ _)
  have h2 : (a - 1) * (a + 1) = 0 ∨ (1 : ((O.comp D E).net.alg
      BiInterval.standard).alg.toStarSubalgebra) = 0 := smul_eq_zero.1 <| by
    rw [hca, smul_mul_smul_comm, mul_one] at h1
    rw [show (a - 1) * (a + 1) = a * a - 1 by ring, sub_smul, h1, one_smul, sub_self]
  rcases h2 with h2 | h2
  · rcases mul_eq_zero.1 h2 with ha1 | ha1
    · exact .inl (one (by rw [hca, sub_eq_zero.1 ha1, one_smul]))
    · exact .inr fun v => by rw [key a hca, eq_neg_of_add_eq_zero_left ha1, neg_one_smul]
  · exact .inl (one (by rw [← mul_one c, h2, mul_zero]))

/-- **One product decides the signs**: an isomorphism that respects the modular conjugations and
sends one product of positive vectors into the cone is the `1 ⊠ 1` isomorphism, if no central
element of the algebra of the fused defect kills this product. -/
theorem RespectsConjugations.eq_hom (hf : RespectsConjugations O D E R f) (Ω : VacuumFusion O)
    (hR : IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) R)
    (hu : SectorObj.upperFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj))
    (hW : ∃ W : (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp D E)).sector.space, ∀ v, f.toCLM v = W v)
    (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
    (η : (O.vacuum E).sector.space)
    (hξ : IsConeMap (O.standard (Defect.identity B)) (O.standard D)
      (((O.vacuumIso D).symm : (O.vacuum D).sector.space →L[ℂ] (O.standard D).space) ∘L ξ.1 ∘L
        (R.symm : (O.standard (Defect.identity B)).space →L[ℂ] (O.middle B).space)))
    (hη : (O.vacuumIso E).symm η ∈ (O.standard E).cone)
    (h : (O.vacuumIso (O.comp D E)).symm (f.toCLM (vacuumProduct O D E ξ η)) ∈
      (O.standard (O.comp D E)).cone)
    (hsep : ∀ x : ((O.comp D E).net.alg BiInterval.standard).alg.toStarSubalgebra,
      (∀ y, Commute x y) → (O.standard (O.comp D E)).rep x
        ((O.vacuumIso (O.comp D E)).symm ((Ω.hom D E).toCLM (vacuumProduct O D E ξ η))) = 0 →
          x = 0) :
    f = Ω.hom D E := by
  obtain ⟨c, hc, hs, h1, e⟩ := hf.exists_sign Ω hR hu hl hW
  obtain ⟨hu', hl'⟩ := Ω.hom_boundary D E
  have hc1 : c = 1 := eq_one_of_rep_mem_cone (O.standard (O.comp D E)) hc hs h1
    ((Ω.isPositiveUnitary D E).2.2 R ξ η hR hξ hη) ((e _) ▸ h) hsep
  refine Operations.sectorHom_eq (hu.trans hu'.symm) (hl.trans hl'.symm) fun v =>
    (O.vacuumIso (O.comp D E)).symm.injective ((e v).trans ?_)
  rw [hc1, map_one]
  rfl

end AdditionalLemmas.ConformalNets

end
