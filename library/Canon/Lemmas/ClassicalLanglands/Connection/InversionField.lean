import Canon.Lemmas.ClassicalLanglands.Connection.LiftedField

/-!
# Invariant vector fields and inversion

On a commutative group scheme inversion turns an invariant vector field into its opposite, and
so does inversion of the first coordinate for its lift to a product.

## Main results

* `AlgebraicGeometry.invariantDerivation_comp_inv`: on charts.
* `ClassicalLanglands.IsLiftedField.app_inv`: for the lift to a product.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
  Opposite TopologicalSpace DerivedGeometry TrivSqZeroExt

open scoped DualNumber

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k B C : Type u} [CommRing k] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- Opposite multiples of a tangent vector are inverse points. -/
theorem tangentPoint_mul_tangentPoint_eq_one (v : TangentVector k G)
    (j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ G) [IsOpenImmersion j.left]
    (φ : B →ₐ[k] C) (ψ ψ' : k[ε] →ₐ[k] C) (h : ψ' ε = -ψ ε) :
    tangentPoint v ψ * tangentPoint v ψ' = 1 := by
  obtain ⟨Φ, hΦ, hΦj⟩ := point_mul_tangentPoint v j φ ψ
  obtain ⟨Φ', hΦ', hΦj'⟩ := point_mul_tangentPoint v j Φ ψ'
  have he : Φ' = φ := AlgHom.ext fun b => by
    rw [hΦ', hΦ, hΦ, h]
    linear_combination (-φ (invariantDerivation j v (invariantDerivation j v b))) *
      map_eps_mul_self ψ
  rw [he, hΦj, _root_.mul_assoc] at hΦj'
  exact mul_left_cancel ((hΦj'.symm.trans (_root_.mul_one _).symm))

/-- Inversion carries an invariant derivation to its opposite. -/
theorem invariantDerivation_comp_inv [IsCommMonObj G] (v : TangentVector k G)
    (j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ G) [IsOpenImmersion j.left]
    (j' : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)) ⟶ G) [IsOpenImmersion j'.left]
    (π : B →ₐ[k] C) (hπ : specMap π ≫ j = j' ≫ ι[G]) (b : B) :
    invariantDerivation j' v (π b) = -π (invariantDerivation j v b) := by
  let d' := invariantDerivation j' v
  let ψ : k[ε] →ₐ[k] C[ε] := dualNumberMap (Algebra.ofId k C)
  let ψ' : k[ε] →ₐ[k] C[ε] := DualNumber.lift ⟨⟨Algebra.ofId k C[ε], -ψ ε⟩,
    by rw [neg_mul_neg, map_eps_mul_self], fun _ => Commute.all _ _⟩
  have hψ' : ψ' ε = -ψ ε := by simp [ψ']
  let φ : B →ₐ[k] C[ε] := (inlAlgHom k C C).comp π
  obtain ⟨Φ, hΦ, hΦj⟩ := point_mul_tangentPoint v j φ ψ'
  have hone := tangentPoint_mul_tangentPoint_eq_one v j φ ψ ψ' hψ'
  have hinl : specMap φ ≫ j = (specMap (inlAlgHom k C C) ≫ j')⁻¹ := by
    rw [specMap_comp, Category.assoc, hπ, ← Category.assoc, ← Hom.inv_def]
  have key : specMap ((derivationLift (A := C) d').comp π) ≫ j = specMap Φ ≫ j := by
    rw [hΦj, specMap_comp, Category.assoc, hπ, ← Category.assoc, ← Hom.inv_def,
      invariantDerivation_spec, _root_.mul_inv, ← hinl, inv_eq_of_mul_eq_one_right hone]
  have e := DFunLike.congr_fun (ClassicalLanglands.specMap_injective
    (Over.OverMorphism.ext ((cancel_mono j.left).1 (congrArg CommaMorphism.left key)))) b
  have e' := congrArg TrivSqZeroExt.snd e
  rw [hΦ, hψ'] at e'
  simpa [φ, ψ, d', derivationLift, dualNumberMap] using e'

end AlgebraicGeometry

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {A T : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- Inversion carries an invariant vector field to its opposite. -/
theorem vectorField_pullSection_inv [IsCommMonObj A] {v : TangentVector k A}
    {P : vectorFields A ⊤}
    (hP : ∀ (U : A.left.Opens) (hU : IsAffineOpen U) (a : Γ(A.left, U)),
      haveI := isOpenImmersion_affineChart hU
      P.1.1 ⟨U, le_top⟩ a = invariantDerivation (B := Γ(A.left, U)) (affineChart hU) v a)
    {U W : A.left.Opens} (h : W ≤ ι[A].left ⁻¹ᵁ U) (a : Γ(A.left, U)) :
    P.1.1 ⟨W, le_top⟩ (pullSection ι[A] h a) =
      -pullSection ι[A] h (P.1.1 ⟨U, le_top⟩ a) := by
  refine TopCat.Sheaf.eq_of_locally_eq' A.left.sheaf
    (fun S : {S : A.left.Opens × A.left.Opens // IsAffineOpen S.1 ∧ IsAffineOpen S.2 ∧
      S.1 ≤ U ∧ S.2 ≤ W ∧ S.2 ≤ ι[A].left ⁻¹ᵁ S.1} => S.1.2) W
    (fun S => homOfLE S.2.2.2.2.1) (fun z hz => ?_) _ _ fun S => ?_
  · obtain ⟨U₁, hU₁, hzU₁, hU₁U⟩ := exists_isAffineOpen_mem_and_subset (U := U)
      (x := ι[A].left z) (h hz)
    obtain ⟨W₁, hW₁, hzW₁, hW₁W⟩ := exists_isAffineOpen_mem_and_subset
      (U := W ⊓ ι[A].left ⁻¹ᵁ U₁) (x := z) ⟨hz, hzU₁⟩
    exact Opens.mem_iSup.2 ⟨⟨(U₁, W₁), hU₁, hW₁, hU₁U, hW₁W.trans inf_le_left,
      hW₁W.trans inf_le_right⟩, hzW₁⟩
  · obtain ⟨⟨U₁, W₁⟩, hU₁, hW₁, hU₁U, hW₁W, h₁⟩ := S
    have hmap : ∀ b, A.left.presheaf.map (homOfLE hW₁W).op (pullSection ι[A] h b) =
        pullSection ι[A] h₁ (restrictSections A hU₁U b) := fun b =>
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ h _) b).trans
        (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ h₁ (homOfLE hU₁U).op) b).symm
    have := isOpenImmersion_affineChart hU₁
    have := isOpenImmersion_affineChart hW₁
    refine (P.1.2.1 ⟨W, le_top⟩ ⟨W₁, le_top⟩ hW₁W _).trans ?_
    refine Eq.trans ?_ (map_neg (A.left.presheaf.map (homOfLE hW₁W).op).hom _).symm
    refine Eq.trans ?_ (congrArg Neg.neg (hmap _)).symm
    refine (congrArg (P.1.1 ⟨W₁, le_top⟩) (hmap a)).trans ?_
    rw [show restrictSections A hU₁U (P.1.1 ⟨U, le_top⟩ a) = P.1.1 ⟨U₁, le_top⟩
      (restrictSections A hU₁U a) from P.1.2.1 ⟨U, le_top⟩ ⟨U₁, le_top⟩ hU₁U a, hP U₁ hU₁, hP W₁ hW₁]
    exact invariantDerivation_comp_inv (B := Γ(A.left, U₁)) (C := Γ(A.left, W₁)) v
      (affineChart hU₁) (affineChart hW₁) (pullSectionAlgHom ι[A] h₁)
      (affineChart_comp_eq ι[A] hU₁ hW₁ h₁).symm _

/-- Inversion of the first coordinate carries the lift of an invariant vector field to its
opposite. -/
theorem IsLiftedField.app_inv [IsCommMonObj A] {v : TangentVector k A} {P : vectorFields A ⊤}
    (hP : ∀ (U : A.left.Opens) (hU : IsAffineOpen U) (a : Γ(A.left, U)),
      haveI := isOpenImmersion_affineChart hU
      P.1.1 ⟨U, le_top⟩ a = invariantDerivation (B := Γ(A.left, U)) (affineChart hU) v a)
    {Q : vectorFields (A ⊗ T) ⊤} (hQ : IsLiftedField P Q)
    (W : (A ⊗ T).left.Opens) (r : Γ((A ⊗ T).left, W)) :
    globalDerivation Q ((ι[A] ▷ T).left ⁻¹ᵁ W) ((ι[A] ▷ T).left.app W r) =
      -(ι[A] ▷ T).left.app W (globalDerivation Q W r) := by
  let σ := ι[A] ▷ T
  let ev : ∀ W : (A ⊗ T).left.Opens, Γ((A ⊗ T).left, W) →+ Γ((A ⊗ T).left, σ.left ⁻¹ᵁ W) :=
    fun W => (σ.left.app W).hom.toAddMonoidHom
  have hpull : ∀ {Z : Over (Spec (CommRingCat.of k))} (p q : A ⊗ T ⟶ Z) (hpq : σ ≫ p = q)
      {U : Z.left.Opens} {V : (A ⊗ T).left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
      (h' : σ.left ⁻¹ᵁ V ≤ q.left ⁻¹ᵁ U) (a : Γ(Z.left, U)),
      σ.left.app V (pullSection p h a) = pullSection q h' a := by
    intro Z p q hpq U V h h' a
    subst hpq
    simp only [pullSection, Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply,
      Scheme.Hom.appLE_comp_appLE, ← Over.comp_left]
  have key := eq_zero_of_derivation_factors σ.left
    (fun W => (globalDerivation Q (σ.left ⁻¹ᵁ W)).comp (ev W) + (ev W).comp (globalDerivation Q W))
    (fun {W W'} h r => by
      have hn : ∀ x, (A ⊗ T).left.presheaf.map (homOfLE (σ.left.preimage_mono h)).op
          (σ.left.app W x) = σ.left.app W' ((A ⊗ T).left.presheaf.map (homOfLE h).op x) :=
        fun x => (ConcreteCategory.congr_hom (σ.left.naturality (homOfLE h).op) x).symm
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, ev,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_add,
        (isSheafDerivation_globalDerivation Q).res, hn])
    (fun W r r' => by
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, ev,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_mul,
        (isSheafDerivation_globalDerivation Q).leibniz, map_add]
      ring)
    (fun {U V} h a => by
      have h' : σ.left ⁻¹ᵁ V ≤
          (CartesianMonoidalCategory.fst A T ≫ ι[A]).left ⁻¹ᵁ U := fun x hx => by
        have hx' := h hx
        rwa [show CartesianMonoidalCategory.fst A T ≫ ι[A] =
          σ ≫ CartesianMonoidalCategory.fst A T from (whiskerRight_fst _ _).symm, Over.comp_left,
          Scheme.Hom.comp_preimage]
      have e : ∀ a, σ.left.app V (pullSection (CartesianMonoidalCategory.fst A T) h a) =
          pullSection (CartesianMonoidalCategory.fst A T)
            (show σ.left ⁻¹ᵁ V ≤ (CartesianMonoidalCategory.fst A T).left ⁻¹ᵁ
              (ι[A].left ⁻¹ᵁ U) from h') (pullSection ι[A] le_rfl a) := fun a => by
        refine (hpull _ (CartesianMonoidalCategory.fst A T ≫ ι[A]) (whiskerRight_fst _ _) h h'
          a).trans ?_
        simp only [pullSection, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE,
          Over.comp_left]
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, ev,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, e, hQ.fst,
        vectorField_pullSection_inv hP, map_neg, neg_add_cancel])
    (fun {U V} h a => by
      have h' : σ.left ⁻¹ᵁ V ≤ (CartesianMonoidalCategory.snd A T).left ⁻¹ᵁ U := fun x hx => by
        have hx' := h hx
        rwa [show CartesianMonoidalCategory.snd A T = σ ≫ CartesianMonoidalCategory.snd A T from
          (whiskerRight_snd _ _).symm, Over.comp_left, Scheme.Hom.comp_preimage]
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, ev,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, hQ.snd h, map_zero, add_zero,
        hpull _ _ (whiskerRight_snd _ _) h h', hQ.snd h'])
    W r
  exact eq_neg_of_add_eq_zero_left key

end ClassicalLanglands

end
