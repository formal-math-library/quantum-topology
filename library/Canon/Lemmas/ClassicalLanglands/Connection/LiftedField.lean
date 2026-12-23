import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Product
import Canon.Lemmas.ClassicalLanglands.Connection.DerivativeAlong
import Canon.Lemmas.ClassicalLanglands.Connection.StalkTranslation

/-!
# Lifting vector fields to a product

A vector field on `A` lifts to at most one vector field on `A × T` killing the functions of `T`;
the lift is natural in `T` and the lifts of commuting vector fields commute. An invariant vector
field of a group scheme lifts: the lift is translation of the first coordinate by `ε v`.

## Main results

* `eq_zero_of_derivation_generators`: derivations vanishing on generators vanish.
* `ClassicalLanglands.IsLiftedField.app_whiskerLeft`, `ClassicalLanglands.IsLiftedField.comm`.
* `ClassicalLanglands.exists_isLiftedField`: existence.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry TrivSqZeroExt Limits

open scoped DualNumber

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- A natural family of derivations along a morphism vanishing on generators of the functions on
affine opens covering the scheme is zero. -/
theorem eq_zero_of_derivation_generators (f : Y ⟶ X)
    (δ : ∀ W : X.Opens, Γ(X, W) →+ Γ(Y, f ⁻¹ᵁ W))
    (hres : ∀ {W W' : X.Opens} (h : W' ≤ W) (r : Γ(X, W)),
      Y.presheaf.map (homOfLE (f.preimage_mono h)).op (δ W r) =
        δ W' (X.presheaf.map (homOfLE h).op r))
    (hmul : ∀ (W : X.Opens) (r r' : Γ(X, W)),
      δ W (r * r') = f.app W r * δ W r' + f.app W r' * δ W r)
    (hgen : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ∃ G : Set Γ(X, V),
      Subring.closure G = ⊤ ∧ ∀ r ∈ G, δ V r = 0)
    (W : X.Opens) (r : Γ(X, W)) : δ W r = 0 := by
  have hbasic : ∀ x ∈ W, ∃ (V : X.Opens) (hV : V ≤ W), x ∈ V ∧
      δ V (X.presheaf.map (homOfLE hV).op r) = 0 := by
    intro x hxW
    obtain ⟨V₀, hV₀, hx₀, G, hG, hG₀⟩ := hgen x
    obtain ⟨s, hsW, hxs⟩ := hV₀.exists_basicOpen_le ⟨x, hxW⟩ hx₀
    let ρ : Γ(X, V₀) →+* Γ(X, X.basicOpen s) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom
    have h1 : ∀ V, δ V (1 : Γ(X, V)) = 0 := fun V => by simpa using hmul V 1 1
    let S : Subring Γ(X, X.basicOpen s) :=
      { carrier := {a | δ (X.basicOpen s) a = 0}
        one_mem' := h1 _
        zero_mem' := map_zero _
        add_mem' := fun {a b} ha hb => by
          rw [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_add, ha, hb, add_zero]
        neg_mem' := fun {a} ha => by
          rw [Set.mem_ofPred_eq] at ha ⊢
          rw [map_neg, ha, neg_zero]
        mul_mem' := fun {a b} ha hb => by
          rw [Set.mem_ofPred_eq] at ha hb ⊢
          rw [hmul, ha, hb, mul_zero, mul_zero, add_zero] }
    have hρ : ∀ a, ρ a ∈ S := fun a => by
      have hle : Subring.closure G ≤ S.comap ρ := Subring.closure_le.2 fun g hg => by
        change δ (X.basicOpen s) (X.presheaf.map (homOfLE (X.basicOpen_le s)).op g) = 0
        rw [← hres, hG₀ g hg, map_zero]
      exact hle (hG ▸ Subring.mem_top a)
    let := ρ.toAlgebra
    have : IsLocalization.Away s Γ(X, X.basicOpen s) := hV₀.isLocalization_basicOpen s
    refine ⟨X.basicOpen s, hsW, hxs, ?_⟩
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ :=
      IsLocalization.surj (Submonoid.powers s) (X.presheaf.map (homOfLE hsW).op r)
    have hsn : IsUnit (ρ (s ^ n)) := IsLocalization.map_units Γ(X, X.basicOpen s)
      (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)
    have h0 : δ (X.basicOpen s) (X.presheaf.map (homOfLE hsW).op r * ρ (s ^ n)) = 0 := by
      rw [show X.presheaf.map (homOfLE hsW).op r * ρ (s ^ n) = ρ a from ha]
      exact hρ a
    rw [hmul, show δ (X.basicOpen s) (ρ (s ^ n)) = 0 from hρ _, mul_zero, zero_add] at h0
    exact (hsn.map (f.app (X.basicOpen s)).hom).mul_right_eq_zero.1 h0
  choose V hVW hxV hV using hbasic
  refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf (fun x : W => f ⁻¹ᵁ V x x.2) (f ⁻¹ᵁ W)
    (fun x => homOfLE (f.preimage_mono (hVW x x.2)))
    (fun p hp => Opens.mem_iSup.2 ⟨⟨f p, hp⟩, hxV (f p) hp⟩) _ _ fun x => ?_
  change Y.presheaf.map (homOfLE (f.preimage_mono (hVW x.1 x.2))).op (δ W r) =
    Y.presheaf.map (homOfLE (f.preimage_mono (hVW x.1 x.2))).op 0
  rw [hres (hVW x.1 x.2), hV, map_zero]

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {A T T' : Over (Spec (CommRingCat.of k))}

/-- The derivation of the structure sheaf given by a global vector field. -/
abbrev globalDerivation {X : Over (Spec (CommRingCat.of k))} (Q : vectorFields X ⊤)
    (V : X.left.Opens) : Γ(X.left, V) →+ Γ(X.left, V) :=
  (Q.1.1 ⟨V, le_top⟩).toAddMonoidHom

/-- A global vector field gives a derivation of the structure sheaf. -/
theorem isSheafDerivation_globalDerivation {X : Over (Spec (CommRingCat.of k))}
    (Q : vectorFields X ⊤) : Scheme.Modules.IsSheafDerivation (globalDerivation Q) where
  res {W W'} h r := Q.1.2.1 ⟨W, le_top⟩ ⟨W', le_top⟩ h r
  leibniz W r r' := by
    refine (vectorFields_leibniz Q ⟨W, le_top⟩ r r').trans ?_
    simp [globalDerivation]

/-- A vector field on `A × T` lifts one on `A` if it acts by it on the functions of `A` and kills
those of `T`. -/
structure IsLiftedField (P : vectorFields A ⊤) (Q : vectorFields (A ⊗ T) ⊤) : Prop where
  /-- It acts by the vector field on the functions of `A`. -/
  fst : ∀ {U : A.left.Opens} {V : (A ⊗ T).left.Opens} (h : V ≤ (fst A T).left ⁻¹ᵁ U)
    (a : Γ(A.left, U)), globalDerivation Q V (pullSection (fst A T) h a) =
      pullSection (fst A T) h (P.1.1 ⟨U, le_top⟩ a)
  /-- It kills the functions of `T`. -/
  snd : ∀ {W : T.left.Opens} {V : (A ⊗ T).left.Opens} (h : V ≤ (snd A T).left ⁻¹ᵁ W)
    (r : Γ(T.left, W)), globalDerivation Q V (pullSection (snd A T) h r) = 0

/-- A derivation along a morphism to a product killing the functions of both factors is zero. -/
theorem eq_zero_of_derivation_factors {Z : Scheme.{u}} (f : Z ⟶ (A ⊗ T).left)
    (δ : ∀ W : (A ⊗ T).left.Opens, Γ((A ⊗ T).left, W) →+ Γ(Z, f ⁻¹ᵁ W))
    (hres : ∀ {W W' : (A ⊗ T).left.Opens} (h : W' ≤ W) (r : Γ((A ⊗ T).left, W)),
      Z.presheaf.map (homOfLE (f.preimage_mono h)).op (δ W r) =
        δ W' ((A ⊗ T).left.presheaf.map (homOfLE h).op r))
    (hmul : ∀ (W : (A ⊗ T).left.Opens) (r r' : Γ((A ⊗ T).left, W)),
      δ W (r * r') = f.app W r * δ W r' + f.app W r' * δ W r)
    (hfst : ∀ {U : A.left.Opens} {V : (A ⊗ T).left.Opens} (h : V ≤ (fst A T).left ⁻¹ᵁ U)
      (a : Γ(A.left, U)), δ V (pullSection (fst A T) h a) = 0)
    (hsnd : ∀ {W : T.left.Opens} {V : (A ⊗ T).left.Opens} (h : V ≤ (snd A T).left ⁻¹ᵁ W)
      (r : Γ(T.left, W)), δ V (pullSection (snd A T) h r) = 0)
    (W : (A ⊗ T).left.Opens) (r : Γ((A ⊗ T).left, W)) : δ W r = 0 := by
  refine Scheme.Modules.eq_zero_of_derivation_generators f δ hres hmul (fun z => ?_) W r
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := (CartesianMonoidalCategory.fst A T).left z) trivial
  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := (CartesianMonoidalCategory.snd A T).left z) trivial
  have hgen := closure_range_appLE_union_range_appLE hU hV
    (show IsPullback (CartesianMonoidalCategory.fst A T).left
      (CartesianMonoidalCategory.snd A T).left A.hom T.hom from IsPullback.of_hasPullback _ _) rfl
  refine ⟨_, hgen.1, ⟨hzU, hzV⟩, _, hgen.2, fun r hr => hr.elim ?_ ?_⟩
  · rintro ⟨a, rfl⟩
    exact hfst _ a
  · rintro ⟨a, rfl⟩
    exact hsnd _ a

/-- The lifts are natural in the second factor. -/
theorem IsLiftedField.app_whiskerLeft {P : vectorFields A ⊤} {Q : vectorFields (A ⊗ T) ⊤}
    {Q' : vectorFields (A ⊗ T') ⊤} (hQ : IsLiftedField P Q) (hQ' : IsLiftedField P Q')
    (f : T' ⟶ T) (W : (A ⊗ T).left.Opens) (r : Γ((A ⊗ T).left, W)) :
    globalDerivation Q' ((A ◁ f).left ⁻¹ᵁ W) ((A ◁ f).left.app W r) =
      (A ◁ f).left.app W (globalDerivation Q W r) := by
  let g := (A ◁ f).left
  have key := eq_zero_of_derivation_factors g
    (fun W => (globalDerivation Q' (g ⁻¹ᵁ W)).comp (g.app W).hom.toAddMonoidHom -
      (g.app W).hom.toAddMonoidHom.comp (globalDerivation Q W))
    (fun {W W'} h r => by
      have hnat : ∀ x, (A ⊗ T').left.presheaf.map (homOfLE (g.preimage_mono h)).op (g.app W x) =
          g.app W' ((A ⊗ T).left.presheaf.map (homOfLE h).op x) := fun x =>
        (ConcreteCategory.congr_hom (g.naturality (homOfLE h).op) x).symm
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_coe, map_sub]
      rw [(isSheafDerivation_globalDerivation Q').res, hnat, hnat,
        (isSheafDerivation_globalDerivation Q).res])
    (fun W r r' => by
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_coe, map_mul, map_add, (isSheafDerivation_globalDerivation Q').leibniz,
        (isSheafDerivation_globalDerivation Q).leibniz]
      ring)
    (fun {U V} h a => by
      have e : ∀ a, g.app V (pullSection (CartesianMonoidalCategory.fst A T) h a) =
          pullSection (CartesianMonoidalCategory.fst A T') (U := U) (V := g ⁻¹ᵁ V)
            (show g ⁻¹ᵁ V ≤ (CartesianMonoidalCategory.fst A T').left ⁻¹ᵁ U by
              rw [← whiskerLeft_fst A f]; exact g.preimage_mono h) a := fun a => by
        refine (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE g) _).trans ?_
        refine (ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE g _ U V _ h le_rfl) a).trans ?_
        simp only [pullSection, g, ← Over.comp_left, whiskerLeft_fst]
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_coe, e, hQ.fst h, hQ'.fst, sub_self])
    (fun {U V} h a => by
      have e : g.app V (pullSection (CartesianMonoidalCategory.snd A T) h a) =
          pullSection (CartesianMonoidalCategory.snd A T') (U := f.left ⁻¹ᵁ U) (V := g ⁻¹ᵁ V)
            (show g ⁻¹ᵁ V ≤ (CartesianMonoidalCategory.snd A T').left ⁻¹ᵁ (f.left ⁻¹ᵁ U) by
              rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, ← whiskerLeft_snd A f]
              exact g.preimage_mono h) (f.left.app U a) := by
        refine (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE g) _).trans ?_
        refine (ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE g _ U V _ h le_rfl) a).trans ?_
        rw [Scheme.Hom.app_eq_appLE f.left]
        change _ = ((f.left.appLE U (f.left ⁻¹ᵁ U) le_rfl) ≫
          (CartesianMonoidalCategory.snd A T').left.appLE _ _ _) a
        rw [Scheme.Hom.appLE_comp_appLE]
        simp only [g, ← Over.comp_left, whiskerLeft_snd]
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_coe, e, hQ.snd h, hQ'.snd, map_zero, sub_self])
    W r
  exact sub_eq_zero.1 key

/-- Lifts of commuting vector fields commute. -/
theorem IsLiftedField.comm {P P' : vectorFields A ⊤} {Q Q' : vectorFields (A ⊗ T) ⊤}
    (hQ : IsLiftedField P Q) (hQ' : IsLiftedField P' Q') (hP : vectorFieldBracket P P' = 0)
    (W : (A ⊗ T).left.Opens) (r : Γ((A ⊗ T).left, W)) :
    globalDerivation Q W (globalDerivation Q' W r) =
      globalDerivation Q' W (globalDerivation Q W r) := by
  have hP' : ∀ (U : A.left.Opens) (a : Γ(A.left, U)),
      P.1.1 ⟨U, le_top⟩ (P'.1.1 ⟨U, le_top⟩ a) = P'.1.1 ⟨U, le_top⟩ (P.1.1 ⟨U, le_top⟩ a) :=
    fun U a => sub_eq_zero.1
      (congrArg (fun B : vectorFields A ⊤ => B.1.1 ⟨U, le_top⟩ a) hP)
  have key := eq_zero_of_derivation_factors (𝟙 (A ⊗ T).left)
    (fun W => (globalDerivation Q W).comp (globalDerivation Q' W) -
      (globalDerivation Q' W).comp (globalDerivation Q W))
    (fun {W W'} h r => by
      change (A ⊗ T).left.presheaf.map (homOfLE h).op
          (globalDerivation Q W (globalDerivation Q' W r) -
            globalDerivation Q' W (globalDerivation Q W r)) =
        globalDerivation Q W' (globalDerivation Q' W' _) -
          globalDerivation Q' W' (globalDerivation Q W' _)
      rw [map_sub, (isSheafDerivation_globalDerivation Q).res,
        (isSheafDerivation_globalDerivation Q').res, (isSheafDerivation_globalDerivation Q').res,
        (isSheafDerivation_globalDerivation Q).res])
    (fun W r r' => by
      change globalDerivation Q W (globalDerivation Q' W (r * r')) -
          globalDerivation Q' W (globalDerivation Q W (r * r')) =
        r * (globalDerivation Q W (globalDerivation Q' W r') -
          globalDerivation Q' W (globalDerivation Q W r')) +
        r' * (globalDerivation Q W (globalDerivation Q' W r) -
          globalDerivation Q' W (globalDerivation Q W r))
      simp only [map_add, (isSheafDerivation_globalDerivation Q').leibniz,
        (isSheafDerivation_globalDerivation Q).leibniz]
      ring)
    (fun {U V} h a => by
      change globalDerivation Q V (globalDerivation Q' V (pullSection _ h a)) -
        globalDerivation Q' V (globalDerivation Q V (pullSection _ h a)) = 0
      rw [hQ'.fst h, hQ.fst h, hQ.fst h, hQ'.fst h, hP', sub_self])
    (fun {U V} h a => by
      change globalDerivation Q V (globalDerivation Q' V (pullSection _ h a)) -
        globalDerivation Q' V (globalDerivation Q V (pullSection _ h a)) = 0
      rw [hQ'.snd h, hQ.snd h, map_zero, map_zero, sub_self])
    W r
  exact sub_eq_zero.1 key

variable [GrpObj A]

set_option maxHeartbeats 2000000 in
-- morphisms into a product are slow to unify
/-- An invariant vector field lifts to the product. -/
theorem exists_isLiftedField (v : TangentVector k A) {P : vectorFields A ⊤}
    (hP : ∀ (U : A.left.Opens) (hU : IsAffineOpen U) (a : Γ(A.left, U)),
      haveI := isOpenImmersion_affineChart hU
      P.1.1 ⟨U, le_top⟩ a = invariantDerivation (B := Γ(A.left, U)) (affineChart hU) v a) :
    ∃ Q : vectorFields (A ⊗ T) ⊤, IsLiftedField P Q := by
  let X := A ⊗ T
  let C : X.left.Opens → CommAlgCat.{u} k := fun V => CommAlgCat.of k Γ(X.left, V)
  let pt : ∀ (V : X.left.Opens) (hV : IsAffineOpen V),
      (algSpec (CommRingCat.of k)).obj (op (C V)) ⟶ X := fun V hV => affineChart hV
  have hptmono : ∀ V hV, IsOpenImmersion (pt V hV).left := fun V hV =>
    isOpenImmersion_affineChart hV
  let g : ∀ (V : X.left.Opens) (hV : IsAffineOpen V),
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(X.left, V)[ε])) ⟶ X := fun V hV =>
    specMap (inlAlgHom k Γ(X.left, V) Γ(X.left, V)) ≫ pt V hV
  let f : ∀ (V : X.left.Opens) (hV : IsAffineOpen V),
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(X.left, V)[ε])) ⟶ X := fun V hV =>
    tangentTranslate (specMap (dualNumberMap (Algebra.ofId k Γ(X.left, V)))) v (g V hV)
  have hlift : ∀ V hV, ∃ φ : Γ(X.left, V) →ₐ[k] Γ(X.left, V)[ε],
      specMap φ ≫ pt V hV = f V hV := fun V hV => by
    obtain ⟨φ, hφ⟩ := exists_affineChart_factor (A := CommAlgCat.of k Γ(X.left, V)[ε]) hV (f V hV)
      fun x => by
        change x ∈ (f V hV).left ⁻¹ᵁ V
        rw [preimage_tangentTranslate]
        change (g V hV).left x ∈ V
        exact hV.range_fromSpec.le ⟨_, rfl⟩
    exact ⟨φ.hom, hφ⟩
  choose φ hφ using hlift
  have hinj : ∀ (V : X.left.Opens) (hV : IsAffineOpen V) {S : Type u} [CommRing S] [Algebra k S]
      (a b : Γ(X.left, V) →ₐ[k] S), specMap a ≫ pt V hV = specMap b ≫ pt V hV → a = b :=
    fun V hV S _ _ a b h => by
      have := hptmono V hV
      exact specMap_injective (Over.OverMorphism.ext
        ((cancel_mono (pt V hV).left).1 (congrArg CommaMorphism.left h)))
  have hres : ∀ {V V' : X.left.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (h : V' ≤ V),
      specMap (restrictSections X h) ≫ pt V hV = pt V' hV' := fun hV hV' h =>
    specMap_restrictSections_affineChart hV hV' h
  have hfst : ∀ V hV r, (φ V hV r).fst = r := fun V hV r => by
    have e₁ : specMap (fstHom k Γ(X.left, V) Γ(X.left, V)) ≫ g V hV = pt V hV := by
      rw [← Category.assoc, ← specMap_comp]
      exact (congrArg (· ≫ pt V hV) ((algSpec (CommRingCat.of k)).map_id _)).trans
        (Category.id_comp _)
    have e₂ : specMap (fstHom k Γ(X.left, V) Γ(X.left, V)) ≫
        specMap (dualNumberMap (Algebra.ofId k Γ(X.left, V))) ≫ v.1 = 1 := by
      rw [← Category.assoc, ← specMap_comp]
      exact specMap_comp_tangent_of_eps_eq_zero v _ (by simp [dualNumberMap])
    refine DFunLike.congr_fun (hinj V hV ((fstHom k _ _).comp (φ V hV)) (AlgHom.id k _) ?_) r
    rw [specMap_comp, Category.assoc, hφ]
    refine Eq.trans ?_ (((congrArg (· ≫ pt V hV)
      ((algSpec (CommRingCat.of k)).map_id _)).trans (Category.id_comp _)).symm)
    simp only [f, tangentTranslate]
    ext1
    · rw [Category.assoc, lift_fst, MonObj.comp_mul, e₂, _root_.mul_one, ← Category.assoc, e₁]
    · rw [Category.assoc, lift_snd, ← Category.assoc, e₁]
  let d : ∀ V : X.left.Opens, IsAffineOpen V → V ≤ ⊤ →
      Derivation k Γ(X.left, V) Γ(X.left, V) := fun V hV _ =>
    derivationOfLift (A := Γ(X.left, V)) (φ V hV) (hfst V hV)
  have hd : ∀ V hV h r, d V hV h r = (φ V hV r).snd := fun _ _ _ _ => rfl
  obtain ⟨Q, hQ⟩ := exists_vectorField_of_affine (X := X) ⊤ d fun W W' hW hW' hWU h s => by
    let ρ := restrictSections X h
    have e₁ : (dualNumberMap ρ).comp (φ W hW) = (φ W' hW').comp ρ := by
      refine hinj W hW _ _ ?_
      rw [specMap_comp, specMap_comp, Category.assoc, Category.assoc, hφ, hres hW hW' h, hφ]
      simp only [f, comp_tangentTranslate]
      congr 1
      · rw [← specMap_comp]
        congr 1
        exact AlgHom.ext fun a => TrivSqZeroExt.ext (by simp [dualNumberMap, ρ])
          (by simp [dualNumberMap])
      · simp only [g]
        rw [← Category.assoc, ← specMap_comp, ← hres hW hW' h, ← Category.assoc, ← specMap_comp]
        congr 2
        exact AlgHom.ext fun a => TrivSqZeroExt.ext (by simp [dualNumberMap, ρ])
          (by simp [dualNumberMap])
    have e := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e₁ s)
    simpa [hd, dualNumberMap] using e
  have hQd : ∀ (V : X.left.Opens) (hV : IsAffineOpen V) (r : Γ(X.left, V)),
      globalDerivation Q V r = (φ V hV r).snd := fun V hV r => hQ V hV le_top r
  have hloc : ∀ {V : X.left.Opens} {r r' : Γ(X.left, V)},
      (∀ z ∈ V, ∃ (V₁ : X.left.Opens) (h₁ : V₁ ≤ V), IsAffineOpen V₁ ∧ z ∈ V₁ ∧
        X.left.presheaf.map (homOfLE h₁).op r = X.left.presheaf.map (homOfLE h₁).op r') →
      r = r' := fun {V r r'} h => by
    choose V₁ h₁ _ hz₁ he using h
    exact TopCat.Sheaf.eq_of_locally_eq' X.left.sheaf (fun z : V => V₁ z.1 z.2) V
      (fun z => homOfLE (h₁ z.1 z.2)) (fun z hz => Opens.mem_iSup.2 ⟨⟨z, hz⟩, hz₁ z hz⟩) _ _
      fun z => he z.1 z.2
  have hD := isSheafDerivation_globalDerivation Q
  refine ⟨Q, ⟨fun {U V} h a => hloc fun z hz => ?_, fun {W V} h r => hloc fun z hz => ?_⟩⟩
  · obtain ⟨U₁, hU₁, hzU₁, hU₁U⟩ := exists_isAffineOpen_mem_and_subset (U := U)
      (x := (CartesianMonoidalCategory.fst A T).left z) (h hz)
    obtain ⟨V₁, hV₁, hzV₁, hV₁V⟩ := exists_isAffineOpen_mem_and_subset
      (U := V ⊓ (CartesianMonoidalCategory.fst A T).left ⁻¹ᵁ U₁) (x := z) ⟨hz, hzU₁⟩
    have h₁ : V₁ ≤ (CartesianMonoidalCategory.fst A T).left ⁻¹ᵁ U₁ := hV₁V.trans inf_le_right
    refine ⟨V₁, hV₁V.trans inf_le_left, hV₁, hzV₁, ?_⟩
    have hmap : ∀ a, X.left.presheaf.map (homOfLE (hV₁V.trans inf_le_left)).op
        (pullSection (CartesianMonoidalCategory.fst A T) h a) =
          pullSection (CartesianMonoidalCategory.fst A T) h₁ (restrictSections A hU₁U a) :=
      fun a => (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ h _) a).trans
        (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ h₁ (homOfLE hU₁U).op) a).symm
    rw [hD.res]
    refine (congrArg (globalDerivation Q V₁) (hmap a)).trans
      ((hQd V₁ hV₁ _).trans (Eq.trans ?_ (hmap _).symm))
    refine Eq.trans ?_ (congrArg (pullSection _ h₁)
      ((hP U₁ hU₁ (restrictSections A hU₁U a)).symm.trans
        (P.1.2.1 ⟨U, le_top⟩ ⟨U₁, le_top⟩ hU₁U a).symm))
    let π := pullSectionAlgHom (CartesianMonoidalCategory.fst A T) h₁
    let jU : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(A.left, U₁))) ⟶ A :=
      affineChart hU₁
    have : IsOpenImmersion jU.left := isOpenImmersion_affineChart hU₁
    obtain ⟨Φ, hΦ, hΦe⟩ := point_mul_tangentPoint v jU
      ((inlAlgHom k Γ(X.left, V₁) Γ(X.left, V₁)).comp π)
      (dualNumberMap (Algebra.ofId k Γ(X.left, V₁)))
    have key : specMap ((φ V₁ hV₁).comp π) ≫ jU = specMap Φ ≫ jU := by
      have e₀ : specMap π ≫ jU = pt V₁ hV₁ ≫ CartesianMonoidalCategory.fst A T :=
        (affineChart_comp_eq _ hU₁ hV₁ h₁).symm
      rw [hΦe, specMap_comp, specMap_comp, Category.assoc, Category.assoc, e₀, ← Category.assoc,
        hφ, ← Category.assoc]
      simp only [f, g, tangentTranslate, lift_fst]
    have e := congrArg (fun f => (f (restrictSections A hU₁U a)).snd) (specMap_injective
      (Over.OverMorphism.ext ((cancel_mono jU.left).1 (congrArg CommaMorphism.left key))))
    change (φ V₁ hV₁ (π (restrictSections A hU₁U a))).snd =
      (Φ (restrictSections A hU₁U a)).snd at e
    refine e.trans ?_
    simp [hΦ, dualNumberMap]
    rfl
  · obtain ⟨W₁, hW₁, hzW₁, hW₁W⟩ := exists_isAffineOpen_mem_and_subset (U := W)
      (x := (CartesianMonoidalCategory.snd A T).left z) (h hz)
    obtain ⟨V₁, hV₁, hzV₁, hV₁V⟩ := exists_isAffineOpen_mem_and_subset
      (U := V ⊓ (CartesianMonoidalCategory.snd A T).left ⁻¹ᵁ W₁) (x := z) ⟨hz, hzW₁⟩
    have h₁ : V₁ ≤ (CartesianMonoidalCategory.snd A T).left ⁻¹ᵁ W₁ := hV₁V.trans inf_le_right
    refine ⟨V₁, hV₁V.trans inf_le_left, hV₁, hzV₁, ?_⟩
    have hmap : X.left.presheaf.map (homOfLE (hV₁V.trans inf_le_left)).op
        (pullSection (CartesianMonoidalCategory.snd A T) h r) =
          pullSection (CartesianMonoidalCategory.snd A T) h₁ (restrictSections T hW₁W r) :=
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ h _) r).trans
        (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ h₁ (homOfLE hW₁W).op) r).symm
    rw [hD.res, map_zero]
    refine (congrArg (globalDerivation Q V₁) hmap).trans ((hQd V₁ hV₁ _).trans ?_)
    let π := pullSectionAlgHom (CartesianMonoidalCategory.snd A T) h₁
    let jW : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(T.left, W₁))) ⟶ T :=
      affineChart hW₁
    have : IsOpenImmersion jW.left := isOpenImmersion_affineChart hW₁
    have key : specMap ((φ V₁ hV₁).comp π) ≫ jW =
        specMap ((inlAlgHom k Γ(X.left, V₁) Γ(X.left, V₁)).comp π) ≫ jW := by
      have e₀ : specMap π ≫ jW = pt V₁ hV₁ ≫ CartesianMonoidalCategory.snd A T :=
        (affineChart_comp_eq _ hW₁ hV₁ h₁).symm
      rw [specMap_comp, specMap_comp, Category.assoc, Category.assoc, e₀, ← Category.assoc,
        hφ, ← Category.assoc]
      simp only [f, g, tangentTranslate, lift_snd]
    have e := congrArg (fun f => (f (restrictSections T hW₁W r)).snd) (specMap_injective
      (Over.OverMorphism.ext ((cancel_mono jW.left).1 (congrArg CommaMorphism.left key))))
    change (φ V₁ hV₁ (π (restrictSections T hW₁W r))).snd =
      (inl (π (restrictSections T hW₁W r)) : Γ(X.left, V₁)[ε]).snd at e
    exact e.trans (snd_inl _ _)

end ClassicalLanglands

end
