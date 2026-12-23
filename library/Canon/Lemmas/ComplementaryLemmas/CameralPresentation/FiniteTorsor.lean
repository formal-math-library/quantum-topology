import Canon.AlgebraicGeometry.Hitchin.Map
import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.BaseChange
import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Torsor

/-!
# Torsors under finite groups from free actions

Let a finite group act on a scheme over a base. If the action is free and the structure morphism is
the quotient, then the scheme is a torsor over the base. On affine schemes the structure morphism is
the quotient as soon as the functions on the base are the invariant functions.

## Main results

* `ComplementaryLemmas.CameralPresentation.isInvariantQuotient_specMap`: quotients of affine schemes.
* `ComplementaryLemmas.CameralPresentation.isFiniteGroupTorsor_of_isFreeAction`: free actions give torsors.
* `ComplementaryLemmas.CameralPresentation.isFiniteGroupTorsor_pullback`: torsors over an open.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

namespace ComplementaryLemmas.CameralPresentation

section Affine

variable {X Y : Scheme.{u}} {G : Type*} [Group G] {σ : G →* Aut X} {q : X ⟶ Y}

/-- An invariant section over a basic open at an invariant function is a fraction of invariant
functions. -/
theorem exists_invariant_fraction [Finite G] [IsAffine X] (hT : IsStableOpen σ (⊤ : X.Opens))
    {f : Γ(X, ⊤)} (hf : f ∈ hT.invariantSections) {D : X.Opens} (hD : X.basicOpen f = D)
    (hDσ : IsStableOpen σ D) {s : Γ(X, D)} (hs : s ∈ hDσ.invariantSections) :
    ∃ (n : ℕ), ∃ b ∈ hT.invariantSections,
      s * X.presheaf.map (homOfLE le_top).op f ^ n = X.presheaf.map (homOfLE le_top).op b := by
  subst hD
  let := (IsStableOpen.resInvariant hT hDσ (X.basicOpen_le f)).toAlgebra
  have := hT.isLocalization_invariantSections (isAffineOpen_top X) ⟨f, hf⟩
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (⟨f, hf⟩ : hT.invariantSections)
    (⟨s, hs⟩ : hDσ.invariantSections)
  exact ⟨n, b, b.2, congrArg Subtype.val hb⟩

/-- A function vanishing on a basic open is killed by a power. -/
theorem exists_pow_mul_eq_zero [IsAffine X] {f c : Γ(X, ⊤)} {D : X.Opens} (hD : X.basicOpen f = D)
    (hc : X.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op c = 0) : ∃ n : ℕ, f ^ n * c = 0 := by
  subst hD
  exact exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen X (isAffineOpen_top X) _ _
    hc

/-- An invariant morphism of affine schemes is the quotient by a finite group if the functions on
the target are the invariant functions on the source. -/
theorem isInvariantQuotient_of_isAffine [Finite G] [IsAffine X] [IsAffine Y]
    (hinv : ∀ g : G, (σ g).hom ≫ q = q) (hinj : Function.Injective q.appTop)
    (hfix : ∀ s : Γ(X, ⊤), (∀ g : G, (σ g).hom.appTop s = s) → ∃ t, q.appTop t = s) :
    IsInvariantQuotient σ q := by
  have hT : IsStableOpen σ (⊤ : X.Opens) := isStableOpen_preimage σ hinv ⊤
  have htop (g : G) : hT.translate g = (σ g).hom.appTop := by
    rw [IsStableOpen.translate, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  have key (a : Γ(Y, ⊤)) : Function.Injective (q.app (Y.basicOpen a)) ∧
      ∀ s ∈ (isStableOpen_preimage σ hinv (Y.basicOpen a)).invariantSections,
        ∃ t, q.app (Y.basicOpen a) t = s := by
    let V := Y.basicOpen a
    have hD : X.basicOpen (q.appTop a) = q ⁻¹ᵁ V := (Scheme.preimage_basicOpen q a).symm
    have hf : q.appTop a ∈ hT.invariantSections := IsStableOpen.mem_invariantSections.2 fun g => by
      rw [htop, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hinv g]
    have hnat (c : Γ(Y, ⊤)) : q.app V (Y.presheaf.map (homOfLE le_top).op c) =
        X.presheaf.map (homOfLE le_top).op (q.appTop c) := by
      simp only [← CommRingCat.comp_apply, Scheme.Hom.naturality]
      rfl
    have hloc := (isAffineOpen_top Y).isLocalization_basicOpen a
    have hunit : IsUnit (Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op a) :=
      IsLocalization.Away.algebraMap_isUnit (S := Γ(Y, V)) a
    refine ⟨(injective_iff_map_eq_zero (q.app V).hom).2 fun t ht => ?_, fun s hs => ?_⟩
    · obtain ⟨n, c, hc⟩ : ∃ (n : ℕ) (c : Γ(Y, ⊤)),
          t * Y.presheaf.map (homOfLE le_top).op a ^ n = Y.presheaf.map (homOfLE le_top).op c :=
        IsLocalization.Away.surj a t
      obtain ⟨m, hm⟩ := exists_pow_mul_eq_zero hD (c := q.appTop c) (by
        rw [← hnat, ← hc, map_mul]
        exact (congrArg (· * _) ht).trans (zero_mul _))
      have h0 : a ^ m * c = 0 := hinj (by rw [map_mul, map_pow, hm, map_zero])
      refine (hunit.pow n).mul_left_eq_zero.1 (hc.trans ((hunit.pow m).mul_right_eq_zero.1 ?_))
      rw [← map_pow, ← map_mul, h0, map_zero]
    · obtain ⟨n, b, hb, hsb⟩ := exists_invariant_fraction hT hf hD _ hs
      obtain ⟨c, rfl⟩ := hfix b fun g => by
        rw [← htop, IsStableOpen.mem_invariantSections.1 hb g]
      obtain ⟨v, hv⟩ := hunit.pow n
      refine ⟨(Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op c : Γ(Y, V)) * ↑v⁻¹, ?_⟩
      have hu : IsUnit (q.app V v) := v.isUnit.map (q.app V).hom
      refine hu.mul_right_cancel ?_
      rw [← map_mul, Units.inv_mul_cancel_right, hnat, ← hsb, hv, map_pow, hnat]
  refine isInvariantQuotient_of_basis σ hinv inferInstance
    (fun V => ∃ a : Γ(Y, ⊤), V = Y.basicOpen a) (fun W y hy => ?_) ?_ ?_
  · obtain ⟨a, haW, hya⟩ := (isAffineOpen_top Y).exists_basicOpen_le (V := W) ⟨y, hy⟩ trivial
    exact ⟨_, ⟨a, rfl⟩, hya, haW⟩
  · rintro _ ⟨a, rfl⟩
    exact (key a).1
  · rintro _ ⟨a, rfl⟩
    exact (key a).2

/-- **The quotient of an affine scheme by a finite group**: the spectrum of a ring maps to the
spectrum of the invariants as its quotient by the group. -/
theorem isInvariantQuotient_specMap [Finite G] {A B : CommRingCat.{u}} {f : A ⟶ B}
    {ρ : G →* Aut (Spec B)} {τ : G → (B ⟶ B)} (hτ : ∀ g, (ρ g).hom = Spec.map (τ g))
    (hinv : ∀ g, f ≫ τ g = f) (hinj : Function.Injective f)
    (hfix : ∀ b : B, (∀ g, τ g b = b) → ∃ a, f a = b) : IsInvariantQuotient ρ (Spec.map f) := by
  have hA := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom
  have hB := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom
  have hf (t : Γ(Spec A, ⊤)) : (Scheme.ΓSpecIso B).hom ((Spec.map f).appTop t) =
      f ((Scheme.ΓSpecIso A).hom t) := by
    simp only [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
  refine isInvariantQuotient_of_isAffine (fun g => by rw [hτ, ← Spec.map_comp, hinv])
    (fun t t' h => hA.1 (hinj ?_)) fun s hs => ?_
  · rw [← hf, h, hf]
  · obtain ⟨a, ha⟩ := hfix ((Scheme.ΓSpecIso B).hom s) fun g => by
      conv_rhs => rw [← hs g, hτ]
      simp only [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
    obtain ⟨t, rfl⟩ := hA.2 a
    exact ⟨t, hB.1 ((hf t).trans ha)⟩

end Affine

section Torsor

variable {B B' : Scheme.{u}} {W : Type*} [Group W] [Finite W] {E : Action (Over B) W}

variable (E) in
/-- The action of the group on the underlying scheme. -/
noncomputable abbrev schemeAction : W →* Aut E.V.left :=
  ((Over.forget B).mapAut E.V).comp E.ρAut

/-- A free action of a finite group makes a scheme a torsor over its quotient. -/
theorem isFiniteGroupTorsor_of_isFreeAction
    (hq : IsInvariantQuotient (schemeAction E) E.V.hom) (hσ : IsFreeAction (schemeAction E)) :
    IsFiniteGroupTorsor E := by
  have := hq.etale_of_isFreeAction hσ
  have := hq.isIso_graphsMap hσ
  refine ⟨⟨hq.surjective⟩, inferInstance, inferInstance, ?_⟩
  have h : shearMap E = graphsMap hq.comp_eq ≫ (pullbackSymmetry _ _).hom := by
    refine Sigma.hom_ext _ _ fun w => ?_
    rw [shearMap, graphsMap, colimit.ι_desc, colimit.ι_desc_assoc]
    apply pullback.hom_ext <;> simp only [Category.assoc, Cofan.mk_pt, Cofan.mk_ι_app,
      pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_snd _ _ _).symm
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_fst _ _ _).symm
  rw [h]
  infer_instance

/-- Over a flat scheme over which the group acts freely, the quotient by a finite group is a
torsor. -/
theorem isFiniteGroupTorsor_pullback (hq : IsInvariantQuotient (schemeAction E) E.V.hom)
    (f : B' ⟶ B) [Flat f]
    (hf : ∀ w : W, w ≠ 1 → ∀ (K : Type u) [Field K] (x : Spec (.of K) ⟶ E.V.left)
      (y : Spec (.of K) ⟶ B'), x ≫ E.V.hom = y ≫ f → x ≫ (E.ρ w).left ≠ x) :
    IsFiniteGroupTorsor (((Over.pullback f).mapAction W).obj E) := by
  refine isFiniteGroupTorsor_of_isFreeAction
    (hq.of_isPullback (IsPullback.of_hasPullback E.V.hom f) _ (fun w => ?_) fun w => ?_)
    fun w hw K _ (p : Spec (.of K) ⟶ pullback E.V.hom f) hp => ?_
  · exact Over.w (((((Over.pullback f).mapAction W).obj E).ρ w))
  · exact pullback.lift_fst _ _ _
  · refine hf w hw K (p ≫ pullback.fst E.V.hom f) (p ≫ pullback.snd E.V.hom f)
      (by rw [Category.assoc, Category.assoc, pullback.condition]) ?_
    refine Eq.trans ?_ (congrArg (· ≫ pullback.fst E.V.hom f) hp)
    exact (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (pullback.lift_fst _ _ _).symm).trans
      (Category.assoc _ _ _).symm)

end Torsor

end ComplementaryLemmas.CameralPresentation
