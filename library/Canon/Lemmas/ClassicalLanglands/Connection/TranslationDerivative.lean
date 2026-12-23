import Canon.Lemmas.ClassicalLanglands.Connection.LiftedField
import Canon.Lemmas.ClassicalLanglands.Connection.Seesaw

/-!
# The derivative given by invariance under an infinitesimal translation

Let `A` be a group scheme, `X = A × T` and `g : X × Spec k[ε] → X` the projection. Functions on
`g⁻¹ V` are uniquely `g^* a + ε g^* b` for affine `V`, and translating `g` by `ε v` adds
`ε g^* (Q r)` to the pullback of `r`, `Q` the lift of the invariant field of `v`. Hence an
identification of the two pullbacks of an invertible module gives a derivative along `Q`: if it
sends a generator `e` to `(u₀ + ε u₁) e` then the derivative of `e` is `(u₁ / u₀) e`.

## Main results

* `ClassicalLanglands.appLE_tangentTranslate`: pullback of a function by the translate.
* `ClassicalLanglands.exists_eq_app_add_eps_mul`, `ClassicalLanglands.eq_of_app_add_eps_mul`.
* `ClassicalLanglands.exists_isDerivativeAlong_of_iso_pullback_tangentTranslate`: the derivative.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry Limits

open scoped DualNumber

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- Natural maps of rings of functions agreeing on generators of the functions on affine opens
covering the scheme are equal. -/
theorem Scheme.ringHom_eq_of_generators (g : Y ⟶ X)
    (F G : ∀ W : X.Opens, Γ(X, W) →+* Γ(Y, g ⁻¹ᵁ W))
    (hF : ∀ {W W' : X.Opens} (h : W' ≤ W) (r : Γ(X, W)),
      Y.presheaf.map (homOfLE (g.preimage_mono h)).op (F W r) =
        F W' (X.presheaf.map (homOfLE h).op r))
    (hG : ∀ {W W' : X.Opens} (h : W' ≤ W) (r : Γ(X, W)),
      Y.presheaf.map (homOfLE (g.preimage_mono h)).op (G W r) =
        G W' (X.presheaf.map (homOfLE h).op r))
    (hgen : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ∃ S : Set Γ(X, V),
      Subring.closure S = ⊤ ∧ ∀ r ∈ S, F V r = G V r)
    (W : X.Opens) (r : Γ(X, W)) : F W r = G W r := by
  have hbasic : ∀ x ∈ W, ∃ (V : X.Opens) (_ : V ≤ W), x ∈ V ∧ F V = G V := by
    intro x hxW
    obtain ⟨V, hV, hxV, S, hS, hFG⟩ := hgen x
    obtain ⟨s, hsW, hxs⟩ := hV.exists_basicOpen_le ⟨x, hxW⟩ hxV
    let := hV.isLocalization_basicOpen s
    refine ⟨X.basicOpen s, hsW, hxs, IsLocalization.ringHom_ext (Submonoid.powers s) ?_⟩
    have e : F V = G V := RingHom.ext fun a =>
      RingHom.eqOn_set_closure (f := F V) (g := G V) hFG (hS ▸ Subring.mem_top a)
    exact RingHom.ext fun a => ((hF (X.basicOpen_le s) a).symm.trans
      ((congrArg _ (DFunLike.congr_fun e a)).trans (hG (X.basicOpen_le s) a)) :)
  choose V hVW hxV hV using hbasic
  refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf (fun x : W => g ⁻¹ᵁ V x x.2) (g ⁻¹ᵁ W)
    (fun x => homOfLE (g.preimage_mono (hVW x x.2)))
    (fun p hp => Opens.mem_iSup.2 ⟨⟨g p, hp⟩, hxV (g p) hp⟩) _ _ fun x => ?_
  exact (hF (hVW x.1 x.2) r).trans
    ((DFunLike.congr_fun (hV x.1 x.2) _).trans (hG (hVW x.1 x.2) r).symm)

/-- A morphism factoring through the chart of an affine open pulls functions back along the map
of rings. -/
theorem IsAffineOpen.appLE_SpecMap_fromSpec {U : X.Opens} (hU : IsAffineOpen U) {R : CommRingCat}
    (φ : Γ(X, U) ⟶ R) (h : (⊤ : (Spec R).Opens) ≤ (Spec.map φ ≫ hU.fromSpec) ⁻¹ᵁ U) :
    (Spec.map φ ≫ hU.fromSpec).appLE U ⊤ h ≫ (Scheme.ΓSpecIso R).hom = φ := by
  have e : hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(X, U)).inv := by
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    exact (congrArg (_ ≫ ·) ((congrArg _ (Subsingleton.elim _ (𝟙 _))).trans
      ((Spec Γ(X, U)).presheaf.map_id _))).trans (Category.comp_id _)
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map φ) hU.fromSpec U ⊤ ⊤
    hU.fromSpec_preimage_self.ge le_top, e, Category.assoc, Iso.inv_comp_eq]
  rw [← Scheme.ΓSpecIso_naturality φ]
  simp [Scheme.Hom.appLE, Scheme.Hom.appTop]

end AlgebraicGeometry

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k]

variable (k) in
/-- The dual numbers as a scheme over the base. -/
abbrev dualSpec : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k[ε]))

/-- The pullback of `ε`, restricted to an open. -/
abbrev epsOn {Y : Over (Spec (CommRingCat.of k))} (τ : Y ⟶ dualSpec k) (W : Y.left.Opens) :
    Γ(Y.left, W) :=
  Y.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (epsSection τ)

/-- The pullback of `ε` squares to zero. -/
theorem epsOn_mul_self {Y : Over (Spec (CommRingCat.of k))} (τ : Y ⟶ dualSpec k)
    (W : Y.left.Opens) : epsOn τ W * epsOn τ W = 0 := by
  have e : (Scheme.ΓSpecIso (CommRingCat.of k[ε])).inv ε *
      (Scheme.ΓSpecIso (CommRingCat.of k[ε])).inv ε = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  rw [epsOn, ← map_mul, ← map_zero (Y.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom]
  exact congrArg _ ((map_mul τ.left.appTop.hom _ _).symm.trans ((congrArg _ e).trans (map_zero _)))

/-- The pullback of `ε` restricts to itself. -/
theorem map_epsOn {Y : Over (Spec (CommRingCat.of k))} (τ : Y ⟶ dualSpec k)
    {W W' : Y.left.Opens} (h : W' ≤ W) :
    Y.left.presheaf.map (homOfLE h).op (epsOn τ W) = epsOn τ W' := by
  rw [epsOn, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

section Translate

variable {A T Y : Over (Spec (CommRingCat.of k))} [GrpObj A] (τ : Y ⟶ dualSpec k)
  (v : TangentVector k A) (g : Y ⟶ A ⊗ T)

/-- The translate of a point pulls a function `r` back to `g^* r + ε g^* (Q r)`, `Q` the lift of
the invariant field of the tangent vector. -/
theorem appLE_tangentTranslate {P : vectorFields A ⊤}
    (hP : ∀ (U : A.left.Opens) (hU : IsAffineOpen U) (a : Γ(A.left, U)),
      haveI := isOpenImmersion_affineChart hU
      P.1.1 ⟨U, le_top⟩ a = invariantDerivation (B := Γ(A.left, U)) (affineChart hU) v a)
    {Q : vectorFields (A ⊗ T) ⊤} (hQ : IsLiftedField P Q) (W : (A ⊗ T).left.Opens)
    (r : Γ((A ⊗ T).left, W)) :
    (tangentTranslate τ v g).left.appLE W (g.left ⁻¹ᵁ W)
        (preimage_tangentTranslate τ v g W).ge r =
      g.left.app W r + epsOn τ (g.left ⁻¹ᵁ W) * g.left.app W (globalDerivation Q W r) := by
  let f := tangentTranslate τ v g
  have hfg := fun W => (preimage_tangentTranslate τ v g W).ge
  have hD := isSheafDerivation_globalDerivation Q
  have hnat : ∀ {W W' : (A ⊗ T).left.Opens} (h : W' ≤ W) (r : Γ((A ⊗ T).left, W)),
      Y.left.presheaf.map (homOfLE (g.left.preimage_mono h)).op (g.left.app W r) =
        g.left.app W' ((A ⊗ T).left.presheaf.map (homOfLE h).op r) := fun h r =>
    (ConcreteCategory.congr_hom (g.left.naturality (homOfLE h).op) r).symm
  let F := fun W => (f.left.appLE W (g.left ⁻¹ᵁ W) (hfg W)).hom
  let G : ∀ W : (A ⊗ T).left.Opens, Γ((A ⊗ T).left, W) →+* Γ(Y.left, g.left ⁻¹ᵁ W) := fun W =>
    { toFun := fun r => g.left.app W r + epsOn τ _ * g.left.app W (globalDerivation Q W r)
      map_one' := by
        have h1 : globalDerivation Q W 1 = 0 := by
          simpa using hD.leibniz W (1 : Γ((A ⊗ T).left, W)) 1
        rw [h1, map_zero, mul_zero, add_zero, map_one]
      map_zero' := by
        rw [map_zero (globalDerivation Q W), map_zero, mul_zero, add_zero]
      map_add' := fun a b => by simp only [map_add]; ring
      map_mul' := fun a b => by
        rw [hD.leibniz, map_mul, map_add, map_mul, map_mul]
        linear_combination (-(g.left.app W (globalDerivation Q W a) *
          g.left.app W (globalDerivation Q W b))) * epsOn_mul_self τ (g.left ⁻¹ᵁ W) }
  refine Scheme.ringHom_eq_of_generators g.left F G (fun {W W'} h r => ?_) (fun {W W'} h r => ?_)
    (fun z => ?_) W r
  · exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ (hfg W) _) r).trans
      (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ (hfg W') (homOfLE h).op) r).symm
  · change Y.left.presheaf.map _ (_ + _) = _ + _
    rw [map_add, map_mul, hnat, hnat, map_epsOn, hD.res]
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := (fst A T).left z) trivial
  obtain ⟨U', hU', hzU', -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := (snd A T).left z) trivial
  have hgen := closure_range_appLE_union_range_appLE hU hU'
    (show IsPullback (fst A T).left (snd A T).left A.hom T.hom from IsPullback.of_hasPullback _ _)
    rfl
  refine ⟨_, hgen.1, ⟨hzU, hzU'⟩, _, hgen.2, fun r hr => hr.elim ?_ ?_⟩
  · rintro ⟨a, rfl⟩
    let V : (A ⊗ T).left.Opens := (fst A T).left ⁻¹ᵁ U ⊓ (snd A T).left ⁻¹ᵁ U'
    have hV : V ≤ (fst A T).left ⁻¹ᵁ U := inf_le_left
    have hgV : g.left ⁻¹ᵁ V ≤ (g ≫ fst A T).left ⁻¹ᵁ U := g.left.preimage_mono hV
    have hfV : g.left ⁻¹ᵁ V ≤ (f ≫ fst A T).left ⁻¹ᵁ U :=
      (hfg V).trans (f.left.preimage_mono hV)
    have eG : ∀ b, g.left.app V (pullSection (fst A T) hV b) =
        (g ≫ fst A T).left.appLE U _ hgV b := fun b =>
      (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE g.left) _).trans
        (ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE g.left (fst A T).left U V _ hV le_rfl) b)
    have eF : f.left.appLE V _ (hfg V) (pullSection (fst A T) hV a) =
        (f ≫ fst A T).left.appLE U _ hfV a :=
      ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE f.left (fst A T).left U V _ hV (hfg V)) a
    change f.left.appLE V _ (hfg V) (pullSection (fst A T) hV a) =
      g.left.app V (pullSection (fst A T) hV a) +
        epsOn τ _ * g.left.app V (globalDerivation Q V (pullSection (fst A T) hV a))
    rw [eF, hQ.fst hV, eG, eG, hP U hU]
    simp only [show f ≫ fst A T = (g ≫ fst A T) * (τ ≫ v.1) from lift_fst _ _]
    exact appLE_mul_tangent τ v (g ≫ fst A T) hU _ hgV a
  · rintro ⟨a, rfl⟩
    let V : (A ⊗ T).left.Opens := (fst A T).left ⁻¹ᵁ U ⊓ (snd A T).left ⁻¹ᵁ U'
    have hV : V ≤ (snd A T).left ⁻¹ᵁ U' := inf_le_right
    change f.left.appLE V _ (hfg V) (pullSection (snd A T) hV a) =
      g.left.app V (pullSection (snd A T) hV a) +
        epsOn τ _ * g.left.app V (globalDerivation Q V (pullSection (snd A T) hV a))
    rw [hQ.snd hV, map_zero, mul_zero, add_zero]
    refine (ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE f.left (snd A T).left U' V _ hV (hfg V)) a).trans
      (Eq.symm ((ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE g.left) _).trans
        ((ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE g.left (snd A T).left U' V _ hV le_rfl) a).trans ?_)))
    have hs : (f ≫ snd A T).left = (g ≫ snd A T).left := congrArg Over.Hom.left (lift_snd _ _)
    simp only [← Over.comp_left, hs]

end Translate

section DualNumberProduct

variable {X : Over (Spec (CommRingCat.of k))}

/-- Evaluation at the dual numbers over the functions on an affine open. -/
theorem exists_ringHom_app_fst_eps {V : X.left.Opens} (hV : IsAffineOpen V) :
    ∃ R : Γ((X ⊗ dualSpec k).left, (fst X (dualSpec k)).left ⁻¹ᵁ V) →+* Γ(X.left, V)[ε],
      (∀ a, R ((fst X (dualSpec k)).left.app V a) = TrivSqZeroExt.inl a) ∧
        R (epsOn (snd X (dualSpec k)) _) = ε := by
  let S := Γ(X.left, V)
  let pt : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k S)) ⟶ X := affineChart hV
  let π := specMap (TrivSqZeroExt.inlAlgHom k S S) ≫ pt
  let σ := specMap (dualNumberMap (Algebra.ofId k S))
  let κ := lift π σ
  let φ : CommRingCat.of S ⟶ CommRingCat.of S[ε] :=
    CommRingCat.ofHom (TrivSqZeroExt.inlAlgHom k S S).toRingHom
  have hπ : κ.left ≫ (fst X (dualSpec k)).left = Spec.map φ ≫ hV.fromSpec :=
    congrArg Over.Hom.left (lift_fst π σ)
  have hσ : κ.left ≫ (snd X (dualSpec k)).left =
      Spec.map (CommRingCat.ofHom (dualNumberMap (Algebra.ofId k S)).toRingHom) :=
    congrArg Over.Hom.left (lift_snd π σ)
  have hpre : (⊤ : (Spec (CommRingCat.of S[ε])).Opens) ≤
      (Spec.map φ ≫ hV.fromSpec) ⁻¹ᵁ V := fun x _ => hV.range_fromSpec.le ⟨_, rfl⟩
  have hle : (⊤ : (Spec (CommRingCat.of S[ε])).Opens) ≤
      κ.left ⁻¹ᵁ ((fst X (dualSpec k)).left ⁻¹ᵁ V) := by
    rw [← hπ] at hpre
    exact hpre
  refine ⟨(κ.left.appLE _ ⊤ hle ≫ (Scheme.ΓSpecIso (CommRingCat.of S[ε])).hom).hom, fun a => ?_,
    ?_⟩
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (hV.appLE_SpecMap_fromSpec φ hpre) a)
    change (Scheme.ΓSpecIso _).hom (κ.left.appLE _ ⊤ hle ((fst X (dualSpec k)).left.app V a)) = _
    refine congrArg (Scheme.ΓSpecIso (CommRingCat.of S[ε])).hom ?_
    rw [Scheme.Hom.app_eq_appLE (fst X (dualSpec k)).left, ← ConcreteCategory.comp_apply,
      Scheme.Hom.appLE_comp_appLE]
    simp only [hπ]
    rfl
  · change (Scheme.ΓSpecIso _).hom (κ.left.appLE _ ⊤ hle
      ((X ⊗ dualSpec k).left.presheaf.map _ ((snd X (dualSpec k)).left.appTop _))) = _
    rw [← ConcreteCategory.comp_apply (Scheme.Hom.appTop _), Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, ← ConcreteCategory.comp_apply (Scheme.Hom.appLE
      _ _ _ _), Scheme.Hom.appLE_comp_appLE]
    have e := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (dualNumberMap (Algebra.ofId k S)).toRingHom))
      ((Scheme.ΓSpecIso (CommRingCat.of k[ε])).inv ε)
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] at e
    simp only [hσ]
    refine e.trans ?_
    simp [dualNumberMap]

/-- The decomposition of a function on `V × Spec k[ε]` is unique. -/
theorem eq_of_app_add_eps_mul {V : X.left.Opens} {a b a' b' : Γ(X.left, V)}
    (h : (fst X (dualSpec k)).left.app V a +
        epsOn (snd X (dualSpec k)) _ * (fst X (dualSpec k)).left.app V b =
      (fst X (dualSpec k)).left.app V a' +
        epsOn (snd X (dualSpec k)) _ * (fst X (dualSpec k)).left.app V b') : a = a' ∧ b = b' := by
  let g := (fst X (dualSpec k)).left
  have key : ∀ (W : X.left.Opens) (hWV : W ≤ V), IsAffineOpen W →
      restrictSections X hWV a = restrictSections X hWV a' ∧
        restrictSections X hWV b = restrictSections X hWV b' := by
    intro W hWV hW
    obtain ⟨R, hR, hRε⟩ := exists_ringHom_app_fst_eps hW
    have hn : ∀ c, (X ⊗ dualSpec k).left.presheaf.map (homOfLE (g.preimage_mono hWV)).op
        (g.app V c) = g.app W (restrictSections X hWV c) := fun c =>
      (ConcreteCategory.congr_hom (g.naturality (homOfLE hWV).op) c).symm
    have h' := congrArg (fun z => R ((X ⊗ dualSpec k).left.presheaf.map
      (homOfLE (g.preimage_mono hWV)).op z)) h
    simp only [map_add, map_mul, map_epsOn, g] at h' hn
    rw [hn, hn, hn, hn, hR, hR, hR, hR, hRε] at h'
    exact ⟨by simpa using congrArg TrivSqZeroExt.fst h',
      by simpa using congrArg TrivSqZeroExt.snd h'⟩
  exact ⟨eq_of_forall_affine fun W hW hW' => (key W hW hW').1,
    eq_of_forall_affine fun W hW hW' => (key W hW hW').2⟩

/-- A function on `V × Spec k[ε]` is `g^* a + ε g^* b` for affine `V`. -/
theorem exists_eq_app_add_eps_mul {V : X.left.Opens} (hV : IsAffineOpen V)
    (w : Γ((X ⊗ dualSpec k).left, (fst X (dualSpec k)).left ⁻¹ᵁ V)) :
    ∃ a b, w = (fst X (dualSpec k)).left.app V a +
      epsOn (snd X (dualSpec k)) _ * (fst X (dualSpec k)).left.app V b := by
  let g := (fst X (dualSpec k)).left
  let c := epsOn (snd X (dualSpec k)) (g ⁻¹ᵁ V)
  let S : Subring Γ((X ⊗ dualSpec k).left, g ⁻¹ᵁ V) :=
    { carrier := {w | ∃ a b, w = g.app V a + c * g.app V b}
      zero_mem' := ⟨0, 0, by rw [map_zero, mul_zero, add_zero]⟩
      one_mem' := ⟨1, 0, by rw [map_one, map_zero, mul_zero, add_zero]⟩
      add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
        exact ⟨a + a', b + b', by simp only [map_add]; ring⟩
      neg_mem' := by
        rintro _ ⟨a, b, rfl⟩
        exact ⟨-a, -b, by simp only [map_neg]; ring⟩
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
        refine ⟨a * a', a * b' + b * a', ?_⟩
        simp only [map_mul, map_add]
        linear_combination
          (g.app V b * g.app V b') * epsOn_mul_self (snd X (dualSpec k)) (g ⁻¹ᵁ V) }
  have hD : IsAffineOpen (⊤ : ((dualSpec k)).left.Opens) := isAffineOpen_top (Spec _)
  have hgen := (closure_range_appLE_union_range_appLE hV hD
    (show IsPullback g (snd X (dualSpec k)).left X.hom (dualSpec k).hom from
      IsPullback.of_hasPullback _ _)
    (show g ⁻¹ᵁ V = g ⁻¹ᵁ V ⊓ (snd X (dualSpec k)).left ⁻¹ᵁ ⊤ by simp)).2
  refine (show _ ≤ S from hgen ▸ Subring.closure_le.2 ?_) (Subring.mem_top w)
  rintro _ (⟨a, rfl⟩ | ⟨x, rfl⟩)
  · exact ⟨a, 0, by rw [map_zero, mul_zero, add_zero, Scheme.Hom.app_eq_appLE]⟩
  obtain ⟨y, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k[ε])).inv).2 x
  let hs : g ⁻¹ᵁ V ≤ (snd X (dualSpec k)).left ⁻¹ᵁ ⊤ := le_top
  let χ : k[ε] →+* Γ((X ⊗ dualSpec k).left, g ⁻¹ᵁ V) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k[ε])).inv ≫
      (snd X (dualSpec k)).left.appLE ⊤ (g ⁻¹ᵁ V) hs).hom
  have hbase : ∀ a : k, χ (algebraMap k k[ε] a) = algebraMap k _ a := fun a => by
    refine Eq.trans ?_ (pullSection_algebraMap (snd X (dualSpec k)) (U := ⊤) hs a)
    refine congrArg ((snd X (dualSpec k)).left.appLE ⊤ (g ⁻¹ᵁ V) hs) ?_
    have e := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap k k[ε]))) a
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] at e
    exact e
  have hεc : χ ε = c := by
    let p := (snd X (dualSpec k)).left
    have e : p.appTop ≫ (X ⊗ dualSpec k).left.presheaf.map
        (homOfLE (le_top : g ⁻¹ᵁ V ≤ ⊤)).op = p.appLE ⊤ (g ⁻¹ᵁ V) hs := rfl
    exact (ConcreteCategory.congr_hom e _).symm
  have hg : ∀ a : k, g.app V (algebraMap k _ a) = algebraMap k _ a := fun a =>
    (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE g) _).trans
      (pullSection_algebraMap (fst X (dualSpec k)) le_rfl a)
  refine ⟨algebraMap k _ y.fst, algebraMap k _ y.snd, ?_⟩
  have hy : y = algebraMap k k[ε] y.fst + ε * algebraMap k k[ε] y.snd :=
    TrivSqZeroExt.ext (by simp [TrivSqZeroExt.algebraMap_eq_inl])
      (by simp [TrivSqZeroExt.algebraMap_eq_inl])
  change χ y = _
  refine (congrArg χ hy).trans ?_
  rw [map_add, map_mul, hεc, hbase, hbase, hg, hg]

/-- A function on `V × Spec k[ε]` is invertible only if its constant part is. -/
theorem isUnit_of_isUnit_app_add_eps_mul {V : X.left.Opens} {a b : Γ(X.left, V)}
    (h : IsUnit ((fst X (dualSpec k)).left.app V a +
      epsOn (snd X (dualSpec k)) _ * (fst X (dualSpec k)).left.app V b)) : IsUnit a := by
  let g := (fst X (dualSpec k)).left
  refine X.left.toRingedSpace.isUnit_of_isUnit_germ V a fun x hx => ?_
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset (U := V) (x := x) hx
  obtain ⟨R, hR, hRε⟩ := exists_ringHom_app_fst_eps hW
  have hn : ∀ c, (X ⊗ dualSpec k).left.presheaf.map (homOfLE (g.preimage_mono hWV)).op
      (g.app V c) = g.app W (X.left.presheaf.map (homOfLE hWV).op c) := fun c =>
    (ConcreteCategory.congr_hom (g.naturality (homOfLE hWV).op) c).symm
  have h' := (h.map ((X ⊗ dualSpec k).left.presheaf.map
    (homOfLE (g.preimage_mono hWV)).op).hom).map R
  simp only [map_add, map_mul, g] at h' hn
  rw [hn, hn, map_epsOn, hR, hR, hRε, TrivSqZeroExt.isUnit_iff_isUnit_fst] at h'
  have h'' : IsUnit (X.left.presheaf.map (homOfLE hWV).op a) := by simpa using h'
  have := h''.map (X.left.presheaf.germ W x hxW).hom
  rwa [← X.left.presheaf.germ_res_apply (homOfLE hWV) x hxW a]

end DualNumberProduct

section Derivative

variable {A T : Over (Spec (CommRingCat.of k))} [GrpObj A]

set_option maxHeartbeats 2000000 in
-- sections of modules on a product are slow to unify
/-- An isomorphism between the pullbacks of an invertible module along the infinitesimal translate
and along the projection gives a derivative along the lifted field: if it sends a generator `e` to
`(u₀ + ε u₁) e`, then `u₀` is invertible and the derivative of `e` is `(u₁ / u₀) e`. -/
theorem exists_isDerivativeAlong_of_iso_pullback_tangentTranslate (v : TangentVector k A)
    {P : vectorFields A ⊤}
    (hP : ∀ (U : A.left.Opens) (hU : IsAffineOpen U) (a : Γ(A.left, U)),
      haveI := isOpenImmersion_affineChart hU
      P.1.1 ⟨U, le_top⟩ a = invariantDerivation (B := Γ(A.left, U)) (affineChart hU) v a)
    {Q : vectorFields (A ⊗ T) ⊤} (hQ : IsLiftedField P Q) {N : (A ⊗ T).left.Modules}
    (hN : N.IsInvertible)
    (φ : (Scheme.Modules.pullback
        (tangentTranslate (snd (A ⊗ T) (dualSpec k)) v
          (fst (A ⊗ T) (dualSpec k))).left).obj N ≅
      (Scheme.Modules.pullback
        (fst (A ⊗ T) (dualSpec k)).left).obj N) :
    ∃ a, Scheme.Modules.IsDerivativeAlong (globalDerivation Q) N a ∧
      ∀ (V : (A ⊗ T).left.Opens) (e : Γ(N, V)) (u₀ u₁ : Γ((A ⊗ T).left, V)),
        Scheme.Modules.IsGenerator N e →
        φ.hom.app _ (Scheme.Modules.pullbackSectionHom _ N (preimage_tangentTranslate
            (snd (A ⊗ T) (dualSpec k)) v
            (fst (A ⊗ T) (dualSpec k)) V).ge e) =
          ((fst (A ⊗ T) (dualSpec k)).left.app V u₀ +
            epsOn (snd (A ⊗ T) (dualSpec k)) _ *
              (fst (A ⊗ T) (dualSpec k)).left.app V u₁) •
            Scheme.Modules.pullbackSectionHom _ N le_rfl e →
        IsUnit u₀ ∧ u₀ • a V e = u₁ • e := by
  have := hN.isQuasicoherent
  let X := A ⊗ T
  let τ := snd X (dualSpec k)
  let π := fst X (dualSpec k)
  let g := π.left
  let f := (tangentTranslate τ v π).left
  let D := globalDerivation Q
  let Z := (X ⊗ dualSpec k).left
  let ρ : ∀ {V W : X.left.Opens}, W ≤ V → Γ(X.left, V) → Γ(X.left, W) := fun h r =>
    X.left.presheaf.map (homOfLE h).op r
  let w : ∀ V : X.left.Opens, Γ(X.left, V) → Γ(X.left, V) → Γ(Z, g ⁻¹ᵁ V) := fun V a b =>
    g.app V a + epsOn τ _ * g.app V b
  let F : ∀ V : X.left.Opens, Γ(N, V) → Γ((Scheme.Modules.pullback g).obj N, g ⁻¹ᵁ V) :=
    fun V e => φ.hom.app _ (Scheme.Modules.pullbackSectionHom f N
      (preimage_tangentTranslate τ v π V).ge e)
  let G : ∀ V : X.left.Opens, Γ(N, V) → Γ((Scheme.Modules.pullback g).obj N, g ⁻¹ᵁ V) :=
    fun V e => Scheme.Modules.pullbackSectionHom g N le_rfl e
  have hDs := isSheafDerivation_globalDerivation Q
  have hnat : ∀ {V W : X.left.Opens} (h : W ≤ V) (r : Γ(X.left, V)),
      Z.presheaf.map (homOfLE (g.preimage_mono h)).op (g.app V r) = g.app W (ρ h r) := fun h r =>
    (ConcreteCategory.congr_hom (g.naturality (homOfLE h).op) r).symm
  have hFsmul : ∀ V (r : Γ(X.left, V)) e, F V (r • e) = w V r (D V r) • F V e := fun V r e => by
    simp only [F, w, Scheme.Modules.pullbackSection_smul, Scheme.Modules.Hom.app_smul]
    congr 1
    exact appLE_tangentTranslate τ v π hP hQ V r
  have hGsmul : ∀ V (r : Γ(X.left, V)) e, G V (r • e) = g.app V r • G V e := fun V r e => by
    simp only [G, Scheme.Modules.pullbackSection_smul, Scheme.Hom.app_eq_appLE]
  have hFres : ∀ {V W : X.left.Opens} (h : W ≤ V) e, F W (N.res h e) =
      ((Scheme.Modules.pullback g).obj N).res (g.preimage_mono h) (F V e) := fun h e => by
    simp only [F, Scheme.Modules.pullbackSection_res]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (φ.hom.mapPresheaf.naturality (homOfLE (g.preimage_mono h)).op) _)
    exact congrArg _ (Scheme.Modules.res_pullbackSection _ _ _ _).symm
  have hGres : ∀ {V W : X.left.Opens} (h : W ≤ V) e, G W (N.res h e) =
      ((Scheme.Modules.pullback g).obj N).res (g.preimage_mono h) (G V e) := fun h e => by
    simp only [G, Scheme.Modules.pullbackSection_res, Scheme.Modules.res_pullbackSection]
  have hres : ∀ {V W : X.left.Opens} (h : W ≤ V) e a b, F V e = w V a b • G V e →
      F W (N.res h e) = w W (ρ h a) (ρ h b) • G W (N.res h e) := by
    intro V W h e a b he
    rw [hFres h, he, Scheme.Modules.res_smul, ← hGres h]
    congr 1
    simp only [w, map_add, map_mul, map_epsOn]
    exact congrArg₂ (fun p q => p + epsOn τ _ * q) (hnat h a) (hnat h b)
  have hinj : ∀ {V : X.left.Opens} {e : Γ(N, V)}, Scheme.Modules.IsGenerator N e →
      ∀ a b, a • G V e = b • G V e → a = b := fun he a b h =>
    ((he.pullbackSection g inferInstance) _ le_rfl).1 (by
      simpa only [Scheme.Modules.res_self] using h)
  have hunit : ∀ {V : X.left.Opens} {e : Γ(N, V)}, Scheme.Modules.IsGenerator N e →
      ∀ a b, F V e = w V a b • G V e → IsUnit a := by
    intro V e he a b h
    have hf := (he.pullbackSection f inferInstance).res (preimage_tangentTranslate τ v π V).ge
    rw [Scheme.Modules.res_pullbackSection] at hf
    obtain ⟨d, hd⟩ := (hf _ le_rfl).2 (φ.inv.app (g ⁻¹ᵁ V) (G V e))
    simp only [Scheme.Modules.res_self] at hd
    have hd' : d • F V e = G V e := by
      simp only [F]
      refine (Scheme.Modules.Hom.app_smul φ.hom d _).symm.trans ((congrArg _ hd).trans ?_)
      exact congrArg (fun ψ : (Scheme.Modules.pullback g).obj N ⟶ _ =>
        ψ.app (g ⁻¹ᵁ V) (G V e)) φ.inv_hom_id
    rw [h, smul_smul] at hd'
    exact isUnit_of_isUnit_app_add_eps_mul (IsUnit.of_mul_eq_one_right d
      (hinj he _ _ (hd'.trans (one_smul _ _).symm)))
  have hrel : ∀ (V : X.left.Opens) (e e' : Γ(N, V)) (r a₀ a₁ b₀ b₁ : Γ(X.left, V)),
      Scheme.Modules.IsGenerator N e → Scheme.Modules.IsGenerator N e' → e' = r • e →
      F V e = w V a₀ a₁ • G V e → F V e' = w V b₀ b₁ • G V e' →
      a₀ = b₀ ∧ r * a₁ + D V r * a₀ = b₁ * r := by
    rintro V e _ r a₀ a₁ b₀ b₁ he he' rfl ha hb
    rw [hFsmul, hGsmul, ha, smul_smul, smul_smul] at hb
    obtain ⟨r', hr'⟩ := (he' V le_rfl).2 e
    simp only [Scheme.Modules.res_self, smul_smul] at hr'
    have hr : IsUnit r := IsUnit.of_mul_eq_one_right r' ((he V le_rfl).1 (by
      simpa only [Scheme.Modules.res_self, one_smul] using hr'))
    have h := hinj he _ _ hb
    simp only [w] at h
    have key : r * a₀ = b₀ * r ∧ r * a₁ + D V r * a₀ = b₁ * r := by
      refine eq_of_app_add_eps_mul (X := X) ?_
      simp only [map_mul, map_add]
      linear_combination h - (g.app V (D V r) * g.app V a₁) * epsOn_mul_self τ (g ⁻¹ᵁ V)
    exact ⟨hr.mul_left_cancel (key.1.trans (mul_comm _ _)), key.2⟩
  -- generators on affine opens and the values there
  have hcov : ∀ x : X.left, ∃ (U : X.left.Opens), x ∈ U ∧ ∃ (e : Γ(N, U))
      (u : Γ(X.left, U)ˣ) (b : Γ(X.left, U)),
      Scheme.Modules.IsGenerator N e ∧ F U e = w U u b • G U e := by
    intro x
    obtain ⟨U₀, hx₀, e₀, he₀⟩ := hN.exists_isGenerator x
    obtain ⟨U, hU, hxU, hUU₀⟩ := exists_isAffineOpen_mem_and_subset (U := U₀) (x := x) hx₀
    have he := he₀.res (V := U) hUU₀
    obtain ⟨z, hz⟩ := ((he.pullbackSection g inferInstance) _ le_rfl).2 (F U (N.res hUU₀ e₀))
    simp only [Scheme.Modules.res_self] at hz
    obtain ⟨a, b, rfl⟩ := exists_eq_app_add_eps_mul hU z
    exact ⟨U, hxU, _, (hunit he a b hz.symm).unit, b, he, hz.symm⟩
  choose U hxU e u b he hw using hcov
  obtain ⟨a, ha, hav⟩ := Scheme.Modules.exists_isDerivativeAlong hDs U (fun x => ⟨x, hxU x⟩) e he
    (fun x => b x * ↑(u x)⁻¹) fun i j W hi hj r hr => by
      obtain ⟨h₀, h₁⟩ := hrel W _ _ r _ _ _ _ ((he i).res hi) ((he j).res hj) hr
        (hres hi _ _ _ (hw i)) (hres hj _ _ _ (hw j))
      have hui : ρ hi (u i : Γ(X.left, U i)) * ρ hi ↑(u i)⁻¹ = 1 := by
        simp [ρ, ← map_mul]
      have huj : ρ hj (u j : Γ(X.left, U j)) * ρ hj ↑(u j)⁻¹ = 1 := by
        simp [ρ, ← map_mul]
      simp only [ρ, map_mul] at h₀ h₁ hui huj ⊢
      set a₀ := X.left.presheaf.map (homOfLE hi).op (u i : Γ(X.left, U i))
      set a₀' := X.left.presheaf.map (homOfLE hi).op (↑(u i)⁻¹ : Γ(X.left, U i))
      set a₁ := X.left.presheaf.map (homOfLE hi).op (b i)
      set b₀ := X.left.presheaf.map (homOfLE hj).op (u j : Γ(X.left, U j))
      set b₀' := X.left.presheaf.map (homOfLE hj).op (↑(u j)⁻¹ : Γ(X.left, U j))
      set b₁ := X.left.presheaf.map (homOfLE hj).op (b j)
      linear_combination (-b₀') * h₁ + (b₀' * (D W r + r * a₁ * a₀')) * h₀ +
        (D W r + r * a₁ * a₀') * huj - (b₀' * r * a₁) * hui
  refine ⟨a, ha, fun V s u₀ u₁ hs hseq => ⟨hunit hs u₀ u₁ hseq, ?_⟩⟩
  refine Scheme.Modules.eq_of_res_inf_eq (fun x => ⟨x, hxU x⟩) fun i => ?_
  obtain ⟨r, hr⟩ := (he i (V ⊓ U i) inf_le_right).2 (N.res inf_le_left s)
  obtain ⟨h₀, h₁⟩ := hrel _ _ _ r _ _ _ _ ((he i).res inf_le_right) (hs.res inf_le_left) hr.symm
    (hres inf_le_right _ _ _ (hw i)) (hres inf_le_left _ _ _ hseq)
  have hui : ρ (inf_le_right : V ⊓ U i ≤ U i) (u i : Γ(X.left, U i)) *
      ρ (inf_le_right : V ⊓ U i ≤ U i) ↑(u i)⁻¹ = 1 := by simp [ρ, ← map_mul]
  rw [Scheme.Modules.res_smul, Scheme.Modules.res_smul, ha.res, ← hr, ha.smul, ← ha.res, hav,
    Scheme.Modules.res_smul, map_mul, smul_smul, ← add_smul, smul_smul, smul_smul]
  congr 1
  simp only [ρ] at h₀ h₁ hui ⊢
  set a₀ := X.left.presheaf.map (homOfLE inf_le_right).op (u i : Γ(X.left, U i))
  set a₀' := X.left.presheaf.map (homOfLE inf_le_right).op (↑(u i)⁻¹ : Γ(X.left, U i))
  set a₁ := X.left.presheaf.map (homOfLE inf_le_right).op (b i)
  set c₀ := X.left.presheaf.map (homOfLE inf_le_left).op u₀
  set c₁ := X.left.presheaf.map (homOfLE inf_le_left).op u₁
  linear_combination h₁ - (D (V ⊓ U i) r + r * a₁ * a₀') * h₀ + r * a₁ * hui

end Derivative

end ClassicalLanglands
