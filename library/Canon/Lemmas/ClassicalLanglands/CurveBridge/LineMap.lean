import Canon.Lemmas.ClassicalLanglands.CurveBridge.AnyField
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Coordinates as maps to the affine line

A function on an open subset `U` of a scheme over a field is a map from `U` to the affine line.  If
the scheme is proper and its inverse is a function near the points outside `U`, the map is proper.
On a smooth curve it also has finite fibres, if the function is not constant, so it is finite by
Zariski's main theorem: `U` is affine, and its functions are finite over the polynomials.

## Main definitions

* `ClassicalLanglands.CurveBridge.lineMap f s`: the map of a function `s`.

## Main results

* `ClassicalLanglands.CurveBridge.isProper_lineMap`: it is proper.
* `ClassicalLanglands.CurveBridge.isAffineOpen_and_finite_aeval`: the case of a curve.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Polynomial

noncomputable section

namespace ClassicalLanglands.CurveBridge

section Lift

variable {X : Scheme.{u}} {U V : X.Opens} {R K : Type u} [CommRing R] [IsLocalRing R] [Field K]
  [Algebra R K] [FaithfulSMul R K]

/-- Let `X` be covered by `U` and `V`, and let a function on `V` be invertible only on `U` and
inverse to a function `s` there.  A map from the spectrum of a local ring `R` to `X` lands in `U` if
this holds over a field containing `R` and the value of `s` is in `R`. -/
theorem preimage_eq_top_of_mul_eq_one (hUV : U ⊔ V = ⊤) {s : Γ(X, U)} {t : Γ(X, V)}
    (ht : X.basicOpen t ≤ U) (hst : X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s *
      X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op t = 1) (l : Spec (.of R) ⟶ X)
    (hU : ⊤ ≤ (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l) ⁻¹ᵁ U) (b : R)
    (hb : (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l).appLE U ⊤ hU s =
      (Scheme.ΓSpecIso (.of K)).inv (algebraMap R K b)) : l ⁻¹ᵁ U = ⊤ := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
  by_contra h
  have hV : l ⁻¹ᵁ V = ⊤ := IsLocalRing.closed_point_mem_iff.1 <|
    (Opens.mem_sup.1 (hUV.ge (Opens.mem_top (l (IsLocalRing.closedPoint R))))).resolve_left
      fun hp => h (IsLocalRing.closed_point_mem_iff.1 hp)
  let a := l.appLE V ⊤ hV.ge t
  have hV' : ⊤ ≤ (j ≫ l) ⁻¹ᵁ V := fun x _ => hV.ge (Opens.mem_top (j x))
  have ha : algebraMap R K ((Scheme.ΓSpecIso (.of R)).hom a) =
      (Scheme.ΓSpecIso (.of K)).hom ((j ≫ l).appLE V ⊤ hV' t) := by
    refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (algebraMap R K))) a).symm.trans
        (congrArg (Scheme.ΓSpecIso (.of K)).hom ?_)
    rw [← Scheme.Hom.appLE_comp_appLE j l V ⊤ ⊤ hV.ge le_rfl]
    exact congrArg (fun g => g a) (Scheme.Hom.app_eq_appLE j)
  have hW : ⊤ ≤ (j ≫ l) ⁻¹ᵁ (U ⊓ V) := fun x hx => ⟨hU hx, hV' hx⟩
  have hab : b * (Scheme.ΓSpecIso (.of R)).hom a = 1 := by
    refine FaithfulSMul.algebraMap_injective R K ?_
    have e := congrArg (Scheme.ΓSpecIso (.of K)).hom
      (congrArg ((j ≫ l).appLE (U ⊓ V) ⊤ hW) hst)
    rw [map_mul, map_one, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      Scheme.Hom.map_appLE, Scheme.Hom.map_appLE, map_mul, map_one] at e
    rw [map_mul, ha, map_one, ← e]
    congr 1
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id _).symm.trans
      (congrArg (Scheme.ΓSpecIso (.of K)).hom hb.symm)
  have hu := (IsUnit.of_mul_eq_one_right _ hab).map (Scheme.ΓSpecIso (.of R)).inv.hom
  rw [show (Scheme.ΓSpecIso (.of R)).inv.hom ((Scheme.ΓSpecIso (.of R)).hom a) = a from
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).hom_inv_id a] at hu
  refine h (top_le_iff.1 ?_)
  rw [← Scheme.basicOpen_of_isUnit _ hu, Scheme.basicOpen_appLE]
  exact inf_le_right.trans ((Opens.map l.base).map (homOfLE ht)).le

end Lift

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {U V : X.Opens}
  (s : Γ(X, U))

/-- The map to the affine line given by a function on an open subset. -/
def lineMap : U.toScheme ⟶ Spec (.of k[X]) :=
  U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (eval₂RingHom (constants f U) s))

/-- It is a map over the field. -/
theorem lineMap_comp_C : lineMap f s ≫ Spec.map (CommRingCat.ofHom C) = U.ι ≫ f := by
  have e : CommRingCat.ofHom C ≫ CommRingCat.ofHom (eval₂RingHom (constants f U) s) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.map (homOfLE le_top).op := by
    ext c
    exact eval₂_C _ _
  rw [lineMap, Category.assoc, ← Spec.map_comp, e, Spec.map_comp, Spec.map_comp, Category.assoc,
    Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- The polynomials that vanish at the image of a point. -/
theorem mem_asIdeal_lineMap_iff (x : U.toScheme) (p : k[X]) :
    p ∈ (lineMap f s x).asIdeal ↔ x.1 ∉ X.basicOpen (eval₂ (constants f U) s p) := by
  have h : x ∈ U.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen (eval₂ (constants f U) s p) ↔ _ :=
    Eq.to_iff (congrArg (x ∈ ·) (Scheme.Opens.toSpecΓ_preimage_basicOpen U _))
  exact not_iff_not.1 (h.trans not_not.symm)

/-- The value of the function at a point over `K` is that of the coordinate. -/
theorem appLE_eq_of_comp_lineMap {R K : CommRingCat.{u}} {j : R ⟶ K} {m : Spec K ⟶ X}
    {i : Spec K ⟶ U.toScheme} (h : m = i ≫ U.ι) (hU : ⊤ ≤ m ⁻¹ᵁ U)
    {ψ : CommRingCat.of k[X] ⟶ R} (hψ : i ≫ lineMap f s = Spec.map j ≫ Spec.map ψ) :
    m.appLE U ⊤ hU s = (Scheme.ΓSpecIso K).inv (j (ψ (Polynomial.X : k[X]))) := by
  subst h
  have e₁ : (i ≫ U.ι).appLE U ⊤ hU = U.topIso.inv ≫ i.appTop := by
    rw [← Scheme.Hom.appLE_comp_appLE i U.ι U ⊤ ⊤ (by simp) le_rfl]
    exact congrArg₂ (· ≫ ·) (U.ι_appLE _ _ _) (Scheme.Hom.app_eq_appLE i).symm
  have e₂ := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hψ)
    ((Scheme.ΓSpecIso (.of k[X])).inv (Polynomial.X : k[X]))
  have e₃ {A B : CommRingCat.{u}} (g : A ⟶ B) (a : A) : (Spec.map g).appTop
      ((Scheme.ΓSpecIso A).inv a) = (Scheme.ΓSpecIso B).inv (g a) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality g) a).symm
  rw [lineMap, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply, e₃, e₃, e₃,
    Scheme.Opens.toSpecΓ_appTop, CommRingCat.comp_apply] at e₂
  rw [e₁, CommRingCat.comp_apply, ← e₂]
  exact congrArg i.appTop (congrArg U.topIso.inv ((eval₂_X _ _).symm.trans
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso Γ(X, U)).inv_hom_id _).symm))

variable {s}

/-- **A coordinate with its poles on the rest of a proper scheme is a proper map**: near the points
outside `U` its inverse is a function. -/
theorem isProper_lineMap [IsProper f] (hUV : U ⊔ V = ⊤) {t : Γ(X, V)} (ht : X.basicOpen t ≤ U)
    (hst : X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s *
      X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op t = 1) [QuasiCompact U.ι] :
    IsProper (lineMap f s) := by
  let c : Spec (.of k[X]) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom C)
  have hc : lineMap f s ≫ c = U.ι ≫ f := lineMap_comp_C f s
  have : IsSeparated (lineMap f s ≫ c) := hc ▸ inferInstance
  have : LocallyOfFiniteType (lineMap f s ≫ c) := hc ▸ inferInstance
  have : QuasiCompact (lineMap f s ≫ c) := hc ▸ inferInstance
  have : IsSeparated (lineMap f s) := .of_comp _ c
  have : LocallyOfFiniteType (lineMap f s) := locallyOfFiniteType_of_comp _ c
  have : QuasiCompact (lineMap f s) := .of_comp _ c
  have : UniversallyClosed (lineMap f s) := by
    refine .of_valuativeCriterion _ fun S => ?_
    let j := Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))
    have hf : ValuativeCriterion.Existence f :=
      (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed f) :
        (ValuativeCriterion.Existence ⊓ @QuasiCompact) f).1
    obtain ⟨l, hl₁, -⟩ := (hf ⟨S.R, S.K, S.i₁ ≫ U.ι, S.i₂ ≫ c, ⟨by
      rw [Category.assoc, ← hc, S.commSq.w_assoc]⟩⟩).exists_lift
    dsimp only at l hl₁
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective S.i₂
    have hU : ⊤ ≤ (j ≫ l) ⁻¹ᵁ U := by
      rw [hl₁]
      exact fun x _ => (S.i₁ x).2
    have h := preimage_eq_top_of_mul_eq_one hUV ht hst l hU _
      (appLE_eq_of_comp_lineMap f s hl₁ hU (ψ := ψ) (by rw [hψ]; exact S.commSq.w))
    let l' : Spec (.of S.R) ⟶ U.toScheme := IsOpenImmersion.lift U.ι l (by
      rintro _ ⟨x, rfl⟩
      simpa using h.ge (Opens.mem_top x))
    have hl' : l' ≫ U.ι = l := IsOpenImmersion.lift_fac _ _ _
    have hj : j ≫ l' = S.i₁ := by rw [← cancel_mono U.ι, Category.assoc, hl', hl₁]
    have : IsDominant j := (isDominant_iff j).2
      ((PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap S.R S.K)).2 (by
        rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective S.R S.K)]
        exact bot_le))
    exact ⟨⟨l', hj, ext_of_isDominant j (by rw [reassoc_of% hj, S.commSq.w])⟩⟩
  exact ⟨⟩

variable [AlgebraicGeometry.IsIntegral X] [SmoothOfRelativeDimension 1 f] [Nonempty U]

/-- A transcendental function on an open subset of a curve takes each value finitely often. -/
theorem finite_lineMap_preimage [QuasiCompact f] [LocallyOfFiniteType (lineMap f s)]
    (hs : letI := (constants f U).toAlgebra; Transcendental k s) (y : Spec (.of k[X])) :
    (lineMap f s ⁻¹' {y}).Finite := by
  by_cases hy : y.asIdeal = ⊥
  · refine (Set.finite_singleton (⟨genericPoint X, ((genericPoint_spec X).mem_open_set_iff U.2).2
      (by simpa using ‹Nonempty U›.elim fun w => ⟨w.1, w.2⟩)⟩ : U)).subset fun x hx => ?_
    refine Subtype.ext ((AnyField.eq_genericPoint_or_isClosed f x.1).resolve_right fun hcl => ?_)
    have hx' : IsClosed ({x} : Set U.toScheme) := by
      have e : ({x} : Set U.toScheme) = U.ι ⁻¹' {x.1} :=
        Set.ext fun y => ⟨fun h => congrArg U.ι h, fun h => Subtype.ext h⟩
      rw [e]
      exact hcl.preimage U.ι.continuous
    have h : lineMap f s x ∈ closedPoints _ :=
      (lineMap f s).closePoints_subset_preimage_closedPoints hx'
    rw [show lineMap f s x = y from hx] at h
    exact Ring.ne_bot_of_isMaximal_of_not_isField
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal y).1 h) (Polynomial.not_isField k) hy
  · obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy
    let g : Γ(X, U) := eval₂ (constants f U) s p
    have hg : g ≠ 0 := fun h => by
      let _ := (constants f U).toAlgebra
      exact hs ⟨p, hp0, h⟩
    have hne : ((X.basicOpen g : X.Opens) : Set X).Nonempty := by
      rw [Set.nonempty_iff_ne_empty, Ne, Opens.coe_eq_empty]
      exact fun h => hg ((basicOpen_eq_bot_iff g).1 h)
    refine ((AnyField.finite_compl_of_nonempty f _ hne).preimage
      (Subtype.val_injective (p := (· ∈ U))).injOn).subset fun x hx => ⟨trivial, ?_⟩
    exact (mem_asIdeal_lineMap_iff f s x p).1 (by rw [show lineMap f s x = y from hx]; exact hp)

/-- **A non-constant function on an open subset `U` of a complete curve, with its poles at all other
points**: `U` is affine, and the functions on `U` are finite over the polynomials in it. -/
theorem isAffineOpen_and_finite_aeval [IsProper f]
    (hs : letI := (constants f U).toAlgebra; Transcendental k s) (hUV : U ⊔ V = ⊤) {t : Γ(X, V)}
    (ht : X.basicOpen t ≤ U) (hst : X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s *
      X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op t = 1) :
    IsAffineOpen U ∧ letI := (constants f U).toAlgebra
      (aeval s : k[X] →ₐ[k] Γ(X, U)).toRingHom.Finite := by
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := isProper_lineMap f hUV ht hst
  have : LocallyQuasiFinite (lineMap f s) :=
    .of_finite_preimage_singleton _ (finite_lineMap_preimage f hs)
  have : IsFinite (lineMap f s) := .of_isProper_of_locallyQuasiFinite _
  have hU : IsAffineOpen U := isAffine_of_isAffineHom (lineMap f s)
  refine ⟨hU, (IsFinite.SpecMap_iff (CommRingCat.ofHom (eval₂RingHom (constants f U) s))).1 ?_⟩
  rw [← hU.isoSpec_inv_toSpecΓ_assoc (Spec.map _)]
  exact inferInstanceAs (IsFinite (hU.isoSpec.inv ≫ lineMap f s))

end ClassicalLanglands.CurveBridge
