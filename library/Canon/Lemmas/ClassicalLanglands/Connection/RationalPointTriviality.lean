import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Canon.Lemmas.ClassicalLanglands.Connection.FlatGenerator
import Canon.Lemmas.ClassicalLanglands.Connection.LocalTriviality

/-!
# Translations fix a tangent-invariant line bundle

Over an algebraically closed field `K`, translation by every point of an abelian variety fixes a
rigidified tangent-invariant line bundle: this holds over the local ring at the identity, hence at
the generic point `w`; both `w` and its translate by a rational point `s` lie over the generic
point, so it holds at `s` after an extension of fields, hence over `K`.

## Main results

* `ClassicalLanglands.nonempty_iso_unit_of_pullback_field`: triviality descends along fields.
* `ClassicalLanglands.nonempty_seesawBundle_of_rationalPoint`: triviality at rational points.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry Limits

namespace AlgebraicGeometry.Scheme.Modules

/-- An invertible module on the spectrum of a local ring is trivial. -/
theorem nonempty_iso_unit_of_isLocalRing {R : CommRingCat.{u}} [IsLocalRing R]
    {L : (Spec R).Modules} (hL : L.IsInvertible) :
    Nonempty (L ≅ SheafOfModules.unit (Spec R).ringCatSheaf) := by
  obtain ⟨U, hx, e, he⟩ := hL.exists_isGenerator (IsLocalRing.closedPoint R)
  obtain rfl : U = ⊤ := IsLocalRing.closed_point_mem_iff.mp hx
  obtain ⟨φ, -⟩ := he.exists_iso_unit
  exact ⟨φ⟩

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A specialisation gives a map of the points with values in the local rings. -/
theorem exists_stalkPoint_of_specializes {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} {x y : X.left} (h : x ⤳ y) :
    ∃ φ : stalkRing X y →ₐ[k] stalkRing X x, specMap φ ≫ stalkPoint X y = stalkPoint X x := by
  let φ₀ := X.left.presheaf.stalkSpecializes h
  have hφ : Spec.map φ₀ ≫ X.left.fromSpecStalk y = X.left.fromSpecStalk x :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk h
  have hcomm : CommRingCat.ofHom (algebraMap k (stalkRing X y)) ≫ φ₀ =
      CommRingCat.ofHom (algebraMap k (stalkRing X x)) := Spec.map_injective <| by
    rw [Spec.map_comp]
    change Spec.map φ₀ ≫ Spec.map (Spec.preimage (X.left.fromSpecStalk y ≫ X.hom)) =
      Spec.map (Spec.preimage (X.left.fromSpecStalk x ≫ X.hom))
    rw [Spec.map_preimage, Spec.map_preimage, ← Category.assoc, hφ]
  exact ⟨{ φ₀.hom with commutes' := fun r => ConcreteCategory.congr_hom hcomm r },
    Over.OverMorphism.ext hφ⟩

variable {k : Type u} [Field k] {A T Y : Over (Spec (CommRingCat.of k))}

/-- A line bundle on `A × Spec K` which is trivial after an extension of `K` with only constant
functions is trivial. -/
theorem nonempty_iso_unit_of_pullback_field [IsProper A.hom]
    (hA : Function.Bijective A.hom.appTop) {K : Type u} [Field K] [Algebra k K]
    {F : CommAlgCat.{u} k} [IsLocalRing F] (u : CommAlgCat.of k K ⟶ F)
    {M : (A ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left.Modules}
    (hM : Scheme.Modules.IsInvertible M)
    (htriv : Nonempty ((Scheme.Modules.pullback
      (A ◁ (algSpec (CommRingCat.of k)).map u.op).left).obj M ≅
        SheafOfModules.unit (A ⊗ _).left.ringCatSheaf)) :
    Nonempty (M ≅ SheafOfModules.unit (A ⊗ _).left.ringCatSheaf) := by
  let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))
  let f : (A ⊗ T).left ⟶ Spec (CommRingCat.of K) := (snd A T).left
  have hflatA : Flat A.hom := inferInstance
  have : IsProper f :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback A.hom T.hom)
      inferInstance
  have : Flat f :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback A.hom T.hom) hflatA
  have : IsNoetherianRing (CommRingCat.of K) := inferInstanceAs (IsNoetherianRing K)
  have hflat : (CommRingCat.ofHom u.hom.toRingHom).hom.Flat := by
    let := u.hom.toRingHom.toAlgebra
    exact Module.Flat.of_free (R := K) (M := F)
  let g := (A ◁ (algSpec (CommRingCat.of k)).map u.op).left
  have H := isPullback_whiskerLeft_left (A := A) ((algSpec (CommRingCat.of k)).map u.op)
  obtain ⟨z, hz⟩ := Scheme.Modules.exists_section_isGenerator_pullback
    (A := CommRingCat.of K) (A' := CommRingCat.of F) (f := f)
    (CommRingCat.ofHom u.hom.toRingHom) hflat H hM
    (Scheme.Modules.isFlatOverSpec_of_isInvertible f hM) (bijective_baseToSections_snd hA F) htriv
  have : Subsingleton T.left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨e, -⟩ := Scheme.Modules.IsGenerator.exists_iso_unit (z := z)
    (Scheme.Modules.isGenerator_of_locally fun y => by
      obtain ⟨y₀, rfl⟩ : y ∈ Set.range g := by
        change y ∈ Set.range (A ◁ (algSpec (CommRingCat.of k)).map u.op).left
        rw [← H.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
          Set.range_eq_univ.2 H.isoPullback.hom.surjective, Set.image_univ,
          Scheme.Pullback.range_fst]
        exact ⟨(IsLocalRing.closedPoint F : PrimeSpectrum F), Subsingleton.elim _ _⟩
      exact Scheme.Modules.exists_isGenerator_res_of_pullback hM g hz y₀)
  exact ⟨e⟩

variable [GrpObj A] {L : (A ⊗ T).left.Modules}

/-- At a point along which `L` is trivial, triviality of the seesaw bundle is invariance under
translation by the point. -/
theorem nonempty_seesawBundle_iff_translation (hL : Scheme.Modules.IsInvertible L) (h : Y ⟶ A ⊗ T)
    (hh : Nonempty ((Scheme.Modules.pullback h.left).obj L ≅
      SheafOfModules.unit Y.left.ringCatSheaf)) :
    Nonempty ((Scheme.Modules.pullback (A ◁ h).left).obj (seesawBundle L) ≅
        SheafOfModules.unit (A ⊗ Y).left.ringCatSheaf) ↔
      Nonempty ((Scheme.Modules.pullback ((A ◁ h) ≫ addMap A T).left).obj L ≅
        (Scheme.Modules.pullback (A ◁ (h ≫ snd A T)).left).obj L) := by
  rw [nonempty_seesawBundle_iso_unit_iff hL, ← whiskerLeft_comp]
  obtain ⟨e⟩ := hh
  let e' : (Scheme.Modules.pullback ((A ◁ h) ≫ snd A (A ⊗ T)).left).obj L ≅
      SheafOfModules.unit (A ⊗ Y).left.ringCatSheaf :=
    (Scheme.Modules.pullbackPullbackIso
      (show (snd A Y).left ≫ h.left = ((A ◁ h) ≫ snd A (A ⊗ T)).left by
        rw [← Over.comp_left, whiskerLeft_snd]) L).symm ≪≫
      (Scheme.Modules.pullback _).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _
  let e'' := Scheme.Modules.tensorMapIso
    (Iso.refl ((Scheme.Modules.pullback (A ◁ (h ≫ snd A T)).left).obj L)) e' ≪≫
      Scheme.Modules.tensorSwap _ _ ≪≫ Scheme.Modules.tensorUnitIso _
  exact ⟨fun ⟨a⟩ => ⟨a ≪≫ e''⟩, fun ⟨a⟩ => ⟨a ≪≫ e''.symm⟩⟩

variable {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 2000000 in
-- morphisms into products are slow to unify
/-- Over an algebraically closed field translation by every rational point fixes a rigidified
tangent-invariant line bundle. -/
theorem nonempty_seesawBundle_of_rationalPoint [IsAbelianVariety A]
    {L : (A ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left.Modules}
    (hL : Scheme.Modules.IsInvertible L) (hC : IsTangentInvariant L)
    (hzero : Nonempty ((Scheme.Modules.pullback (zeroSection A _).left).obj L ≅
      SheafOfModules.unit _))
    (s : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶
      A ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)))
    (hs : s ≫ snd _ _ = 𝟙 _) :
    Nonempty ((Scheme.Modules.pullback (A ◁ s).left).obj (seesawBundle L) ≅
      SheafOfModules.unit (A ⊗ _).left.ringCatSheaf) := by
  classical
  let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))
  let X := A ⊗ T
  have hA := IsAbelianVariety.bijective_appTop A
  have : IsIntegral X.left := IsAbelianVariety.isIntegral_baseChange A
  have : IsLocalRing (CommRingCat.of K) := inferInstanceAs (IsLocalRing K)
  -- the identity, its local ring, and the generic point
  let e : T ⟶ A ⊗ T := zeroSection A T
  have he : e ≫ snd A T = 𝟙 T := lift_snd _ _
  have hμe : (A ◁ e) ≫ addMap A T = 𝟙 _ := by
    ext1
    · simp [e, addMap, zeroSection, MonObj.comp_mul, Hom.one_def]
    · simp [e, addMap, zeroSection]
  have htrive : Nonempty ((Scheme.Modules.pullback (A ◁ e).left).obj (seesawBundle L) ≅
      SheafOfModules.unit (A ⊗ T).left.ringCatSheaf) := by
    rw [nonempty_seesawBundle_iff_translation hL e hzero, hμe, he, whiskerLeft_id]
    exact ⟨Iso.refl _⟩
  let z₀ : X.left := e.left (IsLocalRing.closedPoint K)
  have hstalk := nonempty_seesawBundle_stalkPoint hA hL hC (z := z₀) e he rfl htrive
  let gp : X.left := genericPoint X.left
  obtain ⟨φη, hφη⟩ := exists_stalkPoint_of_specializes (X := X) (genericPoint_specializes z₀)
  have hgen : Nonempty ((Scheme.Modules.pullback (A ◁ stalkPoint X gp).left).obj (seesawBundle L) ≅
      SheafOfModules.unit (A ⊗ _).left.ringCatSheaf) :=
    hφη ▸ nonempty_seesawBundle_comp (specMap φη) (stalkPoint X z₀) hstalk
  -- the generic point translated by `s` is again over the generic point
  let t : X ⟶ X := lift ((snd A T ≫ s ≫ fst A T) * fst A T) (snd A T)
  let t' : X ⟶ X := lift ((snd A T ≫ s ≫ fst A T)⁻¹ * fst A T) (snd A T)
  have ht : t ≫ t' = 𝟙 X := by
    ext1
    · simp [t, t', X, T, MonObj.comp_mul, GrpObj.comp_inv]
    · simp [t, t', X, T]
  have ht' : t' ≫ t = 𝟙 X := by
    ext1
    · simp [t, t', X, T, MonObj.comp_mul]
    · simp [t, t', X, T]
  have : IsIso t.left :=
    ⟨t'.left, by rw [← Over.comp_left, ht, Over.id_left],
      by rw [← Over.comp_left, ht', Over.id_left]⟩
  let w := stalkPoint X gp
  obtain ⟨φ₂, -, hφ₂⟩ := exists_stalkPoint_factor (z := gp) (S := stalkRing X gp) (w ≫ t) <| by
    change t.left (X.left.fromSpecStalk gp (IsLocalRing.closedPoint _)) = gp
    rw [Scheme.fromSpecStalk_closedPoint]
    exact genericPoint_eq_of_isOpenImmersion t.left
  have hgen₂ : Nonempty ((Scheme.Modules.pullback (A ◁ (w ≫ t)).left).obj (seesawBundle L) ≅
      SheafOfModules.unit (A ⊗ _).left.ringCatSheaf) :=
    hφ₂ ▸ nonempty_seesawBundle_comp (specMap φ₂) (stalkPoint X gp) hgen
  -- so translation by `s` fixes `L` over the function field
  have htrivpt : ∀ h : (algSpec (CommRingCat.of k)).obj (op (stalkRing X gp)) ⟶ X,
      Nonempty ((Scheme.Modules.pullback h.left).obj L ≅ SheafOfModules.unit _) := fun h => by
    have : IsLocalRing (CommRingCat.of (stalkRing X gp)) :=
      inferInstanceAs (IsLocalRing (stalkRing X gp))
    exact Scheme.Modules.nonempty_iso_unit_of_isLocalRing
      (R := CommRingCat.of (stalkRing X gp)) (hL.pullback h.left)
  let u := w ≫ snd A T
  let σ := lift (fst A _ * (snd A _ ≫ u ≫ s ≫ fst A T)) (snd A _)
  have hσ₁ : σ ≫ (A ◁ w) ≫ addMap A T = (A ◁ (w ≫ t)) ≫ addMap A T := by
    ext1
    · simp [σ, u, t, X, T, addMap, MonObj.comp_mul, _root_.mul_assoc]
    · simp [σ, u, t, X, T, addMap]
  have hsf : s ≫ snd A T = 𝟙 T := hs
  have hσ₂ : σ ≫ A ◁ u = (A ◁ (u ≫ s)) ≫ addMap A T := by
    ext1
    · simp [σ, u, X, T, addMap, MonObj.comp_mul]
    · simp [σ, u, X, T, addMap, hsf]
  obtain ⟨c₁⟩ := (nonempty_seesawBundle_iff_translation hL w (htrivpt w)).1 hgen
  obtain ⟨c₂⟩ := (nonempty_seesawBundle_iff_translation hL (w ≫ t) (htrivpt _)).1 hgen₂
  have htu : (w ≫ t) ≫ snd A T = u := by simp [t, u, X, T]
  have husn : (u ≫ s) ≫ snd A T = u := by rw [Category.assoc, hsf, Category.comp_id]
  have hus : Nonempty ((Scheme.Modules.pullback (A ◁ (u ≫ s)).left).obj (seesawBundle L) ≅
      SheafOfModules.unit (A ⊗ _).left.ringCatSheaf) := by
    rw [nonempty_seesawBundle_iff_translation hL (u ≫ s) (htrivpt _), husn, ← hσ₂]
    have eσ : ∀ p : A ⊗ (algSpec (CommRingCat.of k)).obj (op (stalkRing X gp)) ⟶ X,
        σ.left ≫ p.left = (σ ≫ p).left := fun _ => rfl
    refine ⟨(Scheme.Modules.pullbackPullbackIso (eσ (A ◁ u)) L).symm ≪≫
      (Scheme.Modules.pullback σ.left).mapIso c₁.symm ≪≫
      Scheme.Modules.pullbackPullbackIso (eσ ((A ◁ w) ≫ addMap A T)) L ≪≫ eqToIso ?_ ≪≫ c₂ ≪≫
      eqToIso ?_⟩
    · rw [hσ₁]
    · rw [htu]
  -- and descend to `K`
  obtain ⟨c, hc⟩ := (algSpec.fullyFaithful.map_bijective _ _).2
    (show (algSpec (CommRingCat.of k)).obj (op (stalkRing X gp)) ⟶ T from u)
  refine nonempty_iso_unit_of_pullback_field hA c.unop
    ((isInvertible_seesawBundle hL).pullback _) ?_
  obtain ⟨a⟩ := hus
  exact ⟨Scheme.Modules.pullbackPullbackIso
    (show (A ◁ (algSpec (CommRingCat.of k)).map c).left ≫ (A ◁ s).left = (A ◁ (u ≫ s)).left by
      rw [← Over.comp_left, ← whiskerLeft_comp, hc]) _ ≪≫ a⟩

end ClassicalLanglands

end
