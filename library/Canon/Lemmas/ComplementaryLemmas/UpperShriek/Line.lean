import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Example
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Taylor

/-!
# D-crystals on the affine line

A right module over the differential operators of the affine line gives a D-crystal on the affine
line (`lineCrystal`): its value on a thickening `S ⊆ T` is the exceptional inverse image along any
extension of `S → 𝔸¹` to `T`, and Taylor's formula identifies the values for different extensions.
Its value on the affine line itself is the given module (`nonempty_lineCrystal_obj_iso`).
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Polynomial

namespace ComplementaryLemmas.UpperShriek

variable {k : CommRingCat.{u}}

variable (k) in
/-- The structure map of the affine line. -/
def lineMap : Spec (.of k[X]) ⟶ Spec k := Spec.map (CommRingCat.ofHom C)

/-- The ring map of `S → 𝔸¹`. -/
def toQuotient (T : (Spec (.of k[X])).Crystalline (lineMap k)) :
    CommRingCat.of k[X] ⟶ CommRingCat.of (T.obj.ring ⧸ T.obj.ideal) :=
  Spec.preimage T.obj.toX

/-- An extension of `S → 𝔸¹` to the thickening, as a ring map. -/
def extension (T : (Spec (.of k[X])).Crystalline (lineMap k)) : CommRingCat.of k[X] ⟶ T.obj.ring :=
  CommRingCat.ofHom (eval₂RingHom T.obj.structureMap.hom
    (Ideal.Quotient.mk_surjective ((toQuotient T).hom (X : k[X]))).choose)

variable (T : (Spec (.of k[X])).Crystalline (lineMap k))

theorem mk_extension_X : Ideal.Quotient.mk T.obj.ideal ((extension T).hom (X : k[X])) =
    (toQuotient T).hom (X : k[X]) := by
  refine (congrArg (Ideal.Quotient.mk T.obj.ideal) (eval₂_X _ _)).trans
    (Ideal.Quotient.mk_surjective ((toQuotient T).hom (X : k[X]))).choose_spec

theorem C_comp_toQuotient : CommRingCat.ofHom C ≫ toQuotient T =
    T.obj.structureMap ≫ CommRingCat.ofHom (Ideal.Quotient.mk T.obj.ideal) := by
  refine Spec.map_injective ?_
  rw [← T.obj.toX_comp_π, Spec.map_comp, toQuotient, Spec.map_preimage]
  rfl

theorem extension_comp_mk :
    extension T ≫ CommRingCat.ofHom (Ideal.Quotient.mk T.obj.ideal) = toQuotient T := by
  refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a => ?_) (mk_extension_X T))
  refine (congrArg (Ideal.Quotient.mk T.obj.ideal) (eval₂_C _ _)).trans ?_
  exact congr($(C_comp_toQuotient T).hom a).symm

theorem mk_comp_extension :
    (Ideal.Quotient.mk T.obj.ideal).comp (extension T).hom = (toQuotient T).hom :=
  congrArg CommRingCat.Hom.hom (extension_comp_mk T)

theorem quasiFinite_toQuotient : (toQuotient T).hom.QuasiFinite := by
  have := T.obj.quasiFinite
  rw [← Spec.map_preimage T.obj.toX] at this
  exact (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).1 this

theorem finiteType_toQuotient : (toQuotient T).hom.FiniteType := by
  have := T.obj.finiteType
  rw [← Spec.map_preimage T.obj.toX] at this
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this

theorem ker_mk_le_nilradical :
    RingHom.ker (Ideal.Quotient.mk T.obj.ideal) ≤ nilradical T.obj.ring := by
  obtain ⟨n, hn⟩ : IsNilpotent T.obj.ideal := T.property
  rw [Ideal.mk_ker]
  intro x hx
  have := Ideal.pow_mem_pow hx n
  rw [hn] at this
  exact ⟨n, this⟩

theorem finiteType_extension : (extension T).hom.FiniteType :=
  Thickening.finiteType_of_comp (h := Ideal.Quotient.mk T.obj.ideal) Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact T.obj.ideal_fg) (ker_mk_le_nilradical T)
    (by rw [mk_comp_extension]; exact finiteType_toQuotient T)

theorem quasiFinite_extension : (extension T).hom.QuasiFinite :=
  Thickening.quasiFinite_of_comp (h := Ideal.Quotient.mk T.obj.ideal) Ideal.Quotient.mk_surjective
    (ker_mk_le_nilradical T) (by rw [mk_comp_extension]; exact quasiFinite_toQuotient T)
    (finiteType_extension T)

variable {T} {T' : (Spec (.of k[X])).Crystalline (lineMap k)}

theorem toQuotient_comp (φ : T ⟶ T') : toQuotient T' ≫ CommRingCat.ofHom
    (Ideal.quotientMap T.obj.ideal φ.hom.ringHom.hom φ.hom.le_comap) = toQuotient T := by
  refine Spec.map_injective ?_
  rw [Spec.map_comp, toQuotient, toQuotient, Spec.map_preimage, Spec.map_preimage]
  exact φ.hom.toX_comp

/-- The extension for `T` and the pullback of the one for `T'` are infinitesimally near. -/
theorem isNear_extension (φ : T ⟶ T') :
    IsNear (extension T) (extension T' ≫ φ.hom.ringHom) := by
  constructor
  · intro a
    refine (eval₂_C _ _).trans (Eq.trans ?_ (congrArg φ.hom.ringHom.hom (eval₂_C _ _)).symm)
    exact congr($(φ.hom.structureMap_comp).hom a).symm
  · refine ker_mk_le_nilradical T ?_
    rw [RingHom.mem_ker, map_sub, sub_eq_zero, mk_extension_X, ← toQuotient_comp φ]
    exact congrArg (Ideal.quotientMap T.obj.ideal φ.hom.ringHom.hom φ.hom.le_comap)
      (mk_extension_X T')

instance [IsNoetherianRing k] : IsNoetherianRing (CommRingCat.of k[X]) :=
  inferInstanceAs (IsNoetherianRing k[X])

/-- A right module over the differential operators of the affine line, as a D-crystal. -/
def lineCrystal [IsNoetherianRing k] {M : ModuleCat.{u} (CommRingCat.of k[X])}
    (D : DifferentialAction M) : Scheme.DCrystal upperShriek (Spec (.of k[X])) (lineMap k) where
  obj T := (functor (extension T) (quasiFinite_extension T) (finiteType_extension T)).obj M
  iso {T T'} φ :=
    D.taylorIso (isNear_extension φ) (quasiFinite_extension T) (finiteType_extension T)
        (φ.hom.quasiFinite.comp (quasiFinite_extension T'))
        (φ.hom.finiteType.comp (finiteType_extension T')) ≪≫
      (compIso (extension T') φ.hom.ringHom (quasiFinite_extension T') (finiteType_extension T')
        φ.hom.quasiFinite φ.hom.finiteType).app M
  iso_comp {T T' T''} φ ψ := by
    have h1 := congr(($(compIso_assoc (extension T'') ψ.hom.ringHom φ.hom.ringHom
      (quasiFinite_extension T'') (finiteType_extension T'') ψ.hom.quasiFinite ψ.hom.finiteType
      φ.hom.quasiFinite φ.hom.finiteType)).hom.app M)
    have h2 := D.compIso_taylorHom (isNear_extension ψ) (quasiFinite_extension T')
      (finiteType_extension T') (ψ.hom.quasiFinite.comp (quasiFinite_extension T''))
      (ψ.hom.finiteType.comp (finiteType_extension T'')) φ.hom.ringHom φ.hom.quasiFinite
      φ.hom.finiteType ((isNear_extension ψ).comp _)
    have h3 := D.taylorHom_comp (isNear_extension φ) (quasiFinite_extension T)
      (finiteType_extension T) (φ.hom.quasiFinite.comp (quasiFinite_extension T'))
      (φ.hom.finiteType.comp (finiteType_extension T')) ((isNear_extension ψ).comp φ.hom.ringHom)
      (isNear_extension (φ ≫ ψ)) ((φ ≫ ψ).hom.quasiFinite.comp (quasiFinite_extension T''))
      ((φ ≫ ψ).hom.finiteType.comp (finiteType_extension T''))
    refine Iso.ext ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.assoc _ _ _))
    refine Eq.trans ?_ (congrArg (_ ≫ · ≫ _) h2.symm)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (_ ≫ _ ≫ ·) h1.symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) h3.symm)
    exact Category.assoc _ _ _

theorem nonempty_functor_obj_iso {A : CommRingCat.{u}} [IsNoetherianRing A] {f : A ⟶ A}
    (hf : f = 𝟙 A) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (M : ModuleCat.{u} A) :
    Nonempty ((functor f hq ht).obj M ≅ M) := by
  subst hf
  exact ⟨(etaleIso (𝟙 A) hq ht (.of_bijective Function.bijective_id)).app M ≪≫
    (ModuleCat.extendScalarsId A).app M⟩

variable (k) in
/-- The affine line as a thickening of itself. -/
def lineSelf : (Spec (.of k[X])).Crystalline (lineMap k) where
  obj :=
    { ring := .of k[X]
      structureMap := CommRingCat.ofHom C
      ideal := ⊥
      toX := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ⊥))
      quasiFinite := (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).2
        (.of_finite (.of_surjective _ Ideal.Quotient.mk_surjective))
      finiteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
        (.of_surjective _ Ideal.Quotient.mk_surjective)
      ideal_fg := Submodule.fg_bot
      toX_comp_π := (Spec.map_comp _ _).symm }
  property := ⟨1, pow_one _⟩

variable (k) in
theorem extension_lineSelf : extension (lineSelf k) = 𝟙 _ := by
  have h := extension_comp_mk (lineSelf k)
  have h' : toQuotient (lineSelf k) = CommRingCat.ofHom (Ideal.Quotient.mk ⊥) :=
    Spec.preimage_map _
  refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
  have h2 := congr($(h.trans h').hom p)
  exact sub_eq_zero.1 ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 h2)

/-- The value of the D-crystal of `M` on the affine line itself is `M`. -/
theorem nonempty_lineCrystal_obj_iso [IsNoetherianRing k] {M : ModuleCat.{u} (CommRingCat.of k[X])}
    (D : DifferentialAction M) : Nonempty ((lineCrystal D).obj (lineSelf k) ≅ M) :=
  nonempty_functor_obj_iso (extension_lineSelf k) _ _ M

end ComplementaryLemmas.UpperShriek
