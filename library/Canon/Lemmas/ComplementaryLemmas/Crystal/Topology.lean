import Canon.AlgebraicGeometry.DModule.Crystal
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# Fibre products and sheaves on the crystalline site

* `ComplementaryLemmas.Crystal.isPullback_fibre`: the category of pairs `(S, Ŝ)` has fibre products,
  formed in both entries.
* `ComplementaryLemmas.Crystal.isSheaf_comp`: an fppf sheaf `F` on schemes gives the sheaf
  `(S, Ŝ) ↦ F(Ŝ)` for the étale crystalline topology.
* `ComplementaryLemmas.Crystal.isSheaf_structurePresheaf`, `ComplementaryLemmas.Crystal.isSheaf_units`,
  `ComplementaryLemmas.Crystal.isSheaf_ideal`: the functions on `Ŝ`, the invertible functions, and the
  functions that vanish on `S` are sheaves.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

namespace ComplementaryLemmas.Crystal

/-- On `S = Spec (R/I)` a morphism of pairs is quasi-finite. -/
theorem quasiFinite_quotientMap {R R' : Type*} [CommRing R] [CommRing R'] {I : Ideal R}
    {J : Ideal R'} {φ : R →+* R'} (h : I ≤ J.comap φ) (hφ : φ.QuasiFinite) :
    (Ideal.quotientMap J φ h).QuasiFinite :=
  RingHom.QuasiFinite.of_comp (g := Ideal.Quotient.mk I) (by
    rw [Ideal.quotientMap_comp_mk]
    exact .comp (.of_finite (.of_surjective _ Ideal.Quotient.mk_surjective)) hφ)

/-- On `S = Spec (R/I)` a morphism of pairs is of finite type. -/
theorem finiteType_quotientMap {R R' : Type*} [CommRing R] [CommRing R'] {I : Ideal R}
    {J : Ideal R'} {φ : R →+* R'} (h : I ≤ J.comap φ) (hφ : φ.FiniteType) :
    (Ideal.quotientMap J φ h).FiniteType :=
  RingHom.FiniteType.of_comp_finiteType (f := Ideal.Quotient.mk I) (by
    rw [Ideal.quotientMap_comp_mk]
    exact .comp (.of_surjective _ Ideal.Quotient.mk_surjective) hφ)

variable {k : CommRingCat.{u}} {X : Scheme.{u}} {π : X ⟶ Spec k} {T T₁ T₂ : X.Crystalline π}
  (f : T₁ ⟶ T) (g : T₂ ⟶ T) {P : CommRingCat.{u}} {a : T₁.obj.ring ⟶ P} {b : T₂.obj.ring ⟶ P}

/-- The ideal of `S₁ ×_S S₂`. -/
def fibreIdeal (a : T₁.obj.ring ⟶ P) (b : T₂.obj.ring ⟶ P) : Ideal P :=
  T₁.obj.ideal.map a.hom ⊔ T₂.obj.ideal.map b.hom

/-- The projection to `Ŝ₁` carries `S₁ ×_S S₂` into `S₁`. -/
theorem fst_le : T₁.obj.ideal ≤ (fibreIdeal a b).comap a.hom :=
  Ideal.map_le_iff_le_comap.1 le_sup_left

/-- The projection to `Ŝ₂` carries `S₁ ×_S S₂` into `S₂`. -/
theorem snd_le : T₂.obj.ideal ≤ (fibreIdeal a b).comap b.hom :=
  Ideal.map_le_iff_le_comap.1 le_sup_right

/-- `Ŝ₁ ×_Ŝ Ŝ₂` is a nilpotent thickening of `S₁ ×_S S₂`. -/
theorem isNilpotent_fibreIdeal : IsNilpotent (fibreIdeal a b) :=
  Commute.isNilpotent_add (Commute.all (T₁.obj.ideal.map a.hom) (T₂.obj.ideal.map b.hom))
    (IsNilpotent.map T₁.property (Ideal.mapHom a.hom))
    (IsNilpotent.map T₂.property (Ideal.mapHom b.hom))

variable {f g} (h : IsPushout f.hom.ringHom g.hom.ringHom a b)

include h

/-- The projection `Ŝ₁ ×_Ŝ Ŝ₂ → Ŝ₁` is quasi-finite. -/
theorem quasiFinite_fst : a.hom.QuasiFinite :=
  have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
    RingHom.QuasiFinite.isStableUnderBaseChange
  (RingHom.toMorphismProperty RingHom.QuasiFinite).of_isPushout h g.hom.quasiFinite

/-- The projection `Ŝ₁ ×_Ŝ Ŝ₂ → Ŝ₁` is of finite type. -/
theorem finiteType_fst : a.hom.FiniteType :=
  have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
    RingHom.finiteType_isStableUnderBaseChange
  (RingHom.toMorphismProperty RingHom.FiniteType).of_isPushout h g.hom.finiteType

/-- The pair `(S₁ ×_S S₂, Ŝ₁ ×_Ŝ Ŝ₂)`. -/
def fibre : X.Crystalline π where
  obj :=
    { ring := P
      structureMap := T₁.obj.structureMap ≫ a
      ideal := fibreIdeal a b
      toX := Spec.map (CommRingCat.ofHom (Ideal.quotientMap (fibreIdeal a b) a.hom fst_le)) ≫
        T₁.obj.toX
      quasiFinite := MorphismProperty.comp_mem _ _ _ (HasRingHomProperty.Spec_iff.2
        (quasiFinite_quotientMap fst_le (quasiFinite_fst h))) T₁.obj.quasiFinite
      finiteType := MorphismProperty.comp_mem _ _ _ (HasRingHomProperty.Spec_iff.2
        (finiteType_quotientMap fst_le (finiteType_fst h))) T₁.obj.finiteType
      ideal_fg := Submodule.FG.sup (T₁.obj.ideal_fg.map _) (T₂.obj.ideal_fg.map _)
      toX_comp_π := by
        rw [Category.assoc, T₁.obj.toX_comp_π, ← Spec.map_comp]
        rfl }
  property := isNilpotent_fibreIdeal

/-- The projection to `(S₁, Ŝ₁)`. -/
def fibreFst : fibre h ⟶ T₁ :=
  ⟨⟨a, rfl, fst_le, quasiFinite_fst h, finiteType_fst h, rfl⟩⟩

/-- The two maps from `S₁ ×_S S₂` to `X` agree. -/
theorem toX_snd :
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap (fibreIdeal a b) b.hom snd_le)) ≫ T₂.obj.toX =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap (fibreIdeal a b) a.hom fst_le)) ≫
        T₁.obj.toX := by
  rw [← f.hom.toX_comp, ← g.hom.toX_comp, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x => ?_))
  exact congrArg (Ideal.Quotient.mk (fibreIdeal a b)) (congrArg (fun q => q.hom x) h.w.symm)

/-- The two structure maps of `Ŝ₁ ×_Ŝ Ŝ₂` agree. -/
theorem structureMap_snd : T₂.obj.structureMap ≫ b = T₁.obj.structureMap ≫ a := by
  rw [← g.hom.structureMap_comp, ← f.hom.structureMap_comp, Category.assoc, Category.assoc, h.w]

/-- The projection to `(S₂, Ŝ₂)`. -/
def fibreSnd : fibre h ⟶ T₂ :=
  ⟨⟨b, structureMap_snd h, snd_le, quasiFinite_fst h.flip, finiteType_fst h.flip, toX_snd h⟩⟩

section Lift

variable {T' : X.Crystalline π} (p : T' ⟶ T₁) (q : T' ⟶ T₂) {d : P ⟶ T'.obj.ring}
  (hd : a ≫ d = p.hom.ringHom) (hd' : b ≫ d = q.hom.ringHom)

omit h

include hd in
/-- The factorisation of `T' → T₁`, as ring maps. -/
theorem comp_eq : d.hom.comp a.hom = p.hom.ringHom.hom := congrArg CommRingCat.Hom.hom hd

include hd hd' in
/-- A map to the fibre product carries `S'` into `S₁ ×_S S₂`. -/
theorem fibreIdeal_le : fibreIdeal a b ≤ T'.obj.ideal.comap d.hom := by
  refine sup_le (Ideal.map_le_iff_le_comap.2 ?_) (Ideal.map_le_iff_le_comap.2 ?_)
  · rw [Ideal.comap_comap, comp_eq p hd]
    exact p.hom.le_comap
  · rw [Ideal.comap_comap, comp_eq q hd']
    exact q.hom.le_comap

/-- A map to the fibre product is a map over `X`. -/
theorem toX_lift : Spec.map (CommRingCat.ofHom (Ideal.quotientMap T'.obj.ideal d.hom
      (fibreIdeal_le p q hd hd'))) ≫
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap (fibreIdeal a b) a.hom fst_le)) ≫
      T₁.obj.toX = T'.obj.toX := by
  rw [← p.hom.toX_comp, ← Category.assoc, ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x => ?_))
  exact congrArg (Ideal.Quotient.mk T'.obj.ideal) (congrArg (fun q => q.hom x) hd)

/-- The map to the fibre product. -/
def fibreLift : T' ⟶ fibre h :=
  ⟨⟨d, by
    change (T₁.obj.structureMap ≫ a) ≫ d = _
    rw [Category.assoc, hd, p.hom.structureMap_comp], fibreIdeal_le p q hd hd',
    .of_comp (g := a.hom) ((comp_eq p hd).symm ▸ p.hom.quasiFinite),
    .of_comp_finiteType (f := a.hom) ((comp_eq p hd).symm ▸ p.hom.finiteType),
    toX_lift p q hd hd'⟩⟩

end Lift

/-- `(S₁ ×_S S₂, Ŝ₁ ×_Ŝ Ŝ₂)` is the fibre product in `X_cr`. -/
theorem isPullback_fibre : IsPullback (fibreFst h) (fibreSnd h) f g where
  w := ObjectProperty.hom_ext _ (ThickeningPair.Hom.ext h.w)
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s => fibreLift h s.fst s.snd
      (h.inl_desc _ _ (congrArg (fun q => q.hom.ringHom) s.condition)) (h.inr_desc _ _ _))
    (fun _ => ObjectProperty.hom_ext _ (ThickeningPair.Hom.ext (h.inl_desc _ _ _)))
    (fun _ => ObjectProperty.hom_ext _ (ThickeningPair.Hom.ext (h.inr_desc _ _ _)))
    (fun _ _ hm hm' => ObjectProperty.hom_ext _ (ThickeningPair.Hom.ext (h.hom_ext
      ((congrArg (fun q => q.hom.ringHom) hm).trans (h.inl_desc _ _ _).symm)
      ((congrArg (fun q => q.hom.ringHom) hm').trans (h.inr_desc _ _ _).symm))))⟩

omit h

instance : HasPullbacks (X.Crystalline π) :=
  have (T T₁ T₂ : X.Crystalline π) (f : T₁ ⟶ T) (g : T₂ ⟶ T) : HasLimit (cospan f g) :=
    (isPullback_fibre (IsPushout.of_hasPushout f.hom.ringHom g.hom.ringHom)).hasPullback
  hasPullbacks_of_hasLimit_cospan _

instance : PreservesLimitsOfShape WalkingCospan (Crystalline.toScheme X π) where
  preservesLimit {K} := by
    have h := IsPushout.of_hasPushout (K.map WalkingCospan.Hom.inl).hom.ringHom
      (K.map WalkingCospan.Hom.inr).hom.ringHom
    have : PreservesLimit (cospan (K.map WalkingCospan.Hom.inl) (K.map WalkingCospan.Hom.inr))
        (Crystalline.toScheme X π) :=
      preservesLimit_of_preserves_limit_cone (isPullback_fibre h).isLimit
        ((isLimitMapConePullbackConeEquiv _ (isPullback_fibre h).w).symm
          (isPullback_SpecMap_of_isPushout _ _ _ _ h).isLimit)
    exact preservesLimit_of_iso_diagram _ (diagramIsoCospan K).symm

instance : (cartesian X π).IsMultiplicative where
  id_mem T := Ideal.map_id _
  comp_mem φ ψ hφ hψ := by
    change Ideal.map (φ.hom.ringHom.hom.comp ψ.hom.ringHom.hom) _ = _
    rw [← Ideal.map_map, show Ideal.map ψ.hom.ringHom.hom _ = _ from hψ]
    exact hφ

instance : (cartesian X π).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun T T' φ (_ : IsIso φ) => by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 φ.hom.le_comap) fun x hx => ?_
    have h : φ.hom.ringHom.hom ((inv φ).hom.ringHom.hom x) = x :=
      congrArg (fun q => q.hom.ringHom.hom x) (IsIso.hom_inv_id φ)
    rw [← h]
    exact Ideal.mem_map_of_mem _ ((inv φ).hom.le_comap hx)

/-- If `S₂` is the preimage of `S`, then `S₁ ×_S S₂` is the preimage of `S₁`. -/
theorem cartesian_fibreFst (h : IsPushout f.hom.ringHom g.hom.ringHom a b)
    (hg : cartesian X π g) : cartesian X π (fibreFst h) := by
  refine (sup_eq_left.2 ?_).symm
  rw [← show T.obj.ideal.map g.hom.ringHom.hom = T₂.obj.ideal from hg, Ideal.map_map,
    ← show a.hom.comp f.hom.ringHom.hom = b.hom.comp g.hom.ringHom.hom from
      congrArg CommRingCat.Hom.hom h.w, ← Ideal.map_map]
  exact Ideal.map_mono (Ideal.map_le_iff_le_comap.2 f.hom.le_comap)

instance : (cartesian X π).IsStableUnderBaseChange where
  of_isPullback {_ _ _ _ f g _ _} sq hg := by
    have h := IsPushout.of_hasPushout f.hom.ringHom g.hom.ringHom
    rw [← sq.flip.isoIsPullback_hom_fst _ _ (isPullback_fibre h)]
    exact (cartesian X π).comp_mem _ _
      (MorphismProperty.of_isIso _ _) (cartesian_fibreFst h hg)

/-- The covering families of the étale crystalline topology. -/
abbrev covering (X : Scheme.{u}) (π : X ⟶ Spec k) : Precoverage (X.Crystalline π) :=
  etalePrecoverage.comap (Crystalline.toScheme X π) ⊓ (cartesian X π).precoverage

/-- Coverings by morphisms of a class stable under composition and base change. -/
theorem covering_stable (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] : (precoverage P).IsStableUnderBaseChange ∧
      (precoverage P).IsStableUnderComposition ∧ (precoverage P).HasIsos :=
  ⟨inferInstance, inferInstance, inferInstance⟩

instance : etalePrecoverage.{u}.IsStableUnderBaseChange := (covering_stable @Etale).1

instance : etalePrecoverage.{u}.IsStableUnderComposition := (covering_stable @Etale).2.1

instance : etalePrecoverage.{u}.HasIsos := (covering_stable @Etale).2.2

/-- Étale coverings are fppf coverings. -/
theorem etalePrecoverage_le : etalePrecoverage.{u} ≤ fppfPrecoverage :=
  precoverage_mono fun _ _ _ (_ : Etale _) => ⟨inferInstance, inferInstance⟩

/-- A presheaf on schemes that is an fppf sheaf gives a sheaf `(S, Ŝ) ↦ F(Ŝ)` on `X_cr`. -/
theorem isSheaf_comp (F : Scheme.{u}ᵒᵖ ⥤ Type u) (hF : Presieve.IsSheaf fppfTopology F) :
    Presieve.IsSheaf (crystallineTopology X π) ((Crystalline.toScheme X π).op ⋙ F) := by
  refine (Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange
    (J := covering X π) _).2 fun T R hR => ?_
  have := (covering X π).hasPairwisePullbacks_of_mem hR
  exact (Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks _ _ _).2
    (hF.isSheafFor_of_mem_precoverage (etalePrecoverage_le _ hR.1))

/-- Functions on schemes are the maps to the affine line. -/
def gammaIso : yoneda.obj (Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)))) ≅
    Scheme.Γ ⋙ forget CommRingCat.{u} :=
  NatIso.ofComponents (fun _ => ((AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1}).trans
    (Equiv.funUnique PUnit.{u + 1} _)).toIso) fun f => by
      ext g
      exact AffineSpace.toSpecMvPolyIntEquiv_comp _ f.unop g PUnit.unit

/-- Functions on schemes form an fppf sheaf. -/
theorem isSheaf_gamma : Presieve.IsSheaf fppfTopology (Scheme.Γ ⋙ forget CommRingCat.{u}) :=
  Presieve.isSheaf_iso _ gammaIso (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

/-- `O_cr` is a sheaf. -/
theorem isSheaf_structurePresheaf : Presieve.IsSheaf (crystallineTopology X π)
    (crystallineStructurePresheaf X π ⋙ forget CommRingCat) :=
  Presieve.isSheaf_iso _ (NatIso.ofComponents
    (fun T => (forget CommRingCat).mapIso (Scheme.ΓSpecIso T.unop.obj.ring)) fun φ => by
      ext x
      exact congrArg (fun q => q.hom x) (Scheme.ΓSpecIso_naturality φ.unop.hom.ringHom))
    (isSheaf_comp _ isSheaf_gamma)

/-- Functions on an affine scheme that agree on an étale covering are equal. -/
theorem eq_of_covering {R : CommRingCat.{u}} {ι : Type*} {A : ι → CommRingCat.{u}}
    (f : ∀ i, R ⟶ A i) (h : Presieve.ofArrows (fun i => Spec (A i)) (fun i => Spec.map (f i)) ∈
      etalePrecoverage (Spec R))
    {x y : R} (hxy : ∀ i, (f i).hom x = (f i).hom y) : x = y := by
  have hs := (isSheaf_gamma.isSheafFor_of_mem_precoverage (etalePrecoverage_le _ h)).isSeparatedFor
  refine (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).1 (hs.ext ?_)
  rintro _ _ ⟨i⟩
  have e (z : R) := congrArg (fun q => q.hom z) (Scheme.ΓSpecIso_inv_naturality (f i))
  exact (e x).symm.trans ((congrArg (Scheme.ΓSpecIso (A i)).inv.hom (hxy i)).trans (e y))

/-- `S' = Ŝ' ×_Ŝ S` if the ideal of `S'` is generated by that of `S`. -/
theorem isPushout_quotient {R R' : CommRingCat.{u}} (φ : R ⟶ R') {I : Ideal R} {I' : Ideal R'}
    (h : I.map φ.hom = I') :
    IsPushout (CommRingCat.ofHom (Ideal.Quotient.mk I)) φ
      (CommRingCat.ofHom (Ideal.quotientMap I' φ.hom (Ideal.map_le_iff_le_comap.1 h.le)))
      (CommRingCat.ofHom (Ideal.Quotient.mk I')) where
  w := rfl
  isColimit' := by
    have key (s : PushoutCocone (CommRingCat.ofHom (Ideal.Quotient.mk I)) φ) (x : R) :
        s.inl.hom (Ideal.Quotient.mk I x) = s.inr.hom (φ.hom x) :=
      congrArg (fun q => q.hom x) s.condition
    have hI' (s : PushoutCocone (CommRingCat.ofHom (Ideal.Quotient.mk I)) φ) (x : R')
        (hx : x ∈ I') : s.inr.hom x = 0 := by
      rw [← RingHom.mem_ker]
      refine (Ideal.map_le_iff_le_comap.2 fun y hy => ?_ : I.map φ.hom ≤ _) (h ▸ hx)
      rw [Ideal.mem_comap, RingHom.mem_ker, ← key, Ideal.Quotient.eq_zero_iff_mem.2 hy, map_zero]
    exact ⟨PushoutCocone.IsColimit.mk _
      (fun s => CommRingCat.ofHom (Ideal.Quotient.lift I' s.inr.hom (hI' s)))
      (fun s => CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext
        (RingHom.ext fun x => (key s x).symm)))
      (fun _ => rfl)
      (fun s m _ hm => CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext
        (congrArg CommRingCat.Hom.hom hm)))⟩

/-- For a covering of `(S, Ŝ)`, a function on `Ŝ` that vanishes on each `S_i` vanishes on `S`. -/
theorem mem_ideal_of_covering {T : X.Crystalline π} {R : Presieve T} (hR : R ∈ covering X π T)
    {x : T.obj.ring} (hx : ∀ ⦃T'⦄ (φ : T' ⟶ T), R φ → φ.hom.ringHom.hom x ∈ T'.obj.ideal) :
    x ∈ T.obj.ideal := by
  obtain ⟨ι, T', φ, rfl⟩ := R.exists_eq_ofArrows
  have h := hR.1
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine eq_of_covering _ (Precoverage.mem_coverings_of_isPullback _ h
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk T.obj.ideal))) _ _ fun i =>
      isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_quotient (φ i).hom.ringHom (hR.2 ⟨i⟩)))
    fun i => ?_
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (hx (φ i) ⟨i⟩)

/-- A function that is invertible on a covering is invertible. -/
theorem isUnit_of_covering {T : X.Crystalline π} {R : Presieve T} (hR : R ∈ covering X π T)
    {x : T.obj.ring} (hx : ∀ ⦃T'⦄ (φ : T' ⟶ T), R φ → IsUnit (φ.hom.ringHom.hom x)) :
    IsUnit x := by
  obtain ⟨ι, T', φ, rfl⟩ := R.exists_eq_ofArrows
  have h := hR.1
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at h
  by_contra hu
  obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits hu
  obtain ⟨i, q, hq⟩ := ((ofArrows_mem_precoverage_iff @Etale).1 h).1 ⟨m, hm.isPrime⟩
  have : x ∈ (PrimeSpectrum.comap (φ i).hom.ringHom.hom q).asIdeal := by
    rw [show PrimeSpectrum.comap (φ i).hom.ringHom.hom q = ⟨m, hm.isPrime⟩ from hq]
    exact hxm
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ this (hx (φ i) ⟨i⟩))

variable (X π)

/-- `I_cr(S, Ŝ)`, the ideal of `S` in `O(Ŝ)`, as a subpresheaf of `O_cr`. -/
def idealSubfunctor : Subfunctor (crystallineStructurePresheaf X π ⋙ forget CommRingCat) where
  obj T := {x | x ∈ T.unop.obj.ideal}
  map φ _ hx := φ.unop.hom.le_comap hx

/-- The units of `O_cr`. -/
def unitsSubfunctor : Subfunctor (crystallineStructurePresheaf X π ⋙ forget CommRingCat) where
  obj T := {x : T.unop.obj.ring | IsUnit x}
  map φ _ hx := hx.map φ.unop.hom.ringHom.hom

/-- `I_cr` is a sheaf. -/
theorem isSheaf_ideal :
    Presieve.IsSheaf (crystallineTopology X π) (idealSubfunctor X π).toFunctor := by
  refine (Subfunctor.isSheaf_iff _ isSheaf_structurePresheaf).2 fun T s hs => ?_
  obtain ⟨R, hR, hle⟩ := (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition
    (J := covering X π)).1 hs
  exact mem_ideal_of_covering hR fun T' φ hφ => hle _ _ hφ

/-- `O(Ŝ)ˣ` is the set of units of `O(Ŝ)`. -/
def unitsIso :
    (unitsSubfunctor X π).toFunctor ≅ crystallineUnits X π ⋙ forget CommGrpCat :=
  NatIso.ofComponents (fun T => Equiv.toIso (X := (unitsSubfunctor X π).toFunctor.obj T)
    (Y := (T.unop.obj.ring)ˣ)
    ⟨fun x => IsUnit.unit x.2, fun x => ⟨Units.val x, Units.isUnit x⟩, fun _ => rfl,
      fun _ => Units.ext rfl⟩) fun φ => by
    ext x
    exact Units.ext rfl

/-- `O*_cr` is a sheaf. -/
theorem isSheaf_units :
    Presieve.IsSheaf (crystallineTopology X π) (crystallineUnits X π ⋙ forget CommGrpCat) := by
  refine Presieve.isSheaf_iso _ (unitsIso X π)
    ((Subfunctor.isSheaf_iff _ isSheaf_structurePresheaf).2 fun T s hs => ?_)
  obtain ⟨R, hR, hle⟩ := (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition
    (J := covering X π)).1 hs
  exact isUnit_of_covering hR fun T' φ hφ => hle _ _ hφ

end ComplementaryLemmas.Crystal
