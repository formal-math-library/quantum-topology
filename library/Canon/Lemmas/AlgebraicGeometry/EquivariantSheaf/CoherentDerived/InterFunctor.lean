import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.QuasiCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FreeGenerators

/-!
# Sections on the intersections with one open

For an open `v` the module `U ↦ M (U ∩ v)` is an exact functor of the module `M`, to which `M`
maps by restriction: it is the direct image of the restriction of `M` to `v`.

## Main definitions

* `FurtherTheory.interFunctor`, `FurtherTheory.interUnit`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram LaurentPolynomial LaurentCoaction

noncomputable section

namespace FurtherTheory

variable {P : Type} [Preorder P] (X : GradedRingDiagram P)

/-- The function one as a morphism to a smaller open in one weight. -/
def resHom {U V : P} (h : U ≤ V) (d : ℤ) : (⟨U, d⟩ : X.Site) ⟶ ⟨V, d⟩ :=
  Site.homMk h (a := 1) (by
    rw [show d - d = 0 from sub_self _]
    exact one_mem_piece _)

theorem resHom_coe {U V : P} (h : U ≤ V) (d : ℤ) : (resHom X h d).1 = 1 := rfl

theorem resHom_comp {U V W : P} (h : U ≤ V) (h' : V ≤ W) (d : ℤ) :
    resHom X h d ≫ resHom X h' d = resHom X (h.trans h') d := Subtype.ext <| by
  rw [Site.comp_coe_eq _ _ h', resHom_coe, resHom_coe, resHom_coe, map_one, mul_one]

/-- It is invertible if the smaller open is the whole one. -/
theorem isIso_resHom {U V : P} (h : U ≤ V) (h' : V ≤ U) (d : ℤ) : IsIso (resHom X h d) :=
  ⟨resHom X h' d, resHom_comp X h h' d, resHom_comp X h' h d⟩

variable {X} in
/-- A map of modules is an isomorphism if it is one on all opens and weights. -/
theorem isIso_of_isIso_app {M N : X.Modules} (φ : M ⟶ N) (h : ∀ A, IsIso (φ.hom.app A)) :
    IsIso φ :=
  have : IsIso ((Linear.IsLinearCopresheaf ℂ X.Site).ι.map φ) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h
  isIso_of_reflects_iso _ (Linear.IsLinearCopresheaf ℂ X.Site).ι

variable [HasIntersections P] (v : P)

/-- Intersecting with `v`, on the functions that are morphisms. -/
def interHom {A B : X.Site} (f : A ⟶ B) :
    (⟨inter A.pos v, A.wt⟩ : X.Site) ⟶ ⟨inter B.pos v, B.wt⟩ :=
  ⟨X.res (le_inter_left B.pos v) f.1, res_mem_piece _ f.2.1, fun h => by
    rw [f.2.2 fun h' => h (inter_mono h' le_rfl), map_zero]⟩

theorem interHom_coe {A B : X.Site} (f : A ⟶ B) :
    (interHom X v f).1 = X.res (le_inter_left B.pos v) f.1 := rfl

/-- Intersecting with `v`, as a functor of opens and weights. -/
def interSite : X.Site ⥤ X.Site where
  obj A := ⟨inter A.pos v, A.wt⟩
  map f := interHom X v f
  map_id A := Subtype.ext (map_one _)
  map_comp {A B D} f g := Subtype.ext <| by
    by_cases h : B.pos ≤ D.pos
    · rw [Site.comp_coe_eq (interHom X v f) (interHom X v g) (inter_mono h le_rfl),
        interHom_coe, interHom_coe, interHom_coe, Site.comp_coe_eq f g h, map_mul, X.res_trans,
        X.res_trans]
    · have hz {A B : X.Site} : interHom X v (0 : A ⟶ B) = 0 := Subtype.ext (map_zero _)
      rw [Site.eq_zero_of_not_le g h, comp_zero, hz, hz, comp_zero]

instance : (interSite X v).Additive where
  map_add := Subtype.ext (map_add _ _ _)

instance : (interSite X v).Linear ℂ where
  map_smul _ _ := Subtype.ext (map_smul _ _ _)

/-- Restriction to the intersection with `v`. -/
def interRes : 𝟭 X.Site ⟶ interSite X v where
  app A := resHom X (le_inter_left A.pos v) A.wt
  naturality A B f := by
    change f ≫ resHom X _ B.wt = resHom X _ A.wt ≫ interHom X v f
    by_cases h : A.pos ≤ B.pos
    · refine Subtype.ext ?_
      rw [Site.comp_coe_eq f _ (le_inter_left B.pos v),
        Site.comp_coe_eq _ (interHom X v f) (inter_mono h le_rfl),
        resHom_coe, resHom_coe, interHom_coe, map_one, mul_one, one_mul]
    · have hz {A B : X.Site} : interHom X v (0 : A ⟶ B) = 0 := Subtype.ext (map_zero _)
      rw [Site.eq_zero_of_not_le f h, hz, comp_zero, zero_comp]

/-- The sections of a module on the intersections with `v`. -/
def interFunctor : X.Modules ⥤ X.Modules :=
  Linear.RightModule.restrict (interSite X v)

instance : (interFunctor X v).Additive :=
  inferInstanceAs (Linear.RightModule.restrict (k := ℂ) (interSite X v)).Additive

instance : PreservesFiniteLimits (interFunctor X v) :=
  inferInstanceAs (PreservesFiniteLimits (Linear.RightModule.restrict (k := ℂ) (interSite X v)))

instance : PreservesFiniteColimits (interFunctor X v) :=
  inferInstanceAs (PreservesFiniteColimits (Linear.RightModule.restrict (k := ℂ) (interSite X v)))

/-- The restriction of the sections to the intersections with `v`. -/
def interUnit : 𝟭 X.Modules ⟶ interFunctor X v where
  app M := ObjectProperty.homMk
    { app := fun A => M.obj.map ((interRes X v).app A)
      naturality := fun A B f => by
        change M.obj.map f ≫ M.obj.map _ = M.obj.map _ ≫ M.obj.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg M.obj.map ((interRes X v).naturality f) }
  naturality M N φ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun A =>
    (φ.hom.naturality ((interRes X v).app A)).symm

theorem interUnit_app_app (M : X.Modules) (A : X.Site) :
    ((interUnit X v).app M).hom.app A =
      M.obj.map (resHom X (le_inter_left A.pos v) A.wt) := rfl

/-- The sections on the intersections with `v` do not change under a further intersection. -/
instance (M : X.Modules) : IsIso ((interUnit X v).app ((interFunctor X v).obj M)) :=
  isIso_of_isIso_app _ fun A => by
    have e : (interSite X v).map (resHom X (le_inter_left A.pos v) A.wt) =
        resHom X (inter_mono (le_inter_left A.pos v) le_rfl) A.wt :=
      Subtype.ext (map_one (X.res (le_inter_left (inter A.pos v) v)))
    have : IsIso ((interSite X v).map (resHom X (le_inter_left A.pos v) A.wt)) :=
      e ▸ isIso_resHom X _ (inter_le le_rfl (le_inter_right A.pos v)) A.wt
    exact M.obj.map_isIso ((interSite X v).map (resHom X (le_inter_left A.pos v) A.wt))

instance (M : X.Modules) : IsIso ((interFunctor X v).map ((interUnit X v).app M)) :=
  isIso_of_isIso_app _ fun A => by
    have := isIso_resHom X (le_inter_left (inter A.pos v) v)
      (inter_le le_rfl (le_inter_right A.pos v)) A.wt
    exact M.obj.map_isIso (resHom X (le_inter_left (inter A.pos v) v) A.wt)

variable {X v}

/-- The functions act through their restrictions to the intersections. -/
theorem interFunctor_smul (M : X.Modules) {U : P} (f : X.ring U)
    (y : Tot ((interFunctor X v).obj M) U) :
    f • y = X.res (le_inter_left U v) f • (show Tot M (inter U v) from y) := by
  induction y using DirectSum.induction_on with
  | zero => exact (smul_zero f).trans (smul_zero (A := Tot M (inter U v)) _).symm
  | add y z hy hz =>
    exact (smul_add f y z).trans ((congrArg₂ (· + ·) hy hz).trans
      (smul_add (A := Tot M (inter U v)) _ y z).symm)
  | of d x =>
    refine DFinsupp.ext fun e => (smul_totOf_apply (M := (interFunctor X v).obj M) f d e x).trans
      (Eq.trans ?_ (smul_totOf_apply (M := M) (X.res (le_inter_left U v) f) d e x).symm)
    refine congrArg (fun k => M.obj.map k x) (Subtype.ext ?_)
    show X.res _ ((X.coaction U f).coeff (e - d)) = (X.coaction _ (X.res _ f)).coeff (e - d)
    rw [X.res_equivariant, LaurentCoaction.coeff_eval₂_C_comp]
    rfl

omit [HasIntersections P] in
/-- The components of a restriction are the restrictions of the components. -/
theorem totRes_apply {M : X.Modules} {U V : P} (h : U ≤ V) (y : Tot M U) (d : ℤ) :
    totRes M h y d = M.obj.map (homComponent h d d 1) (y d) := by
  induction y using DirectSum.induction_on with
  | zero => exact (congrArg (fun z => (z : Tot M _) d) (map_zero _)).trans (map_zero _).symm
  | add a b ha hb => simp only [map_add, DirectSum.add_apply, ha, hb]
  | of d' s =>
    rw [← one_smul (X.ring V) (totRes M h _)]
    show ((1 : X.ring V) • totRes M _ (totOf M U d' s)) d = _
    rw [smul_totRes_totOf_apply]
    by_cases hd : d' = d
    · subst hd
      simp [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne (β := fun d : ℤ => M.obj.obj (⟨U, d⟩ : X.Site)) d' d s
          (Ne.symm hd), map_zero, show homComponent (X := X) h d' d 1 = 0 from Subtype.ext <| by
          show (X.coaction _ (1 : X.ring V)).coeff (d - d') = 0
          rw [(mem_piece _).1 (one_mem_piece _), coeff_C_mul_T, if_neg (by omega)],
        Functor.map_zero]
      rfl

/-- The restriction is that of the intersections. -/
theorem interFunctor_totRes (M : X.Modules) {U V : P} (h : U ≤ V)
    (y : Tot ((interFunctor X v).obj M) U) :
    totRes ((interFunctor X v).obj M) h y =
      totRes M (inter_mono h le_rfl) (show Tot M (inter U v) from y) := by
  refine DFinsupp.ext fun d => (totRes_apply (M := (interFunctor X v).obj M) h y d).trans
    (Eq.trans ?_ (totRes_apply (M := M) (inter_mono h le_rfl) y d).symm)
  refine congrArg (fun k => M.obj.map k (y d)) (Subtype.ext ?_)
  have h1 {W : P} : (1 : X.ring W) ∈ X.piece W (d - d) := by
    rw [sub_self]
    exact one_mem_piece W
  rw [homComponent_coe _ h1]
  exact (congrArg (X.res _) (homComponent_coe h h1)).trans (map_one _)

/-- The map to the sections on the intersections is restriction. -/
theorem totMap_interUnit (M : X.Modules) (v : P) {U : P} (z : Tot M U) :
    totMap U ((interUnit X v).app M) z = totRes M (le_inter_left U v) z := by
  refine DFinsupp.ext fun d => (totMapLin_apply _ z d).trans (Eq.trans ?_ (totRes_apply _ z d).symm)
  rw [interUnit_app_app]
  refine congrArg (fun k => M.obj.map k (z d)) (Subtype.ext (homComponent_coe _ ?_).symm)
  rw [sub_self]
  exact one_mem_piece _

/-- Inside `v` nothing changes. -/
theorem bijective_totMap_interUnit (M : X.Modules) {v U : P} (h : v ≤ U) :
    Function.Bijective (totMap U ((interUnit X v).app M)) :=
  Function.bijective_iff_has_inverse.2 ⟨fun y => totRes M (inter_le le_rfl h) y,
    fun z => (congrArg (totRes M _) (totMap_interUnit M v z)).trans
      ((totRes_trans _ _ _).trans (totRes_self _)),
    fun _ => (totMap_interUnit M v _).trans ((totRes_trans _ _ _).trans (totRes_self _))⟩

/-- The sections on the intersections with `v` of a quasi-coherent module form one. -/
theorem isQuasiCoherent_interFunctor {M : X.Modules} (hM : isQuasiCoherent X M) (v : P) :
    isQuasiCoherent X ((interFunctor X v).obj M) := by
  intro U V h g hg
  have key := hM (inter_mono h le_rfl) _ (hg.res (le_inter_left U v)
    ⟨by
      rintro _ (rfl | rfl)
      exacts [le_inter_left _ _, inter_mono h le_rfl],
    fun Z hZ => inter_le (hZ (Set.mem_insert _ _))
      ((le_inter_right U v).trans (hZ (Set.mem_insert_of_mem _ rfl)))⟩)
  refine ⟨fun y => ?_, fun z hz => ?_⟩
  · obtain ⟨n, z, hz⟩ := key.exists_totRes_eq y
    refine ⟨n, z, (interFunctor_totRes M h z).trans (hz.trans (Eq.trans ?_
      (interFunctor_smul M _ y).symm))⟩
    rw [map_pow, X.res_trans, X.res_trans]
  · obtain ⟨n, hn⟩ := key.exists_smul_eq_zero z ((interFunctor_totRes M h z).symm.trans hz)
    refine ⟨n, (interFunctor_smul M _ z).trans ?_⟩
    rw [map_pow]
    exact hn

end FurtherTheory

end
