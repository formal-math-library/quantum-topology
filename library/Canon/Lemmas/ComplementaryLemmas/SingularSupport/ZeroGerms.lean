import Canon.Lemmas.ComplementaryLemmas.SingularSupport.SupportStalk

/-!
# Sheaves all of whose sections have a zero germ

Consider the sheaves such that every section over a nonempty open set has a zero germ; constant
sheaves are not among them. The complexes whose cohomology sheaves have this property form a
localizing subcategory of the derived category.

## Main results

* `ComplementaryLemmas.HasZeroGerms.of_exact`, `ComplementaryLemmas.HasZeroGerms.of_isColimit`: extensions,
  subsheaves, quotients and coproducts.
-/

universe w u

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Sheaf.Microlocal ZeroObject

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Ring k] {X : TopCat.{u}}

/-- Every section of the sheaf over a nonempty open set has a zero germ. -/
def HasZeroGerms (F : TopCat.Sheaf (ModuleCat.{u} k) X) : Prop :=
  ∀ (U : Opens X) (s : F.presheaf.obj (op U)), (U : Set X).Nonempty →
    ∃ (x : X) (hx : x ∈ U), F.presheaf.germ U x hx s = 0

/-- Morphisms of sheaves preserve zero germs. -/
theorem germ_app_eq_zero {F G : TopCat.Sheaf (ModuleCat.{u} k) X} (f : F ⟶ G) {U : Opens X}
    {s : F.presheaf.obj (op U)} {x : X} (hx : x ∈ U) (h : F.presheaf.germ U x hx s = 0) :
    G.presheaf.germ U x hx (f.hom.app _ s) = 0 :=
  (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx f.hom s).symm.trans
    ((congrArg _ h).trans (map_zero ((moduleStalk k x).map f).hom))

/-- The property passes to the middle term of an exact sequence. -/
theorem HasZeroGerms.of_exact {S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} k) X)} (hS : S.Exact)
    (h₁ : HasZeroGerms S.X₁) (h₃ : HasZeroGerms S.X₃) : HasZeroGerms S.X₂ := by
  intro U s hU
  obtain ⟨x, hx, h⟩ := h₃ U (S.g.hom.app _ s) hU
  obtain ⟨t, ht⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hS.map (moduleStalk k x))
    (S.X₂.presheaf.germ U x hx s) ((TopCat.Presheaf.stalkFunctor_map_germ_apply ..).trans h)
  obtain ⟨W, hxW, r, rfl⟩ := S.X₁.presheaf.exists_germ_eq t
  obtain ⟨V, hxV, i, j, hij⟩ := S.X₂.presheaf.germ_eq x hxW hx _ _
    ((TopCat.Presheaf.stalkFunctor_map_germ_apply ..).symm.trans ht)
  obtain ⟨y, hy, hr⟩ := h₁ V (S.X₁.presheaf.map i.op r) ⟨x, hxV⟩
  refine ⟨y, j.le hy, ?_⟩
  rw [← TopCat.Presheaf.germ_res_apply _ j y hy, ← hij, TopCat.Presheaf.germ_res_apply]
  exact germ_app_eq_zero S.f _ ((TopCat.Presheaf.germ_res_apply ..).symm.trans hr)

/-- The germs at `x` of the sections that have zero germs in every nonempty open set. -/
def zeroGermSubmodule (F : TopCat.Sheaf (ModuleCat.{u} k) X) (x : X) :
    Submodule k (F.presheaf.stalk x) where
  carrier := {t | ∃ (U : Opens X) (hx : x ∈ U) (s : F.presheaf.obj (op U)),
    F.presheaf.germ U x hx s = t ∧ ∀ V ≤ U, (V : Set X).Nonempty →
      ∃ (y : X) (hy : y ∈ U), y ∈ V ∧ F.presheaf.germ U y hy s = 0}
  zero_mem' := ⟨⊤, trivial, 0, map_zero _, fun V _ ⟨y, hy⟩ => ⟨y, trivial, hy, map_zero _⟩⟩
  add_mem' := by
    rintro _ _ ⟨U, hx, s, rfl, hs⟩ ⟨U', hx', s', rfl, hs'⟩
    have hxU : x ∈ U ⊓ U' := ⟨hx, hx'⟩
    refine ⟨U ⊓ U', hxU, F.presheaf.map (Opens.infLELeft U U').op s +
      F.presheaf.map (Opens.infLERight U U').op s', ?_, fun V hV hV' => ?_⟩
    · rw [map_add, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    · obtain ⟨y, hy, hyV, h⟩ := hs V (hV.trans inf_le_left) hV'
      obtain ⟨W, hyW, i, j, hij⟩ := F.presheaf.germ_eq y hy hy s 0 (h.trans (map_zero _).symm)
      obtain ⟨z, hz, hzV, h'⟩ := hs' (V ⊓ W) (inf_le_left.trans (hV.trans inf_le_right))
        ⟨y, hyV, hyW⟩
      refine ⟨z, hV hzV.1, hzV.1, ?_⟩
      rw [map_add, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, h', add_zero,
        ← TopCat.Presheaf.germ_res_apply _ i z hzV.2, hij, map_zero, map_zero]
  smul_mem' := by
    rintro c _ ⟨U, hx, s, rfl, hs⟩
    exact ⟨U, hx, c • s, map_smul (F.presheaf.germ U x hx).hom c s, fun V hV hV' =>
      let ⟨y, hy, hyV, h⟩ := hs V hV hV'
      ⟨y, hy, hyV, (map_smul (F.presheaf.germ U y hy).hom c s).trans (by erw [h, smul_zero])⟩⟩

/-- The property passes to coproducts. -/
theorem HasZeroGerms.of_isColimit {ι : Type*} {D : Discrete ι ⥤ TopCat.Sheaf (ModuleCat.{u} k) X}
    {c : Cocone D} (hc : IsColimit c) (h : ∀ i, HasZeroGerms (D.obj i)) : HasZeroGerms c.pt := by
  classical
  rintro U s ⟨x, hx⟩
  have hx' : zeroGermSubmodule c.pt x = ⊤ := by
    have : PreservesColimitsOfShape (Discrete ι) (moduleStalk k x) :=
      (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x).leftAdjoint_preservesColimits
        |>.preservesColimitsOfShape
    have h0 : ModuleCat.ofHom (zeroGermSubmodule c.pt x).mkQ = 0 := by
      refine (isColimitOfPreserves (moduleStalk k x) hc).hom_ext fun i => ?_
      ext t
      obtain ⟨W, hxW, r, rfl⟩ := (D.obj i).presheaf.exists_germ_eq t
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨W, hxW, (c.ι.app i).hom.app _ r,
        (TopCat.Presheaf.stalkFunctor_map_germ_apply ..).symm, fun V hV hV' => ?_⟩
      obtain ⟨y, hy, h0⟩ := h i V ((D.obj i).presheaf.map (homOfLE hV).op r) hV'
      exact ⟨y, hV hy, hy, germ_app_eq_zero _ _ ((TopCat.Presheaf.germ_res_apply ..).symm.trans h0)⟩
    exact (Submodule.ker_mkQ _).symm.trans (LinearMap.ker_eq_top.2 (congrArg ModuleCat.Hom.hom h0))
  obtain ⟨W, hxW, r, hr, h⟩ := hx'.ge (trivial : c.pt.presheaf.germ U x hx s ∈ ⊤)
  obtain ⟨V, hxV, i, j, hij⟩ := c.pt.presheaf.germ_eq x hxW hx _ _ hr
  obtain ⟨y, hy, hyV, h0⟩ := h V i.le ⟨x, hxV⟩
  refine ⟨y, j.le hyV, ?_⟩
  rw [← TopCat.Presheaf.germ_res_apply _ j y hyV, ← hij, TopCat.Presheaf.germ_res_apply, h0]

/-- The property is invariant under isomorphisms. -/
theorem HasZeroGerms.of_iso {F G : TopCat.Sheaf (ModuleCat.{u} k) X} (i : F ≅ G)
    (h : HasZeroGerms F) : HasZeroGerms G :=
  .of_exact (S := ShortComplex.mk i.hom (0 : G ⟶ F) comp_zero)
    ((ShortComplex.exact_iff_epi _ rfl).2 inferInstance) h h

/-- Sheaves with zero stalks over a dense set of points have the property. -/
theorem HasZeroGerms.of_dense {F : TopCat.Sheaf (ModuleCat.{u} k) X} {S : Set X} (hS : Dense S)
    (h : ∀ x ∈ S, IsZero (F.presheaf.stalk x)) : HasZeroGerms F := fun U _ hU =>
  let ⟨x, hxU, hx⟩ := hS.inter_open_nonempty U U.2 hU
  ⟨x, hxU, (ModuleCat.isZero_iff_subsingleton.1 (h x hx)).elim _ _⟩

/-- Constant sheaves do not have the property. -/
theorem not_hasZeroGerms_constantSheaf [Nontrivial k] [Nonempty X] :
    ¬ HasZeroGerms ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj
      (ModuleCat.of k k)) := fun h => by
  let P : TopCat.Presheaf (ModuleCat.{u} k) X := (Functor.const _).obj (ModuleCat.of k k)
  obtain ⟨x, hx, h0⟩ := h ⊤ ((toSheafify (Opens.grothendieckTopology X) P).app (op ⊤) (1 : k))
    Set.univ_nonempty
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{u} k) P
  have h1 : P.germ ⊤ x hx (1 : k) = P.germ ⊤ x hx (0 : k) := by
    refine ((ConcreteCategory.isIso_iff_bijective _).1 this).1 ?_
    refine ((TopCat.Presheaf.stalkFunctor_map_germ_apply ..).trans h0).trans ?_
    exact ((congrArg _ (map_zero (P.germ ⊤ x hx).hom)).trans (map_zero (ModuleCat.Hom.hom _))).symm
  obtain ⟨_, _, _, _, h2⟩ := P.germ_eq x hx hx _ _ h1
  exact one_ne_zero (α := k) h2

variable [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

variable (k X) in
/-- The complexes of sheaves such that every section of a cohomology sheaf over a nonempty open set
has a zero germ. -/
def zeroGermComplexes : ObjectProperty (DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) :=
  fun F => ∀ n, HasZeroGerms ((DerivedCategory.homologyFunctor _ n).obj F)

instance (ι : Type u) : (zeroGermComplexes.{w} k X).IsClosedUnderColimitsOfShape (Discrete ι) where
  colimitsOfShape_le _ := fun ⟨h⟩ n =>
    .of_isColimit (isColimitOfPreserves (DerivedCategory.homologyFunctor _ n) h.isColimit)
      fun i => h.prop_diag_obj i n

instance : (zeroGermComplexes.{w} k X).IsClosedUnderIsomorphisms where
  of_iso i h n := .of_iso ((DerivedCategory.homologyFunctor _ n).mapIso i) (h n)

instance : (zeroGermComplexes.{w} k X).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun n => .of_dense dense_univ fun x _ =>
    (DerivedCategory.homologyFunctor _ n ⋙ moduleStalk k x).map_isZero (isZero_zero _)⟩
  isStableUnderShiftBy m := ⟨fun F h n => .of_iso
    (((DerivedCategory.homologyFunctor _ 0).shiftIso m n (m + n) rfl).app F).symm (h (m + n))⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n =>
    .of_exact (DerivedCategory.HomologySequence.exact₂ T hT n) (h₁ n) (h₃ n)

end ComplementaryLemmas
