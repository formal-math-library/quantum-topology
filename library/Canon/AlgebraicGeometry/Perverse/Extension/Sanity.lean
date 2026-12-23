import Canon.AlgebraicGeometry.Perverse.Extension
import Canon.Algebra.Homology.DerivedCategory.SheafCohomology.Sanity

universe w u

open CategoryTheory Limits Topology

namespace TopCat.Sheaf

variable {U X : TopCat.{u}} (R : Type u) [Ring R]

/-- The stalk of `j_!F` at a point `z` outside the image of the open embedding `j` is zero: the
local form of the statement that extension by zero vanishes off the image of `j`. It
fails for `j_*` (the stalk of `j_*` of the constant sheaf on `ℂ^×` at `0` is the coefficients).
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §3.5,
unnumbered (p. 42).
Catalogue: rt-def-shriek-extension. -/
theorem isZero_stalk_extendByZero {j : U ⟶ X} (hj : IsOpenEmbedding j)
    (F : U.Sheaf (ModuleCat.{u} R)) (z : X) (hz : z ∉ Set.range j) :
    IsZero (((extendByZero R hj).obj F).presheaf.stalk z) := by
  classical
  have := hj.functor_isContinuous
  rw [IsZero.iff_id_eq_zero]
  apply ((stalkSkyscraperSheafAdjunction z).homEquiv ((extendByZero R hj).obj F) _).injective
  apply ((hj.functor.sheafAdjunctionContinuous (ModuleCat.{u} R) (Opens.grothendieckTopology U)
    (Opens.grothendieckTopology X)).homEquiv F _).injective
  refine Sheaf.homEquiv.injective (NatTrans.ext (funext fun V => ?_))
  have hV : z ∉ hj.functor.obj V.unop := by
    intro h
    obtain ⟨y, -, hy⟩ := (h : z ∈ j '' (V.unop : Set U))
    exact hz ⟨y, hy⟩
  exact ((if_neg hV).symm.ndrec terminalIsTerminal).hom_ext _ _

/-- `j_!` is left adjoint to the restriction `j^*` along the open embedding `j` (the universal
property of extension by zero; `j_*` is the right adjoint instead).
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §3.5,
unnumbered (p. 42).
Catalogue: rt-def-shriek-extension. -/
theorem extendByZero_adjunction {j : U ⟶ X} (hj : IsOpenEmbedding j) :
    Nonempty (extendByZero R hj ⊣ hj.sheafPullback (ModuleCat.{u} R)) := by
  have := hj.functor_isContinuous
  exact ⟨hj.functor.sheafAdjunctionContinuous _ _ _⟩

/-- A sheaf of modules on an empty space is zero. -/
theorem isZero_of_isEmpty [IsEmpty U] (M : U.Sheaf (ModuleCat.{u} R)) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine CategoryTheory.Sheaf.hom_ext ?_
  ext V : 2
  have hV : V.unop = ⊥ := by ext x; exact isEmptyElim x
  exact (M.isTerminalOfEqEmpty hV).hom_ext _ _

/-- Degenerate case (empty `U`, allowed by the module's conventions): `j_!M = 0`. This fails for
a `j_!` that adds a constant contribution on `X ∖ j(U)` (extension by a constant sheaf, or by a
skyscraper at the missing points) instead of extending by zero.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §3.5,
unnumbered (p. 42).
Catalogue: rt-def-shriek-extension. -/
theorem isZero_extendByZero_of_isEmpty [IsEmpty U] {j : U ⟶ X} (hj : IsOpenEmbedding j)
    (M : U.Sheaf (ModuleCat.{u} R)) : IsZero ((extendByZero R hj).obj M) := by
  obtain ⟨adj⟩ := extendByZero_adjunction R hj
  have := adj.isLeftAdjoint
  exact (extendByZero R hj).map_isZero (isZero_of_isEmpty R M)

/-- `j^* j_! ≅ 𝟭`: `j_!F` restricts to `F` on `U`, so `j_!` is an extension (the unit of
`j_! ⊣ j^*` is an isomorphism). This fails for `j_! := 0` (unless `U` is empty) and for any
`j_!` that does not restrict to `F` on `U`.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §3.5,
unnumbered (p. 42).
Catalogue: rt-def-shriek-extension. -/
theorem nonempty_extendByZero_comp_sheafPullback_iso {j : U ⟶ X} (hj : IsOpenEmbedding j) :
    Nonempty (extendByZero R hj ⋙ hj.sheafPullback (ModuleCat.{u} R) ≅ 𝟭 _) := by
  have := hj.functor_isContinuous
  have : Mono j := (TopCat.mono_iff_injective j).mpr hj.injective
  have : hj.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology X) := by
    rw [hj.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map j
  exact ⟨Functor.isoWhiskerRight (Functor.sheafPullbackConstruction.sheafPullbackIso
      hj.functor (ModuleCat.{u} R) _ _) _ ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf _ _ ⋙ hj.functor.op.lan)
      (hj.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} R)
        (Opens.grothendieckTopology U) (Opens.grothendieckTopology X)).symm ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf _ _)
      (Functor.isoWhiskerRight (asIso hj.functor.op.lanUnit).symm (presheafToSheaf _ _)) ≪≫
    @asIso _ _ _ _ (sheafificationAdjunction (Opens.grothendieckTopology U)
      (ModuleCat.{u} R)).counit (NatIso.isIso_of_isIso_app _)⟩

/-- The sheaf pushforward is additive (it is a right adjoint). -/
instance pushforward_additive (f : U ⟶ X) : (pushforward (ModuleCat.{u} R) f).Additive :=
  Functor.additive_of_preserves_binary_products (F := pushforward (ModuleCat.{u} R) f)

variable [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  (t : Triangulated.TStructure (DerivedCategory (X.Sheaf (ModuleCat.{u} R))))

/-- `H⁰` of an object of the heart is that object. -/
theorem heart_ι_homology_zero_iso (Y : DerivedCategory (X.Sheaf (ModuleCat.{u} R)))
    [t.IsLE Y 0] [t.IsGE Y 0] : Nonempty (t.heart.ι.obj ((t.homology 0).obj Y) ≅ Y) := by
  let e : Y⟦(0 : ℤ)⟧ ≅ Y := (shiftFunctorZero _ ℤ).app Y
  have : t.IsLE (Y⟦(0 : ℤ)⟧) 0 := t.isLE_of_iso e.symm 0
  have : t.IsGE (Y⟦(0 : ℤ)⟧) 0 := t.isGE_of_iso e.symm 0
  exact ⟨(t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app (Y⟦(0 : ℤ)⟧))) ≪≫
    (asIso ((t.truncGEπ 0).app (Y⟦(0 : ℤ)⟧))).symm ≪≫ e⟩

/-- `H⁰` of an object of `D^{≥1}` is zero. -/
theorem isZero_homology_zero_of_isGE (Y : DerivedCategory (X.Sheaf (ModuleCat.{u} R)))
    [t.IsGE Y 1] : IsZero ((t.homology 0).obj Y) := by
  have : t.IsGE (Y⟦(0 : ℤ)⟧) 1 := t.isGE_shift Y 1 0 1
  have h₁ : IsZero ((t.truncLE 0).obj (Y⟦(0 : ℤ)⟧)) :=
    t.isZero_truncLE_obj_of_isGE 0 1 (by norm_num) _
  have : t.IsLE ((t.truncLE 0).obj (Y⟦(0 : ℤ)⟧)) (-1) := t.isLE_of_isZero h₁ (-1)
  exact IsZero.of_full_of_faithful_of_isZero t.heart.ι _
    (t.isZero_truncGE_obj_of_isLE (-1) 0 (by norm_num) _)

/-- If `j_!(M[d])` is already perverse, then `ᵖj_!(M[d])` is `j_!(M[d])` (`M` in degree `-d`),
for `j = i ∘ j'` locally closed and `j_!M = i_*(j'_!M)`. This fails for `j'_*` in place of
`j'_!` and for `ᵖH¹` in place of `ᵖH⁰`.
See more: Mirković–Vilonen, *Geometric Langlands duality and representations of algebraic groups
over commutative rings*, §2, p. 6, prose.
Catalogue: rt-not-perverse-pushforward-extension-zero-notation. -/
theorem perverseExtendByZero_iso_of_mem_heart {Z : TopCat.{u}} {j' : U ⟶ Z} {i : Z ⟶ X}
    (hj' : IsOpenEmbedding j') (hi : IsClosedEmbedding i) (d : ℤ) (M : U.Sheaf (ModuleCat.{u} R))
    [t.IsLE ((DerivedCategory.singleFunctor _ (-d)).obj
      ((pushforward (ModuleCat.{u} R) i).obj ((extendByZero R hj').obj M))) 0]
    [t.IsGE ((DerivedCategory.singleFunctor _ (-d)).obj
      ((pushforward (ModuleCat.{u} R) i).obj ((extendByZero R hj').obj M))) 0] :
    Nonempty (t.heart.ι.obj ((perverseExtendByZero R t hj' hi d).obj M) ≅
      (DerivedCategory.singleFunctor _ (-d)).obj
        ((pushforward (ModuleCat.{u} R) i).obj ((extendByZero R hj').obj M))) :=
  heart_ι_homology_zero_iso R t _

/-- If `j_!(M[d])` lies in `D^{≥1}` (for `t`), then `ᵖj_!(M[d]) = 0` (`M` in degree `-d`), for
`j = i ∘ j'` locally closed and `j_!M = i_*(j'_!M)`. This fails for `j'_*` in place of `j'_!`.
See more: Mirković–Vilonen, *Geometric Langlands duality and representations of algebraic groups
over commutative rings*, §2, p. 6, prose.
Catalogue: rt-not-perverse-pushforward-extension-zero-notation. -/
theorem isZero_perverseExtendByZero_of_isGE {Z : TopCat.{u}} {j' : U ⟶ Z} {i : Z ⟶ X}
    (hj' : IsOpenEmbedding j') (hi : IsClosedEmbedding i) (d : ℤ) (M : U.Sheaf (ModuleCat.{u} R))
    [t.IsGE ((DerivedCategory.singleFunctor _ (-d)).obj
      ((pushforward (ModuleCat.{u} R) i).obj ((extendByZero R hj').obj M))) 1] :
    IsZero ((perverseExtendByZero R t hj' hi d).obj M) :=
  isZero_homology_zero_of_isGE R t _

/-- Degenerate case (empty `U`, allowed by the module's conventions): `ᵖj_!(M[d]) = 0` for every
`d`, since `j'_!M = 0` and `ᵖH⁰(0) = 0`. This fails for a `ᵖj_!` built on an extension that adds
a contribution on `X ∖ j(U)` instead of extending by zero.
See more: Mirković–Vilonen, *Geometric Langlands duality and representations of algebraic groups
over commutative rings*, §2, p. 6, prose.
Catalogue: rt-not-perverse-pushforward-extension-zero-notation. -/
theorem isZero_perverseExtendByZero_of_isEmpty [IsEmpty U] {Z : TopCat.{u}} {j' : U ⟶ Z}
    {i : Z ⟶ X} (hj' : IsOpenEmbedding j') (hi : IsClosedEmbedding i) (d : ℤ)
    (M : U.Sheaf (ModuleCat.{u} R)) : IsZero ((perverseExtendByZero R t hj' hi d).obj M) := by
  have h := (DerivedCategory.singleFunctor _ (-d)).map_isZero
    ((pushforward (ModuleCat.{u} R) i).map_isZero (isZero_extendByZero_of_isEmpty R hj' M))
  have : t.IsGE _ 1 := t.isGE_of_isZero h 1
  exact isZero_homology_zero_of_isGE R t _

variable [HasDerivedCategory.{w} (U.Sheaf (ModuleCat.{u} R))]

/-- On a bounded-below complex of injective sheaves `I`, `Rf_*I ≅ f_*I` (termwise pushforward):
`Rf_*` is computed by injective resolutions. This fails for `R⁰f_*` and for any shift of `Rf_*`.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §3.5,
unnumbered (p. 42).
Catalogue: rt-def-star-extension. -/
theorem derivedPushforward_obj_injective (f : U ⟶ X)
    (I : HomotopyCategory.Plus (InjectiveObject (U.Sheaf (ModuleCat.{u} R)))) :
    Nonempty ((derivedPushforward f).obj (DerivedCategory.Plus.Qh.obj
        ((InjectiveObject.ι _).mapHomotopyCategoryPlus.obj I)) ≅
      DerivedCategory.Plus.Qh.obj ((pushforward (ModuleCat.{u} R) f).mapHomotopyCategoryPlus.obj
        ((InjectiveObject.ι _).mapHomotopyCategoryPlus.obj I))) :=
  ⟨(asIso ((pushforward (ModuleCat.{u} R) f).rightDerivedFunctorPlusUnit.app _)).symm⟩

/-- `H⁰(Rf_*(F[0])) ≅ f_*F`: the underived pushforward is `R⁰f_*` (the degenerate case, no
shift). This fails for a shifted `Rf_*` and for `j_!` in place of `Rj_*`.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §3.5,
unnumbered (p. 42).
Catalogue: rt-def-star-extension. -/
theorem nonempty_homology_derivedPushforward_singleFunctor_zero_iso (f : U ⟶ X)
    (F : U.Sheaf (ModuleCat.{u} R)) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ 0).obj ((derivedPushforward f).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≅
      (pushforward (ModuleCat.{u} R) f).obj F) :=
  Functor.nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_zero_iso _ F

/-- `Hⁱ(Rf_*(F[0])) = 0` for `i < 0`: `Rf_*` of a sheaf is concentrated in degrees `≥ 0`. This
fails for a shift `Rf_*[n]` with `n > 0`.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §3.5,
unnumbered (p. 42).
Catalogue: rt-def-star-extension. -/
theorem isZero_homology_derivedPushforward_singleFunctor_of_neg (f : U ⟶ X)
    (F : U.Sheaf (ModuleCat.{u} R)) {i : ℤ} (hi : i < 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ i).obj ((derivedPushforward f).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :=
  Functor.isZero_homology_rightDerivedFunctorPlus_singleFunctor_obj _ F hi

/-- If `Rf_*(M[d])` is already perverse, then `ᵖf_*(M[d])` is `Rf_*(M[d])` (`M` in degree
`-d`). This fails for `ᵖH¹` in place of `ᵖH⁰` and for `j_!` in place of `Rj_*`.
See more: Mirković–Vilonen, *Geometric Langlands duality and representations of algebraic groups
over commutative rings*, §2, p. 6, prose.
Catalogue: rt-not-perverse-pushforward-extension-zero-notation. -/
theorem perversePushforward_iso_of_mem_heart (f : U ⟶ X) (d : ℤ) (M : U.Sheaf (ModuleCat.{u} R))
    [t.IsLE (DerivedCategory.Plus.ι.obj ((derivedPushforward f).obj
      ((DerivedCategory.Plus.singleFunctor _ (-d)).obj M))) 0]
    [t.IsGE (DerivedCategory.Plus.ι.obj ((derivedPushforward f).obj
      ((DerivedCategory.Plus.singleFunctor _ (-d)).obj M))) 0] :
    Nonempty (t.heart.ι.obj ((perversePushforward R t f d).obj M) ≅
      DerivedCategory.Plus.ι.obj ((derivedPushforward f).obj
        ((DerivedCategory.Plus.singleFunctor _ (-d)).obj M))) :=
  heart_ι_homology_zero_iso R t _

/-- If `Rf_*(M[d])` lies in `D^{≥1}` (for `t`), then `ᵖf_*(M[d]) = 0` (`M` in degree `-d`). This
fails for `ᵖH¹` in place of `ᵖH⁰`.
See more: Mirković–Vilonen, *Geometric Langlands duality and representations of algebraic groups
over commutative rings*, §2, p. 6, prose.
Catalogue: rt-not-perverse-pushforward-extension-zero-notation. -/
theorem isZero_perversePushforward_of_isGE (f : U ⟶ X) (d : ℤ) (M : U.Sheaf (ModuleCat.{u} R))
    [t.IsGE (DerivedCategory.Plus.ι.obj ((derivedPushforward f).obj
      ((DerivedCategory.Plus.singleFunctor _ (-d)).obj M))) 1] :
    IsZero ((perversePushforward R t f d).obj M) :=
  isZero_homology_zero_of_isGE R t _

/-- Degenerate case (empty `U`, allowed by the module's conventions): `ᵖf_*(M[d]) = 0` for every
`d`, since `Rf_*` of any complex on the empty space is zero and `ᵖH⁰(0) = 0`. This fails for a
`ᵖf_*` that adds a constant contribution on `X ∖ f(U)`.
See more: Mirković–Vilonen, *Geometric Langlands duality and representations of algebraic groups
over commutative rings*, §2, p. 6, prose.
Catalogue: rt-not-perverse-pushforward-extension-zero-notation. -/
theorem isZero_perversePushforward_of_isEmpty [IsEmpty U] (f : U ⟶ X) (d : ℤ)
    (M : U.Sheaf (ModuleCat.{u} R)) : IsZero ((perversePushforward R t f d).obj M) := by
  have h : IsZero (DerivedCategory.Plus.ι.obj ((derivedPushforward f).obj
      ((DerivedCategory.Plus.singleFunctor _ (-d)).obj M))) := DerivedCategory.Plus.ι.map_isZero
    ((pushforward (ModuleCat.{u} R) f).isZero_rightDerivedFunctorPlus_obj_of_isZero_map
      (fun F ↦ Functor.map_isZero _ (isZero_of_isEmpty R F))
      ((DerivedCategory.Plus.singleFunctor _ (-d)).obj M))
  have : t.IsGE _ 1 := t.isGE_of_isZero h 1
  exact isZero_homology_zero_of_isGE R t _

end TopCat.Sheaf
