import Canon.ClassicalLanglands.DModule.Duality
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SingleHomology
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorAcyclic
import Canon.Lemmas.ClassicalLanglands.DModule.DualityChartComplex
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.RightComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModulesExact
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# The cohomology of the derived restriction at a module in one degree

On a part `D` where `T` is presented by `d` pullbacks, `RHom(T, f⁻¹M)` of a module `M` in degree
`a` has its cohomology in degree `a + d`, where it is `T' ⊗ M`, if the stalks of `M` have no
higher Tor with `T'`. A complex which near `D` lives in one degree is seen there as that module.
The complex behind duality is such a complex, with stalks free of rank one.

## Main results

* `SheafRightQuotient.nonempty_tensor_iso_homology_single`
* `SheafRightQuotient.isZero_homology_single`
* `SheafRightQuotient.isIso_map_homology`
* `ClassicalLanglands.SixOperations.isZero_homology_firstDualityComplex`
* `ClassicalLanglands.DerivedTensor.projective_stalkObj_of_bijective`
-/

noncomputable section

universe w w' w'' u

open CategoryTheory Limits TopologicalSpace Opposite ComplexShape DerivedCategory

namespace DerivedCategory

variable {A A' B C : Type*} [Category* A] [Abelian A] [Category* A'] [Abelian A'] [Category* B]
  [Abelian B] [Category* C] [Abelian C] [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]
  [HasDerivedCategory.{w''} A'] [HasDerivedCategory.{w''} C]
  (r : B ⥤ C) [r.Additive] [PreservesFiniteLimits r] [PreservesFiniteColimits r]
  {Φ Ψ : DerivedCategory A ⥤ DerivedCategory B} [Ψ.CommShift ℤ]

/-- A comparison of functors after a shift and an exact functor, at single objects in cohomology. -/
def singleHomologyIsoOfMinusIso {d : ℤ}
    (e : (TStructure.t (C := A)).minus.ι ⋙ (Φ ⋙ r.mapDerivedCategory) ⋙ shiftFunctor _ d ≅
      (TStructure.t (C := A)).minus.ι ⋙ Ψ ⋙ r.mapDerivedCategory)
    {a i c : ℤ} (hc : a + d + c = i) :
    singleFunctor A a ⋙ Φ ⋙ homologyFunctor B i ⋙ r ≅
      singleFunctor A 0 ⋙ Ψ ⋙ homologyFunctor B c ⋙ r :=
  let S := (TStructure.t (C := A)).minus.lift (singleFunctor A a)
    fun M => ⟨a, inferInstanceAs (TStructure.t.IsLE ((singleFunctor A a).obj M) a)⟩
  let e' : singleFunctor A a ⋙ (Φ ⋙ r.mapDerivedCategory) ⋙ shiftFunctor _ d ≅
      singleFunctor A a ⋙ Ψ ⋙ r.mapDerivedCategory :=
    Functor.isoWhiskerLeft S e
  Functor.isoWhiskerLeft (singleFunctor A a)
      (Functor.isoWhiskerLeft Φ (r.mapDerivedHomologyIso i).symm) ≪≫
    Functor.isoWhiskerLeft (singleFunctor A a) (Functor.isoWhiskerLeft Φ
      (Functor.isoWhiskerLeft r.mapDerivedCategory
        ((homologyFunctor C 0).shiftIso d (a + c) i (by omega)).symm)) ≪≫
    Functor.isoWhiskerRight e' (homologyFunctor C (a + c)) ≪≫
    Functor.isoWhiskerLeft (singleFunctor A a)
      (Functor.isoWhiskerLeft Ψ (r.mapDerivedHomologyIso (a + c))) ≪≫
    Functor.isoWhiskerRight ((singleFunctors A).shiftIso (-a) a 0 (neg_add_cancel a)).symm _ ≪≫
    Functor.isoWhiskerLeft (singleFunctor A 0)
      (Functor.isoWhiskerRight (Ψ.commShiftIso (-a)) (homologyFunctor B (a + c) ⋙ r) ≪≫
      Functor.isoWhiskerLeft Ψ (Functor.isoWhiskerRight
        ((homologyFunctor B 0).shiftIso (-a) (a + c) c (by omega)) r))

omit [Ψ.CommShift ℤ] in
/-- If `r` after `Φ` factors through an exact functor, it inverts in cohomology what that functor
inverts. -/
theorem isIso_map_homology_of_iso (F : A ⥤ A') [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {Φ' : DerivedCategory A' ⥤ DerivedCategory C}
    (e : Φ ⋙ r.mapDerivedCategory ≅ F.mapDerivedCategory ⋙ Φ') {K L : CochainComplex A ℤ}
    (φ : K ⟶ L) [IsIso ((F.mapHomologicalComplex (up ℤ)).map φ)] (i : ℤ) :
    IsIso (r.map ((homologyFunctor B i).map (Φ.map (Q.map φ)))) := by
  have : IsIso (F.mapDerivedCategory.map (Q.map φ)) :=
    (NatIso.isIso_map_iff F.mapDerivedCategoryFactors φ).2
      (inferInstanceAs (IsIso (Q.map ((F.mapHomologicalComplex (up ℤ)).map φ))))
  have : IsIso (r.mapDerivedCategory.map (Φ.map (Q.map φ))) :=
    (NatIso.isIso_map_iff e _).2
      (inferInstanceAs (IsIso (Φ'.map (F.mapDerivedCategory.map (Q.map φ)))))
  exact (NatIso.isIso_map_iff (r.mapDerivedHomologyIso i) _).1
    (inferInstanceAs (IsIso ((homologyFunctor C i).map
      (r.mapDerivedCategory.map (Φ.map (Q.map φ))))))

end DerivedCategory

namespace ClassicalLanglands.DerivedTensor

variable {Y : TopCat.{u}} {R : TopCat.Presheaf RingCat.{u} Y} {M : PresheafOfModules.{u} R}

/-- A stalk is projective when near the point the multiples of one section are all sections, each
once. -/
theorem projective_stalkObj_of_bijective {U : Opens Y} {y : Y} (hy : y ∈ U) (g : M.obj (op U))
    (hg : ∀ (V : Opens Y) (h : V ≤ U),
      Function.Bijective fun r : R.obj (op V) => r • M.map (homOfLE h).op g) :
    Projective (stalkObj M y) := by
  let e : stalkObj M y := moduleGerm M U y hy g
  let l : ringStalk R y →ₗ[ringStalk R y] stalkObj M y := LinearMap.toSpanSingleton _ _ e
  have hsmul : ∀ (V : Opens Y) (h : V ≤ U) (hV : y ∈ V) (r : R.obj (op V)),
      l (ringGerm R y V hV r) = moduleGerm M V y hV (r • M.map (homOfLE h).op g) :=
    fun V h hV r => (congrArg (ringGerm R y V hV r • ·) (moduleGerm_res h hV g).symm).trans
      (moduleGerm_smul hV r _).symm
  have hl : Function.Bijective l := by
    constructor
    · refine (injective_iff_map_eq_zero l).2 fun r hr => ?_
      obtain ⟨V, hV, s, rfl⟩ := exists_ringGerm_eq r
      obtain ⟨W, hW, hyW, h0⟩ := (moduleGerm_eq_zero_iff _ _).1
        ((hsmul (V ⊓ U) inf_le_right ⟨hV, hy⟩ (R.map (homOfLE inf_le_left).op s)).symm.trans
          ((congrArg l (ringGerm_res inf_le_left _ s)).trans hr))
      let s' : R.obj (op (V ⊓ U)) := R.map (homOfLE inf_le_left).op s
      have h1 := (hg W (hW.trans inf_le_right)).1
        (a₁ := R.map (homOfLE hW).op s') (a₂ := 0) (by
          refine Eq.trans ?_ (zero_smul _ _).symm
          refine Eq.trans ?_ h0
          refine Eq.trans ?_ (PresheafOfModules.map_smul M (homOfLE hW).op s'
            (M.map (homOfLE inf_le_right).op g)).symm
          exact congrArg (R.map (homOfLE hW).op s' • ·)
            (PresheafOfModules.map_comp_apply M (homOfLE inf_le_right).op (homOfLE hW).op g))
      have hVy : y ∈ V ⊓ U := ⟨hV, hy⟩
      refine (ringGerm_res inf_le_left hVy s).symm.trans ?_
      refine (ringGerm_res hW hyW _).symm.trans ?_
      exact (congrArg (ringGerm R y W hyW) h1).trans (map_zero _)
    · intro t
      obtain ⟨V, hV, m, rfl⟩ := exists_moduleGerm_eq t
      obtain ⟨r, hr⟩ := (hg (V ⊓ U) inf_le_right).2 (M.map (homOfLE inf_le_left).op m)
      have hVy : y ∈ V ⊓ U := ⟨hV, hy⟩
      exact ⟨ringGerm R y _ hVy r, (hsmul _ inf_le_right hVy r).trans
        ((congrArg (moduleGerm M _ y hVy) hr).trans (moduleGerm_res inf_le_left _ m))⟩
  have := Module.Projective.of_equiv (LinearEquiv.ofBijective l hl)
  exact (IsProjective.iff_projective _).1 this

end ClassicalLanglands.DerivedTensor

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RelativeBimodule SheafOfModules
open DerivedTensor (moduleStalk)

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj R'.obj} {D : Opens X} {d : ℕ}
  (h : IsPresentedByPullbacks T D d)

/-- A module with zero stalks at the points of an open is zero there. -/
theorem isZero_restrictModules_of_forall_stalkAb {N : SheafOfModules.{u} R'}
    (hN : ∀ x ∈ D, IsZero ((stalkAb R' x).obj N)) : IsZero ((restrictModules D R').obj N) := by
  refine (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W =>
    ModuleCat.hom_ext <| LinearMap.ext fun s => ?_)
  let V : Opens X := (openImage D).obj W.unop
  refine TopCat.Presheaf.section_ext ⟨N.val.presheaf, N.isSheaf⟩ V s 0 fun x hx => ?_
  have hxD : x ∈ D := by
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  exact congr(($((IsZero.iff_id_eq_zero _).1 (hN x hxD)))
    (TopCat.Presheaf.germ N.val.presheaf V x hx s)) |>.trans (map_zero _).symm

variable (f R D) in
/-- A module with zero stalks at the image of `D` has zero inverse image on `D`. -/
theorem isZero_inverseImageTo_obj {M : SheafOfModules.{u} R}
    (hM : ∀ x ∈ D, IsZero ((stalkAb R (f x)).obj M)) :
    IsZero ((inverseImageTo f R D).obj M) :=
  isZero_restrictModules_of_forall_stalkAb fun x hx =>
    (hM x hx).of_iso ((inverseImageModulesStalkIso f R x).app M).symm

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R')]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]

section Concentrated

include h

/-- **A complex which near `D` is one module in degree `a`** is seen there as that module. -/
theorem isIso_map_homology {a : ℤ} {K : CochainComplex (SheafOfModules.{u} R) ℤ}
    (ι : (CochainComplex.singleFunctor _ a).obj (K.X a) ⟶ K) [IsIso (ι.f a)]
    (hK : ∀ j, j ≠ a → ∀ x ∈ D, IsZero ((stalkAb R (f x)).obj (K.X j))) (i : ℤ) :
    IsIso ((restrictModules D R').map ((DerivedCategory.homologyFunctor _ i).map
      ((kInjectiveDerived T.embeddingRestriction).map (DerivedCategory.Q.map ι)))) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing D R'))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)))
  have := isLeftAdjoint_Qh_sheafOfModules (restrictSheafRing D (inverseImageRing f R.obj))
  let F := inverseImageTo f R D
  have : ∀ j, IsIso (((F.mapHomologicalComplex (up ℤ)).map ι).f j) := fun j => by
    by_cases hj : j = a
    · subst hj
      exact inferInstanceAs (IsIso (F.map (ι.f j)))
    · exact Limits.IsZero.isIso
        (F.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj))
        (isZero_inverseImageTo_obj f R D fun x hx => hK j hj x hx) _
  have := HomologicalComplex.Hom.isIso_of_components ((F.mapHomologicalComplex (up ℤ)).map ι)
  exact DerivedCategory.isIso_map_homology_of_iso (restrictModules D R') F
    (embeddingRestrictionPartIso h) ι i

end Concentrated

variable {k : Type u} [Field k] (α : constRing Y k ⟶ R.obj)
  {T' : RelativeBimodule f R'.obj R.obj} (hT' : TopCat.Presheaf.IsSheaf T'.carrier.presheaf)
  (hiso : ∀ {I : SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)) ⥤
      CochainComplex (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj))) ℤ}
    (η : HomologicalComplex.single _ (up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
    (hI : ∀ M q, Injective ((I.obj M).X q)),
    Nonempty (IsoOn (topBimodule η hI h.exists_presentation)
      ((T'.overInverseImage hT').restrictSheafOpen (id_comp_inclusion' D)) ⊤))

include hiso α

/-- On `D` the cohomology of `RHom(T, f⁻¹M)` in degree `i`, for `M` in degree `a`, is that of
`T' ⊗^L M` in degree `i - a - d`, naturally. -/
theorem nonempty_homology_single_iso (a i c : ℤ) (hc : a + d + c = i) :
    Nonempty (DerivedCategory.singleFunctor _ a ⋙ kInjectiveDerived T.embeddingRestriction ⋙
        DerivedCategory.homologyFunctor _ i ⋙ restrictModules D R' ≅
      DerivedCategory.singleFunctor _ 0 ⋙ derivedTensor α T' ⋙
        DerivedCategory.homologyFunctor _ c ⋙ restrictModules D R') := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing D R'))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)))
  have := isLeftAdjoint_Qh_sheafOfModules (restrictSheafRing D (inverseImageRing f R.obj))
  obtain ⟨e⟩ := nonempty_minusEmbeddingRestrictionPartIso h α hT' hiso
  exact ⟨DerivedCategory.singleHomologyIsoOfMinusIso (restrictModules D R') e hc⟩

/-- On `D` the cohomology in degree `a + d` of `RHom(T, f⁻¹M)`, for `M` in degree `a`,
is `T' ⊗ M`, naturally. -/
theorem nonempty_tensor_iso_homology_single (a b : ℤ) (hab : a + d = b) :
    Nonempty (T'.sheafTensorOnSheaves ⋙ restrictModules D R' ≅
      DerivedCategory.singleFunctor _ a ⋙ kInjectiveDerived T.embeddingRestriction ⋙
        DerivedCategory.homologyFunctor _ b ⋙ restrictModules D R') := by
  obtain ⟨e⟩ := nonempty_homology_single_iso h α hT' hiso a b 0 (by omega)
  exact ⟨Functor.isoWhiskerRight (derivedTensorSingleHomologyIso α T').symm
    (restrictModules D R') ≪≫ e.symm⟩

/-- Without higher Tor on `D` there is no other cohomology. -/
theorem isZero_homology_single (a : ℤ) {i : ℤ} (hi : i ≠ a + d) {M : SheafOfModules.{u} R}
    (hM : ∀ x ∈ D, T'.IsTorAcyclicAt x
      ((moduleStalk R.obj (f x)).obj ((SheafOfModules.forget R).obj M))) :
    IsZero ((restrictModules D R').obj ((DerivedCategory.homologyFunctor _ i).obj
      ((kInjectiveDerived T.embeddingRestriction).obj
        ((DerivedCategory.singleFunctor _ a).obj M)))) := by
  obtain ⟨e⟩ := nonempty_homology_single_iso h α hT' hiso a i (i - a - d) (by omega)
  exact (isZero_restrictModules_of_forall_stalkAb fun x hx =>
    isZero_stalk_homology_derivedTensor_single α T' M x (hM x hx) (by omega)).of_iso (e.app M)

/-- The same for a complex which near `D` is one module in degree `a`. -/
theorem isZero_homology_of_single {a : ℤ} {K : CochainComplex (SheafOfModules.{u} R) ℤ}
    (ι : (CochainComplex.singleFunctor _ a).obj (K.X a) ⟶ K) [IsIso (ι.f a)]
    (hK : ∀ j, j ≠ a → ∀ x ∈ D, IsZero ((stalkAb R (f x)).obj (K.X j))) {i : ℤ}
    (hi : i ≠ a + d)
    (hM : ∀ x ∈ D, T'.IsTorAcyclicAt x
      ((moduleStalk R.obj (f x)).obj ((SheafOfModules.forget R).obj (K.X a)))) :
    IsZero ((restrictModules D R').obj ((DerivedCategory.homologyFunctor _ i).obj
      ((kInjectiveDerived T.embeddingRestriction).obj (DerivedCategory.Q.obj K)))) := by
  let G := kInjectiveDerived T.embeddingRestriction ⋙ DerivedCategory.homologyFunctor _ i ⋙
    restrictModules D R'
  refine ((isZero_homology_single h α hT' hiso a hi hM).of_iso
    (G.mapIso ((DerivedCategory.singleFunctorIsoCompQ _ a).app (K.X a))).symm).of_iso ?_
  exact (@asIso _ _ _ _ _ (isIso_map_homology h ι hK i)).symm

end ClassicalLanglands.SixOperations.SheafRightQuotient

namespace ClassicalLanglands

open AlgebraicGeometry DerivedGeometry LanglandsStatement SheafOfModules
open DerivedTensor (moduleStalk)

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom]

/-- In the degree of the dimension `D_Y ⊗ ω⁻¹[dim Y]` has, for the first action, stalks free of
rank one. -/
theorem projective_moduleStalk_firstDualityComplex {y : Y.left} {n : ℕ}
    (hy : y ∈ dimensionLocus Y n) :
    Projective ((moduleStalk (differentialOperatorSheaf Y).obj y).obj
      ((SheafOfModules.forget (differentialOperatorSheaf Y)).obj
        ((firstDualityComplex Y).X (-(n : ℤ))))) := by
  obtain ⟨m, U, hU, hyU, hUa, ⟨c⟩⟩ :=
    exists_coordinateChart (X := Y) (U := ⊤) (x := y) trivial
  have hn : U ≤ dimensionLocus Y m := hU.trans inf_le_right
  obtain rfl := dimensionLocus_unique (hn hyU) hy
  refine DerivedTensor.projective_stalkObj_of_bijective (M := ((firstDualityComplex Y).X _).val) hyU
    (show (supportedInSubmodule (dualityTarget Y) (dualityLocus Y (-(m : ℤ)))).obj (op U) from
      ⟨dualityGenerator hUa c hn, fun _ hx hxL =>
        absurd (le_dualityLocus_neg hn hx) hxL⟩) fun V hV => ?_
  have hval : Function.Bijective fun t : (supportedInSubmodule (dualityTarget Y)
      (dualityLocus Y (-(m : ℤ)))).obj (op V) => t.1 :=
    ⟨fun _ _ e => Subtype.ext e, fun t => ⟨⟨t, fun _ hx hxL =>
      absurd (le_dualityLocus_neg hn (hV hx)) hxL⟩, rfl⟩⟩
  exact (Function.Bijective.of_comp_iff' hval _).1 (bijective_smul_dualityGenerator hUa c hn hV)

/-- The module in the degree of the dimension mapped into `D_Y ⊗ ω⁻¹[dim Y]`. -/
def firstDualityComplexι (n : ℕ) :
    (CochainComplex.singleFunctor _ (-(n : ℤ))).obj ((firstDualityComplex Y).X (-(n : ℤ))) ⟶
      firstDualityComplex Y :=
  HomologicalComplex.mkHomFromSingle (𝟙 _) fun _ _ => (Category.id_comp _).trans
    ((SheafOfModules.restrictScalars (firstFactor Y)).map_zero _ _)

instance isIso_firstDualityComplexι_f (n : ℕ) :
    IsIso ((firstDualityComplexι (Y := Y) n).f (-(n : ℤ))) := by
  rw [firstDualityComplexι, HomologicalComplex.mkHomFromSingle_f, Category.comp_id]
  exact Iso.isIso_hom _

/-- Away from that degree it has zero stalks on the part of that dimension. -/
theorem isZero_stalkAb_firstDualityComplex {y : Y.left} {n : ℕ} (hy : y ∈ dimensionLocus Y n)
    {j : ℤ} (hj : j ≠ -(n : ℤ)) :
    IsZero ((stalkAb (differentialOperatorSheaf Y) y).obj ((firstDualityComplex Y).X j)) :=
  isZero_stalkAb_sectionsSupportedIn (dualityTarget Y) (notMem_dualityLocus le_rfl hj hy)

namespace SixOperations

open RelativeBimodule SheafRightQuotient

variable [Smooth X.hom] (g : X ⟶ Y) [IsImmersion g.left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint]
  {p : ℕ × ℕ}
  (h : IsPresentedByPullbacks (transferBimoduleLeft g) (dimensionPairLocus g p) (p.2 - p.1))

include h

omit [IsImmersion g.left] in
/-- On a part of dimensions `(m, n)` the cohomology of `RHom(D_{Y←X}, g⁻¹-)` at
`D_Y ⊗ ω⁻¹[dim Y]` is that at its term in degree `-n`. -/
theorem isIso_map_homology_firstDualityComplex (i : ℤ) :
    IsIso ((restrictModules (dimensionPairLocus g p) (differentialOperatorSheaf X)).map
      ((DerivedCategory.homologyFunctor _ i).map
        ((kInjectiveDerived (transferBimoduleLeft g).embeddingRestriction).map
          (DerivedCategory.Q.map (firstDualityComplexι p.2))))) :=
  isIso_map_homology h (firstDualityComplexι p.2)
    (fun _ hj _ hx => isZero_stalkAb_firstDualityComplex hx.2 hj) i

variable (hT' : TopCat.Presheaf.IsSheaf (transferBimodule g).carrier.presheaf)
  (hiso : ∀ {I : SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus g p)
      (inverseImageRing g.left.base (differentialOperatorSheaf Y).obj)) ⥤
        CochainComplex (SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus g p)
          (inverseImageRing g.left.base (differentialOperatorSheaf Y).obj))) ℤ}
    (η : HomologicalComplex.single _ (up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
    (hI : ∀ M q, Injective ((I.obj M).X q)),
    Nonempty (IsoOn (topBimodule η hI h.exists_presentation)
      (((transferBimodule g).overInverseImage hT').restrictSheafOpen
        (id_comp_inclusion' (dimensionPairLocus g p))) ⊤))

include hiso

/-- On a part of dimensions `(m, n)` the cohomology in degree `-m` of
`RHom(D_{Y←X}, g⁻¹M)`, for `M` in degree `-n`, is `D_{X→Y} ⊗ M`, naturally. -/
theorem nonempty_transferTensor_iso_homology (hL : dimensionPairLocus g p ≠ ⊥) :
    Nonempty ((transferBimodule g).sheafTensorOnSheaves ⋙
        restrictModules (dimensionPairLocus g p) (differentialOperatorSheaf X) ≅
      DerivedCategory.singleFunctor _ (-(p.2 : ℤ)) ⋙
        kInjectiveDerived (transferBimoduleLeft g).embeddingRestriction ⋙
          DerivedCategory.homologyFunctor _ (-(p.1 : ℤ)) ⋙
            restrictModules (dimensionPairLocus g p) (differentialOperatorSheaf X)) :=
  nonempty_tensor_iso_homology_single h (constantsHom Y) hT' hiso _ _ (by
    obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 hL
    have := le_of_mem_dimensionPairLocus g hx
    omega)

/-- On a part of dimensions `(m, n)` there is no other cohomology at `D_Y ⊗ ω⁻¹[dim Y]`. -/
theorem isZero_homology_firstDualityComplex {i : ℤ} (hi : i ≠ -(p.1 : ℤ)) :
    IsZero ((restrictModules (dimensionPairLocus g p) (differentialOperatorSheaf X)).obj
      ((DerivedCategory.homologyFunctor _ i).obj
        ((kInjectiveDerived (transferBimoduleLeft g).embeddingRestriction).obj
          (DerivedCategory.Q.obj (firstDualityComplex Y))))) := by
  by_cases hL : dimensionPairLocus g p = ⊥
  · exact isZero_restrictModules_of_forall_stalkAb fun x hx => absurd (hL.le hx) id
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 hL
  have := le_of_mem_dimensionPairLocus g hx
  exact isZero_homology_of_single h (constantsHom Y) hT' hiso (firstDualityComplexι p.2)
    (fun _ hj _ hy => isZero_stalkAb_firstDualityComplex hy.2 hj) (by omega)
    fun x hx =>
      have := projective_moduleStalk_firstDualityComplex hx.2
      IsTorAcyclicAt.of_projective _ _

end SixOperations

end ClassicalLanglands

end
