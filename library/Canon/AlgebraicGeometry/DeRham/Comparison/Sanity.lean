import Canon.AlgebraicGeometry.DeRham.Comparison
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.Refinements
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Skyscraper

universe w u

open CategoryTheory Opposite Limits

namespace AlgebraicGeometry.Scheme

section DeRham

variable {E : Type u} [Field E]

/-- For the identity `Spec E ⟶ Spec E`, `E` acts on `Γ(Spec E, ⊤) ≅ E` through the identity of
`E`: fails for an `E`-structure that does not come from `ΓSpecIso` and `s`.
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
theorem ΓSpecIso_hom_algebraMap_sectionsAlgebraOverSpec (c : E) :
    letI := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) ⊤
    (ΓSpecIso (.of E)).hom.hom (algebraMap E Γ(Spec (.of E), ⊤) c) = c := by
  let _ := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) ⊤
  simp [RingHom.algebraMap_toAlgebra]

/-- Every de Rham complex vanishes in degree `-1`: fails if the complex may start in a negative
degree.
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
theorem DeRhamComplex.isZero_X_neg_one {X : Scheme.{u}} {s : X ⟶ Spec (.of E)}
    (K : DeRhamComplex s) : IsZero (K.complex.X (-1)) :=
  K.isZero_X_of_neg (-1) (by norm_num)

/-- Over `Spec E`, the degree-zero term of any de Rham complex has nonzero global sections
(`Ω⁰ = O` and `Γ(Spec E, ⊤) = E`): fails if `Ω^p` is placed in degree `p + 1`.
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
theorem DeRhamComplex.nontrivial_X_zero_spec (K : DeRhamComplex (𝟙 (Spec (.of E)))) :
    Nontrivial ((K.complex.X ((0 : ℕ) : ℤ)).obj.obj (op (⊤ : (Spec (.of E)).Opens))) := by
  let _ := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) ⊤
  have : Nontrivial Γ(Spec (.of E), ⊤) :=
    (ΓSpecIso (.of E)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact ((K.sectionsEquiv ⟨⊤, isAffineOpen_top _⟩ 0).trans
    (exteriorPower.zeroEquiv _ _).toAddEquiv).toEquiv.nontrivial

/-- Over `Spec E`, the degree-one term of any de Rham complex has no nonzero global sections:
`Ω¹_{E/E} = 0`.
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
theorem DeRhamComplex.subsingleton_X_one_spec (K : DeRhamComplex (𝟙 (Spec (.of E)))) :
    Subsingleton ((K.complex.X ((1 : ℕ) : ℤ)).obj.obj (op (⊤ : (Spec (.of E)).Opens))) := by
  let _ := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) ⊤
  have hsurj : Function.Surjective (algebraMap E Γ(Spec (.of E), ⊤)) := by
    intro y
    refine ⟨(ΓSpecIso (.of E)).hom.hom y, ?_⟩
    simp [RingHom.algebraMap_toAlgebra]
  have := KaehlerDifferential.subsingleton_of_surjective E Γ(Spec (.of E), ⊤) hsurj
  exact ((K.sectionsEquiv ⟨⊤, isAffineOpen_top _⟩ 1).trans
    (exteriorPower.oneEquiv _ _).toAddEquiv).toEquiv.subsingleton

/-- On an affine open, the differential sends `a db` to `da ∧ db` (not `db ∧ da`).
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
theorem DeRhamComplex.d_one_apply {X : Scheme.{u}} {s : X ⟶ Spec (.of E)}
    (K : DeRhamComplex s) (U : X.affineOpens) (a b : Γ(X, U.1)) :
    letI := sectionsAlgebraOverSpec s U.1
    K.sectionsEquiv U 2 (((K.complex.d ((1 : ℕ) : ℤ) ((2 : ℕ) : ℤ)).hom.app (op U.1)).hom
      ((K.sectionsEquiv U 1).symm
        (a • exteriorPower.ιMulti _ 1 ![KaehlerDifferential.D E _ b]))) =
      exteriorPower.ιMulti _ 2 ![KaehlerDifferential.D E _ a, KaehlerDifferential.D E _ b] := by
  let _ := sectionsAlgebraOverSpec s U.1
  have e1 : (fun i : Fin 1 ↦ KaehlerDifferential.D E Γ(X, U.1) (![b] i)) =
      ![KaehlerDifferential.D E _ b] := by
    funext i; fin_cases i; rfl
  have h := K.sectionsEquiv_d U 1 a ![b]
  rw [e1] at h
  exact h

/-- The empty scheme has vanishing algebraic de Rham cohomology in every degree.
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
theorem DeRhamComplex.subsingleton_cohomology_of_isEmpty {X : Scheme.{u}} [IsEmpty X]
    {s : X ⟶ Spec (.of E)} (K : DeRhamComplex s)
    [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E))]
    (m : ℕ) : Subsingleton (K.cohomology m) := by
  have hF : ∀ F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E), IsZero F := by
    intro F
    have hU : ∀ U : X.Opens, Subsingleton (F.obj.obj (op U)) := by
      intro U
      have hbot : U = ⊥ := by ext x; exact isEmptyElim x
      have hT := TopCat.Sheaf.isTerminalOfEqEmpty (C := ModuleCat.{u} E) (X := X) F hbot
      refine ⟨fun x y => ?_⟩
      have := hT.hom_ext (ModuleCat.ofHom (LinearMap.toSpanSingleton E _ x))
        (ModuleCat.ofHom (LinearMap.toSpanSingleton E _ y))
      simpa using congr(ModuleCat.Hom.hom $this (1 : E))
    rw [IsZero.iff_id_eq_zero]
    apply ObjectProperty.hom_ext
    ext U x
    exact (hU U.unop).elim _ _
  have hK : IsZero K.complex := by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext
    intro i
    exact (hF _).eq_of_src _ _
  exact ⟨fun f g => (Functor.map_isZero _ (Functor.map_isZero _ hK)).eq_of_tgt f g⟩

namespace DeRhamComplex

/-- The additive equivalence between two subsingleton additive groups. -/
def addEquivOfSubsingleton (A B : Type*) [AddZeroClass A] [AddZeroClass B] [Subsingleton A]
    [Subsingleton B] : A ≃+ B where
  toFun _ := 0
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := (add_zero 0).symm

/-- Positive exterior powers of a subsingleton module are subsingleton. -/
theorem subsingleton_exteriorPower_succ {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Subsingleton M] (p : ℕ) : Subsingleton (⋀[R]^(p + 1) M) := by
  have h2 : (⊤ : Submodule R (⋀[R]^(p + 1) M)) ≤ ⊥ := by
    rw [← exteriorPower.ιMulti_span, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    rw [Subsingleton.elim f 0]
    simp
  exact ⟨fun a b => by
    rw [(Submodule.mem_bot R).1 (h2 (Submodule.mem_top (x := a))),
      (Submodule.mem_bot R).1 (h2 (Submodule.mem_top (x := b)))]⟩

/-- A sheaf of `E`-vector spaces has subsingleton sections over an empty open. -/
theorem subsingleton_sections_of_eq_bot {X : Scheme.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E)) {U : X.Opens} (hU : U = ⊥) :
    Subsingleton (F.obj.obj (op U)) := by
  have hT := TopCat.Sheaf.isTerminalOfEqEmpty (C := ModuleCat.{u} E) (X := X) F hU
  refine ⟨fun x y => ?_⟩
  have := hT.hom_ext (ModuleCat.ofHom (LinearMap.toSpanSingleton E _ x))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton E _ y))
  simpa using congr(ModuleCat.Hom.hom $this (1 : E))

/-- A zero sheaf of `E`-vector spaces has subsingleton sections. -/
theorem subsingleton_sections_of_isZero {X : Scheme.{u}}
    {F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E)} (hF : IsZero F) (U : X.Opens) :
    Subsingleton (F.obj.obj (op U)) :=
  ModuleCat.subsingleton_of_isZero
    (Functor.map_isZero ((sheafToPresheaf _ _) ⋙ (CategoryTheory.evaluation _ _).obj (op U)) hF)

variable (E) in
/-- The structure sheaf of the point `Spec E` as a sheaf of `E`-vector spaces: the skyscraper
sheaf with value `E` at the unique point. -/
noncomputable def specPointSheaf :
    Sheaf (Opens.grothendieckTopology (Spec (.of E))) (ModuleCat.{u} E) :=
  open Classical in skyscraperSheaf (default : Spec (.of E)) (ModuleCat.of E E)

/-- On an open containing the point, the sections of `specPointSheaf E` are `E`. -/
noncomputable def specPointSheafIso {U : (Spec (.of E)).Opens} (h : default ∈ U) :
    (specPointSheaf E).obj.obj (op U) ≅ ModuleCat.of E E :=
  eqToIso (if_pos h)

/-- An open of `Spec E` containing the point is everything. -/
theorem spec_eq_top {U : (Spec (.of E)).Opens} (h : default ∈ U) : U = ⊤ :=
  eq_top_iff.2 fun x _ => by rwa [Subsingleton.elim x default]

/-- On an open of `Spec E` containing the point, `E → Γ(U)` is bijective. -/
theorem bijective_algebraMap_spec {U : (Spec (.of E)).Opens} (h : default ∈ U) :
    letI := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) U
    Function.Bijective (algebraMap E Γ(Spec (.of E), U)) := by
  obtain rfl := spec_eq_top h
  let _ := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) ⊤
  have hsurj : Function.Surjective (algebraMap E Γ(Spec (.of E), ⊤)) := by
    intro y
    refine ⟨(ΓSpecIso (.of E)).hom.hom y, ?_⟩
    simp [RingHom.algebraMap_toAlgebra]
  refine ⟨fun a b hab => ?_, hsurj⟩
  have := congr((ΓSpecIso (.of E)).hom.hom $hab)
  simpa [RingHom.algebraMap_toAlgebra] using this

/-- On an open of `Spec E` missing the point, `Γ(U)` is the zero ring. -/
theorem subsingleton_sections_spec {U : (Spec (.of E)).Opens} (h : default ∉ U) :
    Subsingleton Γ(Spec (.of E), U) :=
  CommRingCat.subsingleton_of_isTerminal ((Spec (.of E)).sheaf.isTerminalOfEqEmpty
    (eq_bot_iff.2 fun x hx => h (by rwa [Subsingleton.elim x default] at hx)))

/-- Every open of `Spec E` has `Ω_{Γ(U)/E} = 0`. -/
theorem subsingleton_kaehler_spec (U : (Spec (.of E)).Opens) :
    letI := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) U
    Subsingleton Ω[Γ(Spec (.of E), U)⁄E] := by
  let _ := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) U
  by_cases h : default ∈ U
  · exact KaehlerDifferential.subsingleton_of_surjective E _ (bijective_algebraMap_spec h).2
  · have := subsingleton_sections_spec h
    exact Module.subsingleton Γ(Spec (.of E), U) _

variable (E) in
/-- The complex `E_{Spec E}` placed in degree `0`. -/
noncomputable def specComplex :
    CochainComplex (Sheaf (Opens.grothendieckTopology (Spec (.of E))) (ModuleCat.{u} E)) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (specPointSheaf E)

/-- The degree-`0` sections of `specComplex E` are those of `specPointSheaf E`. -/
noncomputable def specComplexXZero (U : (Spec (.of E)).Opens) :
    ((specComplex E).X 0).obj.obj (op U) ≅ (specPointSheaf E).obj.obj (op U) :=
  ((sheafToPresheaf _ _).mapIso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (specPointSheaf E))).app (op U)

open Classical in
/-- The identification of the sections of `specComplex E` with `⋀^p Ω_{Γ(U)/E}`. -/
noncomputable def specSectionsEquiv (U : (Spec (.of E)).Opens) : (p : ℕ) →
    letI := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) U
    ((specComplex E).X (p : ℤ)).obj.obj (op U) ≃+
      ⋀[Γ(Spec (.of E), U)]^p Ω[Γ(Spec (.of E), U)⁄E]
  | 0 =>
    letI := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) U
    (specComplexXZero U).toLinearEquiv.toAddEquiv.trans <|
      if h : default ∈ U then
        ((specPointSheafIso h).toLinearEquiv.trans
          (LinearEquiv.ofBijective (Algebra.linearMap E _)
            (bijective_algebraMap_spec h))).toAddEquiv.trans
          (exteriorPower.zeroEquiv _ _).symm.toAddEquiv
      else by
        haveI := subsingleton_sections_spec h
        haveI := subsingleton_sections_of_eq_bot (specPointSheaf E)
          (eq_bot_iff.2 fun x hx => h (by rwa [Subsingleton.elim x default] at hx))
        haveI := Module.subsingleton Γ(Spec (.of E), U)
          (⋀[Γ(Spec (.of E), U)]^0 Ω[Γ(Spec (.of E), U)⁄E])
        exact addEquivOfSubsingleton _ _
  | p + 1 => by
    letI := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) U
    haveI := subsingleton_kaehler_spec U
    haveI := subsingleton_exteriorPower_succ (R := Γ(Spec (.of E), U))
      (M := Ω[Γ(Spec (.of E), U)⁄E]) p
    haveI : Subsingleton (((specComplex E).X ((p + 1 : ℕ) : ℤ)).obj.obj (op U)) :=
      subsingleton_sections_of_isZero (HomologicalComplex.isZero_single_obj_X
      (ComplexShape.up ℤ) 0 (specPointSheaf E) ((p + 1 : ℕ) : ℤ) (by omega)) U
    exact addEquivOfSubsingleton _ _

/-- Restriction on `Γ` is compatible with the `E`-algebra structures: fails if the structure on
`Γ(X, U)` were not the restriction of the one on `Γ(X, ⊤)`.
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
theorem restrict_algebraMap {X : Scheme.{u}} (s : X ⟶ Spec (.of E)) {U V : X.Opens} (h : V ≤ U)
    (c : E) :
    (X.presheaf.map (homOfLE h).op).hom
        (@algebraMap E Γ(X, U) _ _ (sectionsAlgebraOverSpec s U) c) =
      @algebraMap E Γ(X, V) _ _ (sectionsAlgebraOverSpec s V) c := by
  change (((ΓSpecIso (.of E)).inv ≫ s.appTop ≫ X.presheaf.map (homOfLE le_top).op) ≫
    X.presheaf.map (homOfLE h).op).hom c = _
  rw [Category.assoc, Category.assoc, ← Functor.map_comp]
  rfl

open Classical in
/-- Restriction in degree `0` is compatible with the identifications with `E`. -/
theorem specPhi_restrict {U V : (Spec (.of E)).Opens} (hVU : V ≤ U) (hV : default ∈ V)
    (x : ((specComplex E).X 0).obj.obj (op U)) :
    (specPointSheafIso hV).hom ((specComplexXZero V).hom
      ((((specComplex E).X 0).obj.map (homOfLE hVU).op) x)) =
      (specPointSheafIso (hVU hV)).hom ((specComplexXZero U).hom x) := by
  have : ((specComplex E).X 0).obj.map (homOfLE hVU).op ≫ (specComplexXZero V).hom ≫
      (specPointSheafIso hV).hom =
      (specComplexXZero U).hom ≫ (specPointSheafIso (hVU hV)).hom := by
    simp only [specComplexXZero, specPointSheafIso, Iso.app_hom, Functor.mapIso_hom]
    have hn := ((sheafToPresheaf _ _).map (HomologicalComplex.singleObjXSelf
      (ComplexShape.up ℤ) 0 (specPointSheaf E)).hom).naturality (homOfLE hVU).op
    erw [reassoc_of% hn]
    congr 1
    change (skyscraperPresheaf (default : Spec (.of E)) (ModuleCat.of E E)).map
      (homOfLE hVU).op ≫ _ = _
    simp only [skyscraperPresheaf_map, dif_pos hV]
    exact eqToHom_trans _ (if_pos hV)
  exact congr(ModuleCat.Hom.hom $this x)

/-- `specSectionsEquiv` is `E`-linear. -/
theorem specSectionsEquiv_smul (U : (Spec (.of E)).Opens) (p : ℕ) (c : E)
    (x : ((specComplex E).X (p : ℤ)).obj.obj (op U)) :
    letI := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) U
    specSectionsEquiv U p (c • x) =
      algebraMap E Γ(Spec (.of E), U) c • specSectionsEquiv U p x := by
  let _ := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) U
  cases p with
  | zero =>
    by_cases h : default ∈ U
    · simp only [specSectionsEquiv, dif_pos h, AddEquiv.trans_apply,
        LinearEquiv.coe_toAddEquiv]
      have key : ∀ {M : Type u} [AddCommGroup M] [Module E M] (L : M ≃ₗ[E] Γ(Spec (.of E), U))
          (y : M), (exteriorPower.zeroEquiv Γ(Spec (.of E), U) Ω[Γ(Spec (.of E), U)⁄E]).symm
            (L (c • y)) = algebraMap E Γ(Spec (.of E), U) c •
            (exteriorPower.zeroEquiv Γ(Spec (.of E), U) Ω[Γ(Spec (.of E), U)⁄E]).symm (L y) := by
        intro M _ _ L y
        rw [LinearEquiv.map_smul, Algebra.smul_def, ← smul_eq_mul, LinearEquiv.map_smul]
      exact key ((specComplexXZero U).toLinearEquiv.trans ((specPointSheafIso h).toLinearEquiv.trans
            (LinearEquiv.ofBijective (Algebra.linearMap E _) (bijective_algebraMap_spec h)))) x
    · have := subsingleton_sections_spec h
      have := Module.subsingleton Γ(Spec (.of E), U)
        (⋀[Γ(Spec (.of E), U)]^0 Ω[Γ(Spec (.of E), U)⁄E])
      exact Subsingleton.elim _ _
  | succ p =>
    have := subsingleton_kaehler_spec U
    have := subsingleton_exteriorPower_succ (R := Γ(Spec (.of E), U))
      (M := Ω[Γ(Spec (.of E), U)⁄E]) p
    exact Subsingleton.elim _ _

/-- On an open containing the point, `specSectionsEquiv` in degree `0` is `x ↦ x · 1`. -/
theorem specSectionsEquiv_zero_apply {U : (Spec (.of E)).Opens} (hU : default ∈ U)
    (x : ((specComplex E).X ((0 : ℕ) : ℤ)).obj.obj (op U)) :
    letI := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) U
    exteriorPower.zeroEquiv Γ(Spec (.of E), U) Ω[Γ(Spec (.of E), U)⁄E]
      (specSectionsEquiv U 0 x) =
      algebraMap E Γ(Spec (.of E), U)
        ((specPointSheafIso hU).hom ((specComplexXZero U).hom x)) := by
  let _ := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) U
  simp only [specSectionsEquiv, dif_pos hU, AddEquiv.trans_apply]
  exact (exteriorPower.zeroEquiv _ _).apply_symm_apply _

/-- `specSectionsEquiv` commutes with restriction. -/
theorem specSectionsEquiv_restrict {U V : (Spec (.of E)).Opens} (h : V ≤ U) (p : ℕ)
    (a : Γ(Spec (.of E), U)) (b : Fin p → Γ(Spec (.of E), U)) :
    letI := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) U
    letI := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) V
    specSectionsEquiv V p ((((specComplex E).X (p : ℤ)).obj.map (homOfLE h).op).hom
      ((specSectionsEquiv U p).symm
        (a • exteriorPower.ιMulti _ p fun i ↦ KaehlerDifferential.D E _ (b i)))) =
      ((Spec (.of E)).presheaf.map (homOfLE h).op).hom a • exteriorPower.ιMulti _ p
        fun i ↦ KaehlerDifferential.D E _ (((Spec (.of E)).presheaf.map (homOfLE h).op).hom (b i))
    := by
  let _ := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) U
  let _ := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) V
  cases p with
  | zero =>
    by_cases hV : default ∈ V
    · have hU := h hV
      apply (exteriorPower.zeroEquiv Γ(Spec (.of E), V) Ω[Γ(Spec (.of E), V)⁄E]).injective
      conv_rhs => rw [LinearEquiv.map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
      obtain ⟨c, rfl⟩ := (bijective_algebraMap_spec hU).2 a
      rw [restrict_algebraMap]
      erw [specSectionsEquiv_zero_apply hV]
      erw [specPhi_restrict h hV]
      congr 1
      apply (bijective_algebraMap_spec hU).1
      rw [← specSectionsEquiv_zero_apply hU, AddEquiv.apply_symm_apply, LinearEquiv.map_smul,
        exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
    · have := subsingleton_sections_spec hV
      have := Module.subsingleton Γ(Spec (.of E), V)
        (⋀[Γ(Spec (.of E), V)]^0 Ω[Γ(Spec (.of E), V)⁄E])
      exact Subsingleton.elim _ _
  | succ p =>
    have := subsingleton_kaehler_spec V
    have := subsingleton_exteriorPower_succ (R := Γ(Spec (.of E), V))
      (M := Ω[Γ(Spec (.of E), V)⁄E]) p
    exact Subsingleton.elim _ _

variable (E) in
/-- Degenerate witness: the de Rham complex of the point `Spec E` over `E`, the sheaf `E` in
degree `0` (`Ω^p_{E/E} = 0` for `p ≥ 1`). -/
noncomputable def specPoint : DeRhamComplex (𝟙 (Spec (.of E))) where
  complex := specComplex E
  isZero_X_of_neg p hp :=
    HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
  sectionsEquiv U p := specSectionsEquiv U.1 p
  sectionsEquiv_smul U p c x := specSectionsEquiv_smul U.1 p c x
  sectionsEquiv_restrict U V h p a b := specSectionsEquiv_restrict h p a b
  sectionsEquiv_d U p a b := by
    let _ := sectionsAlgebraOverSpec (𝟙 (Spec (.of E))) U.1
    have := subsingleton_kaehler_spec U.1
    have := subsingleton_exteriorPower_succ (R := Γ(Spec (.of E), U.1))
      (M := Ω[Γ(Spec (.of E), U.1)⁄E]) p
    exact Subsingleton.elim _ _

/-- Degenerate witness at concrete parameters: the de Rham complex of the point `Spec ℚ`. -/
noncomputable def specPointRat : DeRhamComplex (𝟙 (Spec (.of ℚ))) :=
  specPoint ℚ

/-- `H^0_dR(Spec E / E)` is nonzero (it is `E`): fails if `E_X` is placed in degree `1` or the
shift is off by one, either of which computes `H^{±1}` of the point, which vanishes.
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
theorem nontrivial_cohomology_zero_specPoint
    [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology (Spec (.of E))) (ModuleCat.{u} E))] :
    Nontrivial ((specPoint E).cohomology 0) := by
  have hmem : (default : Spec (.of E)) ∈ (⊤ : (Spec (.of E)).Opens) := trivial
  have hg : (specPointSheafIso hmem).inv ≠ 0 := fun h0 => by
    have := (specPointSheafIso hmem).inv_hom_id
    rw [h0, zero_comp] at this
    simpa using congr(ModuleCat.Hom.hom $this (1 : E))
  let adj := constantSheafAdj (Opens.grothendieckTopology (Spec (.of E))) (ModuleCat.{u} E)
    (isTerminalTop (α := (Spec (.of E)).Opens))
  let φ := (adj.homEquiv (ModuleCat.of E E) (specPointSheaf E)).symm (specPointSheafIso hmem).inv
  have hφ : φ ≠ 0 := fun h0 => hg <| by
    rw [← (adj.homEquiv (ModuleCat.of E E) (specPointSheaf E)).apply_symm_apply
      (specPointSheafIso hmem).inv]
    change adj.homEquiv _ _ φ = 0
    rw [h0, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  let e := (shiftFunctorZero' (DerivedCategory (Sheaf (Opens.grothendieckTopology
    (Spec (.of E))) (ModuleCat.{u} E))) ((0 : ℕ) : ℤ) Nat.cast_zero).inv.app
      (DerivedCategory.Q.obj (specPoint E).complex)
  let f : (specPoint E).cohomology 0 := (DerivedCategory.singleFunctor _ 0).map φ ≫ e
  refine ⟨f, 0, fun hf => hφ ((DerivedCategory.singleFunctor _ 0).map_injective ?_)⟩
  rw [Functor.map_zero]
  exact (cancel_mono e).1 (hf.trans (zero_comp (f := e)).symm)

open ZeroObject in
/-- `σ_{≥0} Ω^• → Ω^•` is an isomorphism: the de Rham complex vanishes in negative degrees. -/
theorem isIso_truncGEι_zero {X : Scheme.{u}} {s : X ⟶ Spec (.of E)}
    (K : DeRhamComplex s) :
    IsIso (K.truncGEι 0) := by
  suffices ∀ i, IsIso ((K.truncGEι 0).f i) from HomologicalComplex.Hom.isIso_of_components _
  intro i
  by_cases hi : ((0 : ℕ) : ℤ) ≤ i
  · have h : (K.truncGEι 0).f i = eqToHom (X := (K.truncGE 0).X i) (if_pos hi) := dif_pos hi
    rw [h]
    exact inferInstanceAs (IsIso (eqToIso (X := (K.truncGE 0).X i) (if_pos hi)).hom)
  · have hA : IsZero ((K.truncGE 0).X i) := by
      change IsZero (if ((0 : ℕ) : ℤ) ≤ i then K.complex.X i else 0)
      rw [if_neg hi]
      exact Limits.isZero_zero _
    have hB : IsZero (K.complex.X i) := K.isZero_X_of_neg i (by omega)
    exact ⟨⟨0, hA.eq_of_src _ _, hB.eq_of_src _ _⟩⟩

open ZeroObject in
/-- For `p ≤ q`, the inclusion `σ_{≥q} Ω^• → σ_{≥p} Ω^•`. -/
noncomputable def truncGEMap {X : Scheme.{u}} {s : X ⟶ Spec (.of E)}
    (K : DeRhamComplex s) {p q : ℕ} (hpq : p ≤ q) : K.truncGE q ⟶ K.truncGE p where
  f i := if hi : (q : ℤ) ≤ i then
      eqToHom (X := (K.truncGE q).X i) (Y := (K.truncGE p).X i)
        ((if_pos hi).trans (if_pos (show (p : ℤ) ≤ i by omega)).symm) else 0
  comm' i j hij := by
    have hij : i + 1 = j := hij
    by_cases hi : (q : ℤ) ≤ i
    · have hj : (q : ℤ) ≤ j := by omega
      have hpi : (p : ℤ) ≤ i := by omega
      have hpj : (p : ℤ) ≤ j := by omega
      have e₁ : (K.truncGE q).d i j =
          eqToHom (X := (K.truncGE q).X i) (if_pos hi) ≫ K.complex.d i j ≫
            eqToHom (Y := (K.truncGE q).X j) (if_pos hj).symm := dif_pos ⟨hi, hj⟩
      have e₂ : (K.truncGE p).d i j =
          eqToHom (X := (K.truncGE p).X i) (if_pos hpi) ≫ K.complex.d i j ≫
            eqToHom (Y := (K.truncGE p).X j) (if_pos hpj).symm := dif_pos ⟨hpi, hpj⟩
      rw [e₁, e₂]
      simp only [hi, hj, ↓reduceDIte, Category.assoc]
      erw [eqToHom_trans_assoc, eqToHom_trans]
    · have hd : (K.truncGE q).d i j = 0 := dif_neg fun h => hi h.1
      rw [hd, zero_comp]
      simp only [hi, ↓reduceDIte, zero_comp]

theorem truncGEMap_comp_truncGEι {X : Scheme.{u}} {s : X ⟶ Spec (.of E)}
    (K : DeRhamComplex s) {p q : ℕ} (hpq : p ≤ q) :
    K.truncGEMap hpq ≫ K.truncGEι p = K.truncGEι q := by
  ext i : 1
  by_cases hi : (q : ℤ) ≤ i
  · have hpi : (p : ℤ) ≤ i := by omega
    simp only [HomologicalComplex.comp_f, truncGEMap, truncGEι, hi, hpi, ↓reduceDIte]
    exact eqToHom_trans _ _
  · simp only [HomologicalComplex.comp_f, truncGEMap, truncGEι, hi, ↓reduceDIte, zero_comp]

/-- `F^0 H^m_dR = H^m_dR`.
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
theorem hodgeFiltration_zero {X : Scheme.{u}} {s : X ⟶ Spec (.of E)}
    (K : DeRhamComplex s)
    [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E))] (m : ℕ) :
    K.hodgeFiltration 0 m = ⊤ := by
  have := K.isIso_truncGEι_zero
  refine eq_top_iff.2 fun c _ => ⟨c ≫ inv ((shiftFunctor _ (m : ℤ)).map
    (DerivedCategory.Q.map (K.truncGEι 0))), ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg _ (IsIso.inv_hom_id _)).trans
    (Category.comp_id _))

/-- The Hodge filtration is decreasing: `F^q ⊆ F^p` for `p ≤ q`.
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
theorem hodgeFiltration_antitone {X : Scheme.{u}} {s : X ⟶ Spec (.of E)}
    (K : DeRhamComplex s)
    [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E))] (m : ℕ) :
    Antitone fun p ↦ K.hodgeFiltration p m := by
  intro p q hpq
  rintro _ ⟨c, rfl⟩
  refine ⟨c ≫ (shiftFunctor _ (m : ℤ)).map (DerivedCategory.Q.map (K.truncGEMap hpq)), ?_⟩
  refine (Category.assoc _ _ _).trans (congrArg _ ?_)
  rw [← Functor.map_comp, ← Functor.map_comp, truncGEMap_comp_truncGEι]

end DeRhamComplex

end DeRham

section AffineLine

namespace DeRhamComplex

variable (E : Type u) [Field E]

/-- The affine line `𝔸¹_E = Spec E[x]`. -/
noncomputable abbrev affineLine : Scheme.{u} := Spec (.of (Polynomial E))

/-- The structure morphism `𝔸¹_E ⟶ Spec E`. -/
noncomputable abbrev affineLineStr : affineLine E ⟶ Spec (.of E) :=
  Spec.map (CommRingCat.ofHom (algebraMap E (Polynomial E)))

/-- The restriction `E[x] ≅ Γ(𝔸¹, ⊤) → Γ(𝔸¹, U)`. -/
noncomputable abbrev affineLineRes (U : (affineLine E).Opens) :
    Polynomial E →+* Γ(affineLine E, U) :=
  ((ΓSpecIso (.of (Polynomial E))).inv ≫
    (affineLine E).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

/-- The coordinate `x` restricted to `U`. -/
noncomputable abbrev affineLineCoord (U : (affineLine E).Opens) : Γ(affineLine E, U) :=
  affineLineRes E U Polynomial.X

theorem affineLineRes_etale (U : (affineLine E).affineOpens) : (affineLineRes E U.1).Etale := by
  have h1 : RingHom.Etale (ΓSpecIso (.of (Polynomial E))).inv.hom :=
    RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have h2 := HasRingHomProperty.appLE @Etale (𝟙 (affineLine E)) inferInstance
    ⟨⊤, isAffineOpen_top _⟩ U le_top
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app] at h2
  exact RingHom.Etale.stableUnderComposition _ _ h1 h2

theorem algebraMap_sectionsAlgebraOverSpec_affineLine (U : (affineLine E).Opens) :
    @algebraMap E Γ(affineLine E, U) _ _ (sectionsAlgebraOverSpec (affineLineStr E) U) =
      (affineLineRes E U).comp (algebraMap E (Polynomial E)) := by
  change ((ΓSpecIso (.of E)).inv ≫ (affineLineStr E).appTop ≫ _).hom = _
  rw [← Category.assoc, ← ΓSpecIso_inv_naturality]
  rfl

/-- On an affine open `U ⊆ 𝔸¹`, `Ω_{Γ(U)/E}` is free on `dx`. -/
theorem bijective_smul_D_affineLineCoord (U : (affineLine E).affineOpens) :
    letI := sectionsAlgebraOverSpec (affineLineStr E) U.1
    Function.Bijective fun a : Γ(affineLine E, U.1) =>
      a • KaehlerDifferential.D E Γ(affineLine E, U.1) (affineLineCoord E U.1) := by
  let _ := sectionsAlgebraOverSpec (affineLineStr E) U.1
  let _ : Algebra (Polynomial E) Γ(affineLine E, U.1) := (affineLineRes E U.1).toAlgebra
  have : IsScalarTower E (Polynomial E) Γ(affineLine E, U.1) :=
    .of_algebraMap_eq' (algebraMap_sectionsAlgebraOverSpec_affineLine E U.1)
  have := (affineLineRes_etale E U).toAlgebra
  have ibc := KaehlerDifferential.isBaseChange_of_formallyEtale E (Polynomial E)
    Γ(affineLine E, U.1)
  let b : Module.Basis Unit (Polynomial E) Ω[Polynomial E⁄E] :=
    (Module.Basis.singleton Unit (Polynomial E)).map (KaehlerDifferential.polynomialEquiv E).symm
  let b' := ibc.basis b
  let e := b'.repr.trans (Finsupp.uniqueLinearEquiv _ _ ())
  convert e.symm.bijective using 1
  funext a
  simp only [e, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    Finsupp.uniqueLinearEquiv_symm_apply, Module.Basis.repr_symm_single]
  congr 1
  rw [IsBaseChange.basis_apply]
  simp [b, KaehlerDifferential.map_D]
  rfl

theorem affineLineCoord_res {U V : (affineLine E).Opens} (h : V ≤ U) :
    ((affineLine E).presheaf.map (homOfLE h).op).hom (affineLineCoord E U) =
      affineLineCoord E V := by
  simp only [affineLineCoord, affineLineRes]
  rw [← CommRingCat.comp_apply, Category.assoc, ← Functor.map_comp]
  rfl

/-- In characteristic `2`, `x dx` is not exact on a nonempty affine open of `𝔸¹`: the derivative
`δ = d/dx` has `δ² = 0` and `δ x = 1`, so `x = δ a` is impossible. -/
theorem affineLine_smul_D_ne_D (U : (affineLine (ZMod 2)).affineOpens)
    [Nontrivial Γ(affineLine (ZMod 2), U.1)] (a : Γ(affineLine (ZMod 2), U.1))
    {c : Γ(affineLine (ZMod 2), U.1)} (hc : c = affineLineCoord (ZMod 2) U.1) :
    letI := sectionsAlgebraOverSpec (affineLineStr (ZMod 2)) U.1
    c • KaehlerDifferential.D (ZMod 2) _ c ≠ KaehlerDifferential.D (ZMod 2) _ a := by
  subst hc
  let _ := sectionsAlgebraOverSpec (affineLineStr (ZMod 2)) U.1
  let R := Γ(affineLine (ZMod 2), U.1)
  let x : R := affineLineCoord (ZMod 2) U.1
  let Dx : Ω[R⁄ZMod 2] := KaehlerDifferential.D (ZMod 2) R x
  let ψ : R ≃ₗ[R] Ω[R⁄ZMod 2] := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ Dx)
    (by convert bijective_smul_D_affineLineCoord (ZMod 2) U using 1; funext r; rfl)
  let δ : Derivation (ZMod 2) R R := ψ.symm.toLinearMap.compDer (KaehlerDifferential.D (ZMod 2) R)
  have hψ : ∀ r : R, ψ r = r • Dx := fun _ => rfl
  have hδ : ∀ r : R, δ r = ψ.symm (KaehlerDifferential.D (ZMod 2) R r) := fun _ => rfl
  have hδx : δ x = 1 := by
    rw [hδ, LinearEquiv.symm_apply_eq, hψ, one_smul]
  have hD : ∀ r : R, KaehlerDifferential.D (ZMod 2) R r = δ r • Dx := fun r => by
    rw [← hψ, hδ, LinearEquiv.apply_symm_apply]
  have h2 : (2 : R) = 0 := by
    have : (2 : R) = algebraMap (ZMod 2) R 2 := (map_ofNat _ 2).symm
    rw [this, show (2 : ZMod 2) = 0 from rfl, map_zero]
  let Δ : Derivation (ZMod 2) R R := Derivation.mk' (δ.toLinearMap ∘ₗ δ.toLinearMap) fun a b => by
    change δ (δ (a * b)) = a * δ (δ b) + b * δ (δ a)
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, Derivation.leibniz,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have e : δ a * δ b + δ b * δ a = 2 * (δ a * δ b) := by ring
    rw [h2, zero_mul] at e
    linear_combination e
  have hΔ : ∀ r, Δ r = δ (δ r) := fun _ => rfl
  have hΔ0 : ∀ r, Δ r = 0 := by
    intro r
    rw [← Δ.liftKaehlerDifferential_comp_D, hD, LinearMap.map_smul,
      Δ.liftKaehlerDifferential_comp_D, hΔ, hδx, Derivation.map_one_eq_zero, smul_zero]
  intro h
  have hxa : x = δ a := by
    apply ψ.injective
    rw [hψ, hψ, ← hD]
    exact h
  have := hΔ0 a
  rw [hΔ, ← hxa, hδx] at this
  exact one_ne_zero this

/-- In degree `1`, `c • m = n` follows from `c • ιMulti (m) = ιMulti (n)`. -/
theorem smul_eq_of_smul_ιMulti_one_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {c : R} {m n : M} {v : Fin 0 → M}
    (h : c • exteriorPower.ιMulti R 1 (fun _ ↦ m) =
      exteriorPower.ιMulti R 1 (Fin.cons n v : Fin 1 → M)) : c • m = n := by
  have h1 := congrArg (exteriorPower.oneEquiv R M) h
  rwa [LinearEquiv.map_smul, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti] at h1

/-- The `1`-form `x dx` on `𝔸¹_{𝔽₂}`, as a global section of `Ω¹` of a de Rham complex. -/
noncomputable def affineLineForm (K : DeRhamComplex (affineLineStr (ZMod 2))) :
    (K.complex.X ((1 : ℕ) : ℤ)).obj.obj (op ⊤) :=
  letI := sectionsAlgebraOverSpec (affineLineStr (ZMod 2)) ⊤
  (K.sectionsEquiv ⟨⊤, isAffineOpen_top _⟩ 1).symm (affineLineCoord (ZMod 2) ⊤ •
    exteriorPower.ιMulti _ 1 fun _ ↦ KaehlerDifferential.D (ZMod 2) _ (affineLineCoord (ZMod 2) ⊤))

/-- `x dx` is closed: `d(x dx) = dx ∧ dx = 0`. -/
theorem d_affineLineForm (K : DeRhamComplex (affineLineStr (ZMod 2))) :
    ((K.complex.d 1 2).hom.app (op ⊤)).hom K.affineLineForm = 0 := by
  let _ := sectionsAlgebraOverSpec (affineLineStr (ZMod 2)) ⊤
  have h := K.sectionsEquiv_d ⟨⊤, isAffineOpen_top _⟩ 1 (affineLineCoord (ZMod 2) ⊤)
    fun _ ↦ affineLineCoord (ZMod 2) ⊤
  rw [AlternatingMap.map_eq_zero_of_eq _ _ (i := (0 : Fin 2)) (j := 1) rfl (by decide)] at h
  exact (K.sectionsEquiv _ (1 + 1)).map_eq_zero_iff.1 h

/-- `x dx` is not exact on any nonempty affine open `W` of `𝔸¹_{𝔽₂}`. -/
theorem affineLineForm_ne_d (K : DeRhamComplex (affineLineStr (ZMod 2)))
    (W : (affineLine (ZMod 2)).affineOpens) [Nontrivial Γ(affineLine (ZMod 2), W.1)]
    (g : (K.complex.X ((0 : ℕ) : ℤ)).obj.obj (op W.1)) :
    ((K.complex.X ((1 : ℕ) : ℤ)).obj.map (homOfLE le_top).op).hom K.affineLineForm ≠
      ((K.complex.d ((0 : ℕ) : ℤ) ((0 + 1 : ℕ) : ℤ)).hom.app (op W.1)).hom g := by
  intro h
  let _ := sectionsAlgebraOverSpec (affineLineStr (ZMod 2)) ⊤
  let _ := sectionsAlgebraOverSpec (affineLineStr (ZMod 2)) W.1
  let a : Γ(affineLine (ZMod 2), W.1) :=
    exteriorPower.zeroEquiv _ Ω[Γ(affineLine (ZMod 2), W.1)⁄ZMod 2] (K.sectionsEquiv W 0 g)
  have hg : (K.sectionsEquiv W 0).symm (a • exteriorPower.ιMulti _ 0
      fun i : Fin 0 ↦ KaehlerDifferential.D (ZMod 2) _ (Fin.elim0 i)) = g := by
    rw [AddEquiv.symm_apply_eq]
    apply (exteriorPower.zeroEquiv _ Ω[Γ(affineLine (ZMod 2), W.1)⁄ZMod 2]).injective
    rw [LinearEquiv.map_smul]
    rw [exteriorPower.zeroEquiv_ιMulti]
    rw [smul_eq_mul, mul_one]
  have hL := K.sectionsEquiv_restrict ⟨⊤, isAffineOpen_top _⟩ W le_top 1
    (affineLineCoord (ZMod 2) ⊤) fun _ ↦ affineLineCoord (ZMod 2) ⊤
  have hR := K.sectionsEquiv_d W 0 a Fin.elim0
  rw [hg] at hR
  have key : ((affineLine (ZMod 2)).presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom
        (affineLineCoord (ZMod 2) ⊤) • exteriorPower.ιMulti Γ(affineLine (ZMod 2), W.1) 1 (fun _ ↦
          KaehlerDifferential.D (ZMod 2) _ (((affineLine (ZMod 2)).presheaf.map
            (homOfLE (le_top : W.1 ≤ ⊤)).op).hom (affineLineCoord (ZMod 2) ⊤))) =
      exteriorPower.ιMulti Γ(affineLine (ZMod 2), W.1) 1
        (Fin.cons (KaehlerDifferential.D (ZMod 2) _ a)
        (fun i ↦ KaehlerDifferential.D (ZMod 2) _ (Fin.elim0 i)) :
          Fin 1 → Ω[Γ(affineLine (ZMod 2), W.1)⁄ZMod 2]) :=
    hL.symm.trans ((congrArg (K.sectionsEquiv W 1) h).trans hR)
  exact affineLine_smul_D_ne_D W a (affineLineCoord_res _ le_top)
    (smul_eq_of_smul_ιMulti_one_eq key)

open ZeroObject in
/-- `H^1_dR(𝔸¹_{𝔽₂}/𝔽₂) ≠ 0`, for every de Rham complex of the affine line over `𝔽₂`: the class
of the closed form `x dx` in `Hom(E_X, Ω^•[1])` is nonzero, because `x dx` is not exact on any
nonempty affine open. Fails for the shift `⟦-m⟧`, which gives `Hom(E_X, Ω^•[-1]) = 0` (`Ω^•` lives
in degrees `≥ 0`); such complexes exist (`lineDeRham (ZMod 2)` in the witness module).
Catalogue: nt-con-algebraic-de-rham-cohomology. -/
theorem nontrivial_cohomology_one_affineLine (K : DeRhamComplex (affineLineStr (ZMod 2)))
    [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology (affineLine (ZMod 2)))
      (ModuleCat.{0} (ZMod 2)))] :
    Nontrivial (K.cohomology 1) := by
  let X := affineLine (ZMod 2)
  let J := Opens.grothendieckTopology X
  let ω := K.affineLineForm
  let adj := constantSheafAdj J (ModuleCat.{0} (ZMod 2)) (isTerminalTop (α := X.Opens))
  let A := (constantSheaf J (ModuleCat.{0} (ZMod 2))).obj (ModuleCat.of (ZMod 2) (ZMod 2))
  let φ : A ⟶ K.complex.X 1 := (adj.homEquiv _ _).symm
    (ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ ω))
  have hω : ((K.complex.d 1 2).hom.app (op ⊤)).hom ω = 0 := K.d_affineLineForm
  have hφd : φ ≫ K.complex.d 1 2 = 0 := by
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_unit,
      Functor.map_zero, comp_zero]
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    change ((K.complex.d 1 2).hom.app (op ⊤)).hom (c • ω) = 0
    rw [map_smul, hω, smul_zero]
  let φ' : A ⟶ (K.complex⟦(1 : ℤ)⟧).X 0 := φ
  have hφ' : ∀ k, (ComplexShape.up ℤ).Rel 0 k → φ' ≫ (K.complex⟦(1 : ℤ)⟧).d 0 k = 0 := by
    rintro k rfl
    rw [CochainComplex.shiftFunctor_obj_d']
    change φ ≫ ((1 : ℤ).negOnePow • K.complex.d 1 2) = 0
    rw [Units.smul_def, Preadditive.comp_zsmul, hφd, smul_zero]
  let f := HomologicalComplex.mkHomFromSingle φ' hφ'
  let α : K.cohomology 1 :=
    DerivedCategory.Q.map f ≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app K.complex
  refine ⟨α, 0, fun hα => ?_⟩
  have hQ : DerivedCategory.Q.map f = 0 :=
    (cancel_mono ((DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app K.complex)).1
      (hα.trans zero_comp.symm)
  have hH : HomologicalComplex.homologyMap f 0 = 0 := by
    have := DerivedCategory.homologyFunctorFactors_hom_naturality f 0
    rw [hQ, Functor.map_zero, zero_comp] at this
    exact (cancel_epi ((DerivedCategory.homologyFunctorFactors _ 0).hom.app _)).1
      (this.symm.trans comp_zero.symm)
  have hx₂ : φ' ≫ (K.complex⟦(1 : ℤ)⟧).d 0 1 = 0 := hφ' 1 rfl
  have hπ0 : (K.complex⟦(1 : ℤ)⟧).liftCycles φ' 1 (by simp) hx₂ ≫
      (K.complex⟦(1 : ℤ)⟧).homologyπ 0 = 0 := by
    have hk : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv ≫
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj A).d 0 1 = 0 := by simp
    have e := HomologicalComplex.liftCycles_comp_cyclesMap
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv 1 (by simp) hk f
    have e'' : (K.complex⟦(1 : ℤ)⟧).liftCycles φ' 1 (by simp) hx₂ =
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj A).liftCycles
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv 1 (by simp) hk ≫
          HomologicalComplex.cyclesMap f 0 := by
      rw [e]
      congr 1
    rw [e'', Category.assoc, ← HomologicalComplex.homologyπ_naturality, hH, comp_zero, comp_zero]
  obtain ⟨A', π, hπ, x₁, hx₁⟩ :=
    ((K.complex⟦(1 : ℤ)⟧).liftCycles_comp_homologyπ_eq_zero_iff_up_to_refinements (-1) 0 1
      (by simp) (by simp) φ' hx₂).1 hπ0
  let y : A' ⟶ K.complex.X 0 := x₁
  have hx₁' : π ≫ φ = -(y ≫ K.complex.d 0 1) := by
    have h := hx₁
    rw [CochainComplex.shiftFunctor_obj_d'] at h
    change π ≫ φ = y ≫ ((1 : ℤ).negOnePow • K.complex.d 0 1) at h
    rw [h, Int.negOnePow_one, Units.neg_smul, one_smul, Preadditive.comp_neg]
  have hloc := (TopCat.Sheaf.isLocallySurjective_iff_epi π).2 hπ
  rw [TopCat.Presheaf.isLocallySurjective_iff] at hloc
  let e : A.obj.obj (op ⊤) :=
    (adj.unit.app (ModuleCat.of (ZMod 2) (ZMod 2))).hom (show ZMod 2 from 1)
  have hφe : (φ.hom.app (op ⊤)).hom e = ω := by
    have h := adj.homEquiv_unit (ModuleCat.of (ZMod 2) (ZMod 2)) (K.complex.X 1) φ
    rw [Equiv.apply_symm_apply] at h
    have h' := congr(ModuleCat.Hom.hom $h (1 : ZMod 2))
    simpa using h'.symm
  obtain ⟨pt⟩ : Nonempty X := inferInstance
  obtain ⟨V, hVU, ⟨s', hs'⟩, hptV⟩ := hloc ⊤ e pt trivial
  obtain ⟨W, hW, hptW, hWV⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens) hptV
  let W' : X.affineOpens := ⟨W, hW⟩
  have : Nontrivial Γ(X, W) := (X.presheaf.germ W pt hptW).hom.domain_nontrivial
  let s'' := (A'.obj.map (homOfLE hWV).op).hom s'
  have hπW : (π.hom.app (op W)).hom s'' = (A.obj.map (homOfLE (le_top : W ≤ ⊤)).op).hom e := by
    have n1 := congr(ModuleCat.Hom.hom $(π.hom.naturality (homOfLE hWV).op) s')
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at n1
    refine n1.trans ?_
    change (A.obj.map (homOfLE hWV).op).hom ((π.hom.app (op V)).hom s') = _
    rw [show (π.hom.app (op V)).hom s' = (A.obj.map (homOfLE le_top).op).hom e from hs',
      ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp]
    rfl
  have hφW : (φ.hom.app (op W)).hom ((A.obj.map (homOfLE (le_top : W ≤ ⊤)).op).hom e) =
      ((K.complex.X 1).obj.map (homOfLE (le_top : W ≤ ⊤)).op).hom ω := by
    have n2 := congr(ModuleCat.Hom.hom $(φ.hom.naturality (homOfLE (le_top : W ≤ ⊤)).op) e)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at n2
    rw [n2, hφe]
  apply K.affineLineForm_ne_d W' (-(y.hom.app (op W)).hom s'')
  have h3 := congr((($hx₁').hom.app (op W)).hom s'')
  change (φ.hom.app (op W)).hom ((π.hom.app (op W)).hom s'') =
    -((K.complex.d 0 1).hom.app (op W)).hom ((y.hom.app (op W)).hom s'') at h3
  change _ = ((K.complex.d 0 1).hom.app (op W)).hom (-(y.hom.app (op W)).hom s'')
  rw [map_neg, ← h3, hπW, hφW]
  rfl

end DeRhamComplex

end AffineLine

section Singular

variable {E : Type} [Field E] (σ : E →+* ℂ)

/-- For `X = Spec E` the singular cohomology of the point `X_σ(ℂ)` vanishes in degrees `m ≠ 0`.
Catalogue: nt-con-singular-cohomology-of-the-complex-points-of-a-variety. -/
theorem singularCohomologyComplexPoints_spec_subsingleton {m : ℕ} (hm : m ≠ 0) :
    Subsingleton (singularCohomologyComplexPoints (𝟙 (Spec (.of E))) σ m) := by
  have hsub : Subsingleton (complexPointsSpace (𝟙 (Spec (.of E))) σ) := by
    let _ := σ.toAlgebra
    refine ⟨fun p q => ?_⟩
    obtain ⟨p, hp⟩ := p
    obtain ⟨q, hq⟩ := q
    simp only [Category.comp_id] at hp hq
    subst hp hq
    rfl
  have : TotallyDisconnectedSpace (complexPointsSpace (𝟙 (Spec (.of E))) σ) :=
    ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩
  have := ModuleCat.subsingleton_of_isZero
    (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℚ) m (ModuleCat.of ℚ ℚ) (complexPointsSpace (𝟙 (Spec (.of E))) σ) hm)
  exact ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

/-- For `X = Spec E` the degree-zero singular cohomology of the point `X_σ(ℂ)` is nonzero
(it is `ℚ`).
Catalogue: nt-con-singular-cohomology-of-the-complex-points-of-a-variety. -/
theorem singularCohomologyComplexPoints_spec_zero_nontrivial :
    Nontrivial (singularCohomologyComplexPoints (𝟙 (Spec (.of E))) σ 0) := by
  let pt : complexPointsSpace (𝟙 (Spec (.of E))) σ :=
    letI := σ.toAlgebra
    (⟨Spec.map (CommRingCat.ofHom (algebraMap E ℂ)), by simp⟩ :
      ComplexPoints (Spec (.of E)) (𝟙 _))
  let _ : Unique (complexPointsSpace (𝟙 (Spec (.of E))) σ) :=
    { default := pt
      uniq := fun p => by
        let _ := σ.toAlgebra
        obtain ⟨p, hp⟩ := p
        simp only [Category.comp_id] at hp
        subst hp
        rfl }
  have : TotallyDisconnectedSpace (complexPointsSpace (𝟙 (Spec (.of E))) σ) :=
    ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩
  let e := AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) (complexPointsSpace (𝟙 (Spec (.of E))) σ) ≪≫
    coproductUniqueIso _
  let l := e.toLinearEquiv
  refine ⟨⟨(l.toLinearMap : Module.Dual ℚ _), 0, fun h => ?_⟩⟩
  have := LinearMap.congr_fun h (l.symm (1 : ℚ))
  simp at this

end Singular

end AlgebraicGeometry.Scheme
