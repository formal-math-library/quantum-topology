import Canon.AlgebraicGeometry.Curve.RelativeDivisor
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Complex.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.RingTheory.AdjoinRoot

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

namespace Scheme

variable {X T : Scheme.{u}}

/-- The zero divisor `I = ⊤` (`D = ∅`) is a relative effective Cartier divisor on any `π`.
Catalogue: nt-def-relative-effective-cartier-divisor. -/
theorem isRelativeEffectiveCartier_top (π : X ⟶ T) :
    (⊤ : X.IdealSheafData).IsRelativeEffectiveCartier π := by
  refine ⟨fun x ↦ ?_, Flat.of_stalkMap _ fun x ↦ isEmptyElim x⟩
  obtain ⟨U, hU, hx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨⟨U, hU⟩, hx, 1, one_mem _, Ideal.span_singleton_one.symm⟩

/-- The whole of a nonempty `X` (`I = ⊥`) is not a relative effective Cartier divisor.
Catalogue: nt-def-relative-effective-cartier-divisor. -/
theorem not_isRelativeEffectiveCartier_bot (π : X ⟶ T) [Nonempty X] :
    ¬ (⊥ : X.IdealSheafData).IsRelativeEffectiveCartier π := by
  rintro ⟨h, -⟩
  obtain ⟨U, hx, g, hg, hU⟩ := h (Classical.arbitrary X)
  have : Nonempty U.1 := ⟨⟨_, hx⟩⟩
  have h1 : g ∈ (⊥ : X.IdealSheafData).ideal U := by
    rw [hU]; exact Ideal.mem_span_singleton_self g
  have h0 : g = 0 := Ideal.mem_bot.mp h1
  exact zero_notMem_nonZeroDivisors (h0 ▸ hg)

/-- The zero relative divisor `I = ⊤`.
Catalogue: nt-def-relative-effective-cartier-divisor. -/
abbrev Hom.zeroDivisor (π : X ⟶ T) : π.RelativeEffectiveCartierDivisor :=
  ⟨⊤, isRelativeEffectiveCartier_top π⟩

namespace Hom.RelativeEffectiveCartierDivisor

variable {π : X ⟶ T}

/-- The zero divisor is `≤` every relative effective divisor (`∅ ⊆ D`).
Catalogue: nt-not-order-relation-d-d-on-relative-effective-divisors. -/
theorem zeroDivisor_le (D : π.RelativeEffectiveCartierDivisor) : Hom.zeroDivisor π ≤ D :=
  show D.1 ≤ ⊤ from le_top

/-- `D ≤ D'` implies `Supp D ⊆ Supp D'`.
Catalogue: nt-not-order-relation-d-d-on-relative-effective-divisors. -/
theorem support_mono {D D' : π.RelativeEffectiveCartierDivisor} (h : D ≤ D') :
    D.1.support ≤ D'.1.support :=
  IdealSheafData.support_antitone (show D'.1 ≤ D.1 from h)

/-- Over an empty base every relative divisor has every degree.
Catalogue: nt-def-degree-of-a-relative-divisor. -/
theorem hasDegree_of_isEmpty [IsEmpty T] (D : π.RelativeEffectiveCartierDivisor) (r : ℕ) :
    D.HasDegree r :=
  fun t ↦ isEmptyElim t

/-- The zero divisor has degree `0`.
Catalogue: nt-def-degree-of-a-relative-divisor. -/
theorem hasDegree_zeroDivisor (π : X ⟶ T) : (Hom.zeroDivisor π).HasDegree 0 := by
  intro t
  have : IsEmpty (((Hom.zeroDivisor π).1.subschemeι ≫ π).fiber t) :=
    ⟨fun x ↦ isEmptyElim (α := (⊤ : X.IdealSheafData).subscheme)
      ((((Hom.zeroDivisor π).1.subschemeι ≫ π).fiberι t) x)⟩
  simp only [rank_subsingleton', CharP.cast_eq_zero]

/-- Over a nonempty base the zero divisor does not have degree `1`.
Catalogue: nt-def-degree-of-a-relative-divisor. -/
theorem not_hasDegree_zeroDivisor_one (π : X ⟶ T) [Nonempty T] :
    ¬ (Hom.zeroDivisor π).HasDegree 1 := by
  intro h
  have h1 := h (Classical.arbitrary T)
  rw [hasDegree_zeroDivisor π (Classical.arbitrary T)] at h1
  exact zero_ne_one (Nat.cast_injective h1)

/-- The zero divisor is split (by the empty family of sections).
Catalogue: nt-def-split-divisor. -/
theorem isSplit_zeroDivisor (π : X ⟶ T) : (Hom.zeroDivisor π).IsSplit :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, (Fin.prod_univ_zero _).symm⟩

/-- Milne's condition follows: the support of a split divisor is the union of the images of
sections.
Catalogue: nt-def-split-divisor. -/
theorem IsSplit.exists_support_eq [IsSeparated π] {D : π.RelativeEffectiveCartierDivisor}
    (h : D.IsSplit) : ∃ (n : ℕ) (s : Fin n → (T ⟶ X)), (∀ i, s i ≫ π = 𝟙 T) ∧
      (D.1.support : Set X) = ⋃ i, Set.range (s i) := by
  obtain ⟨n, s, hs, hD⟩ := h
  have h1 (m : ℕ) (I : Fin m → X.IdealSheafData) :
      ((∏ i, I i).support : Set X) = ⋃ i, ((I i).support : Set X) := by
    induction m with
    | zero =>
      rw [Set.iUnion_of_empty, Fin.prod_univ_zero]
      exact congrArg _ IdealSheafData.support_top
    | succ m ih =>
      ext x
      rw [Fin.prod_univ_succ, IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, ih,
        Set.mem_union, Set.mem_iUnion, Set.mem_iUnion, Fin.exists_fin_succ]
  refine ⟨n, s, hs, ?_⟩
  rw [hD, h1]
  refine Set.iUnion_congr fun i ↦ ?_
  have : IsClosedImmersion (s i ≫ π) := hs i ▸ inferInstance
  have := IsClosedImmersion.of_comp (s i) π
  rw [Scheme.Hom.support_ker, (s i).isClosedEmbedding.isClosed_range.closure_eq]

end Hom.RelativeEffectiveCartierDivisor

/-- `deg 𝒪_C = 0`.
Catalogue: nt-def-degree-of-a-line-bundle-on-a-curve. -/
theorem Modules.degree_unit (C : Over (Spec (.of k)))
    [EnoughInjectives (SheafOfModules.{u} C.left.ringCatSheaf)] :
    Modules.degree C (SheafOfModules.unit C.left.ringCatSheaf) = 0 :=
  sub_self _

/-- `𝒪_X` is invertible.
Catalogue: nt-def-degree-of-a-line-bundle-on-a-curve. -/
theorem Modules.isInvertible_unit_relativeDivisor (X : Scheme.{u}) :
    Modules.IsInvertible (SheafOfModules.unit X.ringCatSheaf) :=
  fun _ ↦ ⟨⊤, trivial, ⟨(Modules.restrictFunctorIsoPullback _).app _ ≪≫ Modules.pullbackUnitIso _⟩⟩

/-- The class `[𝒪_C]` lies in `Pic⁰(C)`.
Catalogue: nt-def-degree-of-a-line-bundle-on-a-curve. -/
theorem mk_unit_mem_picDegreeZero (C : Over (Spec (.of k)))
    [EnoughInjectives (SheafOfModules.{u} C.left.ringCatSheaf)] :
    Pic.mk _ (Modules.isInvertible_unit_relativeDivisor C.left) ∈ picDegreeZero C :=
  ⟨_, Modules.isInvertible_unit_relativeDivisor C.left, rfl, Modules.degree_unit C⟩

/-- `L ≅ L'` gives `deg L = deg L'`, which makes `Pic⁰(C)` well defined on classes.
Catalogue: nt-def-degree-of-a-line-bundle-on-a-curve. -/
theorem Modules.degree_congr (C : Over (Spec (.of k)))
    [EnoughInjectives (SheafOfModules.{u} C.left.ringCatSheaf)] {L L' : C.left.Modules}
    (e : L ≅ L') : Modules.degree C L = Modules.degree C L' := by
  unfold Modules.degree Modules.eulerChar GradedObject.eulerChar
  congr 2
  funext n
  congr 2
  exact ((ModuleCat.restrictScalars _).mapIso
    (((SheafOfModules.evaluation C.left.ringCatSheaf (op ⊤)).rightDerived n).mapIso
      e)).toLinearEquiv.finrank_eq

/-- Membership of `[L]` in `Pic⁰(C)` does not depend on the representative: it holds iff
`deg L = 0`.
Catalogue: nt-def-degree-of-a-line-bundle-on-a-curve. -/
theorem mem_picDegreeZero_iff (C : Over (Spec (.of k)))
    [EnoughInjectives (SheafOfModules.{u} C.left.ringCatSheaf)] (L : C.left.Modules)
    (hL : L.IsInvertible) : Pic.mk L hL ∈ picDegreeZero C ↔ Modules.degree C L = 0 := by
  refine ⟨fun ⟨L', hL', h, h0⟩ ↦ ?_, fun h ↦ ⟨L, hL, rfl, h⟩⟩
  obtain ⟨e⟩ := Quotient.exact (s := isIsomorphicSetoid _) h
  exact (Modules.degree_congr C ((ObjectProperty.ι _).mapIso e)).trans h0

/-- `deg 0 = −χ(𝒪_C)`: the zero module has no cohomology (a constant degree fails this wherever
`χ(𝒪_C) ≠ 0`, e.g. `χ(𝒪) = 1 − g` on a complete curve of genus `g ≠ 1`).
Catalogue: nt-def-degree-of-a-line-bundle-on-a-curve. -/
theorem Modules.degree_of_isZero (C : Over (Spec (.of k)))
    [EnoughInjectives (SheafOfModules.{u} C.left.ringCatSheaf)] {L : C.left.Modules}
    (hL : IsZero L) :
    Modules.degree C L = -Modules.eulerChar C (SheafOfModules.unit C.left.ringCatSheaf) := by
  have h : Modules.eulerChar C L = 0 := by
    unfold Modules.eulerChar GradedObject.eulerChar
    refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
    have hz : IsZero (Modules.cohomology C n L) := by
      refine (ModuleCat.restrictScalars _).map_isZero ?_
      have : Injective (C := SheafOfModules.{u} C.left.ringCatSheaf) L := hL.injective
      refine IsZero.of_iso ?_ ((InjectiveResolution.self
        (C := SheafOfModules.{u} C.left.ringCatSheaf) L).isoRightDerivedObj
        (SheafOfModules.evaluation C.left.ringCatSheaf (op ⊤)) n)
      refine ShortComplex.isZero_homology_of_isZero_X₂ _ ?_
      refine (SheafOfModules.evaluation C.left.ringCatSheaf (op ⊤)).map_isZero ?_
      rcases n with _ | n
      · exact hL
      · exact isZero_zero _
    have := ModuleCat.isZero_iff_subsingleton.mp hz
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  rw [Modules.degree, h, zero_sub]

/-- On a scheme with no points there is at most one map of `𝒪`-modules.
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
instance Modules.subsingleton_hom_of_isEmpty {X : Scheme.{u}} [IsEmpty X] (M N : X.Modules) :
    Subsingleton (M ⟶ N) :=
  ⟨fun f g ↦ by
    ext U x
    have h1 : Subsingleton (X.presheaf.obj (op U)) := inferInstance
    exact @Subsingleton.elim _ (Module.subsingleton (X.presheaf.obj (op U)) Γ(N, U)) _ _⟩

/-- On a scheme with no points all `𝒪`-modules are isomorphic (all are zero).
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
noncomputable def Modules.isoOfIsEmpty {X : Scheme.{u}} [IsEmpty X] (M N : X.Modules) :
    M ≅ N :=
  have h : ∀ M : X.Modules, IsZero M := fun _ ↦
    ⟨fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩, fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩⟩
  (h M).iso (h N)

/-- `M ⊗ N ≅ M` when `N ≅ 𝒪_X` (the right unitor of the presheaf tensor product,
sheafified, followed by the counit of sheafification at `M`).
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
noncomputable def Modules.tensorObjIsoOfIsoUnit {X : Scheme.{u}} (M : X.Modules)
    {N : X.Modules} (e : N ≅ SheafOfModules.unit X.ringCatSheaf) : Modules.tensorObj M N ≅ M :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    (tensorIso (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _))
      (Iso.refl _) ((SheafOfModules.forget _).mapIso e) ≪≫
      rightUnitor (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) _) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app M

/-- The line bundle with canonical section `(𝒪_X, 1)` of the zero divisor `I = ⊤`.
Catalogue: nt-con-natural-transformation-from-the-divisor-functor-to-the-picar. -/
noncomputable def IdealSheafData.lineBundleWithSectionOfEqTop {X : Scheme.{u}}
    {I : X.IdealSheafData} (h : I = ⊤) : I.LineBundleWithSection where
  L := SheafOfModules.unit X.ringCatSheaf
  s := (1 : X.presheaf.obj (op ⊤))
  locally x := by
    obtain ⟨U, hU, hx, -⟩ :=
      exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
    refine ⟨⟨U, hU⟩, hx, (1 : X.presheaf.obj (op U)), 1, ?_, one_mem _, ?_, fun V hV ↦ ?_⟩
    · rw [h]; exact Ideal.span_singleton_one.symm
    · exact (map_one (X.presheaf.map (homOfLE le_top).op).hom).trans (one_smul _ _).symm
    · show Function.Bijective fun r : X.presheaf.obj (op V) ↦
        r * (X.presheaf.map (homOfLE hV).op).hom (1 : X.presheaf.obj (op U))
      simp only [map_one, mul_one]
      exact Function.bijective_id

end Scheme

/-- The ideal of `Spec φ` in `Γ(Spec A) ≃ A` is the kernel of `φ`.
Catalogue: nt-def-split-divisor. -/
theorem equivOfIsAffine_ker_specMap {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    Scheme.IdealSheafData.equivOfIsAffine (Spec.map (CommRingCat.ofHom φ)).ker =
      Ideal.mapHom (Scheme.ΓSpecIso (.of A)).inv.hom (RingHom.ker φ) := by
  have h : Ideal.mapHom (Scheme.ΓSpecIso (.of A)).inv.hom (RingHom.ker φ) =
      (RingHom.ker φ).comap (Scheme.ΓSpecIso (.of A)).hom.hom :=
    Ideal.map_comap_of_equiv (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm
  rw [h, Scheme.IdealSheafData.equivOfIsAffine_apply, Scheme.Hom.ker_apply]
  ext s
  have hs : (Scheme.ΓSpecIso (.of B)).hom ((Spec.map (CommRingCat.ofHom φ)).appTop s) =
      φ ((Scheme.ΓSpecIso (.of A)).hom s) := by
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
    rfl
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
  change _ ↔ φ ((Scheme.ΓSpecIso (.of A)).hom s) = 0
  rw [← hs, map_eq_zero_iff _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).hom).1]
  rfl

/-- The ideal of `Spec ψ` is the product of those of the `Spec φ_i` exactly when the
kernels are.
Catalogue: nt-def-split-divisor. -/
theorem ker_specMap_eq_prod_iff {A B R : Type u} [CommRing A] [CommRing B] [CommRing R] {n : ℕ}
    (ψ : A →+* B) (φ : Fin n → A →+* R) :
    (Spec.map (CommRingCat.ofHom ψ)).ker = ∏ i, (Spec.map (CommRingCat.ofHom (φ i))).ker ↔
      RingHom.ker ψ = ∏ i, RingHom.ker (φ i) := by
  rw [← (EquivLike.injective
    (Scheme.IdealSheafData.equivOfIsAffine (X := Spec (.of A)))).eq_iff, map_prod]
  simp only [equivOfIsAffine_ker_specMap]
  rw [← map_prod]
  refine Function.Injective.eq_iff fun I J h ↦ ?_
  have h2 (I : Ideal A) : (Ideal.mapHom (Scheme.ΓSpecIso (.of A)).inv.hom I).comap
      (Scheme.ΓSpecIso (.of A)).inv.hom = I :=
    Ideal.comap_map_of_bijective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv)
  rw [← h2 I, h, h2]

section AffineLine

variable {R : Type u} [CommRing R]

/-- The structure map `𝔸¹_R = Spec R[X] ⟶ Spec R`.
Catalogue: nt-def-split-divisor. -/
noncomputable abbrev affineLineToSpec (R : Type u) [CommRing R] :
    Spec (.of (Polynomial R)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))

/-- The section `X ↦ a` of `𝔸¹_R ⟶ Spec R`.
Catalogue: nt-def-split-divisor. -/
noncomputable abbrev affineLineSection (a : R) : Spec (.of R) ⟶ Spec (.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

/-- A section of `𝔸¹_R` is a closed immersion.
Catalogue: nt-def-split-divisor. -/
instance (a : R) : IsClosedImmersion (affineLineSection a) :=
  IsClosedImmersion.spec_of_surjective _ fun b ↦ ⟨Polynomial.C b, Polynomial.eval_C⟩

/-- `X ↦ a` is a section.
Catalogue: nt-def-split-divisor. -/
theorem affineLineSection_comp (a : R) : affineLineSection a ≫ affineLineToSpec R = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun b ↦ Polynomial.eval_C))

/-- Every section of `𝔸¹_R ⟶ Spec R` is `X ↦ a` for some `a`.
Catalogue: nt-def-split-divisor. -/
theorem exists_eq_affineLineSection {s : Spec (.of R) ⟶ Spec (.of (Polynomial R))}
    (hs : s ≫ affineLineToSpec R = 𝟙 _) : ∃ a : R, s = affineLineSection a := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective s
  refine ⟨φ Polynomial.X, congrArg Spec.map
    (CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a ↦ ?_) Polynomial.eval_X.symm))⟩
  rw [← Spec.map_comp, ← Spec.map_id] at hs
  exact (congrArg (fun f ↦ f.hom a) (Spec.map_injective hs)).trans Polynomial.eval_C.symm

/-- The closed subscheme `g = 0` of `𝔸¹_R`.
Catalogue: nt-def-split-divisor. -/
noncomputable abbrev affineLineZeroLocus (g : Polynomial R) :
    Spec (.of (AdjoinRoot g)) ⟶ Spec (.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.mk g))

/-- `g = 0` is a closed immersion.
Catalogue: nt-def-split-divisor. -/
instance (g : Polynomial R) : IsClosedImmersion (affineLineZeroLocus g) :=
  IsClosedImmersion.spec_of_surjective _ AdjoinRoot.mk_surjective

/-- For a monic `g` the subscheme `g = 0` of `𝔸¹_R` is a relative effective Cartier
divisor over `Spec R`.
Catalogue: nt-def-split-divisor. -/
theorem isRelativeEffectiveCartier_ker_affineLineZeroLocus {g : Polynomial R} (hg : g.Monic) :
    (affineLineZeroLocus g).ker.IsRelativeEffectiveCartier (affineLineToSpec R) := by
  refine ⟨fun x ↦ ⟨⟨⊤, isAffineOpen_top _⟩, trivial,
    (Scheme.ΓSpecIso (.of (Polynomial R))).inv g, ?_, ?_⟩, ?_⟩
  · rw [← MulEquivClass.map_nonZeroDivisors
      (Scheme.ΓSpecIso (.of (Polynomial R))).commRingCatIsoToRingEquiv.symm]
    exact Submonoid.mem_map_of_mem _ hg.mem_nonZeroDivisors
  · have h : RingHom.ker (AdjoinRoot.mk g) = Ideal.span {g} := Ideal.mk_ker
    rw [← Scheme.IdealSheafData.equivOfIsAffine_apply, equivOfIsAffine_ker_specMap, h]
    exact (Ideal.map_span _ _).trans (congrArg _ Set.image_singleton)
  · have h : (affineLineZeroLocus g).ker.subschemeι ≫ affineLineToSpec R =
        inv (affineLineZeroLocus g).toImage ≫ affineLineZeroLocus g ≫ affineLineToSpec R := by
      rw [IsIso.eq_inv_comp, ← Category.assoc]
      exact congrArg (· ≫ _) (affineLineZeroLocus g).toImage_imageι
    have : Flat (affineLineZeroLocus g ≫ affineLineToSpec R) := by
      rw [← Spec.map_comp, Flat.SpecMap_iff]
      have := hg.free_adjoinRoot
      exact RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat R (AdjoinRoot g)))
    rw [h]
    infer_instance

end AffineLine

/-- The origin `Spec K ⟶ 𝔸¹_K`, evaluation at `0`.
Catalogue: nt-def-split-divisor. -/
noncomputable abbrev affineLineZero (K : Type u) [Field K] :
    Spec (.of K) ⟶ Spec (.of (Polynomial K)) :=
  affineLineSection 0

/-- The ideal of the origin in `Γ(𝔸¹_K) ≃ K[X]` is `(X)`.
Catalogue: nt-def-split-divisor. -/
theorem affineLineZero_ker_ideal_top (K : Type u) [Field K] :
    (affineLineZero K).ker.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X} := by
  rw [← Scheme.IdealSheafData.equivOfIsAffine_apply, equivOfIsAffine_ker_specMap,
    Polynomial.ker_evalRingHom, Polynomial.C_0, sub_zero]
  exact (Ideal.map_span _ _).trans (congrArg _ Set.image_singleton)

/-- The origin of `𝔸¹_K` (ideal `(X)`) is a relative effective Cartier divisor over
`Spec k` for any map `Spec K ⟶ Spec k` of fields.
Catalogue: nt-def-split-divisor. -/
theorem isRelativeEffectiveCartier_ker_affineLineZero {K k : Type u} [Field K] [Field k]
    (p : Spec (.of K) ⟶ Spec (.of k)) :
    (affineLineZero K).ker.IsRelativeEffectiveCartier (affineLineToSpec K ≫ p) := by
  refine ⟨fun x ↦ ⟨⟨⊤, isAffineOpen_top _⟩, trivial, _, ?_, affineLineZero_ker_ideal_top K⟩,
    inferInstance⟩
  rw [← MulEquivClass.map_nonZeroDivisors
    (Scheme.ΓSpecIso (.of (Polynomial K))).commRingCatIsoToRingEquiv.symm]
  exact Submonoid.mem_map_of_mem _ Polynomial.monic_X.mem_nonZeroDivisors

/-- The support of the origin divisor is the origin.
Catalogue: nt-def-split-divisor. -/
theorem support_ker_affineLineZero (K : Type u) [Field K] :
    ((affineLineZero K).ker.support : Set (Spec (.of (Polynomial K)))) =
      Set.range (affineLineZero K) := by
  rw [Scheme.Hom.support_ker, (affineLineZero K).isClosedEmbedding.isClosed_range.closure_eq]

namespace Scheme.Hom.RelativeEffectiveCartierDivisor

/-- The origin of `𝔸¹_k` over `Spec k`, a `k`-rational point, is split by the section `X ↦ 0`.
Catalogue: nt-def-split-divisor. -/
theorem isSplit_affineLineZero (k : Type u) [Field k] :
    IsSplit (π := affineLineToSpec k)
      ⟨(affineLineZero k).ker, Category.comp_id (affineLineToSpec k) ▸
        isRelativeEffectiveCartier_ker_affineLineZero (𝟙 _)⟩ :=
  ⟨1, fun _ ↦ affineLineZero k, fun _ ↦ affineLineSection_comp 0,
    (Fin.prod_univ_one fun _ ↦ (affineLineZero k).ker).symm⟩

/-- `IsSplit` excludes something: the origin of `𝔸¹_ℂ` viewed over `Spec ℚ` (residue field `ℂ`,
not `ℚ`) is not split. There is no morphism `Spec ℚ ⟶ 𝔸¹_ℂ` at all: a ring map `ℂ → ℚ` would
send `i` to a rational square root of `-1`.
Catalogue: nt-def-split-divisor. -/
theorem not_isSplit_affineLineZero_complex :
    ¬ IsSplit (π := affineLineToSpec ℂ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)))
      ⟨(affineLineZero ℂ).ker, isRelativeEffectiveCartier_ker_affineLineZero _⟩ := by
  intro h
  obtain ⟨n, s, hs, he⟩ := h.exists_support_eq
  have hx : affineLineZero ℂ (Classical.arbitrary _) ∈ ⋃ i, Set.range (s i) := by
    rw [← he, support_ker_affineLineZero]
    exact Set.mem_range_self _
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
  have f := (Spec.preimage (s i ≫ affineLineToSpec ℂ)).hom
  have h := congrArg f Complex.I_sq
  rw [map_pow, map_neg, map_one] at h
  nlinarith [sq_nonneg (f Complex.I)]

section Polynomial

open Polynomial

variable {R : Type u} [CommRing R] {g : R[X]}

/-- For a monic `g` the divisor `g = 0` of the line is split exactly when `g` is a product of
factors `X - a`; over a field, when all its points are rational.
Catalogue: nt-def-split-divisor. -/
theorem isSplit_affineLineZeroLocus_iff (hg : g.Monic) : IsSplit (π := affineLineToSpec R)
    ⟨_, isRelativeEffectiveCartier_ker_affineLineZeroLocus hg⟩ ↔ g.Splits := by
  have h1 (n : ℕ) (a : Fin n → R) : RingHom.ker (AdjoinRoot.mk g) =
      ∏ i, RingHom.ker (evalRingHom (a i)) ↔ g = ∏ i, (X - C (a i)) := by
    have h0 : RingHom.ker (AdjoinRoot.mk g) = Ideal.span {g} := Ideal.mk_ker
    simp_rw [h0, ker_evalRingHom, Ideal.prod_span_singleton]
    refine ⟨fun h ↦ ?_, congrArg fun p ↦ Ideal.span {p}⟩
    obtain ⟨c, hc⟩ := Ideal.span_singleton_le_span_singleton.1 h.le
    obtain ⟨d, hd⟩ := Ideal.span_singleton_le_span_singleton.1 h.ge
    have hp : (∏ i, (X - C (a i))).Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
    have hdc : d * c = 1 := hg.isRegular.left (by
      change g * (d * c) = g * 1
      rw [← mul_assoc, ← hd, ← hc, mul_one])
    rw [hc, (hp.of_mul_monic_left (hc ▸ hg)).eq_one_of_isUnit (.of_mul_eq_one_right _ hdc), mul_one]
  constructor
  · rintro ⟨n, s, hs, h⟩
    choose a ha using fun i ↦ exists_eq_affineLineSection (hs i)
    simp_rw [ha] at h
    rw [(h1 n a).1 ((ker_specMap_eq_prod_iff _ _).1 h)]
    exact .prod fun i _ ↦ .X_sub_C _
  · intro h
    obtain ⟨m, hm⟩ := splits_iff_exists_multiset.1 h
    rw [hg.leadingCoeff, C_1, one_mul] at hm
    refine ⟨m.toList.length, fun i ↦ affineLineSection m.toList[i.1],
      fun i ↦ affineLineSection_comp _, (ker_specMap_eq_prod_iff _ _).2 ((h1 _ _).2 ?_)⟩
    rw [Fin.prod_univ_fun_getElem m.toList fun a ↦ X - C a, ← Multiset.prod_coe, ← Multiset.map_coe,
      Multiset.coe_toList, ← hm]

/-- The support of `g = 0` is the set of zeros of `g`.
Catalogue: nt-def-split-divisor. -/
theorem support_ker_affineLineZeroLocus (g : R[X]) :
    ((affineLineZeroLocus g).ker.support : Set (Spec (.of R[X]))) =
      PrimeSpectrum.zeroLocus {g} := by
  have h : RingHom.ker (AdjoinRoot.mk g) = Ideal.span {g} := Ideal.mk_ker
  rw [Scheme.Hom.support_ker, (Scheme.Hom.isClosedEmbedding _).isClosed_range.closure_eq]
  refine (range_comap_of_surjective _ _ AdjoinRoot.mk_surjective).trans ?_
  rw [h, PrimeSpectrum.zeroLocus_span]

/-- The image of the section `X ↦ a` is the set of zeros of `X - a`.
Catalogue: nt-def-split-divisor. -/
theorem range_affineLineSection (a : R) :
    Set.range (affineLineSection a) = PrimeSpectrum.zeroLocus {X - C a} := by
  refine (range_comap_of_surjective _ _ fun b ↦ ⟨C b, eval_C⟩).trans ?_
  rw [CommRingCat.hom_ofHom, ker_evalRingHom, PrimeSpectrum.zeroLocus_span]

/-- Over an integral domain Milne's condition says the same: the divisor `g = 0` of the line is
split as soon as its support is a union of sections.
Catalogue: nt-def-split-divisor. -/
theorem isSplit_affineLineZeroLocus_iff_exists_support_eq [IsDomain R] (hg : g.Monic) :
    IsSplit (π := affineLineToSpec R)
        ⟨_, isRelativeEffectiveCartier_ker_affineLineZeroLocus hg⟩ ↔
      ∃ (n : ℕ) (s : Fin n → (Spec (.of R) ⟶ Spec (.of R[X]))),
        (∀ i, s i ≫ affineLineToSpec R = 𝟙 _) ∧
        ((affineLineZeroLocus g).ker.support : Set (Spec (.of R[X]))) = ⋃ i, Set.range (s i) := by
  refine ⟨IsSplit.exists_support_eq, fun ⟨n, s, hs, h⟩ ↦ ?_⟩
  choose a ha using fun i ↦ exists_eq_affineLineSection (hs i)
  simp_rw [ha, range_affineLineSection, support_ker_affineLineZeroLocus] at h
  have hp : ∏ i, (X - C (a i)) ∈ (Ideal.span {g}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro p ⟨hgp, hp⟩
    have hx : (⟨p, hp⟩ : PrimeSpectrum R[X]) ∈ PrimeSpectrum.zeroLocus {g} :=
      Set.singleton_subset_iff.2 (hgp (Ideal.mem_span_singleton_self g))
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h.subset hx)
    exact Ideal.mem_of_dvd p (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      (Set.singleton_subset_iff.1 hi)
  obtain ⟨N, hN⟩ := hp
  refine (isSplit_affineLineZeroLocus_iff hg).2 (.of_dvd (.pow (.prod fun i _ ↦ .X_sub_C (a i)) N)
    (pow_ne_zero N (monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (a i)).ne_zero)
    (Ideal.mem_span_singleton.1 hN))

/-- Over a base with nilpotents it does not: the divisor `x² = ε` of the line over `k[ε]` has the
support of the zero section, but is not split.
Catalogue: nt-def-split-divisor. -/
theorem exists_support_eq_and_not_isSplit (k : Type u) [Field k] :
    ∃ D : (affineLineToSpec (DualNumber k)).RelativeEffectiveCartierDivisor,
      (D.1.support : Set (Spec (.of (DualNumber k)[X]))) =
        Set.range (affineLineSection (0 : DualNumber k)) ∧ ¬ D.IsSplit := by
  have hg : (X ^ 2 - C (DualNumber.eps : DualNumber k)).Monic := monic_X_pow_sub_C _ two_ne_zero
  refine ⟨⟨_, isRelativeEffectiveCartier_ker_affineLineZeroLocus hg⟩, ?_, fun h ↦ ?_⟩
  · rw [support_ker_affineLineZeroLocus, range_affineLineSection, C_0, sub_zero]
    ext p
    have he : C (DualNumber.eps : DualNumber k) ∈ p.asIdeal := by
      refine p.2.mem_of_pow_mem 2 ?_
      rw [← C_pow, sq, DualNumber.eps_mul_eps, C_0]
      exact zero_mem _
    rw [PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
      Set.singleton_subset_iff, SetLike.mem_coe, SetLike.mem_coe, Submodule.sub_mem_iff_left _ he]
    exact p.2.pow_mem_iff_mem 2 two_pos
  · obtain ⟨a, ha⟩ := ((isSplit_affineLineZeroLocus_iff hg).1 h).exists_eval_eq_zero (by
      rw [degree_X_pow_sub_C two_pos]
      exact two_ne_zero)
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, sq] at ha
    have h1 := congrArg TrivSqZeroExt.fst ha
    have h2 := congrArg TrivSqZeroExt.snd ha
    rw [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, mul_self_eq_zero] at h1
    rw [TrivSqZeroExt.snd_mul, h1, DualNumber.snd_eps, zero_smul, MulOpposite.op_zero, zero_smul,
      add_zero] at h2
    exact zero_ne_one h2

end Polynomial

end Scheme.Hom.RelativeEffectiveCartierDivisor

variable {C : Over (Spec (.of k))}

/-- The quotient map `C^r ⟶ C^(r)` is invariant under every permutation of the factors.
Catalogue: nt-con-symmetric-power-of-a-curve. -/
theorem CurveSymmetricPower.lift_comp_quotient {r : ℕ} (S : CurveSymmetricPower C r)
    (σ : Equiv.Perm (Fin r)) :
    Pi.lift (fun i ↦ Pi.π (fun _ : Fin r ↦ C) (σ⁻¹ i)) ≫ S.quotient = S.quotient := by
  have : Pi.lift (fun i ↦ Pi.π (fun _ : Fin r ↦ C) (σ⁻¹ i)) = (S.action σ).hom :=
    Pi.hom_ext _ _ fun i ↦ by rw [Pi.lift_π, S.action_π]
  rw [this]
  exact S.isGroupQuotient.comp_eq σ

/-- For `r = 1` the quotient map `C ⟶ C^(1)` is injective on points.
Catalogue: nt-con-symmetric-power-of-a-curve. -/
theorem CurveSymmetricPower.injective_of_one (S : CurveSymmetricPower C 1) :
    Function.Injective S.quotient.left.base := by
  intro x y h
  obtain ⟨σ, hσ⟩ := (S.isGroupQuotient.fiber_iff x y).1 h
  obtain rfl : σ = 1 := Subsingleton.elim _ _
  rw [map_one] at hσ
  exact hσ

/-- For `r = 0` the universal divisor pulls back to the zero divisor.
Catalogue: nt-con-universal-tautological-divisor-on-the-symmetric-power-of-a-c. -/
theorem CurveSymmetricPower.UniversalDivisor.comap_eq_top {S : CurveSymmetricPower C 0}
    (D : S.UniversalDivisor) : D.divisor.1.comap (C ◁ S.quotient).left = ⊤ := by
  rw [D.comap_eq, Fin.prod_univ_zero]
  rfl

/-- For `r = 1` the universal divisor pulls back to the diagonal of `C × C`.
Catalogue: nt-con-universal-tautological-divisor-on-the-symmetric-power-of-a-c. -/
theorem CurveSymmetricPower.UniversalDivisor.comap_eq_diagonal {S : CurveSymmetricPower C 1}
    (D : S.UniversalDivisor) : D.divisor.1.comap (C ◁ S.quotient).left =
      (lift (Pi.π (fun _ : Fin 1 ↦ C) 0) (𝟙 _)).left.ker := by
  rw [D.comap_eq, Fin.prod_univ_one]

/-- `D_can` is unique when `C^r ⟶ C^(r)` is an isomorphism (as for `C^(1) = C`): two universal
divisors on `S` have the same divisor, so at `r = 1` it is the diagonal.
Catalogue: nt-con-universal-tautological-divisor-on-the-symmetric-power-of-a-c. -/
theorem CurveSymmetricPower.UniversalDivisor.divisor_eq {r : ℕ} {S : CurveSymmetricPower C r}
    [IsIso S.quotient] (D D' : S.UniversalDivisor) : D.divisor = D'.divisor := by
  have : IsIso (C ◁ S.quotient).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (C ◁ S.quotient)))
  have h := congrArg (fun I : (C ⊗ ∏ᶜ fun _ : Fin r ↦ C).left.IdealSheafData ↦
    I.comap (inv (C ◁ S.quotient).left)) (D.comap_eq.trans D'.comap_eq.symm)
  simp only [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id,
    Scheme.IdealSheafData.comap_id] at h
  exact Subtype.ext h

/-- The comparison `F ≅ G` of two divisor functors through their values.
Catalogue: nt-not-divisor-functor-div-r-c. -/
noncomputable def DivisorFunctor.isoOfEquiv {r : ℕ} (F G : DivisorFunctor C r) :
    F.functor ≅ G.functor :=
  NatIso.ofComponents (fun T ↦ ((F.equiv T.unop).trans (G.equiv T.unop).symm).toIso)
    fun {T T'} g ↦ by
      have hF := F.comap_equiv g.unop
      have hG := G.comap_equiv g.unop
      ext x
      change (G.equiv T'.unop).symm (F.equiv T'.unop (F.functor.map g x)) =
        G.functor.map g ((G.equiv T.unop).symm (F.equiv T.unop x))
      apply (G.equiv T'.unop).injective
      rw [Equiv.apply_symm_apply]
      refine Subtype.ext (Subtype.ext ((hF x).trans ?_))
      exact ((hG _).trans (congrArg (fun D ↦ D.1.1.comap (C ◁ g.unop).left)
        ((G.equiv T.unop).apply_symm_apply _))).symm

/-- The laws determine `Div^r_C`: any two divisor functors for `C` and `r` are isomorphic.
Catalogue: nt-not-divisor-functor-div-r-c. -/
theorem DivisorFunctor.nonempty_iso {r : ℕ} (F G : DivisorFunctor C r) :
    Nonempty (F.functor ≅ G.functor) :=
  ⟨F.isoOfEquiv G⟩

/-- The pullback of the zero divisor is the zero divisor.
Catalogue: nt-not-divisor-functor-div-r-c. -/
theorem DivisorFunctor.map_eq_top {r : ℕ} (F : DivisorFunctor C r) {T T' : Over (Spec (.of k))}
    (g : T' ⟶ T) (x : F.functor.obj (op T)) (hx : (F.equiv T x).1.1 = ⊤) :
    (F.equiv T' (F.functor.map g.op x)).1.1 = ⊤ := by
  rw [F.comap_equiv, hx, Scheme.IdealSheafData.comap_top]

/-- The empty `k`-scheme. -/
noncomputable abbrev emptyCurve (k : Type u) [Field k] : Over (Spec (.of k)) :=
  Over.mk (Scheme.emptyTo _)

/-- A scheme with no points has a single ideal sheaf. -/
theorem Scheme.subsingleton_idealSheafData {X : Scheme.{u}} [IsEmpty X] :
    Subsingleton X.IdealSheafData :=
  ⟨fun _ _ ↦ Scheme.IdealSheafData.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩

/-- `∅ × T` is empty. -/
instance isEmpty_emptyCurve_tensor (T : Over (Spec (.of k))) : IsEmpty (emptyCurve k ⊗ T).left :=
  ⟨fun x ↦ isEmptyElim (α := (∅ : Scheme.{u})) ((fst (emptyCurve k) T).left x)⟩

/-- Degenerate: `Div⁰` of the empty `k`-scheme, a constant point. -/
noncomputable def divisorFunctorEmpty (k : Type u) [Field k] : DivisorFunctor (emptyCurve k) 0 where
  functor := (Functor.const _).obj PUnit
  equiv T :=
    { toFun := fun _ ↦ ⟨Scheme.Hom.zeroDivisor _,
        Scheme.Hom.RelativeEffectiveCartierDivisor.hasDegree_zeroDivisor _⟩
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ have := Scheme.subsingleton_idealSheafData (X := (emptyCurve k ⊗ T).left)
        Subtype.ext (Subtype.ext (Subsingleton.elim _ _)) }
  comap_equiv {_ T'} _ _ :=
    have := Scheme.subsingleton_idealSheafData (X := (emptyCurve k ⊗ T').left)
    Subsingleton.elim _ _

/-- `L ⊗ N ≅ L' ⊗ N` for `L ≅ L'` (the presheaf tensor product, sheafified).
Catalogue: nt-not-linear-system-as-a-subfunctor-of-the-divisor-functor. -/
noncomputable def Scheme.Modules.tensorObjIsoLeft {X : Scheme.{u}} {L L' : X.Modules}
    (e : L ≅ L') (N : X.Modules) :
    Scheme.Modules.tensorObj L N ≅ Scheme.Modules.tensorObj L' N :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    (tensorIso (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _))
      ((SheafOfModules.forget _).mapIso e) (Iso.refl _))

/-- `𝒪_{C × T} ≅ p^*L ⊗ q^*𝒪_T` for `L ≅ 𝒪_C`.
Catalogue: nt-not-linear-system-as-a-subfunctor-of-the-divisor-functor. -/
noncomputable def unitIsoTensorPullback {T : Over (Spec (.of k))} {L : C.left.Modules}
    (e : L ≅ SheafOfModules.unit _) :
    SheafOfModules.unit (C ⊗ T).left.ringCatSheaf ≅ Scheme.Modules.tensorObj
      ((Scheme.Modules.pullback (fst C T).left).obj L)
      ((Scheme.Modules.pullback (snd C T).left).obj (SheafOfModules.unit _)) :=
  (Scheme.Modules.tensorObjIsoOfIsoUnit _ (Scheme.Modules.pullbackUnitIso _) ≪≫
    (Scheme.Modules.pullback (fst C T).left).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _).symm

/-- A relative divisor of degree `0` has empty fibres, hence is the zero divisor.
Catalogue: nt-def-degree-of-a-relative-divisor. -/
theorem Scheme.Hom.RelativeEffectiveCartierDivisor.eq_top_of_hasDegree_zero {X T : Scheme.{u}}
    {π : X ⟶ T} (D : π.RelativeEffectiveCartierDivisor) (hD : D.HasDegree 0) : D.1 = ⊤ := by
  have hE : IsEmpty D.1.subscheme := by
    refine ⟨fun y ↦ ?_⟩
    set f := D.1.subschemeι ≫ π
    obtain ⟨z, -⟩ : y ∈ Set.range (f.fiberι (f.base y)) := by
      rw [Scheme.Hom.range_fiberι]; exact rfl
    have h := hD (f.base y)
    let := ((Scheme.ΓSpecIso (T.residueField (f.base y))).inv ≫
      (f.fiberToSpecResidueField (f.base y)).appTop).hom.toAlgebra
    have : Nonempty (⊤ : (f.fiber (f.base y)).Opens) := ⟨⟨z, trivial⟩⟩
    have : Subsingleton Γ(f.fiber (f.base y), ⊤) := rank_zero_iff.mp (by exact_mod_cast h)
    exact not_subsingleton Γ(f.fiber (f.base y), ⊤) this
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  ext x
  simp only [TopologicalSpace.Closeds.coe_bot, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx' : x ∈ Set.range D.1.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hx
  obtain ⟨y, -⟩ := hx'
  exact isEmptyElim y

/-- `Div^E_C` depends only on the class of `L(E)`: if every `L(E)` is isomorphic to some `L(E')`
(`E ∼ E'`), then `Div^E_C(T) ⊆ Div^{E'}_C(T)` (so `|E| = |E'|` for `E ∼ E'`; false for `≤`).
Catalogue: nt-not-linear-system-as-a-subfunctor-of-the-divisor-functor. -/
theorem DivisorFunctor.LinearSystem.obj_subset_of_iso {r : ℕ} {F : DivisorFunctor C r}
    {E E' : C.hom.RelativeEffectiveCartierDivisor} (L : F.LinearSystem E) (L' : F.LinearSystem E')
    (h : ∀ LE : E.1.LineBundleWithSection, ∃ LE' : E'.1.LineBundleWithSection,
      Nonempty (LE.L ≅ LE'.L)) (T : Over (Spec (.of k))) :
    L.subfunctor.obj (op T) ⊆ L'.subfunctor.obj (op T) := by
  rw [L.obj_eq, L'.obj_eq]
  rintro x ⟨LD, LE, M, hM, ⟨e⟩⟩
  obtain ⟨LE', ⟨e'⟩⟩ := h LE
  exact ⟨LD, LE', M, hM, ⟨e ≪≫ Scheme.Modules.tensorObjIsoLeft
    ((Scheme.Modules.pullback (fst C T).left).mapIso e') _⟩⟩

/-- For `r = 0` and `L(E) ≅ 𝒪_C` (e.g. `E = 0`), `Div^E_C` is all of `Div⁰_C`: the only divisor of
degree `0` is `0`, and `L(0) = 𝒪 ≅ p^*L(E) ⊗ q^*𝒪_T`.
Catalogue: nt-not-linear-system-as-a-subfunctor-of-the-divisor-functor. -/
theorem DivisorFunctor.LinearSystem.mem_of_iso_unit {F : DivisorFunctor C 0}
    {E : C.hom.RelativeEffectiveCartierDivisor} (LE : E.1.LineBundleWithSection)
    (e : LE.L ≅ SheafOfModules.unit _) {T : Over (Spec (.of k))} (x : F.functor.obj (op T)) :
    ∃ (LD : (F.equiv T x).1.1.LineBundleWithSection) (LE : E.1.LineBundleWithSection)
      (M : T.left.Modules), M.IsInvertible ∧ Nonempty (LD.L ≅ Scheme.Modules.tensorObj
        ((Scheme.Modules.pullback (fst C T).left).obj LE.L)
        ((Scheme.Modules.pullback (snd C T).left).obj M)) :=
  ⟨Scheme.IdealSheafData.lineBundleWithSectionOfEqTop
    (Scheme.Hom.RelativeEffectiveCartierDivisor.eq_top_of_hasDegree_zero _ (F.equiv T x).2), LE,
    _, Scheme.Modules.isInvertible_unit_relativeDivisor _, ⟨unitIsoTensorPullback e⟩⟩

/-- For `r = 0` and `L(E) ≅ 𝒪_C` (e.g. `E = 0`), the subfunctor `Div^E_C` is all of `Div⁰_C`.
Catalogue: nt-not-linear-system-as-a-subfunctor-of-the-divisor-functor. -/
theorem DivisorFunctor.LinearSystem.obj_eq_univ_of_iso_unit {F : DivisorFunctor C 0}
    {E : C.hom.RelativeEffectiveCartierDivisor} (L : F.LinearSystem E)
    (LE : E.1.LineBundleWithSection) (e : LE.L ≅ SheafOfModules.unit _)
    (T : Over (Spec (.of k))) : L.subfunctor.obj (op T) = Set.univ := by
  rw [L.obj_eq]
  exact Set.eq_univ_of_forall fun x ↦ DivisorFunctor.LinearSystem.mem_of_iso_unit LE e x

/-- Over an empty `T` every divisor lies in `Div^E_C(T)` (all `𝒪`-modules on `C × T = ∅` agree).
Catalogue: nt-not-linear-system-as-a-subfunctor-of-the-divisor-functor. -/
theorem DivisorFunctor.LinearSystem.obj_eq_univ_of_isEmpty {r : ℕ} {F : DivisorFunctor C r}
    {E : C.hom.RelativeEffectiveCartierDivisor} (L : F.LinearSystem E)
    (LE : E.1.LineBundleWithSection) (T : Over (Spec (.of k))) [IsEmpty T.left] :
    L.subfunctor.obj (op T) = Set.univ := by
  have : IsEmpty (C ⊗ T).left := ⟨fun x ↦ isEmptyElim ((snd C T).left x)⟩
  have := Scheme.subsingleton_idealSheafData (X := (C ⊗ T).left)
  rw [L.obj_eq]
  exact Set.eq_univ_of_forall fun x ↦
    ⟨Scheme.IdealSheafData.lineBundleWithSectionOfEqTop (Subsingleton.elim _ _), LE, _,
      Scheme.Modules.isInvertible_unit_relativeDivisor _, ⟨Scheme.Modules.isoOfIsEmpty _ _⟩⟩

/-- Degenerate: `Div⁰_C`, the point functor (the only divisor of degree `0` is `0`). -/
noncomputable def divisorFunctorDegreeZero (C : Over (Spec (.of k))) : DivisorFunctor C 0 where
  functor := (Functor.const _).obj PUnit
  equiv _ :=
    { toFun := fun _ ↦ ⟨Scheme.Hom.zeroDivisor _,
        Scheme.Hom.RelativeEffectiveCartierDivisor.hasDegree_zeroDivisor _⟩
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun D ↦ Subtype.ext (Subtype.ext
        (Scheme.Hom.RelativeEffectiveCartierDivisor.eq_top_of_hasDegree_zero D.1 D.2).symm) }
  comap_equiv _ _ := (Scheme.IdealSheafData.comap_top _).symm

/-- Degenerate: the linear system `Div^E_C = Div⁰_C` of an `E` with `L(E) ≅ 𝒪_C`, `r = 0`. -/
noncomputable def linearSystemOfIsoUnit (C : Over (Spec (.of k)))
    {E : C.hom.RelativeEffectiveCartierDivisor} (LE : E.1.LineBundleWithSection)
    (e : LE.L ≅ SheafOfModules.unit _) : (divisorFunctorDegreeZero C).LinearSystem E where
  subfunctor := ⊤
  obj_eq _ := (Set.eq_univ_of_forall fun x ↦
    DivisorFunctor.LinearSystem.mem_of_iso_unit LE e x).symm

/-- Degenerate: the linear system of `E = 0` in `Div⁰_C` (`L(0) = 𝒪_C`): all of `Div⁰_C`. -/
noncomputable def linearSystemZeroDivisor (C : Over (Spec (.of k))) :
    (divisorFunctorDegreeZero C).LinearSystem (Scheme.Hom.zeroDivisor C.hom) :=
  linearSystemOfIsoUnit C (Scheme.IdealSheafData.lineBundleWithSectionOfEqTop rfl) (Iso.refl _)

/-- On an affine scheme, `(𝒪_X, g)` is a line bundle with canonical section of an ideal
sheaf `I` with `I(X) = (g)`, `g` a non-zero-divisor (a principal divisor has `L(D) ≅ 𝒪_X`).
Catalogue: nt-con-line-bundle-and-canonical-section-of-an-effective-divisor. -/
noncomputable def Scheme.IdealSheafData.lineBundleWithSectionOfSpan {X : Scheme.{u}} [IsAffine X]
    {I : X.IdealSheafData} (g : Γ(X, ⊤)) (hI : I.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {g})
    (hg : g ∈ nonZeroDivisors Γ(X, ⊤)) : I.LineBundleWithSection where
  L := SheafOfModules.unit X.ringCatSheaf
  s := g
  locally _ := ⟨⟨⊤, isAffineOpen_top X⟩, trivial, (1 : Γ(X, ⊤)), g, hI, hg, by
      change X.presheaf.map (𝟙 _) g = g * 1
      rw [CategoryTheory.Functor.map_id, mul_one]; rfl, fun V hV ↦ by
      show Function.Bijective fun r : Γ(X, V) ↦
        r * (X.presheaf.map (homOfLE hV).op).hom (1 : Γ(X, ⊤))
      simp only [map_one, mul_one]
      exact Function.bijective_id⟩

/-- The affine line `𝔸¹_ℚ` over `Spec ℚ`. -/
noncomputable abbrev affineLineRat : Over (Spec (.of ℚ)) :=
  Over.mk (affineLineToSpec ℚ)

/-- The origin `[0]` of `𝔸¹_ℚ` (ideal `(X)`), an effective divisor of degree `1`. -/
noncomputable def affineLineRatOrigin : affineLineRat.hom.RelativeEffectiveCartierDivisor :=
  ⟨(affineLineZero ℚ).ker, (Category.comp_id (affineLineToSpec ℚ) ▸
    isRelativeEffectiveCartier_ker_affineLineZero (𝟙 _) :
      (affineLineZero ℚ).ker.IsRelativeEffectiveCartier (affineLineToSpec ℚ))⟩

/-- `L([0]) = (𝒪, X)` on `𝔸¹_ℚ`.
Catalogue: nt-con-line-bundle-and-canonical-section-of-an-effective-divisor. -/
noncomputable def affineLineRatOriginLineBundle : affineLineRatOrigin.1.LineBundleWithSection :=
  have : IsAffine affineLineRat.left := inferInstanceAs (IsAffine (Spec _))
  Scheme.IdealSheafData.lineBundleWithSectionOfSpan _ (affineLineZero_ker_ideal_top ℚ) (by
    show _ ∈ nonZeroDivisors Γ(Spec (.of (Polynomial ℚ)), ⊤)
    rw [← MulEquivClass.map_nonZeroDivisors
      (Scheme.ΓSpecIso (.of (Polynomial ℚ))).commRingCatIsoToRingEquiv.symm]
    exact Submonoid.mem_map_of_mem _ Polynomial.monic_X.mem_nonZeroDivisors)

/-- Degenerate: the linear system of the origin `E = [0]` in `Div⁰` of `𝔸¹_ℚ`, all of `Div⁰`
(`L([0]) ≅ 𝒪`: `Pic 𝔸¹ = 0`, outside Milne's complete `C`; `deg E = 1 ≠ r = 0`). -/
noncomputable def affineLineRatLinearSystemOriginZero :
    (divisorFunctorDegreeZero affineLineRat).LinearSystem affineLineRatOrigin :=
  linearSystemOfIsoUnit _ affineLineRatOriginLineBundle (Iso.refl _)

/-- Degenerate: the linear system `Div^E` of `E = 0` on the empty `k`-scheme. -/
noncomputable def linearSystemEmpty (k : Type u) [Field k] :
    (divisorFunctorEmpty k).LinearSystem (Scheme.Hom.zeroDivisor _) where
  subfunctor := ⊤
  obj_eq T := by
    have := Scheme.subsingleton_idealSheafData (X := (emptyCurve k ⊗ T).left)
    refine (Set.eq_univ_of_forall fun x ↦ ?_).symm
    exact ⟨Scheme.IdealSheafData.lineBundleWithSectionOfEqTop (Subsingleton.elim _ _),
      Scheme.IdealSheafData.lineBundleWithSectionOfEqTop rfl, _,
      Scheme.Modules.isInvertible_unit_relativeDivisor _, ⟨Scheme.Modules.isoOfIsEmpty _ _⟩⟩

/-- Degenerate witness: the linear system of `E = 0` in `Div⁰` of `𝔸¹_ℚ`. -/
noncomputable def linearSystemZeroDivisorRat :
    (divisorFunctorDegreeZero affineLineRat).LinearSystem (Scheme.Hom.zeroDivisor _) :=
  linearSystemZeroDivisor affineLineRat

/-- Degenerate witness: `Div⁰` of the empty `ℚ`-scheme. -/
noncomputable def divisorFunctorEmptyRat : DivisorFunctor (emptyCurve ℚ) 0 :=
  divisorFunctorEmpty ℚ

/-- Degenerate witness: the linear system of `E = 0` in `Div⁰` of the empty `ℚ`-scheme. -/
noncomputable def linearSystemEmptyRat :
    (divisorFunctorEmpty ℚ).LinearSystem (Scheme.Hom.zeroDivisor _) :=
  linearSystemEmpty ℚ

/-- Every fibre of `∅ × T ⟶ T` is empty.
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
theorem isEmpty_fiber_emptyCurve (T : Over (Spec (.of k))) (t : T.left) :
    IsEmpty ((snd (emptyCurve k) T).left.fiber t) :=
  ⟨fun x ↦ isEmptyElim ((snd (emptyCurve k) T).left.fiberι t x)⟩

section Picard

variable [∀ X : Scheme.{u}, EnoughInjectives (SheafOfModules.{u} X.ringCatSheaf)]

/-- `[L] = [L']` in `Pic^r_C(T)` when `L ≅ L' ⊗ q^*M`.
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
theorem CurvePicardClasses.mk_eq {r : ℤ} {T : Over (Spec (.of k))}
    (L L' : {L : (C ⊗ T).left.Modules // L.IsInvertible ∧ ∀ t, L.fiberDegree t = r})
    (M : T.left.Modules) (hM : M.IsInvertible)
    (e : L.1 ≅ Scheme.Modules.tensorObj L'.1 ((Scheme.Modules.pullback (snd C T).left).obj M)) :
    (Quot.mk _ L : CurvePicardClasses C r T) = Quot.mk _ L' :=
  Quot.sound ⟨M, hM, ⟨e⟩⟩

/-- `[L] = [L']` in `Pic^r_C(T)` when `L ≅ L' ⊗ q^*𝒪_T`.
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
theorem CurvePicardClasses.mk_eq_of_unit {r : ℤ} {T : Over (Spec (.of k))}
    (L L' : {L : (C ⊗ T).left.Modules // L.IsInvertible ∧ ∀ t, L.fiberDegree t = r})
    (e : L.1 ≅ Scheme.Modules.tensorObj L'.1
      ((Scheme.Modules.pullback (snd C T).left).obj (SheafOfModules.unit _))) :
    (Quot.mk _ L : CurvePicardClasses C r T) = Quot.mk _ L' :=
  CurvePicardClasses.mk_eq L L' _ (Scheme.Modules.isInvertible_unit_relativeDivisor _) e

/-- `[L] = [L']` in `Pic^r_C(T)` whenever `L ≅ L'` (through `L' ⊗ q^*𝒪_T ≅ L'`).
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
theorem CurvePicardClasses.mk_eq_of_iso {r : ℤ} {T : Over (Spec (.of k))}
    (L L' : {L : (C ⊗ T).left.Modules // L.IsInvertible ∧ ∀ t, L.fiberDegree t = r})
    (e : L.1 ≅ L'.1) : (Quot.mk _ L : CurvePicardClasses C r T) = Quot.mk _ L' :=
  Quot.sound ⟨_, Scheme.Modules.isInvertible_unit_relativeDivisor _,
    ⟨e ≪≫ (Scheme.Modules.tensorObjIsoOfIsoUnit _ (Scheme.Modules.pullbackUnitIso _)).symm⟩⟩

/-- `𝒪_{C × T}` has fibre degree `0` at every `t`.
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
theorem Scheme.Modules.fiberDegree_unit {T : Over (Spec (.of k))} (t : T.left) :
    Scheme.Modules.fiberDegree (C := C) (SheafOfModules.unit (C ⊗ T).left.ringCatSheaf) t = 0 :=
  (Scheme.Modules.degree_congr _ (Scheme.Modules.pullbackUnitIso _)).trans (sub_self _)

/-- `𝒪_{C × T}`, a family of fibre degree `0`.
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
noncomputable def CurvePicardClasses.unitRep (C T : Over (Spec (.of k))) :
    {L : (C ⊗ T).left.Modules // L.IsInvertible ∧ ∀ t, L.fiberDegree t = 0} :=
  ⟨_, Scheme.Modules.isInvertible_unit_relativeDivisor _, Scheme.Modules.fiberDegree_unit⟩

/-- On the empty curve every fibre degree is `0`.
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
theorem Scheme.Modules.fiberDegree_emptyCurve {T : Over (Spec (.of k))}
    (L : (emptyCurve k ⊗ T).left.Modules) (t : T.left) : L.fiberDegree t = 0 := by
  have : IsEmpty (Over.mk ((snd (emptyCurve k) T).left.fiberToSpecResidueField t)).left :=
    isEmpty_fiber_emptyCurve T t
  exact (Scheme.Modules.degree_congr _ (Scheme.Modules.isoOfIsEmpty
    (X := (Over.mk ((snd (emptyCurve k) T).left.fiberToSpecResidueField t)).left) _
    (SheafOfModules.unit _))).trans (sub_self _)

/-- `Pic^r` of the empty curve over a nonempty `T` is empty for `r ≠ 0`.
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
theorem CurvePicardClasses.isEmpty_emptyCurve {r : ℤ} (hr : r ≠ 0) (T : Over (Spec (.of k)))
    [Nonempty T.left] : IsEmpty (CurvePicardClasses (emptyCurve k) r T) :=
  ⟨fun c ↦ by
    obtain ⟨L, -⟩ := Quot.exists_rep c
    exact hr ((L.2.2 (Classical.arbitrary _)).symm.trans
      (Scheme.Modules.fiberDegree_emptyCurve _ _))⟩

/-- `Pic⁰` of the empty curve has at most one element.
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
theorem CurvePicardClasses.subsingleton_emptyCurve (T : Over (Spec (.of k))) :
    Subsingleton (CurvePicardClasses (emptyCurve k) 0 T) :=
  ⟨fun a b ↦ by
    induction a using Quot.ind
    induction b using Quot.ind
    exact CurvePicardClasses.mk_eq_of_iso _ _ (Scheme.Modules.isoOfIsEmpty _ _)⟩

/-- Every point of `P⁰_C(T)` is represented by a family of fibre degree `0`.
Catalogue: nt-def-the-functor-p-0-c-of-families-of-degree-zero-invertible-shea. -/
theorem DegreeZeroPicardFunctor.exists_rep (P : DegreeZeroPicardFunctor C)
    {T : Over (Spec (.of k))} (x : P.functor.obj (op T)) :
    ∃ L : (C ⊗ T).left.Modules, L.IsInvertible ∧ (∀ t, L.fiberDegree t = 0) ∧
      ∃ h, P.equiv T x = Quot.mk _ ⟨L, h⟩ := by
  obtain ⟨L, hL⟩ := Quot.exists_rep (P.equiv T x)
  exact ⟨L.1, L.2.1, L.2.2, L.2, hL.symm⟩

/-- Pullback in `P⁰_C` sends `0` to `0`.
Catalogue: nt-def-the-functor-p-0-c-of-families-of-degree-zero-invertible-shea. -/
theorem DegreeZeroPicardFunctor.map_zero (P : DegreeZeroPicardFunctor C)
    {T T' : Over (Spec (.of k))} (g : T' ⟶ T) : P.functor.map g.op 0 = 0 := by
  have h := P.map_add g 0 0
  simp only [add_zero, left_eq_add] at h
  exact h

/-- The zero of `P⁰_C(T)` is the class `[𝒪_{C × T}]` of the trivial family.
Catalogue: nt-def-the-functor-p-0-c-of-families-of-degree-zero-invertible-shea. -/
theorem DegreeZeroPicardFunctor.equiv_zero (P : DegreeZeroPicardFunctor C)
    (T : Over (Spec (.of k))) : P.equiv T 0 = Quot.mk _ (CurvePicardClasses.unitRep C T) := by
  obtain ⟨L, hL⟩ := Quot.exists_rep (P.equiv T 0)
  obtain ⟨L'', h1, ⟨e⟩⟩ := P.equiv_add T 0 ((P.equiv T).symm
    (Quot.mk _ (CurvePicardClasses.unitRep C T))) L (CurvePicardClasses.unitRep C T) hL.symm
    (Equiv.apply_symm_apply _ _)
  rw [zero_add] at h1
  rw [← hL, (Equiv.apply_symm_apply (P.equiv T) _).symm.trans h1]
  exact (CurvePicardClasses.mk_eq_of_iso _ _
    (e ≪≫ Scheme.Modules.tensorObjIsoOfIsoUnit _ (Iso.refl _))).symm

/-- The law `D ↦ [L(D)]` pins `Div^r_C ⟶ Pic^r_C` down: when every divisor has a line bundle
with canonical section, any two transformations agree (`[L] = [L']` for `L ≅ L(D) ≅ L'`).
Catalogue: nt-con-natural-transformation-from-the-divisor-functor-to-the-picar. -/
theorem DivisorFunctor.ToPicard.app_eq {r : ℕ} {F : DivisorFunctor C r}
    {P : CurvePicardFunctor C r} (f g : F.ToPicard P)
    (hLD : ∀ (T : Over (Spec (.of k))) (x : F.functor.obj (op T)),
      Nonempty ((F.equiv T x).1.1.LineBundleWithSection)) : f.app = g.app := by
  ext ⟨T⟩ x
  obtain ⟨LD⟩ := hLD T x
  obtain ⟨L, h1, ⟨e⟩⟩ := f.app_equiv T x LD
  obtain ⟨L', h2, ⟨e'⟩⟩ := g.app_equiv T x LD
  apply (P.equiv T).injective
  refine h1.trans (Eq.trans ?_ h2.symm)
  exact CurvePicardClasses.mk_eq_of_iso _ _ (e ≪≫ e'.symm)

/-- For `r = 0`, `Div⁰_C ⟶ Pic⁰_C` sends the zero divisor to `[𝒪_{C × T}]` (through the line
bundle with section `(𝒪, 1)` of `I = ⊤`).
Catalogue: nt-con-natural-transformation-from-the-divisor-functor-to-the-picar. -/
theorem DivisorFunctor.ToPicard.app_eq_unit {F : DivisorFunctor C 0}
    {P : CurvePicardFunctor C 0} (f : F.ToPicard P) {T : Over (Spec (.of k))}
    (x : F.functor.obj (op T)) (hx : (F.equiv T x).1.1 = ⊤) :
    P.equiv T (f.app.app (op T) x) = Quot.mk _ (CurvePicardClasses.unitRep C T) := by
  obtain ⟨L, h1, ⟨e⟩⟩ :=
    f.app_equiv T x (Scheme.IdealSheafData.lineBundleWithSectionOfEqTop hx)
  rw [h1]
  exact CurvePicardClasses.mk_eq_of_iso _ _ e

/-- Degenerate: `Pic⁰` of the empty `k`-scheme, a constant point. -/
noncomputable def curvePicardFunctorEmpty (k : Type u) [Field k] :
    CurvePicardFunctor (emptyCurve k) 0 where
  functor := (Functor.const _).obj PUnit
  equiv T :=
    { toFun := fun _ ↦ Quot.mk _ (CurvePicardClasses.unitRep _ T)
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ (CurvePicardClasses.subsingleton_emptyCurve T).elim _ _ }
  map_mk {_ T'} _ _ := ⟨CurvePicardClasses.unitRep _ T',
    (CurvePicardClasses.subsingleton_emptyCurve T').elim _ _,
    ⟨Scheme.Modules.isoOfIsEmpty _ _⟩⟩

/-- Degenerate: `P⁰` of the empty `k`-scheme, the trivial group. -/
noncomputable def degreeZeroPicardFunctorEmpty (k : Type u) [Field k] :
    DegreeZeroPicardFunctor (emptyCurve k) :=
  @DegreeZeroPicardFunctor.mk _ _ _ _ (curvePicardFunctorEmpty k)
    (fun _ ↦ inferInstanceAs (AddCommGroup PUnit)) (fun _ _ _ ↦ rfl)
    fun T _ _ _ _ _ _ ↦ ⟨CurvePicardClasses.unitRep _ T,
      (CurvePicardClasses.subsingleton_emptyCurve T).elim _ _,
      ⟨Scheme.Modules.isoOfIsEmpty _ _⟩⟩

/-- Degenerate: `Div⁰ ⟶ Pic⁰` of the empty `k`-scheme, the identity of the point. -/
noncomputable def toPicardEmpty (k : Type u) [Field k] :
    (divisorFunctorEmpty k).ToPicard (curvePicardFunctorEmpty k) where
  app := 𝟙 _
  app_equiv T _ _ := ⟨CurvePicardClasses.unitRep _ T,
    (CurvePicardClasses.subsingleton_emptyCurve T).elim _ _,
    ⟨Scheme.Modules.isoOfIsEmpty _ _⟩⟩

end Picard

/-- Presheaves of modules on the opens of a scheme have exact filtered colimits. -/
instance Scheme.hasExactColimitsOfShape_presheafOfModules (X : Scheme.{u}) (K : Type u)
    [SmallCategory K] [IsFiltered K] :
    HasExactColimitsOfShape K (_root_.PresheafOfModules.{u} X.ringCatSheaf.obj) :=
  HasExactColimitsOfShape.domain_of_functor K (_root_.PresheafOfModules.toPresheaf _)

/-- Sheaves of modules on a scheme satisfy AB5 (sheafification is left exact). -/
instance Scheme.ab5OfSize_sheafOfModules (X : Scheme.{u}) :
    AB5OfSize.{u, u} (SheafOfModules.{u} X.ringCatSheaf) where
  ofShape K _ _ :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).hasExactColimitsOfShape K

/-- The sheafified free modules on the representables separate sheaves of modules. -/
theorem _root_.SheafOfModules.isSeparating_sheafification_free {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    ObjectProperty.IsSeparating (.ofObj fun U : C ↦ (_root_.PresheafOfModules.sheafification
      (𝟙 R.obj)).obj ((_root_.PresheafOfModules.free _).obj (yoneda.obj U))) := by
  intro M N f g hfg
  refine (SheafOfModules.forget _).map_injective
    (_root_.PresheafOfModules.freeYoneda.isSeparating _ _ _ ?_)
  rintro _ ⟨U⟩ a
  obtain ⟨b, rfl⟩ :=
    ((_root_.PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _).surjective a
  have h1 := (_root_.PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_naturality_right
    b f
  have h2 := (_root_.PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_naturality_right
    b g
  rw [hfg _ (ObjectProperty.ofObj_apply _ U) b] at h1
  exact h1.symm.trans h2

/-- Sheaves of modules on a scheme have a separator. -/
instance Scheme.hasSeparator_sheafOfModules (X : Scheme.{u}) :
    HasSeparator (SheafOfModules.{u} X.ringCatSheaf) :=
  ⟨_, (SheafOfModules.isSeparating_sheafification_free _).isSeparator_coproduct⟩

/-- Sheaves of modules on a scheme form a Grothendieck abelian category. -/
instance Scheme.isGrothendieckAbelian_sheafOfModules (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} X.ringCatSheaf) where

/-- The binder of `CurvePicardFunctor`, `DegreeZeroPicardFunctor` and `DivisorFunctor.ToPicard`
holds: sheaves of modules on every scheme have enough injectives. -/
instance Scheme.enoughInjectives_sheafOfModules (X : Scheme.{u}) :
    EnoughInjectives (SheafOfModules.{u} X.ringCatSheaf) :=
  inferInstance

/-- Degenerate witness: `Pic⁰` of the empty `ℚ`-scheme. -/
noncomputable def curvePicardFunctorEmptyRat : CurvePicardFunctor (emptyCurve ℚ) 0 :=
  curvePicardFunctorEmpty ℚ

/-- Degenerate witness: `P⁰` of the empty `ℚ`-scheme. -/
noncomputable def degreeZeroPicardFunctorEmptyRat : DegreeZeroPicardFunctor (emptyCurve ℚ) :=
  degreeZeroPicardFunctorEmpty ℚ

/-- Degenerate witness: `Div⁰ ⟶ Pic⁰` of the empty `ℚ`-scheme. -/
noncomputable def toPicardEmptyRat :
    (divisorFunctorEmpty ℚ).ToPicard (curvePicardFunctorEmpty ℚ) :=
  toPicardEmpty ℚ

end AlgebraicGeometry

