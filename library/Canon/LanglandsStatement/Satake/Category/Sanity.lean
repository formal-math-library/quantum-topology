import Canon.ClassicalLanglands.DModule.Dimension.Sanity
import Canon.ClassicalLanglands.DModule.Holonomic.Sanity
import Canon.ClassicalLanglands.DModule.InvariantAlong.Sanity
import Canon.LanglandsStatement.Satake.Category
import Canon.LanglandsStatement.Satake.SchubertVariety.Sanity
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.LanglandsTheory.LoopPosition.Spreading
import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.LanglandsStatement.AmbientLevelZero
import Canon.Lemmas.LanglandsStatement.GLTwoSchubertBoundary
import Canon.Lemmas.LanglandsStatement.PointInfinitePower
import Canon.Lemmas.LanglandsStatement.PointInvariance
import Canon.Lemmas.LanglandsStatement.Satake.Abelian
import Canon.Lemmas.LanglandsStatement.Satake.BoundedPoints
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInvariant
import Canon.Lemmas.LanglandsStatement.Satake.JetActionPoints
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Canon.Lemmas.LanglandsStatement.Satake.SimpleObjects
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts
import Canon.Lemmas.LanglandsStatement.TrivialGroup
import Canon.Lemmas.SatakeTheory.CohomologyNotions.StableColimit
import Canon.Lemmas.SatakeTheory.CompactDeRham.LevelPoints
import Canon.Lemmas.SatakeTheory.ModuleNotions.EquivariantModule
import Canon.Lemmas.SatakeTheory.ModuleNotions.TranslationInvariant
import Canon.Lemmas.SatakeTheory.Unique.BigModules.Holonomic
import Canon.Lemmas.SatakeCategory.IntermediateExistenceImmersion
import Canon.Lemmas.SatakeCategory.IntermediateUniqueness

/-!
# Tests of the Satake category at a level

At level zero the ambient is the base point of the affine Grassmannian and `O` on it, the unit of
convolution, is an object for every group.  For the trivial group realised by the trivial line the
ambient of level one has more than the one point of the affine Grassmannian, and `O` on all of it
is no object, nor is the delta module at a point of a Schubert variety of `GL₂` moved by the jets,
nor a countable power of `O` on the point.
Zero modules are objects, membership is invariant under isomorphism, and the category is full in
the D-modules.

For a connected reductive group the jets of each order form a connected group scheme, so
equivariance is a property: the category is that of modules with an equivariant structure, which has
a unit and a cocycle condition, and of maps that commute with the structures.  The part of level `N`
of the affine Grassmannian is a union of finitely many Schubert varieties: the objects are the
equivariant holonomic modules on it, whatever the Borel subgroup and the torus, and coherent modules
give the same.  The order of the jets plays no role: equivariance is that for the arc group.  The
simple objects are the `IC_m` of the level, and all simple constituents of objects are of this kind.
The category is abelian, its objects have finite length, and direct image embeds it fully faithfully
in that of the next level, onto the objects that live on the ambient of the level, and in the whole
Satake category, the colimit, onto the objects that live at the level.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry TopologicalSpace
  Opposite

namespace LanglandsStatement.Satake.CategoryTests

attribute [local instance] sectionsAlgebra

instance {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) :
    Nonempty (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  ⟨structureModule X⟩

section Point

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsIso X.hom]

theorem subsingleton_of_isIso : Subsingleton X.left := by
  have : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact (Scheme.homeoOfIso (asIso X.hom)).injective.subsingleton

theorem eq_bot_or_top_of_isIso (U : X.left.Opens) : U = ⊥ ∨ U = ⊤ := by
  have := subsingleton_of_isIso X
  by_cases h : U = ⊥
  · exact Or.inl h
  · obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty U).1 h
    exact Or.inr (Opens.ext (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx))

theorem algebraMap_surjective_of_isIso (U : X.left.Opens) :
    Function.Surjective (algebraMap k Γ(X.left, U)) := by
  rcases eq_bot_or_top_of_isIso X U with rfl | rfl
  · exact fun a => ⟨0, Subsingleton.elim _ _⟩
  · have : IsIso (X.hom.appLE ⊤ ⊤ le_top) := HolonomicTests.isIso_appLE_top _ _
    exact (ConcreteCategory.bijective_of_isIso (C := CommRingCat)
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ ⊤ le_top)).surjective

theorem isHolonomic_of_isIso : IsHolonomicDModule (structureModule X) := by
  have : SmoothOfRelativeDimension 0 X.hom := inferInstance
  refine (HolonomicTests.isHolonomic_structureModule_iff X).2 fun n => ?_
  rcases n with _ | n
  · refine Or.inr ?_
    rw [DimensionTests.dimensionLocus_eq_top 0]
    refine (IsHomeomorph.topologicalKrullDim_eq _
      ((Homeomorph.Set.univ X.left).trans (Scheme.homeoOfIso (asIso X.hom))).isHomeomorph).trans ?_
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k).trans
      (ringKrullDim_eq_zero_of_isField (Field.toIsField k))
  · exact Or.inl (DimensionTests.dimensionLocus_eq_bot (n := 0) n.succ_ne_zero)

end Point

theorem bijective_algebraMap_jetAlgebra_zero (k H : Type u) [CommRing k] [CommRing H]
    [Algebra k H] : Function.Bijective (algebraMap k (JetAlgebra k H 0)) := by
  have h : Ideal.span (jetRelations k H 0) = ⊥ :=
    Ideal.span_eq_bot.2 fun p ⟨n, hn, _⟩ => absurd hn n.not_lt_zero
  constructor
  · intro a b hab
    have hab' := Ideal.Quotient.eq.1
      (show Ideal.Quotient.mk (Ideal.span (jetRelations k H 0)) (MvPolynomial.C a) =
        Ideal.Quotient.mk _ (MvPolynomial.C b) from hab)
    rw [h, Ideal.mem_bot, sub_eq_zero] at hab'
    exact MvPolynomial.C_injective _ _ hab'
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (H × Fin 0) p
    exact ⟨c, rfl⟩

/-- For every group `O` on the ambient of level zero, the point `Gr^0`, is in the category. -/
theorem structureModule_mem_zero {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) :
    ρ.IsSatakeModule P 0 (structureModule (ρ.latticeAmbient 0 k)) := by
  have := ρ.isIso_latticeAmbient_zero_hom k
  refine ⟨isHolonomic_of_isIso _, ⟨{0}, fun V hV => ?_⟩, ?_⟩
  · have := subsingleton_of_isIso (ρ.latticeAmbient 0 k)
    refine (HolonomicTests.isZeroOn_structureModule_iff _ V).2 ?_
    by_contra hne
    obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty V).1 hne
    refine Set.disjoint_left.1 hV hx (Set.mem_iUnion₂.2 ⟨0, Finset.mem_singleton_self _, ?_⟩)
    convert SchubertVarietyTests.base_mem ρ P 0 using 1
  · have e : ρ.ambientAction 0 = ρ.ambientProjection 0 (JetAlgebra k H (2 * 0)) :=
      (ρ.isTerminalAmbientZero k).hom_ext _ _
    rw [e]
    have hb := bijective_algebraMap_jetAlgebra_zero k H
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * 0))))) := by
      have : IsIso (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * 0)))) :=
        (ConcreteCategory.isIso_iff_bijective _).2 hb
      infer_instance
    let : Field (JetAlgebra k H (2 * 0)) :=
      IsField.toField ((RingEquiv.ofBijective _ hb).toMulEquiv.symm.isField (Field.toIsField k))
    have := ρ.smooth_latticeAmbient 0 (JetAlgebra k H (2 * 0))
    have : Smooth ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H
        (2 * 0)))))).obj (ρ.latticeAmbient 0 (JetAlgebra k H (2 * 0)))).hom := by
      simp only [Over.map_obj_hom]
      infer_instance
    exact InvariantAlongTests.isInvariantAlong_of_constants _ _
      (algebraMap_surjective_of_isIso (ρ.latticeAmbient 0 k))

/-- For the trivial group realised by the empty family, `O` on the point is in the category. -/
theorem structureModule_mem (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    (TrivialGroup.emptyRealisation k).IsSatakeModule (TrivialGroup.borelTorus k) 0
      (structureModule ((TrivialGroup.emptyRealisation k).latticeAmbient 0 k)) :=
  structureModule_mem_zero _ _

/-- `O` on the whole ambient of level one is not in the category. -/
theorem structureModule_not_mem (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ¬ (TrivialGroup.realisation k).IsSatakeModule (TrivialGroup.borelTorus k) 1
      (structureModule ((TrivialGroup.realisation k).latticeAmbient 1 k)) := by
  rintro ⟨-, ⟨S, hS⟩, -⟩
  obtain ⟨V, hV, hd⟩ := TrivialGroup.exists_open_disjoint k S
  exact hV ((HolonomicTests.isZeroOn_structureModule_iff _ V).1 (hS V hd))

/-- A countable power of `O` on the point, equivariant but not of finite type, is not in the
category. -/
theorem pi_structureModule_not_mem (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ¬ (TrivialGroup.emptyRealisation k).IsSatakeModule (TrivialGroup.borelTorus k) 0
      (∏ᶜ fun _ : ULift.{u} ℕ =>
        structureModule ((TrivialGroup.emptyRealisation k).latticeAmbient 0 k)) := by
  have := (TrivialGroup.emptyRealisation k).isIso_latticeAmbient_zero_hom k
  exact fun h => not_isCoherentDModule_pi_structureModule _ h.1.1

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) {N : ℕ}

/-- Objects are coherent. -/
theorem isCoherent (M : ρ.SatakeModule P N) : IsCoherentDModule M.dModule :=
  M.property.1.1

/-- Objects have finite length. -/
theorem hasFiniteLength (M : ρ.SatakeModule P N) : HasFiniteLengthDModule M.dModule := by
  have := ρ.smooth_latticeAmbient N k
  have := ρ.isProper_latticeAmbient N k
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  exact M.property.1.hasFiniteLengthDModule

/-- Objects are invariant in either order of action and projection. -/
theorem isInvariantAlong_symm (M : ρ.SatakeModule P N) :
    IsInvariantAlong (ρ.ambientProjection N (JetAlgebra k H (2 * N))) (ρ.ambientAction N)
      M.dModule :=
  (InvariantAlongTests.isInvariantAlong_comm _ _ _ _).1 M.property.2.2

/-- A D-module living on one Schubert variety, holonomic and invariant, is an object. -/
theorem mem_of_one_variety
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : IsHolonomicDModule M) (l : X →+ ℤ)
    (hl : ∀ V : (ρ.latticeAmbient N k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient N k).left) (ρ.schubertVariety P N l) → IsZeroOn M V)
    (he : IsInvariantAlong (ρ.ambientAction N)
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M) :
    ρ.IsSatakeModule P N M :=
  ⟨hM, ⟨{l}, fun V hV => hl V (hV.mono_right (Set.subset_biUnion_of_mem
    (Finset.mem_singleton_self l)))⟩, he⟩

omit [IsAlgClosed k] [CharZero k] in
theorem subsingleton_sections {Z : Over (Spec (CommRingCat.of k))}
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hM : IsZero M) (U : Z.left.Opens) :
    Subsingleton (DSections M U) :=
  ⟨fun a b => sub_eq_zero.1
    (congrArg (fun g : M ⟶ M => g.val.app (op U) (a - b)) (hM.eq_of_src (𝟙 M) 0))⟩

/-- The map to a module from a zero module over a map of schemes. -/
def mapOfIsZero {Y Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (_hM : IsZero M)
    (N : SheafOfModules.{u} (differentialOperatorSheaf Z)) : DModuleMap a M N where
  app _ := 0
  app_restrict _ _ := (map_zero _).symm
  app_smul U c _ := (smul_zero (A := N.val.obj (op (a.left ⁻¹ᵁ U)))
    (mulOn Z (a.left ⁻¹ᵁ U) ((a.left.app U).hom c))).symm
  app_derivative U m r f n _ := fun U' h v _ => by
    have h0 : restrictDSection N h (0 : DSections N (a.left ⁻¹ᵁ U)) = 0 := map_zero _
    have hz : ∀ w : differentialOperatorsOn Z U', operatorSMul N w 0 = 0 := fun w =>
      smul_zero (A := N.val.obj (op U')) w
    refine ((congrArg (operatorSMul N v) h0).trans (hz v)).trans ?_
    exact (Finset.sum_eq_zero fun i _ => (congrArg _ h0).trans (hz _)).symm

omit [IsAlgClosed k] [CharZero k] in
/-- A zero module is invariant along any two maps. -/
theorem isInvariantAlong_of_isZero {Y Z : Over (Spec (CommRingCat.of k))} (a p : Z ⟶ Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : IsZero M) :
    IsInvariantAlong a p M := by
  obtain ⟨N, hN⟩ : ∃ N : SheafOfModules.{u} (differentialOperatorSheaf Z), IsZero N :=
    HasZeroObject.zero
  refine ⟨N, mapOfIsZero a hM N, mapOfIsZero p hM N, ?_, ?_⟩ <;>
  · intro N' φ
    refine ⟨0, fun U m => ?_, fun g _ => hN.eq_of_src _ _⟩
    have := subsingleton_sections hM U
    rw [Subsingleton.elim (α := DSections M U) m 0, map_zero, map_zero, map_zero]

/-- A zero module is an object at every level. -/
theorem isSatakeModule_of_isZero (N : ℕ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))} (hM : IsZero M)
    [Smooth (ρ.latticeAmbient N k).hom] :
    ρ.IsSatakeModule P N M :=
  ⟨isHolonomicDModule_of_isZero hM, ⟨∅, fun _ _ W _ => subsingleton_sections hM W⟩,
    isInvariantAlong_of_isZero _ _ hM⟩

/-- A map over a map of schemes after a map of D-modules on its target. -/
def precomposeHom {Y Z : Over (Spec (CommRingCat.of k))} {a : Z ⟶ Y}
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} (f : M' ⟶ M) (φ : DModuleMap a M N) :
    DModuleMap a M' N where
  app U := (φ.app U).comp ((DModuleMap.ofHom f).app U)
  app_restrict h m := (congrArg (φ.app _) ((DModuleMap.ofHom f).app_restrict h m)).trans
    (φ.app_restrict h _)
  app_smul U c m := (congrArg (φ.app _) ((DModuleMap.ofHom f).app_smul U c m)).trans
    (φ.app_smul U c _)
  app_derivative U m _ c n h :=
    φ.app_derivative U _ c _ ((DModuleMap.ofHom f).app_derivative U m c n h)

omit [IsAlgClosed k] [CharZero k] in
theorem isUniversal_precomposeHom {Y Z : Over (Spec (CommRingCat.of k))} {a : Z ⟶ Y}
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} (e : M ≅ M') {φ : DModuleMap a M N}
    (h : φ.IsUniversal) : (precomposeHom e.inv φ).IsUniversal := by
  intro N' φ'
  obtain ⟨g, hg, hu⟩ := h N' (precomposeHom e.hom φ')
  have e1 : ∀ (U : Y.left.Opens) (m : DSections M' U),
      (e.hom.val.app (op U)).hom ((e.inv.val.app (op U)).hom m) = m := fun U m =>
    congrArg (fun q : M' ⟶ M' => (q.val.app (op U)).hom m) e.inv_hom_id
  have e2 : ∀ (U : Y.left.Opens) (m : DSections M U),
      (e.inv.val.app (op U)).hom ((e.hom.val.app (op U)).hom m) = m := fun U m =>
    congrArg (fun q : M ⟶ M => (q.val.app (op U)).hom m) e.hom_inv_id
  refine ⟨g, fun U m => ?_, fun g' hg' => hu g' fun U m => ?_⟩
  · exact (hg U _).trans (congrArg (φ'.app U) (e1 U m))
  · exact (congrArg (fun t => (g'.val.app _).hom (φ.app U t)) (e2 U m).symm).trans (hg' U _)

/-- Being an object at a level does not depend on the isomorphism class. -/
theorem isSatakeModule_of_iso (N : ℕ) [Smooth (ρ.latticeAmbient N k).hom]
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))} (e : M ≅ M')
    (h : ρ.IsSatakeModule P N M) : ρ.IsSatakeModule P N M' := by
  obtain ⟨hM, ⟨S, hS⟩, L, φ, ψ, hφ, hψ⟩ := h
  refine ⟨(IsHolonomicDModule (X := ρ.latticeAmbient N k)).prop_of_iso e hM,
    ⟨S, fun V hV W hW => ?_⟩, L, _, _, isUniversal_precomposeHom e hφ,
    isUniversal_precomposeHom e hψ⟩
  have hs := hS V hV W hW
  exact ⟨fun x y => by
    have hi : Function.LeftInverse (fun z : DSections M W => (e.hom.val.app (op W)).hom z)
        (fun z : DSections M' W => (e.inv.val.app (op W)).hom z) := fun z =>
      congrArg (fun q : M' ⟶ M' => (q.val.app (op W)).hom z) e.inv_hom_id
    exact hi.injective (hs.elim _ _)⟩

/-- The category is full in the D-modules. -/
theorem forget_full : ((ρ.IsSatakeModule P N).ι).Full :=
  inferInstance

section GLTwo

open HopfAlgebra HopfAlgebra.GLTwoBorelTorus GLTwoSchubert

variable (k : Type) [Field k] [IsAlgClosed k]

theorem isBounded_one_cochar : (standard k).IsBounded 1 ((glTwo k).loopPoint cochar) := by
  exact ((standard k).exists_jetTranslation_of_mem_schubertPoints 1 (glTwo k) (y :=
    (standard k).loopClosedPoint 1 (line k k 1)) (l := cochar)
    ⟨line k k 1, ⟨isBounded_line k 1, line_mem_arcOrbit k one_ne_zero⟩, rfl⟩).1

/-- The points of `diag(t, t⁻¹)` and of `[[1, t⁻¹], [0, 1]]` differ. -/
theorem loopClosedPoint_cochar_ne_line :
    (standard k).loopClosedPoint 1 ((glTwo k).loopPoint cochar) ≠
      (standard k).loopClosedPoint 1 (line k k 1) := by
  intro h
  let π := ((Pi.π (fun j : Fin (standard k).count => latticeFactor k ((standard k).Slots j 1))
    (0 : Fin 1))).left
  let W := (standard k).window 1 ((glTwo k).loopPoint cochar) (0 : Fin 1)
  obtain ⟨M, J, hJ, hM⟩ := Grassmannian.exists_frame W
  have hd := (standard k).finrank_window_lt 1 ((glTwo k).loopPoint cochar) (0 : Fin 1)
  let ι : ∀ d : Fin (Fintype.card Slot + 1), Grassmannian.scheme k Slot d ⟶
    (latticeFactor k Slot).left := latticeFactorι k Slot
  have p1 : ((standard k).loopPoint 1 ((glTwo k).loopPoint cochar)).left ≫ π =
      Grassmannian.chartPoint (k := k) M J hJ ≫ ι ⟨_, hd⟩ :=
    (over_pi_lift_left _ (0 : Fin 1)).trans (subspacePoint_left k W hd M J hJ hM hd)
  have p2 : ((standard k).loopPoint 1 (line k k 1)).left ≫ π =
      Grassmannian.chartPoint (k := k) (frame (1 : k)) minor (isUnit_minor _) ≫
        ι ⟨2, two_lt⟩ :=
    (over_pi_lift_left _ (0 : Fin 1)).trans
      (subspacePoint_left k _ _ _ minor (isUnit_minor _) (span_frame k 1) two_lt)
  have e1 : π.base ((standard k).loopClosedPoint 1 ((glTwo k).loopPoint cochar)) =
      ι ⟨_, hd⟩ ((Grassmannian.chartPoint (k := k) M J hJ).base (IsLocalRing.closedPoint k)) :=
    congrArg (fun f : Spec (CommRingCat.of k) ⟶ (latticeFactor k Slot).left =>
      f.base (IsLocalRing.closedPoint k)) p1
  have e2 : π.base ((standard k).loopClosedPoint 1 (line k k 1)) =
      ι ⟨2, two_lt⟩ ((Grassmannian.chartPoint (k := k) (frame (1 : k)) minor
        (isUnit_minor _)).base (IsLocalRing.closedPoint k)) :=
    congrArg (fun f : Spec (CommRingCat.of k) ⟶ (latticeFactor k Slot).left =>
      f.base (IsLocalRing.closedPoint k)) p2
  rw [h, e2] at e1
  have hd2 := latticeFactorι_eq k Slot e1
  have key : ∀ (d : ℕ) (hd : d < Fintype.card Slot + 1) (M : Matrix (Fin d) Slot k)
      (J : Fin d → Slot) (hJ : IsUnit (M.submatrix id J).det),
      (∀ a, M a (slot 0 1) = 0) → 2 = d →
      ι ⟨2, two_lt⟩ ((Grassmannian.chartPoint (k := k) (frame (1 : k)) minor
        (isUnit_minor _)).base (IsLocalRing.closedPoint k)) ≠
      ι ⟨d, hd⟩ ((Grassmannian.chartPoint (k := k) M J hJ).base (IsLocalRing.closedPoint k)) := by
    rintro d hd M J hJ hM rfl he
    have he' := (ι ⟨2, two_lt⟩).isOpenEmbedding.injective he
    have hmem : IsLocalRing.closedPoint k ∈ Grassmannian.chartPoint (k := k) (frame (1 : k)) minor
        (isUnit_minor _) ⁻¹ᵁ Proj.basicOpen (Grassmannian.grading k Slot 2)
          (Grassmannian.coordinate minor) := by
      rw [Grassmannian.chartPoint_preimage_basicOpen]
      exact fun h0 => (IsLocalRing.maximalIdeal.isMaximal k).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h0 (isUnit_minor 1))
    have hmem' : IsLocalRing.closedPoint k ∈ Grassmannian.chartPoint (k := k) M J hJ ⁻¹ᵁ
        Proj.basicOpen (Grassmannian.grading k Slot 2) (Grassmannian.coordinate minor) := by
      change (Grassmannian.chartPoint (k := k) M J hJ).base (IsLocalRing.closedPoint k) ∈
        (Proj.basicOpen (Grassmannian.grading k Slot 2) (Grassmannian.coordinate minor) :
          (Grassmannian.scheme k Slot 2).Opens)
      rw [← he']
      exact hmem
    rw [Grassmannian.chartPoint_preimage_basicOpen] at hmem'
    refine hmem' ?_
    rw [Matrix.det_fin_two]
    simp [minor, hM]
  refine key _ hd M J hJ (fun a => ?_) (congrArg Fin.val hd2) e1
  exact SchubertVarietyTests.window_one_cochar k (hM ▸ Submodule.subset_span ⟨a, rfl⟩ : M a ∈ W)

variable [CharZero k]

/-- A holonomic module on a Schubert variety of `GL₂` which is not equivariant is no object: the
delta module at the point of `diag(t, t⁻¹)`. -/
theorem exists_holonomic_not_mem :
    ∃ M : SheafOfModules.{0} (differentialOperatorSheaf ((standard k).latticeAmbient 1 k)),
      IsHolonomicDModule M ∧
      (∀ V : ((standard k).latticeAmbient 1 k).left.Opens,
        Disjoint (V : Set ((standard k).latticeAmbient 1 k).left)
          ((standard k).schubertVariety (glTwo k) 1 cochar) → IsZeroOn M V) ∧
      ¬ (standard k).IsSatakeModule (glTwo k) 1 M := by
  let A := (standard k).latticeAmbient 1 k
  let g := (glTwo k).loopPoint cochar
  let x := (standard k).loopClosedPoint 1 g
  have := (standard k).smooth_latticeAmbient 1 k
  have := (standard k).isProper_latticeAmbient 1 k
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  let f := (standard k).loopPoint 1 g
  have hid : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (CommRingCat.of k)) := by
    rw [Algebra.algebraMap_self]; exact Spec.map_id _
  have : Smooth (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))).hom := by
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k)))
    rw [hid]; infer_instance
  have : IsClosedImmersion (f.left ≫ A.hom) := by
    rw [Over.w f]
    change IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap k k)))
    rw [hid]; infer_instance
  have : IsClosedImmersion f.left := IsClosedImmersion.of_comp _ A.hom
  have hr : Set.range f.left = {x} :=
    Set.ext fun z => ⟨fun ⟨y, hy⟩ => by
      rw [← hy, Subsingleton.elim (α := PrimeSpectrum k) y (IsLocalRing.closedPoint k)]; rfl,
      fun hz => ⟨IsLocalRing.closedPoint k, hz.symm⟩⟩
  obtain ⟨M, hM⟩ := exists_isIntermediateExtensionOfStructure_of_isImmersion f
  rw [hr] at hM
  have hx : IsClosed ({x} : Set A.left) := (standard k).isClosed_loopClosedPoint g
  have hxV : x ∈ (standard k).schubertVariety (glTwo k) 1 cochar :=
    subset_closure ⟨g, ⟨isBounded_one_cochar k, 1, by simp [g]⟩, rfl⟩
  refine ⟨M, hM.1, fun V hV => fun W hW => hM.2.1 W fun z hz => ?_, fun hS => ?_⟩
  · change z ∈ (closure {x})ᶜ
    rw [hx.closure_eq, Set.mem_compl_singleton_iff]
    rintro rfl
    exact Set.disjoint_left.1 hV (hW hz) hxV
  obtain ⟨-, φ, hφ⟩ := (standard k).exists_jetTranslation_of_mem_schubertPoints 1 (glTwo k)
    (l := cochar) (y := (standard k).loopClosedPoint 1 (line k k 1))
    ⟨line k k 1, ⟨isBounded_line k 1, line_mem_arcOrbit k one_ne_zero⟩, rfl⟩
  obtain ⟨i⟩ := (standard k).nonempty_iso_transport_jetTranslation 1 φ hS.2.2 hM.1.1.1
  let y := (standard k).loopClosedPoint 1 (line k k 1)
  have hy : IsClosed ({y} : Set A.left) := (standard k).isClosed_loopClosedPoint _
  refine loopClosedPoint_cochar_ne_line k (hM.subset_of_isZeroOn hx.isLocallyClosed
    isIrreducible_singleton hy (IsZeroOn.of_iso i.symm fun W hW => ?_) rfl)
  have hσ : Subsingleton (DSections M (((standard k).jetTranslation 1 φ).hom.left ⁻¹ᵁ W)) :=
    hM.2.1 _ fun z hz => by
      change z ∈ (closure {x})ᶜ
      rw [hx.closure_eq, Set.mem_compl_singleton_iff]
      rintro rfl
      exact hW hz hφ
  exact hσ

/-- A holonomic module on a Schubert variety of `GL₂` which no object of the category is isomorphic
to. -/
theorem exists_holonomic_not_iso :
    ∃ M : SheafOfModules.{0} (differentialOperatorSheaf ((standard k).latticeAmbient 1 k)),
      IsHolonomicDModule M ∧
      (∀ V : ((standard k).latticeAmbient 1 k).left.Opens,
        Disjoint (V : Set ((standard k).latticeAmbient 1 k).left)
          ((standard k).schubertVariety (glTwo k) 1 cochar) → IsZeroOn M V) ∧
      ∀ A : (standard k).SatakeModule (glTwo k) 1, IsEmpty (A.dModule ≅ M) := by
  have := (standard k).smooth_latticeAmbient 1 k
  obtain ⟨M, hM, hV, hnot⟩ := exists_holonomic_not_mem k
  exact ⟨M, hM, hV, fun A => ⟨fun e => hnot (isSatakeModule_of_iso _ _ 1 e A.property)⟩⟩

end GLTwo

section Arcs

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (N : ℕ) {K : Type u} [CommRing K] [Algebra k K]

/-- Every jet of a smooth group over an algebra is the jet of an arc. -/
theorem exists_jetPoint_eq [Algebra.Smooth k H] {m : ℕ} (φ : JetAlgebra k H m →ₐ[k] K) :
    ∃ g : ArcGroup k H K, ArcGroup.jetPoint g m = φ := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact ⟨1, JetAlgebra.algHom_ext fun _ n hn => absurd hn n.not_lt_zero⟩
  let J : Ideal (PowerSeries K) := Ideal.span {PowerSeries.X} ^ m
  have hJ : ∀ p q : PowerSeries K, Ideal.Quotient.mk J p = Ideal.Quotient.mk J q ↔
      ∀ i < m, PowerSeries.coeff i p = PowerSeries.coeff i q := fun p q => by
    rw [Ideal.Quotient.eq, show J = _ from Ideal.span_singleton_pow PowerSeries.X m,
      Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    exact forall₂_congr fun i _ => by rw [map_sub, sub_eq_zero]
  let s : H →ₗ[k] PowerSeries K :=
    { toFun := fun h => PowerSeries.mk fun i => φ (JetAlgebra.coordinate h i)
      map_add' := fun x y => PowerSeries.ext fun i => by simp [JetAlgebra.coordinate_add]
      map_smul' := fun c x => PowerSeries.ext fun i => by simp [JetAlgebra.coordinate_smul] }
  have hs : ∀ h i, PowerSeries.coeff i (s h) = φ (JetAlgebra.coordinate h i) := fun h i => by
    simp [s]
  let f : H →ₐ[k] PowerSeries K ⧸ J :=
    AlgHom.ofLinearMap ((Ideal.Quotient.mkₐ k J).toLinearMap ∘ₗ s)
      ((hJ _ 1).2 fun i hi => by
        simp [hs, JetAlgebra.coordinate_one hi, PowerSeries.coeff_one, apply_ite φ])
      fun x y => (hJ _ _).2 fun i hi => by
        simp [hs, JetAlgebra.coordinate_mul x y hi, PowerSeries.coeff_mul]
  have : IsAdicComplete J (PowerSeries K) := LanglandsTheory.isAdicComplete_pow _ hm.ne'
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨HopfAlgebra.Points.ofAlgHom k H g, JetAlgebra.algHom_ext fun h n hn => ?_⟩
  rw [ArcGroup.jetPoint_coordinate _ hn]
  exact ((hJ (g h) (s h)).1 congr($hg h) n hn).trans (hs h n)

/-- The matrix of an arc `g` on the slots: the coefficient of `t^{s - s'}` of `ρ(g)_{ab}` in the
place `((b, s'), (a, s))`. -/
def arcMatrix (g : ArcGroup k H K) (j : Fin ρ.count) : Matrix (ρ.Slots j N) (ρ.Slots j N) K :=
  Matrix.of fun p q => if p.down.2 ≤ q.down.2 then PowerSeries.coeff (q.down.2.1 - p.down.2.1)
    (g.val.ofConv (ρ.coeff j q.down.1 p.down.1)) else 0

theorem map_jetMatrix (g : ArcGroup k H K) (j : Fin ρ.count) :
    (ρ.jetMatrix j N).map (ArcGroup.jetPoint g (2 * N)) = arcMatrix ρ N g j := by
  ext ⟨b, s'⟩ ⟨a, s⟩
  simp only [MatrixRealisation.jetMatrix, arcMatrix, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · exact ArcGroup.jetPoint_coordinate g (by omega) _
  · exact map_zero _

theorem arcMatrix_rightInverse (g : ArcGroup k H K) (j : Fin ρ.count) :
    ∃ D, arcMatrix ρ N g j * D = 1 := by
  obtain ⟨D, hD⟩ := ρ.jetMatrix_rightInverse j N
  exact ⟨D.map (ArcGroup.jetPoint g (2 * N)), by
    rw [← map_jetMatrix, ← Matrix.map_mul, hD, Matrix.map_one _ (map_zero _) (map_one _)]⟩

/-- The action of an arc over an algebra `K` on the ambient of level `N`, from `X × Spec K`. -/
def arcAction (g : ArcGroup k H K) :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (ρ.latticeAmbient N K) ⟶
      ρ.latticeAmbient N k :=
  ρ.familyAction N (arcMatrix ρ N g) (arcMatrix_rightInverse ρ N g)

/-- Change of scalars of the ambients over `k`. -/
def scalarMap {J : Type u} [CommRing J] [Algebra k J] (φ : J →ₐ[k] K) :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (ρ.latticeAmbient N K) ⟶
      (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k J)))).obj (ρ.latticeAmbient N J) :=
  Over.homMk (ρ.ambientMap N φ.toRingHom (fun _ => 1) fun _ => ⟨1, one_mul 1⟩) (by
    rw [Over.map_obj_hom, Over.map_obj_hom, ← Category.assoc, MatrixRealisation.ambientMap_hom,
      Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => _ ≫ Spec.map (CommRingCat.ofHom f)) φ.comp_algebraMap)

theorem scalarMap_projection {J : Type u} [CommRing J] [Algebra k J] (φ : J →ₐ[k] K) :
    scalarMap ρ N φ ≫ ρ.ambientProjection N J = ρ.ambientProjection N K := by
  have hone : ∀ j, (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) K) *
      (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) J).map φ.toRingHom = 1 :=
    fun j => by rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left]
  change ρ.ambientMap N φ.toRingHom (fun _ => 1) _ ≫ ρ.ambientMap N (algebraMap k J) _ _ = _
  rw [ρ.ambientMap_comp N _ _ _ _ _ _ fun j => ⟨1, by rw [hone j, mul_one]⟩]
  exact ρ.ambientMap_congr N φ.comp_algebraMap (funext hone) _ _

theorem scalarMap_ambientAction (φ : JetAlgebra k H (2 * N) →ₐ[k] K) {g : ArcGroup k H K}
    (hg : ArcGroup.jetPoint g (2 * N) = φ) :
    scalarMap ρ N φ ≫ ρ.ambientAction N = arcAction ρ N g := by
  subst hg
  have h : ∀ j, (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) K) *
      (ρ.jetMatrix j N).map (ArcGroup.jetPoint g (2 * N)).toRingHom = arcMatrix ρ N g j :=
    fun j => (one_mul _).trans (map_jetMatrix ρ N g j)
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left]
  change ρ.ambientMap N (ArcGroup.jetPoint g (2 * N)).toRingHom (fun _ => 1) _ ≫
    ρ.ambientMap N (algebraMap k (JetAlgebra k H (2 * N))) _ _ = _
  rw [ρ.ambientMap_comp N _ _ _ _ _ _ fun j => by
    rw [h j]; exact arcMatrix_rightInverse ρ N g j]
  exact ρ.ambientMap_congr N (ArcGroup.jetPoint g (2 * N)).comp_algebraMap (funext h) _ _

/-- Equivariance for the jets of order `2N` is equivariance for the arc group: the inverse images
along the action of every smooth family of arcs and along the projection agree. -/
theorem isInvariantAlong_iff_forall_arc [CharZero k] [Algebra.Smooth k H]
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M) :
    IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M ↔
      ∀ (K : Type u) [CommRing K] [Algebra k K] [Algebra.Smooth k K] (g : ArcGroup k H K),
        IsInvariantAlong (arcAction ρ N g) (ρ.ambientProjection N K) M := by
  have := JetAlgebra.smooth k H (2 * N)
  have := ρ.smooth_latticeAmbient N k
  have := ρ.smooth_latticeAmbient_of_smooth N (JetAlgebra k H (2 * N))
  refine ⟨fun h K _ _ _ g => ?_, fun h => ?_⟩
  · have := ρ.smooth_latticeAmbient_of_smooth N K
    have := SatakeTheory.isInvariantAlong_comp hM h (scalarMap ρ N (ArcGroup.jetPoint g (2 * N)))
    rwa [scalarMap_projection, scalarMap_ambientAction ρ N _ rfl] at this
  · obtain ⟨g, hg⟩ := exists_jetPoint_eq (H := H) (AlgHom.id k (JetAlgebra k H (2 * N)))
    have := h _ g
    rwa [← scalarMap_ambientAction ρ N _ hg, ← scalarMap_projection ρ N (AlgHom.id k _),
      show scalarMap ρ N (AlgHom.id k (JetAlgebra k H (2 * N))) = 𝟙 _ from
        Over.OverMorphism.ext (ρ.ambientMap_one N _), Category.id_comp, Category.id_comp] at this

end Arcs

section Descent

open ClassicalLanglands.ProperComparison LanglandsSatake

variable {k : Type u} [Field k] [CharZero k]

/-- A D-module is determined by its direct image along a closed immersion. -/
theorem nonempty_iso_of_pushforward {Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [Smooth Z.hom] (i : Y ⟶ Z) [IsClosedImmersion i.left]
    {A B : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (e : (pushforwardDModule i).obj A ≅ (pushforwardDModule i).obj B) : Nonempty (A ≅ B) := by
  have : (pushforwardDModule i).Full := ⟨fun {A B} => (bijective_map_pushforwardDModule i A B).2⟩
  have : (pushforwardDModule i).Faithful :=
    ⟨fun {A B} _ _ h => (bijective_map_pushforwardDModule i A B).1 h⟩
  exact ⟨(pushforwardDModule i).preimageIso e⟩

/-- A D-module is holonomic if its direct image along a closed immersion is. -/
theorem isHolonomic_of_pushforward {Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [Smooth Z.hom] (i : Y ⟶ Z) [IsClosedImmersion i.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (h : IsHolonomicDModule ((pushforwardDModule i).obj M)) : IsHolonomicDModule M := by
  obtain ⟨M', hM', ⟨e⟩⟩ := exists_isHolonomic_iso_embeddingImage i h ⟨M, ⟨Iso.refl _⟩⟩
  obtain ⟨e'⟩ := nonempty_iso_of_pushforward i e
  exact (IsHolonomicDModule (X := Y)).prop_of_iso e' hM'

variable [IsAlgClosed k] [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  {Q : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs Q) {Y Z Y' Z' : SmoothVariety k}

include I in
/-- Let two cartesian squares over a closed immersion lie over two smooth maps of one relative
dimension. A holonomic module whose direct image is invariant along the lower maps is invariant
along the upper ones. -/
theorem isInvariantAlong_of_pushforward (f : Y ⟶ Z) (f' : Y' ⟶ Z') (a p : Z' ⟶ Z) (a' p' : Y' ⟶ Y)
    [IsClosedImmersion (toSchemeHom f)] [IsClosedImmersion (toSchemeHom f')] (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom a)] [SmoothOfRelativeDimension d (toSchemeHom p)]
    (ha : IsPullback (toSchemeHom a') (toSchemeHom f') (toSchemeHom f) (toSchemeHom a))
    (hp : IsPullback (toSchemeHom p') (toSchemeHom f') (toSchemeHom f) (toSchemeHom p))
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hM : IsHolonomicDModule M)
    (h : IsInvariantAlong a.hom p.hom ((pushforwardDModule f.hom).obj M)) :
    IsInvariantAlong a'.hom p'.hom M := by
  have hM' := (LanglandsSatake.isHolonomicDModule_pushforward f hM).1.1
  have := Y.property.1
  have := Y'.property.1
  have := Z.property.1
  have := Z'.property.1
  have : IsClosedImmersion f.hom.left := ‹IsClosedImmersion (toSchemeHom f)›
  have : IsClosedImmersion f'.hom.left := ‹IsClosedImmersion (toSchemeHom f')›
  have sa : SmoothOfRelativeDimension d (toSchemeHom a') :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback ha.flip
      ‹SmoothOfRelativeDimension d (toSchemeHom a)›
  have sp : SmoothOfRelativeDimension d (toSchemeHom p') :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback hp.flip
      ‹SmoothOfRelativeDimension d (toSchemeHom p)›
  have : Smooth a'.hom.left := SmoothOfRelativeDimension.smooth d (toSchemeHom a')
  have : Smooth p'.hom.left := SmoothOfRelativeDimension.smooth d (toSchemeHom p')
  have : Smooth a.hom.left := SmoothOfRelativeDimension.smooth d (toSchemeHom a)
  have : Smooth p.hom.left := SmoothOfRelativeDimension.smooth d (toSchemeHom p)
  let K : Hol.{u + 1} Y := ⟨_, holonomicComplexes_of_module hM⟩
  obtain ⟨α⟩ := nonempty_derivedInverseImage_push_shift_iso I f f' a a' d ha K
  obtain ⟨β⟩ := nonempty_derivedInverseImage_push_shift_iso I f f' p p' d hp K
  obtain ⟨e⟩ := nonempty_directImage_singleObj_iso f.hom M
  obtain ⟨ea⟩ := nonempty_derivedInverseImage_single_iso a.hom ((pushforwardDModule f.hom).obj M)
  obtain ⟨ep⟩ := nonempty_derivedInverseImage_single_iso p.hom ((pushforwardDModule f.hom).obj M)
  obtain ⟨ea'⟩ := nonempty_derivedInverseImage_single_iso a'.hom M
  obtain ⟨ep'⟩ := nonempty_derivedInverseImage_single_iso p'.hom M
  obtain ⟨L, φ, ψ, hφ, hψ⟩ := h
  obtain ⟨i⟩ := nonempty_iso_of_isUniversal (isUniversal_transferUnit a.hom hM') hφ
  obtain ⟨j⟩ := nonempty_iso_of_isUniversal (isUniversal_transferUnit p.hom hM') hψ
  obtain ⟨qa⟩ := nonempty_directImage_singleObj_iso f'.hom (transferPullback a'.hom M)
  obtain ⟨qp⟩ := nonempty_directImage_singleObj_iso f'.hom (transferPullback p'.hom M)
  let γ : (derivedInverseImage a.hom).obj ((directImage f.hom).obj K.obj) ≅
      (derivedInverseImage p.hom).obj ((directImage f.hom).obj K.obj) :=
    (derivedInverseImage a.hom).mapIso e ≪≫ ea ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (i ≪≫ j.symm) ≪≫ ep.symm ≪≫
        (derivedInverseImage p.hom).mapIso e.symm
  let δ : (directImage f'.hom).obj ((derivedInverseImage p'.hom).obj K.obj) ≅
      (directImage f'.hom).obj ((derivedInverseImage a'.hom).obj K.obj) :=
    (shiftFunctor _ (d : ℤ)).preimageIso
      (((directImage f'.hom).commShiftIso (d : ℤ)).symm.app _ ≪≫ β.symm ≪≫
        (shiftFunctor _ (d : ℤ)).mapIso γ.symm ≪≫ α ≪≫
          ((directImage f'.hom).commShiftIso (d : ℤ)).app _)
  obtain ⟨r⟩ := nonempty_iso_of_pushforward f'.hom ((DerivedCategory.singleFunctor _ 0).preimageIso
    (qp.symm ≪≫ (directImage f'.hom).mapIso ep'.symm ≪≫ δ ≪≫ (directImage f'.hom).mapIso ea' ≪≫ qa))
  exact isInvariantAlong_of_iso_transferPullback a' p' hM.1.1 r

end Descent

section Reductive

open ClassicalLanglands.ProperComparison LanglandsSatake SatakeTheory.JetGroup

attribute [local instance] MatrixRealisation.smooth_latticeAmbient zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}

include hG

/-- For a connected reductive group the jets through which the arcs act at each level form a
connected scheme, so equivariance is a property of a module. -/
theorem connectedSpace_jets (N : ℕ) :
    ConnectedSpace (PrimeSpectrum (JetAlgebra k H (2 * N))) := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.isDomain_of_smooth k H (2 * N)
  infer_instance

/-- At a level of `t^m` the intersection cohomology module of a dominant `m` is an object. -/
theorem exists_intersectionCohomology_mem {m : X →+ ℤ} (hm : P.IsDominant m)
    (hb : ρ.IsBounded N (P.loopPoint m)) :
    ∃ A, ρ.IsIntersectionCohomology P N m A ∧ ρ.IsSatakeModule P N A :=
  ρ.exists_isIntersectionCohomology_isSatakeModule hG P hm hb

/-- The realisation does not matter for which `IC_m` occur: those of a level of one realisation are
objects at some level of any other. -/
theorem exists_level_of_realisation (σ : MatrixRealisation k H) (N : ℕ) :
    ∃ N', ∀ m, P.IsDominant m → ∀ A, ρ.IsIntersectionCohomology P N m A →
      ∃ B, σ.IsIntersectionCohomology P N' m B ∧ σ.IsSatakeModule P N' B := by
  choose f hf using fun m : X →+ ℤ => σ.exists_isBounded (P.loopPoint m)
  let S := (ρ.finite_setOf_isBounded_loopPoint hG P (N := N)).toFinset
  exact ⟨S.sup f, fun m hm A hA => exists_intersectionCohomology_mem hG P σ hm
    ((hf m).mono (Finset.le_sup ((Set.Finite.mem_toFinset _).2 hA.1)))⟩

/-- An object lives on finitely many Schubert varieties of dominant cocharacters. -/
theorem exists_dominant_support
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (h : ρ.IsSatakeModule P N M) :
    ∃ S : Finset (X →+ ℤ), (∀ m ∈ S, P.IsDominant m) ∧
      ∀ V : (ρ.latticeAmbient N k).left.Opens,
        Disjoint (V : Set (ρ.latticeAmbient N k).left) (⋃ m ∈ S, ρ.schubertVariety P N m) →
          IsZeroOn M V := by
  classical
  obtain ⟨S, hS⟩ := h.2.1
  choose m hm he using SchubertVarietyTests.exists_dominant_schubertVariety_eq hG P ρ
  refine ⟨S.image m, fun x hx => ?_, fun V hV => hS V ?_⟩
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    exact hm l
  · refine hV.mono_right (Set.iUnion₂_subset fun l hl => ?_)
    rw [(he l N).2]
    exact Set.subset_biUnion_of_mem (u := fun x => ρ.schubertVariety P N x)
      (Finset.mem_image_of_mem m hl)

/-- The part of level `N` of the affine Grassmannian, the closed set spanned by the points of the
loops of level `N`, is a union of finitely many Schubert varieties. -/
theorem exists_levelPart_eq : ∃ S : Finset (X →+ ℤ),
    closure (ρ.loopClosedPoint N '' {g | ρ.IsBounded N g}) =
      ⋃ m ∈ S, ρ.schubertVariety P N m := by
  have : Algebra.Smooth k H := hG.1
  let S := (ρ.finite_setOf_isBounded_loopPoint hG P (N := N)).toFinset
  refine ⟨S, subset_antisymm ?_ (Set.iUnion₂_subset fun m _ => closure_mono
    (Set.image_mono fun g hg => hg.1))⟩
  refine closure_minimal ?_ (Set.Finite.isClosed_biUnion S.finite_toSet fun m _ => isClosed_closure)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨m, ⟨-, hm⟩, -⟩ := P.existsUnique_mem_arcOrbit hG
    (loopQuotientPoint k H (CommAlgCat.of k k) g)
  have hx : ρ.loopClosedPoint N g ∈ ρ.schubertPoints P N m := ⟨g, ⟨hg, hm⟩, rfl⟩
  exact Set.mem_biUnion ((Set.Finite.mem_toFinset _).2
    (ρ.exists_jetTranslation_of_mem_schubertPoints N P hx).1) (subset_closure hx)

/-- The objects at level `N` are the holonomic D-modules on the part of level `N` of the affine
Grassmannian that are equivariant for the jets. -/
theorem mem_iff_isZeroOn_levelPart
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :
    ρ.IsSatakeModule P N M ↔ IsHolonomicDModule M ∧
      IsZeroOn M ⟨(closure (ρ.loopClosedPoint N '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩ ∧
      IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M := by
  obtain ⟨S, hS⟩ := exists_levelPart_eq hG P ρ (N := N)
  refine ⟨fun ⟨h, ⟨T, hT⟩, hi⟩ => ⟨h, hT _ ?_, hi⟩, fun ⟨h, h0, hi⟩ =>
    ⟨h, ⟨S, fun V hV W hW => h0 W fun x hx hc => ?_⟩, hi⟩⟩
  · refine Set.disjoint_left.2 fun x hx hxT => hx ?_
    obtain ⟨m, -, hm⟩ := Set.mem_iUnion₂.1 hxT
    exact closure_mono (Set.image_mono fun g hg => hg.1) hm
  · rw [hS] at hc
    exact Set.disjoint_left.1 hV (hW hx) hc

/-- The objects at level `N` are the holonomic D-modules on the part of level `N` of the affine
Grassmannian that are equivariant for the arc group, along every smooth family of arcs; no order of
jets matters. -/
theorem mem_iff_forall_arc
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :
    ρ.IsSatakeModule P N M ↔ IsHolonomicDModule M ∧
      IsZeroOn M ⟨(closure (ρ.loopClosedPoint N '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩ ∧
      ∀ (K : Type u) [CommRing K] [Algebra k K] [Algebra.Smooth k K] (g : ArcGroup k H K),
        IsInvariantAlong (arcAction ρ N g) (ρ.ambientProjection N K) M := by
  have : Algebra.Smooth k H := hG.1
  rw [mem_iff_isZeroOn_levelPart hG P ρ M]
  exact and_congr_right fun h => and_congr_right fun _ => isInvariantAlong_iff_forall_arc ρ N h.1.1

/-- The objects at a level are the holonomic modules on finitely many Schubert varieties that have
an equivariant structure for the jets: an isomorphism of the inverse images along the action and the
projection that is the identity at the unit and satisfies the cocycle condition. -/
theorem mem_iff_nonempty_equivariantStructure
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :
    ρ.IsSatakeModule P N M ↔ IsHolonomicDModule M ∧
      (∃ S : Finset (X →+ ℤ), ∀ V : (ρ.latticeAmbient N k).left.Opens,
        Disjoint (V : Set (ρ.latticeAmbient N k).left) (⋃ l ∈ S, ρ.schubertVariety P N l) →
          IsZeroOn M V) ∧
      Nonempty (SatakeTheory.EquivariantStructure (affineJetScheme k H (2 * N)) M) := by
  have : Algebra.Smooth k H := hG.1
  have := smooth_affineJetScheme (k := k) (H := H) (2 * N)
  have := connectedSpace_affineJetScheme (k := k) (H := H) (2 * N)
  have : IsAffine (affineJetScheme k H (2 * N)).left := inferInstanceAs (IsAffine (Spec _))
  exact and_congr_right fun h => and_congr_right fun _ =>
    (isInvariantAlong_ambientAction_iff ρ N h.1.1).trans
      (SatakeTheory.isInvariantAlong_iff_nonempty_equivariantStructure h.1.1)

/-- Being an object does not depend on the Borel subgroup and the maximal torus. -/
theorem mem_iff_mem {X' : Type u} [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X']
    (P' : HopfAlgebra.BorelTorus k H X')
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :
    ρ.IsSatakeModule P N M ↔ ρ.IsSatakeModule P' N M :=
  (mem_iff_isZeroOn_levelPart hG P ρ M).trans (mem_iff_isZeroOn_levelPart hG P' ρ M).symm

/-- Coherent modules serve as well as holonomic ones: equivariance and a support on finitely many
Schubert varieties make a coherent module holonomic. -/
theorem mem_iff_isCoherent
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :
    ρ.IsSatakeModule P N M ↔ IsCoherentDModule M ∧
      (∃ S : Finset (X →+ ℤ), ∀ V : (ρ.latticeAmbient N k).left.Opens,
        Disjoint (V : Set (ρ.latticeAmbient N k).left) (⋃ l ∈ S, ρ.schubertVariety P N l) →
          IsZeroOn M V) ∧
      IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M :=
  ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    SatakeTheory.IsBigSatakeModule.isSatakeModule hG ⟨h.1.1, h.2⟩ h.1⟩

/-- The simple D-modules among the objects at a level are the `IC_m` of that level. -/
theorem isSimple_iff (M : ρ.SatakeModule P N) :
    IsSimpleDModule M.dModule ↔
      ∃ m, P.IsDominant m ∧ ρ.IsIntersectionCohomology P N m M.dModule :=
  ⟨fun h => ρ.exists_isIntersectionCohomology_of_mono hG P (𝟙 _) M.property h,
    fun ⟨_, hm, h⟩ => MatrixRealisation.IsIntersectionCohomology.isSimpleDModule hG P ρ hm h⟩

/-- Each simple constituent of an object is an `IC_m`. -/
theorem exists_isIntersectionCohomology_of_constituent (M : ρ.SatakeModule P N)
    {E T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (π : M.dModule ⟶ E) [Epi π] (hE : isQuasicoherentDModule (ρ.latticeAmbient N k) E)
    (t : T ⟶ E) [Mono t] (hT : IsSimpleDModule T) :
    ∃ m, P.IsDominant m ∧ ρ.IsIntersectionCohomology P N m T :=
  ρ.exists_isIntersectionCohomology_of_subquotient hG P π hE t M.property hT

/-- A quasi-coherent submodule or quotient of an object is an object. -/
theorem mem_of_mono_of_epi
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (h : ρ.IsSatakeModule P N M) (hM' : isQuasicoherentDModule (ρ.latticeAmbient N k) M') :
    (∀ f : M' ⟶ M, Mono f → ρ.IsSatakeModule P N M') ∧
      ∀ f : M ⟶ M', Epi f → ρ.IsSatakeModule P N M' := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := ρ.smooth_latticeAmbient N k
  exact ⟨fun f _ => h.of_mono f hM', fun f _ => h.of_epi f hM'⟩

/-- A D-module at a level is an object if its direct image is an object at the next level. -/
theorem mem_of_pushforward_mem
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (h : ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)) :
    ρ.IsSatakeModule P N M := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun Y => HasDerivedCategory.standard _
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := ρ.isClosedImmersion_ambientInclusion N k
  have := JetAlgebra.smooth k H (2 * N)
  have := JetAlgebra.smooth k H (2 * (N + 1))
  obtain ⟨h1, h2, h3⟩ := (mem_iff_isZeroOn_levelPart hG P ρ _).1 h
  have hM : IsHolonomicDModule M := isHolonomic_of_pushforward _ h1
  refine (mem_iff_isZeroOn_levelPart hG P ρ M).2 ⟨hM, fun W hW => ?_, ?_⟩
  · refine (isZeroOn_pushforwardDModule_iff _ M).1 h2 W fun x hx hc => hW hx ?_
    have key := (SatakeTheory.LevelTransfer.mem_closure_levelPoints_iff ρ hG P isClosed_univ
      (x := x)).2
    simpa [MatrixRealisation.levelPoints] using key (by simpa [MatrixRealisation.levelPoints])
  obtain ⟨π, hπ⟩ := exists_truncation (k := k) (H := H) N
  let C₀ := fun j => (ρ.jetMatrix j N).map π
  have hC₀ : ∀ j, ∃ E, C₀ j * E = 1 := fun j =>
    ⟨(ρ.jetMatrix_rightInverse j N).choose.map π, by
      rw [← Matrix.map_mul, (ρ.jetMatrix_rightInverse j N).choose_spec,
        Matrix.map_one _ (map_zero _) (map_one _)]⟩
  let J' := JetAlgebra k H (2 * (N + 1))
  let A' : SmoothVariety k := ⟨_, smoothSeparated_familySource ρ J' N⟩
  let B' : SmoothVariety k := ⟨_, smoothSeparated_familySource ρ J' (N + 1)⟩
  obtain ⟨d, hd₁, hd₂⟩ := exists_smoothOfRelativeDimension_ambientAction ρ (N + 1)
  have : SmoothOfRelativeDimension d (toSchemeHom (X := B')
      (Y := (⟨_, smoothSeparated_latticeAmbient ρ (N + 1)⟩ : SmoothVariety k))
      (ObjectProperty.homMk (ρ.ambientAction (N + 1)))) := hd₁
  have : SmoothOfRelativeDimension d (toSchemeHom (X := B')
      (Y := (⟨_, smoothSeparated_latticeAmbient ρ (N + 1)⟩ : SmoothVariety k))
      (ObjectProperty.homMk (ρ.ambientProjection (N + 1) J'))) := hd₂
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation (k := k))
  let f : (⟨_, smoothSeparated_latticeAmbient ρ N⟩ : SmoothVariety k) ⟶
      (⟨_, smoothSeparated_latticeAmbient ρ (N + 1)⟩ : SmoothVariety k) :=
    ObjectProperty.homMk (ρ.ambientInclusion N k)
  let f' : A' ⟶ B' := ObjectProperty.homMk (Over.homMk (ρ.ambientInclusion N J').left
      (by rw [Over.map_obj_hom, Over.map_obj_hom, ← Category.assoc, Over.w]))
  have : IsClosedImmersion (toSchemeHom f) :=
    inferInstanceAs (IsClosedImmersion (ρ.ambientInclusion N k).left)
  have : IsClosedImmersion (toSchemeHom f') := ρ.isClosedImmersion_ambientInclusion N J'
  have key : IsInvariantAlong (ρ.familyAction N C₀ hC₀) (ρ.ambientProjection N J') M :=
    isInvariantAlong_of_pushforward I f f'
      (ObjectProperty.homMk (ρ.ambientAction (N + 1)))
      (ObjectProperty.homMk (ρ.ambientProjection (N + 1) J'))
      (ObjectProperty.homMk (ρ.familyAction N C₀ hC₀))
      (ObjectProperty.homMk (ρ.ambientProjection N J')) d
      (isPullback_ambientInclusion_familyAction ρ N C₀ hC₀ (fun j => ρ.jetMatrix j (N + 1))
        (fun j => ρ.jetMatrix_rightInverse j (N + 1))
        fun j => slotMatrix_mul_jetMatrix ρ N j π hπ)
      (isPullback_ambientInclusion_projection ρ N J') hM h3
  obtain ⟨g, hg⟩ := exists_jetPoint_eq (H := H) (AlgHom.id k (JetAlgebra k H (2 * N)))
  let r := ArcGroup.jetPoint g (2 * (N + 1))
  have hr : ∀ x, r (π x) = x := fun x => by
    refine DFunLike.congr_fun (f := r.comp π) (g := AlgHom.id k _)
      (JetAlgebra.algHom_ext fun a n hn => ?_) x
    rw [AlgHom.comp_apply, hπ a n hn, ArcGroup.jetPoint_coordinate g (by omega), ← hg,
      ArcGroup.jetPoint_coordinate g hn]
  have hs : scalarMap ρ N r ≫ ρ.familyAction N C₀ hC₀ = ρ.ambientAction N := by
    have e : ∀ j, (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) (JetAlgebra k H (2 * N))) *
        (C₀ j).map r.toRingHom = ρ.jetMatrix j N := fun j => by
      rw [one_mul]
      exact Matrix.ext fun a b => hr _
    refine Over.OverMorphism.ext ?_
    rw [Over.comp_left]
    change ρ.ambientMap N r.toRingHom (fun _ => 1) _ ≫ ρ.ambientMap N (algebraMap k J') _ _ = _
    rw [ρ.ambientMap_comp N _ _ _ _ _ _ fun j => by rw [e j]; exact ρ.jetMatrix_rightInverse j N]
    exact ρ.ambientMap_congr N r.comp_algebraMap (funext e) _ _
  have := ρ.smooth_latticeAmbient_of_smooth N J'
  have := ρ.smooth_latticeAmbient_of_smooth N (JetAlgebra k H (2 * N))
  have := SatakeTheory.isInvariantAlong_comp hM.1.1 key (scalarMap ρ N r)
  rwa [scalarMap_projection, hs] at this

/-- **The objects at level `N` are the objects of the Satake category that live there**: a D-module
on the affine Grassmannian that lives at level `N` is an object of the colimit exactly when its
member at level `N` is an object at that level. -/
theorem isSatakeSystem_iff
    (A : StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (hA : StableSystem.start A ≤ N) :
    ρ.IsSatakeSystem P A ↔ ρ.IsSatakeModule P N (StableSystem.obj A N) := by
  have up : ∀ n, N ≤ n → (ρ.IsSatakeModule P N (StableSystem.obj A N) ↔
      ρ.IsSatakeModule P n (StableSystem.obj A n)) := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      let e := StableSystem.iso A n (hA.trans hn)
      exact ih.trans ⟨fun h => isSatakeModule_of_iso ρ P (n + 1) e
        (LanglandsSatake.isSatakeModule_pushforward ρ hG h),
        fun h => mem_of_pushforward_mem hG P ρ (isSatakeModule_of_iso ρ P (n + 1) e.symm h)⟩
  exact ⟨fun ⟨m, hm⟩ => (up _ (le_max_left N m)).2 (hm _ (le_max_right N m)),
    fun h => ⟨N, fun n hn => (up n hn).1 h⟩⟩

variable (N)

omit hG in
/-- The modules with an equivariant structure for the jets of order `2N` that are holonomic and
vanish off finitely many Schubert varieties. -/
def equivariantModules : ObjectProperty
    (SatakeTheory.EquivariantModule (affineJetScheme k H (2 * N)) (ρ.latticeAmbient N k)) :=
  fun E => IsHolonomicDModule E.module ∧
    ∃ S : Finset (X →+ ℤ), ∀ V : (ρ.latticeAmbient N k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient N k).left) (⋃ l ∈ S, ρ.schubertVariety P N l) →
        IsZeroOn E.module V

/-- The functor that forgets the equivariant structures. -/
def forgetEquivariance : (equivariantModules P ρ N).FullSubcategory ⥤ ρ.SatakeModule P N :=
  ObjectProperty.lift _ ((equivariantModules P ρ N).ι ⋙ SatakeTheory.EquivariantModule.forget _ _)
    fun E => (mem_iff_nonempty_equivariantStructure hG P ρ _).2
      ⟨E.property.1, E.property.2, ⟨E.obj.equivariance⟩⟩

/-- The category at a level is that of equivariant modules, with the maps that commute with the
equivariant structures. -/
theorem isEquivalence_forgetEquivariance : (forgetEquivariance hG P ρ N).IsEquivalence := by
  have : Algebra.Smooth k H := hG.1
  have := smooth_affineJetScheme (k := k) (H := H) (2 * N)
  have := connectedSpace_affineJetScheme (k := k) (H := H) (2 * N)
  have : IsAffine (affineJetScheme k H (2 * N)).left := inferInstanceAs (IsAffine (Spec _))
  refine ⟨inferInstanceAs (ObjectProperty.lift _ _ _).Faithful,
    inferInstanceAs (ObjectProperty.lift _ _ _).Full, ⟨fun M => ?_⟩⟩
  obtain ⟨E⟩ := ((mem_iff_nonempty_equivariantStructure hG P ρ _).1 M.property).2.2
  exact ⟨⟨⟨M.dModule, M.property.1.1.1, E⟩, M.property.1, M.property.2.1⟩, ⟨Iso.refl _⟩⟩

/-- The category at a level is abelian. -/
theorem nonempty_abelian : Nonempty (Abelian (ρ.SatakeModule P N)) := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  let Q := ρ.IsSatakeModule P N
  have : Q.IsClosedUnderIsomorphisms := ⟨fun e h => isSatakeModule_of_iso ρ P N e h⟩
  have : Q.ContainsZero := ⟨_, isZero_zero _, isSatakeModule_of_isZero ρ P N (isZero_zero _)⟩
  have : Q.IsClosedUnderBinaryProducts := ⟨fun Y ⟨p⟩ =>
    ((p.prop_diag_obj ⟨.left⟩).biprod (p.prop_diag_obj ⟨.right⟩)).of_iso
      (biprod.isoProd _ _ ≪≫ (IsLimit.conePointsIsoOfNatIso p.isLimit (limit.isLimit (pair _ _))
        (diagramIsoPair p.diag)).symm)⟩
  have : Q.IsClosedUnderFiniteProducts := .mk'
  have : Q.IsClosedUnderKernels := ⟨by
    rintro _ ⟨f, c, hc, hA, hB⟩
    exact (hA.of_mono (kernel.ι f) (isQuasicoherentDModule_kernel f hA.1.1.1 hB.1.1.1)).of_iso
      ((kernelIsKernel f).conePointUniqueUpToIso hc)⟩
  have : Q.IsClosedUnderCokernels := ⟨by
    rintro _ ⟨f, c, hc, hA, hB⟩
    exact (hB.of_epi (cokernel.π f) (isQuasicoherentDModule_cokernel f hA.1.1.1 hB.1.1.1)).of_iso
      ((cokernelIsCokernel f).coconePointUniqueUpToIso hc)⟩
  exact ⟨Abelian.mk⟩

/-- The functor of the colimit from the piece at a level to that at the next level: direct image
along the inclusion. -/
def nextLevel : ρ.SatakeModule P N ⥤ ρ.SatakeModule P (N + 1) :=
  ObjectProperty.lift _ ((ρ.IsSatakeModule P N).ι ⋙ pushforwardDModule (ρ.ambientInclusion N k))
    fun M => LanglandsSatake.isSatakeModule_pushforward ρ hG M.property

/-- The functors of the colimit are fully faithful. -/
theorem nextLevel_full_faithful : (nextLevel hG P ρ N).Full ∧ (nextLevel hG P ρ N).Faithful := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  have : (pushforwardDModule (ρ.ambientInclusion N k)).Full :=
    ⟨fun {M M'} => (bijective_map_pushforwardDModule _ M M').2⟩
  have : (pushforwardDModule (ρ.ambientInclusion N k)).Faithful :=
    ⟨fun {M M'} _ _ h => (bijective_map_pushforwardDModule _ M M').1 h⟩
  exact ⟨inferInstanceAs (ObjectProperty.lift _ _ _).Full,
    inferInstanceAs (ObjectProperty.lift _ _ _).Faithful⟩

/-- An object at the next level comes from an object at the level exactly when it lives on the
ambient of the level. -/
theorem mem_essImage_nextLevel (B : ρ.SatakeModule P (N + 1)) :
    (nextLevel hG P ρ N).essImage B ↔
      IsZeroOn B.dModule ⟨(Set.range (ρ.ambientInclusion N k).left)ᶜ, by
        have := ρ.isClosedImmersion_ambientInclusion N k
        exact (ρ.ambientInclusion N k).left.isClosedEmbedding.isClosed_range.isOpen_compl⟩ := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    exact IsZeroOn.of_iso ((ρ.IsSatakeModule P (N + 1)).ι.mapIso e)
      ((isZeroOn_pushforwardDModule_iff (ρ.ambientInclusion N k) M.dModule).2 fun V hV =>
        ⟨fun _ _ => dSections_ext_nhds fun z hz => (hV hz ⟨z, rfl⟩).elim⟩)
  · intro h
    obtain ⟨M, -, ⟨e⟩⟩ := exists_iso_pushforwardDModule_of_isZeroOn (ρ.ambientInclusion N k)
      B.property.1.1.1 h
    exact ⟨⟨M, mem_of_pushforward_mem hG P ρ (isSatakeModule_of_iso ρ P (N + 1) e.symm B.property)⟩,
      ⟨(ρ.IsSatakeModule P (N + 1)).fullyFaithfulι.preimageIso e⟩⟩

/-- The functor of the colimit from the piece at a level to the whole Satake category: direct image
to all higher levels. -/
def toSatakeCategory : ρ.SatakeModule P N ⥤ ρ.SatakeCategory P :=
  let F := fun n => pushforwardDModule (ρ.ambientInclusion n k)
  ObjectProperty.lift _ ((ρ.IsSatakeModule P N).ι ⋙ StableSystemCat.ofLevel k F N) fun M =>
    (isSatakeSystem_iff hG P ρ _ (StableSystemCat.start_spreadSystem_le k F N M.dModule)).2
      (isSatakeModule_of_iso ρ P N (StableSystemCat.spreadSystemIso k F N M.dModule).symm
        M.property)

/-- Each piece is a full subcategory of the Satake category. -/
theorem toSatakeCategory_full_faithful :
    (toSatakeCategory hG P ρ N).Full ∧ (toSatakeCategory hG P ρ N).Faithful := by
  let F := fun n => pushforwardDModule (ρ.ambientInclusion n k)
  have h : ∀ n (M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))),
      Function.Bijective ((F n).map (X := M) (Y := M')) := fun n => by
    have := ρ.isClosedImmersion_ambientInclusion n k
    exact bijective_map_pushforwardDModule _
  have : ∀ n, (F n).Full := fun n => ⟨(h n _ _).2⟩
  have : ∀ n, (F n).Faithful := fun n => ⟨fun e => (h n _ _).1 e⟩
  let e : toSatakeCategory hG P ρ N ⋙ (ρ.IsSatakeSystem P).ι ≅
      (ρ.IsSatakeModule P N).ι ⋙ StableSystemCat.ofLevel k F N := Iso.refl _
  exact ⟨Functor.Full.of_comp_faithful_iso e, Functor.Faithful.of_comp_iso e⟩

/-- The objects of the piece at level `N` are up to isomorphism the objects of the Satake category
that live at level `N`. -/
theorem mem_essImage_toSatakeCategory (A : ρ.SatakeCategory P) :
    (toSatakeCategory hG P ρ N).essImage A ↔
      ∃ B : ρ.SatakeCategory P, StableSystem.start B.obj ≤ N ∧ Nonempty (A ≅ B) := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    exact ⟨_, StableSystemCat.start_spreadSystem_le k
      (fun n => pushforwardDModule (ρ.ambientInclusion n k)) N M.dModule, ⟨e.symm⟩⟩
  · rintro ⟨B, hB, ⟨e⟩⟩
    exact ⟨⟨_, (isSatakeSystem_iff hG P ρ _ hB).1 B.property⟩,
      ⟨(ρ.IsSatakeSystem P).fullyFaithfulι.preimageIso (StableSystemCat.ofLevelObjIso B.obj hB) ≪≫
        e.symm⟩⟩

/-- The Satake category is the union of the pieces: each object comes from one of them. -/
theorem exists_essImage_toSatakeCategory (A : ρ.SatakeCategory P) :
    ∃ N, (toSatakeCategory hG P ρ N).essImage A :=
  ⟨_, (mem_essImage_toSatakeCategory hG P ρ _ A).2 ⟨A, le_rfl, ⟨Iso.refl _⟩⟩⟩

/-- The functors from the pieces to the Satake category are compatible. -/
theorem nonempty_toSatakeCategory_iso : Nonempty (toSatakeCategory hG P ρ N ≅
    nextLevel hG P ρ N ⋙ toSatakeCategory hG P ρ (N + 1)) :=
  ⟨((ρ.IsSatakeSystem P).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (ρ.IsSatakeModule P N).ι
      (StableSystemCat.ofLevelIso k (fun n => pushforwardDModule (ρ.ambientInclusion n k)) N))⟩

end Reductive

end LanglandsStatement.Satake.CategoryTests

end
