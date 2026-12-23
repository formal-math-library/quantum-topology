import Canon.DerivedGeometry.SimplicialPerfectStack
import Canon.DerivedGeometry.AffineMorphism.Sanity
import Canon.DerivedGeometry.PerfectStack
import Canon.DerivedGeometry.PrestackFibreProduct.Sanity
import Canon.InfinityCat.CompactlyGenerated.Sanity
import Canon.InfinityCat.Dualisable.Sanity
import Canon.InfinityCat.IndCompletionPredicate
import Canon.DerivedGeometry.SimplicialQCoh.Sanity
import Canon.Lemmas.InfinityCat.Operators.DualSymm
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.IdempotentUnion
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.InitialPoint
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.PointwisePerfect
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.StructureSheafScalars
import Canon.Lemmas.FurtherTheory.InfinityCat.IndOfCompactObjects
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Lemmas.InfinityCat.Operators.Functor
import Canon.Models.FurtherTheory.SimplicialModules.PerfectModules
import Canon.Models.FurtherTheory.SimplicialModules.PointPerfect
import Canon.Models.FurtherNotions.PerfectStack
import Canon.Models.FurtherNotions.PerfectModules

/-!
# Tests for perfect stacks over an arbitrary ring

* `isPerfectQC_point`: `Spec k` is perfect over every commutative ring `k`, and so is every affine
  derived scheme, by `isPerfectQC_of_isStronglyInitial`.
* `exists_isPerfectQC_not_isDualisable`: unless `k` is zero, some perfect stack over `k` has a sheaf
  that is neither compact nor dualisable.
* `isPerfectModule_of_isUnitVertex`, `exists_not_isPerfectModule`: an algebra is a perfect module
  over itself; unless `k` is zero, some modules over a `k`-algebra are not perfect.
* `isDualisable_iff_isPerfectModule`, `isCardinalCompact_iff_isPerfectModule`: the perfect modules
  are the dualisable ones and the compact ones.
* `exists_isColimitCocone_not_isPerfectModule`, `exists_retract_not_isPerfectModule`: unless `k` is
  zero, some colimit of perfect modules is not perfect, nor is some module with a perfect retract.
* `mem_perfectComplexes_of_isUnitVertex`, `exists_isPerfectQC_notMem_perfectComplexes`: the
  structure sheaf is a perfect complex; unless `k` is zero, some sheaves on perfect stacks are not.
* `isDualisable_iff_mem_perfectComplexes`: the perfect complexes are the dualisable sheaves.
* `isPerfectQC_iff_isCompactlyGenerated`: a prestack with affine diagonal is perfect exactly when
  its sheaves are compactly generated and the compact ones are the dualisable ones.
* `exists_isDerivedStack_hasAffineDiagonal_not_isPerfectQC`: the union of the open and closed
  points of `Spec` of a countable product of copies of `ℤ` is a derived stack with affine diagonal
  and is no perfect stack, as it is not quasi-compact: its structure sheaf is not compact.
* `exists_isDerivedStack_not_isNilpotent_scalar`: the completion of `Spec ℤ` at `2` is a derived
  stack with affine diagonal on whose structure sheaf `2` is nilpotent at every point, and not
  nilpotent.  `isCardinalCompact_structureSheaf`: were it perfect, that sheaf would be compact,
  which `SimplicialPerfectStack.Proofs.Examples` refutes.
* `isPerfectQC_emptyPrestack`: the empty prestack is perfect: its sheaves form a point, whose
  one object is compact and dualisable.
* `exists_isCardinalCompact_dual`: on a perfect stack the duals of compact sheaves are compact.
* `isCardinalCompact_of_isUnitVertex`: on a perfect stack the structure sheaf is compact.
* `isPerfectQC_of_isPerfectStack`: over a Q-algebra, a symmetric monoidal equivalence with the
  sheaves over dg points takes perfect stacks of that model to perfect prestacks.
* `not_isPerfectQC_twoPoints`: two copies of the point are no perfect prestack, as the diagonal
  is not affine on the two different copies.
-/

namespace DerivedGeometry.Prestack.SimplicialPerfectStackSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

open InfinityCat InfinityCat.DualisableTests InfinityFoundations FurtherNotions

variable (k : Type u) [CommRing k]

/-- Two copies of the point have no affine diagonal. -/
theorem not_hasAffineDiagonal_twoPoints :
    ¬ HasAffineDiagonal (PrestackFibreProductSanity.twoPoints k).proj := by
  intro h
  let A : (animatedAlgebras k) _⦋0⦌ :=
    (animatedAlgebras.ofSimplicialAlgebraFunctor k).app _
      (nerveEquiv.symm ((SimplicialObject.const (CommAlgCat.{u} k)).obj (CommAlgCat.of k k)))
  let pt (b : Bool) := (PrestackFibreProductSanity.sect k b).hom.left.app (op ⦋0⦌) A
  have hp (b : Bool) : (PrestackFibreProductSanity.twoPoints k).proj.app _ (pt b) = A :=
    congrArg (fun φ : (point k).points ⟶ animatedAlgebras k => φ.app (op ⦋0⦌) A)
      (Over.w (PrestackFibreProductSanity.sect k b).hom)
  obtain ⟨z, ⟨e⟩, ⟨e'⟩⟩ :=
    DerivedGeometry.AffineMorphismSanity.exists_upperBound_of_hasAffineDiagonal h (pt false)
      (pt true) ((hp false).trans (hp true).symm)
  let π : (PrestackFibreProductSanity.twoPoints k).points ⟶
      nerve (Discrete (ULift.{u + 1} Bool)) := Limits.pullback.snd _ _
  have hπ (b : Bool) : π.app _ (pt b) = nerveEquiv.symm (Discrete.mk (ULift.up b)) := by
    refine (congrArg (fun φ : (point k).points ⟶ nerve (Discrete (ULift.{u + 1} Bool)) =>
      φ.app (op ⦋0⦌) A) (Limits.pullback.lift_snd _ _ _)).trans ?_
    exact InfinityCat.const_app_zero _ A
  have h₁ : (ULift.up false : ULift.{u + 1} Bool) = (nerveEquiv (π.app _ z)).as :=
    (congrArg (fun w => (nerveEquiv w).as) (hπ false)).symm.trans
      (Discrete.eq_of_hom (nerve.homEquiv (e.map π)))
  have h₂ : (ULift.up true : ULift.{u + 1} Bool) = (nerveEquiv (π.app _ z)).as :=
    (congrArg (fun w => (nerveEquiv w).as) (hπ true)).symm.trans
      (Discrete.eq_of_hom (nerve.homEquiv (e'.map π)))
  exact Bool.false_ne_true (congrArg ULift.down (h₁.trans h₂.symm))

/-- Two copies of the point are no perfect prestack. -/
theorem not_isPerfectQC_twoPoints :
    ¬ IsPerfectQC (PrestackFibreProductSanity.twoPoints k) := fun h =>
  not_hasAffineDiagonal_twoPoints k h.1

/-- Some prestack without affine diagonal is no perfect prestack. -/
theorem exists_not_hasAffineDiagonal_not_isPerfectQC :
    ∃ Y : Prestack k, ¬ HasAffineDiagonal Y.proj ∧ ¬ IsPerfectQC Y :=
  ⟨_, not_hasAffineDiagonal_twoPoints k, not_isPerfectQC_twoPoints k⟩

variable {k} in
/-- On a perfect stack a compact sheaf has a compact dual, as perfect complexes are closed under
duals; only the symmetry of duality in a category of operators is used. -/
theorem exists_isCardinalCompact_dual {Y : Prestack k} (hY : IsPerfectQC Y)
    (hP : Operators.IsOperatorCategory (homotopyIndex (qcProj Y)))
    {x : (QC Y : SSet.{u + 1}) _⦋0⦌} (hx : SSet.IsCardinalCompact Cardinal.aleph0.{u} x) :
    ∃ y : (QC Y : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact Cardinal.aleph0.{u} y ∧
      IsDualPair (homotopyIndex (qcProj Y)) (Truncated.HomotopyCategory.mk x.1)
        (Truncated.HomotopyCategory.mk y.1) := by
  have hc := isCardinalCompact_iff_isDualisable hY
  obtain ⟨y, hy⟩ := (hc x).1 hx
  exact ⟨y, (hc y).2 ⟨x, hy.symm hP⟩, hy⟩

/-- The prestack with no points. -/
noncomputable def emptyPrestack : Prestack k :=
  ⟨Over.mk ({ app := fun _ => ↾fun x => PEmpty.elim x
              naturality := fun _ _ _ => by ext x; exact x.elim } :
      (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 2} ⟶ animatedAlgebras k), by
    intro A B i hi
    refine ⟨fun {f g} sq => ?_⟩
    cases hi with
    | @intro n i hi' =>
      obtain ⟨j, hj⟩ := exists_ne i
      refine (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i,
        (mem_horn_iff_notMem_range _ _).2 ⟨j, hj, ?_⟩⟩).elim
      rintro ⟨a, ha⟩
      exact hj (ha.symm.trans rfl)⟩

instance {d : SimplexCategoryᵒᵖ} :
    IsEmpty ((simplicialPointsOf (emptyPrestack k) : SSet.{u + 1}).obj d) :=
  ⟨fun x => PEmpty.elim x.1.1⟩

/-- Out of a degreewise empty simplicial set there is one family. -/
theorem subsingleton_ihom {S : SSet.{u + 1}} [∀ d, IsEmpty (S.obj d)] (M : SSet.{u + 1})
    (d : SimplexCategoryᵒᵖ) : Subsingleton (((ihom S).obj M).obj d) := by
  refine ⟨fun a b => ?_⟩
  have : MonoidalClosed.uncurry (yonedaEquiv.symm a : Δ[d.unop.len] ⟶ (ihom S).obj M) =
      MonoidalClosed.uncurry (yonedaEquiv.symm b) :=
    NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => isEmptyElim x.1)
  exact yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective this)

/-- Sheaves on the empty prestack lie bijectively over pointed finite sets. -/
theorem bijective_qcProj (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((qcProj (emptyPrestack k)).app d) := by
  refine ⟨fun x y h => Subtype.ext (Prod.ext ((subsingleton_ihom _ d).elim _ _) h), fun τ => ?_⟩
  let φ : Δ[d.unop.len] ⟶ (ihom (simplicialPointsOf (emptyPrestack k) : SSet.{u + 1})).obj
      (simplicialModuleFamily k) :=
    MonoidalClosed.curry
      { app := fun _ => ↾fun x => isEmptyElim x.1
        naturality := fun _ _ _ => by ext x; exact isEmptyElim x.1 }
  exact ⟨⟨(yonedaEquiv φ, τ), (subsingleton_ihom _ d).elim _ _, fun v e => isEmptyElim e⟩, rfl⟩

instance : IsIso (qcProj (emptyPrestack k)) :=
  have (d : SimplexCategoryᵒᵖ) : IsIso ((qcProj (emptyPrestack k)).app d) :=
    (isIso_iff_bijective _).2 (bijective_qcProj k d)
  NatIso.isIso_of_isIso_app _

section

variable {X : SSet.{u}} (p : X ⟶ NFin.{u}) [hp : IsIso p]
include hp

theorem inv_app (x : X _⦋0⦌) : (inv p).app _ (p.app _ x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id p) _) x

theorem app_inv (n : NFin.{u} _⦋0⦌) : p.app _ ((inv p).app _ n) = n :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id p) _) n

omit hp in
theorem index_homMk {x y : X _⦋0⦌} (e : Edge x y) :
    (homotopyIndex p).map (Truncated.HomotopyCategory.homMk e.toTruncated) =
      nerve.homEquiv (e.map p) :=
  Category.id_comp _

theorem quasicategory_of_isIso : Quasicategory X :=
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  quasicategory_of_iso (asIso p).symm

theorem full_homotopyIndex : (homotopyIndex p).Full where
  map_surjective {a b} g := by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    let q : NFin.{u} ⟶ X := inv p
    let d := Edge.map (nerve.edgeMk g) q
    let e : Edge x y := Edge.mk d.edge
      (d.src_eq.trans ((congrArg ((inv p).app _) (nerveEquiv.symm_apply_apply _)).trans
        (inv_app p x)))
      (d.tgt_eq.trans ((congrArg ((inv p).app _) (nerveEquiv.symm_apply_apply _)).trans
        (inv_app p y)))
    refine ⟨Truncated.HomotopyCategory.homMk e.toTruncated, (index_homMk p e).trans ?_⟩
    have he : (e.map p).edge = (nerve.edgeMk g).edge :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id p) _) _
    exact Arrow.mk_injective _ _ (ComposableArrows.arrowEquiv.symm.injective
      ((congrArg Edge.edge (nerve.homEquiv.symm_apply_apply (e.map p))).trans he))

theorem faithful_homotopyIndex : (homotopyIndex p).Faithful where
  map_injective {a b} φ ψ h := by
    have := quasicategory_of_isIso p
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq ψ
    have h := (index_homMk p e).symm.trans (h.trans (index_homMk p e'))
    have he : p.app _ e.edge = p.app _ e'.edge := congrArg Edge.edge (nerve.homEquiv.injective h)
    have : e = e' := Edge.ext (((isIso_iff_bijective (p.app (op ⦋1⦌))).1 inferInstance).1 he)
    rw [this]

attribute [local instance] full_homotopyIndex faithful_homotopyIndex

/-- The object over the index set of a family. -/
noncomputable abbrev liftObj (U : Weights PUnit.{u + 1}) :
    ((truncation 2).obj X).HomotopyCategory :=
  Truncated.HomotopyCategory.mk ((inv p).app (op ⦋0⦌) (nerveEquiv.symm (FinPtd.of U.card)))

theorem index_liftObj (U : Weights PUnit.{u + 1}) :
    (homotopyIndex p).obj (liftObj p U) = weightsIndex.obj U :=
  (congrArg nerveEquiv (app_inv p _)).trans (nerveEquiv.apply_symm_apply _)

/-- The families over pointed finite sets, as objects of the homotopy category. -/
noncomputable def liftFamilies :
    Weights PUnit.{u + 1} ⥤ ((truncation 2).obj X).HomotopyCategory where
  obj := liftObj p
  map {U V} f := (homotopyIndex p).preimage
    (eqToHom (index_liftObj p U) ≫ weightsIndex.map f ≫ eqToHom (index_liftObj p V).symm)
  map_id U := (homotopyIndex p).map_injective (by simp)
  map_comp f g := (homotopyIndex p).map_injective (by simp)

/-- The lift lies over the index sets. -/
theorem liftFamilies_comp_index : liftFamilies p ⋙ homotopyIndex p = weightsIndex :=
  CategoryTheory.Functor.ext (index_liftObj p) fun U V f => by simp [liftFamilies]

omit hp in
/-- A fully faithful functor makes every lift strongly coCartesian. -/
theorem isStronglyCocartesian_of_fullyFaithful {E D : Type*} [Category E] [Category D]
    (P : E ⥤ D) [P.Full] [P.Faithful] {R S : D} (f : R ⟶ S) {a b : E} (φ : a ⟶ b)
    [P.IsHomLift f φ] : P.IsStronglyCocartesian f φ := by
  refine { universal_property' := fun {c} g φ' hφ' => ?_ }
  subst_hom_lift P f φ
  refine ⟨P.preimage g, ⟨?_, P.map_injective ?_⟩, fun χ ⟨hχ, _⟩ => P.map_injective ?_⟩
  · simpa using IsHomLift.map P (P.preimage g)
  · simpa using IsHomLift.eq_of_isHomLift P (P.map φ ≫ g) φ'
  · simpa using (IsHomLift.eq_of_isHomLift P g χ).symm

/-- Bijectively over pointed finite sets, every object is dualisable. -/
theorem isDualisable_of_isIso (x : (underlying p : SSet.{u}) _⦋0⦌) : IsDualisable p x := by
  refine ⟨x, ?_⟩
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff (NFin.pt.{u} 1) (p.app _ x.1)).1 x.2
  have hpx : p.app _ x.1 = NFin.pt.{u} 1 := by
    rw [← hf, Subsingleton.elim f (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  have hx : x.1 = (inv p).app (op ⦋0⦌) (nerveEquiv.symm (FinPtd.of 1)) :=
    (inv_app p x.1).symm.trans (congrArg ((inv p).app _) hpx)
  rw [hx]
  refine Operators.isDualPair_map (liftFamilies p) (x := one 0) (y := one (-0)) ?_
    ((liftFamilies_comp_index p).symm ▸ isDualPair_neg (A := PUnit.{u + 1}) 0)
  intro R S f a b φ hφ
  have := hφ.toIsHomLift
  have := isHomLift_map_of_comp (liftFamilies p) (homotopyIndex p) f φ
  exact isStronglyCocartesian_of_fullyFaithful _ _ _

end

/-- The sheaves on the empty prestack form a point. -/
noncomputable def qcEmptyIso : (Δ[0] : SSet.{u + 1}) ≅ (QC (emptyPrestack k) : SSet.{u + 1}) :=
  stdSimplex.isTerminalObj₀.uniqueUpToIso (by
    have hterm : ∀ d, Unique ((QC (emptyPrestack k) : SSet.{u + 1}).obj d) := fun d => by
      let ex := (bijective_qcProj k d).2
        ((NFin.{u + 1}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (NFin.pt 1))
      let x := ex.choose
      have hx := ex.choose_spec
      refine ⟨⟨⟨x, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, hx.symm⟩⟩⟩, fun y =>
        Subtype.ext ((bijective_qcProj k d).1 (Eq.trans ?_ hx.symm))⟩
      obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff (NFin.pt.{u + 1} 1) _).1 y.2
      rw [← hf, Subsingleton.elim f (SimplexCategory.const d.unop ⦋0⦌ 0)]
    exact Limits.IsTerminal.ofUniqueHom
      (fun Y => { app := fun d => ↾fun _ => (hterm d).default
                  naturality := fun d d' g => by ext y; exact ((hterm d').uniq _).symm })
      fun Y m => NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y =>
        (hterm d).uniq _))

/-- The empty prestack is perfect. -/
theorem isPerfectQC_emptyPrestack : IsPerfectQC (emptyPrestack k) := by
  refine isPerfectQC_of_isCompactlyGenerated (fun y => PEmpty.elim y.1.1) ?_ fun x => ?_
  · exact ⟨quasicategory_of_iso (qcEmptyIso k),
      TensorPresentableSanity.isPresentableRelativeTo_of_iso (qcEmptyIso k)
        CompactlyGeneratedSanity.isCompactlyGenerated_point.2⟩
  · refine iff_of_true ?_ (isDualisable_of_isIso _ x)
    have h := (SSet.FoundationsSanity.isCardinalCompact_stdSimplex_zero Cardinal.aleph0.{u}
      ((qcEmptyIso k).inv.app _ x)).app_of_iso (qcEmptyIso k)
    rwa [← NatTrans.comp_app_apply, Iso.inv_hom_id] at h

/-- Some prestack without points is perfect. -/
theorem exists_isPerfectQC_of_isEmpty :
    ∃ Y : Prestack k, (∀ d, IsEmpty ((simplicialPointsOf Y : SSet.{u + 1}).obj d)) ∧
      IsPerfectQC Y :=
  ⟨emptyPrestack k, fun _ => inferInstance, isPerfectQC_emptyPrestack k⟩

/-- On a perfect stack the structure sheaf, the unit of the tensor product, is compact. -/
theorem isCardinalCompact_of_isUnitVertex {Y : Prestack k} (hY : IsPerfectQC Y)
    {z : (QC Y : SSet.{u + 1}) _⦋0⦌} (hz : InfinityCat.IsUnitVertex (qcProj Y) z.1) :
    SSet.IsCardinalCompact Cardinal.aleph0.{u} z := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcProj Y, SimplicialQCohSanity.isSymmetricMonoidal_qcProj Y⟩
  have hU : C.IsUnitObject z := hz.isUnitObject _
  obtain ⟨i⟩ := Operators.nonempty_objColour_iso_unit hU
  exact (isCardinalCompact_iff_isDualisable hY z).2
    ((Operators.isDualisable_iff_exactPairing (C := C)).2
    ⟨𝟙_ _, ⟨@exactPairingCongrLeft _ _ _ _ _ _ exactPairingUnit i⟩⟩)

/-- `Spec k` is perfect. -/
theorem isPerfectQC_point : IsPerfectQC (point k) :=
  FurtherTheory.isPerfectQC_point k

variable {k} in
/-- The modules over a simplicial algebra are compactly generated, with the dualisable ones as the
compact ones. -/
theorem compactlyGenerated_modules
    (v : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌) :
    InfinityCat.IsCompactlyGenerated.{u}
        (underlying (familyFibreProj (simplicialModuleFamilyProj k) v) : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact Cardinal.aleph0.{u} x ↔
        IsDualisable (familyFibreProj (simplicialModuleFamilyProj k) v) x := by
  obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective v
  exact _root_.FurtherTheory.SimplicialModules.compactlyGenerated_algebraModules B

variable {k} in
/-- Affine derived schemes are perfect: a prestack with affine diagonal and an initial simplicial
point is perfect. -/
theorem isPerfectQC_of_isStronglyInitial {Y : Prestack k} (hd : HasAffineDiagonal Y.proj)
    {v : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v) :
    IsPerfectQC Y :=
  have h := (FurtherTheory.compactlyGenerated_qc_iff_of_isStronglyInitial Y hv).2
    (compactlyGenerated_modules _)
  isPerfectQC_of_isCompactlyGenerated hd h.1 h.2

/-- Over a nonzero ring some perfect stack has a sheaf that is not perfect, though it is compact for
the first uncountable cardinal. -/
theorem exists_isPerfectQC_not_isDualisable [Nontrivial k] :
    ∃ Y : Prestack k, IsPerfectQC Y ∧ ∃ x : (QC Y : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} (Cardinal.aleph 1) x ∧ ¬ IsDualisable (qcProj Y) x :=
  ⟨point k, isPerfectQC_point k, FurtherTheory.exists_not_isDualisable_point k⟩

variable {k} in
/-- An algebra is a perfect module over itself. -/
theorem isPerfectModule_of_isUnitVertex
    {A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌}
    {M : (underlying (familyFibreProj (simplicialModuleFamilyProj k) A) : SSet.{u + 1}) _⦋0⦌}
    (hM : IsUnitVertex (familyFibreProj (simplicialModuleFamilyProj k) A) M.1) :
    IsPerfectModule A M :=
  fun _ _ h => h M hM

variable {k} in
/-- The dualisable modules are the perfect ones. -/
theorem isDualisable_iff_isPerfectModule
    (v : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (x : (underlying (familyFibreProj (simplicialModuleFamilyProj k) v) : SSet.{u + 1}) _⦋0⦌) :
    IsDualisable (familyFibreProj (simplicialModuleFamilyProj k) v) x ↔ IsPerfectModule v x :=
  FurtherNotions.isDualisable_iff_isPerfectModule v x

variable {k} in
/-- The compact modules are the perfect ones. -/
theorem isCardinalCompact_iff_isPerfectModule
    (v : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (x : (underlying (familyFibreProj (simplicialModuleFamilyProj k) v) : SSet.{u + 1}) _⦋0⦌) :
    SSet.IsCardinalCompact Cardinal.aleph0.{u} x ↔ IsPerfectModule v x :=
  ((compactlyGenerated_modules v).2 x).trans (isDualisable_iff_isPerfectModule v x)

/-- Over a nonzero ring some module over a simplicial algebra is not perfect, though it is compact
for the first uncountable cardinal. -/
theorem exists_not_isPerfectModule [Nontrivial k] :
    ∃ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
      (M : (underlying (familyFibreProj (simplicialModuleFamilyProj k) A) : SSet.{u + 1}) _⦋0⦌),
      SSet.IsCardinalCompact.{u} (Cardinal.aleph 1) M ∧ ¬ IsPerfectModule A M := by
  have : Nontrivial (CommAlgCat.of k k) := inferInstanceAs (Nontrivial k)
  obtain ⟨M, hM, hM'⟩ :=
    _root_.FurtherTheory.SimplicialModules.exists_not_isDualisable_algebraModules (CommAlgCat.of k k)
  exact ⟨_, M, hM, fun h => hM' ((isDualisable_iff_isPerfectModule _ M).2 h)⟩

/-- Over a nonzero ring some colimit of perfect modules is not perfect. -/
theorem exists_isColimitCocone_not_isPerfectModule [Nontrivial k] :
    ∃ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌) (K : SSet.{u + 1})
      (h : K ⊗ Δ[1] ⟶
        (underlying (familyFibreProj (simplicialModuleFamilyProj k) A) : SSet.{u + 1}))
      (M : (underlying (familyFibreProj (simplicialModuleFamilyProj k) A) : SSet.{u + 1}) _⦋0⦌),
      InfinityCat.IsColimitCocone h M ∧ (∀ i, IsPerfectModule A ((ι₀ ≫ h).app _ i)) ∧
        ¬ IsPerfectModule A M :=
  Supplements.PerfectModules.exists_isColimitCocone_not_isPerfectModule k

/-- Over a nonzero ring some module with a perfect retract is not perfect: zero is a retract of
every module. -/
theorem exists_retract_not_isPerfectModule [Nontrivial k] :
    ∃ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
      (M N : (underlying (familyFibreProj (simplicialModuleFamilyProj k) A) : SSet.{u + 1}) _⦋0⦌),
      Nonempty (Retract (hoObj N) (hoObj M)) ∧ IsPerfectModule A N ∧
        ¬ IsPerfectModule A M :=
  Supplements.PerfectModules.exists_retract_not_isPerfectModule k

variable {k} in
/-- The shifts of an algebra, in both directions, are perfect modules over it. -/
theorem isPerfectModule_of_isShift
    {A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌}
    {U M : (underlying (familyFibreProj (simplicialModuleFamilyProj k) A) : SSet.{u + 1}) _⦋0⦌}
    (hU : IsUnitVertex (familyFibreProj (simplicialModuleFamilyProj k) A) U.1) {n : ℤ}
    (h : InfinityCat.IsShift _ n U M) : IsPerfectModule A M :=
  fun _ hQ hA => hQ.2.1 h (hA U hU)

variable {k} in
/-- **Over a field of any characteristic** the modules are the complexes of vector spaces up to
quasi-isomorphism, and the perfect ones are those with finite homology in finitely many degrees. -/
theorem exists_isLocalizationAt_isPerfectModule_iff {F : Type u} [Field F] [Algebra k F] :
    ∃ L : nerve (CochainComplex (ModuleCat.{u} F) ℤ) ⟶
        (underlying (familyFibreProj (simplicialModuleFamilyProj k) (nerveEquiv.symm
          ((SimplicialObject.const (CommAlgCat.{u} k)).obj (CommAlgCat.of k F)))) : SSet.{u + 1}),
      IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} F)
        (ComplexShape.up ℤ))) L ∧
      ∀ K, IsPerfectModule _ (L.app _ (nerveEquiv.symm K)) ↔
        (∀ n, Module.Finite F (K.homology n)) ∧
          ∃ N : ℕ, ∀ n : ℤ, N < n.natAbs → K.ExactAt n :=
  ⟨_, Supplements.PerfectModules.isLocalizationAt_ofComplex (CommAlgCat.of k F),
    Supplements.PerfectModules.isPerfectModule_iff_finite_homology_of_field⟩

variable {k} in
/-- **Over a noetherian algebra** a finitely generated module, as a complex in degree zero, is
perfect exactly when its projective dimension is finite. -/
theorem exists_isLocalizationAt_isPerfectModule_single_iff {R : Type u} [CommRing R] [Algebra k R]
    [IsNoetherianRing R] :
    ∃ L : nerve (CochainComplex (ModuleCat.{u} R) ℤ) ⟶
        (underlying (familyFibreProj (simplicialModuleFamilyProj k) (nerveEquiv.symm
          ((SimplicialObject.const (CommAlgCat.{u} k)).obj (CommAlgCat.of k R)))) : SSet.{u + 1}),
      IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} R)
        (ComplexShape.up ℤ))) L ∧
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M],
        IsPerfectModule _ (L.app _ (nerveEquiv.symm
          ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj M))) ↔
            ∃ n, HasProjectiveDimensionLT M n :=
  ⟨_, Supplements.PerfectModules.isLocalizationAt_ofComplex (CommAlgCat.of k R),
    fun M _ => Supplements.PerfectModules.isPerfectModule_single_iff M⟩

/-- **Some finitely generated module is not perfect**: the integers modulo two, in degree zero, over
the integers modulo four. -/
theorem exists_isLocalizationAt_not_isPerfectModule :
    ∃ L : nerve (CochainComplex (ModuleCat.{0} (ZMod 4)) ℤ) ⟶
        (underlying (familyFibreProj (simplicialModuleFamilyProj (ZMod 4)) (nerveEquiv.symm
          ((SimplicialObject.const (CommAlgCat.{0} (ZMod 4))).obj
            (CommAlgCat.of (ZMod 4) (ZMod 4))))) : SSet.{1}),
      IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{0} (ZMod 4))
        (ComplexShape.up ℤ))) L ∧
      ¬ IsPerfectModule _ (L.app _ (nerveEquiv.symm
        ((HomologicalComplex.single (ModuleCat.{0} (ZMod 4)) (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}))))) :=
  ⟨_, Supplements.PerfectModules.isLocalizationAt_ofComplex (CommAlgCat.of (ZMod 4) (ZMod 4)),
    Supplements.PerfectModules.not_isPerfectModule_zmod_two⟩

variable {k} in
/-- The dualisable sheaves are the perfect complexes. -/
theorem isDualisable_iff_mem_perfectComplexes (Y : Prestack k) (x : (QC Y : SSet.{u + 1}) _⦋0⦌) :
    IsDualisable (qcProj Y) x ↔ x ∈ (perfectComplexes Y).obj _ :=
  FurtherNotions.isDualisable_iff_mem_perfectComplexes x

variable {k} in
/-- The structure sheaf, the unit of the tensor product, is a perfect complex. -/
theorem mem_perfectComplexes_of_isUnitVertex {Y : Prestack k}
    {z : (QC Y : SSet.{u + 1}) _⦋0⦌} (hz : InfinityCat.IsUnitVertex (qcProj Y) z.1) :
    z ∈ (perfectComplexes Y).obj _ :=
  (isDualisable_iff_mem_perfectComplexes Y z).1 (Operators.isDualisable_of_isUnitObject
    (C := ⟨_, qcProj Y, SimplicialQCohSanity.isSymmetricMonoidal_qcProj Y⟩) (hz.isUnitObject _))

/-- Over a nonzero ring some sheaf on a perfect stack is no perfect complex. -/
theorem exists_isPerfectQC_notMem_perfectComplexes [Nontrivial k] :
    ∃ Y : Prestack k, IsPerfectQC Y ∧
      ∃ x : (QC Y : SSet.{u + 1}) _⦋0⦌, x ∉ (perfectComplexes Y).obj _ :=
  let ⟨Y, hY, x, _, hx⟩ := exists_isPerfectQC_not_isDualisable k
  ⟨Y, hY, x, fun h => hx ((isDualisable_iff_mem_perfectComplexes Y x).2 h)⟩

variable {k} in
/-- Dualisable sheaves are closed under retracts. -/
theorem isDualisable_of_retract {Y : Prestack k} {x d : (QC Y : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (hoObj x) (hoObj d)) (hd : IsDualisable (qcProj Y) d) :
    IsDualisable (qcProj Y) x := by
  rw [isDualisable_iff_mem_perfectComplexes] at hd ⊢
  exact mem_perfectComplexes_of_retract r hd

variable {k} in
/-- A stack with affine diagonal and small mapping spaces of sheaves is perfect exactly when its
sheaves are compactly generated and the compact ones are the dualisable ones. -/
theorem isPerfectQC_iff_isCompactlyGenerated {Y : Prestack k} (hd : HasAffineDiagonal Y.proj)
    (hloc : ∀ a b : (QC Y : SSet.{u + 1}) _⦋0⦌, ∃ (H : SSet.{u + 1})
      (_ : ∀ n, Small.{u} (H.obj n)) (f : H ⟶ SSet.homSpace (QC Y : SSet.{u + 1}) a b),
        SSet.IsWeakEquivalence f) :
    IsPerfectQC Y ↔ InfinityCat.IsCompactlyGenerated.{u} (QC Y : SSet.{u + 1}) ∧
      ∀ x : (QC Y : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact Cardinal.aleph0.{u} x ↔ IsDualisable (qcProj Y) x :=
  ⟨fun h => ⟨isCompactlyGenerated_of_isPerfectQC h hloc, isCardinalCompact_iff_isDualisable h⟩,
    fun h => isPerfectQC_of_isCompactlyGenerated hd h.1 h.2⟩

/-- On a perfect stack the free sheaf of rank one is compact. -/
theorem isCardinalCompact_structureSheaf {Y : Prestack k} (hY : IsPerfectQC Y) :
    SSet.IsCardinalCompact Cardinal.aleph0.{u}
      (SimplicialModuleTuple.freeSheaf PUnit.{u + 1} Y) :=
  isCardinalCompact_of_isUnitVertex k hY (SimplicialModuleTuple.isUnitVertex_freeSheaves Y)

/-- No power of `2` is a multiple of the next in the integers. -/
theorem two_pow_notMem_span (N : ℕ) :
    (ULift.up 2 : ULift.{u} ℤ) ^ N ∉ Ideal.span {(ULift.up 2 : ULift.{u} ℤ) ^ (N + 1)} :=
  fun h => by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h
  have e : a.down * (2 ^ N * 2) = (2 : ℤ) ^ N * 1 := by
    have := congrArg ULift.down ha
    simpa [pow_succ] using this
  rw [mul_comm a.down, mul_assoc] at e
  have := mul_left_cancel₀ (pow_ne_zero N (two_ne_zero (α := ℤ))) e
  omega

/-- The completion of `Spec ℤ` at `2` is a derived stack with affine diagonal where `2` acts
nilpotently on the structure sheaf at every point but no power of it vanishes on the sheaf. -/
theorem exists_isDerivedStack_not_isNilpotent_scalar :
    ∃ Y : Prestack (ULift.{u} ℤ), IsDerivedStack Y.obj ∧ HasAffineDiagonal Y.proj ∧
      (∀ (y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
        (B : SimplicialObject (CommAlgCat.{u} (ULift.{u} ℤ)))
        (hy : (simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B),
        ∃ M : ℕ, FurtherTheory.valueScalar Y y hy (ULift.up 2 ^ M) =
          FurtherTheory.valueScalar Y y hy 0) ∧
      ∀ N : ℕ, FurtherTheory.scalarClass Y (ULift.up 2 ^ N) ≠ FurtherTheory.scalarClass Y 0 :=
  ⟨FurtherTheory.nilpotentLocus (ULift.up 2), FurtherTheory.isDerivedStack_nilpotentLocus _,
    FurtherTheory.hasAffineDiagonal_nilpotentLocus _,
    fun y _ hy => FurtherTheory.exists_valueScalar_pow_eq _ y hy,
    FurtherTheory.scalarClass_pow_ne _ two_pow_notMem_span⟩

variable {k} in
/-- An increasing union of open and closed parts of `Spec k`, none of which is the whole, is no
perfect stack: its structure sheaf is not compact. -/
theorem not_isPerfectQC_unionLocus {e : ℕ → k} (he : ∀ i j, i < j → e j * e i = e i)
    (hsep : ∀ i, ∃ R : CommAlgCat.{u} k, Nontrivial R ∧ algebraMap k R (e i) = 0 ∧
      ∃ N, algebraMap k R (e N) = 1) :
    ¬ IsPerfectQC (FurtherTheory.unionLocus e) := fun h =>
  FurtherTheory.not_isCardinalCompact_structureSheaf_union he hsep
    (isCardinalCompact_structureSheaf k h)

/-- The idempotent of the first `n` factors of a countable product of copies of the integers. -/
def initialFactors (n : ℕ) : ℕ → ULift.{u} ℤ :=
  fun i => if i < n then 1 else 0

/-- The first `i` factors are among the first `j` for `i < j`. -/
theorem initialFactors_mul (i j : ℕ) (h : i < j) :
    initialFactors.{u} j * initialFactors i = initialFactors i :=
  funext fun m => by
    by_cases hm : m < i
    · simp [initialFactors, hm, hm.trans h]
    · simp [initialFactors, hm]

/-- The integers, at a factor of the countable product. -/
noncomputable def factorAlgebra (i : ℕ) : CommAlgCat.{u} (ℕ → ULift.{u} ℤ) :=
  let _ : Algebra (ℕ → ULift.{u} ℤ) (ULift.{u} ℤ) :=
    (Pi.evalRingHom (fun _ => ULift.{u} ℤ) i).toAlgebra
  CommAlgCat.of (ℕ → ULift.{u} ℤ) (ULift.{u} ℤ)

/-- Some derived stack with affine diagonal is no perfect stack. -/
theorem exists_isDerivedStack_hasAffineDiagonal_not_isPerfectQC :
    ∃ Y : Prestack (ℕ → ULift.{u} ℤ), IsDerivedStack Y.obj ∧ HasAffineDiagonal Y.proj ∧
      ¬ IsPerfectQC Y :=
  ⟨FurtherTheory.unionLocus initialFactors,
    FurtherTheory.isDerivedStack_unionLocus initialFactors_mul,
    FurtherTheory.hasAffineDiagonal_unionLocus _,
    not_isPerfectQC_unionLocus initialFactors_mul fun i =>
      ⟨factorAlgebra i, inferInstanceAs (Nontrivial (ULift.{u} ℤ)),
        (if_neg (lt_irrefl i) : initialFactors i i = 0),
        i + 1, (if_pos (Nat.lt_succ_self i) : initialFactors (i + 1) i = 1)⟩⟩

variable {k} in
/-- Over a `ℚ`-algebra the two models of quasi-coherent sheaves give the same notion: along a
symmetric monoidal equivalence of the sheaves over simplicial points with those over dg points,
a perfect stack in the dg model is perfect. -/
theorem isPerfectQC_of_isPerfectStack [Algebra ℚ k] {Y : Prestack k}
    {F : (QCTensor Y : SSet.{u + 1}) ⟶ QCohTensor Y}
    {G : (QCohTensor Y : SSet.{u + 1}) ⟶ QCTensor Y}
    (hF : IsSymMonFunctor (qcProj Y) (qcohProj Y) F)
    (hG : IsSymMonFunctor (qcohProj Y) (qcProj Y) G)
    (he : InfinityCat.IsEquivalence (InfinityCat.underlyingMap F hF.1))
    (hGF : ∀ x : (QC Y : SSet.{u + 1}) _⦋0⦌,
      Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (QC Y : SSet.{u + 1})) x ≅
        Truncated.HomotopyCategory.mk
          ((InfinityCat.underlyingMap G hG.1).app _ ((InfinityCat.underlyingMap F hF.1).app _ x))))
    (h : IsPerfectStack Y) : IsPerfectQC Y := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcProj Y, SimplicialQCohSanity.isSymmetricMonoidal_qcProj Y⟩
  let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj Y,
      isSymmetricMonoidal_qcohProj (DerivedGeometry.isCoCartesianFamily_moduleFamilyProj k) Y⟩
  refine isPerfectQC_of_isCompactlyGenerated h.1
    ⟨he.1, (he.isPresentableRelativeTo_iff _).2 h.2.1.2⟩ fun x => ?_
  rw [← he.isCardinalCompact_iff, h.2.2.1]
  refine ⟨fun hx => ?_, Operators.isDualisable_map (C := C) (D := D) hF⟩
  obtain ⟨i⟩ := hGF x
  obtain ⟨y, ⟨p⟩⟩ := (Operators.isDualisable_iff_exactPairing (C := C)).1
    (Operators.isDualisable_map (C := D) (D := C) hG hx)
  exact (Operators.isDualisable_iff_exactPairing (C := C)).2
    ⟨y, ⟨@exactPairingCongrLeft _ _ _ _ _ _ p ((Operators.underlyingToColours C).mapIso i)⟩⟩

end DerivedGeometry.Prestack.SimplicialPerfectStackSanity
