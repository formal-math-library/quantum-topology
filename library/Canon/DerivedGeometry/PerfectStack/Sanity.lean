import Canon.DerivedGeometry.AffineMorphism.Sanity
import Canon.DerivedGeometry.DG.Perfect.Sanity
import Canon.DerivedGeometry.PerfectStack
import Canon.DerivedGeometry.QCoh.Sanity
import Canon.InfinityCat.CompactlyGenerated.Sanity
import Canon.InfinityCat.Dualisable.Sanity
import Canon.InfinityCat.IndCompletionPredicate
import Canon.InfinityCat.TensorPresentable.Sanity
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DGModule.PeriodicResolution
import Canon.Lemmas.DerivedGeometry.PerfectExamples.PointSheaf
import Canon.Lemmas.DerivedGeometry.PerfectStacks.DualisableSheaves
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.FurtherTheory.InfinityCat.IndOfCompactObjects
import Canon.Lemmas.FurtherTheory.SheafColimits.MonoidalProduct
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.FurtherNotions.PerfectStacks.ImperfectSheaf
import Canon.Lemmas.FurtherNotions.PerfectStacks.PerfectNotFinite
import Canon.Lemmas.FurtherNotions.PerfectStacks.ThickClosure
import Canon.Lemmas.SSet.CompactIso
import Mathlib.Algebra.DualNumber

/-!
# Tests for perfect sheaves and perfect stacks

Perfect sheaves:

* `isPerfectObject_iff_forall_isThickClass`: those with values in the smallest class of modules that
  contains the algebra and is closed under shifts, finite colimits and retracts.
* `isPerfectObject_iff_isDualisable`: they are the dualisable sheaves.
* `isPerfectObject_structureSheaf`, `isPerfectObject_pullback`: the structure sheaf and pullbacks.
* `exists_isPerfectObject_not_finite`: over `ℚ × ℚ` some perfect sheaf has no finite resolution.
* `exists_not_isPerfectObject_residueField`: the residue field of the dual numbers is not perfect.

Perfect stacks:

* `isPerfectStack_spec`: affine derived schemes.
* `exists_isPerfectStack_not_isPerfectObject`: the point is a perfect stack with a sheaf that is
  neither perfect nor compact.
* `isPerfectStack_iff`, `isPerfectStack_iff_isIndCompletion`: perfect stacks are the prestacks with
  affine diagonal whose sheaves are compactly generated with the dualisable ones as the compact
  ones, and those whose sheaves are the ind-completion of the perfect ones.
* `exists_isDerivedStack_hasAffineDiagonal_not_isPerfectStack`: a derived stack with affine diagonal
  whose structure sheaf is not compact.
* `exists_not_isPerfectStack`: two disjoint points over every algebra have no affine diagonal.
* `isPerfectStack_of_isEmpty`: a prestack without points is a perfect stack, its sheaves being a
  point.
-/

namespace DerivedGeometry.PerfectStackSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- A prestack with two points over every algebra has a diagonal that is not affine. -/
theorem exists_not_hasAffineDiagonal : ∃ Y : Prestack k, ¬ HasAffineDiagonal Y.proj := by
  let D : SSet.{u + 1} := HigherCat.discrete.obj (ULift.{u + 1} Bool)
  have hL : leftFibrations (fst (animatedAlgebras k) D) := by
    rintro _ _ _ ⟨i, hi⟩
    refine ⟨fun {f g} sq => ?_⟩
    obtain ⟨c, hc⟩ := HigherCat.discrete_horn_const _ i (f ≫ snd _ _)
    refine ⟨⟨{ l := lift g (SSet.const (Y := D) c), fac_left := ?_, fac_right := lift_fst _ _ }⟩⟩
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, sq.w]
    · rw [Category.assoc, lift_snd, hc]
  obtain ⟨A⟩ : Nonempty ((animatedAlgebras k) _⦋0⦌) := ⟨animatedAlgebras.ofAlgebra (k := k) k⟩
  refine ⟨⟨Over.mk (fst (animatedAlgebras k) D), hL⟩, fun h => ?_⟩
  obtain ⟨z, ⟨e⟩, ⟨e'⟩⟩ := AffineMorphismSanity.exists_upperBound_of_hasAffineDiagonal h
    ((A, ⟨false⟩) : (animatedAlgebras k ⊗ D : SSet.{u + 1}) _⦋0⦌) (A, ⟨true⟩) rfl
  have hf : ∀ {a b : (animatedAlgebras k ⊗ D : SSet.{u + 1}) _⦋0⦌} (e : Edge a b),
      a.2 = b.2 := fun {a b} e =>
    have h₁ : e.edge.2 = a.2 := congrArg Prod.snd e.src_eq
    have h₂ : e.edge.2 = b.2 := congrArg Prod.snd e.tgt_eq
    h₁.symm.trans h₂
  exact Bool.false_ne_true (congrArg ULift.down ((hf e).trans (hf e').symm))

/-- The value of a quasi-coherent sheaf at a point is a single module. -/
theorem card_eq_one {Y : Prestack k} (x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (tupleOf ((Prestack.evaluation Y y ≫ (Mod _).ι).app _ x.1)).index.card = 1 := by
  have h1 := (QCohSanity.evaluation_vertex Y x.1 y).2.2
  rw [(QCohSanity.mem_QCoh_iff Y x.1).1 x.2] at h1
  exact congrArg (fun F : ComposableArrows InfinityCat.FinPtd.{u + 1} 0 => (F.obj 0).card) h1

/-- The structure sheaf is perfect. -/
theorem isPerfectObject_structureSheaf (Y : Prestack k) :
    Prestack.IsPerfectObject Y (Prestack.structureSheaf Y) := by
  intro y
  obtain ⟨R, hR⟩ := Prestack.tupleOf_evaluation_structureSheaf Y y
  rw [hR]
  intro a
  have : Finite (SemifreeModule.unit R.1.obj).basis := inferInstanceAs (Finite PUnit.{u + 1})
  exact PerfectSanity.isPerfect_toDGModule _

/-- A pullback of a perfect sheaf is perfect. -/
theorem isPerfectObject_pullback {X Y : Prestack k} (f : X ⟶ Y)
    (x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) (hx : Prestack.IsPerfectObject Y x) :
    Prestack.IsPerfectObject X ((Prestack.underlyingPullback f).app _ x) := by
  intro z
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (QCohSanity.pullback_evaluation f z) (op ⦋0⦌)) x.1
  have hz := hx ((Prestack.dgPointsMap f).app _ z)
  generalize (Prestack.evaluation Y ((Prestack.dgPointsMap f).app _ z) ≫ (Mod _).ι).app _ x.1 = v
    at h hz
  rw [NatTrans.comp_app_apply] at h
  intro a
  have h' : (Prestack.evaluation X z ≫ (Mod _).ι).app _
      ((Prestack.pullback f).app _ x.1) = v := h
  revert a
  show ∀ a, ((tupleOf ((Prestack.evaluation X z ≫ (Mod _).ι).app _
    ((Prestack.pullback f).app _ x.1))).obj a).toDGModule.IsPerfect
  rw [h']
  exact hz

/-- On a prestack without points every sheaf is perfect. -/
theorem isPerfectObject_of_isEmpty (Y : Prestack k) (hY : ∀ n, IsEmpty (Y.points _⦋n⦌))
    (x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prestack.IsPerfectObject Y x :=
  fun y => (hY 0).elim y.1.1

/-- On the point over a nonzero ring some sheaf is not perfect. -/
theorem exists_not_isPerfectObject_point [Nontrivial k] :
    ∃ x : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
      ¬ Prestack.IsPerfectObject (Prestack.point k) x := by
  obtain ⟨x, y, h⟩ := Prestack.exists_sheaf_point_tupleOf
    (SemifreeModule.free (groundSemifree k).1.obj (fun _ : ULift.{u} ℕ => (0 : ℤ)))
  refine ⟨x, fun hx => ?_⟩
  have hP := hx y
  rw [h] at hP
  have hd : ∀ n ≠ 0, (groundSemifree k).1.obj.deg n = ⊥ := fun n hn => if_neg hn
  exact PerfectSanity.not_isPerfect_free_infinite _ (hd 1 one_ne_zero) (one_ne_zero (α := k)) (hP 0)

/-- In a perfect stack the structure sheaf is dualisable and compact. -/
theorem isCompact_structureSheaf {Y : Prestack k} (hY : Prestack.IsPerfectStack Y) :
    SSet.IsCardinalCompact Cardinal.aleph0.{u} (Prestack.structureSheaf Y) ∧
      InfinityCat.IsDualisable (Prestack.qcohProj Y) (Prestack.structureSheaf Y) :=
  have h := (hY.2.2.2 _).2 (isPerfectObject_structureSheaf Y)
  ⟨(hY.2.2.1 _).2 h, h⟩

/-- In a perfect stack the perfect sheaves are the compact ones. -/
theorem isPerfectObject_iff_isCompact {Y : Prestack k} (hY : Prestack.IsPerfectStack Y)
    (x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    Prestack.IsPerfectObject Y x ↔ SSet.IsCardinalCompact Cardinal.aleph0.{u} x :=
  ((hY.2.2.1 x).trans (hY.2.2.2 x)).symm

/-- Some prestack, with two points over every algebra, is no perfect stack. -/
theorem exists_not_isPerfectStack :
    ∃ Y : Prestack k, ¬ HasAffineDiagonal Y.proj ∧ ¬ Prestack.IsPerfectStack Y := by
  obtain ⟨Y, hY⟩ := exists_not_hasAffineDiagonal (k := k)
  exact ⟨Y, hY, fun h => hY h.1⟩

section Empty

open InfinityCat

/-- On a prestack without points the sheaves are a point. -/
theorem nonempty_iso_point_of_isEmpty (Y : Prestack k) (hY : ∀ n, IsEmpty (Y.points _⦋n⦌)) :
    Nonempty ((Prestack.QCoh Y : SSet.{u + 1}) ≅ Δ[0]) := by
  have hK : ∀ d, IsEmpty ((Prestack.dgPoints Y : SSet.{u + 1}).obj d) := fun d =>
    ⟨fun x => (hY d.unop.len).false x.1.1⟩
  obtain ⟨v, hv, -⟩ := QCohSanity.existsUnique_vertex_of_isEmpty Y hY (NFin.pt.{u + 1} 1)
  let v' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌ := ⟨v, (QCohSanity.mem_QCoh_iff Y v).2 hv⟩
  refine ⟨⟨stdSimplex.isTerminalObj₀.from _, SSet.const v', ?_,
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have hsub : ∀ {Z : SSet.{u + 1}} (f g : Z ⟶ ((ihom (Prestack.dgPoints Y : SSet.{u + 1})).obj
      (moduleFamily k))), f = g := fun f g =>
    MonoidalClosed.uncurry_injective (by ext d x; exact (hK d).elim x.1)
  rw [← cancel_mono (Prestack.QCoh Y).ι, ← cancel_mono (Prestack.QCohTensor Y).ι]
  refine CartesianMonoidalCategory.hom_ext _ _ (hsub _ _) ?_
  have h := InfinityCat.fibre_ι_comp (Prestack.qcohProj Y) (NFin.pt.{u + 1} 1)
  simp only [Category.id_comp, Category.assoc]
  rw [show (Prestack.QCoh Y).ι ≫ (Prestack.QCohTensor Y).ι ≫ snd _ _ = _ from h]
  simp

/-- Example: a prestack without points is a perfect stack. -/
theorem isPerfectStack_of_isEmpty (Y : Prestack k) (hY : ∀ n, IsEmpty (Y.points _⦋n⦌)) :
    Prestack.IsPerfectStack Y := by
  obtain ⟨e⟩ := nonempty_iso_point_of_isEmpty Y hY
  have : Quasicategory (Prestack.QCoh Y : SSet.{u + 1}) := InfinityCat.quasicategory_of_iso e.symm
  have hc : InfinityCat.IsCompactlyGenerated.{u} (Prestack.QCoh Y : SSet.{u + 1}) :=
    ⟨inferInstance, TensorPresentableSanity.isPresentableRelativeTo_of_iso e.symm
      CompactlyGeneratedSanity.isCompactlyGenerated_point.2⟩
  have hs : ∀ a b : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌, a = b := fun a b =>
    (e.app (op ⦋0⦌)).toEquiv.injective (Subsingleton.elim _ _)
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨(Prestack.QCohTensor Y : SSet.{u + 1}),
    Prestack.qcohProj Y,
    Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩
  obtain ⟨t, ht⟩ := DualisableTests.exists_isDualisable C
  have hd : ∀ x, InfinityCat.IsDualisable (Prestack.qcohProj Y) x := fun x => hs t x ▸ ht
  refine ⟨fun y => (hY 0).elim y.1.1, hc, fun x => iff_of_true ?_ (hd x),
    fun x => iff_of_true (hd x) (isPerfectObject_of_isEmpty Y hY x)⟩
  exact hs (e.symm.hom.app _ (stdSimplex.obj₀Equiv.symm 0)) x ▸
    (SSet.FoundationsSanity.isCardinalCompact_stdSimplex_zero _ _).app_of_iso e.symm

end Empty

section Perfect

open InfinityCat

/-- A class of modules over an algebra that contains the algebra and is closed under shifts, finite
colimits and retracts. -/
structure IsThickClass (v : (DGAlgebra k) _⦋0⦌)
    (Q : Set ((underlying (modProj v) : SSet.{u + 1}) _⦋0⦌)) : Prop where
  unit_mem {x} : IsUnitVertex (modProj v) x.1 → x ∈ Q
  shift_mem {n : ℤ} {x y} : IsShift _ n x y → x ∈ Q → y ∈ Q
  colimit_mem {K : SSet.{u + 1}} [K.Finite] {h : K ⊗ Δ[1] ⟶ _} {x} :
    IsColimitCocone h x → (∀ i, (ι₀ ≫ h).app _ i ∈ Q) → x ∈ Q
  retract_mem {x y} : Retract (hoObj y) (hoObj x) → x ∈ Q → y ∈ Q

/-- The module that a sheaf gives at a dg point. -/
noncomputable def value (Y : Prestack k) (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.QCoh Y : SSet.{u + 1}) ⟶
      underlying (modProj ((Prestack.dgPoints.algebra Y).app _ y)) :=
  InfinityCat.underlyingMap (Prestack.evaluation Y y) (Prestack.evaluation_proj Y y)

/-- Definition 3.1 of the source: a sheaf is perfect exactly when its value at every dg point lies
in the smallest class of modules that contains the algebra and is closed under shifts, finite
colimits and retracts. -/
theorem isPerfectObject_iff_forall_isThickClass (Y : Prestack k)
    (x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prestack.IsPerfectObject Y x ↔
      ∀ y Q, IsThickClass ((Prestack.dgPoints.algebra Y).app _ y) Q → (value Y y).app _ x ∈ Q := by
  refine forall_congr' fun y => ?_
  suffices key : ∀ (v : (DGAlgebra k) _⦋0⦌) (F : (Prestack.QCohTensor Y : SSet.{u + 1}) ⟶ Mod v)
      (hF : F ≫ modProj v = Prestack.qcohProj Y),
      (∀ a, ((tupleOf ((F ≫ (Mod v).ι).app _ x.1)).obj a).toDGModule.IsPerfect) ↔
        ∀ Q, IsThickClass v Q → (InfinityCat.underlyingMap F hF).app _ x ∈ Q from
    key _ _ (Prestack.evaluation_proj Y y)
  intro v F hF
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  obtain ⟨M, hM⟩ := exists_eq_moduleObject (R := R) ((InfinityCat.underlyingMap F hF).app _ x)
  rw [hM, show (F ≫ (Mod (algebraVertex R)).ι).app _ x.1 =
    (moduleCategoryIncl R).app _ (moduleObject R M) from congrArg
      ((moduleCategoryIncl R).app _) hM]
  refine Iff.trans ⟨fun h => h (0 : Fin 1), fun h _ => h⟩
    ((FurtherNotions.PerfectModules.isPerfect_iff_isDualisable M).trans
      (FurtherNotions.PerfectModules.isDualisable_iff_forall_mem.trans
        ⟨fun h Q hQ => h Q hQ.unit_mem hQ.shift_mem hQ.colimit_mem hQ.retract_mem,
          fun h Q h₁ h₂ h₃ h₄ => h Q ⟨h₁, h₂, h₃, h₄⟩⟩))

/-- Proposition 3.6 of the source: the perfect sheaves are the dualisable ones. -/
theorem isPerfectObject_iff_isDualisable (Y : Prestack k)
    (x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    Prestack.IsPerfectObject Y x ↔ IsDualisable (Prestack.qcohProj Y) x :=
  ⟨Prestack.isDualisable_of_isPerfectObject Y
    fun _ _ h => FurtherNotions.isDualisable_of_isRetractOfFinite h,
    Prestack.isPerfectObject_of_isDualisable Y⟩

/-- A retract of a perfect sheaf is perfect. -/
theorem isPerfectObject_of_retract {Y : Prestack k} {x z : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (hoObj x) (hoObj z)) (hz : Prestack.IsPerfectObject Y z) :
    Prestack.IsPerfectObject Y x := by
  rw [isPerfectObject_iff_forall_isThickClass] at hz ⊢
  exact fun y Q hQ => hQ.retract_mem
    (r.map (Truncated.mapHomotopyCategory ((truncation 2).map (value Y y)))) (hz y Q hQ)

/-- Some perfect sheaf has a value that no semifree module on finitely many generators resolves:
perfect modules are retracts of such modules. -/
theorem exists_isPerfectObject_not_finite :
    ∃ x : (Prestack.QCoh (Prestack.point (ULift.{u} (ℚ × ℚ))) : SSet.{u + 1}) _⦋0⦌,
      Prestack.IsPerfectObject _ x ∧ ∃ y, ∀ a F, Finite F.basis → ¬ DGModule.IsSemifreeResolution F
        ((tupleOf ((Prestack.evaluation _ y ≫ (Mod _).ι).app _ x.1)).obj a).toDGModule := by
  refine FurtherNotions.exists_isPerfectObject_not_finite (e := ULift.up (1, 0)) ?_ ?_ ?_
  · exact congrArg ULift.up (Prod.ext (mul_one _) (mul_zero _))
  · exact fun h => one_ne_zero (α := ℚ) (congrArg (fun z => z.down.1) h)
  · exact fun h => zero_ne_one (α := ℚ) (congrArg (fun z => z.down.2) h)

/-- On a prestack with an initial dg point, such as an affine derived scheme, a sheaf is perfect as
soon as its value there is. -/
theorem isPerfectObject_iff_of_isStronglyInitial {Y : Prestack k}
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prestack.IsPerfectObject Y x ↔
      ∀ a, ((tupleOf ((Prestack.evaluation Y y ≫ (Mod _).ι).app _ x.1)).obj
        a).toDGModule.IsPerfect :=
  ⟨fun h => h y, FurtherNotions.isPerfectObject_of_isStronglyInitial Y hy⟩

/-- The rational numbers, as an algebra over the dual numbers. -/
noncomputable def residueAlgebra : CommDGAlgCat.{0} (DualNumber ℚ) :=
  let _ : Algebra (DualNumber ℚ) ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.toAlgebra
  .ofAlgebra (DualNumber ℚ) ℚ

/-- The residue field of the dual numbers, as a module over them. -/
noncomputable def residueField : DGModule (groundSemifree (DualNumber ℚ)).1.obj :=
  .restrictScalars (fromGround residueAlgebra).hom (.self _)

/-- The residue field of the dual numbers is a sheaf on their spectrum that is not perfect. -/
theorem exists_not_isPerfectObject_residueField :
    ∃ (M : SemifreeModule (groundSemifree (DualNumber ℚ)).1.obj)
      (x : (Prestack.QCoh (Prestack.point (DualNumber ℚ)) : SSet.{1}) _⦋0⦌)
      (y : (Prestack.dgPoints (Prestack.point (DualNumber ℚ)) : SSet.{1}) _⦋0⦌),
      tupleOf ((Prestack.evaluation _ y ≫ (Mod _).ι).app _ x.1) =
          ⟨groundSemifree (DualNumber ℚ), InfinityCat.FinPtd.of 1, fun _ => M⟩ ∧
        DGModule.IsSemifreeResolution M residueField ∧ ¬ Prestack.IsPerfectObject _ x := by
  have hA : ∀ n ≠ 0, (groundSemifree (DualNumber ℚ)).1.obj.deg n = ⊥ := fun n hn => if_neg hn
  have hB : ∀ n ≠ 0, residueAlgebra.obj.deg n = ⊥ := fun n hn => if_neg hn
  let φ := (fromGround residueAlgebra).hom
  let t : DualNumber ℚ := DualNumber.eps
  have hφ : ∀ a : DualNumber ℚ, φ.toAlgHom a = a.fst := φ.toAlgHom.commutes
  have hker : ∀ a : DualNumber ℚ, a.fst = 0 ↔ ∃ b : DualNumber ℚ, b * t = a := fun a =>
    ⟨fun h => ⟨.inl a.snd, TrivSqZeroExt.ext (by simp [t, h]) (by simp [t])⟩, by
      rintro ⟨b, rfl⟩
      simp [t]⟩
  have hann : ∀ a : DualNumber ℚ, a * t = 0 ↔ a.fst = 0 := fun a =>
    ⟨fun h => by simpa [t] using congrArg TrivSqZeroExt.snd h,
      fun h => TrivSqZeroExt.ext (by simp [t]) (by simp [t, h])⟩
  have hs : Function.Surjective φ.toAlgHom := fun q : ℚ => ⟨.inl q, hφ _⟩
  have hk : ∀ a : DualNumber ℚ, φ.toAlgHom a = 0 ↔ ∃ b : DualNumber ℚ, b * t = a := fun a =>
    (iff_of_eq (congrArg (· = (0 : ℚ)) (hφ a))).trans (hker a)
  have ha : ∀ a : DualNumber ℚ, a * t = 0 ↔ φ.toAlgHom a = 0 := fun a =>
    (hann a).trans (iff_of_eq (congrArg (· = (0 : ℚ)) (hφ a)).symm)
  have : Nontrivial residueAlgebra.obj.carrier := inferInstanceAs (Nontrivial ℚ)
  obtain ⟨f, hf⟩ := PeriodicResolution.exists_quasiIso_periodic hA hB hs hk ha
    DualNumber.eps_mul_eps
  obtain ⟨x, y, h⟩ := Prestack.exists_sheaf_point_tupleOf
    (PeriodicResolution.periodic hA DualNumber.eps_mul_eps)
  refine ⟨_, x, y, h, DGModule.isSemifreeResolution_iff.2 ⟨f, hf⟩, fun hx =>
    PeriodicResolution.not_isPerfect hA hB hs hk ha ?_⟩
  have hP := hx y
  rw [h] at hP
  exact (DGModule.isPerfect_iff_of_quasiIso hf).1 (hP (0 : Fin 1))

/-- Affine derived schemes are perfect stacks. -/
theorem isPerfectStack_spec (A : (animatedAlgebras k) _⦋0⦌) :
    Prestack.IsPerfectStack (Prestack.Spec A) :=
  FurtherNotions.isPerfectStack_spec A

/-- The point is a perfect stack. -/
theorem isPerfectStack_point : Prestack.IsPerfectStack (Prestack.point k) :=
  have ⟨_, hy, _⟩ := Prestack.exists_isStronglyInitial_point (k := k)
  FurtherNotions.isPerfectStack_of_isStronglyInitial
    ((SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst _).isStronglyInitial_app hy)

/-- Over a nonzero ring some perfect stack has a sheaf that is not perfect, though it is compact for
the first uncountable cardinal. -/
theorem exists_isPerfectStack_not_isPerfectObject [Nontrivial k] :
    ∃ Y : Prestack k, Prestack.IsPerfectStack Y ∧ ∃ x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} (Cardinal.aleph 1) x ∧ ¬ Prestack.IsPerfectObject Y x :=
  have ⟨x, hx, h⟩ := FurtherNotions.exists_not_isDualisable_point (k := k)
  ⟨_, isPerfectStack_point, x, hx, fun hp => h ((isPerfectObject_iff_isDualisable _ x).1 hp)⟩

/-- Proposition 3.9 of the source: a prestack with affine diagonal is a perfect stack exactly when
its sheaves are compactly generated with the dualisable ones as the compact ones. -/
theorem isPerfectStack_iff {Y : Prestack k} (hd : HasAffineDiagonal Y.proj) :
    Prestack.IsPerfectStack Y ↔
      InfinityCat.IsCompactlyGenerated.{u} (Prestack.QCoh Y : SSet.{u + 1}) ∧
        ∀ x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌,
          SSet.IsCardinalCompact Cardinal.aleph0.{u} x ↔ IsDualisable (Prestack.qcohProj Y) x :=
  ⟨fun h => ⟨h.2.1, h.2.2.1⟩,
    fun h => ⟨hd, h.1, h.2, fun x => (isPerfectObject_iff_isDualisable Y x).symm⟩⟩

/-- On a perfect stack the sheaves are the ind-completion of the perfect ones. -/
theorem isIndCompletion_isPerfectObject {Y : Prestack k} (h : Prestack.IsPerfectStack Y) :
    IsIndCompletion.{u} (InfinityCat.fullSubcomplex (Prestack.QCoh Y : SSet.{u + 1})
      {x | Prestack.IsPerfectObject Y x}).ι :=
  h.2.1.isIndCompletion fun x => (h.2.2.1 x).trans (h.2.2.2 x)

/-- Definition 3.2 of the source, in terms of ind-completions: if the sheaves on a prestack with
affine diagonal are locally small, with a small set of perfect ones up to equivalence, then the
prestack is a perfect stack exactly when they are the ind-completion of the perfect ones. -/
theorem isPerfectStack_iff_isIndCompletion {Y : Prestack k} (hd : HasAffineDiagonal Y.proj)
    (hloc : ∀ a b : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌, ∃ (H : SSet.{u + 1})
      (_ : ∀ n, Small.{u} (H.obj n)) (f : H ⟶ SSet.homSpace (Prestack.QCoh Y : SSet.{u + 1}) a b),
        SSet.IsWeakEquivalence f)
    (S : Set ((Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)) [Small.{u} S]
    (hS : ∀ s ∈ S, Prestack.IsPerfectObject Y s)
    (hS' : ∀ x, Prestack.IsPerfectObject Y x → ∃ s ∈ S, ∃ e : Edge s x, IsInvertibleEdge e) :
    Prestack.IsPerfectStack Y ↔ IsIndCompletion.{u} (InfinityCat.fullSubcomplex
      (Prestack.QCoh Y : SSet.{u + 1}) {x | Prestack.IsPerfectObject Y x}).ι := by
  refine ⟨isIndCompletion_isPerfectObject, fun h => (isPerfectStack_iff hd).2
    ⟨isCompactlyGenerated_of_isIndCompletion h
      (FurtherTheory.SheafColimits.isCocomplete_qcoh Y) hloc hS hS', fun x =>
        ⟨fun hx => ?_, fun hx => ?_⟩⟩⟩
  · obtain ⟨a, ⟨r⟩⟩ := h.exists_retract hx
    exact (isPerfectObject_iff_isDualisable Y _).1 (isPerfectObject_of_retract r
      ((vertex_mem_fullSubcomplex_iff _).1 a.2))
  · obtain ⟨-, -, -, -, hc, -⟩ := h
    exact hc ⟨x, (vertex_mem_fullSubcomplex_iff _).2 ((isPerfectObject_iff_isDualisable Y x).2 hx)⟩

/-- The idempotent of the first `n` factors of a countable product of copies of `ℚ`. -/
def initialFactors (n : ℕ) : ℕ → ULift.{u} ℚ :=
  fun i => if i < n then 1 else 0

/-- The first `i` factors are among the first `j` for `i < j`. -/
theorem initialFactors_mul (i j : ℕ) (h : i < j) :
    initialFactors.{u} j * initialFactors i = initialFactors i :=
  funext fun m => by
    by_cases hm : m < i
    · simp [initialFactors, hm, hm.trans h]
    · simp [initialFactors, hm]

/-- The rational numbers, at a factor of the countable product. -/
noncomputable def factorAlgebra (i : ℕ) : CommAlgCat.{u} (ℕ → ULift.{u} ℚ) :=
  let _ : Algebra (ℕ → ULift.{u} ℚ) (ULift.{u} ℚ) :=
    (Pi.evalRingHom (fun _ => ULift.{u} ℚ) i).toAlgebra
  CommAlgCat.of (ℕ → ULift.{u} ℚ) (ULift.{u} ℚ)

/-- Some derived stack with affine diagonal is no perfect stack: the union of the open and closed
points of the spectrum of a countable product of copies of `ℚ` is not quasi-compact, and its
structure sheaf is perfect but not compact. -/
theorem exists_isDerivedStack_hasAffineDiagonal_not_isPerfectStack :
    ∃ Y : Prestack (ℕ → ULift.{u} ℚ), IsDerivedStack Y.obj ∧ HasAffineDiagonal Y.proj ∧
      (∃ x, Prestack.IsPerfectObject Y x ∧ ¬ SSet.IsCardinalCompact Cardinal.aleph0.{u} x) ∧
        ¬ Prestack.IsPerfectStack Y := by
  have h := FurtherNotions.not_isCardinalCompact_structureSheaf_unionLocus initialFactors_mul fun i =>
    ⟨factorAlgebra i, inferInstanceAs (Nontrivial (ULift.{u} ℚ)),
      (if_neg (lt_irrefl i) : initialFactors i i = 0),
      i + 1, (if_pos (Nat.lt_succ_self i) : initialFactors (i + 1) i = 1)⟩
  have hO := isPerfectObject_structureSheaf (FurtherTheory.unionLocus (initialFactors.{u}))
  exact ⟨FurtherTheory.unionLocus initialFactors,
    FurtherTheory.isDerivedStack_unionLocus initialFactors_mul,
    FurtherTheory.hasAffineDiagonal_unionLocus _, ⟨_, hO, h⟩,
    fun hY => h ((hY.2.2.1 _).2 ((hY.2.2.2 _).2 hO))⟩

end Perfect

end DerivedGeometry.PerfectStackSanity
