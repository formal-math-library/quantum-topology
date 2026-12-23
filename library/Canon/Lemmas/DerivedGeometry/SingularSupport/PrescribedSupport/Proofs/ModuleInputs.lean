import Canon.Bridge.Proofs.DerivedGeometry.ModuleShift
import Canon.DerivedGeometry.DG.CoherentModules
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.FiniteHomology.Bounded
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentObjects
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectSupport
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.Stable.CofibreDiagrams

/-!
# Coherent modules in the homotopy category of modules

Over a semifree algebra with finite type `H₀` and differentials perfect of Tor amplitude `[0, 1]`
the shifts of the unit are coherent with singular support in the zero section, coherent objects
are closed under retracts in the homotopy category, and a coherent module with singular support
in the zero section lies in every triangulated subcategory closed under retracts that contains
the unit: it is perfect, so a retract of a module built from the shifts of the unit by cones.

## Main results

* `DerivedGeometry.isCoherent_and_mapSupport_subset_shift_unit`;
* `DerivedGeometry.mem_coherentModuleObjects_iff`,
  `DerivedGeometry.mem_coherentModuleObjects_of_retract`;
* `DerivedGeometry.prop_moduleObject_of_mapSupport_subset_zeroSection`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat InfinityFoundations Pretriangulated

noncomputable section

namespace DerivedGeometry

open DGModule (homClass homCycleOfHom homComp homId homCycles)

section Classes

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [Algebra ℚ k] in
/-- An object is coherent exactly when its module is. -/
theorem mem_coherentModuleObjects_iff (x : (moduleCategory R) _⦋0⦌) :
    x ∈ coherentModuleObjects R ↔ (moduleOf R x).toDGModule.IsCoherent := by
  rw [coherentModuleObjects, Set.mem_ofPred_eq, tupleOf_moduleCategoryIncl R x]
  exact ⟨fun h => h (⟨0, Nat.one_pos⟩ : Fin 1), fun h _ => h⟩

/-- Coherent objects are closed under retracts in the homotopy category of modules. -/
theorem mem_coherentModuleObjects_of_retract {x y : (moduleCategory R) _⦋0⦌}
    (r : Retract (hoObj x) (hoObj y)) (hy : y ∈ coherentModuleObjects R) :
    x ∈ coherentModuleObjects R := by
  obtain ⟨g, h, hgh⟩ := exists_maps_of_retract r
  exact (mem_coherentModuleObjects_iff x).2
    (DGModule.IsCoherent.of_maps g h hgh ((mem_coherentModuleObjects_iff y).1 hy))

/-- A retraction up to homotopy of modules gives one in the homotopy category. -/
theorem nonempty_retract_of_homClass {P Q : SemifreeModule R.1.obj}
    (i : homCycles P.toDGModule Q.toDGModule 0) (r : homCycles Q.toDGModule P.toDGModule 0)
    (h : homComp (add_zero 0) (homClass r) (homClass i) = homId P.toDGModule) :
    Nonempty (Retract (hoObj (moduleObject R P)) (hoObj (moduleObject R Q))) :=
  ⟨{ i := Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) i).toTruncated
     r := Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) r).toTruncated
     retract := (homMk_chainMapEdge_comp i r).trans ((homMk_chainMapEdge_eq_iff.2
      ((DGModule.homComp_homClass (add_zero 0) r i).symm.trans
        (h.trans (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl)))))).trans
      homMk_chainMapEdge_id) }⟩

/-- Maps composing to the identity give a retraction in the homotopy category. -/
theorem nonempty_retract_of_comp {P Q : SemifreeModule R.1.obj}
    (s : P.toDGModule ⟶ Q.toDGModule) (r : Q.toDGModule ⟶ P.toDGModule) (h : s ≫ r = 𝟙 _) :
    Nonempty (Retract (hoObj (moduleObject R P)) (hoObj (moduleObject R Q))) :=
  nonempty_retract_of_homClass (homCycleOfHom s) (homCycleOfHom r)
    ((DGModule.homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext
      (AddMonoidHom.ext fun x => congrArg (fun m => m.toLinearMap x) h))))

/-- A module on one generator without differential is the free one, up to a retraction. -/
theorem nonempty_retract_of_unique (M N : SemifreeModule R.1.obj) [Subsingleton M.basis]
    (a : M.basis → N.basis) (b : N.basis → M.basis) (hM : ∀ i, M.differential i = 0)
    (hN : ∀ j, N.differential j = 0) (hd : ∀ i, N.degree (a i) = M.degree i)
    (hd' : ∀ j, M.degree (b j) = N.degree j) :
    Nonempty (Retract (hoObj (moduleObject R M)) (hoObj (moduleObject R N))) := by
  let g := SemifreeModule.mapBasis (M := M) (M' := N) a hd fun i => by
    rw [hN, hM]
    exact Finsupp.mapDomain_zero.symm
  let g' := SemifreeModule.mapBasis (M := N) (M' := M) b hd' fun j => by
    rw [hN, hM]
    exact Finsupp.mapDomain_zero.symm
  refine nonempty_retract_of_comp g g' (M.hom_ext fun i => ?_)
  exact ((congrArg g'.toLinearMap (SemifreeModule.mapBasis_gen (M := M) (M' := N) a hd _ i)).trans
    (SemifreeModule.mapBasis_gen (M := N) (M' := M) b hd' _ (a i))).trans
      (congrArg (fun c => (M.gen c).val) (Subsingleton.elim _ i))

end Classes

/-- The algebras of the subtype are semifree. -/
private local instance {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    Fact (IsSemifree R.1) :=
  ⟨R.2⟩

variable {k : Type u} [Field k] [CharZero k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
  [Algebra.FiniteType k R.1.zeroHomology]
  (hA : (DG.differentials R.1).IsPerfectOfTorAmplitude 0 1)

include hA

/-- The algebra is coherent over itself. -/
theorem isCoherent_self : (DGModule.self R.1.obj).IsCoherent :=
  isCoherent_self_of_isPerfectOfTorAmplitude (FreeGenerators.nonempty_of_isSemifree R.2).some hA

/-- The unit is coherent. -/
theorem isCoherent_unit : (SemifreeModule.unit R.1.obj).toDGModule.IsCoherent :=
  SemifreeModule.isCoherent_unit (isCoherent_self R hA)

/-- **The shifts of the unit are coherent with singular support in the zero section.** -/
theorem isCoherent_and_mapSupport_subset_shift_unit (n : ℤ) :
    ((SemifreeModule.unit R.1.obj).shift n).toDGModule.IsCoherent ∧
      DG.mapSupport ((SemifreeModule.unit R.1.obj).shift n) ⊆ DG.zeroSectionLocus R.1 :=
  have : IsNoetherianRing R.1.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have : Finite ((SemifreeModule.unit R.1.obj).shift n).basis :=
    inferInstanceAs (Finite PUnit.{u + 1})
  SemifreeModule.isCoherent_and_mapSupport_subset_of_finite (isCoherent_self R hA) _

omit hA [Algebra.FiniteType k R.1.zeroHomology]

variable {R} [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
  [Preadditive (hoFunctor.obj (moduleCategory R))]
  [HasZeroObject (hoFunctor.obj (moduleCategory R))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive]
  [Pretriangulated (hoFunctor.obj (moduleCategory R))]
  (φ : SuspensionIso (moduleCategory R) (shiftFunctor (hoFunctor.obj (moduleCategory R)) (1 : ℤ)))
  (hdist : ∀ T : Triangle (hoFunctor.obj (moduleCategory R)),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
  (Q : ObjectProperty (hoFunctor.obj (moduleCategory R))) [Q.IsTriangulated]
  [Q.IsStableUnderRetracts]

include hdist in
/-- A triangulated subcategory contains the cone of a map between two of its modules. -/
theorem prop_moduleObject_cone {M N : SemifreeModule R.1.obj}
    (f : M.toDGModule ⟶ N.toDGModule) (hM : Q (hoObj (moduleObject R M)))
    (hN : Q (hoObj (moduleObject R N))) :
    Q (hoObj (moduleObject R (SemifreeModule.cone f))) := by
  have := quasicategory_moduleCategory R
  obtain ⟨q, e, hq⟩ := M.exists_isCellQuotient_cone f
  obtain ⟨z, h₀₁, hpo, h₀₀, h₁₀, h₁₁⟩ := exists_nullPushout_quotient hq
  obtain ⟨D, hD, hz⟩ :=
    exists_cofibreDiagram_of_square (isStableCategory_moduleCategory R) z h₀₁ hpo
  obtain ⟨i⟩ := nonempty_shift_one_iso φ M
  have hv : ∀ (a : Fin 2) (b : Fin 2),
      D.app _ (cofiberShapeVertex a.castSucc b) = z.app _ (unitSquareVertex a b) := fun a b => by
    rw [← hz]
    exact congrArg (D.app _) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; fin_cases a <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have h₂ := Q.ext_of_isTriangulatedClosed₂ _ ((hdist _).2 ⟨D, hD, ⟨Iso.refl _⟩⟩)
    (show Q (hoObj (D.app _ (cofiberShapeVertex 0 0))) from
      ((hv 0 0).trans h₀₀).symm ▸ hN)
    (show Q (hoObj (D.app _ (cofiberShapeVertex 1 1))) from
      ((hv 1 1).trans h₁₁).symm ▸ Q.prop_of_iso i (Q.le_shift (1 : ℤ) _ hM))
  exact ((hv 1 0).trans h₁₀) ▸ h₂

include φ in
/-- A triangulated subcategory with the unit has every free module on one generator. -/
theorem prop_moduleObject_free (hQ : Q (hoObj (moduleObject R (SemifreeModule.unit R.1.obj))))
    (n : ℤ) :
    Q (hoObj (moduleObject R (SemifreeModule.free R.1.obj fun _ : PUnit.{u + 1} => n))) := by
  let F : ℤ → SemifreeModule R.1.obj := fun m =>
    SemifreeModule.free R.1.obj fun _ : PUnit.{u + 1} => m
  have hF : ∀ m i, (F m).differential i = 0 := fun _ _ => rfl
  have : ∀ m, Subsingleton (F m).basis := fun _ => inferInstanceAs (Subsingleton PUnit.{u + 1})
  have hS : ∀ m l i, ((F m).shift l).differential i = 0 := fun m l i => by
    show ((l.negOnePow : ℤˣ) : ℤ) • (F m).suspend l ((F m).differential i) = 0
    exact (congrArg (_ • ·) (map_zero ((F m).suspend l))).trans (smul_zero _)
  have step : ∀ m l, Q (hoObj (moduleObject R ((F m).shift l))) →
      Q (hoObj (moduleObject R (F (m + l)))) := fun m l h => by
    obtain ⟨r⟩ := nonempty_retract_of_unique (F (m + l)) ((F m).shift l) id id (hF _) (hS m l)
      (fun _ => rfl) fun _ => rfl
    exact Q.prop_of_retract r h
  induction n using Int.induction_on with
  | zero =>
    obtain ⟨r⟩ := nonempty_retract_of_unique (F 0) (SemifreeModule.unit R.1.obj) id id (hF _)
      (fun _ => rfl) (fun _ => rfl) fun _ => rfl
    exact Q.prop_of_retract r hQ
  | succ m ih =>
    obtain ⟨i⟩ := nonempty_shift_one_iso φ (F m)
    exact step m 1 (Q.prop_of_iso i (Q.le_shift (1 : ℤ) _ ih))
  | pred m ih =>
    obtain ⟨i⟩ := nonempty_shift_neg_one_iso φ (F (-(m : ℤ)))
    exact step (-(m : ℤ)) (-1) (Q.prop_of_iso i (Q.le_shift (-1 : ℤ) _ ih))

include hdist in
/-- A triangulated subcategory closed under retracts with the unit has every module on finitely
many generators. -/
theorem prop_moduleObject_of_finite
    (hQ : Q (hoObj (moduleObject R (SemifreeModule.unit R.1.obj))))
    (F : SemifreeModule R.1.obj) [Finite F.basis] : Q (hoObj (moduleObject R F)) := by
  have := quasicategory_moduleCategory R
  induction F using SemifreeModule.finiteCells_induction with
  | empty F hF =>
    exact Q.prop_of_isZero (isZero_hoObj_of_isZeroVertex (toModuleCategory_vertexOf F ▸
      isZeroVertex_app_iso (moduleNerveIso R)
        (isZeroVertex_of_isEmpty (Z := (F : (semifreeModules R).Obj)) _ rfl)))
  | free n => exact prop_moduleObject_free φ Q hQ n
  | cone M N f hM hN => exact prop_moduleObject_cone φ hdist Q f hM hN
  | retract M N s r hsr hN =>
    obtain ⟨σ⟩ := nonempty_retract_of_comp (R := R) s r hsr
    exact Q.prop_of_retract σ hN

variable [Algebra.FiniteType k R.1.zeroHomology]

include hA hdist in
/-- **Modules with support in the zero section are generated by the unit.** A triangulated
subcategory closed under retracts with the unit has every coherent module with singular support
in the zero section. -/
theorem prop_moduleObject_of_mapSupport_subset_zeroSection
    (hQ : Q (hoObj (moduleObject R (SemifreeModule.unit R.1.obj))))
    {P : SemifreeModule R.1.obj} (hP : P.toDGModule.IsCoherent)
    (hsupp : DG.mapSupport P ⊆ DG.zeroSectionLocus R.1) :
    Q (hoObj (moduleObject R P)) := by
  have : IsNoetherianRing R.1.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨F, hF, i, hi, r, hr, hd⟩ := P.isPerfect_iff_isRetractOfFinite.1
    ((DG.isPerfect_iff_mapSupport_subset R.2 hA hP).2 hsupp)
  have e : homComp (add_zero 0) (homClass ⟨r, hr⟩) (homClass ⟨i, hi⟩) = homId P.toDGModule := by
    rw [DGModule.homComp_homClass, DGModule.homId, QuotientAddGroup.eq_iff_sub_mem,
      AddSubgroup.mem_addSubgroupOf]
    have h' := neg_mem hd
    rw [neg_sub] at h'
    exact h'
  obtain ⟨ρ⟩ := nonempty_retract_of_homClass (R := R) _ _ e
  have := hF
  exact Q.prop_of_retract ρ (prop_moduleObject_of_finite φ hdist Q hQ F)

end DerivedGeometry

end
