import Canon.Lemmas.DerivedGeometry.DGModule.Resolution
import Canon.Lemmas.DerivedGeometry.DGModule.RestrictionLevels

/-!
# The edge of a semifree model of a restriction of scalars

Let `φ : R → S` be a map of semifree algebras, `Y` a tuple of semifree `S`-modules and, at every
position, `q` a map from a semifree `R`-module to the module of `Y` with the scalars restricted
along `φ`.  On every level of forms `q` extends by semilinearity, which gives a map of tuples over
`φ` and the identity of the positions.  When every `q` is an acyclic surjection it is a
quasi-isomorphism at level zero.

## Main definitions and results

* `DerivedGeometry.restrictionHom φ M q`: the map of tuples.
* `DerivedGeometry.isLevelwiseMap_restrictionLevel`: its levels are levelwise extensions of `q`.
* `DerivedGeometry.isQuasiIso_restrictionHom`: it is a quasi-isomorphism at level zero.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {Y : SemifreeTuple k} (φ : R.1 ⟶ Y.alg.1) (M : Fin Y.index.card → SemifreeModule R.1.obj)

/-- The tuple of the given modules, at the positions of `Y`. -/
noncomputable abbrev restrictionTuple : SemifreeTuple k :=
  ⟨R, Y.index, M⟩

variable (q : ∀ a, (M a).toDGModule ⟶ (Y.obj a).toDGModule.restrictScalars φ.hom)

/-- The map of a position, as a map of abelian groups. -/
noncomputable abbrev restrictionMap (a : Fin Y.index.card) :
    (M a).toDGModule.carrier →+ (Y.obj a).toDGModule.carrier :=
  (q a).toLinearMap.toAddMonoidHom

/-- The module of `Y` at one level, over the forms of `R`. -/
noncomputable abbrev restrictionTarget (d : SimplexCategoryᵒᵖ) (a : Fin Y.index.card) :
    DGModule ((tensorForms R.1).obj d).obj :=
  ((Y.obj a).baseChange ((constIncl Y.alg.1).app d).hom).toDGModule.restrictScalars
    (formsMap φ d).hom

/-- The base change of a given module to one level. -/
noncomputable abbrev restrictionSource (d : SimplexCategoryᵒᵖ) (a : Fin Y.index.card) :
    SemifreeModule ((tensorForms R.1).obj d).obj :=
  (M a).baseChange ((constIncl R.1).app d).hom

/-- The value on a generator at one level. -/
noncomputable def restrictionValue (d : SimplexCategoryᵒᵖ) (a : Fin Y.index.card)
    (i : (M a).basis) : (restrictionTarget φ d a).carrier :=
  (Y.obj a).toBaseChange ((constIncl Y.alg.1).app d).hom ((q a).toLinearMap ((M a).gen i).val)

/-- The values on the generators, extended over a level, agree with `q` on the constants. -/
theorem extend_restrictionValue (d : SimplexCategoryᵒᵖ) (a : Fin Y.index.card)
    (z : (M a).basis →₀ R.1.obj.carrier) :
    (restrictionSource M d a).extend (restrictionTarget φ d a) (restrictionValue φ M q d a)
        ((M a).toBaseChange ((constIncl R.1).app d).hom z) =
      (Y.obj a).toBaseChange ((constIncl Y.alg.1).app d).hom ((q a).toLinearMap z) := by
  induction z using Finsupp.induction_linear with
  | zero =>
    exact ((congrArg _ (map_zero _)).trans (map_zero _)).trans
      ((congrArg _ (map_zero (q a).toLinearMap)).trans (map_zero _)).symm
  | add x y hx hy =>
    exact (((congrArg _ (map_add _ x y)).trans (map_add _ _ _)).trans
      (congrArg₂ (· + ·) hx hy)).trans
        ((congrArg _ (map_add (q a).toLinearMap x y)).trans (map_add _ _ _)).symm
  | single i r =>
    have e : (Finsupp.single i r : (M a).basis →₀ R.1.obj.carrier) =
        r • (Finsupp.single i 1 : (M a).basis →₀ R.1.obj.carrier) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    refine Eq.trans ?_ (congrArg _ ((congrArg (q a).toLinearMap e).trans
      (map_smul (q a).toLinearMap r _))).symm
    refine Eq.trans ?_ ((Y.obj a).toBaseChange_smul _ (φ.hom.toAlgHom r) _).symm
    refine Eq.trans (congrArg _ (Finsupp.mapRange_single (hf := map_zero _))) ?_
    refine (Finsupp.linearCombination_single _ _ _).trans ?_
    exact congrArg₂ (fun (s : ((tensorForms Y.alg.1).obj d).obj.carrier)
        (w : ((Y.obj a).baseChange ((constIncl Y.alg.1).app d).hom).toDGModule.carrier) => s • w)
      (congrArg (fun g : R.1 ⟶ (tensorForms Y.alg.1).obj d => g.hom.toAlgHom r)
        (constIncl_formsMap φ d)) rfl

/-- The values have the degrees of the generators. -/
theorem restrictionValue_mem (d : SimplexCategoryᵒᵖ) (a : Fin Y.index.card) (i : (M a).basis) :
    restrictionValue φ M q d a i ∈ (restrictionTarget φ d a).deg ((M a).degree i) :=
  (Y.obj a).toBaseChange_mem _ ((q a).map_mem ((M a).gen_mem i))

/-- The values are compatible with the differentials. -/
theorem d_restrictionValue (d : SimplexCategoryᵒᵖ) (a : Fin Y.index.card) (i : (M a).basis) :
    (restrictionTarget φ d a).d (restrictionValue φ M q d a i) =
      (restrictionSource M d a).extend (restrictionTarget φ d a) (restrictionValue φ M q d a)
        ((restrictionSource M d a).differential i) := by
  refine Eq.trans ?_ (extend_restrictionValue φ M q d a ((M a).differential i)).symm
  refine ((Y.obj a).toBaseChange_d ((constIncl Y.alg.1).app d).hom
    ((q a).toLinearMap ((M a).gen i).val)).symm.trans ?_
  exact congrArg ((Y.obj a).toBaseChange ((constIncl Y.alg.1).app d).hom)
    (((q a).map_d _).symm.trans (congrArg (q a).toLinearMap ((M a).d_gen i)))

/-- The extension of `q` to a level, as a map over the extension of `φ`. -/
noncomputable def restrictionLift (d : SimplexCategoryᵒᵖ) (a : Fin Y.index.card) :
    (restrictionSource M d a).toDGModule ⟶ restrictionTarget φ d a :=
  (restrictionSource M d a).lift (restrictionValue φ M q d a) (restrictionValue_mem φ M q d a)
    (d_restrictionValue φ M q d a)

/-- The extension of `q` to a level, as a map of abelian groups. -/
noncomputable def restrictionLevel (d : SimplexCategoryᵒᵖ) (a : Fin Y.index.card) :
    (((restrictionTuple M).level d).obj a).carrier →+ ((Y.level d).obj a).carrier :=
  (restrictionLift φ M q d a).toLinearMap.toAddMonoidHom

/-- The extension on a multiple of a generator. -/
theorem restrictionLevel_single (d : SimplexCategoryᵒᵖ) (a : Fin Y.index.card) (i : (M a).basis)
    (c : ((tensorForms R.1).obj d).obj.carrier) :
    restrictionLevel φ M q d a
        (Finsupp.single i c : (M a).basis →₀ ((tensorForms R.1).obj d).obj.carrier) =
      (show (Y.level d).alg.obj.carrier from (formsMap φ d).hom.toAlgHom c) •
        (show ((Y.level d).obj a).carrier from restrictionValue φ M q d a i) :=
  Finsupp.linearCombination_single (R := ((tensorForms R.1).obj d).obj.carrier)
    (M := (restrictionTarget φ d a).carrier) (v := restrictionValue φ M q d a) c i

/-- Restrictions keep the constant elements. -/
theorem restrict_toBaseChange {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d') (a : Fin Y.index.card)
    (z : (Y.obj a).basis →₀ Y.alg.1.obj.carrier) :
    Y.restrict f a ((Y.obj a).toBaseChange ((constIncl Y.alg.1).app d).hom z) =
      (Y.obj a).toBaseChange ((constIncl Y.alg.1).app d').hom z :=
  Finsupp.ext fun i => Y.constIncl_map f (z i)

/-- The extensions form a levelwise extension of `q`. -/
theorem isLevelwiseMap_restrictionLevel (a : Fin Y.index.card) :
    IsLevelwiseMap (X := restrictionTuple M) (Y := Y) φ (restrictionMap φ M q a)
      (fun d => restrictionLevel φ M q d a) where
  mem d _ _ h := (restrictionLift φ M q d a).map_mem h
  smul d r u := (restrictionLift φ M q d a).toLinearMap.map_smul r u
  comm_d d u := (restrictionLift φ M q d a).map_d u
  comm_restrict {d d'} f u := by
    induction u using Finsupp.induction_linear with
    | zero =>
      exact ((congrArg (restrictionLevel φ M q d' a) (map_zero _)).trans (map_zero _)).trans
        ((congrArg (Y.restrict f a) (map_zero _)).trans (map_zero _)).symm
    | add x y hx hy =>
      exact ((congrArg (restrictionLevel φ M q d' a) (map_add _ _ _)).trans
        (map_add _ _ _)).trans ((congrArg₂ (· + ·) hx hy).trans
          ((congrArg (Y.restrict f a) (map_add _ _ _)).trans (map_add _ _ _)).symm)
    | single i c =>
      refine (congrArg (restrictionLevel φ M q d' a)
        (Finsupp.mapRange_single (hf := map_zero _))).trans ?_
      refine (restrictionLevel_single φ M q d' a i _).trans ?_
      refine Eq.trans ?_ (congrArg (Y.restrict f a) (restrictionLevel_single φ M q d a i c)).symm
      refine Eq.trans ?_ (Y.restrict_smul f a ((formsMap φ d).hom.toAlgHom c) _).symm
      exact congrArg₂ (fun (s : (Y.level d').alg.obj.carrier)
          (w : ((Y.level d').obj a).carrier) => s • w)
        (congrArg (fun g : (tensorForms R.1).obj d ⟶ (tensorForms Y.alg.1).obj d' =>
          g.hom.toAlgHom c) (formsMap_naturality φ f))
        (restrict_toBaseChange f a _).symm
  constants d x := extend_restrictionValue φ M q d a x

/-- The extensions of `q` at one level, as a map of the operator category. -/
noncomputable def restrictionLevelHom (d : SimplexCategoryᵒᵖ) :
    (restrictionTuple M).level d ⟶ Y.level d where
  algHom := formsMap φ d
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear (formsMap φ d).hom ((restrictionTuple M).level d).obj a
    (ModuleTuple.fibre_id a) ((Y.level d).obj a) (restrictionLevel φ M q d a)
    ((isLevelwiseMap_restrictionLevel φ M q a).mem d)
    ((isLevelwiseMap_restrictionLevel φ M q a).smul d)
    ((isLevelwiseMap_restrictionLevel φ M q a).comm_d d)

/-- The map from the tuple of the given modules to `Y`, as a map of tuples. -/
noncomputable def restrictionHom :
    @Quiver.Hom (moduleTuples k).Obj _ (restrictionTuple M) Y :=
  ⟨{ app := restrictionLevelHom φ M q
     naturality := fun d d' f => by
       refine ModuleTuple.Hom.ext (formsMap_naturality φ f) rfl fun a x => ?_
       show (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _ =
         (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _
       refine congrArg₂ (fun (s : ℤ) w => s • w) rfl ?_
       exact (isLevelwiseMap_restrictionLevel φ M q a).comm_restrict f (x a).val },
    fun d _ => formsIncl_formsMap φ d⟩

/-- A map with one input on an element. -/
theorem single_ofSemilinear {A B : DGAlgCat.{u} k} (χ : A ⟶ B) {p : ℕ} (P : Fin p → DGModule A)
    (a : Fin p) {T : Finset (Fin p)} (hT : T = {a}) (N : DGModule B)
    (f : (P a).carrier →+ N.carrier) (hmem hsmul hd) {n : ℤ} (x : (P a).carrier)
    (hx : x ∈ (P a).deg n) :
    (MultilinearMap.ofSemilinear χ P a hT N f hmem hsmul hd).single a n x hx = f x := by
  show f (DGModule.slot (fun b => (P b).zeroHomog) a ⟨n, x, hx⟩ a).val = f x
  rw [show DGModule.slot (fun b => (P b).zeroHomog) a ⟨n, x, hx⟩ a = ⟨n, x, hx⟩ from
    Function.update_self ..]

namespace IsLevelwiseMap

variable {X : SemifreeTuple k} {a : Fin X.index.card} {b : Fin Y.index.card}
  {ψ : X.alg.1 ⟶ Y.alg.1} {f : (X.obj a).toDGModule.carrier →+ (Y.obj b).toDGModule.carrier}
  {Q : ∀ d, ((X.level d).obj a).carrier →+ ((Y.level d).obj b).carrier}
  (hQ : IsLevelwiseMap ψ f Q) (hf : Function.Surjective f)
  (hker : ∀ (l : ℤ), ∀ x ∈ (X.obj a).toDGModule.deg l,
    f x = 0 → (X.obj a).toDGModule.d x = 0 →
      ∃ y ∈ (X.obj a).toDGModule.deg (l + 1), f y = 0 ∧ (X.obj a).toDGModule.d y = x)

include hQ hf hker

/-- On a point every cycle below is the image of a cycle. -/
theorem exists_cycle_preimage {n : ℤ} {y : ((Y.level (op ⦋0⦌)).obj b).carrier}
    (hy : y ∈ ((Y.level (op ⦋0⦌)).obj b).cycles n) :
    ∃ x ∈ ((X.level (op ⦋0⦌)).obj a).cycles n, Q _ x = y := by
  obtain ⟨v, hv, hvy⟩ := hQ.exists_preimage hf 0 hy.1
  obtain ⟨e, he, hqe, hde⟩ := hQ.exists_primitive_zero hker
    (((X.level (op ⦋0⦌)).obj a).d_mem hv) (by rw [hQ.comm_d, hvy]; exact hy.2)
    (((X.level (op ⦋0⦌)).obj a).d_d v)
  have hve : v - e ∈ ((X.level (op ⦋0⦌)).obj a).deg n := sub_mem hv (by simpa using he)
  refine ⟨v - e, ⟨hve, ?_⟩, by rw [map_sub, hvy, hqe, sub_zero]⟩
  show ((X.level (op ⦋0⦌)).obj a).d (v - e) = 0
  rw [map_sub, hde, sub_self]

/-- On a point a cycle with a boundary as image is a boundary. -/
theorem mem_boundaries {n : ℤ} {x : ((X.level (op ⦋0⦌)).obj a).carrier}
    (hx : x ∈ ((X.level (op ⦋0⦌)).obj a).cycles n)
    (hb : Q _ x ∈ ((Y.level (op ⦋0⦌)).obj b).boundaries n) :
    x ∈ ((X.level (op ⦋0⦌)).obj a).boundaries n := by
  obtain ⟨w, hw, hwx⟩ := hb
  obtain ⟨v, hv, hvw⟩ := hQ.exists_preimage hf 0 hw
  obtain ⟨e, he, hqe, hde⟩ := hQ.exists_primitive_zero hker
    (l := n) (x := x - ((X.level (op ⦋0⦌)).obj a).d v)
    (sub_mem hx.1 (by simpa using ((X.level (op ⦋0⦌)).obj a).d_mem hv))
    (by rw [map_sub, hQ.comm_d, hvw, hwx, sub_self])
    (by rw [map_sub, show ((X.level (op ⦋0⦌)).obj a).d x = 0 from hx.2,
      ((X.level (op ⦋0⦌)).obj a).d_d, sub_self])
  exact ⟨v + e, add_mem hv he, by rw [map_add, hde, add_sub_cancel]⟩

end IsLevelwiseMap

/-- When every `q` is an acyclic surjection the map of levels at a point is a quasi-isomorphism. -/
theorem isQuasiIso_restrictionLevelHom (hq : ∀ a, DGModule.IsAcyclicSurjection (q a)) :
    ModuleTuple.IsQuasiIso (restrictionLevelHom φ M q (op ⦋0⦌)) := by
  refine ⟨inferInstanceAs (IsIso (𝟙 Y.index)), fun a j hj n => ?_⟩
  obtain rfl : (a : Fin Y.index.card) = j := Option.some_injective _ hj
  have hQ := isLevelwiseMap_restrictionLevel φ M q a
  have hsurj : Function.Surjective (restrictionMap φ M q a) := fun w => by
    induction w using DGModule.induction_on with
    | h₀ => exact ⟨0, map_zero _⟩
    | hadd y z hy hz =>
      obtain ⟨v, rfl⟩ := hy
      obtain ⟨v', rfl⟩ := hz
      exact ⟨v + v', map_add _ _ _⟩
    | hmem m y hy =>
      obtain ⟨v, -, hv⟩ := (hq a).1 m y hy
      exact ⟨v, hv⟩
  have hsingle (x : (((restrictionTuple M).level (op ⦋0⦌)).obj a).carrier)
      (hx : x ∈ (((restrictionTuple M).level (op ⦋0⦌)).obj a).deg n) :
      ((restrictionLevelHom φ M q (op ⦋0⦌)).maps a).single a n x hx =
        restrictionLevel φ M q (op ⦋0⦌) a x :=
    single_ofSemilinear (formsMap φ (op ⦋0⦌)).hom ((restrictionTuple M).level (op ⦋0⦌)).obj a
      (ModuleTuple.fibre_id a) ((Y.level (op ⦋0⦌)).obj a) (restrictionLevel φ M q (op ⦋0⦌) a)
      (hQ.mem _) (hQ.smul _) (hQ.comm_d _) x hx
  refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · obtain ⟨x, hx, hxy⟩ := hQ.exists_cycle_preimage hsurj (fun l => (hq a).2 l) hy
    refine ⟨x, hx, ?_⟩
    have e : ((restrictionLevelHom φ M q (op ⦋0⦌)).maps a).single a n x hx.1 - y = 0 :=
      sub_eq_zero.2 ((hsingle x hx.1).trans hxy)
    exact e.symm ▸ zero_mem _
  · exact hQ.mem_boundaries hsurj (fun l => (hq a).2 l) hx (hsingle x hx.1 ▸ hb)

/-- When every `q` is an acyclic surjection the map is a quasi-isomorphism at level zero. -/
theorem isQuasiIso_restrictionHom (hq : ∀ a, DGModule.IsAcyclicSurjection (q a)) :
    ModuleTuple.IsQuasiIso ((restrictionHom φ M q).1.app (op ⦋0⦌)) :=
  isQuasiIso_restrictionLevelHom φ M q hq

end DerivedGeometry
