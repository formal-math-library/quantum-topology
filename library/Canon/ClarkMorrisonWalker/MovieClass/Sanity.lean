/-
Tests for the classes of chain maps of movies.
-/
import Canon.ClarkMorrisonWalker.Homogeneous.Sanity
import Canon.ClarkMorrisonWalker.Homology.Sanity
import Canon.ClarkMorrisonWalker.MoveOneTwo.Witnesses.PositiveCurlEquiv
import Canon.ClarkMorrisonWalker.MovieClass
import Canon.ClarkMorrisonWalker.StepMap.Sanity
import Canon.Lemmas.ClarkMorrisonWalker.CurlExample
import Canon.Lemmas.ClarkMorrisonWalker.EmptyLine
import Canon.Lemmas.ClarkMorrisonWalker.IslandExample

/-!
# Tests for classes of chain maps of movies

The empty smoothing in height `k` has homology in height `k` alone, and a class acts on it by any
of its chain maps.  The homology of a diagram without crossings is free on the choices of a disc or
a dotted disc at each circle; a curl of either sign on a circle keeps it, by a bijection; and the
functor has Khovanov's Frobenius algebra on discs and pants, the sphere being zero and the torus
two; the empty smoothing in any height has the ground ring as homology.
The shift of a state is its height plus the writhe, three for the trefoil.  The
identity between two shifts of the empty smoothing is homogeneous of the difference of the shifts
alone.  The value of the movie without steps is the identity, which on the empty diagram is not
zero; at `ω = 1` over the integers the removal of a curl has no value.  At `ω = i` adding a
curl of either sign has a value and removing one has the inverse; a renumbering that keeps every
name has the identity, the birth of a circle a value that is not zero, and values compose.  The
exchange of the two crossings of the Hopf link has the sign `-1` on the states with both crossings
resolved in the disoriented way, and on a circle the two first moves of either sign, on a closed bigon
of opposite directions the two second moves, have values inverse to each other.  A third move has
a value on closed triangles, never zero, and backwards it has the inverse.  Saddles and deaths have
values, and a sphere has the value zero.
-/

namespace ClarkMorrisonWalker.MovieClassTest

open BarNatan CategoryTheory CurlExample EmptyLine

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The homology of the empty smoothing in height `k` lives there alone. -/
theorem khHomologyFunctor_emptyLine [Algebra R (ZMod 2)] (k : ℤ) :
    Nontrivial ((khHomologyFunctor R ω k).obj
        ((HomotopyCategory.quotient _ _).obj (emptyLine R ω k))) ∧
      ∀ r ≠ k, Subsingleton ((khHomologyFunctor R ω r).obj
        ((HomotopyCategory.quotient _ _).obj (emptyLine R ω k))) :=
  ⟨nontrivial_khFunctor k, fun _ h => subsingleton_khFunctor h⟩

/-- A class acts by the map that any of its chain maps induces. -/
theorem khHomologyFunctor_map (r : ℤ) {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ}
    (φ ψ : C ⟶ C')
    (h : (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ) :
    (khFunctor R ω r).map φ = (khFunctor R ω r).map ψ :=
  congrArg (fun Φ => (khHomologyFunctor R ω r).map Φ) h

/-- The class of the dotted cap carries the class of the disc to a class that is not zero. -/
theorem khHomologyFunctor_map_cap :
    ((khHomologyFunctor (ZMod 2) 1 1).map ((HomotopyCategory.quotient _ _).map
      (HomologyTest.lineMap (DisCob.ofSurface (Discs.cap 1))))).hom
        (HomologyTest.lineClass (Discs.cupClass 0)) ≠ 0 :=
  HomologyTest.khFunctor_map_cap

section Values

open BarNatan.MovieSanity (loopKink)

/-- A class takes the class of a cycle to that of its image. -/
theorem khHomologyFunctor_map_cycleClass {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ}
    (φ : C ⟶ C') (r : ℤ) (x : LinearMap.ker (chainsD C r (r + 1))) :
    ∃ y : LinearMap.ker (chainsD C' r (r + 1)),
      y.1 = ((DisCob.sumFunctor R ω).map (φ.f r)).hom x.1 ∧
        ((khHomologyFunctor R ω r).map ((HomotopyCategory.quotient _ _).map φ)).hom
          (cycleClass C r x) = cycleClass C' r y := by
  let f := (khChains R ω).map φ
  obtain ⟨y, hy, hlift⟩ := exists_cycleLift_eq (HomologicalComplex.cyclesMap f r (cycleLift C r x))
  refine ⟨y, hy.trans ((congr($(HomologicalComplex.cyclesMap_i f r).hom (cycleLift C r x))).trans
    (congrArg (f.f r).hom (iCycles_cycleLift C x))), ?_⟩
  exact (congr($(HomologicalComplex.homologyπ_naturality f r).hom (cycleLift C r x))).trans
    (congrArg (((khChains R ω).obj C').homologyπ r).hom hlift.symm)

/-- A complex in height zero alone has its chains as homology in that height and no other
homology. -/
theorem khHomologyFunctor_heightZero {C : CochainComplex (Mat_ (DisCob R ω)) ℤ}
    (hC : ∀ r ≠ 0, IsEmpty (C.X r).ι) :
    (∃ e : Chains C 0 ≃ₗ[R]
        (khHomologyFunctor R ω 0).obj ((HomotopyCategory.quotient _ _).obj C),
        ∀ x : LinearMap.ker (chainsD C 0 (0 + 1)), e x.1 = cycleClass C 0 x) ∧
      ∀ r ≠ 0, Subsingleton
        ((khHomologyFunctor R ω r).obj ((HomotopyCategory.quotient _ _).obj C)) := by
  have hd : ∀ r r', chainsD C r r' = 0 := fun r r' => by
    have h : C.d r r' = 0 := funext fun p => funext fun q => by
      by_cases hr : r = 0
      · by_cases hr' : r' = 0
        · subst hr; subst hr'
          exact congrFun (congrFun (C.shape 0 0 (show (0 : ℤ) + 1 ≠ 0 by omega)) p) q
        · exact (hC r' hr').elim q
      · exact (hC r hr).elim p
    rw [show chainsD C r r' = ((DisCob.sumFunctor R ω).map (C.d r r')).hom from rfl, h,
      Functor.map_zero]
    rfl
  have hsurj : ∀ r, Function.Surjective (cycleClass C r) := fun r y => by
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (((khChains R ω).obj C).homologyπ r)).1
      inferInstance y
    obtain ⟨x, -, hx⟩ := exists_cycleLift_eq z
    exact ⟨x, congrArg (((khChains R ω).obj C).homologyπ r) hx⟩
  have hmem : ∀ v : Chains C 0, v ∈ LinearMap.ker (chainsD C 0 (0 + 1)) := fun v => by
    rw [hd]; rfl
  refine ⟨⟨LinearEquiv.ofBijective
    (cycleClass C 0 ∘ₗ LinearMap.id.codRestrict _ hmem) ⟨fun v w hvw => ?_, fun y => ?_⟩,
    fun x => rfl⟩, fun r hr => ⟨fun y y' => ?_⟩⟩
  · have h0 := (map_sub (cycleClass C 0 ∘ₗ LinearMap.id.codRestrict _ hmem) v w).trans
      (sub_eq_zero.2 hvw)
    obtain ⟨u, hu⟩ := (cycleClass_eq_zero_iff C _).1 h0
    rw [hd] at hu
    exact sub_eq_zero.1 hu.symm
  · obtain ⟨x, rfl⟩ := hsurj 0 y
    exact ⟨x.1, rfl⟩
  · obtain ⟨x, rfl⟩ := hsurj r y
    obtain ⟨x', rfl⟩ := hsurj r y'
    exact congrArg _ (Subtype.ext (funext fun i => (hC r hr).elim i))

open scoped Classical in
/-- **A diagram without crossings**: where the scalars act faithfully on the empty surface its
homology is in height zero alone and is free there on the classes of the discs with or without a
dot over its circles, `V ^ ⊗ k` for `k` circles. -/
theorem khHomologyFunctor_crossingless (X : OrientedTangleDiagram []) [IsEmpty X.toCode.1.Crossing]
    (h : ∀ c : R, c • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob R ω) = 0 → c = 0)
    (p : X.toCode.1.StateLayer X.toCode.2 0) :
    let S := X.toCode.1.disorientedSmoothing X.toCode.2 p.1
    let C := recordComplex R ω X
    have : IsEmpty S.Source := ⟨fun x => isEmptyElim x.1⟩
    have : IsEmpty S.Sink := ⟨fun x => isEmptyElim x.1⟩
    (∃ b : Module.Basis (S.Circle → Bool) R
        ((khHomologyFunctor R ω 0).obj ((HomotopyCategory.quotient _ _).obj C)),
        ∀ d, ∃ x : LinearMap.ker (chainsD C 0 (0 + 1)),
          x.1 p = DisCob.ofSurface (DottedDiscs.cups (DisCob.dotsOf d)) ∧
            cycleClass C 0 x = b d) ∧
      ∀ r ≠ 0, Subsingleton
        ((khHomologyFunctor R ω r).obj ((HomotopyCategory.quotient _ _).obj C)) := by
  intro S C hS hS'
  let : Fintype S.Circle := Fintype.ofFinite _
  have hC : ∀ r ≠ 0, IsEmpty (C.X r).ι := fun r hr =>
    isEmpty_stateLayer X.toCode.1 X.toCode.2 hr
  obtain ⟨⟨e, he⟩, hsub⟩ := khHomologyFunctor_heightZero hC
  let : Unique (C.X 0).ι :=
    ⟨⟨p⟩, fun q => Subtype.ext (funext fun c => isEmptyElim c)⟩
  let u : Chains C 0 ≃ₗ[R]
      ((DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of S) :=
    LinearEquiv.piUnique R fun i => (DisCob.emptyTautological R ω).obj ((C.X 0).X i)
  refine ⟨⟨(DisCob.cupsBasis S h).map (u.symm.trans e), fun d => ?_⟩, hsub⟩
  have hd : chainsD C 0 (0 + 1) (u.symm (DisCob.cupsBasis S h d)) = 0 :=
    funext fun q => (hC _ (by decide)).elim q
  refine ⟨⟨_, hd⟩, ?_, ?_⟩
  · exact (u.apply_symm_apply _).trans (Module.Basis.mk_apply _ _ d)
  · exact (he _).symm.trans (Module.Basis.map_apply (DisCob.cupsBasis S h) (u.symm.trans e) d).symm

/-- The circle that the curls are added to has no crossing. -/
local instance (dir : Bool) : IsEmpty (PositiveCurl.strandFrame dir).toCode.1.Crossing :=
  ⟨fun c => (Fin.cast (PositiveCurl.numCrossings_strandFrame dir) c).elim0⟩

/-- Its one state stands in height zero. -/
abbrev circleState (dir : Bool) :
    (PositiveCurl.strandFrame dir).toCode.1.StateLayer
      (PositiveCurl.strandFrame dir).toCode.2 0 :=
  ⟨PositiveCurl.flatState dir, Finset.sum_eq_zero fun c _ => isEmptyElim c⟩

/-- **The round circle**: its homology is free of rank two in height zero, on the class of the
disc and that of the dotted disc, and zero in the other heights. -/
theorem khHomologyFunctor_circle (dir : Bool)
    (h : ∀ c : R, c • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob R ω) = 0 → c = 0) :
    let X := PositiveCurl.strandFrame dir
    let S := X.toCode.1.disorientedSmoothing X.toCode.2 (circleState dir).1
    let C := recordComplex R ω X
    have : IsEmpty S.Source := ⟨fun x => isEmptyElim x.1⟩
    have : IsEmpty S.Sink := ⟨fun x => isEmptyElim x.1⟩
    (∃ b : Module.Basis Bool R
        ((khHomologyFunctor R ω 0).obj ((HomotopyCategory.quotient _ _).obj C)),
        ∀ v : Bool, ∃ x : LinearMap.ker (chainsD C 0 (0 + 1)),
          x.1 (circleState dir) =
              DisCob.ofSurface (DottedDiscs.cups fun _ => if v then 1 else 0) ∧
            cycleClass C 0 x = b v) ∧
      ∀ r ≠ 0, Subsingleton
        ((khHomologyFunctor R ω r).obj ((HomotopyCategory.quotient _ _).obj C)) := by
  intro X S C hS hS'
  obtain ⟨⟨b, hb⟩, hsub⟩ := khHomologyFunctor_crossingless X h (circleState dir)
  let σ : Unit ≃ S.Circle := (PositiveCurl.strandIso dir).circle
  let f : (S.Circle → Bool) ≃ Bool :=
    (σ.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.funUnique Unit Bool)
  refine ⟨⟨b.reindex f, fun v => ?_⟩, hsub⟩
  obtain ⟨x, hx, hxb⟩ := hb (fun _ => v)
  refine ⟨x, hx, hxb.trans ?_⟩
  rw [Module.Basis.reindex_apply]
  exact congrArg b (funext fun c => rfl)

/-- The classes of the curls on a circle are isomorphisms, so a curl leaves the homology alone:
for either sign it is the homology of the circle in every height. -/
theorem khHomologyFunctor_curl (r : ℤ) :
    (∀ dir, Nonempty ((khHomologyFunctor R ω r).obj ((HomotopyCategory.quotient _ _).obj
        (recordComplex R ω (PositiveCurl.kinkFrame dir))) ≅
      (khHomologyFunctor R ω r).obj ((HomotopyCategory.quotient _ _).obj
        (recordComplex R ω (PositiveCurl.strandFrame dir))))) ∧
      Nonempty ((khHomologyFunctor R ω r).obj ((HomotopyCategory.quotient _ _).obj
        (recordComplex R ω CurlRemoval.kinkFrame)) ≅
      (khHomologyFunctor R ω r).obj ((HomotopyCategory.quotient _ _).obj
        (recordComplex R ω (PositiveCurl.strandFrame false)))) := by
  refine ⟨fun dir => ?_, ?_⟩
  · obtain ⟨e, -⟩ := PositiveCurl.exists_isKinkMap dir R ω
    exact ⟨(khHomologyFunctor R ω r).mapIso (HomotopyCategory.isoOfHomotopyEquiv e.symm)⟩
  · obtain ⟨e, -⟩ := CurlRemoval.exists_homotopyEquiv R ω
    exact ⟨(khHomologyFunctor R ω r).mapIso (HomotopyCategory.isoOfHomotopyEquiv e)⟩

/-- **Diagrams with a crossing**: at `ω = i` over the Gaussian integers the circle with a positive
or negative curl, of one crossing, has free homology of rank two in height zero and none in the
other heights, although its complex stands in two heights. -/
theorem khHomologyFunctor_curl_gaussian (b : Bool) :
    let X := (loopKink b false).frame
    let H : ℤ → ModuleCat.{1} GaussianInt := fun r => (khHomologyFunctor GaussianInt gaussianI r).obj
      ((HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI X))
    X.numCrossings = 1 ∧
      (∀ c, X.toCode.1.sign X.toCode.2 c = if b then -1 else 1) ∧
      Nonempty (X.toCode.1.StateLayer X.toCode.2 (if b then -1 else 1)) ∧
      Nonempty (Module.Basis Bool GaussianInt (H 0)) ∧ ∀ r ≠ 0, Subsingleton (H r) := by
  intro X H
  obtain ⟨⟨B, -⟩, hsub⟩ := khHomologyFunctor_circle (R := GaussianInt) (ω := gaussianI) false
    fun c hc => (DisCob.smul_id_empty_eq_zero_iff c).1 hc
  have key : ∀ r, Nonempty ((khHomologyFunctor GaussianInt gaussianI r).obj
      ((HomotopyCategory.quotient _ _).obj (recordComplex GaussianInt gaussianI X)) ≅
      (khHomologyFunctor GaussianInt gaussianI r).obj ((HomotopyCategory.quotient _ _).obj
        (recordComplex GaussianInt gaussianI (PositiveCurl.strandFrame false)))) := fun r => by
    cases b
    · exact (khHomologyFunctor_curl r).1 false
    · exact (khHomologyFunctor_curl r).2
  refine ⟨by cases b <;> decide +kernel, by cases b <;> decide +kernel, ?_, ?_, fun r hr => ?_⟩
  · exact ⟨⟨fun _ => !b, by cases b <;> decide +kernel⟩⟩
  · obtain ⟨i⟩ := key 0
    exact ⟨B.map i.symm.toLinearEquiv⟩
  · obtain ⟨i⟩ := key r
    have := hsub r hr
    exact i.toLinearEquiv.toEquiv.subsingleton

/-- A smoothing alone in height zero. -/
noncomputable abbrev point (S : DisorientedSmoothing) :
    HomotopyCategory (Mat_ (DisCob R ω)) (ComplexShape.up ℤ) :=
  (HomotopyCategory.quotient _ _).obj (HomogeneousTest.flat fun _ : Unit => S)

/-- The class of the chain map of one cobordism in height zero. -/
noncomputable abbrev pointMap {S T : DisorientedSmoothing}
    (g : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) :
    point (R := R) (ω := ω) S ⟶ point T :=
  (HomotopyCategory.quotient _ _).map (HomogeneousTest.flatMap fun _ _ => g)

/-- The homology class of one cobordism in height zero. -/
noncomputable def pointClass {S : DisorientedSmoothing}
    (x : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of S) :
    (khHomologyFunctor R ω 0).obj (point S) :=
  cycleClass _ 0 ⟨fun _ => x, funext fun q => absurd q.2 (by decide)⟩

/-- The classes of cobordisms are the homology of a point, and a class glues on top. -/
theorem khHomologyFunctor_point {S T : DisorientedSmoothing}
    (g : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) :
    Function.Bijective (pointClass (R := R) (ω := ω) (S := S)) ∧
      ∀ x, ((khHomologyFunctor R ω 0).map (pointMap g)).hom (pointClass x) =
        pointClass (x ≫ g) := by
  constructor
  · obtain ⟨⟨e, he⟩, -⟩ := khHomologyFunctor_heightZero
      (C := (HomogeneousTest.flat fun _ : Unit => S : CochainComplex (Mat_ (DisCob R ω)) ℤ))
      fun r hr => ⟨fun i => hr i.2⟩
    refine ⟨fun x x' hxx => ?_, fun y => ⟨e.symm y ⟨(), rfl⟩, ?_⟩⟩
    · exact congrFun (e.injective ((he _).trans (hxx.trans (he _).symm))) ⟨(), rfl⟩
    · exact (he _).symm.trans ((congrArg e (funext fun _ => rfl)).trans (e.apply_symm_apply y))
  · intro x
    obtain ⟨y, hy, e⟩ := khHomologyFunctor_map_cycleClass
      (HomogeneousTest.flatMap (fun (_ _ : Unit) => g)) 0
      ⟨fun _ => x, funext fun q => absurd q.2 (by decide)⟩
    refine e.trans (congrArg _ (Subtype.ext (hy.trans (funext fun q => ?_))))
    let : Unique ((HomogeneousTest.flat fun _ : Unit => S :
        CochainComplex (Mat_ (DisCob R ω)) ℤ).X 0).ι := ⟨⟨⟨(), rfl⟩⟩, fun _ => rfl⟩
    exact (matrixAct_apply _ _ q).trans (Fintype.sum_unique _)

section Operations

local instance : IsEmpty Discs.circle.Source := inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty Discs.circle.Sink := inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty (EndMark (DisorientedSmoothing.ofCircles Bool) Discs.circle) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

local instance : IsEmpty (EndMark Discs.circle (DisorientedSmoothing.ofCircles Bool)) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

/-- The merge of two circles. -/
noncomputable abbrev mergeCob :
    (DisCob.of (DisorientedSmoothing.ofCircles Bool) : DisCob R ω) ⟶ DisCob.of Discs.circle :=
  DisCob.ofSurface (Handle.connected (DisorientedSmoothing.ofCircles Bool) Discs.circle 0 0)

/-- The split of a circle. -/
noncomputable abbrev splitCob :
    (DisCob.of Discs.circle : DisCob R ω) ⟶ DisCob.of (DisorientedSmoothing.ofCircles Bool) :=
  DisCob.ofSurface (Handle.connected Discs.circle (DisorientedSmoothing.ofCircles Bool) 0 0)

/-- **The functor on the four elementary cobordisms is Khovanov's Frobenius algebra**: with `v₊`
the class of the disc and `v₋` that of the dotted disc it has his unit, counit, product and
coproduct. -/
theorem khHomologyFunctor_frobenius (p q : Bool) :
    let F := khHomologyFunctor R ω 0
    let one : F.obj (point DisorientedSmoothing.empty) := pointClass (𝟙 _)
    (F.map (pointMap (DisCob.cupDisc false))).hom one = pointClass (DisCob.cupDisc false) ∧
    (F.map (pointMap (DisCob.capDisc false))).hom (pointClass (DisCob.cupDisc p)) =
      pointClass (if p then 𝟙 _ else 0) ∧
    (F.map (pointMap mergeCob)).hom (pointClass (DisCob.cupPair p q)) =
      pointClass (if p && q then 0 else DisCob.cupDisc (p || q)) ∧
    (F.map (pointMap splitCob)).hom (pointClass (DisCob.cupDisc p)) =
      pointClass (if p then DisCob.cupPair true true
        else DisCob.cupPair false true + DisCob.cupPair true false) := by
  intro F one
  refine ⟨((khHomologyFunctor_point _).2 _).trans
      (congrArg pointClass HomologyTest.tautologicalFunctor_unit),
    ((khHomologyFunctor_point _).2 _).trans
      (congrArg pointClass (HomologyTest.tautologicalFunctor_counit p)),
    ((khHomologyFunctor_point _).2 _).trans
      (congrArg pointClass (HomologyTest.tautologicalFunctor_merge p q)),
    ((khHomologyFunctor_point _).2 _).trans
      (congrArg pointClass (HomologyTest.tautologicalFunctor_split p))⟩

/-- The class of the torus made of a disc, a split, a merge and a disc. -/
noncomputable abbrev torusClass :
    (point DisorientedSmoothing.empty : HomotopyCategory (Mat_ (DisCob R ω)) _) ⟶
      point DisorientedSmoothing.empty :=
  pointMap (DisCob.cupDisc false) ≫ pointMap splitCob ≫ pointMap mergeCob ≫
    pointMap (DisCob.capDisc false)

/-- **The torus is two**: unit, coproduct, product and counit compose to twice the identity. -/
theorem khHomologyFunctor_map_torus
    (x : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
      DisCob.of DisorientedSmoothing.empty) :
    ((khHomologyFunctor R ω 0).map torusClass).hom (pointClass x) = pointClass ((2 : R) • x) := by
  have key : (DisCob.cupDisc false : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) ≫
      splitCob ≫ mergeCob ≫ DisCob.capDisc false = (2 : R) • 𝟙 _ := by
    rw [← Category.assoc, DisCob.cupDisc_comp_split, if_neg Bool.false_ne_true, ← Category.assoc,
      Preadditive.add_comp, DisCob.cupPair_comp_merge, DisCob.cupPair_comp_merge]
    simp only [Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false, Bool.false_eq_true,
      if_false, Preadditive.add_comp, DisCob.cupDisc_comp_capDisc, Bool.not_false, if_true]
    exact (two_smul R _).symm
  simp only [torusClass, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [(khHomologyFunctor_point _).2, (khHomologyFunctor_point _).2, (khHomologyFunctor_point _).2,
    (khHomologyFunctor_point _).2]
  refine congrArg pointClass ?_
  rw [Category.assoc, Category.assoc, Category.assoc, key, Linear.comp_smul, Category.comp_id]

/-- Over the Gaussian integers at `ω = i` that class does not act as zero. -/
theorem khHomologyFunctor_map_torus_ne_zero :
    ((khHomologyFunctor GaussianInt gaussianI 0).map torusClass).hom ≠ 0 := by
  intro h
  have e := (khHomologyFunctor_map_torus
    (𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI))).symm
  rw [h] at e
  have hz : pointClass (R := GaussianInt) (ω := gaussianI) (S := DisorientedSmoothing.empty) 0 =
      0 := (congrArg (cycleClass _ 0) (Subtype.ext rfl)).trans (map_zero _)
  have h2 := (khHomologyFunctor_point (S := DisorientedSmoothing.empty) (𝟙 _)).1.injective
    (e.trans hz.symm)
  exact absurd ((DisCob.smul_id_empty_eq_zero_iff (2 : GaussianInt)).1 h2) (by decide)

/-- **The sphere is zero and with one dot it is one**: the unit followed by the counit acts as
zero, and followed by the dotted disc as the identity. -/
theorem khHomologyFunctor_map_sphere
    (x : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶
      DisCob.of DisorientedSmoothing.empty) :
    let F := khHomologyFunctor R ω 0
    (F.map (pointMap (DisCob.cupDisc false) ≫ pointMap (DisCob.capDisc false))).hom (pointClass x) =
        pointClass 0 ∧
      (F.map (pointMap (DisCob.cupDisc false) ≫ pointMap (DisCob.capDisc true))).hom
        (pointClass x) = pointClass x := by
  intro F
  constructor <;>
  · simp only [F, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    erw [(khHomologyFunctor_point _).2, (khHomologyFunctor_point _).2]
    refine congrArg pointClass ?_
    rw [Category.assoc, DisCob.cupDisc_comp_capDisc]
    simp

end Operations

/-- **The tautological functor is the one at the empty smoothing**: over the Gaussian integers at
`ω = i` the empty smoothing in height `k` has the free module of rank one as homology there. -/
theorem khHomologyFunctor_emptyLine_free (k : ℤ) :
    Nonempty ((khHomologyFunctor GaussianInt gaussianI k).obj
        ((HomotopyCategory.quotient _ _).obj (emptyLine GaussianInt gaussianI k))
      ≃ₗ[GaussianInt] GaussianInt) := by
  let : Unique ((emptyLine GaussianInt gaussianI k).X k).ι := ⟨⟨⟨(), rfl⟩⟩, fun _ => rfl⟩
  let u : (((khChains GaussianInt gaussianI).obj (emptyLine GaussianInt gaussianI k)).X k)
      ≃ₗ[GaussianInt] ((DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶
        DisCob.of DisorientedSmoothing.empty) :=
    LinearEquiv.piUnique GaussianInt fun i =>
      (DisCob.emptyTautological GaussianInt gaussianI).obj
        (((emptyLine GaussianInt gaussianI k).X k).X i)
  exact ⟨((homologyEquiv k k).trans u).trans (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton GaussianInt _ (𝟙 (DisCob.of DisorientedSmoothing.empty)))
    HomologyTest.tautologicalFunctor_empty).symm⟩

end Values

/-- The standard diagram of the trefoil, with three positive crossings. -/
def trefoil : OrientedTangleDiagram [] where
  toTangleDiagram := TangleDiagram.ofTable 0 3 ![9, 4, 7, 10, 1, 8, 11, 2, 5, 0, 3, 6]
    (fun _ => true) 5 ![0, 1, 2, 3, 2, 1, 4, 3, 4, 1, 0, 3] 3
  start := OrientedTangleDiagram.tableStart 0 3
    ![false, true, true, false, false, true, true, false, false, true, true, false]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := fun q => q.elim0
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The state of the trefoil without `B`-smoothings is shifted by three. -/
theorem recordShifts_trefoil (r : ℤ) (p : ((recordComplex R ω trefoil).X r).ι)
    (hp : p.1 = fun _ => false) : recordShifts R ω trefoil r p = 3 := by
  show trefoil.toCode.1.stateShift trefoil.toCode.2 p.1 = 3
  rw [hp]
  decide +kernel

/-- For the shifts of the complex of the trefoil, three at the state without `B`-smoothings, the
class of the identity is homogeneous of degree zero. -/
theorem isHomogeneousClass_id_trefoil :
    IsHomogeneousClass ((HomotopyCategory.quotient _ _).map (𝟙 (recordComplex R ω trefoil)))
        (recordShifts R ω trefoil) (recordShifts R ω trefoil) 0 ∧
      ∀ (r : ℤ) (p : ((recordComplex R ω trefoil).X r).ι), p.1 = (fun _ => false) →
        recordShifts R ω trefoil r p = 3 :=
  ⟨⟨_, rfl, HomogeneousTest.isHomogeneous_id _⟩, fun r p hp => recordShifts_trefoil r p hp⟩

/-- The shift of a state is its height plus the writhe of the diagram. -/
theorem recordShifts_eq (X : OrientedTangleDiagram []) (r : ℤ)
    (p : ((recordComplex R ω X).X r).ι) :
    recordShifts R ω X r p =
      r + ∑ c, X.toCode.1.sign X.toCode.2 c := by
  obtain ⟨a, ha⟩ := p
  show X.toCode.1.stateShift X.toCode.2 a = _
  rw [← ha, Diagram.PD.stateShift, Diagram.PD.stateHeight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c => ?_
  intro _
  rcases (show X.toCode.1.sign X.toCode.2 c = 1 ∨ X.toCode.1.sign X.toCode.2 c = -1 by
    unfold Diagram.PD.sign; split <;> simp) with h | h <;> cases a c <;> simp [h]

/-- Between the shifts `a` and `b` of the empty smoothing the class of the identity has degree
`b - a` and no other. -/
theorem isHomogeneousClass_id_iff [Algebra R (ZMod 2)] (a b n : ℤ) :
    IsHomogeneousClass ((HomotopyCategory.quotient _ _).map (𝟙 (emptyLine R ω 0)))
        (fun _ _ => a) (fun _ _ => b) n ↔ n = b - a := by
  constructor
  · rintro ⟨φ, he, hφ⟩
    have he' := eq_of_quotient_map_eq (C := emptyLine R ω 0) (C' := emptyLine R ω 0)
      (fun r hr => ⟨fun i => hr i.2⟩) (fun r hr => ⟨fun i => hr i.2⟩) he
    subst he'
    by_contra hn
    have := hφ 0 ⟨(), rfl⟩ ⟨(), rfl⟩
    rw [HomologicalComplex.id_f] at this
    exact DisCob.id_empty_notMem_ofDegree (R := R) ω (n := n + a - b) (by omega)
      ((Mat_.id_apply_self ((emptyLine R ω 0).X 0) _) ▸ this)
  · rintro rfl
    refine ⟨_, rfl, fun r p q => ?_⟩
    obtain rfl : p = q := Subtype.ext rfl
    rw [HomologicalComplex.id_f, Mat_.id_apply_self, show b - a + a - b = 0 by ring]
    show 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ∈
      DisCob.ofDegree R ω 0 DisorientedSmoothing.empty DisorientedSmoothing.empty
    rw [← DisCob.ofSurface_product]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    have := Fintype.ofFinite (DisorientedSurface.product DisorientedSmoothing.empty).Region
    have hE : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Region :=
      inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty × Bool))
    show (DisorientedSurface.product DisorientedSmoothing.empty).eulerChar - 2 * _ = 0
    rw [DisorientedSurface.eulerChar_product, finsum_eq_zero_of_forall_eq_zero fun r => hE.elim r]
    rfl

/-- The classes of delooping have degree zero. -/
theorem isHomogeneousClass_deloop :
    IsHomogeneousClass ((HomotopyCategory.quotient _ _).map
        (HomogeneousTest.deloop (R := R) (ω := ω)))
      (fun _ _ => 0) (fun _ q => HomogeneousTest.deloopShift q.1) 0 ∧
    IsHomogeneousClass ((HomotopyCategory.quotient _ _).map
        (HomogeneousTest.reloop (R := R) (ω := ω)))
      (fun _ p => HomogeneousTest.deloopShift p.1) (fun _ _ => 0) 0 :=
  ⟨⟨_, rfl, HomogeneousTest.isHomogeneous_deloop.1⟩,
    ⟨_, rfl, HomogeneousTest.isHomogeneous_deloop.2⟩⟩

/-- Between complexes in height zero a class is as homogeneous as its one chain map. -/
theorem isHomogeneousClass_iff_of_heightZero {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ}
    (hC : ∀ r ≠ 0, IsEmpty (C.X r).ι) (hC' : ∀ r ≠ 0, IsEmpty (C'.X r).ι) (φ : C ⟶ C')
    (s : ∀ r, (C.X r).ι → ℤ) (s' : ∀ r, (C'.X r).ι → ℤ) (n : ℤ) :
    IsHomogeneousClass ((HomotopyCategory.quotient _ _).map φ) s s' n ↔ IsHomogeneous φ s s' n :=
  ⟨fun ⟨_, hψ, h⟩ => eq_of_quotient_map_eq hC hC' hψ ▸ h, fun h => ⟨φ, rfl, h⟩⟩

/-- Smoothings side by side stand in height zero alone. -/
theorem isEmpty_flat {ι : Type} [Fintype ι] {S : ι → DisorientedSmoothing} (r : ℤ) (hr : r ≠ 0) :
    IsEmpty ((HomogeneousTest.flat S : CochainComplex (Mat_ (DisCob R ω)) ℤ).X r).ι :=
  ⟨fun i => hr i.2⟩

/-- The class of the disc is homogeneous of its Euler characteristic plus the difference of the
shifts, and of no other degree. -/
theorem isHomogeneousClass_cupMap_iff [Algebra R (ZMod 2)] (k k' n : ℤ) :
    IsHomogeneousClass ((HomotopyCategory.quotient _ _).map (HomogeneousTest.cupMap :
        (HomogeneousTest.flat fun _ : Unit => DisorientedSmoothing.empty :
          CochainComplex (Mat_ (DisCob R ω)) ℤ) ⟶ _)) (fun _ _ => k) (fun _ _ => k') n ↔
      n = 1 + k' - k := by
  refine ⟨fun ⟨φ, hφ, h⟩ => ?_,
    fun h => ⟨_, rfl, (HomogeneousTest.isHomogeneous_cupMap_iff k k' n).2 h⟩⟩
  rw [eq_of_quotient_map_eq isEmpty_flat isEmpty_flat hφ] at h
  exact (HomogeneousTest.isHomogeneous_cupMap_iff k k' n).1 h

/-- Without the shifts the class of the map back of delooping is homogeneous of no degree. -/
theorem not_isHomogeneousClass_reloop [Algebra R (ZMod 2)] (n : ℤ) :
    ¬ IsHomogeneousClass ((HomotopyCategory.quotient _ _).map
        (HomogeneousTest.reloop (R := R) (ω := ω))) (fun _ _ => 0) (fun _ _ => 0) n := by
  rintro ⟨φ, hφ, h⟩
  rw [eq_of_quotient_map_eq isEmpty_flat isEmpty_flat hφ] at h
  exact HomogeneousTest.not_isHomogeneous_reloop_unshifted n h

/-- The class of zero is homogeneous of every degree, also where it holds other chain maps: on the
contractible complex of an identity it holds the identity. -/
theorem isHomogeneousClass_zero {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ}
    (s : ∀ r, (C.X r).ι → ℤ) (s' : ∀ r, (C'.X r).ι → ℤ) (n : ℤ) {φ : C ⟶ C'}
    (h : Homotopy φ 0) : IsHomogeneousClass ((HomotopyCategory.quotient _ _).map φ) s s' n :=
  ⟨0, (HomotopyCategory.eq_of_homotopy _ _ h).symm, fun _ _ _ => Submodule.zero_mem _⟩

/-- A class may hold chain maps that are not homogeneous: on the contractible complex of an
identity the class of the identity is homogeneous of every degree, the identity of degree zero
alone. -/
theorem isHomogeneousClass_id_contractible [Algebra R (ZMod 2)] (n : ℤ) :
    let C : CochainComplex (Mat_ (DisCob R ω)) ℤ :=
      HomologyTest.twoTerm (𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob R ω))
    IsHomogeneousClass ((HomotopyCategory.quotient _ _).map (𝟙 C))
        (fun _ _ => 0) (fun _ _ => 0) n ∧
      ¬ IsHomogeneous (𝟙 C) (fun _ _ => 0) (fun _ _ => 0) 1 := by
  intro C
  constructor
  · let u : ∀ i j, C.X i ⟶ C.X j := HomologyTest.back (𝟙 _) (𝟙 _)
    refine isHomogeneousClass_zero _ _ n
      { hom := u
        zero := fun i j hij => funext fun p => funext fun q => by
          obtain ⟨(_ | _), hp⟩ := p
          · rfl
          · obtain ⟨(_ | _), hq⟩ := q
            · exact absurd (show j + 1 = i by simp only [cond_true, cond_false] at hp hq; omega)
                hij
            · rfl
        comm := fun i => by
          rw [dNext_eq u (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
            prevD_eq u (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1),
            HomologicalComplex.zero_f, add_zero, HomologicalComplex.id_f]
          refine funext fun p => funext fun q => ?_
          rw [Mat_.add_apply, Mat_.comp_apply, Mat_.comp_apply]
          exact HomologyTest.id_term_eq i p q }
  · intro h
    exact DisCob.id_empty_notMem_ofDegree (R := R) ω (n := 1 + 0 - 0) (by norm_num)
      ((congrArg (· ∈ _) (Mat_.id_apply_self (C.X 0) ⟨false, rfl⟩)).mp
        (h 0 ⟨false, rfl⟩ ⟨false, rfl⟩))

/-- Degrees add when classes are composed. -/
theorem isHomogeneousClass_comp {C C' C'' : CochainComplex (Mat_ (DisCob R ω)) ℤ}
    {Φ : (HomotopyCategory.quotient _ _).obj C ⟶ (HomotopyCategory.quotient _ _).obj C'}
    {Ψ : (HomotopyCategory.quotient _ _).obj C' ⟶ (HomotopyCategory.quotient _ _).obj C''}
    {s : ∀ r, (C.X r).ι → ℤ} {s' : ∀ r, (C'.X r).ι → ℤ} {s'' : ∀ r, (C''.X r).ι → ℤ} {n m : ℤ}
    (hΦ : IsHomogeneousClass Φ s s' n) (hΨ : IsHomogeneousClass Ψ s' s'' m) :
    IsHomogeneousClass (Φ ≫ Ψ) s s'' (n + m) := by
  obtain ⟨φ, rfl, hφ⟩ := hΦ
  obtain ⟨ψ, rfl, hψ⟩ := hΨ
  exact ⟨φ ≫ ψ, Functor.map_comp _ _ _, HomogeneousTest.isHomogeneous_comp hφ hψ⟩

/-- A movie has at most one value. -/
theorem isMovieValue_unique {X Y : OrientedTangleDiagram []} {m : Movie X Y} {Φ Φ' : _}
    (h : IsMovieValue (R := R) (ω := ω) m Φ)
    (h' : IsMovieValue (R := R) (ω := ω) m Φ') : Φ = Φ' := by
  obtain ⟨⟨φ, hφ⟩, hall⟩ := h
  exact (hall φ hφ).symm.trans (h'.2 φ hφ)

/-- The value of the movie without steps is the identity alone. -/
theorem isMovieValue_nil_iff (X : OrientedTangleDiagram [])
    (Φ : (HomotopyCategory.quotient _ _).obj (recordComplex R ω X) ⟶
      (HomotopyCategory.quotient _ _).obj (recordComplex R ω X)) :
    IsMovieValue (Movie.nil X) Φ ↔ Φ = 𝟙 _ := by
  refine ⟨fun h => ?_, ?_⟩
  · exact (h.2 (𝟙 _) rfl).symm.trans (CategoryTheory.Functor.map_id _ _)
  · rintro rfl
    exact ⟨⟨𝟙 _, rfl⟩, fun φ hφ => (congrArg _ (show φ = 𝟙 _ from hφ)).trans
      (CategoryTheory.Functor.map_id _ _)⟩

/-- On the empty diagram zero is not the value of the movie without steps. -/
theorem not_isMovieValue_nil_zero :
    ¬ IsMovieValue (Movie.nil IslandExample.frame)
      (0 : (HomotopyCategory.quotient _ _).obj (recordComplex (ZMod 2) 1 IslandExample.frame) ⟶
        (HomotopyCategory.quotient _ _).obj _) := fun h =>
  have : IsEmpty IslandExample.frame.toCode.1.Crossing :=
    inferInstanceAs (IsEmpty (Fin IslandExample.frame.numCrossings))
  quotient_map_id_ne_zero IslandExample.frame.toCode.1 IslandExample.frame.toCode.2
    (fun c => isEmptyElim (α := Fin IslandExample.frame.numCrossings) c) (h.2 _ rfl)

open BarNatan.MovieSanity in
/-- The movie of a birth has one value, and it is homogeneous of degree one, the Euler
characteristic of the disc. -/
theorem isMovieValue_birth (b : Bool) :
    ∃ Φ, IsMovieValue (R := R) (ω := ω)
        (Movie.snoc (Movie.nil islandEmpty.frame) (birthStep b)) Φ ∧
      IsHomogeneousClass Φ
        (recordShifts R ω islandEmpty.frame)
        (recordShifts R ω (islandCircle b).frame) 1 := by
  obtain ⟨φ, hφ, huniq⟩ := StepMapSanity.existsUnique_birth (R := R) (ω := ω) b
  have hone := fun ψ : recordComplex R ω islandEmpty.frame ⟶
      recordComplex R ω (islandCircle b).frame =>
    (StepMapSanity.isMovieMap_nil_and_one (birthStep b) ψ).2
  refine ⟨(HomotopyCategory.quotient _ _).map φ, ⟨⟨φ, (hone φ).2 hφ⟩, fun ψ hψ => ?_⟩, φ, rfl, ?_⟩
  · rw [huniq ψ ((hone ψ).1 hψ)]
  intro r p q
  have he := hφ.2 p.1 q.1
  have hp : islandEmpty.frame.toCode.1.stateShift islandEmpty.frame.toCode.2 p.1 = 0 :=
    Finset.sum_eq_zero fun c _ => isEmptyElim (α := Fin islandEmpty.frame.numCrossings) c
  have hq : (islandCircle b).frame.toCode.1.stateShift (islandCircle b).frame.toCode.2 q.1 = 0 :=
    Finset.sum_eq_zero fun c _ => isEmptyElim (α := Fin (islandCircle b).frame.numCrossings) c
  show φ.f r p q ∈ DisCob.ofDegree R ω
    (1 + islandEmpty.frame.toCode.1.stateShift islandEmpty.frame.toCode.2 p.1 -
      (islandCircle b).frame.toCode.1.stateShift (islandCircle b).frame.toCode.2 q.1) _ _
  rw [hp, hq, add_zero, sub_zero]
  obtain ⟨a, ha⟩ := p
  obtain ⟨a', ha'⟩ := q
  subst ha
  have hentry : φ.f _ ⟨a, rfl⟩ ⟨a', ha'⟩ =
      DisCob.ofSurface (StepMapSanity.birthSurface b a a') := by
    refine Eq.trans ?_ (show chainEntry φ a a' = _ from ?_)
    · exact (dif_pos
        (α := stateObject R ω islandEmpty.frame a ⟶ stateObject R ω (islandCircle b).frame a')
        (t := fun hr => φ.f _ ⟨a, rfl⟩ ⟨a', hr⟩) ha').symm
    · rcases he with ⟨-, k, mate, join, ⟨rfl, rfl, rfl⟩, _, hx⟩ | ⟨hno, -⟩
      · rw [one_smul] at hx
        exact hx
      · exact absurd ⟨rfl, rfl, rfl⟩ (hno
          (fun (y : (j : Fin 0) × Fin (noPieces j).numCrossings) => y.1.elim0) 1 id fun _ _ => False)
  exact (congrArg (· ∈ _) hentry).mpr
    (Submodule.subset_span ⟨_, (StepMapSanity.birth_degree b a a').2, rfl⟩)

/-- At `ω = 1` over the integers the removal of a curl has no value. -/
theorem no_value_uncurl
    (Φ : (HomotopyCategory.quotient _ _).obj (recordComplex ℤ 1 kinkFrame) ⟶
      (HomotopyCategory.quotient _ _).obj (recordComplex ℤ 1 strandFrame)) :
    ¬ IsMovieValue (Movie.snoc (Movie.nil _) uncurl) Φ := by
  rintro ⟨⟨φ, ψ, χ, -, hχ, -⟩, -⟩
  obtain ⟨hω, -⟩ := hχ
  exact absurd hω (by decide)

/-- A rule that lists at most one component at each pair of states fixes its entries. -/
theorem isActEntry_unique {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
    {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
    {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
    {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
    {hJ : D.IsRegionGluing (withActive L T) J}
    {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
    {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
    {hJ' : D.IsRegionGluing (withActive L' T) J'}
    {allowed : LocalComponents R L L'}
    (hone : ∀ v w k k' mate mate' join join', allowed v w k mate join →
      allowed v w k' mate' join' → k = k' ∧ mate = mate' ∧ join = join')
    {a a'} {x y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}
    (hx : IsActEntry D T J ν hJ J' ν' hJ' allowed a a' x)
    (hy : IsActEntry D T J ν hJ J' ν' hJ' allowed a a' y) : x = y := by
  rcases hx with ⟨hg, k, mate, join, hal, _, rfl⟩ | ⟨hno, rfl⟩ <;>
    rcases hy with ⟨hg', k', mate', join', hal', _, rfl⟩ | ⟨hno', rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hone _ _ _ _ _ _ _ _ hal hal'
    rfl
  · exact absurd hal (hno' hg k mate join)
  · exact absurd hal' (hno hg' k' mate' join')
  · rfl

/-- A movie of one step with exactly one chain map has the class of that map as its value. -/
theorem isMovieValue_of_unique {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y} (hφ : IsStepMap σ φ)
    (hu : ∀ ψ : recordComplex R ω X ⟶ recordComplex R ω Y, IsStepMap σ ψ → ψ = φ) :
    IsMovieValue (Movie.snoc (Movie.nil X) σ) ((HomotopyCategory.quotient _ _).map φ) :=
  ⟨⟨φ, (StepMapSanity.isMovieMap_nil_and_one σ φ).2.2 hφ⟩,
    fun ψ hψ => congrArg _ (hu ψ ((StepMapSanity.isMovieMap_nil_and_one σ ψ).2.1 hψ))⟩

/-- At `ω = i` over the Gaussian integers the first move that adds a curl, negative (`b = true`)
or positive (`b = false`), to a circle has a value. -/
theorem exists_isMovieValue_curl (b : Bool) :
    ∃ (D : OrientedPlanarArcCode (Fin (0 + 1))
        (withActiveString [false, !false] fun i : Fin 0 => i.elim0) [])
      (T : ∀ j : Fin 0, OrientedTangleDiagram ((fun i : Fin 0 => i.elim0) j))
      (m : ℕ) (J : D.PieceRegion (withActive (OrientedTangleDiagram.strand false) T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.strand false) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.strand false) T))
      (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.strand false) T) J)
      (m' : ℕ) (J' : D.PieceRegion (withActive (OrientedTangleDiagram.kink b false) T) → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.kink b false) T))) ≃
        D.SeamLoop (withActive (OrientedTangleDiagram.kink b false) T))
      (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.kink b false) T) J'),
      ∃ Φ, IsMovieValue (R := GaussianInt) (ω := gaussianI)
        (Movie.snoc (Movie.nil _) (.act D (.r1Inv b false) T J ν hJ J' ν' hJ')) Φ := by
  cases b
  on_goal 1 => obtain ⟨D, T, m, J, ν, hJ, m', J', ν', hJ', φ, hφ⟩ :=
    MoveOneTwoSanity.exists_isKinkMap_positive false GaussianInt gaussianI
  on_goal 2 => obtain ⟨D, T, m, J, ν, hJ, m', J', ν', hJ', φ, hφ⟩ :=
    MoveOneTwoSanity.exists_isKinkMap GaussianInt gaussianI
  all_goals exact ⟨D, T, m, J, ν, hJ, m', J', ν', hJ', _,
    isMovieValue_of_unique _ (φ := φ) ⟨by decide, hφ⟩ fun ψ hψ => StepMapSanity.hom_ext_of_entries
      fun s t => MoveOneTwoSanity.isKinkMap_unique _ _ hψ.2 hφ s t⟩

open BarNatan.MovieSanity (loop noPieces loopStrand loopKink actStep) in
/-- The value of the move that adds a positive or negative curl to a circle acts bijectively on the
homology in each height. -/
theorem khHomologyFunctor_map_curl (b : Bool) :
    ∃ Φ, IsMovieValue (R := GaussianInt) (ω := gaussianI)
        (Movie.snoc (Movie.nil (loopStrand false).frame)
          (actStep (loop false) (.r1Inv b false) noPieces (loopStrand false) (loopKink b false))) Φ ∧
      ∀ r, Function.Bijective ((khHomologyFunctor GaussianInt gaussianI r).map Φ).hom := by
  have bij : ∀ {A B : HomotopyCategory (Mat_ (DisCob GaussianInt gaussianI)) (ComplexShape.up ℤ)}
      (i : A ≅ B) (r : ℤ),
      Function.Bijective ((khHomologyFunctor GaussianInt gaussianI r).map i.hom).hom :=
    fun i r => ((khHomologyFunctor GaussianInt gaussianI r).mapIso i).toLinearEquiv.bijective
  cases b
  · obtain ⟨e, he⟩ := PositiveCurl.exists_isKinkMap false GaussianInt gaussianI
    exact ⟨_, isMovieValue_of_unique _ (φ := e.hom) ⟨by decide, he⟩ fun ψ hψ =>
        StepMapSanity.hom_ext_of_entries fun s t => MoveOneTwoSanity.isKinkMap_unique _ _ hψ.2 he s t,
      fun r => bij (HomotopyCategory.isoOfHomotopyEquiv e) r⟩
  · obtain ⟨e, he⟩ := CurlRemoval.exists_homotopyEquiv GaussianInt gaussianI
    exact ⟨_, isMovieValue_of_unique _ (φ := e.inv) ⟨by decide, he⟩ fun ψ hψ =>
        StepMapSanity.hom_ext_of_entries fun s t => MoveOneTwoSanity.isKinkMap_unique _ _ hψ.2 he s t,
      fun r => bij (HomotopyCategory.isoOfHomotopyEquiv e).symm r⟩

/-- The move that removes a curl has as its value the inverse of the value of the move that adds
it, and has a value exactly when that value is invertible. -/
theorem isMovieValue_r1_iff {d : ℕ} {ss : Fin d → List Bool} {b a : Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) []}
    {T : ∀ j, OrientedTangleDiagram (ss j)}
    {m : ℕ} {J : D.PieceRegion (withActive (OrientedTangleDiagram.strand a) T) → Fin m}
    {ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.strand a) T))) ≃
      D.SeamLoop (withActive (OrientedTangleDiagram.strand a) T)}
    {hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.strand a) T) J}
    {m' : ℕ} {J' : D.PieceRegion (withActive (OrientedTangleDiagram.kink b a) T) → Fin m'}
    {ν' : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.kink b a) T))) ≃
      D.SeamLoop (withActive (OrientedTangleDiagram.kink b a) T)}
    {hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.kink b a) T) J'}
    {Ψ} (h : IsMovieValue (R := R) (ω := ω)
      (Movie.snoc (Movie.nil _) (.act D (.r1Inv b a) T J ν hJ J' ν' hJ')) Ψ) (Φ) :
    IsMovieValue (R := R) (ω := ω)
        (Movie.snoc (Movie.nil _) (.act D (.r1 b a) T J' ν' hJ' J ν hJ)) Φ ↔
      Φ ≫ Ψ = 𝟙 _ ∧ Ψ ≫ Φ = 𝟙 _ := by
  have one := fun {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (φ : recordComplex R ω X ⟶ recordComplex R ω Y) =>
    (StepMapSanity.isMovieMap_nil_and_one σ φ).2
  constructor
  · rintro ⟨⟨φ, hφ⟩, hall⟩
    obtain ⟨hω, e, rfl, hinv⟩ := (one _ φ).1 hφ
    rw [← hall _ hφ, ← h.2 e.inv ((one _ _).2 ⟨hω, hinv⟩)]
    exact ⟨(HomotopyCategory.isoOfHomotopyEquiv e).hom_inv_id,
      (HomotopyCategory.isoOfHomotopyEquiv e).inv_hom_id⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨⟨χ, hχ⟩, hall⟩ := h
    have hΨ := hall χ hχ
    obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective Φ
    let e : HomotopyEquiv _ _ :=
      { hom := φ
        inv := χ
        homotopyHomInvId := HomotopyCategory.homotopyOfEq _ _
          ((Functor.map_comp _ φ χ).trans (by rw [hΨ, h₁, CategoryTheory.Functor.map_id]))
        homotopyInvHomId := HomotopyCategory.homotopyOfEq _ _
          ((Functor.map_comp _ χ φ).trans (by rw [hΨ, h₂, CategoryTheory.Functor.map_id])) }
    obtain ⟨hω, hχ'⟩ := (one _ χ).1 hχ
    refine ⟨⟨φ, (one _ φ).2 ⟨hω, e, rfl, hχ'⟩⟩, fun φ' hφ' => ?_⟩
    obtain ⟨-, e', rfl, hinv⟩ := (one _ φ').1 hφ'
    have hinv' := hall _ ((one _ e'.inv).2 ⟨hω, hinv⟩)
    calc (HomotopyCategory.quotient _ _).map e'.hom
        = (HomotopyCategory.quotient _ _).map e'.hom ≫
            (Ψ ≫ (HomotopyCategory.quotient _ _).map φ) :=
          ((congrArg _ h₂).trans (Category.comp_id _)).symm
      _ = ((HomotopyCategory.quotient _ _).map e'.hom ≫
            (HomotopyCategory.quotient _ _).map e'.inv) ≫
            (HomotopyCategory.quotient _ _).map φ := by rw [hinv', Category.assoc]
      _ = _ := by
          refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
          exact (HomotopyCategory.isoOfHomotopyEquiv e').hom_inv_id

/-- **A third move backwards has the inverse value**: given a value of the move, the values of the
move backwards are its two-sided inverses up to homotopy, so there is one only if the move is a
homotopy equivalence, inside any diagram. -/
theorem isMovieValue_r3Inv_iff {d : ℕ} {ss : Fin d → List Bool} {h₀ : Equiv.Perm (Fin 3)}
    {a b c : Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
    {T : ∀ j, OrientedTangleDiagram (ss j)}
    {m : ℕ} {J : D.PieceRegion (withActive (OrientedTangleDiagram.triangle h₀ a b c) T) → Fin m}
    {ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.triangle h₀ a b c) T))) ≃
      D.SeamLoop (withActive (OrientedTangleDiagram.triangle h₀ a b c) T)}
    {hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.triangle h₀ a b c) T) J}
    {m' : ℕ} {J' : D.PieceRegion (withActive (OrientedTangleDiagram.triangle' h₀ a b c) T) → Fin m'}
    {ν' : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.triangle' h₀ a b c) T))) ≃
      D.SeamLoop (withActive (OrientedTangleDiagram.triangle' h₀ a b c) T)}
    {hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.triangle' h₀ a b c) T) J'}
    {Ψ} (h : IsMovieValue (R := R) (ω := ω)
      (Movie.snoc (Movie.nil _) (.act D (.r3 h₀ a b c) T J ν hJ J' ν' hJ')) Ψ) (Φ) :
    IsMovieValue (R := R) (ω := ω)
        (Movie.snoc (Movie.nil _) (.act D (.r3Inv h₀ a b c) T J' ν' hJ' J ν hJ)) Φ ↔
      Φ ≫ Ψ = 𝟙 _ ∧ Ψ ≫ Φ = 𝟙 _ := by
  have one := fun {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (φ : recordComplex R ω X ⟶ recordComplex R ω Y) =>
    (StepMapSanity.isMovieMap_nil_and_one σ φ).2
  constructor
  · rintro ⟨⟨φ, hφ⟩, hall⟩
    obtain ⟨hω, e, rfl, hinv⟩ := (one _ φ).1 hφ
    rw [← hall _ hφ, ← h.2 e.inv ((one _ _).2 ⟨hω, hinv⟩)]
    exact ⟨(HomotopyCategory.isoOfHomotopyEquiv e).hom_inv_id,
      (HomotopyCategory.isoOfHomotopyEquiv e).inv_hom_id⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨⟨χ, hχ⟩, hall⟩ := h
    have hΨ := hall χ hχ
    obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective Φ
    let e : HomotopyEquiv _ _ :=
      { hom := φ
        inv := χ
        homotopyHomInvId := HomotopyCategory.homotopyOfEq _ _
          ((Functor.map_comp _ φ χ).trans (by rw [hΨ, h₁, CategoryTheory.Functor.map_id]))
        homotopyInvHomId := HomotopyCategory.homotopyOfEq _ _
          ((Functor.map_comp _ χ φ).trans (by rw [hΨ, h₂, CategoryTheory.Functor.map_id])) }
    obtain ⟨hω, hχ'⟩ := (one _ χ).1 hχ
    refine ⟨⟨φ, (one _ φ).2 ⟨hω, e, rfl, hχ'⟩⟩, fun φ' hφ' => ?_⟩
    obtain ⟨-, e', rfl, hinv⟩ := (one _ φ').1 hφ'
    have hinv' := hall _ ((one _ e'.inv).2 ⟨hω, hinv⟩)
    calc (HomotopyCategory.quotient _ _).map e'.hom
        = (HomotopyCategory.quotient _ _).map e'.hom ≫
            (Ψ ≫ (HomotopyCategory.quotient _ _).map φ) :=
          ((congrArg _ h₂).trans (Category.comp_id _)).symm
      _ = ((HomotopyCategory.quotient _ _).map e'.hom ≫
            (HomotopyCategory.quotient _ _).map e'.inv) ≫
            (HomotopyCategory.quotient _ _).map φ := by rw [hinv', Category.assoc]
      _ = _ := by
          refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
          exact (HomotopyCategory.isoOfHomotopyEquiv e').hom_inv_id

open CyclicClosure in
/-- **A third move has a value** over the Gaussian integers at `ω = i`, and modulo two: on three
strands, the middle one against the others, closed by nested arcs, all its chain maps are
homotopic. -/
theorem exists_isMovieValue_r3 :
    (∃ Φ, IsMovieValue (R := GaussianInt) (ω := gaussianI)
      (Movie.snoc (Movie.nil _) (.act CyclicClosure.code (.r3 (1 : Equiv.Perm (Fin 3)) true false true) CyclicClosure.others
        CyclicClosure.region₀ CyclicClosure.seam₀ CyclicClosure.isRegionGluing₀ CyclicClosure.region₁ CyclicClosure.seam₁ CyclicClosure.isRegionGluing₁)) Φ) ∧
    ∃ Φ, IsMovieValue (R := ZMod 2) (ω := 1)
      (Movie.snoc (Movie.nil _) (.act CyclicClosure.code (.r3 (1 : Equiv.Perm (Fin 3)) true false true) CyclicClosure.others
        CyclicClosure.region₀ CyclicClosure.seam₀ CyclicClosure.isRegionGluing₀ CyclicClosure.region₁ CyclicClosure.seam₁ CyclicClosure.isRegionGluing₁)) Φ := by
  have hG : (gaussianI : GaussianInt) ^ 2 = -1 := by decide +kernel
  have h2 : ((1 : (ZMod 2)ˣ) : ZMod 2) ^ 2 = -1 := by decide +kernel
  refine ⟨⟨(HomotopyCategory.quotient _ _).map (moveMap hG), ⟨moveMap hG,
      (StepMapSanity.isMovieMap_nil_and_one _ _).2.2
        ⟨hG, MoveThreeSanity.isThirdMoveMap_moveMap hG⟩⟩, fun φ hφ => ?_⟩,
    ⟨(HomotopyCategory.quotient _ _).map (moveMap h2), ⟨moveMap h2,
      (StepMapSanity.isMovieMap_nil_and_one _ _).2.2
        ⟨h2, MoveThreeSanity.isThirdMoveMap_moveMap h2⟩⟩, fun φ hφ => ?_⟩⟩
  · exact HomotopyCategory.eq_of_homotopy _ _ (MoveThreeSanity.homotopic_of_isThirdMoveMap_gaussian
      ((StepMapSanity.isMovieMap_nil_and_one _ φ).2.1 hφ).2
      (MoveThreeSanity.isThirdMoveMap_moveMap hG)).some
  · exact HomotopyCategory.eq_of_homotopy _ _ (MoveThreeSanity.homotopic_of_isThirdMoveMap
      ((StepMapSanity.isMovieMap_nil_and_one _ φ).2.1 hφ).2
      (MoveThreeSanity.isThirdMoveMap_moveMap h2)).some

open NestedClosure in
/-- Over two elements no value of a third move between closed triangles is zero. -/
theorem isMovieValue_r3_ne_zero {Φ}
    (h : IsMovieValue (R := ZMod 2) (ω := 1)
      (Movie.snoc (Movie.nil _) (.act NestedClosure.code (.r3 (1 : Equiv.Perm (Fin 3)) true true true) NestedClosure.others
        NestedClosure.region₀ NestedClosure.seam₀ NestedClosure.isRegionGluing₀ NestedClosure.region₁ NestedClosure.seam₁ NestedClosure.isRegionGluing₁)) Φ) : Φ ≠ 0 := by
  rintro rfl
  obtain ⟨⟨φ, hφ⟩, hall⟩ := h
  obtain ⟨H⟩ : Nonempty (Homotopy (0 : _) φ) :=
    ⟨HomotopyCategory.homotopyOfEq _ _ ((Functor.map_zero _ _ _).trans (hall φ hφ).symm)⟩
  exact not_isThirdMoveMap_zero (MoveThreeSanity.isThirdMoveMap_of_homotopy
    ((StepMapSanity.isMovieMap_nil_and_one _ φ).2.1 hφ).2 H)

/-- A renumbering has at most one chain map, so its movie has a value as soon as it has one. -/
theorem isMovieValue_relabel {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) (h : X.IsRelabelling Y e r π)
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y} (hφ : IsStepMap (.relabel e r π h) φ) :
    IsMovieValue (Movie.snoc (Movie.nil X) (.relabel e r π h))
      ((HomotopyCategory.quotient _ _).map φ) := by
  refine isMovieValue_of_unique _ hφ fun ψ hψ => StepMapSanity.hom_ext_of_entries fun a a' => ?_
  rcases hψ a a' with ⟨-, ⟨ha, _, hx⟩ | ⟨ha, hx⟩⟩ <;>
    rcases hφ a a' with ⟨-, ⟨ha', _, hy⟩ | ⟨ha', hy⟩⟩
  · exact hx.trans hy.symm
  · exact absurd ha ha'
  · exact absurd ha' ha
  · exact hx.trans hy.symm

/-- A renumbering that keeps every name has the identity as its value, at any diagram. -/
theorem isMovieValue_keep (X : OrientedTangleDiagram [])
    (h : X.IsRelabelling X (Equiv.refl _) (fun _ => 0) (Equiv.refl _)) :
    IsMovieValue (R := R) (ω := ω)
      (Movie.snoc (Movie.nil X) (.relabel (Equiv.refl _) (fun _ => 0) (Equiv.refl _) h)) (𝟙 _) := by
  have hval := isMovieValue_relabel (R := R) (ω := ω) _ _ _ h
    ((StepMapSanity.isStepMap_keep_iff X h (𝟙 _)).2 rfl)
  rwa [CategoryTheory.Functor.map_id] at hval

open HopfSwap BarNatan in
/-- **The rule for exchanging two crossings, as a value**: the movie that exchanges the crossings
of the Hopf link has a value, and each of its chain maps has as entry minus the product from a
state with both crossings resolved in the disoriented way and the product from every other. -/
theorem isMovieValue_hopf_exchange :
    let m := Movie.snoc (Movie.nil (hopfLink true))
      (MovieStep.relabel exchange turns (Equiv.refl _) HopfSwap.isRelabelling)
    ∃ Φ, IsMovieValue (R := R) (ω := ω) m Φ ∧ ∀ φ, IsMovieMap m φ →
      (HomotopyCategory.quotient _ _).map φ = Φ ∧
      ∀ a, ∃ hp : IsSeamPairing (Diagram.PD.stateMate (relabelMate (X := hopfLink true)
          (Y := hopfLink true) exchange (a := a) (a' := a ∘ exchange.symm))),
        chainEntry φ a (a ∘ exchange.symm) =
          (if ∀ c, IsDisoriented (hopfLink true) a c then (-1 : R) else 1) •
            DisCob.ofSurface (Diagram.PD.stateSurface hp (RelabelJoin (X := hopfLink true)
              (Y := hopfLink true) exchange turns (Equiv.refl _))) := by
  intro m
  obtain ⟨φ, ⟨hφ, he⟩, -⟩ := StepMapSanity.isStepMap_hopf_exchange (R := R) (ω := ω)
  refine ⟨_, isMovieValue_relabel _ _ _ _ hφ, fun ψ hψ => ?_⟩
  have hs := (StepMapSanity.isMovieMap_nil_and_one _ ψ).2.1 hψ
  obtain ⟨χ, hχ, hu⟩ := StepMapSanity.existsUnique_isStepMap_relabel (R := R) (ω := ω) exchange
    turns (Equiv.refl _) HopfSwap.isRelabelling
  obtain rfl : ψ = φ := (hu ψ hs).trans (hu φ hφ).symm
  exact ⟨rfl, fun a => ⟨(he a).choose, (he a).choose_spec.1⟩⟩

open HopfSwap BarNatan in
/-- Over the field with seventeen elements the value of the exchange is not that of the rule with
all signs one: no chain map of the movie has the product as its entry at the state where both
crossings are resolved in the disoriented way, and there is such a state. -/
theorem isMovieMap_hopf_exchange_negates :
    (∃ a, ∀ c, IsDisoriented (hopfLink true) a c) ∧
    ∀ φ : recordComplex (ZMod 17) 1 (hopfLink true) ⟶ recordComplex (ZMod 17) 1 (hopfLink true),
      IsMovieMap (Movie.snoc (Movie.nil (hopfLink true))
        (MovieStep.relabel exchange turns (Equiv.refl _) HopfSwap.isRelabelling)) φ →
      ∀ a, (∀ c, IsDisoriented (hopfLink true) a c) →
        ∀ hp : IsSeamPairing (Diagram.PD.stateMate (relabelMate (X := hopfLink true)
          (Y := hopfLink true) exchange (a := a) (a' := a ∘ exchange.symm))),
        chainEntry φ a (a ∘ exchange.symm) ≠
          DisCob.ofSurface (Diagram.PD.stateSurface hp (RelabelJoin (X := hopfLink true)
            (Y := hopfLink true) exchange turns (Equiv.refl _))) := by
  refine ⟨by decide +kernel, fun φ hφ => ?_⟩
  have hs := (StepMapSanity.isMovieMap_nil_and_one _ φ).2.1 hφ
  obtain ⟨ψ, hψ, hne⟩ := StepMapSanity.isStepMap_hopf_negates
  obtain ⟨χ, hχ, hu⟩ := StepMapSanity.existsUnique_isStepMap_relabel (R := ZMod 17) (ω := 1)
    exchange turns (Equiv.refl _) HopfSwap.isRelabelling
  obtain rfl : φ = ψ := (hu φ hs).trans (hu ψ hψ).symm
  exact hne

/-- A homotopy equivalence that is a map adding a curl gives inverse values to the two moves. -/
theorem isMovieValue_curl_pair {d : ℕ} {ss : Fin d → List Bool} {b a : Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) []}
    {T : ∀ j, OrientedTangleDiagram (ss j)} {m J ν hJ m' J' ν' hJ'}
    (hω : (ω : R) ^ 2 = -1)
    (e : HomotopyEquiv
      (recordComplex R ω (D.composite (withActive (OrientedTangleDiagram.strand a) T) (m := m) J ν hJ))
      (recordComplex R ω
        (D.composite (withActive (OrientedTangleDiagram.kink b a) T) (m := m') J' ν' hJ')))
    (he : IsKinkMap b a e.hom) :
    ∃ Ψ Φ, IsMovieValue (R := R) (ω := ω)
        (Movie.snoc (Movie.nil _) (.act D (.r1Inv b a) T J ν hJ J' ν' hJ')) Ψ ∧
      IsMovieValue (R := R) (ω := ω)
        (Movie.snoc (Movie.nil _) (.act D (.r1 b a) T J' ν' hJ' J ν hJ)) Φ ∧
      Ψ ≫ Φ = 𝟙 _ ∧ Φ ≫ Ψ = 𝟙 _ := by
  have hΨ := isMovieValue_of_unique (R := R) (ω := ω) (.act D (.r1Inv b a) T J ν hJ J' ν' hJ')
    (φ := e.hom) ⟨hω, he⟩ fun ψ hψ => StepMapSanity.hom_ext_of_entries
      fun s t => MoveOneTwoSanity.isKinkMap_unique _ _ hψ.2 he s t
  have h₁ := (HomotopyCategory.isoOfHomotopyEquiv e).hom_inv_id
  have h₂ := (HomotopyCategory.isoOfHomotopyEquiv e).inv_hom_id
  exact ⟨_, (HomotopyCategory.quotient _ _).map e.inv, hΨ,
    (isMovieValue_r1_iff hΨ _).2 ⟨h₂, h₁⟩, h₁, h₂⟩

open MovieSanity in
/-- **Both first moves are isomorphisms up to homotopy on a circle**: at `ω = i` adding a curl of
either sign and removing it have values inverse to each other, the positive one for both
directions. -/
theorem isMovieValue_curl_inverse :
    (∀ dir, ∃ Ψ Φ, IsMovieValue (R := GaussianInt) (ω := gaussianI)
        (Movie.snoc (Movie.nil _) (.act (loop dir) (.r1Inv false dir) noPieces
          (loopStrand dir).region (loopStrand dir).seam (loopStrand dir).isRegionGluing
          (loopKink false dir).region (loopKink false dir).seam
          (loopKink false dir).isRegionGluing)) Ψ ∧
      IsMovieValue (R := GaussianInt) (ω := gaussianI)
        (Movie.snoc (Movie.nil _) (.act (loop dir) (.r1 false dir) noPieces
          (loopKink false dir).region (loopKink false dir).seam
          (loopKink false dir).isRegionGluing (loopStrand dir).region (loopStrand dir).seam
          (loopStrand dir).isRegionGluing)) Φ ∧
      Ψ ≫ Φ = 𝟙 _ ∧ Φ ≫ Ψ = 𝟙 _) ∧
    ∃ Ψ Φ, IsMovieValue (R := GaussianInt) (ω := gaussianI)
        (Movie.snoc (Movie.nil _) (.act (loop false) (.r1Inv true false) noPieces
          (loopStrand false).region (loopStrand false).seam (loopStrand false).isRegionGluing
          (loopKink true false).region (loopKink true false).seam
          (loopKink true false).isRegionGluing)) Ψ ∧
      IsMovieValue (R := GaussianInt) (ω := gaussianI)
        (Movie.snoc (Movie.nil _) (.act (loop false) (.r1 true false) noPieces
          (loopKink true false).region (loopKink true false).seam
          (loopKink true false).isRegionGluing (loopStrand false).region (loopStrand false).seam
          (loopStrand false).isRegionGluing)) Φ ∧
      Ψ ≫ Φ = 𝟙 _ ∧ Φ ≫ Ψ = 𝟙 _ := by
  refine ⟨fun dir => ?_, ?_⟩
  · obtain ⟨e, he⟩ := PositiveCurl.exists_isKinkMap dir GaussianInt gaussianI
    exact isMovieValue_curl_pair (by decide) e he
  · obtain ⟨e, he⟩ := CurlRemoval.exists_homotopyEquiv GaussianInt gaussianI
    exact isMovieValue_curl_pair (by decide) e.symm he

open MovieSanity in
/-- **Both second moves are isomorphisms up to homotopy on a closed bigon**: at `ω = i` adding a
bigon of strands of opposite directions and removing it have values inverse to each other. -/
theorem isMovieValue_bigon_inverse :
    ∃ Ψ Φ, IsMovieValue (R := GaussianInt) (ω := gaussianI)
        (Movie.snoc (Movie.nil _) (.act (ring true) (.r2Inv true false) noPieces
          MoveOneTwoSanity.flatRing.region MoveOneTwoSanity.flatRing.seam
          MoveOneTwoSanity.flatRing.isRegionGluing MoveOneTwoSanity.bigonRing.region
          MoveOneTwoSanity.bigonRing.seam MoveOneTwoSanity.bigonRing.isRegionGluing)) Ψ ∧
      IsMovieValue (R := GaussianInt) (ω := gaussianI)
        (Movie.snoc (Movie.nil _) (.act (ring true) (.r2 true false) noPieces
          MoveOneTwoSanity.bigonRing.region MoveOneTwoSanity.bigonRing.seam
          MoveOneTwoSanity.bigonRing.isRegionGluing MoveOneTwoSanity.flatRing.region
          MoveOneTwoSanity.flatRing.seam MoveOneTwoSanity.flatRing.isRegionGluing)) Φ ∧
      Ψ ≫ Φ = 𝟙 _ ∧ Φ ≫ Ψ = 𝟙 _ := by
  obtain ⟨e, he⟩ := MoveOneTwoSanity.isBigonMap_homotopyEquiv GaussianInt gaussianI
  have hω : (gaussianI : GaussianInt) ^ 2 = -1 := by decide
  refine ⟨_, (HomotopyCategory.quotient _ _).map e.inv,
    isMovieValue_of_unique _ (φ := e.hom) ⟨hω, (he _).2 rfl⟩ fun ψ hψ => (he ψ).1 hψ.2,
    ⟨⟨e.inv, (StepMapSanity.isMovieMap_nil_and_one _ _).2.2 ⟨hω, e.symm, rfl, (he _).2 rfl⟩⟩,
      fun φ hφ => ?_⟩,
    (HomotopyCategory.isoOfHomotopyEquiv e).hom_inv_id,
    (HomotopyCategory.isoOfHomotopyEquiv e).inv_hom_id⟩
  obtain ⟨-, e', rfl, he'⟩ := (StepMapSanity.isMovieMap_nil_and_one _ φ).2.1 hφ
  exact HomotopyCategory.eq_of_homotopy _ _ (StepMapSanity.homotopic_of_homotopic_inv e' e.symm
    ⟨Homotopy.ofEq ((he _).1 he')⟩).some

/-- The maps of a joined movie are the composites of maps of the two movies. -/
theorem exists_of_isMovieMap_comp {X Y Z : OrientedTangleDiagram []} (m : Movie X Y)
    (n : @Quiver.Path _ movieQuiver Y Z) {φ : recordComplex R ω X ⟶ recordComplex R ω Z}
    (h : IsMovieMap (@Quiver.Path.comp _ movieQuiver _ _ _ m n) φ) :
    ∃ (α : recordComplex R ω X ⟶ recordComplex R ω Y)
      (β : recordComplex R ω Y ⟶ recordComplex R ω Z),
      IsMovieMap m α ∧ IsMovieMap n β ∧ φ = α ≫ β := by
  induction n with
  | nil => exact ⟨φ, 𝟙 _, h, rfl, (Category.comp_id φ).symm⟩
  | cons n σ ih =>
    obtain ⟨ψ, χ, hψ, hχ, rfl⟩ := h
    obtain ⟨α, β, hα, hβ, rfl⟩ := ih hψ
    exact ⟨α, β ≫ χ, hα, ⟨β, χ, hβ, hχ, rfl⟩, Category.assoc _ _ _⟩

/-- **Functoriality in the movie**: the value of two movies played one after the other is the
composite of their values. -/
theorem isMovieValue_comp {X Y Z : OrientedTangleDiagram []} (m : Movie X Y)
    (n : @Quiver.Path _ movieQuiver Y Z)
    {Φ : (HomotopyCategory.quotient _ _).obj (recordComplex R ω X) ⟶
      (HomotopyCategory.quotient _ _).obj (recordComplex R ω Y)}
    {Ψ : (HomotopyCategory.quotient _ _).obj (recordComplex R ω Y) ⟶
      (HomotopyCategory.quotient _ _).obj (recordComplex R ω Z)}
    (hΦ : IsMovieValue m Φ) (hΨ : IsMovieValue n Ψ) :
    IsMovieValue (@Quiver.Path.comp _ movieQuiver _ _ _ m n) (Φ ≫ Ψ) := by
  obtain ⟨⟨α, hα⟩, hallα⟩ := hΦ
  obtain ⟨⟨β, hβ⟩, hallβ⟩ := hΨ
  refine ⟨⟨α ≫ β, StepMapSanity.isMovieMap_comp m n hα hβ⟩, fun φ hφ => ?_⟩
  obtain ⟨α', β', hα', hβ', rfl⟩ := exists_of_isMovieMap_comp m n hφ
  rw [Functor.map_comp, hallα α' hα', hallβ β' hβ']

open IslandExample in
/-- Over the field with two elements, where `1 ^ 2 = -1`, the birth of a circle on the island has
a value and it is not zero: zero is no value of it. -/
theorem exists_isMovieValue_birth_ne_zero :
    ∃ Φ, IsMovieValue (R := ZMod 2) (ω := 1)
        (Movie.snoc (Movie.nil frame) (.act IslandExample.code (.birth true) others region seam
          isRegionGluing circleRegion circleSeam isRegionGluing_circle)) Φ ∧ Φ ≠ 0 := by
  obtain ⟨φ, hφ⟩ := StepEntrySanity.exists_isMorseMap_birth (R := ZMod 2) (ω := 1)
  have hu : ∀ ψ : recordComplex (ZMod 2) 1 frame ⟶ recordComplex (ZMod 2) 1 circleFrame,
      IsStepMap (.act IslandExample.code (.birth true) others region seam
        isRegionGluing circleRegion circleSeam isRegionGluing_circle) ψ → ψ = φ := fun ψ hψ =>
    StepMapSanity.hom_ext_of_entries fun s t => isActEntry_unique
      (fun _ _ _ _ _ _ _ _ h h' => ⟨h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm,
        h.2.2.trans h'.2.2.symm⟩) (hψ.2 s t) (hφ.2 s t)
  refine ⟨_, isMovieValue_of_unique _ hφ hu, fun h0 => StepMapSanity.not_isStepMap_zero ?_⟩
  have : IsEmpty frame.toCode.1.Crossing := inferInstanceAs (IsEmpty (Fin frame.numCrossings))
  have : IsEmpty circleFrame.toCode.1.Crossing :=
    inferInstanceAs (IsEmpty (Fin circleFrame.numCrossings))
  have he : φ = 0 := eq_of_quotient_map_eq
    (fun r hr => isEmpty_stateLayer frame.toCode.1 frame.toCode.2 hr)
    (fun r hr => isEmpty_stateLayer circleFrame.toCode.1 circleFrame.toCode.2 hr)
    (h0.trans (Functor.map_zero _ _ _).symm)
  exact he ▸ hφ

open IslandExample in
/-- **The sphere is zero**: the birth of a circle followed by its death has the value zero and no
other. -/
theorem isMovieValue_sphere_iff (Φ : (HomotopyCategory.quotient _ _).obj (recordComplex R ω frame) ⟶
      (HomotopyCategory.quotient _ _).obj (recordComplex R ω frame)) :
    IsMovieValue (Movie.snoc (Movie.snoc (Movie.nil frame)
        (.act IslandExample.code (.birth true) others region seam isRegionGluing circleRegion
          circleSeam isRegionGluing_circle))
      (.act IslandExample.code (.death true) others circleRegion circleSeam isRegionGluing_circle
        region seam isRegionGluing)) Φ ↔ Φ = 0 := by
  have h0 := StepMapSanity.isMovieMap_sphere (R := R) (ω := ω)
  refine ⟨fun ⟨⟨φ, hφ⟩, h⟩ => (h φ hφ).symm.trans ?_, ?_⟩
  · rw [(h0 φ).1 hφ]
    exact Functor.map_zero _ _ _
  · rintro rfl
    exact ⟨⟨0, (h0 0).2 rfl⟩, fun φ hφ => (h0 φ).1 hφ ▸ Functor.map_zero _ _ _⟩

open SaddleExample in
/-- A saddle that splits a circle has a value, and so has the death of a circle. -/
theorem exists_isMovieValue_saddle :
    (∃ Φ, IsMovieValue (R := R) (ω := ω) (Movie.snoc (Movie.nil flatFrame)
      (.act SaddleExample.code (.saddle true) IslandExample.others flatRegion flatSeam
        isRegionGluing_flat turnbackRegion turnbackSeam isRegionGluing_turnback)) Φ) ∧
      ∃ Φ, IsMovieValue (R := R) (ω := ω) (Movie.snoc (Movie.nil IslandExample.circleFrame)
        (.act IslandExample.code (.death true) IslandExample.others IslandExample.circleRegion
          IslandExample.circleSeam IslandExample.isRegionGluing_circle IslandExample.region
          IslandExample.seam IslandExample.isRegionGluing)) Φ := by
  obtain ⟨φ, hφ, hu⟩ := StepMapSanity.existsUnique_saddle (R := R) (ω := ω)
  obtain ⟨ψ, hψ, hv⟩ := StepMapSanity.existsUnique_death (R := R) (ω := ω)
  exact ⟨⟨_, isMovieValue_of_unique _ hφ hu⟩, ⟨_, isMovieValue_of_unique _ hψ hv⟩⟩

end ClarkMorrisonWalker.MovieClassTest
