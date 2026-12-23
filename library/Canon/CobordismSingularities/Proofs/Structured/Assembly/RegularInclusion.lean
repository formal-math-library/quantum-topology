import Canon.CobordismSingularities.Proofs.Assembly.Constancy.Regular
import Canon.CobordismSingularities.Proofs.Structured.Assembly.RadialPath
import Canon.CobordismSingularities.Proofs.Structured.Assembly.Regular

/-!
# The bordisms with structure as bordisms without singular points

A tuple of bordisms with a structure in the bundle of codimension zero, with radial coordinates
bounded below, is a bordism with structured singularities and empty singular strata. In
particular shifting to the radial coordinates one gives a natural map from the bordisms with
structure, and it reaches every object up to a path.

## Main definitions

* `CobordismSingularities.Structured.ofRegular`: the bordism given by such a tuple.
* `CobordismSingularities.Structured.regularInclusion`: the natural map.

## Main results

* `CobordismSingularities.Structured.exists_ofRegular_eq`: bordisms with empty singular strata
  are of this kind.
* `CobordismSingularities.Structured.exists_π₀_mk_eq_regularInclusion`: every object is joined
  to one in the image.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

noncomputable section

namespace CobordismSingularities.Structured

/-- Tuples of bordisms with a structure in the bundle of codimension zero. -/
abbrev RegularTuple {n k : ℕ} (X : StructuredShape n k) (m : ℕ) (K : Fin n → ℕ) (l : ℕ) : Type :=
  StableStrTuple (EuclideanSpace ℝ (Fin (n - ((0 : Fin (k + 1)) : ℕ)))) (X.bundle 0).Fiber
    (n - ((0 : Fin (k + 1)) : ℕ)) n m K l

variable {n k m m' l l' : ℕ} {X : StructuredShape n k} {K K' : Fin n → ℕ}

/-- The first `k` coordinates of a tuple are bounded below by positive functions. -/
def IsBounded (k : ℕ) {Y : Type} [TopologicalSpace Y] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : Y → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] {d : ℕ} (q : StableStrTuple F E d n m K l) : Prop :=
  ∀ β, ∃ δ : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn δ (boxFamily q.1.1) ∧
    (∀ t ∈ boxFamily q.1.1, 0 < δ t) ∧ ∀ z ∈ q.1.2 β, ∀ a < k, δ z.1.1.2 ≤ z.1.1.1 a

/-- The graphs of the strata given by a tuple without singular points. -/
abbrev regularStrata (q : RegularTuple X m K l) : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l) :=
  Fin.cases (motive := fun j => Fin m → Set (X.Graph j l)) q.1.2 fun _ _ => ∅

/-- A tuple with radial coordinates bounded below is a bordism without singular points. -/
theorem isTuple_of_bound (hX : X.IsDatumShape) (q : RegularTuple X m K l) (hq : IsBounded k q) :
    X.IsTuple q.1.1 (regularStrata q) fun _ _ _ => ∅ := by
  refine ⟨fun j => ?_, fun j β z hz a ha => ?_, fun i j β => ?_, fun i j β => ?_,
    fun i i' j β => ?_, hX⟩
  · refine Fin.cases ?_ (fun i => ?_) j
    · refine Constancy.isBundleStratum_of_pos q fun β z hz a ha => ?_
      obtain ⟨ε, -, hpos, hε⟩ := hq β
      exact (hpos _ (Constancy.subset_box_tuple q β hz)).trans_le (hε z hz a (by simpa using ha))
    · exact isBundleStratum_empty _
  · induction j using Fin.cases with
    | zero =>
      refine absurd ?_ ha
      rcases lt_or_ge a k with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, one_dvd _⟩
    | succ i => exact hz.elim
  · have e : X.wallDomain i j (regularStrata q i.succ β) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, hS, _⟩ => hS.elim
    rw [e]
    exact ⟨fun _ => 0, (Set.image_empty _).symm, continuousOn_empty _, Set.injOn_empty _,
      fun _ hp => hp.elim, fun _ hp => hp.elim, fun _ _ => ⟨0, fun _ hp => hp.elim⟩,
      fun _ hp => hp.elim⟩
  · obtain ⟨ε, hc, hpos, hε⟩ := hq β
    refine ⟨ε, hc, hpos, fun z hz => iff_of_false ?_ fun ⟨_, hS, _⟩ => hS.elim⟩
    obtain ⟨_ | a, ha⟩ := j
    · exact fun h => not_lt.2 (hε z h _ (by have := i.isLt; simp only [radialCoord]; omega)) hz
    · exact id
  · exact ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun _ hS => hS.elim⟩

/-- The bordism without singular points given by a tuple with bounded radial coordinates. -/
def ofRegular (hX : X.IsDatumShape) (q : RegularTuple X m K l) (hq : IsBounded k q) :
    X.Tuple m K l :=
  ⟨(q.1.1, regularStrata q, fun _ _ _ => ∅), isTuple_of_bound hX q hq⟩

/-- Bordisms given by equal tuples are equal. -/
theorem ofRegular_congr {hX : X.IsDatumShape} {q q' : RegularTuple X m K l} {hq : IsBounded k q}
    {hq' : IsBounded k q'}
    (e : q = q') : ofRegular hX q hq = ofRegular hX q' hq' := by
  subst e
  rfl

/-- The restriction of a bordism without singular points is that of the restricted tuple. -/
theorem ofRegular_spatial (hX : X.IsDatumShape) (q : RegularTuple X m K l) (hq : IsBounded k q)
    (f : Fin (l' + 1) → Fin (l + 1)) (hq' : IsBounded k (q.spatial f)) :
    (ofRegular hX q hq).spatial f = ofRegular hX (q.spatial f) hq' := by
  refine StructuredShape.Tuple.ext rfl (fun j β => ?_) fun _ _ _ => Set.preimage_empty
  induction j using Fin.cases with
  | zero => rfl
  | succ i => exact Set.preimage_empty

/-- A bordism with empty singular strata is given by its stratum of codimension zero. -/
theorem exists_ofRegular_eq (p : X.Tuple m K l)
    (h : ∀ (i : Fin k) β, p.strata i.succ β = ∅) :
    ∃ (q : RegularTuple X m K l) (hq : IsBounded k q), ofRegular p.2.isDatumShape q hq = p := by
  choose ε hc hpos hε using fun β => exists_radial_bound p β fun i => h i β
  obtain ⟨q, hq⟩ := Constancy.exists_tuple_of_isBundleStratum (p.2.1 0) fun β z hz a ha =>
    ((hpos β _ (p.subset_box 0 β hz)).trans_le (hε β z hz a (by simpa using ha))).ne'
  have hI : q.1.1 = p.intervals := congrArg Prod.fst hq
  have hG : q.1.2 = p.strata 0 := congrArg Prod.snd hq
  refine ⟨q, fun β => ⟨ε β, hI ▸ hc β, hI ▸ hpos β, hG ▸ hε β⟩,
    StructuredShape.Tuple.ext hI (fun j β => ?_)
      fun i j β => (walls_eq_empty p i j β (h i β)).symm⟩
  induction j using Fin.cases with
  | zero => exact congrFun hG β
  | succ i => exact (h i β).symm

/-- The shifted tuple has radial coordinates bounded below. -/
theorem isBounded_frontTuple (q : RegularTuple X m K l) : IsBounded k (frontTuple k q) := fun β =>
  ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos,
    fun _ hz _ ha => (eq_one_of_mem_frontTuple k q β hz ha).ge⟩

variable (X)

/-- **The bordisms with a structure in the bundle of codimension zero, at radial coordinates one,
as bordisms with empty singular strata.** -/
def regularInclusion (hX : X.IsDatumShape) :
    PBordStrGamma (EuclideanSpace ℝ (Fin (n - ((0 : Fin (k + 1)) : ℕ)))) (X.bundle 0).Fiber
      (n - ((0 : Fin (k + 1)) : ℕ)) n ⟶ X.bord where
  app _ :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p =>
            ofRegular hX (frontTuple k p) (isBounded_frontTuple p)
          naturality := fun L L' f => by
            ext p : 3
            refine StructuredShape.Tuple.ext rfl (fun j β => ?_)
              fun _ _ _ => Set.preimage_empty.symm
            induction j using Fin.cases with
            | zero => exact congrFun (congrArg (fun t => t.1.2)
                (frontTuple_spatial k f.unop.toOrderHom p)) β
            | succ i => exact Set.preimage_empty.symm }
      naturality := fun K K' g => by
        ext L p : 4
        refine StructuredShape.Tuple.ext rfl (fun j β => ?_) fun _ _ _ => (Set.empty_inter _).symm
        induction j using Fin.cases with
        | zero => exact congrFun (congrArg (fun t => t.1.2)
            (frontTuple_reindex k (fun i => (g.unop i).toOrderHom) p)) β
        | succ i => exact (Set.empty_inter _).symm }
  naturality m m' f := by
    ext K L p : 6
    refine StructuredShape.Tuple.ext rfl (fun j β => ?_) fun _ _ _ => ?_
    · induction j using Fin.cases with
      | zero => exact congrFun (congrArg (fun t => t.1.2) (frontTuple_gamma k f.hom.toFun p)) β
      | succ i => exact ((Set.iUnion_congr fun _ => Set.iUnion_empty).trans Set.iUnion_empty).symm
    · exact ((Set.iUnion_congr fun _ => Set.iUnion_empty).trans Set.iUnion_empty).symm

/-- **Every object is joined to an object of the bordisms with structure.** -/
theorem exists_π₀_mk_eq_regularInclusion (hn : 0 < n) (y : X.Tuple 1 (fun _ => 0) 0) :
    ∃ q : RegularTuple X 1 (fun _ => 0) 0,
      SSet.π₀.mk (y : ((X.bord.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌) = SSet.π₀.mk
        ((((regularInclusion X y.2.isDatumShape).app (1 : ℕ)).app (op (zeroIndex n))).app
            (op ⦋0⦌) q) := by
  have hs : ∀ (i : Fin k) β, y.strata i.succ β = ∅ := fun i =>
    eq_empty_of_pos y hn rfl _ (Nat.succ_pos _)
  obtain ⟨q, hq, hy⟩ := exists_ofRegular_eq y hs
  obtain ⟨e, he, he0, he1⟩ := exists_radialPath k q hq
  refine ⟨q, ?_⟩
  have hz : (SimplexCategory.δ (1 : Fin 2)).op.unop.toOrderHom.toFun = fun _ => 0 :=
    funext fun i => by
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      rfl
  have ho : (SimplexCategory.δ (0 : Fin 2)).op.unop.toOrderHom.toFun = fun _ => 1 :=
    funext fun i => by
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      rfl
  refine SSet.π₀.sound (SSet.Edge.mk
    (ofRegular y.2.isDatumShape e he : ((X.bord.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋1⦌) ?_ ?_)
  · show (ofRegular y.2.isDatumShape e he).spatial _ = y
    exact ((congrArg (StructuredShape.Tuple.spatial · (ofRegular y.2.isDatumShape e he)) hz).trans
      ((ofRegular_spatial y.2.isDatumShape e he _ (he0.symm ▸ hq)).trans
          (ofRegular_congr he0))).trans hy
  · show (ofRegular y.2.isDatumShape e he).spatial _ =
        ofRegular y.2.isDatumShape (frontTuple k q) (isBounded_frontTuple q)
    exact (congrArg (StructuredShape.Tuple.spatial · (ofRegular y.2.isDatumShape e he)) ho).trans
      ((ofRegular_spatial y.2.isDatumShape e he _ (he1.symm ▸ isBounded_frontTuple q)).trans
          (ofRegular_congr he1))

end CobordismSingularities.Structured
