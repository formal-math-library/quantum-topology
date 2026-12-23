import Canon.Jacobi.MixedAction
import Canon.Jacobi.Algebra
import Canon.Jacobi.MixedSpace.Sanity
import Canon.Jacobi.Product.Sanity
import Canon.Lemmas.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.Wheeling.ModulePlumbing

/-!
# Tests for the actions of closed and of open diagrams on the spaces of mixed diagrams

* The action at a site is, at a component of the skeleton, the action `#` of the closed
  diagrams along it and, at a label, the action `∪` of the open diagrams at it.
* The action `#` along a component is the connected sum of the library along that component and
  the scalar multiplication of the module structure by connected sum. On diagrams it inserts
  the closed diagram into the component; the class does not depend on the cut of the Wilson
  loop nor on the place of insertion, and the action is the only linear map with these values.
* The action `∪` at a label is the disjoint union of the library at that label; on diagrams it
  adds the legs of the open diagram to the legs of the label, and it is the only linear map
  with these values.
* Both are actions of algebras: a product acts as the composition and the empty diagram as the
  identity. Degrees add. All these actions commute with each other: along two components, at
  two labels, along a component and at a label; so every one of them is two-sided.
* For one circle and no labels the action `#` is the product of the algebra of closed
  diagrams: a chord acting on the circle with one chord gives two chords side by side, not two
  crossing chords.
* For one interval and no labels the algebra that acts is the algebra of the diagrams on the
  interval: closing the line is a bijection from these onto the closed diagrams, and the closure
  of a linear diagram acts by the product of linear diagrams.
* For no skeleton and one label the action `∪` is the product of the algebra of open diagrams,
  under the bijection `C(∅ | y) = B` of the open diagrams with the mixed diagrams.
* On two strands the chord acts along either strand by a nonzero diagram, which is not the
  diagram without chords and depends on the strand; with two labels the strut acts at either
  label by a nonzero diagram, which is not the empty one and depends on the label. On a circle
  with one label, the strut added at the label to the chord on the circle is not a second chord.
-/

noncomputable section

namespace Jacobi

namespace MixedActionSanity

open SmallDiagram TangleDiagram TangleSpace MixedSpace

section laws

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {X : Type} [DecidableEq X]
  (closed : X → Bool) (Y : Type) [DecidableEq Y]

/-! ### The action of closed diagrams -/

/-- The action along the component `x` is the connected sum of the library along `x`. -/
theorem skeletonAction_apply (x : X) (a : ClosedSpace k) (v : MixedSpace k closed Y) :
    skeletonAction k closed Y x a v
      = connSum k (mixedKinds closed Y) (Sum.inl x) (mixedKinds_inl closed Y x) a v :=
  rfl

/-- The class of a closed diagram `D` sends the class of a mixed diagram `E` to the class of
the diagram in which `D` is inserted into the component `x` of `E`. -/
theorem skeletonAction_of_of (x : X) (D : TangleDiagram Unit) (E : TangleDiagram (X ⊕ Y)) :
    skeletonAction k closed Y x (of k (fun _ : Unit => SiteKind.circle) D)
        (of k (mixedKinds closed Y) E)
      = of k (mixedKinds closed Y) (unionAt (Sum.inl x) D E) :=
  connSum_of_of k _ _ (mixedKinds_inl closed Y x) D E

/-- The action is well defined on diagrams: it does not depend on the place where the Wilson
loop of the closed diagram is cut nor on the presentation of the mixed diagram. -/
theorem skeletonAction_of_of_eq_of_iso (x : X) {D D' : TangleDiagram Unit}
    (hD : Iso (fun _ : Unit => SiteKind.circle) D D') {E E' : TangleDiagram (X ⊕ Y)}
    (hE : Iso (mixedKinds closed Y) E E') :
    skeletonAction k closed Y x (of k (fun _ : Unit => SiteKind.circle) D)
        (of k (mixedKinds closed Y) E)
      = of k (mixedKinds closed Y) (unionAt (Sum.inl x) D' E') :=
  ProductTest.connSum_of_of_eq_of_iso k _ _ (mixedKinds_inl closed Y x) hD hE

/-- The action does not depend on the place of the component `x` where the closed diagram is
inserted: if the legs of `E` on `x` are the list `l₁` followed by the list `l₂`, the result is
the class of the diagram in which the legs of `D` stand between `l₁` and `l₂`. -/
theorem skeletonAction_of_of_eq_of_legs_eq (x : X) (D : TangleDiagram Unit)
    (E : TangleDiagram (X ⊕ Y)) {l₁ l₂ : List E.L} (h : E.legs (Sum.inl x) = l₁ ++ l₂) :
    skeletonAction k closed Y x (of k (fun _ : Unit => SiteKind.circle) D)
        (of k (mixedKinds closed Y) E)
      = of k (mixedKinds closed Y) ((unionAt (Sum.inl x) D E).setLegs (Sum.inl x)
          (l₁.map Sum.inr ++ ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr))) :=
  ProductTest.connSum_of_of_eq_of_legs_eq k _ _ (mixedKinds_inl closed Y x) D E h

/-- The action along `x` is the only linear map which takes the classes of a closed diagram
and of a mixed diagram to the class of the diagram with the first inserted into `x`. -/
theorem skeletonAction_unique (x : X)
    (f : ClosedSpace k →ₗ[k] MixedSpace k closed Y →ₗ[k] MixedSpace k closed Y)
    (hf : ∀ (D : TangleDiagram Unit) (E : TangleDiagram (X ⊕ Y)),
      f (of k (fun _ : Unit => SiteKind.circle) D) (of k (mixedKinds closed Y) E)
        = of k (mixedKinds closed Y) (unionAt (Sum.inl x) D E)) :
    f = (skeletonAction k closed Y x).toLinearMap :=
  ProductTest.connSum_unique k _ _ (mixedKinds_inl closed Y x) f hf

/-- A connected sum of two closed diagrams acts as one after the other. -/
theorem skeletonAction_connSum (x : X) (a b : ClosedSpace k) (v : MixedSpace k closed Y) :
    skeletonAction k closed Y x
        (connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) a b) v
      = skeletonAction k closed Y x a (skeletonAction k closed Y x b v) := by
  rw [← ClosedSpace.mul_def, map_mul]
  rfl

/-- The closed diagram without vertices acts as the identity. -/
theorem skeletonAction_of_empty (x : X) (v : MixedSpace k closed Y) :
    skeletonAction k closed Y x (of k (fun _ : Unit => SiteKind.circle) (empty Unit)) v = v := by
  rw [← ClosedSpace.one_def, map_one]
  rfl

/-- Degrees add under the action of closed diagrams. -/
theorem skeletonAction_mem_degreePart (x : X) {i j : ℕ} {a : ClosedSpace k}
    {v : MixedSpace k closed Y} (ha : a ∈ degreePart k (fun _ : Unit => SiteKind.circle) i)
    (hv : v ∈ degreePart k (mixedKinds closed Y) j) :
    skeletonAction k closed Y x a v ∈ degreePart k (mixedKinds closed Y) (i + j) :=
  connSum_mem_degreePart k _ _ (mixedKinds_inl closed Y x) ha hv

/-! ### The action of open diagrams -/

/-- The action at the label `y` is the disjoint union of the library at `y`. -/
theorem labelAction_apply (y : Y) (a : OpenSpace k) (v : MixedSpace k closed Y) :
    labelAction k closed Y y a v = union k (mixedKinds closed Y) (Sum.inr y) (Or.inr rfl) a v :=
  rfl

/-- The class of an open diagram `D` sends the class of a mixed diagram `E` to the class of the
disjoint union of the two, the legs of `D` being added to the legs of label `y`. -/
theorem labelAction_of_of (y : Y) (D : TangleDiagram Unit) (E : TangleDiagram (X ⊕ Y)) :
    labelAction k closed Y y (of k (fun _ : Unit => SiteKind.asterisk) D)
        (of k (mixedKinds closed Y) E)
      = of k (mixedKinds closed Y) (unionAt (Sum.inr y) D E) :=
  union_of_of k _ _ (Or.inr rfl) D E

/-- The action at `y` is the only linear map which takes the classes of an open diagram and of
a mixed diagram to the class of their disjoint union with the new legs labelled `y`. -/
theorem labelAction_unique (y : Y)
    (f : OpenSpace k →ₗ[k] MixedSpace k closed Y →ₗ[k] MixedSpace k closed Y)
    (hf : ∀ (D : TangleDiagram Unit) (E : TangleDiagram (X ⊕ Y)),
      f (of k (fun _ : Unit => SiteKind.asterisk) D) (of k (mixedKinds closed Y) E)
        = of k (mixedKinds closed Y) (unionAt (Sum.inr y) D E)) :
    f = (labelAction k closed Y y).toLinearMap :=
  ProductTest.union_unique k _ _ (Or.inr rfl) f hf

/-- A disjoint union of two open diagrams acts as one after the other. -/
theorem labelAction_union (y : Y) (a b : OpenSpace k) (v : MixedSpace k closed Y) :
    labelAction k closed Y y (union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) a b) v
      = labelAction k closed Y y a (labelAction k closed Y y b v) := by
  rw [← OpenSpace.mul_def, map_mul]
  rfl

/-- The empty open diagram acts as the identity. -/
theorem labelAction_of_empty (y : Y) (v : MixedSpace k closed Y) :
    labelAction k closed Y y (of k (fun _ : Unit => SiteKind.asterisk) (empty Unit)) v = v := by
  rw [← OpenSpace.one_def, map_one]
  rfl

/-- Degrees add under the action of open diagrams. -/
theorem labelAction_mem_degreePart (y : Y) {i j : ℕ} {a : OpenSpace k}
    {v : MixedSpace k closed Y} (ha : a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) i)
    (hv : v ∈ degreePart k (mixedKinds closed Y) j) :
    labelAction k closed Y y a v ∈ degreePart k (mixedKinds closed Y) (i + j) :=
  union_mem_degreePart k _ _ (Or.inr rfl) ha hv

/-- The actions of open diagrams at any two labels commute; at one label this says that the
left action is also a right action. -/
theorem commute_labelAction (y y' : Y) (a b : OpenSpace k) :
    Commute (labelAction k closed Y y a) (labelAction k closed Y y' b) := by
  by_cases h : y = y'
  · subst h
    exact (Commute.all a b).map (labelAction k closed Y y)
  · have hne : (Sum.inr y : X ⊕ Y) ≠ Sum.inr y' := fun e => h (Sum.inr.inj e)
    refine LinearMap.ext fun v => ?_
    change union k (mixedKinds closed Y) (Sum.inr y) (Or.inr rfl) a
        (union k (mixedKinds closed Y) (Sum.inr y') (Or.inr rfl) b v)
      = union k (mixedKinds closed Y) (Sum.inr y') (Or.inr rfl) b
        (union k (mixedKinds closed Y) (Sum.inr y) (Or.inr rfl) a v)
    induction a using induction_on with
    | h0 => simp
    | hof D =>
      induction b using induction_on with
      | h0 => simp
      | hof D' =>
        induction v using induction_on with
        | h0 => simp
        | hof E =>
          rw [union_of_of, union_of_of, union_of_of, union_of_of]
          exact (of_iso (ProductTest.iso_unionAt_unionAt_of_ne _ hne D D' E)).symm
        | hadd v v' hv hv' => simp only [map_add, hv, hv']
        | hsmul r v hv => simp only [map_smul, hv]
      | hadd b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
      | hsmul r b hb => simp only [map_smul, LinearMap.smul_apply, hb]
    | hadd a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
    | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The action of open diagrams at a label and the action of closed diagrams along a component
commute. -/
theorem commute_labelAction_skeletonAction (y : Y) (x : X) (a : OpenSpace k)
    (c : ClosedSpace k) :
    Commute (labelAction k closed Y y a) (skeletonAction k closed Y x c) :=
  LinearMap.ext fun v =>
    ProductTest.union_connSum_comm k _ (Or.inr rfl) (mixedKinds_inl closed Y x) a c v

/-! ### The action at a site -/

/-- At a component `x` of the skeleton the action is the action `#` of the closed diagrams
along `x`. -/
theorem action_inl (x : X) : action k closed Y (Sum.inl x) = skeletonAction k closed Y x :=
  rfl

/-- At a label `y` the action is the action `∪` of the open diagrams at `y`. -/
theorem action_inr (y : Y) : action k closed Y (Sum.inr y) = labelAction k closed Y y :=
  rfl

/-- At a component `x` the class of a closed diagram `D` sends the class of a mixed diagram `E`
to the class of the diagram in which `D` is inserted into the component `x` of `E`. -/
theorem action_inl_of_of (x : X) (D : TangleDiagram Unit) (E : TangleDiagram (X ⊕ Y)) :
    action k closed Y (Sum.inl x) (of k (fun _ : Unit => SiteKind.circle) D)
        (of k (mixedKinds closed Y) E)
      = of k (mixedKinds closed Y) (unionAt (Sum.inl x) D E) :=
  skeletonAction_of_of k closed Y x D E

/-- At a label `y` the class of an open diagram `D` sends the class of a mixed diagram `E` to
the class of the disjoint union of the two, the legs of `D` being added to the legs of label
`y`. -/
theorem action_inr_of_of (y : Y) (D : TangleDiagram Unit) (E : TangleDiagram (X ⊕ Y)) :
    action k closed Y (Sum.inr y) (of k (fun _ : Unit => SiteKind.asterisk) D)
        (of k (mixedKinds closed Y) E)
      = of k (mixedKinds closed Y) (unionAt (Sum.inr y) D E) :=
  labelAction_of_of k closed Y y D E

/-- The action at a component `x` does not depend on the place of `x` where the closed diagram
is inserted: if the legs of `E` on `x` are the list `l₁` followed by the list `l₂`, the result
is the class of the diagram in which the legs of `D` stand between `l₁` and `l₂`. -/
theorem action_inl_of_of_eq_of_legs_eq (x : X) (D : TangleDiagram Unit)
    (E : TangleDiagram (X ⊕ Y)) {l₁ l₂ : List E.L} (h : E.legs (Sum.inl x) = l₁ ++ l₂) :
    action k closed Y (Sum.inl x) (of k (fun _ : Unit => SiteKind.circle) D)
        (of k (mixedKinds closed Y) E)
      = of k (mixedKinds closed Y) ((unionAt (Sum.inl x) D E).setLegs (Sum.inl x)
          (l₁.map Sum.inr ++ ((D.legs ()).map Sum.inl ++ l₂.map Sum.inr))) :=
  skeletonAction_of_of_eq_of_legs_eq k closed Y x D E h

/-- The space of mixed diagrams is a left module over the algebra at each site: a product acts
as the second factor followed by the first. -/
theorem action_mul (s : X ⊕ Y) (a b : SiteAlgebra k Y s) (v : MixedSpace k closed Y) :
    action k closed Y s (a * b) v = action k closed Y s a (action k closed Y s b v) := by
  rw [map_mul]
  rfl

/-- It is also a right module: a product acts as the first factor followed by the second. -/
theorem action_mul_comm (s : X ⊕ Y) (a b : SiteAlgebra k Y s) (v : MixedSpace k closed Y) :
    action k closed Y s (a * b) v = action k closed Y s b (action k closed Y s a v) := by
  rw [mul_comm, map_mul]
  rfl

/-- The unit of the algebra at a site acts as the identity. -/
theorem action_one (s : X ⊕ Y) (v : MixedSpace k closed Y) : action k closed Y s 1 v = v := by
  rw [map_one]
  rfl

end laws

/-! ### One circle and no labels: the product of closed diagrams -/

/-- For a skeleton of one circle and no labels the action `#` is the product of the algebra of
closed diagrams, under the bijection of the closed diagrams with the mixed diagrams. -/
theorem skeletonAction_embedSites (k : Type*) [CommRing k] [Invertible (2 : k)]
    (a b : ClosedSpace k) :
    skeletonAction k (fun _ : Unit => true) Empty () a
        (embedSites k (fun _ : Unit => SiteKind.circle) _ (isPartialInv_inl Unit Empty)
          (fun _ => rfl) b)
      = embedSites k (fun _ : Unit => SiteKind.circle) _ (isPartialInv_inl Unit Empty)
          (fun _ => rfl) (a * b) :=
  (embedSites_connSum k _ _ (isPartialInv_inl Unit Empty) (fun _ => rfl) () (Or.inr rfl)
    (mixedKinds_inl (fun _ : Unit => true) Empty ()) a b).symm

/-- A chord acting on the circle with one chord gives two chords side by side. -/
theorem skeletonAction_strut_strut :
    skeletonAction ℚ (fun _ : Unit => true) Empty () (of ℚ (fun _ : Unit => SiteKind.circle) strut)
        (of ℚ _ (strut.embedSites (isPartialInv_inl Unit Empty)))
      = of ℚ _ (parallelChords.embedSites (isPartialInv_inl Unit Empty)) := by
  rw [← embedSites_of ℚ (fun _ : Unit => SiteKind.circle) _ (isPartialInv_inl Unit Empty)
      (fun _ => rfl) strut,
    ← embedSites_of ℚ (fun _ : Unit => SiteKind.circle) _ (isPartialInv_inl Unit Empty)
      (fun _ => rfl) parallelChords, skeletonAction_embedSites, ClosedSpace.mul_def,
    ProductTest.connSum_strut_strut]

/-- It does not give two crossing chords. -/
theorem skeletonAction_strut_strut_ne_crossedChords :
    skeletonAction ℚ (fun _ : Unit => true) Empty () (of ℚ (fun _ : Unit => SiteKind.circle) strut)
        (of ℚ _ (strut.embedSites (isPartialInv_inl Unit Empty)))
      ≠ of ℚ _ (crossedChords.embedSites (isPartialInv_inl Unit Empty)) := by
  rw [skeletonAction_strut_strut]
  exact MixedSpaceSanity.of_parallelChords_ne_of_crossedChords

/-! ### One interval and no labels: the product of linear diagrams -/

/-- The connected sum along the line with the closure of a linear diagram is the product of
linear diagrams, the stacking along the line. -/
theorem connSum_lineClosure (k : Type*) [CommRing k] [Invertible (2 : k)]
    (a b : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    connSum k (fun _ : Unit => SiteKind.interval) () (Or.inl rfl) (lineClosure k a) b = a * b := by
  induction a using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero, LinearMap.zero_apply, zero_mul]
  | hof D =>
    induction b using TangleSpace.induction_on with
    | h0 => rw [map_zero, mul_zero]
    | hof E =>
      have h1 : (of k (fun _ : Unit => SiteKind.interval) D * of k _ E)
          = of k (fun _ : Unit => SiteKind.interval) (D.stack E) :=
        stack_of_of k _ _ D E
      rw [h1, lineClosure_of, connSum_of_of]
      refine of_iso (Iso.of_same rfl (fun t => ?_) _ _ _ _ _ _ _ _)
      exact if_pos (Subsingleton.elim t ()) ▸ rfl
    | hadd x y hx hy => rw [map_add, hx, hy, mul_add]
    | hsmul r x hx => rw [map_smul, hx, mul_smul_comm]
  | hadd x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_mul]
  | hsmul r x hx => rw [map_smul, map_smul, LinearMap.smul_apply, hx, smul_mul_assoc]

/-- For a skeleton of one interval and no labels, the closure of a linear diagram acts by the
product of linear diagrams, under the bijection of the linear diagrams with the mixed diagrams:
through the closure, the algebra that acts along an interval is the algebra of the diagrams on
the interval. -/
theorem skeletonAction_lineClosure_embedSites (k : Type*) [CommRing k] [Invertible (2 : k)]
    (a b : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    skeletonAction k (fun _ : Unit => false) Empty () (lineClosure k a)
        (embedSites k (fun _ : Unit => SiteKind.interval) _ (isPartialInv_inl Unit Empty)
          (fun _ => rfl) b)
      = embedSites k (fun _ : Unit => SiteKind.interval) _ (isPartialInv_inl Unit Empty)
          (fun _ => rfl) (a * b) := by
  rw [← connSum_lineClosure]
  exact (embedSites_connSum k _ _ (isPartialInv_inl Unit Empty) (fun _ => rfl) () (Or.inl rfl)
    (mixedKinds_inl (fun _ : Unit => false) Empty ()) (lineClosure k a) b).symm

/-! ### No skeleton and one label: the product of open diagrams -/

/-- For no skeleton and one label the action `∪` is the product of the algebra of open
diagrams, under the bijection `C(∅ | y) = B` of the open diagrams with the mixed diagrams,
`MixedSpaceSanity.ofOpen_bijective`. -/
theorem labelAction_ofOpen (k : Type*) [CommRing k] [Invertible (2 : k)] (a b : OpenSpace k) :
    labelAction k (fun _ : Empty => false) Unit () a (MixedSpaceSanity.ofOpen k b) =
      MixedSpaceSanity.ofOpen k (a * b) := by
  rw [MixedSpaceSanity.ofOpen, LinearMap.comp_apply, LinearMap.comp_apply, OpenSpace.mul_def,
    toLinked_union (fun _ : Unit => SiteKind.asterisk) (fun _ : Unit => SiteKind.circledAsterisk)
      (fun _ => Or.inr ⟨rfl, rfl⟩) () (Or.inl rfl) (Or.inr rfl) a b,
    embedSites_union k (fun _ : Unit => SiteKind.circledAsterisk)
      (mixedKinds (fun _ : Empty => false) Unit) (isPartialInv_inr Empty Unit) (fun _ => rfl) ()
      (Or.inr rfl) (Or.inr rfl) a]
  rfl

/-- The same for the action at a site: at the only label of the mixed diagrams without
skeleton, the algebra `B` acts on `C(∅ | y) = B` by its own product. -/
theorem action_inr_ofOpen (k : Type*) [CommRing k] [Invertible (2 : k)] (a b : OpenSpace k) :
    action k (fun _ : Empty => false) Unit (Sum.inr ()) a (MixedSpaceSanity.ofOpen k b) =
      MixedSpaceSanity.ofOpen k (a * b) :=
  labelAction_ofOpen k a b

/-! ### Two strands, two labels, a circle and a label -/

/-- A chord acting along one of two strands on the diagram without legs is not zero. -/
theorem skeletonAction_strut_empty_ne_zero (i : Fin 2) :
    skeletonAction ℚ (fun _ : Fin 2 => false) Empty i
        (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Fin 2 ⊕ Empty))) ≠ 0 := by
  rw [skeletonAction_of_of]
  exact of_ne_zero_of_card_eq_zero ℚ _ _ (by revert i; decide)

/-- The chord does not act as the identity. -/
theorem skeletonAction_strut_empty_ne_empty (i : Fin 2) :
    skeletonAction ℚ (fun _ : Fin 2 => false) Empty i
        (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Fin 2 ⊕ Empty)))
      ≠ of ℚ _ (empty (Fin 2 ⊕ Empty)) := by
  rw [skeletonAction_of_of]
  refine of_ne_of_numLegs_ne ℚ _ _ _ (by revert i; decide) (by decide) fun e => ?_
  have := congrFun e (Sum.inl i)
  revert this
  revert i
  decide

/-- The action depends on the component: the chord acting along the first strand and along the
second strand gives different diagrams. -/
theorem skeletonAction_strut_empty_zero_ne_one :
    skeletonAction ℚ (fun _ : Fin 2 => false) Empty 0
        (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Fin 2 ⊕ Empty)))
      ≠ skeletonAction ℚ (fun _ : Fin 2 => false) Empty 1
        (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Fin 2 ⊕ Empty))) := by
  rw [skeletonAction_of_of, skeletonAction_of_of]
  refine of_ne_of_numLegs_ne ℚ _ _ _ (by decide) (by decide) fun e => ?_
  have := congrFun e (Sum.inl 0)
  revert this
  decide

/-- A strut acting at one of two labels on the diagram without legs is not zero. -/
theorem labelAction_strut_empty_ne_zero (j : Fin 2) :
    labelAction ℚ (fun _ : Empty => false) (Fin 2) j
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) (of ℚ _ (empty (Empty ⊕ Fin 2))) ≠ 0 := by
  rw [labelAction_of_of]
  exact of_ne_zero_of_card_eq_zero ℚ _ _ (by revert j; decide)

/-- The strut does not act as the identity. -/
theorem labelAction_strut_empty_ne_empty (j : Fin 2) :
    labelAction ℚ (fun _ : Empty => false) (Fin 2) j
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) (of ℚ _ (empty (Empty ⊕ Fin 2)))
      ≠ of ℚ _ (empty (Empty ⊕ Fin 2)) := by
  rw [labelAction_of_of]
  refine of_ne_of_numLegs_ne ℚ _ _ _ (by revert j; decide) (by decide) fun e => ?_
  have := congrFun e (Sum.inr j)
  revert this
  revert j
  decide

/-- The action depends on the label: the strut acting at the first label and at the second
label gives different diagrams. -/
theorem labelAction_strut_empty_zero_ne_one :
    labelAction ℚ (fun _ : Empty => false) (Fin 2) 0
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) (of ℚ _ (empty (Empty ⊕ Fin 2)))
      ≠ labelAction ℚ (fun _ : Empty => false) (Fin 2) 1
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) (of ℚ _ (empty (Empty ⊕ Fin 2))) := by
  rw [labelAction_of_of, labelAction_of_of]
  refine of_ne_of_numLegs_ne ℚ _ _ _ (by decide) (by decide) fun e => ?_
  have := congrFun e (Sum.inr 0)
  revert this
  decide

/-- A circle and a label: the strut added at the label to the chord on the circle is not zero. -/
theorem labelAction_strut_skeletonAction_strut_ne_zero :
    labelAction ℚ (fun _ : Unit => true) Unit () (of ℚ (fun _ : Unit => SiteKind.asterisk) strut)
        (skeletonAction ℚ (fun _ : Unit => true) Unit ()
          (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Unit ⊕ Unit)))) ≠ 0 := by
  rw [skeletonAction_of_of, labelAction_of_of]
  exact of_ne_zero_of_card_eq_zero ℚ _ _ (by decide)

/-- The strut added at the label is not a second chord on the circle: the two actions are
different. -/
theorem labelAction_strut_ne_skeletonAction_strut :
    labelAction ℚ (fun _ : Unit => true) Unit () (of ℚ (fun _ : Unit => SiteKind.asterisk) strut)
        (skeletonAction ℚ (fun _ : Unit => true) Unit ()
          (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Unit ⊕ Unit))))
      ≠ skeletonAction ℚ (fun _ : Unit => true) Unit ()
        (of ℚ (fun _ : Unit => SiteKind.circle) strut)
        (skeletonAction ℚ (fun _ : Unit => true) Unit ()
          (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Unit ⊕ Unit)))) := by
  rw [skeletonAction_of_of, labelAction_of_of, skeletonAction_of_of]
  refine of_ne_of_numLegs_ne ℚ _ _ _ (by decide) (by decide) fun e => ?_
  have := congrFun e (Sum.inr ())
  revert this
  decide

/-! ### The action at a site on these examples -/

/-- On two strands the chord acts at either strand by a nonzero diagram. -/
theorem action_inl_strut_empty_ne_zero (i : Fin 2) :
    action ℚ (fun _ : Fin 2 => false) Empty (Sum.inl i)
        (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Fin 2 ⊕ Empty))) ≠ 0 :=
  skeletonAction_strut_empty_ne_zero i

/-- With two labels the strut acts at either label by a nonzero diagram. -/
theorem action_inr_strut_empty_ne_zero (j : Fin 2) :
    action ℚ (fun _ : Empty => false) (Fin 2) (Sum.inr j)
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) (of ℚ _ (empty (Empty ⊕ Fin 2))) ≠ 0 :=
  labelAction_strut_empty_ne_zero j

/-- The chord acting at the first of two strands is not the chord on the second strand. -/
theorem action_inl_zero_strut_empty_ne :
    action ℚ (fun _ : Fin 2 => false) Empty (Sum.inl 0)
        (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Fin 2 ⊕ Empty)))
      ≠ of ℚ _ (unionAt (Sum.inl 1) strut (empty (Fin 2 ⊕ Empty))) := by
  rw [action_inl_of_of]
  refine of_ne_of_numLegs_ne ℚ _ _ _ (by decide) (by decide) fun e => ?_
  have := congrFun e (Sum.inl 0)
  revert this
  decide

/-- The strut acting at the first of two labels is not the strut of the second label. -/
theorem action_inr_zero_strut_empty_ne :
    action ℚ (fun _ : Empty => false) (Fin 2) (Sum.inr 0)
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) (of ℚ _ (empty (Empty ⊕ Fin 2)))
      ≠ of ℚ _ (unionAt (Sum.inr 1) strut (empty (Empty ⊕ Fin 2))) := by
  rw [action_inr_of_of]
  refine of_ne_of_numLegs_ne ℚ _ _ _ (by decide) (by decide) fun e => ?_
  have := congrFun e (Sum.inr 0)
  revert this
  decide

/-- For a skeleton of one circle and no labels the action at the circle is the product of the
algebra of closed diagrams, under the bijection of the closed diagrams with the mixed
diagrams. -/
theorem action_inl_embedSites (k : Type*) [CommRing k] [Invertible (2 : k)]
    (a b : ClosedSpace k) :
    action k (fun _ : Unit => true) Empty (Sum.inl ()) a
        (embedSites k (fun _ : Unit => SiteKind.circle) _ (isPartialInv_inl Unit Empty)
          (fun _ => rfl) b)
      = embedSites k (fun _ : Unit => SiteKind.circle) _ (isPartialInv_inl Unit Empty)
          (fun _ => rfl) (a * b) :=
  skeletonAction_embedSites k a b

/-- For a skeleton of one interval and no labels the action at the interval of the closure of
a linear diagram is the product of linear diagrams, under the bijection of the linear diagrams
with the mixed diagrams. -/
theorem action_inl_lineClosure_embedSites (k : Type*) [CommRing k] [Invertible (2 : k)]
    (a b : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    action k (fun _ : Unit => false) Empty (Sum.inl ()) (lineClosure k a)
        (embedSites k (fun _ : Unit => SiteKind.interval) _ (isPartialInv_inl Unit Empty)
          (fun _ => rfl) b)
      = embedSites k (fun _ : Unit => SiteKind.interval) _ (isPartialInv_inl Unit Empty)
          (fun _ => rfl) (a * b) :=
  skeletonAction_lineClosure_embedSites k a b

/-- The algebra of an interval is the algebra of the circle: closing the line is a bijection
from the diagrams on an interval onto the closed diagrams, and along every component of the
skeleton the product of two linear diagrams, their stacking, acts through the closure as the
composition, the closure taking it to the connected sum. -/
theorem action_inl_lineClosure_mul (k : Type*) [CommRing k] [Invertible (2 : k)] {X : Type}
    [DecidableEq X] (closed : X → Bool) (Y : Type) [DecidableEq Y] (x : X)
    (a b : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    Function.Bijective (lineClosure k) ∧
      action k closed Y (Sum.inl x) (lineClosure k (a * b)) =
        action k closed Y (Sum.inl x) (lineClosure k a) *
          action k closed Y (Sum.inl x) (lineClosure k b) := by
  refine ⟨lineClosure_bijective k, ?_⟩
  rw [lineClosure_mul]
  exact map_mul (action k closed Y (Sum.inl x)) _ _

/-- A chord acting at the circle with one chord gives two chords side by side. -/
theorem action_inl_strut_strut :
    action ℚ (fun _ : Unit => true) Empty (Sum.inl ())
        (of ℚ (fun _ : Unit => SiteKind.circle) strut)
        (of ℚ _ (strut.embedSites (isPartialInv_inl Unit Empty)))
      = of ℚ _ (parallelChords.embedSites (isPartialInv_inl Unit Empty)) :=
  skeletonAction_strut_strut

/-- It does not give two crossing chords. -/
theorem action_inl_strut_strut_ne_crossedChords :
    action ℚ (fun _ : Unit => true) Empty (Sum.inl ())
        (of ℚ (fun _ : Unit => SiteKind.circle) strut)
        (of ℚ _ (strut.embedSites (isPartialInv_inl Unit Empty)))
      ≠ of ℚ _ (crossedChords.embedSites (isPartialInv_inl Unit Empty)) :=
  skeletonAction_strut_strut_ne_crossedChords

/-- On a circle with one label the action at the label and the action at the circle are
different: the strut added at the label to the chord on the circle is not a second chord. -/
theorem action_inr_strut_ne_action_inl_strut :
    action ℚ (fun _ : Unit => true) Unit (Sum.inr ())
        (of ℚ (fun _ : Unit => SiteKind.asterisk) strut)
        (action ℚ (fun _ : Unit => true) Unit (Sum.inl ())
          (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Unit ⊕ Unit))))
      ≠ action ℚ (fun _ : Unit => true) Unit (Sum.inl ())
        (of ℚ (fun _ : Unit => SiteKind.circle) strut)
        (action ℚ (fun _ : Unit => true) Unit (Sum.inl ())
          (of ℚ (fun _ : Unit => SiteKind.circle) strut) (of ℚ _ (empty (Unit ⊕ Unit)))) :=
  labelAction_strut_ne_skeletonAction_strut

end MixedActionSanity

end Jacobi

end
