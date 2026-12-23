import Canon.BarNatan.DotlOperation
import Canon.BarNatan.ComplexOperation.Sanity
import Canon.BarNatan.DottedOperation
import Canon.BarNatan.DottedPlanar.Sanity
import Canon.BarNatan.PlanarArcDiagram.Sanity
import Canon.Lemmas.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.DotlOperationBracket
import Canon.Lemmas.BarNatan.DottedFunctor
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.BarNatan.DottedUngradedLaws
import Canon.Lemmas.BarNatan.OperationBaseChange

/-!
# Tests for the operation of a planar arc diagram on complexes over `Cob³•/l`

* The functor `BarNatan.ArcDiagram.dotlOp`: its values at smoothings and at classes of dotted
  cobordisms; additivity in each hole; it is what is left of the graded functor when the shifts
  are forgotten, and it extends the operation on cobordisms without dots.
* The complex `BarNatan.PlanarArcDiagram.dotlComplexOp`: its chain objects, their degrees and
  their closed curves; the differential with its signs; homotopy equivalences in the holes give
  a homotopy equivalence; the radial diagram gives back the complex in its hole.
* The laws of a planar algebra: morphisms in the holes induce morphisms, and diagrams placed
  into the holes of a diagram act as the composite of the operations.  On complexes without dots
  the operation agrees with `BarNatan.PlanarArcDiagram.complexOp`, and it glues Khovanov brackets
  of tangle diagrams to the bracket of the composite.
* Crossings in the holes: the summands are the states and the differential is the cube of glued
  saddles with its signs, computed for the diagram of the Hopf link.
* An example: the diagram with two holes and no marked point applied to twice the complex with
  the empty smoothing in the degrees `0` and `1` and the identity between them.  In the second
  hole the differential out of bidegree `(1, 0)` is minus the identity, which is neither zero
  nor the identity.
-/

namespace BarNatan

namespace DotlOperationSanity

open CategoryTheory ComplexOperationSanity

variable {R : Type} [CommRing R]

/-! ### The functor -/

section Functor

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- Smoothings in the holes go to the glued smoothing, and classes of dotted cobordisms to the
class of the glued dotted cobordism, whatever their degrees are. -/
theorem dotlOp_obj_map_homMk (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {P P' : ∀ i, Smoothing (ks i)} (C : ∀ i, DottedCobordism (P i) (P' i)) :
    (D.dotlOp (R := R) hD).obj (fun i => Cob3Dotl.of R (P i)) =
        Cob3Dotl.of R (D.smoothing P) ∧
      (D.dotlOp (R := R) hD).map (X := fun i => Cob3Dotl.of R (P i))
        (Y := fun i => Cob3Dotl.of R (P' i)) (fun i => Cob3Dotl.homMk R (C i)) =
        Cob3Dotl.homMk R (D.dotMap C) :=
  ⟨rfl, D.dotlMap_homMk R hD C⟩

/-- The functor is additive in the morphism placed into one hole. -/
theorem isSlotAdditive_dotlOp (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    IsSlotAdditive (D.dotlOp (R := R) hD) :=
  fun _ _ f i g h => D.dotlMap_update_add R hD f i g h

/-- Forgetting the shifts turns the operation on shifted smoothings and morphisms of degree `0`
into this operation. -/
theorem forget_shiftedDotOp (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    (∀ X : ∀ i, ShiftedDotted R (ks i),
      (ShiftedDotted.forget R k).obj ((D.shiftedDotOp hD).obj X) =
        (D.dotlOp hD).obj fun i => (ShiftedDotted.forget R (ks i)).obj (X i)) ∧
      ∀ (X Y : ∀ i, ShiftedDotted R (ks i)) (f : ∀ i, X i ⟶ Y i),
        (ShiftedDotted.forget R k).map ((D.shiftedDotOp hD).map (f : X ⟶ Y)) =
          (D.dotlOp hD).map (X := fun i => (ShiftedDotted.forget R (ks i)).obj (X i))
            (Y := fun i => (ShiftedDotted.forget R (ks i)).obj (Y i))
            (fun i => (ShiftedDotted.forget R (ks i)).map (f i)) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- On cobordisms without dots this is the operation of the diagram on `Cob³/l`. -/
theorem dotlOp_map_toDotted (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i) :
    (D.dotlOp (R := R) hD).map (X := fun i => (Cob3l.toDotted R (ks i)).obj (X i))
      (Y := fun i => (Cob3l.toDotted R (ks i)).obj (Y i))
      (fun i => (Cob3l.toDotted R (ks i)).map (f i)) =
      (Cob3l.toDotted R k).map (D.coblMap hD f) :=
  D.dotlMap_toDotted_map R hD f

end Functor

/-! ### The complex -/

section Complex

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}

/-- A summand in degree `r` chooses a degree and a summand in every hole, the degrees adding up
to `r`, and is the smoothing glued from the chosen ones. -/
theorem dotlComplexOp_X (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3Dotl R (ks i)))) (r : ℤ) (x : ((D.dotlComplexOp Ω).obj.X r).ι) :
    ∑ i, ((x.1 i).1 : ℤ) = r ∧ ((D.dotlComplexOp Ω).obj.X r).X x =
      Cob3Dotl.of R (D.toArcDiagram.smoothing fun i =>
        Cob3Dotl.smoothing R (((Ω i).obj.X (x.1 i).1).X (x.1 i).2)) :=
  ⟨x.2, rfl⟩

/-- A degree with a summand is a sum of degrees in which the complexes in the holes are not
zero. -/
theorem exists_sum_eq_of_summand (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3Dotl R (ks i)))) (r : ℤ) (x : ((D.dotlComplexOp Ω).obj.X r).ι) :
    ∃ p : Fin d → ℤ, (∀ i, ¬ Limits.IsZero ((Ω i).obj.X (p i))) ∧ ∑ i, p i = r :=
  ⟨fun i => (x.1 i).1, fun i => (Set.Finite.mem_toFinset _).1 (x.1 i).1.2, x.2⟩

/-- Every choice, in each hole, of a summand of a nonzero chain object gives a summand in the
degree that is the sum of the chosen degrees, negative ones included. -/
theorem exists_summand (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3Dotl R (ks i)))) (p : Fin d → ℤ)
    (hp : ∀ i, ¬ Limits.IsZero ((Ω i).obj.X (p i))) (j : ∀ i, ((Ω i).obj.X (p i)).ι) :
    ∃ x : ((D.dotlComplexOp Ω).obj.X (∑ i, p i)).ι,
      ((D.dotlComplexOp Ω).obj.X (∑ i, p i)).X x = Cob3Dotl.of R (D.toArcDiagram.smoothing
        fun i => Cob3Dotl.smoothing R (((Ω i).obj.X (p i)).X (j i))) :=
  ⟨⟨fun i => ⟨⟨p i, (Set.Finite.mem_toFinset _).2 (hp i)⟩, j i⟩, rfl⟩, rfl⟩

/-- The closed arcs of the diagram are closed curves of every summand. -/
theorem loops_le_card_loop (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3Dotl R (ks i)))) (r : ℤ) (x : ((D.dotlComplexOp Ω).obj.X r).ι) :
    D.toArcDiagram.loops ≤
      Fintype.card (Cob3Dotl.smoothing R (((D.dotlComplexOp Ω).obj.X r).X x)).Loop := by
  exact (Fintype.card_fin _).symm.trans_le
    (Fintype.card_le_of_injective (Sum.inl : Fin D.toArcDiagram.loops → _) Sum.inl_injective)

/-- For summands that agree outside the hole `i`, the entry of the differential is `(-1)` to
the sum of the degrees before `i` times the diagram applied to the differential in the hole `i`
and to identities elsewhere. -/
theorem dotlComplexOp_d_apply_of_eq (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3Dotl R (ks i)))) (r : ℤ)
    (x : (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) (r + 1)).ι)
    (i : Fin d) (h : ∀ l, l ≠ i → x.1 l = y.1 l) :
    ((D.dotlComplexOp Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (Ω i).obj)
        (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (Ω i).obj)
          (fun i => nonzeroDegrees (Ω i)) (r + 1))) x y =
      (-1 : ℤ) ^ (∑ l ∈ Finset.univ.filter (· < i), ((x.1 l).1 : ℤ)).natAbs •
        (D.toArcDiagram.dotlOp D.planar).map ((fun l => if hl : l = i
          then (Ω l).obj.d (x.1 l).1 (y.1 l).1 (x.1 l).2 (y.1 l).2
          else eqToHom (by rw [h l hl]) :
          ∀ l, (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l) ⟶
            (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l)) :
          (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l)) ⟶
            (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l))) :=
  complexOperation_d_apply_of_eq (isSlotAdditive_dotlOp D.toArcDiagram D.planar) Ω r x y i h

/-- The differential has no entry between summands that differ in two holes. -/
theorem dotlComplexOp_d_apply_eq_zero (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3Dotl R (ks i)))) (r : ℤ)
    (x : (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) (r + 1)).ι)
    (i j : Fin d) (hij : i ≠ j) (hi : x.1 i ≠ y.1 i) (hj : x.1 j ≠ y.1 j) :
    ((D.dotlComplexOp Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (Ω i).obj)
        (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (Ω i).obj)
          (fun i => nonzeroDegrees (Ω i)) (r + 1))) x y = 0 :=
  complexOperation_d_apply_eq_zero (isSlotAdditive_dotlOp D.toArcDiagram D.planar) Ω r x y i j
    hij hi hj

/-- Homotopy equivalences in the holes give a homotopy equivalence, so the operation is defined
on complexes modulo homotopy. -/
theorem dotlComplexOp_homotopyEquiv (D : PlanarArcDiagram (Fin d) ks k)
    {Ω Ω' : ∀ i, Kom (Mat_ (Cob3Dotl R (ks i)))}
    (e : ∀ i, HomotopyEquiv (Ω i).obj (Ω' i).obj) :
    Nonempty (HomotopyEquiv (D.dotlComplexOp Ω).obj (D.dotlComplexOp Ω').obj) :=
  nonempty_homotopyEquiv_complexOperation (isSlotAdditive_dotlOp D.toArcDiagram D.planar) e

/-- The renaming of the closed curves of a smoothing, as an isomorphism of `Cob³•/l`. -/
noncomputable def renameIso {O O' : Smoothing k} (a : O.Iso O') :
    Cob3Dotl.of R O ≅ Cob3Dotl.of R O' :=
  (ShiftedDotted.forget R k).mapIso (ShiftedDotted.isoOfIso R a (rfl : (0 : ℤ) = 0))

/-- **The unit law**: a diagram whose wiring diagram is the radial one gives back the complex in
its hole, up to isomorphism. -/
theorem dotlComplexOp_radial (D : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (hD : D.toArcDiagram = ArcDiagram.radial k) (Ω : Kom (Mat_ (Cob3Dotl R k))) :
    Nonempty (D.dotlComplexOp (fun _ => Ω) ≅ Ω) := by
  have key : ∀ (G : ArcDiagram (Fin 1) (fun _ => k) k) (hG : G.IsDrawable),
      G = ArcDiagram.radial k →
        Nonempty (complexOperation (G.dotlOp (R := R) hG) (fun _ => Ω) ≅ Ω) := by
    rintro G hG rfl
    let α : (ArcDiagram.radial k).dotlOp (R := R) hG ≅
        Pi.eval (fun _ : Fin 1 => Cob3Dotl R k) default :=
      NatIso.ofComponents
        (fun X => eqToIso (congrArg ((ArcDiagram.radial k).dotlOp (R := R) hG).obj
            (funext fun i => congrArg X (Subsingleton.elim i default) :
              X = fun _ => X default)) ≪≫
          renameIso (ArcDiagram.radialIso (Cob3Dotl.smoothing R (X default))))
        (by
          intro X Y f
          obtain ⟨X₀, rfl⟩ : ∃ X₀, X = fun _ => X₀ :=
            ⟨X default, funext fun i => congrArg X (Subsingleton.elim i default)⟩
          obtain ⟨Y₀, rfl⟩ : ∃ Y₀, Y = fun _ => Y₀ :=
            ⟨Y default, funext fun i => congrArg Y (Subsingleton.elim i default)⟩
          obtain ⟨f₀, rfl⟩ : ∃ f₀ : X₀ ⟶ Y₀, f = fun _ => f₀ :=
            ⟨f default, funext fun i => by obtain rfl := Subsingleton.elim i default; rfl⟩
          change (ArcDiagram.radial k).dotlMap R hG (fun _ => f₀) ≫
              (𝟙 _ ≫ Cob3Dotl.homMk R _) = (𝟙 _ ≫ Cob3Dotl.homMk R _) ≫ f₀
          rw [Category.id_comp, Category.id_comp]
          exact ArcDiagram.dotlMap_radial_comp R hG f₀)
    exact ⟨complexOperationCongr (isSlotAdditive_dotlOp _ hG) isSlotAdditive_eval α
      (fun _ => Ω) ≪≫ complexOperationUnitIso Ω⟩
  exact key D.toArcDiagram D.planar hD

end Complex

/-! ### An example: two complexes side by side -/

section Example

/-- The smoothing without boundary points and without closed curves. -/
def emptySmoothing : Smoothing 0 :=
  ⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Fin 0⟩

/-- The arc diagram with two holes and no marked point on any circle. -/
def pairDiagram : ArcDiagram (Fin 2) (fun _ => 0) 0 where
  pair x := x
  loops := 0

/-- The diagram `pairDiagram` is planar. -/
theorem pairDiagram_isDrawable : pairDiagram.IsDrawable := by decide

/-- The planar arc diagram with two holes in one region, no marked point and no arc. -/
def twoHoles : PlanarArcCode (Fin 2) (fun _ => 0) 0 :=
  .mk pairDiagram 1 (fun _ => 0) (fun _ => 0) Fin.elim0

/-- The empty smoothing, over the rational numbers. -/
noncomputable abbrev unitObj : Cob3Dotl ℚ 0 :=
  Cob3Dotl.of ℚ emptySmoothing

/-- The complex with the empty smoothing in the degrees `0` and `1`, nothing elsewhere, and the
identity as differential. -/
noncomputable def unitComplex : CochainComplex (Mat_ (Cob3Dotl ℚ 0)) ℤ where
  X n := ⟨{_u : Unit // n = 0 ∨ n = 1}, fun _ => unitObj⟩
  d i j := fun _ _ => if i + 1 = j then 𝟙 unitObj else 0
  shape i j h := by
    ext a b
    exact if_neg h
  d_comp_d' i j k hij hjk := by
    ext a c
    have ha := a.2
    have hc := c.2
    simp only [ComplexShape.up_Rel] at hij hjk
    omega

/-- Integer multiples of the identity of a smoothing without boundary points are equal only for
equal multipliers. -/
theorem zsmul_id_injective (X : Cob3Dotl ℚ 0) {a b : ℤ} (h : a • 𝟙 X = b • 𝟙 X) : a = b := by
  have h2 : (a - b) • 𝟙 X = 0 := by
    rw [sub_smul, h, sub_self]
  have h3 := (Cob3Dotl.zsmul_id_eq_zero_iff ℚ (Cob3Dotl.smoothing ℚ X) (a - b)).1 h2
  exact sub_eq_zero.1 (by exact_mod_cast h3)

/-- The chain object in degree `n` of `unitComplex` is zero exactly outside the degrees `0` and
`1`. -/
theorem isZero_unitComplex_X_iff (n : ℤ) :
    Limits.IsZero (unitComplex.X n) ↔ ¬ (n = 0 ∨ n = 1) := by
  constructor
  · intro hz hn
    have h := (Limits.IsZero.iff_id_eq_zero _).1 hz
    have h1 := congrFun (congrFun h ⟨(), hn⟩) ⟨(), hn⟩
    have h2 := Mat_.id_apply_self (unitComplex.X n) ⟨(), hn⟩
    have h3 : (1 : ℤ) • 𝟙 unitObj = (0 : ℤ) • 𝟙 unitObj :=
      (one_smul ℤ _).trans ((h2.symm.trans h1).trans (zero_smul ℤ _).symm)
    exact one_ne_zero (zsmul_id_injective _ h3)
  · intro hn
    have hempty : IsEmpty (unitComplex.X n).ι := ⟨fun x => hn x.2⟩
    rw [Limits.IsZero.iff_id_eq_zero]
    ext i
    exact isEmptyElim i

/-- The complex `unitComplex` as a formal complex. -/
noncomputable def unitKom : Kom (Mat_ (Cob3Dotl ℚ 0)) :=
  ⟨unitComplex, 0, 1, fun n hn => (isZero_unitComplex_X_iff n).2 (by omega)⟩

/-- The non-zero degrees of `unitKom` are `0` and `1`. -/
theorem mem_nonzeroDegrees_unitKom (n : ℤ) : n ∈ nonzeroDegrees unitKom ↔ n = 0 ∨ n = 1 := by
  unfold nonzeroDegrees
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  change ¬ Limits.IsZero (unitComplex.X n) ↔ _
  rw [isZero_unitComplex_X_iff, not_not]

/-- The summand of bidegree `a`, with values in `{0, 1}`, of the complex of the two holes. -/
noncomputable def unitSummand (a : Fin 2 → ℤ) (r : ℤ) (ha : ∀ i, a i = 0 ∨ a i = 1)
    (hr : ∑ i, a i = r) :
    (operationObj (pairDiagram.dotlOp pairDiagram_isDrawable)
      (fun _ : Fin 2 => unitKom.obj) (fun _ : Fin 2 => nonzeroDegrees unitKom) r).ι :=
  ⟨fun i => ⟨⟨a i, (mem_nonzeroDegrees_unitKom _).2 (ha i)⟩, ⟨(), ha i⟩⟩, hr⟩

/-- Out of bidegree `(1, 0)` into bidegree `(1, 1)` the differential is minus the identity of
the empty smoothing: so it is neither zero nor the identity. -/
theorem twoHoles_d :
    let e : (pairDiagram.dotlOp (R := ℚ) pairDiagram_isDrawable).obj (fun _ => unitObj) ⟶
        (pairDiagram.dotlOp pairDiagram_isDrawable).obj (fun _ => unitObj) :=
      ((((PlanarArcDiagram.mk twoHoles).dotlComplexOp fun _ => unitKom).obj.d 1 (1 + 1) :
        Mat_.Hom (operationObj (pairDiagram.dotlOp pairDiagram_isDrawable)
          (fun _ : Fin 2 => unitKom.obj) (fun _ : Fin 2 => nonzeroDegrees unitKom) 1)
          (operationObj (pairDiagram.dotlOp pairDiagram_isDrawable)
            (fun _ : Fin 2 => unitKom.obj) (fun _ : Fin 2 => nonzeroDegrees unitKom) (1 + 1))))
        (unitSummand ![1, 0] 1 (by decide) (by decide))
        (unitSummand ![1, 1] (1 + 1) (by decide) (by decide))
    e = -𝟙 _ ∧ e ≠ 0 ∧ e ≠ 𝟙 _ := by
  intro e
  have h := dotlComplexOp_d_apply_of_eq (PlanarArcDiagram.mk twoHoles) (fun _ => unitKom) 1
    (unitSummand ![1, 0] 1 (by decide) (by decide))
    (unitSummand ![1, 1] (1 + 1) (by decide) (by decide)) 1
    (by
      intro l hl
      fin_cases l
      · rfl
      · exact absurd rfl hl)
  have hsign : (-1 : ℤ) ^ (∑ l ∈ Finset.univ.filter (· < (1 : Fin 2)),
      (((unitSummand ![1, 0] 1 (by decide) (by decide)).1 l).1 : ℤ)).natAbs = -1 := by
    decide
  rw [hsign] at h
  have hfam : ∀ fam : ∀ _ : Fin 2, unitObj ⟶ unitObj, (∀ l, fam l = 𝟙 unitObj) →
      (pairDiagram.dotlOp (R := ℚ) pairDiagram_isDrawable).map
        (fam : (fun _ : Fin 2 => unitObj) ⟶ fun _ => unitObj) = 𝟙 _ := by
    intro fam hfam
    have hid : fam = 𝟙 (fun _ : Fin 2 => unitObj) := funext hfam
    rw [hid, CategoryTheory.Functor.map_id]
  have he : e = (-1 : ℤ) • 𝟙 _ := h.trans (congrArg ((-1 : ℤ) • ·) (hfam _ (by
    intro l
    fin_cases l
    · exact (dif_neg (by decide)).trans (eqToHom_refl _ _)
    · exact (dif_pos rfl).trans
        (show (if (0 : ℤ) + 1 = 1 then 𝟙 unitObj else 0) = 𝟙 unitObj from if_pos rfl))))
  refine ⟨he.trans (neg_one_zsmul _), fun h0 => ?_, fun h1 => ?_⟩
  · exact absurd (zsmul_id_injective _ ((he.symm.trans h0).trans (zero_smul ℤ _).symm))
      (by decide)
  · exact absurd (zsmul_id_injective _ ((he.symm.trans h1).trans (one_smul ℤ _).symm))
      (by decide)

end Example

/-! ### The laws -/

section Laws

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}

/-- The functor of a planar arc diagram is the multilinear extension of its functor on dotted
cobordisms. -/
noncomputable def dotlOpIso {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    D.dotlOp (R := R) hD ≅ D.dotCobLift R hD :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f =>
    (Category.comp_id _).trans ((D.dotlMap_eq_dotCobLift_map R hD (X := X) (Y := Y) f).trans
      (Category.id_comp _).symm)

/-- **The operations compose** (associativity): if `F` is the result of placing the planar arc
diagrams `E i` into the holes of `D`, the complex that `F` makes of formal complexes is
isomorphic to the complex that `D` makes of the complexes made by the `E i`. -/
theorem dotlComplexOp_subst (D : PlanarArcDiagram (Fin d) ks k) {n : Fin d → ℕ}
    {ls : ∀ i, Fin (n i) → ℕ} (E : ∀ i, PlanarArcDiagram (Fin (n i)) (ls i) (ks i))
    (F : PlanarArcDiagram (Fin (∑ i, n i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k)
    (h : D.IsSubst E finSigmaFinEquiv F) (Ω : ∀ i j, Kom (Mat_ (Cob3Dotl R (ls i j)))) :
    Nonempty (F.dotlComplexOp
        (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
      D.dotlComplexOp fun i => (E i).dotlComplexOp (Ω i)) := by
  obtain ⟨d₀, e₀, f₀, rfl, he, rfl, hF, -⟩ := h
  obtain rfl : (fun i => PlanarArcDiagram.mk (e₀ i)) = E := funext he
  have key : ∀ (G : ArcDiagram (Fin (∑ i, n i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k)
      (hG : G.IsDrawable),
      G = (d₀.toArcDiagram.subst fun i => (e₀ i).toArcDiagram).reindex finSigmaFinEquiv →
      Nonempty (complexOperation (G.dotlOp (R := R) hG)
          (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
        complexOperation (d₀.toArcDiagram.dotlOp (R := R) d₀.planar) fun i =>
          complexOperation ((e₀ i).toArcDiagram.dotlOp (R := R) (e₀ i).planar) (Ω i)) := by
    rintro G hG rfl
    have lift := fun {m : ℕ} {js : Fin m → ℕ} {l : ℕ} (A : ArcDiagram (Fin m) js l)
      (hA : A.IsDrawable) (Ξ : ∀ i, Kom (Mat_ (Cob3Dotl R (js i)))) =>
        complexOperationCongr (isSlotAdditive_dotlOp A hA) (A.isSlotAdditive_dotCobLift R hA)
          (dotlOpIso A hA) Ξ
    obtain ⟨a⟩ := d₀.toArcDiagram.nonempty_dotCobLiftOp_subst_iso R d₀.planar
      (fun i => (e₀ i).toArcDiagram) (fun i => (e₀ i).planar) hG Ω
    exact ⟨lift _ hG _ ≪≫ a ≪≫ (complexOperationIso
      (d₀.toArcDiagram.isSlotAdditive_dotCobLift R d₀.planar)
      fun i => (lift (e₀ i).toArcDiagram (e₀ i).planar (Ω i)).symm) ≪≫
      (lift d₀.toArcDiagram d₀.planar _).symm⟩
  exact key f₀.toArcDiagram (PlanarArcDiagram.mk f₀).planar hF

/-- Diagrams can always be placed into the holes of a diagram, and the operations compose along
the result. -/
theorem exists_isSubst_dotlComplexOp (D : PlanarArcDiagram (Fin d) ks k) {n : Fin d → ℕ}
    {ls : ∀ i, Fin (n i) → ℕ} (E : ∀ i, PlanarArcDiagram (Fin (n i)) (ls i) (ks i))
    (Ω : ∀ i j, Kom (Mat_ (Cob3Dotl R (ls i j)))) :
    ∃ F : PlanarArcDiagram (Fin (∑ i, n i))
        (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k,
      D.IsSubst E finSigmaFinEquiv F ∧
      Nonempty (F.dotlComplexOp
          (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
        D.dotlComplexOp fun i => (E i).dotlComplexOp (Ω i)) := by
  obtain ⟨F, hF⟩ := D.exists_isSubst E finSigmaFinEquiv
  exact ⟨F, hF, dotlComplexOp_subst D E F hF Ω⟩

/-- **Morphisms of the complexes in the holes induce morphisms of the glued complexes**,
compatibly with identities and composition; their entries are glued from the entries hole by
hole. -/
theorem exists_dotlComplexOp_map (D : PlanarArcDiagram (Fin d) ks k) :
    ∃ Φ : ∀ (Ω Ω' : ∀ i, Kom (Mat_ (Cob3Dotl R (ks i)))),
        (∀ i, Ω i ⟶ Ω' i) → (D.dotlComplexOp Ω ⟶ D.dotlComplexOp Ω'),
      (∀ Ω, Φ Ω Ω (fun i => 𝟙 (Ω i)) = 𝟙 _) ∧
      (∀ Ω Ω' Ω'' Ψ Ψ', Φ Ω Ω'' (fun i => Ψ i ≫ Ψ' i) = Φ Ω Ω' Ψ ≫ Φ Ω' Ω'' Ψ') ∧
      ∀ (Ω Ω' : ∀ i, Kom (Mat_ (Cob3Dotl R (ks i)))) (Ψ : ∀ i, Ω i ⟶ Ω' i) (r : ℤ)
        (x : (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (Ω i).obj)
          (fun i => nonzeroDegrees (Ω i)) r).ι)
        (y : (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (Ω' i).obj)
          (fun i => nonzeroDegrees (Ω' i)) r).ι),
        ((Φ Ω Ω' Ψ).hom.f r :
          Mat_.Hom (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (Ω i).obj)
            (fun i => nonzeroDegrees (Ω i)) r)
            (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (Ω' i).obj)
              (fun i => nonzeroDegrees (Ω' i)) r)) x y =
        (D.toArcDiagram.dotlOp D.planar).map ((fun i =>
            homFamily (Ψ i).hom (x.1 i).1 (y.1 i).1 (x.1 i).2 (y.1 i).2 :
          ∀ i, (flatObj (Ω i).obj (nonzeroDegrees (Ω i))).X (x.1 i) ⟶
            (flatObj (Ω' i).obj (nonzeroDegrees (Ω' i))).X (y.1 i)) :
          (fun i => (flatObj (Ω i).obj (nonzeroDegrees (Ω i))).X (x.1 i)) ⟶
            (fun i => (flatObj (Ω' i).obj (nonzeroDegrees (Ω' i))).X (y.1 i))) :=
  have hF := isSlotAdditive_dotlOp (R := R) D.toArcDiagram D.planar
  ⟨fun _ _ Ψ => complexOperationMap hF Ψ, fun Ω => complexOperationMap_id hF Ω,
    fun _ _ _ Ψ Ψ' => complexOperationMap_comp hF Ψ Ψ',
    fun _ _ Ψ r x y => complexOperation_map_apply hF Ψ r x y⟩

/-- **Brackets glue** (the planar algebra morphism of Theorem 2): the Khovanov bracket of a
composite tangle diagram, read over `Cob³•/l`, is isomorphic to the complex glued from the
brackets of its pieces. -/
theorem dotlComplexOp_khovanovBracket {ss : Fin d → List Bool} {s : List Bool}
    (D : PlanarArcDiagram (Fin d) (fun i => (ss i).length) s.length)
    (hO : D.toArcDiagram.IsOrientedBy ss s) (T : ∀ i, OrientedTangleDiagram (ss i))
    (lo : LinearOrder (D.toArcDiagram.wireActOriented D.planar hO T).Crossing)
    (so : LinearOrder (D.toArcDiagram.wireActOriented D.planar hO T).State)
    (lo' : ∀ i, LinearOrder (T i).Crossing) (so' : ∀ i, LinearOrder (T i).State) :
    Nonempty ((toKobDotl R s.length).obj
        (khovanovBracket (D.toArcDiagram.wireActOriented D.planar hO T) lo so) ≅
      D.dotlComplexOp fun i =>
        (toKobDotl R (ss i).length).obj (khovanovBracket (T i) (lo' i) (so' i))) :=
  D.nonempty_toKobDotl_bracket_wireActOriented_iso R hO T lo so lo' so'

/-- **On complexes without dots this is the operation on complexes over `Cob³/l`**: regarding
cobordisms as dotted cobordisms commutes with the two operations. -/
theorem dotlComplexOp_toDotted (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))) :
    Nonempty ((komMapMat (Cob3l.toDotted R k)).obj (D.complexOp Ω) ≅
      D.dotlComplexOp fun i => (komMapMat (Cob3l.toDotted R (ks i))).obj (Ω i)) :=
  nonempty_komMapMat_complexOperation_iso (D.toArcDiagram.isSlotAdditive_coblOp D.planar)
    (isSlotAdditive_dotlOp D.toArcDiagram D.planar) (fun i => Cob3l.toDotted R (ks i))
    (Cob3l.toDotted R k)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f =>
      (Category.comp_id _).trans
        ((dotlOp_map_toDotted D.toArcDiagram D.planar (X := X) (Y := Y) f).symm.trans
          (Category.id_comp _).symm))
    Ω

end Laws

/-! ### Crossings in the holes -/

section Crossings

variable (R : Type) [CommRing R] [Nontrivial R]

/-- The identity of a smoothing with four boundary points is not zero in `Cob³•/l` over a
nontrivial ring. -/
theorem id_ne_zero_four (X : Cob3Dotl R 4) : 𝟙 X ≠ 0 := by
  have hD : ComplexOperationSanity.closure.IsDrawable := by decide
  intro h
  refine Cob3Dotl.id_ne_zero R
    (Cob3Dotl.smoothing R ((ComplexOperationSanity.closure.dotlOp hD).obj fun _ => X)) ?_
  have h1 : (ComplexOperationSanity.closure.dotlOp (R := R) hD).map
      (𝟙 (fun _ : Fin 1 => X)) = 0 :=
    (isSlotAdditive_dotlOp ComplexOperationSanity.closure hD).map_eq_zero _ 0 h
  rw [CategoryTheory.Functor.map_id] at h1
  exact h1

/-- The complex of a crossing over `Cob³•/l`: its `0`-smoothing in degree `0`, its
`1`-smoothing in degree `1`, and the saddle, without dots, as the differential. -/
noncomputable def crossingComplex (ov : Bool) : CochainComplex (Mat_ (Cob3Dotl R 4)) ℤ where
  X n := ⟨{b : Bool // n = b.toNat}, fun b => Cob3Dotl.of R (crossingSmoothing ov b.1)⟩
  d i j := fun b b' => if i + 1 = j
    then Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob ov b.1 b'.1)) else 0
  shape i j h := by
    ext b b'
    exact if_neg h
  d_comp_d' i j k hij hjk := by
    ext b b''
    have h1 := b.2
    have h2 := b''.2
    have h3 := Bool.toNat_le b''.1
    simp only [ComplexShape.up_Rel] at hij hjk
    omega

/-- The complex of a crossing as a formal complex over `Cob³•/l`. -/
noncomputable def crossingKom (ov : Bool) : Kom (Mat_ (Cob3Dotl R 4)) :=
  ⟨crossingComplex R ov, 0, 1, fun n hn => by
    have hempty : IsEmpty ((crossingComplex R ov).X n).ι := by
      refine ⟨fun b => ?_⟩
      have h1 := b.2
      have h3 := Bool.toNat_le b.1
      omega
    rw [Limits.IsZero.iff_id_eq_zero]
    ext i
    exact isEmptyElim i⟩

/-- The complex of a crossing is not zero in the degrees of its two smoothings. -/
theorem toNat_mem_nonzeroDegrees (ov b : Bool) :
    (b.toNat : ℤ) ∈ nonzeroDegrees (crossingKom R ov) := by
  unfold nonzeroDegrees
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  intro hz
  have h := (Limits.IsZero.iff_id_eq_zero _).1 hz
  have h1 := congrFun (congrFun h ⟨b, rfl⟩) ⟨b, rfl⟩
  have h2 := Mat_.id_apply_self ((crossingComplex R ov).X b.toNat) ⟨b, rfl⟩
  exact id_ne_zero_four R _ (h2.symm.trans h1)

/-- The smoothing `b` of a crossing, as a summand of the complex of the crossing. -/
noncomputable def crossingSummand (ov b : Bool) :
    (flatObj (crossingKom R ov).obj (nonzeroDegrees (crossingKom R ov))).ι :=
  ⟨⟨b.toNat, toNat_mem_nonzeroDegrees R ov b⟩, ⟨b, rfl⟩⟩

variable {d k : ℕ}

/-- The summand of the state `a` in the complex glued from crossings. -/
noncomputable def stateSummand (D : PlanarArcDiagram (Fin d) (fun _ => 4) k)
    (o a : Fin d → Bool) (r : ℤ) (hr : ∑ i, ((a i).toNat : ℤ) = r) :
    (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (crossingKom R (o i)).obj)
      (fun i => nonzeroDegrees (crossingKom R (o i))) r).ι :=
  ⟨fun i => crossingSummand R (o i) (a i), hr⟩

/-- The summands of the complex glued from crossings are exactly the states, each in the degree
given by its number of `1`-smoothings. -/
theorem stateSummand_surjective (D : PlanarArcDiagram (Fin d) (fun _ => 4) k)
    (o : Fin d → Bool) (r : ℤ)
    (x : (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (crossingKom R (o i)).obj)
      (fun i => nonzeroDegrees (crossingKom R (o i))) r).ι) :
    ∃ a hr, x = stateSummand R D o a r hr := by
  have key : ∀ i, x.1 i = crossingSummand R (o i) (x.1 i).2.1 := fun i => by
    obtain ⟨⟨p, hp⟩, ⟨b, hb⟩⟩ := x.1 i
    change p = (b.toNat : ℤ) at hb
    subst hb
    rfl
  have hr : ∑ i, (((x.1 i).2.1.toNat : ℕ) : ℤ) = r :=
    (Finset.sum_congr rfl fun i _ => (x.1 i).2.2.symm).trans x.2
  exact ⟨fun i => (x.1 i).2.1, hr, Subtype.ext (funext key)⟩

/-- The summand of a state is the smoothing of the tangle diagram in that state. -/
theorem dotlComplexOp_crossing_X (D : PlanarArcDiagram (Fin d) (fun _ => 4) k)
    (o a : Fin d → Bool) (r : ℤ) (hr : ∑ i, ((a i).toNat : ℤ) = r) :
    ((D.dotlComplexOp fun i => crossingKom R (o i)).obj.X r).X (stateSummand R D o a r hr) =
      Cob3Dotl.of R (D.toArcDiagram.smoothing fun i => crossingSmoothing (o i) (a i)) :=
  rfl

/-- **The cube of saddles**: between states that differ only at the crossing in the hole `i`,
where the smoothing changes from `0` to `1`, the entry of the differential is `(-1)^m` times the
cobordism glued from the saddle in the hole `i` and products elsewhere, `m` being the number of
`1`-smoothings before `i`. -/
theorem dotlComplexOp_crossing_d (D : PlanarArcDiagram (Fin d) (fun _ => 4) k)
    (o a a' : Fin d → Bool) (r : ℤ) (hr : ∑ i, ((a i).toNat : ℤ) = r)
    (hr' : ∑ i, ((a' i).toNat : ℤ) = r + 1) (i : Fin d) (hi : a i = false) (hi' : a' i = true)
    (h : ∀ l, l ≠ i → a l = a' l) :
    ((D.dotlComplexOp fun i => crossingKom R (o i)).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.toArcDiagram.dotlOp D.planar)
          (fun i => (crossingKom R (o i)).obj) (fun i => nonzeroDegrees (crossingKom R (o i))) r)
        (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (crossingKom R (o i)).obj)
          (fun i => nonzeroDegrees (crossingKom R (o i))) (r + 1)))
        (stateSummand R D o a r hr) (stateSummand R D o a' (r + 1) hr') =
      (-1 : ℤ) ^ (∑ l ∈ Finset.univ.filter (· < i), (a l).toNat) •
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism
          (D.toArcDiagram.map fun l => crossingCob (o l) (a l) (a' l))) := by
  have hsign : (∑ l ∈ Finset.univ.filter (· < i),
      (((stateSummand R D o a r hr).1 l).1 : ℤ)).natAbs =
      ∑ l ∈ Finset.univ.filter (· < i), (a l).toNat := by
    have h1 : ∑ l ∈ Finset.univ.filter (· < i), (((stateSummand R D o a r hr).1 l).1 : ℤ) =
        ((∑ l ∈ Finset.univ.filter (· < i), (a l).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      rfl
    rw [h1, Int.natAbs_natCast]
  refine (dotlComplexOp_d_apply_of_eq D _ r _ _ i
    (fun l hl => congrArg (crossingSummand R (o l)) (h l hl))).trans ?_
  rw [hsign]
  refine congrArg _ (Eq.trans (congrArg (fun f => (D.toArcDiagram.dotlOp D.planar).map f) ?_)
    ((D.toArcDiagram.dotlMap_homMk R D.planar fun l =>
      DottedCobordism.ofCobordism (crossingCob (o l) (a l) (a' l))).trans
      (congrArg (Cob3Dotl.homMk R) (DottedPlanarSanity.dotMap_ofCobordism D.toArcDiagram
        fun l => crossingCob (o l) (a l) (a' l)))))
  funext l
  by_cases hl : l = i
  · subst hl
    rw [dif_pos rfl]
    change (if ((a l).toNat : ℤ) + 1 = ((a' l).toNat : ℤ) then Cob3Dotl.homMk R
      (DottedCobordism.ofCobordism (crossingCob (o l) (a l) (a' l))) else 0) = _
    rw [if_pos (by rw [hi, hi']; rfl)]
  · rw [dif_neg hl]
    have hid : ∀ ov b : Bool, crossingCob ov b b = Cobordism.id (crossingSmoothing ov b) := by
      decide
    have aux : ∀ (b b' : Bool) (_ : b = b')
        (e : Cob3Dotl.of R (crossingSmoothing (o l) b) =
          Cob3Dotl.of R (crossingSmoothing (o l) b')),
        eqToHom e =
          Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob (o l) b b')) := by
      rintro b _ rfl e
      rw [eqToHom_refl, hid]
      exact (Cob3Dotl.homMk_id R _).symm
    exact aux _ _ (h l hl) _

/-- States that differ at two crossings are joined by no entry. -/
theorem dotlComplexOp_crossing_d_eq_zero (D : PlanarArcDiagram (Fin d) (fun _ => 4) k)
    (o a a' : Fin d → Bool) (r : ℤ) (hr : ∑ i, ((a i).toNat : ℤ) = r)
    (hr' : ∑ i, ((a' i).toNat : ℤ) = r + 1) (i j : Fin d) (hij : i ≠ j) (hi : a i ≠ a' i)
    (hj : a j ≠ a' j) :
    ((D.dotlComplexOp fun i => crossingKom R (o i)).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.toArcDiagram.dotlOp D.planar)
          (fun i => (crossingKom R (o i)).obj) (fun i => nonzeroDegrees (crossingKom R (o i))) r)
        (operationObj (D.toArcDiagram.dotlOp D.planar) (fun i => (crossingKom R (o i)).obj)
          (fun i => nonzeroDegrees (crossingKom R (o i))) (r + 1)))
        (stateSummand R D o a r hr) (stateSummand R D o a' (r + 1) hr') = 0 :=
  dotlComplexOp_d_apply_eq_zero D _ r _ _ i j hij
    (fun h => hi (congrArg (fun z => z.2.1) h)) (fun h => hj (congrArg (fun z => z.2.1) h))

/-- The wiring diagram of the standard diagram of the Hopf link: two holes with four marked
points, the point `p` of one joined to the point `3 - p` of the other. -/
def hopfArcs : ArcDiagram (Fin 2) (fun _ => 4) 0 where
  pair x := Sum.elim Fin.elim0 (fun y => Sum.inr ⟨1 - y.1, (![3, 2, 1, 0] : Fin 4 → Fin 4) y.2⟩) x
  pair_pair := by decide
  pair_ne := by decide
  loops := 0

/-- The Hopf wiring diagram is planar. -/
theorem hopfArcs_isDrawable : hopfArcs.IsDrawable := by decide

/-- The planar arc diagram of the Hopf link. -/
noncomputable def hopf : PlanarArcDiagram (Fin 2) (fun _ => 4) 0 :=
  hopfArcs_isDrawable.exists_planarArcDiagram.choose

/-- Over the rational numbers, a closed cobordism with a nonzero Khovanov matrix entry differs
from its negative and from zero. -/
theorem homMk_ne_neg {O O' : Smoothing 0} (C : Cobordism O O')
    (h : ∃ S S', C.khovanovEntry S S' ≠ 0) :
    Cob3Dotl.homMk ℚ (DottedCobordism.ofCobordism C) ≠ 0 ∧
      Cob3Dotl.homMk ℚ (DottedCobordism.ofCobordism C) ≠
        -Cob3Dotl.homMk ℚ (DottedCobordism.ofCobordism C) := by
  obtain ⟨S, S', hS⟩ := h
  classical
  have hS' : ((C.khovanovEntry S S' : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hS
  have hv : ((dottedFunctor ℚ).map (Cob3Dotl.homMk ℚ (DottedCobordism.ofCobordism C))).hom
      (Pi.single S (1 : ℚ)) S' = ((C.khovanovEntry S S' : ℤ) : ℚ) := by
    have hsum : ∑ T, (Pi.single S (1 : ℚ) : Finset O.Loop → ℚ) T *
        ((C.khovanovEntry T S' : ℤ) : ℚ) = ((C.khovanovEntry S S' : ℤ) : ℚ) := by
      simp [Pi.single_apply]
    exact (dottedFunctor_map_homMk_ofCobordism ℚ C _ S').trans hsum
  refine ⟨fun h0 => hS' ?_, fun hn => hS' ?_⟩
  · exact hv.symm.trans ((congrArg (fun g => ((dottedFunctor ℚ).map g).hom (Pi.single S (1 : ℚ)) S')
      h0).trans (congrArg (fun g => g.hom (Pi.single S (1 : ℚ)) S')
        ((dottedFunctor ℚ).map_zero (Cob3Dotl.of ℚ O) (Cob3Dotl.of ℚ O'))))
  · have hneg := hv.symm.trans (((congrArg (fun g => ((dottedFunctor ℚ).map g).hom
      (Pi.single S (1 : ℚ)) S') hn).trans (congrArg (fun g => g.hom (Pi.single S (1 : ℚ)) S')
        ((dottedFunctor ℚ).map_neg (f := Cob3Dotl.homMk ℚ (DottedCobordism.ofCobordism C))))).trans
      (congrArg Neg.neg hv))
    linarith

/-- **The square of the Hopf diagram**: with crossings in its two holes, the four entries of
the differential are the four glued saddles, with a minus sign exactly at the second crossing
after the `1`-smoothing of the first; that entry is neither zero nor plus its saddle. -/
theorem dotlComplexOp_hopf_d (o : Fin 2 → Bool) :
    let C : Kom (Mat_ (Cob3Dotl ℚ 0)) := hopf.dotlComplexOp fun i => crossingKom ℚ (o i)
    let d := fun r => (C.obj.d r (r + 1) :
      Mat_.Hom (operationObj (hopf.toArcDiagram.dotlOp hopf.planar)
          (fun i => (crossingKom ℚ (o i)).obj) (fun i => nonzeroDegrees (crossingKom ℚ (o i))) r)
        (operationObj (hopf.toArcDiagram.dotlOp hopf.planar) (fun i => (crossingKom ℚ (o i)).obj)
          (fun i => nonzeroDegrees (crossingKom ℚ (o i))) (r + 1)))
    let s := stateSummand ℚ hopf o
    let σ := fun a a' : Fin 2 → Bool => Cob3Dotl.homMk ℚ (DottedCobordism.ofCobordism
      (hopf.toArcDiagram.map fun l => crossingCob (o l) (a l) (a' l)))
    d 0 (s ![false, false] 0 rfl) (s ![true, false] (0 + 1) rfl) =
        σ ![false, false] ![true, false] ∧
      d 0 (s ![false, false] 0 rfl) (s ![false, true] (0 + 1) rfl) =
        σ ![false, false] ![false, true] ∧
      d 1 (s ![false, true] 1 rfl) (s ![true, true] (1 + 1) rfl) =
        σ ![false, true] ![true, true] ∧
      d 1 (s ![true, false] 1 rfl) (s ![true, true] (1 + 1) rfl) =
        -σ ![true, false] ![true, true] ∧
      σ ![true, false] ![true, true] ≠ 0 ∧
      σ ![true, false] ![true, true] ≠ -σ ![true, false] ![true, true] := by
  intro C d s σ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (dotlComplexOp_crossing_d ℚ hopf o _ _ 0 rfl rfl 0 rfl rfl (by decide)).trans ?_
    rw [sum_toNat_lt_zero, pow_zero, one_smul]
  · refine (dotlComplexOp_crossing_d ℚ hopf o _ _ 0 rfl rfl 1 rfl rfl (by decide)).trans ?_
    rw [sum_toNat_lt_one]
    exact one_smul _ _
  · refine (dotlComplexOp_crossing_d ℚ hopf o _ _ 1 rfl rfl 0 rfl rfl (by decide)).trans ?_
    rw [sum_toNat_lt_zero, pow_zero, one_smul]
  · refine (dotlComplexOp_crossing_d ℚ hopf o _ _ 1 rfl rfl 1 rfl rfl (by decide)).trans ?_
    rw [sum_toNat_lt_one]
    exact neg_one_smul _ _
  · have key : ∀ (A : ArcDiagram (Fin 2) (fun _ => 4) 0), A = hopfArcs → ∃ S S',
        (A.map fun l => crossingCob (o l) (![true, false] l) (![true, true] l)).khovanovEntry
          S S' ≠ 0 := by
      rintro A rfl
      revert o
      decide +kernel
    exact homMk_ne_neg _ (key _ hopfArcs_isDrawable.exists_planarArcDiagram.choose_spec)

end Crossings

end DotlOperationSanity

end BarNatan
