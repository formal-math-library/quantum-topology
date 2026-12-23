/-
Colourings of closed disoriented surfaces that change sign across every seam.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ColourSum
import Canon.Lemmas.ClarkMorrisonWalker.SeamParity

/-!
# The twisted colour sum

Colour the regions of a surface by two signs, opposite across every seam.  With units `μ` and `I`
of a ring, a region of colour `+` weighs `μ ^ χ`, one of colour `-` weighs `(I * μ) ^ χ * (-1) ^ d`,
and a seam weighs `-1` if its fringe points into a positive region.  The sum over all colourings is
computed here for a surface with a picture plugged in, in terms of colourings outside the picture
and of the picture.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedSurface.twistSum`: the sum over colourings;
* `ClarkMorrisonWalker.DisorientedSurface.twistSum_plug`: the sum of a plugged surface;
* `ClarkMorrisonWalker.DisorientedSurface.twistSum_plug_of_isEmpty`: the same if the picture has
  no marks.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open Sum

namespace Twist

variable {K : Type} [CommRing K] (μ I : Kˣ)

/-- The weight of a disc of a colour. -/
def discUnit (c : Bool) : Kˣ := if c then μ else I * μ

/-- The weight of a dot of a colour. -/
def dotUnit (c : Bool) : Kˣ := if c then 1 else -1

/-- The weight of a region of a colour with an Euler characteristic and dots. -/
def weight (c : Bool) (χ : ℤ) (d : ℕ) : Kˣ := discUnit μ I c ^ χ * dotUnit c ^ d

/-- The weight of a seam whose fringe points into a region of the colour. -/
def seamSign (c : Bool) : Kˣ := if c then -1 else 1

theorem weight_add (c : Bool) (χ χ' : ℤ) (d d' : ℕ) :
    weight μ I c (χ + χ') (d + d') = weight μ I c χ d * weight μ I c χ' d' := by
  rw [weight, weight, weight, zpow_add, pow_add, mul_mul_mul_comm]

theorem weight_zero (c : Bool) : weight μ I c 0 0 = 1 := by simp [weight]

theorem weight_sum {α : Type} (s : Finset α) (c : Bool) (χ : α → ℤ) (d : α → ℕ) :
    weight μ I c (∑ a ∈ s, χ a) (∑ a ∈ s, d a) = ∏ a ∈ s, weight μ I c (χ a) (d a) := by
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, weight_add, ih]

/-- A product of weights over fibres. -/
theorem prod_weight_fiberSum {α β : Type} [Fintype α] [Fintype β] (φ : α → β)
    (col : β → Bool) (χ : α → ℤ) (d : α → ℕ) :
    ∏ b, weight μ I (col b) (fiberSum χ φ b) (fiberSum d φ b) =
      ∏ a, weight μ I (col (φ a)) (χ a) (d a) := by
  calc
    _ = ∏ b, ∏ a, if φ a = b then weight μ I (col b) (χ a) (d a) else 1 := by
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [fiberSum, fiberSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, weight_sum]
      exact Finset.prod_congr rfl fun a _ => by
        by_cases h : φ a = b <;> simp [h, weight_zero]
    _ = _ := by
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun a _ => by simp

/-- The product of the seam signs counts the seams with fringe on the positive side. -/
theorem finprod_seamSign {Z : Type} [Finite Z] (col : Z → Bool) :
    (∏ᶠ z, seamSign (K := K) (col z)) = (-1) ^ Nat.card {z // col z = true} := by
  have := Fintype.ofFinite Z
  rw [finprod_eq_prod_of_fintype, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [seamSign, Finset.prod_ite]

end Twist

namespace DisorientedSurface

open Twist

variable {S T U M : DisorientedSmoothing}

/-- A colouring of the regions with opposite colours on the two sides of every seam. -/
def IsColouring (Y : DisorientedSurface S T) (col : Y.Region → Bool) : Prop :=
  ∀ z, col (Y.regionOf (inr (inr (z, false)))) = !col (Y.regionOf (inr (inr (z, true))))

/-- The colourings of a surface. -/
abbrev Colouring (Y : DisorientedSurface S T) : Type := {col // Y.IsColouring col}

section weights

variable {K : Type} [CommRing K] (μ I : Kˣ)

/-- The weight of the regions of a colouring. -/
def regionsWeight (Y : DisorientedSurface S T) (col : Y.Region → Bool) : Kˣ :=
  ∏ᶠ r, weight μ I (col r) (Y.euler r) (Y.dots r)

/-- The weight of the seams of a colouring. -/
def seamsWeight (Y : DisorientedSurface S T) (col : Y.Region → Bool) : Kˣ :=
  ∏ᶠ z, seamSign (col (Y.regionOf (inr (inr (z, true)))))

/-- The sum over colourings of the weights of regions and seams. -/
def twistSum (Y : DisorientedSurface S T) : K :=
  ∑ᶠ col : Y.Colouring, ((Y.regionsWeight μ I col.1 * Y.seamsWeight col.1 : Kˣ) : K)

/-- The twisted sum taken in degree zero alone. -/
def gradedTwist (Y : DisorientedSurface S T) : K :=
  if Y.degree = 0 then Y.twistSum μ I else 0

/-- Homeomorphic surfaces have one twisted sum. -/
theorem IsHomeomorphic.twistSum_eq {Y Z : DisorientedSurface S T} (h : Y.IsHomeomorphic Z) :
    Y.twistSum μ I = Z.twistSum μ I := by
  obtain ⟨eZ, eR, -, hp, he, hd⟩ := h
  have hside : ∀ z i, eR (Y.regionOf (inr (inr (z, i)))) = Z.regionOf (inr (inr (eZ z, i))) :=
    fun z i => hp _
  have hside' : ∀ z i, eR.symm (Z.regionOf (inr (inr (eZ z, i)))) = Y.regionOf (inr (inr (z, i))) :=
    fun z i => by rw [Equiv.symm_apply_eq, hside]
  let e : Y.Colouring ≃ Z.Colouring :=
    { toFun := fun c => ⟨fun r => c.1 (eR.symm r), fun z => by
        obtain ⟨z, rfl⟩ := eZ.surjective z
        simpa only [hside'] using c.2 z⟩
      invFun := fun c => ⟨fun r => c.1 (eR r), fun z => by simpa only [hside] using c.2 (eZ z)⟩
      left_inv := fun c => by ext r; simp
      right_inv := fun c => by ext r; simp }
  unfold twistSum
  refine finsum_eq_of_bijective e e.bijective fun c => congrArg Units.val ?_
  unfold regionsWeight seamsWeight
  refine congrArg₂ (· * ·) (finprod_eq_of_bijective eR eR.bijective fun r => ?_)
    (finprod_eq_of_bijective eZ eZ.bijective fun z => ?_)
  · rw [he, hd]
    exact congrArg (weight μ I · _ _) (congrArg c.1 (eR.symm_apply_apply r)).symm
  · exact congrArg seamSign (congrArg c.1 (hside' z true)).symm

/-- Homeomorphic surfaces have one twisted sum in degree zero. -/
theorem IsHomeomorphic.gradedTwist_eq {Y Z : DisorientedSurface S T} (h : Y.IsHomeomorphic Z) :
    Y.gradedTwist μ I = Z.gradedTwist μ I := by
  rw [gradedTwist, gradedTwist, h.degree_eq, h.twistSum_eq μ I]

/-- The region weight of a colouring of glued regions. -/
theorem regionsWeight_comp (f : DisorientedSurface S T) (g : DisorientedSurface T U)
    (col : (f.comp g).Region → Bool) :
    (f.comp g).regionsWeight μ I col =
      f.regionsWeight μ I (fun r => col (Quot.mk _ (inl r))) *
        g.regionsWeight μ I (fun r => col (Quot.mk _ (inr r))) *
          (∏ᶠ x, weight μ I (col (f.middleRegion g x)) 1 0)⁻¹ := by
  have := Fintype.ofFinite f.Region
  have := Fintype.ofFinite g.Region
  have := Fintype.ofFinite (T.Source × Bool)
  let _ : Fintype (Quot (f.RegionJoined g)) := Fintype.ofFinite _
  let _ : Fintype (f.comp g).Region := inferInstanceAs (Fintype (Quot (f.RegionJoined g)))
  unfold regionsWeight
  simp only [finprod_eq_prod_of_fintype]
  rw [eq_mul_inv_iff_mul_eq]
  have hsum := Fintype.prod_sum_type (fun r : f.Region ⊕ g.Region => weight μ I
    (col (Quot.mk _ r)) (Sum.elim f.euler g.euler r) (Sum.elim f.dots g.dots r))
  refine Eq.trans ?_ hsum
  refine Eq.trans ?_ (prod_weight_fiberSum μ I (Quot.mk (f.RegionJoined g)) col
    (Sum.elim f.euler g.euler) (Sum.elim f.dots g.dots))
  refine (congrArg (_ * ·) (prod_weight_fiberSum μ I (f.middleRegion g) col (fun _ => (1 : ℤ))
    (fun _ => 0)).symm).trans ?_
  show (∏ C : Quot (f.RegionJoined g), _) * _ = _
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun C _ => ?_
  rw [← weight_add]
  show weight μ I _ (f.glueEuler g C + _) (fiberSum _ _ C + fiberSum (fun _ => 0) _ C) = _
  rw [glueEuler, sub_add_cancel, fiberSum_zero, add_zero]

end weights

section plug

variable (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion M))
  (b : DisorientedSurface U DisorientedSmoothing.empty)
  (P : DisorientedSurface M DisorientedSmoothing.empty)

/-- Colourings of the two surfaces outside a picture and of the product between them, agreeing
where they meet. -/
structure IsOutsideColouring
    (q : (a.Region → Bool) × ((product U).Region → Bool) × (b.Region → Bool)) : Prop where
  below : a.IsColouring q.1
  between : (product U).IsColouring q.2.1
  above : b.IsColouring q.2.2
  below_circle : ∀ c, q.1 (a.regionOf (inr (inl (inl c)))) = q.2.1 (inl c)
  below_side : ∀ m i, q.1 (a.regionOf (sidePiece a.seamOf (inr (Sum.map inl inl m)) i)) =
    q.2.1 ((product U).regionOf (inr (inr (m, i))))
  above_circle : ∀ c, q.2.1 (inl c) = q.2.2 (b.regionOf (inl c))
  above_side : ∀ m i, q.2.1 ((product U).regionOf (inr (inr (m, i)))) =
    q.2.2 (b.regionOf (sidePiece b.seamOf (inl m) i))

/-- The colourings outside a picture. -/
abbrev OutsideColouring : Type := {q // a.IsOutsideColouring b q}

/-- The colours on the curves of a picture given from outside. -/
def outsideColour (o : a.OutsideColouring b) : (M.Circle → Bool) × (M.Mark × Bool → Bool) :=
  (fun c => o.1.1 (a.regionOf (inr (inl (inr c)))),
    fun x => o.1.1 (a.regionOf (sidePiece a.seamOf (inr (Sum.map inr inr x.1)) x.2)))

/-- The colours on the curves of a picture given by a colouring of it. -/
def curveColour (p : P.Region → Bool) : (M.Circle → Bool) × (M.Mark × Bool → Bool) :=
  (fun c => p (P.regionOf (inl c)), fun x => p (P.regionOf (sidePiece P.seamOf (inl x.1) x.2)))

/-- A colouring of a plugged surface is one outside and one of the picture that agree on the
curves. -/
def plugColouring : (a.plug b P).Colouring ≃
    {x : a.OutsideColouring b × P.Colouring // a.outsideColour b x.1 = P.curveColour x.2.1} where
  toFun col := ⟨(⟨(fun r => col.1 (Quot.mk _ (inl r)),
      fun r => col.1 (Quot.mk _ (inr (Quot.mk _ (inl (inl r))))),
      fun r => col.1 (Quot.mk _ (inr (Quot.mk _ (inr r))))),
      { below := fun z => col.2 (Quot.mk _ (inl z))
        between := fun m => col.2 (Quot.mk _ (inr (Quot.mk _ (inl (inl m)))))
        above := fun z => col.2 (Quot.mk _ (inr (Quot.mk _ (inr z))))
        below_circle := fun c => congrArg col.1 (Quot.sound (.inl ⟨inl c, rfl, rfl⟩))
        below_side := fun m i => congrArg col.1 (by
          rcases m with s | t
          exacts [Quot.sound (.inr ⟨inl (inl s), i, rfl, rfl⟩),
            Quot.sound (.inr ⟨inr (inl t), i, rfl, rfl⟩)])
        above_circle := fun c => congrArg (fun r => col.1 (Quot.mk _ (inr r)))
          (Quot.sound (.inl ⟨c, rfl, rfl⟩))
        above_side := fun m i => congrArg (fun r => col.1 (Quot.mk _ (inr r)))
          (Quot.sound (.inr ⟨m, i, rfl, rfl⟩)) }⟩,
    ⟨fun r => col.1 (Quot.mk _ (inr (Quot.mk _ (inl (inr r))))),
      fun z => col.2 (Quot.mk _ (inr (Quot.mk _ (inl (inr z)))))⟩),
    Prod.ext (funext fun c => congrArg col.1 (Quot.sound (.inl ⟨inr c, rfl, rfl⟩)))
      (funext fun x => congrArg col.1 (by
        rcases x with ⟨s | t, i⟩
        exacts [Quot.sound (.inr ⟨inl (inr s), i, rfl, rfl⟩),
          Quot.sound (.inr ⟨inr (inr t), i, rfl, rfl⟩)]))⟩
  invFun x := ⟨Quot.lift (Sum.elim x.1.1.1.1 (Quot.lift
      (Sum.elim (Sum.elim x.1.1.1.2.1 x.1.2.1) x.1.1.1.2.2) (by
        rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
        exacts [x.1.1.2.above_circle c, x.1.1.2.above_side m i]))) (by
      rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
      · rcases c with c | c
        exacts [x.1.1.2.below_circle c, congrFun (congrArg Prod.fst x.2) c]
      · rcases m with (s | s) | (t | t)
        exacts [x.1.1.2.below_side (inl s) i, congrFun (congrArg Prod.snd x.2) (inl s, i),
          x.1.1.2.below_side (inr t) i, congrFun (congrArg Prod.snd x.2) (inr t, i)]),
    fun z => by
      induction z using Quot.ind with | _ z => ?_
      rcases z with z | z
      · exact x.1.1.2.below z
      · induction z using Quot.ind with | _ z => ?_
        rcases z with (m | z) | z
        exacts [x.1.1.2.between m, x.1.2.2 z, x.1.1.2.above z]⟩
  left_inv col := by
    refine Subtype.ext (funext fun r => ?_)
    induction r using Quot.ind with | _ r => ?_
    rcases r with r | r
    · rfl
    · induction r using Quot.ind with | _ r => ?_
      rcases r with (r | r) | r <;> rfl
  right_inv _ := rfl

/-- The seams outside a picture, glued at the marks away from it. -/
def OuterJoined (x y : a.Seam ⊕ b.Seam) : Prop :=
  ∃ m : U.Mark, x = inl (a.seamOf (inr (Sum.map inl inl m))) ∧ y = inr (b.seamOf (inl m))

/-- The seams outside a picture. -/
abbrev OuterSeam : Type := Quot (a.OuterJoined b)

/-- A seam outside and one of the picture meet at a mark of its curves. -/
def InnerJoined (x y : a.OuterSeam b ⊕ P.Seam) : Prop :=
  ∃ m : M.Mark, x = inl (Quot.mk _ (inl (a.seamOf (inr (Sum.map inr inr m))))) ∧
    y = inr (P.seamOf (inl m))

/-- The seams outside and of the picture, glued at the marks of its curves. -/
abbrev JoinedSeam : Type := Quot (a.InnerJoined b P)

/-- The seam outside or of the picture that goes with a seam of the inner surface. -/
def innerJoinedSeam :
    Quot ((insertPicture U P).SeamJoined b) → a.JoinedSeam b P :=
  Quot.lift (Sum.elim (Sum.elim (fun m => Quot.mk _ (inl (Quot.mk _ (inr (b.seamOf (inl m))))))
    fun z => Quot.mk _ (inr z)) fun z => Quot.mk _ (inl (Quot.mk _ (inr z))))
    (by rintro _ _ ⟨m, rfl, rfl⟩; rfl)

/-- The seams of a plugged surface. -/
def joinedSeamEquiv : (a.plug b P).Seam ≃ a.JoinedSeam b P where
  toFun := Quot.lift (Sum.elim (fun z => Quot.mk _ (inl (Quot.mk _ (inl z))))
    (a.innerJoinedSeam b P)) (by
      rintro _ _ ⟨((s | s) | (t | t)), rfl, rfl⟩
      exacts [congrArg (fun q => Quot.mk _ (inl q)) (Quot.sound ⟨inl s, rfl, rfl⟩),
        Quot.sound ⟨inl s, rfl, rfl⟩,
        congrArg (fun q => Quot.mk _ (inl q)) (Quot.sound ⟨inr t, rfl, rfl⟩),
        Quot.sound ⟨inr t, rfl, rfl⟩])
  invFun := Quot.lift (Sum.elim
    (Quot.lift (Sum.elim (fun z => Quot.mk _ (inl z))
      fun z => Quot.mk _ (inr (Quot.mk _ (inr z)))) (by
        rintro _ _ ⟨(s | t), rfl, rfl⟩
        exacts [(Quot.sound ⟨inl (inl s), rfl, rfl⟩).trans
            (congrArg (fun q => Quot.mk _ (inr q)) (Quot.sound ⟨inl s, rfl, rfl⟩)),
          (Quot.sound ⟨inr (inl t), rfl, rfl⟩).trans
            (congrArg (fun q => Quot.mk _ (inr q)) (Quot.sound ⟨inr t, rfl, rfl⟩))]))
    fun z => Quot.mk _ (inr (Quot.mk _ (inl (inr z))))) (by
      rintro _ _ ⟨(s | t), rfl, rfl⟩
      exacts [Quot.sound ⟨inl (inr s), rfl, rfl⟩, Quot.sound ⟨inr (inr t), rfl, rfl⟩])
  left_inv q := by
    induction q using Quot.ind with | _ q => ?_
    rcases q with z | z
    · rfl
    · induction z using Quot.ind with | _ z => ?_
      rcases z with (m | z) | z
      · exact congrArg (fun q => Quot.mk _ (inr q)) (Quot.sound ⟨m, rfl, rfl⟩).symm
      · rfl
      · rfl
  right_inv q := by
    induction q using Quot.ind with | _ q => ?_
    rcases q with q | z
    · induction q using Quot.ind with | _ q => ?_
      rcases q with z | z <;> rfl
    · rfl

/-- The colour of the fringe side of a seam outside. -/
def outerColour (o : a.OutsideColouring b) : a.OuterSeam b → Bool :=
  Quot.lift (Sum.elim (fun z => o.1.1 (a.regionOf (inr (inr (z, true)))))
    fun z => o.1.2.2 (b.regionOf (inr (inr (z, true))))) (by
    rintro _ _ ⟨m, rfl, rfl⟩
    exact (o.2.below_side m true).trans (o.2.above_side m true))

/-- The colour of the fringe side of a seam of a plugged surface. -/
def joinedColour
    (x : {x : a.OutsideColouring b × P.Colouring // a.outsideColour b x.1 = P.curveColour x.2.1}) :
    a.JoinedSeam b P → Bool :=
  Quot.lift (Sum.elim (a.outerColour b x.1.1) fun z => x.1.2.1 (P.regionOf (inr (inr (z, true)))))
    (by
      rintro _ _ ⟨m, rfl, rfl⟩
      exact congrFun (congrArg Prod.snd x.2) (m, true))

variable {K : Type} [CommRing K] (μ I : Kˣ)

/-- The weight of the regions outside a picture. -/
def outsideRegions (o : a.OutsideColouring b) : Kˣ :=
  a.regionsWeight μ I o.1.1 *
      ((product U).regionsWeight μ I o.1.2.1 * b.regionsWeight μ I o.1.2.2 *
        (∏ᶠ x : U.Source × Bool, weight μ I (o.1.2.1 (inr x)) 1 0)⁻¹) *
    (∏ᶠ x : (U.disjointUnion M).Source × Bool,
      weight μ I (o.1.1 (a.regionOf (sidePiece a.seamOf (inr (inl x.1)) x.2))) 1 0)⁻¹

/-- The weight of the seams outside a picture. -/
def outsideSeams (o : a.OutsideColouring b) : Kˣ :=
  ∏ᶠ q, seamSign (a.outerColour b o q)

/-- The weight of the seams of a plugged surface. -/
def joinedSeams
    (x : {x : a.OutsideColouring b × P.Colouring // a.outsideColour b x.1 = P.curveColour x.2.1}) :
    Kˣ :=
  ∏ᶠ q, seamSign (a.joinedColour b P x q)

/-- The region weight of a picture beside a product. -/
theorem regionsWeight_insertPicture (col : (insertPicture U P).Region → Bool) :
    (insertPicture U P).regionsWeight μ I col =
      (product U).regionsWeight μ I (col ∘ inl) * P.regionsWeight μ I (col ∘ inr) := by
  have := Fintype.ofFinite (product U).Region
  have := Fintype.ofFinite P.Region
  let _ : Fintype (insertPicture U P).Region :=
    inferInstanceAs (Fintype ((product U).Region ⊕ P.Region))
  unfold regionsWeight
  simp only [finprod_eq_prod_of_fintype]
  exact Fintype.prod_sum_type (fun r : (product U).Region ⊕ P.Region =>
    weight μ I (col r) ((insertPicture U P).euler r) ((insertPicture U P).dots r))

/-- The weights of a colouring of a plugged surface. -/
theorem weights_plug
    (x : {x : a.OutsideColouring b × P.Colouring // a.outsideColour b x.1 = P.curveColour x.2.1}) :
    (a.plug b P).regionsWeight μ I ((a.plugColouring b P).symm x).1 =
        a.outsideRegions b μ I x.1.1 * P.regionsWeight μ I x.1.2.1 ∧
      (a.plug b P).seamsWeight (K := K) ((a.plugColouring b P).symm x).1 =
        a.joinedSeams b P x := by
  constructor
  · refine (regionsWeight_comp μ I a ((insertPicture U P).comp b) _).trans ?_
    refine (congrArg (fun w => _ * w * _) (regionsWeight_comp μ I (insertPicture U P) b _)).trans ?_
    refine (congrArg (fun w => _ * (w * _ * _) * _) (regionsWeight_insertPicture P μ I _)).trans ?_
    have rearrange : ∀ X A B C D E : Kˣ,
        X * ((A * B) * C * D) * E = X * (A * C * D) * E * B := fun X A B C D E => by ac_rfl
    exact rearrange _ _ _ _ _ _
  · refine finprod_eq_of_bijective (a.joinedSeamEquiv b P) (Equiv.bijective _) fun z => ?_
    induction z using Quot.ind with | _ z => ?_
    rcases z with z | z
    · rfl
    · induction z using Quot.ind with | _ z => ?_
      rcases z with (m | z) | z
      · exact congrArg seamSign (x.1.1.2.above_side m true)
      · rfl
      · rfl

/-- **The twisted sum of a plugged surface**, split into the outside and the picture. -/
theorem twistSum_plug [Fintype (a.OutsideColouring b)] [Fintype P.Colouring] :
    (a.plug b P).twistSum μ I = ∑ o, (a.outsideRegions b μ I o : K) *
      ∑ p : P.Colouring, if h : a.outsideColour b o = P.curveColour p.1 then
        (P.regionsWeight μ I p.1 : K) * ((a.joinedSeams b P ⟨(o, p), h⟩ : Kˣ) : K) else 0 := by
  let _ : Fintype (a.plug b P).Colouring := Fintype.ofFinite _
  rw [twistSum, finsum_eq_sum_of_fintype, ← (a.plugColouring b P).symm.sum_comp]
  let F : {x : a.OutsideColouring b × P.Colouring //
      a.outsideColour b x.1 = P.curveColour x.2.1} → K := fun x =>
    (a.outsideRegions b μ I x.1.1 : K) *
      ((P.regionsWeight μ I x.1.2.1 : K) * ((a.joinedSeams b P x : Kˣ) : K))
  refine (Finset.sum_congr rfl fun x _ => (congrArg Units.val (congrArg₂ (· * ·)
    (a.weights_plug b P μ I x).1 (a.weights_plug b P μ I x).2)).trans
      (show _ = F x by simp only [F, Units.val_mul, mul_assoc])).trans ?_
  simp only [Finset.mul_sum, mul_dite, mul_zero]
  rw [← Fintype.sum_prod_type' (f := fun o (p : P.Colouring) =>
    if h : a.outsideColour b o = P.curveColour p.1 then F ⟨(o, p), h⟩ else 0), Finset.sum_dite,
    Finset.sum_const_zero, add_zero]
  refine (Fintype.sum_equiv
    { toFun := fun y => ⟨y.1, (Finset.mem_filter.1 y.2).2⟩
      invFun := fun x => ⟨x.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun y => ?_).symm
  rfl

/-- The sum over the colourings of a picture with given colours on its curves. -/
def pictureTwist (β : (M.Circle → Bool) × (M.Mark × Bool → Bool)) : K :=
  ∑ᶠ p : P.Colouring, if β = P.curveColour p.1 then
    ((P.regionsWeight μ I p.1 * P.seamsWeight p.1 : Kˣ) : K) else 0

/-- Without marks on the curves of the picture, its seams stay as they are in the whole. -/
theorem joinedSeams_of_isEmpty [IsEmpty M.Mark]
    (x : {x : a.OutsideColouring b × P.Colouring // a.outsideColour b x.1 = P.curveColour x.2.1}) :
    a.joinedSeams b P (K := K) x = a.outsideSeams b x.1.1 * P.seamsWeight x.1.2.1 := by
  have := Fintype.ofFinite (a.OuterSeam b)
  have := Fintype.ofFinite P.Seam
  let e : a.OuterSeam b ⊕ P.Seam ≃ a.JoinedSeam b P :=
    ⟨Quot.mk _, Quot.lift id fun _ _ ⟨m, _⟩ => isEmptyElim m, fun _ => rfl,
      Quot.ind fun _ => rfl⟩
  refine (finprod_eq_of_bijective e e.bijective (fun _ => rfl)).symm.trans ?_
  unfold outsideSeams seamsWeight
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
  rfl

/-- **The twisted sum with a picture without marks plugged in.** -/
theorem twistSum_plug_of_isEmpty [IsEmpty M.Mark] [Fintype (a.OutsideColouring b)] :
    (a.plug b P).twistSum μ I = ∑ o, ((a.outsideRegions b μ I o * a.outsideSeams b o : Kˣ) : K) *
      P.pictureTwist μ I (a.outsideColour b o) := by
  let _ : Fintype P.Colouring := Fintype.ofFinite _
  rw [twistSum_plug]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [pictureTwist, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · rw [joinedSeams_of_isEmpty, Units.val_mul, Units.val_mul, Units.val_mul]
    ring
  · simp

end plug

end DisorientedSurface

end ClarkMorrisonWalker

end
