/-
A dot on either side of a seam gives two morphisms.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientationChange
import Canon.Lemmas.ClarkMorrisonWalker.StateSurfaceColours
import Canon.Lemmas.Diagram.ExampleCodes

/-!
# A dot on either side of a seam

Over the Gaussian integers at `ω = i`, on a connected coloured surface between circles without
marks of degree two less than the number that closing by discs adds, a dot on one side of a seam
and a dot on the other side give two morphisms that differ by a power of `i`: closed by discs their
twisted sums are opposite and not zero.  The saddle of the curl onto the state with two marks,
followed by the saddle back, is such a surface; so a dot at the dart on one side of a mark of the
curl is another morphism than a dot at the dart on the other side.

## Main results

* `ClarkMorrisonWalker.DisCob.ofSurface_dot_sides_ne`: the two morphisms differ;
* `ClarkMorrisonWalker.DisCob.exists_ofSurface_dot_sides_eq_pow_smul`: by a power of `i`;
* `ClarkMorrisonWalker.DotSides.curl_sides_ne`: the curl.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum Twist DottedDiscs DisorientedSurface

namespace DisorientedSurface

variable {S T U : DisorientedSmoothing}

/-- A dot multiplies the weight of a colouring by the sign of its colour. -/
theorem colourUnit_withDots_single {K : Type} [CommRing K] (μ I : Kˣ)
    (Y : DisorientedSurface S T) (hY : ∀ r, Y.dots r = 0) (col : Y.Region → Bool) (r : Y.Region) :
    (Y.withDots (Pi.single r 1)).colourUnit μ I col =
      Y.colourUnit μ I col * dotUnit (col r) := by
  have := Fintype.ofFinite Y.Region
  have hp : ∏ᶠ t : Y.Region, weight μ I (col t) (Y.euler t) ((Pi.single r 1 : Y.Region → ℕ) t) =
      (∏ᶠ t : Y.Region, weight μ I (col t) (Y.euler t) (Y.dots t)) * dotUnit (col r) := by
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
      show (dotUnit (col r) : Kˣ) = ∏ t, if t = r then dotUnit (col t) else 1 by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [hY t]
    by_cases h : t = r
    · subst h; simp [weight]
    · simp [weight, h]
  exact (congrArg (· * Y.seamsWeight col) hp).trans (mul_right_comm _ _ _)

/-- A dot on the lower surface is a dot of the glued surface. -/
theorem comp_withDots_single (f : DisorientedSurface S T) (g : DisorientedSurface T U)
    (hg : ∀ r, g.dots r = 0) (r : f.Region) :
    (f.withDots (Pi.single r 1)).comp g =
      (f.comp g).withDots (Pi.single (Quot.mk (f.RegionJoined g) (inl r)) 1) := by
  have := Fintype.ofFinite f.Region
  have := Fintype.ofFinite g.Region
  have e : (fun C => fiberSum (Sum.elim (Pi.single r 1 : f.Region → ℕ) g.dots)
      (Quot.mk (f.RegionJoined g)) C) = Pi.single (Quot.mk (f.RegionJoined g) (inl r)) 1 := by
    funext C
    unfold fiberSum
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Finset.sum_eq_single r
      (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_zero (s := (Finset.univ : Finset g.Region)) (fun b _ => by simp [hg]), add_zero]
    simp only [Sum.elim_inl, Pi.single_eq_same, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  refine Eq.trans ?_ (congrArg (f.comp g).withDots e)
  unfold DisorientedSurface.comp DisorientedSurface.withDots
  congr 1
  funext p
  rcases p with c | c | ⟨z, i⟩
  · rfl
  · rfl
  · induction z using Quot.ind with
    | _ z => rcases z with z | z <;> rfl

end DisorientedSurface

namespace DisCob

variable {S T : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source]
  [IsEmpty T.Sink] [Finite S.Circle] [Finite T.Circle]
  (W : DisorientedSurface S T) [Subsingleton W.Component] [Nonempty W.Component]

/-- **A dot on either side of a seam gives two morphisms** at `ω = i`. -/
theorem ofSurface_dot_sides_ne (hW : ∀ r, W.dots r = 0)
    (hdeg : W.degree + Nat.card S.Circle + Nat.card T.Circle = 2) (col : W.Colouring)
    (z : W.Seam) :
    (ofSurface (W.withDots (Pi.single (W.regionOf (inr (inr (z, true)))) 1)) :
        (of S : DisCob GaussianInt gaussianI) ⟶ of T) ≠
      ofSurface (W.withDots (Pi.single (W.regionOf (inr (inr (z, false)))) 1)) := by
  intro h
  let Y : Bool → DisorientedSurface S T := fun b =>
    W.withDots (Pi.single (W.regionOf (inr (inr (z, b)))) 1)
  have hsub : ∀ b, Subsingleton (Y b).Component := fun _ =>
    inferInstanceAs (Subsingleton W.Component)
  have hne : ∀ b, Nonempty (Y b).Component := fun _ => inferInstanceAs (Nonempty W.Component)
  let a : S.Circle → Bool := fun c => col.1 (W.regionOf (inl c))
  let b' : T.Circle → Bool := fun c => col.1 (W.regionOf (inr (inl c)))
  let u : Bool → ℂˣ := fun b => (cups fun _ => 0).colourUnit rootHalf imaginaryUnit a *
    (Y b).colourUnit rootHalf imaginaryUnit col.1 *
      (caps fun _ => 0).colourUnit rootHalf imaginaryUnit b'
  have hval : ∀ b, (((cups fun _ => 0).comp (Y b)).comp (caps fun _ => 0)).gradedTwist rootHalf
      imaginaryUnit = 2 * (u b : ℂ) := fun b => by
    have := hsub b
    have := hne b
    rw [gradedTwist_closed (Y b) ⟨col.1, col.2⟩ a b' (fun _ => rfl) (fun _ => rfl)]
    refine if_pos ?_
    have hd : (Y b).degree = W.degree - 2 := by
      have := Fintype.ofFinite W.Region
      simp only [Y, DisorientedSurface.degree, DisorientedSurface.eulerChar,
        DisorientedSurface.withDots, finsum_eq_sum_of_fintype, hW]
      simp [Pi.single_apply]
    rw [degree_cups_zero, degree_caps_zero, hd]
    omega
  have hZ : ∀ b, (ofSurface (cups fun _ => 0) ≫ ofSurface (Y b) ≫ ofSurface (caps fun _ => 0) :
      (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) =
        ofSurface (((cups fun _ => 0).comp (Y b)).comp (caps fun _ => 0)) := fun b => by
    rw [← Category.assoc, SplitSlide.ofSurface_comp (IsHomeomorphic.rfl'
        (Y := (cups fun _ => 0).comp (Y b))),
      SplitSlide.ofSurface_comp (IsHomeomorphic.rfl'
        (Y := ((cups fun _ => 0).comp (Y b)).comp (caps fun _ => 0)))]
  obtain ⟨c, hc⟩ := exists_eq_smul_id
    (ofSurface (((cups fun _ => 0).comp (Y true)).comp (caps fun _ => 0)) :
      (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _)
  have hc' := ((hZ true).trans hc)
  rw [show ofSurface (Y true) = ofSurface (Y false) from h, hZ false] at hc'
  have e : (2 : ℂ) * u true = 2 * u false := by
    rw [← hval, ← hval, gradedTwist_eq_of_eq_smul_id _ hc, gradedTwist_eq_of_eq_smul_id _ hc']
  have hu : u true = -u false := by
    simp only [u, Y, colourUnit_withDots_single _ _ W hW]
    have hz := col.2 z
    revert hz
    generalize col.1 (W.regionOf (inr (inr (z, true)))) = x
    generalize col.1 (W.regionOf (inr (inr (z, false)))) = y
    intro hz
    subst hz
    cases x <;> simp [dotUnit]
  rw [hu, Units.val_neg] at e
  exact (u false).ne_zero
      (mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination (-(1 : ℂ) / 2) * e))

omit [Finite S.Circle] [Finite T.Circle] in
/-- **Dots on either side of a seam agree up to a power of `ω`** at `ω = i`. -/
theorem exists_ofSurface_dot_sides_eq_pow_smul (col : W.Colouring) (r r' : W.Region) :
    ∃ k : ℕ, (ofSurface (W.withDots (Pi.single r 1)) :
        (of S : DisCob GaussianInt gaussianI) ⟶ of T) =
      (gaussianI : GaussianInt) ^ k • ofSurface (W.withDots (Pi.single r' 1)) := by
  have : ∀ d, Subsingleton (W.withDots d).Component := fun _ =>
    inferInstanceAs (Subsingleton W.Component)
  have : ∀ d, Nonempty (W.withDots d).Component := fun _ =>
    inferInstanceAs (Nonempty W.Component)
  refine exists_ofSurface_eq_pow_smul_of_boundary _ _ ⟨col.1, col.2⟩ ⟨col.1, col.2⟩
    (fun _ => rfl) (fun _ => rfl) rfl ?_
  have := Fintype.ofFinite W.Region
  show ∑ᶠ t, (Pi.single r 1 : W.Region → ℕ) t = ∑ᶠ t, (Pi.single r' 1 : W.Region → ℕ) t
  simp [finsum_eq_sum_of_fintype]

end DisCob

namespace DotSides

open Diagram Diagram.PD Diagram.Example

local instance : Fact (IsPlanarPairing kinkEdge) := ⟨by decide⟩

/-- The diagram of the unknot with one crossing. -/
abbrev curl : PD :=
  ⟨1, kinkEdge, kinkEdge_edge, kinkEdge_ne, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The directions out of the crossing at the darts `1` and `2`. -/
abbrev out : curl.Orientation :=
  ⟨fun d => d.2 == 1 || d.2 == 2, by decide, by decide, fun i => i.elim0⟩

/-- The state with two circles. -/
abbrev apart : curl.State := fun _ => false

/-- The state with two marks on one circle. -/
abbrev marked : curl.State := fun _ => true

/-- The crossing is disoriented at the state with two marks. -/
theorem disoriented : curl.IsDisorientedAt out marked (0 : Fin 1) := by decide +kernel

/-- The two circles have no marks. -/
instance : IsEmpty (curl.disorientedSmoothing out apart).Source :=
  ⟨fun c => (by decide +kernel : ∀ c, ¬ curl.IsDisorientedAt out apart c) c.1 c.2⟩

/-- The two circles have no marks. -/
instance : IsEmpty (curl.disorientedSmoothing out apart).Sink :=
  ⟨fun c => (by decide +kernel : ∀ c, ¬ curl.IsDisorientedAt out apart c) c.1 c.2⟩

/-- There are finitely many circles. -/
instance : Finite (curl.disorientedSmoothing out apart).Circle :=
  inferInstanceAs (Finite (curl.UnmarkedCircle out apart))

/-- The colours of the darts: the circle through the dart `1` against the other one. -/
def colour : curl.Dart ⊕ Fin curl.loops → Bool :=
  Sum.elim (fun d => decide (curl.dartCircle apart d = curl.dartCircle apart ((0 : Fin 1), 1)))
    fun _ => true

/-- The saddle onto the marks is coloured. -/
theorem isColouredBy_onto : (curl.saddleSurface out apart marked).IsColouredBy
    (endColour curl out apart colour) (endColour curl out marked colour) :=
  isColouredBy_stateSurface _ colour colour (by decide +kernel)
    (by rintro _ _ ⟨x, rfl, rfl⟩; rfl) (by decide +kernel)

/-- The saddle back is coloured. -/
theorem isColouredBy_back : (curl.saddleSurface out marked apart).IsColouredBy
    (endColour curl out marked colour) (endColour curl out apart colour) :=
  isColouredBy_stateSurface _ colour colour (by decide +kernel)
    (by rintro _ _ ⟨x, rfl, rfl⟩; rfl) (by decide +kernel)

/-- The side of the mark at the source. -/
def sideRegion (b : Bool) : (curl.saddleSurface out apart marked).Region :=
  (curl.saddleSurface out apart marked).regionOf (sidePiece
    (curl.saddleSurface out apart marked).seamOf
      (inr (curl.markEquiv out marked (⟨(0 : Fin 1), disoriented⟩, false))) b)

/-- The saddle onto the marks is connected. -/
theorem subsingleton_component_onto :
    Subsingleton (curl.saddleSurface out apart marked).Component := by
  refine subsingleton_component_stateSurface _ (fun p => match p with
    | inl x => inr x
    | inr (inl d) =>
      if d.2 = 2 then pointFlip out out apart marked p
      else if d.2 = 1 then p else inr (inl (curl.edge d))
    | inr (inr l) => l.elim0) (inr (inl ((0 : Fin 1), 1))) 4 (fun p => ?_) (by decide +kernel)
  rcases p with x | (d | l)
  · exact .inr (.inr (.rel _ _ (.inr (.inr (.inr ⟨x, rfl, rfl⟩)))))
  · dsimp only
    split_ifs
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.rel _ _ (.inl rfl)))]
  · exact l.elim0

/-- The saddle onto the marks followed by the saddle back. -/
def ontoAndBack : DisorientedSurface (curl.disorientedSmoothing out apart)
    (curl.disorientedSmoothing out apart) :=
  (curl.saddleSurface out apart marked).comp (curl.saddleSurface out marked apart)

/-- It is connected. -/
theorem subsingleton_component_ontoAndBack : Subsingleton ontoAndBack.Component :=
  have := subsingleton_component_onto
  have : Nonempty (curl.saddleSurface out apart marked).Component :=
    ⟨(curl.saddleSurface out apart marked).compOf (sideRegion true)⟩
  DisorientedSurface.subsingleton_component_comp_right _ _
    (surjective_lowerComp_stateSurface _ fun y => ⟨y, y, rfl, rfl⟩)

/-- With the two circles at both ends its degree leaves room for one dot. -/
theorem degree_ontoAndBack : ontoAndBack.degree +
    Nat.card (curl.disorientedSmoothing out apart).Circle +
      Nat.card (curl.disorientedSmoothing out apart).Circle = 2 := by
  have e := Discs.degree_comp (DisorientedCobordism.mk (curl.saddleSurface out apart marked))
    (DisorientedCobordism.mk (curl.saddleSurface out marked apart))
  change ontoAndBack.degree = _ + _ at e
  rw [e]
  change (curl.saddleSurface out apart marked).degree +
    (curl.saddleSurface out marked apart).degree + _ + _ = _
  rw [degree_saddleSurface, degree_saddleSurface]
  show -(Nat.card {c : curl.Crossing // apart c ≠ marked c} : ℤ) +
    -(Nat.card {c : curl.Crossing // marked c ≠ apart c} : ℤ) +
      (Nat.card (curl.UnmarkedCircle out apart) : ℤ) +
        (Nat.card (curl.UnmarkedCircle out apart) : ℤ) = 2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide +kernel

/-- It is coloured. -/
theorem nonempty_colouring_ontoAndBack : Nonempty ontoAndBack.Colouring :=
  (isColouredBy_onto.comp isColouredBy_back).elim fun col _ => ⟨col⟩

/-- A dot on a side of the seam of the curl, put on the whole surface. -/
theorem withDots_comp (b : Bool) :
    ((curl.saddleSurface out apart marked).withDots (Pi.single (sideRegion b) 1)).comp
      (curl.saddleSurface out marked apart) =
    ontoAndBack.withDots (Pi.single (ontoAndBack.regionOf (inr (inr
      (Quot.mk _ (inl ((curl.saddleSurface out apart marked).seamOf
        (inr (curl.markEquiv out marked (⟨(0 : Fin 1), disoriented⟩, false))))), b)))) 1) :=
  DisorientedSurface.comp_withDots_single _ _ (fun _ => rfl) _

/-- **A dot at the dart on one side of a mark of the curl is another morphism than a dot at the
dart on the other side**, over the Gaussian integers at `ω = i`. -/
theorem curl_sides_ne :
    (DisCob.ofSurface ((curl.saddleSurface out apart marked).withDots
        (Pi.single (sideRegion true) 1)) :
      (DisCob.of _ : DisCob GaussianInt gaussianI) ⟶ DisCob.of _) ≠
      DisCob.ofSurface ((curl.saddleSurface out apart marked).withDots
        (Pi.single (sideRegion false) 1)) := by
  intro h
  have := subsingleton_component_ontoAndBack
  obtain ⟨col⟩ := nonempty_colouring_ontoAndBack
  let z : ontoAndBack.Seam := Quot.mk _ (inl ((curl.saddleSurface out apart marked).seamOf
    (inr (curl.markEquiv out marked (⟨(0 : Fin 1), disoriented⟩, false)))))
  have : Nonempty ontoAndBack.Component :=
    ⟨ontoAndBack.compOf (ontoAndBack.regionOf (inr (inr (z, true))))⟩
  refine DisCob.ofSurface_dot_sides_ne ontoAndBack (fun C => ?_) degree_ontoAndBack col z ?_
  · show fiberSum _ _ C = 0
    exact finsum_eq_zero_of_forall_eq_zero fun a => by rcases a with a | a <;> exact ite_self _
  · rw [← withDots_comp, ← withDots_comp,
      ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
      ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _), h]

/-- **Dots on either side of the seam agree up to a power of `ω`** once composed with the saddle
back, over the Gaussian integers at `ω = i`. -/
theorem exists_curl_sides_eq_pow_smul :
    ∃ k : ℕ, DisCob.ofSurface ((curl.saddleSurface out apart marked).withDots
        (Pi.single (sideRegion true) 1)) ≫ DisCob.ofSurface (curl.saddleSurface out marked apart) =
      (gaussianI : GaussianInt) ^ k •
        ((DisCob.ofSurface ((curl.saddleSurface out apart marked).withDots
          (Pi.single (sideRegion false) 1)) :
            (DisCob.of _ : DisCob GaussianInt gaussianI) ⟶ DisCob.of _) ≫
          DisCob.ofSurface (curl.saddleSurface out marked apart)) := by
  have := subsingleton_component_ontoAndBack
  obtain ⟨col⟩ := nonempty_colouring_ontoAndBack
  let z : ontoAndBack.Seam := Quot.mk _ (inl ((curl.saddleSurface out apart marked).seamOf
    (inr (curl.markEquiv out marked (⟨(0 : Fin 1), disoriented⟩, false)))))
  have : Nonempty ontoAndBack.Component :=
    ⟨ontoAndBack.compOf (ontoAndBack.regionOf (inr (inr (z, true))))⟩
  rw [SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
    withDots_comp, withDots_comp]
  exact DisCob.exists_ofSurface_dot_sides_eq_pow_smul ontoAndBack col _ _

end DotSides

end ClarkMorrisonWalker

end
