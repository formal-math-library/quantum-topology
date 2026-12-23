/-
A value of closed disoriented surfaces in odd characteristic.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ClosedValue
import Canon.Lemmas.ClarkMorrisonWalker.DegreePart
import Mathlib.Algebra.Field.ZMod

/-!
# The colour sum of closed surfaces

Over the field with seventeen elements colour each component by a sign.  A region of Euler
characteristic `χ` with `d` dots weighs `3 ^ χ` if it is positive and `5 ^ χ * (-1) ^ d` if it is
negative, and the sum of the weights over all colourings, taken for degree zero alone, kills the
local relations at `ω = 1`: it is two for a torus and one for a sphere with a dot.  So morphisms
need not agree with their negatives.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedSurface.colourSum`: the sum over colourings.
* `ClarkMorrisonWalker.ColourSum.smul_ofSurface_ne_zero`: the sum detects multiples.
* `ClarkMorrisonWalker.ColourSum.id_ne_neg_id`: a smoothing whose identity is not its negative.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open Sum CategoryTheory

/-- The field with seventeen elements. -/
abbrev Seventeen : Type := ZMod 17

namespace ColourSum

/-- The weight of a disc of a colour: a square root of a half, or of minus a half. -/
def discWeight : Bool → Seventeenˣ
  | true => ⟨3, 6, by decide, by decide⟩
  | false => ⟨5, 7, by decide, by decide⟩

/-- The weight of a dot of a colour. -/
def dotWeight (c : Bool) : Seventeenˣ := if c then 1 else -1

/-- The weight of a region of a colour with an Euler characteristic and dots. -/
def regionWeight (c : Bool) (χ : ℤ) (d : ℕ) : Seventeenˣ := discWeight c ^ χ * dotWeight c ^ d

theorem regionWeight_add (c : Bool) (χ χ' : ℤ) (d d' : ℕ) :
    regionWeight c (χ + χ') (d + d') = regionWeight c χ d * regionWeight c χ' d' := by
  rw [regionWeight, regionWeight, regionWeight, zpow_add, pow_add, mul_mul_mul_comm]

theorem regionWeight_zero (c : Bool) : regionWeight c 0 0 = 1 := by simp [regionWeight]

theorem regionWeight_sum {α : Type} (s : Finset α) (c : Bool) (χ : α → ℤ) (d : α → ℕ) :
    regionWeight c (∑ a ∈ s, χ a) (∑ a ∈ s, d a) = ∏ a ∈ s, regionWeight c (χ a) (d a) := by
  induction s using Finset.induction_on with
  | empty => simp [regionWeight]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, regionWeight_add, ih]

/-- A product of weights over fibres. -/
theorem prod_regionWeight_fiberSum {α β : Type} [Fintype α] [Fintype β] (φ : α → β)
    (col : β → Bool) (χ : α → ℤ) (d : α → ℕ) :
    ∏ b, regionWeight (col b) (fiberSum χ φ b) (fiberSum d φ b) =
      ∏ a, regionWeight (col (φ a)) (χ a) (d a) := by
  calc
    _ = ∏ b, ∏ a, if φ a = b then regionWeight (col b) (χ a) (d a) else 1 := by
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [fiberSum, fiberSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
        regionWeight_sum]
      exact Finset.prod_congr rfl fun a _ => by
        by_cases h : φ a = b <;> simp [h, regionWeight_zero]
    _ = _ := by
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun a _ => by simp

end ColourSum

namespace DisorientedSurface

open ColourSum

variable {S T U : DisorientedSmoothing}

/-- The weight of colours of all regions. -/
def colourWeight (Y : DisorientedSurface S T) (col : Y.Region → Bool) : Seventeenˣ :=
  ∏ᶠ r, regionWeight (col r) (Y.euler r) (Y.dots r)

/-- The sum over colours of components of the weights of all regions. -/
def colourSum (Y : DisorientedSurface S T) : Seventeen :=
  ∑ᶠ s : Y.Component → Bool, (Y.colourWeight (s ∘ Y.compOf) : Seventeen)

/-- The sum taken in degree zero alone. -/
def gradedSum (Y : DisorientedSurface S T) : Seventeen :=
  if Y.degree = 0 then Y.colourSum else 0

/-- Homeomorphic surfaces have one sum. -/
theorem IsHomeomorphic.colourSum_eq {Y Z : DisorientedSurface S T} (h : Y.IsHomeomorphic Z) :
    Y.colourSum = Z.colourSum := by
  obtain ⟨eZ, eR, -, hp, he, hd⟩ := h
  let e : Y.Component ≃ Z.Component := Quot.congr eR fun r r' => by
    constructor
    · rintro ⟨z, rfl, rfl⟩
      exact ⟨eZ z, hp _, hp _⟩
    · rintro ⟨z, hr, hr'⟩
      refine ⟨eZ.symm z, eR.injective ?_, eR.injective ?_⟩
      · rw [hr, hp]; simp
      · rw [hr', hp]; simp
  unfold colourSum colourWeight
  refine finsum_eq_of_bijective (e.arrowCongr (Equiv.refl _)) (Equiv.bijective _) fun s => ?_
  refine congrArg Units.val (finprod_eq_of_bijective eR eR.bijective fun r => ?_)
  rw [he, hd]
  exact congrArg (regionWeight · _ _) (congrArg s (e.symm_apply_apply (Y.compOf r))).symm

/-- Homeomorphic surfaces have one sum in degree zero. -/
theorem IsHomeomorphic.gradedSum_eq {Y Z : DisorientedSurface S T} (h : Y.IsHomeomorphic Z) :
    Y.gradedSum = Z.gradedSum := by
  rw [gradedSum, gradedSum, h.degree_eq, h.colourSum_eq]

/-- The weight of a colouring of glued regions. -/
theorem colourWeight_comp (f : DisorientedSurface S T) (g : DisorientedSurface T U)
    (col : (f.comp g).Region → Bool) :
    (f.comp g).colourWeight col =
      f.colourWeight (fun r => col (Quot.mk _ (inl r))) *
        g.colourWeight (fun r => col (Quot.mk _ (inr r))) *
          (∏ᶠ x, regionWeight (col (f.middleRegion g x)) 1 0)⁻¹ := by
  have := Fintype.ofFinite f.Region
  have := Fintype.ofFinite g.Region
  have := Fintype.ofFinite (T.Source × Bool)
  let _ : Fintype (Quot (f.RegionJoined g)) := Fintype.ofFinite _
  let _ : Fintype (f.comp g).Region := inferInstanceAs (Fintype (Quot (f.RegionJoined g)))
  unfold colourWeight
  simp only [finprod_eq_prod_of_fintype]
  rw [eq_mul_inv_iff_mul_eq]
  have hsum := Fintype.prod_sum_type (fun r : f.Region ⊕ g.Region => regionWeight
    (col (Quot.mk _ r)) (Sum.elim f.euler g.euler r) (Sum.elim f.dots g.dots r))
  refine Eq.trans ?_ hsum
  refine Eq.trans ?_ (prod_regionWeight_fiberSum (Quot.mk (f.RegionJoined g)) col
    (Sum.elim f.euler g.euler) (Sum.elim f.dots g.dots))
  refine (congrArg (_ * ·) (prod_regionWeight_fiberSum (f.middleRegion g) col (fun _ => (1 : ℤ))
    (fun _ => 0)).symm).trans ?_
  show (∏ C : Quot (f.RegionJoined g), _) * _ = _
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun C _ => ?_
  rw [← regionWeight_add]
  show regionWeight _ (f.glueEuler g C + _) (fiberSum _ _ C + fiberSum (fun _ => 0) _ C) = _
  rw [glueEuler, sub_add_cancel, fiberSum_zero, add_zero]

/-- The sum of a connected surface. -/
theorem colourSum_connected (Y : DisorientedSurface S T) [Subsingleton Y.Component]
    [Nonempty Y.Component] :
    Y.colourSum = ∑ c : Bool, (regionWeight c (∑ᶠ r, Y.euler r) (∑ᶠ r, Y.dots r) : Seventeen) := by
  have := Fintype.ofFinite Y.Component
  have := Fintype.ofFinite Y.Region
  let k : Y.Component := Classical.arbitrary _
  unfold colourSum colourWeight
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  refine (Fintype.sum_equiv ⟨fun c _ => c, fun s => s k, fun _ => rfl,
    fun s => funext fun c => congrArg s (Subsingleton.elim _ _)⟩ _ _ fun c => ?_).symm
  rw [regionWeight_sum]
  rfl

section plug

variable {M : DisorientedSmoothing}
  (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion M))
  (b : DisorientedSurface U DisorientedSmoothing.empty)
  (P : DisorientedSurface M DisorientedSmoothing.empty)

/-- The component outside of a region of the product beside a picture. -/
def productOutside : (product U).Region → a.Outside b :=
  Sum.elim (fun c => Quot.mk _ (inr (b.lowerPoint (inl c))))
    fun x => Quot.mk _ (inr (b.lowerPoint (inr (inl x.1))))

/-- The weight of colours outside a picture. -/
def outsideWeight (o : a.Outside b → Bool) : Seventeenˣ :=
  a.colourWeight (fun r => o (Quot.mk _ (inl (a.compOf r)))) *
      ((product U).colourWeight (o ∘ a.productOutside b) *
          b.colourWeight (fun r => o (Quot.mk _ (inr (b.compOf r)))) *
        (∏ᶠ x : U.Source × Bool, regionWeight (o (a.productOutside b (inr x))) 1 0)⁻¹) *
    (∏ᶠ x : (U.disjointUnion M).Source × Bool, regionWeight
      (o (Quot.mk _ (inl (a.compOf
        (a.regionOf (sidePiece a.seamOf (inr (inl x.1)) x.2)))))) 1 0)⁻¹

/-- The sum over the colourings of a picture that agree with given colours of its boundary. -/
def pictureSum (β : M.Point → Bool) : Seventeen :=
  ∑ᶠ p : P.Component → Bool,
    if ∀ e, β e = p (P.lowerPoint e) then (P.colourWeight (p ∘ P.compOf) : Seventeen) else 0

/-- **The sum of a plugged surface**, split into the outside and the picture. -/
theorem colourSum_plug [Fintype (a.Outside b → Bool)] :
    (a.plug b P).colourSum = ∑ o : a.Outside b → Bool,
      (a.outsideWeight b o : Seventeen) * P.pictureSum (fun e => o (a.outsideAt b e)) := by
  have := Fintype.ofFinite P.Component
  have := Fintype.ofFinite (a.plug b P).Component
  have := Fintype.ofFinite (U.Source × Bool)
  have := Fintype.ofFinite ((U.disjointUnion M).Source × Bool)
  have := Fintype.ofFinite P.Region
  have := Fintype.ofFinite (product U).Region
  have := Fintype.ofFinite (insertPicture U P).Region
  let e : {q : (a.Outside b → Bool) × (P.Component → Bool) //
      ∀ x, q.1 (a.outsideAt b x) = q.2 (P.lowerPoint x)} ≃ ((a.plug b P).Component → Bool) :=
    { toFun := fun q => Quot.lift (Sum.elim q.1.1 q.1.2)
        (by rintro _ _ ⟨x, rfl, rfl⟩; exact q.2 x) ∘ a.plugEquiv b P
      invFun := fun s => ⟨(fun k => s ((a.plugEquiv b P).symm (Quot.mk _ (inl k))),
          fun k => s ((a.plugEquiv b P).symm (Quot.mk _ (inr k)))), fun x =>
        congrArg (s ∘ (a.plugEquiv b P).symm) (Quot.sound ⟨x, rfl, rfl⟩)⟩
      left_inv := fun q => by
        refine Subtype.ext (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) <;>
          simp
      right_inv := fun s => funext fun c => by
        obtain ⟨c, rfl⟩ := (a.plugEquiv b P).symm.surjective c
        induction c using Quot.ind with
        | mk c => rcases c with c | c <;> simp }
  have hw : ∀ q, ((a.plug b P).colourWeight (e q ∘ (a.plug b P).compOf) : Seventeenˣ) =
      a.outsideWeight b q.1.1 * P.colourWeight (q.1.2 ∘ P.compOf) := by
    intro q
    refine (colourWeight_comp a ((insertPicture U P).comp b) _).trans ?_
    refine (congrArg (fun w => _ * w * _) (colourWeight_comp (insertPicture U P) b _)).trans ?_
    have hins : ∀ col : (insertPicture U P).Region → Bool, (insertPicture U P).colourWeight col =
        (product U).colourWeight (col ∘ inl) * P.colourWeight (col ∘ inr) := fun col => by
      let _ : Fintype (insertPicture U P).Region :=
        inferInstanceAs (Fintype ((product U).Region ⊕ P.Region))
      unfold colourWeight
      simp only [finprod_eq_prod_of_fintype]
      exact Fintype.prod_sum_type (fun r : (product U).Region ⊕ P.Region =>
          regionWeight (col r) ((insertPicture U P).euler r) ((insertPicture U P).dots r))
    refine (congrArg (fun w => _ * (w * _ * _) * _) (hins _)).trans ?_
    have mul_rearrange : ∀ X A B C D E : Seventeenˣ,
        X * ((A * B) * C * D) * E = X * (A * C * D) * E * B := fun X A B C D E => by
      ac_rfl
    refine (mul_rearrange _ _ _ _ _ _).trans ?_
    have hprod : ∀ r, e q ((a.plug b P).compOf
        (Quot.mk _ (inr (Quot.mk _ (inl (inl r)))))) = q.1.1 (a.productOutside b r) := by
      rintro (c | x) <;> rfl
    have hmid : ∀ x : U.Source × Bool, e q ((a.plug b P).compOf (Quot.mk _ (inr
        ((insertPicture U P).middleRegion b x)))) = q.1.1 (a.productOutside b (inr x)) :=
      fun x => hprod (inr x)
    unfold outsideWeight
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (congrArg (product U).colourWeight (funext hprod)) rfl)
      (congrArg (·⁻¹) (finprod_congr fun x => congrArg (regionWeight · 1 0) (hmid x))))) rfl) rfl
  unfold colourSum pictureSum
  simp only [finsum_eq_sum_of_fintype]
  refine (Fintype.sum_equiv e _ _ fun _ => rfl).symm.trans ?_
  simp only [hw, Units.val_mul, Finset.mul_sum, mul_ite, mul_zero]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun q => by simp)
    (fun q : (a.Outside b → Bool) × (P.Component → Bool) => (a.outsideWeight b q.1 : Seventeen) *
      (P.colourWeight (q.2 ∘ P.compOf) : Seventeen))).symm

/-- The degree of a plugged surface. -/
theorem degree_plug : (a.plug b P).degree = a.degree + b.degree + P.degree := by
  have h₁ := Discs.degree_comp (DisorientedCobordism.mk a)
    (DisorientedCobordism.mk ((insertPicture U P).comp b))
  have h₂ := Discs.degree_comp (DisorientedCobordism.mk (insertPicture U P))
    (DisorientedCobordism.mk b)
  change (a.comp ((insertPicture U P).comp b)).degree =
    a.degree + ((insertPicture U P).comp b).degree at h₁
  change ((insertPicture U P).comp b).degree = (insertPicture U P).degree + b.degree at h₂
  rw [plug, h₁, h₂, degree_insertPicture]
  ring

end plug

section closed

variable (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)

/-- The curves of a region of a closed surface are its sides of seams. -/
theorem natCard_boundaryCurve_closed (r : Y.Region) :
    Nat.card (Y.BoundaryCurve r) =
      Nat.card {x : Y.Seam × Bool // Y.regionOf (inr (inr x)) = r} := by
  refine Nat.card_congr
    { toFun := Quot.lift (fun p => match p with
        | ⟨inl c, _⟩ => c.elim
        | ⟨inr (inl c), _⟩ => c.elim
        | ⟨inr (inr x), hx⟩ => ⟨x, hx⟩) (by
          rintro _ _ (⟨x, -, -⟩ | ⟨x, -, -⟩) <;> exact x.1.elim)
      invFun := fun x => Quot.mk _ ⟨inr (inr x.1), x.2⟩
      left_inv := fun c => by
        induction c using Quot.ind with
        | mk p =>
          rcases p with ⟨c | c | x, hx⟩
          exacts [c.elim, c.elim, rfl]
      right_inv := fun _ => rfl }

/-- The Euler characteristic of a component of a closed surface is even and at most two. -/
theorem exists_euler_component (k : Y.Component) :
    ∃ g : ℕ, fiberSum Y.euler Y.compOf k = 2 - 2 * (g : ℤ) := by
  have := Fintype.ofFinite Y.Region
  have := Fintype.ofFinite Y.Seam
  have := Fintype.ofFinite Y.Component
  choose genus hgenus using Y.exists_genus
  let α := {r : Y.Region // Y.compOf r = k}
  let η := {z : Y.Seam // Y.seamComp z = k}
  let side : η → Bool → α := fun z i =>
    ⟨Y.regionOf (inr (inr (z.1, i))), (Y.compOf_side z.1 i).trans z.2⟩
  let f : (α → ZMod 2) →ₗ[ZMod 2] η → ZMod 2 :=
    LinearMap.pi fun z => sumAt (side z true) (side z false)
  have hrank : Fintype.card α ≤ Fintype.card η + 1 := by
    refine (card_le_finrank_range_add f (fun _ => ()) fun x hx => ?_).trans ?_
    · let X : Y.Region → ZMod 2 := fun r => if h : Y.compOf r = k then x ⟨r, h⟩ else 0
      let L : Y.Component → ZMod 2 := Quot.lift X (by
        rintro _ _ ⟨z, rfl, rfl⟩
        by_cases hz : Y.seamComp z = k
        · have h₀ := congrFun hx ⟨z, hz⟩
          simp only [X, dif_pos ((Y.compOf_side z true).trans hz),
            dif_pos ((Y.compOf_side z false).trans hz)]
          exact CharTwo.add_eq_zero.1 h₀
        · simp only [X, dif_neg (fun h => hz ((Y.compOf_side z true).symm.trans h)),
            dif_neg (fun h => hz ((Y.compOf_side z false).symm.trans h))])
      refine ⟨fun _ => L k, fun r => ?_⟩
      refine Eq.trans ?_ (congrArg L r.2)
      show x r = X r.1
      exact (dif_pos (c := Y.compOf r.1 = k) r.2 (t := fun h => x ⟨r.1, h⟩) (e := fun _ => 0)).symm
    · refine Nat.add_le_add_right ((Submodule.finrank_le _).trans ?_) 1
      simp [η]
  have hsides : ∑ r : α, Nat.card (Y.BoundaryCurve r.1) = 2 * Fintype.card η := by
    calc
      _ = ∑ r : α, Fintype.card {x : Y.Seam × Bool // Y.regionOf (inr (inr x)) = r.1} :=
        Finset.sum_congr rfl fun r _ => by
          rw [natCard_boundaryCurve_closed, Nat.card_eq_fintype_card]
      _ = Fintype.card (η × Bool) := by
        rw [← Fintype.card_sigma]
        refine Fintype.card_congr
          { toFun := fun x => (⟨x.2.1.1, (Y.compOf_side _ x.2.1.2).symm.trans
              ((congrArg Y.compOf x.2.2).trans x.1.2)⟩, x.2.1.2)
            invFun := fun x => ⟨side x.1 x.2, ⟨(x.1.1, x.2), rfl⟩⟩
            left_inv := ?_
            right_inv := fun _ => rfl }
        rintro ⟨⟨r, hr⟩, ⟨x, hx⟩⟩
        dsimp only at hx
        subst hx
        rfl
      _ = _ := by rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
  refine ⟨(∑ r : α, genus r.1) + (Fintype.card η + 1 - Fintype.card α), ?_⟩
  have h : fiberSum Y.euler Y.compOf k = ∑ r : α, Y.euler r.1 := by
    rw [fiberSum, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun r => by simp) _
  rw [h, Finset.sum_congr rfl fun r _ => hgenus r.1, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Finset.mul_sum, ← Nat.cast_sum,
    ← Nat.cast_sum]
  erw [hsides]
  push_cast [Nat.cast_sub hrank]
  simp only [nsmul_eq_mul]
  ring

/-- **A closed surface of positive degree has sum zero.** -/
theorem colourSum_eq_zero_of_degree_pos (h : 0 < Y.degree) : Y.colourSum = 0 := by
  have := Fintype.ofFinite Y.Component
  have := Fintype.ofFinite Y.Region
  obtain ⟨k, hk⟩ : ∃ k, 0 < fiberSum Y.euler Y.compOf k - 2 * (Y.dotsOn k : ℤ) := by
    by_contra hne
    push Not at hne
    have := Finset.sum_nonpos (s := Finset.univ) fun k _ => hne k
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum] at this
    rw [dotsOn, ← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype, finsum_fiberSum,
      finsum_fiberSum] at this
    rw [degree, eulerChar, natCard_entry,
      show Nat.card DisorientedSmoothing.empty.Sink = 0 from Nat.card_of_isEmpty (α := PEmpty),
      show Nat.card DisorientedSmoothing.empty.Source = 0 from Nat.card_of_isEmpty (α := PEmpty),
      ← Nat.cast_finsum] at h
    · push_cast at h this
      omega
  obtain ⟨g, hg⟩ := Y.exists_euler_component k
  have he : fiberSum Y.euler Y.compOf k = 2 := by omega
  have hd : Y.dotsOn k = 0 := by omega
  unfold colourSum colourWeight
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Function.comp_apply]
  refine (Finset.sum_congr rfl fun s _ => congrArg Units.val
    (prod_regionWeight_fiberSum Y.compOf s Y.euler Y.dots).symm).trans ?_
  simp only [Units.coe_prod]
  rw [← Fintype.prod_sum fun c (j : Bool) =>
    (regionWeight j (fiberSum Y.euler Y.compOf c) (fiberSum Y.dots Y.compOf c) : Seventeen)]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  rw [he, show fiberSum Y.dots Y.compOf k = 0 from hd, Fintype.sum_bool]
  decide

end closed

end DisorientedSurface

namespace ColourSum

open DisorientedSurface LocalPicture

/-- The sum over a connected picture: one colour throughout. -/
theorem pictureSum_connected {M : DisorientedSmoothing}
    (P : DisorientedSurface M DisorientedSmoothing.empty) [Subsingleton P.Component]
    [Nonempty P.Component] (β : M.Point → Bool) :
    P.pictureSum β = ∑ c : Bool, if ∀ e, β e = c then
      (regionWeight c (∑ᶠ r, P.euler r) (∑ᶠ r, P.dots r) : Seventeen) else 0 := by
  have := Fintype.ofFinite P.Component
  have := Fintype.ofFinite P.Region
  let k : P.Component := Classical.arbitrary _
  unfold pictureSum colourWeight
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  refine (Fintype.sum_equiv ⟨fun c _ => c, fun s => s k, fun _ => rfl,
    fun s => funext fun c => congrArg s (Subsingleton.elim _ _)⟩ _ _ fun c => ?_).symm
  refine if_congr Iff.rfl ?_ rfl
  rw [regionWeight_sum]
  rfl

/-- The sum over discs: the weights of the given colours. -/
theorem pictureSum_discs (C : Type) [Fintype C] (d : C → ℕ)
    (β : (DisorientedSmoothing.ofCircles C).Point → Bool) :
    ((discs C).withDots d).pictureSum β =
      ((∏ c : C, regionWeight (β (inl c)) 1 (d c) : Seventeenˣ) : Seventeen) := by
  let e := ClosedValue.discsComponent C d
  unfold pictureSum
  refine (finsum_eq_single _ (fun k => β (inl (e k))) fun p hp => ?_).trans ?_
  · refine if_neg fun h => hp (funext fun k => ?_)
    induction k using Quot.ind with
    | mk c => exact (h (inl c)).symm
  · refine (if_pos ?_).trans (congrArg Units.val (finprod_eq_prod_of_fintype (α := C) _))
    rintro (c | m)
    · rfl
    · exact m.elim PEmpty.elim PEmpty.elim

/-- Connected pictures with one total Euler characteristic and number of dots have one sum. -/
theorem pictureSum_congr {M : DisorientedSmoothing}
    (P Q : DisorientedSurface M DisorientedSmoothing.empty) [Subsingleton P.Component]
    [Subsingleton Q.Component] [Nonempty P.Component] [Nonempty Q.Component]
    (he : ∑ᶠ r, P.euler r = ∑ᶠ r, Q.euler r) (hd : ∑ᶠ r, P.dots r = ∑ᶠ r, Q.dots r)
    (β : M.Point → Bool) : P.pictureSum β = Q.pictureSum β := by
  rw [pictureSum_connected, pictureSum_connected, he, hd]

/-- A closed surface with a disc with two dots plugged in has sum zero in degree zero. -/
theorem gradedSum_plug_twoDots {U : DisorientedSmoothing}
    (a : DisorientedSurface DisorientedSmoothing.empty
      (U.disjointUnion (DisorientedSmoothing.ofCircles Unit)))
    (b : DisorientedSurface U DisorientedSmoothing.empty) :
    (a.plug b (disc.withDots fun _ => 2)).gradedSum = 0 := by
  unfold gradedSum
  split_ifs with h
  · have hdeg : ∀ d : ℕ, (disc.withDots fun _ => d).degree = 1 - 2 * (d : ℤ) := fun d => by
      simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, disc, discs,
        DisorientedSmoothing.ofCircles, DisorientedSmoothing.empty, DisorientedSurface.withDots,
        finsum_eq_sum_of_fintype]
    rw [degree_plug, hdeg] at h
    have hpos : 0 < (a.plug b (disc.withDots fun _ => 0)).degree := by
      rw [degree_plug, hdeg]
      push_cast at h ⊢
      omega
    refine Eq.trans ?_ (colourSum_eq_zero_of_degree_pos _ hpos)
    let _ : Fintype (a.Outside b → Bool) := Fintype.ofFinite _
    rw [colourSum_plug, colourSum_plug]
    refine Finset.sum_congr rfl fun o _ => congrArg (_ * ·) ?_
    erw [pictureSum_discs Unit (fun _ => 2), pictureSum_discs Unit (fun _ => 0)]
    simp [regionWeight, dotWeight]
  · rfl

/-- The sums of the pictures of a local relation add up to zero, but for two dots in one disc. -/
theorem linearCombination_pictureSum {r : LocalCombination Seventeen}
    (hr : r ∈ localRelations Seventeen 1) :
    (∀ β : r.1.Point → Bool,
      Finsupp.linearCombination Seventeen (fun P => P.pictureSum β) r.2 = 0) ∨
      r = ⟨DisorientedSmoothing.ofCircles Unit, Finsupp.single (disc.withDots fun _ => 2) 1⟩ := by
  have sdc : ∀ (inward : Bool) (d : Bool → ℕ),
      Subsingleton ((seamDisc inward).withDots d).Component := fun inward d => by
    refine ⟨fun p q => Quot.inductionOn p fun x => Quot.inductionOn q fun y => ?_⟩
    have e : Quot.mk ((seamDisc inward).withDots d).Adjacent (true == inward) =
        Quot.mk _ (false == inward) := Quot.sound ⟨(), rfl, rfl⟩
    cases inward <;> cases x <;> cases y <;> first | rfl | exact e | exact e.symm
  have ne : ∀ (i : Bool) (d : Bool → ℕ),
      Nonempty ((seamDisc i).withDots d).Component := fun i d => ⟨Quot.mk _ true⟩
  have hd1 : Subsingleton disc.Component :=
    @ClosedValue.subsingleton_component _ _ disc (inferInstanceAs (Subsingleton Unit))
  have hd2 : Nonempty disc.Component := ⟨Quot.mk _ ()⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inl => exact .inr rfl
  all_goals refine .inl fun β => ?_
  all_goals simp only [map_sub, Finsupp.linearCombination_single, one_smul, inv_one, Units.val_one,
    one_pow]
  · have : Subsingleton sphere.Component :=
      @ClosedValue.subsingleton_component _ _ sphere (inferInstanceAs (Subsingleton Unit))
    have : Nonempty sphere.Component := ⟨Quot.mk _ ()⟩
    rw [pictureSum_connected]
    have hβ : ∀ c : Bool, ∀ e, β e = c := fun c e => e.elim PEmpty.elim
      (Sum.elim PEmpty.elim PEmpty.elim)
    simp only [Fintype.sum_bool, if_pos (hβ _), sphere, finsum_eq_sum_of_fintype,
      Fintype.univ_unit, Finset.sum_singleton]
    decide
  · let P := sphere.withDots fun _ => 1
    have : Subsingleton P.Component :=
      @ClosedValue.subsingleton_component _ _ P (inferInstanceAs (Subsingleton Unit))
    have : Nonempty P.Component := ⟨Quot.mk _ ()⟩
    rw [pictureSum_connected P, sub_eq_zero]
    have hQ : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Component :=
      ⟨fun c => Quot.inductionOn c fun r => r.elim PEmpty.elim fun x => x.1.elim⟩
    have := Fintype.ofFinite (DisorientedSurface.product DisorientedSmoothing.empty).Component
    have : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Region :=
      ⟨fun r => r.elim PEmpty.elim fun x => x.1.elim⟩
    have hβ : ∀ c : Bool, ∀ e, β e = c := fun c e => e.elim PEmpty.elim
      (Sum.elim PEmpty.elim PEmpty.elim)
    simp only [pictureSum, colourWeight, Fintype.sum_bool, if_pos (hβ _), P, sphere,
      DisorientedSurface.withDots, finsum_eq_sum_of_fintype, Fintype.univ_unit,
      Finset.sum_singleton]
    rw [Fintype.sum_unique, if_pos fun e => hβ _ e, finprod_of_isEmpty]
    decide
  · let _ : Fintype Bool := inferInstance
    have : Subsingleton tube.Component :=
      @ClosedValue.subsingleton_component _ _ tube (inferInstanceAs (Subsingleton Unit))
    have : Nonempty tube.Component := ⟨Quot.mk _ ()⟩
    simp only [discPair]
    rw [pictureSum_connected tube, pictureSum_discs, pictureSum_discs]
    have hall : ∀ c, (∀ e, β e = c) ↔ β (inl true) = c ∧ β (inl false) = c := fun c => by
      refine ⟨fun h => ⟨h _, h _⟩, fun h e => ?_⟩
      rcases e with (_ | _) | m
      exacts [h.2, h.1, m.elim PEmpty.elim PEmpty.elim]
    simp only [hall, Fintype.sum_bool, Fintype.prod_bool, tube, finsum_eq_sum_of_fintype,
      Fintype.univ_unit, Finset.sum_singleton]
    generalize β (inl true) = x
    generalize β (inl false) = y
    cases x <;> cases y <;> decide
  · exact sub_eq_zero.2 (@pictureSum_congr _ ((seamDisc true).withDots fun _ => 0) disc
      (sdc true fun _ => 0) hd1 (ne true fun _ => 0) hd2
      (by simp [seamDisc, disc, discs, DisorientedSurface.withDots, finsum_eq_sum_of_fintype])
      (by simp [seamDisc, disc, discs, DisorientedSurface.withDots, finsum_eq_sum_of_fintype]) β)
  · exact sub_eq_zero.2 (@pictureSum_congr _ ((seamDisc false).withDots fun _ => 0) disc
      (sdc false fun _ => 0) hd1 (ne false fun _ => 0) hd2
      (by simp [seamDisc, disc, discs, DisorientedSurface.withDots, finsum_eq_sum_of_fintype])
      (by simp [seamDisc, disc, discs, DisorientedSurface.withDots, finsum_eq_sum_of_fintype]) β)
  · have hf : ∀ z, Quot.mk facingSeams.Adjacent none = Quot.mk _ (some z) :=
      fun z => Quot.sound ⟨z, rfl, rfl⟩
    have ht : ∀ z, Quot.mk turnedSeams.Adjacent none = Quot.mk _ (some z) :=
      fun z => (Quot.sound ⟨z, rfl, rfl⟩).symm
    have : Subsingleton facingSeams.Component :=
      ⟨fun p q => Quot.inductionOn p fun x => Quot.inductionOn q fun y => by
        cases x <;> cases y <;>
          first | rfl | exact hf _ | exact (hf _).symm | exact (hf _).symm.trans (hf _)⟩
    have : Subsingleton turnedSeams.Component :=
      ⟨fun p q => Quot.inductionOn p fun x => Quot.inductionOn q fun y => by
        cases x <;> cases y <;>
          first | rfl | exact ht _ | exact (ht _).symm | exact (ht _).symm.trans (ht _)⟩
    have : Nonempty facingSeams.Component := ⟨Quot.mk _ none⟩
    have : Nonempty turnedSeams.Component := ⟨Quot.mk _ none⟩
    exact sub_eq_zero.2 (pictureSum_congr facingSeams turnedSeams rfl rfl β)
  · refine sub_eq_zero.2 (@pictureSum_congr _ ((seamDisc true).withDots fun r : Bool => if r then 1 else 0)
      ((seamDisc true).withDots fun r : Bool => if r then 0 else 1) (sdc _ _) (sdc _ _) (ne _ _) (ne _ _)
      rfl ?_ β)
    show ∑ᶠ r : Bool, _ = ∑ᶠ r : Bool, _
    simp [finsum_eq_sum_of_fintype, DisorientedSurface.withDots]
  · refine sub_eq_zero.2 (@pictureSum_congr _ ((seamDisc false).withDots fun r : Bool => if r then 0 else 1)
      ((seamDisc false).withDots fun r : Bool => if r then 1 else 0) (sdc _ _) (sdc _ _) (ne _ _) (ne _ _)
      rfl ?_ β)
    show ∑ᶠ r : Bool, _ = ∑ᶠ r : Bool, _
    simp [finsum_eq_sum_of_fintype, DisorientedSurface.withDots]

/-- The sums in degree zero of the pictures of a local relation, plugged anywhere, add up to
zero. -/
theorem linearCombination_gradedSum {r : LocalCombination Seventeen}
    (hr : r ∈ localRelations Seventeen 1) {U : DisorientedSmoothing}
    (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion r.1))
    (b : DisorientedSurface U DisorientedSmoothing.empty) :
    Finsupp.linearCombination Seventeen (fun P => (a.plug b P).gradedSum) r.2 = 0 := by
  rcases linearCombination_pictureSum hr with hp | rfl
  · obtain ⟨n, hn⟩ := exists_degree_localRelations hr
    let _ : Fintype (a.Outside b → Bool) := Fintype.ofFinite _
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    by_cases h : a.degree + b.degree + n = 0
    · have key : ∀ P ∈ r.2.support, r.2 P • (a.plug b P).gradedSum =
          ∑ o : a.Outside b → Bool, (a.outsideWeight b o : Seventeen) *
            (r.2 P • P.pictureSum fun e => o (a.outsideAt b e)) := fun P hP => by
        rw [gradedSum, if_pos (by rw [degree_plug, hn P hP, h]), colourSum_plug, Finset.smul_sum]
        exact Finset.sum_congr rfl fun o _ => (mul_smul_comm _ _ _).symm
      rw [Finset.sum_congr rfl key, Finset.sum_comm]
      refine Finset.sum_eq_zero fun o _ => ?_
      rw [← Finset.mul_sum]
      refine mul_eq_zero_of_right _ ?_
      exact (Finsupp.linearCombination_apply _ _).symm.trans (hp _)
    · exact Finset.sum_eq_zero fun P hP => by
        rw [gradedSum, if_neg (by rw [degree_plug, hn P hP]; exact h), smul_zero]
  · rw [Finsupp.linearCombination_single, one_smul]
    exact gradedSum_plug_twoDots a b

/-- The sum of a combination of closed cobordisms. -/
def combinationSum :
    (Free.of Seventeen DisorientedSmoothing.empty ⟶ Free.of Seventeen DisorientedSmoothing.empty)
      →ₗ[Seventeen] Seventeen :=
  Finsupp.linearCombination Seventeen
    (Quotient.lift (fun Y => Y.gradedSum) fun _ _ h => h.gradedSum_eq)

/-- The sum vanishes on what vanishes modulo the relations. -/
theorem combinationSum_eq_zero
    {z : Free.of Seventeen DisorientedSmoothing.empty ⟶ Free.of Seventeen DisorientedSmoothing.empty}
    (hz : z ∈ relationSpan (localRelations Seventeen 1) _ _) : combinationSum z = 0 := by
  induction hz using Submodule.span_induction with
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]
  | mem z hz =>
    obtain ⟨⟨M, q⟩, hr, U, f, g, rfl⟩ := hz
    induction f using Finsupp.induction_linear with
    | zero => rw [Limits.zero_comp, map_zero]
    | add f f' hf hf' => rw [Preadditive.add_comp, map_add, hf, hf', add_zero]
    | single A c =>
      induction g using Finsupp.induction_linear with
      | zero => rw [Limits.comp_zero, Limits.comp_zero, map_zero]
      | add g g' hg hg' => rw [Preadditive.comp_add, Preadditive.comp_add, map_add, hg, hg',
          add_zero]
      | single B d =>
        induction A using Quotient.ind with | _ A => ?_
        induction B using Quotient.ind with | _ B => ?_
        have key := linearCombination_gradedSum hr A B
        refine Eq.trans ?_ ((congrArg ((c * d) • ·) key).trans (smul_zero _))
        clear key hr
        show combinationSum (_ ≫ glueRelation U ⟨M, q⟩ ≫ _) = (c * d) • _
        unfold glueRelation
        induction q using Finsupp.induction_linear with
        | zero => simp
        | add q q' hq hq' =>
          rw [Finsupp.mapDomain_add]
          erw [Preadditive.add_comp, Preadditive.comp_add]
          rw [map_add, hq, hq', map_add, smul_add]
        | single P e =>
          rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single]
          refine (congrArg combinationSum (ClosedValue.single_comp_single₃ _ _ _ c e d)).trans ?_
          refine (Finsupp.linearCombination_single _ _ _).trans ?_
          rw [mul_comm e d, ← mul_assoc c, mul_smul]
          rfl

/-- **The sum detects multiples of closed surfaces.** -/
theorem smul_ofSurface_ne_zero
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) (c : Seventeen)
    (h : c * Y.gradedSum ≠ 0) :
    c • (DisCob.ofSurface Y :
      (DisCob.of _ : DisCob Seventeen 1) ⟶ DisCob.of _) ≠ 0 := by
  intro hY
  let s : Free.of Seventeen DisorientedSmoothing.empty ⟶
      Free.of Seventeen DisorientedSmoothing.empty :=
    Finsupp.single (DisorientedCobordism.mk Y) c
  have hs : (DisCob.classFunctor Seventeen 1).map s = (DisCob.classFunctor Seventeen 1).map 0 :=
    (DisCob.map_single _ c).trans (hY.trans ((DisCob.classFunctor Seventeen 1).map_zero _ _).symm)
  have h₀ : combinationSum (s - 0) = 0 := combinationSum_eq_zero
    ((CategoryTheory.Quotient.functor_map_eq_iff (relationRel (1 : Seventeenˣ)) s 0).1 hs)
  rw [sub_zero] at h₀
  exact h ((Finsupp.linearCombination_single _ _ _).symm.trans h₀)

section annulus

variable (S : DisorientedSmoothing) [IsEmpty S.Circle] (κ : S.Sink ≃ S.Source)
  (hside : ∀ x, (S.interval x).2 = x.2)
  (hround : ∀ s s' b, s = s' ∨ κ (S.interval (s, b)).1 = s')

/-- The seam at a mark when each sink is paired with a source. -/
def pairSeam : S.Mark → S.Source := Sum.elim id κ

include hround in
omit [IsEmpty S.Circle] in
/-- All seam sides of one sign are on one curve. -/
theorem card_curve [Nonempty S.Source] {T T' : DisorientedSmoothing}
    (seamOf : EndMark T T' → S.Source) (regionOf : BoundaryPiece T T' S.Source → Bool)
    [IsEmpty T.Circle] [IsEmpty T'.Circle]
    (hreg : ∀ z b, regionOf (inr (inr (z, b))) = b)
    (hstep : ∀ z b, IntervalStep seamOf (inr (inr (z, b)))
      (inr (inr (κ (S.interval (z, b)).1, b)))) (b : Bool) :
    Nat.card (BoundaryCurveOf seamOf regionOf b) = 1 := by
  refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨inr (inr (Classical.arbitrary _, b)), hreg _ _⟩,
    fun c => ?_⟩
  induction c using Quot.ind with
  | mk p =>
    rcases p with ⟨c | c | ⟨z, i⟩, hp⟩
    · exact (IsEmpty.false c).elim
    · exact (IsEmpty.false c).elim
    · obtain rfl : i = b := (hreg z i).symm.trans hp
      rcases hround (Classical.arbitrary _) z i with h | h
      · subst h; rfl
      · subst h
        exact (Quot.sound (r := fun p q : {p // regionOf p = i} => IntervalStep seamOf p.1 q.1)
          (a := ⟨_, hreg _ _⟩) (b := ⟨_, hreg _ _⟩) (hstep _ _)).symm

variable [Nonempty S.Source]

/-- An annulus on the smoothing from nothing. -/
def annulusBelow : DisorientedSurface DisorientedSmoothing.empty S where
  Seam := S.Source
  Region := Bool
  seamOf := Sum.elim (fun m => m.elim PEmpty.elim PEmpty.elim) (pairSeam S κ)
  regionOf := Sum.elim PEmpty.elim (Sum.elim isEmptyElim Prod.snd)
  regionOf_step p q h := by
    rcases h with ⟨x, -, -⟩ | ⟨x, rfl, rfl⟩
    · exact x.1.elim
    · exact (hside x).symm
  euler _ := 1
  dots _ := 0
  seam_ends z := .inr ⟨inr (inl z), inr (inr (κ.symm z)), rfl, rfl, fun m => by
    rcases m with (m | m) | (m | m)
    · exact m.elim
    · exact m.elim
    · simp [pairSeam]
    · simp [pairSeam, ← Equiv.eq_symm_apply]⟩
  exists_genus b := ⟨0, by
    have : IsEmpty DisorientedSmoothing.empty.Circle := ⟨PEmpty.elim⟩
    rw [card_curve S κ hround _ _ (fun _ _ => rfl) (fun z b => .inr ⟨(z, b), rfl,
      congrArg (fun i => inr (inr (_, i))) (hside (z, b)).symm⟩) b]
    norm_num⟩

/-- An annulus on the smoothing to nothing. -/
def annulusAbove : DisorientedSurface S DisorientedSmoothing.empty where
  Seam := S.Source
  Region := Bool
  seamOf := Sum.elim (pairSeam S κ) fun m => m.elim PEmpty.elim PEmpty.elim
  regionOf := Sum.elim isEmptyElim (Sum.elim PEmpty.elim Prod.snd)
  regionOf_step p q h := by
    rcases h with ⟨x, rfl, rfl⟩ | ⟨x, -, -⟩
    · exact (hside x).symm
    · exact x.1.elim
  euler _ := 1
  dots _ := 0
  seam_ends z := .inr ⟨inl (inr (κ.symm z)), inl (inl z), rfl, rfl, fun m => by
    rcases m with (m | m) | (m | m)
    · simp [pairSeam]
    · simp [pairSeam, ← Equiv.eq_symm_apply]
    · exact m.elim
    · exact m.elim⟩
  exists_genus b := ⟨0, by
    have : IsEmpty DisorientedSmoothing.empty.Circle := ⟨PEmpty.elim⟩
    rw [card_curve S κ hround _ _ (fun _ _ => rfl) (fun z b => .inl ⟨(z, b), rfl,
      congrArg (fun i => inr (inr (_, i))) (hside (z, b)).symm⟩) b]
    norm_num⟩

/-- **The two annuli glue to a torus.** -/
theorem gradedSum_torus (hcard : Nat.card S.Source = 2) :
    ((annulusBelow S κ hside hround).comp (annulusAbove S κ hside hround)).gradedSum = 2 := by
  let A := annulusBelow S κ hside hround
  let B := annulusAbove S κ hside hround
  have hA : ∀ c : A.Component, c = A.compOf true := fun c => Quot.inductionOn c fun r => by
    cases r
    · exact (Quot.sound ⟨Classical.arbitrary S.Source, rfl, rfl⟩).symm
    · rfl
  have hB : ∀ c : B.Component, c = B.compOf true := fun c => Quot.inductionOn c fun r => by
    cases r
    · exact (Quot.sound ⟨Classical.arbitrary S.Source, rfl, rfl⟩).symm
    · rfl
  have : Subsingleton (A.comp B).Component := by
    refine ⟨fun c c' => (A.componentComp B).injective ?_⟩
    have key : ∀ q : Quot (A.ComponentJoined B), q = Quot.mk _ (inl (A.compOf true)) := fun q =>
      Quot.inductionOn q fun x => by
        rcases x with x | x
        · rw [hA x]
        · rw [hB x]
          refine (Quot.sound ⟨Quot.mk _ (inr (inl (Classical.arbitrary S.Source))), ?_, ?_⟩).symm
          · exact congrArg inl (hA _).symm
          · exact congrArg inr (hB _).symm
    rw [key ((A.componentComp B) c), key ((A.componentComp B) c')]
  have : Nonempty (A.comp B).Component := ⟨(A.componentComp B).symm (Quot.mk _ (inl (A.compOf true)))⟩
  have he : ∀ Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty,
      Y.eulerChar = ∑ᶠ r, Y.euler r := fun Y => by
    rw [DisorientedSurface.eulerChar, natCard_entry,
      show Nat.card DisorientedSmoothing.empty.Sink = 0 from Nat.card_of_isEmpty (α := PEmpty),
      show Nat.card DisorientedSmoothing.empty.Source = 0 from Nat.card_of_isEmpty (α := PEmpty)]
    simp
  have hχ : (A.comp B).eulerChar = 0 := by
    rw [eulerChar_comp]
    have h1 : A.eulerChar = 0 := by
      rw [DisorientedSurface.eulerChar, natCard_entry,
        show Nat.card DisorientedSmoothing.empty.Sink = 0 from Nat.card_of_isEmpty (α := PEmpty),
        hcard]
      show ∑ᶠ _r : Bool, (1 : ℤ) - _ = 0
      simp [finsum_eq_sum_of_fintype]
    have h2 : B.eulerChar = 0 := by
      rw [DisorientedSurface.eulerChar, natCard_entry,
        show Nat.card DisorientedSmoothing.empty.Source = 0 from Nat.card_of_isEmpty (α := PEmpty),
        ← S.natCard_source, hcard]
      show ∑ᶠ _r : Bool, (1 : ℤ) - _ = 0
      simp [finsum_eq_sum_of_fintype]
    omega
  have hd : ∀ C, (A.comp B).dots C = 0 := fun C => by
    show fiberSum (Sum.elim (fun _ => 0) fun _ => 0) _ C = 0
    simp [fiberSum]
  have hdsum : ∑ᶠ C, (A.comp B).dots C = 0 := finsum_eq_zero_of_forall_eq_zero hd
  rw [gradedSum, if_pos (by
    rw [DisorientedSurface.degree, hχ, finsum_eq_zero_of_forall_eq_zero
      fun C => by rw [hd C, Nat.cast_zero]]
    ring), colourSum_connected, ← he, hχ, hdsum, Fintype.sum_bool]
  decide

include hside hround in
/-- **The identity of such a smoothing is not its negative.** -/
theorem id_ne_neg_id (hcard : Nat.card S.Source = 2) :
    (𝟙 (DisCob.of S) : (DisCob.of S : DisCob Seventeen 1) ⟶ DisCob.of S) ≠ -𝟙 _ := by
  intro h
  let A := annulusBelow S κ hside hround
  let B := annulusAbove S κ hside hround
  have h' := congrArg (fun x => (DisCob.ofSurface A ≫ x ≫ DisCob.ofSurface B :
    (DisCob.of _ : DisCob Seventeen 1) ⟶ DisCob.of _)) h
  simp only [Category.id_comp, Preadditive.neg_comp, Preadditive.comp_neg] at h'
  refine smul_ofSurface_ne_zero (A.comp B) 2
    (by rw [gradedSum_torus S κ hside hround hcard]; decide) ?_
  rw [two_smul]
  exact (congrArg₂ (· + ·) (DisCob.ofCobordism_comp _ _).symm
    (DisCob.ofCobordism_comp _ _).symm).trans (eq_neg_iff_add_eq_zero.1 h')

end annulus

end ColourSum

end ClarkMorrisonWalker
