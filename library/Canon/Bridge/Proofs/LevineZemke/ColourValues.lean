/-
The values of surfaces whose components are the fibres of a map of circles.
-/
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Cycle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Identification

/-!
# Values of surfaces along maps of circles

A surface that joins each circle of the source to one of the target has one component for each
circle of the target, a sphere with as many holes as the circle has partners and one more.  So in
a colour its value is the product of a weight for each circle, and the product with the value of
the surface read backwards is a product of signs.

## Main results

* `Canon.LinkHomology.colourEntry_pointSurface_of_map`,
  `Canon.LinkHomology.colourEntry_pointSurface_of_map_flip`: the values;
* `Canon.LinkHomology.colourWeight_two`: the weight of two degrees is the sign.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram Sum
open VirtualTangleDiagram (ofLinkDiagram)

/-- The sign of a colour. -/
def windingSign (b : Bool) : GaussianInt :=
  ((if b then -1 else 1 : ℤ) : GaussianInt)

/-- A winding sign squares to `1`. -/
theorem windingSign_mul_self (b : Bool) : windingSign b * windingSign b = 1 := by
  cases b <;> simp [windingSign]

/-- A winding sign is its own inverse. -/
theorem inverse_windingSign (b : Bool) : Ring.inverse (windingSign b) = windingSign b :=
  Ring.inverse_unit ⟨windingSign b, windingSign b, windingSign_mul_self b, windingSign_mul_self b⟩

/-- The weight of two degrees is the winding sign. -/
theorem colourWeight_two (b : Bool) : colourWeight b 2 = windingSign b := by
  cases b <;> simp [colourWeight, windingSign, gaussianI, pow_two, Zsqrtd.ext_iff]

/-- The weight of degree zero is `1`. -/
theorem colourWeight_zero (b : Bool) : colourWeight b 0 = 1 := by
  simp [colourWeight]

/-- The weights of degrees `-1` and `1` multiply to `1`. -/
theorem colourWeight_neg_one_mul_one (b : Bool) : colourWeight b (-1) * colourWeight b 1 = 1 := by
  rw [← colourWeight_add, neg_add_cancel, colourWeight_zero]

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)} {k : PointColouring D}
  {k' : PointColouring D'}

/-- The degree of a disc with `n` holes gives the weight of each of its boundary circles. -/
theorem colourWeight_two_sub {ι : Type*} (b : Bool) (K : Finset ι) :
    colourWeight b (2 - (K.card : ℤ)) = colourWeight b 2 * ∏ _a ∈ K, colourWeight b (-1) := by
  classical
  induction K using Finset.induction with
  | empty => simp
  | insert a K ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_left_comm, ← ih,
      ← colourWeight_add]
    congr 1
    push_cast
    ring

open scoped Classical in
/-- The value of a spanned surface whose classes are the fibres of a labelling without holes. -/
theorem colourValue_spanned {S T : Smoothing 0} (L : S.Circle → T.Circle → Prop)
    {N : Type*} [Fintype N] (G : Atom S T → N) (hsurj : Function.Surjective G)
    (hG : ∀ C C', L C C' → G (inl C) = G (inr (inl C')))
    (hjoin : ∀ a b, G a = G b → Cobordism.linkClass L a = Cobordism.linkClass L b)
    (κ : Atom S T → Bool) (b : N → Bool) (hb : ∀ a, κ a = b (G a)) :
    colourValue κ (Cobordism.spanned L fun _ => 0).components =
      (∏ P, colourWeight (b P) 2) * ∏ a, colourWeight (κ a) (-1) := by
  have hc := Cobordism.spanned_components L (fun _ => 0) G
    (fun P => 2 - ((Finset.univ.filter fun a => G a = P).card : ℤ)) hG hjoin (fun a => by simp)
  rw [hc, colourValue, labelComponents, Multiset.map_map,
    Finset.image_univ_of_surjective hsurj]
  refine Eq.trans (b := ∏ P, colourWeight (b P) 2 *
    ∏ a ∈ Finset.univ.filter (fun a => G a = P), colourWeight (κ a) (-1)) ?_ ?_
  · refine Finset.prod_congr rfl fun P _ => ?_
    obtain ⟨a, ha⟩ := hsurj P
    dsimp only [Function.comp_apply]
    rw [componentColourValue_of_mem κ (a := a) (by simp [ha]), if_pos fun x hx => ?_, hb a, ha,
      colourWeight_two_sub]
    · exact congrArg _ (Finset.prod_congr rfl fun x hx => by
        rw [hb x, (Finset.mem_filter.1 hx).2])
    · rw [hb x, hb a, (Finset.mem_filter.1 hx).2, ha]
  · rw [Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_fiberwise _ G fun a => colourWeight (κ a) (-1))

/-- The value of a surface that joins each circle of the source to the one that `f` gives. -/
theorem colourEntry_pointSurface_of_map
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (f : (stateSmoothing hD B).Circle → (stateSmoothing hD' B').Circle)
    (hR : ∀ C C', (∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C') ↔
      f C = C')
    (hcol : ∀ C, circleValue hD' B' k' (f C) = circleValue hD B k C) :
    colourEntry k k' (pointSurface ℤ hD hD' B B' R) =
      (∏ C, colourWeight (circleValue hD B k C) (-1)) *
        ∏ C', colourWeight (circleValue hD' B' k' C') 1 := by
  classical
  let G : Atom (stateSmoothing hD B) (stateSmoothing hD' B') → (stateSmoothing hD' B').Circle :=
    Sum.elim f (Sum.elim id Fin.elim0)
  let L : (stateSmoothing hD B).Circle → (stateSmoothing hD' B').Circle → Prop :=
    fun C C' => ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C'
  have hroot : ∀ a, Cobordism.linkClass L a = Cobordism.linkClass L (inr (inl (G a))) := by
    rintro (C | C' | i)
    · exact Cobordism.linkClass_eq_of_link _ ((hR C _).2 rfl)
    · rfl
    · exact i.elim0
  rw [colourEntry_pointSurface,
    show Sum.elim (fun _ => 0) (Sum.elim
      (fun C' => ((∅ : Finset (MarkedPoint D'.toUnorientedDiagram)).filter
        fun q => closedCircleOf hD' B' q = C').card) fun _ => 0) =
      (fun _ => 0 : Atom (stateSmoothing hD B) (stateSmoothing hD' B') → ℕ) from
      funext fun a => by
        rcases a with a | a | a
        · rfl
        · simp only [Sum.elim_inr, Sum.elim_inl]
          exact Nat.le_zero.1 (Finset.card_filter_le _ _)
        · rfl,
    colourValue_spanned L G (fun C' => ⟨inr (inl C'), rfl⟩) (fun C C' h => (hR C C').1 h)
      (fun a a' h => (hroot a).trans
        ((congrArg (fun C' => Cobordism.linkClass L (inr (inl C'))) h).trans
        (hroot a').symm))
      _ (circleValue hD' B' k')
        (by rintro (C | C' | i) <;> [exact (hcol C).symm; rfl; exact i.elim0]),
    Fintype.prod_sum_type, Fintype.prod_sum_type,
    show ∀ h : Fin 0 → GaussianInt, ∏ i, h i = 1 from fun h => Fin.prod_univ_zero h, mul_one,
    mul_left_comm, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun C' _ => ?_)
  exact (colourWeight_add (circleValue hD' B' k' C') 2 (-1)).symm.trans rfl

/-- The value of a surface that joins each circle of the target to the one that `f` gives. -/
theorem colourEntry_pointSurface_of_map_flip
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (f : (stateSmoothing hD' B').Circle → (stateSmoothing hD B).Circle)
    (hR : ∀ C C', (∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C') ↔
      f C' = C)
    (hcol : ∀ C', circleValue hD B k (f C') = circleValue hD' B' k' C') :
    colourEntry k k' (pointSurface ℤ hD hD' B B' R) =
      (∏ C, colourWeight (circleValue hD B k C) 1) *
        ∏ C', colourWeight (circleValue hD' B' k' C') (-1) := by
  classical
  let G : Atom (stateSmoothing hD B) (stateSmoothing hD' B') → (stateSmoothing hD B).Circle :=
    Sum.elim id (Sum.elim f Fin.elim0)
  let L : (stateSmoothing hD B).Circle → (stateSmoothing hD' B').Circle → Prop :=
    fun C C' => ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C'
  have hroot : ∀ a, Cobordism.linkClass L a = Cobordism.linkClass L (inl (G a)) := by
    rintro (C | C' | i)
    · rfl
    · exact (Cobordism.linkClass_eq_of_link _ ((hR _ C').2 rfl)).symm
    · exact i.elim0
  rw [colourEntry_pointSurface,
    show Sum.elim (fun _ => 0) (Sum.elim
      (fun C' => ((∅ : Finset (MarkedPoint D'.toUnorientedDiagram)).filter
        fun q => closedCircleOf hD' B' q = C').card) fun _ => 0) =
      (fun _ => 0 : Atom (stateSmoothing hD B) (stateSmoothing hD' B') → ℕ) from
      funext fun a => by
        rcases a with a | a | a
        · rfl
        · simp only [Sum.elim_inr, Sum.elim_inl]
          exact Nat.le_zero.1 (Finset.card_filter_le _ _)
        · rfl,
    colourValue_spanned L G (fun C => ⟨inl C, rfl⟩) (fun C C' h => ((hR C C').1 h).symm)
      (fun a a' h => (hroot a).trans ((congrArg (fun C => Cobordism.linkClass L (inl C)) h).trans
        (hroot a').symm))
      _ (circleValue hD B k)
        (by rintro (C | C' | i) <;> [rfl; exact (hcol C').symm; exact i.elim0]),
    Fintype.prod_sum_type, Fintype.prod_sum_type,
    show ∀ h : Fin 0 → GaussianInt, ∏ i, h i = 1 from fun h => Fin.prod_univ_zero h, mul_one,
    ← mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun C _ => ?_)
  exact (colourWeight_add (circleValue hD B k C) 2 (-1)).symm.trans rfl

end Canon.LinkHomology

end
