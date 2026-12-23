/-
A small disc bounded by a seam, in a region of any surface.
-/
import Canon.Lemmas.ClarkMorrisonWalker.RegionCutting

/-!
# A seam around a small disc

A surface with a small disc bounded by a seam in one of its regions is `ω` or `ω⁻¹` times the
surface, as the fringe points into the disc or out of it, for every ring and every unit `ω`.  The
surface may have marks and seams with ends.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedSurface.withSeamedDisc`: the surface with the disc.
* `ClarkMorrisonWalker.DisCob.ofSurface_withSeamedDisc`: it is a unit times the surface.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum Function LocalPicture

variable {S T : DisorientedSmoothing}

namespace DisorientedSurface

variable (X : DisorientedSurface S T) (ρ : X.Region) (b : Bool)

/-- The piece of boundary of a surface, in the surface with a seam more. -/
def seamedPiece : BoundaryPiece S T X.Seam → BoundaryPiece S T (X.Seam ⊕ Unit) :=
  Sum.map id (Sum.map id (Prod.map inl id))

/-- The region at a piece of boundary, the new seam around a disc of the region `ρ`. -/
def seamedRegionOf : BoundaryPiece S T (X.Seam ⊕ Unit) → Option X.Region
  | inl c => some (X.regionOf (inl c))
  | inr (inl c) => some (X.regionOf (inr (inl c)))
  | inr (inr (inl z, i)) => some (X.regionOf (inr (inr (z, i))))
  | inr (inr (inr _, i)) => if i = b then none else some ρ

theorem seamedRegionOf_seamedPiece (p : BoundaryPiece S T X.Seam) :
    X.seamedRegionOf ρ b (X.seamedPiece p) = some (X.regionOf p) := by
  rcases p with c | c | ⟨z, i⟩ <;> rfl

/-- The intervals of a surface with a seam more are those of the surface. -/
theorem intervalStep_seamed {p q : BoundaryPiece S T (X.Seam ⊕ Unit)}
    (h : IntervalStep (fun m => (inl (X.seamOf m) : X.Seam ⊕ Unit)) p q) :
    ∃ p₀ q₀, IntervalStep X.seamOf p₀ q₀ ∧ p = X.seamedPiece p₀ ∧ q = X.seamedPiece q₀ := by
  rcases h with ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
  exacts [⟨_, _, .inl ⟨y, rfl, rfl⟩, rfl, rfl⟩, ⟨_, _, .inr ⟨y, rfl, rfl⟩, rfl, rfl⟩]

/-- Intervals keep the regions of a surface with a seam more. -/
theorem seamedRegionOf_step (p q)
    (h : IntervalStep (fun m => (inl (X.seamOf m) : X.Seam ⊕ Unit)) p q) :
    X.seamedRegionOf ρ b p = X.seamedRegionOf ρ b q := by
  obtain ⟨p₀, q₀, h₀, rfl, rfl⟩ := X.intervalStep_seamed h
  rw [seamedRegionOf_seamedPiece, seamedRegionOf_seamedPiece, X.regionOf_step _ _ h₀]

/-- The curves of a surface with a seam more: its curves and the two sides of the seam. -/
def seamedCurveEquiv :
    Quot (IntervalStep fun m => (inl (X.seamOf m) : X.Seam ⊕ Unit)) ≃
      Quot (IntervalStep X.seamOf) ⊕ Bool where
  toFun := Quot.lift
    (fun
      | inl c => inl (Quot.mk _ (inl c))
      | inr (inl c) => inl (Quot.mk _ (inr (inl c)))
      | inr (inr (inl z, i)) => inl (Quot.mk _ (inr (inr (z, i))))
      | inr (inr (inr _, i)) => inr i)
    fun p q h => by
      rcases h with ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
      exacts [congrArg inl (Quot.sound (.inl ⟨y, rfl, rfl⟩)),
        congrArg inl (Quot.sound (.inr ⟨y, rfl, rfl⟩))]
  invFun := Sum.elim
    (Quot.lift (fun p => Quot.mk _ (X.seamedPiece p)) fun p q h => by
      rcases h with ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
      exacts [Quot.sound (.inl ⟨y, rfl, rfl⟩), Quot.sound (.inr ⟨y, rfl, rfl⟩)])
    fun i => Quot.mk _ (inr (inr (inr (), i)))
  left_inv := by rintro ⟨c | c | ⟨z | z, i⟩⟩ <;> rfl
  right_inv := by
    rintro (C | i)
    · induction C using Quot.ind with | mk p => rcases p with c | c | ⟨z, i⟩ <;> rfl
    · rfl

/-- The curves of a region of a surface with a seam more. -/
theorem natCard_curves_seamed (r : Option X.Region) :
    (Nat.card (BoundaryCurveOf (fun m => (inl (X.seamOf m) : X.Seam ⊕ Unit))
        (X.seamedRegionOf ρ b) r) : ℤ) =
      r.elim 1 fun r => (Nat.card (X.BoundaryCurve r) : ℤ) + if ρ = r then 1 else 0 := by
  have hq : Finite (Quot (IntervalStep X.seamOf)) := Finite.of_surjective _ Quot.mk_surjective
  let old : Quot (IntervalStep X.seamOf) → Option X.Region :=
    Quot.lift (fun p => some (X.regionOf p)) fun p q h => congrArg some (X.regionOf_step p q h)
  let new : Bool → Option X.Region := fun i => if i = b then none else some ρ
  rw [BoundaryCurveOf, Diagram.PD.natCard_quot_fibre _ (X.seamedRegionOf_step ρ b) r,
    Nat.card_congr ((X.seamedCurveEquiv.subtypeEquiv (q := fun C => Sum.elim old new C = r)
      (Quot.ind fun p => by rcases p with c | c | ⟨z | z, i⟩ <;> rfl)).trans Equiv.subtypeSum),
    Nat.card_sum]
  rcases r with _ | r
  · have hold : IsEmpty {C // old C = none} := ⟨fun C => by
      obtain ⟨⟨p⟩, h⟩ := C
      exact Option.some_ne_none _ h⟩
    have hnew : Nat.card {i // new i = none} = 1 :=
      Nat.card_eq_one_iff_exists.2 ⟨⟨b, if_pos rfl⟩, fun i => Subtype.ext (by
        by_contra h
        exact Option.some_ne_none ρ ((if_neg h).symm.trans i.2))⟩
    show ((Nat.card {C // old C = none} + Nat.card {i // new i = none} : ℕ) : ℤ) = 1
    rw [Nat.card_of_isEmpty, hnew]
    rfl
  · have hold : Nat.card {C // old C = some r} = Nat.card (X.BoundaryCurve r) :=
      (Nat.card_congr (Equiv.subtypeEquivRight (Quot.ind fun p => Option.some_inj))).trans
        (Diagram.PD.natCard_quot_fibre X.regionOf X.regionOf_step r).symm
    have hnew : (Nat.card {i // new i = some r} : ℤ) = if ρ = r then 1 else 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_bool]
      cases b <;> simp [new]
    show ((Nat.card {C // old C = some r} + Nat.card {i // new i = some r} : ℕ) : ℤ) = _
    rw [hold]
    push_cast
    rw [hnew]
    rfl

/-- The surface with a seam around a small disc in the region `ρ`, the fringe pointing into the
disc if `b` holds. -/
def withSeamedDisc : DisorientedSurface S T where
  Seam := X.Seam ⊕ Unit
  Region := Option X.Region
  seamOf m := inl (X.seamOf m)
  regionOf := X.seamedRegionOf ρ b
  regionOf_step := X.seamedRegionOf_step ρ b
  euler r := r.elim 1 fun r => X.euler r - if ρ = r then 1 else 0
  dots r := r.elim 0 X.dots
  seam_ends z := by
    rcases z with z | u
    · rcases X.seam_ends z with h | ⟨a, c, ha, hc, h⟩
      · exact .inl fun m e => h m (inl_injective e)
      · exact .inr ⟨a, c, ha, hc, fun m => inl_injective.eq_iff.trans (h m)⟩
    · exact .inl fun m => inl_ne_inr
  exists_genus r := by
    rw [X.natCard_curves_seamed ρ b r]
    rcases r with _ | r
    · exact ⟨0, rfl⟩
    · obtain ⟨g, hg⟩ := X.exists_genus r
      refine ⟨g, ?_⟩
      show X.euler r - (if ρ = r then (1 : ℤ) else 0) =
        2 - 2 * (g : ℤ) - ((Nat.card (X.BoundaryCurve r) : ℤ) + if ρ = r then 1 else 0)
      rw [hg]
      ring

/-- The disc with a small seam glued into a surface. -/
theorem puncture_comp_seamDisc :
    ((X.puncture fun _ : Unit => ρ).comp ((seamDisc b).insertPicture T)).IsHomeomorphic
      (X.withSeamedDisc ρ b) := by
  let P := seamDisc b
  let M := X.withSeamedDisc ρ b
  let _ : Fintype X.Region := Fintype.ofFinite _
  let _ : Fintype P.Region := (inferInstance : Fintype Bool)
  let π : P.Region → M.Region := fun p => bif p then none else some ρ
  let κ' : M.Region → X.Region ⊕ P.Region := fun r => r.elim (inr true) inl
  refine X.puncture_comp_picture (fun _ : Unit => ρ) P inl inr id some π κ' ?_ ?_
    (fun m => rfl) ?_ ?_ (fun _ => rfl) ?_ ?_ (fun r => ?_) fun r => ?_
  · rintro (z | u) <;> rfl
  · rintro (z | u) <;> rfl
  · rintro (_ | r) <;> rfl
  · exact fun p => (X.seamedRegionOf_seamedPiece ρ b p).symm
  · intro u i
    cases b <;> cases i <;> rfl
  · rintro (r | (_ | _))
    · rfl
    · exact (Quot.sound (.inl ⟨inr (), rfl, rfl⟩)).symm
    · rfl
  · refine Eq.trans ?_ (congrArg₂ (· + ·) (sum_ite_some (K := X.Region)
      (fun y => X.euler y - (Nat.card {_k : Unit // ρ = y} : ℤ)) r)
      (Fintype.sum_bool fun p : Bool => if π p = r then P.euler p else 0)).symm
    rcases r with _ | r
    · rw [if_pos (show π true = none from rfl),
        if_neg (show ¬π false = none from Option.some_ne_none ρ)]
      rfl
    · rw [if_neg (show ¬π true = some r from (Option.some_ne_none r).symm)]
      show X.euler r - _ = X.euler r - (Nat.card {_k : Unit // ρ = r} : ℤ) +
        (0 + if π false = some r then (0 : ℤ) else 0)
      rw [natCard_const_eq ρ r, ite_self, add_zero, add_zero]
  · refine Eq.trans ?_ (congrArg₂ (· + ·) (sum_ite_some (K := X.Region) X.dots r)
      (Finset.sum_eq_zero fun p _ => ite_self 0)).symm
    rcases r with _ | r <;> rfl

/-- A disc without dots glued into a surface gives it back. -/
theorem puncture_comp_disc :
    ((X.puncture fun _ : Unit => ρ).comp (disc.insertPicture T)).IsHomeomorphic X := by
  let _ : IsEmpty disc.Seam := inferInstanceAs (IsEmpty PEmpty)
  let _ : Fintype disc.Region := (inferInstance : Fintype Unit)
  have : Subsingleton disc.Region := inferInstanceAs (Subsingleton Unit)
  let _ : Fintype X.Region := Fintype.ofFinite _
  refine X.puncture_comp_isHomeomorphic _ disc (Equiv.refl _) (fun _ => rfl) id id (fun _ => ρ)
    (fun _ => rfl) (fun p => by rcases p with c | c | z <;> rfl) (fun _ => rfl)
    (fun k => ⟨k, rfl⟩) (fun _ => rfl) (fun x => ?_) fun x => ?_
  · refine Eq.trans ?_ (congrArg₂ (· + ·) (sum_ite_id (K := X.Region)
      (fun y => X.euler y - (Nat.card {_k : Unit // ρ = y} : ℤ)) x) (Fintype.sum_subsingleton _ ())).symm
    rw [natCard_const_eq ρ x]
    exact (sub_add_cancel _ _).symm
  · refine Eq.trans ?_ (congrArg₂ (· + ·) (sum_ite_id (K := X.Region) X.dots x)
      (Finset.sum_eq_zero fun p _ => ite_self 0)).symm
    rfl

end DisorientedSurface

open DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- **A seam around a small disc** is `ω` if its fringe points into the disc and `ω⁻¹` if not. -/
theorem DisCob.ofSurface_withSeamedDisc (X : DisorientedSurface S T) (ρ : X.Region) (b : Bool) :
    (DisCob.ofSurface (X.withSeamedDisc ρ b) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      ((if b then ω else ω⁻¹ : Rˣ) : R) • DisCob.ofSurface X := by
  rw [← SplitSlide.ofSurface_comp (X.puncture_comp_seamDisc ρ b)]
  cases b
  · erw [SplitSlide.ofSurface_insertPicture_eq (Q := disc) (a := ((ω⁻¹ : Rˣ) : R))
      (by simp [localRelations])]
    rw [Linear.comp_smul]
    erw [SplitSlide.ofSurface_comp (X.puncture_comp_disc ρ)]
    rfl
  · erw [SplitSlide.ofSurface_insertPicture_eq (Q := disc) (a := (ω : R))
      (by simp [localRelations])]
    rw [Linear.comp_smul]
    erw [SplitSlide.ofSurface_comp (X.puncture_comp_disc ρ)]
    rfl

end ClarkMorrisonWalker

end
