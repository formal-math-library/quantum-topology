/-
Neck cutting between two regions of any disoriented surface.
-/
import Canon.ClarkMorrisonWalker.Category
import Canon.ClarkMorrisonWalker.StateSurface
import Canon.Lemmas.ClarkMorrisonWalker.PointClasses
import Canon.Lemmas.ClarkMorrisonWalker.SplitSlide

/-!
# Neck cutting inside a surface

Small circles are cut into chosen regions of a surface and a picture without seams is glued to
them.  So the relation of neck cutting holds inside every surface: two regions of genus zero joined
by one further join are the sum of the two ways of putting one dot on one of the two.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedSurface.puncture`: circles cut into regions, as circles of the
  upper end.
* `ClarkMorrisonWalker.DisorientedSurface.puncture_comp_isHomeomorphic`: a picture glued on them.
* `ClarkMorrisonWalker.ofSurface_ofJoins_neck`: neck cutting for surfaces of pairings and joins.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum Function LocalPicture

variable {S T : DisorientedSmoothing}

namespace DisorientedSurface

variable (X : DisorientedSurface S T) {C : Type} [Finite C] (ρ : C → X.Region)

/-- The seam at a mark, circles being added to the upper end. -/
def punctureSeamOf : EndMark S (T.disjointUnion (DisorientedSmoothing.ofCircles C)) → X.Seam
  | inl m => X.seamOf (inl m)
  | inr (inl (inl s)) => X.seamOf (inr (inl s))
  | inr (inl (inr s)) => s.elim
  | inr (inr (inl t)) => X.seamOf (inr (inr t))
  | inr (inr (inr t)) => t.elim

/-- The region at a piece of boundary, the circle `k` added to the region `ρ k`. -/
def punctureRegionOf :
    BoundaryPiece S (T.disjointUnion (DisorientedSmoothing.ofCircles C)) X.Seam → X.Region
  | inl c => X.regionOf (inl c)
  | inr (inl (inl c)) => X.regionOf (inr (inl c))
  | inr (inl (inr k)) => ρ k
  | inr (inr z) => X.regionOf (inr (inr z))

/-- A piece of boundary, seen after circles are added. -/
def oldPiece : BoundaryPiece S T X.Seam →
    BoundaryPiece S (T.disjointUnion (DisorientedSmoothing.ofCircles C)) X.Seam :=
  Sum.map id (Sum.map inl id)

theorem punctureRegionOf_oldPiece (p : BoundaryPiece S T X.Seam) :
    X.punctureRegionOf ρ (X.oldPiece p) = X.regionOf p := by
  rcases p with c | c | z <;> rfl

/-- The intervals of a punctured surface are those of the surface. -/
theorem intervalStep_puncture
    {p q : BoundaryPiece S (T.disjointUnion (DisorientedSmoothing.ofCircles C)) X.Seam}
    (h : IntervalStep (X.punctureSeamOf (C := C)) p q) :
    ∃ p₀ q₀, IntervalStep X.seamOf p₀ q₀ ∧ p = X.oldPiece p₀ ∧ q = X.oldPiece q₀ := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨⟨s | s, i⟩, rfl, rfl⟩
  · exact ⟨_, _, .inl ⟨x, rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨_, _, .inr ⟨(s, i), rfl, rfl⟩, rfl, rfl⟩
  · exact s.elim

theorem intervalStep_oldPiece {p q : BoundaryPiece S T X.Seam} (h : IntervalStep X.seamOf p q) :
    IntervalStep (X.punctureSeamOf (C := C)) (X.oldPiece p) (X.oldPiece q) := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨⟨s, i⟩, rfl, rfl⟩
  exacts [.inl ⟨x, rfl, rfl⟩, .inr ⟨(inl s, i), rfl, rfl⟩]

/-- A punctured region has the curves of the region and one for each circle cut into it. -/
theorem natCard_curves_puncture (r : X.Region) :
    Nat.card (BoundaryCurveOf (X.punctureSeamOf (C := C)) (X.punctureRegionOf ρ) r) =
      Nat.card (X.BoundaryCurve r) + Nat.card {k // ρ k = r} := by
  have : Finite (X.BoundaryCurve r) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  rw [← Nat.card_sum]
  let f : {p // X.punctureRegionOf ρ p = r} → X.BoundaryCurve r ⊕ {k // ρ k = r} := fun p =>
    match p with
    | ⟨inl c, h⟩ => inl (Quot.mk _ ⟨inl c, h⟩)
    | ⟨inr (inl (inl c)), h⟩ => inl (Quot.mk _ ⟨inr (inl c), h⟩)
    | ⟨inr (inl (inr k)), h⟩ => inr ⟨k, h⟩
    | ⟨inr (inr z), h⟩ => inl (Quot.mk _ ⟨inr (inr z), h⟩)
  have hf : ∀ p (h : X.punctureRegionOf ρ (X.oldPiece p) = r),
      f ⟨X.oldPiece p, h⟩ =
        inl (Quot.mk _ ⟨p, (X.punctureRegionOf_oldPiece ρ p).symm.trans h⟩) := by
    rintro (c | c | z) h <;> rfl
  refine Nat.card_eq_of_bijective (Quot.lift f ?_) ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    obtain ⟨p₀, q₀, h₀, rfl, rfl⟩ := X.intervalStep_puncture h
    rw [hf, hf]
    exact congrArg inl (Quot.sound h₀)
  · let g : X.BoundaryCurve r ⊕ {k // ρ k = r} →
        BoundaryCurveOf (X.punctureSeamOf (C := C)) (X.punctureRegionOf ρ) r :=
      Sum.elim (Quot.lift (fun p => Quot.mk _ ⟨X.oldPiece p.1,
          (X.punctureRegionOf_oldPiece ρ p.1).trans p.2⟩)
          fun p q h => Quot.sound (X.intervalStep_oldPiece h))
        fun k => Quot.mk _ ⟨inr (inl (inr k.1)), k.2⟩
    refine (LeftInverse.injective (g := g) ?_)
    rintro ⟨⟨c | (c | k) | z, h⟩⟩ <;> rfl
  · rintro (⟨⟨p, hp⟩⟩ | ⟨k, hk⟩)
    · exact ⟨Quot.mk _ ⟨X.oldPiece p, (X.punctureRegionOf_oldPiece ρ p).trans hp⟩, hf p _⟩
    · exact ⟨Quot.mk _ ⟨inr (inl (inr k)), hk⟩, rfl⟩

/-- The surface with circles cut into its regions, the circle `k` into the region `ρ k`. -/
def puncture : DisorientedSurface S (T.disjointUnion (DisorientedSmoothing.ofCircles C)) where
  Seam := X.Seam
  Region := X.Region
  seamOf := X.punctureSeamOf
  regionOf := X.punctureRegionOf ρ
  regionOf_step p q h := by
    obtain ⟨p₀, q₀, h₀, rfl, rfl⟩ := X.intervalStep_puncture h
    rw [punctureRegionOf_oldPiece, punctureRegionOf_oldPiece]
    exact X.regionOf_step _ _ h₀
  euler r := X.euler r - (Nat.card {k // ρ k = r} : ℤ)
  dots := X.dots
  seam_ends z := by
    rcases X.seam_ends z with h | ⟨a, b, ha, hb, h⟩
    · refine .inl ?_
      rintro (m | (s | s) | (t | t))
      exacts [h _, h _, s.elim, h _, t.elim]
    · let up : EndMark S T → EndMark S (T.disjointUnion (DisorientedSmoothing.ofCircles C)) :=
        Sum.map id (Sum.map inl inl)
      refine .inr ⟨up a, up b, ?_, ?_, ?_⟩
      · rcases a with (a | a) | (a | a) <;> exact ha
      · rcases b with (b | b) | (b | b) <;> exact hb
      · rintro (m | (s | s) | (t | t))
        on_goal 3 => exact s.elim
        on_goal 4 => exact t.elim
        all_goals
          refine (h _).trans ?_
          rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
            simp [up, DisorientedSmoothing.disjointUnion]
  exists_genus r := by
    obtain ⟨g, hg⟩ := X.exists_genus r
    refine ⟨g, ?_⟩
    rw [X.natCard_curves_puncture ρ r, hg]
    push_cast
    ring

/-- A picture without seams glued on the circles cut into a surface: the surface with the regions
merged as the picture joins them. -/
theorem puncture_comp_isHomeomorphic {M : DisorientedSurface S T}
    (P : DisorientedSurface (DisorientedSmoothing.ofCircles C) DisorientedSmoothing.empty)
    [IsEmpty P.Seam] [Fintype P.Region] [Fintype X.Region]
    (eZ : X.Seam ≃ M.Seam) (hz : ∀ m, eZ (X.seamOf m) = M.seamOf m)
    (κ : X.Region → M.Region) (κ' : M.Region → X.Region) (π : P.Region → M.Region)
    (hκκ' : ∀ r, κ (κ' r) = r)
    (hκ : ∀ p, κ (X.regionOf p) = M.regionOf (Sum.map id (Sum.map id (Prod.map eZ id)) p))
    (hπ : ∀ k, π (P.regionOf (inl k)) = κ (ρ k))
    (hP : ∀ p, ∃ k, P.regionOf (inl k) = p)
    (hclass : ∀ x, Quot.mk ((X.puncture ρ).RegionJoined (P.insertPicture T)) (inl x) =
      Quot.mk _ (inl (κ' (κ x))))
    (heuler : ∀ r, M.euler r =
      (∑ x, if κ x = r then X.euler x - (Nat.card {k // ρ k = x} : ℤ) else 0) +
        ∑ p, if π p = r then P.euler p else 0)
    (hdots : ∀ r, M.dots r =
      (∑ x, if κ x = r then X.dots x else 0) + ∑ p, if π p = r then P.dots p else 0) :
    ((X.puncture ρ).comp (P.insertPicture T)).IsHomeomorphic M := by
  have : Fintype T.Circle := Fintype.ofFinite _
  have : Fintype T.Source := Fintype.ofFinite _
  let _ : Fintype (X.puncture ρ).Region := (inferInstance : Fintype X.Region)
  let _ : Fintype (P.insertPicture T).Region :=
    (inferInstance : Fintype ((T.Circle ⊕ T.Source × Bool) ⊕ P.Region))
  let _ : Fintype ((T.disjointUnion (DisorientedSmoothing.ofCircles C)).Source × Bool) :=
    (inferInstance : Fintype ((T.Source ⊕ PEmpty) × Bool))
  let φ : X.Seam ⊕ (T.Mark ⊕ P.Seam) → M.Seam :=
    Sum.elim eZ (Sum.elim (fun m => eZ (X.seamOf (inr m))) isEmptyElim)
  let up : T.Circle ⊕ T.Source × Bool → X.Region :=
    Sum.elim (fun c => X.regionOf (inr (inl c)))
      fun x => X.regionOf (sidePiece X.seamOf (inr (inl x.1)) x.2)
  let ψ : X.Region ⊕ ((T.Circle ⊕ T.Source × Bool) ⊕ P.Region) → M.Region :=
    Sum.elim κ (Sum.elim (fun a => κ (up a)) π)
  have hstrip : ∀ (t : T.Sink) i,
      X.regionOf (sidePiece X.seamOf (inr (inr t)) i) = up (inr (T.interval.symm (t, i))) :=
    fun t i => (X.regionOf_step _ _ (.inr ⟨T.interval.symm (t, i), rfl, by simp⟩)).symm
  refine comp_isHomeomorphic_of φ (fun z => inl (eZ.symm z)) ψ (fun r => inl (κ' r))
    ?_ ?_ ?_ (fun z => eZ.apply_symm_apply z) hκκ' ?_ ?_ (fun m => hz (inl m))
    (fun m => ?_) (fun c => hκ (inl c)) (fun c => hκ (inr (inl c))) ?_ ?_ ?_ ?_
  · rintro ((s | s) | (t | t))
    exacts [rfl, s.elim, rfl, t.elim]
  · rintro (c | k)
    exacts [rfl, (hπ k).symm]
  · rintro ((s | s) | (t | t)) i
    exacts [rfl, s.elim, congrArg κ (hstrip t i), t.elim]
  · rintro (z | (m | z))
    · exact congrArg (fun y => Quot.mk _ (inl y)) (eZ.symm_apply_apply z).symm
    · refine Eq.trans ?_ (congrArg (fun y => Quot.mk _ (inl y))
        (eZ.symm_apply_apply (X.seamOf (inr m))).symm)
      refine (Quot.sound ⟨Sum.map inl inl m, ?_, ?_⟩).symm <;> rcases m with s | t <;> rfl
    · exact isEmptyElim z
  · rintro (x | ((c | ⟨s, i⟩) | p))
    · exact hclass x
    · exact (Quot.sound (.inl ⟨inl c, rfl, rfl⟩)).symm.trans (hclass _)
    · exact (Quot.sound (.inr ⟨inl (inl s), i, rfl, rfl⟩)).symm.trans (hclass _)
    · obtain ⟨k, rfl⟩ := hP p
      refine (Quot.sound (.inl ⟨inr k, rfl, rfl⟩)).symm.trans ((hclass (ρ k)).trans ?_)
      rw [← hπ k]
      rfl
  · rcases m with s | t <;> exact hz _
  · intro z i
    exact hκ (inr (inr (z, i)))
  · rintro ((s | t) | z) i
    · exact hκ (sidePiece X.seamOf (inr (inl s)) i)
    · exact (congrArg κ (hstrip t i)).symm.trans (hκ (sidePiece X.seamOf (inr (inr t)) i))
    · exact isEmptyElim z
  · intro r
    refine (heuler r).trans ?_
    let strip : T.Source × Bool → ℤ := fun x => if κ (up (inr x)) = r then 1 else 0
    have hg : (∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ P.Region, if ψ (inr a) = r then
        Sum.elim (Sum.elim (fun _ => (0 : ℤ)) fun _ => 1) P.euler a else 0) =
        (∑ x, strip x) + ∑ p, if π p = r then P.euler p else 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ite_self, Finset.sum_const_zero, zero_add]
      rfl
    have hs : (∑ x : (T.Source ⊕ PEmpty) × Bool, if ψ (inl ((X.puncture ρ).regionOf
        (sidePiece (X.puncture ρ).seamOf (inr (inl x.1)) x.2))) = r then (1 : ℤ) else 0) =
        ∑ x, strip x :=
      Fintype.sum_equiv ((Equiv.sumEmpty T.Source PEmpty).prodCongr (Equiv.refl Bool)) _ _
        (by rintro ⟨s | s, i⟩; exacts [rfl, s.elim])
    erw [hg, hs]
    show _ = (∑ x, if κ x = r then X.euler x - (Nat.card {k // ρ k = x} : ℤ) else 0) + _ - _
    ring
  · intro r
    refine (hdots r).trans (congrArg (_ + ·) ?_)
    show _ = ∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ P.Region,
      if ψ (inr a) = r then Sum.elim (fun _ => 0) P.dots a else 0
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ite_self, Finset.sum_const_zero, zero_add]
    rfl

/-- The curves of a region of merged regions are those of the regions merged into it. -/
theorem natCard_curves_merge {Z A B : Type} [Finite Z] [Fintype A]
    (seamOf : EndMark S T → Z) (f : BoundaryPiece S T Z → A)
    (hstep : ∀ p q, IntervalStep seamOf p q → f p = f q) (κ : A → B) (g : B) :
    (Nat.card (BoundaryCurveOf seamOf (κ ∘ f) g) : ℤ) =
      ∑ y, if κ y = g then (Nat.card (BoundaryCurveOf seamOf f y) : ℤ) else 0 := by
  have : Fintype (Quot (IntervalStep seamOf)) :=
    have := Finite.of_surjective (Quot.mk (IntervalStep seamOf)) Quot.mk_surjective
    Fintype.ofFinite _
  have hn : ∀ {D : Type} (f' : BoundaryPiece S T Z → D)
      (h' : ∀ p q, IntervalStep seamOf p q → f' p = f' q) (y : D),
      (Nat.card (BoundaryCurveOf seamOf f' y) : ℤ) =
        ∑ c : Quot (IntervalStep seamOf), if Quot.lift f' h' c = y then 1 else 0 := fun f' h' y => by
    erw [Diagram.PD.natCard_quot_fibre f' h' y]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    rfl
  rw [hn (κ ∘ f) fun p q h => congrArg κ (hstep p q h)]
  simp only [hn f hstep]
  rw [Finset.sum_congr rfl fun y _ => show (if κ y = g then
      ∑ c : Quot (IntervalStep seamOf), if Quot.lift f hstep c = y then (1 : ℤ) else 0 else 0) =
      ∑ c, if κ y = g then (if Quot.lift f hstep c = y then (1 : ℤ) else 0) else 0 by
    split_ifs with hy <;> simp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  induction c using Quot.ind with
  | mk p =>
    rw [Finset.sum_eq_single (f p) (fun y _ hy => ?_) fun h => absurd (Finset.mem_univ _) h]
    · simp
    · simp [Ne.symm hy]

end DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ} {mate : EndMark S T → EndMark S T}

set_option backward.isDefEq.respectTransparency false in
/-- **Neck cutting**: a join between two regions of the surface of a pairing and joins is the sum
of the two surfaces with one dot on one of the two regions. -/
theorem ofSurface_ofJoins_neck (h : IsSeamPairing mate)
    {join join' : Piece S ⊕ Piece T → Piece S ⊕ Piece T → Prop}
    {l r : (DisorientedSurface.ofJoins h join).Region} (hne : l ≠ r)
    (hmono : ∀ a b, join a b → join' a b)
    (hnew : ∀ a b, join' a b → join a b ∨
      ((DisorientedSurface.ofJoins h join).regionOf (endPiece h.seamOf a) = l ∧
        (DisorientedSurface.ofJoins h join).regionOf (endPiece h.seamOf b) = r))
    (hlr : ∃ a b, join' a b ∧
      (DisorientedSurface.ofJoins h join).regionOf (endPiece h.seamOf a) = l ∧
        (DisorientedSurface.ofJoins h join).regionOf (endPiece h.seamOf b) = r) :
    (DisCob.ofSurface (DisorientedSurface.ofJoins h join') :
        (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      DisCob.ofSurface ((DisorientedSurface.ofJoins h join).withDots (Pi.single l 1)) +
        DisCob.ofSurface ((DisorientedSurface.ofJoins h join).withDots (Pi.single r 1)) := by
  let X := DisorientedSurface.ofJoins h join
  let q₀ := Quot.mk (JoinStep h.seamOf join)
  let M := DisorientedSurface.ofJoins h join'
  let κ : X.Region → M.Region := Quot.lift (Quot.mk _) fun a b hab => Quot.sound
    (hab.imp id fun ⟨x, y, hxy, hx, hy⟩ => ⟨x, y, hmono _ _ hxy, hx, hy⟩)
  let κ' : M.Region → X.Region :=
    Quot.lift (fun p => if q₀ p = r then l else q₀ p) fun p q hpq => by
      show (if q₀ p = r then l else q₀ p) = if q₀ q = r then l else q₀ q
      rcases hpq with hs | ⟨x, y, hxy, rfl, rfl⟩
      · rw [show q₀ p = q₀ q from Quot.sound (.inl hs)]
      · rcases hnew x y hxy with hj | ⟨hx, hy⟩
        · rw [show q₀ (endPiece h.seamOf x) = q₀ (endPiece h.seamOf y) from
            Quot.sound (.inr ⟨x, y, hj, rfl, rfl⟩)]
        · rw [show q₀ (endPiece h.seamOf x) = l from hx,
            show q₀ (endPiece h.seamOf y) = r from hy, if_neg hne, if_pos rfl]
  have hlr' : κ l = κ r := by
    obtain ⟨a, b, hab, rfl, rfl⟩ := hlr
    exact Quot.sound (.inr ⟨a, b, hab, rfl, rfl⟩)
  have hκκ' : ∀ x, κ (κ' x) = x := Quot.ind fun p => by
    show κ (if q₀ p = r then l else q₀ p) = _
    split_ifs with hp
    · rw [hlr', ← hp]
    · rfl
  have hκ'κ : ∀ x, κ' (κ x) = if x = r then l else x := Quot.ind fun _ => rfl
  have hfib : ∀ x y, κ x = κ y → x = y ∨ (x = l ∧ y = r) ∨ (x = r ∧ y = l) := fun x y e => by
    have e' := congrArg κ' e
    rw [hκ'κ, hκ'κ] at e'
    split_ifs at e' with hx hy hy
    exacts [.inl (hx.trans hy.symm), .inr (.inr ⟨hx, e'.symm⟩), .inr (.inl ⟨e', hy⟩), .inl e']
  let _ : Fintype X.Region := Fintype.ofFinite _
  let _ : IsEmpty tube.Seam := inferInstanceAs (IsEmpty PEmpty)
  let _ : IsEmpty discPair.Seam := inferInstanceAs (IsEmpty PEmpty)
  let _ : Fintype tube.Region := (inferInstance : Fintype Unit)
  let ρ : Bool → X.Region := fun b => if b then l else r
  have hρ : ∀ x, (Nat.card {k // ρ k = x} : ℤ) =
      (if x = l then 1 else 0) + if x = r then 1 else 0 := fun x => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_bool]
    push_cast
    simp [ρ, eq_comm]
  -- the two dots
  have hdot : ∀ d : Bool → ℕ, ((X.puncture ρ).comp
      ((discPair.withDots d).insertPicture T)).IsHomeomorphic
        (X.withDots fun x => ∑ k, if ρ k = x then d k else 0) := fun d => by
    let _ : IsEmpty (discPair.withDots d).Seam := inferInstanceAs (IsEmpty PEmpty)
    let _ : Fintype (discPair.withDots d).Region := (inferInstance : Fintype Bool)
    refine X.puncture_comp_isHomeomorphic ρ _ (Equiv.refl _) (fun _ => rfl) id id ρ (fun _ => rfl)
      (fun p => by rcases p with c | c | z <;> rfl) (fun _ => rfl) (fun k => ⟨k, rfl⟩)
      (fun _ => rfl) (fun x => ?_) fun x => ?_
    · show X.euler x = _ + ∑ k : Bool, if ρ k = x then (1 : ℤ) else 0
      rw [Fintype.sum_bool]
      simp only [id_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, hρ]
      simp [ρ, eq_comm]
    · show _ = (∑ y : X.Region, if id y = x then (0 : ℕ) else 0) + ∑ k : Bool, _
      simp only [ite_self, Finset.sum_const_zero, zero_add]
      rfl
  -- the tube
  have htube : ((X.puncture ρ).comp (tube.insertPicture T)).IsHomeomorphic M := by
    refine X.puncture_comp_isHomeomorphic ρ _ (Equiv.refl _) (fun _ => rfl) κ κ' (fun _ => κ l)
      hκκ' (fun p => by rcases p with c | c | z <;> rfl)
      (fun k => by cases k; exacts [hlr', rfl]) (fun _ => ⟨true, rfl⟩) (fun x => ?_) (fun g => ?_)
      fun g => ?_
    · refine Eq.trans ?_ (congrArg (fun y => Quot.mk _ (inl y)) (hκ'κ x)).symm
      split_ifs with hx
      · rw [hx]
        exact (Quot.sound (.inl ⟨inr false, rfl, rfl⟩)).trans
          (Quot.sound (.inl ⟨inr true, rfl, rfl⟩)).symm
      · rfl
    · have hM : (2 : ℤ) - M.euler g = ∑ y, if κ y = g then 2 - X.euler y else 0 := by
        have e := DisorientedSurface.natCard_curves_merge (A := X.Region) h.seamOf q₀
          (fun p q hpq => Quot.sound (.inl hpq)) κ g
        show (2 : ℤ) - (2 - _) = _
        rw [sub_sub_cancel]
        refine e.trans (Finset.sum_congr rfl fun y _ => if_congr Iff.rfl ?_ rfl)
        exact (sub_sub_cancel (2 : ℤ) _).symm
      rw [show (∑ p, if κ l = g then tube.euler p else 0) = 0 from
        Finset.sum_eq_zero fun _ _ => ite_self 0, add_zero, ← sub_sub_cancel (2 : ℤ) (M.euler g), hM]
      obtain ⟨y₀, rfl⟩ : ∃ y, κ y = g := ⟨_, hκκ' g⟩
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      by_cases hy : κ y₀ = κ l
      · have : (Finset.univ.filter fun y => κ y = κ y₀) = {l, r} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hy]
          refine ⟨fun e => ?_, ?_⟩
          · rcases hfib y l e with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
          · rintro (rfl | rfl); exacts [rfl, hlr'.symm]
        rw [this, Finset.sum_pair hne, Finset.sum_pair hne, hρ, hρ]
        simp [hne, hne.symm]
        ring
      · have : (Finset.univ.filter fun y => κ y = κ y₀) = {y₀} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
          rcases hfib y y₀ e with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [rfl, absurd hlr'.symm hy, absurd rfl hy]
        rw [this, Finset.sum_singleton, Finset.sum_singleton, hρ,
          if_neg (fun e => hy (congrArg κ e)), if_neg (fun e => hy ((congrArg κ e).trans hlr'.symm))]
        ring
    · show 0 = (∑ y : X.Region, if κ y = g then (0 : ℕ) else 0) + ∑ p : Unit, _
      simp [show ∀ p, tube.dots p = 0 from fun _ => rfl]
  rw [← SplitSlide.ofSurface_comp htube, SplitSlide.tube_insertPicture_eq, Preadditive.comp_add,
    SplitSlide.ofSurface_comp (hdot _), SplitSlide.ofSurface_comp (hdot _)]
  congr 3 <;> funext x <;> simp [ρ, Pi.single_apply, eq_comm]

end ClarkMorrisonWalker

end
