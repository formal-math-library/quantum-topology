/-
The pictures of a positive curl on a circle: the split-off circle cancels the marked resolution.
-/
import Canon.ClarkMorrisonWalker.MoveOneTwo
import Canon.Lemmas.ClarkMorrisonWalker.CurlPictures

/-!
# The pictures of a positive curl on a circle

The resolutions of a positive curl on a circle are two circles and, one height above, one circle
with two marks, and the differential is the saddle that merges.  The fringe at the curl may point
to the strand or to the circle cut off; in both cases neck cutting on that circle shows that the
dotted disc less the price times the dot on the strand is killed by the saddle, and that its
complement maps isomorphically to the marked circle (Lemma A.3 of Clark, Morrison and Walker).

## Main results

* `ClarkMorrisonWalker.CurlMerge.exists_retraction`: the splitting.
* `ClarkMorrisonWalker.CurlMerge.twoTerms_comp_merging`: what other prices leave.
-/

noncomputable section

namespace ClarkMorrisonWalker.CurlMerge

open CategoryTheory Sum LocalPicture DisorientedSurface SplitSlide CurlPictures

set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false

variable {C : Type} [Finite C] {A B : DisorientedSmoothing}

local instance [Fintype C] : Fintype (DisorientedSmoothing.ofCircles C).Circle :=
  inferInstanceAs (Fintype C)

local instance [DecidableEq C] : DecidableEq (DisorientedSmoothing.ofCircles C).Circle :=
  inferInstanceAs (DecidableEq C)

local instance : Fintype (DisorientedSmoothing.ofCircles C).Source :=
  inferInstanceAs (Fintype PEmpty)

local instance : DecidableEq (DisorientedSmoothing.ofCircles C).Source :=
  inferInstanceAs (DecidableEq PEmpty)

local instance : Fintype (DisorientedSmoothing.ofCircles C).Sink := inferInstanceAs (Fintype PEmpty)

local instance : DecidableEq (DisorientedSmoothing.ofCircles C).Sink :=
  inferInstanceAs (DecidableEq PEmpty)

local instance [Fintype A.Circle] [Fintype B.Circle] : Fintype (A.disjointUnion B).Circle :=
  inferInstanceAs (Fintype (A.Circle ⊕ B.Circle))

local instance [DecidableEq A.Circle] [DecidableEq B.Circle] :
    DecidableEq (A.disjointUnion B).Circle :=
  inferInstanceAs (DecidableEq (A.Circle ⊕ B.Circle))

local instance [Fintype A.Source] [Fintype B.Source] : Fintype (A.disjointUnion B).Source :=
  inferInstanceAs (Fintype (A.Source ⊕ B.Source))

local instance [DecidableEq A.Source] [DecidableEq B.Source] :
    DecidableEq (A.disjointUnion B).Source :=
  inferInstanceAs (DecidableEq (A.Source ⊕ B.Source))

local instance [Fintype A.Sink] [Fintype B.Sink] : Fintype (A.disjointUnion B).Sink :=
  inferInstanceAs (Fintype (A.Sink ⊕ B.Sink))

local instance [DecidableEq A.Sink] [DecidableEq B.Sink] :
    DecidableEq (A.disjointUnion B).Sink :=
  inferInstanceAs (DecidableEq (A.Sink ⊕ B.Sink))

local instance {C' : Type} [Finite C'] :
    IsEmpty (EndMark (DisorientedSmoothing.ofCircles C) (DisorientedSmoothing.ofCircles C')) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

variable {T M : DisorientedSmoothing} {P : DisorientedSurface M DisorientedSmoothing.empty}

local instance [Fintype T.Circle] [Fintype T.Source] [Fintype P.Region] :
    Fintype (P.insertPicture T).Region :=
  inferInstanceAs (Fintype ((T.Circle ⊕ T.Source × Bool) ⊕ P.Region))

local instance [DecidableEq T.Circle] [DecidableEq T.Source] [DecidableEq P.Region] :
    DecidableEq (P.insertPicture T).Region :=
  inferInstanceAs (DecidableEq ((T.Circle ⊕ T.Source × Bool) ⊕ P.Region))

local instance [Fintype T.Source] [Fintype T.Sink] [Fintype P.Seam] :
    Fintype (P.insertPicture T).Seam :=
  inferInstanceAs (Fintype ((T.Source ⊕ T.Sink) ⊕ P.Seam))

local instance [DecidableEq T.Source] [DecidableEq T.Sink] [DecidableEq P.Seam] :
    DecidableEq (P.insertPicture T).Seam :=
  inferInstanceAs (DecidableEq ((T.Source ⊕ T.Sink) ⊕ P.Seam))

local instance [Fintype T.Circle] [Fintype T.Source] :
    Fintype (DisorientedSurface.product T).Region :=
  inferInstanceAs (Fintype (T.Circle ⊕ T.Source × Bool))

local instance [DecidableEq T.Circle] [DecidableEq T.Source] :
    DecidableEq (DisorientedSurface.product T).Region :=
  inferInstanceAs (DecidableEq (T.Circle ⊕ T.Source × Bool))

local instance [Fintype T.Source] [Fintype T.Sink] : Fintype (DisorientedSurface.product T).Seam :=
  inferInstanceAs (Fintype (T.Source ⊕ T.Sink))

local instance [DecidableEq T.Source] [DecidableEq T.Sink] :
    DecidableEq (DisorientedSurface.product T).Seam :=
  inferInstanceAs (DecidableEq (T.Source ⊕ T.Sink))

variable {Y : DisorientedSurface T M} {d : Y.Region → ℕ}

local instance [Fintype Y.Region] : Fintype (Y.withDots d).Region :=
  inferInstanceAs (Fintype Y.Region)

local instance [DecidableEq Y.Region] : DecidableEq (Y.withDots d).Region :=
  inferInstanceAs (DecidableEq Y.Region)

local instance [Fintype Y.Seam] : Fintype (Y.withDots d).Seam := inferInstanceAs (Fintype Y.Seam)

local instance [DecidableEq Y.Seam] : DecidableEq (Y.withDots d).Seam :=
  inferInstanceAs (DecidableEq Y.Seam)

variable {b : Bool}

local instance : Fintype (seamDisc b).Region := inferInstanceAs (Fintype Bool)

local instance : DecidableEq (seamDisc b).Region := inferInstanceAs (DecidableEq Bool)

local instance : Fintype (seamDisc b).Seam := inferInstanceAs (Fintype Unit)

local instance : DecidableEq (seamDisc b).Seam := inferInstanceAs (DecidableEq Unit)

local instance : Fintype facingSeams.Region := inferInstanceAs (Fintype (Option Bool))

local instance : DecidableEq facingSeams.Region := inferInstanceAs (DecidableEq (Option Bool))

local instance : Fintype facingSeams.Seam := inferInstanceAs (Fintype Bool)

local instance : DecidableEq facingSeams.Seam := inferInstanceAs (DecidableEq Bool)

local instance : Fintype turnedSeams.Region := inferInstanceAs (Fintype (Option Bool))

local instance : DecidableEq turnedSeams.Region := inferInstanceAs (DecidableEq (Option Bool))

local instance : Fintype turnedSeams.Seam := inferInstanceAs (Fintype Bool)

local instance : DecidableEq turnedSeams.Seam := inferInstanceAs (DecidableEq Bool)

variable (k : Bool)

/-- The surface into a marked circle with one seam, the strand on the side `k` of the seam. -/
@[reducible] def toMarkedAt : DisorientedSurface one marked :=
  ofTable (Z := Unit) (K := Bool) (fun _ => ())
    (fun | inl _ => k | inr (inl c) => c.elim | inr (inr z) => z.2)
    (fun b => if b = k then 0 else 1)
    (fun | inl _ => none | inr (inl c) => c.elim | inr (inr z) => some z.2)
    (fun | none => inl () | some b => inr (inr ((), b)))
    (by unfold IsTable; cases k <;> decide +kernel)

/-- The surface out of a marked circle with one seam, the strand on the side `k` of the seam. -/
@[reducible] def ofMarkedAt : DisorientedSurface marked one :=
  ofTable (Z := Unit) (K := Bool) (fun _ => ())
    (fun | inl c => c.elim | inr (inl _) => k | inr (inr z) => z.2)
    (fun b => if b = k then 0 else 1)
    (fun | inl c => c.elim | inr (inl _) => none | inr (inr z) => some z.2)
    (fun | none => inr (inl ()) | some b => inr (inr ((), b)))
    (by unfold IsTable; cases k <;> decide +kernel)

/-- The product with a small closed seam, `k` the side of the product. -/
@[reducible] def seamCircleAt : DisorientedSurface one one :=
  ofTable (Z := Unit) (K := Bool) (fun m => isEmptyElim m)
    (fun | inl _ => k | inr (inl _) => k | inr (inr z) => z.2)
    (fun b => if b = k then -1 else 1)
    (fun | inl _ => (0 : Fin 4) | inr (inl _) => 1 | inr (inr z) => if z.2 then 2 else 3)
    ![inl (), inr (inl ()), inr (inr ((), true)), inr (inr ((), false))]
    (by unfold IsTable; cases k <;> decide +kernel)

/-- Two seams, one at each end, with the annulus between them on the side `k`. -/
@[reducible] def twoBendsAt : DisorientedSurface marked marked :=
  ofTable (Z := Bool) (K := Option Bool) (fun m => m.isRight)
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim
      | inr (inr (z, b)) => if b = k then none else some z)
    (fun r => if r = none then 0 else 1)
    (fun | inl c => c.elim | inr (inl c) => c.elim | inr (inr x) => x)
    (fun x => inr (inr x)) (by unfold IsTable; cases k <;> decide +kernel)

/-- The outside of a disc that crosses both seams of a product, seen from the other side of the
seams. -/
@[reducible] def besideFourFlip : DisorientedSurface marked (marked.disjointUnion fourMarks) :=
  ofTable (Z := Bool × Bool) (K := Option Bool)
    (fun
      | inl (inl _) => (true, true)
      | inl (inr _) => (false, false)
      | inr (inl (inl _)) => (true, false)
      | inr (inl (inr z)) => (z, true)
      | inr (inr (inl _)) => (false, true)
      | inr (inr (inr z)) => (!z, false))
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim PEmpty.elim PEmpty.elim
      | inr (inr ((z, p), b)) => if b then some (z != p) else none)
    (fun _ => 1)
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim PEmpty.elim PEmpty.elim
      | inr (inr ((z, p), b)) => if b then some (z != p) else none)
    (fun | none => inr (inr ((true, true), false)) | some q => inr (inr ((true, !q), true)))
    (by unfold IsTable; decide +kernel)

/-- The saddle that merges two circles to a marked one, the strand `true` on the side `k`. -/
@[reducible] def merging : DisorientedSurface two marked :=
  ofTable (Z := Unit) (K := Bool) (fun _ => ())
    (fun | inl (b : Bool) => b == k | inr (inl c) => c.elim | inr (inr z) => z.2)
    (fun _ => 0)
    (fun | inl (b : Bool) => (b == k, true) | inr (inl c) => c.elim | inr (inr z) => (z.2, false))
    (fun x => if x.2 then inl (x.1 == k) else inr (inr ((), x.1)))
    (by unfold IsTable; cases k <;> decide +kernel)

/-- Seams into a marked circle and out of it are a small closed seam on the product. -/
theorem toMarkedAt_ofMarkedAt :
    ((toMarkedAt k).comp (ofMarkedAt k)).IsHomeomorphic (seamCircleAt k) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ()) (φ' := fun _ => inl ())
    (ψ := Sum.elim id id) (ψ' := inl) ?_
  unfold IsGluing
  cases k <;> decide +kernel

/-- The same with a dot in the small disc. -/
theorem toMarkedAt_dot_ofMarkedAt :
    (((toMarkedAt k).withDots fun b : Bool => if b = k then 0 else 1).comp
      (ofMarkedAt k)).IsHomeomorphic
      ((seamCircleAt k).withDots fun b : Bool => if b = k then 0 else 1) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ()) (φ' := fun _ => inl ())
    (ψ := Sum.elim id id) (ψ' := inl) ?_
  unfold IsGluing
  cases k <;> decide +kernel

/-- A small seam in the hole of a product. -/
theorem besideDisc_seamDisc_at :
    (besideDisc.comp ((seamDisc (!k)).insertPicture one)).IsHomeomorphic (seamCircleAt k) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ()) (φ' := fun _ => inr (inr ()))
    (ψ := fun
      | inl _ => k
      | inr (inl _) => k
      | inr (inr (r : Bool)) => if r then !k else k)
    (ψ' := fun b : Bool => if b = k then inl () else inr (inr true)) ?_
  unfold IsGluing
  cases k <;> decide +kernel

/-- The same with a dot in the small disc. -/
theorem besideDisc_seamDisc_at_inside :
    (besideDisc.comp
      (((seamDisc (!k)).withDots fun b : Bool => if b then 1 else 0).insertPicture
        one)).IsHomeomorphic
      ((seamCircleAt k).withDots fun b : Bool => if b = k then 0 else 1) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ()) (φ' := fun _ => inr (inr ()))
    (ψ := fun
      | inl _ => k
      | inr (inl _) => k
      | inr (inr (r : Bool)) => if r then !k else k)
    (ψ' := fun b : Bool => if b = k then inl () else inr (inr true)) ?_
  unfold IsGluing
  cases k <;> decide +kernel

/-- The same with a dot beside the small disc. -/
theorem besideDisc_seamDisc_at_beside :
    (besideDisc.comp
      (((seamDisc (!k)).withDots fun b : Bool => if b then 0 else 1).insertPicture
        one)).IsHomeomorphic
      ((seamCircleAt k).withDots fun b : Bool => if b = k then 1 else 0) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ()) (φ' := fun _ => inr (inr ()))
    (ψ := fun
      | inl _ => k
      | inr (inl _) => k
      | inr (inr (r : Bool)) => if r then !k else k)
    (ψ' := fun b : Bool => if b = k then inl () else inr (inr true)) ?_
  unfold IsGluing
  cases k <;> decide +kernel

/-- The same with the dot on the product. -/
theorem besideDisc_dot_seamDisc_at :
    ((besideDisc.withDots fun _ => 1).comp ((seamDisc (!k)).insertPicture one)).IsHomeomorphic
      ((seamCircleAt k).withDots fun b : Bool => if b = k then 1 else 0) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ()) (φ' := fun _ => inr (inr ()))
    (ψ := fun
      | inl _ => k
      | inr (inl _) => k
      | inr (inr (r : Bool)) => if r then !k else k)
    (ψ' := fun b : Bool => if b = k then inl () else inr (inr true)) ?_
  unfold IsGluing
  cases k <;> decide +kernel

/-- A seam out of a marked circle and one into it are two bends. -/
theorem ofMarkedAt_toMarkedAt :
    ((ofMarkedAt k).comp (toMarkedAt k)).IsHomeomorphic (twoBendsAt k) := by
  refine comp_isHomeomorphic_of_check (φ := fun z => z.isRight)
    (φ' := fun z : Bool => if z then inr () else inl ())
    (ψ := Sum.elim (fun b : Bool => if b = k then none else some false)
      fun b : Bool => if b = k then none else some true)
    (ψ' := fun | none => inl k | some z => if z then inr (!k) else inl (!k)) ?_
  unfold IsGluing
  cases k <;> decide +kernel

/-- With the strand on the side of the fringe the two bends are those of `twoBends`. -/
theorem twoBendsAt_true : (twoBendsAt true).IsHomeomorphic twoBends :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl,
    fun p => by rcases p with c | c | ⟨z, b⟩ <;> first | exact c.elim | (cases b <;> rfl),
    fun _ => rfl, fun _ => rfl⟩

/-- From the other side turned seams in the hole are two bends. -/
theorem besideFourFlip_turned :
    (besideFourFlip.comp (turnedSeams.insertPicture marked)).IsHomeomorphic (twoBendsAt false) := by
  refine comp_isHomeomorphic_of_check
    (φ := fun | inl x => x.1 != x.2 | inr (inl _) => true | inr (inr s) => !s)
    (φ' := fun z : Bool => if z then inr (inr false) else inr (inr true))
    (ψ := fun
      | inl r => r
      | inr (inl (inl c)) => c.elim
      | inr (inl (inr x)) => if x.2 then some true else none
      | inr (inr r) => Option.map (fun s => !s) r)
    (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- From the other side facing seams in the hole are the product. -/
theorem besideFourFlip_facing :
    (besideFourFlip.comp (facingSeams.insertPicture marked)).IsHomeomorphic
      (DisorientedSurface.product marked) := by
  refine comp_isHomeomorphic_of_check (φ := fun
      | inl x => if x.1 then inl () else inr ()
      | inr (inl m) => m
      | inr (inr (z : Bool)) => if z then inl () else inr ())
    (φ' := fun m => inr (inr m.isLeft))
    (ψ := fun
      | inl r => inr ((), r.isSome)
      | inr (inl r) => r
      | inr (inr r) => inr ((), r.isNone))
    (ψ' := fun | inl c => c.elim | inr x => if x.2 then inr (inr none) else inl none) ?_
  unfold IsGluing
  decide +kernel

/-- A disc on the circle of the curl, then the merging, is the seam beside the strand. -/
theorem cup_merging : (cup.comp (merging k)).IsHomeomorphic (toMarkedAt k) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ()) (φ' := fun _ => inr ())
    (ψ := Sum.elim (fun b : Bool => b == k) id) (ψ' := inr) ?_
  unfold IsGluing
  cases k <;> decide +kernel

/-- The same with a dot on the disc. -/
theorem cup_dot_merging :
    ((cup.withDots fun b : Bool => if b then 0 else 1).comp (merging k)).IsHomeomorphic
      ((toMarkedAt k).withDots fun b : Bool => if b = k then 0 else 1) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ()) (φ' := fun _ => inr ())
    (ψ := Sum.elim (fun b : Bool => b == k) id) (ψ' := inr) ?_
  unfold IsGluing
  cases k <;> decide +kernel

/-- A dot on the strand beside the disc is a dot on the annulus. -/
theorem cup_dot_strand :
    ((annulus.withDots fun _ => 1).comp cup).IsHomeomorphic
      (cup.withDots fun b : Bool => if b then 1 else 0) := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim id id) (φ' := PEmpty.elim)
    (ψ := Sum.elim (fun _ => true) id) (ψ' := inr) ?_
  unfold IsGluing
  decide +kernel

section algebra

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The unit that a small closed seam costs, the product on its side `k`. -/
def seamUnit (ω : Rˣ) : Rˣ := if k then ω⁻¹ else ω

/-- A seam out of a marked circle and one into it are a unit times the product. -/
theorem ofMarkedAt_comp_toMarkedAt :
    (DisCob.ofSurface (ofMarkedAt k) : (DisCob.of marked : DisCob R ω) ⟶ DisCob.of one) ≫
        DisCob.ofSurface (toMarkedAt k) =
      (seamUnit k ω : R) • 𝟙 _ := by
  rw [ofSurface_comp (ofMarkedAt_toMarkedAt k)]
  cases k
  · have h := congrArg (fun z => (DisCob.ofSurface besideFourFlip :
        (DisCob.of marked : DisCob R ω) ⟶ DisCob.of (marked.disjointUnion fourMarks)) ≫ z)
      (ofSurface_insertPicture_eq (ω := ω) (P := facingSeams) (Q := turnedSeams)
        (a := ((ω⁻¹ : Rˣ) : R)) (by simp [localRelations]) marked)
    simp only [Linear.comp_smul] at h
    rw [ofSurface_comp besideFourFlip_facing, ofSurface_comp besideFourFlip_turned,
      DisCob.ofSurface_product] at h
    rw [h, smul_smul]
    simp [seamUnit]
  · refine (congrArg DisCob.ofCobordism (Quotient.sound twoBendsAt_true)).trans ?_
    refine ((ofSurface_comp ofMarked_toMarked).symm.trans ofMarked_comp_toMarked).trans ?_
    simp [seamUnit]

/-- A small closed seam in a product is a unit. -/
theorem toMarkedAt_comp_ofMarkedAt :
    (DisCob.ofSurface (toMarkedAt k) : (DisCob.of one : DisCob R ω) ⟶ DisCob.of marked) ≫
        DisCob.ofSurface (ofMarkedAt k) =
      (seamUnit k ω : R) • 𝟙 _ := by
  rw [ofSurface_comp (toMarkedAt_ofMarkedAt k), ← ofSurface_comp (besideDisc_seamDisc_at k),
    ofSurface_insertPicture_eq (Q := disc) (a := (seamUnit k ω : R))
      (by cases k <;> simp [seamUnit, localRelations]),
    Linear.comp_smul, ofSurface_comp besideDisc_disc, DisCob.ofSurface_product]

/-- In a product a dot in a small seam disc is the price times one outside. -/
theorem seamCircleAt_dot :
    (DisCob.ofSurface ((seamCircleAt k).withDots fun b : Bool => if b = k then 0 else 1) :
        (DisCob.of one : DisCob R ω) ⟶ DisCob.of one) =
      kinkDotCoeff R ω (!k) •
        DisCob.ofSurface ((seamCircleAt k).withDots fun b : Bool => if b = k then 1 else 0) := by
  rw [← ofSurface_comp (besideDisc_seamDisc_at_inside k),
    ← ofSurface_comp (besideDisc_seamDisc_at_beside k), ← Linear.comp_smul]
  refine congrArg _ ?_
  cases k
  · exact ofSurface_insertPicture_eq (ω := ω)
      (P := (seamDisc true).withDots fun r : Bool => if r then 1 else 0)
      (Q := (seamDisc true).withDots fun r : Bool => if r then 0 else 1)
      (by simp [localRelations, kinkDotCoeff]) one
  · have hω : (ω : R) ^ 2 * ((ω⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, ω.mul_inv, one_pow]
    refine Eq.symm ((congrArg ((ω : R) ^ 2 • ·) (ofSurface_insertPicture_eq (ω := ω)
      (P := (seamDisc false).withDots fun r : Bool => if r then 0 else 1)
      (Q := (seamDisc false).withDots fun r : Bool => if r then 1 else 0)
      (a := ((ω⁻¹ : Rˣ) : R) ^ 2) (by simp [localRelations]) one)).trans ?_)
    exact (smul_smul _ _ _).trans ((congrArg (· • _) hω).trans (one_smul R _))

/-- A dot on the disc at a seam into a marked circle is the price times one on the strand. -/
theorem toMarkedAt_dot :
    (DisCob.ofSurface ((toMarkedAt k).withDots fun b : Bool => if b = k then 0 else 1) :
        (DisCob.of one : DisCob R ω) ⟶ DisCob.of marked) =
      kinkDotCoeff R ω (!k) •
        (DisCob.ofSurface (annulus.withDots fun _ => 1) ≫ DisCob.ofSurface (toMarkedAt k)) := by
  have hu : (DisCob.ofSurface ((toMarkedAt k).withDots fun b : Bool => if b = k then 0 else 1) :
        (DisCob.of one : DisCob R ω) ⟶ DisCob.of marked) ≫ DisCob.ofSurface (ofMarkedAt k) =
      (seamUnit k ω : R) •
        (kinkDotCoeff R ω (!k) • DisCob.ofSurface (annulus.withDots fun _ => 1)) := by
    rw [ofSurface_comp (toMarkedAt_dot_ofMarkedAt k), seamCircleAt_dot,
      ← ofSurface_comp (besideDisc_dot_seamDisc_at k),
      ofSurface_insertPicture_eq (Q := disc) (a := (seamUnit k ω : R))
        (by cases k <;> simp [seamUnit, localRelations]),
      Linear.comp_smul, ofSurface_comp besideDisc_dot_disc, smul_comm]
  have h := congrArg (fun z => ((seamUnit k ω)⁻¹ : Rˣ).val • (z ≫ (DisCob.ofSurface (toMarkedAt k) :
      (DisCob.of one : DisCob R ω) ⟶ DisCob.of marked))) hu
  simpa only [Category.assoc, ofMarkedAt_comp_toMarkedAt, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, smul_smul, Units.inv_mul, one_smul, Units.inv_mul_cancel_left] using h

/-- The merging cut at the neck of the circle of the curl. -/
theorem merging_eq :
    (DisCob.ofSurface (merging k) : (DisCob.of two : DisCob R ω) ⟶ DisCob.of marked) =
      (DisCob.ofSurface (cap.withDots fun b : Bool => if b then 0 else 1) +
          kinkDotCoeff R ω (!k) •
            (DisCob.ofSurface cap ≫ DisCob.ofSurface (annulus.withDots fun _ => 1))) ≫
        DisCob.ofSurface (toMarkedAt k) := by
  refine (Category.id_comp _).symm.trans ?_
  rw [← neck]
  simp only [Preadditive.add_comp, Category.assoc, ofSurface_comp (cup_merging k),
    ofSurface_comp (cup_dot_merging k), toMarkedAt_dot, Linear.comp_smul, Linear.smul_comp]

/-- The two terms of the map that adds a positive curl with the price `r`, followed by the
saddle, leave the difference of the prices. -/
theorem twoTerms_comp_merging (r : R) :
    ((DisCob.ofSurface (cup.withDots fun b : Bool => if b then 0 else 1) -
          r • (DisCob.ofSurface (annulus.withDots fun _ => 1) ≫ DisCob.ofSurface cup) :
        (DisCob.of one : DisCob R ω) ⟶ DisCob.of two)) ≫ DisCob.ofSurface (merging k) =
      (kinkDotCoeff R ω (!k) - r) •
        (DisCob.ofSurface (annulus.withDots fun _ => 1) ≫ DisCob.ofSurface (toMarkedAt k)) := by
  simp only [Preadditive.sub_comp, Linear.smul_comp, Category.assoc,
    ofSurface_comp (cup_merging k), ofSurface_comp (cup_dot_merging k), toMarkedAt_dot, sub_smul]

/-- **The positive curl cancels**: with the price the two terms have a left inverse whose
complement a unit multiple of the saddle maps isomorphically to the marked circle. -/
theorem exists_retraction (σ : Rˣ) :
    let ι : (DisCob.of one : DisCob R ω) ⟶ DisCob.of two :=
      DisCob.ofSurface (cup.withDots fun b : Bool => if b then 0 else 1) -
        kinkDotCoeff R ω (!k) •
          (DisCob.ofSurface (annulus.withDots fun _ => 1) ≫ DisCob.ofSurface cup)
    let d : (DisCob.of two : DisCob R ω) ⟶ DisCob.of marked :=
      (σ : R) • DisCob.ofSurface (merging k)
    ∃ (g : DisCob.of two ⟶ DisCob.of one) (h : DisCob.of marked ⟶ DisCob.of two),
      ι ≫ g = 𝟙 _ ∧ ι ≫ d = 0 ∧ h ≫ d = 𝟙 _ ∧ g ≫ ι + d ≫ h = 𝟙 _ := by
  intro ι d
  obtain ⟨h₀, h₁, h₂⟩ := sphereBeside_values (R := R) (ω := ω)
  let p : (DisCob.of two : DisCob R ω) ⟶ DisCob.of one := DisCob.ofSurface cap
  let p' : (DisCob.of two : DisCob R ω) ⟶ DisCob.of one :=
    DisCob.ofSurface (cap.withDots fun b : Bool => if b then 0 else 1)
  let i₀ : (DisCob.of one : DisCob R ω) ⟶ DisCob.of two := DisCob.ofSurface cup
  let i₁ : (DisCob.of one : DisCob R ω) ⟶ DisCob.of two :=
    DisCob.ofSurface (cup.withDots fun b : Bool => if b then 0 else 1)
  let X : (DisCob.of one : DisCob R ω) ⟶ DisCob.of one :=
    DisCob.ofSurface (annulus.withDots fun _ => 1)
  let u : (DisCob.of marked : DisCob R ω) ⟶ DisCob.of one := DisCob.ofSurface (ofMarkedAt k)
  let v : (DisCob.of one : DisCob R ω) ⟶ DisCob.of marked := DisCob.ofSurface (toMarkedAt k)
  let c : R := kinkDotCoeff R ω (!k)
  let a : Rˣ := seamUnit k ω
  have e₁ : i₀ ≫ p = 0 := (ofSurface_comp cup_cap).trans h₀
  have e₂ : i₀ ≫ p' = 𝟙 _ := (ofSurface_comp cup_cap_dot).trans h₁
  have e₃ : i₁ ≫ p = 𝟙 _ := (ofSurface_comp cup_dot_cap).trans h₁
  have hd : d = (σ : R) • ((p' + c • (p ≫ X)) ≫ v) := congrArg ((σ : R) • ·) (merging_eq k)
  have hι : ι = i₁ - c • (X ≫ i₀) := rfl
  have huv : u ≫ v = (a : R) • 𝟙 _ := ofMarkedAt_comp_toMarkedAt k
  have hvu : v ≫ u = (a : R) • 𝟙 _ := toMarkedAt_comp_ofMarkedAt k
  refine ⟨p, ((σ⁻¹ * a⁻¹ : Rˣ) : R) • (u ≫ i₀), ?_, ?_, ?_, ?_⟩
  · rw [hι, Preadditive.sub_comp, Linear.smul_comp, Category.assoc, e₁, e₃, Limits.comp_zero,
      smul_zero, sub_zero]
  · show ι ≫ ((σ : R) • DisCob.ofSurface (merging k)) = 0
    rw [Linear.comp_smul, twoTerms_comp_merging, sub_self, zero_smul, smul_zero]
  · rw [hd]
    simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, Category.assoc]
    rw [← Category.assoc i₀, Preadditive.comp_add, e₂, Linear.comp_smul, ← Category.assoc i₀,
      e₁, Limits.zero_comp, smul_zero, add_zero, Category.id_comp, huv, smul_smul]
    simp [mul_comm]
  · rw [hd]
    simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, Category.assoc]
    rw [← Category.assoc v, hvu, Linear.smul_comp, Category.id_comp, Linear.comp_smul, smul_smul]
    rw [show ((σ⁻¹ * a⁻¹ : Rˣ) : R) * (σ : R) * (a : R) = 1 by simp [mul_comm],
      one_smul, hι, ← neck]
    simp only [Preadditive.comp_sub, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, p, p', i₀, i₁, c]
    abel

end algebra

end ClarkMorrisonWalker.CurlMerge

end
