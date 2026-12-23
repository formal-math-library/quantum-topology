/-
The saddle of a curl, carried to a seamless saddle by a circle turned round.
-/
import Canon.Lemmas.ClarkMorrisonWalker.AddCircles
import Canon.Lemmas.ClarkMorrisonWalker.CurlMerge
import Canon.Lemmas.ClarkMorrisonWalker.LabelledSurface

/-!
# A circle turned round before the saddle of a curl

An annulus with one seam parallel to its ends turns the orientation of a circle round; the one
with the fringe on the other side is its inverse.  So the saddle that merges two circles into a
marked one is, up to this annulus and a seam out of the marked circle, the saddle without seams.

## Main results

* `ClarkMorrisonWalker.CurlFlip.flipIso`, `ClarkMorrisonWalker.CurlFlip.markedEquiv`.
* `ClarkMorrisonWalker.CurlFlip.pants_comp_toMarkedAt`.
-/

noncomputable section

namespace ClarkMorrisonWalker.CurlFlip

open CategoryTheory Sum DisorientedSurface SplitSlide CurlPictures CurlMerge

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

variable (k : Bool)

/-- The saddle without seams that merges two circles. -/
@[reducible] def pants : DisorientedSurface two one :=
  ofTable (Z := PEmpty) (K := Unit) noSeam (fun _ => ()) (fun _ => -1)
    (fun | inl (b : Bool) => some b | inr (inl _) => none | inr (inr z) => z.1.elim)
    (fun | none => inr (inl ()) | some b => inl b) (by unfold IsTable; decide +kernel)

/-- An annulus with one seam parallel to its ends, the lower end on the side `k` of the seam. -/
@[reducible] def oneFlip : DisorientedSurface one one :=
  ofTable (Z := Unit) (K := Bool) (fun m => isEmptyElim m)
    (fun | inl _ => k | inr (inl _) => !k | inr (inr z) => z.2)
    (fun _ => 0)
    (fun | inl _ => (k, true) | inr (inl _) => (!k, true) | inr (inr z) => (z.2, false))
    (fun x => if x.2 then (if x.1 = k then inl () else inr (inl ())) else inr (inr ((), x.1)))
    (by unfold IsTable; cases k <;> decide +kernel)

/-- The annulus with one seam on the circle `false`, beside an annulus without seams on the circle
`true`. -/
@[reducible] def twoFlip : DisorientedSurface two two :=
  ofTable (Z := Unit) (K := Option Bool) (fun m => isEmptyElim m)
    (fun
      | inl (b : Bool) => if b then none else some k
      | inr (inl (b : Bool)) => if b then none else some (!k)
      | inr (inr z) => some z.2)
    (fun _ => 0)
    (fun
      | inl (b : Bool) => if b then inl true else inr (k, true)
      | inr (inl (b : Bool)) => if b then inl false else inr (!k, true)
      | inr (inr z) => inr (z.2, false))
    (fun
      | inl b => if b then inl true else inr (inl true)
      | inr x => if x.2 then (if x.1 = k then inl false else inr (inl false))
          else inr (inr ((), x.1)))
    (by unfold IsTable; cases k <;> decide +kernel)

/-- The saddle without seams with a seam parallel to the lower end on the circle `false`, that
end on the side `!k`. -/
@[reducible] def seamedPants : DisorientedSurface two one :=
  ofTable (Z := Unit) (K := Bool) (fun m => isEmptyElim m)
    (fun | inl (b : Bool) => b == k | inr (inl _) => k | inr (inr z) => z.2)
    (fun b => if b = k then -1 else 0)
    (fun
      | inl (b : Bool) => some (b, true)
      | inr (inl _) => none
      | inr (inr z) => some (z.2, false))
    (fun
      | none => inr (inl ())
      | some x => if x.2 then inl x.1 else inr (inr ((), x.1)))
    (by unfold IsTable; cases k <;> decide +kernel)

/-- The annulus with one seam is a seam into a marked circle followed by one out of it from the
other side. -/
theorem toMarkedAt_ofMarkedAt_not :
    ((toMarkedAt k).comp (ofMarkedAt (!k))).IsHomeomorphic (oneFlip k) := by
  refine comp_isHomeomorphic_of_check (φ := fun _ => ()) (φ' := fun _ => inl ())
    (ψ := Sum.elim id id) (ψ' := inl) ?_
  unfold IsGluing
  cases k <;> decide +kernel

/-- The merging followed by a seam out of the marked circle is the circle turned round and the
saddle without seams. -/
theorem merging_ofMarkedAt :
    ((merging k).comp (ofMarkedAt k)).IsHomeomorphic (seamedPants k) ∧
      ((twoFlip (!k)).comp pants).IsHomeomorphic (seamedPants k) := by
  refine ⟨comp_isHomeomorphic_of_check (φ := fun _ => ()) (φ' := fun _ => inl ())
    (ψ := Sum.elim id id) (ψ' := inl) ?_, comp_isHomeomorphic_of_check (φ := fun _ => ())
    (φ' := fun _ => inl ()) (ψ := Sum.elim (fun r => r.getD k) fun _ => k)
    (ψ' := fun r => inl (some r)) ?_⟩ <;>
  · unfold IsGluing
    cases k <;> decide +kernel

/-- Two circles as one circle with one more beside it, the circle `false` first. -/
def twoCircles : SmoothingIso (one.addCircles Unit) two where
  circle :=
    { toFun := fun x => x.isRight
      invFun := fun b : Bool => if b then inr () else inl ()
      left_inv := fun x => by rcases x with ⟨⟩ | ⟨⟩ <;> rfl
      right_inv := fun b => by cases b <;> rfl }
  source := Equiv.refl PEmpty
  sink := Equiv.refl PEmpty
  interval_source s := s.elim

/-- The annulus with one seam, with an annulus beside it. -/
theorem addCircles_oneFlip :
    (((oneFlip k).addCircles Unit).carry twoCircles twoCircles).IsHomeomorphic (twoFlip k) := by
  refine ⟨Equiv.refl _, (Equiv.optionEquivSumPUnit Bool).symm, fun m => isEmptyElim m,
    ?_, ?_, ?_⟩
  · rintro (b | b | ⟨z, b⟩)
    · revert b; cases k <;> decide +kernel
    · revert b; cases k <;> decide +kernel
    · rfl
  · rintro (b | ⟨⟩) <;> rfl
  · rintro (b | ⟨⟩) <;> rfl

/-- A disc beside a circle and the saddle without seams is the product. -/
theorem cup_pants : (cup.comp pants).IsHomeomorphic (annulus) := by
  refine DisorientedSurface.comp_isHomeomorphic_of_check
    (φ := Sum.elim PEmpty.elim PEmpty.elim) (φ' := PEmpty.elim)
    (ψ := fun _ => ()) (ψ' := fun _ => inr ()) ?_
  unfold DisorientedSurface.IsGluing
  decide +kernel

/-- The annulus on one circle is its product. -/
theorem annulus_isHomeomorphic : annulus.IsHomeomorphic (DisorientedSurface.product one) := by
  refine ⟨⟨PEmpty.elim, fun m => m.elim PEmpty.elim PEmpty.elim, fun z => z.elim,
      fun m => m.elim PEmpty.elim PEmpty.elim⟩,
    ⟨fun _ => inl (), fun _ => (), fun _ => rfl,
      fun r => by rcases r with ⟨⟩ | r; exacts [rfl, r.1.elim]⟩,
    fun m => isEmptyElim m, ?_, fun _ => rfl, fun _ => rfl⟩
  rintro (c | c | ⟨z, -⟩)
  exacts [rfl, rfl, z.elim]

section algebra

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The units of small seams on the two sides cancel. -/
theorem seamUnit_mul_not : seamUnit k ω * seamUnit (!k) ω = 1 := by
  cases k <;> simp [seamUnit]

/-- The annulus with a seam, and the one with the fringe on the other side. -/
theorem oneFlip_comp :
    (DisCob.ofSurface (oneFlip k) : (DisCob.of one : DisCob R ω) ⟶ DisCob.of one) ≫
      DisCob.ofSurface (oneFlip (!k)) = 𝟙 _ := by
  rw [← ofSurface_comp (toMarkedAt_ofMarkedAt_not k),
    ← ofSurface_comp (toMarkedAt_ofMarkedAt_not (!k)), Bool.not_not, Category.assoc,
    reassoc_of% (ofMarkedAt_comp_toMarkedAt (!k)), Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, toMarkedAt_comp_ofMarkedAt,
    smul_smul, ← Units.val_mul, mul_comm, seamUnit_mul_not, Units.val_one, one_smul]

/-- Two circles, one of them turned round and back. -/
theorem twoFlip_comp :
    (DisCob.ofSurface (twoFlip k) : (DisCob.of two : DisCob R ω) ⟶ DisCob.of two) ≫
      DisCob.ofSurface (twoFlip (!k)) = 𝟙 _ := by
  have e : ∀ l, (DisCob.ofSurface (twoFlip l) : (DisCob.of two : DisCob R ω) ⟶ DisCob.of two) =
      (DisCob.smoothingIso twoCircles).inv ≫
        (DisCob.addCirclesFunctor R ω Unit).map (DisCob.ofSurface (oneFlip l)) ≫
          (DisCob.smoothingIso twoCircles).hom := fun l => by
    rw [DisCob.addCirclesFunctor_ofSurface, ← DisCob.ofSurface_carry]
    exact congrArg DisCob.ofCobordism (Quotient.sound (addCircles_oneFlip l).symm)
  rw [e, e, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
    oneFlip_comp]
  exact ((congrArg (fun z => (DisCob.smoothingIso twoCircles).inv ≫ z ≫
    (DisCob.smoothingIso twoCircles).hom) ((DisCob.addCirclesFunctor R ω Unit).map_id _)).trans
    (congrArg ((DisCob.smoothingIso twoCircles).inv ≫ ·) (Category.id_comp _))).trans
      (Iso.inv_hom_id _)

/-- Two circles, the circle `false` turned round. -/
def flipIso : (DisCob.of two : DisCob R ω) ≅ DisCob.of two where
  hom := DisCob.ofSurface (twoFlip k)
  inv := DisCob.ofSurface (twoFlip (!k))
  hom_inv_id := twoFlip_comp k
  inv_hom_id := by simpa using twoFlip_comp (R := R) (ω := ω) (!k)

/-- A circle and a marked circle, by a seam on the side `k` and a unit. -/
def markedEquiv (c : Rˣ) : (DisCob.of one : DisCob R ω) ≅ DisCob.of marked where
  hom := (c : R) • DisCob.ofSurface (toMarkedAt k)
  inv := ((c * seamUnit k ω)⁻¹ : Rˣ).val • DisCob.ofSurface (ofMarkedAt k)
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, toMarkedAt_comp_ofMarkedAt, smul_smul, smul_smul,
      ← Units.val_mul, ← Units.val_mul, mul_comm c, mul_assoc, inv_mul_cancel, Units.val_one,
      one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, ofMarkedAt_comp_toMarkedAt, smul_smul, smul_smul,
      ← Units.val_mul, ← Units.val_mul, mul_assoc, inv_mul_cancel, Units.val_one, one_smul]

/-- **The merging is the saddle without seams**: turn the circle of the curl round before the
merging; this is the saddle without seams and a seam into the marked circle, up to a unit. -/
theorem pants_comp_toMarkedAt :
    (DisCob.ofSurface pants : (DisCob.of two : DisCob R ω) ⟶ DisCob.of one) ≫
        DisCob.ofSurface (toMarkedAt k) =
      (seamUnit k ω : R) • ((flipIso k).hom ≫ DisCob.ofSurface (merging k)) := by
  have h : (DisCob.ofSurface (merging k) : (DisCob.of two : DisCob R ω) ⟶ DisCob.of marked) ≫
      DisCob.ofSurface (ofMarkedAt k) =
      (flipIso k).inv ≫ DisCob.ofSurface pants :=
    (ofSurface_comp (merging_ofMarkedAt k).1).trans
      (ofSurface_comp (merging_ofMarkedAt k).2).symm
  have h' := congrArg (fun z => (flipIso k).hom ≫ z ≫ DisCob.ofSurface (toMarkedAt k)) h
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ofMarkedAt_comp_toMarkedAt, Linear.comp_smul,
    Category.comp_id] at h'
  exact h'.symm

end algebra

end ClarkMorrisonWalker.CurlFlip

end
