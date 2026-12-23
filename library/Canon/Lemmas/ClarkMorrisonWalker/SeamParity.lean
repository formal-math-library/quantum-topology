/-
The value of closed disoriented surfaces that counts seams modulo two.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ClosedValue
import Mathlib.Algebra.DualNumber

/-!
# Seams of closed surfaces modulo two

Over a field with two elements extended by a unit `u` with `u * u = 1`, a closed surface has the
value of its components times `u` to the number of its seams.  Reconnecting two seam arcs changes
the number of seams by one, so this value kills the local relations whenever the parameter goes to
`u`.  Over the Gaussian integers `i` goes to `1 + ε`, so multiples of the empty surface by `1 + i`
do not vanish.

## Main results

* `ClarkMorrisonWalker.natCard_joined_seams`: the seams of a glued closed surface;
* `ClarkMorrisonWalker.DisCob.map_eq_zero_of_smul_id`: a scalar killing the empty surface maps to
  zero;
* `ClarkMorrisonWalker.DisCob.one_add_gaussianI_smul_id_ne_zero`.
-/

namespace ClarkMorrisonWalker

open Sum CategoryTheory

section count

variable {S K F G : Type} [Finite S] [Finite F] [Finite G]

/-- Two families of seams meet at marks. -/
def SeamMeet (p : S ⊕ K → F) (q : S ⊕ K → G) (x y : F ⊕ G) : Prop :=
  ∃ m, x = inl (p m) ∧ y = inr (q m)

/-- The seams of two families glued at the marks: seams with a source in either family are the
orbits of the permutation of the sources that follows one family and then the other. -/
theorem natCard_joined_seams (p : S ⊕ K → F) (q : S ⊕ K → G) (e : S ≃ K) (e' : K ≃ S)
    (hp : ∀ s, p (inr (e s)) = p (inl s)) (hq : ∀ t, q (inl (e' t)) = q (inr t))
    (ip : Function.Injective (p ∘ inl)) (iq : Function.Injective (q ∘ inl)) :
    Nat.card (Quot (SeamMeet p q)) + 2 * Nat.card S =
      Nat.card F + Nat.card G + Nat.card (Orbit (e.trans e')) := by
  classical
  let L := {z : F // z ∉ Set.range (p ∘ inl)}
  let L' := {z : G // z ∉ Set.range (q ∘ inl)}
  let toQ : F ⊕ G → Orbit (e.trans e') ⊕ (L ⊕ L') := Sum.elim
    (fun z => if h : z ∈ Set.range (p ∘ inl) then inl (Quot.mk _ h.choose) else inr (inl ⟨z, h⟩))
    fun z => if h : z ∈ Set.range (q ∘ inl) then inl (Quot.mk _ h.choose) else inr (inr ⟨z, h⟩)
  have hto : ∀ s, toQ (inl (p (inl s))) = inl (Quot.mk _ s) := fun s => by
    have h : p (inl s) ∈ Set.range (p ∘ inl) := ⟨s, rfl⟩
    exact (dif_pos h).trans (congrArg (inl ∘ Quot.mk _) (ip h.choose_spec))
  have hto' : ∀ s, toQ (inr (q (inl s))) = inl (Quot.mk _ s) := fun s => by
    have h : q (inl s) ∈ Set.range (q ∘ inl) := ⟨s, rfl⟩
    exact (dif_pos h).trans (congrArg (inl ∘ Quot.mk _) (iq h.choose_spec))
  have join : ∀ m, Quot.mk (SeamMeet p q) (inl (p m)) = Quot.mk _ (inr (q m)) :=
    fun m => Quot.sound ⟨m, rfl, rfl⟩
  let E : Quot (SeamMeet p q) ≃ Orbit (e.trans e') ⊕ (L ⊕ L') :=
    { toFun := Quot.lift toQ (by
        rintro _ _ ⟨s | t, rfl, rfl⟩
        · exact (hto s).trans (hto' s).symm
        · rw [← e.apply_symm_apply t, hp, hto, ← hq, hto']
          exact congrArg inl (Quot.sound (by simp [Equiv.trans_apply])))
      invFun := Sum.elim
        (Quot.lift (fun s => Quot.mk _ (inl (p (inl s)))) (by
          rintro s _ rfl
          show Quot.mk _ (inl (p (inl s))) = Quot.mk _ (inl (p (inl (e' (e s)))))
          rw [← hp, join, join, hq]))
        (Sum.elim (fun z => Quot.mk _ (inl z.1)) fun z => Quot.mk _ (inr z.1))
      left_inv := by
        rintro ⟨z | z⟩
        · by_cases h : z ∈ Set.range (p ∘ inl)
          · obtain ⟨s, rfl⟩ := h
            simp only [Function.comp_apply, hto, Sum.elim_inl]
          · have h' : toQ (inl z) = inr (inl ⟨z, h⟩) := dif_neg h
            show Sum.elim _ _ (toQ (inl z)) = _
            rw [h']
            rfl
        · by_cases h : z ∈ Set.range (q ∘ inl)
          · obtain ⟨s, rfl⟩ := h
            simp only [Function.comp_apply, hto', Sum.elim_inl]
            exact join (inl s)
          · have h' : toQ (inr z) = inr (inr ⟨z, h⟩) := dif_neg h
            show Sum.elim _ _ (toQ (inr z)) = _
            rw [h']
            rfl
      right_inv := by
        rintro (q | (⟨z, h⟩ | ⟨z, h⟩))
        · induction q using Quot.ind with
          | mk s => exact hto s
        · exact dif_neg h
        · exact dif_neg h }
  have c : ∀ {H : Type} [Finite H] (f : S → H) (_ : Function.Injective f),
      Nat.card H = Nat.card S + Nat.card {z // z ∉ Set.range f} := fun {H} _ f hf => by
    rw [← Nat.card_sum]
    exact Nat.card_congr (((Equiv.ofInjective f hf).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl fun z => z ∈ Set.range f)).symm
  rw [Nat.card_congr E, Nat.card_sum, Nat.card_sum, c _ ip, c _ iq]
  ring

end count

namespace DisorientedSurface

variable {U T M : DisorientedSmoothing}

theorem exists_upperExit (f : DisorientedSurface DisorientedSmoothing.empty T) (s : T.Source) :
    ∃ t, f.seamOf (inr (inr t)) = f.seamOf (inr (inl s)) := by
  obtain ⟨(m | m) | (m | m), h, hm⟩ := f.exists_mark (m := inr (inl s)) false
  exacts [m.elim, m.elim, absurd hm (by simp [EndMark.isEntry]), ⟨m, h⟩]

theorem exists_lowerExit (b : DisorientedSurface U DisorientedSmoothing.empty) (t : U.Sink) :
    ∃ s, b.seamOf (inl (inl s)) = b.seamOf (inl (inr t)) := by
  obtain ⟨(m | m) | (m | m), h, hm⟩ := b.exists_mark (m := inl (inr t)) false
  exacts [⟨m, h⟩, absurd hm (by simp [EndMark.isEntry]), m.elim, m.elim]

/-- The sink at the other end of the seam of a source on the upper end. -/
noncomputable def upperExit (f : DisorientedSurface DisorientedSmoothing.empty T) :
    T.Source ≃ T.Sink :=
  Equiv.ofBijective (fun s => (f.exists_upperExit s).choose) ⟨fun x y h => by
      have hx := (f.exists_upperExit x).choose_spec
      have hy := (f.exists_upperExit y).choose_spec
      rw [show (f.exists_upperExit x).choose = (f.exists_upperExit y).choose from h] at hx
      exact Sum.inl.inj (Sum.inr.inj (f.eq_of_seamOf_eq (hx.symm.trans hy) rfl)),
    fun t => by
      obtain ⟨(m | m) | (m | m), h, hm⟩ := f.exists_mark (m := inr (inr t)) true
      · exact m.elim
      · exact m.elim
      · exact ⟨m, Sum.inr.inj (Sum.inr.inj (f.eq_of_seamOf_eq
          ((f.exists_upperExit m).choose_spec.trans h) rfl))⟩
      · simp [EndMark.isEntry] at hm⟩

/-- A source and its exit lie on one seam. -/
theorem seamOf_upperExit (f : DisorientedSurface DisorientedSmoothing.empty T) (s : T.Source) :
    f.seamOf (inr (inr (f.upperExit s))) = f.seamOf (inr (inl s)) :=
  (f.exists_upperExit s).choose_spec

/-- The source at the other end of the seam of a sink on the lower end. -/
noncomputable def lowerExit (b : DisorientedSurface U DisorientedSmoothing.empty) :
    U.Sink ≃ U.Source :=
  Equiv.ofBijective (fun t => (b.exists_lowerExit t).choose) ⟨fun x y h => by
      have hx := (b.exists_lowerExit x).choose_spec
      have hy := (b.exists_lowerExit y).choose_spec
      rw [show (b.exists_lowerExit x).choose = (b.exists_lowerExit y).choose from h] at hx
      exact Sum.inr.inj (Sum.inl.inj (b.eq_of_seamOf_eq (hx.symm.trans hy) rfl)),
    fun s => by
      obtain ⟨(m | m) | (m | m), h, hm⟩ := b.exists_mark (m := inl (inl s)) true
      · simp [EndMark.isEntry] at hm
      · exact ⟨m, Sum.inl.inj (Sum.inl.inj (b.eq_of_seamOf_eq
          ((b.exists_lowerExit m).choose_spec.trans h) rfl))⟩
      · exact m.elim
      · exact m.elim⟩

/-- A sink and its exit lie on one seam. -/
theorem seamOf_lowerExit (b : DisorientedSurface U DisorientedSmoothing.empty) (t : U.Sink) :
    b.seamOf (inl (inl (b.lowerExit t))) = b.seamOf (inl (inr t)) :=
  (b.exists_lowerExit t).choose_spec

variable (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion M))
  (b : DisorientedSurface U DisorientedSmoothing.empty)
  (P : DisorientedSurface M DisorientedSmoothing.empty)

/-- The seams of a picture beside a product under a surface are those of the two. -/
def innerSeamEquiv : ((insertPicture U P).comp b).Seam ≃ b.Seam ⊕ P.Seam where
  toFun := Quot.lift (Sum.elim (Sum.elim (fun m => inl (b.seamOf (inl m))) inr) inl)
    (by rintro _ _ ⟨m, rfl, rfl⟩; rfl)
  invFun := Sum.elim (fun z => Quot.mk _ (inr z)) fun z => Quot.mk _ (inl (inr z))
  left_inv q := Quot.inductionOn q fun x => by
    rcases x with (m | z) | z
    · exact (Quot.sound ⟨m, rfl, rfl⟩).symm
    · rfl
    · rfl
  right_inv z := by rcases z with z | z <;> rfl

/-- The seam at a mark of the middle of the outside and the picture. -/
def middleSeamOf : (U.disjointUnion M).Mark → b.Seam ⊕ P.Seam
  | inl (inl m) => inl (b.seamOf (inl (inl m)))
  | inl (inr m) => inr (P.seamOf (inl (inl m)))
  | inr (inl m) => inl (b.seamOf (inl (inr m)))
  | inr (inr m) => inr (P.seamOf (inl (inr m)))

theorem innerSeamEquiv_seamOf (m : (U.disjointUnion M).Mark) :
    innerSeamEquiv b P (((insertPicture U P).comp b).seamOf (inl m)) = middleSeamOf b P m := by
  rcases m with (m | m) | (m | m) <;> rfl

/-- The seams of a plugged surface, counted by the orbits at the middle. -/
theorem natCard_seam_plug (eP : M.Sink ≃ M.Source)
    (hP : ∀ t, P.seamOf (inl (inl (eP t))) = P.seamOf (inl (inr t))) :
    Nat.card (a.plug b P).Seam + 2 * Nat.card (U.disjointUnion M).Source =
      Nat.card a.Seam + Nat.card (b.Seam ⊕ P.Seam) +
        Nat.card (Orbit (a.upperExit.trans (b.lowerExit.sumCongr eP))) := by
  have hcard : Nat.card (a.plug b P).Seam =
      Nat.card (Quot (SeamMeet (fun m => a.seamOf (inr m)) (middleSeamOf b P))) := by
    refine Nat.card_congr (Quot.congr ((Equiv.refl _).sumCongr (innerSeamEquiv b P)) fun x y => ?_)
    constructor
    · rintro ⟨m, rfl, rfl⟩
      exact ⟨m, rfl, congrArg inr (innerSeamEquiv_seamOf b P m)⟩
    · rintro ⟨m, hx, hy⟩
      exact ⟨m, ((Equiv.refl _).sumCongr (innerSeamEquiv b P)).injective hx,
        ((Equiv.refl _).sumCongr (innerSeamEquiv b P)).injective
          (hy.trans (congrArg inr (innerSeamEquiv_seamOf b P m).symm))⟩
  rw [hcard]
  refine natCard_joined_seams _ _ a.upperExit (b.lowerExit.sumCongr eP) (a.seamOf_upperExit)
    ?_ (fun x y h => Sum.inl.inj (Sum.inr.inj
      (a.eq_of_seamOf_eq (m := inr (inl x)) (m' := inr (inl y)) h rfl))) ?_
  · rintro (t | t)
    · exact congrArg inl (b.seamOf_lowerExit t)
    · exact congrArg inr (hP t)
  · rintro (x | x) (y | y) h
    · exact congrArg inl (Sum.inl.inj (Sum.inl.inj (b.eq_of_seamOf_eq (Sum.inl.inj h) rfl)))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg inr (Sum.inl.inj (Sum.inl.inj (P.eq_of_seamOf_eq (Sum.inr.inj h) rfl)))

/-- Pictures on curves without marks differ in the seams of the whole as in their own. -/
theorem natCard_seam_plug_of_isEmpty (hS : IsEmpty M.Source) (hK : IsEmpty M.Sink)
    (P' : DisorientedSurface M DisorientedSmoothing.empty) :
    Nat.card (a.plug b P).Seam + Nat.card P'.Seam =
      Nat.card (a.plug b P').Seam + Nat.card P.Seam := by
  have h := a.natCard_seam_plug b P (Equiv.equivOfIsEmpty _ _) isEmptyElim
  have h' := a.natCard_seam_plug b P' (Equiv.equivOfIsEmpty _ _) isEmptyElim
  rw [Nat.card_sum] at h h'
  omega

/-- Facing and turned seams differ by one seam in the whole. -/
theorem natCard_seam_plug_facingSeams
    (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion LocalPicture.fourMarks)) :
    Nat.card (a.plug b LocalPicture.facingSeams).Seam =
        Nat.card (a.plug b LocalPicture.turnedSeams).Seam + 1 ∨
      Nat.card (a.plug b LocalPicture.facingSeams).Seam + 1 =
        Nat.card (a.plug b LocalPicture.turnedSeams).Seam := by
  classical
  have hf := a.natCard_seam_plug b LocalPicture.facingSeams (Equiv.swap true false) fun t => by
    cases t <;> rfl
  have ht := a.natCard_seam_plug b LocalPicture.turnedSeams (Equiv.refl Bool) fun _ => rfl
  let π : Equiv.Perm (U.Source ⊕ Bool) :=
    a.upperExit.trans (b.lowerExit.sumCongr (Equiv.refl Bool))
  have hswap : Nat.card (Orbit (a.upperExit.trans (b.lowerExit.sumCongr (Equiv.swap true false)))) =
      Nat.card (Orbit (Equiv.swap (inr true) (inr false) * π)) := by
    refine congrArg (fun e : Equiv.Perm (U.Source ⊕ Bool) => Nat.card (Orbit e))
      (Equiv.ext fun s => ?_)
    show (b.lowerExit.sumCongr _) (a.upperExit s) =
      Equiv.swap (inr true) (inr false) ((b.lowerExit.sumCongr _) (a.upperExit s))
    rcases a.upperExit s with t | t
    · exact (Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr).symm
    · cases t <;> simp
  have hid : Nat.card (Orbit π) =
      Nat.card (Orbit (a.upperExit.trans (b.lowerExit.sumCongr (Equiv.refl Bool)))) := rfl
  have hseam : Nat.card (b.Seam ⊕ LocalPicture.facingSeams.Seam) =
      Nat.card (b.Seam ⊕ LocalPicture.turnedSeams.Seam) :=
    rfl
  obtain ⟨hs, hd⟩ := natCard_orbit_swap_mul π (a := inr true) (b := inr false) (by simp)
  by_cases h : Quot.mk (fun x y => π x = y) (inr true) = Quot.mk _ (inr false)
  · have := hs h
    left
    omega
  · have := hd h
    right
    omega

end DisorientedSurface

namespace SeamParity

open DisorientedSurface LocalPicture

variable {R : Type} [CommRing R] {A : Type} [CommRing A] [Algebra (ZMod 2) A] [Algebra R A]

/-- The weight of a closed surface times `u` to the number of its seams. -/
noncomputable def surfaceValue (u : A)
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) : A :=
  u ^ Nat.card Y.Seam * algebraMap (ZMod 2) A Y.closedWeight

/-- The values of the pictures of a local relation, plugged anywhere, add up to zero. -/
theorem linearCombination_relation {u : A} (hu : u * u = 1) {ω : Rˣ}
    (hω : algebraMap R A ω = u) {r : LocalCombination R} (hr : r ∈ localRelations R ω)
    {U : DisorientedSmoothing}
    (a : DisorientedSurface DisorientedSmoothing.empty (U.disjointUnion r.1))
    (b : DisorientedSurface U DisorientedSmoothing.empty) :
    Finsupp.linearCombination R (fun P : DisorientedSurface r.1 DisorientedSmoothing.empty =>
      surfaceValue u (a.plug b P)) r.2 = 0 := by
  have hω' : algebraMap R A ((ω⁻¹ : Rˣ) : R) = u := by
    calc algebraMap R A ((ω⁻¹ : Rˣ) : R)
        = (u * u) * algebraMap R A ((ω⁻¹ : Rˣ) : R) := by rw [hu, one_mul]
      _ = u * algebraMap R A ((ω : R) * (ω⁻¹ : Rˣ)) := by rw [map_mul, hω, mul_assoc]
      _ = u := by simp
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hw := ClosedValue.linearCombination_relation (R := ZMod 2) 1
      (r := ⟨_, Finsupp.single sphere 1⟩) (Set.mem_insert _ _) a b
    simp only [Finsupp.linearCombination_single, one_smul] at hw ⊢
    rw [surfaceValue, hw, map_zero, mul_zero]
  · have hw := ClosedValue.linearCombination_relation (R := ZMod 2) 1
      (r := ⟨_, Finsupp.single (sphere.withDots fun _ => 1) 1 -
        Finsupp.single (DisorientedSurface.product _) 1⟩) (by simp [localRelations]) a b
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at hw ⊢
    have hn := DisorientedSurface.natCard_seam_plug_of_isEmpty a b (sphere.withDots fun _ => 1) (inferInstanceAs (IsEmpty PEmpty)) (inferInstanceAs (IsEmpty PEmpty))
      (DisorientedSurface.product DisorientedSmoothing.empty)
    rw [show Nat.card (sphere.withDots fun _ => 1).Seam = 0 from
        Nat.card_of_isEmpty (α := PEmpty),
      show Nat.card (DisorientedSurface.product DisorientedSmoothing.empty).Seam = 0 from
        Nat.card_of_isEmpty (α := PEmpty ⊕ PEmpty)] at hn
    rw [surfaceValue, surfaceValue, hw, show Nat.card (a.plug b _).Seam = _ by simpa using hn]
  · have hw := ClosedValue.linearCombination_relation (R := ZMod 2) 1
      (r := ⟨_, Finsupp.single (disc.withDots fun _ => 2) 1⟩) (by simp [localRelations]) a b
    simp only [Finsupp.linearCombination_single, one_smul] at hw ⊢
    rw [surfaceValue, hw, map_zero, mul_zero]
  · have hw := ClosedValue.linearCombination_relation (R := ZMod 2) 1
      (r := ⟨_, Finsupp.single tube 1 -
        Finsupp.single (discPair.withDots fun r : Bool => if r then 1 else 0) 1 -
        Finsupp.single (discPair.withDots fun r : Bool => if r then 0 else 1) 1⟩)
      (by simp [localRelations]) a b
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul, sub_sub, sub_eq_zero] at hw ⊢
    have h₁ := DisorientedSurface.natCard_seam_plug_of_isEmpty a b tube (inferInstanceAs (IsEmpty PEmpty)) (inferInstanceAs (IsEmpty PEmpty))
      (discPair.withDots fun r : Bool => if r then 1 else 0)
    have h₂ := DisorientedSurface.natCard_seam_plug_of_isEmpty a b tube (inferInstanceAs (IsEmpty PEmpty)) (inferInstanceAs (IsEmpty PEmpty))
      (discPair.withDots fun r : Bool => if r then 0 else 1)
    replace h₁ := Nat.add_right_cancel (h₁ : _ + Nat.card PEmpty = _ + Nat.card PEmpty)
    replace h₂ := Nat.add_right_cancel (h₂ : _ + Nat.card PEmpty = _ + Nat.card PEmpty)
    rw [surfaceValue, surfaceValue, surfaceValue, hw, map_add, mul_add, ← h₁, ← h₂]
  all_goals
    simp only [map_sub, Finsupp.linearCombination_single, sub_eq_zero, Algebra.smul_def,
      map_one, map_mul, hω, hω', pow_two, hu, one_mul, surfaceValue]
  · have hw := ClosedValue.linearCombination_relation (R := ZMod 2) 1
      (r := ⟨_, Finsupp.single (seamDisc true) 1 - Finsupp.single disc 1⟩)
      (by simp [localRelations]) a b
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at hw
    have hn := DisorientedSurface.natCard_seam_plug_of_isEmpty a b (seamDisc true) (inferInstanceAs (IsEmpty PEmpty)) (inferInstanceAs (IsEmpty PEmpty)) disc
    rw [show Nat.card disc.Seam = 0 from Nat.card_of_isEmpty (α := PEmpty),
      show Nat.card (seamDisc true).Seam = 1 from Nat.card_unique (α := Unit)] at hn
    rw [hw, show Nat.card (a.plug b (seamDisc true)).Seam = _ by simpa using hn, pow_succ']
    ring
  · have hw := ClosedValue.linearCombination_relation (R := ZMod 2) 1
      (r := ⟨_, Finsupp.single (seamDisc false) 1 - Finsupp.single disc 1⟩)
      (by simp [localRelations]) a b
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at hw
    have hn := DisorientedSurface.natCard_seam_plug_of_isEmpty a b (seamDisc false) (inferInstanceAs (IsEmpty PEmpty)) (inferInstanceAs (IsEmpty PEmpty)) disc
    rw [show Nat.card disc.Seam = 0 from Nat.card_of_isEmpty (α := PEmpty),
      show Nat.card (seamDisc false).Seam = 1 from Nat.card_unique (α := Unit)] at hn
    rw [hw, show Nat.card (a.plug b (seamDisc false)).Seam = _ by simpa using hn, pow_succ']
    ring
  · have hw := ClosedValue.linearCombination_relation (R := ZMod 2) 1
      (r := ⟨fourMarks, Finsupp.single facingSeams 1 - Finsupp.single turnedSeams 1⟩)
      (by simp [localRelations]) a b
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at hw
    rw [hw]
    rcases DisorientedSurface.natCard_seam_plug_facingSeams b a with hn | hn
    · rw [hn, pow_succ']
      ring
    · rw [← hn, pow_succ', ← mul_assoc, ← mul_assoc, hu, one_mul]
  · have hw := ClosedValue.linearCombination_relation (R := ZMod 2) 1
      (r := ⟨_, Finsupp.single ((seamDisc true).withDots fun r : Bool => if r then 1 else 0) 1 -
        Finsupp.single ((seamDisc true).withDots fun r : Bool => if r then 0 else 1) 1⟩)
      (by simp [localRelations]) a b
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at hw
    have hn := DisorientedSurface.natCard_seam_plug_of_isEmpty a b
      ((seamDisc true).withDots fun r : Bool => if r then 1 else 0) (inferInstanceAs (IsEmpty PEmpty)) (inferInstanceAs (IsEmpty PEmpty))
      ((seamDisc true).withDots fun r : Bool => if r then 0 else 1)
    rw [hw, Nat.add_right_cancel hn]
  · have hw := ClosedValue.linearCombination_relation (R := ZMod 2) 1
      (r := ⟨_, Finsupp.single ((seamDisc false).withDots fun r : Bool => if r then 0 else 1) 1 -
        Finsupp.single ((seamDisc false).withDots fun r : Bool => if r then 1 else 0) 1⟩)
      (by simp [localRelations]) a b
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at hw
    have hn := DisorientedSurface.natCard_seam_plug_of_isEmpty a b
      ((seamDisc false).withDots fun r : Bool => if r then 0 else 1) (inferInstanceAs (IsEmpty PEmpty)) (inferInstanceAs (IsEmpty PEmpty))
      ((seamDisc false).withDots fun r : Bool => if r then 1 else 0)
    rw [hw, Nat.add_right_cancel hn]

/-- The value of a closed cobordism. -/
noncomputable def cobordismValue (u : A) :
    DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty → A :=
  Quotient.lift (surfaceValue u) fun _ _ h => by
    rw [surfaceValue, surfaceValue, h.closedWeight_eq]
    obtain ⟨eZ, -⟩ := h
    rw [Nat.card_congr eZ]

/-- The value of a combination of closed cobordisms. -/
noncomputable def combinationValue (u : A) :
    (Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty) →ₗ[R] A :=
  Finsupp.linearCombination R (cobordismValue u)

/-- The value vanishes on what vanishes modulo the relations. -/
theorem combinationValue_eq_zero {u : A} (hu : u * u = 1) {ω : Rˣ} (hω : algebraMap R A ω = u)
    {z : Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty}
    (hz : z ∈ relationSpan (localRelations R ω) _ _) : combinationValue u z = 0 := by
  induction hz using Submodule.span_induction with
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]
  | mem z hz =>
    obtain ⟨⟨M, q⟩, hr, U, f, g, rfl⟩ := hz
    induction f using Finsupp.induction_linear with
    | zero => rw [Limits.zero_comp, map_zero]
    | add f f' hf hf' => rw [Preadditive.add_comp, map_add, hf, hf', add_zero]
    | single B₀ c =>
      induction g using Finsupp.induction_linear with
      | zero => rw [Limits.comp_zero, Limits.comp_zero, map_zero]
      | add g g' hg hg' => rw [Preadditive.comp_add, Preadditive.comp_add, map_add, hg, hg',
          add_zero]
      | single B₁ d =>
        induction B₀ using Quotient.ind with | _ a => ?_
        induction B₁ using Quotient.ind with | _ b => ?_
        have key := linearCombination_relation hu hω hr a b
        refine Eq.trans ?_ ((congrArg ((c * d) • ·) key).trans (smul_zero _))
        clear key hr
        show combinationValue u (_ ≫ glueRelation U ⟨M, q⟩ ≫ _) = (c * d) • _
        unfold glueRelation
        induction q using Finsupp.induction_linear with
        | zero => simp
        | add q q' hq hq' =>
          rw [Finsupp.mapDomain_add]
          erw [Preadditive.add_comp, Preadditive.comp_add]
          rw [map_add, hq, hq', map_add, smul_add]
        | single P e =>
          rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single]
          refine (congrArg (combinationValue u)
            (ClosedValue.single_comp_single₃ _ _ _ c e d)).trans ?_
          refine (Finsupp.linearCombination_single _ _ _).trans ?_
          rw [mul_comm e d, ← mul_assoc c, mul_smul]
          rfl

end SeamParity

namespace DisCob

open SeamParity

variable {R : Type} [CommRing R] {A : Type} [CommRing A] [Algebra (ZMod 2) A] [Algebra R A]
  {ω : Rˣ}

/-- A scalar that kills a closed cobordism of value one modulo two goes to zero in every such
ring. -/
theorem map_eq_zero_of_smul_ofCobordism (hω : algebraMap R A ω * algebraMap R A ω = 1) {c : R}
    {f : DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty}
    (hf : ClosedValue.cobordismValue f = 1)
    (h : c • (ofCobordism f : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = 0) :
    algebraMap R A c = 0 := by
  let z : Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty :=
    Finsupp.single f c
  have hz : (classFunctor R ω).map z = (classFunctor R ω).map 0 := by
    rw [(classFunctor R ω).map_zero]
    exact Eq.trans (congrArg (classFunctor R ω).map (Finsupp.smul_single_one f c).symm) h
  have h0 := combinationValue_eq_zero hω (ω := ω) rfl
    ((CategoryTheory.Quotient.functor_map_eq_iff (relationRel ω) z 0).1 hz)
  rw [sub_zero] at h0
  induction f using Quotient.ind with | _ Y => ?_
  have hY : Y.closedWeight = 1 := hf
  have h1 : c • (algebraMap R A ω ^ Nat.card Y.Seam * algebraMap (ZMod 2) A Y.closedWeight) = 0 :=
    Eq.trans (Finsupp.linearCombination_single R (v := cobordismValue (algebraMap R A ω)) c
      (DisorientedCobordism.mk Y)).symm h0
  rw [hY, map_one, mul_one, Algebra.smul_def] at h1
  calc algebraMap R A c
      = algebraMap R A c * (algebraMap R A ω * algebraMap R A ω) ^ Nat.card Y.Seam := by
        rw [hω, one_pow, mul_one]
    _ = 0 := by rw [mul_pow, ← mul_assoc, h1, zero_mul]

/-- A scalar that kills the empty surface goes to zero in every such ring. -/
theorem map_eq_zero_of_smul_id (hω : algebraMap R A ω * algebraMap R A ω = 1) {c : R}
    (h : c • 𝟙 (of DisorientedSmoothing.empty : DisCob R ω) = 0) : algebraMap R A c = 0 := by
  rw [← ofSurface_product] at h
  refine map_eq_zero_of_smul_ofCobordism hω
    (f := DisorientedCobordism.mk (DisorientedSurface.product _)) (if_pos ⟨?_, ?_⟩) h
  · have : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Component :=
      ⟨fun q => Quot.inductionOn q fun r => r.elim PEmpty.elim fun x => x.1.elim⟩
    rw [Nat.card_of_isEmpty]
    exact (DisorientedSurface.eulerChar_product _).trans (mul_zero _).symm
  · exact fun q => Quot.inductionOn q fun r => r.elim PEmpty.elim fun x => x.1.elim

/-- The Gaussian integers in dual numbers over the field with two elements, `i` going to `1 + ε`. -/
def gaussianDual : GaussianInt →+* DualNumber (ZMod 2) :=
  Zsqrtd.lift ⟨1 + DualNumber.eps, by
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]; decide⟩

/-- Over the Gaussian integers at `ω = i` the empty surface times `1 + i` does not vanish. -/
theorem one_add_gaussianI_smul_id_ne_zero :
    (1 + (gaussianI : GaussianInt)) •
      𝟙 (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ≠ 0 := by
  intro h
  let : Algebra GaussianInt (DualNumber (ZMod 2)) := gaussianDual.toAlgebra
  have h0 := map_eq_zero_of_smul_id (A := DualNumber (ZMod 2)) ?_ h
  · have := congrArg TrivSqZeroExt.snd h0
    simp [RingHom.algebraMap_toAlgebra, gaussianDual, gaussianI, Zsqrtd.lift] at this
  · rw [← map_mul, show (gaussianI : GaussianInt) * gaussianI = -1 by decide, map_neg, map_one]
    ext <;> simp

/-- Over the Gaussian integers at `ω = i` a closed cobordism of value one modulo two, times
`1 + i`, does not vanish. -/
theorem one_add_gaussianI_smul_ne_zero
    {f : DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty}
    (hf : ClosedValue.cobordismValue f = 1) :
    (1 + (gaussianI : GaussianInt)) •
      (ofCobordism f : (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) ≠ 0 := by
  intro h
  let : Algebra GaussianInt (DualNumber (ZMod 2)) := gaussianDual.toAlgebra
  have h0 := map_eq_zero_of_smul_ofCobordism (A := DualNumber (ZMod 2)) ?_ hf h
  · have := congrArg TrivSqZeroExt.snd h0
    simp [RingHom.algebraMap_toAlgebra, gaussianDual, gaussianI, Zsqrtd.lift] at this
  · rw [← map_mul, show (gaussianI : GaussianInt) * gaussianI = -1 by decide, map_neg, map_one]
    ext <;> simp

end DisCob

end ClarkMorrisonWalker
