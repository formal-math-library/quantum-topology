/-
Strands that are joined to a row which is bent up.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.MappingCylinder
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Acted
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Bend
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Duals
import Canon.Lemmas.FurtherNotions.RTDefect.PassingStrands

/-!
# Strands at a row that is bent up

A morphism between two rows of objects becomes a state of one row when the lower row is bent up.  A
strand that is joined to the two rows with both ends is afterwards joined to the one row with both
ends.  At an object of the lower row it passes the dual object and is joined behind the bend.

## Main definitions

* `DefectTQFT.RTDefect.MappingCylinder.mateAct`: the end of a strand at a dual object.
* `DefectTQFT.RTDefect.MappingCylinder.bendRow`: a morphism with a strand from the left, with the
  lower row bent up.

## Main results

* `DefectTQFT.RTDefect.MappingCylinder.bendEquiv_upper_upper`,
  `DefectTQFT.RTDefect.MappingCylinder.bendEquiv_lower_upper`,
  `DefectTQFT.RTDefect.MappingCylinder.bendEquiv_upper_lower`,
  `DefectTQFT.RTDefect.MappingCylinder.bendEquiv_lower_lower`: strands with both ends at the rows.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherNotions.RTDefect FurtherTheory.RTDefect

noncomputable section

universe w v u

namespace DefectTQFT.RTDefect.MappingCylinder

section Ends

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {A M N K : B} (s : 𝟙_ B ⟶ A ⊗ A)

theorem conjAct_restrict (e : M ≅ N) (t : A ⟶ A) (m : A ⊗ M ⟶ M) :
    conjAct e (t ▷ M ≫ m) = t ▷ N ≫ conjAct e m := by
  simp only [conjAct, Category.assoc, whisker_exchange_assoc]

theorem joinEnds_restrict_left (t : A ⟶ A) (p : A ⊗ M ⟶ N) (q : A ⊗ N ⟶ K) :
    joinEnds s (t ▷ _ ≫ p) q = joinEnds (s ≫ A ◁ t) p q := by
  simp only [joinEnds]
  monoidal

theorem joinEnds_restrict_right (t : A ⟶ A) (p : A ⊗ M ⟶ N) (q : A ⊗ N ⟶ K) :
    joinEnds s p (t ▷ _ ≫ q) = joinEnds (s ≫ t ▷ A) p q := by
  calc _ = 𝟙 _ ⊗≫ s ▷ M ⊗≫ (A ◁ p ≫ t ▷ N) ≫ q := by simp only [joinEnds]; monoidal
    _ = _ := by rw [whisker_exchange]; simp only [joinEnds]; monoidal

/-- A morphism before a strand. -/
theorem comp_joinEnds (f : M ⟶ N) (p : A ⊗ N ⟶ N) (q : A ⊗ N ⟶ K) :
    f ≫ joinEnds s p q = joinEnds s (A ◁ f ≫ p) q := by
  calc _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ f ≫ s ▷ N) ⊗≫ A ◁ p ≫ q := by simp only [joinEnds]; monoidal
    _ = _ := by rw [whisker_exchange]; simp only [joinEnds]; monoidal

/-- A state before a strand. -/
theorem state_comp_joinEnds (g : 𝟙_ B ⟶ M) (p : A ⊗ M ⟶ M) (q : A ⊗ M ⟶ N) :
    s ≫ A ◁ ((ρ_ A).inv ≫ A ◁ g ≫ p) ≫ q = g ≫ joinEnds s p q := by
  rw [comp_joinEnds, joinEnds]
  monoidal

variable [BraidedCategory B]

/-- The ends of a strand that pass each other can be joined in the other order. -/
theorem joinEnds_exchange {σ : Bool} {p q : A ⊗ M ⟶ M} (h : Passes σ p q) :
    joinEnds s p q = joinEnds (s ≫ strandCrossing σ A A) q p := by
  rw [Passes] at h
  rw [joinEnds, h, joinEnds, passOne]
  monoidal

/-- The strand to the first of two objects of a row passes the other one. -/
theorem passes_of_lt (b : Bool) {n : ℕ} (X : Fin n → B) {p q : Fin n} (hpq : p < q)
    (a : A ⊗ X p ⟶ X p) (a' : A ⊗ X q ⟶ X q) :
    Passes b (passAlong b X p a) (passAlong b X q a') := by
  obtain ⟨h₁, h₂⟩ := braidCommute_passAlong_of_lt b X a a' hpq
  rw [passes_iff]
  cases b
  exacts [h₁, h₂]

/-- The two ends of a strand are exchanged by crossings and turns. -/
theorem comp_strandCrossing {θ : 𝟭 B ≅ 𝟭 B} (hθ : IsTwist θ) (b σ : Bool) :
    s ≫ strandCrossing b A A ≫ A ◁ (if σ then 𝟙 A else θ.hom.app A) ≫ strandCrossing σ A A =
      s ≫ (if b then θ.hom.app A else 𝟙 A) ▷ A ≫
        A ◁ ((if σ then θ.hom.app A else 𝟙 A) ≫ if b then 𝟙 A else θ.inv.app A) := by
  have hs : s ≫ (β_ A A).hom ≫ (β_ A A).hom ≫ (θ.hom.app A ⊗ₘ θ.hom.app A) = s := by
    rw [← hθ A A]
    exact (θ.hom.naturality s).trans (by rw [hθ.app_unit]; exact Category.id_comp _)
  have key {t t' : A ⟶ A} (h : s ≫ (β_ A A).hom ≫ (β_ A A).hom ≫ (t ⊗ₘ t) = s)
      (h' : t ≫ t' = 𝟙 A) : s ≫ strandCrossing b A A ≫ A ◁ (if σ then 𝟙 A else t) ≫
        strandCrossing σ A A = s ≫ (if b then t else 𝟙 A) ▷ A ≫
          A ◁ ((if σ then t else 𝟙 A) ≫ if b then 𝟙 A else t') := by
    have h₁ : A ◁ t ≫ A ◁ t' = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, h', whiskerLeft_id]
    cases b <;> cases σ
    · have : s ≫ A ◁ t' = s ≫ (β_ A A).hom ≫ (β_ A A).hom ≫ t ▷ A := by
        conv_lhs => rw [← h]
        simp [MonoidalCategory.tensorHom_def, h₁]
      simpa [strandCrossing] using this.symm
    · simp [strandCrossing, h']
    · simp [strandCrossing]
    · have : s ≫ (t ⊗ₘ t) = s ≫ (β_ A A).inv ≫ (β_ A A).inv := by
        rw [← BraidedCategory.braiding_naturality, ← BraidedCategory.braiding_naturality_assoc] at h
        conv_rhs => rw [← h]
        simp
      simpa [strandCrossing, MonoidalCategory.tensorHom_def] using this.symm
  exact key hs (θ.hom_inv_id_app A)

end Ends

section Mates

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] {A X Y : B}
  [ExactPairing Y X]

/-- The end of a strand at an object `Y` that is dual to `X`: the strand passes `Y` behind it or in
front of it and is joined to the other end of the coevaluation. -/
def mateAct (behind : Bool) (a : A ⊗ X ⟶ X) : A ⊗ Y ⟶ Y :=
  (tensorRightHomEquiv A Y X Y).symm ((ρ_ A).inv ≫ A ◁ η_ Y X ≫ passOne behind Y a)

theorem coevaluation_mateAct (behind : Bool) (a : A ⊗ X ⟶ X) :
    A ◁ η_ Y X ≫ actFirst X (mateAct (Y := Y) behind a) = A ◁ η_ Y X ≫ passOne behind Y a :=
  (cancel_epi (ρ_ A).inv).1 ((tensorRightHomEquiv A Y X Y).apply_symm_apply _)

variable {θ : 𝟭 B ≅ 𝟭 B} (hθ : IsTwist θ)

include hθ

/-- The dual of an action with the sign `s` that is behind a row or in front of it. -/
theorem dualAct_eq_mateAct (behind : Bool) (s : ℤˣ) (a : A ⊗ X ⟶ X) :
    dualAct θ s (if behind then conjAct (turnIso θ X) a else a) =
      (if behind then if s = -1 then θ.hom.app A else 𝟙 A else if s = 1 then θ.inv.app A else 𝟙 A :
        A ⟶ A) ▷ Y ≫ mateAct behind a := by
  refine eq_of_coevaluation (X := X) ?_
  have key (t : A ⟶ A) (m : A ⊗ Y ⟶ Y) : A ◁ η_ Y X ≫ (α_ A Y X).inv ≫ (t ▷ Y ≫ m) ▷ X =
      t ▷ 𝟙_ B ≫ A ◁ η_ Y X ≫ actFirst X m := by
    rw [← whisker_exchange_assoc]
    simp only [actFirst]
    monoidal
  rw [key, coevaluation_mateAct]
  cases behind
  · exact coevaluation_dualAct a
  · exact coevaluation_dualAct_turn hθ a

/-- At a dual object commuting actions follow each other in the other order. -/
theorem braidCommute_mateAct (behind : Bool) {a c : A ⊗ X ⟶ X} (h : BraidCommute a c) :
    BraidCommute (mateAct (Y := Y) behind c) (mateAct (Y := Y) behind a) := by
  have key (a : A ⊗ X ⟶ X) : mateAct (Y := Y) behind a =
      dualAct θ (if behind then 1 else -1) (if behind then conjAct (turnIso θ X) a else a) := by
    rw [dualAct_eq_mateAct hθ]
    cases behind <;> simp
  rw [key, key]
  refine braidCommute_dualAct ?_
  split_ifs
  exacts [braidCommute_conjAct h _, h]

end Mates

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  [LeftRigidCategory B] {ι : Type w} (V : ι → B) (b : Bool) {A Z Z' : B}

/-- A morphism with a strand from the left, where the lower row is bent up past the strand. -/
def bendRow : ∀ {n m N : ℕ} (h : n + m = N) (X : Fin n → ι) (Y : Fin m → Bool × ι),
    (Z ⊗ (orderedTensor fun i => V (X i)) ⟶ orderedTensor fun i => endObj V (Y i)) →
      (Z ⟶ orderedTensor fun i => endObj V (bentRow h X Y i))
  | 0, m, N, _, _, _, g => (ρ_ Z).inv ≫ g ≫ eqToHom (by
      obtain rfl : N = m := by omega
      rfl)
  | _ + 1, _, _, _, X, Y, g => bendRow (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y)
      (bendStrand (X := V (X 0)) (HasLeftDual.leftDual (V (X 0))) b g)

theorem bendRow_comp (t : Z' ⟶ Z) : ∀ {n m N : ℕ} (h : n + m = N) (X : Fin n → ι)
    (Y : Fin m → Bool × ι)
    (g : Z ⊗ (orderedTensor fun i => V (X i)) ⟶ orderedTensor fun i => endObj V (Y i)),
    bendRow V b h X Y (t ▷ _ ≫ g) = t ≫ bendRow V b h X Y g
  | 0, m, N, h, X, Y, g => by
    have key {M M' : B} (g : Z ⊗ 𝟙_ B ⟶ M) (e : M ⟶ M') :
        (ρ_ Z').inv ≫ (t ▷ 𝟙_ B ≫ g) ≫ e = t ≫ (ρ_ Z).inv ≫ g ≫ e := by
      rw [Category.assoc, rightUnitor_inv_naturality_assoc]
    exact key g _
  | n + 1, m, N, h, X, Y, g =>
    (congrArg (bendRow V b (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y))
      (bendStrand_comp (X := V (X 0)) (Y := HasLeftDual.leftDual (V (X 0))) b t g)).trans
      (bendRow_comp t (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y) _)

/-- Without a strand this is `bendEquiv`. -/
theorem bendRow_unit : ∀ {n m N : ℕ} (h : n + m = N) (X : Fin n → ι) (Y : Fin m → Bool × ι)
    (f : (orderedTensor fun i => V (X i)) ⟶ orderedTensor fun i => endObj V (Y i)),
    bendRow V b h X Y ((λ_ _).hom ≫ f) = bendEquiv V h X Y f
  | 0, m, N, h, X, Y, f => by
    have key {M M' : B} (f : 𝟙_ B ⟶ M) (e : M ⟶ M') :
        (ρ_ (𝟙_ B)).inv ≫ ((λ_ (𝟙_ B)).hom ≫ f) ≫ e = f ≫ e := by
      rw [Category.assoc, unitors_equal, Iso.inv_hom_id_assoc]
    exact key f _
  | n + 1, m, N, h, X, Y, f =>
    (congrArg (bendRow V b (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y))
      (bendStrand_unit (X := V (X 0)) (Y := HasLeftDual.leftDual (V (X 0))) b f)).trans
      (bendRow_unit (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y) _)

/-- Of two strands the second one is joined to an object of the upper row. -/
theorem bendRow_upper : ∀ {n m N : ℕ} (h : n + m = N) (X : Fin n → ι) (Y : Fin m → Bool × ι)
    (g : Z ⊗ (orderedTensor fun i => V (X i)) ⟶ orderedTensor fun i => endObj V (Y i))
    (j : Fin m) (p : Fin N) (hp : p.val = n + j.val) (a : Z' ⊗ endObj V (Y j) ⟶ endObj V (Y j)),
    bendRow V b h X Y ((α_ Z' Z _).hom ≫ Z' ◁ g ≫ passAlong b (fun j => endObj V (Y j)) j a) =
      Z' ◁ bendRow V b h X Y g ≫ passAlong b (fun i => endObj V (bentRow h X Y i)) p
        (conjAct (eqToIso (congrArg (endObj V) (bentRow_upper h X Y j p hp).symm)) a)
  | 0, m, N, h, X, Y, g, j, p, hp, a => by
    obtain rfl : N = m := by omega
    obtain rfl : p = j := Fin.ext (by simpa using hp)
    have key {M : B} (g : Z ⊗ 𝟙_ B ⟶ M) (c : Z' ⊗ M ⟶ M) :
        (ρ_ (Z' ⊗ Z)).inv ≫ ((α_ Z' Z (𝟙_ B)).hom ≫ Z' ◁ g ≫ c) ≫ 𝟙 _ =
          Z' ◁ ((ρ_ Z).inv ≫ g ≫ 𝟙 _) ≫ c := by
      rw [Category.comp_id, Category.comp_id]
      monoidal
    exact (key g _).trans (congrArg (Z' ◁ _ ≫ passAlong b _ p ·) (conjAct_refl a).symm)
  | n + 1, m, N, h, X, Y, g, j, p, hp, a =>
    (congrArg (bendRow V b (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y))
      (bendStrand_join (X := V (X 0)) (Y := HasLeftDual.leftDual (V (X 0))) b g _)).trans
      (bendRow_upper (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y) _ j.succ p
        (by simp; omega) a)

/-- Of two strands the first one is joined to an object of the lower row. -/
theorem bendRow_lower : ∀ {n m N : ℕ} (h : n + m = N) (X : Fin n → ι) (Y : Fin m → Bool × ι)
    (g : Z' ⊗ (orderedTensor fun i => V (X i)) ⟶ orderedTensor fun i => endObj V (Y i))
    (i : Fin n) (p : Fin N) (hp : p.val + i.val + 1 = n) (a : Z ⊗ V (X i) ⟶ V (X i)),
    bendRow V b h X Y ((α_ Z' Z _).hom ≫ Z' ◁ passAlong b (fun i => V (X i)) i a ≫ g) =
      strandCrossing b Z' Z ≫ Z ◁ bendRow V b h X Y g ≫
        passAlong b (fun i => endObj V (bentRow h X Y i)) p
          (conjAct (M := endObj V (false, X i))
            (eqToIso (congrArg (endObj V) (bentRow_lower h X Y i p hp).symm))
            (mateAct (Y := HasLeftDual.leftDual (V (X i))) b a))
  | 0, _, _, _, _, _, _, i, _, _, _ => i.elim0
  | n + 1, m, N, h, X, Y, g, i, p, hp, a => by
    induction i using Fin.cases with
    | zero =>
      refine (congrArg (bendRow V b (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y))
        (bendStrand_join_actFirst (X := V (X 0)) (Y := HasLeftDual.leftDual (V (X 0))) b g
          (coevaluation_mateAct b a))).trans ?_
      refine (bendRow_comp V b (strandCrossing b Z' Z) (by omega) (fun i => X i.succ)
        (Fin.cons (false, X 0) Y) _).trans (congrArg (strandCrossing b Z' Z ≫ ·) ?_)
      exact bendRow_upper V b (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y) _ 0 p
        (by simpa using hp) _
    | succ i =>
      refine (congrArg (bendRow V b (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y))
        (bendStrand_join_passOne (X := V (X 0)) (Y := HasLeftDual.leftDual (V (X 0))) b g
          _)).trans ?_
      exact bendRow_lower (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y) _ i p
        (by simp at hp; omega) a

variable {n m N : ℕ} (h : n + m = N) (X : Fin n → ι) (Y : Fin m → Bool × ι)

/-- The end of a strand at an object of the upper row, after the lower row has been bent up. -/
abbrev upperJoint (j : Fin m) {p : Fin N} (hp : p.val = n + j.val)
    (a : A ⊗ endObj V (Y j) ⟶ endObj V (Y j)) :
    A ⊗ (orderedTensor fun i => endObj V (bentRow h X Y i)) ⟶
      orderedTensor fun i => endObj V (bentRow h X Y i) :=
  passAlong b (fun i => endObj V (bentRow h X Y i)) p
    (conjAct (eqToIso (congrArg (endObj V) (bentRow_upper h X Y j p hp).symm)) a)

/-- The end of a strand at an object of the lower row, after this row has been bent up. -/
abbrev lowerJoint (i : Fin n) {p : Fin N} (hp : p.val + i.val + 1 = n)
    (a : A ⊗ V (X i) ⟶ V (X i)) :
    A ⊗ (orderedTensor fun i => endObj V (bentRow h X Y i)) ⟶
      orderedTensor fun i => endObj V (bentRow h X Y i) :=
  passAlong b (fun i => endObj V (bentRow h X Y i)) p
    (conjAct (M := endObj V (false, X i))
      (eqToIso (congrArg (endObj V) (bentRow_lower h X Y i p hp).symm))
      (mateAct (Y := HasLeftDual.leftDual (V (X i))) b a))

variable (f : (orderedTensor fun i => V (X i)) ⟶ orderedTensor fun i => endObj V (Y i))

/-- One strand that is joined to the lower row. -/
theorem bendRow_lower_comp (i : Fin n) {p : Fin N} (hp : p.val + i.val + 1 = n)
    (a : A ⊗ V (X i) ⟶ V (X i)) :
    bendRow V b h X Y (passAlong b (fun i => V (X i)) i a ≫ f) =
      (ρ_ A).inv ≫ A ◁ bendEquiv V h X Y f ≫ lowerJoint V b h X Y i hp a := by
  have h₁ := bendRow_lower V b h X Y ((λ_ _).hom ≫ f) i p hp a
  have h₂ {L M : B} (g : A ⊗ L ⟶ L) (f : L ⟶ M) :
      (α_ (𝟙_ B) A L).hom ≫ 𝟙_ B ◁ g ≫ (λ_ L).hom ≫ f = (λ_ A).hom ▷ L ≫ g ≫ f := by
    monoidal
  rw [h₂, bendRow_comp, bendRow_unit, strandCrossing_unit, Category.assoc] at h₁
  exact (cancel_epi (λ_ A).hom).1 h₁

/-- One strand that is joined to the upper row. -/
theorem bendRow_comp_upper (j : Fin m) {p : Fin N} (hp : p.val = n + j.val)
    (a : A ⊗ endObj V (Y j) ⟶ endObj V (Y j)) :
    bendRow V b h X Y (A ◁ f ≫ passAlong b (fun j => endObj V (Y j)) j a) =
      (ρ_ A).inv ≫ A ◁ bendEquiv V h X Y f ≫ upperJoint V b h X Y j hp a := by
  have h₁ := bendRow_upper V b h X Y ((λ_ _).hom ≫ f) j p hp a
  have h₂ {L M : B} (g : A ⊗ M ⟶ M) (f : L ⟶ M) :
      (α_ A (𝟙_ B) L).hom ≫ A ◁ ((λ_ L).hom ≫ f) ≫ g = (ρ_ A).hom ▷ L ≫ A ◁ f ≫ g := by
    monoidal
  rw [h₂, bendRow_comp, bendRow_unit] at h₁
  exact (Iso.eq_inv_comp (ρ_ A)).2 h₁

variable (s : 𝟙_ B ⟶ A ⊗ A)

/-- A strand whose second end is joined to the upper row. -/
theorem bendEquiv_join_upper
    (g : A ⊗ (orderedTensor fun i => V (X i)) ⟶ orderedTensor fun i => endObj V (Y i))
    (j : Fin m) {p : Fin N} (hp : p.val = n + j.val) (a : A ⊗ endObj V (Y j) ⟶ endObj V (Y j)) :
    bendEquiv V h X Y (joinEnds s g (passAlong b (fun j => endObj V (Y j)) j a)) =
      s ≫ A ◁ bendRow V b h X Y g ≫ upperJoint V b h X Y j hp a := by
  rw [← bendRow_unit V b, joinEnds, Iso.hom_inv_id_assoc, bendRow_comp,
    bendRow_upper V b h X Y g j p hp a]

/-- A strand whose first end is joined to the lower row. -/
theorem bendEquiv_join_lower
    (g : A ⊗ (orderedTensor fun i => V (X i)) ⟶ orderedTensor fun i => endObj V (Y i))
    (i : Fin n) {p : Fin N} (hp : p.val + i.val + 1 = n) (a : A ⊗ V (X i) ⟶ V (X i)) :
    bendEquiv V h X Y (joinEnds s (passAlong b (fun i => V (X i)) i a) g) =
      s ≫ strandCrossing b A A ≫ A ◁ bendRow V b h X Y g ≫ lowerJoint V b h X Y i hp a := by
  rw [← bendRow_unit V b, joinEnds, Iso.hom_inv_id_assoc, bendRow_comp,
    bendRow_lower V b h X Y g i p hp a]

/-- A strand with both ends at the upper row. -/
theorem bendEquiv_upper_upper (t : A ⟶ A) (i j : Fin m) {p q : Fin N} (hp : p.val = n + i.val)
    (hq : q.val = n + j.val) (a : A ⊗ endObj V (Y i) ⟶ endObj V (Y i))
    (a' : A ⊗ endObj V (Y j) ⟶ endObj V (Y j)) :
    bendEquiv V h X Y (f ≫ joinEnds s (t ▷ _ ≫ passAlong b (fun i => endObj V (Y i)) i a)
      (passAlong b (fun i => endObj V (Y i)) j a')) =
      bendEquiv V h X Y f ≫ joinEnds s (t ▷ _ ≫ upperJoint V b h X Y i hp a)
        (upperJoint V b h X Y j hq a') := by
  rw [comp_joinEnds, bendEquiv_join_upper V b h X Y s _ j hq, whisker_exchange_assoc,
    bendRow_comp, bendRow_comp_upper V b h X Y f i hp, ← state_comp_joinEnds,
    whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- A strand from the lower row to the upper one. -/
theorem bendEquiv_lower_upper (i : Fin n) (j : Fin m) {p q : Fin N} (hp : p.val + i.val + 1 = n)
    (hq : q.val = n + j.val) (a : A ⊗ V (X i) ⟶ V (X i))
    (a' : A ⊗ endObj V (Y j) ⟶ endObj V (Y j)) :
    bendEquiv V h X Y (joinEnds s (passAlong b (fun i => V (X i)) i a ≫ f)
      (passAlong b (fun i => endObj V (Y i)) j a')) =
      bendEquiv V h X Y f ≫ joinEnds s (lowerJoint V b h X Y i hp a)
        (upperJoint V b h X Y j hq a') := by
  rw [bendEquiv_join_upper V b h X Y s _ j hq, bendRow_lower_comp V b h X Y f i hp,
    state_comp_joinEnds]

variable {θ : 𝟭 B ≅ 𝟭 B} (hθ : IsTwist θ)

include hθ

/-- A strand from the upper row to the lower one. -/
theorem bendEquiv_upper_lower (i : Fin m) (j : Fin n) {p q : Fin N} (hp : p.val = n + i.val)
    (hq : q.val + j.val + 1 = n) (a : A ⊗ endObj V (Y i) ⟶ endObj V (Y i))
    (a' : A ⊗ V (X j) ⟶ V (X j)) :
    bendEquiv V h X Y (joinEnds (s ≫ (β_ A A).inv) (passAlong b (fun i => V (X i)) j a' ≫ f)
      (passAlong b (fun i => endObj V (Y i)) i a)) =
      bendEquiv V h X Y f ≫ joinEnds s
        ((if b then θ.hom.app A else 𝟙 A : A ⟶ A) ▷ _ ≫ upperJoint V b h X Y i hp a)
        ((if b then θ.hom.app A else 𝟙 A : A ⟶ A) ▷ _ ≫ lowerJoint V b h X Y j hq a') := by
  have h₁ := comp_strandCrossing s hθ b b
  rw [bendEquiv_lower_upper V b h X Y f _ j i hq hp,
    joinEnds_exchange _ (passes_of_lt b _ (Fin.lt_def.2 (by omega)) _ _),
    joinEnds_restrict_right, joinEnds_restrict_left]
  congr 2
  cases b
  · simp [strandCrossing]
  · simpa [strandCrossing] using h₁

/-- A strand with both ends at the lower row. -/
theorem bendEquiv_lower_lower (i j : Fin n) {p q : Fin N} (hp : p.val + i.val + 1 = n)
    (hq : q.val + j.val + 1 = n) (a : A ⊗ V (X i) ⟶ V (X i)) (a' : A ⊗ V (X j) ⟶ V (X j))
    {σ : Bool} (hσ : Passes σ (lowerJoint V b h X Y j hq a') (lowerJoint V b h X Y i hp a)) :
    bendEquiv V h X Y (joinEnds s (passAlong b (fun i => V (X i)) i a)
      ((if σ then 𝟙 A else θ.hom.app A : A ⟶ A) ▷ _ ≫ passAlong b (fun i => V (X i)) j a') ≫ f) =
      bendEquiv V h X Y f ≫ joinEnds s
        ((if σ then θ.hom.app A else 𝟙 A : A ⟶ A) ▷ _ ≫
          (if b then 𝟙 A else θ.inv.app A : A ⟶ A) ▷ _ ≫ lowerJoint V b h X Y i hp a)
        ((if b then θ.hom.app A else 𝟙 A : A ⟶ A) ▷ _ ≫ lowerJoint V b h X Y j hq a') := by
  have h₁ (t : A ⟶ A) : joinEnds s (passAlong b (fun i => V (X i)) i a)
      (t ▷ _ ≫ passAlong b (fun i => V (X i)) j a') ≫ f =
      joinEnds s (passAlong b (fun i => V (X i)) i a)
        (t ▷ _ ≫ passAlong b (fun i => V (X i)) j a' ≫ f) := by
    simp only [joinEnds, Category.assoc]
  have h₂ {K K' : B} (t : A ⟶ A) (g : A ⟶ K) (k : A ⊗ K ⟶ K') : s ≫ strandCrossing b A A ≫
      A ◁ (t ≫ g) ≫ k = (s ≫ strandCrossing b A A ≫ A ◁ t) ≫ A ◁ g ≫ k := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h₁, bendEquiv_join_lower V b h X Y s _ i hp, bendRow_comp,
    bendRow_lower_comp V b h X Y f j hq, h₂, state_comp_joinEnds, joinEnds_exchange _ hσ,
    joinEnds_restrict_right, joinEnds_restrict_left, joinEnds_restrict_left]
  congr 2
  simpa only [Category.assoc, MonoidalCategory.whiskerLeft_comp] using comp_strandCrossing s hθ b σ

end DefectTQFT.RTDefect.MappingCylinder

end
