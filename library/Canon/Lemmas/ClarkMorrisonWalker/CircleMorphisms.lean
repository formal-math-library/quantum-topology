/-
The morphisms from the empty smoothing to circles, with Khovanov's operations on them.
-/
import Canon.Lemmas.ClarkMorrisonWalker.Delooping
import Canon.Lemmas.ClarkMorrisonWalker.Handle
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The tautological module of circles

The morphisms from the empty smoothing to `k` circles without marks are `2 ^ k` copies of the
endomorphisms of the empty smoothing, by discs with at most one dot over each circle; where the
scalars act faithfully on the empty surface they are free on these discs.  In this basis, `v₊` the
disc without a dot and `v₋` the one with a dot, a connected surface of genus zero acts as in
Khovanov's theory: two circles merge by `v₊` as unit and `v₋ v₋ = 0`, one splits by
`v₊ ↦ v₊ v₋ + v₋ v₊`, `v₋ ↦ v₋ v₋`, and a disc below takes `v₊` to `0` and `v₋` to `1`.

## Main definitions and results

* `ClarkMorrisonWalker.DisCob.circlesEquiv`, `DisCob.cupsBasis`.
* `ClarkMorrisonWalker.DisCob.cups_comp_connected`: connected surfaces of genus zero on discs.
* `ClarkMorrisonWalker.DisCob.cupPair_comp_merge`, `DisCob.cupDisc_comp_split`.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum LocalPicture DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ}

namespace CircleMorphisms

variable {S T : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source]
  [IsEmpty T.Sink]

local instance : IsEmpty (EndMark S T) :=
  inferInstanceAs (IsEmpty ((S.Source ⊕ S.Sink) ⊕ (T.Source ⊕ T.Sink)))

local instance : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)

/-- Discs over the lower circles of a connected surface leave a connected surface. -/
theorem cups_comp_connected [Fintype S.Circle] (d : S.Circle → ℕ) (g e : ℕ) :
    ((DottedDiscs.cups d).comp (Handle.connected S T g e)).IsHomeomorphic
      (Handle.connected DisorientedSmoothing.empty T g ((∑ c, d c) + e)) := by
  let U := DottedDiscs.cups d
  let Y := Handle.connected S T g e
  let _ : Fintype U.Region := (inferInstance : Fintype S.Circle)
  let _ : Fintype Y.Region := (inferInstance : Fintype Unit)
  let _ : Fintype (S.Source × Bool) := Fintype.ofFinite _
  refine comp_isHomeomorphic_of (f := U) (g := Y) (Sum.elim id id) PEmpty.elim (fun _ => ())
    (fun _ => inr ()) (fun m => isEmptyElim m) (fun _ => rfl) (fun _ _ => rfl) (fun z => z.elim)
    (fun _ => rfl) ?_ ?_ (fun m => m.elim PEmpty.elim PEmpty.elim) (fun m => isEmptyElim m)
    (fun c => c.elim) (fun _ => rfl) (fun z => z.elim) (fun z => z.elim) ?_ ?_
  · rintro (z | z) <;> exact z.elim
  · rintro (c | u)
    · exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
    · rfl
  · intro r
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (S.Source × Bool)))
      fun x _ => isEmptyElim x.1, sub_zero]
    refine Eq.trans ?_ (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm))
    show 2 - 2 * (g : ℤ) - (Nat.card PEmpty.{1} + Nat.card T.Circle : ℕ) =
      (∑ _c : S.Circle, (1 : ℤ)) +
        ∑ _u : Unit, (2 - 2 * (g : ℤ) - (Nat.card S.Circle + Nat.card T.Circle : ℕ))
    simp [Nat.card_eq_fintype_card]
    ring
  · intro r
    refine Eq.trans ?_ (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm))
    show (∑ c, d c) + e = (∑ c, d c) + ∑ _u : Unit, e
    simp

/-- Discs under the upper circles of a connected surface leave a connected surface. -/
theorem connected_comp_caps [Fintype T.Circle] (d : T.Circle → ℕ) (g e : ℕ) :
    ((Handle.connected S T g e).comp (DottedDiscs.caps d)).IsHomeomorphic
      (Handle.connected S DisorientedSmoothing.empty g (e + ∑ c, d c)) := by
  let L := DottedDiscs.caps d
  let Y := Handle.connected S T g e
  let _ : Fintype L.Region := (inferInstance : Fintype T.Circle)
  let _ : Fintype Y.Region := (inferInstance : Fintype Unit)
  let _ : Fintype (T.Source × Bool) := Fintype.ofFinite _
  refine comp_isHomeomorphic_of (f := Y) (g := L) (Sum.elim id id) PEmpty.elim (fun _ => ())
    (fun _ => inl ()) (fun m => isEmptyElim m) (fun _ => rfl) (fun _ _ => rfl) (fun z => z.elim)
    (fun _ => rfl) ?_ ?_ (fun m => isEmptyElim m) (fun m => m.elim PEmpty.elim PEmpty.elim)
    (fun _ => rfl) (fun c => c.elim) (fun z => z.elim) (fun z => z.elim) ?_ ?_
  · rintro (z | z) <;> exact z.elim
  · rintro (u | c)
    · rfl
    · exact (Quot.sound (.inl ⟨c, rfl, rfl⟩)).symm
  · intro r
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (T.Source × Bool)))
      fun x _ => isEmptyElim x.1, sub_zero]
    refine Eq.trans ?_ (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm))
    show 2 - 2 * (g : ℤ) - (Nat.card S.Circle + Nat.card PEmpty.{1} : ℕ) =
      (∑ _u : Unit, (2 - 2 * (g : ℤ) - (Nat.card S.Circle + Nat.card T.Circle : ℕ))) +
        ∑ _c : T.Circle, (1 : ℤ)
    simp [Nat.card_eq_fintype_card]
    ring
  · intro r
    refine Eq.trans ?_ (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm)
      (Finset.sum_congr rfl fun a _ => (if_pos rfl).symm))
    show e + (∑ c, d c) = (∑ _u : Unit, e) + ∑ c, d c
    simp

/-- The value of a sphere with dots. -/
theorem ofSurface_sphere_dots (k : ℕ) :
    (DisCob.ofSurface (Handle.connected DisorientedSmoothing.empty DisorientedSmoothing.empty 0 k) :
      (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) =
      if k = 1 then 𝟙 _ else 0 := by
  rcases k with _ | _ | k
  · rw [if_neg (by omega)]
    refine ofSurface_eq_zero_of_sphere _ () (fun p => ?_) (by simp [Handle.connected,
      DisorientedSmoothing.empty, DisorientedSmoothing.ofCircles]) rfl
    rcases p with c | c | ⟨z, -⟩
    exacts [c.elim, c.elim, z.elim]
  · rw [if_pos rfl]
    exact Handle.ofSurface_dottedSphere
  · rw [if_neg (by omega)]
    exact ofSurface_eq_zero_of_two_le_dots _ () (Nat.le_add_left 2 k)

end CircleMorphisms

namespace DisCob

variable {S T : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source]
  [IsEmpty T.Sink]

variable (R ω S) in
/-- **The tautological module of circles**: morphisms from the empty smoothing to circles without
marks are one endomorphism of the empty smoothing for each choice of one or no dot on each circle,
read off by closing with the other discs. -/
def circlesEquiv [Fintype S.Circle] :
    ((of DisorientedSmoothing.empty : DisCob R ω) ⟶ of S) ≃ₗ[R]
      ((S.Circle → Bool) →
        ((of DisorientedSmoothing.empty : DisCob R ω) ⟶ of DisorientedSmoothing.empty)) where
  toFun x d := x ≫ ofSurface (DottedDiscs.caps (dotsOf fun c => !d c))
  map_add' x y := funext fun d => Preadditive.add_comp _ _ _ x y _
  map_smul' a x := funext fun d => Linear.smul_comp _ _ _ a x _
  invFun g := ∑ d, g d ≫ ofSurface (DottedDiscs.cups (dotsOf d))
  left_inv x := by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, ← id_eq_sum_caps_cups, Category.comp_id]
  right_inv g := funext fun d => by
    simp only [Preadditive.sum_comp, Category.assoc, cups_comp_caps_not]
    rw [Finset.sum_eq_single d (fun b _ hb => by rw [if_neg hb, Limits.comp_zero]) (by simp),
      if_pos rfl, Category.comp_id]

/-- Every morphism from the empty smoothing to circles is a combination of discs with at most one
dot each. -/
theorem exists_eq_sum_smul_cups [Fintype S.Circle]
    (x : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ of S) :
    ∃ a : (S.Circle → Bool) → R,
      x = ∑ d, a d • (ofSurface (DottedDiscs.cups (dotsOf d)) :
        (of DisorientedSmoothing.empty : DisCob R ω) ⟶ of S) := by
  choose a ha using fun d => exists_eq_smul_id (circlesEquiv R ω S x d)
  refine ⟨a, ((circlesEquiv R ω S).symm_apply_apply x).symm.trans ?_⟩
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ha d, Linear.smul_comp, Category.id_comp]

/-- Where scalars act faithfully on the empty surface the discs are independent. -/
theorem linearIndependent_cups [Fintype S.Circle]
    (h : ∀ c : R, c • 𝟙 (of DisorientedSmoothing.empty : DisCob R ω) = 0 → c = 0) :
    LinearIndependent R fun d : S.Circle → Bool =>
      (ofSurface (DottedDiscs.cups (dotsOf d)) :
        (of DisorientedSmoothing.empty : DisCob R ω) ⟶ of S) := by
  refine Fintype.linearIndependent_iff.2 fun a ha d => h _ ?_
  have e := congrArg (· ≫ ofSurface (DottedDiscs.caps (dotsOf fun c => !d c))) ha
  simp only [Preadditive.sum_comp, Linear.smul_comp, cups_comp_caps_not, Limits.zero_comp] at e
  rw [Finset.sum_eq_single d (fun b _ hb => by rw [if_neg hb, smul_zero]) (by simp),
    if_pos rfl] at e
  exact e

variable (S) in
/-- **`V ^ ⊗ k`**: where scalars act faithfully on the empty surface the morphisms from it to `k`
circles are free on the `2 ^ k` choices of `v₊` or `v₋` at each circle. -/
def cupsBasis [Fintype S.Circle]
    (h : ∀ c : R, c • 𝟙 (of DisorientedSmoothing.empty : DisCob R ω) = 0 → c = 0) :
    Module.Basis (S.Circle → Bool) R ((of DisorientedSmoothing.empty : DisCob R ω) ⟶ of S) :=
  Module.Basis.mk (linearIndependent_cups h) fun x _ => by
    obtain ⟨a, rfl⟩ := exists_eq_sum_smul_cups x
    exact Submodule.sum_mem _ fun d _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)

/-- A connected surface of genus zero without dots takes discs to the sum of the discs above that
make with them, closed by the complementary discs, a sphere with one dot. -/
theorem cups_comp_connected [Fintype S.Circle] [Fintype T.Circle] (d : S.Circle → Bool)
    [IsEmpty (EndMark S T)] :
    (ofSurface (DottedDiscs.cups (dotsOf d)) :
        (of DisorientedSmoothing.empty : DisCob R ω) ⟶ of S) ≫
        ofSurface (Handle.connected S T 0 0) =
      ∑ d' : T.Circle → Bool,
        if (∑ c, dotsOf d c) + ∑ c, dotsOf (fun c => !d' c) c = 1 then
          ofSurface (DottedDiscs.cups (dotsOf d')) else 0 := by
  rw [SplitSlide.ofSurface_comp (CircleMorphisms.cups_comp_connected _ 0 0)]
  refine ((circlesEquiv R ω T).symm_apply_apply _).symm.trans (Finset.sum_congr rfl fun d' _ => ?_)
  show ((ofSurface (Handle.connected DisorientedSmoothing.empty T 0 ((∑ c, dotsOf d c) + 0)) :
      (of DisorientedSmoothing.empty : DisCob R ω) ⟶ of T) ≫
    ofSurface (DottedDiscs.caps (dotsOf fun c => !d' c))) ≫ _ = _
  erw [SplitSlide.ofSurface_comp (CircleMorphisms.connected_comp_caps _ 0 _),
    CircleMorphisms.ofSurface_sphere_dots]
  simp only [add_zero]
  split_ifs
  · exact Category.id_comp _
  · exact Limits.zero_comp

local instance : IsEmpty Discs.circle.Source := inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty Discs.circle.Sink := inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty (DisorientedSmoothing.ofCircles Bool).Source :=
  inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty (DisorientedSmoothing.ofCircles Bool).Sink :=
  inferInstanceAs (IsEmpty PEmpty)

local instance : Fintype Discs.circle.Circle := inferInstanceAs (Fintype Unit)

local instance : Fintype (DisorientedSmoothing.ofCircles Bool).Circle :=
  inferInstanceAs (Fintype Bool)

local instance : IsEmpty (EndMark (DisorientedSmoothing.ofCircles Bool) Discs.circle) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

local instance : IsEmpty (EndMark Discs.circle (DisorientedSmoothing.ofCircles Bool)) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

/-- Two discs, with a dot where `p` or `q` holds, over two circles. -/
def cupPair (p q : Bool) :
    (of DisorientedSmoothing.empty : DisCob R ω) ⟶ of (DisorientedSmoothing.ofCircles Bool) :=
  ofSurface (DottedDiscs.cups (dotsOf fun b : Bool => bif b then p else q))

/-- **Merging**: `v₊` is a unit and `v₋ v₋ = 0`. -/
theorem cupPair_comp_merge (p q : Bool) :
    (cupPair p q : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) ≫
        ofSurface (Handle.connected (DisorientedSmoothing.ofCircles Bool) Discs.circle 0 0) =
      if p && q then 0 else cupDisc (p || q) := by
  let d : (DisorientedSmoothing.ofCircles Bool).Circle → Bool := fun b : Bool => bif b then p else q
  refine (cups_comp_connected (T := Discs.circle) d).trans ?_
  have hs : ∀ d' : Unit → Bool, (∑ b : Bool, (if d b then 1 else 0 : ℕ)) +
      (∑ c : Unit, (if !d' c then 1 else 0 : ℕ)) = 1 ↔ (p && q) = false ∧ d' () = (p || q) := by
    intro d'
    rw [Fintype.sum_bool, Fintype.sum_unique]
    show (if (bif true then p else q) then 1 else 0) +
      (if (bif false then p else q) then 1 else 0) +
      (if !d' () then 1 else 0) = 1 ↔ _
    cases p <;> cases q <;> cases d' () <;> simp
  rw [Finset.sum_eq_single (fun _ => p || q)]
  · cases hpq : p && q
    · exact if_pos ((hs fun _ => p || q).2 ⟨hpq, rfl⟩)
    · exact if_neg fun e => by simpa [hpq] using ((hs fun _ => p || q).1 e).1
  · intro d' _ hd
    exact if_neg fun e => hd (funext fun _ => ((hs d').1 e).2)
  · intro h
    exact absurd (Finset.mem_univ (α := Discs.circle.Circle → Bool) _) h

/-- **Splitting**: `v₊ ↦ v₊ v₋ + v₋ v₊` and `v₋ ↦ v₋ v₋`. -/
theorem cupDisc_comp_split (p : Bool) :
    (cupDisc p : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) ≫
        ofSurface (Handle.connected Discs.circle (DisorientedSmoothing.ofCircles Bool) 0 0) =
      if p then cupPair true true else cupPair false true + cupPair true false := by
  refine (cups_comp_connected (T := DisorientedSmoothing.ofCircles Bool)
    (fun _ : Discs.circle.Circle => p)).trans ?_
  have hs : ∀ d' : Bool → Bool, (∑ _c : Unit, (if p then 1 else 0 : ℕ)) +
      (∑ b : Bool, (if !d' b then 1 else 0 : ℕ)) = 1 ↔
      (p = true ∧ d' true = true ∧ d' false = true) ∨ (p = false ∧ d' true = !d' false) := by
    intro d'
    rw [Fintype.sum_bool, Fintype.sum_unique]
    cases p <;> cases d' true <;> cases d' false <;> simp
  have hf : ∀ (d' : Bool → Bool) (u v : Bool), d' true = u → d' false = v →
      d' = fun b => bif b then u else v := fun d' u v hu hv => funext fun b => by
    cases b
    exacts [hv, hu]
  cases p
  · refine (Finset.sum_eq_add (fun b : Bool => bif b then false else true)
      (fun b : Bool => bif b then true else false) (fun e => by simpa using congrFun e true)
      (fun d' _ hd => if_neg fun e => ?_)
      (fun h => absurd (Finset.mem_univ (α := (DisorientedSmoothing.ofCircles Bool).Circle → Bool)
        _) h)
      (fun h => absurd (Finset.mem_univ (α := (DisorientedSmoothing.ofCircles Bool).Circle → Bool)
        _) h)).trans ?_
    · rcases (hs d').1 e with ⟨h, -⟩ | ⟨-, h⟩
      · exact Bool.noConfusion h
      · cases h' : d' false
        · exact hd.2 (hf d' _ _ (h.trans (by rw [h']; rfl)) h')
        · exact hd.1 (hf d' _ _ (h.trans (by rw [h']; rfl)) h')
    · exact congrArg₂ (· + ·) (if_pos ((hs _).2 (.inr ⟨rfl, rfl⟩)))
        (if_pos ((hs _).2 (.inr ⟨rfl, rfl⟩)))
  · refine (Finset.sum_eq_single (fun b : Bool => bif b then true else true)
      (fun d' _ hd => if_neg fun e => ?_)
      (fun h => absurd (Finset.mem_univ (α := (DisorientedSmoothing.ofCircles Bool).Circle → Bool)
        _) h)).trans ?_
    · rcases (hs d').1 e with ⟨-, h, h'⟩ | ⟨h, -⟩
      · exact hd (hf d' _ _ h h')
      · exact Bool.noConfusion h
    · exact if_pos ((hs _).2 (.inl ⟨rfl, rfl, rfl⟩))

end DisCob

end ClarkMorrisonWalker

end
