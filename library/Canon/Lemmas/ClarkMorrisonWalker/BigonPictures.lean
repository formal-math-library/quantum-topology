/-
The pictures of a bigon of strands of opposite directions closed up to a circle.
-/
import Canon.Lemmas.ClarkMorrisonWalker.AddCircles
import Canon.Lemmas.ClarkMorrisonWalker.CurlMerge

/-!
# The pictures of a closed bigon

A bigon of two strands of opposite directions closed up to a circle has, at its middle height, three
circles and a circle with four marks; below and above stand a marked circle beside a circle.  The
saddles to and from the three circles split off and merge the middle one, so by neck cutting the
three circles cancel with the two outer heights, and the circle with four marks is the flat circle:
Lemma A.4 of Clark, Morrison and Walker for opposite directions.

## Main results

* `ClarkMorrisonWalker.BigonPictures.exists_contraction`: a square whose middle object splits.
* `ClarkMorrisonWalker.BigonPictures.exists_homotopy`: the homotopy inverse on the pictures.
-/

noncomputable section

namespace ClarkMorrisonWalker.BigonPictures

open CategoryTheory Sum

section square

universe v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] {O P Q Q' S N : 𝒞} {a : P ⟶ Q} {b : P ⟶ Q'}
  {c : Q ⟶ S} {e : Q' ⟶ S} {i : O ⟶ Q}

/-- **Cancelling a split middle object**: in a square `P ⟶ Q ⊕ Q' ⟶ S` with maps `i` and `j` of
`O`, if `p`, `p'`, `ι`, `ι'` cut `Q` at a neck, `a ≫ p` and `ι ≫ c` and `j` are isomorphisms and
`i ≫ p` vanishes, then `O` is the square up to homotopy: `g` and `j.inv` are a chain map back,
inverse to `i` and `j` up to the homotopy `h₀`, `h₁`. -/
theorem exists_contraction {p p' : Q ⟶ N} {ι ι' : N ⟶ Q} (j : O ≅ Q') (A : P ≅ N) (B : N ≅ S)
    (hA : a ≫ p = A.hom) (hB : ι ≫ c = B.hom)
    (hneck : p' ≫ ι + p ≫ ι' = 𝟙 Q) (hi : i ≫ p = 0) (hd : a ≫ c + b ≫ e = 0)
    (hφ : i ≫ c + j.hom ≫ e = 0) :
    ∃ (h₀ : Q ⟶ P) (h₁ : S ⟶ Q) (g : Q ⟶ O),
      a ≫ h₀ = 𝟙 P ∧ h₁ ≫ c = 𝟙 S ∧ i ≫ g + j.hom ≫ j.inv = 𝟙 O ∧ a ≫ g + b ≫ j.inv = 0 ∧
      g ≫ i + (h₀ ≫ a + c ≫ h₁) = 𝟙 Q ∧ g ≫ j.hom + h₀ ≫ b = 0 ∧ j.inv ≫ i + e ≫ h₁ = 0 := by
  let h₀ : Q ⟶ P := p ≫ A.inv
  let h₁ : S ⟶ Q := B.inv ≫ ι
  let g : Q ⟶ O := -(h₀ ≫ b ≫ j.inv)
  have ha : a ≫ h₀ = 𝟙 P := by rw [← Category.assoc, hA, A.hom_inv_id]
  have hc : h₁ ≫ c = 𝟙 S := by rw [Category.assoc, hB, B.inv_hom_id]
  have hig : i ≫ g = 0 := by simp [g, h₀, reassoc_of% hi]
  have hi' : i = (i ≫ p') ≫ ι := by
    conv_lhs => rw [← Category.comp_id i, ← hneck]
    rw [Preadditive.comp_add, Category.assoc, reassoc_of% hi, Limits.zero_comp, add_zero]
  have hi₁ : i ≫ c ≫ h₁ = i := by
    have hB' : ι ≫ c ≫ h₁ = ι := by rw [reassoc_of% hB, B.hom_inv_id_assoc]
    conv_lhs => rw [hi', Category.assoc, hB']
    exact hi'.symm
  have hje : e = -(j.inv ≫ i ≫ c) := by
    rw [← cancel_epi j.hom, Preadditive.comp_neg, j.hom_inv_id_assoc]
    exact eq_neg_of_add_eq_zero_right hφ
  have hki : j.inv ≫ i + e ≫ h₁ = 0 := by
    rw [hje, Preadditive.neg_comp, Category.assoc, Category.assoc, hi₁, add_neg_cancel]
  have hbe : (h₀ ≫ b ≫ j.inv) ≫ i = h₀ ≫ a ≫ c ≫ h₁ := by
    have h : b ≫ j.inv ≫ i = a ≫ c ≫ h₁ := by
      have hbe' : b ≫ e ≫ h₁ = -(a ≫ c ≫ h₁) := by
        rw [← Category.assoc b, eq_neg_of_add_eq_zero_right hd, Preadditive.neg_comp,
          Category.assoc]
      rw [eq_neg_of_add_eq_zero_left hki, Preadditive.comp_neg, hbe', neg_neg]
    exact (Category.assoc h₀ _ i).trans (congrArg (h₀ ≫ ·) ((Category.assoc b _ i).trans h))
  have hid : h₀ ≫ a + c ≫ h₁ - h₀ ≫ a ≫ c ≫ h₁ = 𝟙 Q := by
    have ha' : a = (a ≫ p') ≫ ι + A.hom ≫ ι' := by
      conv_lhs => rw [← Category.comp_id a, ← hneck]
      rw [Preadditive.comp_add, ← hA, Category.assoc, Category.assoc]
    have hc' : c = p' ≫ B.hom + p ≫ (ι' ≫ c) := by
      conv_lhs => rw [← Category.id_comp c, ← hneck]
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, hB]
    have e₁ : h₀ ≫ a = p ≫ A.inv ≫ a ≫ p' ≫ ι + p ≫ ι' := by
      conv_lhs => rw [ha']
      simp only [h₀, Preadditive.comp_add, Category.assoc, A.inv_hom_id_assoc]
    have e₂ : c ≫ h₁ = p' ≫ ι + p ≫ ι' ≫ c ≫ B.inv ≫ ι := by
      conv_lhs => rw [hc']
      simp only [h₁, Preadditive.add_comp, Category.assoc, B.hom_inv_id_assoc]
    have e₃ : h₀ ≫ a ≫ c ≫ h₁ = p ≫ A.inv ≫ a ≫ p' ≫ ι + p ≫ ι' ≫ c ≫ B.inv ≫ ι := by
      have hac : a ≫ c = a ≫ p' ≫ B.hom + A.hom ≫ ι' ≫ c := by
        conv_lhs => rw [ha']
        simp only [Preadditive.add_comp, Category.assoc, hB]
      rw [← Category.assoc a, hac]
      simp only [h₀, h₁, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        A.inv_hom_id_assoc, B.hom_inv_id_assoc]
    refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) e₁ e₂) e₃).trans ?_
    conv_rhs => rw [← hneck]
    abel
  refine ⟨h₀, h₁, g, ha, hc, ?_, ?_, ?_, ?_, hki⟩
  · rw [hig, zero_add, j.hom_inv_id]
  · simp [g, reassoc_of% ha]
  · rw [Preadditive.neg_comp, hbe, ← hid]
    abel
  · simp [g]

end square


section tables

open LocalPicture DisorientedSurface SplitSlide CurlPictures CurlMerge

set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false

/-- Three circles: `inl false` the middle one. -/
abbrev threeCircles : DisorientedSmoothing := two.addCircles Unit

/-- Two circles. -/
abbrev twoCircles : DisorientedSmoothing := one.addCircles Unit

/-- A marked circle beside a circle. -/
abbrev markedBeside : DisorientedSmoothing := marked.addCircles Unit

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

local instance {X : DisorientedSurface A B} [Fintype X.Region] [Fintype C] :
    Fintype (X.addCircles C).Region :=
  inferInstanceAs (Fintype (X.Region ⊕ C))

local instance {X : DisorientedSurface A B} [DecidableEq X.Region] [DecidableEq C] :
    DecidableEq (X.addCircles C).Region :=
  inferInstanceAs (DecidableEq (X.Region ⊕ C))

local instance {X : DisorientedSurface A B} [Fintype X.Seam] : Fintype (X.addCircles C).Seam :=
  inferInstanceAs (Fintype X.Seam)

local instance {X : DisorientedSurface A B} [DecidableEq X.Seam] :
    DecidableEq (X.addCircles C).Seam :=
  inferInstanceAs (DecidableEq X.Seam)

local instance : Fintype disc.Region := inferInstanceAs (Fintype Unit)

local instance : DecidableEq disc.Region := inferInstanceAs (DecidableEq Unit)

local instance : Fintype disc.Seam := inferInstanceAs (Fintype PEmpty)

local instance : DecidableEq disc.Seam := inferInstanceAs (DecidableEq PEmpty)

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


/-- The exchange of the two circles. -/
def swapTwo : SmoothingIso twoCircles twoCircles where
  circle := Equiv.sumComm Unit Unit
  source := Equiv.refl _
  sink := Equiv.refl _
  interval_source s := s.elim

/-- The exchange of the outer two of three circles. -/
def swapThree : SmoothingIso threeCircles threeCircles where
  circle :=
    { toFun := Sum.elim (fun b : Bool => if b then inr () else inl false) fun _ => inl true
      invFun := Sum.elim (fun b : Bool => if b then inr () else inl false) fun _ => inl true
      left_inv := by rintro ((_ | _) | _) <;> rfl
      right_inv := by rintro ((_ | _) | _) <;> rfl }
  source := Equiv.refl _
  sink := Equiv.refl _
  interval_source s := s.elim

/-- A disc on the middle of three circles is seen alike from both sides. -/
theorem cup_swap :
    ((cup.addCircles Unit).carry swapTwo swapThree).IsHomeomorphic (cup.addCircles Unit) := by
  refine ⟨Equiv.refl _,
    { toFun := Sum.elim (fun b : Bool => if b then inr () else inl false) fun _ => inl true
      invFun := Sum.elim (fun b : Bool => if b then inr () else inl false) fun _ => inl true
      left_inv := by rintro ((_ | _) | _) <;> rfl
      right_inv := by rintro ((_ | _) | _) <;> rfl }, fun _ => rfl, ?_, ?_, ?_⟩
  · rintro ((c | c) | ((_ | _) | c) | ⟨z, b⟩) <;> first | exact z.elim | rfl
  · rintro ((_ | _) | _) <;> rfl
  · rintro ((_ | _) | _) <;> rfl

/-- Exchanging twice is the product. -/
theorem product_swap :
    ((DisorientedSurface.product twoCircles).carry swapTwo swapTwo).IsHomeomorphic
      (DisorientedSurface.product twoCircles) := by
  refine ⟨Equiv.refl _, (Equiv.sumComm Unit Unit).sumCongr (Equiv.refl _), fun m => ?_,
    ?_, ?_, ?_⟩
  · rcases m with (s | s) | (s | s) <;> exact s.elim
  · rintro ((c | c) | (c | c) | ⟨s | s, b⟩) <;> first | exact s.elim | rfl
  · rintro ((c | c) | ⟨s, b⟩) <;> first | exact s.elim | rfl
  · rintro ((c | c) | ⟨s, b⟩) <;> first | exact s.elim | rfl

/-- The flat circle split into the two outer ones. -/
@[reducible] def pants : DisorientedSurface one twoCircles :=
  ofTable (Z := PEmpty) (K := Unit) (fun m => m.elim (Sum.elim PEmpty.elim PEmpty.elim)
      (Sum.elim PEmpty.elim PEmpty.elim))
    (fun _ => ()) (fun _ => -1)
    (fun | inl _ => none | inr (inl c) => some c.isLeft | inr (inr z) => z.1.elim)
    (fun
      | none => inl ()
      | some true => inr (inl (inl ()))
      | some false => inr (inl (inr ())))
    (by unfold IsTable; decide +kernel)

/-- The flat circle split into the outer two of three circles, the middle one bounding a disc. -/
@[reducible] def pantsDisc : DisorientedSurface one threeCircles :=
  ofTable (Z := PEmpty) (K := Bool) (fun m => m.elim (Sum.elim PEmpty.elim PEmpty.elim)
      (Sum.elim PEmpty.elim PEmpty.elim))
    (fun
      | inl _ => true
      | inr (inl (inl (b : Bool))) => b
      | inr (inl (inr _)) => true
      | inr (inr z) => z.1.elim)
    (fun b => if b then -1 else 1)
    (fun | inl _ => none | inr (inl c) => some c | inr (inr z) => z.1.elim)
    (fun | none => inl () | some c => inr (inl c)) (by unfold IsTable; decide +kernel)

/-- The flat circle into the middle height is the split circle with a disc beside it. -/
theorem pants_cup : (pants.comp (cup.addCircles Unit)).IsHomeomorphic pantsDisc := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim id id) (φ' := inl)
    (ψ := Sum.elim (fun _ => true) (Sum.elim id fun _ => true))
    (ψ' := fun b : Bool => if b then inl () else inr (inl false)) ?_
  unfold IsGluing
  decide +kernel

/-- A marked circle with a bend beside its seam: `none` the side of the fringe. -/
@[reducible] def addBend : DisorientedSurface marked fourMarks :=
  ofTable (Z := Option Bool) (K := Option Bool)
    (fun
      | inl (inl _) => some true
      | inl (inr _) => some false
      | inr (inl (s : Bool)) => if s then some true else none
      | inr (inr (t : Bool)) => if t then none else some false)
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim
      | inr (inr (z, b)) => if b then none else some z.isSome)
    (fun _ => 1)
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim
      | inr (inr (z, b)) => if b then none else some z.isSome)
    (fun
      | none => inr (inr (some true, true))
      | some true => inr (inr (some true, false))
      | some false => inr (inr (none, false)))
    (by unfold IsTable; decide +kernel)

/-- The same upside down. -/
@[reducible] def removeBend : DisorientedSurface fourMarks marked :=
  ofTable (Z := Option Bool) (K := Option Bool)
    (fun
      | inr (inl _) => some true
      | inr (inr _) => some false
      | inl (inl (s : Bool)) => if s then some true else none
      | inl (inr (t : Bool)) => if t then none else some false)
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim
      | inr (inr (z, b)) => if b then none else some z.isSome)
    (fun _ => 1)
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim
      | inr (inr (z, b)) => if b then none else some z.isSome)
    (fun
      | none => inr (inr (some true, true))
      | some true => inr (inr (some true, false))
      | some false => inr (inr (none, false)))
    (by unfold IsTable; decide +kernel)

/-- The flat circle into the circle with four marks: `none` the annulus. -/
@[reducible] def intoFour : DisorientedSurface one fourMarks :=
  ofTable (Z := Bool) (K := Option Bool)
    (fun
      | inl m => m.elim PEmpty.elim PEmpty.elim
      | inr (inl (s : Bool)) => s
      | inr (inr (t : Bool)) => !t)
    (fun | inl _ => none | inr (inl c) => c.elim | inr (inr (z, b)) => if b then none else some z)
    (fun r => if r = none then 0 else 1)
    (fun
      | inl _ => none
      | inr (inl c) => c.elim
      | inr (inr (z, b)) => some (if b then none else some z))
    (fun
      | none => inl ()
      | some none => inr (inr (true, true))
      | some (some z) => inr (inr (z, false)))
    (by unfold IsTable; decide +kernel)

/-- It is a seam into a marked circle and a bend. -/
theorem toMarked_addBend : (toMarked.comp addBend).IsHomeomorphic intoFour := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim (fun _ => true) fun z => z.isSome)
    (φ' := fun z : Bool => if z then inr (some true) else inr none)
    (ψ := Sum.elim (fun b : Bool => if b then none else some true) id) (ψ' := inr) ?_
  unfold IsGluing
  decide +kernel

/-- The product of a marked circle with a small closed seam: `some false` the small disc. -/
@[reducible] def seamStrip : DisorientedSurface marked marked :=
  ofTable (Z := Option Bool) (K := Option Bool)
    (fun | inl m => some m.isLeft | inr m => some m.isLeft)
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim
      | inr (inr (z, b)) => if b then none else some z.isSome)
    (fun r => if r = none then 0 else 1)
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim
      | inr (inr (z, b)) => (z.isSome, b))
    (fun x => inr (inr (if x.1 then some true else none, x.2)))
    (by unfold IsTable; decide +kernel)

/-- A bend and its reverse leave a small closed seam. -/
theorem addBend_removeBend : (addBend.comp removeBend).IsHomeomorphic seamStrip := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim id id) (φ' := inl)
    (ψ := Sum.elim id id) (ψ' := inl) ?_
  unfold IsGluing
  decide +kernel

/-- The product of a marked circle with a hole beside its seams. -/
@[reducible] def besideHole : DisorientedSurface marked (marked.disjointUnion one) :=
  ofTable (Z := Bool) (K := Bool)
    (fun
      | inl m => m.isLeft
      | inr (inl (inl _)) => true
      | inr (inr (inl _)) => false
      | inr (inl (inr s)) => s.elim
      | inr (inr (inr t)) => t.elim)
    (fun
      | inl c => c.elim
      | inr (inl (inl c)) => c.elim
      | inr (inl (inr _)) => true
      | inr (inr x) => x.2)
    (fun b => if b then 0 else 1)
    (fun
      | inl c => c.elim
      | inr (inl (inl c)) => c.elim
      | inr (inl (inr _)) => none
      | inr (inr x) => some x.2)
    (fun | none => inr (inl (inr ())) | some b => inr (inr (true, b)))
    (by unfold IsTable; decide +kernel)

/-- A small seam in that hole. -/
theorem besideHole_seamDisc :
    (besideHole.comp ((seamDisc false).insertPicture marked)).IsHomeomorphic seamStrip := by
  refine comp_isHomeomorphic_of_check
    (φ := fun | inl z => some z | inr (inl m) => some m.isLeft | inr (inr _) => none)
    (φ' := fun | none => inr (inr ()) | some z => inl z)
    (ψ := fun
      | inl (b : Bool) => if b then none else some true
      | inr (inl (inl c)) => c.elim
      | inr (inl (inr x)) => if x.2 then none else some true
      | inr (inr (r : Bool)) => if r then some false else none)
    (ψ' := fun
      | none => inl true
      | some true => inl false
      | some false => inr (inr true)) ?_
  unfold IsGluing
  decide +kernel

/-- A disc fills that hole. -/
theorem besideHole_disc :
    (besideHole.comp (disc.insertPicture marked)).IsHomeomorphic
      (DisorientedSurface.product marked) := by
  refine comp_isHomeomorphic_of_check
    (φ := fun
      | inl z => if z then inl () else inr ()
      | inr (inl m) => m
      | inr (inr z) => z.elim)
    (φ' := fun m => inr (inl m))
    (ψ := fun
      | inl b => inr ((), b)
      | inr (inl r) => r
      | inr (inr _) => inr ((), true))
    (ψ' := fun | inl c => c.elim | inr x => inl x.2) ?_
  unfold IsGluing
  decide +kernel

/-- Two bends at one interval and the product elsewhere. -/
@[reducible] def bendsFour : DisorientedSurface fourMarks fourMarks :=
  ofTable (Z := Bool × Bool) (K := Option (Option Bool))
    (fun
      | inl (inl (s : Bool)) => if s then (true, true) else (false, false)
      | inl (inr (t : Bool)) => if t then (false, false) else (true, false)
      | inr (inl (s : Bool)) => if s then (true, true) else (false, true)
      | inr (inr (t : Bool)) => if t then (false, true) else (true, false))
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim
      | inr (inr (z, b)) => if b then none else some (if z.1 then none else some z.2))
    (fun _ => 1)
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim
      | inr (inr (z, b)) => if b then none else some (if z.1 then none else some z.2))
    (fun
      | none => inr (inr ((true, true), true))
      | some none => inr (inr ((true, true), false))
      | some (some q) => inr (inr ((false, q), false)))
    (by unfold IsTable; decide +kernel)

/-- A bend taken away and put back. -/
theorem removeBend_addBend : (removeBend.comp addBend).IsHomeomorphic bendsFour := by
  refine comp_isHomeomorphic_of_check
    (φ := Sum.elim (fun | none => (false, false) | some q => (true, q))
      fun | none => (false, true) | some q => (true, q))
    (φ' := fun
      | (true, q) => inl (some q)
      | (false, q) => if q then inr none else inl none)
    (ψ := Sum.elim
      (fun | none => none | some true => some none | some false => some (some false))
      fun | none => none | some true => some none | some false => some (some true))
    (ψ' := fun
      | none => inl none
      | some none => inl (some true)
      | some (some q) => if q then inr (some false) else inl (some false)) ?_
  unfold IsGluing
  decide +kernel

/-- The outside of a disc that crosses the two seams at the interval of the bend. -/
@[reducible] def besideTwoSeams : DisorientedSurface fourMarks (fourMarks.disjointUnion fourMarks) :=
  ofTable (Z := (Bool × Bool) ⊕ Bool) (K := Bool ⊕ Option Bool)
    (fun
      | inl (inl (s : Bool)) => if s then inr true else inl (true, true)
      | inl (inr (t : Bool)) => if t then inl (false, false) else inr false
      | inr (inl (inl (s : Bool))) => if s then inr true else inl (true, false)
      | inr (inl (inr (z : Bool))) => inl (z, true)
      | inr (inr (inl (t : Bool))) => if t then inl (false, true) else inr false
      | inr (inr (inr (z : Bool))) => inl (z, false))
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim PEmpty.elim PEmpty.elim
      | inr (inr (inl (z, p), b)) => if b then inl z else inr (some (z != p))
      | inr (inr (inr v, b)) => if b then inl (!v) else inr none)
    (fun _ => 1)
    (fun
      | inl c => c.elim
      | inr (inl c) => c.elim PEmpty.elim PEmpty.elim
      | inr (inr (inl (z, p), b)) => if b then inl z else inr (some (z != p))
      | inr (inr (inr v, b)) => if b then inl (!v) else inr none)
    (fun
      | inl z => inr (inr (inr (!z), true))
      | inr none => inr (inr (inr true, false))
      | inr (some q) => inr (inr (inl (true, !q), false)))
    (by unfold IsTable; decide +kernel)

/-- Facing seams in the disc are the two bends. -/
theorem besideTwoSeams_facing :
    (besideTwoSeams.comp (facingSeams.insertPicture fourMarks)).IsHomeomorphic bendsFour := by
  refine comp_isHomeomorphic_of_check
    (φ := fun
      | inl (inl x) => (false, x.1 != x.2)
      | inl (inr v) => (true, v)
      | inr (inl (inl (s : Bool))) => if s then (true, true) else (false, true)
      | inr (inl (inr (t : Bool))) => if t then (false, true) else (true, false)
      | inr (inr (s : Bool)) => (false, !s))
    (φ' := fun
      | (true, v) => inl (inr v)
      | (false, q) => inr (inr (!q)))
    (ψ := fun
      | inl (inl _) => none
      | inl (inr r) => some r
      | inr (inl (inl c)) => c.elim
      | inr (inl (inr ((s : Bool), b))) =>
        if b then none else if s then some none else some (some true)
      | inr (inr r) => r.elim none fun s : Bool => some (some (!s)))
    (ψ' := fun | none => inr (inr none) | some r => inl (inr r)) ?_
  unfold IsGluing
  decide +kernel

/-- Turned seams in the disc are the product. -/
theorem besideTwoSeams_turned :
    (besideTwoSeams.comp (turnedSeams.insertPicture fourMarks)).IsHomeomorphic
      (DisorientedSurface.product fourMarks) := by
  refine comp_isHomeomorphic_of_check
    (φ := fun
      | inl (inl x) => if x.1 then inl false else inr true
      | inl (inr v) => if v then inl true else inr false
      | inr (inl m) => m
      | inr (inr (z : Bool)) => if z then inl false else inr true)
    (φ' := fun
      | inl (s : Bool) => if s then inr (inl (inl s)) else inr (inr true)
      | inr (t : Bool) => if t then inr (inr false) else inr (inl (inr t)))
    (ψ := fun
      | inl (inl z) => inr (!z, true)
      | inl (inr none) => inr (true, false)
      | inl (inr (some _)) => inr (false, false)
      | inr (inl r) => r
      | inr (inr r) => r.elim (inr (false, false)) fun z : Bool => inr (!z, true))
    (ψ' := fun
      | inl c => c.elim
      | inr ((s : Bool), b) =>
        if b then inl (inl (!s)) else if s then inl (inr none) else inl (inr (some true))) ?_
  unfold IsGluing
  decide +kernel

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A bend and its reverse are `ω⁻¹` times the product, either way. -/
theorem addBend_comp_removeBend :
    (DisCob.ofSurface addBend : (DisCob.of marked : DisCob R ω) ⟶ DisCob.of fourMarks) ≫
        DisCob.ofSurface removeBend = ((ω⁻¹ : Rˣ) : R) • 𝟙 _ ∧
      (DisCob.ofSurface removeBend : (DisCob.of fourMarks : DisCob R ω) ⟶ DisCob.of marked) ≫
        DisCob.ofSurface addBend = ((ω⁻¹ : Rˣ) : R) • 𝟙 _ := by
  constructor
  · rw [ofSurface_comp addBend_removeBend, ← ofSurface_comp besideHole_seamDisc,
      ofSurface_insertPicture_eq (Q := disc) (a := ((ω⁻¹ : Rˣ) : R)) (by simp [localRelations]),
      Linear.comp_smul, ofSurface_comp besideHole_disc, DisCob.ofSurface_product]
  · rw [ofSurface_comp removeBend_addBend, ← ofSurface_comp besideTwoSeams_facing,
      ofSurface_insertPicture_eq (Q := turnedSeams) (a := ((ω⁻¹ : Rˣ) : R))
        (by simp [localRelations]),
      Linear.comp_smul, ofSurface_comp besideTwoSeams_turned, DisCob.ofSurface_product]

/-- The flat circle is the circle with four marks. -/
def intoFourIso : (DisCob.of one : DisCob R ω) ≅ DisCob.of fourMarks where
  hom := DisCob.ofSurface intoFour
  inv := (ω : R) ^ 2 • (DisCob.ofSurface removeBend ≫ DisCob.ofSurface ofMarked)
  hom_inv_id := by
    have h : (DisCob.ofSurface toMarked : (DisCob.of one : DisCob R ω) ⟶ DisCob.of marked) ≫
        DisCob.ofSurface ofMarked = ((ω⁻¹ : Rˣ) : R) • 𝟙 _ :=
      toMarkedAt_comp_ofMarkedAt true
    rw [← ofSurface_comp toMarked_addBend, Linear.comp_smul, Category.assoc,
      reassoc_of% (addBend_comp_removeBend (R := R) (ω := ω)).1]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, h, smul_smul]
    simp [pow_two, mul_assoc]
  inv_hom_id := by
    rw [← ofSurface_comp toMarked_addBend, Linear.smul_comp, Category.assoc,
      reassoc_of% (ofMarked_comp_toMarked (R := R) (ω := ω))]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      (addBend_comp_removeBend (R := R) (ω := ω)).2, smul_smul]
    simp [pow_two, mul_assoc]

/-- A unit multiple of an isomorphism. -/
def smulIso {X Y : DisCob R ω} (u : Rˣ) (e : X ≅ Y) : X ≅ Y where
  hom := (u : R) • e.hom
  inv := ((u⁻¹ : Rˣ) : R) • e.inv
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, e.hom_inv_id, smul_smul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, e.inv_hom_id, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]

/-- The two circles exchanged, as an isomorphism. -/
def swapTwoIso : (DisCob.of twoCircles : DisCob R ω) ≅ DisCob.of twoCircles :=
  let w := DisCob.ofSurface ((DisorientedSurface.product twoCircles).carry swapTwo
    (SmoothingIso.refl twoCircles))
  let w' := DisCob.ofSurface ((DisorientedSurface.product twoCircles).carry
    (SmoothingIso.refl twoCircles) swapTwo)
  { hom := w
    inv := w'
    hom_inv_id := (ofSurface_comp ((carry_comp_carry _ _ _ _ _).trans
      (((isHomeomorphic_product_comp _).carry _ _).trans product_swap))).trans
      DisCob.ofSurface_product
    inv_hom_id := (ofSurface_comp ((carry_comp_carry _ _ _ _ _).trans
      (((isHomeomorphic_product_comp _).carry _ _).trans (carry_refl _)))).trans
      DisCob.ofSurface_product }

variable (k : Bool)

/-- The saddle that merges the middle circle with the other outer one. -/
@[reducible] def mergingOther : DisorientedSurface threeCircles markedBeside :=
  ((merging k).addCircles Unit).carry swapThree (SmoothingIso.refl markedBeside)

/-- **Lemma A.4 on the pictures**: if the square of the bigon squares to zero and the two entries
into the middle height are a chain map, the flat circle is the bigon up to homotopy. -/
theorem exists_homotopy (σ τ κ : Rˣ)
    {b : (DisCob.of markedBeside : DisCob R ω) ⟶ DisCob.of fourMarks}
    {e : (DisCob.of fourMarks : DisCob R ω) ⟶ DisCob.of markedBeside} :
    let a : (DisCob.of markedBeside : DisCob R ω) ⟶ DisCob.of threeCircles :=
      (σ : R) • DisCob.ofSurface (splitting.addCircles Unit)
    let c : (DisCob.of threeCircles : DisCob R ω) ⟶ DisCob.of markedBeside :=
      (τ : R) • DisCob.ofSurface (mergingOther k)
    let i : (DisCob.of one : DisCob R ω) ⟶ DisCob.of threeCircles := DisCob.ofSurface pantsDisc
    let j : (DisCob.of one : DisCob R ω) ⟶ DisCob.of fourMarks :=
      (κ : R) • DisCob.ofSurface intoFour
    a ≫ c + b ≫ e = 0 → i ≫ c + j ≫ e = 0 →
      ∃ (h₀ : DisCob.of threeCircles ⟶ DisCob.of markedBeside)
        (h₁ : DisCob.of markedBeside ⟶ DisCob.of threeCircles)
        (g : DisCob.of threeCircles ⟶ DisCob.of one) (l : DisCob.of fourMarks ⟶ DisCob.of one),
        a ≫ h₀ = 𝟙 _ ∧ h₁ ≫ c = 𝟙 _ ∧ i ≫ g + j ≫ l = 𝟙 _ ∧ a ≫ g + b ≫ l = 0 ∧
          g ≫ i + (h₀ ≫ a + c ≫ h₁) = 𝟙 _ ∧ g ≫ j + h₀ ≫ b = 0 ∧ l ≫ i + e ≫ h₁ = 0 ∧
          l ≫ j = 𝟙 _ := by
  intro a c i j hd hφ
  let F := DisCob.addCirclesFunctor R ω Unit
  obtain ⟨h₀, h₁, h₂⟩ := sphereBeside_values (R := R) (ω := ω)
  let ι₀ : (DisCob.of one : DisCob R ω) ⟶ DisCob.of two := DisCob.ofSurface cup
  let ι₁ : (DisCob.of one : DisCob R ω) ⟶ DisCob.of two :=
    DisCob.ofSurface (cup.withDots fun b : Bool => if b then 0 else 1)
  let p₀ : (DisCob.of two : DisCob R ω) ⟶ DisCob.of one := DisCob.ofSurface cap
  let p₁ : (DisCob.of two : DisCob R ω) ⟶ DisCob.of one :=
    DisCob.ofSurface (cap.withDots fun b : Bool => if b then 0 else 1)
  have e₁ : ι₀ ≫ p₀ = 0 := (ofSurface_comp cup_cap).trans h₀
  have e₃ : ι₁ ≫ p₀ = 𝟙 _ := (ofSurface_comp cup_dot_cap).trans h₁
  let u : (DisCob.of marked : DisCob R ω) ≅ DisCob.of one :=
    smulIso σ
      { hom := DisCob.ofSurface ofMarked
        inv := (ω : R) • DisCob.ofSurface toMarked
        hom_inv_id := by
          rw [Linear.comp_smul, ofMarked_comp_toMarked, smul_smul, Units.mul_inv, one_smul]
        inv_hom_id := by
          have h : (DisCob.ofSurface toMarked : (DisCob.of one : DisCob R ω) ⟶ DisCob.of marked) ≫
              DisCob.ofSurface ofMarked = ((ω⁻¹ : Rˣ) : R) • 𝟙 _ :=
            toMarkedAt_comp_ofMarkedAt true
          rw [Linear.smul_comp, h, smul_smul, Units.mul_inv, one_smul] }
  let v : (DisCob.of one : DisCob R ω) ≅ DisCob.of marked :=
    smulIso τ
      { hom := DisCob.ofSurface (toMarkedAt k)
        inv := (((seamUnit k ω)⁻¹ : Rˣ) : R) • DisCob.ofSurface (ofMarkedAt k)
        hom_inv_id := by
          rw [Linear.comp_smul, toMarkedAt_comp_ofMarkedAt, smul_smul, Units.inv_mul, one_smul]
        inv_hom_id := by
          rw [Linear.smul_comp, ofMarkedAt_comp_toMarkedAt, smul_smul, Units.inv_mul, one_smul] }
  have hA : a ≫ F.map p₀ = (F.mapIso u).hom := by
    have h : (DisCob.ofSurface splitting : (DisCob.of marked : DisCob R ω) ⟶ DisCob.of two) ≫ p₀ =
        DisCob.ofSurface ofMarked := by
      rw [splitting_eq]
      simp only [Category.assoc, Preadditive.add_comp, Linear.smul_comp]
      erw [e₁, e₃]
      simp
    show ((σ : R) • DisCob.ofSurface (splitting.addCircles Unit)) ≫ F.map p₀ =
      F.map ((σ : R) • DisCob.ofSurface ofMarked)
    rw [← h, Functor.map_smul, Functor.map_comp, Linear.smul_comp,
      DisCob.addCirclesFunctor_ofSurface, DisCob.addCirclesFunctor_ofSurface]
  have hB : F.map ι₀ ≫ c = (swapTwoIso ≪≫ F.mapIso v).hom := by
    show F.map ι₀ ≫ ((τ : R) • DisCob.ofSurface (mergingOther k)) =
      swapTwoIso.hom ≫ F.map ((τ : R) • DisCob.ofSurface (toMarkedAt k))
    rw [Functor.map_smul, Linear.comp_smul, Linear.comp_smul,
      DisCob.addCirclesFunctor_ofSurface, DisCob.addCirclesFunctor_ofSurface]
    refine congrArg ((τ : R) • ·) ((ofSurface_comp ((cup_swap.symm.comp (.rfl' _)).trans
      ((carry_comp_carry _ _ _ _ _).trans
        (((comp_addCircles Unit _ _).trans (cup_merging k).addCircles).carry _ _)))).trans ?_)
    exact Eq.symm (ofSurface_comp (((DisorientedSurface.IsHomeomorphic.rfl' _).comp
      (carry_refl _).symm).trans ((carry_comp_carry _ _ _ _ _).trans
        ((isHomeomorphic_product_comp _).carry _ _))))
  have hneck : F.map p₁ ≫ F.map ι₀ + F.map p₀ ≫ F.map ι₁ = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add]
    exact (congrArg F.map neck).trans (F.map_id _)
  have hi : i ≫ F.map p₀ = 0 := by
    have hp : i = DisCob.ofSurface pants ≫ F.map ι₀ := by
      rw [DisCob.addCirclesFunctor_ofSurface]
      exact (ofSurface_comp pants_cup).symm
    rw [hp, Category.assoc, ← Functor.map_comp, e₁, Functor.map_zero, Limits.comp_zero]
  obtain ⟨H₀, H₁, g, hh⟩ := exists_contraction (smulIso κ intoFourIso) (F.mapIso u)
    (swapTwoIso ≪≫ F.mapIso v) hA hB hneck hi hd hφ
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := hh
  exact ⟨H₀, H₁, g, _, r₁, r₂, r₃, r₄, r₅, r₆, r₇, (smulIso κ intoFourIso).inv_hom_id⟩

end tables

end ClarkMorrisonWalker.BigonPictures

end
