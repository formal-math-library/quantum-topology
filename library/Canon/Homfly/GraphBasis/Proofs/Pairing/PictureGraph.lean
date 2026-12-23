/-
The coloured graph of the picture of the pairing.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.Rows

/-!
# The graph of the picture

Two coupons, a lower and an upper one, a ribbon between them for each end of the row, and for
each hole a loop at the lower coupon and a hook at the upper one.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.pictureLeg`, `pictureLoop`, `pictureHook`: the ribbons.
* `SkeinStructure.GraphBasis.Pairing.pictureGraph`, `pictureColour`, `pictureColouring`.

## Main results

* `SkeinStructure.GraphBasis.Pairing.not_isFree_pictureGraph`: the picture is closed.
-/

open RibbonGraphB CategoryTheory MonoidalCategory Set
open DGGPR.Spanning (rowObj endColour)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis.Pairing

variable {C : Type u} (n G : ℕ)

/-- The ribbon of a leg. -/
def pictureLeg (i : Fin n) : Fin (n + (G + G)) := Fin.castAdd _ i

/-- The ribbon of the loop round a hole. -/
def pictureLoop (j : Fin G) : Fin (n + (G + G)) := Fin.natAdd n (Fin.castAdd G j)

/-- The ribbon of the hook through a hole. -/
def pictureHook (j : Fin G) : Fin (n + (G + G)) := Fin.natAdd n (Fin.natAdd G j)

/-- A ribbon is a leg, a loop or a hook. -/
theorem pictureRibbon_cases {P : Fin (n + (G + G)) → Prop} (hleg : ∀ i, P (pictureLeg n G i))
    (hloop : ∀ j, P (pictureLoop n G j)) (hhook : ∀ j, P (pictureHook n G j)) (r) : P r := by
  induction r using Fin.addCases with
  | left i => exact hleg i
  | right r =>
    induction r using Fin.addCases with
    | left j => exact hloop j
    | right j => exact hhook j

/-- The three kinds of ribbons, made into one function. -/
def pictureCases {α : Type*} (a : Fin n → α) (b c : Fin G → α) : Fin (n + (G + G)) → α :=
  Fin.addCases a (Fin.addCases b c)

variable {n G}

/-- The value at a leg. -/
theorem pictureCases_leg {α : Type*} (a : Fin n → α) (b c : Fin G → α) (i : Fin n) :
    pictureCases n G a b c (pictureLeg n G i) = a i :=
  Fin.addCases_left i

/-- The value at a loop. -/
theorem pictureCases_loop {α : Type*} (a : Fin n → α) (b c : Fin G → α) (j : Fin G) :
    pictureCases n G a b c (pictureLoop n G j) = b j := by
  simp only [pictureCases, pictureLoop, Fin.addCases_right, Fin.addCases_left]

/-- The value at a hook. -/
theorem pictureCases_hook {α : Type*} (a : Fin n → α) (b c : Fin G → α) (j : Fin G) :
    pictureCases n G a b c (pictureHook n G j) = c j := by
  simp only [pictureCases, pictureHook, Fin.addCases_right]

/-- A leg is not a loop. -/
theorem pictureLeg_ne_pictureLoop (i : Fin n) (j : Fin G) :
    pictureLeg n G i ≠ pictureLoop n G j := fun h => by
  have := congrArg Fin.val h
  have := i.2
  simp [pictureLeg, pictureLoop] at *
  omega

/-- A leg is not a hook. -/
theorem pictureLeg_ne_pictureHook (i : Fin n) (j : Fin G) :
    pictureLeg n G i ≠ pictureHook n G j := fun h => by
  have := congrArg Fin.val h
  have := i.2
  simp [pictureLeg, pictureHook] at *
  omega

/-- A loop is not a hook. -/
theorem pictureLoop_ne_pictureHook (j k : Fin G) :
    pictureLoop n G j ≠ pictureHook n G k := fun h => by
  have := congrArg Fin.val h
  have := j.2
  simp [pictureLoop, pictureHook] at *
  omega

variable (G)

/-- **The graph of the picture**: the top of the first coupon carries the legs and the loops, the
bottom of the second the legs and the hooks. -/
@[reducible] def pictureGraph (row : List (C × Bool)) : RibbonGraphB where
  ribbons := row.length + (G + G)
  coupons := 2
  dir := pictureCases row.length G (fun i => (row.get i).2) (fun _ => false) (fun _ => false)
  annular _ := false
  legs c top :=
    if c = 0 ∧ top = true then legList (pictureLeg row.length G) (pictureLoop row.length G) false
    else if c = 1 ∧ top = false then
      legList (pictureLeg row.length G) (pictureHook row.length G) true
    else []
  legs_nodup c top := by
    split_ifs
    · exact nodup_legList (Fin.castAdd_injective _ _)
        ((Fin.natAdd_injective _ _).comp (Fin.castAdd_injective _ _)) pictureLeg_ne_pictureLoop
    · exact nodup_legList (Fin.castAdd_injective _ _)
        ((Fin.natAdd_injective _ _).comp (Fin.natAdd_injective _ _)) pictureLeg_ne_pictureHook
    · exact List.nodup_nil
  legs_disjoint c top c' top' h := by
    fin_cases c <;> fin_cases c' <;> cases top <;> cases top' <;> simp at h ⊢ <;>
      intro b hb hb' <;> rw [mem_legList] at hb hb' <;>
      rcases hb with ⟨i, rfl⟩ | ⟨j, hj⟩ <;> rcases hb' with ⟨i', hi'⟩ | ⟨j', hj'⟩ <;>
      first
        | simp at hi'
        | exact absurd (congrArg Prod.fst hi') (by
            rw [hj]; exact (pictureLeg_ne_pictureLoop _ _).symm)
        | exact absurd (congrArg Prod.fst hi') (by
            rw [hj]; exact (pictureLeg_ne_pictureHook _ _).symm)
        | exact absurd hj' (pictureLeg_ne_pictureLoop _ _)
        | exact absurd hj' (pictureLeg_ne_pictureHook _ _)
        | exact absurd (hj.symm.trans hj') (pictureLoop_ne_pictureHook _ _)
        | exact absurd (hj'.symm.trans hj) (pictureLoop_ne_pictureHook _ _)
  annular_not_leg _ _ _ _ h := by simp at h

variable {G}

/-- The bases on the lower coupon. -/
theorem legs_pictureGraph_lower (row : List (C × Bool)) :
    (pictureGraph G row).legs 0 true =
      legList (pictureLeg row.length G) (pictureLoop row.length G) false := by
  simp

/-- The bases on the upper coupon. -/
theorem legs_pictureGraph_upper (row : List (C × Bool)) :
    (pictureGraph G row).legs 1 false =
      legList (pictureLeg row.length G) (pictureHook row.length G) true := by
  simp

/-- Every base is on a coupon. -/
theorem not_isFree_pictureGraph (row : List (C × Bool))
    (b : Fin (pictureGraph G row).ribbons × Bool) : ¬ (pictureGraph G row).IsFree b := by
  rintro ⟨-, h⟩
  obtain ⟨r, e⟩ := b
  induction r using pictureRibbon_cases with
  | hleg i =>
    cases e
    · exact h 0 true (by rw [legs_pictureGraph_lower]; exact mem_legList.2 (Or.inl ⟨i, rfl⟩))
    · exact h 1 false (by rw [legs_pictureGraph_upper]; exact mem_legList.2 (Or.inl ⟨i, rfl⟩))
  | hloop j =>
    exact h 0 true (by rw [legs_pictureGraph_lower]; exact mem_legList.2 (Or.inr ⟨j, rfl⟩))
  | hhook j =>
    exact h 1 false (by rw [legs_pictureGraph_upper]; exact mem_legList.2 (Or.inr ⟨j, rfl⟩))

/-- The colours of the ribbons. -/
def pictureColour (row : List (C × Bool)) (l m : Fin G → C) :
    Fin (row.length + (G + G)) → C :=
  pictureCases row.length G (fun i => (row.get i).1) l m

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colours of the bases of the two coupons. -/
theorem baseColour_pictureGraph (row : List (C × Bool)) (l m : Fin G → C) (c : Fin 2)
    (top : Bool) :
    (pictureGraph G row).baseColour (pictureColour row l m) c top =
      if c = 0 ∧ top = true then rowObj (row ++ footEnds false l)
      else if c = 1 ∧ top = false then rowObj (row ++ footEnds true m) else 𝟙_ C := by
  unfold baseColour rowObj
  by_cases h₀ : c = 0 ∧ top = true
  · obtain ⟨rfl, rfl⟩ := h₀
    rw [legs_pictureGraph_lower, if_pos ⟨rfl, rfl⟩]
    refine congrArg tensorList (map_legColour_legList (pictureGraph G row)
      (pictureColour row l m) (pictureLeg row.length G) (pictureLoop row.length G) false l ?_ ?_)
    · exact fun i => ⟨pictureCases_leg _ _ _ i,
        pictureCases_leg (fun i => (row.get i).2) (fun _ => false) (fun _ => false) i⟩
    · exact fun j => ⟨pictureCases_loop _ _ _ j,
        pictureCases_loop (fun i => (row.get i).2) (fun _ => false) (fun _ => false) j⟩
  · rw [if_neg h₀]
    by_cases h₁ : c = 1 ∧ top = false
    · obtain ⟨rfl, rfl⟩ := h₁
      rw [legs_pictureGraph_upper, if_pos ⟨rfl, rfl⟩]
      refine congrArg tensorList (map_legColour_legList (pictureGraph G row)
        (pictureColour row l m) (pictureLeg row.length G) (pictureHook row.length G) true m ?_ ?_)
      · exact fun i => ⟨pictureCases_leg _ _ _ i,
        pictureCases_leg (fun i => (row.get i).2) (fun _ => false) (fun _ => false) i⟩
      · exact fun j => ⟨pictureCases_hook _ _ _ j,
        pictureCases_hook (fun i => (row.get i).2) (fun _ => false) (fun _ => false) j⟩
    · rw [if_neg h₁]
      simp only [pictureGraph, if_neg h₀, if_neg h₁, List.map_nil]
      rfl

/-- The colouring of the picture by the two coupons. -/
def pictureColouring (row : List (C × Bool)) (l m : Fin G → C)
    (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l)) (ψ : rowObj (row ++ footEnds true m) ⟶ 𝟙_ C) :
    (pictureGraph G row).Colouring C where
  ribbon := pictureColour row l m
  coupon c :=
    if h : c = 0 then
      eqToHom ((baseColour_pictureGraph row l m c false).trans (by simp [h])) ≫ φ ≫
        eqToHom ((baseColour_pictureGraph row l m c true).trans (by simp [h])).symm
    else
      eqToHom ((baseColour_pictureGraph row l m c false).trans (by
          simp [Fin.eq_one_of_ne_zero c h])) ≫ ψ ≫
        eqToHom ((baseColour_pictureGraph row l m c true).trans (by
          simp [Fin.eq_one_of_ne_zero c h])).symm

/-- The lower coupon is coloured by the first morphism. -/
theorem arrow_pictureColouring_lower (row : List (C × Bool)) (l m : Fin G → C)
    (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l)) (ψ : rowObj (row ++ footEnds true m) ⟶ 𝟙_ C) :
    Arrow.mk ((pictureColouring row l m φ ψ).coupon 0) = Arrow.mk φ :=
  Arrow.ext ((baseColour_pictureGraph row l m 0 false).trans (by simp))
    ((baseColour_pictureGraph row l m 0 true).trans (by simp)) (by simp [pictureColouring])

/-- The upper coupon is coloured by the second morphism. -/
theorem arrow_pictureColouring_upper (row : List (C × Bool)) (l m : Fin G → C)
    (φ : 𝟙_ C ⟶ rowObj (row ++ footEnds false l)) (ψ : rowObj (row ++ footEnds true m) ⟶ 𝟙_ C) :
    Arrow.mk ((pictureColouring row l m φ ψ).coupon 1) = Arrow.mk ψ :=
  Arrow.ext ((baseColour_pictureGraph row l m 1 false).trans (by simp))
    ((baseColour_pictureGraph row l m 1 true).trans (by simp)) (by simp [pictureColouring])

end SkeinStructure.GraphBasis.Pairing

end
