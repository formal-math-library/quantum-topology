/-
The frames and the selections of a surface with up to three planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.FramedProjections
import Canon.Bridge.Proofs.FactorizationHomology.Families.Selections
import Canon.Lemmas.FactorizationHomology.CollarPush
import Canon.PrTensor.OperadPairs

/-!
# Frames of surfaces with planes

The value of coherent data at a surface is written as one category `M`, at the plane as `A`; the
values at the families of these are then the families of `M` and `A` in the sense of `PrOp k`.
-/

universe w

open CategoryTheory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}

variable (V) in
/-- The object has the property and its value is the category. -/
structure HasValue (S : Surface.{w + 1} false) (M : Pr.{w, w, w+1} k) : Prop where
  mem : P S
  value_eq : V.value S mem = M

variable {S T R Q : Surface.{w + 1} false} {M N L K A : Pr.{w, w, w+1} k}

namespace Frame

/-- The frame of one surface. -/
abbrev one (h : V.HasValue S M) : V.Frame :=
  ⟨1, fun _ => S, fun _ => h.mem, fun _ => M, fun _ => h.value_eq⟩

/-- The frame of two surfaces. -/
abbrev two (h : V.HasValue S M) (h' : V.HasValue T N) : V.Frame :=
  ⟨2, ![S, T], fun i => by fin_cases i <;> first | exact h.mem | exact h'.mem, ![M, N],
    fun i => by fin_cases i <;> first | exact h.value_eq | exact h'.value_eq⟩

/-- The frame of three surfaces. -/
abbrev three (h : V.HasValue S M) (h' : V.HasValue T N) (h'' : V.HasValue R L) : V.Frame :=
  ⟨3, ![S, T, R], fun i => by fin_cases i <;> first | exact h.mem | exact h'.mem | exact h''.mem,
    ![M, N, L], fun i => by
      fin_cases i <;> first | exact h.value_eq | exact h'.value_eq | exact h''.value_eq⟩

/-- The frame of four surfaces. -/
abbrev four (h : V.HasValue S M) (h' : V.HasValue T N) (h'' : V.HasValue R L)
    (h₃ : V.HasValue Q K) : V.Frame :=
  ⟨4, ![S, T, R, Q], fun i => by
      fin_cases i <;> first | exact h.mem | exact h'.mem | exact h''.mem | exact h₃.mem,
    ![M, N, L, K], fun i => by
      fin_cases i <;>
        first | exact h.value_eq | exact h'.value_eq | exact h''.value_eq | exact h₃.value_eq⟩

variable (hA : V.HasValue (Surface.plane.{w + 1} false) A)

/-- The frame of no plane. -/
abbrev planesZero : V.Frame :=
  ⟨0, fun _ => Surface.plane.{w + 1} false, fun _ => hA.mem, ![], fun i => i.elim0⟩

/-- The frame of two planes. -/
abbrev planesTwo : V.Frame :=
  ⟨2, fun _ => Surface.plane.{w + 1} false, fun _ => hA.mem, ![A, A],
    fun i => by fin_cases i <;> exact hA.value_eq⟩

/-- The frame of three planes. -/
abbrev planesThree : V.Frame :=
  ⟨3, fun _ => Surface.plane.{w + 1} false, fun _ => hA.mem, ![A, A, A],
    fun i => by fin_cases i <;> exact hA.value_eq⟩

end Frame

/-! ### Selections among them -/

/-- The reading of the identity between equal one-member frames. -/
def castOne : ∀ {S T : Surface.{w + 1} false} {M N : Pr.{w, w, w+1} k} (h : V.HasValue S M)
    (h' : V.HasValue T N), S = T → M = N → (Frame.one h ⟶ Frame.one h')
  | _, _, _, _, _, _, rfl, rfl => 𝟙 _

/-- A member of a frame has its value. -/
theorem Frame.hasValue (F : V.Frame) (i : Fin F.card) : V.HasValue (F.obj i) (F.cat i) :=
  ⟨F.mem i, F.value_eq i⟩

/-- A selection of surfaces followed by a projection. -/
theorem selectHom_comp_inert (F G : V.Frame) (α : Fin F.card → Option (Fin G.card))
    (σ : Fin G.card → Fin F.card) (hσ : ∀ j, α (σ j) = some j)
    (h : ∀ i j, α i = some j → F.obj i = G.obj j)
    (hinj : ∀ i i' j, α i = some j → α i' = some j → i = i') (ho : ∀ j, F.obj (σ j) = G.obj j)
    (hc : ∀ j, F.cat (σ j) = G.cat j) (j : Fin G.card) :
    selectHom (X := F.fam.1) (Y := G.fam.1) α h hinj ≫ G.inert j =
      F.inert (σ j) ≫ (castOne (F.hasValue (σ j)) (G.hasValue j) (ho j) (hc j)).hom := by
  obtain ⟨m, b, hb, d, hd⟩ := G
  obtain ⟨n, a, ha, c, hc'⟩ := F
  change Fin n → Option (Fin m) at α
  change Fin m → Fin n at σ
  change Fin m at j
  obtain rfl : (fun l => a (σ l)) = b := funext ho
  obtain rfl : (fun l => c (σ l)) = d := funext hc
  refine Eq.trans ?_ (Category.comp_id _).symm
  have hα : ∀ i, (α i).bind (Fam.Hom.index (inertHom ⟨m, fun l => a (σ l)⟩ j)) =
      Fam.Hom.index (inertHom ⟨n, a⟩ (σ j)) i := fun i => by
    rw [congrFun (index_inertHom ⟨n, a⟩ (σ j)) i]
    by_cases e : i = σ j
    · rw [if_pos e, e, hσ j]
      exact index_inertHom_self ⟨m, fun l => a (σ l)⟩ j
    · rw [if_neg e]
      cases hi : α i with
      | none => rfl
      | some l =>
        refine (congrFun (index_inertHom ⟨m, fun l => a (σ l)⟩ j) l).trans (if_neg fun hl => ?_)
        exact e (hinj i (σ j) j (hi.trans (congrArg some hl)) (hσ j))
  refine hom_ext_slots (funext fun i => ?_) fun i l hF hG => ?_
  · rw [Fam.Hom.index_comp, index_selectHom]
    exact hα i
  · obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : i = σ j := by
      by_contra e
      exact absurd (hG.symm.trans ((congrFun (index_inertHom ⟨n, a⟩ (σ j)) i).trans (if_neg e)))
        (Option.some_ne_none _)
    have h₁ : Fam.Hom.index (selectHom (X := (⟨n, a⟩ : SurfFam.{w}))
        (Y := ⟨m, fun l => a (σ l)⟩) α h hinj) (σ j) = some j :=
      (congrFun (index_selectHom _ _ _) _).trans (hσ j)
    refine ((slot_comp _ _ h₁
      (show Fam.Hom.index (inertHom (⟨m, fun l => a (σ l)⟩ : SurfFam.{w}) j) j = some 0 from
        index_inertHom_self (⟨m, fun l => a (σ l)⟩ : SurfFam.{w}) j) hF).trans ?_).trans
      (slot_inertHom ⟨n, a⟩ (σ j) hG).symm
    exact (congrArg₂ (· ≫ ·)
      (slot_selectHom (X := (⟨n, a⟩ : SurfFam.{w})) (Y := ⟨m, fun l => a (σ l)⟩) (i := σ j)
        (j := j) α h hinj h₁)
      (slot_inertHom (⟨m, fun l => a (σ l)⟩ : SurfFam.{w}) j _)).trans
        ((Category.comp_id _).trans (eqToHom_refl _ rfl))

/-- A selection of categories followed by a projection. -/
theorem selectCats_comp_proj (F G : V.Frame) (α : Fin F.card → Option (Fin G.card))
    (σ : Fin G.card → Fin F.card) (hσ : ∀ j, α (σ j) = some j)
    (hinj : ∀ i i' j, α i = some j → α i' = some j → i = i') (ho : ∀ j, F.obj (σ j) = G.obj j)
    (hc : ∀ j, F.cat (σ j) = G.cat j) (j : Fin G.card) :
    selectCats (X := F.cats) (Y := G.cats) α σ hσ hinj hc ≫ Hom.proj G.cats j =
      Hom.proj F.cats (σ j) ≫
        (castOne (F.hasValue (σ j)) (G.hasValue j) (ho j) (hc j)).read := by
  obtain ⟨m, b, hb, d, hd⟩ := G
  obtain ⟨n, a, ha, c, hc'⟩ := F
  change Fin n → Option (Fin m) at α
  change Fin m → Fin n at σ
  change Fin m at j
  obtain rfl : (fun l => a (σ l)) = b := funext ho
  obtain rfl : (fun l => c (σ l)) = d := funext hc
  refine Eq.trans ?_ (Category.comp_id _).symm
  exact Hom.ext' (funext fun i => index_selectCats_comp_proj _ _ _ _ _ i _)
    (Functor.pi_ext _ _ fun _ => rfl)

variable (ι : V.InertIso)

/-- The selection of members of a frame, read as the selection. -/
def selection (F G : V.Frame) (α : Fin F.card → Option (Fin G.card))
    (σ : Fin G.card → Fin F.card) (hσ : ∀ j, α (σ j) = some j)
    (hinj : ∀ i i' j, α i = some j → α i' = some j → i = i') (ho : ∀ j, F.obj (σ j) = G.obj j)
    (hc : ∀ j, F.cat (σ j) = G.cat j) : F ⟶ G :=
  Reading.lift (ι := ι)
    (selectHom (X := F.fam.1) (Y := G.fam.1) α
      (fun i j e => (congrArg F.obj (hinj i (σ j) j e (hσ j))).trans (ho j)) hinj)
    (selectCats (X := F.cats) (Y := G.cats) α σ hσ hinj hc)
    (fun j => Reading.proj ι F (σ j) ≫ castOne (F.hasValue (σ j)) (G.hasValue j) (ho j) (hc j))
    (fun j => selectHom_comp_inert F G α σ hσ _ hinj ho hc j)
    fun j => selectCats_comp_proj F G α σ hσ hinj ho hc j

theorem selection_proj (F G : V.Frame) (α : Fin F.card → Option (Fin G.card))
    (σ : Fin G.card → Fin F.card) (hσ : ∀ j, α (σ j) = some j)
    (hinj : ∀ i i' j, α i = some j → α i' = some j → i = i') (ho : ∀ j, F.obj (σ j) = G.obj j)
    (hc : ∀ j, F.cat (σ j) = G.cat j) (j : Fin G.card) :
    selection ι F G α σ hσ hinj ho hc ≫ Reading.proj ι G j =
      Reading.proj ι F (σ j) ≫ castOne (F.hasValue (σ j)) (G.hasValue j) (ho j) (hc j) :=
  Reading.lift_proj _ _ _ _ _ j

/-- The partial inverse of the selection of two members. -/
def twoIndex {n : ℕ} (i j : Fin n) (l : Fin n) : Option (Fin 2) :=
  if l = i then some 0 else if l = j then some 1 else none

/-- The partial inverse of the selection of three members. -/
def threeIndex {n : ℕ} (i j m : Fin n) (l : Fin n) : Option (Fin 3) :=
  if l = i then some 0 else if l = j then some 1 else if l = m then some 2 else none

theorem twoIndex_inj {n : ℕ} {i j : Fin n} (a a' : Fin n) (b : Fin 2)
    (ha : twoIndex i j a = some b) (ha' : twoIndex i j a' = some b) : a = a' := by
  unfold twoIndex at ha ha'
  split_ifs at ha ha' <;> first
    | exact absurd (ha.trans ha'.symm) (by decide)
    | simp_all

theorem threeIndex_inj {n : ℕ} {i j m : Fin n} (a a' : Fin n) (b : Fin 3)
    (ha : threeIndex i j m a = some b) (ha' : threeIndex i j m a' = some b) : a = a' := by
  unfold threeIndex at ha ha'
  split_ifs at ha ha' <;> first
    | exact absurd (ha.trans ha'.symm) (by decide)
    | simp_all

variable (hA : V.HasValue (Surface.plane.{w + 1} false) A)

/-- The first two planes of three. -/
def firstTwoPlanes :
    Frame.planesThree hA ⟶ Frame.planesTwo hA :=
  selection ι (Frame.planesThree hA) (Frame.planesTwo hA) (twoIndex 0 1) ![0, 1]
    (fun l => by fin_cases l <;> rfl) twoIndex_inj (fun l => by fin_cases l <;> rfl)
    (fun l => by fin_cases l <;> rfl)

theorem firstTwoPlanes_proj_0 :
    firstTwoPlanes ι hA ≫ Reading.proj ι (Frame.planesTwo hA) 0 =
      Reading.proj ι (Frame.planesThree hA) 0 :=
  (selection_proj ι _ _ _ _ _ _ _ _ 0).trans (Category.comp_id _)

theorem firstTwoPlanes_proj_1 :
    firstTwoPlanes ι hA ≫ Reading.proj ι (Frame.planesTwo hA) 1 =
      Reading.proj ι (Frame.planesThree hA) 1 :=
  (selection_proj ι _ _ _ _ _ _ _ _ 1).trans (Category.comp_id _)

/-- The last two planes of three. -/
def lastTwoPlanes :
    Frame.planesThree hA ⟶ Frame.planesTwo hA :=
  selection ι (Frame.planesThree hA) (Frame.planesTwo hA) (twoIndex 1 2) ![1, 2]
    (fun l => by fin_cases l <;> rfl) twoIndex_inj (fun l => by fin_cases l <;> rfl)
    (fun l => by fin_cases l <;> rfl)

theorem lastTwoPlanes_proj_0 :
    lastTwoPlanes ι hA ≫ Reading.proj ι (Frame.planesTwo hA) 0 =
      Reading.proj ι (Frame.planesThree hA) 1 :=
  (selection_proj ι _ _ _ _ _ _ _ _ 0).trans (Category.comp_id _)

theorem lastTwoPlanes_proj_1 :
    lastTwoPlanes ι hA ≫ Reading.proj ι (Frame.planesTwo hA) 1 =
      Reading.proj ι (Frame.planesThree hA) 2 :=
  (selection_proj ι _ _ _ _ _ _ _ _ 1).trans (Category.comp_id _)

/-- The surface and the first of two planes. -/
def firstTwoMembers (hM : V.HasValue S M) :
    Frame.three hM hA hA ⟶ Frame.two hM hA :=
  selection ι (Frame.three hM hA hA) (Frame.two hM hA) (twoIndex 0 1) ![0, 1]
    (fun l => by fin_cases l <;> rfl) twoIndex_inj (fun l => by fin_cases l <;> rfl)
    (fun l => by fin_cases l <;> rfl)

theorem firstTwoMembers_proj_0 (hM : V.HasValue S M) :
    firstTwoMembers ι hA hM ≫ Reading.proj ι (Frame.two hM hA) 0 =
      Reading.proj ι (Frame.three hM hA hA) 0 :=
  (selection_proj ι _ _ _ _ _ _ _ _ 0).trans (Category.comp_id _)

theorem firstTwoMembers_proj_1 (hM : V.HasValue S M) :
    firstTwoMembers ι hA hM ≫ Reading.proj ι (Frame.two hM hA) 1 =
      Reading.proj ι (Frame.three hM hA hA) 1 :=
  (selection_proj ι _ _ _ _ _ _ _ _ 1).trans (Category.comp_id _)

/-- Two planes, the surface beside them forgotten. -/
def forgetTwo (hM : V.HasValue S M) :
    Frame.three hM hA hA ⟶ Frame.planesTwo hA :=
  selection ι (Frame.three hM hA hA) (Frame.planesTwo hA) (twoIndex 1 2) ![1, 2]
    (fun l => by fin_cases l <;> rfl) twoIndex_inj (fun l => by fin_cases l <;> rfl)
    (fun l => by fin_cases l <;> rfl)

theorem forgetTwo_proj_0 (hM : V.HasValue S M) :
    forgetTwo ι hA hM ≫ Reading.proj ι (Frame.planesTwo hA) 0 =
      Reading.proj ι (Frame.three hM hA hA) 1 :=
  (selection_proj ι _ _ _ _ _ _ _ _ 0).trans (Category.comp_id _)

theorem forgetTwo_proj_1 (hM : V.HasValue S M) :
    forgetTwo ι hA hM ≫ Reading.proj ι (Frame.planesTwo hA) 1 =
      Reading.proj ι (Frame.three hM hA hA) 2 :=
  (selection_proj ι _ _ _ _ _ _ _ _ 1).trans (Category.comp_id _)

/-- Three planes, the surface beside them forgotten. -/
def forgetThree (hM : V.HasValue S M) :
    Frame.four hM hA hA hA ⟶ Frame.planesThree hA :=
  selection ι (Frame.four hM hA hA hA) (Frame.planesThree hA) (threeIndex 1 2 3) ![1, 2, 3]
    (fun l => by fin_cases l <;> rfl) threeIndex_inj (fun l => by fin_cases l <;> rfl)
    (fun l => by fin_cases l <;> rfl)

theorem forgetThree_proj_0 (hM : V.HasValue S M) :
    forgetThree ι hA hM ≫ Reading.proj ι (Frame.planesThree hA) 0 =
      Reading.proj ι (Frame.four hM hA hA hA) 1 :=
  (selection_proj ι _ _ _ _ _ _ _ _ 0).trans (Category.comp_id _)

theorem forgetThree_proj_1 (hM : V.HasValue S M) :
    forgetThree ι hA hM ≫ Reading.proj ι (Frame.planesThree hA) 1 =
      Reading.proj ι (Frame.four hM hA hA hA) 2 :=
  (selection_proj ι _ _ _ _ _ _ _ _ 1).trans (Category.comp_id _)

theorem forgetThree_proj_2 (hM : V.HasValue S M) :
    forgetThree ι hA hM ≫ Reading.proj ι (Frame.planesThree hA) 2 =
      Reading.proj ι (Frame.four hM hA hA hA) 3 :=
  (selection_proj ι _ _ _ _ _ _ _ _ 2).trans (Category.comp_id _)

/-- The surface and the first two of three planes. -/
def firstThreeMembers (hM : V.HasValue S M) :
    Frame.four hM hA hA hA ⟶ Frame.three hM hA hA :=
  selection ι (Frame.four hM hA hA hA) (Frame.three hM hA hA) (threeIndex 0 1 2) ![0, 1, 2]
    (fun l => by fin_cases l <;> rfl) threeIndex_inj (fun l => by fin_cases l <;> rfl)
    (fun l => by fin_cases l <;> rfl)

theorem firstThreeMembers_proj_0 (hM : V.HasValue S M) :
    firstThreeMembers ι hA hM ≫ Reading.proj ι (Frame.three hM hA hA) 0 =
      Reading.proj ι (Frame.four hM hA hA hA) 0 :=
  (selection_proj ι _ _ _ _ _ _ _ _ 0).trans (Category.comp_id _)

theorem firstThreeMembers_proj_1 (hM : V.HasValue S M) :
    firstThreeMembers ι hA hM ≫ Reading.proj ι (Frame.three hM hA hA) 1 =
      Reading.proj ι (Frame.four hM hA hA hA) 1 :=
  (selection_proj ι _ _ _ _ _ _ _ _ 1).trans (Category.comp_id _)

theorem firstThreeMembers_proj_2 (hM : V.HasValue S M) :
    firstThreeMembers ι hA hM ≫ Reading.proj ι (Frame.three hM hA hA) 2 =
      Reading.proj ι (Frame.four hM hA hA hA) 2 :=
  (selection_proj ι _ _ _ _ _ _ _ _ 2).trans (Category.comp_id _)

/-- The morphism of families that forgets every member. -/
def dropAll (F : V.Frame) : F ⟶ Frame.planesZero hA :=
  selection ι F (Frame.planesZero hA) (fun _ => none) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ _ j => j.elim0) (fun j => j.elim0) fun j => j.elim0

variable {hA}

/-- Readings to the frame of no plane are equal. -/
theorem hom_ext_planesZero (ι : V.InertIso) {F : V.Frame} (r r' : F ⟶ Frame.planesZero hA) :
    r = r' :=
  Reading.hom_ext (ι := ι) fun j => j.elim0

end FamPseudo

end FactorizationHomology.Bridge

end
