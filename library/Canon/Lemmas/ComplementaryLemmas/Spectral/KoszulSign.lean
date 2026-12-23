import Canon.Lemmas.ComplementaryLemmas.Spectral.LatticeFunctors
import Canon.Lemmas.ComplementaryLemmas.StrictDiagrams.TwoCocycles
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two

/-!
# The Koszul sign as a cocycle

Let `x` be an element of the free abelian group on a finite pointed set, modulo its base point, and
let `f` and `g` be maps of finite pointed sets.  Count the pairs of points that `f` exchanges and
`g` identifies, weighted by `x` and modulo two: this is the Koszul sign of the permutation of odd
elements.  It is a two-cocycle on the category of finite pointed sets, and no coboundary.

Original citation: Deligne, La formule de dualité globale.
See more: Kapranov, Supergeometry in mathematics and physics, arXiv:1512.07042, Sections 3.1-3.2.

## Main definitions

* `ComplementaryLemmas.KoszulSign.modTwoDual`: the maps of a lattice to the integers modulo two.
* `ComplementaryLemmas.KoszulSign.koszulCocycle`: the cocycle.

## Main results

* `ComplementaryLemmas.KoszulSign.inversions_cocycle`: the inversions of a composite.
* `ComplementaryLemmas.KoszulSign.not_exists_cochain`: the cocycle is no coboundary on the integers.
-/

universe u

open CategoryTheory Limits Opposite ComplementaryLemmas.StrictDiagrams

noncomputable section

namespace ComplementaryLemmas.KoszulSign

section Inversions

variable {α β γ δ : Type*} [Fintype α] [LinearOrder α] [LinearOrder β] [DecidableEq γ]

/-- The number modulo two of inversions of a map, weighted, among the pairs that a second map
identifies. -/
def inversions (w : α → ZMod 2) (f : α → β) (g : β → γ) (e : γ → ZMod 2) : ZMod 2 :=
  ∑ p : α × α, if p.1 < p.2 ∧ f p.2 < f p.1 ∧ g (f p.1) = g (f p.2) then
    w p.1 * w p.2 * e (g (f p.1)) else 0

/-- Inversions are additive in the weight of the values. -/
theorem inversions_add (w : α → ZMod 2) (f : α → β) (g : β → γ) (e e' : γ → ZMod 2) :
    inversions w f g (e + e') = inversions w f g e + inversions w f g e' := by
  rw [inversions, inversions, inversions, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · exact mul_add _ _ _
  · exact (add_zero 0).symm

/-- The identity has no inversions. -/
theorem inversions_id_left (w : α → ZMod 2) (g : α → γ) (e : γ → ZMod 2) :
    inversions w id g e = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg fun h => lt_asymm h.1 h.2.1

/-- The identity identifies no two points. -/
theorem inversions_id_right [DecidableEq β] (w : α → ZMod 2) (f : α → β) (e : β → ZMod 2) :
    inversions w f id e = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg fun h => h.2.1.ne' h.2.2

variable [Fintype β] [LinearOrder γ] [DecidableEq δ]

omit [LinearOrder α] [DecidableEq γ] in
/-- The inversions for the weights summed over the fibres of a map `f`, as a sum over pairs in the
source of `f`. -/
theorem inversions_push (w : α → ZMod 2) {w' : β → ZMod 2} (f : α → β) (g : β → γ) (h : γ → δ)
    (e : δ → ZMod 2)
    (hw : ∀ b, w' b * e (h (g b)) = (∑ i with f i = b, w i) * e (h (g b))) :
    inversions w' g h e = ∑ p : α × α, if f p.1 < f p.2 ∧ g (f p.2) < g (f p.1) ∧
      h (g (f p.1)) = h (g (f p.2)) then w p.1 * w p.2 * e (h (g (f p.1))) else 0 := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (α × α)) (fun p => (f p.1, f p.2))]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨a, b⟩ := q
  dsimp only
  have e₁ : Finset.univ.filter (fun p : α × α => (f p.1, f p.2) = (a, b)) =
      Finset.univ.filter (fun i => f i = a) ×ˢ Finset.univ.filter (fun i => f i = b) := by
    ext p
    simp
  have e₂ : (∑ p ∈ Finset.univ.filter (fun p : α × α => (f p.1, f p.2) = (a, b)),
      if f p.1 < f p.2 ∧ g (f p.2) < g (f p.1) ∧ h (g (f p.1)) = h (g (f p.2)) then
        w p.1 * w p.2 * e (h (g (f p.1))) else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : α × α => (f p.1, f p.2) = (a, b)),
        if a < b ∧ g b < g a ∧ h (g a) = h (g b) then w p.1 * w p.2 * e (h (g a)) else 0 :=
    Finset.sum_congr rfl fun p hp => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Finset.mem_filter.1 hp).2
      rw [h₁, h₂]
  rw [e₂]
  split_ifs with hc
  · have hb : e (h (g a)) = e (h (g b)) := congrArg e hc.2.2
    rw [e₁, Finset.sum_product]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    rw [mul_assoc, mul_left_comm, hw a, mul_left_comm, mul_assoc]
    refine congrArg _ ?_
    rw [hb, hw b]
  · exact Finset.sum_const_zero.symm

/-- **The inversions of a composite.** The number of inversions is a two-cocycle. -/
theorem inversions_cocycle (w : α → ZMod 2) {w' : β → ZMod 2} (f : α → β) (g : β → γ) (h : γ → δ)
    (e : δ → ZMod 2)
    (hw : ∀ b, w' b * e (h (g b)) = (∑ i with f i = b, w i) * e (h (g b))) :
    inversions w' g h e + inversions w f (h ∘ g) e =
      inversions w (g ∘ f) h e + inversions w f g (e ∘ h) := by
  rw [inversions_push w f g h e hw, ← sub_eq_zero]
  simp only [inversions, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ h => ?_)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Prod.swap_swap _)
  · obtain ⟨i, j⟩ := p
    simp only [Prod.swap, Function.comp_apply]
    by_cases hE : h (g (f i)) = h (g (f j))
    · have hE' := hE.symm
      have k : w j * w i * e (h (g (f j))) = w i * w j * e (h (g (f i))) := by
        rw [hE, mul_comm (w j)]
      rw [k]
      generalize w i * w j * e (h (g (f i))) = x
      have n : g (f i) = g (f j) ↔ ¬ g (f i) < g (f j) ∧ ¬ g (f j) < g (f i) := by
        rw [not_lt, not_lt, and_comm]
        exact le_antisymm_iff
      have n' : g (f j) = g (f i) ↔ ¬ g (f i) < g (f j) ∧ ¬ g (f j) < g (f i) := eq_comm.trans n
      rcases lt_trichotomy i j with h₁ | h₁ | h₁ <;>
      rcases lt_trichotomy (f i) (f j) with h₂ | h₂ | h₂ <;>
      rcases lt_trichotomy (g (f i)) (g (f j)) with h₃ | h₃ | h₃ <;>
      simp [h₁, h₂, h₃, n, n', h₁.not_gt, h₂.not_gt, h₃.not_gt, hE, CharTwo.add_self_eq_zero]
    · have hg : g (f i) ≠ g (f j) := fun h' => hE (congrArg h h')
      simp [hE, hg, hg.symm, Ne.symm hE]
  · refine fun hp => h ?_
    have hp' : p.2 = p.1 := congrArg Prod.fst hp
    simp [hp']

end Inversions

open LatticeFunctors AbLattice

/-- The maps of a lattice to the integers modulo two. -/
def modTwoDual : AbLattice.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj L := .of (L.unop.obj →+ ZMod 2)
  map f := AddCommGrpCat.ofHom
    { toFun x := AddMonoidHom.comp x f.unop.hom.hom
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : modTwoDual.{u}.Additive where
  map_add := AddCommGrpCat.ext fun x => AddMonoidHom.ext fun _ =>
    map_add (show _ →+ ZMod 2 from x) _ _

/-- Finite pointed sets, as lattices of pointed maps. -/
def pointedLattice : AsSmall.{u} FinBasedSet.Skel ⥤ AbLattice.{u}ᵒᵖ :=
  AsSmall.down ⋙ AsSmall.up ⋙ pointedHom

/-- The function of a map of finite pointed sets. -/
def function {a b : AsSmall.{u} FinBasedSet.Skel} (f : a ⟶ b) :
    Option (Fin (ULift.down a)) → Option (Fin (ULift.down b)) :=
  (AsSmall.down.map f).hom.hom.toFun

/-- The function of a map preserves the base point. -/
theorem function_none {a b : AsSmall.{u} FinBasedSet.Skel} (f : a ⟶ b) : function f none = none :=
  (AsSmall.down.map f).hom.hom.map_point

/-- The pointed map with value one at one point, and zero for the base point. -/
def single {n : ℕ} (o : Option (Fin n)) : pointedIntMaps.{u} n :=
  ⟨fun o' => if o' = o ∧ o' ≠ none then ⟨1⟩ else 0, if_neg fun h => h.2 rfl⟩

/-- The value of a character at a point. -/
def weight {n : ℕ} (x : pointedIntMaps.{u} n →+ ZMod 2) (o : Option (Fin n)) : ZMod 2 :=
  x (single o)

/-- A pointed map, modulo two. -/
def reduce {n : ℕ} (e : pointedIntMaps.{u} n) (o : Option (Fin n)) : ZMod 2 :=
  (e.1 o).down

/-- A pointed map vanishes at the base point. -/
theorem reduce_none {n : ℕ} (e : pointedIntMaps.{u} n) : reduce e none = 0 := by
  have : e.1 none = 0 := AddMonoidHom.mem_ker.1 e.2
  rw [reduce, this]
  exact Int.cast_zero

/-- The composite of the pointed map at one point with a map `f` is a sum over the fibre of `f`. -/
theorem single_comp {m n : ℕ} (f : Option (Fin m) → Option (Fin n)) (hf : f none = none) (i : Fin n)
    (o' : Option (Fin m)) : (single.{u} (some i)).1 (f o') =
      (∑ o with f o = some i, single.{u} o).1 o' := by
  rw [AddSubgroup.val_finsetSum, Finset.sum_apply]
  simp only [single]
  by_cases h : f o' = some i
  · have h' : o' ≠ none := by
      rintro rfl
      rw [hf] at h
      exact absurd h (by simp)
    rw [Finset.sum_eq_single o']
    · simp [h, h']
    · intro o _ ho
      simp [ho.symm]
    · simp [h]
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro o ho
      have : o' ≠ o := by
        rintro rfl
        exact h (Finset.mem_filter.1 ho).2
      simp [this]

/-- The weights of the image of a character are summed over the fibres. -/
theorem weight_map {a b : AsSmall.{u} FinBasedSet.Skel} (f : a ⟶ b)
    (x : modTwoDual.obj (pointedLattice.obj a)) (i : Fin (ULift.down b)) :
    weight (n := ULift.down b) (modTwoDual.map (pointedLattice.map f) x) (some i) =
      ∑ o with function f o = some i, weight (n := ULift.down a) x o :=
  (congrArg (show _ →+ ZMod 2 from x) (Subtype.ext (funext fun o' =>
    single_comp (function f) (function_none f) i o'))).trans
      (map_sum (show _ →+ ZMod 2 from x) single _)

/-- Finite pointed sets are ordered, with the base point first. -/
local instance {n : ℕ} : LinearOrder (Option (Fin n)) :=
  inferInstanceAs (LinearOrder (WithBot (Fin n)))

/-- The Koszul sign of two maps of finite pointed sets. -/
def koszulCocycle : TwistedCocycle (pointedLattice.{u} ⋙ modTwoDual)
    (pointedLattice ⋙ modTwoDual ⋙ forget _) where
  val {a b c} x f g := (AddMonoidHom.mk'
    (fun e => inversions (weight (n := ULift.down a) x) (function f) (function g) (reduce e))
    fun e e' => by
      rw [← inversions_add]
      refine congrArg _ (funext fun o => ?_)
      exact Int.cast_add _ _ : pointedIntMaps.{u} (ULift.down c) →+ ZMod 2)
  val_id_left {a b} x g := AddMonoidHom.ext fun e => inversions_id_left _ _ _
  val_id_right {a b} x f := AddMonoidHom.ext fun e => inversions_id_right _ _ _
  val_comp {a b c d} x f g h := AddMonoidHom.ext fun e => by
    refine inversions_cocycle (weight (n := ULift.down a) x) (function f) (function g) (function h)
      (reduce e) fun o => ?_
    cases o with
    | none =>
      have h0 : reduce (n := ULift.down d) e (function h (function g none)) = 0 :=
        (congrArg _ ((congrArg _ (function_none g)).trans (function_none h))).trans (reduce_none _)
      exact (congrArg (_ * ·) h0).trans ((mul_zero _).trans
        ((congrArg (_ * ·) h0).trans (mul_zero _)).symm)
    | some i => exact congrArg (· * _) (weight_map f x i)

/-- The integers, as a functor on lattices. -/
def integers : AbLattice.{u}ᵒᵖ ⥤ Type u :=
  yoneda.obj (power.{u} 1).unop

/-- Reduction modulo two. -/
def reduction : integers.{u} ⟶ modTwoDual ⋙ forget _ where
  app L := ↾fun φ => (AddMonoidHom.mk' (fun e => reduce (n := 1) (φ.hom.hom e) (some 0))
    fun e e' => (congrArg (reduce (n := 1) · (some 0)) (map_add φ.hom.hom e e')).trans
      (Int.cast_add _ _) : L.unop.obj →+ ZMod 2)
  naturality _ _ _ := rfl

/-- Exchanging two points that a map identifies gives one inversion. -/
theorem inversions_rev (w : Option (Fin 2) → ZMod 2) (r : Option (Fin 1) → ZMod 2) :
    inversions w (Option.map Fin.rev) (Option.map fun _ => (0 : Fin 1)) r =
      w (some 0) * w (some 1) * r (some 0) := by
  refine (Finset.sum_eq_single (some 0, some 1) (fun p _ hp => if_neg ?_)
    fun h => absurd (Finset.mem_univ _) h).trans (if_pos (by decide))
  revert p
  decide

section Test

/-- The map that exchanges two points. -/
def swap : (show FinBasedSet.Skel from (2 : ℕ)) ⟶ (show FinBasedSet.Skel from (2 : ℕ)) :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun x => x.map Fin.rev, rfl⟩)

/-- The sum of two integers. -/
def total : integers.{u}.obj (power 2) :=
  (act (incl 0) + act (incl 1)).unop

/-- Exchanging two points twice does nothing. -/
theorem swap_comp_swap : swap ≫ swap = 𝟙 _ := by
  refine InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x => ?_)))
  change (x.map Fin.rev).map Fin.rev = x
  cases x with
  | none => rfl
  | some i => exact congrArg some (Fin.rev_rev i)

/-- Exchanging two points does not change their images when they are identified. -/
theorem swap_comp_fold : swap ≫ fold = fold := by
  refine InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x => ?_)))
  cases x <;> rfl

/-- The exchange takes one point to the other. -/
theorem incl_comp_swap (i : Fin 2) : incl i ≫ swap = incl i.rev := by
  refine InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x => ?_)))
  cases x <;> rfl

/-- The sum of two integers is symmetric. -/
theorem map_swap_total : integers.map (act swap) total.{u} = total := by
  refine congrArg Quiver.Hom.unop (?_ : (act (incl 0) + act (incl 1)) ≫ act swap = _)
  rw [Preadditive.add_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, add_comm, incl_comp_swap, incl_comp_swap]
  rfl

/-- Both points have odd weight in the sum. -/
theorem weight_total (i : Fin 2) : weight (n := 2) (reduction.app _ total.{u}) (some i) = 1 := by
  change (((single.{u} (some i)).1 (some 0) + (single (some i)).1 (some 1)).down : ZMod 2) = 1
  fin_cases i <;> simp [single]

/-- An injective composite identifies no two points. -/
theorem inversions_of_injective {α β γ : Type*} [Fintype α] [LinearOrder α] [LinearOrder β]
    [DecidableEq γ] (w : α → ZMod 2) (f : α → β) (g : β → γ) (e : γ → ZMod 2)
    (h : Function.Injective (g ∘ f)) : inversions w f g e = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg fun h' => h'.1.ne (h h'.2.2)

/-- A finite pointed set. -/
abbrev up (n : ℕ) : AsSmall.{u} FinBasedSet.Skel :=
  AsSmall.up.obj (show FinBasedSet.Skel from n)

/-- **The Koszul sign is not a coboundary** on the integers. -/
theorem not_exists_cochain (b : ∀ {i j : AsSmall.{u} FinBasedSet.Skel},
    (pointedLattice ⋙ integers).obj i → (i ⟶ j) → (pointedLattice ⋙ modTwoDual).obj j)
    (h : ∀ {i j l : AsSmall.{u} FinBasedSet.Skel} (x : (pointedLattice ⋙ integers).obj i)
      (f : i ⟶ j) (g : j ⟶ l), b x (f ≫ g) =
        koszulCocycle.val (reduction.app _ x) f g + b ((pointedLattice ⋙ integers).map f x) g +
          (pointedLattice ⋙ modTwoDual).map g (b x f)) : False := by
  let x : (pointedLattice ⋙ integers).obj (up 2) := total.{u}
  let s : up.{u} 2 ⟶ up 2 := AsSmall.up.map swap
  let t : up.{u} 2 ⟶ up 1 := AsSmall.up.map fold
  have hs : (pointedLattice ⋙ integers).map s x = x := map_swap_total
  have h₁ := h x (𝟙 _) (𝟙 _)
  have h₂ := h x s s
  have h₃ := h x s t
  have e₁ : (pointedLattice ⋙ integers).map (𝟙 (up 2)) x = x := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  have e₂ : s ≫ s = 𝟙 _ := by
    rw [← Functor.map_comp, swap_comp_swap]
    rfl
  have e₃ : s ≫ t = t := by rw [← Functor.map_comp, swap_comp_fold]
  rw [e₁, koszulCocycle.val_id_left, zero_add, Category.id_comp] at h₁
  have b₁ : b x (𝟙 (up 2)) = 0 := by
    refine left_eq_add.1 (h₁.trans (congrArg _ ?_))
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hs, e₂, b₁] at h₂
  rw [hs, e₃] at h₃
  let β : pointedIntMaps.{u} 2 →+ ZMod 2 := b x s
  let γ : pointedIntMaps.{u} 1 →+ ZMod 2 := b x t
  let u₀ : pointedIntMaps.{u} 2 := single (some 0)
  let u₁ : pointedIntMaps.{u} 2 := single (some 1)
  let w := weight (n := 2) (reduction.app _ total.{u})
  have hu : value (act swap) u₀ = u₁ := Subtype.ext (funext fun o => by
    cases o with
    | none => rfl
    | some i => fin_cases i <;> rfl)
  have hu' : value (act fold) (single (some 0)) = u₀ + u₁ := Subtype.ext (funext fun o => by
    cases o with
    | none => rfl
    | some i => fin_cases i <;> rfl)
  have k₂ : (0 : ZMod 2) = inversions w (Option.map Fin.rev) (Option.map Fin.rev) (reduce u₀) +
      β u₀ + β u₁ :=
    (congrArg (fun φ : pointedIntMaps.{u} 2 →+ ZMod 2 => φ u₀) h₂).trans
      (congrArg (fun y => inversions w (Option.map Fin.rev) (Option.map Fin.rev) (reduce u₀) +
        β u₀ + β y) hu)
  have k₃ : γ (single (some 0)) = inversions w (Option.map Fin.rev)
      (Option.map fun _ => (0 : Fin 1)) (reduce (single.{u} (some 0))) + γ (single (some 0)) +
        β (u₀ + u₁) :=
    (congrArg (fun φ : pointedIntMaps.{u} 1 →+ ZMod 2 => φ (single (some 0))) h₃).trans
      (congrArg (fun y => inversions w (Option.map Fin.rev) (Option.map fun _ => (0 : Fin 1))
        (reduce (single.{u} (some 0))) + γ (single (some 0)) + β y) hu')
  have hw (i : Fin 2) : w (some i) = 1 := weight_total i
  have hr : reduce (single.{u} (some (0 : Fin 1))) (some 0) = 1 := by
    simp [reduce, single]
  have hi : Function.Injective ((Option.map Fin.rev) ∘ (Option.map (Fin.rev (n := 2)))) :=
    (Option.map_injective Fin.rev_injective).comp (Option.map_injective Fin.rev_injective)
  rw [inversions_of_injective _ _ _ _ hi, zero_add] at k₂
  rw [map_add, ← k₂, add_zero, inversions_rev, hw, hw, hr, mul_one, mul_one] at k₃
  exact one_ne_zero (right_eq_add.1 k₃)

end Test

end ComplementaryLemmas.KoszulSign
