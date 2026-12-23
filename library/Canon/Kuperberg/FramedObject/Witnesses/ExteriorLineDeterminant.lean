/-
Kuperberg's scalar of a diagram for the exterior algebra of a line: the determinant of the
intersection matrix.
-/
import Canon.Kuperberg.FramedDiagram.Sanity
import Canon.Kuperberg.FramedObject
import Canon.Kuperberg.FramedObject.SignOrdering.Sanity
import Canon.Lemmas.Kuperberg.ExteriorLine
import Canon.Lemmas.Kuperberg.FramedCrossingSign
import Canon.Lemmas.Kuperberg.ObjectContraction
import Canon.Lemmas.Kuperberg.SwapWord
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating

/-!
# The exterior algebra of a line and the determinant of the intersection matrix

For the exterior algebra of a line, as a Hopf object of super vector spaces with odd integrals,
Kuperberg's rule gives a diagram of any genus the determinant of the intersection matrix of its
circles. With the canonical order of the circles the scalar of a framed diagram is the absolute
value of this determinant: the order of the first homology group of the manifold, or `0` if the
group is infinite (Kuperberg, p. 34).

The proof. Let every crossing `x` of the upper circle `j` carry the vector `e j` of the standard
basis of `ℚᵍ`. A basis vector of a tensor power of the line marks some of the crossings, and is sent
to the product of their vectors in the exterior algebra of `ℚᵍ`, in the order of the list of the
crossings. An exchange of two neighbours changes this product as the symmetry of super vector spaces
does. So the list may be read in the order of the lower circles, where the product is that of the
rows of the intersection matrix, or in the order of the upper circles, whose integrals take the
coefficient of `e 0 ⋯ e (g - 1)`.

## Main results

* `Supplements.ExteriorDeterminant.isCodeValue_oddSystem_iff`,
  `Supplements.ExteriorDeterminant.isCodeValue_oddSystem_iff_det`: the rule gives the determinant.
* `Supplements.ExteriorDeterminant.isDiagramValue_oddSystem_iff`,
  `Supplements.ExteriorDeterminant.isDiagramValue_oddSystem_iff_abs`: the scalar of a framed
  diagram.
-/

open CategoryTheory MonoidalCategory Kuperberg TensorCat
open scoped MonObj ComonObj HopfObj

universe w v u

namespace Supplements.ExteriorDeterminant

section Crossing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  [HopfObj H]

/-- For the counit the coadjoint map is the identity. -/
theorem coadjointEnd_counit : coadjointEnd ε[H] (𝒮[H] ≫ ε[H]) = 𝟙 H := by
  rw [HopfObj.antipode_counit, coadjointEnd, ComonObj.comul_counit_assoc, Iso.inv_hom_id_assoc,
    ComonObj.counit_comul_assoc, Iso.inv_hom_id]

/-- If the antipode is an involution, only the parity of its exponent counts. -/
theorem zpow_antipode {S : Aut H} (h : 𝒮[H] ≫ 𝒮[H] = 𝟙 H) (hS : S.hom = 𝒮[H]) (n : ℤ) :
    (S ^ n).hom = if Even n then 𝟙 H else 𝒮[H] := by
  have h2 : S ^ (2 : ℤ) = 1 := Iso.ext (by
    rw [zpow_two]
    change S.hom ≫ S.hom = 𝟙 H
    rw [hS, h])
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    rw [← two_mul, zpow_mul, h2, one_zpow]
    rfl
  · obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.1 hn
    rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul, hS]

/-- If the dual phase element is the counit and the antipode an involution, the tilt is the
identity. -/
theorem tilt_eq {S : Aut H} (h : 𝒮[H] ≫ 𝒮[H] = 𝟙 H) (hS : S.hom = 𝒮[H]) :
    coadjointEnd ε[H] (𝒮[H] ≫ ε[H]) ≫ (S ^ (-2 : ℤ)).hom = 𝟙 H := by
  rw [coadjointEnd_counit, zpow_antipode h hS, if_pos (by decide)]
  exact Category.comp_id _

end Crossing

open ExteriorPlane (Super IntMat IntMono intMono_id intMono_braiding)
open ExteriorLine

attribute [local instance] ExteriorPlane.symmetric ExteriorLine.hopfObj

/-- The matrix of the endomorphism of the line which fixes `1` and multiplies the generator by
`s`. -/
def diagonal (s : ℤ) (i j : Bool) : ℤ :=
  if i = j then if i then s else 1 else 0

/-- The antipode of the line is an involution. -/
theorem antipode_antipode : antipodeHom ≫ antipodeHom = 𝟙 line :=
  (intMono_antipodeHom.comp intMono_antipodeHom).eq (intMono_id line) (by decide +kernel)

/-- A power of the antipode multiplies the generator by a sign. -/
theorem intMat_zpow_antipode {S : Aut line} (hS : S.hom = antipodeHom) (n : ℤ) :
    IntMat (S ^ n).hom (diagonal n.negOnePow) := by
  intro i j
  refine (congrArg (VecG.mat · i j) (zpow_antipode antipode_antipode hS n)).trans ?_
  split_ifs with hn
  · rw [Int.negOnePow_even n hn]
    refine (intMono_id line i j).trans (congrArg Int.cast ?_)
    revert i j
    decide +kernel
  · rw [Int.negOnePow_odd n (Int.not_even_iff_odd.1 hn)]
    refine (intMono_antipodeHom i j).trans (congrArg Int.cast ?_)
    revert i j
    decide +kernel

section Pullback

variable {R : Type*} [Ring R] [Algebra ℚ R] {X Y Z X' Y' : Super ℚ}

/-- A function `r` on the basis of `Y`, with values in a ring, stands for a linear map on `Y`. This
is its composite with the morphism `φ`, as a function on the basis of `X`. -/
def pull (φ : X ⟶ Y) (r : Y.ι → R) (i : X.ι) : R :=
  ∑ j, VecG.mat φ i j • r j

theorem pull_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) (r : Z.ι → R) : pull (φ ≫ ψ) r = pull φ (pull ψ r) := by
  funext i
  have h : pull (φ ≫ ψ) r i = ∑ l, (∑ j, VecG.mat φ i j * VecG.mat ψ j l) • r l :=
    Finset.sum_congr rfl fun l _ => congrArg (· • r l) (VecG.mat_comp_apply φ ψ i l)
  rw [h]
  simp only [pull, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem pull_of_intMat {φ : X ⟶ Y} {M : X.ι → Y.ι → ℤ} (h : IntMat φ M) (r : Y.ι → R) (i : X.ι) :
    pull φ r i = ∑ j, (M i j : ℚ) • r j :=
  Finset.sum_congr rfl fun j _ => by rw [h i j]

theorem pull_of_intMono {φ : X ⟶ Y} {e : X.ι → Y.ι} {s : X.ι → ℤ} (h : IntMono φ e s) (r : Y.ι → R)
    (i : X.ι) : pull φ r i = (s i : ℚ) • r (e i) := by
  rw [pull, Finset.sum_eq_single (e i), h i (e i)]
  · simp
  · intro j _ hj
    rw [h i j]
    simp [hj.symm]
  · simp

theorem pull_id (r : X.ι → R) : pull (𝟙 X) r = r := by
  funext i
  simpa using pull_of_intMono (intMono_id X) r i

theorem pull_inv_hom (e : X ≅ Y) (r : Y.ι → R) : pull e.inv (pull e.hom r) = r := by
  rw [← pull_comp, e.inv_hom_id, pull_id]

theorem pull_tensorHom (φ : X ⟶ Y) (ψ : X' ⟶ Y') (r : Y.ι → R) (s : Y'.ι → R) :
    pull (φ ⊗ₘ ψ) (fun p => r p.1 * s p.2) = fun p => pull φ r p.1 * pull ψ s p.2 := by
  funext p
  have h : pull (φ ⊗ₘ ψ) (fun p => r p.1 * s p.2) p =
    ∑ q : Y.ι × Y'.ι, (VecG.mat φ p.1 q.1 * VecG.mat ψ p.2 q.2) • (r q.1 * s q.2) := rfl
  rw [h, Fintype.sum_prod_type, pull, pull, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm]

/-- A linear map of the values commutes with the composition with a morphism. -/
theorem map_pull (T : R →ₗ[ℚ] ℚ) (φ : X ⟶ Y) (r : Y.ι → R) :
    pull φ (fun j => T (r j)) = fun i => T (pull φ r i) := by
  funext i
  rw [pull, pull, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul T _ _).symm

end Pullback

section Products

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- A basis vector of the `n`-th tensor power of the line marks some of `n` places. This is the
product of the entries of a list at the marked places, in the order of the list. -/
def markedProd : (n : ℕ) → List R → (tensorPow line n).ι → R
  | 0, _, _ => 1
  | _ + 1, [], _ => 1
  | n + 1, r :: l, p => (if p.1 then r else 1) * markedProd n l p.2

theorem pull_whiskerLeft {n : ℕ} {T : Super ℚ} (ψ : T ⟶ tensorPow line n) (r : R) (l : List R) :
    pull (line ◁ ψ) (markedProd (n + 1) (r :: l)) =
      fun p => (if p.1 then r else 1) * pull ψ (markedProd n l) p.2 := by
  have h := pull_tensorHom (𝟙 line) ψ (fun a : Bool => if a then r else 1) (markedProd n l)
  rwa [pull_id, id_tensorHom] at h

/-- An exchange of neighbours, if the entries of the list anticommute. -/
theorem pull_swap : ∀ {l : List R} (_ : l.Pairwise fun r s => s * r = -(r * s)) (i : ℕ),
    pull (swap line l.length i) (markedProd l.length (swapAt l i)) = markedProd l.length l
  | [], _, i => by
    have h : swapAt ([] : List R) i = [] := by cases i <;> rfl
    rw [h]
    exact pull_id _
  | [r], _, 0 => pull_id _
  | r :: s :: l, hl, 0 => by
    have hsw := (ExteriorPlane.intMono_associator_inv line line (tensorPow line l.length)).comp
      (((intMono_braiding line line).whiskerRight (tensorPow line l.length)).comp
        (ExteriorPlane.intMono_associator line line (tensorPow line l.length)))
    funext ⟨a, b, q⟩
    refine (pull_of_intMono hsw _ _).trans ?_
    have hs : 1 * ((if ((a.toNat : ℕ) : ZMod 2) * ((b.toNat : ℕ) : ZMod 2) = 0
        then 1 else -1) * 1) = if a && b then (-1 : ℤ) else 1 := by
      revert a b
      decide +kernel
    refine (congrArg (fun e : ℤ => (e : ℚ) • ((if b then s else 1) *
      ((if a then r else 1) * markedProd l.length l q))) hs).trans ?_
    have h : s * r = -(r * s) := (List.pairwise_cons.1 hl).1 s List.mem_cons_self
    change _ = (if a then r else 1) * ((if b then s else 1) * markedProd l.length l q)
    cases a <;> cases b <;> simp [← mul_assoc, h]
  | r :: l, hl, i + 1 => by
    rw [swapAt_cons_succ]
    change pull (swap line (l.length + 1) (i + 1)) _ = _
    rw [swap_succ]
    refine (pull_whiskerLeft _ _ _).trans ?_
    rw [pull_swap (List.pairwise_cons.1 hl).2]
    rfl

theorem pull_eqToHom {n m : ℕ} (h : n = m) (l : List R) :
    pull (eqToHom (congrArg (tensorPow line) h)) (markedProd m l) = markedProd n l := by
  subst h
  exact pull_id _

variable {X : Type w} {v : X → R}

/-- A word of exchanges of neighbours. -/
theorem pull_swapWord (hv : ∀ x y, v y * v x = -(v x * v y)) (w : List ℕ) : ∀ {n : ℕ} {l : List X},
    l.length = n → pull (swapWord line n w) (markedProd n ((applyWord w l).map v)) =
      markedProd n (l.map v) := by
  induction w with
  | nil => exact fun _ => pull_id _
  | cons i w ih =>
    rintro _ l rfl
    refine (pull_comp _ _ _).trans ?_
    rw [applyWord_cons, ih (length_swapAt l i), ← swapAt_map, ← l.length_map v]
    exact pull_swap (List.pairwise_map.2 (List.pairwise_of_forall hv)) i

variable (v) in
/-- Two lists side by side. -/
theorem pull_tensorPowAppend (l₂ : List X) : ∀ l₁ : List X,
    pull (tensorPowAppend line l₁ l₂).hom (markedProd (l₁ ++ l₂).length ((l₁ ++ l₂).map v)) =
      fun p => markedProd l₁.length (l₁.map v) p.1 * markedProd l₂.length (l₂.map v) p.2
  | [] => by
    funext p
    exact (pull_of_intMono (ExteriorPlane.intMono_leftUnitor _) _ p).trans (by
      rw [Int.cast_one, one_smul]
      exact (one_mul _).symm)
  | x :: l₁ => by
    refine (pull_comp _ _ _).trans ?_
    have h := pull_whiskerLeft (tensorPowAppend line l₁ l₂).hom (v x) ((l₁ ++ l₂).map v)
    rw [pull_tensorPowAppend l₂ l₁] at h
    funext p
    refine (congrFun (congrArg (pull _) h) p).trans ?_
    refine (pull_of_intMono (ExteriorPlane.intMono_associator _ _ _) _ p).trans ?_
    rw [Int.cast_one, one_smul]
    exact (mul_assoc _ _ _).symm

/-- The coproduct of the line. -/
theorem pull_comulHom (r : Bool × Bool → R) : pull comulHom r =
    fun a : Bool => if a then r (true, false) + r (false, true) else r (false, false) := by
  funext a
  refine (pull_of_intMat intMat_comulHom r a).trans ?_
  change ∑ p : Bool × Bool, _ = _
  cases a <;> simp [Fintype.sum_prod_type, wedge]

/-- An endomorphism of the line which fixes `1` and multiplies the generator by `s`. -/
theorem pull_diagonal {f : line ⟶ line} {s : ℤ} (hf : IntMat f (diagonal s)) (r : R) :
    pull f (fun a : Bool => if a then r else 1) = fun a : Bool => if a then (s : ℚ) • r else 1 := by
  funext a
  refine (pull_of_intMat hf _ a).trans ?_
  change ∑ p : Bool, _ = _
  cases a <;> simp [diagonal]

/-- The coproduct of a lower circle and the maps of its crossings, which multiply the generator by
`s x`. -/
theorem pull_comulPow_tensorMap {f : X → (line ⟶ line)} {s : X → ℤ}
    (hf : ∀ x, IntMat (f x) (diagonal (s x))) : ∀ l : List X,
    pull (comulPow line l.length ≫ tensorMap line f l) (markedProd l.length (l.map v)) =
      fun a : Bool => if a then (l.map fun x => (s x : ℚ) • v x).sum else 1
  | [] => by
    funext a
    refine (congrFun (pull_comp _ _ _) a).trans ?_
    refine (congrFun (congrArg (pull _) (pull_id _)) a).trans ?_
    refine (pull_of_intMat intMat_counitHom _ a).trans ?_
    change ∑ p : PUnit, _ = _
    cases a <;> simp [indicator, markedProd]
  | x :: l => by
    have h : comulPow line (l.length + 1) ≫ tensorMap line f (x :: l) =
        comulHom ≫ (f x ⊗ₘ (comulPow line l.length ≫ tensorMap line f l)) := by
      change (comulHom ≫ line ◁ comulPow line l.length) ≫ (f x ⊗ₘ tensorMap line f l) = _
      rw [Category.assoc, whiskerLeft_comp_tensorHom]
    have h1 := pull_tensorHom (f x) (comulPow line l.length ≫ tensorMap line f l)
      (fun a : Bool => if a then v x else 1) (markedProd l.length (l.map v))
    rw [pull_diagonal (hf x), pull_comulPow_tensorMap hf l] at h1
    refine (congrArg (fun g => pull g _) h).trans ((pull_comp _ _ _).trans
      ((congrArg (pull comulHom) h1).trans ?_))
    rw [pull_comulHom]
    simp

/-- The lower circles. -/
theorem pull_lowerHom {e : ℤ → (oddLine ⟶ line)} (he : ∀ m, e m = topVector)
    {f : X → (line ⟶ line)} {s : X → ℤ} (hf : ∀ x, IntMat (f x) (diagonal (s x))) :
    ∀ lower : List (ℤ × List X), pull (TypedIntegrals.lowerHom e f lower)
        (markedProd (lower.flatMap Prod.snd).length ((lower.flatMap Prod.snd).map v)) =
      fun _ => (lower.map fun c => (c.2.map fun x => (s x : ℚ) • v x).sum).prod
  | [] => pull_id _
  | c :: cs => by
    have h1 := pull_tensorHom (e c.1 ≫ comulPow line c.2.length ≫ tensorMap line f c.2)
      (TypedIntegrals.lowerHom e f cs) (markedProd c.2.length (c.2.map v))
      (markedProd (cs.flatMap Prod.snd).length ((cs.flatMap Prod.snd).map v))
    have h2 : pull (e c.1 ≫ comulPow line c.2.length ≫ tensorMap line f c.2)
        (markedProd c.2.length (c.2.map v)) = fun _ => (c.2.map fun x => (s x : ℚ) • v x).sum := by
      rw [pull_comp, pull_comulPow_tensorMap hf, he]
      funext i
      refine (pull_of_intMat intMat_topVector _ i).trans ?_
      change ∑ p : Bool, _ = _
      simp [indicator]
    rw [h2, pull_lowerHom he hf cs] at h1
    refine (pull_comp _ _ _).trans ?_
    exact (congrArg (pull _) (pull_tensorPowAppend v (cs.flatMap Prod.snd) c.2)).trans h1

/-- The product of the line, for an element of square zero. -/
theorem pull_mulHom {r : R} (hr : r * r = 0) : pull mulHom (fun a : Bool => if a then r else 1) =
    fun p : Bool × Bool => (if p.1 then r else 1) * if p.2 then r else 1 := by
  funext ⟨a, b⟩
  refine (pull_of_intMat intMat_mulHom _ (a, b)).trans ?_
  change ∑ p : Bool, _ = _
  cases a <;> cases b <;> simp [wedge, hr]

/-- The product of an upper circle whose crossings carry the same element of square zero. -/
theorem pull_mulPow {r : R} (hr : r * r = 0) : ∀ {l : List X} (_ : ∀ x ∈ l, v x = r),
    pull (mulPow line l.length) (fun a : Bool => if a then r else 1) = markedProd l.length (l.map v)
  | [], _ => by
    funext i
    refine (pull_of_intMat intMat_oneHom _ i).trans ?_
    change ∑ p : Bool, _ = _
    simp [indicator, markedProd]
  | x :: l, hl => by
    refine (pull_comp _ _ _).trans ((congrArg (pull _) (pull_mulHom hr)).trans ?_)
    have h := pull_tensorHom (𝟙 line) (mulPow line l.length) (fun a : Bool => if a then r else 1)
      (fun a : Bool => if a then r else 1)
    rw [pull_id, id_tensorHom, pull_mulPow hr fun y hy => hl y (List.mem_cons_of_mem x hy)] at h
    refine h.trans ?_
    rw [← hl x List.mem_cons_self]
    rfl

/-- The upper circles, without their integrals: the crossings of each circle carry one element of
square zero. -/
theorem pull_upperHom_id : ∀ {upper : List (ℤ × List X)} {r : List R}
    (_ : List.Forall₂ (fun c s => s * s = 0 ∧ ∀ x ∈ c.2, v x = s) upper r),
    pull (TypedIntegrals.upperHom (fun _ => 𝟙 line) upper) (markedProd upper.length r) =
      markedProd (upper.flatMap Prod.snd).length ((upper.flatMap Prod.snd).map v)
  | _, _, .nil => pull_id _
  | c :: cs, s :: r, .cons h hs => by
    have h1 := pull_tensorHom (mulPow line c.2.length ≫ 𝟙 line)
      (TypedIntegrals.upperHom (fun _ => 𝟙 line) cs) (fun a : Bool => if a then s else 1)
      (markedProd cs.length r)
    rw [Category.comp_id, pull_mulPow h.1 h.2, pull_upperHom_id hs,
      ← pull_tensorPowAppend v (cs.flatMap Prod.snd) c.2] at h1
    refine (pull_comp _ _ _).trans ((congrArg (pull _) ?_).trans (pull_inv_hom _ _))
    rw [Category.comp_id]
    exact h1

/-- The indicator of the basis vector which marks all places. -/
def allMarked : (n : ℕ) → (tensorPow line n).ι → ℚ
  | 0, _ => 1
  | n + 1, p => (if p.1 then 1 else 0) * allMarked n p.2

/-- The upper circles: their integrals ask for one marked crossing on each of them. -/
theorem pull_upperHom {i : ℤ → (line ⟶ oddLine)} (hi : ∀ m, i m = topForm) :
    ∀ upper : List (ℤ × List X), pull (TypedIntegrals.upperHom i upper) (fun _ => (1 : ℚ)) =
      pull (TypedIntegrals.upperHom (fun _ => 𝟙 line) upper) (allMarked upper.length)
  | [] => rfl
  | c :: cs => by
    have h0 : pull topForm (fun _ => (1 : ℚ)) = fun a : Bool => if a then 1 else 0 := by
      funext a
      refine (pull_of_intMat intMat_topForm _ a).trans ?_
      change ∑ p : Unit, _ = _
      cases a <;> simp [indicator]
    have h1 := pull_tensorHom (mulPow line c.2.length ≫ i c.1) (TypedIntegrals.upperHom i cs)
      (fun _ => (1 : ℚ)) (fun _ => 1)
    have h2 := pull_tensorHom (mulPow line c.2.length ≫ 𝟙 line)
      (TypedIntegrals.upperHom (fun _ => 𝟙 line) cs) (fun a : Bool => if a then (1 : ℚ) else 0)
      (allMarked cs.length)
    have h3 : pull (mulPow line c.2.length ≫ i c.1) (fun _ => (1 : ℚ)) =
        pull (mulPow line c.2.length ≫ 𝟙 line) fun a : Bool => if a then 1 else 0 := by
      rw [pull_comp, hi, h0, Category.comp_id]
    rw [h3, pull_upperHom hi cs, one_mul] at h1
    refine (pull_comp _ _ _).trans (Eq.trans ?_ (pull_comp _ _ _).symm)
    exact congrArg (pull _) (h1.trans h2.symm)

end Products

section Determinant

variable {g : ℕ}

/-- The coefficient of the product of the standard basis in an element of the exterior algebra of
`ℚᵍ`: the product of `g` vectors is sent to their determinant, a shorter or longer product to
`0`. -/
noncomputable def topCoefficient (g : ℕ) : ExteriorAlgebra ℚ (Fin g → ℚ) →ₗ[ℚ] ℚ :=
  ExteriorAlgebra.liftAlternating fun i =>
    if h : g = i then Matrix.detRowAlternating.domDomCongr (finCongr h) else 0

theorem topCoefficient_prod_ofFn (v : Fin g → Fin g → ℚ) :
    topCoefficient g (List.ofFn fun i => ExteriorAlgebra.ι ℚ (v i)).prod = (Matrix.of v).det := by
  rw [← ExteriorAlgebra.ιMulti_apply, topCoefficient, ExteriorAlgebra.liftAlternating_apply_ιMulti,
    dif_pos rfl]
  rfl

theorem topCoefficient_prod_map {l : List (Fin g → ℚ)} (hl : l.length < g) :
    topCoefficient g (l.map (ExteriorAlgebra.ι ℚ)).prod = 0 := by
  have h : (l.map (ExteriorAlgebra.ι ℚ)).prod = ExteriorAlgebra.ιMulti ℚ l.length l.get := by
    rw [ExteriorAlgebra.ιMulti_apply]
    congr 1
    exact (List.ofFn_getElem_eq_map l _).symm
  rw [h, topCoefficient, ExteriorAlgebra.liftAlternating_apply_ιMulti, dif_neg hl.ne']
  rfl

/-- If not all entries of a list of vectors are marked, the product of the marked ones is the
product of a shorter list. -/
theorem markedProd_map_ι : ∀ (l : List (Fin g → ℚ)) (p : (tensorPow line l.length).ι),
    ∃ l' : List (Fin g → ℚ), markedProd l.length (l.map (ExteriorAlgebra.ι ℚ)) p =
      (l'.map (ExteriorAlgebra.ι ℚ)).prod ∧
        (allMarked l.length p = 1 ∧ l' = l ∨ allMarked l.length p = 0 ∧ l'.length < l.length)
  | [], _ => ⟨[], rfl, .inl ⟨rfl, rfl⟩⟩
  | v :: l, (a, p) => by
    obtain ⟨l', h, h'⟩ := markedProd_map_ι l p
    have h1 : markedProd (v :: l).length ((v :: l).map (ExteriorAlgebra.ι ℚ)) (a, p) =
        (if a then ExteriorAlgebra.ι ℚ v else 1) * (l'.map (ExteriorAlgebra.ι ℚ)).prod :=
      congrArg (_ * ·) h
    have h2 : allMarked (v :: l).length (a, p) = (if a then 1 else 0) * allMarked l.length p := rfl
    rw [h1, h2]
    cases a
    · refine ⟨l', by simp, .inr ⟨by simp, ?_⟩⟩
      rcases h' with ⟨-, rfl⟩ | ⟨-, h'⟩
      · exact Nat.lt_succ_self _
      · exact h'.trans (Nat.lt_succ_self _)
    · refine ⟨v :: l', by simp, ?_⟩
      rcases h' with ⟨h', rfl⟩ | ⟨h', h''⟩
      · exact .inl ⟨by simp [h'], rfl⟩
      · exact .inr ⟨by simp [h'], Nat.succ_lt_succ h''⟩

theorem topCoefficient_markedProd {l : List (Fin g → ℚ)} (hl : l = List.ofFn fun i => Pi.single i 1)
    {n : ℕ} (hn : l.length = n) (p : (tensorPow line n).ι) :
    topCoefficient g (markedProd n (l.map (ExteriorAlgebra.ι ℚ)) p) = allMarked n p := by
  subst hn
  obtain ⟨l', h, ⟨h', rfl⟩ | ⟨h', h''⟩⟩ := markedProd_map_ι l p
  · rw [h, h', hl, List.map_ofFn]
    refine (topCoefficient_prod_ofFn _).trans ?_
    have h1 : Matrix.of (fun i => Pi.single i 1) = (1 : Matrix (Fin g) (Fin g) ℚ) := by
      ext i j
      rw [Matrix.one_apply, Matrix.of_apply, Pi.single_apply]
      simp [eq_comm]
    rw [h1, Matrix.det_one]
  · rw [h, h', topCoefficient_prod_map]
    simpa [hl] using h''

/-- The contraction for the exterior algebra of a line is a determinant. The crossing `x` lies on
the upper circle `j x`, and its map multiplies the generator by `s x`. -/
theorem pull_contraction {X : Type w} [DecidableEq X] {lower upper : Fin g → List X} {j : X → Fin g}
    (hj : ∀ i, ∀ x ∈ upper i, j x = i) {f : X → (line ⟶ line)} {s : X → ℤ}
    (hf : ∀ x, IntMat (f x) (diagonal (s x))) (el mu : Fin g → ℤ)
    (h : ((List.ofFn fun i => (el i, lower i)).flatMap Prod.snd).Perm
      ((List.ofFn fun i => (mu i, upper i)).flatMap Prod.snd)) :
    pull (oddSystem.contraction oneHom counitHom f (List.ofFn fun i => (el i, lower i))
      (List.ofFn fun i => (mu i, upper i)) h) (fun _ => (1 : ℚ)) =
      fun _ => (Matrix.of fun i k => ((lower i).map fun x =>
        if j x = k then (s x : ℚ) else 0).sum).det := by
  set lo := List.ofFn fun i => (el i, lower i) with hlo
  set up := List.ofFn fun i => (mu i, upper i) with hup
  let v (x : X) : ExteriorAlgebra ℚ (Fin g → ℚ) := ExteriorAlgebra.ι ℚ (Pi.single (j x) 1)
  have hv (x y : X) : v y * v x = -(v x * v y) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have h1 : pull (TypedIntegrals.upperHom (oddSystem.twistedIntegral oneHom) up)
      (fun _ => (1 : ℚ)) = fun p => topCoefficient g (markedProd (up.flatMap Prod.snd).length
        ((up.flatMap Prod.snd).map v) p) := by
    have h3 : List.Forall₂ (fun c s => s * s = 0 ∧ ∀ x ∈ c.2, v x = s) up
        ((List.ofFn fun i => (Pi.single i 1 : Fin g → ℚ)).map (ExteriorAlgebra.ι ℚ)) := by
      refine List.forall₂_iff_get.2 ⟨by simp [hup], fun i h₁ h₂ => ?_⟩
      simp only [hup, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
      exact ⟨ExteriorAlgebra.ι_sq_zero _, fun x hx => by rw [← hj _ x hx]⟩
    rw [pull_upperHom twistedIntegral_eq, ← pull_upperHom_id h3, ← map_pull]
    exact congrArg (pull _) (funext fun p =>
      (topCoefficient_markedProd rfl (by simp [hup]) p).symm)
  have h2 := pull_lowerHom (v := v) twistedCointegral_eq hf lo
  have h3 : applyWord (sortWord (lo.flatMap Prod.snd) (up.flatMap Prod.snd) 0)
      (lo.flatMap Prod.snd) = up.flatMap Prod.snd := applyWord_sortWord h []
  have h4 := pull_swapWord hv (sortWord (lo.flatMap Prod.snd) (up.flatMap Prod.snd) 0)
    (l := lo.flatMap Prod.snd) rfl
  have h5 (l : List X) : (l.map fun x => (s x : ℚ) • v x).sum =
      ExteriorAlgebra.ι ℚ fun k => (l.map fun x => if j x = k then (s x : ℚ) else 0).sum := by
    induction l with
    | nil => exact (map_zero (ExteriorAlgebra.ι ℚ)).symm
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons, ih, ← map_smul, ← map_add]
      congr 1
      ext k
      simp [Pi.single_apply, eq_comm]
  rw [h3] at h4
  rw [TypedIntegrals.contraction, pull_comp, pull_comp, pull_comp, h1, map_pull, map_pull, map_pull,
    pull_eqToHom h.length_eq, h4, h2]
  funext _
  simp only [hlo, List.map_ofFn, Function.comp_def, h5]
  exact topCoefficient_prod_ofFn _

/-- A tensor power of the odd line has one basis vector. -/
theorem nonempty_unique_tensorPow : ∀ n : ℕ, Nonempty (Unique (tensorPow oddLine n).ι)
  | 0 => ⟨inferInstanceAs (Unique PUnit)⟩
  | n + 1 => by
    obtain ⟨_⟩ := nonempty_unique_tensorPow n
    exact ⟨Unique.mk' (Unit × (tensorPow oddLine n).ι)⟩

/-- The scalar by which an endomorphism of a tensor power of the odd line acts. -/
theorem eq_smul_eqToHom_iff {n m : ℕ} (h : n = m) (f : tensorPow oddLine n ⟶ tensorPow oddLine m)
    {d : ℚ} (hd : pull f (fun _ => (1 : ℚ)) = fun _ => d) (z : ℚ) :
    f = z • eqToHom (congrArg (tensorPow oddLine) h) ↔ z = d := by
  subst h
  obtain ⟨_⟩ := nonempty_unique_tensorPow n
  have h1 (i j : (tensorPow oddLine n).ι) : VecG.mat f i j = d := by
    rw [← congrFun hd i, pull, Fintype.sum_unique, Subsingleton.elim j default, smul_eq_mul,
      mul_one]
  have h2 (i j : (tensorPow oddLine n).ι) :
      VecG.mat (z • 𝟙 (tensorPow oddLine n)) i j = z := by
    rw [VecG.mat_smul, Matrix.smul_apply, intMono_id (tensorPow oddLine n) i j]
    simp [Subsingleton.elim i j]
  rw [eqToHom_refl]
  refine ⟨fun h => ?_, fun h => VecG.hom_ext fun i j => ?_⟩
  · rw [← h1 default default, h, h2]
  · rw [h1, h2, h]

/-- **The exterior algebra of a line and Kuperberg's rule.** If all total rotations are
half-integers and the upper circles have the crossings of the lower ones, the rule gives the
determinant of the matrix with the entry `(i, k)` the sum of the signs of the crossings of the lower
circle `i` and the upper circle `k`. The crossing `x` has the sign `(-1) ^ (n x + 1)` and lies on
the upper circle `j x`. -/
theorem isCodeValue_oddSystem_iff {c : ℕ} {lower upper : Fin g → ℝ × List (Fin c)}
    (hp : (List.ofFn fun i => (lower i).2).flatten.Perm (List.ofFn fun i => (upper i).2).flatten)
    {j : Fin c → Fin g} (hj : ∀ i, ∀ x ∈ (upper i).2, j x = i)
    (hθ : ∀ i, ∃ m : ℤ, (lower i).1 = m + 1 / 2) (hθ' : ∀ i, ∃ m : ℤ, (upper i).1 = m + 1 / 2)
    (n t : Fin c → ℤ) (z : ℚ) :
    Integrals.IsDiagramValue.IsCodeValue oddSystem ℚ lower upper n t z ↔
      z = (Matrix.of fun i k => ((lower i).2.map fun x =>
        if j x = k then (((n x + 1).negOnePow : ℤ) : ℚ) else 0).sum).det := by
  choose m hm using hθ
  choose m' hm' using hθ'
  have key {S T : Aut line} (hS : S.hom = antipodeHom) (hT : T = 1) (el mu : Fin g → ℤ) (h) :
      oddSystem.contraction oneHom counitHom (fun x => (T ^ t x).hom ≫ (S ^ (n x + 1)).hom)
        (List.ofFn fun i => (el i, (lower i).2)) (List.ofFn fun i => (mu i, (upper i).2)) h =
          z • eqToHom (by simp) ↔ z = (Matrix.of fun i k => ((lower i).2.map fun x =>
            if j x = k then (((n x + 1).negOnePow : ℤ) : ℚ) else 0).sum).det := by
    refine eq_smul_eqToHom_iff (by simp) _ (pull_contraction hj (fun x => ?_) el mu h) z
    rw [hT, one_zpow]
    exact (Category.id_comp (S ^ (n x + 1)).hom).symm ▸ intMat_zpow_antipode hS _
  constructor
  · rintro ⟨a, α, S, T, el, mu, s, ha, hα, hS, hT, -, -, hs, hp', h⟩
    obtain rfl := ha.eq oddSystem isPhase_oneHom
    obtain rfl := hα.eq oddSystem isDualPhase_counitHom
    obtain rfl : s = fun x => n x + 1 := funext fun x => by
      have h := hs x
      rw [Integrals.IsDiagramValue.rotationDifference] at h
      have h' : (s x : ℝ) = ((n x + 1 : ℤ) : ℝ) := by
        rw [h]
        push_cast
        ring
      exact_mod_cast h'
    exact (key hS (Iso.ext (hT.trans (tilt_eq antipode_antipode hS))) el mu hp').1 h
  · intro h
    let S : Aut line := ⟨antipodeHom, antipodeHom, antipode_antipode, antipode_antipode⟩
    refine ⟨oneHom, counitHom, S, 1, fun i => m i + 1, fun i => -m' i, fun x => n x + 1,
      isPhase_oneHom, isDualPhase_counitHom, rfl, (tilt_eq antipode_antipode rfl).symm,
      fun i => by rw [hm]; push_cast; ring, fun i => by rw [hm']; push_cast; ring, fun x => ?_,
      ?_, (key rfl rfl _ _ _).2 h⟩
    · rw [Integrals.IsDiagramValue.rotationDifference]
      push_cast
      ring
    · simpa [List.flatMap_def, List.map_ofFn, Function.comp_def] using hp

/-- Lists which together have every name once: each name has a list, and no list has it twice. -/
theorem exists_index {c : ℕ} {l : Fin g → List (Fin c)}
    (h : ∀ x, (List.ofFn l).flatten.count x = 1) :
    (∃ j : Fin c → Fin g, ∀ i x, x ∈ l i ↔ j x = i) ∧ ∀ i, (l i).Nodup := by
  obtain ⟨h1, h2⟩ := List.nodup_flatten.1 (List.nodup_iff_count_le_one.2 fun x => (h x).le)
  have h3 (x : Fin c) : ∃ i, x ∈ l i := by
    have h3 : x ∈ (List.ofFn l).flatten := List.count_pos_iff.1 (by rw [h]; exact one_pos)
    simpa using h3
  choose j hj using h3
  refine ⟨⟨j, fun i x => ⟨fun hx => ?_, fun hx => hx ▸ hj x⟩⟩, fun i => h1 _ (by simp)⟩
  rcases lt_trichotomy (j x) i with h4 | h4 | h4
  · exact absurd hx (List.pairwise_ofFn.1 h2 h4 (hj x))
  · exact h4
  · exact absurd (hj x) (List.pairwise_ofFn.1 h2 h4 hx)

/-- The rule gives the determinant of `Kuperberg.intersectionMatrix`, if every crossing lies on one
lower and on one upper circle. -/
theorem isCodeValue_oddSystem_iff_det {c : ℕ} {lower upper : Fin g → ℝ × List (Fin c)}
    (hl : ∀ x, (List.ofFn fun i => (lower i).2).flatten.count x = 1)
    (hu : ∀ x, (List.ofFn fun i => (upper i).2).flatten.count x = 1)
    (hθ : ∀ i, ∃ m : ℤ, (lower i).1 = m + 1 / 2) (hθ' : ∀ i, ∃ m : ℤ, (upper i).1 = m + 1 / 2)
    (n t : Fin c → ℤ) (z : ℚ) :
    Integrals.IsDiagramValue.IsCodeValue oddSystem ℚ lower upper n t z ↔
      (z : ℝ) = (intersectionMatrix (fun i => (lower i).2) (fun i => (upper i).2)
        fun x => (n x + 1).negOnePow).det := by
  obtain ⟨⟨j, hj⟩, -⟩ := exists_index hu
  obtain ⟨-, hnd⟩ := exists_index hl
  rw [isCodeValue_oddSystem_iff (List.perm_iff_count.2 fun x => (hl x).trans (hu x).symm)
    (fun i x => (hj i x).1) hθ hθ', ← Rat.cast_inj (α := ℝ)]
  refine Eq.congr_right (((Rat.castHom ℝ).map_det _).trans (congrArg Matrix.det ?_))
  ext i k
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, intersectionMatrix,
    Matrix.of_apply, map_list_sum, List.map_map, ← List.sum_toFinset _ (hnd i),
    ← Finset.filter_filter, Finset.sum_filter (fun x => x ∈ (upper k).2)]
  refine Finset.sum_congr (by ext; simp) fun x _ => ?_
  simp only [Function.comp_apply, hj]
  split_ifs <;> simp

end Determinant

/-- The symmetry exchanges two odd vectors with the scalar `-1`, the source's `σ`. -/
theorem braiding_oddLine_eq_iff (σ : ℚ) :
    (β_ oddLine oddLine).hom = σ • 𝟙 (oddLine ⊗ oddLine) ↔ σ = -1 := by
  have h : VecG.mat (σ • 𝟙 (oddLine ⊗ oddLine)) ((), ()) ((), ()) = σ := by
    rw [VecG.mat_smul, Matrix.smul_apply, intMono_id (oddLine ⊗ oddLine)]
    simp
  have h' := braiding_oddLine ((), ()) ((), ())
  refine ⟨fun h1 => ?_, fun h1 => VecG.hom_ext fun i j => ?_⟩
  · rw [h1, h] at h'
    simpa using h'
  · obtain rfl : i = ((), ()) := rfl
    obtain rfl : j = ((), ()) := rfl
    rw [h, h', h1]
    simp

section Diagram

open scoped Manifold ContDiff

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace B N] [IsManifold I ∞ N]
  {oN : Manifold.Orientation I N} {FN : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {K₁ K₂ : Set N} {g c : ℕ} {a b : Fin g → Circle → N} {lower upper : Fin g → ℝ × List (Fin c)}
  {n t : Fin c → ℤ}

/-- The signs of the crossings of a framed diagram. -/
theorem isHeegaardCode_negOnePow (h : IsFramedHeegaardCode oN FN K₁ K₂ a b lower upper n t) :
    Manifold3.IsHeegaardCode oN K₁ K₂ a b (fun i => (lower i).2) (fun i => (upper i).2)
      fun x => (n x + 1).negOnePow := by
  have hn (x : Fin c) : (if Even (n x) then -1 else 1 : ℤˣ) = (n x + 1).negOnePow := by
    split_ifs with hx
    · rw [Int.negOnePow_odd _ hx.add_one]
    · rw [Int.negOnePow_even _ (Int.not_even_iff_odd.1 hx).add_one]
  simpa only [hn] using isHeegaardCode_of_isFramedHeegaardCode h

/-- The rule gives the numbers of a framed diagram the determinant of the intersection matrix of its
circles. -/
theorem isCodeValue_iff_of_isFramedHeegaardCode
    (h : IsFramedHeegaardCode oN FN K₁ K₂ a b lower upper n t) (z : ℚ) :
    Integrals.IsDiagramValue.IsCodeValue oddSystem ℚ lower upper n t z ↔
      (z : ℝ) = (intersectionMatrix (fun i => (lower i).2) (fun i => (upper i).2)
        fun x => (n x + 1).negOnePow).det := by
  have hc := isHeegaardCode_negOnePow h
  obtain ⟨-, -, _, -, -, -, -, _, _, _, _, _, _, hθ, hθ', -⟩ := h
  exact isCodeValue_oddSystem_iff_det hc.count_lower hc.count_upper (fun i => (hθ i).2.1)
    (fun i => (hθ' i).2.1) n t z

open scoped Classical in
/-- The determinant, with the sign of the order of the circles, is a scalar of the diagram. -/
theorem isDiagramValue_oddSystem [CompactSpace N] [BoundarylessManifold I N]
    (h : IsFramedHeegaardCode oN FN K₁ K₂ a b lower upper n t) {z : ℚ}
    (hz : (z : ℝ) = (if IsSignOrdered oN K₁ K₂ a b then 1 else -1) * (intersectionMatrix
      (fun i => (lower i).2) (fun i => (upper i).2) fun x => (n x + 1).negOnePow).det) :
    Integrals.IsDiagramValue oddSystem ℚ oN FN K₁ K₂ a b z := by
  refine ⟨inferInstance, inferInstance, h.1, c, lower, upper, n, t, -1, h,
    (braiding_oddLine_eq_iff _).2 rfl, (isCodeValue_iff_of_isFramedHeegaardCode h _).2 ?_⟩
  split_ifs at hz ⊢ <;> simp [hz]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M}

open scoped Classical in
/-- **The exterior algebra of a line and a framed diagram.** A framed diagram of any genus has one
scalar: the determinant of the intersection matrix of its circles if their order is canonical, and
minus the determinant if it is not. -/
theorem isDiagramValue_oddSystem_iff (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (z : ℚ) : Integrals.IsDiagramValue oddSystem ℚ o F H₁ H₂ α β z ↔
      (z : ℝ) = (if IsSignOrdered o H₁ H₂ α β then 1 else -1) * (intersectionMatrix
        (fun i => (lower i).2) (fun i => (upper i).2) fun x => (n x + 1).negOnePow).det := by
  refine ⟨?_, isDiagramValue_oddSystem h⟩
  rintro ⟨-, -, -, c', lower', upper', n', t', σ, h', hσ, hz⟩
  obtain rfl := (braiding_oddLine_eq_iff σ).1 hσ
  rw [isCodeValue_iff_of_isFramedHeegaardCode h', intersectionMatrix_unique
    (isHeegaardCode_negOnePow h) (isHeegaardCode_negOnePow h')] at hz
  rw [← hz]
  split_ifs <;> simp

/-- **The order of the first homology group.** The scalar of a framed diagram is the absolute value
of the determinant of the intersection matrix of its circles. If this determinant is positive, the
order of the circles is canonical. The hypothesis says that the order is not canonical if the
determinant is negative, for which `Kuperberg.isSignOrdered_iff_det_pos` gives a criterion. -/
theorem isDiagramValue_oddSystem_iff_abs (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (hs : (intersectionMatrix (fun i => (lower i).2) (fun i => (upper i).2)
      fun x => (n x + 1).negOnePow).det < 0 → ¬IsSignOrdered o H₁ H₂ α β) (z : ℚ) :
    Integrals.IsDiagramValue oddSystem ℚ o F H₁ H₂ α β z ↔
      (z : ℝ) = |(intersectionMatrix (fun i => (lower i).2) (fun i => (upper i).2)
        fun x => (n x + 1).negOnePow).det| := by
  rw [isDiagramValue_oddSystem_iff h]
  rcases lt_trichotomy (intersectionMatrix (fun i => (lower i).2) (fun i => (upper i).2)
    fun x => (n x + 1).negOnePow).det 0 with h0 | h0 | h0
  · rw [if_neg (hs h0), abs_of_neg h0, neg_one_mul]
  · rw [h0, mul_zero, abs_zero]
  · rw [if_pos (isSignOrdered_of_det_pos (isHeegaardCode_negOnePow h) h0), abs_of_pos h0, one_mul]

end Diagram

end Supplements.ExteriorDeterminant
