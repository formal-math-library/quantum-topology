/-
Tests of the bimodules of flat tangles and of the saddle maps between them.
-/
import Canon.Khovanov.ArcAlgebra.Bimodule
import Canon.Lemmas.Khovanov.ArcAlgebra.AddCircle
import Canon.Lemmas.Khovanov.ArcAlgebra.Sweet
import Canon.Lemmas.Khovanov.ArcAlgebra.VerticalUnit

/-!
# Tests of the bimodules

The bimodule of the vertical flat tangle is `Hⁿ` with left and right multiplication; the bimodule
of a circle without end points has one generator in each of the degrees `-1` and `1`; at a curl
one resolution has two circles and the other one, and the saddle between them has degree one.
A cup and a cap show that the shift counts the points of the bottom line.  The bimodules are
projective on both sides, a circle added to a flat tangle tensors its bimodule with `A`, and the
cup and the cap of a matching of any number of points give the projective modules of that
matching.
-/

namespace KhovanovArc.BimoduleSanity

open TangleB MulOpposite RightGradedModuleCat

/-- A circle without crossings and end points. -/
def circle : PD (2 * 0) (2 * 0) where
  numCrossings := 0
  edge := id
  edge_edge := fun _ => rfl
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 1

/-- A curl: one crossing without end points. -/
def curl : PD (2 * 0) (2 * 0) where
  numCrossings := 1
  edge := Sum.map (fun x => (x.1, if x.2 = 0 ∨ x.2 = 2 then x.2 + 1 else x.2 - 1)) id
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => false
  loops := 0

/-- A cup: an arc with both ends on the top line. -/
def cup : PD (2 * 0) (2 * 1) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0)
    (Sum.elim (fun i => i.elim0) fun j => Sum.inr (Sum.inr (Fin.rev j)))
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0

/-- A cap: an arc with both ends on the bottom line. -/
def cap : PD (2 * 1) (2 * 0) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0)
    (Sum.elim (fun j => Sum.inr (Sum.inl (Fin.rev j))) fun i => i.elim0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0

theorem left_smul_vertical (n : ℕ) (x y : ArcAlgebra n) :
    (HSMul.hSMul x (id y : (resolutionBimodule (vertical n) (verticalState n)).carrier)) =
      (x * y : ArcAlgebra n) :=
  rfl

theorem right_smul (n m : ℕ) (D : PD (2 * n) (2 * m)) (s : D.State) (y : ArcAlgebra n)
    (v : (resolutionBimodule D s).carrier) : op y • v = rightMul D s v y :=
  rfl

theorem right_smul_vertical_one : ∀ v w u : Generator (vertical 1) (verticalState 1),
    rightCoeff (vertical 1) (verticalState 1) v w u =
      leftCoeff (vertical 1) (verticalState 1) v w u := by
  decide +kernel

/-- For every `n` the bimodule of the vertical flat tangle is `Hⁿ` with right multiplication. -/
theorem right_smul_vertical_all (n : ℕ) (x y : ArcAlgebra n) :
    (HSMul.hSMul (op y) (id x : (resolutionBimodule (vertical n) (verticalState n)).carrier)) =
      (x * y : ArcAlgebra n) :=
  rightMul_vertical (m := n) x y

theorem deg_mem {n m : ℕ} (D : PD (2 * n) (2 * m)) (s : D.State) (z : ℤ)
    (v : Generator D s → ℤ) :
    v ∈ (resolutionBimodule D s).deg z ↔ ∀ g, v g ≠ 0 → g.degree = z :=
  Iff.rfl

theorem card_circle : Fintype.card (Generator circle fun k => k.elim0) = 2 := by decide +kernel

theorem degree_circle :
    (Finset.univ.image fun v : Generator circle (fun k => k.elim0) => v.degree) = {-1, 1} := by
  decide +kernel

theorem degree_cup :
    (Finset.univ.image fun v : Generator cup (fun k => k.elim0) => v.degree) = {-1, 1} := by
  decide +kernel

theorem degree_cap :
    (Finset.univ.image fun v : Generator cap (fun k => k.elim0) => v.degree) = {0, 2} := by
  decide +kernel

theorem card_curl_resolutions :
    Fintype.card (Generator curl fun _ => false) + Fintype.card (Generator curl fun _ => true) =
      6 := by
  decide +kernel

theorem degree_curl_saddle : ∀ v : Generator curl (fun _ => false),
    ∀ w : Generator curl (fun _ => true),
      saddleCoeff curl _ _ (0 : Fin 1) v w ≠ 0 → w.degree = v.degree + 1 := by
  decide +kernel

theorem curl_saddle_ne_zero : ∃ v : Generator curl (fun _ => false),
    ∃ w : Generator curl (fun _ => true), saddleCoeff curl _ _ (0 : Fin 1) v w ≠ 0 := by
  decide +kernel

/-- Value. In the bimodule of the vertical flat tangle, which is `Hⁿ`, the unit has degree `0`:
the shift `{n}` compensates the labels `1` of the `n` circles. -/
theorem unit_mem_deg_zero :
    (unitVector 1 : Generator (vertical 1) (verticalState 1) → ℤ) ∈
      (resolutionBimodule (vertical 1) (verticalState 1)).deg 0 := by
  show ∀ g, unitVector 1 g ≠ 0 → g.degree = 0
  decide +kernel

/-- Example. At a curl the saddle sends a labelling to a labelling with the coefficient `1`. -/
theorem exists_saddleHom_eq_one :
    ∃ (D : PD (2 * 0) (2 * 0)) (s t : D.State) (k : D.Crossing) (hs : s k = false)
      (ht : t = Function.update s k true) (v : Generator D s) (w : Generator D t),
      (saddleHom D k hs ht (a := 1) (b := 0) rfl).1 (Pi.single v 1) w = (1 : ℤ) := by
  have h : ∃ v : Generator curl (fun _ => false), ∃ w : Generator curl
      (Function.update (fun _ => false) (0 : Fin 1) true),
      saddleMap curl _ _ (0 : Fin 1) (Pi.single v 1) w = 1 := by
    decide +kernel
  obtain ⟨v, w, h⟩ := h
  exact ⟨curl, _, _, (0 : Fin 1), rfl, rfl, v, w, h⟩

/-- In degree `-1` the bimodule of the cap is zero and that of the cup is not. -/
theorem deg_cup_cap :
    (∀ v ∈ (resolutionBimodule cap (fun k => k.elim0)).deg (-1), v = 0) ∧
      ∃ v ∈ (resolutionBimodule cup (fun k => k.elim0)).deg (-1), v ≠ 0 := by
  refine ⟨fun v hv => funext fun g => by_contra fun h => ?_, ?_⟩
  · exact (show ∀ g : Generator cap (fun k => k.elim0), g.degree ≠ -1 by decide +kernel) g
      ((deg_mem cap _ (-1) v).1 hv g h)
  · obtain ⟨g, hg⟩ : ∃ g : Generator cup (fun k => k.elim0), g.degree = -1 := by decide +kernel
    refine ⟨Pi.single g 1, (deg_mem cup _ (-1) _).2 fun g' h' => ?_, fun e => ?_⟩
    · rcases eq_or_ne g' g with rfl | hne
      · exact hg
      · exact absurd (Pi.single_eq_of_ne hne 1) h'
    · have h := congrFun e g
      rw [Pi.single_eq_same] at h
      exact one_ne_zero h

/-- The matching of two points. -/
abbrev pair : Matching 1 :=
  ⟨Sum.elim (fun i => i.elim0) ![Sum.inr 1, Sum.inr 0], by decide⟩

/-- The basis vector of `H¹` with the label `t`. -/
abbrev gen (t : Bool) : Generator (vertical 1) (verticalState 1) :=
  ⟨(pair, pair), fun _ => t⟩

/-- The basis vector of the bimodule of the cup with the label `t`. -/
abbrev cupGen (t : Bool) : Generator cup (fun k => k.elim0) :=
  ⟨(⟨Sum.elim (fun i => i.elim0) (fun i => i.elim0), by decide⟩, pair), fun _ => t⟩

theorem bilinearOfCoeff_basis {P Q R : Type} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (κ : P → Q → R → ℤ) (p : P) (q : Q) (r : R) :
    bilinearOfCoeff κ (Pi.single p 1) (Pi.single q 1) r = κ p q r := by
  simp [bilinearOfCoeff, Pi.single_apply]

/-- The bimodule of the cup is `A`, on which `H¹ = A` acts from the left by its product: `X` sends
`1` to `X` and `X` to `0`. -/
theorem left_smul_cup : ∀ x t u : Bool,
    (HSMul.hSMul (show ArcAlgebra 1 from Pi.single (gen x) 1)
        (id (Pi.single (cupGen t) 1) : (resolutionBimodule cup fun k => k.elim0).carrier) :
      Generator cup (fun k => k.elim0) → ℤ) (cupGen u) =
      if (x && t) = false ∧ u = (x || t) then 1 else 0 := by
  intro x t u
  show leftMul cup _ (Pi.single (gen x) 1) (Pi.single (cupGen t) 1) (cupGen u) = _
  simp only [leftMul, bilinearOfCoeff_basis]
  revert x t u
  decide +kernel

/-- The basis vector of the bimodule of the cap with the label `t`. -/
abbrev capGen (t : Bool) : Generator cap (fun k => k.elim0) :=
  ⟨(pair, ⟨Sum.elim (fun i => i.elim0) (fun i => i.elim0), by decide⟩), fun _ => t⟩

/-- The bimodule of the cap is the right module `A` over `H¹ = A`: `X` sends `1` to `X` and `X`
to `0`. -/
theorem right_smul_cap : ∀ t x u : Bool,
    (HSMul.hSMul (op (show ArcAlgebra 1 from Pi.single (gen x) 1))
        (id (Pi.single (capGen t) 1) : (resolutionBimodule cap fun k => k.elim0).carrier) :
      Generator cap (fun k => k.elim0) → ℤ) (capGen u) =
      if (t && x) = false ∧ u = (t || x) then 1 else 0 := by
  intro t x u
  show rightMul cap _ (Pi.single (capGen t) 1) (Pi.single (gen x) 1) (capGen u) = _
  simp only [rightMul, bilinearOfCoeff_basis]
  revert t x u
  decide +kernel

/-- On the bimodule of the vertical segments the right action is the product of `H¹`. -/
theorem right_smul_vertical : ∀ v w u : Generator (vertical 1) (verticalState 1),
    (HSMul.hSMul (op (show ArcAlgebra 1 from Pi.single w 1))
        (id (Pi.single v 1) : (resolutionBimodule (vertical 1) (verticalState 1)).carrier) :
      Generator (vertical 1) (verticalState 1) → ℤ) u =
      ((show ArcAlgebra 1 from Pi.single v 1) * (show ArcAlgebra 1 from Pi.single w 1)) u := by
  intro v w u
  show rightMul (vertical 1) _ (Pi.single v 1) (Pi.single w 1) u =
    leftMul (vertical 1) (verticalState 1) (Pi.single v 1) (Pi.single w 1) u
  simp only [leftMul, rightMul, bilinearOfCoeff_basis]
  exact right_smul_vertical_one v w u

/-- The bimodule of a circle lives in the degrees `-1` and `1` only. -/
theorem deg_circle :
    (∀ v ∈ (resolutionBimodule circle fun k => k.elim0).deg 0, v = 0) ∧
      ∀ z ∈ ({-1, 1} : Finset ℤ), ∃ v ∈ (resolutionBimodule circle fun k => k.elim0).deg z,
        v ≠ 0 := by
  refine ⟨fun v hv => funext fun g => by_contra fun h => ?_, fun z hz => ?_⟩
  · exact (show ∀ g : Generator circle (fun k => k.elim0), g.degree ≠ 0 by decide +kernel) g
      ((deg_mem circle _ 0 v).1 hv g h)
  · obtain ⟨g, -, hg⟩ := Finset.mem_image.1 (degree_circle ▸ hz)
    refine ⟨Pi.single g 1, (deg_mem circle _ z _).2 fun g' h' => ?_, fun e => ?_⟩
    · rcases eq_or_ne g' g with rfl | hne
      · exact hg
      · exact absurd (Pi.single_eq_of_ne hne 1) h'
    · have h := congrFun e g
      rw [Pi.single_eq_same] at h
      exact one_ne_zero h

/-- Value. The curl, with its strand through the ends `0` and `2` in front, is one circle in the
0-resolution and two circles in the 1-resolution: only the latter has an element of degree `2`. -/
theorem deg_curl :
    (∀ v ∈ (resolutionBimodule curl fun _ => false).deg 2, v = 0) ∧
      ∃ v ∈ (resolutionBimodule curl fun _ => true).deg 2, v ≠ 0 := by
  refine ⟨fun v hv => funext fun g => by_contra fun h => ?_, ?_⟩
  · exact (show ∀ g : Generator curl (fun _ => false), g.degree ≠ 2 by decide +kernel) g
      ((deg_mem curl _ 2 v).1 hv g h)
  · obtain ⟨g, hg⟩ : ∃ g : Generator curl (fun _ => true), g.degree = 2 := by decide +kernel
    refine ⟨Pi.single g 1, (deg_mem curl _ 2 _).2 fun g' h' => ?_, fun e => ?_⟩
    · rcases eq_or_ne g' g with rfl | hne
      · exact hg
      · exact absurd (Pi.single_eq_of_ne hne 1) h'
    · have h := congrFun e g
      rw [Pi.single_eq_same] at h
      exact one_ne_zero h

/-- Khovanov's Proposition 3: the bimodule of a flat tangle is sweet, projective from the left
and projective from the right. -/
theorem projective_both {n m : ℕ} (D : PD (2 * n) (2 * m)) (s : D.State) :
    Module.Projective (ArcAlgebra m) (resolutionBimodule D s).carrier ∧
      Module.Projective (ArcAlgebra n)ᵐᵒᵖ (resolutionBimodule D s).carrier :=
  ⟨projective_left D s, projective_right D s⟩

/-- A circle added to a flat tangle tensors its bimodule with `A`: two copies with both actions,
the copy of `X` raised by one and that of `1` lowered by one. -/
theorem exists_addEquiv_withCircle {n m : ℕ} (D : PD (2 * n) (2 * m)) (s : D.State) :
    ∃ Φ : (resolutionBimodule D.withCircle (withCircleState D s)).carrier ≃+
        (Bool → (resolutionBimodule D s).carrier),
      (∀ (x : ArcAlgebra m) v t, Φ (x • v) t = x • Φ v t) ∧
      (∀ (y : ArcAlgebra n) v t, Φ (op y • v) t = op y • Φ v t) ∧
      ∀ z v, v ∈ (resolutionBimodule D.withCircle (withCircleState D s)).deg z ↔
        ∀ t : Bool, Φ v t ∈ (resolutionBimodule D s).deg (z - if t = true then 1 else -1) := by
  let E := withCircleGenEquiv D s
  let Φ : (Generator D.withCircle (withCircleState D s) → ℤ) ≃+
      (Bool → Generator D s → ℤ) :=
    { toFun := fun f t g => f (E (g, t))
      invFun := fun F v => F (E.symm v).2 (E.symm v).1
      left_inv := fun f => funext fun v => congrArg f (E.apply_symm_apply v)
      right_inv := fun F => funext fun t => funext fun g =>
        congrArg (fun q => F q.2 q.1) (E.symm_apply_apply (g, t))
      map_add' := fun _ _ => rfl }
  refine ⟨Φ, fun x v t => funext fun w => leftMul_withCircle D s x v t w,
    fun y v t => funext fun w => rightMul_withCircle D s v y t w, fun z v => ?_⟩
  show (∀ g, (v : Generator D.withCircle (withCircleState D s) → ℤ) g ≠ 0 → g.degree = z) ↔
    ∀ t g, (v : Generator D.withCircle (withCircleState D s) → ℤ) (E (g, t)) ≠ 0 →
      g.degree = z - _
  constructor
  · intro h t g hg
    have := h _ hg
    rw [degree_withCircle] at this
    omega
  · intro h g hg
    obtain ⟨⟨g, t⟩, rfl⟩ := E.surjective g
    have := h t g hg
    rw [degree_withCircle]
    omega

/-- For a matching `a` of any number of points the bimodule of its cap is the right module
`e H`, with the same degrees. -/
theorem cap_eq_projective {n : ℕ} (a : Matching n) :
    let u : (resolutionBimodule (capCode a) (capState a)).carrier :=
      (Pi.single (capGenerator a) 1 : Generator (capCode a) (capState a) → ℤ)
    u ∈ (resolutionBimodule (capCode a) (capState a)).deg 0 ∧
      Function.Bijective fun y : {y : ArcAlgebra n // matchingIdempotent a * y = y} =>
        op y.1 • u := by
  refine ⟨fun g hg => ?_, ⟨fun y y' h => Subtype.ext ?_, fun v => ?_⟩⟩
  · rcases eq_or_ne g (capGenerator a) with rfl | hne
    · exact degree_capGenerator a
    · exact absurd (Pi.single_eq_of_ne (M := fun _ : Generator (capCode a) (capState a) => ℤ) hne 1) hg
  · exact (existsUnique_rightMul_capVector a _).unique ⟨y.2, rfl⟩ ⟨y'.2, h.symm⟩
  · obtain ⟨y, ⟨hy, h⟩, -⟩ := existsUnique_rightMul_capVector a v
    exact ⟨⟨y, hy⟩, h⟩

/-- For a matching `b` of any number of points the bimodule of its cup is the left module
`H e`, its degrees lowered by the number of arcs. -/
theorem cup_eq_projective {n : ℕ} (b : Matching n) :
    let u : (resolutionBimodule (cupCode b) (cupState b)).carrier :=
      (Pi.single (cupGenerator b) 1 : Generator (cupCode b) (cupState b) → ℤ)
    u ∈ (resolutionBimodule (cupCode b) (cupState b)).deg (-n) ∧
      Function.Bijective fun y : {y : ArcAlgebra n // y * matchingIdempotent b = y} =>
        y.1 • u := by
  refine ⟨fun g hg => ?_, ⟨fun y y' h => Subtype.ext ?_, fun v => ?_⟩⟩
  · rcases eq_or_ne g (cupGenerator b) with rfl | hne
    · exact degree_cupGenerator b
    · exact absurd (Pi.single_eq_of_ne (M := fun _ : Generator (cupCode b) (cupState b) => ℤ) hne 1) hg
  · exact (existsUnique_leftMul_cupVector b _).unique ⟨y.2, rfl⟩ ⟨y'.2, h.symm⟩
  · obtain ⟨y, ⟨hy, h⟩, -⟩ := existsUnique_leftMul_cupVector b v
    exact ⟨⟨y, hy⟩, h⟩

/-- The matching of four points with two arcs side by side. -/
abbrev sideBySide : Matching 2 :=
  ⟨Sum.elim (fun i => i.elim0) ![Sum.inr 1, Sum.inr 0, Sum.inr 3, Sum.inr 2], by decide⟩

/-- The matching of four points with one arc inside the other. -/
abbrev nested : Matching 2 :=
  ⟨Sum.elim (fun i => i.elim0) ![Sum.inr 3, Sum.inr 2, Sum.inr 1, Sum.inr 0], by decide⟩

/-- Value with two matchings. On the bimodule of the cup of two arcs side by side, whose only
closure by the nested matching is one circle, the element `1` between the nested matching and
the two side by side sends `1` to `1 ⊗ X + X ⊗ 1` on the two circles. -/
theorem left_smul_cup_split :
    let D := cupCode sideBySide
    ∀ x : Generator (vertical 2) (verticalState 2), x.1 = (nested, sideBySide) →
      (∀ C, x.2 C = false) →
    ∀ v : Generator D (cupState sideBySide), v.1.2 = nested → (∀ C, v.2 C = false) →
    ∀ w : Generator D (cupState sideBySide),
      leftCoeff D (cupState sideBySide) x v w =
        if w.1.2 = sideBySide ∧ (Finset.univ.filter fun C => w.2 C = true).card = 1 then 1
        else 0 := by
  decide +kernel

end KhovanovArc.BimoduleSanity
