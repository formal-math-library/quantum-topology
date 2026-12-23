/-
The adjunctions between words and their duals in Rouquier's 2-category `Ā′`.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoody.CellCongruence
import Canon.Lemmas.KacMoody.BarPrime

/-!
# Words and their right adjoints

In Rouquier's 2-category `Ā′` every word `w` in the letters `E_i`, `F_i` has the right adjoint
`w^∨`, the word of the opposite letters in the opposite order, with a unit `η_w`
(`KacMoody.unitCell`) and a counit `ε_w` (`KacMoody.counitCell`) built letter by letter. This file
works with the diagrams of `Ā′` modulo any relations `R` that contain the zigzag identities of the
letters:

* the zigzag identities of the words (`ComplementaryLemmas.BarPrime.zigzag_left`,
  `ComplementaryLemmas.BarPrime.zigzag_right`);
* a span `g` of diagrams from `y^∨` to `x^∨` is dual to a span `f` from `x` to `y`
  (`ComplementaryLemmas.BarPrime.IsDual`) when `η_x ; (x^∨ f) = η_y ; (g y)`. The mate `f^∨` is dual to `f`
  (`ComplementaryLemmas.BarPrime.isDual_dualCell`) and it is the only one
  (`ComplementaryLemmas.BarPrime.IsDual.dualCell_eqv`);
* duals of composites, of sums and of diagrams with words written on both sides.
-/

universe u v w

open PresentedBicategory KacMoody

namespace ComplementaryLemmas.BarPrime

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ}

/-- Writing words on both sides of a one-layer diagram. -/
theorem whisk_gen_eq {Ex : Type*} {lam mu : X} (u v u' v' : List (Letter I)) (g : X → Gen I X Ex)
    (hmu : wordAct (act α) v lam = mu) :
    whisk k u v (gen k α mu u' g v') = gen k α lam (u ++ u') g (v' ++ v) := by
  subst hmu
  rw [gen, gen, whisk_ι, wordAct_append]

variable (k α h) in
/-- The spans of diagrams of `Ā′` from the word `x` to the word `y` over the weight `lam`. -/
abbrev Cells (lam : X) (x y : List (Letter I)) :
    Submodule k (PreCell k (Letter I) (Gen I X (BarGen h))) :=
  cells k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h)) lam x y

variable (k α h) in
/-- Equality modulo the relations `R` of spans of diagrams of `Ā′` from the word `x` to the word `y`
over the weight `lam`. -/
abbrev Cong (R : X → List (Letter I) → List (Letter I) →
      Set (PreCell k (Letter I) (Gen I X (BarGen h)))) (lam : X) (x y : List (Letter I)) :
    PreCell k (Letter I) (Gen I X (BarGen h)) → PreCell k (Letter I) (Gen I X (BarGen h)) → Prop :=
  Eqv k (act α) (Gen.reg (barReg h)) (Gen.dom (barDom h)) (Gen.cod (barCod h)) R lam x y

variable (h k α) in
/-- The unit of a composite word, from the units of its two parts. -/
theorem unitCell_append (lam : X) (u v : List (Letter I)) :
    unitCell h k α lam (u ++ v) = unitCell h k α lam v *
      whisk k (dualWord v) v (unitCell h k α (wordAct (act α) v lam) u) := by
  induction u with
  | nil => simp [unitCell]
  | cons l u ih =>
    rw [List.cons_append, unitCell, unitCell, ih, map_mul, whisk_gen_eq _ _ _ _ _ rfl,
      dualWord_append, mul_assoc]

variable {R : X → List (Letter I) → List (Letter I) →
  Set (PreCell k (Letter I) (Gen I X (BarGen h)))}

/-- The first zigzag identity of a word `w`, from those of its letters: `(w η_w) ; (ε_w w) = 1`. -/
theorem zigzag_left
    (hZ : ∀ (l : Letter I) (lam : X), Cong k α h R lam [l] [l]
      (gen k α lam [l] (Gen.unitOf h l) [] * gen k α lam [] (Gen.counitOf h l) [l]) 1)
    (lam : X) (w : List (Letter I)) :
    Cong k α h R lam w w (whisk k w [] (unitCell h k α lam w) *
      whisk k [] w (counitCell h k α (wordAct (act α) w lam) w)) 1 := by
  induction w with
  | nil => exact Eqv.of_eq (by simp [unitCell, counitCell])
  | cons l w ih =>
    set mu := wordAct (act α) w lam with hmu
    have hU := unitCell_mem_cells (k := k) (α := α) h lam w
    have hC := counitCell_mem_cells (k := k) (α := α) h mu w
    have hu : gen k α lam [] (Gen.unitOf h l) w ∈ Cells k α h lam w (dualLetter l :: l :: w) :=
      gen_unitOf_mem_cells h lam [] l w
    have hc : gen k α lam [] (Gen.counitOf h l) (l :: w) ∈
        Cells k α h lam (l :: dualLetter l :: l :: w) (l :: w) :=
      gen_counitOf_mem_cells h lam [] l (l :: w)
    have hex := ((Eqv.exch (R := R) hu rfl hC).symm).whisk [l] [] rfl rfl rfl
    simp only [List.append_nil, List.cons_append, List.nil_append] at hex
    have hA := whisk_left_mem_cells (l :: w) hU
    have hD : gen k α lam [l] (Gen.unitOf h l) w * gen k α lam [] (Gen.counitOf h l) (l :: w) ∈
        Cells k α h lam (l :: w) (l :: w) :=
      mul_mem_cells (gen_unitOf_mem_cells h lam [l] l w) hc
    have e1 : whisk k (l :: w) [] (unitCell h k α lam (l :: w)) *
          whisk k [] (l :: w) (counitCell h k α (wordAct (act α) (l :: w) lam) (l :: w)) =
        whisk k (l :: w) [] (unitCell h k α lam w) *
          (whisk k [l] [] (whisk k (w ++ dualWord w) [] (gen k α lam [] (Gen.unitOf h l) w) *
              whisk k [] (dualLetter l :: l :: w) (counitCell h k α mu w))) *
            gen k α lam [] (Gen.counitOf h l) (l :: w) := by
      simp [unitCell, counitCell, gen, whisk_whisk, mul_assoc, hmu]
    have e2 : whisk k (l :: w) [] (unitCell h k α lam w) *
          whisk k [l] [] (whisk k [] w (counitCell h k α mu w) *
            whisk k [] [] (gen k α lam [] (Gen.unitOf h l) w)) *
          gen k α lam [] (Gen.counitOf h l) (l :: w) =
        whisk k [l] [] (whisk k w [] (unitCell h k α lam w) *
          whisk k [] w (counitCell h k α mu w)) *
          (gen k α lam [l] (Gen.unitOf h l) w * gen k α lam [] (Gen.counitOf h l) (l :: w)) := by
      simp [gen, whisk_whisk, mul_assoc]
    have e3 : whisk k [l] [] 1 *
          (gen k α lam [l] (Gen.unitOf h l) w * gen k α lam [] (Gen.counitOf h l) (l :: w)) =
        whisk k [] w (gen k α mu [l] (Gen.unitOf h l) [] *
          gen k α mu [] (Gen.counitOf h l) [l]) := by
      simp [gen, hmu]
    rw [e1]
    refine ((hex.mul_left (by simpa using hA)).mul_right hc).trans ?_
    rw [e2]
    refine ((ih.whisk [l] [] rfl (by simp) (by simp)).mul_right hD).trans ?_
    rw [e3, ← map_one (whisk k [] w)]
    exact (hZ l mu).whisk [] w rfl rfl rfl

/-- The second zigzag identity of a word `w`, from those of its letters:
`(η_w w^∨) ; (w^∨ ε_w) = 1`. -/
theorem zigzag_right
    (hZ : ∀ (l : Letter I) (mu : X), Cong k α h R mu [dualLetter l] [dualLetter l]
      (gen k α mu [] (Gen.unitOf h l) [dualLetter l] *
        gen k α mu [dualLetter l] (Gen.counitOf h l) []) 1)
    (mu : X) (w : List (Letter I)) :
    Cong k α h R mu (dualWord w) (dualWord w)
      (whisk k [] (dualWord w) (unitCell h k α (wordAct (act α) (dualWord w) mu) w) *
        whisk k (dualWord w) [] (counitCell h k α mu w)) 1 := by
  induction w generalizing mu with
  | nil => exact Eqv.of_eq (by simp [unitCell, counitCell])
  | cons l w ih =>
    set mu' := act α (dualLetter l) mu with hmu'
    set lam := wordAct (act α) (dualWord w) mu' with hlam
    have hb : wordAct (act α) w lam = mu' := by rw [hlam, wordAct_wordAct_dualWord]
    have hb' : wordAct (act α) (dualWord (l :: w)) mu = lam := by
      rw [dualWord_cons, wordAct_append]
      rfl
    have hU := unitCell_mem_cells (k := k) (α := α) h lam w
    have hC := counitCell_mem_cells (k := k) (α := α) h mu' w
    have hC' : whisk k [] [dualLetter l] (counitCell h k α mu' w) ∈
        Cells k α h mu (w ++ dualWord w ++ [dualLetter l]) [dualLetter l] := by
      have e := whisk_right_mem_cells (a := mu) [dualLetter l] rfl hC
      rwa [List.nil_append] at e
    have hu : gen k α mu' [] (Gen.unitOf h l) [] ∈ Cells k α h mu' [] [dualLetter l, l] :=
      gen_unitOf_mem_cells h mu' [] l []
    have hc := gen_counitOf_mem_cells (k := k) (α := α) h mu (dualWord w ++ [dualLetter l]) l []
    have hx : wordAct (act α) (w ++ dualWord w ++ [dualLetter l]) mu = mu' := by
      rw [wordAct_append, wordAct_append]
      exact hb
    have hex := (Eqv.exch (R := R) hC' hx hu).whisk (dualWord w) [] rfl rfl rfl
    have hA := whisk_right_mem_cells (a := mu) (dualWord w ++ [dualLetter l])
      (by rw [wordAct_append]; rfl) hU
    have hD : gen k α mu (dualWord w) (Gen.unitOf h l) [dualLetter l] *
          gen k α mu (dualWord w ++ [dualLetter l]) (Gen.counitOf h l) [] ∈
        Cells k α h mu (dualWord w ++ [dualLetter l]) (dualWord w ++ [dualLetter l]) := by
      refine mul_mem_cells (gen_unitOf_mem_cells h mu (dualWord w) l [dualLetter l]) ?_
      simpa using hc
    have e1 : whisk k [] (dualWord (l :: w))
            (unitCell h k α (wordAct (act α) (dualWord (l :: w)) mu) (l :: w)) *
          whisk k (dualWord (l :: w)) [] (counitCell h k α mu (l :: w)) =
        whisk k [] (dualWord w ++ [dualLetter l]) (unitCell h k α lam w) *
          (whisk k (dualWord w) [] (whisk k [] (w ++ dualWord w ++ [dualLetter l])
              (gen k α mu' [] (Gen.unitOf h l) []) *
            whisk k [dualLetter l, l] [] (whisk k [] [dualLetter l] (counitCell h k α mu' w)))) *
          gen k α mu (dualWord w ++ [dualLetter l]) (Gen.counitOf h l) [] := by
      rw [hb']
      simp [unitCell, counitCell, gen, whisk_whisk, mul_assoc, hb, dualWord_cons, ← hmu']
    have e2 : whisk k [] (dualWord w ++ [dualLetter l]) (unitCell h k α lam w) *
          (whisk k (dualWord w) [] (whisk k [] [] (whisk k [] [dualLetter l]
              (counitCell h k α mu' w)) *
            whisk k [] [dualLetter l] (gen k α mu' [] (Gen.unitOf h l) []))) *
          gen k α mu (dualWord w ++ [dualLetter l]) (Gen.counitOf h l) [] =
        whisk k [] [dualLetter l] (whisk k [] (dualWord w) (unitCell h k α lam w) *
          whisk k (dualWord w) [] (counitCell h k α mu' w)) *
        (gen k α mu (dualWord w) (Gen.unitOf h l) [dualLetter l] *
          gen k α mu (dualWord w ++ [dualLetter l]) (Gen.counitOf h l) []) := by
      simp [gen, whisk_whisk, mul_assoc, ← hmu']
    have e3 : whisk k [] [dualLetter l] 1 *
        (gen k α mu (dualWord w) (Gen.unitOf h l) [dualLetter l] *
          gen k α mu (dualWord w ++ [dualLetter l]) (Gen.counitOf h l) []) =
        whisk k (dualWord w) [] (gen k α mu [] (Gen.unitOf h l) [dualLetter l] *
          gen k α mu [dualLetter l] (Gen.counitOf h l) []) := by
      simp [gen]
    rw [e1, dualWord_cons]
    refine ((hex.mul_left (by simpa using hA)).mul_right (by simpa using hc)).trans ?_
    rw [e2]
    refine (((ih mu').whisk [] [dualLetter l] rfl rfl rfl).mul_right hD).trans ?_
    rw [e3, ← map_one (whisk k (dualWord w) [])]
    exact (hZ l mu).whisk (dualWord w) [] rfl (by simp) (by simp)

variable (h k α R) in
/-- `g` from `y^∨` to `x^∨` is dual to `f` from `x` to `y`, two words from `lam` to the same weight:
`η_x ; (x^∨ f) = η_y ; (g y)` modulo the relations. -/
def IsDual (lam : X) (x y : List (Letter I)) (f g : PreCell k (Letter I) (Gen I X (BarGen h))) :
    Prop :=
  Cong k α h R lam [] (dualWord x ++ y) (unitCell h k α lam x * whisk k (dualWord x) [] f)
    (unitCell h k α lam y * whisk k [] y g)

variable {lam mu : X} {x y z : List (Letter I)}
  {f f' g g' : PreCell k (Letter I) (Gen I X (BarGen h))}

/-- The mate of `f` is dual to `f`. -/
theorem isDual_dualCell
    (hZ : ∀ (l : Letter I) (lam : X), Cong k α h R lam [l] [l]
      (gen k α lam [l] (Gen.unitOf h l) [] * gen k α lam [] (Gen.counitOf h l) [l]) 1)
    (hf : f ∈ Cells k α h lam x y) (hy : wordAct (act α) y lam = mu) :
    IsDual k α h R lam x y f (dualCell h k α lam mu x y f) := by
  have hUx := unitCell_mem_cells (k := k) (α := α) h lam x
  have hUy := unitCell_mem_cells (k := k) (α := α) h lam y
  have hC := counitCell_mem_cells (k := k) (α := α) h mu y
  have hy' : wordAct (act α) (dualWord y ++ y) lam = lam := by
    rw [wordAct_append, wordAct_dualWord]
  have h1 := (Eqv.exch (R := R) hUy rfl hUx).symm
  have h2 := ((Eqv.exch (R := R) hUy rfl hf).symm).whisk (dualWord x) [] rfl rfl rfl
  have h3 := (zigzag_left hZ lam y).whisk (dualWord x) [] rfl rfl rfl
  rw [hy] at h3
  simp only [List.append_nil, List.append_assoc, whisk_nil, map_mul, whisk_whisk, map_one]
    at h1 h2 h3
  have m1 := Hom₂.whisk_mem_cells_of_eq (dualWord x) y hy (List.append_assoc _ _ _) rfl hC
  have m2 := Hom₂.whisk_mem_cells_of_eq (dualWord x) (dualWord y ++ y) hy' rfl rfl hf
  have m3 := whisk_left_mem_cells (dualWord x) hf
  simp only [List.append_nil, List.append_assoc] at m1 m2 m3 hUx
  refine Eqv.symm ?_
  calc Cong k α h R lam [] (dualWord x ++ y)
        (unitCell h k α lam y * whisk k [] y (dualCell h k α lam mu x y f))
        (unitCell h k α lam y * whisk k [] (dualWord y ++ y) (unitCell h k α lam x) *
          (whisk k (dualWord x) (dualWord y ++ y) f *
            whisk k (dualWord x) y (counitCell h k α mu y))) := Eqv.of_eq (by
          simp [dualCell, whisk_whisk, mul_assoc])
    Cong k α h R lam [] (dualWord x ++ y) _
        (unitCell h k α lam x * whisk k (dualWord x ++ x) [] (unitCell h k α lam y) *
          (whisk k (dualWord x) (dualWord y ++ y) f *
            whisk k (dualWord x) y (counitCell h k α mu y))) :=
      h1.mul_right (mul_mem_cells m2 m1)
    Cong k α h R lam [] (dualWord x ++ y) _
        (unitCell h k α lam x * (whisk k (dualWord x ++ x) [] (unitCell h k α lam y) *
          whisk k (dualWord x) (dualWord y ++ y) f) *
            whisk k (dualWord x) y (counitCell h k α mu y)) := Eqv.of_eq (by simp [mul_assoc])
    Cong k α h R lam [] (dualWord x ++ y) _
        (unitCell h k α lam x * (whisk k (dualWord x) [] f *
          whisk k (dualWord x ++ y) [] (unitCell h k α lam y)) *
            whisk k (dualWord x) y (counitCell h k α mu y)) := (h2.mul_left hUx).mul_right m1
    Cong k α h R lam [] (dualWord x ++ y) _
        (unitCell h k α lam x * whisk k (dualWord x) [] f *
          (whisk k (dualWord x ++ y) [] (unitCell h k α lam y) *
            whisk k (dualWord x) y (counitCell h k α mu y))) := Eqv.of_eq (by simp [mul_assoc])
    Cong k α h R lam [] (dualWord x ++ y) _
        (unitCell h k α lam x * whisk k (dualWord x) [] f * 1) :=
      h3.mul_left (mul_mem_cells hUx m3)
    Cong k α h R lam [] (dualWord x ++ y) _ (unitCell h k α lam x * whisk k (dualWord x) [] f) :=
      Eqv.of_eq (mul_one _)

/-- A span dual to `f` is congruent to the mate of `f`. -/
theorem IsDual.dualCell_eqv
    (hZ : ∀ (l : Letter I) (mu : X), Cong k α h R mu [dualLetter l] [dualLetter l]
      (gen k α mu [] (Gen.unitOf h l) [dualLetter l] *
        gen k α mu [dualLetter l] (Gen.counitOf h l) []) 1)
    (hfg : IsDual k α h R lam x y f g) (hg : g ∈ Cells k α h mu (dualWord y) (dualWord x))
    (hy : wordAct (act α) (dualWord y) mu = lam) :
    Cong k α h R mu (dualWord y) (dualWord x) (dualCell h k α lam mu x y f) g := by
  have hUy := unitCell_mem_cells (k := k) (α := α) h lam y
  have hC := counitCell_mem_cells (k := k) (α := α) h mu y
  have hy' : wordAct (act α) (y ++ dualWord y) mu = mu := by
    rw [wordAct_append, wordAct_wordAct_dualWord]
  have h1 := hfg.whisk [] (dualWord y) hy rfl rfl
  have h2 := Eqv.exch (R := R) hC hy' hg
  have h3 := zigzag_right hZ mu y
  rw [hy] at h3
  simp only [List.append_nil, List.nil_append, List.append_assoc, whisk_nil, map_mul, whisk_whisk]
    at h1 h2 h3
  have m1 := whisk_left_mem_cells (dualWord x) hC
  have m2 := whisk_right_mem_cells (dualWord y) hy hUy
  simp only [List.append_nil, List.nil_append, List.append_assoc] at m1 m2
  calc Cong k α h R mu (dualWord y) (dualWord x) (dualCell h k α lam mu x y f)
        (whisk k [] (dualWord y) (unitCell h k α lam x) * whisk k (dualWord x) (dualWord y) f *
          whisk k (dualWord x) [] (counitCell h k α mu y)) := Eqv.refl _
    Cong k α h R mu (dualWord y) (dualWord x) _
        (whisk k [] (dualWord y) (unitCell h k α lam y) * whisk k [] (y ++ dualWord y) g *
          whisk k (dualWord x) [] (counitCell h k α mu y)) := h1.mul_right m1
    Cong k α h R mu (dualWord y) (dualWord x) _
        (whisk k [] (dualWord y) (unitCell h k α lam y) * (whisk k [] (y ++ dualWord y) g *
          whisk k (dualWord x) [] (counitCell h k α mu y))) := Eqv.of_eq (mul_assoc _ _ _)
    Cong k α h R mu (dualWord y) (dualWord x) _
        (whisk k [] (dualWord y) (unitCell h k α lam y) *
          (whisk k (dualWord y) [] (counitCell h k α mu y) * g)) := h2.mul_left m2
    Cong k α h R mu (dualWord y) (dualWord x) _
        (whisk k [] (dualWord y) (unitCell h k α lam y) *
          whisk k (dualWord y) [] (counitCell h k α mu y) * g) := Eqv.of_eq (mul_assoc _ _ _).symm
    Cong k α h R mu (dualWord y) (dualWord x) _ (1 * g) := h3.mul_right hg
    Cong k α h R mu (dualWord y) (dualWord x) _ g := Eqv.of_eq (one_mul _)

/-- The dual of a vertical composite is the composite of the duals in the opposite order. -/
theorem IsDual.mul (hfg : IsDual k α h R lam x y f g) (hfg' : IsDual k α h R lam y z f' g')
    (hf' : f' ∈ Cells k α h lam y z) (hg : g ∈ Cells k α h mu (dualWord y) (dualWord x))
    (hy : wordAct (act α) y lam = mu) (hz : wordAct (act α) z lam = mu) :
    IsDual k α h R lam x z (f * f') (g' * g) := by
  have hUy := unitCell_mem_cells (k := k) (α := α) h lam y
  have m1 := whisk_left_mem_cells (dualWord x) hf'
  have m2 := whisk_right_mem_cells z hz hg
  calc Cong k α h R lam [] (dualWord x ++ z)
        (unitCell h k α lam x * whisk k (dualWord x) [] (f * f'))
        (unitCell h k α lam x * whisk k (dualWord x) [] f * whisk k (dualWord x) [] f') :=
      Eqv.of_eq (by rw [map_mul, mul_assoc])
    Cong k α h R lam [] (dualWord x ++ z) _
        (unitCell h k α lam y * whisk k [] y g * whisk k (dualWord x) [] f') := hfg.mul_right m1
    Cong k α h R lam [] (dualWord x ++ z) _
        (unitCell h k α lam y * (whisk k [] y g * whisk k (dualWord x) [] f')) :=
      Eqv.of_eq (mul_assoc _ _ _)
    Cong k α h R lam [] (dualWord x ++ z) _
        (unitCell h k α lam y * (whisk k (dualWord y) [] f' * whisk k [] z g)) :=
      (Eqv.exch hf' hy hg).mul_left hUy
    Cong k α h R lam [] (dualWord x ++ z) _
        (unitCell h k α lam y * whisk k (dualWord y) [] f' * whisk k [] z g) :=
      Eqv.of_eq (mul_assoc _ _ _).symm
    Cong k α h R lam [] (dualWord x ++ z) _
        (unitCell h k α lam z * whisk k [] z g' * whisk k [] z g) :=
      hfg'.mul_right m2
    Cong k α h R lam [] (dualWord x ++ z) _ (unitCell h k α lam z * whisk k [] z (g' * g)) :=
      Eqv.of_eq (by rw [map_mul, mul_assoc])

/-- The dual of a span with a word written on its left. -/
theorem IsDual.whisk_left (u : List (Letter I)) (hfg : IsDual k α h R lam x y f g)
    (hf : f ∈ Cells k α h lam x y) (hg : g ∈ Cells k α h mu (dualWord y) (dualWord x))
    (hx : wordAct (act α) x lam = mu) (hy : wordAct (act α) y lam = mu) :
    IsDual k α h R lam (u ++ x) (u ++ y) (whisk k u [] f) (whisk k [] (dualWord u) g) := by
  have hUx := unitCell_mem_cells (k := k) (α := α) h lam x
  have hUy := unitCell_mem_cells (k := k) (α := α) h lam y
  have hUu := unitCell_mem_cells (k := k) (α := α) h mu u
  have h1 := (Eqv.exch (R := R) hf hx hUu).whisk (dualWord x) [] rfl rfl rfl
  have h2 := (Eqv.exch (R := R) hUu rfl hg).whisk [] y hy rfl rfl
  have m1 := Hom₂.whisk_mem_cells_of_eq (dualWord x) y hy rfl rfl hUu
  simp only [List.append_nil, List.nil_append, List.append_assoc, whisk_nil, map_mul, whisk_whisk]
    at h1 h2 m1 hUx hUy
  have e : Cong k α h R lam [] (dualWord x ++ (dualWord u ++ (u ++ y)))
      (unitCell h k α lam (u ++ x) * whisk k (dualWord x ++ (dualWord u ++ u)) [] f)
      (unitCell h k α lam (u ++ y) * whisk k [] (dualWord u ++ (u ++ y)) g) := by
    calc Cong k α h R lam [] (dualWord x ++ (dualWord u ++ (u ++ y)))
          (unitCell h k α lam (u ++ x) * whisk k (dualWord x ++ (dualWord u ++ u)) [] f)
          (unitCell h k α lam x * (whisk k (dualWord x) x (unitCell h k α mu u) *
            whisk k (dualWord x ++ (dualWord u ++ u)) [] f)) :=
        Eqv.of_eq (by rw [unitCell_append, hx, mul_assoc])
      Cong k α h R lam [] (dualWord x ++ (dualWord u ++ (u ++ y))) _
          (unitCell h k α lam x * (whisk k (dualWord x) [] f *
            whisk k (dualWord x) y (unitCell h k α mu u))) := h1.mul_left hUx
      Cong k α h R lam [] (dualWord x ++ (dualWord u ++ (u ++ y))) _
          (unitCell h k α lam x * whisk k (dualWord x) [] f *
            whisk k (dualWord x) y (unitCell h k α mu u)) := Eqv.of_eq (mul_assoc _ _ _).symm
      Cong k α h R lam [] (dualWord x ++ (dualWord u ++ (u ++ y))) _
          (unitCell h k α lam y * whisk k [] y g *
            whisk k (dualWord x) y (unitCell h k α mu u)) := hfg.mul_right m1
      Cong k α h R lam [] (dualWord x ++ (dualWord u ++ (u ++ y))) _
          (unitCell h k α lam y * (whisk k [] y g *
            whisk k (dualWord x) y (unitCell h k α mu u))) := Eqv.of_eq (mul_assoc _ _ _)
      Cong k α h R lam [] (dualWord x ++ (dualWord u ++ (u ++ y))) _
          (unitCell h k α lam y * (whisk k (dualWord y) y (unitCell h k α mu u) *
            whisk k [] (dualWord u ++ (u ++ y)) g)) := h2.mul_left hUy
      Cong k α h R lam [] (dualWord x ++ (dualWord u ++ (u ++ y))) _
          (unitCell h k α lam (u ++ y) * whisk k [] (dualWord u ++ (u ++ y)) g) :=
        Eqv.of_eq (by rw [unitCell_append, hy, mul_assoc])
  simpa only [IsDual, dualWord_append, whisk_whisk, List.append_assoc, List.nil_append,
    List.append_nil] using e

/-- The dual of a span with a word written on its right. -/
theorem IsDual.whisk_right (v : List (Letter I))
    (hfg : IsDual k α h R (wordAct (act α) v lam) x y f g) :
    IsDual k α h R lam (x ++ v) (y ++ v) (whisk k [] v f) (whisk k (dualWord v) [] g) := by
  have hUv := unitCell_mem_cells (k := k) (α := α) h lam v
  have h1 := hfg.whisk (dualWord v) v rfl rfl rfl
  simp only [List.append_nil, map_mul, whisk_whisk] at h1
  have h2 := h1.mul_left hUv
  simpa only [IsDual, dualWord_append, unitCell_append, whisk_whisk, List.append_assoc,
    List.nil_append, List.append_nil, mul_assoc] using h2

/-- The dual of a sum. -/
theorem IsDual.add (hfg : IsDual k α h R lam x y f g) (hfg' : IsDual k α h R lam x y f' g') :
    IsDual k α h R lam x y (f + f') (g + g') := by
  have e := Eqv.add hfg hfg'
  rwa [← mul_add, ← mul_add, ← map_add, ← map_add] at e

/-- The dual of a multiple. -/
theorem IsDual.smul (r : k) (hfg : IsDual k α h R lam x y f g) :
    IsDual k α h R lam x y (r • f) (r • g) := by
  have e := Eqv.smul r hfg
  rwa [← mul_smul_comm, ← mul_smul_comm, ← map_smul, ← map_smul] at e

/-- The identity of a word is dual to the identity of the dual word. -/
theorem isDual_one (lam : X) (x : List (Letter I)) : IsDual k α h R lam x x 1 1 :=
  Eqv.of_eq (by rw [map_one, map_one])

/-- Duality does not see the relations in its first argument. -/
theorem IsDual.congr_left (hfg : IsDual k α h R lam x y f g) (e : Cong k α h R lam x y f' f) :
    IsDual k α h R lam x y f' g := by
  have e' := (e.whisk (dualWord x) [] rfl rfl rfl).mul_left (x := [])
    (l := unitCell h k α lam x) (by simpa using unitCell_mem_cells (k := k) (α := α) h lam x)
  rw [List.append_nil] at e'
  exact e'.trans hfg

/-- Duality does not see the relations in its second argument. -/
theorem IsDual.congr_right (hfg : IsDual k α h R lam x y f g)
    (hy : wordAct (act α) y lam = mu) (e : Cong k α h R mu (dualWord y) (dualWord x) g g') :
    IsDual k α h R lam x y f g' := by
  have e' := (e.whisk [] y hy rfl rfl).mul_left (x := [])
    (l := unitCell h k α lam y) (unitCell_mem_cells (k := k) (α := α) h lam y)
  exact hfg.trans e'

variable (h k α R) in
/-- A span `f` of diagrams between two words is pivotal when its dual has `f` for its dual. -/
def IsPivotal (lam : X) (x y : List (Letter I)) (f : PreCell k (Letter I) (Gen I X (BarGen h))) :
    Prop :=
  ∃ g ∈ Cells k α h (wordAct (act α) x lam) (dualWord y) (dualWord x), IsDual k α h R lam x y f g ∧
    IsDual k α h R (wordAct (act α) x lam) (dualWord y) (dualWord x) g f

end ComplementaryLemmas.BarPrime
