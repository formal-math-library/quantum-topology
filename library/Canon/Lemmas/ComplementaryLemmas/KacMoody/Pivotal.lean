/-
Spans of diagrams that are their own double duals.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoody.WordDuality

/-!
# Pivotal spans of diagrams

A span `f` of diagrams of Rouquier's 2-category `Ā′` is pivotal modulo some relations when its dual
has `f` for its dual (`ComplementaryLemmas.BarPrime.IsPivotal`). If the relations contain the zigzag
identities of the letters, this says that `f` is its own double mate, `(f^∨)^∨ = f`
(`ComplementaryLemmas.BarPrime.IsPivotal.doubleDual_eqv`,
`ComplementaryLemmas.BarPrime.isPivotal_of_doubleDual`), or that its two mates are equal
(`ComplementaryLemmas.BarPrime.isPivotal_of_mates`). Pivotal spans are closed under sums, composites and
writing words on both sides, and the units and counits of the letters are pivotal. So all diagrams
are pivotal when the generators are (`ComplementaryLemmas.BarPrime.isPivotal_subst`).
-/

universe u v w w'

open PresentedBicategory KacMoody

namespace ComplementaryLemmas.BarPrime

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (BarGen h)))}
  {lam mu : X} {x y z : List (Letter I)}
  {f f' : PreCell k (Letter I) (Gen I X (BarGen h))}

namespace IsPivotal

/-- A pivotal span of diagrams is congruent to its double mate. -/
theorem doubleDual_eqv
    (hZ : ∀ (l : Letter I) (mu : X), Cong k α h R mu [dualLetter l] [dualLetter l]
      (gen k α mu [] (Gen.unitOf h l) [dualLetter l] *
        gen k α mu [dualLetter l] (Gen.counitOf h l) []) 1)
    (hp : IsPivotal k α h R lam x y f) (hf : f ∈ Cells k α h lam x y)
    (hxy : wordAct (act α) x lam = wordAct (act α) y lam) :
    Cong k α h R lam x y (doubleDual h k α lam x y f) f := by
  obtain ⟨g, hg, h1, h2⟩ := hp
  have e1 := h1.dualCell_eqv hZ hg (by rw [hxy, wordAct_dualWord])
  have e2 := (h2.congr_left e1).dualCell_eqv (mu := lam) hZ (by simpa using hf)
    (by rw [dualWord_dualWord])
  rwa [dualWord_dualWord, dualWord_dualWord] at e2

/-- Zero is pivotal. -/
theorem zero : IsPivotal k α h R lam x y 0 :=
  ⟨0, zero_mem _, Eqv.of_eq (by simp), Eqv.of_eq (by simp)⟩

/-- A sum of pivotal spans is pivotal. -/
theorem add (hp : IsPivotal k α h R lam x y f) (hp' : IsPivotal k α h R lam x y f') :
    IsPivotal k α h R lam x y (f + f') := by
  obtain ⟨g, hg, h1, h2⟩ := hp
  obtain ⟨g', hg', h1', h2'⟩ := hp'
  exact ⟨g + g', add_mem hg hg', h1.add h1', h2.add h2'⟩

/-- A multiple of a pivotal span is pivotal. -/
theorem smul (r : k) (hp : IsPivotal k α h R lam x y f) : IsPivotal k α h R lam x y (r • f) := by
  obtain ⟨g, hg, h1, h2⟩ := hp
  exact ⟨r • g, Submodule.smul_mem _ r hg, h1.smul r, h2.smul r⟩

/-- Identities are pivotal. -/
theorem one (lam : X) (x : List (Letter I)) : IsPivotal k α h R lam x x 1 :=
  ⟨1, one_mem_cells _ _, isDual_one lam x, isDual_one _ _⟩

/-- A vertical composite of pivotal spans is pivotal. -/
theorem mul (hp : IsPivotal k α h R lam x y f) (hp' : IsPivotal k α h R lam y z f')
    (hf' : f' ∈ Cells k α h lam y z)
    (hxy : wordAct (act α) x lam = wordAct (act α) y lam)
    (hyz : wordAct (act α) y lam = wordAct (act α) z lam) :
    IsPivotal k α h R lam x z (f * f') := by
  obtain ⟨g, hg, h1, h2⟩ := hp
  obtain ⟨g', hg', h1', h2'⟩ := hp'
  rw [← hxy] at hg' h2'
  refine ⟨g' * g, mul_mem_cells hg' hg, h1.mul h1' hf' hg hxy.symm (hyz.symm.trans hxy.symm),
    h2'.mul h2 hg (mu := lam) (by simpa using hf') ?_ ?_⟩
  · rw [hxy, wordAct_dualWord]
  · rw [wordAct_dualWord]

/-- A pivotal span stays pivotal with words written on both sides. -/
theorem whisk (u v : List (Letter I)) (hp : IsPivotal k α h R (wordAct (act α) v lam) x y f)
    (hf : f ∈ Cells k α h (wordAct (act α) v lam) x y)
    (hxy : wordAct (act α) x (wordAct (act α) v lam) =
      wordAct (act α) y (wordAct (act α) v lam)) :
    IsPivotal k α h R lam (u ++ x ++ v) (u ++ y ++ v) (PresentedBicategory.whisk k u v f) := by
  obtain ⟨g, hg, h1, h2⟩ := hp
  set lam' := wordAct (act α) v lam with hlam'
  set mu := wordAct (act α) x lam' with hmu
  have hmu' : wordAct (act α) (u ++ x ++ v) lam = wordAct (act α) u mu := by
    rw [wordAct_append, wordAct_append]
  have hu : wordAct (act α) (dualWord u) (wordAct (act α) u mu) = mu := wordAct_dualWord α u mu
  have hy : wordAct (act α) (dualWord y) mu = lam' := by rw [hxy, wordAct_dualWord]
  have hx : wordAct (act α) (dualWord x) mu = lam' := wordAct_dualWord α x lam'
  have e1 := (h1.whisk_left u hf hg rfl hxy.symm).whisk_right v
  have m1 := whisk_right_mem_cells (dualWord u) hu hg
  have m2 := whisk_left_mem_cells u hf
  have h2' := h2
  rw [← hu] at h2'
  have e2 := (h2'.whisk_right (dualWord u)).whisk_left (dualWord v) (mu := lam') m1
    (by simpa [dualWord_append] using m2) (by rw [wordAct_append, hu, hy])
    (by rw [wordAct_append, hu, hx])
  refine ⟨PresentedBicategory.whisk k (dualWord v) (dualWord u) g, ?_, ?_, ?_⟩
  · rw [hmu']
    simpa [dualWord_append, whisk_whisk] using whisk_left_mem_cells (dualWord v) m1
  · simpa [whisk_whisk] using e1
  · rw [hmu']
    simpa [dualWord_append, whisk_whisk] using e2

/-- Being pivotal does not see the relations. -/
theorem congr (hp : IsPivotal k α h R lam x y f) (e : Cong k α h R lam x y f' f) :
    IsPivotal k α h R lam x y f' := by
  obtain ⟨g, hg, h1, h2⟩ := hp
  refine ⟨g, hg, h1.congr_left e, h2.congr_right (mu := lam) (wordAct_dualWord α x lam) ?_⟩
  rw [dualWord_dualWord, dualWord_dualWord]
  exact e.symm

end IsPivotal

/-- The counit of the opposite letter is dual to the unit of a letter. -/
theorem isDual_unitOf
    (hZ : ∀ (l : Letter I) (lam : X), Cong k α h R lam [l] [l]
      (gen k α lam [l] (Gen.unitOf h l) [] * gen k α lam [] (Gen.counitOf h l) [l]) 1)
    (l : Letter I) (lam : X) :
    IsDual k α h R lam [] [dualLetter l, l] (gen k α lam [] (Gen.unitOf h l) [])
      (gen k α lam [] (Gen.counitOf h (dualLetter l)) []) := by
  have e := (hZ (dualLetter l) (wordAct (act α) [l] lam)).whisk [] [l] rfl rfl rfl
  have hu := gen_unitOf_mem_cells (k := k) (α := α) h lam [] l []
  have e' := (e.mul_left hu).symm
  simpa [IsDual, unitCell, gen, dualWord, mul_assoc] using e'

/-- The unit of a letter is dual to the counit of the opposite letter. -/
theorem isDual_counitOf
    (hZ : ∀ (l : Letter I) (mu : X), Cong k α h R mu [dualLetter l] [dualLetter l]
      (gen k α mu [] (Gen.unitOf h l) [dualLetter l] *
        gen k α mu [dualLetter l] (Gen.counitOf h l) []) 1)
    (l : Letter I) (lam : X) :
    IsDual k α h R lam [dualLetter l, l] [] (gen k α lam [] (Gen.counitOf h (dualLetter l)) [])
      (gen k α lam [] (Gen.unitOf h l) []) := by
  have e := (hZ (dualLetter l) lam).whisk [dualLetter l] [] rfl rfl rfl
  have hu := gen_unitOf_mem_cells (k := k) (α := α) h lam [] l []
  rw [dualLetter_dualLetter] at e
  have e' := e.mul_left hu
  simpa [IsDual, unitCell, gen, dualWord, mul_assoc] using e'

/-- The unit of a letter is pivotal. -/
theorem isPivotal_unitOf
    (hZ : ∀ (l : Letter I) (lam : X), Cong k α h R lam [l] [l]
      (gen k α lam [l] (Gen.unitOf h l) [] * gen k α lam [] (Gen.counitOf h l) [l]) 1)
    (hZ' : ∀ (l : Letter I) (mu : X), Cong k α h R mu [dualLetter l] [dualLetter l]
      (gen k α mu [] (Gen.unitOf h l) [dualLetter l] *
        gen k α mu [dualLetter l] (Gen.counitOf h l) []) 1)
    (l : Letter I) (lam : X) :
    IsPivotal k α h R lam [] [dualLetter l, l] (gen k α lam [] (Gen.unitOf h l) []) := by
  have e : dualWord [dualLetter l, l] = [dualLetter l, l] := by simp [dualWord]
  refine ⟨gen k α lam [] (Gen.counitOf h (dualLetter l)) [], ?_, isDual_unitOf hZ l lam, ?_⟩
  · rw [e]
    have m := gen_counitOf_mem_cells (k := k) (α := α) h lam [] (dualLetter l) []
    rwa [dualLetter_dualLetter] at m
  · rw [e]
    exact isDual_counitOf hZ' l lam

/-- The counit of a letter is pivotal. -/
theorem isPivotal_counitOf
    (hZ : ∀ (l : Letter I) (lam : X), Cong k α h R lam [l] [l]
      (gen k α lam [l] (Gen.unitOf h l) [] * gen k α lam [] (Gen.counitOf h l) [l]) 1)
    (hZ' : ∀ (l : Letter I) (mu : X), Cong k α h R mu [dualLetter l] [dualLetter l]
      (gen k α mu [] (Gen.unitOf h l) [dualLetter l] *
        gen k α mu [dualLetter l] (Gen.counitOf h l) []) 1)
    (l : Letter I) (lam : X) :
    IsPivotal k α h R lam [l, dualLetter l] [] (gen k α lam [] (Gen.counitOf h l) []) := by
  have e : dualWord [l, dualLetter l] = [l, dualLetter l] := by simp [dualWord]
  have e' : wordAct (act α) [l, dualLetter l] lam = lam := act_act_dualLetter α l lam
  have h1 := isDual_counitOf hZ' (dualLetter l) lam
  have h2 := isDual_unitOf hZ (dualLetter l) lam
  rw [dualLetter_dualLetter] at h1 h2
  refine ⟨gen k α lam [] (Gen.unitOf h (dualLetter l)) [], ?_, h1, ?_⟩
  · rw [e, e']
    have m := gen_unitOf_mem_cells (k := k) (α := α) h lam [] (dualLetter l) []
    rwa [dualLetter_dualLetter] at m
  · rw [e, e']
    exact h2

variable (h k α) in
/-- The left mate of a span `f` of diagrams from `x` to `y`, words from `lam` to `mu`: the span
`(y^∨ η_{x^∨}) ; (y^∨ f x^∨) ; (ε_{y^∨} x^∨)` of diagrams from `y^∨` to `x^∨`. -/
def leftMate (lam mu : X) (x y : List (Letter I))
    (f : PreCell k (Letter I) (Gen I X (BarGen h))) : PreCell k (Letter I) (Gen I X (BarGen h)) :=
  whisk k (dualWord y) [] (unitCell h k α mu (dualWord x)) * whisk k (dualWord y) (dualWord x) f *
    whisk k [] (dualWord x) (counitCell h k α lam (dualWord y))

/-- The left mate of a span of diagrams from `x` to `y` is a span of diagrams from `y^∨` to
`x^∨`. -/
theorem leftMate_mem_cells (hf : f ∈ Cells k α h lam x y) (hx : wordAct (act α) x lam = mu) :
    leftMate k α h lam mu x y f ∈ Cells k α h mu (dualWord y) (dualWord x) := by
  have hx' : wordAct (act α) (dualWord x) mu = lam := by rw [← hx, wordAct_dualWord]
  have m1 := whisk_left_mem_cells (dualWord y)
    (unitCell_mem_cells (k := k) (α := α) h mu (dualWord x))
  have m2 := Hom₂.whisk_mem_cells_of_eq (dualWord y) (dualWord x) hx' rfl rfl hf
  have m3 := whisk_right_mem_cells (dualWord x) hx'
    (counitCell_mem_cells (k := k) (α := α) h lam (dualWord y))
  simp only [dualWord_dualWord, List.append_nil, List.nil_append, List.append_assoc] at m1 m2 m3
  exact mul_mem_cells (mul_mem_cells m1 m2) m3

/-- A span of diagrams is dual to its left mate. -/
theorem isDual_leftMate
    (hZ : ∀ (l : Letter I) (mu : X), Cong k α h R mu [dualLetter l] [dualLetter l]
      (gen k α mu [] (Gen.unitOf h l) [dualLetter l] *
        gen k α mu [dualLetter l] (Gen.counitOf h l) []) 1)
    (hf : f ∈ Cells k α h lam x y) (hx : wordAct (act α) x lam = mu)
    (hy : wordAct (act α) y lam = mu) :
    IsDual k α h R mu (dualWord y) (dualWord x) (leftMate k α h lam mu x y f) f := by
  have hx' : wordAct (act α) (dualWord x) mu = lam := by rw [← hx, wordAct_dualWord]
  have hUx := unitCell_mem_cells (k := k) (α := α) h mu (dualWord x)
  have hUy := unitCell_mem_cells (k := k) (α := α) h mu (dualWord y)
  have hC := counitCell_mem_cells (k := k) (α := α) h lam (dualWord y)
  have h3 := (zigzag_right hZ lam (dualWord y)).whisk [] (dualWord x) hx' rfl rfl
  rw [dualWord_dualWord] at hUx hUy hC h3
  have h1 := Eqv.exch (R := R) hUx rfl hUy
  have h2 := (Eqv.exch (R := R) hf hx hUy).whisk [] (dualWord x) hx' rfl rfl
  rw [hy] at h3
  simp only [List.append_nil, List.nil_append, List.append_assoc, whisk_nil, map_mul, whisk_whisk,
    map_one] at h1 h2 h3
  have m1 := Hom₂.whisk_mem_cells_of_eq y (dualWord x) hx' (List.append_assoc _ _ _) rfl hC
  have m2 := Hom₂.whisk_mem_cells_of_eq (y ++ dualWord y) (dualWord x) hx' rfl rfl hf
  have m3 := whisk_right_mem_cells (dualWord x) hx' hf
  simp only [List.append_nil, List.append_assoc] at m1 m2 m3 hUx
  rw [IsDual, dualWord_dualWord]
  calc Cong k α h R mu [] (y ++ dualWord x)
        (unitCell h k α mu (dualWord y) * whisk k y [] (leftMate k α h lam mu x y f))
        (unitCell h k α mu (dualWord y) *
            whisk k (y ++ dualWord y) [] (unitCell h k α mu (dualWord x)) *
          (whisk k (y ++ dualWord y) (dualWord x) f *
            whisk k y (dualWord x) (counitCell h k α lam (dualWord y)))) := Eqv.of_eq (by
          simp [leftMate, whisk_whisk, mul_assoc])
    Cong k α h R mu [] (y ++ dualWord x) _
        (unitCell h k α mu (dualWord x) *
            whisk k [] (x ++ dualWord x) (unitCell h k α mu (dualWord y)) *
          (whisk k (y ++ dualWord y) (dualWord x) f *
            whisk k y (dualWord x) (counitCell h k α lam (dualWord y)))) :=
      h1.mul_right (mul_mem_cells m2 m1)
    Cong k α h R mu [] (y ++ dualWord x) _
        (unitCell h k α mu (dualWord x) *
            (whisk k [] (x ++ dualWord x) (unitCell h k α mu (dualWord y)) *
              whisk k (y ++ dualWord y) (dualWord x) f) *
          whisk k y (dualWord x) (counitCell h k α lam (dualWord y))) :=
      Eqv.of_eq (by simp [mul_assoc])
    Cong k α h R mu [] (y ++ dualWord x) _
        (unitCell h k α mu (dualWord x) *
            (whisk k [] (dualWord x) f *
              whisk k [] (y ++ dualWord x) (unitCell h k α mu (dualWord y))) *
          whisk k y (dualWord x) (counitCell h k α lam (dualWord y))) :=
      (h2.mul_left hUx).mul_right m1
    Cong k α h R mu [] (y ++ dualWord x) _
        (unitCell h k α mu (dualWord x) * whisk k [] (dualWord x) f *
          (whisk k [] (y ++ dualWord x) (unitCell h k α mu (dualWord y)) *
            whisk k y (dualWord x) (counitCell h k α lam (dualWord y)))) :=
      Eqv.of_eq (by simp [mul_assoc])
    Cong k α h R mu [] (y ++ dualWord x) _
        (unitCell h k α mu (dualWord x) * whisk k [] (dualWord x) f * 1) :=
      h3.mul_left (mul_mem_cells hUx m3)
    Cong k α h R mu [] (y ++ dualWord x) _
        (unitCell h k α mu (dualWord x) * whisk k [] (dualWord x) f) :=
      Eqv.of_eq (mul_one _)

/-- A span of diagrams that is congruent to its double mate is pivotal. -/
theorem isPivotal_of_doubleDual
    (hZ : ∀ (l : Letter I) (lam : X), Cong k α h R lam [l] [l]
      (gen k α lam [l] (Gen.unitOf h l) [] * gen k α lam [] (Gen.counitOf h l) [l]) 1)
    (hf : f ∈ Cells k α h lam x y) (hxy : wordAct (act α) x lam = wordAct (act α) y lam)
    (e : Cong k α h R lam x y (doubleDual h k α lam x y f) f) : IsPivotal k α h R lam x y f := by
  have hg := dualCell_mem_cells h hxy.symm hf
  refine ⟨_, hg, isDual_dualCell hZ hf hxy.symm,
    (isDual_dualCell hZ hg (wordAct_dualWord α x lam)).congr_right (wordAct_dualWord α x lam) ?_⟩
  rw [dualWord_dualWord, dualWord_dualWord]
  exact e

/-- A span of diagrams whose two mates are congruent is pivotal. -/
theorem isPivotal_of_mates
    (hZ : ∀ (l : Letter I) (lam : X), Cong k α h R lam [l] [l]
      (gen k α lam [l] (Gen.unitOf h l) [] * gen k α lam [] (Gen.counitOf h l) [l]) 1)
    (hZ' : ∀ (l : Letter I) (mu : X), Cong k α h R mu [dualLetter l] [dualLetter l]
      (gen k α mu [] (Gen.unitOf h l) [dualLetter l] *
        gen k α mu [dualLetter l] (Gen.counitOf h l) []) 1)
    (hf : f ∈ Cells k α h lam x y) (hx : wordAct (act α) x lam = mu)
    (hy : wordAct (act α) y lam = mu)
    (e : Cong k α h R mu (dualWord y) (dualWord x) (dualCell h k α lam mu x y f)
      (leftMate k α h lam mu x y f)) : IsPivotal k α h R lam x y f := by
  subst hx
  exact ⟨_, dualCell_mem_cells h hy hf, isDual_dualCell hZ hf hy,
    (isDual_leftMate hZ' hf rfl hy).congr_left e⟩

/-- When every generator is replaced by a pivotal span of diagrams, every diagram becomes a
pivotal span of diagrams. -/
theorem isPivotal_subst {G : Type*} {reg : G → X} {dom cod : G → List (Letter I)}
    {θ : G → PreCell k (Letter I) (Gen I X (BarGen h))}
    (hθ : ∀ g, θ g ∈ Cells k α h (reg g) (dom g) (cod g))
    (hp : ∀ g, wordAct (act α) (dom g) (reg g) = wordAct (act α) (cod g) (reg g) →
      IsPivotal k α h R (reg g) (dom g) (cod g) (θ g))
    {m : PreCell k (Letter I) G} (hm : m ∈ cells k (act α) reg dom cod lam x y) :
    IsPivotal k α h R lam x y (subst θ m) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simpa using IsPivotal.one lam x
    | cons l d ih =>
      obtain ⟨h1, h2, h3, h4⟩ := hd
      have m1 := hθ l.2.1
      have p1 := hp l.2.1 h2
      rw [h1] at m1 p1 h2
      rw [List.map_cons, List.prod_cons, map_mul, subst_ι, h3]
      refine (p1.whisk l.1 l.2.2 m1 h2).mul (ih h4) (subst_prod_mem_cells hθ h4) ?_ h4.wordAct_eq
      rw [wordAct_append, wordAct_append, wordAct_append, wordAct_append, h2]
  | zero => simpa using IsPivotal.zero
  | add m m' _ _ ih ih' => simpa using ih.add ih'
  | smul c m _ ih => simpa using ih.smul c

end ComplementaryLemmas.BarPrime
