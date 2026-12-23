/-
The edge relation on labellings and the structure constants of the Khovanov cube.
-/
import Canon.Lemmas.CubeChains.LabelQuiver
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The edge relation on labellings and the Khovanov cube

The relation `CubeChains.Edge` between labellings of points is the support of the matrix of an
edge map of the Khovanov cube (`KhovanovB.CubeCommutes.edgeCoeff` with the structure constants
of `ℤ[x]/(x²)`).  Since the faces of the cube commute and the entries are nonnegative, a path of
two edges around a face with nonzero coefficients has a counterpart on the other side of the
face.  This gives the hypotheses `CubeChains.IsLadybugCube` of the quiver of labellings from
three properties of the cube: every edge merges or splits; on a ladybug face the points `pt a`
and `pt b` lie on the same part of the cut circle after `a` has been changed iff they do after
`b` has been changed; and the two crossings of a ladybug face can be told apart by a colouring
of the crossings.
-/

namespace CubeChains

open KhovanovB.CubeCommutes Function

section Coeff

variable {X A B : Type*} [Fintype X] [DecidableEq A]

/-- A labelling occurs in the image of another one under an edge map iff the coefficient of
the edge map of the Khovanov cube between the two is not zero. -/
theorem edge_iff_edgeCoeff_ne_zero (f : X → A) (g : X → B) (p q : X) (l : A → Bool)
    (l' : B → Bool) :
    Edge f g p q (fun x => l (f x)) (fun x => l' (g x)) ↔
      edgeCoeff f g p q mulCoeff comulCoeff l l' ≠ 0 := by
  have r1 : Resp f (fun x => l (f x)) := fun u v h => by
    show l (f u) = l (f v)
    rw [h]
  have r2 : Resp g (fun x => l' (g x)) := fun u v h => by
    show l' (g u) = l' (g v)
    rw [h]
  unfold edgeCoeff
  by_cases hoff : ∀ z : X, f z ≠ f p → f z ≠ f q → l' (g z) = l (f z)
  · rw [if_pos hoff]
    by_cases he : f p = f q
    · rw [if_pos he]
      constructor
      · rintro ⟨-, -, -, hs, -⟩
        have hs' : (l (f p) = true → l' (g p) = true ∧ l' (g q) = true) ∧
            (l (f p) = false → l' (g p) ≠ l' (g q)) := hs he
        revert hs'
        unfold comulCoeff
        cases l (f p) <;> cases l' (g p) <;> cases l' (g q) <;> simp
      · intro hc
        refine ⟨r1, r2, hoff, fun _ => ?_, fun hne => absurd he hne⟩
        show (l (f p) = true → l' (g p) = true ∧ l' (g q) = true) ∧
            (l (f p) = false → l' (g p) ≠ l' (g q))
        revert hc
        unfold comulCoeff
        cases l (f p) <;> cases l' (g p) <;> cases l' (g q) <;> simp
    · rw [if_neg he]
      constructor
      · rintro ⟨-, -, -, -, hm⟩
        have hm' : ¬ (l (f p) = true ∧ l (f q) = true) ∧ l' (g p) = (l (f p) || l (f q)) :=
          hm he
        revert hm'
        unfold mulCoeff
        cases l (f p) <;> cases l (f q) <;> cases l' (g p) <;> simp
      · intro hc
        refine ⟨r1, r2, hoff, fun h => absurd h he, fun _ => ?_⟩
        show ¬ (l (f p) = true ∧ l (f q) = true) ∧ l' (g p) = (l (f p) || l (f q))
        revert hc
        unfold mulCoeff
        cases l (f p) <;> cases l (f q) <;> cases l' (g p) <;> simp
  · rw [if_neg hoff]
    constructor
    · rintro ⟨-, -, h, -⟩
      exact absurd h hoff
    · intro h
      exact absurd rfl h

/-- The coefficients of the edge maps of the Khovanov cube are nonnegative. -/
theorem edgeCoeff_nonneg (f : X → A) (g : X → B) (p q : X) (l : A → Bool) (l' : B → Bool) :
    0 ≤ edgeCoeff f g p q mulCoeff comulCoeff l l' := by
  unfold edgeCoeff mulCoeff comulCoeff
  split_ifs <;> norm_num

end Coeff

section NCube

variable {n : ℕ} {X : Type*} {Circ : (Fin n → Bool) → Type}

section Entries

variable [Fintype X] [∀ s, DecidableEq (Circ s)]
  (circleOf : ∀ s, X → Circ s) (pt qt : Fin n → X)

/-- The entry of the edge map at a crossing between two labelled smoothings is not zero iff
the second smoothing is the first with the crossing changed and the labellings are related by
the edge. -/
theorem edgeEntry_ne_zero_iff (c : Fin n) (x y : (s : Fin n → Bool) × (Circ s → Bool)) :
    edgeEntry circleOf pt qt mulCoeff comulCoeff c x y ≠ 0 ↔
      x.1 c = false ∧ y.1 = update x.1 c true ∧
        Edge (circleOf x.1) (circleOf y.1) (pt c) (qt c) (fun z => x.2 (circleOf x.1 z))
          (fun z => y.2 (circleOf y.1 z)) := by
  unfold edgeEntry
  by_cases h : x.1 c = false ∧ y.1 = update x.1 c true
  · rw [if_pos h, ← edge_iff_edgeCoeff_ne_zero]
    exact ⟨fun e => ⟨h.1, h.2, e⟩, fun e => e.2.2⟩
  · rw [if_neg h]
    exact ⟨fun e => absurd rfl e, fun e => absurd ⟨e.1, e.2.1⟩ h⟩

/-- The entries of the edge maps are nonnegative. -/
theorem edgeEntry_nonneg (c : Fin n) (x y : (s : Fin n → Bool) × (Circ s → Bool)) :
    0 ≤ edgeEntry circleOf pt qt mulCoeff comulCoeff c x y := by
  unfold edgeEntry
  split_ifs
  · exact edgeCoeff_nonneg _ _ _ _ _ _
  · exact le_rfl

variable [DecidableEq X] [∀ s, Fintype (Circ s)]

/-- A path of two edges with nonzero entries has a counterpart on the other side of the
face. -/
theorem exists_other_path (hsurj : ∀ s, Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (pt c) (qt c))
    {a b : Fin n} (hab : a ≠ b) {x y z : (s : Fin n → Bool) × (Circ s → Bool)}
    (h1 : edgeEntry circleOf pt qt mulCoeff comulCoeff a x y ≠ 0)
    (h2 : edgeEntry circleOf pt qt mulCoeff comulCoeff b y z ≠ 0) :
    ∃ y', edgeEntry circleOf pt qt mulCoeff comulCoeff b x y' ≠ 0 ∧
      edgeEntry circleOf pt qt mulCoeff comulCoeff a y' z ≠ 0 := by
  have comm := sum_edgeEntry_mul_edgeEntry_comm circleOf pt qt hsurj hMS hab x z
  have pos : 0 < ∑ y, edgeEntry circleOf pt qt mulCoeff comulCoeff a x y *
      edgeEntry circleOf pt qt mulCoeff comulCoeff b y z := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun i _ => mul_nonneg (edgeEntry_nonneg circleOf pt qt a x i)
        (edgeEntry_nonneg circleOf pt qt b i z)) (Finset.mem_univ y))
    exact mul_pos (lt_of_le_of_ne (edgeEntry_nonneg circleOf pt qt a x y) (Ne.symm h1))
      (lt_of_le_of_ne (edgeEntry_nonneg circleOf pt qt b y z) (Ne.symm h2))
  rw [comm] at pos
  obtain ⟨y', -, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
  exact ⟨y', left_ne_zero_of_mul hy', right_ne_zero_of_mul hy'⟩

end Entries

variable {circleOf : ∀ s, X → Circ s} {pt qt : Fin n → X}

/-- **The hypotheses of the quiver of labellings.**  In a cube of resolutions with finitely
many points and circles, in which every circle has a point and every edge merges two circles
or cuts one in two, suppose that on every ladybug face the points `pt a` and `pt b` lie on the
same part of the cut circle after `a` has been changed iff they do after `b` has been changed,
and that some colouring of the crossings tells the two crossings of every ladybug face apart.
Then the matching of paths is defined around every face. -/
theorem isLadybugCube_of [Finite X] [∀ s, Finite (Circ s)]
    (hsurj : ∀ s, Surjective (circleOf s))
    (hMS : ∀ s c, s c = false →
      MergeOrSplit (circleOf s) (circleOf (update s c true)) (pt c) (qt c))
    (hU : ∀ s a b, a ≠ b → s a = false → s b = false →
      Ladybug (circleOf s) (circleOf (update s b true)) (pt a) (qt a) →
      (circleOf (update s a true) (pt a) = circleOf (update s a true) (pt b) ↔
        circleOf (update s b true) (pt a) = circleOf (update s b true) (pt b)))
    (hW : ∃ W : Fin n → Bool, ∀ s a b, a ≠ b → s a = false → s b = false →
      Ladybug (circleOf s) (circleOf (update s b true)) (pt a) (qt a) → W a ≠ W b) :
    IsLadybugCube circleOf pt qt := by
  classical
  have := Fintype.ofFinite X
  have := fun s => Fintype.ofFinite (Circ s)
  refine ⟨hsurj, fun s c hc => ?_, fun s a b hab hsa hsb => ?_, ?_⟩
  · exact (mergeOrSplit_comp_iff sigma_mk_injective sigma_mk_injective).2 (hMS s c hc)
  · refine (faceTotal_comp_iff sigma_mk_injective sigma_mk_injective sigma_mk_injective
      sigma_mk_injective).2 ?_
    intro L₀ M L₂ e g
    refine SwapRel.exists (hMS s a hsa) (hMS s b hsb) (hU s a b hab hsa hsb) ?_ e g
    obtain ⟨l₀, rfl⟩ := exists_label hsurj s L₀
      (fun u v huv => e.1 u v (sigma_mk_injective huv))
    obtain ⟨l₁, rfl⟩ := exists_label hsurj (update s a true) M
      (fun u v huv => g.1 u v (sigma_mk_injective huv))
    obtain ⟨l₂, rfl⟩ := exists_label hsurj (update (update s a true) b true) L₂
      (fun u v huv => g.2.1 u v (sigma_mk_injective huv))
    have h1 : edgeEntry circleOf pt qt mulCoeff comulCoeff a ⟨s, l₀⟩ ⟨update s a true, l₁⟩ ≠ 0 :=
      (edgeEntry_ne_zero_iff circleOf pt qt a _ _).2 ⟨hsa, rfl, e⟩
    have h2 : edgeEntry circleOf pt qt mulCoeff comulCoeff b ⟨update s a true, l₁⟩
        ⟨update (update s a true) b true, l₂⟩ ≠ 0 :=
      (edgeEntry_ne_zero_iff circleOf pt qt b _ _).2
        ⟨(update_of_ne hab.symm true s).trans hsb, rfl, g⟩
    obtain ⟨⟨v', l'⟩, k1, k2⟩ := exists_other_path circleOf pt qt hsurj
      (fun s s' c hc hs' => by subst hs'; exact hMS s c hc) hab h1 h2
    rw [edgeEntry_ne_zero_iff] at k1 k2
    obtain ⟨-, hv', k1⟩ := k1
    have hv'' : v' = update s b true := hv'
    subst hv''
    exact ⟨fun x => l' (circleOf _ x), k1, k2.2.2⟩
  · obtain ⟨W, hW⟩ := hW
    exact ⟨W, fun s a b hab hsa hsb lb => hW s a b hab hsa hsb
      ((ladybug_comp_iff sigma_mk_injective sigma_mk_injective).1 lb)⟩

end NCube

end CubeChains
