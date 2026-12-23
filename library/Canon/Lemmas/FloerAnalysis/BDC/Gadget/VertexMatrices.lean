/-
The matrices of the strips of a code on the generators of a code without some crossings.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.ArcsDelete
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.CubeMatrix
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Mirror

/-!
# Changes of basis and deleted crossings

A generator of a code without some crossings is a generator of the code.  A strip of the smaller
code with the crossings of a strip of the code has the same change of basis on these generators.
A family of strips of a mirror has the transposed changes of basis, so the transposed cube.

## Main results

* `FloerAnalysis.Gadget.changeBasisAll_submatrix`: the change of basis on kept generators.
* `FloerAnalysis.Gadget.cubeMatrix_eq_transpose`: the cube of a mirror.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ}

section Submatrix

variable {X Y R : Type*} [Fintype X] [Fintype Y] [NonUnitalNonAssocSemiring R] {f : X → Y}
  (hf : Injective f)

include hf

/-- Restricting a product whose left factor keeps the range. -/
theorem submatrix_mul_of_left (A B : Matrix Y Y R)
    (hA : ∀ x z, A (f x) z ≠ 0 → z ∈ Set.range f) :
    (A * B).submatrix f f = A.submatrix f f * B.submatrix f f := by
  ext x y
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective f hf _ _ (fun z hz => ?_) fun _ => rfl).symm
  by_contra hne
  exact hz (hA x z (left_ne_zero_of_mul hne))

/-- Restricting a product whose right factor keeps the range. -/
theorem submatrix_mul_of_right (A B : Matrix Y Y R)
    (hB : ∀ z y, B z (f y) ≠ 0 → z ∈ Set.range f) :
    (A * B).submatrix f f = A.submatrix f f * B.submatrix f f := by
  ext x y
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective f hf _ _ (fun z hz => ?_) fun _ => rfl).symm
  by_contra hne
  exact hz (hB z y (right_ne_zero_of_mul hne))

end Submatrix

variable {m₁ : ℕ} {e : Fin m₁ → Fin m} (he : Injective e)

/-- A generator at kept crossings, in the whole code. -/
def liftGen (x : Gen fun p : Fin m₁ × Bool => circ (e p.1, p.2)) : Gen circ :=
  ⟨x.1.image e, (isGenerator_image_iff he x.1).2 x.2⟩

theorem liftGen_injective : Injective (liftGen (circ := circ) he) := fun _ _ h =>
  Subtype.ext (image_injective he (congrArg Subtype.val h))

/-- The generators at kept crossings. -/
theorem mem_range_liftGen {x : Gen circ} :
    x ∈ Set.range (liftGen he) ↔ (x.1 : Set (Fin m)) ⊆ Set.range e := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [liftGen, coe_image]
    exact Set.image_subset_range _ _
  · intro hx
    obtain ⟨y, hy⟩ := exists_image_eq hx
    exact ⟨⟨y, (isGenerator_image_iff he y).1 (hy ▸ x.2)⟩, Subtype.ext hy⟩

variable {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {hc₁ : IsDartCode edge₁ fun p => circ (e p.1, p.2)} {P₁ : Finset (Fin m₁ × ZMod 4)}

section Strip

variable {o : Fin m × ZMod 4} {o₁ : Fin m₁ × ZMod 4} {L k N : ℕ}
  (h : IsStrip hc o P L k N) (h₁ : IsStrip hc₁ o₁ P₁ L k N)
  (hpt : ∀ n, e (pt hc₁ o₁ n) = pt hc o n)

include hpt

/-- The point of a generator at kept crossings. -/
theorem point_liftGen (x : Gen fun p : Fin m₁ × Bool => circ (e p.1, p.2)) :
    point h (liftGen he x) = point h₁ x := by
  refine (isAt_point h _).unique ⟨(isAt_point h₁ x).1, fun i hi => ?_⟩
  rw [← (isAt_point h₁ x).2 i hi, ← hpt]
  exact he.mem_finset_image

theorem inFirstArc_liftGen (x : Gen fun p : Fin m₁ × Bool => circ (e p.1, p.2)) :
    InFirstArc h (liftGen he x) ↔ InFirstArc h₁ x := by
  rw [InFirstArc, InFirstArc, point_liftGen he h h₁ hpt]

/-- **The change of basis on the generators at kept crossings.** -/
theorem changeBasis_submatrix :
    (changeBasis h).submatrix (liftGen he) (liftGen he) = changeBasis h₁ := by
  classical
  have hmove : ∀ (x : Finset (Fin m₁)) (a b : ℕ),
      (move hc₁ o₁ x a b).image e = move hc o (x.image e) a b := fun x a b => by
    rw [move, move, image_insert, image_erase he, hpt, hpt]
  ext x y
  simp only [changeBasis, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply,
    (liftGen_injective he).eq_iff, crossMatrix, point_liftGen he h h₁ hpt]
  congr 1
  refine if_congr (and_congr_right fun _ => ?_) rfl rfl
  show y.1.image e = move hc o (x.1.image e) _ _ ↔ _
  rw [← hmove, (image_injective he).eq_iff]

end Strip

variable {ι ι₁ : Type*} {o : ι → Fin m × ZMod 4} {L k N : ι → ℕ}
  (h : ∀ j, IsStrip hc (o j) P (L j) (k j) (N j))
  (hdist : Injective fun j => circ ((o j).1, false))

/-- The generators at the crossings outside the first arcs of some strips have their points
outside these arcs. -/
theorem mem_range_liftGen_iff {T : Finset ι} (hr : Set.range e = outsideArcs hc o k T)
    {x : Gen circ} : x ∈ Set.range (liftGen he) ↔ ∀ j ∈ T, ¬ InFirstArc (h j) x := by
  rw [mem_range_liftGen, hr]
  constructor
  · intro hsub j hj hfst
    have hx := isAt_point (h j) x
    exact hsub ((hx.2 _ hx.1).2 rfl) j hj _ hfst.1 hfst.2 rfl
  · intro hout p hp j hj i h1 h2 e
    have := (h j).lt_right
    have hi : i = point (h j) x :=
      ((isAt_point (h j) x).2 i (by omega)).1 (e ▸ hp)
    exact hout j hj ⟨hi ▸ h1, hi ▸ h2⟩

include hdist in
/-- Changes of basis at other strips keep the generators at kept crossings. -/
theorem mem_range_of_changeBasisAll_ne_zero {T s : Finset ι}
    (hr : Set.range e = outsideArcs hc o k T) (hs : ∀ j ∈ T, j ∉ s) {x z : Gen circ}
    (hne : changeBasisAll h hdist s x z ≠ 0) :
    x ∈ Set.range (liftGen he) ↔ z ∈ Set.range (liftGen he) := by
  simp only [mem_range_liftGen_iff he h hr, InFirstArc]
  exact forall₂_congr fun j hj => by
    rw [point_eq_of_changeBasisAll_ne_zero h hdist (hs j hj) hne]

variable {o₁ : ι₁ → Fin m₁ × ZMod 4} (f : ι₁ ↪ ι)
  (h₁ : ∀ i, IsStrip hc₁ (o₁ i) P₁ (L (f i)) (k (f i)) (N (f i)))
  (hdist₁ : Injective fun i => circ (e (o₁ i).1, false))
  (hpt : ∀ i n, e (pt hc₁ (o₁ i) n) = pt hc (o (f i)) n)

include hpt in
/-- **The changes of basis of several strips on the generators at kept crossings.** -/
theorem changeBasisAll_submatrix {T : Finset ι} (hr : Set.range e = outsideArcs hc o k T)
    (hf : ∀ i, f i ∉ T) (s : Finset ι₁) :
    (changeBasisAll h hdist (s.map f)).submatrix (liftGen he) (liftGen he) =
      changeBasisAll h₁ hdist₁ s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [changeBasisAll, map_empty, noncommProd_empty]
    exact Matrix.submatrix_one _ (liftGen_injective he)
  | insert i s hi ih =>
    rw [map_insert, changeBasisAll_insert h hdist (by simpa using hi),
      changeBasisAll_insert h₁ hdist₁ hi, submatrix_mul_of_right (liftGen_injective he), ih,
      changeBasis_submatrix he (h (f i)) (h₁ i) (hpt i)]
    intro z y hne
    refine (mem_range_of_changeBasisAll_ne_zero he h hdist hr (fun j hj hjs => ?_) hne).2 ⟨y, rfl⟩
    obtain ⟨i', -, rfl⟩ := mem_map.1 hjs
    exact hf i' hj

section Transpose

variable {edge' : Fin m × ZMod 4 → Fin m × ZMod 4} {P' : Finset (Fin m × ZMod 4)}
  {hc' : IsDartCode edge' circ} {o' : ι → Fin m × ZMod 4} {L' k' N' : ι → ℕ}
  (h' : ∀ j, IsStrip hc' (o' j) P' (L' j) (k' j) (N' j))
  (hdist' : Injective fun j => circ ((o' j).1, false))
  (hT : ∀ j, changeBasis (h' j) = (changeBasis (h j)).transpose)

include hT

/-- The changes of basis of a mirror are the transposes. -/
theorem changeBasisAll_eq_transpose (s : Finset ι) :
    changeBasisAll h' hdist' s = (changeBasisAll h hdist s).transpose := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [changeBasisAll]
  | insert j s hj ih =>
    rw [changeBasisAll_insert h' hdist' hj, changeBasisAll_insert h hdist hj,
      (commute_changeBasisAll h hdist hj).eq, Matrix.transpose_mul, ih, hT]

/-- **The cube of a mirror is the transpose.** -/
theorem cubeMatrix_eq_transpose [Fintype ι]
    (hM : countMatrix hc' P' = (countMatrix hc P).transpose) :
    cubeMatrix h' hdist' = (cubeMatrix h hdist).transpose := by
  simp only [cubeMatrix, changeBasisAll_eq_transpose h hdist h' hdist' hT, hM,
    Matrix.transpose_mul, Matrix.mul_assoc]

end Transpose

end FloerAnalysis.Gadget
