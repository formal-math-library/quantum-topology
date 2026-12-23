import Canon.BarNatan.PlanarComposition
import Canon.BarNatan.OrientedTangleDiagram
import Canon.BarNatan.Cob3
import Canon.BarNatan.FormalComplex
import Canon.Lemmas.BarNatan.CubeCob
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Data.Finset.Sort

/-!
# The Khovanov bracket of a tangle diagram

Bar-Natan attaches to a tangle diagram `T` with `n` crossings a cube of smoothings and
cobordisms: the vertices of the cube `{0,1}^n` carry the smoothings of `T`, and the edge along
which the smoothing of one crossing changes from `0` to `1` carries the cobordism that is a
saddle near that crossing and a product elsewhere (`BarNatan.TangleDiagram.cubeCob`).
Flattening the cube gives a formal complex `[[T]]` over the additive closure of the cobordism
category `Cob³(∂T)`, made preadditive by allowing formal `ℤ`-linear combinations of cobordisms.
The invariance theorem and the theorems on planar algebras are about this complex regarded
within `Kob = Kom(Mat(Cob³/l))`, that is, with its cobordisms taken modulo the local relations
(`BarNatan.toKob`).

The flattening is written for a cube in any preadditive category `C`, with objects `X s` at the
vertices `s : ι → Bool` and morphisms `e s s' : X s ⟶ X s'`: the object in degree `j` is the
formal direct sum of the objects at the vertices of height `j + shift`, listed in increasing
order for a linear order on the vertices (`BarNatan.cubeObj`), and the differential is the
matrix of the edge maps with their signs (`BarNatan.cubeD`), the edge that changes the coordinate
`c` of `s` carrying the sign `(-1)^m`, where `m` is the number of ones of `s` before `c`
(`BarNatan.cubeSign`).  With these signs two consecutive differentials compose to zero as soon
as the square faces of the cube commute (`BarNatan.cubeD_comp_cubeD`), and the square faces of
the cube of a tangle diagram commute (`BarNatan.TangleDiagram.cubeFreeMap_comm`), so that the
flattening is a complex.

## Main definitions

* `BarNatan.cubeSign`, `BarNatan.cubeObj`, `BarNatan.cubeD`: the signs of the edges, the chain
  objects and the differentials of the flattening of a cube.
* `BarNatan.khovanovBracket`: the formal complex `[[T]]` of an oriented tangle diagram.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

namespace TangleDiagram

/-- The morphism between two smoothings of a tangle diagram, in the category of formal
`ℤ`-linear combinations of cobordisms, given by the cobordism `cubeCob`. -/
noncomputable def cubeFreeMap (T : TangleDiagram k) (s s' : T.State) :
    Cob3.freeOf (T.smoothing s) ⟶ Cob3.freeOf (T.smoothing s') :=
  Cob3.freeMk (T.cubeCob s s')

end TangleDiagram

section Cube

universe v u

variable {ι : Type} [Fintype ι]

/-- The *height* of a vertex `s` of the cube `{0,1}^ι`: the number of coordinates of `s` that
are equal to `1`. -/
def cubeHeight (s : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i => s i = true).card

/-- There is an edge of the cube `{0,1}^ι` from the vertex `s` to the vertex `s'`: every
coordinate equal to `1` in `s` is equal to `1` in `s'`, and `s'` has exactly one more `1`;
that is, `s'` is `s` with one coordinate changed from `0` to `1`. -/
def IsCubeEdge (s s' : ι → Bool) : Prop :=
  (∀ i, s i = true → s' i = true) ∧ cubeHeight s' = cubeHeight s + 1

instance (s s' : ι → Bool) : Decidable (IsCubeEdge s s') :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The sign carried by the edge of the cube from `s` to `s'`, with the coordinates ordered by
`lo`: it is `(-1)^m`, where `m` is the number of coordinates `i` with `s i = 1` that come
before a coordinate `c` in which `s` has `0` and `s'` has `1`.  For an edge there is one such
`c`, and `m` counts the ones of `s` before it. -/
def cubeSign (lo : LinearOrder ι) (s s' : ι → Bool) : ℤ :=
  letI := lo
  (-1) ^ (Finset.univ.filter fun i =>
    s i = true ∧ ∃ c, i < c ∧ s c = false ∧ s' c = true).card

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The signed edge map of a cube `e` from the vertex `s` to the vertex `s'`: the morphism of
the cube along the edge from `s` to `s'` multiplied by the sign `cubeSign lo s s'` of that
edge, and zero if there is no edge from `s` to `s'`. -/
def cubeEdge {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s') (lo : LinearOrder ι)
    (s s' : ι → Bool) : X s ⟶ X s' :=
  if IsCubeEdge s s' then cubeSign lo s s' • e s s' else 0

/-- No vertex of the cube `{0,1}^ι` is higher than the number of coordinates. -/
theorem cubeHeight_le (s : ι → Bool) : cubeHeight s ≤ Fintype.card ι :=
  Finset.card_le_univ _

/-- A formal direct sum with no summands is a zero object of the additive closure. -/
theorem isZero_of_isEmpty (M : Mat_ C) [IsEmpty M.ι] : Limits.IsZero M :=
  ⟨fun _ => ⟨⟨⟨fun i => isEmptyElim i⟩, fun _ => by ext i; exact isEmptyElim i⟩⟩,
    fun _ => ⟨⟨⟨fun _ j => isEmptyElim j⟩, fun _ => by ext _ j; exact isEmptyElim j⟩⟩⟩

/-- A vertex below another one of at most the same height is equal to it. -/
theorem eq_of_le_of_cubeHeight_le {s t : ι → Bool} (h : ∀ i, s i = true → t i = true)
    (hc : cubeHeight t ≤ cubeHeight s) : s = t := by
  have hsub : (Finset.univ.filter fun i => s i = true) ⊆
      (Finset.univ.filter fun i => t i = true) := by
    intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h i
  have heq := Finset.eq_of_subset_of_card_le hsub hc
  funext i
  have hi : i ∈ (Finset.univ.filter fun i => s i = true) ↔
      i ∈ (Finset.univ.filter fun i => t i = true) := by
    rw [heq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  cases hs : s i <;> cases ht : t i <;> simp_all

/-- The signed edge map vanishes where there is no edge. -/
theorem cubeEdge_eq_zero {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s') (lo : LinearOrder ι)
    {s s' : ι → Bool} (h : ¬ IsCubeEdge s s') : cubeEdge e lo s s' = 0 :=
  if_neg h

/-- The signed edge map along an edge is the map of the cube times the sign of the edge. -/
theorem cubeEdge_eq {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s') (lo : LinearOrder ι)
    {s s' : ι → Bool} (h : IsCubeEdge s s') :
    cubeEdge e lo s s' = cubeSign lo s s' • e s s' :=
  if_pos h

variable [DecidableEq ι]

/-- The layer of the cube `{0,1}^ι` that is placed in degree `j` when all heights are lowered
by `shift`: the set of vertices of height `j + shift`. -/
def cubeLayer (ι : Type) [Fintype ι] [DecidableEq ι] (shift j : ℤ) : Finset (ι → Bool) :=
  Finset.univ.filter fun s => (cubeHeight s : ℤ) = j + shift

/-- The `a`-th vertex of the layer `cubeLayer ι shift j`, when the vertices of that layer are
listed in increasing order with respect to the linear order `so` on the vertices of the
cube. -/
def cubeVertex (so : LinearOrder (ι → Bool)) (shift j : ℤ)
    (a : Fin (cubeLayer ι shift j).card) : ι → Bool :=
  letI := so
  (cubeLayer ι shift j).orderEmbOfFin rfl a

/-- The chain object in degree `j` of the formal complex of a cube with objects `X`: the formal
direct sum of the objects at the vertices of height `j + shift`, arranged in a column in
increasing order with respect to `so`. -/
abbrev cubeObj (X : (ι → Bool) → C) (so : LinearOrder (ι → Bool)) (shift j : ℤ) : Mat_ C :=
  ⟨Fin (cubeLayer ι shift j).card, fun a => X (cubeVertex so shift j a)⟩

/-- The differential out of degree `j` of the formal complex of the cube `e`: the matrix whose
entries are the signed edge maps from the vertices of height `j + shift` to the vertices of
height `j + shift + 1`. -/
noncomputable def cubeD {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s') (lo : LinearOrder ι)
    (so : LinearOrder (ι → Bool)) (shift j : ℤ) :
    cubeObj X so shift j ⟶ cubeObj X so shift (j + 1) :=
  fun a b => cubeEdge e lo (cubeVertex so shift j a) (cubeVertex so shift (j + 1) b)

/-- The chain objects of the formal complex of a cube are zero in the degrees below `-shift`
and above `|ι| - shift`: the cube has no vertex of negative height or of height above the
number of coordinates. -/
theorem isZero_cubeObj (X : (ι → Bool) → C) (so : LinearOrder (ι → Bool)) (shift j : ℤ)
    (hj : j < -shift ∨ (Fintype.card ι : ℤ) - shift < j) :
    Limits.IsZero (cubeObj X so shift j) := by
  have hempty : cubeLayer ι shift j = ∅ := by
    ext s
    simp only [cubeLayer, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    have := cubeHeight_le s
    omega
  have : IsEmpty (cubeObj X so shift j).ι := by
    change IsEmpty (Fin (cubeLayer ι shift j).card)
    rw [hempty, Finset.card_empty]
    infer_instance
  exact isZero_of_isEmpty (cubeObj X so shift j)

/-- Changing a coordinate from `0` to `1` raises the height by one. -/
theorem cubeHeight_update_true {s : ι → Bool} {c : ι} (hc : s c = false) :
    cubeHeight (Function.update s c true) = cubeHeight s + 1 := by
  unfold cubeHeight
  have : (Finset.univ.filter fun i => Function.update s c true i = true)
      = insert c (Finset.univ.filter fun i => s i = true) := by
    ext i
    by_cases hi : i = c
    · subst hi; simp
    · simp [hi]
  rw [this, Finset.card_insert_of_notMem (by simp [hc])]

/-- Changing a coordinate from `0` to `1` moves a vertex along an edge of the cube. -/
theorem isCubeEdge_update {s : ι → Bool} {c : ι} (hc : s c = false) :
    IsCubeEdge s (Function.update s c true) := by
  refine ⟨fun i hi => ?_, cubeHeight_update_true hc⟩
  by_cases h : i = c
  · subst h; simp
  · simpa [Function.update_of_ne h] using hi

/-- Every edge of the cube changes exactly one coordinate from `0` to `1`. -/
theorem IsCubeEdge.exists_update {s s' : ι → Bool} (h : IsCubeEdge s s') :
    ∃ c, s c = false ∧ s' = Function.update s c true := by
  obtain ⟨hle, hh⟩ := h
  have hex : ∃ c, s c = false ∧ s' c = true := by
    by_contra hcon
    push Not at hcon
    have : s' = s := by
      refine eq_of_le_of_cubeHeight_le (fun i hi => ?_) (by omega)
      by_contra hsi
      have := hcon i (by simpa using hsi)
      simp_all
    subst this
    omega
  obtain ⟨c, hc, hc'⟩ := hex
  refine ⟨c, hc, (eq_of_le_of_cubeHeight_le (fun i hi => ?_) ?_).symm⟩
  · by_cases hic : i = c
    · subst hic; exact hc'
    · rw [Function.update_of_ne hic] at hi; exact hle i hi
  · rw [cubeHeight_update_true hc, hh]

/-- The sign of the edge that changes the coordinate `c` of `s` is `(-1)^m`, with `m` the
number of ones of `s` before `c`. -/
theorem cubeSign_update (lo : LinearOrder ι) {s : ι → Bool} {c : ι} (hc : s c = false) :
    cubeSign lo s (Function.update s c true) =
      (-1) ^ (Finset.univ.filter fun i => s i = true ∧ lo.lt i c).card := by
  unfold cubeSign
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hi, c', hlt, hc', hu⟩
    have : c' = c := by
      by_contra hne
      rw [Function.update_of_ne hne] at hu
      simp_all
    subst this
    exact ⟨hi, hlt⟩
  · rintro ⟨hi, hlt⟩
    exact ⟨hi, c, hlt, hc, by simp⟩

/-- The signs of the four edges of a square face of the cube: the products of the signs along
the two ways around the face, through the vertex in which the earlier coordinate `c₁` is changed
first and through the vertex in which the later coordinate `c₂` is changed first, are opposite
to each other. -/
theorem cubeSign_mul_add_cubeSign_mul (lo : LinearOrder ι) {s : ι → Bool} {c₁ c₂ : ι}
    (hlt : lo.lt c₁ c₂) (h1 : s c₁ = false) (h2 : s c₂ = false) :
    cubeSign lo (Function.update s c₁ true)
        (Function.update (Function.update s c₁ true) c₂ true) *
      cubeSign lo s (Function.update s c₁ true)
    + cubeSign lo (Function.update s c₂ true)
        (Function.update (Function.update s c₂ true) c₁ true) *
      cubeSign lo s (Function.update s c₂ true) = 0 := by
  let _ := lo
  have hne : c₁ ≠ c₂ := ne_of_lt hlt
  have h21 : Function.update s c₁ true c₂ = false := by
    rw [Function.update_of_ne hne.symm]; exact h2
  have h12 : Function.update s c₂ true c₁ = false := by
    rw [Function.update_of_ne hne]; exact h1
  rw [cubeSign_update lo h1, cubeSign_update lo h2, cubeSign_update lo h21,
    cubeSign_update lo h12]
  have k1 : (Finset.univ.filter fun i => Function.update s c₁ true i = true ∧ i < c₂)
      = insert c₁ (Finset.univ.filter fun i => s i = true ∧ i < c₂) := by
    ext i
    by_cases hi : i = c₁
    · subst hi; simp [hlt]
    · simp [hi]
  have k2 : (Finset.univ.filter fun i => Function.update s c₂ true i = true ∧ i < c₁)
      = (Finset.univ.filter fun i => s i = true ∧ i < c₁) := by
    ext i
    by_cases hi : i = c₂
    · subst hi; simp [h2, not_lt_of_gt hlt]
    · simp [hi]
  rw [k1, k2, Finset.card_insert_of_notMem (by simp [h1]), pow_succ]
  ring

/-- The signed edge maps of a cube whose square faces commute anticommute around every square
face: the sum over all intermediate vertices `s'` of the composites `s → s' → s''` of signed
edge maps is zero. -/
theorem cubeEdge_comp_sum {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : ∀ s s₁ s₂ t, IsCubeEdge s s₁ → IsCubeEdge s₁ t → IsCubeEdge s s₂ → IsCubeEdge s₂ t →
      e s s₁ ≫ e s₁ t = e s s₂ ≫ e s₂ t)
    (lo : LinearOrder ι) (s s'' : ι → Bool) :
    ∑ s' : ι → Bool, cubeEdge e lo s s' ≫ cubeEdge e lo s' s'' = 0 := by
  let _ := lo
  by_cases H : ∃ c₁ c₂, c₁ < c₂ ∧ s c₁ = false ∧ s c₂ = false ∧
      s'' = Function.update (Function.update s c₁ true) c₂ true
  · obtain ⟨c₁, c₂, hlt, h1, h2, rfl⟩ := H
    have hne : c₁ ≠ c₂ := ne_of_lt hlt
    have e' : Function.update (Function.update s c₁ true) c₂ true
        = Function.update (Function.update s c₂ true) c₁ true :=
      Function.update_comm hne _ _ _
    have h21 : Function.update s c₁ true c₂ = false := by
      rw [Function.update_of_ne hne.symm]; exact h2
    have h12 : Function.update s c₂ true c₁ = false := by
      rw [Function.update_of_ne hne]; exact h1
    have hs12 : Function.update s c₁ true ≠ Function.update s c₂ true := by
      intro h
      have := congrFun h c₁
      rw [Function.update_self, h12] at this
      exact Bool.noConfusion this
    have E1 : IsCubeEdge s (Function.update s c₁ true) := isCubeEdge_update h1
    have E2 : IsCubeEdge s (Function.update s c₂ true) := isCubeEdge_update h2
    have E3 : IsCubeEdge (Function.update s c₁ true)
        (Function.update (Function.update s c₁ true) c₂ true) := isCubeEdge_update h21
    have E4 : IsCubeEdge (Function.update s c₂ true)
        (Function.update (Function.update s c₁ true) c₂ true) := by
      rw [e']; exact isCubeEdge_update h12
    rw [Finset.sum_eq_add (Function.update s c₁ true) (Function.update s c₂ true) hs12]
    · rw [cubeEdge_eq e lo E1, cubeEdge_eq e lo E2, cubeEdge_eq e lo E3, cubeEdge_eq e lo E4]
      simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
      rw [he s _ _ _ E1 E3 E2 E4, ← add_smul]
      have hσ : cubeSign lo (Function.update s c₁ true)
              (Function.update (Function.update s c₁ true) c₂ true) *
            cubeSign lo s (Function.update s c₁ true)
          + cubeSign lo (Function.update s c₂ true)
              (Function.update (Function.update s c₁ true) c₂ true) *
            cubeSign lo s (Function.update s c₂ true) = 0 := by
        have e4 : cubeSign lo (Function.update s c₂ true)
            (Function.update (Function.update s c₁ true) c₂ true)
            = cubeSign lo (Function.update s c₂ true)
              (Function.update (Function.update s c₂ true) c₁ true) := by rw [e']
        rw [e4]
        exact cubeSign_mul_add_cubeSign_mul lo hlt h1 h2
      rw [hσ, zero_smul]
    · intro s' _ hs'
      by_contra hterm
      have hA : IsCubeEdge s s' := by
        by_contra hA; rw [cubeEdge_eq_zero e lo hA, Limits.zero_comp] at hterm; exact hterm rfl
      have hB : IsCubeEdge s' (Function.update (Function.update s c₁ true) c₂ true) := by
        by_contra hB; rw [cubeEdge_eq_zero e lo hB, Limits.comp_zero] at hterm; exact hterm rfl
      obtain ⟨c, hc, rfl⟩ := hA.exists_update
      have hc2 := hB.1 c (by simp)
      by_cases hcc2 : c = c₂
      · subst hcc2; exact hs'.2 rfl
      · rw [Function.update_of_ne hcc2] at hc2
        by_cases hcc1 : c = c₁
        · subst hcc1; exact hs'.1 rfl
        · rw [Function.update_of_ne hcc1, hc] at hc2
          exact Bool.noConfusion hc2
    · simp
    · simp
  · refine Finset.sum_eq_zero fun s' _ => ?_
    by_contra hterm
    have hA : IsCubeEdge s s' := by
      by_contra hA; rw [cubeEdge_eq_zero e lo hA, Limits.zero_comp] at hterm; exact hterm rfl
    have hB : IsCubeEdge s' s'' := by
      by_contra hB; rw [cubeEdge_eq_zero e lo hB, Limits.comp_zero] at hterm; exact hterm rfl
    obtain ⟨c, hc, rfl⟩ := hA.exists_update
    obtain ⟨c', hc', rfl⟩ := hB.exists_update
    have hne : c' ≠ c := by
      intro h; subst h; simp at hc'
    rw [Function.update_of_ne hne] at hc'
    rcases lt_or_gt_of_ne hne with h | h
    · exact H ⟨c', c, h, hc', hc, Function.update_comm hne.symm _ _ _⟩
    · exact H ⟨c, c', h, hc, hc', rfl⟩

/-- The listed vertices of a layer belong to that layer. -/
theorem cubeVertex_mem (so : LinearOrder (ι → Bool)) (shift j : ℤ)
    (a : Fin (cubeLayer ι shift j).card) : cubeVertex so shift j a ∈ cubeLayer ι shift j := by
  let _ := so
  exact Finset.orderEmbOfFin_mem _ _ _

/-- A sum over the positions of the listing of a layer is the sum over the vertices of that
layer: the listing runs through every vertex of the layer exactly once. -/
theorem sum_cubeVertex {M : Type*} [AddCommMonoid M] (so : LinearOrder (ι → Bool))
    (shift j : ℤ) (g : (ι → Bool) → M) :
    ∑ a : Fin (cubeLayer ι shift j).card, g (cubeVertex so shift j a)
      = ∑ s ∈ cubeLayer ι shift j, g s := by
  let _ := so
  have h1 := Equiv.sum_comp ((cubeLayer ι shift j).orderIsoOfFin rfl).toEquiv
    (fun x : ↥(cubeLayer ι shift j) => g x.1)
  rw [Finset.sum_coe_sort (cubeLayer ι shift j) g] at h1
  exact h1

/-- Two consecutive differentials of the flattening of a cube whose square faces commute compose
to zero: the two ways around a square face carry opposite signs. -/
theorem cubeD_comp_cubeD {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : ∀ s s₁ s₂ t, IsCubeEdge s s₁ → IsCubeEdge s₁ t → IsCubeEdge s s₂ → IsCubeEdge s₂ t →
      e s s₁ ≫ e s₁ t = e s s₂ ≫ e s₂ t)
    (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift j : ℤ) :
    cubeD e lo so shift j ≫ cubeD e lo so shift (j + 1) = 0 := by
  ext a c
  change ∑ b : Fin (cubeLayer ι shift (j + 1)).card,
    cubeEdge e lo (cubeVertex so shift j a) (cubeVertex so shift (j + 1) b) ≫
      cubeEdge e lo (cubeVertex so shift (j + 1) b) (cubeVertex so shift (j + 1 + 1) c) = 0
  rw [sum_cubeVertex so shift (j + 1) (fun s' =>
    cubeEdge e lo (cubeVertex so shift j a) s' ≫
      cubeEdge e lo s' (cubeVertex so shift (j + 1 + 1) c))]
  rw [Finset.sum_subset (Finset.subset_univ _), cubeEdge_comp_sum e he]
  intro s' _ hs'
  have hE : ¬ IsCubeEdge (cubeVertex so shift j a) s' := by
    intro hE
    apply hs'
    have hm := cubeVertex_mem so shift j a
    simp only [cubeLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    rw [hE.2]; push_cast; omega
  rw [cubeEdge_eq_zero e lo hE, Limits.zero_comp]

end Cube

namespace TangleDiagram

/-- **The square faces of the cube of a tangle diagram commute**: the two composites of edge
cobordisms around a square face of the cube are the same cobordism, because the diagram lies in
the disk; no local relation is needed for that. -/
theorem cubeFreeMap_comm (T : TangleDiagram k) (s s₁ s₂ t : T.State) (h₁ : IsCubeEdge s s₁)
    (h₁' : IsCubeEdge s₁ t) (h₂ : IsCubeEdge s s₂) (h₂' : IsCubeEdge s₂ t) :
    T.cubeFreeMap s s₁ ≫ T.cubeFreeMap s₁ t = T.cubeFreeMap s s₂ ≫ T.cubeFreeMap s₂ t := by
  have key : ∀ {u : T.State}, IsCubeEdge s u → IsCubeEdge u t →
      T.cubeFreeMap s u ≫ T.cubeFreeMap u t = T.cubeFreeMap s t := by
    intro u h h'
    refine T.freeMk_cubeCob_comp s u t fun c => ?_
    by_cases hs : s c = true
    · left
      rw [hs]
      exact h.1 c hs
    · by_cases hu : u c = true
      · right
        rw [hu]
        exact (h'.1 c hu).symm
      · left
        rw [Bool.not_eq_true] at hs hu
        rw [hs, hu]
  exact (key h₁ h₁').trans (key h₂ h₂').symm

end TangleDiagram

/-- The **Khovanov bracket** `[[T]]` of an oriented tangle diagram `T` with ends prescribed by
the string `s`: the formal complex over the additive closure of the category `Cob3 s.length`,
made preadditive by allowing formal `ℤ`-linear combinations of cobordisms, obtained by
flattening the cube of smoothings and cobordisms of `T`.

Convention: the complex depends on the auxiliary orders `lo` of the crossings and `so` of the states.

* The chain object in degree `r - n₋`, where `n₋` is the number of negative crossings of `T`,
  is the formal direct sum of the smoothings of `T` in the states with `r` crossings smoothed
  by their `1`-smoothing, arranged in a column in increasing order for the linear order `so` on
  the states.
* The differential is the matrix whose entries are the edge cobordisms: from a state to the
  state in which one more crossing `c` has its `1`-smoothing it is the cobordism with a saddle
  at `c`, multiplied by `(-1)^m`, where `m` is the number of crossings before `c`, in the
  linear order `lo` on the crossings, that have their `1`-smoothing; all other entries are
  zero.

Two consecutive differentials compose to zero because the square faces of the cube commute and
the two ways around a square face carry opposite signs. Other orders of the crossings and of the
states give an isomorphic complex: `BarNatan.nonempty_khovanovBracket_iso`. It is the complex of
surfaces embedded in the cylinder, `BarNatan.diskBracket`, when their embedding is forgotten:
`BarNatan.nonempty_forget_diskBracket_iso`.
See more: bar-natan-tangles-cobordisms p.10
See more: bar-natan-tangles-cobordisms p.11
See more: bar-natan-tangles-cobordisms p.12 -/
noncomputable def khovanovBracket {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Kom (Mat_ (Free ℤ (Cob3 s.length))) :=
  ⟨CochainComplex.of (cubeObj (fun t => Cob3.freeOf (T.smoothing t)) so T.numNegative)
      (cubeD T.cubeFreeMap lo so T.numNegative)
      (cubeD_comp_cubeD T.cubeFreeMap T.cubeFreeMap_comm lo so T.numNegative),
    -T.numNegative, (Fintype.card T.Crossing : ℤ) - T.numNegative,
    fun j hj => isZero_cubeObj (fun t => Cob3.freeOf (T.smoothing t)) so _ j hj⟩

end BarNatan
