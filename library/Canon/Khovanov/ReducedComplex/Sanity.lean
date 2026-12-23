/-
Tests for the reduced Khovanov complex, height by height.
-/
import Canon.Khovanov.ReducedComplex
import Canon.Khovanov.Reduced.Sanity
import Canon.LinkPoly.Jones.Sanity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for `KhovanovB.reducedChains` and `KhovanovB.reducedChainDifferential`

A chain of height `i` has a coefficient at every enhanced state of height `i` whose marked circle
is labelled `v₊`, and the coefficients identify the chain group, its grading forgotten, with the
functions on these states.  The chains that are homogeneous of degree `j`, the image of the part
`KhovanovB.reducedChainsPart` of degree `j`, are those whose coefficients vanish away from the
states of degree `j`.  The chain groups vanish outside the heights between `0` and the number of
crossings; their ranks and the ranks of their parts are computed for the Hopf link diagram,
where the graded dimensions are `q ^ 2 + 1`, `2 q ^ 2` and `q ^ 4 + q ^ 2`; the ranks add up to
the number of generators of the whole reduced complex, and for an oriented diagram the group of
homological degree `i` of Khovanov's complex is identified as the one of height `i + n₋`.

The reduction is tested on diagrams without crossings and by the Euler characteristic.  The
chain group of the round circle has rank one and lies in degree `1`; for `k + 1` disjoint circles
the only chain group is the one of height `0`, of rank `2 ^ k` and of graded dimension
`q (q + q⁻¹) ^ k`, the graded dimension of `V ⊗ ⋯ ⊗ V ⊗ V / ⟨v₋⟩` with `k` factors `V`; and for
every oriented diagram the alternating sum of the graded dimensions of the chain groups, with
the shifts that the orientation gives, is the Jones polynomial with value one on the unknot.

The maps between consecutive heights preserve the degree, for a planar diagram they are the
restrictions of the differential of the reduced complex of all heights together
(`KhovanovB.reducedDifferential`) and they compose to zero, and their matrices are computed on
the Hopf link diagram.  For a planar diagram with an orientation the homology of the complex in
each height and degree is the group `KhovanovB.reducedHomology` of the shifted bidegree.
-/

namespace KhovanovB

namespace ReducedComplexSanity

open Diagram ReducedSanity

universe u

variable (R : Type u) [CommRing R] (D : PD) (p : D.Edge)

/-! ### Chains and their coefficients -/

/-- The enhanced states of height `i` and degree `j` whose marked circle is labelled `v₊`: they
index the part of degree `j` of the chain group of height `i`. -/
abbrev Gen (D : PD) (p : D.Edge) (i j : ℤ) : Type :=
  {x : EnhancedState D // x.label (D.circleOf x.state p) = false ∧ x.height = i ∧ x.qDegree = j}

/-- An enhanced state of height `i` whose marked circle is labelled `v₊`, as an index of the part
of the chain group of height `i` whose degree is the degree of the state. -/
def toGen (i : ℤ) (x : {x : ReducedState D p // x.1.height = i}) : Gen D p i x.1.1.qDegree :=
  ⟨x.1.1, x.1.2, x.2, rfl⟩

/-- The coefficients of a chain of height `i` on the enhanced states of height `i` whose marked
circle is labelled `v₊`: the coefficient at a state is the value at the state of the part of the
chain whose degree is the degree of the state. -/
def coeff (i : ℤ) :
    reducedChains R D p i →ₗ[R] ({x : ReducedState D p // x.1.height = i} → R) :=
  LinearMap.pi fun x => LinearMap.proj (toGen D p i x) ∘ₗ
    DirectSum.component R ℤ (reducedChainsPart R D p i) x.1.1.qDegree

/-- The chain of height `i` whose part of degree `j` is the function `v` on the states of height
`i` and degree `j`, and whose other parts vanish. -/
def ofPart (i j : ℤ) : reducedChainsPart R D p i j →ₗ[R] reducedChains R D p i :=
  DirectSum.lof R ℤ (reducedChainsPart R D p i) j

/-- The basis vector of an enhanced state of height `i`, as a chain of height `i`: it lies in the
part whose degree is the degree of the state. -/
def single (i : ℤ) (x : {x : ReducedState D p // x.1.height = i}) : reducedChains R D p i :=
  ofPart R D p i x.1.1.qDegree (Pi.single (toGen D p i x) 1)

/-- The chains of height `i` that are homogeneous of degree `j`: those whose only part is the
part of degree `j`, the range of the inclusion of that part in the chain group. -/
def homogeneous (i j : ℤ) : Submodule R (reducedChains R D p i) :=
  LinearMap.range (DirectSum.lof R ℤ (reducedChainsPart R D p i) j)

/-- The homogeneous chains of degree `j` are the chains with a single part, of degree `j`. -/
theorem homogeneous_eq_range (i j : ℤ) :
    homogeneous R D p i j = LinearMap.range (ofPart R D p i j) :=
  rfl

/-- The coefficients of a chain that has a single part, of degree `j`: the values of that part
at the states of degree `j`, and zero at the other states. -/
theorem coeff_ofPart (i j : ℤ) (v : reducedChainsPart R D p i j)
    (y : {x : ReducedState D p // x.1.height = i}) :
    coeff R D p i (ofPart R D p i j v) y =
      if h : y.1.1.qDegree = j then v ⟨y.1.1, y.1.2, y.2, h⟩ else 0 := by
  have key : ∀ j' : ℤ, DirectSum.component R ℤ (reducedChainsPart R D p i) j'
      (ofPart R D p i j v) = if h : j = j' then Eq.recOn h v else 0 :=
    fun j' => by
      unfold ofPart
      exact DirectSum.component.of R (M := reducedChainsPart R D p i) j' j v
  change DirectSum.component R ℤ (reducedChainsPart R D p i) y.1.1.qDegree
    (ofPart R D p i j v) (toGen D p i y) = _
  rw [key]
  by_cases h : y.1.1.qDegree = j
  · subst h
    rw [dif_pos rfl, dif_pos rfl]
    rfl
  · rw [dif_neg h, dif_neg (Ne.symm h)]
    rfl

/-- The basis vector of a state has coefficient one at that state and zero at the others. -/
theorem coeff_single (i : ℤ) (x y : {x : ReducedState D p // x.1.height = i}) :
    coeff R D p i (single R D p i x) y = if x = y then 1 else 0 := by
  unfold single
  rw [coeff_ofPart R D p i _ (Pi.single (toGen D p i x) 1)]
  by_cases hxy : x = y
  · subst hxy
    rw [dif_pos rfl, if_pos rfl]
    exact Pi.single_eq_same (M := fun _ => R) (toGen D p i x) (1 : R)
  · rw [if_neg hxy]
    by_cases h : y.1.1.qDegree = x.1.1.qDegree
    · have hne : (⟨y.1.1, y.1.2, y.2, h⟩ : Gen D p i x.1.1.qDegree) ≠ toGen D p i x :=
        fun h' => hxy (Subtype.ext (Subtype.ext (congrArg Subtype.val h').symm))
      rw [dif_pos h, Pi.single_eq_of_ne hne]
    · rw [dif_neg h]

/-- A chain of height `i` is determined by its coefficients. -/
theorem coeff_injective (i : ℤ) : Function.Injective (coeff R D p i) := by
  intro f g h
  refine DirectSum.ext_component R fun j => funext fun z => ?_
  obtain ⟨z, hm, hz, rfl⟩ := z
  exact congrFun h ⟨⟨z, hm⟩, hz⟩

/-- Every function on the enhanced states of height `i` is the family of coefficients of a
chain, the combination of the basis vectors with these coefficients. -/
theorem coeff_sum_single (i : ℤ) (g : {x : ReducedState D p // x.1.height = i} → R) :
    coeff R D p i (∑ x, g x • single R D p i x) = g := by
  funext y
  rw [map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, coeff_single, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ y g, if_pos (Finset.mem_univ y)]

/-- With its grading forgotten, the chain group of height `i` is the module of the functions on
the enhanced states of height `i` whose marked circle is labelled `v₊`. -/
noncomputable def coeffEquiv (i : ℤ) :
    reducedChains R D p i ≃ₗ[R] ({x : ReducedState D p // x.1.height = i} → R) :=
  LinearEquiv.ofBijective (coeff R D p i)
    ⟨coeff_injective R D p i, fun g => ⟨_, coeff_sum_single R D p i g⟩⟩

/-! ### Homogeneous chains -/

/-- A chain is homogeneous of degree `j` exactly when its coefficients vanish at the states
whose degree is not `j`: the degree of the basis vector of an enhanced state is the number of
its circles labelled `v₊`, minus the number of those labelled `v₋`, plus its height. -/
theorem mem_homogeneous_iff (i j : ℤ) (f : reducedChains R D p i) :
    f ∈ homogeneous R D p i j ↔ ∀ x : {x : ReducedState D p // x.1.height = i},
      x.1.1.qDegree ≠ j → coeff R D p i f x = 0 := by
  rw [homogeneous_eq_range]
  constructor
  · rintro ⟨v, rfl⟩ x hx
    rw [coeff_ofPart, dif_neg hx]
  · intro h
    refine ⟨fun z => coeff R D p i f ⟨⟨z.1, z.2.1⟩, z.2.2.1⟩,
      coeff_injective R D p i (funext fun y => ?_)⟩
    rw [coeff_ofPart R D p i j fun z => coeff R D p i f ⟨⟨z.1, z.2.1⟩, z.2.2.1⟩]
    by_cases hy : y.1.1.qDegree = j
    · rw [dif_pos hy]
      rfl
    · rw [dif_neg hy, h y hy]

/-- The basis vector of a state is homogeneous of the degree of the state. -/
theorem single_mem_homogeneous (i : ℤ) (x : {x : ReducedState D p // x.1.height = i}) :
    single R D p i x ∈ homogeneous R D p i x.1.1.qDegree :=
  ⟨_, rfl⟩

/-- Over a field the dimension of the part of degree `j` of the chain group of height `i` is the
number of the enhanced states of height `i` and degree `j` whose marked circle is labelled
`v₊`. -/
theorem finrank_reducedChainsPart (K : Type*) [Field K] (D : PD) (p : D.Edge) (i j : ℤ) :
    Module.finrank K (reducedChainsPart K D p i j) =
      Fintype.card {x : ReducedState D p // x.1.height = i ∧ x.1.qDegree = j} := by
  refine (Module.finrank_fintype_fun_eq_card (η := Gen D p i j) K).trans ?_
  exact Fintype.card_congr
    ⟨fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun x => ⟨x.1.1, x.1.2, x.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- Over a field the homogeneous chains of degree `j` in the chain group of height `i` form a
space of the dimension of the part of degree `j`. -/
theorem finrank_homogeneous (K : Type*) [Field K] (D : PD) (p : D.Edge) (i j : ℤ) :
    Module.finrank K (homogeneous K D p i j) = Module.finrank K (reducedChainsPart K D p i j) := by
  rw [homogeneous_eq_range]
  exact LinearMap.finrank_range_of_inj
    (DirectSum.of_injective (β := reducedChainsPart K D p i) j)

/-! ### Chain groups -/

/-- The chain group of a negative height is zero. -/
theorem subsingleton_reducedChains_of_neg {i : ℤ} (hi : i < 0) :
    Subsingleton (reducedChains R D p i) := by
  have : IsEmpty {x : ReducedState D p // x.1.height = i} :=
    ⟨fun x => absurd x.2 (by
      have := Nat.cast_nonneg (α := ℤ) (Finset.univ.filter fun c => x.1.1.state c = true).card
      unfold EnhancedState.height
      omega)⟩
  exact (coeff_injective R D p i).subsingleton

/-- The chain group of a height above the number of crossings is zero. -/
theorem subsingleton_reducedChains_of_gt {i : ℤ} (hi : (D.numCrossings : ℤ) < i) :
    Subsingleton (reducedChains R D p i) := by
  have : IsEmpty {x : ReducedState D p // x.1.height = i} :=
    ⟨fun x => absurd x.2 (by
      have h := Finset.card_le_univ (Finset.univ.filter fun c => x.1.1.state c = true)
      rw [Fintype.card_fin] at h
      unfold EnhancedState.height
      omega)⟩
  exact (coeff_injective R D p i).subsingleton

/-- Over a field the dimension of the chain group of height `i` is the number of the enhanced
states of height `i` whose marked circle is labelled `1`. -/
theorem finrank_reducedChains (K : Type*) [Field K] (D : PD) (p : D.Edge) (i : ℤ) :
    Module.finrank K (reducedChains K D p i) =
      Fintype.card {x : ReducedState D p // x.1.height = i} :=
  (coeffEquiv K D p i).finrank_eq.trans (Module.finrank_fintype_fun_eq_card K)

set_option maxRecDepth 100000 in
/-- The chain groups of the reduced complex of the Hopf link diagram have rank two in each of
the heights `0`, `1` and `2`. -/
theorem finrank_reducedChains_hopf :
    Module.finrank ℚ (reducedChains ℚ Example.hopf hopfArc 0) = 2 ∧
      Module.finrank ℚ (reducedChains ℚ Example.hopf hopfArc 1) = 2 ∧
      Module.finrank ℚ (reducedChains ℚ Example.hopf hopfArc 2) = 2 := by
  simp only [finrank_reducedChains]
  decide +kernel

set_option maxRecDepth 100000 in
/-- The graded dimensions of the chain groups of the Hopf link diagram.  In height `0` the
smoothing has two circles and the chain group has graded dimension `q ^ 2 + 1`; each of the two
vertices of height `1` has one circle, and the chain group has graded dimension `2 q ^ 2`; in
height `2` there are two circles again, and the graded dimension is `q ^ 4 + q ^ 2`. -/
theorem finrank_reducedChainsPart_hopf :
    Module.finrank ℚ (reducedChainsPart ℚ Example.hopf hopfArc 0 2) = 1 ∧
      Module.finrank ℚ (reducedChainsPart ℚ Example.hopf hopfArc 0 0) = 1 ∧
      Module.finrank ℚ (reducedChainsPart ℚ Example.hopf hopfArc 1 2) = 2 ∧
      Module.finrank ℚ (reducedChainsPart ℚ Example.hopf hopfArc 1 0) = 0 ∧
      Module.finrank ℚ (reducedChainsPart ℚ Example.hopf hopfArc 2 4) = 1 ∧
      Module.finrank ℚ (reducedChainsPart ℚ Example.hopf hopfArc 2 2) = 1 := by
  simp only [finrank_reducedChainsPart]
  decide +kernel

/-- The graded dimensions of the chain groups of the Hopf link diagram, read on the chain groups
themselves: the homogeneous chains of height `0` form a line in each of the degrees `2` and `0`,
those of height `1` a plane in degree `2` and nothing in degree `0`, and those of height `2` a
line in each of the degrees `4` and `2`.  So the three chain groups have the graded dimensions
`q ^ 2 + 1`, `2 q ^ 2` and `q ^ 4 + q ^ 2`. -/
theorem finrank_homogeneous_hopf :
    Module.finrank ℚ (homogeneous ℚ Example.hopf hopfArc 0 2) = 1 ∧
      Module.finrank ℚ (homogeneous ℚ Example.hopf hopfArc 0 0) = 1 ∧
      Module.finrank ℚ (homogeneous ℚ Example.hopf hopfArc 1 2) = 2 ∧
      Module.finrank ℚ (homogeneous ℚ Example.hopf hopfArc 1 0) = 0 ∧
      Module.finrank ℚ (homogeneous ℚ Example.hopf hopfArc 2 4) = 1 ∧
      Module.finrank ℚ (homogeneous ℚ Example.hopf hopfArc 2 2) = 1 := by
  simp only [finrank_homogeneous]
  exact finrank_reducedChainsPart_hopf

/-- For an oriented diagram with `n₋` negative crossings the vertices of homological degree `i`
of Khovanov's complex are those in which `i + n₋` crossings carry the 1-smoothing: the chain
group of height `i + n₋` has for dimension the number of the enhanced states with marked circle
labelled `v₊` whose number of 1-smoothings, less `n₋`, is `i`. -/
theorem finrank_reducedChains_add_negative (K : Type*) [Field K] (D : PD) (o : D.Orientation)
    (p : D.Edge) (i : ℤ) :
    Module.finrank K (reducedChains K D p
        (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)) =
      Fintype.card {x : ReducedState D p // x.1.height -
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = i} := by
  rw [finrank_reducedChains]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by omega)

/-- The chain groups of the heights from `0` to the number of crossings make up the reduced
complex: over a field their dimensions add up to the number of all enhanced states whose marked
circle is labelled `v₊`. -/
theorem sum_finrank_reducedChains (K : Type*) [Field K] (D : PD) (p : D.Edge) :
    ∑ i ∈ Finset.range (D.numCrossings + 1), Module.finrank K (reducedChains K D p (i : ℤ)) =
      Fintype.card (ReducedState D p) := by
  classical
  simp only [finrank_reducedChains]
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := fun x : ReducedState D p => (Finset.univ.filter fun c => x.1.state c = true).card)
    (t := Finset.range (D.numCrossings + 1))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.card_subtype]
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    unfold EnhancedState.height
    exact Nat.cast_inj
  · intro x _
    have h := Finset.card_le_univ (Finset.univ.filter fun c => x.1.state c = true)
    rw [Fintype.card_fin] at h
    exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le h))

/-! ### The differential -/

/-- The chain of the reduced complex, all heights and degrees together, that a chain of height
`i` stands for: its coefficients, extended by zero to the states of the other heights. -/
def ofHeight (i : ℤ) : reducedChains R D p i →ₗ[R] (ReducedState D p → R) where
  toFun f x := if h : x.1.height = i then coeff R D p i f ⟨x, h⟩ else 0
  map_add' f g := by
    funext x
    by_cases h : x.1.height = i
    · simp only [Pi.add_apply, dif_pos h, map_add]
    · simp only [Pi.add_apply, dif_neg h, add_zero]
  map_smul' r f := by
    funext x
    by_cases h : x.1.height = i
    · simp only [Pi.smul_apply, dif_pos h, RingHom.id_apply, map_smul]
    · simp only [Pi.smul_apply, dif_neg h, RingHom.id_apply, smul_zero]

/-- A chain of height `i` is determined by its extension by zero. -/
theorem ofHeight_injective (i : ℤ) : Function.Injective (ofHeight R D p i) := by
  intro f g h
  refine coeff_injective R D p i (funext fun x => ?_)
  have := congrFun h x.1
  change (if h : x.1.1.height = i then coeff R D p i f ⟨x.1, h⟩ else 0) =
    (if h : x.1.1.height = i then coeff R D p i g ⟨x.1, h⟩ else 0) at this
  rwa [dif_pos x.2, dif_pos x.2] at this

/-- The image of a chain with a single part, of degree `j`, has a single part, of degree `j`:
the image of that part under the matrix of the Khovanov differential between the states of
heights `i` and `i + 1` and of degree `j` whose marked circle is labelled `v₊`. -/
theorem reducedChainDifferential_ofPart (i j : ℤ) (v : reducedChainsPart R D p i j) :
    reducedChainDifferential R D p i (ofPart R D p i j v) =
      ofPart R D p (i + 1) j (Matrix.vecMulLinear (Matrix.of fun
        (x : Gen D p i j) (y : Gen D p (i + 1) j) => (differentialCoeff D y.1 x.1 : R)) v) := by
  unfold reducedChainDifferential ofPart
  exact DirectSum.lmap_lof (M := reducedChainsPart R D p i)
    (N := reducedChainsPart R D p (i + 1)) _ j v

/-- The coefficients of the image of a basis vector under the map from height `i` to height
`i + 1`: at a state of the same degree, the entry of the matrix of the reduced differential; at
a state of another degree, zero. -/
theorem reducedChainDifferential_single (i : ℤ)
    (x : {x : ReducedState D p // x.1.height = i})
    (y : {y : ReducedState D p // y.1.height = i + 1}) :
    coeff R D p (i + 1) (reducedChainDifferential R D p i (single R D p i x)) y =
      if x.1.1.qDegree = y.1.1.qDegree then (reducedIncidence D p x.1 y.1 : R) else 0 := by
  unfold single
  rw [reducedChainDifferential_ofPart R D p i _ (Pi.single (toGen D p i x) 1),
    coeff_ofPart R D p (i + 1) _ (Matrix.vecMulLinear _ _)]
  by_cases h : y.1.1.qDegree = x.1.1.qDegree
  · rw [dif_pos h, if_pos h.symm]
    change ∑ z : Gen D p i x.1.1.qDegree,
      (Pi.single (toGen D p i x) (1 : R) : Gen D p i x.1.1.qDegree → R) z *
        ((differentialCoeff D y.1.1 z.1 : ℤ) : R) = _
    rw [Finset.sum_eq_single (toGen D p i x), Pi.single_eq_same, one_mul]
    · rfl
    · intro z _ hz
      rw [Pi.single_eq_of_ne hz, zero_mul]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  · rw [dif_neg h, if_neg (Ne.symm h)]

/-- The maps of the reduced complex have degree zero: the image of a chain that is homogeneous
of degree `j` is homogeneous of degree `j`. -/
theorem reducedChainDifferential_mem_homogeneous (i j : ℤ) {f : reducedChains R D p i}
    (hf : f ∈ homogeneous R D p i j) :
    reducedChainDifferential R D p i f ∈ homogeneous R D p (i + 1) j := by
  obtain ⟨v, rfl⟩ := hf
  exact ⟨_, (reducedChainDifferential_ofPart R D p i j v).symm⟩

variable {D}

/-- For a planar diagram the map from height `i` to height `i + 1` is the restriction of the
differential of the reduced complex: the differential of a chain of height `i`, extended by
zero, is the extension by zero of its image in height `i + 1`. -/
theorem reducedDifferential_ofHeight (hD : D.IsPlanar) (i : ℤ) (f : reducedChains R D p i) :
    reducedDifferential R D p (ofHeight R D p i f) =
      ofHeight R D p (i + 1) (reducedChainDifferential R D p i f) := by
  classical
  have key : reducedDifferential R D p ∘ₗ ofHeight R D p i =
      ofHeight R D p (i + 1) ∘ₗ reducedChainDifferential R D p i := by
    refine DirectSum.linearMap_ext R fun j => LinearMap.ext fun v => funext fun y => ?_
    change reducedDifferential R D p (ofHeight R D p i (ofPart R D p i j v)) y =
      ofHeight R D p (i + 1) (reducedChainDifferential R D p i (ofPart R D p i j v)) y
    have h1 : ∀ x : ReducedState D p, ofHeight R D p i (ofPart R D p i j v) x =
        if h : x.1.height = i ∧ x.1.qDegree = j then v ⟨x.1, x.2, h⟩ else 0 := by
      intro x
      change (if h : x.1.height = i then coeff R D p i (ofPart R D p i j v) ⟨x, h⟩ else 0) = _
      by_cases hx : x.1.height = i
      · rw [dif_pos hx, coeff_ofPart]
        by_cases hq : x.1.qDegree = j
        · rw [dif_pos hq, dif_pos ⟨hx, hq⟩]
        · rw [dif_neg hq, dif_neg fun h => hq h.2]
      · rw [dif_neg hx, dif_neg fun h => hx h.1]
    rw [reducedDifferential_apply,
      ← Fintype.sum_subtype_add_sum_subtype
        (fun x : ReducedState D p => x.1.height = i ∧ x.1.qDegree = j)
        (fun x => ofHeight R D p i (ofPart R D p i j v) x *
          ((reducedIncidence D p x y : ℤ) : R))]
    have h2 : ∑ x : {x : ReducedState D p // ¬ (x.1.height = i ∧ x.1.qDegree = j)},
        ofHeight R D p i (ofPart R D p i j v) x.1 *
          ((reducedIncidence D p x.1 y : ℤ) : R) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [h1, dif_neg x.2, zero_mul]
    rw [h2, add_zero, reducedChainDifferential_ofPart]
    change _ = if h : y.1.height = i + 1 then coeff R D p (i + 1) _ ⟨y, h⟩ else 0
    by_cases hy : y.1.height = i + 1 ∧ y.1.qDegree = j
    · rw [dif_pos hy.1]
      erw [coeff_ofPart]
      rw [dif_pos hy.2]
      change _ = ∑ x : Gen D p i j, v x * ((differentialCoeff D y.1 x.1 : ℤ) : R)
      refine Fintype.sum_equiv
        ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
        _ _ fun x => ?_
      rw [h1, dif_pos x.2]
      rfl
    · have h0 : ∀ x : {x : ReducedState D p // x.1.height = i ∧ x.1.qDegree = j},
          reducedIncidence D p x.1 y = 0 := by
        intro x
        by_contra hne
        have h3 := reducedIncidence_ne_zero hD p hne
        exact hy ⟨by rw [h3.1, x.2.1], by rw [h3.2, x.2.2]⟩
      rw [Finset.sum_eq_zero fun x _ => by rw [h1, dif_pos x.2, h0 x, Int.cast_zero, mul_zero]]
      by_cases hy1 : y.1.height = i + 1
      · rw [dif_pos hy1]
        erw [coeff_ofPart]
        rw [dif_neg fun h => hy ⟨hy1, h⟩]
      · rw [dif_neg hy1]
  exact LinearMap.congr_fun key f

/-- For a planar diagram two consecutive maps of the reduced complex compose to zero. -/
theorem reducedChainDifferential_comp (hD : D.IsPlanar) (i : ℤ) :
    reducedChainDifferential R D p (i + 1) ∘ₗ reducedChainDifferential R D p i = 0 := by
  refine LinearMap.ext fun f => ofHeight_injective R D p (i + 1 + 1) ?_
  rw [LinearMap.comp_apply, ← reducedDifferential_ofHeight R p hD,
    ← reducedDifferential_ofHeight R p hD, LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun (reducedDifferential_comp_self R hD p) _

/-- The coefficient on the state `y` of height `i + 1` of the image, under the map of the reduced
complex of the Hopf link diagram, of the basis vector of the state `x` of height `i`. -/
def hopfCoeff (i : ℤ) (x : {x : ReducedState Example.hopf hopfArc // x.1.height = i})
    (y : {y : ReducedState Example.hopf hopfArc // y.1.height = i + 1}) : ℤ :=
  coeff ℤ Example.hopf hopfArc (i + 1) (reducedChainDifferential ℤ Example.hopf hopfArc i
    (single ℤ Example.hopf hopfArc i x)) y

set_option maxRecDepth 100000 in
/-- On the Hopf link diagram the map from height `0` to height `1` sends the state with both
circles labelled `1` to the sum of the two states of height `1` and kills the other state of
height `0`; the map from height `1` to height `2` sends the two states of height `1` to a state
of height `2`, with opposite signs. -/
theorem reducedChainDifferential_hopf :
    hopfCoeff 0 ⟨hopfGen 0, by decide⟩ ⟨hopfGen 2, by decide⟩ = 1 ∧
      hopfCoeff 0 ⟨hopfGen 0, by decide⟩ ⟨hopfGen 3, by decide⟩ = 1 ∧
      (∀ y, hopfCoeff 0 ⟨hopfGen 1, by decide⟩ y = 0) ∧
      hopfCoeff 1 ⟨hopfGen 2, by decide⟩ ⟨hopfGen 5, by decide⟩ = 1 ∧
      hopfCoeff 1 ⟨hopfGen 3, by decide⟩ ⟨hopfGen 5, by decide⟩ = -1 ∧
      hopfCoeff 1 ⟨hopfGen 2, by decide⟩ ⟨hopfGen 4, by decide⟩ = 0 := by
  have h01 : ∀ x y, hopfCoeff 0 x y =
      if x.1.1.qDegree = y.1.1.qDegree then (reducedIncidence Example.hopf hopfArc x.1 y.1 : ℤ)
      else 0 := reducedChainDifferential_single ℤ Example.hopf hopfArc 0
  have h12 : ∀ x y, hopfCoeff 1 x y =
      if x.1.1.qDegree = y.1.1.qDegree then (reducedIncidence Example.hopf hopfArc x.1 y.1 : ℤ)
      else 0 := reducedChainDifferential_single ℤ Example.hopf hopfArc 1
  simp only [h01, h12]
  decide +kernel

/-- On the Hopf link diagram the map that leaves height `0` is not zero: the differential goes
to the next height up, where the diagram has generators, and not down to height `-1`. -/
theorem reducedChainDifferential_hopf_ne_zero :
    reducedChainDifferential ℤ Example.hopf hopfArc 0 ≠ 0 := by
  intro h
  have h1 := reducedChainDifferential_hopf.1
  unfold hopfCoeff at h1
  rw [h, LinearMap.zero_apply, map_zero] at h1
  exact zero_ne_one h1

variable (D)

/-! ### The homology -/

/-- The extension by zero carries the chains of height `i` that are homogeneous of degree `j`
onto the chains of height `i` and degree `j - 1` of the reduced complex of all heights together:
a state of degree `j` in the cube has degree `j - 1` in the reduced complex, where the marked
circle is not counted. -/
theorem map_ofHeight_homogeneous (i j : ℤ) :
    (homogeneous R D p i j).map (ofHeight R D p i) = reducedPiece R D p i (j - 1) := by
  refine Submodule.ext fun g => ⟨?_, fun hg => ?_⟩
  · rintro ⟨f, hf, rfl⟩ x hx
    change (if h : x.1.height = i then coeff R D p i f ⟨x, h⟩ else 0) ≠ 0 at hx
    by_cases h : x.1.height = i
    · rw [dif_pos h] at hx
      refine ⟨h, ?_⟩
      by_contra hq
      exact hx ((mem_homogeneous_iff R D p i j f).1 hf ⟨x, h⟩ fun h' => hq (by rw [h']))
    · rw [dif_neg h] at hx
      exact absurd rfl hx
  · have h1 : coeff R D p i ((coeffEquiv R D p i).symm fun x => g x.1) = fun x => g x.1 :=
      (coeffEquiv R D p i).apply_symm_apply _
    refine ⟨(coeffEquiv R D p i).symm fun x => g x.1, ?_, ?_⟩
    · refine (mem_homogeneous_iff R D p i j _).2 fun x hx => ?_
      rw [h1]
      by_contra h0
      exact hx (by have := (hg x.1 h0).2; omega)
    · funext x
      change (if h : x.1.height = i then
        coeff R D p i ((coeffEquiv R D p i).symm fun x => g x.1) ⟨x, h⟩ else 0) = g x
      by_cases h : x.1.height = i
      · rw [dif_pos h, h1]
      · rw [dif_neg h]
        by_contra h0
        exact h (hg x (Ne.symm h0)).1

variable {D}

/-- For a planar diagram the extension by zero carries the cycles of height `i` that are
homogeneous of degree `j` onto the cycles of height `i` and degree `j - 1` of the reduced complex
of all heights together. -/
theorem map_ofHeight_ker_inf_homogeneous (hD : D.IsPlanar) (i j : ℤ) :
    (LinearMap.ker (reducedChainDifferential R D p i) ⊓ homogeneous R D p i j).map
        (ofHeight R D p i) =
      LinearMap.ker (reducedDifferential R D p) ⊓ reducedPiece R D p i (j - 1) := by
  refine Submodule.ext fun g => ⟨?_, fun hg => ?_⟩
  · rintro ⟨f, hf, rfl⟩
    have hf1 : reducedChainDifferential R D p i f = 0 := LinearMap.mem_ker.1 hf.1
    refine Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 ?_, ?_⟩
    · rw [reducedDifferential_ofHeight R p hD, hf1, map_zero]
    · rw [← map_ofHeight_homogeneous]
      exact ⟨f, hf.2, rfl⟩
  · have hg1 : reducedDifferential R D p g = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hg).1
    have hg2 := (Submodule.mem_inf.1 hg).2
    rw [← map_ofHeight_homogeneous] at hg2
    obtain ⟨f, hf, rfl⟩ := hg2
    refine ⟨f, Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 ?_, hf⟩, rfl⟩
    rw [reducedDifferential_ofHeight R p hD] at hg1
    exact ofHeight_injective R D p (i + 1) (hg1.trans (map_zero _).symm)

/-- For a planar diagram the extension by zero carries the images of the homogeneous chains of
height `i` and degree `j` onto the boundaries of the chains of height `i` and degree `j - 1` of
the reduced complex of all heights together. -/
theorem map_ofHeight_map_homogeneous (hD : D.IsPlanar) (i j : ℤ) :
    ((homogeneous R D p i j).map (reducedChainDifferential R D p i)).map
        (ofHeight R D p (i + 1)) =
      (reducedPiece R D p i (j - 1)).map (reducedDifferential R D p) := by
  rw [← map_ofHeight_homogeneous, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun f => (reducedDifferential_ofHeight R p hD i f).symm

/-- The complex computes the reduced Khovanov homology.  For a planar diagram with the
orientation `o`, with `n₊` positive and `n₋` negative crossings, the homology of the reduced
complex in height `h + 1` and degree `j`, that is the cycles of height `h + 1` that are
homogeneous of degree `j` modulo the images of the homogeneous chains of height `h` and degree
`j`, is the group `KhovanovB.reducedHomology` of homological degree `h + 1 - n₋` and quantum
degree `j - 1 + n₊ - 2 n₋`. -/
theorem nonempty_reducedHomology_linearEquiv (hD : D.IsPlanar) (o : D.Orientation) (h j : ℤ) :
    Nonempty (reducedHomology R D o p
        (h + 1 - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
        (j - 1 + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) ≃ₗ[R]
      ↥(LinearMap.ker (reducedChainDifferential R D p (h + 1)) ⊓ homogeneous R D p (h + 1) j) ⧸
        ((homogeneous R D p h j).map (reducedChainDifferential R D p h)).comap
          (LinearMap.ker (reducedChainDifferential R D p (h + 1)) ⊓
            homogeneous R D p (h + 1) j).subtype) := by
  change Nonempty (reducedBracketHomology R D p
      (h + 1 - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card +
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j - 1 + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) ≃ₗ[R] _)
  rw [sub_add_cancel, show j - 1 +
      ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℤ) -
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
      (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
      2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = j - 1 by ring]
  change Nonempty ((↥(LinearMap.ker (reducedDifferential R D p) ⊓
      reducedPiece R D p (h + 1) (j - 1)) ⧸
    ((reducedPiece R D p (h + 1 - 1) (j - 1)).map (reducedDifferential R D p)).comap
      (LinearMap.ker (reducedDifferential R D p) ⊓
        reducedPiece R D p (h + 1) (j - 1)).subtype) ≃ₗ[R] _)
  rw [add_sub_cancel_right]
  let A := LinearMap.ker (reducedChainDifferential R D p (h + 1)) ⊓ homogeneous R D p (h + 1) j
  let e : ↥A ≃ₗ[R]
      ↥(LinearMap.ker (reducedDifferential R D p) ⊓ reducedPiece R D p (h + 1) (j - 1)) :=
    (Submodule.equivMapOfInjective (ofHeight R D p (h + 1))
      (ofHeight_injective R D p (h + 1)) A).trans
      (LinearEquiv.ofEq _ _ (map_ofHeight_ker_inf_homogeneous R p hD (h + 1) j))
  refine ⟨(Submodule.Quotient.equiv _ _ e ?_).symm⟩
  refine Submodule.ext fun g => ⟨?_, fun hg => ?_⟩
  · rintro ⟨a, ha, rfl⟩
    change ofHeight R D p (h + 1) a.1 ∈
      (reducedPiece R D p h (j - 1)).map (reducedDifferential R D p)
    rw [← map_ofHeight_map_homogeneous R p hD]
    exact ⟨a.1, ha, rfl⟩
  · change g.1 ∈ (reducedPiece R D p h (j - 1)).map (reducedDifferential R D p) at hg
    rw [← map_ofHeight_map_homogeneous R p hD] at hg
    obtain ⟨b, hb, hbg⟩ := hg
    obtain ⟨a, rfl⟩ := e.surjective g
    have hab : b = a.1 := ofHeight_injective R D p (h + 1) hbg
    refine ⟨a, ?_, rfl⟩
    change a.1 ∈ (homogeneous R D p h j).map (reducedChainDifferential R D p h)
    rwa [← hab]

/-! ### Diagrams without crossings -/

section Unlink

open LaurentPolynomial

/-- Every enhanced state of a diagram without crossings has height `0`. -/
theorem height_unlink (k : ℕ) (x : EnhancedState (Example.unlink k)) : x.height = 0 :=
  congrArg Nat.cast (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => c.elim0))

/-- A diagram without crossings has a single chain group, the one of height `0`. -/
theorem subsingleton_reducedChains_unlink (k : ℕ) (p : (Example.unlink k).Edge) {i : ℤ}
    (hi : i ≠ 0) : Subsingleton (reducedChains R (Example.unlink k) p i) := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact subsingleton_reducedChains_of_neg R (Example.unlink k) p h
  · exact subsingleton_reducedChains_of_gt R (Example.unlink k) p h

/-- The sum of the monomials `q ^ degree` over the enhanced states of `k + 1` disjoint circles
whose marked circle is labelled `v₊` is `q (q + q⁻¹) ^ k`. -/
theorem sum_T_qDegree_unlink (k : ℕ) (p : (Example.unlink (k + 1)).Edge) :
    ∑ x : ReducedState (Example.unlink (k + 1)) p, (T x.1.qDegree : ℤ[T;T⁻¹]) =
      T 1 * (T 1 + T (-1)) ^ k := by
  have hu : ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hu' : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [IsUnit.unit_spec, ← T_add]
    simp
  have h := sum_reducedState_eq_jones (Example.unlink (k + 1))
    (Example.unlinkOrientation (k + 1) fun _ => true) p
  rw [LinkPoly.JonesSanity.jones_unlink] at h
  have hn := nNeg_unlink (k + 1) (Example.unlinkOrientation (k + 1) fun _ => true)
  have hp := nPos_unlink (k + 1) (Example.unlinkOrientation (k + 1) fun _ => true)
  unfold nNeg at hn
  unfold nPos at hp
  rw [hn, hp] at h
  have h2 : eval₂ C (-(isUnit_T (R := ℤ) 1).unit) ((-T 1 - T (-1)) ^ k) =
      (T 1 + T (-1) : ℤ[T;T⁻¹]) ^ k := by
    rw [map_pow, map_sub, map_neg, eval₂_T, eval₂_T]
    congr 1
    simp only [zpow_one, zpow_neg, Units.val_neg, inv_neg, hu, hu']
    ring
  rw [h2] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [height_unlink, sub_zero, Int.negOnePow_zero, Units.val_one, one_smul, ← T_add]
  congr 1
  ring

/-- **Disjoint circles.**  The chain group of `k + 1` disjoint circles has the graded dimension
`q (q + q⁻¹) ^ k` of `V ⊗ ⋯ ⊗ V ⊗ V / ⟨v₋⟩`, with `k` factors `V` of graded dimension `q + q⁻¹`
and the factor `V / ⟨v₋⟩` of the marked circle, of graded dimension `q`: the sum over all
degrees `j` of the dimension of the part of degree `j`, times `q ^ j`, is `q (q + q⁻¹) ^ k`. -/
theorem finsum_finrank_reducedChainsPart_unlink (K : Type*) [Field K] (k : ℕ)
    (p : (Example.unlink (k + 1)).Edge) :
    ∑ᶠ j : ℤ, Module.finrank K (reducedChainsPart K (Example.unlink (k + 1)) p 0 j) •
        (T j : ℤ[T;T⁻¹]) = T 1 * (T 1 + T (-1)) ^ k := by
  rw [← sum_T_qDegree_unlink k p]
  have hc : ∀ j : ℤ, Module.finrank K (reducedChainsPart K (Example.unlink (k + 1)) p 0 j) =
      Nat.card {x : ReducedState (Example.unlink (k + 1)) p // x.1.qDegree = j} := by
    intro j
    rw [finrank_reducedChainsPart, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x =>
      ⟨fun h => h.2, fun h => ⟨height_unlink (k + 1) x.1, h⟩⟩)
  simp only [hc]
  exact EulerPoincare.finsum_card_fiber_smul
    (fun x : ReducedState (Example.unlink (k + 1)) p => x.1.qDegree)
    (fun j : ℤ => (T j : ℤ[T;T⁻¹]))

/-- **Disjoint circles, on the chain group.**  The homogeneous chains of the chain group of
`k + 1` disjoint circles have the dimensions of `V ⊗ ⋯ ⊗ V ⊗ V / ⟨v₋⟩`: the sum over all degrees
`j` of the dimension of the space of the homogeneous chains of degree `j`, times `q ^ j`, is
`q (q + q⁻¹) ^ k`. -/
theorem finsum_finrank_homogeneous_unlink (K : Type*) [Field K] (k : ℕ)
    (p : (Example.unlink (k + 1)).Edge) :
    ∑ᶠ j : ℤ, Module.finrank K (homogeneous K (Example.unlink (k + 1)) p 0 j) •
        (T j : ℤ[T;T⁻¹]) = T 1 * (T 1 + T (-1)) ^ k := by
  simp only [finrank_homogeneous]
  exact finsum_finrank_reducedChainsPart_unlink K k p

/-- The chain group of `k + 1` disjoint circles has rank `2 ^ k`: the rank of the tensor product
of `k` factors `V` of rank two and the factor `V / ⟨v₋⟩` of rank one. -/
theorem finrank_reducedChains_unlink (K : Type*) [Field K] (k : ℕ)
    (p : (Example.unlink (k + 1)).Edge) :
    Module.finrank K (reducedChains K (Example.unlink (k + 1)) p 0) = 2 ^ k := by
  rw [finrank_reducedChains]
  have h := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) (sum_T_qDegree_unlink k p)
  rw [map_sum, map_mul, map_pow, map_add] at h
  simp only [eval₂_T, one_zpow, Units.val_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, one_mul] at h
  have h3 : Fintype.card {x : ReducedState (Example.unlink (k + 1)) p // x.1.height = 0} =
      Fintype.card (ReducedState (Example.unlink (k + 1)) p) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun x => height_unlink (k + 1) x.1)
  rw [h3]
  have h4 : ((Fintype.card (ReducedState (Example.unlink (k + 1)) p) : ℕ) : ℤ) =
      ((2 ^ k : ℕ) : ℤ) := by
    rw [h]
    norm_num
  exact_mod_cast h4

/-- The chain group of the round circle has rank one: the factor `V` of the only circle is
replaced by `V / ⟨v₋⟩`. -/
theorem finrank_reducedChains_unknot :
    Module.finrank ℚ (reducedChains ℚ Example.unknot unknotArc 0) = 1 :=
  (finrank_reducedChains_unlink ℚ 0 unknotArc).trans (pow_zero 2)

set_option maxRecDepth 100000 in
/-- The only enhanced state of the round circle whose circle is labelled `v₊` has degree `1`. -/
theorem qDegree_unknot (x : ReducedState Example.unknot unknotArc) : x.1.qDegree = 1 := by
  revert x
  decide +kernel

set_option maxRecDepth 100000 in
/-- The round circle: the part of degree `1` of the chain group has rank one, spanned by the
class of `v₊` in `V / ⟨v₋⟩`, and the part of degree `-1`, the degree of `v₋`, is zero. -/
theorem finrank_reducedChainsPart_unknot :
    Module.finrank ℚ (reducedChainsPart ℚ Example.unknot unknotArc 0 1) = 1 ∧
      Module.finrank ℚ (reducedChainsPart ℚ Example.unknot unknotArc 0 (-1)) = 0 := by
  simp only [finrank_reducedChainsPart]
  decide +kernel

/-- The round circle, on the chain group: the homogeneous chains of degree `1` form a line,
spanned by the class of `v₊` in `V / ⟨v₋⟩`, and there is no homogeneous chain of degree `-1`,
the degree of `v₋`, but zero. -/
theorem finrank_homogeneous_unknot :
    Module.finrank ℚ (homogeneous ℚ Example.unknot unknotArc 0 1) = 1 ∧
      Module.finrank ℚ (homogeneous ℚ Example.unknot unknotArc 0 (-1)) = 0 := by
  simp only [finrank_homogeneous]
  exact finrank_reducedChainsPart_unknot

/-- Every chain of the round circle is homogeneous of degree `1`: the chain group is spanned by
the class of `v₊` in `V / ⟨v₋⟩`, which keeps its degree `1`, and the class of `v₋`, of degree
`-1`, is zero. -/
theorem reducedChains_unknot_homogeneous :
    ∀ f : reducedChains ℚ Example.unknot unknotArc 0,
      f ∈ homogeneous ℚ Example.unknot unknotArc 0 1 :=
  fun f => (mem_homogeneous_iff ℚ Example.unknot unknotArc 0 1 f).2
    fun x hx => absurd (qDegree_unknot x.1) hx

set_option maxRecDepth 100000 in
/-- Two disjoint circles, marked on the first: the chain group `V ⊗ V / ⟨v₋⟩` has graded
dimension `q ^ 2 + 1`. -/
theorem finrank_reducedChainsPart_unlinkTwo :
    Module.finrank ℚ (reducedChainsPart ℚ (Example.unlink 2) unlinkTwoArc 0 2) = 1 ∧
      Module.finrank ℚ (reducedChainsPart ℚ (Example.unlink 2) unlinkTwoArc 0 0) = 1 ∧
      Module.finrank ℚ (reducedChainsPart ℚ (Example.unlink 2) unlinkTwoArc 0 (-2)) = 0 := by
  simp only [finrank_reducedChainsPart]
  decide +kernel

/-- Two disjoint circles, marked on the first, on the chain group: the homogeneous chains form a
line in each of the degrees `2` and `0`, and there is none in degree `-2` but zero. -/
theorem finrank_homogeneous_unlinkTwo :
    Module.finrank ℚ (homogeneous ℚ (Example.unlink 2) unlinkTwoArc 0 2) = 1 ∧
      Module.finrank ℚ (homogeneous ℚ (Example.unlink 2) unlinkTwoArc 0 0) = 1 ∧
      Module.finrank ℚ (homogeneous ℚ (Example.unlink 2) unlinkTwoArc 0 (-2)) = 0 := by
  simp only [finrank_homogeneous]
  exact finrank_reducedChainsPart_unlinkTwo

end Unlink

/-! ### The graded Euler characteristic -/

section Euler

open LaurentPolynomial

/-- The enhanced states of a given height and degree whose marked circle is labelled `v₊`,
counted in two ways. -/
theorem natCard_stateDegree_eq (q : ℤ × ℤ) :
    Nat.card {x : ReducedState D p // (x.1.height, x.1.qDegree) = q} =
      Fintype.card {x : ReducedState D p // x.1.height = q.1 ∧ x.1.qDegree = q.2} := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => Prod.ext_iff)

/-- **The graded Euler characteristic of the reduced complex is the Jones polynomial.**  For an
oriented diagram with `n₊` positive and `n₋` negative crossings, give the chains of height `i`
and degree `j` the homological degree `i - n₋` and the degree `j - 1 + n₊ - 2 n₋`, the shifts of
Khovanov homology, the label `v₊` of the marked circle being no longer counted.  Then over a
field the alternating sum of the graded dimensions of the chain groups is the Jones polynomial
of the diagram, with value one on the unknot, with `-q` substituted for `t ^ (1 / 2)`. -/
theorem finsum_negOnePow_finrank_reducedChainsPart_eq_jones (K : Type*) [Field K] (D : PD)
    (o : D.Orientation) (p : D.Edge) :
    ∑ᶠ q : ℤ × ℤ, Module.finrank K (reducedChainsPart K D p q.1 q.2) •
        ((((q.1 - nNeg D o).negOnePow : ℤˣ) : ℤ) •
          (T (q.2 - 1 + nPos D o - 2 * nNeg D o) : ℤ[T;T⁻¹])) =
      eval₂ C (-(isUnit_T (R := ℤ) 1).unit) (LinkPoly.jones D o) := by
  rw [← sum_reducedState_eq_jones D o p]
  simp only [finrank_reducedChainsPart, ← natCard_stateDegree_eq]
  exact EulerPoincare.finsum_card_fiber_smul
    (fun x : ReducedState D p => (x.1.height, x.1.qDegree))
    (fun q : ℤ × ℤ => (((q.1 - nNeg D o).negOnePow : ℤˣ) : ℤ) •
      (T (q.2 - 1 + nPos D o - 2 * nNeg D o) : ℤ[T;T⁻¹]))

/-- **The graded Euler characteristic, on the chain groups.**  For an oriented diagram with
`n₊` positive and `n₋` negative crossings, give the homogeneous chains of height `i` and degree
`j` the homological degree `i - n₋` and the degree `j - 1 + n₊ - 2 n₋`.  Then over a field the
alternating sum of the dimensions of the spaces of homogeneous chains of the chain groups of the
reduced complex is the Jones polynomial of the diagram, with value one on the unknot, with `-q`
substituted for `t ^ (1 / 2)`. -/
theorem finsum_negOnePow_finrank_homogeneous_eq_jones (K : Type*) [Field K] (D : PD)
    (o : D.Orientation) (p : D.Edge) :
    ∑ᶠ q : ℤ × ℤ, Module.finrank K (homogeneous K D p q.1 q.2) •
        ((((q.1 - nNeg D o).negOnePow : ℤˣ) : ℤ) •
          (T (q.2 - 1 + nPos D o - 2 * nNeg D o) : ℤ[T;T⁻¹])) =
      eval₂ C (-(isUnit_T (R := ℤ) 1).unit) (LinkPoly.jones D o) := by
  simp only [finrank_homogeneous]
  exact finsum_negOnePow_finrank_reducedChainsPart_eq_jones K D o p

end Euler

end ReducedComplexSanity

end KhovanovB
