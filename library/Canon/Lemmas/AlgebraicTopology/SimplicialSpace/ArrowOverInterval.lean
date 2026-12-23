/-
The nerve of the topological category with the unit interval as its space of objects and one
arrow beside the identities: a simplicial space that is Segal strictly and not up to homotopy.
-/
import Canon.Lemmas.AlgebraicTopology.SimplicialSpace.ConstantPaths
import Mathlib.Topology.Order.ProjIcc

/-!
# An arrow over the interval

Let `C` be the topological category whose space of objects is the unit interval `[0, 1]` and
whose arrows are the identities and one more arrow `e`, from `0` to `1`.  A chain of `n`
composable arrows of `C` is a sequence `x_0, …, x_n` of points of the interval that is constant,
or is monotone with values in `{0, 1}`; so the nerve of `C` is a simplicial subspace of the
simplicial space `n ↦ [0, 1]^{n+1}`, with levels `[0, 1] ⊔ {1, …, n}`.

The nerve is Segal in the strict sense: the map from `X_{n+1}` to the fibre product
`X_1 ×_{X_0} ⋯ ×_{X_0} X_1` is a homeomorphism.  It is not a Segal space: the homotopy fibre
product `X_1 ×ʰ_{X_0} X_1` has the point `(e, e, γ)`, with `γ` a path from the target `1` of `e`
to its source `0`, and no point of its path component comes from `X_2`, as no 2-simplex has both
its short edges equal to `e`.  So the Segal condition of a Segal space, which asks for homotopy
fibre products, is not the condition on the strict ones.

## Main definitions

* `CategoryTheory.SimplicialObject.ArrowChain`: the simplices of the nerve.
* `CategoryTheory.SimplicialObject.arrowChains`: the nerve, a simplicial space.
* `CategoryTheory.SimplicialObject.arrowOverInterval`: its coreflection into Delta-generated
  spaces.

## Main statements

* `CategoryTheory.SimplicialObject.ArrowChain.isHomeomorph_spine`: the strict Segal maps of the
  nerve are homeomorphisms.
* `CategoryTheory.SimplicialObject.not_isSegalSpace_arrowOverInterval`: the nerve is not a Segal
  space.
-/

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

namespace CategoryTheory.SimplicialObject

/-- The `n`-simplices of the nerve of the arrow over the interval: the sequences `x_0, …, x_n` of
points of the unit interval that are constant, or monotone with values in `{0, 1}`. -/
def ArrowChain (n : ℕ) : Type :=
  {x : Fin (n + 1) → I // (∀ i j, x i = x j) ∨ (Monotone x ∧ ∀ i, x i = 0 ∨ x i = 1)}

namespace ArrowChain

variable {m n : ℕ}

/-- The chains of arrows carry the topology of a subspace of the cube. -/
instance : TopologicalSpace (ArrowChain n) := instTopologicalSpaceSubtype

/-- A monotone map `[m] → [n]` pulls the `n`-simplices back to `m`-simplices. -/
def pull (φ : Fin (m + 1) →o Fin (n + 1)) (x : ArrowChain n) : ArrowChain m :=
  ⟨x.1 ∘ φ, x.2.imp (fun h _ _ => h _ _) fun h => ⟨h.1.comp φ.monotone, fun _ => h.2 _⟩⟩

/-- Pulling simplices back along a monotone map is continuous. -/
theorem continuous_pull (φ : Fin (m + 1) →o Fin (n + 1)) : Continuous (pull φ) :=
  Continuous.subtype_mk (f := fun x : ArrowChain n => x.1 ∘ φ)
    (continuous_pi fun i => (continuous_apply (φ i)).comp continuous_subtype_val) _

/-- The arrow `e` from `0` to `1`. -/
def arrow : ArrowChain 1 :=
  ⟨![0, 1], Or.inr ⟨Fin.monotone_iff_le_succ.2 fun i => by
    fin_cases i
    exact zero_le_one, fun i => by fin_cases i <;> simp⟩⟩

/-- The length of an edge: its end minus its start, `1` for the arrow `e` and `0` for the
identities. -/
def gap (x : ArrowChain 1) : ℝ :=
  (x.1 1 : ℝ) - (x.1 0 : ℝ)

/-- The length of an edge is a continuous function of the edge. -/
theorem continuous_gap : Continuous gap :=
  (continuous_subtype_val.comp ((continuous_apply 1).comp continuous_subtype_val)).sub
    (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val))

/-- The arrow `e` has length `1`. -/
theorem gap_arrow : gap arrow = 1 := by
  simp [gap, arrow]

/-- The length of an edge is `0` or `1`. -/
theorem gap_eq_zero_or_one (x : ArrowChain 1) : gap x = 0 ∨ gap x = 1 := by
  rcases x.2 with h | ⟨hm, hv⟩
  · exact Or.inl (by simp [gap, h 1 0])
  · rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1
    · exact Or.inl (by simp [gap, h0, h1])
    · exact Or.inr (by simp [gap, h0, h1])
    · have := hm (show (0 : Fin 2) ≤ 1 by decide)
      rw [h0, h1] at this
      exact absurd this (by simp)
    · exact Or.inl (by simp [gap, h0, h1])

/-- The length of an edge is constant along a path of edges: the arrow `e` is an isolated point
of the space of edges. -/
theorem gap_eq_of_joined {x y : ArrowChain 1} (h : Joined x y) : gap x = gap y := by
  obtain ⟨γ⟩ := h
  by_contra hne
  have hI : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  have hc : Continuous fun t => gap (γ t) := continuous_gap.comp γ.continuous
  have hmem : (1 / 2 : ℝ) ∈ Set.range fun t => gap (γ t) := by
    rcases gap_eq_zero_or_one x with hx | hx <;> rcases gap_eq_zero_or_one y with hy | hy
    · exact absurd (hx.trans hy.symm) hne
    · refine intermediate_value_univ (0 : I) 1 hc ?_
      simp only [γ.source, γ.target, hx, hy, Set.mem_Icc]
      norm_num
    · refine intermediate_value_univ (1 : I) 0 hc ?_
      simp only [γ.source, γ.target, hx, hy, Set.mem_Icc]
      norm_num
    · exact absurd (hx.trans hy.symm) hne
  obtain ⟨t, ht⟩ := hmem
  rcases gap_eq_zero_or_one (γ t) with h | h <;> simp only [h] at ht <;> norm_num at ht

/-- The start of an edge is at most its end. -/
theorem start_le_end (x : ArrowChain 1) : x.1 0 ≤ x.1 1 := by
  rcases x.2 with h | ⟨hm, -⟩
  · exact (h 0 1).le
  · exact hm (by decide)

/-- An edge that is not an identity is the arrow `e`, from `0` to `1`. -/
theorem start_eq_zero_and_end_eq_one {x : ArrowChain 1} (h : x.1 0 ≠ x.1 1) :
    x.1 0 = 0 ∧ x.1 1 = 1 := by
  rcases x.2 with hc | ⟨hm, hv⟩
  · exact absurd (hc 0 1) h
  · have hle := hm (show (0 : Fin 2) ≤ 1 by decide)
    rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1
    · exact absurd (h0.trans h1.symm) h
    · exact ⟨h0, h1⟩
    · rw [h0, h1] at hle
      exact absurd hle (by simp)
    · exact absurd (h0.trans h1.symm) h

/-- The space of chains of arrows is Hausdorff. -/
instance : T2Space (ArrowChain n) :=
  inferInstanceAs (T2Space (Subtype _))

/-- The chains form a closed subset of the cube. -/
theorem isClosed_setOf : IsClosed {x | (∀ i j, (x : Fin (n + 1) → I) i = x j) ∨
    (Monotone x ∧ ∀ i, x i = 0 ∨ x i = 1)} := by
  have h₁ : IsClosed {x | ∀ i j, (x : Fin (n + 1) → I) i = x j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_apply i) (continuous_apply j)
  have h₂ : IsClosed {x | Monotone (x : Fin (n + 1) → I)} := by
    simp only [Fin.monotone_iff_le_succ, Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_apply i.castSucc) (continuous_apply i.succ)
  have h₃ : IsClosed {x | ∀ i, (x : Fin (n + 1) → I) i = 0 ∨ x i = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)
  exact h₁.union (h₂.inter h₃)

/-- The space of chains of arrows is compact. -/
instance : CompactSpace (ArrowChain n) :=
  isCompact_iff_compactSpace.mp isClosed_setOf.isCompact

/-- The strict Segal map: an `(n + 1)`-simplex gives the chain of its `n + 1` short edges, a
point of the fibre product `X_1 ×_{X_0} ⋯ ×_{X_0} X_1`, in which the end of each edge is the
start of the next one. -/
def spine (n : ℕ) (x : ArrowChain (n + 1)) :
    {e : Fin (n + 1) → ArrowChain 1 // ∀ i : Fin n, (e i.castSucc).1 1 = (e i.succ).1 0} :=
  ⟨fun i => pull (mkOfSucc i).toOrderHom x, fun i =>
    congrArg x.1 (Fin.succ_castSucc i)⟩

/-- The strict Segal map is continuous. -/
theorem continuous_spine (n : ℕ) : Continuous (spine n) :=
  Continuous.subtype_mk (continuous_pi fun _ => continuous_pull _) _

/-- The strict Segal map is injective: a simplex is determined by its short edges. -/
theorem injective_spine (n : ℕ) : Function.Injective (spine n) := fun x y h => by
  have key : ∀ i : Fin (n + 1), pull (mkOfSucc i).toOrderHom x = pull (mkOfSucc i).toOrderHom y :=
    fun i => congrFun (congrArg Subtype.val h) i
  refine Subtype.ext (funext fun j => ?_)
  induction j using Fin.cases with
  | zero => exact congrFun (congrArg Subtype.val (key 0)) 0
  | succ i => exact congrFun (congrArg Subtype.val (key i)) 1

/-- The strict Segal map is surjective: every chain of edges in which each edge ends where the next
one starts is the chain of short edges of a simplex. -/
theorem surjective_spine (n : ℕ) : Function.Surjective (spine n) := by
  rintro ⟨e, he⟩
  let x : Fin (n + 2) → I := Fin.cases ((e 0).1 0) fun i => (e i).1 1
  have hstart : ∀ i : Fin (n + 1), x i.castSucc = (e i).1 0 := fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ k => exact he k
  have hend : ∀ i : Fin (n + 1), x i.succ = (e i).1 1 := fun i => rfl
  have hx : (∀ i j, x i = x j) ∨ (Monotone x ∧ ∀ i, x i = 0 ∨ x i = 1) := by
    by_cases hE : ∀ i, (e i).1 0 = (e i).1 1
    · have h0 : ∀ j, x j = x 0 := fun j => by
        induction j using Fin.induction with
        | zero => rfl
        | succ i ih => rw [hend, ← hE, ← hstart, ih]
      exact Or.inl fun i j => (h0 i).trans (h0 j).symm
    · obtain ⟨k, hk⟩ := not_forall.1 hE
      obtain ⟨hk0, hk1⟩ := start_eq_zero_and_end_eq_one hk
      have hm : Monotone x := Fin.monotone_iff_le_succ.2 fun i => by
        rw [hstart, hend]
        exact start_le_end (e i)
      refine Or.inr ⟨hm, fun j => ?_⟩
      by_cases hj : j ≤ k.castSucc
      · refine Or.inl (le_antisymm ?_ (unitInterval.nonneg _))
        rw [← hk0, ← hstart]
        exact hm hj
      · refine Or.inr (le_antisymm (unitInterval.le_one _) ?_)
        rw [← hk1, ← hend]
        exact hm (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hj))
  refine ⟨⟨x, hx⟩, Subtype.ext (funext fun i => Subtype.ext (funext fun t => ?_))⟩
  fin_cases t
  · exact hstart i
  · exact hend i

/-- **The arrow over the interval is Segal in the strict sense**: the map from the space of
`(n + 1)`-simplices to the fibre product `X_1 ×_{X_0} ⋯ ×_{X_0} X_1` of `n + 1` copies of the
space of edges is a homeomorphism. -/
theorem isHomeomorph_spine (n : ℕ) : IsHomeomorph (spine n) :=
  isHomeomorph_iff_continuous_bijective.2
    ⟨continuous_spine n, injective_spine n, surjective_spine n⟩

end ArrowChain

/-- The nerve of the arrow over the interval, a simplicial space. -/
def arrowChains : SimplicialObject TopCat.{0} where
  obj k := TopCat.of (ArrowChain k.unop.len)
  map f := TopCat.ofHom ⟨ArrowChain.pull f.unop.toOrderHom, ArrowChain.continuous_pull _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The nerve of the arrow over the interval with the levels coreflected into Delta-generated
spaces, a simplicial space. -/
abbrev arrowOverInterval : SimplicialObject TopCat.{0} :=
  arrowChains ⋙ TopCat.toDeltaGenerated ⋙ DeltaGenerated.deltaGeneratedToTop

/-- **The arrow over the interval is not a Segal space.**  The homotopy fibre product
`X_1 ×ʰ_{X_0} X_1` has the point `(e, e, γ)`, where `γ` is the path `t ↦ 1 - t` from the target
of `e` to its source.  A 2-simplex whose Segal image lies in the path component of this point
has both its short edges in the path component of `e`, so both of length `1`; but the two
lengths add up to `x_2 - x_0 ≤ 1`. -/
theorem not_isSegalSpace_arrowOverInterval : ¬ arrowOverInterval.IsSegalSpace := fun h => by
  have hI : DeltaGeneratedSpace I :=
    ((isQuotientMap_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
      (Homeomorph.funUnique (Fin 1) ℝ).isQuotientMap).isGeneratedBy
  let g : I → ArrowChain 0 := fun t => ⟨fun _ => σ t, Or.inl fun _ _ => rfl⟩
  have hg : Continuous g := Continuous.subtype_mk (continuous_pi fun _ => continuous_symm) _
  let γ : C(I, arrowOverInterval _⦋0⦌) :=
    ⟨g, (Topology.IsGeneratedBy.equiv_symm_comp_continuous_iff (X := fun n => Fin n → ℝ)
      (Y := I) g).2 hg⟩
  let e : arrowOverInterval _⦋1⦌ := ArrowChain.arrow
  have hP0 : γ 0 = arrowOverInterval.δ 0 e := by
    show g 0 = ArrowChain.pull (SimplexCategory.δ 0).toOrderHom ArrowChain.arrow
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    simp [g, ArrowChain.pull, ArrowChain.arrow, SimplexCategory.δ]
  have hP1 : γ 1 = arrowOverInterval.δ 1 e := by
    show g 1 = ArrowChain.pull (SimplexCategory.δ 1).toOrderHom ArrowChain.arrow
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    simp [g, ArrowChain.pull, ArrowChain.arrow, SimplexCategory.δ]
  let P : {p : (Fin 2 → arrowOverInterval _⦋1⦌) × (Fin 1 → C(I, arrowOverInterval _⦋0⦌)) //
      ∀ i : Fin 1, p.2 i 0 = arrowOverInterval.δ 0 (p.1 i.castSucc) ∧
        p.2 i 1 = arrowOverInterval.δ 1 (p.1 i.succ)} :=
    ⟨(fun _ => e, fun _ => γ), fun _ => ⟨hP0, hP1⟩⟩
  obtain ⟨a, ha⟩ := (h 1).1.2 (ZerothHomotopy.mk P)
  induction a with | mk s => ?_
  have hj := (Joined.map (Quotient.exact ha)
    (DeltaGenerated.coreflectorAdjunction.counit.app _).hom.continuous)
  have key : ∀ i : Fin 2, ArrowChain.gap (ArrowChain.pull (mkOfSucc i).toOrderHom s) = 1 :=
    fun i => by
      have h1 : Joined (X := arrowOverInterval _⦋1⦌) _ e :=
        Joined.map hj (f := fun p => p.1.1 i) (by fun_prop)
      exact (ArrowChain.gap_eq_of_joined (h1.map (DeltaGenerated.coreflectorAdjunction.counit.app
        (TopCat.of (ArrowChain 1))).hom.continuous)).trans ArrowChain.gap_arrow
  let x : ArrowChain 2 := s
  have h0 : ((x.1 1 : I) : ℝ) - (x.1 0 : ℝ) = 1 := key 0
  have h1 : ((x.1 2 : I) : ℝ) - (x.1 1 : ℝ) = 1 := key 1
  linarith [(x.1 2).2.2, (x.1 0).2.1]

end CategoryTheory.SimplicialObject
