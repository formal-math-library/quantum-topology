/-
Combinatorial Euler structures on finite CW complexes (Turaev).
-/
import Mathlib.Topology.CWComplex.Classical.Finite
import Canon.Lemmas.EulerStructure.CellPath

/-!
# Combinatorial Euler structures on a finite CW complex

Let `X` be a topological space carrying a finite CW structure, in Mathlib's form
`Topology.CWComplex (Set.univ : Set X)`.  Following Turaev, an *Euler chain* in `X` is a singular
1-chain whose boundary is the alternating sum, over all cells, of one point in each open cell.
Two Euler chains have a *quotient* in `H₁(X)`, and they define the same *Euler structure* when
this quotient is trivial.  The group `H₁(X)` acts on the set `Eul(X)` of Euler structures, and
the Euler structures of a cellular subdivision of `X` correspond to those of `X`.

Singular chains and homology are Mathlib's `AlgebraicTopology.singularChainComplexFunctor` and
`AlgebraicTopology.singularHomologyFunctor` with integer coefficients.  The group `H₁(X)` is
written additively, as in Mathlib, so the quotient is trivial when it is `0` and the action is
written `h +ᵥ e`.

## Main definitions

* `Topology.CWComplex.EulerChain X`: the Euler chains in `X`.
* `Topology.CWComplex.EulerChain.IsQuotient ξ η h`: the class `h` is the quotient `ξ / η`.
* `Topology.CWComplex.EulerStructure X`: the set `Eul(X)`, with the action of `H₁(X)`.
* `Topology.CWComplex.IsSubdivision cw' cw`: the CW structure `cw'` is a cellular subdivision of
  the CW structure `cw`.
* `Topology.CWComplex.EulerStructure.IsSubdivisionImage e e'`: the Euler structure `e'` of a
  cellular subdivision corresponds to the Euler structure `e`.
-/

universe u

open CategoryTheory

namespace Topology.CWComplex

/-- The alternating sum `∑ c, (-1) ^ dim c • f c` over all cells `c` of the finite CW complex
`X`, for a family `f` of elements of an abelian group indexed by the cells. -/
noncomputable def signedCellSum {X : Type u} [TopologicalSpace X]
    [cw : CWComplex (Set.univ : Set X)] {M : Type*} [AddCommGroup M]
    (f : (Σ n, cell (Set.univ : Set X) n) → M) : M :=
  ∑ᶠ c : Σ n, cell (Set.univ : Set X) n, ((-1) ^ c.1 : ℤ) • f c

/-- An Euler chain in a finite CW complex `X`: a singular 1-chain `chain` in `X` with integer
coefficients, together with a point `point c` in every open cell `c` of `X`, such that the
boundary of `chain` is the sum over all cells `c` of `(-1) ^ dim c` times the point `point c`
(as a singular 0-chain).

See more: turaev-surgery-formula-torsions-sw p.14 -/
structure EulerChain (X : Type u) [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
    [fin : Finite (Set.univ : Set X)] where
  /-- The singular 1-chain. -/
  chain : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 1
  /-- The point of each cell at which the boundary of the chain is supported. -/
  point : (Σ n, cell (Set.univ : Set X) n) → X
  /-- Every point lies in its open cell. -/
  point_mem : ∀ c, point c ∈ openCell c.1 c.2
  /-- The boundary of the chain is the alternating sum of the points. -/
  d_chain : ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom chain =
      signedCellSum fun c =>
        AlgebraicTopology.simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (point c))

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

/-- The class `h` in `H₁(X)` is the quotient `ξ / η` of the Euler chains `ξ` and `η`: for some
choice, for every cell `c`, of a path `γ c` inside the open cell `c` from the point of `ξ` to the
point of `η` (a singular 1-simplex, running from its vertex `0` to its vertex `1`), the singular
1-chain `ξ - η + ∑ c, (-1) ^ dim c • γ c` is a cycle and `h` is its homology class.  The group
`H₁(X)` is written additively, so the quotient is a difference. -/
def EulerChain.IsQuotient (ξ η : EulerChain X)
    (h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) : Prop :=
  ∃ γ : (Σ n, cell (Set.univ : Set X) n) → C(stdSimplex ℝ (Fin 2), X),
    (∀ c, Set.range (γ c) ⊆ openCell c.1 c.2) ∧
    (∀ c, γ c (stdSimplex.vertex 0) = ξ.point c) ∧
    (∀ c, γ c (stdSimplex.vertex 1) = η.point c) ∧
    ∃ z : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1,
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
          ξ.chain - η.chain + signedCellSum (fun c => AlgebraicTopology.simplexChain (γ c)) ∧
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = h

/-- The Euler chain `ξ + z` obtained by adding a singular 1-cycle `z` to the Euler chain `ξ`;
it has the same points as `ξ`. -/
noncomputable def EulerChain.addCycle (ξ : EulerChain X)
    (z : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1) : EulerChain X :=
  { ξ with
    chain := ξ.chain + ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z
    d_chain := by
      rw [map_add, ξ.d_chain, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        HomologicalComplex.iCycles_d]
      simp }

/-- Adding the same cycle to two Euler chains with trivial quotient gives Euler chains with
trivial quotient. -/
theorem EulerChain.IsQuotient.addCycle {ξ η : EulerChain X} (hq : ξ.IsQuotient η 0)
    (z : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1) :
    (ξ.addCycle z).IsQuotient (η.addCycle z) 0 := by
  obtain ⟨γ, h1, h2, h3, w, h4, h5⟩ := hq
  refine ⟨γ, h1, h2, h3, w, ?_, h5⟩
  rw [h4]
  show _ = ξ.chain + _ - (η.chain + _) + _
  rw [add_sub_add_right_eq_sub]

variable (X) in
/-- The set `Eul(X)` of combinatorial Euler structures on a finite CW complex `X`: the Euler
chains in `X`, two of them being identified when their quotient in `H₁(X)` is trivial.

See more: turaev-surgery-formula-torsions-sw p.14
Convention: the group `H₁(X)` is written additively, so the quotient of two Euler chains is a difference and it is trivial when it is `0`. -/
def EulerStructure : Type u :=
  Quot (fun ξ η : EulerChain X => ξ.IsQuotient η 0)

/-- The Euler structure `[ξ]` represented by the Euler chain `ξ`. -/
def EulerStructure.mk (ξ : EulerChain X) : EulerStructure X :=
  Quot.mk _ ξ

/-- Two Euler chains with the same points whose difference is a boundary have trivial
quotient: the constant paths at the points join them. -/
theorem EulerChain.isQuotient_zero_of_sub_mem_range {ξ η : EulerChain X}
    (hp : ξ.point = η.point)
    (hc : ξ.chain - η.chain ∈ LinearMap.range
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom) :
    ξ.IsQuotient η 0 := by
  have hb : ξ.chain - η.chain + signedCellSum (fun c => AlgebraicTopology.simplexChain
      (ContinuousMap.const (stdSimplex ℝ (Fin 2)) (ξ.point c))) ∈ LinearMap.range
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom :=
    add_mem hc (finsum_induction _ (zero_mem _) (fun _ _ => add_mem) fun c =>
      zsmul_mem (LinearMap.mem_range.2 ⟨_, (AlgebraicTopology.simplexChain_const_one _).symm⟩) _)
  obtain ⟨w, hw⟩ := hb
  refine ⟨fun c => ContinuousMap.const _ (ξ.point c), ?_, fun c => rfl, fun c => congrFun hp c,
    ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).toCycles 2 1).hom w, ?_, ?_⟩
  · rintro c _ ⟨t, rfl⟩
    exact ξ.point_mem c
  · rw [← hw, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i]
  · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      HomologicalComplex.toCycles_comp_homologyπ]
    rfl

/-- The map `[ξ] ↦ [ξ + z]` of the set of Euler structures of `X` given by a singular 1-cycle
`z`. -/
noncomputable def EulerStructure.addCycle (e : EulerStructure X)
    (z : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1) : EulerStructure X :=
  Quot.map (fun ξ => ξ.addCycle z) (fun _ _ hq => hq.addCycle z) e

/-- Adding a cycle homologous to zero does not change an Euler structure. -/
theorem EulerStructure.addCycle_eq_self (e : EulerStructure X)
    {z : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1}
    {h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (hz : ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = h)
    (hh : h = 0) : e.addCycle z = e := by
  induction e using Quot.ind with
  | _ ξ =>
    refine Quot.sound (EulerChain.isQuotient_zero_of_sub_mem_range rfl ?_)
    show ξ.chain + _ - ξ.chain ∈ _
    rw [add_sub_cancel_left]
    exact (Torsion.homologyπ_eq_zero_iff _ 1 z).1 (hz.trans hh)

/-- Adding a cycle whose class is the sum of the classes of two cycles amounts to adding the
two cycles one after the other.  In particular the Euler structure `[ξ + z]` depends only on
`[ξ]` and on the homology class of `z`. -/
theorem EulerStructure.addCycle_addCycle (e : EulerStructure X)
    {z z' z'' : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1}
    {h h' h'' : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (hz : ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = h)
    (hz' : ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z' = h')
    (hz'' : ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z'' = h'')
    (hh : h'' = h + h') : e.addCycle z'' = (e.addCycle z').addCycle z := by
  induction e using Quot.ind with
  | _ ξ =>
    refine Quot.sound (EulerChain.isQuotient_zero_of_sub_mem_range rfl ?_)
    have h0 : ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom (z'' - z' - z) =
          0 := by
      rw [map_sub, map_sub, hz, hz', hz'']
      show h'' - h' - h = 0
      rw [hh]
      abel
    have h1 := (Torsion.homologyπ_eq_zero_iff _ 1 (z'' - z' - z)).1 h0
    rw [map_sub, map_sub] at h1
    show ξ.chain + _ - (ξ.chain + _ + _) ∈ _
    rwa [add_assoc, add_sub_add_left_eq_sub, ← sub_sub]

/-- A singular 1-cycle representing the homology class `h`. -/
noncomputable def EulerStructure.cycleOfClass
    (h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1 :=
  Function.surjInv (Torsion.homologyπ_surjective _ 1) h

omit cw fin in
/-- The cycle chosen to represent a homology class has that class. -/
theorem EulerStructure.homologyπ_cycleOfClass
    (h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom
        (EulerStructure.cycleOfClass h) = h :=
  Function.surjInv_eq _ h

/-- The action of the group `H₁(X)` on the set `Eul(X)` of Euler structures of a finite CW
complex `X`: the homology class `h` of a singular 1-cycle `z` sends the Euler structure `[ξ]`
represented by an Euler chain `ξ` to `[ξ + z]`.

See more: turaev-surgery-formula-torsions-sw p.14
Convention: the group `H₁(X)` is written additively, so the action is written `h +ᵥ e`; the cycle representing the class `h` is chosen, and the Euler structure obtained does not depend on the choice. -/
noncomputable instance EulerStructure.instAddAction :
    AddAction (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (EulerStructure X) where
  vadd h e := e.addCycle (EulerStructure.cycleOfClass h)
  zero_vadd e := e.addCycle_eq_self (EulerStructure.homologyπ_cycleOfClass _) (by simp)
  add_vadd h h' e := e.addCycle_addCycle (EulerStructure.homologyπ_cycleOfClass _)
    (EulerStructure.homologyπ_cycleOfClass _) (EulerStructure.homologyπ_cycleOfClass _)
    (by abel)

/-- The CW structure `cw'` on the space `X` is a cellular subdivision of the CW structure `cw`:
every open cell of `cw'` is contained in an open cell of `cw`.  (So every open cell of `cw` is
the union of the open cells of `cw'` that it contains.)

See more: turaev-surgery-formula-torsions-sw p.14
Convention: the source uses cellular subdivisions without defining them; this is the usual notion, a CW structure on the same space each of whose open cells lies in an open cell of the first. -/
def IsSubdivision (cw' cw : CWComplex (Set.univ : Set X)) : Prop :=
  ∀ (n' : ℕ) (i' : cw'.cell n'), ∃ (n : ℕ) (i : cw.cell n),
    cw'.map n' i' '' Metric.ball 0 1 ⊆ cw.map n i '' Metric.ball 0 1

/-- The finite CW structure `cw'` on `X` is a cellular subdivision of the finite CW structure
`cw`, and the Euler structure `e'` of `cw'` is the image of the Euler structure `e` of `cw` under
the canonical map: `e` is represented by an Euler chain `ξ` and `e'` by an Euler chain of the
form `ξ + ∑ c', (-1) ^ dim c' • γ c'`, the sum running over the cells `c'` of `cw'`, where `γ c'`
is a path (a singular 1-simplex, running from its vertex `0` to its vertex `1`) inside an open
cell `c` of `cw`, from the point of `ξ` in `c` to the point of the new chain in `c'`.

See more: turaev-surgery-formula-torsions-sw p.14
Convention: the source names the canonical bijection without defining it; the map is that of Turaev's paper on Euler structures and Reidemeister-type torsions, which the source follows, given here as a relation between an Euler structure and its image. -/
def EulerStructure.IsSubdivisionImage {cw' cw : CWComplex (Set.univ : Set X)}
    {fin' : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw')}
    {fin : @Finite X _ Set.univ ∅ (@instRelCWComplex X _ Set.univ cw)}
    (e : @EulerStructure X _ cw fin) (e' : @EulerStructure X _ cw' fin') : Prop :=
  IsSubdivision cw' cw ∧
  ∃ (ξ : @EulerChain X _ cw fin) (ξ' : @EulerChain X _ cw' fin')
    (γ : (Σ n, cw'.cell n) → C(stdSimplex ℝ (Fin 2), X)),
    e = @EulerStructure.mk X _ cw fin ξ ∧ e' = @EulerStructure.mk X _ cw' fin' ξ' ∧
    (∀ c' : Σ n, cw'.cell n, ∃ c : Σ n, cw.cell n,
      Set.range (γ c') ⊆ cw.map c.1 c.2 '' Metric.ball 0 1 ∧
      γ c' (stdSimplex.vertex 0) = @EulerChain.point X _ cw fin ξ c ∧
      γ c' (stdSimplex.vertex 1) = @EulerChain.point X _ cw' fin' ξ' c') ∧
    @EulerChain.chain X _ cw' fin' ξ' = @EulerChain.chain X _ cw fin ξ +
      @signedCellSum X _ cw' _ _ (fun c' => AlgebraicTopology.simplexChain (γ c'))

end Topology.CWComplex
