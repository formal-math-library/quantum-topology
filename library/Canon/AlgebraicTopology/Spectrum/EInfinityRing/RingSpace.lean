import Canon.AlgebraicTopology.LoopSpace.Recognition
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Algebra.Ring.Basic
/-!
# `E∞` ring spaces

Operad pairs, the spaces on which both operads of a pair act distributively, their homotopy groups
with addition and multiplication, their maps and equivalences, and commutative rings as examples.
-/

universe u

open scoped BigOperators Topology

namespace Operad

/-- An *`E∞` operad pair* `(C, G)`: `E∞` operads `C` (addition) and `G` (multiplication) with an
action of `G` on `C`, read slotwise as `λᵢ(g; c) ∈ C(j)` for `g ∈ G(k)`, `i < k`, `c ∈ C(j)`:
continuous, unital, equivariant in both variables, compatible with both compositions `γ`, and
interchanging on distinct slots: `γ(λᵢ(g; c); λᵢ'(g; c'), …) = σ · γ(λᵢ'(g; c'); λᵢ(g; c), …)`,
`σ` the block swap, so the slotwise `λᵢ` assemble into May's `λ(g; c₁, …, cₖ)`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 367, prose.
Catalogue: ht-def-e-ring-space. -/
structure EInfinityPair : Type (u + 1) where
  /-- The additive `E∞` operad `C`. -/
  add : Operad.{u}
  /-- The multiplicative `E∞` operad `G`. -/
  mul : Operad.{u}
  isEInfinity_add : add.IsEInfinity
  isEInfinity_mul : mul.IsEInfinity
  /-- `λᵢ(g; c) = λ(g; 1, …, 1, c, 1, …, 1)`, `c` in slot `i`. -/
  distrib : ∀ {k j : ℕ}, Fin k → mul.ops k → add.ops j → add.ops j
  continuous_distrib : ∀ {k j : ℕ} (i : Fin k),
    Continuous fun p : mul.ops k × add.ops j => distrib i p.1 p.2
  distrib_one : ∀ {j : ℕ} (c : add.ops j), distrib 0 mul.one c = c
  distrib_addOne : ∀ {k : ℕ} (i : Fin k) (g : mul.ops k), distrib i g add.one = add.one
  distrib_relabel_add : ∀ {k m n : ℕ} (i : Fin k) (g : mul.ops k) (e : Fin m ≃ Fin n)
    (c : add.ops m), distrib i g (add.relabel e c) = add.relabel e (distrib i g c)
  distrib_relabel_mul : ∀ {m n j : ℕ} (e : Fin m ≃ Fin n) (g : mul.ops m) (i : Fin n)
    (c : add.ops j), distrib i (mul.relabel e g) c = distrib (e.symm i) g c
  distrib_comp_add : ∀ {k m : ℕ} (i : Fin k) (g : mul.ops k) (js : Fin m → ℕ) (c : add.ops m)
    (d : ∀ l, add.ops (js l)),
    distrib i g (add.comp js c d) = add.comp js (distrib i g c) fun l => distrib i g (d l)
  distrib_comp_mul : ∀ {k j : ℕ} (js : Fin k → ℕ) (g : mul.ops k) (h : ∀ a, mul.ops (js a))
    (a : Fin k) (b : Fin (js a)) (c : add.ops j),
    distrib (finSigmaFinEquiv ⟨a, b⟩) (mul.comp js g h) c = distrib a g (distrib b (h a) c)
  distrib_interchange : ∀ {k j j' : ℕ} (i i' : Fin k), i ≠ i' → ∀ (g : mul.ops k)
    (c : add.ops j) (c' : add.ops j'),
    add.comp (fun _ => j') (distrib i g c) (fun _ => distrib i' g c') =
      add.relabel (finSigmaFinEquiv.symm.trans ((Equiv.sigmaEquivProd _ _).trans
        ((Equiv.prodComm _ _).trans ((Equiv.sigmaEquivProd _ _).symm.trans finSigmaFinEquiv))))
        (add.comp (fun _ => j) (distrib i' g c') fun _ => distrib i g c)

end Operad

/-- An *`E∞` ring space* over an `E∞` operad pair `(C, G)` (a `(C, G)`-space): a space `X` with a
`C`-action `θ` and a `G`-action `ξ` such that `ξ(g; …, θ(c; y₁, …, yⱼ), …)` (slot `i`) equals
`θ(λᵢ(g; c); ξ(g; …, y₁, …), …, ξ(g; …, yⱼ, …))`; for `j = 0` this says `ξ(g; …, 0, …) = 0`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 367, prose.
Catalogue: ht-def-e-ring-space. -/
structure EInfinityRingSpace (P : Operad.EInfinityPair.{u}) where
  /-- The underlying space. -/
  carrier : Type u
  [top : TopologicalSpace carrier]
  /-- The additive action `θ`. -/
  addAct : P.add.UnbasedAlgebra carrier
  /-- The multiplicative action `ξ`. -/
  mulAct : P.mul.UnbasedAlgebra carrier
  act_distrib : ∀ {k j : ℕ} (i : Fin k) (g : P.mul.ops k) (c : P.add.ops j)
    (x : Fin k → carrier) (y : Fin j → carrier),
    mulAct.act g (Function.update x i (addAct.act c y)) =
      addAct.act (P.distrib i g c) fun l => mulAct.act g (Function.update x i (y l))

attribute [instance] EInfinityRingSpace.top

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P)

/-- The additive unit `0 = θ₀(∗)` of an `E∞` ring space, the basepoint of its homotopy groups.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 367, prose.
Catalogue: ht-def-e-ring-space. -/
def zero : A.carrier := A.addAct.act (default : P.add.ops 0) Fin.elim0

/-- The multiplicative unit `1 = ξ₀(∗)` of an `E∞` ring space.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 367, prose.
Catalogue: ht-def-e-ring-space. -/
def one : A.carrier := A.mulAct.act (default : P.mul.ops 0) Fin.elim0

/-- Auxiliary: a commutative topological ring `R` as an `E∞` ring space over any operad pair:
`θ(c; y) = ∑ yᵢ`, `ξ(g; x) = ∏ xᵢ` (both operads act through their augmentation to `Comm`).
This is the wider step implicit in the construction of the source, for any ring topology, with a
strictly commutative structure. It is not the printed construction, which gives the ring the
discrete topology: that is `ofCommRing`. Not claimed for a non-discrete topology: `π₀ ≅ R` (for `ℝ`
with its usual topology `π₀` is a point). Essential discreteness may still hold (`ℚ` with its usual
topology).
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose) (auxiliary; the
printed notion is `ofCommRing`).
Catalogue: ht-con-ordinary-commutative-ring-regarded-as-an-e-ring-space. -/
def ofTopologicalRing (P : Operad.EInfinityPair.{u}) (R : Type u) [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] : EInfinityRingSpace P where
  carrier := R
  addAct :=
    { base := 0
      toAlgebra :=
        { act := fun _ y => ∑ i, y i
          continuous_act := fun _ =>
            continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd
          act_zero := Fin.sum_univ_zero _
          act_one := fun y => Fin.sum_univ_one y
          act_comp := fun _ _ _ y =>
            (Equiv.sum_comp finSigmaFinEquiv y).symm.trans (Fintype.sum_sigma _)
          act_relabel := fun e _ y => (Equiv.sum_comp e y).symm } }
  mulAct :=
    { base := 1
      toAlgebra :=
        { act := fun _ x => ∏ i, x i
          continuous_act := fun _ =>
            continuous_finsetProd _ fun i _ => (continuous_apply i).comp continuous_snd
          act_zero := Fin.prod_univ_zero _
          act_one := fun x => Fin.prod_univ_one x
          act_comp := fun _ _ _ x =>
            (Equiv.prod_comp finSigmaFinEquiv x).symm.trans (Fintype.prod_sigma _)
          act_relabel := fun e _ x => (Equiv.prod_comp e x).symm } }
  act_distrib := fun i _ _ x y => by
    show ∏ l, Function.update x i (∑ m, y m) l = ∑ m, ∏ l, Function.update x i (y m) l
    simp only [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sum_mul]

/-- The commutative ring `R`, regarded as an `E∞` ring space: `R` with the discrete topology,
`θ(c; y) = ∑ yᵢ`, `ξ(g; x) = ∏ xᵢ`. This is the source's own construction: the topology is fixed to
`⊥`, then `ofTopologicalRing` is applied. Statements that `π₀ ≅ R` as rings, or that the space is
essentially discrete, when made of it use the discrete topology.
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
Catalogue: ht-con-ordinary-commutative-ring-regarded-as-an-e-ring-space. -/
def ofCommRing (P : Operad.EInfinityPair.{u}) (R : Type u) [CommRing R] : EInfinityRingSpace P :=
  letI : TopologicalSpace R := ⊥
  haveI : DiscreteTopology R := ⟨rfl⟩
  ofTopologicalRing P R

/-- The `n`-th homotopy group `πₙ A = πₙ(A, 0)` of an `E∞` ring space, based at the additive unit;
the graded pieces of `π_* A`.
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
Catalogue: ht-con-homotopy-groups-of-an-e-ring. -/
abbrev homotopyGroup (n : ℕ) : Type u := π_ n A.carrier A.zero

/-- The operation `[a] ⋆ [b] = [θ(c; a, b)]` induced on `π₀ A` by a binary operation `c` of an
operad acting on `A`.
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
Catalogue: ht-con-homotopy-groups-of-an-e-ring. -/
def pi0Op {C : Operad.{u}} (θ : C.UnbasedAlgebra A.carrier) (c : C.ops 2) :
    ZerothHomotopy A.carrier → ZerothHomotopy A.carrier → ZerothHomotopy A.carrier :=
  Quotient.map₂ (fun a b => θ.act c ![a, b]) fun _a a' ha b _b' hb =>
    (ha.map (f := fun x => θ.act c ![x, b]) ((θ.continuous_act 2).comp
      (continuous_const.prodMk (continuous_id.matrixVecCons continuous_const)))).trans
    (hb.map (f := fun x => θ.act c ![a', x]) ((θ.continuous_act 2).comp
      (continuous_const.prodMk (continuous_const.matrixVecCons
        (continuous_id.matrixVecCons continuous_const)))))

/-- The addition `[a] + [b] = [θ(c; a, b)]` of the semiring `π₀ A`, `c ∈ C(2)` chosen
(`C(2)` is contractible, so the class does not depend on `c`).
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
Catalogue: ht-con-homotopy-groups-of-an-e-ring. -/
noncomputable def pi0Add : ZerothHomotopy A.carrier → ZerothHomotopy A.carrier →
    ZerothHomotopy A.carrier :=
  A.pi0Op A.addAct (Classical.choice ((P.isEInfinity_add.2 2).elim fun g _ => ⟨g PUnit.unit⟩))

/-- The multiplication `[a] · [b] = [ξ(g; a, b)]` of the semiring `π₀ A`, `g ∈ G(2)` chosen
(`G(2)` is contractible, so the class does not depend on `g`).
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
Catalogue: ht-con-homotopy-groups-of-an-e-ring. -/
noncomputable def pi0Mul : ZerothHomotopy A.carrier → ZerothHomotopy A.carrier →
    ZerothHomotopy A.carrier :=
  A.pi0Op A.mulAct (Classical.choice ((P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩))

/-- The zero class `[0] = [θ₀(∗)]` of the semiring `π₀ A`.
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
Catalogue: ht-con-homotopy-groups-of-an-e-ring. -/
def pi0Zero : ZerothHomotopy A.carrier := .mk A.zero

/-- The unit class `[1] = [ξ₀(∗)]` of the semiring `π₀ A`.
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
Catalogue: ht-con-homotopy-groups-of-an-e-ring. -/
def pi0One : ZerothHomotopy A.carrier := .mk A.one

open unitInterval Topology.Homotopy in
/-- The graded product `πₙ A × πₘ A → πₙ₊ₘ A`, `[p]·[q] = [t ↦ ξ(g; p(t'), q(t''))]`, where
`t ∈ I^(n+m)` splits as `t = Fin.append t' t''` and `g ∈ G(2)` is chosen (`G(2)` is contractible);
the cube is based at `0` because `ξ(g; 0, y) = ξ(g; x, 0) = 0`. For `n = 0` it is the action of
`π₀ A = π_ 0` on `πₘ A`.
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
Catalogue: ht-con-homotopy-groups-of-an-e-ring. -/
noncomputable def homotopyMul {n m : ℕ} :
    A.homotopyGroup n → A.homotopyGroup m → A.homotopyGroup (n + m) :=
  let g : P.mul.ops 2 := Classical.choice ((P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩)
  have zero_mul : ∀ (i : Fin 2) (x : Fin 2 → A.carrier), x i = A.zero →
      A.mulAct.act g x = A.zero := fun i x hx => by
    have h := A.act_distrib i g (default : P.add.ops 0) x Fin.elim0
    rw [show A.addAct.act default Fin.elim0 = A.zero from rfl, ← hx,
      Function.update_eq_self] at h
    rw [h, Subsingleton.elim (P.distrib i g default) default]
    exact congrArg (A.addAct.act default) (Subsingleton.elim _ _)
  let fst : C(I^(Fin (n + m)), I^(Fin n)) := ⟨fun t i => t (Fin.castAdd m i), by fun_prop⟩
  let snd : C(I^(Fin (n + m)), I^(Fin m)) := ⟨fun t i => t (Fin.natAdd n i), by fun_prop⟩
  have bd : ∀ t ∈ Cube.boundary (Fin (n + m)),
      fst t ∈ Cube.boundary (Fin n) ∨ snd t ∈ Cube.boundary (Fin m) := fun t ⟨i, hi⟩ => by
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, hi⟩
    | right i => exact .inr ⟨i, hi⟩
  let ev : C((Fin 2 → A.carrier), A.carrier) :=
    ⟨fun x => A.mulAct.act g x,
      (A.mulAct.continuous_act 2).comp (continuous_const.prodMk continuous_id)⟩
  have mul_bd : ∀ (x y : C(I^(Fin (n + m)), A.carrier)) t, t ∈ Cube.boundary (Fin (n + m)) →
      (∀ t, fst t ∈ Cube.boundary (Fin n) → x t = A.zero) →
      (∀ t, snd t ∈ Cube.boundary (Fin m) → y t = A.zero) → ev ![x t, y t] = A.zero :=
    fun x y t ht hx hy => (bd t ht).elim (fun h => zero_mul 0 _ (hx t h))
      fun h => zero_mul 1 _ (hy t h)
  Quotient.map₂ (fun p q => ⟨ev.comp ⟨fun t => ![p.1 (fst t), q.1 (snd t)], by fun_prop⟩,
      fun t ht => mul_bd (p.1.comp fst) (q.1.comp snd) t ht (fun t h => p.2 _ h)
        fun t h => q.2 _ h⟩)
    fun p p' ⟨H⟩ q q' ⟨K⟩ => ⟨
      { toFun := fun st => ev ![H (st.1, fst st.2), K (st.1, snd st.2)]
        continuous_toFun := ev.continuous.comp (by fun_prop)
        map_zero_left := fun t => by simp only [ContinuousMap.HomotopyWith.apply_zero,
          GenLoop.coe_coe, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        map_one_left := fun t => by simp only [ContinuousMap.HomotopyWith.apply_one,
          GenLoop.coe_coe, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        prop' := fun s t ht => by
          refine (mul_bd (H.toContinuousMap.comp ⟨fun t => (s, fst t), by fun_prop⟩)
            (K.toContinuousMap.comp ⟨fun t => (s, snd t), by fun_prop⟩) t ht ?_ ?_).trans
            (mul_bd (p.1.comp fst) (q.1.comp snd) t ht (fun t h => p.2 _ h)
              fun t h => q.2 _ h).symm
          · exact fun t h => (H.prop s _ h).trans (p.2 _ h)
          · exact fun t h => (K.prop s _ h).trans (q.2 _ h) }⟩

/-- A *map of `E∞` ring spaces* over `(C, G)`: a continuous map that is a map of `C`-spaces and of
`G`-spaces, `f θ(c; y) = θ(c; f ∘ y)` and `f ξ(g; x) = ξ(g; f ∘ x)`.
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
Catalogue: ht-def-equivalence-of-e-rings. -/
structure Hom (A B : EInfinityRingSpace P) where
  /-- The underlying continuous map. -/
  toContinuousMap : C(A.carrier, B.carrier)
  isHom_add : A.addAct.IsHom B.addAct toContinuousMap
  isHom_mul : A.mulAct.IsHom B.mulAct toContinuousMap

/-- A map of `E∞` ring spaces is an equivalence if it induces bijections on `π₀` and on all `πₙ` at
every basepoint (a weak homotopy equivalence of the underlying spaces).
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
Catalogue: ht-def-equivalence-of-e-rings. -/
def Hom.IsEquivalence {A B : EInfinityRingSpace P} (f : Hom A B) : Prop :=
  f.toContinuousMap.IsWeakHomotopyEquiv

/-- An `E∞` ring space is *essentially discrete* if `πₙ(A, a) = 0` for all `n ≥ 1` and every
basepoint `a`, so that the projection `A → π₀ A` is an equivalence.
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
Catalogue: ht-def-essentially-discrete-e-ring-space. -/
def IsEssentiallyDiscrete : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ a : A.carrier, Subsingleton (π_ n A.carrier a)

end EInfinityRingSpace
