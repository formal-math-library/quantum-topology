import Canon.AlgebraicTopology.Operad.Assoc
import Canon.AlgebraicTopology.Operad.Augmentation
import Canon.HT.Witnesses.AlgebraicTopology.Operad.Commutative
import Canon.Lemmas.ComplementaryLemmas.LoopAInfinity
import Canon.Lemmas.ComplementaryLemmas.StepOperad
import Canon.Lemmas.ComplementaryLemmas.StepOperad.Quotient

/-!
# Tests for `E∞` operads, augmented operads and operads without permutations

* The step maps to the permutations are an `E∞` operad.
* For an `E∞` operad `C` the map `C(n) → C(n)/Σₙ` is a covering map, and the space `C(n)/Σₙ` has the
  symmetric group as its fundamental group.
* The commutative operad is no `E∞` operad, as its actions are not free. Nor is the associative
  operad, whose spaces are not contractible.
* An operad with locally path connected spaces lies over its operad of path components; an operad
  over the commutative one has path connected spaces; two morphisms of operads over a discrete one
  agree on path components.
* Topological monoids are spaces with an action of the operad without permutations that has one
  operation in every arity.
* The associahedron `K_2` is a point, all associahedra are contractible, and the trees whose edges
  have length `1` are the faces of the polytope.
* Path connected topological monoids are `A∞`-spaces, and so are the loops in a simply connected
  space. The product of an `A∞`-space is associative up to homotopy.
-/

namespace ComplementaryLemmas

universe u v w

open Operad HT.Witnesses.AlgebraicTopology.Operad.Commutative

/-- The step maps from `[0, 1)` to the permutations form an `E∞` operad. -/
theorem isEInfinity_stepMap : (StepMap.operad Operad.associative).IsEInfinity :=
  StepMap.isEInfinity_operad_associative

/-- For an `E∞` operad `C` the map `C(n) → C(n)/Σₙ` is a covering map. -/
theorem isCoveringMap_orbits {C : Operad.{u}} (hC : C.IsEInfinity) (n : ℕ) :
    IsCoveringMap (Quotient.mk _ : C.ops n →
      MulAction.orbitRel.Quotient (⊤ : Subgroup (Equiv.Perm (Fin n)))ᵐᵒᵖ (C.ops n)) :=
  (isQuotientCoveringMap_orbits hC n).isCoveringMap

/-- For an `E∞` operad `C` the fundamental group of `C(n)/Σₙ` is the symmetric group. -/
theorem nonempty_fundamentalGroup_orbits_mulEquiv {C : Operad.{u}} (hC : C.IsEInfinity) (n : ℕ)
    (c : C.ops n) : Nonempty (FundamentalGroup
      (MulAction.orbitRel.Quotient (⊤ : Subgroup (Equiv.Perm (Fin n)))ᵐᵒᵖ (C.ops n))
      (Quotient.mk _ c) ≃* Equiv.Perm (Fin n)) :=
  ⟨fundamentalGroupOrbitsEquiv hC n c⟩

/-- The commutative operad is no `E∞` operad: the swap of two letters fixes its binary operation. -/
theorem not_isEInfinity_comm : ¬ Operad.comm.IsEInfinity := fun h =>
  absurd (h.isSigmaFree 2 (Equiv.swap 0 1) PUnit.unit rfl) (by decide)

/-- The associative operad is no `E∞` operad: it has two binary operations and no path between
them. -/
theorem not_isEInfinity_associative : ¬ Operad.associative.IsEInfinity := fun h => by
  have : DiscreteTopology (Operad.associative.ops 2) := ⟨rfl⟩
  have := contractibleSpace_ops h 2
  exact absurd (PreconnectedSpace.constant inferInstance (f := id) continuous_id
    (x := (1 : Operad.associative.ops 2)) (y := (Equiv.swap 0 1 : Equiv.Perm (Fin 2)))) (by decide)

/-! ### Operads over a discrete operad -/

/-- No morphism goes from the commutative operad to the associative one: the swap of two letters
fixes the product of the first, and no binary operation of the second. -/
theorem isEmpty_hom_comm_associative :
    IsEmpty (Operad.Data.Hom Operad.comm.toData Operad.associative.toData) := by
  refine ⟨fun f => ?_⟩
  have h : ∀ o : Operad.associative.ops 2, Operad.associative.relabel (Equiv.swap 0 1) o ≠ o := by
    decide
  exact h _ (f.map_relabel (Equiv.swap 0 1) PUnit.unit).symm

/-- Points of a discrete space that a path joins are equal. -/
theorem eq_of_joined {X : Type u} [TopologicalSpace X] [DiscreteTopology X] {x y : X}
    (h : Joined x y) : x = y := by
  obtain ⟨γ⟩ := h
  exact γ.source.symm.trans
    ((PreconnectedSpace.constant inferInstance γ.continuous).trans γ.target)

/-- An operad with locally path connected spaces lies over its operad of path components. -/
def overPathComponents (C : Operad.{u}) [∀ n, LocallyPathConnectedSpace (C.ops n)]
    [∀ n, DiscreteTopology (C.pathComponents.toData.ops n)] :
    OverDiscrete.{u} C.pathComponents.toData where
  op := C
  aug := { C.toPathComponentsHom with }
  pi0_bijective n := by
    refine ⟨fun a b h => ?_, fun a => ?_⟩
    · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
      obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
      exact eq_of_joined (X := C.pathComponents.toData.ops n) (Quotient.exact h)
    · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
      obtain ⟨c, rfl⟩ := ZerothHomotopy.mk_surjective a
      exact ⟨.mk c, rfl⟩

/-- An operad over the commutative one has path connected spaces. -/
theorem pathConnectedSpace_ops [∀ n, DiscreteTopology (Operad.comm.toData.ops n)]
    (A : OverDiscrete.{u} Operad.comm.toData) (n : ℕ) : PathConnectedSpace (A.op.ops n) := by
  have h := A.pi0_bijective n
  rw [pathConnectedSpace_iff_zerothHomotopy]
  obtain ⟨x, -⟩ := h.2 (.mk PUnit.unit)
  refine ⟨⟨x⟩, ⟨fun a b => h.1 ?_⟩⟩
  obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
  rfl

/-- Two morphisms of operads over a discrete one agree on path components. -/
theorem pi0_eq {D : Operad.Data.{v}} [∀ n, DiscreteTopology (D.ops n)] {A B : OverDiscrete.{u} D}
    (f g : OverDiscrete.Hom A B) (n : ℕ) : f.hom.pi0 n = g.hom.pi0 n := by
  funext a
  obtain ⟨c, rfl⟩ := ZerothHomotopy.mk_surjective a
  exact (B.pi0_bijective n).1 (congrArg ZerothHomotopy.mk
    ((f.aug_comp n c).trans (g.aug_comp n c).symm))

/-! ### Operads without permutations -/

section NonSigma

variable {X : Type w} [TopologicalSpace X]

/-- A topological monoid is acted on by the operad without permutations that has one operation in
every arity, by the products in the given order. -/
def ofMonoid (X : Type w) [TopologicalSpace X] [Monoid X] [ContinuousMul X] :
    NonSigmaOperad.terminal.{u}.Algebra X where
  act _ y := (List.ofFn y).prod
  continuous_act n := by
    simp only [List.ofFn_eq_map]
    exact (continuous_list_prod _ fun i _ => continuous_apply i).comp continuous_snd
  act_one y := by simp
  act_comp js _ _ y := by
    rw [List.ofFn_eq_flatten_ofFn_finSigmaFinEquiv, List.prod_flatten, List.map_ofFn]
    rfl

variable {L : NonSigmaOperad.{u}}

end NonSigma

/-! ### `A∞`-spaces -/

open Associahedron

instance : IsEmpty (Diagonal 2) := Fintype.card_eq_zero_iff.1 (by decide)

/-- The associahedron `K_2` is a point. -/
instance : Unique (StasheffAssociahedron 2) where
  default := ⟨fun _ => 0, fun _ _ _ => .inl rfl⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

/-- The associahedra are contractible. -/
theorem contractibleSpace_stasheffAssociahedron (n : ℕ) :
    ContractibleSpace (StasheffAssociahedron n) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨fun _ => 0, fun _ _ _ => .inl rfl⟩, ⟨?_⟩⟩
  have h (d : Diagonal n) : Continuous fun k : StasheffAssociahedron n => k.1 d :=
    (continuous_apply d).comp continuous_subtype_val
  exact
    { toFun p := ⟨fun d => unitInterval.symm p.1 * p.2.1 d, fun d e h =>
        (p.2.2 d e h).imp (mul_eq_zero_of_right _) (mul_eq_zero_of_right _)⟩
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun d =>
        (unitInterval.continuous_symm.comp continuous_fst).mul ((h d).comp continuous_snd)) _
      map_zero_left k := Subtype.ext (funext fun d =>
        (congrArg (· * k.1 d) unitInterval.symm_zero).trans (one_mul _))
      map_one_left k := Subtype.ext (funext fun d =>
        (congrArg (· * k.1 d) unitInterval.symm_one).trans (zero_mul _)) }

/-- The trees whose edges have length `1` are the faces of the polytope. -/
noncomputable def facesEquiv (n : ℕ) :
    {k : StasheffAssociahedron n // ∀ d, k.1 d = 0 ∨ k.1 d = 1} ≃ Face n where
  toFun k := ⟨Finset.univ.filter fun d => k.1.1 d ≠ 0, fun d hd e he h =>
    (k.1.2 d e h).elim (Finset.mem_filter.1 hd).2 (Finset.mem_filter.1 he).2⟩
  invFun F := ⟨⟨fun d => if d ∈ F.diagonals then 1 else 0, fun d e h => by
    by_cases hd : d ∈ F.diagonals
    · exact .inr (if_neg fun he => F.noncrossing d hd e he h)
    · exact .inl (if_neg hd)⟩, fun d => (ite_eq_or_eq _ _ _).symm⟩
  left_inv k := Subtype.ext (Subtype.ext (funext fun d => by
    rcases k.2 d with h | h <;> simp [h]))
  right_inv F := Face.ext (Finset.ext fun d => by simp)

/-- A path connected topological monoid is an `A∞`-space: the maps `m_n` are the products. -/
def aInfinitySpaceOfMonoid (M : Type u) [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    [PathConnectedSpace M] :
    letI := IsTopologicalGroup.toHSpace M
    AInfinitySpace M :=
  letI := IsTopologicalGroup.toHSpace M
  { m := fun {n} _ => ⟨fun p => (ofMonoid.{0} M).act (r := n) PUnit.unit p.2,
      ((ofMonoid M).continuous_act n).comp (continuous_const.prodMk continuous_snd)⟩
    m_two := fun _ x y => by
      change (List.ofFn ![x, y]).prod = x * y
      simp
    m_boundary := fun _ _ _ _ u v w => by
      have h (p : M) : List.ofFn ![p] = [p] := by simp
      change (List.ofFn (Fin.append (Fin.append u v) w)).prod =
        (List.ofFn (Fin.append (Fin.append u ![(List.ofFn v).prod]) w)).prod
      simp only [List.ofFn_fin_append, List.prod_append, h, List.prod_singleton] }

/-- The loops in a simply connected space form an `A∞`-space, with the usual product of loops. -/
noncomputable def aInfinitySpaceLoops {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) : AInfinitySpace (Path x x) where
  m _ := ⟨fun p => loopProduct p.1.1 p.2,
    continuous_loopProduct.comp (continuous_subtype_val.prodMap continuous_id)⟩
  m_two _ _ _ := loopProduct_two _ _
  m_boundary hs hr k hk u v w := by
    refine loopProduct_boundary hs hr k.2 (fun d h h' => ?_) (fun d e h h' => ?_)
      (fun d e h h' => ?_) u v w
    · exact hk ▸ congrArg k.1 (Subtype.ext (Prod.ext (Fin.ext h) (Fin.ext h')))
    · exact congrArg k.1 (Subtype.ext (Prod.ext (Fin.ext h.symm) (Fin.ext h'.symm)))
    · exact congrArg k.1 (Subtype.ext (Prod.ext (Fin.ext h.symm) (Fin.ext h'.symm)))

section

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] [HSpace X] (A : AInfinitySpace X)

/-- At one end of the segment `K_3` the map `m_3` is `(x y) z`. -/
theorem m_three_left (k : StasheffAssociahedron 3) (hk : k.1 ⟨(0, 2), by decide⟩ = 1) (x y z : X) :
    A.m (by decide) (k, ![x, y, z]) = HSpace.hmul (HSpace.hmul (x, y), z) := by
  have h := A.m_boundary (a := 0) (s := 2) (c := 1) le_rfl le_rfl k hk ![] ![x, y] ![z]
  have e : Fin.append (Fin.append ![] ![x, y]) ![z] = ![x, y, z] := by
    funext i
    fin_cases i <;> rfl
  have e' (p : X) : Fin.append (Fin.append ![] ![p]) ![z] = ![p, z] := by
    funext i
    fin_cases i <;> rfl
  rw [e, e', A.m_two] at h
  exact h.trans (congrArg (fun p => HSpace.hmul (p, z)) (A.m_two _ _ _))

/-- At the other end it is `x (y z)`. -/
theorem m_three_right (k : StasheffAssociahedron 3) (hk : k.1 ⟨(1, 3), by decide⟩ = 1)
    (x y z : X) :
    A.m (by decide) (k, ![x, y, z]) = HSpace.hmul (x, HSpace.hmul (y, z)) := by
  have h := A.m_boundary (a := 1) (s := 2) (c := 0) le_rfl le_rfl k hk ![x] ![y, z] ![]
  have e : Fin.append (Fin.append ![x] ![y, z]) ![] = ![x, y, z] := by
    funext i
    fin_cases i <;> rfl
  have e' (p : X) : Fin.append (Fin.append ![x] ![p]) ![] = ![x, p] := by
    funext i
    fin_cases i <;> rfl
  rw [e, e', A.m_two] at h
  exact h.trans (congrArg (fun p => HSpace.hmul (x, p)) (A.m_two _ _ _))

/-- The product of an `A∞`-space is associative up to homotopy. -/
theorem exists_homotopy_assoc (A : AInfinitySpace X) : ∃ h : C(unitInterval × (X × X × X), X),
    (∀ x y z, h (0, x, y, z) = HSpace.hmul (HSpace.hmul (x, y), z)) ∧
      ∀ x y z, h (1, x, y, z) = HSpace.hmul (x, HSpace.hmul (y, z)) := by
  have := contractibleSpace_stasheffAssociahedron 3
  let tree (d : Diagonal 3) : StasheffAssociahedron 3 :=
    ((facesEquiv 3).symm ⟨{d}, fun e he f hf => by
      rw [Finset.mem_singleton.1 he, Finset.mem_singleton.1 hf]
      exact fun h => h.elim (fun h => lt_irrefl _ h.1) fun h => lt_irrefl _ h.1⟩).1
  have htree (d : Diagonal 3) : (tree d).1 d = 1 := if_pos (Finset.mem_singleton_self d)
  obtain ⟨γ⟩ := PathConnectedSpace.joined (tree ⟨(0, 2), by decide⟩) (tree ⟨(1, 3), by decide⟩)
  refine ⟨⟨fun p => A.m (by decide) (γ p.1, ![p.2.1, p.2.2.1, p.2.2.2]), ?_⟩, fun x y z => ?_,
    fun x y z => ?_⟩
  · refine (A.m _).continuous.comp ((γ.continuous.comp continuous_fst).prodMk
      (continuous_pi fun i => ?_))
    fin_cases i
    exacts [by dsimp; fun_prop, by dsimp; fun_prop, by dsimp; fun_prop]
  · exact (congrArg (fun k => A.m _ (k, ![x, y, z])) γ.source).trans
      (m_three_left A _ (htree _) x y z)
  · exact (congrArg (fun k => A.m _ (k, ![x, y, z])) γ.target).trans
      (m_three_right A _ (htree _) x y z)

end

end ComplementaryLemmas
