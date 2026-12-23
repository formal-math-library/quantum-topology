import Canon.Jacobi.Vogel
import Canon.Lemmas.Jacobi.Connected

/-!
# Vogel's module from connected graphs

The module of the connected uni-trivalent graphs on fixed points, modulo AS and IHX, can be given by
the connected graphs alone: the generators are the connected graphs, and the relations are those AS
and IHX relations in which all graphs are connected. In the library it is the span of the connected
graphs in the module of all graphs. No relation is lost between the two, since AS and IHX keep a
graph connected. Vogel's `Λ` consists of the elements of the module on three points that every
permutation `σ` of the points multiplies by `sgn σ`.

## Main definitions

* `Checks.ConnectedGraphs.GraphSpace`: the module with the connected graphs as generators.

## Main results

* `Checks.ConnectedGraphs.exists_linearEquiv_connSubmodule`: it is the span of the connected graphs
  in the module of all graphs.
* `Checks.ConnectedGraphs.exists_linearEquiv_lambda`: `Λ` is its antisymmetric part for three
  points.
-/

noncomputable section

open Jacobi Jacobi.Diagram Finsupp

namespace Checks.ConnectedGraphs

variable (R : Type*) [CommRing R] (L : Type*) [DecidableEq L]

/-- The connected uni-trivalent graphs with an orientation at each trivalent vertex whose univalent
vertices are the points `L`. -/
abbrev Graph (L : Type*) : Type _ := Σ n : ℕ, {D : Diagram (Fin n) L // D.Connected}

/-- The relations between connected graphs: isomorphic graphs are equal, a graph changes sign with
the orientation at a vertex, and IHX. -/
def relations : Set (Graph L →₀ R) :=
  {x | ∃ (n : ℕ) (D E : {D : Diagram (Fin n) L // D.Connected}) (f : Equiv.Perm (Fin n)),
      E.1 = D.1.relabel f ∧ x = single ⟨n, E⟩ 1 - single ⟨n, D⟩ 1} ∪
  {x | ∃ (n : ℕ) (D E : {D : Diagram (Fin n) L // D.Connected}) (v : Fin n) (i j : Fin 3), i ≠ j ∧
      E.1 = D.1.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) ∧
      x = single ⟨n, E⟩ 1 + single ⟨n, D⟩ 1} ∪
  {x | ∃ (n : ℕ) (I H X : {D : Diagram (Fin n) L // D.Connected}) (v w : Fin n), v ≠ w ∧
      I.1.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) ∧
      H.1 = I.1.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))) ∧
      X.1 = I.1.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))) ∧
      x = single ⟨n, I⟩ 1 - single ⟨n, H⟩ 1 - single ⟨n, X⟩ 1}

/-- The module spanned by the connected graphs on the points `L`, subject to AS and IHX. -/
abbrev GraphSpace : Type _ := (Graph L →₀ R) ⧸ Submodule.span R (relations R L)

variable {L}

/-- The class of a connected graph. -/
def graphClass (x : Graph L) : GraphSpace R L := Submodule.Quotient.mk (single x 1)

variable {R}

/-- A relation between connected graphs is zero in the module that they span. -/
theorem mk_eq_zero {x : Graph L →₀ R} (hx : x ∈ relations R L) :
    (Submodule.Quotient.mk x : GraphSpace R L) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hx)

/-- Isomorphic connected graphs have the same class. -/
theorem graphClass_relabel {n : ℕ} (D E : {D : Diagram (Fin n) L // D.Connected})
    (f : Equiv.Perm (Fin n)) (h : E.1 = D.1.relabel f) :
    graphClass R ⟨n, E⟩ = graphClass R ⟨n, D⟩ :=
  sub_eq_zero.1 (mk_eq_zero (Or.inl (Or.inl ⟨n, D, E, f, h, rfl⟩)))

/-- AS for connected graphs. -/
theorem graphClass_swap {n : ℕ} (D E : {D : Diagram (Fin n) L // D.Connected}) (v : Fin n)
    {i j : Fin 3} (hij : i ≠ j)
    (h : E.1 = D.1.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) :
    graphClass R ⟨n, E⟩ = - graphClass R ⟨n, D⟩ :=
  eq_neg_of_add_eq_zero_left (mk_eq_zero (Or.inl (Or.inr ⟨n, D, E, v, i, j, hij, h, rfl⟩)))

/-- IHX for connected graphs. -/
theorem graphClass_ihx {n : ℕ} (I H X : {D : Diagram (Fin n) L // D.Connected}) {v w : Fin n}
    (hvw : v ≠ w) (h : I.1.pair (Sum.inl (v, 0)) = Sum.inl (w, 0))
    (hH : H.1 = I.1.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))))
    (hX : X.1 = I.1.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) :
    graphClass R ⟨n, I⟩ = graphClass R ⟨n, H⟩ + graphClass R ⟨n, X⟩ := by
  have h0 : graphClass R ⟨n, I⟩ - graphClass R ⟨n, H⟩ - graphClass R ⟨n, X⟩ = 0 :=
    mk_eq_zero (Or.inr ⟨n, I, H, X, v, w, hvw, h, hH, hX, rfl⟩)
  rwa [sub_sub, sub_eq_zero] at h0

/-- Two linear maps that agree on the connected graphs are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : GraphSpace R L →ₗ[R] M}
    (h : ∀ x, f (graphClass R x) = g (graphClass R x)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun x => LinearMap.ext_ring (h x))

section lift

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The linear map given by a function on the connected graphs that respects isomorphisms, AS and
IHX. -/
def lift (f : Graph L → M) (hf : relations R L ⊆ LinearMap.ker (Finsupp.lift M R (Graph L) f)) :
    GraphSpace R L →ₗ[R] M :=
  Submodule.liftQ _ (Finsupp.lift M R (Graph L) f) (Submodule.span_le.2 hf)

/-- The linear map given by a function on the connected graphs has this function's value at the
class of every connected graph. -/
theorem lift_graphClass (f : Graph L → M) (hf) (x : Graph L) :
    lift (R := R) f hf (graphClass R x) = f x := by
  change Finsupp.lift M R (Graph L) f (single x 1) = f x
  simp

end lift

variable (R L)

/-- A connected graph as an element of the module of all graphs. -/
def toSpace : GraphSpace R L →ₗ[R] Space R L :=
  lift (fun x => Space.of R x.1 x.2.1) <| by
    rintro x ((⟨n, D, E, f, h, rfl⟩ | ⟨n, D, E, v, i, j, hij, h, rfl⟩) |
      ⟨n, I, H, X, v, w, hvw, h, hH, hX, rfl⟩)
    all_goals simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, Finsupp.lift_apply,
      sum_single_index, zero_smul, one_smul]
    · rw [h, Space.of_relabel, sub_self]
    · rw [h, Space.of_swap_slots n D.1 v hij, neg_add_cancel]
    · rw [hH, hX, Space.of_ihx n I.1 hvw h, add_sub_cancel_left, sub_self]

variable {L}

/-- The class of a connected graph goes to the class of this graph in the module of all graphs. -/
theorem toSpace_graphClass (x : Graph L) :
    toSpace R L (graphClass R x) = Space.of R x.1 x.2.1 := lift_graphClass ..

open scoped Classical in
/-- The connected graphs among all graphs, the others going to zero. -/
def ofSpace : Space R L →ₗ[R] GraphSpace R L :=
  Space.lift (fun n D => if h : D.Connected then graphClass R ⟨n, D, h⟩ else 0)
    (fun n D e => by
      by_cases h : D.Connected
      · rw [dif_pos h, dif_pos ((connected_relabel_iff e).2 h)]
        exact graphClass_relabel _ _ e rfl
      · rw [dif_neg h, dif_neg (mt (connected_relabel_iff e).1 h)])
    (fun n D v i j hij => by
      by_cases h : D.Connected
      · rw [dif_pos h, dif_pos ((connected_conj_swap_slots_iff v i j).2 h)]
        exact graphClass_swap _ _ v hij rfl
      · rw [dif_neg h, dif_neg (mt (connected_conj_swap_slots_iff v i j).1 h), neg_zero])
    (fun n D v w hvw hD => by
      have h1 := connected_conj_swap_ihx_iff hD (show (2 : Fin 3) ≠ 0 by decide)
        (show (1 : Fin 3) ≠ 0 by decide)
      have h2 := connected_conj_swap_ihx_iff hD (show (2 : Fin 3) ≠ 0 by decide)
        (show (2 : Fin 3) ≠ 0 by decide)
      by_cases h : D.Connected
      · rw [dif_pos h, dif_pos (h1.2 h), dif_pos (h2.2 h)]
        exact graphClass_ihx ⟨D, h⟩ _ _ hvw hD rfl rfl
      · rw [dif_neg h, dif_neg (mt h1.1 h), dif_neg (mt h2.1 h), add_zero])

/-- The map from the module of all graphs sends a connected graph to its class among the connected
graphs. -/
theorem ofSpace_of {n : ℕ} {D : Diagram (Fin n) L} (h : D.Connected) :
    ofSpace R (Space.of R n D) = graphClass R ⟨n, D, h⟩ := by
  rw [ofSpace, Space.lift_of, dif_pos h]

/-- A combination of connected graphs comes back when it is read in the module of all graphs and its
connected part is taken. -/
theorem ofSpace_toSpace (u : GraphSpace R L) : ofSpace R (toSpace R L u) = u := by
  have h : (ofSpace R).comp (toSpace R L) = LinearMap.id := hom_ext fun x => by
    rw [LinearMap.comp_apply, toSpace_graphClass, ofSpace_of R x.2.2, LinearMap.id_apply]
  exact LinearMap.congr_fun h u

/-- Connected graphs satisfy no relation in the module of all graphs but those that connected graphs
satisfy among themselves. -/
theorem toSpace_injective : Function.Injective (toSpace R L) :=
  Function.LeftInverse.injective (ofSpace_toSpace R)

variable (L) in
/-- The module given by the connected graphs maps onto the span of the connected graphs in the
module of all graphs. -/
theorem range_toSpace : LinearMap.range (toSpace R L) = connSubmodule R L := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨u, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    induction y using Finsupp.induction_linear with
    | zero => rw [Submodule.Quotient.mk_zero, map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [Submodule.Quotient.mk_add, map_add]; exact Submodule.add_mem _ hx hy
    | single x r =>
      have h : (Submodule.Quotient.mk (single x r) : GraphSpace R L) = r • graphClass R x := by
        rw [graphClass, ← Submodule.Quotient.mk_smul, smul_single, smul_eq_mul, mul_one]
      rw [h, map_smul, toSpace_graphClass]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨x.1, x.2.1, x.2.2, rfl⟩)
  · rintro _ ⟨n, D, hD, rfl⟩
    exact ⟨graphClass R ⟨n, D, hD⟩, toSpace_graphClass R _⟩

variable (L) in
/-- **The connected part is given by the connected graphs.** The module with the connected graphs
on the points `L` as generators and with AS and IHX for connected graphs as relations is the span of
the connected graphs in the module of all graphs. -/
theorem exists_linearEquiv_connSubmodule : ∃ e : GraphSpace R L ≃ₗ[R] connSubmodule R L,
    ∀ (n : ℕ) (D : Diagram (Fin n) L) (h : D.Connected),
      (e (graphClass R ⟨n, D, h⟩) : Space R L) = Space.of R n D :=
  ⟨(LinearEquiv.ofInjective _ (toSpace_injective R)).trans
    (LinearEquiv.ofEq _ _ (range_toSpace R L)), fun _ _ _ => toSpace_graphClass R _⟩

/-- A permutation of the points acts on the connected graphs by moving their univalent vertices. -/
def permute (σ : Equiv.Perm L) : GraphSpace R L →ₗ[R] GraphSpace R L :=
  lift (fun x => graphClass R ⟨x.1, x.2.1.relabelLegs σ, x.2.2.relabelLegs σ⟩) <| by
    intro x hx
    have h0 : toSpace R L ∘ₗ (Finsupp.lift (GraphSpace R L) R (Graph L) fun x =>
          graphClass R ⟨x.1, x.2.1.relabelLegs σ, x.2.2.relabelLegs σ⟩) =
        Space.relabelLegs R σ ∘ₗ toSpace R L ∘ₗ Submodule.mkQ _ :=
      Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
        simp only [LinearMap.comp_apply, lsingle_apply, Finsupp.lift_apply, zero_smul,
          sum_single_index, one_smul, toSpace_graphClass]
        exact (Space.relabelLegs_of R σ _ _).symm.trans (congrArg _ (toSpace_graphClass R x).symm)
    refine toSpace_injective R ?_
    have h1 := LinearMap.congr_fun h0 x
    rw [LinearMap.comp_apply] at h1
    rw [h1, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, mk_eq_zero hx,
      map_zero, map_zero]

/-- A permutation of the points sends the class of a connected graph to the class of the graph with
its univalent vertices moved. -/
theorem permute_graphClass (σ : Equiv.Perm L) {n : ℕ} {D : Diagram (Fin n) L} (h : D.Connected) :
    permute R σ (graphClass R ⟨n, D, h⟩) = graphClass R ⟨n, D.relabelLegs σ, h.relabelLegs σ⟩ :=
  lift_graphClass ..

/-- Reading a combination of connected graphs in the module of all graphs commutes with the
permutations of the points. -/
theorem toSpace_permute (σ : Equiv.Perm L) (u : GraphSpace R L) :
    toSpace R L (permute R σ u) = Space.relabelLegs R σ (toSpace R L u) := by
  have h : toSpace R L ∘ₗ permute R σ = Space.relabelLegs R σ ∘ₗ toSpace R L :=
    hom_ext fun ⟨n, D, hD⟩ => by
      rw [LinearMap.comp_apply, permute_graphClass, toSpace_graphClass, LinearMap.comp_apply,
        toSpace_graphClass, Space.relabelLegs_of]
  exact LinearMap.congr_fun h u

/-- The elements `u` of the module of the connected graphs on three points with
`σ(u) = sgn(σ) · u` for every permutation `σ` of the points. -/
def antisymmetric : Submodule ℚ (GraphSpace ℚ (Fin 3)) :=
  ⨅ σ : Equiv.Perm (Fin 3), LinearMap.eqLocus (permute ℚ σ) (Equiv.Perm.sign σ • LinearMap.id)

/-- An element of the module on three points is antisymmetric exactly when each permutation of the
points multiplies it by its sign. -/
theorem mem_antisymmetric {u : GraphSpace ℚ (Fin 3)} :
    u ∈ antisymmetric ↔ ∀ σ : Equiv.Perm (Fin 3), permute ℚ σ u = Equiv.Perm.sign σ • u := by
  simp [antisymmetric]

/-- **Vogel's module.** `Λ` is the module of the elements `u` with `σ(u) = sgn(σ) · u` in the module
that is spanned by the connected graphs on three points, subject to AS and IHX. -/
theorem exists_linearEquiv_lambda : ∃ e : antisymmetric ≃ₗ[ℚ] Lambda,
    ∀ u, Lambda.val (e u) = toSpace ℚ (Fin 3) u := by
  have h : antisymmetric.map (toSpace ℚ (Fin 3)) = Lambda := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨range_toSpace ℚ (Fin 3) ▸ LinearMap.mem_range_self _ u, fun σ => ?_⟩
      rw [← toSpace_permute, mem_antisymmetric.1 hu σ]
      exact map_zsmul _ _ _
    · rintro ⟨hx, hσ⟩
      rw [← range_toSpace] at hx
      obtain ⟨u, rfl⟩ := hx
      refine ⟨u, mem_antisymmetric.2 fun σ => toSpace_injective ℚ ?_, rfl⟩
      rw [toSpace_permute, hσ σ]
      exact (map_zsmul _ _ _).symm
  exact ⟨(Submodule.equivMapOfInjective _ (toSpace_injective ℚ) _).trans (LinearEquiv.ofEq _ _ h),
    fun u => rfl⟩

end Checks.ConnectedGraphs

end
