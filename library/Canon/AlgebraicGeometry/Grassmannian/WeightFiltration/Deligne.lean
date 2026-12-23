/-
Deligne's weight filtration on the cohomology of a complex variety.
-/
import Canon.Algebra.Module.GradedModule.FilteredVectorSpace
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Hypercovering
import Canon.AlgebraicTopology.SingularCohomology

/-!
# The weight filtration of a complex variety

Let `X` be a complex variety with the points `M`, and let the smooth varieties `U_p` be a proper
hypercovering of `X`, with the inclusions `j_p : U_p → X_p` in smooth projective varieties and
normal crossings at infinity.  The cohomology of `M` is that of the total complex of the complexes
`R j_p_* ℚ`.  Deligne's filtration `W_k` of `H^i(M; ℚ)` consists of the classes that come from the
canonical truncations of these complexes to the degrees `≤ k - i + p`.

Here `R j_p_* ℚ` is the complex of the singular cochains of `U_p`, restricted to the open subsets of
`X_p`.  The cohomology of `X_p` with values in such a complex is given by Čech cochains, for the
coverings of `X_p` by a neighbourhood of each of its points.

## Main definitions

* `Module.Grassmannian.weightFiltration M X i`: the filtration `W` on `H^i(M; ℚ)`.
-/

open AlgebraicTopology Module Topology

noncomputable section

attribute [local instance] Grassmannian.classicalTopology

namespace FurtherNotions

/-- The singular cochains of the space `S` that on the subset `V` belong to the **canonical
truncation** to the degrees `≤ m`: in the degree `q` all cochains for `q < m`, those that are
cocycles on `V` for `q = m`, and those that are zero on `V` for `q > m`. -/
def truncatedCochains {S : Type} [TopologicalSpace S] (V : Set S) (m : ℤ) (q : ℕ) :
    Submodule ℚ (singularCochain S ℚ q) :=
  (if q < m then ⊤ else if q = m then singularCocyclesB ℚ V ℚ q else ⊥).comap
    (singularCochainMap ℚ ℚ q ⟨Subtype.val, continuous_subtype_val⟩)

theorem truncatedCochains_mono {S : Type} [TopologicalSpace S] {V V' : Set S} (hV : V ⊆ V')
    {m m' : ℤ} (hm : m ≤ m') {q : ℕ} : truncatedCochains V' m q ≤ truncatedCochains V m' q := by
  intro a ha
  let f : C(V, V') := ⟨Set.inclusion hV, continuous_inclusion hV⟩
  have hf : singularCochainMap ℚ ℚ q ⟨Subtype.val, continuous_subtype_val⟩ a =
    singularCochainMap ℚ ℚ q f (singularCochainMap ℚ ℚ q ⟨Subtype.val, continuous_subtype_val⟩ a) :=
    rfl
  unfold truncatedCochains at *
  rw [Submodule.mem_comap] at *
  rw [hf]
  split_ifs at * with h1 h2 h3 h4 h5 h6 <;> first | trivial | omega | skip
  · exact (singularCocycleMap ℚ ℚ q f ⟨_, ha⟩).2
  all_goals
    rw [(Submodule.mem_bot ℚ).1 ha, map_zero]
    exact zero_mem _

namespace CompactifiedHypercovering

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}

/-- The variety `U_p` of the hypercovering `H`: the points of its compactification `X_p` that lie
over `M`, with their images in `M`. -/
abbrev openPart (H : CompactifiedHypercovering X r) (p : Fin (r + 1)) : Type :=
  {y : (H.levels.obj p).points × M // H.toBase p y.1 = y.2}

/-- The faces of the points of `U_(p + 1)`. -/
def openPartFace (H : CompactifiedHypercovering X r) (p : ℕ) (hp : p + 1 < r + 1)
    (j : Fin (p + 2)) : C(H.openPart ⟨p + 1, hp⟩, H.openPart ⟨p, Nat.lt_of_succ_lt hp⟩) :=
  ⟨Subtype.map (Prod.map (H.levels.face p hp j) id) fun y hy => (H.toBase_face p hp j y.1).trans hy,
    ((H.levels.continuous_face p hp j).prodMap continuous_id).subtype_map _⟩

/-- The **cochains** of the hypercovering `H`: for each `p` the Čech cochains of `X_p`, of each
degree `b`, with values in the singular cochains of `U_p`, of each degree `q`. -/
abbrev Cochain (H : CompactifiedHypercovering X r) : Type :=
  ∀ (p : Fin (r + 1)) (b q : ℕ), (Fin (b + 1) → (H.levels.obj p).points) →
    singularCochain (H.openPart p) ℚ q

/-- The coboundaries of the singular cochains. -/
def simplexCoboundary (H : CompactifiedHypercovering X r) (v : H.Cochain) : H.Cochain
  | _, _, 0, _ => 0
  | p, b, q + 1, x => singularCoboundary ℚ _ ℚ q (v p b q x)

/-- The Čech coboundary, the alternating sum over the points that are left out. -/
def cechCoboundary (H : CompactifiedHypercovering X r) (v : H.Cochain) : H.Cochain
  | _, 0, _, _ => 0
  | p, b + 1, q, x => ∑ j : Fin (b + 2), (-1 : ℚ) ^ (j : ℕ) • v p b q (x ∘ j.succAbove)

/-- The alternating sum of the pull-backs along the faces of the hypercovering. -/
def faceCoboundary (H : CompactifiedHypercovering X r) (v : H.Cochain) : H.Cochain
  | ⟨0, _⟩, _, _, _ => 0
  | ⟨p + 1, hp⟩, b, q, x => ∑ j : Fin (p + 2), (-1 : ℚ) ^ (j : ℕ) •
      singularCochainMap ℚ ℚ q (H.openPartFace p hp j)
        (v ⟨p, Nat.lt_of_succ_lt hp⟩ b q (H.levels.face p hp j ∘ x))

/-- The **coboundary of the total complex** is the sum of these three, with signs. -/
def coboundary (H : CompactifiedHypercovering X r) : H.Cochain →ₗ[ℚ] H.Cochain where
  toFun v p b q x := H.simplexCoboundary v p b q x + (-1 : ℚ) ^ q • H.cechCoboundary v p b q x +
    (-1 : ℚ) ^ (q + b) • H.faceCoboundary v p b q x
  map_add' v w := by
    funext ⟨p, hp⟩ b q x
    cases p <;> cases b <;> cases q <;>
      simp only [simplexCoboundary, cechCoboundary, faceCoboundary, Pi.add_apply, map_add,
        Finset.sum_add_distrib, smul_add, add_zero, zero_add, smul_zero] <;> abel
  map_smul' a v := by
    funext ⟨p, hp⟩ b q x
    cases p <;> cases b <;> cases q <;>
      simp only [simplexCoboundary, cechCoboundary, faceCoboundary, Pi.smul_apply, RingHom.id_apply,
        map_smul, smul_add, Finset.smul_sum, smul_comm a, smul_zero]

/-- The pull-back of the singular cochains of `M` to `U_0`, as cochains of the hypercovering. -/
def pullback (H : CompactifiedHypercovering X r) (i : ℕ) : singularCochain M ℚ i →ₗ[ℚ] H.Cochain :=
  LinearMap.single ℚ _ 0 ∘ₗ LinearMap.single ℚ _ 0 ∘ₗ LinearMap.single ℚ _ i ∘ₗ
    LinearMap.pi fun _ => singularCochainMap ℚ ℚ i ⟨fun y : H.openPart 0 => y.1.2, by fun_prop⟩

/-- The cochains of the hypercovering with values in the **canonical truncations** of the complexes
`R j_p_* ℚ` to the degrees `≤ m + p`: the value at the points `x` belongs to the truncation on the
intersection of their neighbourhoods. -/
def truncation (H : CompactifiedHypercovering X r) (m : ℤ) : Submodule ℚ H.Cochain where
  carrier := {w | ∃ N : ∀ p, (H.levels.obj p).points → Set (H.levels.obj p).points,
    (∀ p x, N p x ∈ 𝓝 x) ∧ ∀ p b q (x : Fin (b + 1) → (H.levels.obj p).points),
      w p b q x ∈ truncatedCochains {y | ∀ j, y.1.1 ∈ N p (x j)} (m + p) q}
  zero_mem' := ⟨fun _ _ => Set.univ, fun _ _ => Filter.univ_mem, fun _ _ _ _ => zero_mem _⟩
  add_mem' := fun ⟨N, hN, h⟩ ⟨N', hN', h'⟩ => ⟨fun p x => N p x ∩ N' p x,
    fun p x => Filter.inter_mem (hN p x) (hN' p x), fun p b q x => add_mem
      (truncatedCochains_mono (Set.ofPred_subset_ofPred.2 fun _ h j => (h j).1) le_rfl (h p b q x))
      (truncatedCochains_mono (Set.ofPred_subset_ofPred.2 fun _ h j => (h j).2) le_rfl
        (h' p b q x))⟩
  smul_mem' := fun a _ ⟨N, hN, h⟩ => ⟨N, hN, fun p b q x => Submodule.smul_mem _ a (h p b q x)⟩

/-- The classes of `H^i(M; ℚ)` of weight at most `k` on the hypercovering `H`, those that come from
the truncations to the degrees `≤ k - i + p`: the pull-back of a cocycle of the class is
cohomologous to a cochain with values in these. -/
def weightLE {i : ℕ} (H : CompactifiedHypercovering X (i + 1)) (k : ℕ) :
    Submodule ℚ (singularCohomologyB ℚ M ℚ i) :=
  ((H.truncation (k - i) ⊔ LinearMap.range H.coboundary).comap
    (H.pullback i ∘ₗ (singularCocyclesB ℚ M ℚ i).subtype)).map (Submodule.mkQ _)

theorem weightLE_mono {i : ℕ} (H : CompactifiedHypercovering X (i + 1)) : Monotone H.weightLE :=
  fun _ _ h => Submodule.map_mono (Submodule.comap_mono (sup_le_sup_right
    (fun _ ⟨N, hN, hw⟩ => ⟨N, hN, fun p b q x =>
      truncatedCochains_mono subset_rfl (by omega) (hw p b q x)⟩) _))

end CompactifiedHypercovering

end FurtherNotions

open FurtherNotions

/-- **Deligne's weight filtration** on the cohomology `H^i(M; ℚ)` of a complex variety `X` with the
points `M`.  A class has weight at most `k` when on every smooth hypercovering of `X` with normal
crossings compactifications it comes from the canonical truncations to the degrees `≤ k - i + p`.
The levels `0, …, i + 1` of a hypercovering determine `H^i`.  Each single hypercovering gives this
filtration, and so does Deligne's construction with all levels, by
`ComparisonTheorems.DeligneWeight.weightFiltration_eq_proved`.

See more: ors-hilbert-scheme-plane p.3
Convention: the canonical truncations of `R j_p_* ℚ` to the degrees `≤ k - i + p`, on every smooth hypercovering, as all give the same filtration (Deligne, Théorie de Hodge III, 8.1 and 8.2); weights are natural numbers; the cohomology is the ordinary one, for projective varieties that with compact supports. `R j_p_* ℚ` is given by singular cochains and Čech coverings. -/
def Module.Grassmannian.weightFiltration (M : Type) [TopologicalSpace M] (X : ComplexVariety M)
    (i : ℕ) : IncreasingFiltration ℚ (singularCohomologyB ℚ M ℚ i) where
  toFun k := ⨅ H : CompactifiedHypercovering X (i + 1), H.weightLE k
  monotone _ _ h := iInf_mono fun H => H.weightLE_mono h
