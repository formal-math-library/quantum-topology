import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.TrivalentDiagram
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open GraphVectorSpace

section TrivalentDiagramSanity

/-- A trivalent graph on two vertices with an edge joining them is connected. -/
theorem TrivalentGraph.connected_of_fin_two (Γ : TrivalentGraph (Fin 2) (Fin 3))
    (h : ∃ e, Γ.ends e = s(0, 1)) : Γ.Connected := by
  have hadj : Γ.toSimpleGraph.Adj 0 1 := by
    rw [TrivalentGraph.toSimpleGraph, SimpleGraph.fromRel_adj]
    exact ⟨by decide, Or.inl h⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, fun w => ?_⟩
  fin_cases w
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.reachable

/-- The theta graph, three edges joining two vertices. -/
def thetaGraph : TrivalentGraph (Fin 2) (Fin 3) where
  ends _ := s(0, 1)
  valence_eq_three := by decide

/-- The dumbbell, an edge joining two vertices each carrying a self-loop. -/
def dumbbellGraph : TrivalentGraph (Fin 2) (Fin 3) where
  ends := ![s(0, 1), s(0, 0), s(1, 1)]
  valence_eq_three := by decide

/-- The theta graph in `G_1⁰`. -/
def theta : LabelledTrivalentGraph 1 :=
  ⟨thetaGraph, TrivalentGraph.connected_of_fin_two _ ⟨0, rfl⟩⟩

/-- The dumbbell in `G_1⁰`. -/
def dumbbell : LabelledTrivalentGraph 1 :=
  ⟨dumbbellGraph, TrivalentGraph.connected_of_fin_two _ ⟨0, rfl⟩⟩

/-- A subspace of a `ℚ`-vector space containing `x + x` contains `x`. -/
theorem GraphVectorSpace.mem_of_add_self_mem {k : ℕ} {p : Submodule ℚ (GraphVectorSpace k)}
    {x : GraphVectorSpace k} (h : x + x ∈ p) : x ∈ p := by
  have h2 := p.smul_mem (1 / 2 : ℚ) h
  rwa [← two_smul ℚ x, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] at h2

/-- A map `Fin 3 → Sym2 (Fin 2)` with values among unordered pairs of points either has
two equal values, or takes each of its three possible values once. -/
theorem fin_three_cases_aux : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : Fin 2,
    (∃ i j : Fin 3, i ≠ j ∧ ![s(a₁, a₂), s(b₁, b₂), s(c₁, c₂)] ∘ Equiv.swap i j =
      ![s(a₁, a₂), s(b₁, b₂), s(c₁, c₂)]) ∨
    ∃ i j : Fin 3, i ≠ j ∧ ![s(a₁, a₂), s(b₁, b₂), s(c₁, c₂)] ∘ Equiv.swap i j =
      Sym2.map (Equiv.swap 0 1) ∘ ![s(a₁, a₂), s(b₁, b₂), s(c₁, c₂)] ∧
      ∃ e, ![s(a₁, a₂), s(b₁, b₂), s(c₁, c₂)] e = s(0, 1) := by
  decide

/-- `fin_three_cases_aux` for an arbitrary map `Fin 3 → Sym2 (Fin 2)`. -/
theorem fin_three_cases (f : Fin 3 → Sym2 (Fin 2)) :
    (∃ i j : Fin 3, i ≠ j ∧ f ∘ Equiv.swap i j = f) ∨
    ∃ i j : Fin 3, i ≠ j ∧ f ∘ Equiv.swap i j = Sym2.map (Equiv.swap 0 1) ∘ f ∧
      ∃ e, f e = s(0, 1) := by
  have h : f = ![f 0, f 1, f 2] := by funext e; fin_cases e <;> rfl
  rw [h]
  generalize f 0 = x
  generalize f 1 = y
  generalize f 2 = z
  induction x using Sym2.ind
  induction y using Sym2.ind
  induction z using Sym2.ind
  exact fin_three_cases_aux _ _ _ _ _ _

/-- A graph of `G_1⁰` lies in the label change subspace. -/
theorem GraphVectorSpace.of_mem_labelChange_aux (Γ : TrivalentGraph (Fin 2) (Fin 3))
    (hΓ : Γ.Connected) : of (⟨Γ, hΓ⟩ : LabelledTrivalentGraph 1) ∈ labelChange 1 := by
  apply mem_of_add_self_mem
  rcases fin_three_cases Γ.ends with ⟨i, j, hij, hsw⟩ | ⟨i, j, hij, hsw, e, he⟩
  · exact Submodule.subset_span (Or.inl ⟨⟨Γ, hΓ⟩, ⟨Γ, hΓ⟩, i, j, hij, hsw.symm, rfl⟩)
  · let Γ' : TrivalentGraph (Fin 2) (Fin 3) :=
      ⟨Γ.ends ∘ Equiv.swap i j, fun v =>
        (Equiv.sum_comp (Equiv.swap i j) fun e => (Γ.ends e).toMultiset.count v).trans
          (Γ.valence_eq_three v)⟩
    have hΓ' : Γ'.Connected := TrivalentGraph.connected_of_fin_two Γ' ⟨Equiv.swap i j e, by
      show Γ.ends (Equiv.swap i j (Equiv.swap i j e)) = _
      rw [Equiv.swap_apply_self, he]⟩
    have h₁ : of (⟨Γ', hΓ'⟩ : LabelledTrivalentGraph 1) + of ⟨Γ, hΓ⟩ ∈ labelChange 1 :=
      Submodule.subset_span (Or.inl ⟨⟨Γ, hΓ⟩, ⟨Γ', hΓ'⟩, i, j, hij, rfl, rfl⟩)
    have h₂ : of (⟨Γ', hΓ'⟩ : LabelledTrivalentGraph 1) - of ⟨Γ, hΓ⟩ ∈ labelChange 1 :=
      Submodule.subset_span (Or.inr ⟨⟨Γ, hΓ⟩, ⟨Γ', hΓ'⟩, 0, 1, by decide, hsw, rfl⟩)
    have e : of (⟨Γ, hΓ⟩ : LabelledTrivalentGraph 1) + of ⟨Γ, hΓ⟩ =
        (of ⟨Γ', hΓ'⟩ + of ⟨Γ, hΓ⟩) - (of ⟨Γ', hΓ'⟩ - of ⟨Γ, hΓ⟩) := by abel
    rw [e]
    exact Submodule.sub_mem _ h₁ h₂

/-- The outer picture of the IHX relation on the theta graph at its edge `0`. -/
def thetaOuter : Fin 3 → Sym2 (Fin 2 ⊕ Fin 4) :=
  ![s(.inl 0, .inl 1), s(.inr 0, .inr 2), s(.inr 1, .inr 3)]

/-- The number of self-loops of a graph in `G_1⁰`. -/
def loopCount (Γ : LabelledTrivalentGraph 1) : ℕ :=
  (Finset.univ.filter fun e => (Γ.1.ends e).IsDiag).card

/-- The functional `Γ ↦ 1 - (3/2)·#loops(Γ)` on `G_1`. -/
noncomputable def loopWeight : GraphVectorSpace 1 →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun Γ => 1 - 3 / 2 * (loopCount Γ : ℚ)

/-- If `x` occurs once in the edge ends of `outer`, at `e₀`, it does not occur at `e`. -/
theorem count_eq_zero_of_ne {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {outer : ι → Sym2 α} {e₀ e : ι} {x : α} (hsum : ∑ e, (outer e).toMultiset.count x = 1)
    (h₀ : x ∈ outer e₀) (he : e ≠ e₀) : (outer e).toMultiset.count x = 0 := by
  have h1 : 0 < (outer e₀).toMultiset.count x := Multiset.count_pos.2 (Sym2.mem_toMultiset.2 h₀)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)] at hsum
  have h2 : (outer e).toMultiset.count x ≤
      ∑ e' ∈ Finset.univ.erase e₀, (outer e').toMultiset.count x :=
    Finset.single_le_sum (f := fun e' => (outer e').toMultiset.count x)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨he, Finset.mem_univ e⟩)
  omega

/-- An edge outside the disk, ending at two distinct placeholders, becomes a self-loop
in exactly one of the I, H, X graphs (two vertices). -/
theorem ihx_edge_aux : ∀ (a b : Fin 2) (x y : Fin 2 ⊕ Fin 4), a ≠ b →
    (s(x, y) : Sym2 (Fin 2 ⊕ Fin 4)).toMultiset.count (.inl a) = 0 →
    (s(x, y) : Sym2 (Fin 2 ⊕ Fin 4)).toMultiset.count (.inl b) = 0 →
    (∀ i, (s(x, y) : Sym2 (Fin 2 ⊕ Fin 4)).toMultiset.count (.inr i) ≤ 1) →
    ((if (Sym2.map (Sum.elim id ![a, a, b, b]) s(x, y)).IsDiag then 1 else 0) +
      (if (Sym2.map (Sum.elim id ![a, b, a, b]) s(x, y)).IsDiag then 1 else 0) +
      (if (Sym2.map (Sum.elim id ![a, b, b, a]) s(x, y)).IsDiag then 1 else 0) : ℕ) = 1 := by
  decide

/-- `∑_{e : Fin 3} [e ≠ e₀] = 2`. -/
theorem sum_ite_ne_fin_three (e₀ : Fin 3) : ∑ e : Fin 3, (if e = e₀ then 0 else 1 : ℕ) = 2 := by
  revert e₀
  decide

/-- The three graphs of an IHX relation in `G_1⁰` have two self-loops in total. -/
theorem loopCount_ihx {I H X : LabelledTrivalentGraph 1} (h : IsIHX I H X) :
    loopCount I + loopCount H + loopCount X = 2 := by
  obtain ⟨a, b, e₀, outer, h₀, ha, hb, hs, hI, hH, hX⟩ := h
  have hab : a ≠ b := by
    rintro rfl
    have h2 : (outer e₀).toMultiset.count (.inl a) ≤ ∑ e, (outer e).toMultiset.count (.inl a) :=
      Finset.single_le_sum (f := fun e => (outer e).toMultiset.count (.inl a))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    rw [ha, h₀] at h2
    simp [Sym2.toMultiset] at h2
  simp only [loopCount, Finset.card_filter, hI, hH, hX, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun e _ => ?_).trans
    (sum_ite_ne_fin_three e₀ : ∑ e : Fin (3 * 1), (if e = e₀ then 0 else 1 : ℕ) = 2)
  by_cases he : e = e₀
  · subst he
    simp [h₀, hab]
  · rw [if_neg he]
    obtain ⟨x, y, hxy⟩ : ∃ x y, outer e = s(x, y) :=
      Sym2.ind (f := fun z => ∃ x y, z = s(x, y)) (fun x y => ⟨x, y, rfl⟩) (outer e)
    have c₁ := count_eq_zero_of_ne ha (by rw [h₀]; exact Sym2.mem_mk_left _ _) he
    have c₂ := count_eq_zero_of_ne hb (by rw [h₀]; exact Sym2.mem_mk_right _ _) he
    have c₃ : ∀ i, (outer e).toMultiset.count (.inr i) ≤ 1 := fun i =>
      le_of_le_of_eq (Finset.single_le_sum (f := fun e => (outer e).toMultiset.count (.inr i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)) (hs i)
    rw [hxy] at c₁ c₂ c₃ ⊢
    exact ihx_edge_aux a b x y hab c₁ c₂ c₃

/-- The six edges of the complete graph `K4` on `Fin 4`, in lexicographic order. -/
def k4Ends : Fin (3 * 2) → Sym2 (Fin (2 * 2)) :=
  ![s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)]

/-- The complete graph `K4`, with edge `e` labelled as in `k4Ends`. -/
def k4Graph : TrivalentGraph (Fin (2 * 2)) (Fin (3 * 2)) where
  ends := k4Ends
  valence_eq_three := by decide

/-- `K4` is connected. -/
theorem k4Graph_connected : k4Graph.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, fun w => ?_⟩
  by_cases hw : w = 0
  · subst hw
    exact SimpleGraph.Reachable.refl _
  · refine SimpleGraph.Adj.reachable ?_
    rw [TrivalentGraph.toSimpleGraph, SimpleGraph.fromRel_adj]
    refine ⟨Ne.symm hw, Or.inl ?_⟩
    revert w
    decide

/-- `K4` in `G_2⁰`. -/
def k4 : LabelledTrivalentGraph 2 :=
  ⟨k4Graph, k4Graph_connected⟩

/-- A vertex transposition permutes the edges of `K4` by a product of two edge
transpositions (an even permutation). -/
theorem exists_k4_swap : ∀ v w : Fin (2 * 2), v ≠ w → ∃ a b c d : Fin (3 * 2), a ≠ b ∧ c ≠ d ∧
    Sym2.map (Equiv.swap v w) ∘ k4Ends = k4Ends ∘ ⇑(Equiv.swap a b * Equiv.swap c d) := by
  decide

/-- The signed `K4` indicator of an edge-ends map `g`: `sign σ` if `g = k4Ends ∘ σ` for
an edge permutation `σ` (there is at most one), and `0` if there is none. -/
noncomputable def k4Sign (g : Fin (3 * 2) → Sym2 (Fin (2 * 2))) : ℚ :=
  ∑ σ : Equiv.Perm (Fin (3 * 2)), if g = k4Ends ∘ σ then ((Equiv.Perm.sign σ : ℤ) : ℚ) else 0

/-- Exchanging two edge labels changes the sign of `k4Sign`. -/
theorem k4Sign_comp_swap (g : Fin (3 * 2) → Sym2 (Fin (2 * 2))) {i j : Fin (3 * 2)}
    (hij : i ≠ j) : k4Sign (g ∘ Equiv.swap i j) = -k4Sign g := by
  unfold k4Sign
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have key : g ∘ Equiv.swap i j = k4Ends ∘ τ ↔
      g = k4Ends ∘ ⇑(Equiv.mulRight (Equiv.swap i j) τ) := by
    rw [Equiv.coe_mulRight, Equiv.Perm.coe_mul]
    constructor
    · intro h
      rw [← Function.comp_assoc, ← h]
      funext x
      simp
    · intro h
      rw [h]
      funext x
      simp
  by_cases h : g ∘ Equiv.swap i j = k4Ends ∘ τ
  · rw [if_pos h, if_pos (key.1 h), Equiv.coe_mulRight, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hij]
    push_cast
    ring
  · rw [if_neg h, if_neg (mt key.2 h), neg_zero]

/-- Exchanging two vertex labels does not change `k4Sign`. -/
theorem k4Sign_map_swap (g : Fin (3 * 2) → Sym2 (Fin (2 * 2))) {v w : Fin (2 * 2)}
    (hvw : v ≠ w) : k4Sign (Sym2.map (Equiv.swap v w) ∘ g) = k4Sign g := by
  obtain ⟨a, b, c, d, hab, hcd, hρ⟩ := exists_k4_swap v w hvw
  have hsign : Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d) = 1 := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]
    rfl
  unfold k4Sign
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b * Equiv.swap c d))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have key : Sym2.map (Equiv.swap v w) ∘ g = k4Ends ∘ τ ↔
      g = k4Ends ∘ ⇑(Equiv.mulLeft (Equiv.swap a b * Equiv.swap c d) τ) := by
    rw [Equiv.coe_mulLeft, Equiv.Perm.coe_mul (Equiv.swap a b * Equiv.swap c d),
      ← Function.comp_assoc, ← hρ]
    constructor
    · intro h
      rw [Function.comp_assoc, ← h]
      funext x
      simp [Sym2.map_map]
    · intro h
      rw [h]
      funext x
      simp [Sym2.map_map]
  by_cases h : Sym2.map (Equiv.swap v w) ∘ g = k4Ends ∘ τ
  · rw [if_pos h, if_pos (key.1 h), Equiv.coe_mulLeft, Equiv.Perm.sign_mul, hsign, one_mul]
  · rw [if_neg h, if_neg (mt key.2 h)]

/-- `k4Sign` takes the value `1` on `K4` itself. -/
theorem k4Sign_k4Ends : k4Sign k4Ends = 1 := by
  have hinj : Function.Injective k4Ends := by decide
  unfold k4Sign
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (3 * 2)))]
  · simp
  · intro σ _ hσ
    rw [if_neg]
    intro he
    exact hσ (Equiv.ext fun x => (hinj (congrFun he x)).symm)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The functional on `G_2` extending `k4Sign`. -/
noncomputable def k4Weight : GraphVectorSpace 2 →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun Γ => k4Sign Γ.1.ends

/-- `k4Weight` vanishes on the label change relations. -/
theorem labelChange_two_le_ker : labelChange 2 ≤ LinearMap.ker k4Weight := by
  rw [labelChange, Submodule.span_le]
  rintro _ (⟨Γ, Γ', i, j, hij, h, rfl⟩ | ⟨Γ, Γ'', v, w, hvw, h, rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, k4Weight, of,
      Finsupp.linearCombination_single, one_smul, h, k4Sign_comp_swap _ hij, neg_add_cancel]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, k4Weight, of,
      Finsupp.linearCombination_single, one_smul, h, k4Sign_map_swap _ hvw, sub_self]

/-- The dumbbell (two self-loops joined by an edge) is a connected trivalent graph: self-loops
are allowed and count twice towards the valence. -/
theorem TrivalentGraph.exists_dumbbell : ∃ Γ : TrivalentGraph (Fin 2) (Fin 3),
    Γ.ends = ![s(0, 1), s(0, 0), s(1, 1)] ∧ Γ.Connected :=
  ⟨dumbbellGraph, rfl, TrivalentGraph.connected_of_fin_two _ ⟨0, rfl⟩⟩

/-- `G_0⁰` is empty: the graph without vertices is not connected. -/
theorem LabelledTrivalentGraph.isEmpty_zero : IsEmpty (LabelledTrivalentGraph 0) :=
  ⟨fun Γ => by
    obtain ⟨v⟩ := SimpleGraph.Connected.nonempty Γ.2
    exact v.elim0⟩

/-- There is no trivalent graph with two vertices and one edge (valence is exactly three). -/
theorem TrivalentGraph.isEmpty_fin_two_fin_one : IsEmpty (TrivalentGraph (Fin 2) (Fin 1)) :=
  ⟨fun Γ => by
    have h := Γ.valence_eq_three 0
    rw [Fin.sum_univ_one] at h
    have h' := Multiset.count_le_card (0 : Fin 2) (Γ.ends 0).toMultiset
    rw [Sym2.card_toMultiset] at h'
    omega⟩

/-- The theta graph (2 vertices, 3 edges) has a labelling with `k = 1`. -/
theorem TrivalentGraph.nonempty_labelling_theta : Nonempty (thetaGraph.Labelling 1) :=
  ⟨⟨Equiv.refl _, Equiv.refl _⟩⟩

/-- The theta graph has no labelling with `k = 2`: labellings are bijections. -/
theorem TrivalentGraph.isEmpty_labelling_theta_two : IsEmpty (thetaGraph.Labelling 2) :=
  ⟨fun ℓ => by simpa using Fintype.card_congr ℓ.vertexLabel⟩

/-- `G_0 = 0`. -/
theorem GraphVectorSpace.subsingleton_zero : Subsingleton (GraphVectorSpace 0) := by
  have := LabelledTrivalentGraph.isEmpty_zero
  infer_instance

/-- The graphs of `G_k⁰` are linearly independent in `G_k` (they form a basis). -/
theorem GraphVectorSpace.linearIndependent_of (k : ℕ) :
    LinearIndependent ℚ (of : LabelledTrivalentGraph k → GraphVectorSpace k) :=
  Finsupp.linearIndependent_single_one (R := ℚ) (ι := LabelledTrivalentGraph k)

/-- The theta graph is killed by label change: exchanging two of its edge labels fixes it. -/
theorem GraphVectorSpace.of_theta_mem_labelChange : of theta ∈ labelChange 1 :=
  mem_of_add_self_mem
    (Submodule.subset_span (Or.inl ⟨theta, theta, (0 : Fin 3), (1 : Fin 3), by decide, rfl, rfl⟩))

/-- Every graph of `G_1⁰` (the theta graph and the six labelled dumbbells) lies in the label
change subspace. -/
theorem GraphVectorSpace.of_mem_labelChange_one (Γ : LabelledTrivalentGraph 1) :
    of Γ ∈ labelChange 1 :=
  of_mem_labelChange_aux Γ.1 Γ.2

/-- `K4` is not in the label change subspace of `G_2`: the label change relations do not span
all of `G_2` (the sign of the edge labelling of `K4` is a well-defined invariant). -/
theorem GraphVectorSpace.of_k4_not_mem_labelChange : of k4 ∉ labelChange 2 := by
  intro hmem
  have h := labelChange_two_le_ker hmem
  rw [LinearMap.mem_ker, k4Weight, of, Finsupp.linearCombination_single, one_smul] at h
  exact one_ne_zero (k4Sign_k4Ends.symm.trans h)

/-- The IHX relation at an edge of the theta graph: `Θ + D + Θ` is an IHX relation. -/
theorem GraphVectorSpace.theta_dumbbell_mem_ihx : of theta + of dumbbell + of theta ∈ ihx 1 :=
  Submodule.subset_span ⟨theta, dumbbell, theta,
    ⟨(0 : Fin 2), (1 : Fin 2), (0 : Fin 3), thetaOuter, rfl, by decide, by decide, by decide,
      by decide, by decide, by decide⟩, rfl⟩

/-- The theta graph is not in the IHX subspace of `G_1`. -/
theorem GraphVectorSpace.of_theta_not_mem_ihx : of theta ∉ ihx 1 := by
  have hle : ihx 1 ≤ LinearMap.ker loopWeight := by
    rw [ihx, Submodule.span_le]
    rintro _ ⟨I, H, X, h, rfl⟩
    have hc : ((loopCount I + loopCount H + loopCount X : ℕ) : ℚ) = 2 := by
      exact_mod_cast loopCount_ihx h
    push_cast at hc
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, loopWeight, of,
      Finsupp.linearCombination_single, one_smul]
    linarith
  have h0 : loopCount theta = 0 := by decide
  intro hmem
  have := hle hmem
  simp [loopWeight, of, Finsupp.linearCombination_single, h0] at this

/-- `A_0 = 0`. -/
theorem TrivalentDiagramSpace.subsingleton_zero : Subsingleton (TrivalentDiagramSpace 0) := by
  rw [Submodule.Quotient.subsingleton_iff]
  have := GraphVectorSpace.subsingleton_zero
  exact eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _

/-- `A_1 = 0` (Watanabe, Proposition 2.1, first half). -/
theorem TrivalentDiagramSpace.subsingleton_one : Subsingleton (TrivalentDiagramSpace 1) := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff,
    ← (Finsupp.basisSingleOne (R := ℚ) (ι := LabelledTrivalentGraph 1)).span_eq,
    Finsupp.coe_basisSingleOne, Submodule.span_le]
  rintro _ ⟨Γ, rfl⟩
  exact Submodule.mem_sup_right (of_mem_labelChange_one Γ)

/-- Every vertex of the edge-ends map `![s(0, 1), s(0, 0), s(1, 1)]` (the dumbbell)
has valence three, a self-loop counting twice. -/
theorem dumbbell_ends_valence (v : Fin 2) :
    ∑ e, (![s(0, 1), s(0, 0), s(1, 1)] e : Sym2 (Fin 2)).toMultiset.count v = 3 := by
  revert v
  decide

/-- The identity labelling of the complete graph `K4` (four vertices, six edges) with `k = 2`:
a pair of bijections `V(K4) ≃ {1, …, 4}` and `E(K4) ≃ {1, …, 6}`.
Catalogue: ht-def-labelling-of-a-trivalent-graph. -/
def TrivalentGraph.k4Labelling : k4Graph.Labelling 2 :=
  ⟨Equiv.refl _, Equiv.refl _⟩

/-- The dumbbell (an edge joining two vertices, each carrying a self-loop) is a trivalent graph
given by its edge ends and valences alone, and it is connected: self-loops are allowed. Catches
a definition of trivalent graphs that forbids self-loops.
Catalogue: ht-def-trivalent-graph. -/
theorem TrivalentGraph.connected_mk_dumbbell :
    (TrivalentGraph.mk ![s(0, 1), s(0, 0), s(1, 1)] dumbbell_ends_valence :
      TrivalentGraph (Fin 2) (Fin 3)).Connected :=
  TrivalentGraph.connected_of_fin_two _ ⟨0, rfl⟩

/-- Every vertex label is used: the vertex labelling of a labelling is onto `{1, …, 2k}`.
Catches a labelling whose vertex part is only an injection.
Catalogue: ht-def-labelling-of-a-trivalent-graph. -/
theorem TrivalentGraph.Labelling.vertexLabel_apply_symm {V E : Type*} [DecidableEq V]
    [Fintype E] {Γ : TrivalentGraph V E} {k : ℕ} (ℓ : Γ.Labelling k) (i : Fin (2 * k)) :
    ℓ.vertexLabel (ℓ.vertexLabel.symm i) = i :=
  ℓ.vertexLabel.apply_symm_apply i

/-- The graph with no vertices and no edges is trivalent, so the `ℚ`-span of all trivalent graphs
on `2·0` vertices, connected or not, is not zero: only connectedness excludes the empty graph
from `G_0⁰`. With `GraphVectorSpace.subsingleton_zero` it catches a `G_k` spanned by all
trivalent graphs rather than the connected ones.
Catalogue: ht-def-graph-vector-space-g-k. -/
@[simp] theorem TrivalentGraph.not_subsingleton_finsupp_zero :
    ¬ Subsingleton (TrivalentGraph (Fin (2 * 0)) (Fin (3 * 0)) →₀ ℚ) := by
  intro h
  let Γ : TrivalentGraph (Fin (2 * 0)) (Fin (3 * 0)) := ⟨Fin.elim0, fun v => v.elim0⟩
  have h1 := congrArg (fun x : TrivalentGraph (Fin (2 * 0)) (Fin (3 * 0)) →₀ ℚ => x Γ)
    (Subsingleton.elim (Finsupp.single Γ (1 : ℚ)) 0)
  simp at h1

/-- The IHX relation alone does not span `G_1`, since `Θ ∉ IHX`. With
`TrivalentDiagramSpace.subsingleton_one` it catches an `A_k` that omits the label change
relation. Catalogue: ht-def-space-of-trivalent-diagrams-a-k. -/
@[simp] theorem GraphVectorSpace.ihx_one_ne_top : ihx 1 ≠ ⊤ := by
  intro h
  apply of_theta_not_mem_ihx
  rw [h]
  exact Submodule.mem_top

/-- The quotient of `G_1` by the IHX relation alone is not zero (`A_1 = 0` needs the label change
relation). With `TrivalentDiagramSpace.subsingleton_one` it catches an `A_k` that omits the label
change relation. Catalogue: ht-def-space-of-trivalent-diagrams-a-k. -/
@[simp] theorem GraphVectorSpace.not_subsingleton_quotient_ihx_one :
    ¬ Subsingleton (GraphVectorSpace 1 ⧸ ihx 1) := by
  rw [Submodule.Quotient.subsingleton_iff]
  exact ihx_one_ne_top

/-- A trivalent graph with two vertices has no labelling with `k = 2`, whatever its edges: a
labelling is a pair of bijections, and `2 ≠ 4`. Catches a labelling by injections.
Catalogue: ht-def-labelling-of-a-trivalent-graph. -/
theorem TrivalentGraph.isEmpty_labelling_two_of_fin_two :
    ∀ Γ : TrivalentGraph (Fin 2) (Fin 3), IsEmpty (Γ.Labelling 2) :=
  fun _ => ⟨fun ℓ => by simpa using Fintype.card_congr ℓ.vertexLabel⟩

/-- The theta graph, given by its edge ends alone, is not in the IHX subspace of `G_1`. Catches
the pictorial sign `I - H + X`, under which `Θ - D + Θ` and `D - Θ + Θ` put `Θ` in IHX.
Catalogue: ht-def-ihx-relation. -/
theorem GraphVectorSpace.of_not_mem_ihx_of_ends_eq :
    ∀ Γ : LabelledTrivalentGraph 1, Γ.1.ends = (fun _ => s(0, 1)) → of Γ ∉ ihx 1 := by
  intro Γ h
  rw [show Γ = theta from Subtype.ext (TrivalentGraph.ext h)]
  exact of_theta_not_mem_ihx

/-- A labelling of the complete graph `K4` with `k = 2` that is not the identity: the vertex
bijection exchanges the labels of vertices `0` and `1`, and the edge bijection exchanges the
labels of edges `0` and `1` (an odd permutation of the six edge labels). By the source's label
change relation the labelled graph it produces is `-[K4]` modulo label change
(`TrivalentGraph.k4OddLabelling_mk_eq_neg`), while the identity labelling `k4Labelling` produces
`[K4]`. Catalogue: ht-def-labelling-of-a-trivalent-graph. -/
def TrivalentGraph.k4OddLabelling : k4Graph.Labelling 2 :=
  ⟨Equiv.swap 0 1, Equiv.swap 0 1⟩

/-- The edge bijection of `k4OddLabelling` is an odd permutation, so it differs from the edge
bijection of the identity labelling `k4Labelling`. Catches a labelling whose edge part is forced
to be the identity. Catalogue: ht-def-labelling-of-a-trivalent-graph. -/
theorem TrivalentGraph.sign_k4OddLabelling_edgeLabel :
    Equiv.Perm.sign k4OddLabelling.edgeLabel = -1 ∧
      k4OddLabelling.edgeLabel ≠ k4Labelling.edgeLabel := by
  refine ⟨Equiv.Perm.sign_swap (by decide), fun h => ?_⟩
  have h0 := congrArg (fun σ : Fin (3 * 2) ≃ Fin (3 * 2) => σ 0) h
  revert h0
  decide

/-- The source's label change fact at `k4OddLabelling`: the labelled graph `Γ'` it produces from
`K4` (edge `e` of `Γ'` joins the relabelled ends of the edge of `K4` labelled `e`) satisfies
`[Γ'] = -[K4]` modulo the label change relations, and so `[Γ'] ≠ [K4]`, the class produced by
the identity labelling `k4Labelling`. Catches a label change relation without the edge sign, or
with a vertex sign. Catalogue: ht-def-labelling-of-a-trivalent-graph. -/
theorem TrivalentGraph.k4OddLabelling_mk_eq_neg :
    ∃ Γ' : LabelledTrivalentGraph 2,
      (∀ e, Γ'.1.ends e =
        Sym2.map k4OddLabelling.vertexLabel (k4Graph.ends (k4OddLabelling.edgeLabel.symm e))) ∧
      (Submodule.Quotient.mk (of Γ') : GraphVectorSpace 2 ⧸ labelChange 2) =
        -Submodule.Quotient.mk (of k4) ∧
      (Submodule.Quotient.mk (of Γ') : GraphVectorSpace 2 ⧸ labelChange 2) ≠
        Submodule.Quotient.mk (of k4) := by
  have hc : ∀ Γ : TrivalentGraph (Fin (2 * 2)) (Fin (3 * 2)),
      (∀ w : Fin (2 * 2), w ≠ 0 → ∃ e, Γ.ends e = s(0, w)) → Γ.Connected := by
    intro Γ hΓ
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, fun w => ?_⟩
    by_cases hw : w = 0
    · subst hw
      exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      rw [TrivalentGraph.toSimpleGraph, SimpleGraph.fromRel_adj]
      exact ⟨Ne.symm hw, Or.inl (hΓ w hw)⟩
  let Γ₁ : LabelledTrivalentGraph 2 :=
    ⟨⟨k4Ends ∘ Equiv.swap 0 1, by decide⟩, hc _ (by decide)⟩
  let Γ₂ : LabelledTrivalentGraph 2 :=
    ⟨⟨Sym2.map (Equiv.swap 0 1) ∘ k4Ends ∘ Equiv.swap 0 1, by decide⟩, hc _ (by decide)⟩
  have h₁ : of Γ₁ + of k4 ∈ labelChange 2 :=
    Submodule.subset_span (Or.inl ⟨k4, Γ₁, 0, 1, by decide, rfl, rfl⟩)
  have h₂ : of Γ₂ - of Γ₁ ∈ labelChange 2 :=
    Submodule.subset_span (Or.inr ⟨Γ₁, Γ₂, 0, 1, by decide, rfl, rfl⟩)
  have hneg : of Γ₂ - -of k4 ∈ labelChange 2 := by
    rw [show of Γ₂ - -of k4 = (of Γ₂ - of Γ₁) + (of Γ₁ + of k4) by abel]
    exact Submodule.add_mem _ h₂ h₁
  refine ⟨Γ₂, fun e => rfl, ?_, fun h => ?_⟩
  · rw [← Submodule.Quotient.mk_neg]
    exact (Submodule.Quotient.eq _).2 hneg
  · have hpos : of Γ₂ - of k4 ∈ labelChange 2 := (Submodule.Quotient.eq _).1 h
    apply of_k4_not_mem_labelChange
    apply mem_of_add_self_mem
    rw [show of k4 + of k4 = (of Γ₂ - -of k4) - (of Γ₂ - of k4) by abel]
    exact Submodule.sub_mem _ hneg hpos

end TrivalentDiagramSanity

section Handshake

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- Counting edge ends (the handshake identity): a trivalent graph has `2 |E| = 3 |V|`. -/
theorem TrivalentGraph.two_mul_card_edges [Fintype V] (Γ : TrivalentGraph V E) :
    2 * Fintype.card E = 3 * Fintype.card V := by
  have h1 : ∑ v : V, ∑ e, (Γ.ends e).toMultiset.count v = 3 * Fintype.card V := by
    simp only [Γ.valence_eq_three, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have h2 : ∑ v : V, ∑ e, (Γ.ends e).toMultiset.count v = 2 * Fintype.card E := by
    rw [Finset.sum_comm]
    have : ∀ e : E, ∑ v : V, (Γ.ends e).toMultiset.count v = 2 := fun e => by
      rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a), Sym2.card_toMultiset]
    simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  omega

/-- The number of vertices of a trivalent graph is even. -/
theorem TrivalentGraph.even_card_vertices [Fintype V] (Γ : TrivalentGraph V E) :
    Even (Fintype.card V) := by
  have h := Γ.two_mul_card_edges
  rw [Nat.even_iff]
  omega

/-- A trivalent graph with `2k` vertices has `3k` edges. -/
theorem TrivalentGraph.card_edges_of_card_vertices [Fintype V] (Γ : TrivalentGraph V E) {k : ℕ}
    (hV : Fintype.card V = 2 * k) : Fintype.card E = 3 * k := by
  have h := Γ.two_mul_card_edges
  omega

/-- No trivalent graph has three vertices, whatever its edges. -/
theorem TrivalentGraph.isEmpty_fin_three : IsEmpty (TrivalentGraph (Fin 3) E) :=
  ⟨fun Γ => by
    have h := Γ.two_mul_card_edges
    rw [Fintype.card_fin] at h
    omega⟩

/-- No trivalent graph has four vertices and five edges. -/
theorem TrivalentGraph.isEmpty_fin_four_fin_five : IsEmpty (TrivalentGraph (Fin 4) (Fin 5)) :=
  ⟨fun Γ => by
    have h := Γ.two_mul_card_edges
    rw [Fintype.card_fin, Fintype.card_fin] at h
    omega⟩

/-- A labelling forces nothing new: a trivalent graph on `Fin (2 * k)` has exactly `3 * k` edges,
so the second bijection of a labelling exists. -/
theorem TrivalentGraph.nonempty_labelling_iff [Fintype V] (Γ : TrivalentGraph V E) (k : ℕ) :
    Nonempty (Γ.Labelling k) ↔ Fintype.card V = 2 * k := by
  constructor
  · rintro ⟨l⟩
    simpa using Fintype.card_congr l.vertexLabel
  · intro hV
    exact ⟨⟨Fintype.equivFinOfCardEq hV,
      Fintype.equivFinOfCardEq (Γ.card_edges_of_card_vertices hV)⟩⟩

end Handshake

section Connectivity

/-- Two disjoint theta graphs, on the vertices `0, 1` and on the vertices `2, 3`. -/
def twoThetaGraph : TrivalentGraph (Fin (2 * 2)) (Fin (3 * 2)) where
  ends := ![s(0, 1), s(0, 1), s(0, 1), s(2, 3), s(2, 3), s(2, 3)]
  valence_eq_three := by decide

/-- Two disjoint theta graphs form a trivalent graph on four vertices that is not connected: no
walk leaves the vertices `0, 1`. -/
theorem TrivalentGraph.not_connected_twoTheta : ¬ twoThetaGraph.Connected := by
  intro h
  have hadj : ∀ v w : Fin (2 * 2), twoThetaGraph.toSimpleGraph.Adj v w →
      (v.val < 2 ↔ w.val < 2) := by
    intro v w hvw
    rw [TrivalentGraph.toSimpleGraph, SimpleGraph.fromRel_adj] at hvw
    revert v w
    decide
  have key : ∀ {u v : Fin (2 * 2)}, twoThetaGraph.toSimpleGraph.Walk u v →
      (u.val < 2 ↔ v.val < 2) := by
    intro u v q
    induction q with
    | nil => exact Iff.rfl
    | cons hq _ ih => exact (hadj _ _ hq).trans ih
  obtain ⟨p⟩ := h.preconnected 0 2
  exact absurd ((key p).1 (by decide)) (by decide)

/-- No member of `G_2⁰` is the disjoint union of two theta graphs: the graphs of `G_k⁰` are
connected, which asks more than a vertex. -/
theorem LabelledTrivalentGraph.ends_ne_twoTheta (Γ : LabelledTrivalentGraph 2) :
    Γ.1.ends ≠ ![s(0, 1), s(0, 1), s(0, 1), s(2, 3), s(2, 3), s(2, 3)] := fun h =>
  TrivalentGraph.not_connected_twoTheta
    ((TrivalentGraph.ext h : Γ.1 = twoThetaGraph) ▸ Γ.2)

/-- The square `0, 1, 2, 3` with its two opposite sides `01` and `23` doubled. -/
def doubledSquareGraph : TrivalentGraph (Fin (2 * 2)) (Fin (3 * 2)) where
  ends := ![s(0, 1), s(0, 1), s(2, 3), s(2, 3), s(1, 2), s(3, 0)]
  valence_eq_three := by decide

/-- The square with two opposite sides doubled lies in `G_2⁰` although no edge joins its vertices
`0` and `2`: a connected graph need not have every two vertices adjacent. -/
theorem LabelledTrivalentGraph.exists_doubledSquare : ∃ Γ : LabelledTrivalentGraph 2,
    Γ.1.ends = ![s(0, 1), s(0, 1), s(2, 3), s(2, 3), s(1, 2), s(3, 0)] ∧
      ¬ Γ.1.toSimpleGraph.Adj 0 2 := by
  have hadj : ∀ v w : Fin (2 * 2), v ≠ w → (∃ e, doubledSquareGraph.ends e = s(v, w)) →
      doubledSquareGraph.toSimpleGraph.Adj v w := fun v w hvw h => by
    rw [TrivalentGraph.toSimpleGraph, SimpleGraph.fromRel_adj]
    exact ⟨hvw, Or.inl h⟩
  have h01 := hadj 0 1 (by decide) ⟨0, rfl⟩
  have h12 := hadj 1 2 (by decide) ⟨4, rfl⟩
  have h30 := hadj 3 0 (by decide) ⟨5, rfl⟩
  refine ⟨⟨doubledSquareGraph,
    (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, fun w => ?_⟩⟩, rfl, ?_⟩
  · fin_cases w
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h30.reachable.symm
  · change ¬ doubledSquareGraph.toSimpleGraph.Adj 0 2
    rw [TrivalentGraph.toSimpleGraph, SimpleGraph.fromRel_adj]
    decide

/-- `G_k⁰` is a finite set: a labelled graph is given by the ends of its `3k` edges. -/
theorem LabelledTrivalentGraph.finite (k : ℕ) : Finite (LabelledTrivalentGraph k) := by
  have : Finite (TrivalentGraph (Fin (2 * k)) (Fin (3 * k))) :=
    Finite.of_injective (fun Γ => Γ.ends) fun _ _ h => TrivalentGraph.ext h
  infer_instance

/-- Three unordered pairs of points of `Fin 2` that give valence three at both points
include the pair `s(0, 1)`. -/
theorem exists_eq_mk_zero_one_aux : ∀ x y z : Sym2 (Fin 2),
    (∀ v : Fin 2, x.toMultiset.count v + y.toMultiset.count v + z.toMultiset.count v = 3) →
      x = s(0, 1) ∨ y = s(0, 1) ∨ z = s(0, 1) := by
  decide

/-- Every trivalent graph with two vertices is connected. -/
theorem TrivalentGraph.connected_fin_two (Γ : TrivalentGraph (Fin 2) (Fin 3)) : Γ.Connected := by
  refine TrivalentGraph.connected_of_fin_two Γ ?_
  have h := exists_eq_mk_zero_one_aux (Γ.ends 0) (Γ.ends 1) (Γ.ends 2) fun v => by
    have := Γ.valence_eq_three v
    rwa [Fin.sum_univ_three] at this
  rcases h with h | h | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

/-- The labelled trivalent graphs with two vertices, as triples of unordered pairs. -/
def labelledTrivalentGraphOneEquiv : LabelledTrivalentGraph 1 ≃
    {p : Sym2 (Fin 2) × Sym2 (Fin 2) × Sym2 (Fin 2) // ∀ v : Fin 2,
      p.1.toMultiset.count v + p.2.1.toMultiset.count v + p.2.2.toMultiset.count v = 3} where
  toFun Γ := ⟨(Γ.1.ends 0, Γ.1.ends 1, Γ.1.ends 2), fun v => by
    have := Γ.1.valence_eq_three v
    rwa [Fin.sum_univ_three] at this⟩
  invFun p := ⟨⟨![p.1.1, p.1.2.1, p.1.2.2], fun v => by
    rw [Fin.sum_univ_three]
    exact p.2 v⟩, TrivalentGraph.connected_fin_two _⟩
  left_inv Γ := by
    apply Subtype.ext
    apply TrivalentGraph.ext
    funext e
    fin_cases e <;> rfl
  right_inv _ := rfl

/-- `G_1⁰` has seven elements: the theta graph, and the dumbbell with its three edges labelled in
each of the six possible ways. -/
theorem LabelledTrivalentGraph.card_one : Nat.card (LabelledTrivalentGraph 1) = 7 := by
  rw [Nat.card_congr labelledTrivalentGraphOneEquiv, Nat.card_eq_fintype_card]
  decide

end Connectivity

namespace HT.Witnesses.AlgebraicTopology.ConfigurationSpaceIntegral.TrivalentDiagram

end HT.Witnesses.AlgebraicTopology.ConfigurationSpaceIntegral.TrivalentDiagram

