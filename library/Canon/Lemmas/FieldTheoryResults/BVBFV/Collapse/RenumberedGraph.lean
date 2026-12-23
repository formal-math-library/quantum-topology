/-
Collapsing subgraphs with their bulk vertices renumbered.
-/
import Canon.Lemmas.FieldTheory.BVBFV.RenumberedGraph
import Canon.FieldTheoryResults.BVBFV.CollapsingGraph

/-!
# Renumbering the bulk vertices of a collapsing subgraph

The action has total degree `d = n + 1` at each bulk vertex.  So renumbering the bulk vertices of a
collapsing subgraph by a permutation `p` multiplies the product of its coefficients and edges, with
its Koszul sign, by `sgn p ^ d` and the sign of the new order of the leaves.

## Main definitions

* `FieldTheoryResults.BVBFV.CollapsingGraph.renumber`: the subgraph with renumbered bulk vertices.
* `FieldTheoryResults.BVBFV.CollapsingGraph.leafSign`: the sign of the new order of the leaves.

## Main results

* `FieldTheoryResults.BVBFV.CollapsingGraph.sign_mul_wedgeValue_renumber`: **the product of a subgraph.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV Supplements

variable {n : ℕ} {ι : Type}

/-- The items `b` and `x` are moved into the middle. -/
theorem perm_middle {α : Type} {A B P L a b c d : List α} {x : α} (h₁ : A.Perm (a ++ c))
    (h₂ : B.Perm (b ++ d)) (h₃ : (P ++ L).Perm (a ++ (c ++ d))) :
    (A ++ (B ++ [x])).Perm (P ++ (x :: b ++ L)) := by
  classical
  refine List.perm_iff_count.2 fun y => ?_
  have h₄ := h₁.count_eq y
  have h₅ := h₂.count_eq y
  have h₆ := h₃.count_eq y
  simp only [List.count_append, List.count_cons, List.count_nil] at h₄ h₅ h₆ ⊢
  omega

namespace CollapsingGraph

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {V : BFLikeTheory n M (1 : ι → ℤ)} {inA : Bool} {k m : ℕ}
  {I : Fin m → List ι} (p : Equiv.Perm (Fin (k + 1))) (Γ : CollapsingGraph V inA k I)

/-- A collapsing subgraph with its bulk vertices renumbered: `a` is the old vertex `p a`. -/
abbrev renumber : CollapsingGraph V inA k I where
  toFeynmanGraph := renumberGraph p Γ.toFeynmanGraph
  field_leaf h hh := by
    rw [← field_oldHalfEdge]
    exact Γ.field_leaf _ ((partner_oldHalfEdge h).trans (congrArg (Option.map _) hh))

/-- The leaves of the renumbered subgraph as half-edges of the old one. -/
def oldLeaves : List (FeynmanGraph.HalfEdge V Γ.monomial fun b => (inA, I b)) :=
  (renumberGraph p Γ.toFeynmanGraph).leaves.map (oldHalfEdge p Γ.toFeynmanGraph)

/-- The sign of the new order of the leaves. -/
def leafSign : ℤˣ :=
  reorderingSign (fun h => fieldDegree n (FeynmanGraph.HalfEdge.field h)) Γ.leaves (Γ.oldLeaves p)

theorem fibreDim_renumber : (Γ.renumber p).fibreDim = Γ.fibreDim :=
  rfl

theorem isLeft_oldHalfEdge (h) : (oldHalfEdge p Γ.toFeynmanGraph h).isLeft = h.isLeft := by
  rcases h with h | h <;> rfl

theorem length_edges_renumber : (Γ.renumber p).edges.length = Γ.edges.length := by
  rw [← (edges_renumberGraph_perm p Γ.toFeynmanGraph).length_eq, List.length_map]

theorem loops_renumber : (Γ.renumber p).loops = Γ.loops := by
  rw [loops, loops, ← (edges_renumberGraph_perm p Γ.toFeynmanGraph).countP_eq, List.countP_map]
  exact congrArg (fun j : ℕ => (j : ℤ) - k) (List.countP_congr fun e _ => Iff.of_eq
    (congrArg (· = true) (congrArg₂ and (isLeft_oldHalfEdge p Γ e.1).symm
      (isLeft_oldHalfEdge p Γ e.2).symm)))

theorem derivatives_renumber : (Γ.renumber p).derivatives = Γ.derivatives := by
  rw [derivatives, derivatives, ← (leaves_renumberGraph_perm p Γ.toFeynmanGraph).countP_eq,
    List.countP_map]
  exact List.countP_congr fun h _ =>
    Iff.of_eq (congrArg (· = true) (isLeft_oldHalfEdge p Γ h).symm)

theorem word_renumber : (Γ.renumber p).word = (Γ.oldLeaves p).map fun h => h.field.elim id id := by
  rw [word, oldLeaves, List.map_map]
  exact List.map_congr_left fun h _ => congrArg (Sum.elim id id) (field_oldHalfEdge h).symm

theorem formDegree_renumber : (Γ.renumber p).formDegree = Γ.formDegree := by
  rw [formDegree, formDegree, length_edges_renumber, fibreDim_renumber]
  exact congrArg (· + _ - _) (Equiv.sum_comp p fun v => V.coeffDegree (Γ.monomial v))

/-- The factors of the action at some vertices. -/
def actionFactors (L : List (Fin (k + 1) ⊕ Fin m)) : List Γ.ActionFactor :=
  L.flatMap fun a => some (Sum.inl a) ::
    (FeynmanGraph.halfEdgesAt V Γ.monomial (fun b => (inA, I b)) a).map (some ∘ Sum.inr)

/-- The total degree of the factors at a bulk vertex is the dimension. -/
theorem sum_actionFactors (a : Fin (k + 1)) :
    ((Γ.actionFactors [Sum.inl a]).map Γ.factorDegree).sum = (n + 1 : ℕ) := by
  have h : ∀ i : ι ⊕ ι, fieldDegree n i = shiftedDegree n 1 i := by
    rintro (i | i) <;> rfl
  rw [actionFactors, List.flatMap_singleton, List.map_cons, List.sum_cons, Nat.cast_succ,
    ← V.degree_eq (Γ.monomial a), Fin.sum_univ_def]
  simp only [← h, FeynmanGraph.halfEdgesAt, List.map_map]
  rfl

/-- A coefficient or half-edge as a factor of the action. -/
def factor : Fin (k + 1) ⊕ FeynmanGraph.HalfEdge V Γ.monomial (fun b => (inA, I b)) →
    Γ.ActionFactor :=
  some ∘ Sum.map Sum.inl id

/-- The factors in the order of the form of the subgraph, with the leaves in the order `L`. -/
def formFactors (L : List (FeynmanGraph.HalfEdge V Γ.monomial fun b => (inA, I b))) :
    List Γ.ActionFactor :=
  (productOrder Γ.toFeynmanGraph).map Γ.factor ++
    (none :: (List.finRange m).map (some ∘ Sum.inl ∘ Sum.inr) ++ L.map (some ∘ Sum.inr))

/-- The sign of a subgraph by the order of its factors. -/
theorem sign_eq_reorderingSign : Γ.sign = reorderingSign Γ.factorDegree
    (Γ.actionFactors ((List.finRange (k + 1)).map Sum.inl) ++
      (Γ.actionFactors ((List.finRange m).map Sum.inr) ++ [none])) (Γ.formFactors Γ.leaves) *
        ((n * (1 + Γ.edges.length + Γ.derivatives) : ℤ).negOnePow *
          (∏ b, wordSign n inA (I b).length) * wordSign n inA Γ.word.length) := by
  have h1 : (productOrder Γ.toFeynmanGraph).map Γ.factor =
      (List.finRange (k + 1)).map (some ∘ Sum.inl ∘ Sum.inl) ++
        Γ.edges.flatMap fun e => [some (Sum.inr e.1), some (Sum.inr e.2)] := by
    simp only [factor, productOrder, List.map_append, List.map_map, List.map_flatMap]
    rfl
  rw [formFactors, h1, ← List.append_assoc, ← List.append_assoc, ← mul_assoc, ← mul_assoc]
  simp only [actionFactors, ← List.flatMap_append]
  rfl

/-- The sign of the renumbered subgraph by the order of the old factors. -/
theorem sign_renumber : (Γ.renumber p).sign = reorderingSign Γ.factorDegree
    (Γ.actionFactors ((List.finRange (k + 1)).map (Sum.inl ∘ p)) ++
      (Γ.actionFactors ((List.finRange m).map Sum.inr) ++ [none]))
    (((productOrder (renumberGraph p Γ.toFeynmanGraph)).map
      (Sum.map p (oldHalfEdge p Γ.toFeynmanGraph))).map Γ.factor ++
        (none :: (List.finRange m).map (some ∘ Sum.inl ∘ Sum.inr) ++
          (Γ.oldLeaves p).map (some ∘ Sum.inr))) *
        ((n * (1 + Γ.edges.length + Γ.derivatives) : ℤ).negOnePow *
          (∏ b, wordSign n inA (I b).length) * wordSign n inA Γ.word.length) := by
  let ψ : (Γ.renumber p).ActionFactor → Γ.ActionFactor :=
    Option.map (Sum.map (Sum.map p id) (oldHalfEdge p Γ.toFeynmanGraph))
  have hψ : Injective ψ := Option.map_injective
    ((p.injective.sumMap injective_id).sumMap (Equiv.injective _))
  have hdeg : (Γ.renumber p).factorDegree = Γ.factorDegree ∘ ψ := by
    funext x
    rcases x with - | (v | b) | h
    · rfl
    · rfl
    · rfl
    · exact congrArg (fieldDegree n) (field_oldHalfEdge h).symm
  have hlen : (Γ.renumber p).word.length = Γ.word.length := by
    rw [word_renumber, List.length_map, word, List.length_map]
    exact (leaves_renumberGraph_perm p Γ.toFeynmanGraph).length_eq
  have hact : ∀ L : List (Fin (k + 1) ⊕ Fin m), ((Γ.renumber p).actionFactors L).map ψ =
      Γ.actionFactors (L.map (Sum.map p id)) := fun L => by
    rw [actionFactors, actionFactors, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun a _ => ?_
    rcases a with v | b
    · simp only [FeynmanGraph.halfEdgesAt, List.map_cons, List.map_map, Sum.map_inl]
      rfl
    · simp only [FeynmanGraph.halfEdgesAt, List.map_cons, List.map_map, Sum.map_inr]
      rfl
  rw [sign_eq_reorderingSign, length_edges_renumber, derivatives_renumber, hlen, hdeg,
    ← reorderingSign_map _ hψ]
  refine congrArg (· * _) (congrArg₂ (reorderingSign _) ?_ ?_)
  · rw [List.map_append, List.map_append, hact, hact, List.map_map, List.map_map]
    rfl
  · simp only [formFactors, oldLeaves, List.map_append, List.map_cons, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => ?_) rfl
    rcases x with a | h <;> rfl

theorem factor_injective : Injective Γ.factor :=
  (Option.some_injective _).comp (Sum.inl_injective.sumMap injective_id)

/-- The factors of the action in the order of the form. -/
theorem actionFactors_perm : (Γ.actionFactors ((List.finRange (k + 1)).map Sum.inl) ++
    (Γ.actionFactors ((List.finRange m).map Sum.inr) ++ [none])).Perm
      (Γ.formFactors Γ.leaves) := by
  have h1 : ∀ L : List (Fin (k + 1) ⊕ Fin m), (Γ.actionFactors L).Perm
      (L.map (some ∘ Sum.inl) ++ (L.flatMap (FeynmanGraph.halfEdgesAt V Γ.monomial
        (fun b => (inA, I b)))).map (some ∘ Sum.inr)) := fun L => by
    rw [List.map_flatMap]
    exact (List.map_append_flatMap_perm _ _ _).symm
  have h2 := (productOrder_append_perm Γ.toFeynmanGraph (List.Perm.refl _)).map Γ.factor
  rw [FeynmanGraph.halfEdges, List.flatMap_append, List.map_append, List.map_append, List.map_map,
    List.map_map, List.map_append, List.map_append, List.map_map, List.map_map] at h2
  have h3 := h1 ((List.finRange (k + 1)).map Sum.inl)
  have h4 := h1 ((List.finRange m).map Sum.inr)
  rw [List.map_map] at h3 h4
  exact perm_middle h3 h4 h2

/-- Each factor occurs once. -/
theorem nodup_formFactors : (Γ.formFactors Γ.leaves).Nodup := by
  have h1 : (Γ.leaves.map (some ∘ Sum.inr) : List Γ.ActionFactor) =
      (Γ.leaves.map Sum.inr).map Γ.factor := by
    rw [List.map_map]
    rfl
  have h2 := ((productOrder_append_perm Γ.toFeynmanGraph (List.Perm.refl _)).nodup_iff.2
    (nodup_map_halfEdges Γ.toFeynmanGraph)).map Γ.factor_injective
  rw [formFactors, h1]
  refine (List.perm_append_comm.append_left _).nodup_iff.2 ?_
  rw [← List.append_assoc, ← List.map_append]
  refine h2.append (List.nodup_cons.2 ⟨fun h => ?_, (List.nodup_finRange m).map
    ((Option.some_injective _).comp (Sum.inl_injective.comp Sum.inr_injective))⟩) fun x hx hx' => ?_
  · obtain ⟨b, -, hb⟩ := List.mem_map.1 h
    cases hb
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    rcases List.mem_cons.1 hx' with h | h
    · cases h
    · obtain ⟨b, -, hb⟩ := List.mem_map.1 h
      rcases y with y | y <;> cases hb

/-- **The product of a subgraph** after renumbering its bulk vertices. -/
theorem sign_mul_wedgeValue_renumber {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : Fin (k + 1) → HomForm W} (hF : ∀ a, (F a).1 = V.coeffDegree (Γ.monomial a))
    {G : FeynmanGraph.HalfEdge V Γ.monomial (fun b => (inA, I b)) ×
      FeynmanGraph.HalfEdge V Γ.monomial (fun b => (inA, I b)) → HomForm W}
    (hG : ∀ e, (G e).1 = n) {N : ℕ} (w : Fin N → W) :
    signValue (Γ.renumber p).sign * wedgeValue ((List.finRange (k + 1)).map (F ∘ p) ++
      (Γ.renumber p).edges.map fun e => G (oldHalfEdge p Γ.toFeynmanGraph e.1,
        oldHalfEdge p Γ.toFeynmanGraph e.2)) w =
    signValue (Equiv.Perm.sign p ^ (n + 1) * Γ.leafSign p * Γ.sign) *
      wedgeValue ((List.finRange (k + 1)).map F ++ Γ.edges.map G) w := by
  have hn := Γ.nodup_formFactors
  have hA := Γ.actionFactors_perm
  have hA' : (Γ.actionFactors ((List.finRange (k + 1)).map (Sum.inl ∘ p))).Perm
      (Γ.actionFactors ((List.finRange (k + 1)).map Sum.inl)) := by
    rw [← List.map_map]
    exact ((map_finRange_perm p).map _).flatMap_right _
  have hP := (productOrder_renumberGraph_perm p Γ.toFeynmanGraph).map Γ.factor
  have hL : ((Γ.oldLeaves p).map (some ∘ Sum.inr)).Perm
      (Γ.leaves.map (some ∘ Sum.inr) : List Γ.ActionFactor) :=
    (leaves_renumberGraph_perm p Γ.toFeynmanGraph).map _
  have h1 : reorderingSign Γ.factorDegree
      (Γ.actionFactors ((List.finRange (k + 1)).map (Sum.inl ∘ p)))
      (Γ.actionFactors ((List.finRange (k + 1)).map Sum.inl)) = Equiv.Perm.sign p ^ (n + 1) := by
    have h : ∀ L : List (Fin (k + 1)), Γ.actionFactors (L.map Sum.inl) =
        L.flatMap fun a => Γ.actionFactors [Sum.inl a] := fun L => by
      simp only [actionFactors, List.flatMap_map, List.flatMap_singleton]
    rw [← List.map_map, h, h]
    exact reorderingSign_flatMap_perm p _ Γ.sum_actionFactors
      (h _ ▸ (hA.nodup_iff.2 hn).of_append_left)
  have h2 : reorderingSign Γ.factorDegree (Γ.leaves.map (some ∘ Sum.inr))
      ((Γ.oldLeaves p).map (some ∘ Sum.inr)) = Γ.leafSign p :=
    reorderingSign_map _ ((Option.some_injective _).comp Sum.inr_injective) _ _
  have h3 : Γ.factorDegree ∘ Γ.factor = productDegree Γ.toFeynmanGraph := by
    funext x
    rcases x with a | h <;> rfl
  have h4 : ∀ a b s r c : ℤˣ, a * b * s * r * c * s = a * b * (r * c) := fun a b s r c => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [mul_assoc]
  rw [sign_renumber, sign_eq_reorderingSign, formFactors, reorderingSign_parts _ hn hA hA' hP hL,
    h1, h2, reorderingSign_map _ Γ.factor_injective, h3,
    wedgeValue_renumberGraph p Γ.toFeynmanGraph hF hG, ← mul_assoc, ← signValue_mul, h4]

end CollapsingGraph

end FieldTheoryResults.BVBFV
