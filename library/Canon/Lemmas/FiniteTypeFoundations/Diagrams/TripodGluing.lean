/-
Tripods glued into struts that wire their legs.
-/
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingQuad
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingLinks
import Canon.Jacobi.Operations
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianIteration
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Tripods glued into struts

Every graph without struts is a disjoint union of tripods, each leg with a colour of its own,
glued into the struts which wire the half-edges at the vertices to one another and to the colours
of the legs.

## Main definitions and results

* `Jacobi.Diagram.tripods`: the disjoint tripods; `of_tripods_succ`.
* `DiagramSpace.pairing_tripods`, `JacobiSeries.pairing_tripods`: the gluing.
* `JacobiSeries.pairing_tripods_mul`: the gluing into any series on the legs.
-/

noncomputable section

namespace Jacobi.Diagram

variable (V : Type*) [Finite V]

/-- The graph of one tripod at each vertex, the legs named by the half-edges. -/
def tripods : Diagram V (V × Fin 3) where
  pair := Equiv.sumComm (V × Fin 3) (V × Fin 3)
  pair_pair x := by rcases x with x | x <;> rfl
  pair_ne x := by rcases x with x | x <;> simp

end Jacobi.Diagram

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts

namespace DiagramSpace

variable {C D S : Type}

/-- **Tripods are a product of tripods.** -/
theorem of_tripods_succ (p : ℕ) (col : Fin (p + 1) × Fin 3 → C) :
    of ℚ (Diagram.tripods (Fin (p + 1))) col =
      of ℚ (Diagram.tripods (Fin p)) (fun s => col (s.1.castSucc, s.2)) *
        of ℚ Diagram.tripod (fun i => col (Fin.last p, i)) := by
  classical
  rw [of_mul_of]
  let e : (Fin p × Fin 3) ⊕ Fin 3 ≃ Fin (p + 1) × Fin 3 :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueProd (Fin 3) (Fin 1)).symm).trans
      ((Equiv.sumProdDistrib (Fin p) (Fin 1) (Fin 3)).symm.trans
        (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin 3))))
  have h : ((Diagram.tripods (Fin p)).sum Diagram.tripod).map
      (Equiv.sumCongr (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin 3))) e) =
      Diagram.tripods (Fin (p + 1)) := by
    refine Diagram.ext fun x => ?_
    obtain ⟨x, rfl⟩ := (Equiv.sumCongr (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin 3))) e
      ).surjective x
    rw [Diagram.map_pair_apply]
    rcases x with ⟨v | v, i⟩ | (⟨v, i⟩ | i)
    · rfl
    · obtain rfl := Subsingleton.elim v 0
      rfl
    · rfl
    · rfl
  rw [← h]
  exact of_map _ finSumFinEquiv e _ col fun l => by rcases l with ⟨v, i⟩ | i <;> rfl

/-- A factor in the kept colours of the second series passes through the pairing. -/
theorem pairing_mul_inl (x : DiagramSpace ℚ (C ⊕ S)) (z : DiagramSpace ℚ D)
    (y : DiagramSpace ℚ (D ⊕ S)) :
    pairing ℚ C D S x (recolour ℚ Sum.inl z * y) =
      pairing ℚ C D S x y * recolour ℚ Sum.inr z := by
  rw [pairing_eq_wick, pairing_eq_wick, map_mul (recolour ℚ pairingInr), recolour_recolour_apply,
    ← wick_mul_inl, recolour_recolour_apply]
  congr 1
  rw [mul_comm (recolour ℚ _ z), ← mul_assoc]
  rfl

/-- The weight of the pairs of half-edges joined by an edge. -/
def edgeWeight {V L : Type} [DecidableEq V] [DecidableEq L] (G : Diagram V L) :
    Sym2 (V × Fin 3) → ℚ :=
  Sym2.lift ⟨fun s t => if G.pair (Sum.inl s) = Sum.inl t then 1 else 0, fun s t =>
    if_congr ⟨fun h => by rw [← h, G.pair_pair], fun h => by rw [← h, G.pair_pair]⟩ rfl rfl⟩

variable {L : Type} [Fintype L] [DecidableEq L] [Fintype D]

/-- **Tripods glued into the struts of the edges between vertices and into a series on the legs**
are the graph glued into that series. -/
theorem pairing_tripods_mul {p : ℕ} (G : Diagram (Fin p) L) (sl : L → Fin p × Fin 3)
    (hsl : ∀ l, G.pair (Sum.inr l) = Sum.inl (sl l)) {K M : ℕ}
    (hK : 2 * p < K) (hM : 2 * K ≤ M) (Y : DiagramSpace ℚ (D ⊕ L)) :
    pairing ℚ Empty D (Fin p × Fin 3) (of ℚ (Diagram.tripods (Fin p)) Sum.inr)
        (recolour ℚ Sum.inr (expQuad (edgeWeight G) M) *
          recolour ℚ (Sum.map id sl) Y) =
      pairing ℚ Empty D L (of ℚ G Sum.inr) Y := by
  classical
  let H := Fin p × Fin 3
  set P := of ℚ (Diagram.tripods (Fin p)) (Sum.inr : H → Empty ⊕ H) with hP
  have hPK : degreeTrunc ℚ _ K P = P := by
    rw [hP, degreeTrunc_of, if_pos]
    simp only [Fintype.card_fin, Fintype.card_prod]
    omega
  conv_lhs => rw [← hPK, pairing_expQuad_mul (edgeWeight G) (by omega), ← pairing_glueExp, hPK]
  rw [pairing_recolour_right]
  set X := mix (blockColours (adjointColours sl)) (glueExp 0 (rightWeight (edgeWeight G)) P)
    with hXdef
  -- the only pairing of the legs that counts is that of the edges between vertices
  let m : LegPairs H := ⟨fun s => Sum.elim id (fun _ => s) (G.pair (Sum.inl s)), fun s => by
    rcases h : G.pair (Sum.inl s) with t | l
    · have h' : G.pair (Sum.inl t) = Sum.inl s := by rw [← h, G.pair_pair]
      show Sum.elim id _ (G.pair (Sum.inl (Sum.elim id _ (G.pair (Sum.inl s))))) = s
      rw [h, Sum.elim_inl, id_eq, h']
      rfl
    · simp [h]⟩
  have hfix : ∀ s, m.1 s = s ↔ ∃ l, sl l = s := by
    intro s
    constructor
    · intro hs
      rcases h : G.pair (Sum.inl s) with t | l
      · simp only [m, h, Sum.elim_inl, id_eq] at hs
        exact absurd (hs ▸ h) (G.pair_ne _)
      · refine ⟨l, Sum.inl_injective (β := L) ?_⟩
        rw [← hsl, ← h, G.pair_pair]
    · rintro ⟨l, rfl⟩
      simp [m, ← hsl]
  have hslinj : Function.Injective sl := fun l l' e => Sum.inr_injective
    (G.pair_injective ((hsl l).trans ((congrArg Sum.inl e).trans (hsl l').symm)))
  let u : L ≃ {s : H // m.1 s = s} := Equiv.ofBijective (fun l => ⟨sl l, (hfix _).mpr ⟨l, rfl⟩⟩)
    ⟨fun l l' e => hslinj (congrArg Subtype.val e), fun ⟨s, hs⟩ => by
      obtain ⟨l, rfl⟩ := (hfix s).mp hs
      exact ⟨l, rfl⟩⟩
  have hu : ∀ l, (u l).1 = sl l := fun _ => rfl
  have hchase : ∀ (q : LegPairs H) (s : H) (n : ℕ), 0 < n →
      (Diagram.tripods (Fin p)).chase q.1 n (Sum.inr s) =
        if q.1 s = s then Sum.inr s else Sum.inl (q.1 s) := by
    rintro q s (_ | n) hn
    · omega
    rw [Diagram.chase]
    simp only [Diagram.legMap, Sum.map_inr, Sum.inr.injEq]
    split_ifs
    · rfl
    · exact (Diagram.tripods (Fin p)).chase_of_fixed q.1 n rfl
  have hcard : ∀ s : H, 0 < Fintype.card H := fun s => Fintype.card_pos_iff.mpr ⟨s⟩
  have hloops : (Diagram.tripods (Fin p)).glueLoops m.1 = 0 := by
    rw [Diagram.glueLoops, Finset.card_eq_zero, Finset.image_eq_empty,
      Finset.filter_eq_empty_iff]
    intro s _
    rw [not_not, hchase m s _ (hcard s)]
    split_ifs with h
    · simp [Diagram.legMap, h]
    · rfl
  have hglue : (Diagram.tripods (Fin p)).glue m.1
      ((Diagram.tripods (Fin p)).glueValid_of_involutive m.2) =
      G.map (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.refl (Fin 3))) u) := by
    refine Diagram.ext fun x => Diagram.glueIncl_injective m.1 ?_
    rw [Diagram.glueIncl_glue_pair, Diagram.glueEnd]
    rcases x with s | l
    · show Diagram.chase _ m.1 _ (Sum.inr s) = _
      rw [hchase m s _ (hcard s), Diagram.map_pair]
      rcases h : G.pair (Sum.inl s) with t | l
      · have hts : m.1 s = t := by simp [m, h]
        rw [if_neg (by rw [hts]; exact fun e => G.pair_ne _ (e ▸ h)), hts]
        simp [Diagram.glueIncl, h]
      · rw [if_pos (by simp [m, h])]
        have hl : sl l = s := Sum.inl_injective (β := L) (by rw [← hsl, ← h, G.pair_pair])
        simp [Diagram.glueIncl, h, u]
        exact hl.symm
    · obtain ⟨l, rfl⟩ := u.surjective l
      show Diagram.chase _ m.1 _ (Sum.inl (sl l)) = _
      rw [Diagram.chase_of_fixed _ _ _ rfl, Diagram.map_pair]
      simp [Diagram.glueIncl, hsl]
  have hother : ∀ q : LegPairs H, q ≠ m →
      pairWeight (fun z => rightWeight (C := Empty) (edgeWeight G) (z.map Sum.inr)) q.1 = 0 ∨
        ∃ s : H, q.1 s = s ∧ ∀ l, sl l ≠ s := by
    intro q hq
    by_cases hw : ∃ s, q.1 s ≠ s ∧ q.1 s ≠ m.1 s
    · obtain ⟨s, hs, hsm⟩ := hw
      refine Or.inl (Finset.prod_eq_zero (mk_mem_movedPairs hs) ?_)
      simp only [Sym2.map_mk, rightWeight_inr, edgeWeight, Sym2.lift_mk]
      rw [if_neg]
      intro h
      exact hsm (by simp [m, h])
    · push Not at hw
      obtain ⟨s, hs⟩ : ∃ s, q.1 s ≠ m.1 s := by
        by_contra h
        push Not at h
        exact hq (Subtype.ext (funext h))
      have hqs : q.1 s = s := by
        by_contra h
        exact hs (hw s h)
      exact Or.inr ⟨s, hqs, fun l hl => hs (hqs.trans ((hfix s).mpr ⟨l, hl⟩).symm)⟩
  have hX : X = of ℚ G (Sum.inr : L → Empty ⊕ L) := by
    rw [hXdef, hP, glueExp_of, glueExpAt_apply, map_sum, Finset.sum_eq_single m]
    · have hw : pairWeight (fun z => rightWeight (C := Empty) (edgeWeight G) (z.map Sum.inr))
          m.1 = 1 := by
        refine Finset.prod_eq_one fun z hz => ?_
        induction z using Sym2.ind with
        | _ a b =>
          obtain ⟨hab, hne⟩ := (mk_mem_movedPairs_iff m a b).mp hz
          simp only [Sym2.map_mk, rightWeight_inr, edgeWeight, Sym2.lift_mk]
          rcases h : G.pair (Sum.inl a) with t | l
          · simp only [m, h, Sum.elim_inl, id_eq] at hab
            rw [if_pos (by rw [hab])]
          · exact absurd (by simpa [m, h] using hab) hne
      rw [map_smul, hw, one_smul, Space.contract_cls, hloops, pow_zero, one_smul, ofSpace_cls,
        hglue]
      rw [show ∀ x, mix (blockColours (adjointColours sl)) x =
        mixHom (blockColours (C := Empty) (adjointColours sl)) x from fun _ => rfl,
        mixHom_of, Finset.sum_eq_single fun x => Sum.inr (u.symm x)]
      · rw [Finset.prod_eq_one, one_smul, of_map]
        · intro l
          simp
        · intro x _
          obtain ⟨l, rfl⟩ := u.surjective x
          simp [blockColours, adjointColours, hu]
      · intro φ _ hφ
        obtain ⟨x, hx⟩ : ∃ x, φ x ≠ Sum.inr (u.symm x) := by
          by_contra h
          push Not at h
          exact hφ (funext h)
        obtain ⟨l, rfl⟩ := u.surjective x
        rw [Finset.prod_eq_zero (Finset.mem_univ (u l)), zero_smul]
        rcases hy : φ (u l) with e | l'
        · exact e.elim
        · have hne : l' ≠ l := fun e => hx (by rw [hy, e, Equiv.symm_apply_apply])
          simp [blockColours, adjointColours, hu, hslinj.eq_iff, hne]
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro q _ hq
      rcases hother q hq with h | ⟨s, hs, hsl'⟩
      · rw [h, zero_smul, map_zero]
      · rw [map_smul, Space.contract_cls, map_smul, ofSpace_cls, map_smul]
        refine smul_eq_zero_of_right _ (smul_eq_zero_of_right _ ?_)
        rw [show ∀ x, mix (blockColours (adjointColours sl)) x =
          mixHom (blockColours (C := Empty) (adjointColours sl)) x from fun _ => rfl, mixHom_of]
        refine Finset.sum_eq_zero fun φ _ => ?_
        rw [Finset.prod_eq_zero (Finset.mem_univ (⟨s, hs⟩ : {s : H // q.1 s = s})), zero_smul]
        rcases φ ⟨s, hs⟩ with e | l
        · exact e.elim
        · simp [blockColours, adjointColours, hsl' l]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hX]

/-- **Tripods glued into the wiring struts give the graph.** -/
theorem pairing_tripods {p : ℕ} (G : Diagram (Fin p) L) (col : L → D)
    (sl : L → Fin p × Fin 3) (hsl : ∀ l, G.pair (Sum.inr l) = Sum.inl (sl l)) {K M : ℕ}
    (hK : 2 * p < K) (hM : 2 * K ≤ M) :
    pairing ℚ Empty D (Fin p × Fin 3) (of ℚ (Diagram.tripods (Fin p)) Sum.inr)
        (recolour ℚ Sum.inr (expQuad (edgeWeight G) M) *
          recolour ℚ (Sum.map id sl) (expLinks ℚ col M)) =
      recolour ℚ Sum.inr (of ℚ G col) := by
  have hinj : Function.Injective sl := fun l l' e => Sum.inr_injective
    (G.pair_injective ((hsl l).trans ((congrArg Sum.inl e).trans (hsl l').symm)))
  have hXK : degreeTrunc ℚ _ K (of ℚ G (Sum.inr : L → Empty ⊕ L)) =
      of ℚ G (Sum.inr : L → Empty ⊕ L) := by
    rw [degreeTrunc_of, if_pos]
    have := Fintype.card_le_of_injective sl hinj
    simp only [Fintype.card_fin, Fintype.card_prod] at this ⊢
    omega
  rw [pairing_tripods_mul G sl hsl hK hM, ← hXK, pairing_expLinks col hM, hXK, recolour_of,
    recolour_of]
  rfl

end DiagramSpace

namespace JacobiSeries

variable {C L : Type} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]

/-- The matrix of the struts which wire the half-edges of `G` at its vertices to one another and
to the colours of its legs, the colours themselves being wired by `A`. -/
def wiringStruts {p : ℕ} (A : Matrix C C ℚ) (G : Diagram (Fin p) L) (col : L → C) :
    Matrix (C ⊕ Fin p × Fin 3) (C ⊕ Fin p × Fin 3) ℚ :=
  Matrix.fromBlocks A
    (Matrix.of fun c s => if (G.pair (Sum.inl s)).map id col = Sum.inr c then 1 / 2 else 0)
    (Matrix.of fun s c => if (G.pair (Sum.inl s)).map id col = Sum.inr c then 1 / 2 else 0)
    (Matrix.of fun s t => 1 / 2 * DiagramSpace.edgeWeight G s(s, t))

/-- The struts of the wiring. -/
theorem strutsOfMatrix_wiringStruts {p : ℕ} (A : Matrix C C ℚ) (G : Diagram (Fin p) L)
    (col : L → C) (sl : L → Fin p × Fin 3) (hsl : ∀ l, G.pair (Sum.inr l) = Sum.inl (sl l)) :
    DiagramSpace.strutsOfMatrix ℚ (wiringStruts A G col) =
      DiagramSpace.recolour ℚ Sum.inl (DiagramSpace.strutsOfMatrix ℚ A) +
      DiagramSpace.recolour ℚ Sum.inr
        (DiagramSpace.strutsOfMatrix ℚ (halfWeight (DiagramSpace.edgeWeight G))) +
      DiagramSpace.recolour ℚ (Sum.map id sl) (DiagramSpace.linkStruts ℚ col) := by
  simp only [DiagramSpace.strutsOfMatrix, DiagramSpace.linkStruts, map_sum, map_smul,
    DiagramSpace.recolour_strut, Fintype.sum_sum_type, wiringStruts, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.of_apply, halfWeight, Algebra.algebraMap_self, RingHom.id_apply, Finset.sum_add_distrib,
    Sum.map_inl, Sum.map_inr, id_eq]
  have hleg : ∀ (s : Fin p × Fin 3) (c : C), (∑ l, if sl l = s then
      (if col l = c then (1 : ℚ) else 0) else 0) =
      if (G.pair (Sum.inl s)).map id col = Sum.inr c then 1 else 0 := fun s c => by
    rcases h : G.pair (Sum.inl s) with t | l
    · rw [Finset.sum_eq_zero fun l _ => if_neg fun e => ?_]
      · simp
      · rw [← e, ← hsl, G.pair_pair] at h
        exact Sum.inr_ne_inl h
    · have hl : ∀ l', sl l' = s ↔ l' = l := fun l' => by
        rw [← (Sum.inl_injective (β := L)).eq_iff, ← hsl, G.pair_eq_iff, h, Sum.inr.injEq]
      simp [hl]
  have hsum : ∑ c, ∑ s, (if (G.pair (Sum.inl s)).map id col = Sum.inr c then (1 : ℚ) else 0) •
      DiagramSpace.strut ℚ (Sum.inl c) (Sum.inr s : C ⊕ Fin p × Fin 3) =
      ∑ l, DiagramSpace.strut ℚ (Sum.inl (col l)) (Sum.inr (sl l)) := by
    simp only [← hleg, Finset.sum_smul, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_comm_cycle]
    exact Finset.sum_congr rfl fun l _ => by simp
  rw [← hsum]
  simp only [DiagramSpace.strut_comm (Sum.inr _ : C ⊕ Fin p × Fin 3) (Sum.inl _)]
  rw [Finset.sum_comm (f := fun (s : Fin p × Fin 3) (c : C) => _)]
  have hhalf : ∀ (c : C) (s : Fin p × Fin 3),
      (if (G.pair (Sum.inl s)).map id col = Sum.inr c then (1 : ℚ) else 0) =
        (if (G.pair (Sum.inl s)).map id col = Sum.inr c then 1 / 2 else 0) +
          (if (G.pair (Sum.inl s)).map id col = Sum.inr c then 1 / 2 else 0) := fun c s => by
    split_ifs <;> norm_num
  simp only [hhalf, add_smul, Finset.sum_add_distrib]
  abel

/-- **Tripods glued into wiring struts give the exponential of the other struts times the
graph.** -/
theorem pairing_tripods {p r : ℕ} (A : Matrix C C ℚ) (G : Diagram (Fin p) L) (col : L → C)
    (hG : ∀ l, ∃ s, G.pair (Sum.inr l) = Sum.inl s)
    (hr : DiagramSpace.of ℚ G col ∈ DiagramSpace.degreePart ℚ C r)
    (hP : DiagramSpace.of ℚ (Diagram.tripods (Fin p))
      (Sum.inr : Fin p × Fin 3 → Empty ⊕ Fin p × Fin 3) ∈ DiagramSpace.degreePart ℚ _ (2 * p)) :
    pairing ℚ C Empty (Fin p × Fin 3) (expStruts ℚ (wiringStruts A G col))
        (GradedCompletion.ofHomogeneous _ (2 * p) ⟨_, hP⟩) =
      recolour ℚ Sum.inl (expStruts ℚ A * GradedCompletion.ofHomogeneous _ r ⟨_, hr⟩) := by
  classical
  choose sl hsl using hG
  set Z : JacobiSeries ℚ (Empty ⊕ Fin p × Fin 3) :=
    GradedCompletion.ofHomogeneous _ (2 * p) ⟨_, hP⟩ with hZdef
  have hZ : Z ∈ substantial ℚ (Set.range Sum.inr) := ofHomogeneous_mem_substantial _
    (DiagramSpace.of_mem_substantialPart fun l l' h => by simp [Diagram.tripods] at h)
  have h0 : ∀ {D : Type} (a : DiagramSpace.degreePart ℚ D 1), GradedCompletion.component _ 0
      (GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ D) 1 a) = 0 := fun a => by
    rw [GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one]
  have hY : expStruts ℚ (wiringStruts A G col) = recolour ℚ Sum.inl (expStruts ℚ A) *
      (recolour ℚ Sum.inr (expStruts ℚ (halfWeight (DiagramSpace.edgeWeight G))) *
        recolour ℚ (Sum.map id sl) (linksSeries ℚ col)) := by
    simp only [expStruts, linksSeries, recolour_exp_ofHomogeneous]
    rw [← GradedCompletion.exp_add (h0 _) (h0 _) (Commute.all _ _), ← map_add,
      ← GradedCompletion.exp_add (h0 _) (h0 _) (Commute.all _ _), ← map_add]
    refine congrArg _ (congrArg _ (Subtype.ext ?_))
    exact (strutsOfMatrix_wiringStruts A G col sl hsl).trans (add_assoc _ _ _)
  rw [pairing_comm]
  refine (congrArg (recolour ℚ Sum.swap) ?_).trans
    (recolour_recolour_apply Sum.inr Sum.swap _)
  refine GradedCompletion.ext fun n => ?_
  set M := 4 * n + 4 * p + 3 with hM
  have htZ : truncation Z M = DiagramSpace.of ℚ (Diagram.tripods (Fin p))
      (Sum.inr : Fin p × Fin 3 → Empty ⊕ Fin p × Fin 3) := by
    simp only [truncation, hZdef, GradedCompletion.component_ofHomogeneous, Finset.sum_ite_eq',
      Finset.mem_range]
    rw [if_pos (by omega)]
  have hX := truncation_mem_substantialPart hZ M
  rw [component_pairing_of_lt _ hZ (show 4 * n < M by omega), hY, truncation_mul, truncation_mul,
    truncation_recolour, truncation_recolour, truncation_recolour,
    truncation_expStruts_halfWeight, linksSeries, DiagramSpace.truncation_exp col _ rfl,
    ← truncation_recolour Sum.inl]
  conv_lhs => rw [← degreeTrunc_truncation (recolour ℚ Sum.inl (expStruts ℚ A)) le_rfl,
    DiagramSpace.degreeTrunc_mul_degreeTrunc, truncation_recolour]
  rw [DiagramSpace.degreeProj_pairing_right (show 4 * n < M by omega) hX, htZ,
    DiagramSpace.pairing_mul_inl,
    DiagramSpace.pairing_tripods G col sl hsl (K := 2 * p + 1) (by omega) (by omega),
    ← map_mul, DiagramSpace.degreeProj_recolour, recolour, GradedCompletion.component_map]
  refine congrArg _ ?_
  rw [GradedCompletion.component_mul, mul_comm, DiagramSpace.degreeProj_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have := Finset.mem_antidiagonal.mp hq
  rw [degreeProj_truncation _ (show q.1 < M by omega), GradedCompletion.component_ofHomogeneous]
  refine congrArg _ ?_
  split_ifs with h
  · subst h
    exact DiagramSpace.degreeProj_eq_self hr
  · exact DiagramSpace.degreeProj_eq_zero (Ne.symm h) hr

omit [DecidableEq C] in
/-- **Tripods glued into the struts of the edges between vertices and into a series on the legs**
are the graph glued into that series. -/
theorem pairing_tripods_mul {p r : ℕ} (G : Diagram (Fin p) L) (sl : L → Fin p × Fin 3)
    (hsl : ∀ l, G.pair (Sum.inr l) = Sum.inl (sl l)) (Y : JacobiSeries ℚ (C ⊕ L))
    (hP : DiagramSpace.of ℚ (Diagram.tripods (Fin p))
      (Sum.inr : Fin p × Fin 3 → Empty ⊕ Fin p × Fin 3) ∈ DiagramSpace.degreePart ℚ _ (2 * p))
    (hr : DiagramSpace.of ℚ G (Sum.inr : L → Empty ⊕ L) ∈ DiagramSpace.degreePart ℚ _ r) :
    pairing ℚ C Empty (Fin p × Fin 3)
        (recolour ℚ Sum.inr (expStruts ℚ (halfWeight (DiagramSpace.edgeWeight G))) *
          recolour ℚ (Sum.map id sl) Y)
        (GradedCompletion.ofHomogeneous _ (2 * p) ⟨_, hP⟩) =
      pairing ℚ C Empty L Y (GradedCompletion.ofHomogeneous _ r ⟨_, hr⟩) := by
  classical
  set Z : JacobiSeries ℚ (Empty ⊕ Fin p × Fin 3) :=
    GradedCompletion.ofHomogeneous _ (2 * p) ⟨_, hP⟩ with hZdef
  set W : JacobiSeries ℚ (Empty ⊕ L) := GradedCompletion.ofHomogeneous _ r ⟨_, hr⟩ with hWdef
  have hZ : Z ∈ substantial ℚ (Set.range Sum.inr) := ofHomogeneous_mem_substantial _
    (DiagramSpace.of_mem_substantialPart fun l l' h => by simp [Diagram.tripods] at h)
  have hW : W ∈ substantial ℚ (Set.range Sum.inr) := ofHomogeneous_mem_substantial _
    (DiagramSpace.of_mem_substantialPart fun l l' h => by simp [hsl] at h)
  rw [pairing_comm _ Z, pairing_comm Y W]
  refine congrArg (recolour ℚ Sum.swap) (GradedCompletion.ext fun n => ?_)
  set M := 4 * n + 4 * p + 4 * r + 3 with hM
  have hlt : 4 * n < M := by omega
  have htZ : truncation Z M = DiagramSpace.of ℚ (Diagram.tripods (Fin p))
      (Sum.inr : Fin p × Fin 3 → Empty ⊕ Fin p × Fin 3) := by
    simp only [truncation, hZdef, GradedCompletion.component_ofHomogeneous, Finset.sum_ite_eq',
      Finset.mem_range]
    rw [if_pos (by omega)]
  have htW : truncation W M = DiagramSpace.of ℚ G (Sum.inr : L → Empty ⊕ L) := by
    simp only [truncation, hWdef, GradedCompletion.component_ofHomogeneous, Finset.sum_ite_eq',
      Finset.mem_range]
    rw [if_pos (by omega)]
  rw [component_pairing_of_lt _ hZ hlt, component_pairing_of_lt _ hW hlt, truncation_mul,
    truncation_recolour, truncation_recolour, truncation_expStruts_halfWeight,
    DiagramSpace.degreeProj_pairing_right hlt (truncation_mem_substantialPart hZ M), htZ, htW,
    DiagramSpace.pairing_tripods_mul G sl hsl (K := 2 * p + 1) (by omega) (by omega)]

end JacobiSeries

end FiniteTypeFoundations

end
