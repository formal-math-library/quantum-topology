/-
Brackets of coloured graphs.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LeafRelations
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.SurgeryMap

/-!
# Brackets of coloured graphs

A coloured graph without struts with `k` vertices wires the leaves of `k` pairs: a leaf links
the leaf or the arc at the other end of its edge.  These brackets respect renaming, AS and IHX
modulo the next step of the Y-filtration and span the step, by additivity in the leaves.

## Main definitions

* `FiniteTypeFoundations.wiringData`: the leaf data of a coloured graph.
* `FiniteTypeFoundations.graphBracket`: the bracket of a coloured graph.

## Main results

* `FiniteTypeFoundations.PairCalculus.graphBracket_rename`, `graphBracket_as`,
  `graphBracket_ihx`, `yFiltration_le_span_graphBracket`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix

variable {g f k : ℕ} {L : Type}

/-- The partner of a leaf in the wiring of a coloured graph: a leaf or an arc. -/
def wiringPartner (G : Diagram (Fin k) L) (col : L → ArcIndex g f) (s : Fin k × Fin 3) :
    LeafIndex g f k :=
  Sum.elim Sum.inr (fun l => Sum.inl (col l)) (G.pair (Sum.inl s))

/-- The leaf data with linking `L₀` of the arcs in which each leaf links its partner once. -/
def partnerData (L₀ : Matrix (ArcIndex g f) (ArcIndex g f) ℤ)
    (t : Fin k × Fin 3 → LeafIndex g f k) : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ :=
  fromBlocks L₀ (Matrix.of fun x s => if t s = Sum.inl x then 1 else 0)
    (Matrix.of fun s x => if t s = Sum.inl x then 1 else 0)
    (Matrix.of fun s s' => if t s = Sum.inr s' then 1 else 0)

/-- The leaf data of a coloured graph. -/
def wiringData (L₀ : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (G : Diagram (Fin k) L)
    (col : L → ArcIndex g f) : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ :=
  partnerData L₀ (wiringPartner G col)

/-- The row of a leaf in the data of partners. -/
theorem partnerData_slot (L₀ : Matrix (ArcIndex g f) (ArcIndex g f) ℤ)
    (t : Fin k × Fin 3 → LeafIndex g f k) (s : Fin k × Fin 3) (c : LeafIndex g f k) :
    partnerData L₀ t (Sum.inr s) c = if c = t s then 1 else 0 := by
  rcases c with x | s' <;> simp [partnerData, eq_comm]

/-- Partners which are mutual give leaf data. -/
theorem isLeafData_partnerData {L₀ : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (hs : L₀.IsSymm)
    (h0 : ∀ x y, L₀ (Sum.inl x) (Sum.inl y) = 0) {t : Fin k × Fin 3 → LeafIndex g f k}
    (ht : ∀ s s', t s = Sum.inr s' → t s' = Sum.inr s) : IsLeafData (partnerData L₀ t) where
  symm := hs.fromBlocks rfl
    (Matrix.IsSymm.ext fun s s' => if_congr ⟨ht s' s, ht s s'⟩ rfl rfl)
  top x y := h0 x y

/-- The partners in a graph are mutual. -/
theorem wiringPartner_mutual (G : Diagram (Fin k) L) (col : L → ArcIndex g f)
    (s s' : Fin k × Fin 3) (h : wiringPartner G col s = Sum.inr s') :
    wiringPartner G col s' = Sum.inr s := by
  rcases hp : G.pair (Sum.inl s) with x | l
  · obtain rfl : x = s' := by simpa [wiringPartner, hp] using h
    simp only [wiringPartner]
    rw [← hp, G.pair_pair]
    rfl
  · simp [wiringPartner, hp] at h

/-- Moving the half-edges at the vertices and renaming the legs moves the leaves. -/
theorem wiringData_map {L' : Type} (L₀ : Matrix (ArcIndex g f) (ArcIndex g f) ℤ)
    (G : Diagram (Fin k) L) (π : Equiv.Perm (Fin k × Fin 3)) (u : L ≃ L')
    (col : L' → ArcIndex g f) :
    wiringData L₀ (G.map (Equiv.sumCongr π u)) col =
      (wiringData L₀ G (col ∘ u)).submatrix (Sum.map id π.symm) (Sum.map id π.symm) := by
  have h : ∀ s, wiringPartner (G.map (Equiv.sumCongr π u)) col s =
      Sum.map id π (wiringPartner G (col ∘ u) (π.symm s)) := fun s => by
    rcases hp : G.pair (Sum.inl (π.symm s)) with x | l <;> simp [wiringPartner, hp]
  ext c d
  rcases c with x | s <;> rcases d with y | s'
  · rfl
  all_goals
    simp only [wiringData, partnerData, h, Matrix.submatrix_apply, Sum.map_inl, Sum.map_inr, id_eq,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    first
      | (rcases wiringPartner G (col ∘ u) (π.symm s) with a | a <;>
          simp [Equiv.eq_symm_apply])
      | (rcases wiringPartner G (col ∘ u) (π.symm s') with a | a <;> simp)

variable {A₀ : Matrix (Fin g) (Fin f) ℤ} {B₀ : Matrix (Fin f) (Fin f) ℤ}

/-- The leaf data of a graph with the linking of a class. -/
theorem isLeafData_wiringData (hB : B₀.IsSymm) (G : Diagram (Fin k) L) (col : L → ArcIndex g f) :
    IsLeafData (wiringData (fromBlocks 0 A₀ A₀ᵀ B₀) G col) :=
  isLeafData_partnerData (Matrix.isSymm_zero.fromBlocks rfl hB) (fun _ _ => rfl)
    (wiringPartner_mutual G col)

/-- Exchanging two half-edges at vertices exchanges the leaves. -/
theorem wiringData_conj_swap [DecidableEq L] (L₀ : Matrix (ArcIndex g f) (ArcIndex g f) ℤ)
    (G : Diagram (Fin k) L) (a b : Fin k × Fin 3) (col : L → ArcIndex g f) :
    wiringData L₀ (G.conj (Equiv.swap (Sum.inl a) (Sum.inl b))) col =
      (wiringData L₀ G col).submatrix (Equiv.swap (Sum.inr a) (Sum.inr b))
        (Equiv.swap (Sum.inr a) (Sum.inr b)) := by
  rw [Diagram.conj, ← Equiv.Perm.sumCongr_swap_one,
    show Equiv.Perm.sumCongr (Equiv.swap a b) (1 : Equiv.Perm L) =
      Equiv.sumCongr (Equiv.swap a b) (Equiv.refl L) from rfl, wiringData_map, Equiv.symm_swap]
  have h : (Sum.map id (Equiv.swap a b) : LeafIndex g f k → LeafIndex g f k) =
      Equiv.swap (Sum.inr a) (Sum.inr b) := funext fun c => by
    rcases c with c | c
    · simp [Equiv.swap_apply_def]
    · simp only [Sum.map_inr, Equiv.swap_apply_def, Sum.inr.injEq]
      split_ifs <;> rfl
  rw [h]
  rfl

variable (E Y : LagrangianClass 3 0) (M₀ : LagrangianClass g f)

/-- The bracket of a coloured graph in the span of the class, up to the next step. -/
def graphBracket (L₀ : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (G : Diagram (Fin k) L)
    (col : L → ArcIndex g f) : yGraphClass M₀ →₀ ℚ :=
  toYClass M₀ (leafValue E Y (wiringData L₀ G col)).out

variable {E Y M₀} (hP : PairCalculus E Y)

include hP

/-- The reading in the span of the class, modulo the next step. -/
def PairCalculus.readClass (M₀ : LagrangianClass g f) (k : ℕ) :
    ClassSpan g f ⧸ pairFiltration E Y g f (k + 1) →ₗ[ℚ]
      (yGraphClass M₀ →₀ ℚ) ⧸ yFiltration M₀ (k + 1) :=
  Submodule.mapQ _ _ (toYClass M₀) fun _ hx =>
    hP.linking.toYClass_mem_yFiltration (hP.pairBracket_mem M₀) hx

/-- The bracket of a graph reads as its value. -/
theorem PairCalculus.mkQ_graphBracket (L₀ : Matrix (ArcIndex g f) (ArcIndex g f) ℤ)
    (G : Diagram (Fin k) L) (col : L → ArcIndex g f) :
    (yFiltration M₀ (k + 1)).mkQ (graphBracket E Y M₀ L₀ G col) =
      hP.readClass M₀ k (leafValue E Y (wiringData L₀ G col)) :=
  congrArg (hP.readClass M₀ k) (Submodule.Quotient.mk_out _)

/-- The bracket of a graph is that of any class with its leaf data, up to the next step. -/
theorem PairCalculus.graphBracket_sub_pairBracket_mem
    (L₀ : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (G : Diagram (Fin k) L)
    (col : L → ArcIndex g f) {R : LagrangianClass g (f + 3 * k)}
    (hR : R.HasLinking ((wiringData L₀ G col).submatrix leafArc.symm leafArc.symm)) :
    graphBracket E Y M₀ L₀ G col - pairBracket E Y M₀ R ∈ yFiltration M₀ (k + 1) := by
  rw [← hP.linking.toYClass_compL_pairPower, graphBracket, ← map_sub]
  refine hP.linking.toYClass_mem_yFiltration (hP.pairBracket_mem M₀) ?_
  rw [← Submodule.Quotient.eq]
  exact (Submodule.Quotient.mk_out _).trans (hP.leafValue_eq hR)

/-- The brackets of graphs respect renaming. -/
theorem PairCalculus.graphBracket_rename (hB : B₀.IsSymm) {L' : Type} (e : Equiv.Perm (Fin k))
    (u : L ≃ L') (G : Diagram (Fin k) L) (col : L' → ArcIndex g f) :
    graphBracket E Y M₀ (fromBlocks 0 A₀ A₀ᵀ B₀)
        (G.map (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) u)) col -
      graphBracket E Y M₀ (fromBlocks 0 A₀ A₀ᵀ B₀) G (col ∘ u) ∈ yFiltration M₀ (k + 1) := by
  rw [← Submodule.Quotient.eq, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply,
    hP.mkQ_graphBracket, hP.mkQ_graphBracket, wiringData_map,
    show (Sum.map id (Equiv.prodCongr e (Equiv.refl (Fin 3))).symm :
      LeafIndex g f k → LeafIndex g f k) = renamePairs e.symm from rfl,
    hP.leafValue_perm (isLeafData_wiringData hB G _)]

/-- The brackets of graphs satisfy AS. -/
theorem PairCalculus.graphBracket_as (hB : B₀.IsSymm) [DecidableEq L] (G : Diagram (Fin k) L)
    (col : L → ArcIndex g f) (v : Fin k) {i j : Fin 3} (hij : i ≠ j) :
    graphBracket E Y M₀ (fromBlocks 0 A₀ A₀ᵀ B₀)
        (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) col +
      graphBracket E Y M₀ (fromBlocks 0 A₀ A₀ᵀ B₀) G col ∈ yFiltration M₀ (k + 1) := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_add, hP.mkQ_graphBracket,
    hP.mkQ_graphBracket, ← map_add, wiringData_conj_swap,
    hP.leafValue_swap (isLeafData_wiringData hB G _) v hij]
  simp

/-- The brackets of graphs satisfy IHX. -/
theorem PairCalculus.graphBracket_ihx (hB : B₀.IsSymm) [DecidableEq L] (G : Diagram (Fin k) L)
    (col : L → ArcIndex g f) {v w : Fin k} (hvw : v ≠ w)
    (hp : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    graphBracket E Y M₀ (fromBlocks 0 A₀ A₀ᵀ B₀) G col -
      (graphBracket E Y M₀ (fromBlocks 0 A₀ A₀ᵀ B₀)
          (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) col +
        graphBracket E Y M₀ (fromBlocks 0 A₀ A₀ᵀ B₀)
          (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) col) ∈
      yFiltration M₀ (k + 1) := by
  have hp' : G.pair (Sum.inl (w, 0)) = Sum.inl (v, 0) := by rw [← hp, G.pair_pair]
  rw [← Submodule.Quotient.eq, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, map_add,
    hP.mkQ_graphBracket, hP.mkQ_graphBracket, hP.mkQ_graphBracket, ← map_add,
    wiringData_conj_swap, wiringData_conj_swap]
  refine congrArg _
    (hP.leafValue_ihx (isLeafData_wiringData hB G col) hvw (fun c => ?_) fun c => ?_)
  · rw [wiringData, partnerData_slot, show wiringPartner G col (v, 0) = Sum.inr (w, 0) by
      simp [wiringPartner, hp]]
  · rw [wiringData, partnerData_slot, show wiringPartner G col (w, 0) = Sum.inr (v, 0) by
      simp [wiringPartner, hp']]

/-- **Leaf data are integer combinations of wirings.** -/
theorem PairCalculus.leafValue_mem_closure {D : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ}
    (hD : IsLeafData D) :
    leafValue E Y D ∈ AddSubgroup.closure {x | ∃ (m : ℕ) (G : Diagram (Fin k) (Fin m))
      (col : Fin m → ArcIndex g f), DiagramSpace.IsSubstantial Set.univ G col ∧
        x = leafValue E Y (wiringData (D.submatrix Sum.inl Sum.inl) G col)} := by
  classical
  let Settled : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ → Fin k × Fin 3 → Prop := fun D t =>
    ∃ c, c ≠ Sum.inr t ∧ ∀ d, d ≠ Sum.inr t → D (Sum.inr t) d = if d = c then 1 else 0
  induction h : (Finset.univ.filter fun t => ¬ Settled D t).card using Nat.strong_induction_on
    generalizing D with
  | _ n ih =>
    by_cases hall : ∀ t, Settled D t
    · choose t ht₁ ht₂ using hall
      have hm : ∀ s s', t s = Sum.inr s' → t s' = Sum.inr s := fun s s' hs => by
        have hne : (Sum.inr s' : LeafIndex g f k) ≠ Sum.inr s := hs ▸ ht₁ s
        have h1 := ht₂ s _ hne
        rw [if_pos hs.symm, ← hD.symm.apply, ht₂ s' _ hne.symm] at h1
        by_contra h
        rw [if_neg (fun e => h e.symm)] at h1
        exact zero_ne_one h1
      let pairFun : HalfEdge (Fin k) {s // ∃ x, t s = Sum.inl x} →
          HalfEdge (Fin k) {s // ∃ x, t s = Sum.inl x} :=
        Sum.elim (fun s => if hs : ∃ x, t s = Sum.inl x then Sum.inr ⟨s, hs⟩
          else Sum.inl ((t s).elim (fun _ => s) id)) fun l => Sum.inl l.1
      have hinl : ∀ s, (¬ ∃ x, t s = Sum.inl x) → ∃ s', t s = Sum.inr s' := fun s hs => by
        rcases hts : t s with x | s'
        exacts [absurd ⟨x, hts⟩ hs, ⟨s', rfl⟩]
      have hinv : Function.Involutive pairFun := by
        rintro (s | ⟨s, hs⟩)
        · by_cases hs : ∃ x, t s = Sum.inl x
          · simp only [pairFun, Sum.elim_inl, dif_pos hs, Sum.elim_inr]
          · obtain ⟨s', hs'⟩ := hinl s hs
            have hs'' : ¬ ∃ x, t s' = Sum.inl x := by simp [hm s s' hs']
            simp [pairFun, hs', hm s s' hs']
        · simp only [pairFun, Sum.elim_inr, Sum.elim_inl, dif_pos hs]
      let G : Diagram (Fin k) {s // ∃ x, t s = Sum.inl x} :=
        { pair := hinv.toPerm
          pair_pair := hinv
          pair_ne := by
            rintro (s | l) h
            · by_cases hs : ∃ x, t s = Sum.inl x
              · simp only [Function.Involutive.coe_toPerm, pairFun, Sum.elim_inl, dif_pos hs] at h
                exact absurd h Sum.inr_ne_inl
              · obtain ⟨s', hs'⟩ := hinl s hs
                simp [pairFun, hs'] at h
                exact ht₁ s (by rw [hs', h])
            · simp [pairFun] at h }
      let col : {s // ∃ x, t s = Sum.inl x} → ArcIndex g f := fun l => l.2.choose
      have hwp : ∀ s, wiringPartner G col s = t s := fun s => by
        by_cases hs : ∃ x, t s = Sum.inl x
        · simp only [wiringPartner, G, Function.Involutive.coe_toPerm, pairFun, Sum.elim_inl,
            dif_pos hs, Sum.elim_inr]
          exact hs.choose_spec.symm
        · obtain ⟨s', hs'⟩ := hinl s hs
          simp [wiringPartner, G, pairFun, hs']
      let e := Fintype.equivFin {s // ∃ x, t s = Sum.inl x}
      refine AddSubgroup.subset_closure ⟨_, G.map (Equiv.sumCongr (Equiv.refl _) e), col ∘ e.symm,
        fun l l' hl => ?_, ?_⟩
      · simp [G, pairFun] at hl
      rw [wiringData_map, Equiv.refl_symm, Equiv.coe_refl, Sum.map_id_id,
        Matrix.submatrix_id_id, Function.comp_assoc, e.symm_comp_self, Function.comp_id,
        wiringData, funext hwp]
      refine hP.leafValue_congr hD fun c d hcd => ?_
      rcases c with x | s
      · rcases d with y | s
        · rfl
        · rw [← hD.symm.apply, ht₂ s _ (by simp)]
          simp [partnerData, eq_comm]
      · rw [ht₂ s d fun e => by simpa using hcd e.symm, partnerData_slot]
    push Not at hall
    obtain ⟨s, hs⟩ := hall
    let row : (LeafIndex g f k → ℤ) → Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ :=
      fun r => Matrix.of fun c d => if c = Sum.inr s then (if d = Sum.inr s then 0 else r d)
        else if d = Sum.inr s then r c else D c d
    have hrow : ∀ r, IsLeafData (row r) := fun r =>
      ⟨Matrix.IsSymm.ext fun c d => by
          by_cases hc : c = Sum.inr s <;> by_cases hd : d = Sum.inr s <;>
            simp [row, hc, hd, hD.symm.apply],
        fun x y => by simp [row, hD.top]⟩
    let X : (LeafIndex g f k → ℤ) →+ ClassSpan g f ⧸ pairFiltration E Y g f (k + 1) :=
      AddMonoidHom.mk' (fun r => leafValue E Y (row r)) fun r r' =>
        hP.leafValue_add (hrow _) (hrow _) (hrow _) s (fun c d hc hd => by simp [row, hc, hd])
          (fun c d hc hd => by simp [row, hc, hd]) fun c hc => by simp [row, hc]
    have hX : leafValue E Y D = X (D (Sum.inr s)) := hP.leafValue_congr hD fun c d hcd => by
      simp only [row, Matrix.of_apply]
      split_ifs with hc hd hd
      · exact absurd (hcd (hc.trans hd.symm)) (by simp [hc])
      · rw [hc]
      · rw [hd, hD.symm.apply]
      · rfl
    rw [hX, ← Finset.univ_sum_single (D (Sum.inr s)), map_sum]
    refine AddSubgroup.sum_mem _ fun c _ => ?_
    rw [show Pi.single c (D (Sum.inr s) c) =
      D (Sum.inr s) c • (Pi.single c 1 : LeafIndex g f k → ℤ) by simp [← Pi.single_smul],
      map_zsmul]
    rcases eq_or_ne (D (Sum.inr s) c) 0 with hc0 | hc0
    · simp [hc0]
    refine zsmul_mem ?_ _
    let D' := row (Pi.single c 1)
    show leafValue E Y D' ∈ _
    by_cases hz : ∃ t, ∀ d, d ≠ Sum.inr t → D' (Sum.inr t) d = 0
    · obtain ⟨t, ht⟩ := hz
      rw [hP.leafValue_eq_zero (hrow _) t ht]
      exact zero_mem _
    have hsub : D'.submatrix Sum.inl Sum.inl = D.submatrix Sum.inl Sum.inl := by
      ext x y
      simp [D', row]
    rw [← hsub]
    refine ih _ (h ▸ Finset.card_lt_card ⟨fun t ht => ?_, fun hss => ?_⟩) (hrow _) rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      contrapose! ht
      obtain ⟨c', hc', hrowt⟩ := ht
      have hts : t ≠ s := by rintro rfl; exact hs ⟨c', hc', hrowt⟩
      have hts' : (Sum.inr t : LeafIndex g f k) ≠ Sum.inr s := fun e => hts (Sum.inr_injective e)
      have hoff : ∀ d, d ≠ Sum.inr s → D' (Sum.inr t) d = D (Sum.inr t) d :=
        fun d hd => by simp [D', row, hts, hd]
      have hat : D' (Sum.inr t) (Sum.inr s) = if c = Sum.inr t then 1 else 0 := by
        simp [D', row, Ne.symm hts, Pi.single_apply, eq_comm]
      refine ⟨c', hc', fun d hd => ?_⟩
      rcases eq_or_ne d (Sum.inr s) with rfl | hds
      swap
      · rw [hoff d hds, hrowt d hd]
      by_cases hcs : c' = Sum.inr s
      · by_cases hct : c = Sum.inr t
        · rw [hat, if_pos hct, if_pos hcs.symm]
        refine absurd ⟨t, fun d hd' => ?_⟩ hz
        rcases eq_or_ne d (Sum.inr s) with rfl | hds
        · rw [hat, if_neg hct]
        · rw [hoff d hds, hrowt d hd', if_neg (hcs ▸ hds)]
      · rw [hat, if_neg (Ne.symm hcs), if_neg]
        intro hct
        refine hc0 ?_
        rw [hct, ← hD.symm.apply, hrowt _ hd, if_neg (Ne.symm hcs)]
    · have hcs : c ≠ Sum.inr s := by
        rintro rfl
        exact hz ⟨s, fun d hd => by simp [D', row, hd]⟩
      have := hss (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this ⟨c, hcs, fun d hd => by simp [D', row, hd, Pi.single_apply]⟩

/-- **The brackets of graphs span the step.** -/
theorem PairCalculus.yFiltration_le_span_graphBracket
    (h₀ : M₀.HasLinking (fromBlocks 0 A₀ A₀ᵀ B₀)) :
    yFiltration M₀ k ≤ Submodule.span ℚ {x | ∃ (m : ℕ) (G : Diagram (Fin k) (Fin m))
        (col : Fin m → ArcIndex g f), DiagramSpace.IsSubstantial Set.univ G col ∧
          x = graphBracket E Y M₀ (fromBlocks 0 A₀ A₀ᵀ B₀) G col} ⊔
      yFiltration M₀ (k + 1) := by
  intro x hx
  obtain ⟨u, hu⟩ := hP.factors hx
  rw [← toYClass_ofYClass x, ← hu, LinearMap.flip_apply]
  clear hu
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add]; exact add_mem ha hb
  | single R r =>
    rw [← Finsupp.smul_single_one R r, map_smul, LinearMap.smul_apply, map_smul]
    refine Submodule.smul_mem _ r ?_
    rw [hP.linking.toYClass_compL_pairPower]
    by_cases hR : ∀ p, LagrangianClass.comp R (idTensorPair E Y f k p) ∈ yGraphClass M₀
    swap
    · rw [pairBracket, dif_neg hR]
      exact zero_mem _
    obtain ⟨A, B, hB, hAB⟩ := hP.linking.shape R
    let D := (fromBlocks 0 A Aᵀ B).submatrix (leafArc (g := g) (f := f) (k := k)) leafArc
    have hD : IsLeafData D :=
      ⟨(Matrix.isSymm_zero.fromBlocks rfl hB).submatrix _, fun _ _ => rfl⟩
    have hv := hP.leafValue_eq (D := D) (R := R) (by
      simpa [D, Matrix.submatrix_submatrix] using hAB)
    have hsub : D.submatrix Sum.inl Sum.inl = fromBlocks 0 A₀ A₀ᵀ B₀ := by
      refine Eq.trans ?_ ((hP.linking.comp_idTensorPair hAB ∅).unique
        ((hP.linking.classify h₀).mp (hR ∅)))
      ext (x | y) (x' | y') <;> rfl
    have hmem := (AddSubgroup.closure_le (Submodule.span ℚ _).toAddSubgroup).mpr
      Submodule.subset_span (hP.leafValue_mem_closure hD)
    rw [Submodule.mem_toAddSubgroup, hsub] at hmem
    have hq : (yFiltration M₀ (k + 1)).mkQ (pairBracket E Y M₀ R) =
        hP.readClass M₀ k (leafValue E Y D) := by
      rw [hv, ← hP.linking.toYClass_compL_pairPower]
      rfl
    have h := Submodule.mem_map_of_mem (f := hP.readClass M₀ k) hmem
    rw [Submodule.map_span, ← hq] at h
    have hle : Submodule.span ℚ (hP.readClass M₀ k '' {x | ∃ (m : ℕ) (G : Diagram (Fin k) (Fin m))
        (col : Fin m → ArcIndex g f), DiagramSpace.IsSubstantial Set.univ G col ∧
          x = leafValue E Y (wiringData (fromBlocks 0 A₀ A₀ᵀ B₀) G col)}) ≤
        (Submodule.span ℚ {x | ∃ (m : ℕ) (G : Diagram (Fin k) (Fin m))
          (col : Fin m → ArcIndex g f), DiagramSpace.IsSubstantial Set.univ G col ∧
            x = graphBracket E Y M₀ (fromBlocks 0 A₀ A₀ᵀ B₀) G col}).map
          (yFiltration M₀ (k + 1)).mkQ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨m, G, col, hG, rfl⟩, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨m, G, col, hG, rfl⟩, hP.mkQ_graphBracket _ G col⟩
    have h' := (Submodule.mem_comap (f := (yFiltration M₀ (k + 1)).mkQ)).mpr (hle h)
    rwa [Submodule.comap_map_mkQ, sup_comm] at h'

end FiniteTypeFoundations

end
