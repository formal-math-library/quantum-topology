/-
Values of the brackets of coloured graphs.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Wirings
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TripodGluing

/-!
# Values of brackets of graphs

When the difference of the values of the pair starts with a multiple of the tripod and values
read the linking matrix in internal degree zero, the value of the bracket of a coloured graph
with `k` vertices starts with the `k`-th power of that multiple times the exponential of the
struts of the class times the graph.  This gives the surgery map, hence universality.

## Main results

* `FiniteTypeFoundations.tripodsValue_comp`: tripods composed with wiring struts.
* `FiniteTypeFoundations.LinkingCalculus.zMap_pairBracket_sub_mem`: the value of a bracket.
* `FiniteTypeFoundations.PairCalculus.zMap_graphBracket_sub_mem`: the value of a graph's bracket.
* `FiniteTypeFoundations.PairCalculus.isDegreeLE_iff`: universality from the pair calculus.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord

variable {g f : ℕ}

/-- Homogeneous series multiply in their degrees. -/
theorem JacobiSeries.ofHomogeneous_mul {C : Type} {a b : ℕ}
    (x : DiagramSpace.degreePart ℚ C a) (y : DiagramSpace.degreePart ℚ C b)
    (h : (x.1 * y.1 : DiagramSpace ℚ C) ∈ DiagramSpace.degreePart ℚ C (a + b)) :
    GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ C) a x *
        GradedCompletion.ofHomogeneous _ b y =
      GradedCompletion.ofHomogeneous _ (a + b) ⟨_, h⟩ := by
  refine GradedCompletion.ext fun n => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_ofHomogeneous]
  simp only [GradedCompletion.component_ofHomogeneous, ite_mul, zero_mul, mul_ite, mul_zero]
  split_ifs with hn
  · rw [Finset.sum_eq_single (a, b)]
    · simp
    · rintro ⟨i, j⟩ _ hij
      rw [Ne, Prod.mk.injEq] at hij
      split_ifs with h2 h1
      · exact absurd ⟨h1, h2⟩ hij
      · rfl
      · rfl
    · exact fun hh => absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hn.symm) hh
  · refine Finset.sum_eq_zero fun q hq => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    split_ifs with h1 h2
    · omega
    all_goals rfl

/-- Renaming the colours of a homogeneous series. -/
theorem JacobiSeries.recolour_ofHomogeneous {C C' : Type} {r : ℕ} (u : C → C')
    (x : DiagramSpace.degreePart ℚ C r) :
    JacobiSeries.recolour ℚ u (GradedCompletion.ofHomogeneous _ r x) =
      GradedCompletion.ofHomogeneous _ r
        ⟨DiagramSpace.recolour ℚ u x.1, DiagramSpace.recolour_mem_degreePart u r x.1 x.2⟩ :=
  GradedCompletion.ext fun n => by
    rw [JacobiSeries.recolour, GradedCompletion.component_map,
      GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous]
    split_ifs
    · rfl
    · exact map_zero _

/-- A homogeneous series of diagrams with `p` vertices has internal degree `p` only. -/
theorem JacobiSeries.iDegreePart_ofHomogeneous_of {C V L : Type} [Fintype V] [Fintype L]
    (G : Diagram V L) (col : L → C) {r : ℕ}
    (hr : DiagramSpace.of ℚ G col ∈ DiagramSpace.degreePart ℚ C r) (m : ℕ) :
    JacobiSeries.iDegreePart ℚ C m
        (GradedCompletion.ofHomogeneous _ r ⟨DiagramSpace.of ℚ G col, hr⟩) =
      if Nat.card V = m then
        GradedCompletion.ofHomogeneous _ r ⟨DiagramSpace.of ℚ G col, hr⟩ else 0 := by
  refine GradedCompletion.ext fun n => ?_
  simp only [JacobiSeries.iDegreePart, GradedCompletion.component_mapL,
    GradedCompletion.component_ofHomogeneous]
  split_ifs with h1 h2 h2
  · rw [DiagramSpace.keep_of, if_pos h2, GradedCompletion.component_ofHomogeneous, if_pos h1]
  · rw [DiagramSpace.keep_of, if_neg h2, map_zero]
  · rw [map_zero, GradedCompletion.component_ofHomogeneous, if_neg h1]
  · rw [map_zero, map_zero]

/-- The series of one tripod on the three top colours. -/
def tripodTsA : TsA ℚ 3 0 :=
  ⟨GradedCompletion.ofHomogeneous _ 2
      ⟨DiagramSpace.of ℚ Diagram.tripod (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 0),
        DiagramSpace.of_mem_degreePart _ _ rfl⟩,
    JacobiSeries.ofHomogeneous_mem_substantial _
      (DiagramSpace.of_mem_substantialPart fun l l' h => by
        revert h; revert l l'; decide)⟩

/-- The tripod has internal degree one. -/
theorem tripodTsA_mem_iFilter : tripodTsA.1 ∈ JacobiSeries.iFilter ℚ _ 1 := by
  simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range,
    tripodTsA]
  intro m hm
  rw [JacobiSeries.iDegreePart_ofHomogeneous_of, if_neg (by simp; omega)]

/-- The identity juxtaposed with `k` tripods. -/
def tripodsValue (f : ℕ) : ∀ k, TsA ℚ (f + 3 * k) f
  | 0 => TsA.id ℚ f
  | k + 1 => TsA.tensor (tripodsValue f k) tripodTsA

/-- The bottom arcs of the leaves of `k` pairs. -/
def pairsArc (f k : ℕ) : Fin f ⊕ Fin k × Fin 3 ≃ Fin (f + 3 * k) :=
  (Equiv.sumCongr (Equiv.refl (Fin f))
    (finProdFinEquiv.trans (finCongr (mul_comm k 3)))).trans finSumFinEquiv

/-- The identity with tripods is the identity times the tripods. -/
theorem tripodsValue_val (f : ℕ) : ∀ (k : ℕ)
    (h : DiagramSpace.of ℚ (Diagram.tripods (Fin k))
      (fun s => (Sum.inl (pairsArc f k (Sum.inr s)) : Fin (f + 3 * k) ⊕ Fin f)) ∈
        DiagramSpace.degreePart ℚ _ (2 * k)),
    (tripodsValue f k).1 =
      JacobiSeries.recolour ℚ (Sum.map (fun i => pairsArc f k (Sum.inl i)) id) (TsA.id ℚ f).1 *
        GradedCompletion.ofHomogeneous _ (2 * k) ⟨_, h⟩ := by
  intro k
  induction k with
  | zero =>
    intro h
    have h1 : GradedCompletion.ofHomogeneous
        (DiagramSpace.degreePart ℚ (Fin (f + 3 * 0) ⊕ Fin f)) (2 * 0) ⟨_, h⟩ = 1 := by
      refine GradedCompletion.ext fun n => ?_
      rw [GradedCompletion.component_ofHomogeneous, GradedCompletion.component_one]
      exact if_congr (by simp) (SmallPairings.of_eq_one _ _) rfl
    have h2 : (Sum.map (fun i => pairsArc f 0 (Sum.inl i)) id : Fin f ⊕ Fin f → _) = id :=
      funext fun x => by rcases x with x | x <;> rfl
    rw [h1, mul_one, h2]
    exact (JacobiSeries.recolour_id_apply _).symm
  | succ k ih =>
    intro h
    have hk : DiagramSpace.of ℚ (Diagram.tripods (Fin k))
        (fun s => (Sum.inl (pairsArc f k (Sum.inr s)) : Fin (f + 3 * k) ⊕ Fin f)) ∈
        DiagramSpace.degreePart ℚ _ (2 * k) :=
      DiagramSpace.of_mem_degreePart _ _ (by simp; omega)
    show (TsA.tensor (tripodsValue f k) tripodTsA).1 = _
    simp only [TsA.tensor, tripodTsA, ih hk, map_mul, JacobiSeries.recolour_recolour_apply,
      mul_assoc]
    refine congrArg₂ (fun (u v : JacobiSeries ℚ (Fin (f + 3 * (k + 1)) ⊕ Fin f)) => u * v) ?_ ?_
    · refine congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun x => ?_)
      rcases x with x | x <;> rfl
    simp only [JacobiSeries.recolour_ofHomogeneous]
    rw [JacobiSeries.ofHomogeneous_mul _ _ ?_]
    swap
    · simp only [DiagramSpace.recolour_of, DiagramSpace.of_mul_of]
      exact DiagramSpace.of_mem_degreePart _ _ (by simp; omega)
    refine congrArg (GradedCompletion.ofHomogeneous _ (2 * (k + 1))) (Subtype.ext ?_)
    simp only [DiagramSpace.recolour_of]
    rw [DiagramSpace.of_tripods_succ]
    congr 2
    funext i
    refine congrArg Sum.inl (Fin.ext ?_)
    simp [pairsArc, finProdFinEquiv]
    omega

/-- The identity with its sides exchanged is the series of the links. -/
theorem recolour_swap_id (f : ℕ) :
    JacobiSeries.recolour ℚ Sum.swap (TsA.id ℚ f).1 =
      JacobiSeries.linksSeries ℚ (id : Fin f → Fin f) := by
  simp only [TsA.id, JacobiSeries.linksSeries, JacobiSeries.recolour_exp_ofHomogeneous]
  refine congrArg _ (congrArg _ (Subtype.ext ?_))
  simp only [DiagramSpace.linkStruts, map_sum, DiagramSpace.recolour_strut, Sum.swap_inl,
    Sum.swap_inr, id_eq]
  exact Finset.sum_congr rfl fun i _ => DiagramSpace.strut_comm _ _

/-- Struts between colours that are not both top ones give a morphism. -/
theorem expStruts_mem_topSubstantial (A : Matrix (Fin g ⊕ Fin f) (Fin g ⊕ Fin f) ℚ)
    (h : ∀ x y, A (Sum.inl x) (Sum.inl y) = 0) :
    JacobiSeries.expStruts ℚ A ∈ topSubstantial ℚ g f := by
  refine TsA.exp_mem (JacobiSeries.ofHomogeneous_mem_substantial 1
    (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_))
  by_cases hij : i ∈ Set.range (Sum.inl : Fin g → Fin g ⊕ Fin f) ∧
      j ∈ Set.range (Sum.inl : Fin g → Fin g ⊕ Fin f)
  · obtain ⟨⟨x, rfl⟩, y, rfl⟩ := hij
    simp [h]
  · exact Submodule.smul_mem _ _ (DiagramSpace.strut_mem_substantialPart hij)

/-- The matrix of the struts of leaf data. -/
abbrev leafStruts {k : ℕ} (D : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ) :
    Matrix (ArcIndex g (f + 3 * k)) (ArcIndex g (f + 3 * k)) ℚ :=
  (1 / 2 : ℚ) • (D.submatrix leafArc.symm leafArc.symm).map (Int.cast : ℤ → ℚ)

/-- **The identity with tripods composed with the struts of a wiring.** -/
theorem tripodsValue_comp {k : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    {L₀ : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (G : Diagram (Fin k) L)
    (col : L → ArcIndex g f) (hG : ∀ l, ∃ s, G.pair (Sum.inr l) = Sum.inl s) {r : ℕ}
    (hr : DiagramSpace.of ℚ G col ∈ DiagramSpace.degreePart ℚ _ r)
    (hy : JacobiSeries.expStruts ℚ (leafStruts (wiringData L₀ G col)) ∈
      topSubstantial ℚ g (f + 3 * k)) :
    (TsA.comp (tripodsValue f k) ⟨_, hy⟩).1 =
      JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L₀.map (Int.cast : ℤ → ℚ)) *
        GradedCompletion.ofHomogeneous _ r ⟨DiagramSpace.of ℚ G col, hr⟩ := by
  classical
  let H := Fin k × Fin 3
  let e : Fin f ⊕ H ≃ Fin (f + 3 * k) := pairsArc f k
  have hP : DiagramSpace.of ℚ (Diagram.tripods (Fin k)) (Sum.inr : H → Empty ⊕ H) ∈
      DiagramSpace.degreePart ℚ _ (2 * k) :=
    DiagramSpace.of_mem_degreePart _ _ (by simp; omega)
  have hP' : DiagramSpace.of ℚ (Diagram.tripods (Fin k))
      (fun s => (Sum.inl (pairsArc f k (Sum.inr s)) : Fin (f + 3 * k) ⊕ Fin f)) ∈
      DiagramSpace.degreePart ℚ _ (2 * k) :=
    DiagramSpace.of_mem_degreePart _ _ (by simp; omega)
  set Z : JacobiSeries ℚ (Empty ⊕ H) := GradedCompletion.ofHomogeneous _ (2 * k) ⟨_, hP⟩ with hZ
  have hZs : Z ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
    JacobiSeries.ofHomogeneous_mem_substantial _
      (DiagramSpace.of_mem_substantialPart fun l l' h => by simp [Diagram.tripods] at h)
  -- the tripods, with their sides exchanged
  have hx : JacobiSeries.recolour ℚ Sum.swap (tripodsValue f k).1 =
      JacobiSeries.recolour ℚ (Sum.map (Sum.elim id Empty.elim : Fin f ⊕ Empty → Fin f) id)
        (JacobiSeries.recolour ℚ (Sum.map id e)
          (JacobiSeries.recolour ℚ (Sum.map Sum.inl Sum.inl) (JacobiSeries.linksSeries ℚ id) *
            JacobiSeries.recolour ℚ (Sum.map Sum.inr Sum.inr) Z)) := by
    rw [tripodsValue_val f k hP', ← recolour_swap_id, map_mul, map_mul, map_mul]
    simp only [JacobiSeries.recolour_recolour_apply, hZ]
    congr 1
    · refine congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun x => ?_)
      rcases x with x | x <;> rfl
    · simp only [JacobiSeries.recolour_ofHomogeneous]
      refine congrArg _ (Subtype.ext ?_)
      simp only [DiagramSpace.recolour_of]
      rfl
  -- the struts, with the leaves named by the pairs
  have hy' : JacobiSeries.expStruts ℚ (leafStruts (wiringData L₀ G col)) =
      JacobiSeries.recolour ℚ (Sum.map id e)
        (JacobiSeries.recolour ℚ (Equiv.sumAssoc (Fin g) (Fin f) H)
          (JacobiSeries.expStruts ℚ
            ((1 / 2 : ℚ) • (wiringData L₀ G col).map (Int.cast : ℤ → ℚ)))) := by
    rw [JacobiSeries.recolour_recolour_apply,
      show Sum.map id e ∘ (Equiv.sumAssoc (Fin g) (Fin f) H) =
        (leafArc : LeafIndex g f k ≃ ArcIndex g (f + 3 * k)) from funext fun x => by
          rcases x with (x | x) | x <;> rfl,
      JacobiSeries.recolour_expStruts]
    rfl
  have hw : (1 / 2 : ℚ) • (wiringData L₀ G col).map (Int.cast : ℤ → ℚ) =
      JacobiSeries.wiringStruts ((1 / 2 : ℚ) • L₀.map (Int.cast : ℤ → ℚ)) G col := by
    have hp : ∀ s, wiringPartner G col s =
        ((G.pair (Sum.inl s)).map id col).elim Sum.inr Sum.inl := fun s => by
      rcases h : G.pair (Sum.inl s) with x | l <;> simp [wiringPartner, h]
    have hl : ∀ s c, wiringPartner G col s = Sum.inl c ↔
        (G.pair (Sum.inl s)).map id col = Sum.inr c := fun s c => by
      rw [hp]
      rcases G.pair (Sum.inl s) with x | l <;> simp
    ext (c | s) (c' | s')
    · simp [wiringData, partnerData, JacobiSeries.wiringStruts]
    · simp [wiringData, partnerData, JacobiSeries.wiringStruts, hl, apply_ite]
    · simp [wiringData, partnerData, JacobiSeries.wiringStruts, hl, apply_ite]
    · have hs : wiringPartner G col s = Sum.inr s' ↔ G.pair (Sum.inl s) = Sum.inl s' := by
        rcases h : G.pair (Sum.inl s) with x | l <;> simp [wiringPartner, h]
      simp [wiringData, partnerData, JacobiSeries.wiringStruts, DiagramSpace.edgeWeight, hs,
        apply_ite]
  have hren : (JacobiSeries.renamedColours (id : Fin f → Fin f) ∘
      (Equiv.sumAssoc (Fin g) (Fin f) H)) = id := funext fun x => by
    rcases x with (x | x) | x <;> rfl
  show JacobiSeries.recolour ℚ Sum.swap (JacobiSeries.pairing ℚ (Fin f) (Fin g) (Fin (f + 3 * k))
    (JacobiSeries.recolour ℚ Sum.swap (tripodsValue f k).1)
    (JacobiSeries.expStruts ℚ (leafStruts (wiringData L₀ G col)))) = _
  rw [JacobiSeries.pairing_comm, JacobiSeries.recolour_recolour_apply,
    Sum.swap_swap_eq, JacobiSeries.recolour_id_apply, hy', hx]
  conv_lhs => rw [← JacobiSeries.recolour_id_apply (JacobiSeries.recolour ℚ (Sum.map id e)
    (JacobiSeries.recolour ℚ (Equiv.sumAssoc (Fin g) (Fin f) H) _)), ← Sum.map_id_id]
  rw [JacobiSeries.pairing_recolour_free, JacobiSeries.pairing_recolour_injective e.injective,
    JacobiSeries.pairing_linksSeries_mul id _ hZs, JacobiSeries.recolour_recolour_apply _ _
      (JacobiSeries.expStruts ℚ _), hren, JacobiSeries.recolour_id_apply, hw,
    JacobiSeries.pairing_tripods _ G col hG hr hP, JacobiSeries.recolour_recolour_apply,
    JacobiSeries.recolour_recolour_apply]
  refine (congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun x => ?_)).trans
    (JacobiSeries.recolour_id_apply _)
  rcases x with x | x <;> rfl

section assembly

variable {E Y : LagrangianClass 3 0} {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- The values of two classes without bottom genus agree in internal degree zero, their linking
matrices being empty. -/
theorem LinkingCalculus.pairValues_sub_mem_iFilter (hL : LinkingCalculus)
    (hlin : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (z : TsA ℚ g f),
        c.HasLinking L → IsLMOValue Φ w v c.1 z →
        z.1 - JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map (Int.cast : ℤ → ℚ)) ∈
          JacobiSeries.iFilter ℚ _ 1)
    {zE zY : TsA ℚ 3 0} (hE : IsLMOValue Φ tripleWord 1 E.1 zE)
    (hY : IsLMOValue Φ tripleWord 1 Y.1 zY) : zE.1 - zY.1 ∈ JacobiSeries.iFilter ℚ _ 1 := by
  obtain ⟨A, B, -, hEL⟩ := hL.shape E
  obtain ⟨A', B', -, hYL⟩ := hL.shape Y
  obtain rfl : A = A' := Matrix.ext fun _ j => j.elim0
  obtain rfl : B = B' := Matrix.ext fun j => j.elim0
  have hE' := hlin (w := tripleWord) (v := 1) (g := 3) (f := 0) rfl rfl E _ zE hEL hE
  have hY' := hlin (w := tripleWord) (v := 1) (g := 3) (f := 0) rfl rfl Y _ zY hYL hY
  simpa using sub_mem hE' hY'

/-- A difference of internal degree one up to higher terms. -/
theorem sub_smul_tripod_mem_iFilter {d : TsA ℚ 3 0} {c : ℚ}
    (h0 : d.1 ∈ JacobiSeries.iFilter ℚ _ 1)
    (h1 : JacobiSeries.iDegreePart ℚ _ 1 d.1 = c • tripodTsA.1) :
    (d - c • tripodTsA).1 ∈ JacobiSeries.iFilter ℚ _ 2 := by
  simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range,
    Submodule.coe_sub, Submodule.coe_smul_of_tower] at h0 ⊢
  intro m hm
  rw [map_sub, map_smul]
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · have ht := tripodTsA_mem_iFilter
    simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range] at ht
    simp [h0 0 one_pos, ht 0 one_pos]
  · simp only [tripodTsA] at h1 ⊢
    rw [h1, JacobiSeries.iDegreePart_ofHomogeneous_of, if_pos (Nat.card_fin 1), sub_self]

/-- The tripods have internal degree at least their number. -/
theorem tripodsValue_mem_iFilter (f : ℕ) (k : ℕ) :
    (tripodsValue f k).1 ∈ JacobiSeries.iFilter ℚ _ k := by
  induction k with
  | zero => simp [JacobiSeries.iFilter]
  | succ k ih =>
    exact TsA.iFilter_tensor ih (y := tripodTsA) (b := 1) tripodTsA_mem_iFilter

/-- A juxtaposition less a multiple of another, through the differences of the factors. -/
theorem TsA.tensor_sub_smul_tensor {g' f' : ℕ} (S T : TsA ℚ g f) (d t : TsA ℚ g' f') (a b : ℚ) :
    (TsA.tensor S d - (a * b) • TsA.tensor T t).1 =
      (TsA.tensor (S - a • T) d).1 + a • (TsA.tensor T (d - b • t)).1 := by
  simp [TsA.tensor, sub_mul, mul_sub, smul_sub, smul_smul]

/-- A composite less a multiple of another, through the differences of the factors. -/
theorem TsA.comp_sub_smul_comp {h : ℕ} (S T : TsA ℚ g f) (z y : TsA ℚ h g) (a : ℚ) :
    (TsA.comp S z).1 - a • (TsA.comp T y).1 =
      (TsA.comp (S - a • T) z).1 + a • (TsA.comp T (z - y)).1 := by
  simp [TsA.comp, smul_sub]

/-- The alternating sum of the pairs starts with a power times the tripods. -/
theorem alternatingSum_sub_tripods_mem {zE zY : TsA ℚ 3 0} {c : ℚ}
    (h0 : zE.1 - zY.1 ∈ JacobiSeries.iFilter ℚ _ 1)
    (h2 : ((zE - zY) - c • tripodTsA).1 ∈ JacobiSeries.iFilter ℚ _ 2) (f : ℕ) : ∀ k : ℕ,
    ((∑ p : Finset (Fin k), ((-1 : ℚ) ^ p.card) • idTensorPairValue zE zY f k p) -
        c ^ k • tripodsValue f k).1 ∈ JacobiSeries.iFilter ℚ _ (k + 1) := by
  intro k
  induction k with
  | zero =>
    rw [Fintype.sum_unique, show (default : Finset (Fin 0)) = ∅ from Subsingleton.elim _ _]
    simp [idTensorPairValue, tripodsValue]
  | succ k ih =>
    rw [alternatingSum_succ, pow_succ]
    refine (TsA.tensor_sub_smul_tensor _ (tripodsValue f k) (zE - zY) tripodTsA _ c).symm ▸ ?_
    exact add_mem (TsA.iFilter_tensor ih (y := zE - zY) (b := 1) h0)
      (Submodule.smul_mem _ _
        (TsA.iFilter_tensor (tripodsValue_mem_iFilter f k) (y := zE - zY - c • tripodTsA) (b := 2)
          h2))

/-- **The value of a bracket of a class with given leaf data** starts with the power of the
multiple of the tripod times the tripods composed with the struts of the data. -/
theorem LinkingCalculus.zMap_pairBracket_sub_mem (hL : LinkingCalculus)
    {M₀ : LagrangianClass g f} {w v : NonAssocWord Unit} (hw : w.length = g) (hv : v.length = f)
    (hex : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ c : LagrangianClass g f, ∃ z : TsA ℚ g f, IsLMOValue Φ w v c.1 z)
    (huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
        IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z')
    (hid : ∀ {g : ℕ} {w : NonAssocWord Unit}, w.length = g →
      IsLMOValue Φ w w (CobordismClass.mk (Cobordism.identity g)) (TsA.id ℚ g))
    (hcomp : ∀ {g h f : ℕ} {w x v : NonAssocWord Unit},
      w.length = g → x.length = h → v.length = f →
      ∀ (c : LagrangianClass g h) (d : LagrangianClass h f) (y : TsA ℚ g h) (z : TsA ℚ h f),
        IsLMOValue Φ w x c.1 y → IsLMOValue Φ x v d.1 z →
        IsLMOValue Φ w v (LagrangianClass.comp c d).1 (TsA.comp z y))
    (hlin : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (z : TsA ℚ g f),
        c.HasLinking L → IsLMOValue Φ w v c.1 z →
        z.1 - JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map (Int.cast : ℤ → ℚ)) ∈
          JacobiSeries.iFilter ℚ _ 1)
    {z : yGraphClass M₀ → TsA ℚ g f} (hz : ∀ c, IsLMOValue Φ w v c.1.1 (z c))
    {zE zY : TsA ℚ 3 0} (hE : IsLMOValue Φ tripleWord 1 E.1 zE)
    (hY : IsLMOValue Φ tripleWord 1 Y.1 zY) {c : ℚ}
    (h1 : JacobiSeries.iDegreePart ℚ _ 1 (zE.1 - zY.1) = c • tripodTsA.1) {k : ℕ}
    {D : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ} {R : LagrangianClass g (f + 3 * k)}
    (hR : R.HasLinking (D.submatrix leafArc.symm leafArc.symm))
    (hRclass : ∀ p, LagrangianClass.comp R (FiniteTypeFoundations.idTensorPair E Y f k p) ∈ yGraphClass M₀)
    (hy : JacobiSeries.expStruts ℚ (leafStruts D) ∈ topSubstantial ℚ g (f + 3 * k)) :
    zMap z (pairBracket E Y M₀ R) - c ^ k • (TsA.comp (tripodsValue f k) ⟨_, hy⟩).1 ∈
      JacobiSeries.iFilter ℚ _ (k + 1) := by
  classical
  have h0 := hL.pairValues_sub_mem_iFilter hlin hE hY
  obtain ⟨zR, hzR⟩ := hex hw (length_pairsWord hv k) R
  set S : TsA ℚ (f + 3 * k) f :=
    ∑ p : Finset (Fin k), ((-1 : ℚ) ^ p.card) • idTensorPairValue zE zY f k p with hS
  have hval : zMap z (pairBracket E Y M₀ R) = (TsA.comp S zR).1 := by
    rw [pairBracket_eq E Y M₀ R (fun p => ⟨_, hRclass p⟩) fun p => rfl, hS, TsA.sum_smul_comp]
    have hzp : ∀ p, z ⟨_, hRclass p⟩ = TsA.comp (idTensorPairValue zE zY f k p) zR := fun p =>
      huniq hw hv _ _ _ (hz ⟨_, hRclass p⟩) (hcomp hw (length_pairsWord hv k) hv _ _ _ _ hzR
        (isLMOValue_idTensorPair (hid hv) hE hY k p))
    simp [zMap, map_sum, hzp]
  have hRval : (zR - ⟨_, hy⟩ : TsA ℚ g (f + 3 * k)).1 ∈ JacobiSeries.iFilter ℚ _ 1 :=
    hlin hw (length_pairsWord hv k) R _ zR hR hzR
  have hS2 := alternatingSum_sub_tripods_mem h0 (sub_smul_tripod_mem_iFilter (d := zE - zY) h0 h1)
    f k
  rw [hval, TsA.comp_sub_smul_comp]
  exact add_mem (TsA.iFilter_comp (b := 0) hS2 (y := zR) (by simp [JacobiSeries.iFilter]))
    (Submodule.smul_mem _ _ (TsA.iFilter_comp (tripodsValue_mem_iFilter f k) hRval))

variable (hP : PairCalculus E Y) {E₀ Y₀ : LagrangianClass 3 0} (hfac : SurgeriesFactor E₀ Y₀)
  {M₀ : LagrangianClass g f} {w v : NonAssocWord Unit}
  (hw : w.length = g) (hv : v.length = f)
  (hex : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
    ∀ c : LagrangianClass g f, ∃ z : TsA ℚ g f, IsLMOValue Φ w v c.1 z)
  (huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
    ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
      IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z')
  (hid : ∀ {g : ℕ} {w : NonAssocWord Unit}, w.length = g →
    IsLMOValue Φ w w (CobordismClass.mk (Cobordism.identity g)) (TsA.id ℚ g))
  (hcomp : ∀ {g h f : ℕ} {w x v : NonAssocWord Unit},
    w.length = g → x.length = h → v.length = f →
    ∀ (c : LagrangianClass g h) (d : LagrangianClass h f) (y : TsA ℚ g h) (z : TsA ℚ h f),
      IsLMOValue Φ w x c.1 y → IsLMOValue Φ x v d.1 z →
      IsLMOValue Φ w v (LagrangianClass.comp c d).1 (TsA.comp z y))
  (hlin : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
    ∀ (c : LagrangianClass g f) (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) (z : TsA ℚ g f),
      c.HasLinking L → IsLMOValue Φ w v c.1 z →
      z.1 - JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map (Int.cast : ℤ → ℚ)) ∈
        JacobiSeries.iFilter ℚ _ 1)
  (hpairValue : ∀ zE zY : TsA ℚ 3 0, IsLMOValue Φ tripleWord 1 E.1 zE →
    IsLMOValue Φ tripleWord 1 Y.1 zY → ∃ c : ℚ, c ≠ 0 ∧
      JacobiSeries.iDegreePart ℚ _ 1 (zE.1 - zY.1) = c • tripodTsA.1)

include hP hfac hw hv hex huniq hid hcomp hlin

/-- **The value of the bracket of a coloured graph** with `k` vertices starts with the `k`-th
power of the multiple of the tripod times the struts of the class times the graph. -/
theorem PairCalculus.zMap_graphBracket_sub_mem {z : yGraphClass M₀ → TsA ℚ g f}
    (hz : ∀ c, IsLMOValue Φ w v c.1.1 (z c)) {A₀ : Matrix (Fin g) (Fin f) ℤ}
    {B₀ : Matrix (Fin f) (Fin f) ℤ} (hB₀ : B₀.IsSymm)
    (h₀ : M₀.HasLinking (Matrix.fromBlocks 0 A₀ A₀.transpose B₀)) {zE zY : TsA ℚ 3 0}
    (hE : IsLMOValue Φ tripleWord 1 E.1 zE) (hY : IsLMOValue Φ tripleWord 1 Y.1 zY) {c : ℚ}
    (h1 : JacobiSeries.iDegreePart ℚ _ 1 (zE.1 - zY.1) = c • tripodTsA.1) {k : ℕ} {L : Type}
    [Fintype L] (G : Diagram (Fin k) L) (col : L → ArcIndex g f) {r : ℕ}
    (hr : DiagramSpace.of ℚ G col ∈ DiagramSpace.degreePart ℚ _ r)
    (hG : DiagramSpace.IsSubstantial Set.univ G col) :
    zMap z (graphBracket E Y M₀ (Matrix.fromBlocks 0 A₀ A₀.transpose B₀) G col) -
        c ^ k • (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) •
          (Matrix.fromBlocks 0 A₀ A₀.transpose B₀).map (Int.cast : ℤ → ℚ)) *
          GradedCompletion.ofHomogeneous _ r ⟨DiagramSpace.of ℚ G col, hr⟩) ∈
      JacobiSeries.iFilter ℚ _ (k + 1) := by
  classical
  have hF := zMap_mem_iFilter hw hv hex huniq hid hcomp hfac
    (fun _ _ => hP.linking.pairValues_sub_mem_iFilter hlin) hz
  set L₀ : Matrix (ArcIndex g f) (ArcIndex g f) ℤ :=
    Matrix.fromBlocks 0 A₀ A₀.transpose B₀
  have hG' : ∀ l, ∃ s, G.pair (Sum.inr l) = Sum.inl s := fun l => by
    rcases hl : G.pair (Sum.inr l) with s | l'
    · exact ⟨s, rfl⟩
    · exact absurd ⟨trivial, trivial⟩ (hG l l' hl)
  have hD : IsLeafData (wiringData L₀ G col) := isLeafData_wiringData hB₀ G col
  obtain ⟨R, hR⟩ := hP.exists_hasLinking hD
  obtain ⟨A, B, hB, hAB⟩ := hP.linking.shape R
  have heq := hR.unique hAB
  have hA : ∀ i j, (Matrix.fromBlocks 0 A A.transpose B : Matrix (ArcIndex g (f + 3 * k)) _ ℤ)
      (leafArc (Sum.inl i)) (leafArc (Sum.inl j)) = L₀ i j := fun i j => by
    rw [← heq, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  have hRclass : ∀ p, LagrangianClass.comp R (idTensorPair E Y f k p) ∈ yGraphClass M₀ := by
    refine fun p => (hP.linking.classify h₀).mpr ?_
    refine (congrArg (LagrangianClass.HasLinking _) ?_).mp (hP.linking.comp_idTensorPair hAB p)
    ext (x | x) (y | y)
    · rfl
    · simpa [leafArc_top, leafArc_bottom, L₀] using hA (Sum.inl x) (Sum.inr y)
    · simpa [leafArc_top, leafArc_bottom, L₀] using hA (Sum.inr x) (Sum.inl y)
    · simpa [leafArc_top, leafArc_bottom, L₀] using hA (Sum.inr x) (Sum.inr y)
  have hy : JacobiSeries.expStruts ℚ (leafStruts (wiringData L₀ G col)) ∈
      topSubstantial ℚ g (f + 3 * k) :=
    expStruts_mem_topSubstantial _ fun x y => by simp [leafStruts, heq]
  have hbr : zMap z (graphBracket E Y M₀ L₀ G col) - zMap z (pairBracket E Y M₀ R) ∈
      JacobiSeries.iFilter ℚ _ (k + 1) := by
    rw [← map_sub]
    exact hF _ _ (hP.graphBracket_sub_pairBracket_mem L₀ G col hR)
  have key := hP.linking.zMap_pairBracket_sub_mem hw hv hex huniq hid hcomp hlin hz hE hY h1 hR
    hRclass hy
  rw [tripodsValue_comp (L₀ := L₀) G col hG' hr hy] at key
  have := add_mem hbr key
  rwa [sub_add_sub_cancel] at this

include hpairValue

/-- **The surgery map of a class.** -/
theorem PairCalculus.exists_surgeryMap {z : yGraphClass M₀ → TsA ℚ g f}
    (hz : ∀ c, IsLMOValue Φ w v c.1.1 (z c)) (k : ℕ) :
    ∃ (A : Matrix (Fin g ⊕ Fin f) (Fin g ⊕ Fin f) ℚ)
      (S : strutless g f k →ₗ[ℚ] (yGraphClass M₀ →₀ ℚ)),
      LinearMap.range S ≤ yFiltration M₀ k ∧
      yFiltration M₀ k ≤ LinearMap.range S ⊔ yFiltration M₀ (k + 1) ∧
      ∀ d, zMap z (S d) - JacobiSeries.expStruts ℚ A * d.1 ∈
        JacobiSeries.iFilter ℚ _ (k + 1) := by
  obtain ⟨A₀, B₀, hB₀, h₀⟩ := hP.linking.shape M₀
  obtain ⟨zE, hE⟩ := hex (w := tripleWord) (v := 1) rfl rfl E
  obtain ⟨zY, hY⟩ := hex (w := tripleWord) (v := 1) rfl rfl Y
  obtain ⟨c, hc, h1⟩ := hpairValue zE zY hE hY
  have hF := zMap_mem_iFilter hw hv hex huniq hid hcomp hfac
    (fun _ _ => hP.linking.pairValues_sub_mem_iFilter hlin) hz
  let L₀ : Matrix (ArcIndex g f) (ArcIndex g f) ℤ := Matrix.fromBlocks 0 A₀ A₀.transpose B₀
  refine exists_surgeryMap_of_brackets z ((1 / 2 : ℚ) • L₀.map (Int.cast : ℤ → ℚ)) (hF (k + 1))
    (fun L _ G col => (c ^ k)⁻¹ • graphBracket E Y M₀ L₀ G col) ?_ ?_ ?_ ?_ ?_ ?_
  · intro L L' _ _ e u G col _
    rw [← smul_sub]
    exact Submodule.smul_mem _ _ (hP.graphBracket_rename hB₀ e u G col)
  · intro L _ _ G col v i j hij _
    rw [← smul_add]
    exact Submodule.smul_mem _ _ (hP.graphBracket_as hB₀ G col v hij)
  · intro L _ _ G col v w hvw hp _
    rw [← smul_add, ← smul_sub]
    exact Submodule.smul_mem _ _ (hP.graphBracket_ihx hB₀ G col hvw hp)
  · refine (hP.yFiltration_le_span_graphBracket h₀).trans (sup_le_sup_right ?_ _)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, G, col, hG, rfl⟩
    rw [SetLike.mem_coe, ← one_smul ℚ (graphBracket E Y M₀ (Matrix.fromBlocks 0 A₀ A₀.transpose B₀)
      G col), ← mul_inv_cancel₀ (pow_ne_zero k hc), mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, G, col, hG, rfl⟩)
  · intro L _ G col _
    obtain ⟨R, hR⟩ := hP.exists_hasLinking (isLeafData_wiringData hB₀ G col)
    refine Submodule.smul_mem _ _ ?_
    rw [← sub_add_cancel (graphBracket E Y M₀ L₀ G col) (pairBracket E Y M₀ R)]
    exact add_mem (yFiltration_antitone M₀ k.le_succ
      (hP.graphBracket_sub_pairBracket_mem L₀ G col hR)) (hP.pairBracket_mem M₀ R)
  intro L _ G col r hr hG
  have key := Submodule.smul_mem _ (c ^ k)⁻¹
    (hP.zMap_graphBracket_sub_mem hfac hw hv hex huniq hid hcomp hlin hz hB₀ h₀ hE hY h1 G col
      hr hG)
  rwa [smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero k hc), one_smul, ← map_smul] at key

/-- **Universality from the calculus of the pair.** -/
theorem PairCalculus.isDegreeLE_iff :
    (∀ c : yGraphClass M₀, ∃! z : topSubstantial ℚ g f, IsLMOValue Φ w v c.1.1 z) ∧
    ∀ (n : ℕ) (u : yGraphClass M₀ → ℚ),
      IsDegreeLE (yGraphClass M₀) n u ↔
        ∃ φ : topSubstantial ℚ g f →ₗ[ℚ] ℚ,
          (∀ x : topSubstantial ℚ g f,
            x.1 ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin f) (n + 1) → φ x = 0) ∧
          ∀ (c : yGraphClass M₀) (z : topSubstantial ℚ g f),
            IsLMOValue Φ w v c.1.1 z → u c = φ z := by
  exact isDegreeLE_iff_of_inputs hw hv hex huniq hid hcomp hfac
    (fun _ _ => hP.linking.pairValues_sub_mem_iFilter hlin) fun z hz k => by
      obtain ⟨A, S, -, h⟩ :=
        hP.exists_surgeryMap hfac hw hv hex huniq hid hcomp hlin hpairValue hz k
      exact ⟨A, S, h⟩

end assembly

end FiniteTypeFoundations

end
