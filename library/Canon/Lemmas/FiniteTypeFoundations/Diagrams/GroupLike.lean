import Canon.Lemmas.FiniteTypeFoundations.Diagrams.Coproduct
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianIteration
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingProduct
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.StrutPart
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.StackSeries
import Canon.Lemmas.Jacobi.SplitSumValues
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Group-like series of coloured diagrams

A series is group-like when its coproduct is the product of its two copies. Group-like series are
closed under products, changes of colours and gluing, and each is the product of its struts and of
the exponential of a series of connected diagrams with vertices.

## Main definitions and results

* `JacobiSeries.coproduct`, `JacobiSeries.IsGroupLike`.
* `JacobiSeries.IsGroupLike.pairing`: a pairing of group-like series is group-like.
* `JacobiSeries.IsGroupLike.eq_sPart_mul_yPart`, `JacobiSeries.IsGroupLike.exists_connected`:
  the shape of a group-like series.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C C' D S : Type}

/-- The coproduct commutes with the projections to the degrees. -/
theorem coproduct_degreeProj (n : ℕ) (x : DiagramSpace k C) :
    coproduct k C (degreeProj n x) = degreeProj n (coproduct k C x) := by
  classical
  refine LinearMap.congr_fun (f := (coproduct k C).toLinearMap.comp (degreeProj n))
    (g := (degreeProj n).comp (coproduct k C).toLinearMap)
    (hom_ext fun m L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, degreeProj_of, coproduct_of,
    apply_ite, map_zero, sideSum, map_sum]
  split_ifs <;> simp

/-- **The coproduct commutes with the pairing.** -/
theorem coproduct_pairing (x : DiagramSpace k (C ⊕ S)) (y : DiagramSpace k (C' ⊕ S)) :
    coproduct k (C ⊕ C') (pairing k C C' S x y) =
      recolour k (Equiv.sumSumSumComm C C C' C')
        (pairing k (C ⊕ C) (C' ⊕ C') (S ⊕ S)
          (recolour k (Equiv.sumSumSumComm C S C S) (coproduct k _ x))
          (recolour k (Equiv.sumSumSumComm C' S C' S) (coproduct k _ y))) := by
  classical
  set g : (S ⊕ S) ⊕ (S ⊕ S) → (S ⊕ S) ⊕ (S ⊕ S) := ⇑(Equiv.sumSumSumComm S S S S) with hg
  have hw : (fun z => crossWeight k (S ⊕ S) (z.map g)) =
      blockWeight (crossWeight k S) (crossWeight k S) := by
    funext z
    induction z using Sym2.ind with
    | _ a b =>
      rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
        simp [hg, blockWeight, crossWeight_mk]
  rw [pairing_eq_wick, coproduct_wick, pairing_eq_wick, map_mul, coproduct_recolour,
    coproduct_recolour, map_mul, ← hw, ← wick_recolour_right, ← wick_recolour_left]
  simp only [map_mul, recolour_recolour_apply]
  refine congrArg _ (congrArg₂ (fun u v => recolour k u _ * recolour k v _) ?_ ?_) <;>
    funext z <;> rcases z with (z | z) | (z | z) <;> simp [hg, pairingInl, pairingInr]

variable (C) in
/-- The projection to the diagrams without struts, as a map of algebras. -/
def keepYHom : DiagramSpace ℚ C →ₐ[ℚ] DiagramSpace ℚ C :=
  AlgHom.ofLinearMap (keepY C)
    (by rw [one_def, keep_of,
      if_pos (show IsSubstantial Set.univ _ _ from fun l : Fin 0 => l.elim0)]) keepY_mul_eq

variable (C) in
/-- The projection to the diagrams made of struts, as a map of algebras. -/
def keepStrutsHom : DiagramSpace ℚ C →ₐ[ℚ] DiagramSpace ℚ C :=
  AlgHom.ofLinearMap (keep ℚ noVertices_stable)
    (by rw [one_def, keep_of, if_pos (inferInstanceAs (IsEmpty (Fin 0)))]) LMOExamples.keep_mul

/-- The projection keeps the degree. -/
theorem keepYHom_mem_degreePart (d : ℕ) (x : DiagramSpace ℚ C) (hx : x ∈ degreePart ℚ C d) :
    keepYHom C x ∈ degreePart ℚ C d :=
  keep_mem_degreePart (isSubstantial_stable Set.univ) d x hx

/-- The projection keeps the degree. -/
theorem keepStrutsHom_mem_degreePart (d : ℕ) (x : DiagramSpace ℚ C) (hx : x ∈ degreePart ℚ C d) :
    keepStrutsHom C x ∈ degreePart ℚ C d :=
  keep_mem_degreePart noVertices_stable d x hx

/-- The number of side choices is the same after the moves of the relations. -/
theorem sideChoiceCount_stable (N : ℕ) : Condition.Stable (C := C)
    (fun _ _ G _ => Nat.card {c // G.IsSideChoice c} = N) := by
  refine ⟨fun V W L M f g G _ => ?_, fun V L _ _ G _ v i j => ?_,
    fun V L _ _ G _ v w j hG hj => ?_⟩
  · change Nat.card _ = N ↔ Nat.card _ = N
    rw [Nat.card_congr (((Equiv.sumCongr f g).arrowCongr (Equiv.refl Bool)).symm.subtypeEquiv
      fun c => Diagram.isSideChoice_map_iff G f g c)]
  · change Nat.card _ = N ↔ Nat.card _ = N
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun c =>
      Diagram.isSideChoice_swap_slots_iff G c v i j)]
  · change Nat.card _ = N ↔ Nat.card _ = N
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun c =>
      Diagram.isSideChoice_ihx_iff c hG hj)]

/-- Folding the two copies counts the side choices. -/
theorem recolour_coproduct_of {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L)
    (col : L → C) : recolour k (Sum.elim id id) (coproduct k C (of k G col)) =
      (Nat.card {c // G.IsSideChoice c} : k) • of k G col := by
  classical
  rw [coproduct_of, sideSum, map_sum, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.cast_smul_eq_nsmul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [apply_ite (recolour k _), map_zero, recolour_of]
  refine if_congr Iff.rfl (congrArg (of k G) (funext fun l => ?_)) rfl
  simp only [sideColour, Function.comp_apply]
  cases c (Sum.inr l) <;> rfl

/-- Two side choices exactly when the graph is connected. -/
theorem card_isSideChoice_eq_two_iff {V L : Type} [Finite V] [Finite L] (G : Diagram V L) :
    Nat.card {c // G.IsSideChoice c} = 2 ↔ G.Connected := by
  classical
  rw [Nat.card_eq_two_iff' (⟨fun _ => false, fun _ => rfl⟩ : {c // G.IsSideChoice c})]
  let t : {c // G.IsSideChoice c} := ⟨fun _ => true, fun _ => rfl⟩
  refine ⟨fun ⟨c₀, hc₀, hu⟩ => ?_, fun hG => ⟨t, fun e => ?_, fun c hc => ?_⟩⟩
  · have hne : Nonempty (V ⊕ L) := by
      by_contra h
      exact hc₀ (Subtype.ext (funext fun a => absurd ⟨a⟩ h))
    refine ⟨hne, fun a b => ?_⟩
    let χ : {c // G.IsSideChoice c} := ⟨fun x => decide (G.Linked a x),
      fun x => decide_eq_decide.mpr
        ⟨fun h => h.trans (G.linked_pair x).symm, fun h => h.trans (G.linked_pair x)⟩⟩
    have hχ : χ ≠ ⟨fun _ => false, fun _ => rfl⟩ := fun e => by
      simpa [χ, Diagram.Linked.refl] using congrFun (congrArg Subtype.val e) a
    have ht : t ≠ ⟨fun _ => false, fun _ => rfl⟩ := fun e => by
      simpa [t] using congrFun (congrArg Subtype.val e) a
    simpa [χ, t] using congrFun (congrArg Subtype.val ((hu χ hχ).trans (hu t ht).symm)) b
  · obtain ⟨a⟩ := hG.1
    simpa [t] using congrFun (congrArg Subtype.val e) a
  · refine Subtype.ext (funext fun b => ?_)
    by_contra hb
    refine hc (Subtype.ext (funext fun a => ?_))
    have hb' : c.1 b = false := by simpa [t] using hb
    exact (c.2.linked (hG.2 a b)).trans hb'

/-- A combination of diagrams is the sum of its parts by the number of side choices. -/
theorem exists_eq_sum_keep_sideChoiceCount {d : ℕ} {z : DiagramSpace k C}
    (hz : z ∈ degreePart k C d) :
    ∃ M, ∀ M' ≥ M, z = ∑ N ∈ Finset.range M', keep k (sideChoiceCount_stable N) z := by
  classical
  refine degreePart_induction (P := fun z => ∃ M, ∀ M' ≥ M,
    z = ∑ N ∈ Finset.range M', keep k (sideChoiceCount_stable N) z) hz ?_ ?_ ?_ ?_
  · exact ⟨0, fun M' _ => by simp⟩
  · intro n L _ _ G col _
    refine ⟨Nat.card {c // G.IsSideChoice c} + 1, fun M' h => ?_⟩
    simp only [keep_of]
    exact ((Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr h) fun b _ hb =>
      if_neg (Ne.symm hb)).trans (if_pos rfl)).symm
  · rintro x y ⟨M, hM⟩ ⟨M₂, hM₂⟩
    refine ⟨max M M₂, fun M' h => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [← hM M' (le_of_max_le_left h), ← hM₂ M' (le_of_max_le_right h)]
  · rintro r x ⟨M, hM⟩
    exact ⟨M, fun M' h => by simp only [map_smul, ← Finset.smul_sum, ← hM M' h]⟩

/-- **What the folded coproduct doubles is connected.** -/
theorem keep_connected_eq_self {d : ℕ} {z : DiagramSpace ℚ C} (hd : z ∈ degreePart ℚ C d)
    (hz : recolour ℚ (Sum.elim id id) (coproduct ℚ C z) = (2 : ℚ) • z) :
    keep ℚ connected_stable z = z := by
  classical
  obtain ⟨M, hM⟩ := exists_eq_sum_keep_sideChoiceCount hd
  have hcomm : ∀ N, keep ℚ (sideChoiceCount_stable N)
      (recolour ℚ (Sum.elim id id) (coproduct ℚ C z)) =
        (N : ℚ) • keep ℚ (sideChoiceCount_stable N) z := fun N =>
    LinearMap.congr_fun
      (f := (keep ℚ (sideChoiceCount_stable N)).comp
        ((recolour ℚ (Sum.elim id id : C ⊕ C → C)).toLinearMap.comp
          (coproduct ℚ C).toLinearMap))
      (g := (N : ℚ) • keep ℚ (sideChoiceCount_stable N))
      (hom_ext fun n L _ _ G col => by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply,
          recolour_coproduct_of, map_smul, keep_of]
        split_ifs with h
        · rw [h]
        · simp) z
  have hzero : ∀ N, N ≠ 2 → keep ℚ (sideChoiceCount_stable N) z = 0 := fun N hN => by
    have h := hcomm N
    rw [hz, map_smul, ← sub_eq_zero, ← sub_smul] at h
    refine (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr fun e => hN ?_)
    exact_mod_cast e.symm
  have hz2 : z = keep ℚ (sideChoiceCount_stable 2) z :=
    (hM (max M 3) (le_max_left _ _)).trans (Finset.sum_eq_single 2 (fun N _ hN => hzero N hN)
      fun h => absurd (Finset.mem_range.mpr (lt_of_lt_of_le (by omega) (le_max_right M 3))) h)
  conv_rhs => rw [hz2]
  refine LinearMap.congr_fun (f := keep ℚ connected_stable) (hom_ext fun n L _ _ G col => ?_) z
  simp only [keep_of, card_isSideChoice_eq_two_iff]

/-- A connected diagram is a strut or has none. -/
theorem keep_connected_eq_add (z : DiagramSpace ℚ C) :
    keep ℚ connected_stable z = keep ℚ noVertices_stable (keep ℚ connected_stable z) +
      keepY C (keep ℚ connected_stable z) := by
  classical
  refine LinearMap.congr_fun (f := keep ℚ connected_stable)
    (g := (keep ℚ noVertices_stable).comp (keep ℚ connected_stable) +
      (keepY C).comp (keep ℚ connected_stable)) (hom_ext fun n L _ _ G col => ?_) z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, keep_of]
  split_ifs with hc
  swap
  · simp
  simp only [keep_of, isSubstantial_univ_iff]
  by_cases hn : IsEmpty (Fin n)
  · rw [if_pos hn, if_neg, add_zero]
    intro hl
    obtain ⟨v | l⟩ := hc.1
    · exact hn.elim v
    · exact hn.elim (hl l).choose.1
  · rw [if_neg hn, if_pos, zero_add]
    intro l
    rcases hq : G.pair (Sum.inr l) with q | l'
    · exact ⟨q, rfl⟩
    · refine absurd ⟨fun v => ?_⟩ hn
      have hmem : ∀ b, G.Linked (Sum.inr l) b → b = Sum.inr l ∨ b = Sum.inr l' := by
        intro b hb
        induction hb with
        | refl => exact Or.inl rfl
        | tail _ hbc ih =>
          obtain ⟨x, hx, rfl⟩ := hbc
          rcases x with p | m
          · rcases ih with h | h <;> simp [← hx, Diagram.vertexOf] at h
          · rcases ih with h | h <;> rw [← hx] at h <;>
              obtain rfl : _ = m := (Sum.inr_injective h).symm
            · exact Or.inr (by rw [hq]; rfl)
            · exact Or.inl (by rw [← hq, G.pair_pair]; rfl)
      simpa using hmem _ (hc.2 (Sum.inr l) (Sum.inl v))

end DiagramSpace

namespace JacobiSeries

universe u

variable {k : Type u} [CommRing k] {C C' D S : Type}

variable (k C) in
/-- The coproduct of series, degree by degree. -/
def coproduct : JacobiSeries k C →ₐ[k] JacobiSeries k (C ⊕ C) :=
  GradedCompletion.map (DiagramSpace.coproduct k C) DiagramSpace.coproduct_mem_degreePart

/-- A series is group-like when it starts with the empty diagram and its coproduct is the product
of its two copies. -/
def IsGroupLike (x : JacobiSeries k C) : Prop :=
  GradedCompletion.component _ 0 x = 1 ∧
    coproduct k C x = recolour k Sum.inl x * recolour k Sum.inr x

/-- A truncation of a coproduct. -/
theorem truncation_coproduct (x : JacobiSeries k C) (N : ℕ) :
    truncation (coproduct k C x) N = DiagramSpace.coproduct k C (truncation x N) := by
  simp only [truncation, map_sum, coproduct, GradedCompletion.component_map]

namespace IsGroupLike

variable {x y : JacobiSeries k C}

/-- The empty diagram is group-like. -/
theorem one : IsGroupLike (1 : JacobiSeries k C) :=
  ⟨GradedCompletion.component_zero_one, by simp⟩

/-- A product of group-like series is group-like. -/
theorem mul (hx : IsGroupLike x) (hy : IsGroupLike y) : IsGroupLike (x * y) :=
  ⟨by rw [GradedCompletion.component_zero_mul, hx.1, hy.1, one_mul],
    by rw [map_mul, hx.2, hy.2, map_mul, map_mul]; ring⟩

/-- A power of a group-like series is group-like. -/
theorem pow (hx : IsGroupLike x) : ∀ n, IsGroupLike (x ^ n)
  | 0 => by simpa using one
  | n + 1 => by rw [pow_succ]; exact (pow hx n).mul hx

/-- A product of finitely many group-like series is group-like. -/
theorem prod {ι : Type} (s : Finset ι) (f : ι → JacobiSeries k C)
    (h : ∀ i ∈ s, IsGroupLike (f i)) : IsGroupLike (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsGroupLike (fun _ _ => mul) one h

/-- The inverse of a group-like series is group-like. -/
theorem ringInverse (hx : IsGroupLike x) : IsGroupLike (Ring.inverse x) := by
  have hu := GradedCompletion.isUnit_of_component_zero_eq_one x hx.1
  have h1 := Ring.inverse_mul_cancel x hu
  refine ⟨?_, ?_⟩
  · have h := congrArg (GradedCompletion.component _ 0) h1
    rwa [GradedCompletion.component_zero_mul, hx.1, mul_one,
      GradedCompletion.component_zero_one] at h
  · refine ((hu.map (coproduct k C)).mul_left_inj).mp ?_
    rw [← map_mul, h1, map_one, hx.2, mul_mul_mul_comm, ← map_mul, ← map_mul, h1, map_one,
      map_one, one_mul]

/-- A change of colours keeps being group-like. -/
theorem recolour (hx : IsGroupLike x) (u : C → D) :
    IsGroupLike (JacobiSeries.recolour k u x) := by
  refine ⟨by rw [JacobiSeries.recolour, GradedCompletion.component_map, hx.1, map_one], ?_⟩
  have h : coproduct k D (JacobiSeries.recolour k u x) =
      JacobiSeries.recolour k (Sum.map u u) (coproduct k C x) := by
    refine GradedCompletion.ext fun d => ?_
    simp only [coproduct, JacobiSeries.recolour, GradedCompletion.component_map,
      DiagramSpace.coproduct_recolour]
  rw [h, hx.2, map_mul]
  simp only [recolour_recolour_apply]
  rfl

/-- **A pairing of group-like series is group-like**, if the first is substantial. -/
theorem pairing {C C' S : Type} {X : JacobiSeries ℚ (C ⊕ S)} {Y : JacobiSeries ℚ (C' ⊕ S)}
    (hX : IsGroupLike X) (hY : IsGroupLike Y) (hs : X ∈ substantial ℚ (Set.range Sum.inr)) :
    IsGroupLike (JacobiSeries.pairing ℚ C C' S X Y) := by
  refine ⟨?_, ?_⟩
  · rw [component_pairing_of_lt Y hs (M := 1) (by omega), truncation, truncation,
      Finset.sum_range_one, Finset.sum_range_one, hX.1, hY.1, SmallPairings.pairing_one_one]
    exact DiagramSpace.degreeProj_eq_self SetLike.GradedOne.one_mem
  have hcomm : coproduct ℚ (C ⊕ C') (JacobiSeries.pairing ℚ C C' S X Y) =
      JacobiSeries.recolour ℚ (Equiv.sumSumSumComm C C C' C')
        (JacobiSeries.pairing ℚ (C ⊕ C) (C' ⊕ C') (S ⊕ S)
          (JacobiSeries.recolour ℚ (Equiv.sumSumSumComm C S C S) (coproduct ℚ _ X))
          (JacobiSeries.recolour ℚ (Equiv.sumSumSumComm C' S C' S) (coproduct ℚ _ Y))) := by
    have hs' : JacobiSeries.recolour ℚ (Equiv.sumSumSumComm C S C S) (coproduct ℚ _ X) ∈
        substantial ℚ (Set.range Sum.inr) := by
      rw [hX.2, map_mul, recolour_recolour_apply, recolour_recolour_apply]
      refine mul_mem_substantial (recolour_mem_substantial _ ?_ hs)
        (recolour_mem_substantial _ ?_ hs) <;>
      · rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢
    refine GradedCompletion.ext fun n => ?_
    conv_lhs => rw [coproduct, GradedCompletion.component_map]
    rw [component_pairing_of_lt _ hs (Nat.lt_succ_self (4 * n)),
      DiagramSpace.coproduct_degreeProj, DiagramSpace.coproduct_pairing,
      DiagramSpace.degreeProj_recolour]
    conv_rhs => rw [JacobiSeries.recolour, GradedCompletion.component_map]
    rw [component_pairing_of_lt _ hs' (Nat.lt_succ_self (4 * n)), truncation_recolour,
      truncation_recolour, truncation_coproduct, truncation_coproduct]
  rw [hcomm, hX.2, hY.2]
  simp only [map_mul, recolour_recolour_apply]
  have el : ∀ {A : Type}, ⇑(Equiv.sumSumSumComm A S A S) ∘ Sum.inl = Sum.map Sum.inl Sum.inl :=
    funext fun z => by rcases z with z | z <;> rfl
  have er : ∀ {A : Type}, ⇑(Equiv.sumSumSumComm A S A S) ∘ Sum.inr = Sum.map Sum.inr Sum.inr :=
    funext fun z => by rcases z with z | z <;> rfl
  rw [el (A := C), er (A := C), el (A := C'), er (A := C'),
    pairing_mul _ _ _ _ Sum.inl_injective Sum.inr_injective
    (fun a b => Sum.inl_ne_inr) hs hs, map_mul, recolour_recolour_apply, recolour_recolour_apply]
  congr 2 <;>
    exact congrArg (fun u => JacobiSeries.recolour ℚ u)
      (funext fun z : C ⊕ C' => by rcases z with z | z <;> rfl)

end IsGroupLike

/-- An exponential of struts is group-like. -/
theorem isGroupLike_expStruts [Algebra ℚ k] [Fintype C] (A : Matrix C C k) :
    IsGroupLike (expStruts k A) := by
  refine ⟨GradedCompletion.component_zero_exp _, ?_⟩
  have h : DiagramSpace.coproduct k C (DiagramSpace.strutsOfMatrix k A) =
      DiagramSpace.recolour k Sum.inl (DiagramSpace.strutsOfMatrix k A) +
        DiagramSpace.recolour k Sum.inr (DiagramSpace.strutsOfMatrix k A) := by
    simp only [DiagramSpace.strutsOfMatrix, map_sum, map_smul, DiagramSpace.recolour_strut,
      ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    rw [← DiagramSpace.recolour_strut, ← DiagramSpace.recolour_strut]
    exact DiagramSpace.coproduct_of_connected _ _ SmallDiagram.connected_strut
  rw [expStruts, recolour_exp_ofHomogeneous, recolour_exp_ofHomogeneous,
    ← exp_ofHomogeneous_add _ _ ⟨_, DiagramSpace.coproduct_mem_degreePart 1 _
      (DiagramSpace.strutsOfMatrix_mem_degreePart A)⟩ h, coproduct, GradedCompletion.map_exp]
  refine congrArg _ (GradedCompletion.ext fun d => ?_)
  rw [GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs <;> simp

namespace IsGroupLike

variable {x : JacobiSeries ℚ C}

/-- **The logarithm of a group-like series is connected.** -/
theorem connectedPart_log (hx : IsGroupLike x) :
    connectedPart ℚ C (GradedCompletion.log x) = GradedCompletion.log x := by
  have hl := fun (u : C → C ⊕ C) => GradedCompletion.map_log (DiagramSpace.recolour ℚ u)
    (DiagramSpace.recolour_mem_degreePart u) x
  have hlog : coproduct ℚ C (GradedCompletion.log x) =
      JacobiSeries.recolour ℚ Sum.inl (GradedCompletion.log x) +
        JacobiSeries.recolour ℚ Sum.inr (GradedCompletion.log x) := by
    rw [coproduct, GradedCompletion.map_log, ← coproduct, hx.2, GradedCompletion.log_mul
      (hx.recolour _).1 (hx.recolour _).1 (Commute.all _ _)]
    exact congrArg₂ (· + ·) (hl Sum.inl).symm (hl Sum.inr).symm
  refine GradedCompletion.ext fun d => ?_
  rw [connectedPart, GradedCompletion.component_mapL]
  refine DiagramSpace.keep_connected_eq_self (GradedCompletion.component_mem d _) ?_
  have h := congrArg (GradedCompletion.component _ d) hlog
  simp only [coproduct, JacobiSeries.recolour, GradedCompletion.component_map, map_add] at h
  rw [h, map_add, DiagramSpace.recolour_recolour_apply, DiagramSpace.recolour_recolour_apply,
    Sum.elim_comp_inl, Sum.elim_comp_inr, DiagramSpace.recolour_id_apply, two_smul]

/-- The struts and the rest of a logarithm are those of the series. -/
theorem exp_part_log (hx : IsGroupLike x) :
    GradedCompletion.exp (sPart ℚ C (GradedCompletion.log x)) = sPart ℚ C x ∧
      GradedCompletion.exp (yPart ℚ C (GradedCompletion.log x)) = yPart ℚ C x := by
  constructor
  · have h : ∀ z, sPart ℚ C z = GradedCompletion.map (DiagramSpace.keepStrutsHom C)
        DiagramSpace.keepStrutsHom_mem_degreePart z :=
      fun z => (GradedCompletion.map_eq_mapL (DiagramSpace.keepStrutsHom C) _ z).symm
    rw [h, h, ← GradedCompletion.map_exp, GradedCompletion.exp_log hx.1]
  · have h : ∀ z, yPart ℚ C z = GradedCompletion.map (DiagramSpace.keepYHom C)
        DiagramSpace.keepYHom_mem_degreePart z :=
      fun z => (GradedCompletion.map_eq_mapL (DiagramSpace.keepYHom C) _ z).symm
    rw [h, h, ← GradedCompletion.map_exp, GradedCompletion.exp_log hx.1]

/-- **A group-like series is the product of its struts and its part without struts.** -/
theorem eq_sPart_mul_yPart (hx : IsGroupLike x) : x = sPart ℚ C x * yPart ℚ C x := by
  obtain ⟨hs, hy⟩ := hx.exp_part_log
  have h0 := GradedCompletion.component_zero_log x
  rw [← hs, ← hy, ← GradedCompletion.exp_add
    (by rw [sPart, GradedCompletion.component_mapL, h0, map_zero])
    (by rw [yPart, GradedCompletion.component_mapL, h0, map_zero]) (Commute.all _ _)]
  conv_lhs => rw [← GradedCompletion.exp_log hx.1]
  refine congrArg _ (GradedCompletion.ext fun d => ?_)
  have hc := congrArg (GradedCompletion.component _ d) hx.connectedPart_log
  rw [connectedPart, GradedCompletion.component_mapL] at hc
  rw [map_add, sPart, yPart, GradedCompletion.component_mapL, GradedCompletion.component_mapL,
    ← hc]
  exact DiagramSpace.keep_connected_eq_add _

/-- **The part without struts of a group-like series is the exponential of connected diagrams
with vertices.** -/
theorem exists_connected (hx : IsGroupLike x) : ∃ y : JacobiSeries ℚ C,
    connectedPart ℚ C y = y ∧ y ∈ iFilter ℚ C 1 ∧ yPart ℚ C x = GradedCompletion.exp y := by
  classical
  refine ⟨yPart ℚ C (GradedCompletion.log x), ?_, ?_, hx.exp_part_log.2.symm⟩
  · refine GradedCompletion.ext fun d => ?_
    have hc := congrArg (GradedCompletion.component _ d) hx.connectedPart_log
    rw [connectedPart, GradedCompletion.component_mapL] at hc
    simp only [connectedPart, yPart, GradedCompletion.component_mapL]
    conv_rhs => rw [← hc]
    refine LinearMap.congr_fun
      (f := (DiagramSpace.keep ℚ DiagramSpace.connected_stable).comp (DiagramSpace.keepY C))
      (g := (DiagramSpace.keepY C).comp (DiagramSpace.keep ℚ DiagramSpace.connected_stable))
      (DiagramSpace.hom_ext fun n L _ _ G col => ?_) _
    simp only [LinearMap.comp_apply, DiagramSpace.keep_of]
    split_ifs <;> simp_all [DiagramSpace.keep_of]
  · simp only [iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range, Nat.lt_one_iff]
    rintro m rfl
    refine GradedCompletion.ext fun d => ?_
    have hc := congrArg (GradedCompletion.component _ d) hx.connectedPart_log
    rw [connectedPart, GradedCompletion.component_mapL] at hc
    simp only [iDegreePart, yPart, GradedCompletion.component_mapL, map_zero]
    rw [← hc]
    refine LinearMap.congr_fun
      (f := (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable 0)).comp
        ((DiagramSpace.keepY C).comp (DiagramSpace.keep ℚ DiagramSpace.connected_stable)))
      (g := 0) (DiagramSpace.hom_ext fun n L _ _ G col => ?_) _
    simp only [LinearMap.comp_apply, DiagramSpace.keep_of, LinearMap.zero_apply]
    split_ifs with hc
    swap
    · simp
    rw [DiagramSpace.keep_of]
    split_ifs with hY
    swap
    · simp
    rw [DiagramSpace.keep_of, if_neg]
    rw [Nat.card_fin]
    rintro rfl
    obtain ⟨v | l⟩ := hc.1
    · exact v.elim0
    · exact ((DiagramSpace.isSubstantial_univ_iff G col).mp hY l).choose.1.elim0

end IsGroupLike

end JacobiSeries

end FiniteTypeFoundations

end
