import Canon.FiniteTypeFoundations.SymplecticJacobi
import Canon.Algebra.Module.GradedModule.GradedCompletion
import Canon.FiniteTypeFoundations.JacobiCategory.Space
import Mathlib.LinearAlgebra.Multilinear.Basic
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Weight
import Canon.Jacobi.Union
import Canon.Lemmas.Jacobi.Connected
import Canon.Lemmas.Jacobi.StateSumValues

/-!
# Tests for symplectic Jacobi diagrams

The tripod changes sign when two colours are exchanged, vanishes when two colours agree, is
linear in each colour and is not zero, as the weight system of `so(3)` shows; the graph `H`
satisfies IHX in coloured form; a strut is zero; the internal degree splits the space into
independent parts; the empty diagram is in degree `0` and is not connected, two theta graphs side
by side are a non-zero element outside the connected part, and the connected diagrams with the
same relations inject into the whole space; a series may have infinitely many terms that are not
zero; with the colours of a basis it is the space of
diagrams with coloured legs without its struts.
-/

noncomputable section

namespace FiniteTypeFoundations.SymplecticJacobi.SpaceSanity

open Jacobi

/-- The colours used in the tests. -/
abbrev V3 : Type := Fin 3 → ℚ

/-- The coordinate forms. -/
def coord (i : Fin 3) : V3 →ₗ[ℚ] ℚ := LinearMap.proj i

/-- A basis vector. -/
def e (i : Fin 3) : V3 := Pi.single i 1

variable {H : Type} [AddCommGroup H] [Module ℚ H]

theorem colourProduct_basis {m : ℕ} (b a : Fin m → Fin 3) :
    colourProduct coord a (fun l => e (b l)) = if a = b then 1 else 0 := by
  classical
  rw [colourProduct]
  simp only [coord, e, LinearMap.proj_apply, Pi.single_apply, Finset.prod_ite_zero,
    Finset.prod_const_one, Finset.mem_univ, true_implies, funext_iff]

theorem so3Weight_basis {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (hD : D.LegsOnVertices)
    (b : Fin m → Fin 3) :
    so3Weight coord (Space.ofFin D fun l => e (b l)) = Diagram.stateSum (epsilon ℚ) D b := by
  rw [so3Weight_ofFin coord D hD]
  simp [colourProduct_basis]

/-- Exchanging two colours of the tripod changes its sign: AS together with the freedom to rename
the legs. -/
theorem tripod_swap (a b c : H) :
    Space.ofFin tripod ![b, a, c] = - Space.ofFin tripod ![a, b, c] := by
  have h := Space.ofFin_swap_slots tripod ![a, b, c] 0 (i := 0) (j := 1) (by decide)
  rw [← h, ← Space.ofFin_relabelLegs (tripod.conj _) ![a, b, c] (Equiv.swap 0 1)]
  congr 1
  · ext x
    rcases x with ⟨v, i⟩ | l
    · obtain rfl := Subsingleton.elim v 0
      fin_cases i <;> rfl
    · fin_cases l <;> rfl
  · funext l
    fin_cases l <;> rfl

/-- A tripod with two equal colours vanishes. -/
theorem tripod_same (a c : H) : Space.ofFin tripod ![a, a, c] = 0 :=
  (smul_eq_zero.mp (show (2 : ℚ) • Space.ofFin tripod ![a, a, c] = 0 by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (tripod_swap a a c))).resolve_left two_ne_zero

/-- The colours are read multilinearly. -/
theorem tripod_linear (r : ℚ) (a a' b c : H) :
    Space.ofFin tripod ![r • a + a', b, c] =
      r • Space.ofFin tripod ![a, b, c] + Space.ofFin tripod ![a', b, c] := by
  have h : ∀ x : H, ![x, b, c] = Function.update ![a, b, c] 0 x := fun x => by
    funext l
    fin_cases l <;> simp
  rw [h (r • a + a'), Space.ofFin_update_add, Space.ofFin_update_smul, ← h, ← h]

/-- The tripod with three independent colours is not zero. -/
theorem tripod_value : so3Weight coord (Space.ofFin tripod fun l => e (![0, 1, 2] l)) = 1 := by
  rw [so3Weight_basis _ tripod_legsOnVertices,
    Diagram.stateSum_eq_sum_comp (K := Fin 3) _ _ _
      (Sum.elim (fun p => p.2) id) (fun k => ⟨Sum.inr k, rfl⟩) (by decide)]
  rw [Finset.sum_eq_single ![0, 1, 2]]
  · simp [Diagram.vertexProd, epsilon, epsilonInt_zero_one_two]
  · intro k _ hk
    exact if_neg fun h => hk (funext h)
  · simp

theorem tripod_ne_zero : Space.ofFin tripod (fun l => e (![0, 1, 2] l)) ≠ 0 := by
  intro h
  have := tripod_value
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- The graph `H` satisfies IHX with its colours: `H(a,b,c,d) = H(a,c,b,d) + H(a,d,c,b)`. -/
theorem hGraph_ihx (a b c d : H) :
    Space.ofFin hGraph ![a, b, c, d] =
      Space.ofFin hGraph ![a, c, b, d] + Space.ofFin hGraph ![a, d, c, b] := by
  rw [Space.ofFin_ihx hGraph _ (v := 0) (w := 1) (by decide) (by decide)]
  congr 1
  · rw [← Space.ofFin_relabelLegs (hGraph.conj _) ![a, b, c, d] (Equiv.swap 1 2)]
    congr 1
    · ext x; revert x; decide
    · funext l; fin_cases l <;> rfl
  · rw [← Space.ofFin_relabelLegs (hGraph.conj _) ![a, b, c, d] (Equiv.swap 1 3)]
    congr 1
    · ext x; revert x; decide
    · funext l; fin_cases l <;> rfl

/-- A strut is not a diagram of the space. -/
theorem strut_eq_zero {m : ℕ} (D : Diagram (Fin 0) (Fin m)) (c : Fin m → H) (hm : 0 < m) :
    Space.ofFin D c = 0 :=
  Space.ofFin_eq_zero (fun h => (h ⟨0, hm⟩).choose.1.elim0) c

/-- Without struts the internal degree bounds the number of legs, so the total degree, half the
sum of the two, is at most twice the internal one and at least half of it: completing by either
degree gives the same series. -/
theorem legs_le_three_mul {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (hD : D.LegsOnVertices) :
    m ≤ 3 * n := by
  choose f hf using hD
  have hinj : Function.Injective f := fun l l' h => by
    have h' : D.pair (Sum.inr l) = D.pair (Sum.inr l') := by rw [hf, hf, h]
    exact Sum.inr_injective (D.pair.injective h')
  simpa [mul_comm] using Fintype.card_le_of_injective f hinj

/-- The tripod, of internal degree one, has as many legs as that allows. -/
theorem tripod_legs_eq : (3 : ℕ) = 3 * 1 ∧ tripod.LegsOnVertices :=
  ⟨rfl, tripod_legsOnVertices⟩

/-- The theta graph, without legs, is an element of internal degree two that is not zero. -/
theorem theta_value : so3Weight coord (Space.ofFin theta fun l => e (l.elim0)) = 6 := by
  rw [so3Weight_basis _ theta_legsOnVertices,
    Diagram.stateSum_eq_sum_comp (K := Fin 3) _ _ _
      (Sum.elim (fun p => p.2) Fin.elim0) (fun k => ⟨Sum.inl (0, k), rfl⟩) (by decide)]
  simp only [Diagram.vertexProd, epsilon, Fin.prod_univ_two, IsEmpty.forall_iff, if_true,
    Function.comp_apply, Sum.elim_inl]
  rw [show (6 : ℚ) = ((∑ x : Fin 3 → Fin 3,
      epsilonInt (x 0) (x 1) (x 2) * epsilonInt (x 0) (x 1) (x 2) : ℤ) : ℚ) by
    rw [show (∑ x : Fin 3 → Fin 3,
      epsilonInt (x 0) (x 1) (x 2) * epsilonInt (x 0) (x 1) (x 2)) = 6 by decide]
    norm_num]
  push_cast
  rfl

/-- The projection to internal degree `k`. -/
def degreeProj (k : ℕ) : Space H →ₗ[ℚ] Space H :=
  Space.lift (fun _ _ _ c => (Space.ofSpace c).comp
      (Jacobi.Space.lift (fun n D => if n = k then Jacobi.Space.of ℚ n D else 0)
        (fun n D f => by rw [Jacobi.Space.of_relabel])
        (fun n D v i j hij => by rw [Jacobi.Space.of_swap_slots _ _ _ hij]; split_ifs <;> simp)
        (fun n D v w hvw h => by
          split_ifs
          · exact Jacobi.Space.of_ihx n D hvw h
          · rw [add_zero])))
    (fun L L' _ _ _ _ e c x => by
      induction x using Jacobi.Space.induction_on with
      | h0 => simp
      | hof n D =>
        simp only [LinearMap.comp_apply, Jacobi.Space.relabelLegs_of, Jacobi.Space.lift_of]
        split_ifs <;> simp [← Space.ofSpace_relabelLegs]
      | hadd x y hx hy => simp only [map_add, hx, hy]
      | hsmul r x hx => simp only [map_smul, hx])
    (fun _ _ _ c l a b => by
      rw [← LinearMap.add_comp, Space.ofSpace_update_add])
    (fun _ _ _ c l r a => by
      rw [← LinearMap.smul_comp, Space.ofSpace_update_smul])
    (fun n m D c h => by
      simp only [LinearMap.comp_apply, Jacobi.Space.lift_of]
      split_ifs <;> simp [Space.ofFin_eq_zero h])

theorem degreeProj_ofFin (k : ℕ) {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) :
    degreeProj k (Space.ofFin D c) = if n = k then Space.ofFin D c else 0 := by
  rw [degreeProj, Space.lift_ofFin]
  simp only [LinearMap.comp_apply, Jacobi.Space.lift_of]
  split_ifs <;> simp

theorem degreeProj_of_mem (k j : ℕ) {x : Space H} (hx : x ∈ Space.degreePart H j) :
    degreeProj k x = if j = k then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, D, c, rfl⟩ := hx
    exact degreeProj_ofFin k D c
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
  | smul r x _ hx => rw [map_smul, hx]; split_ifs <;> simp

/-- The internal degree grades the space: the parts are independent. -/
theorem degreePart_independent : iSupIndep (Space.degreePart H) := by
  rw [iSupIndep_def]
  intro k
  rw [Submodule.disjoint_def]
  intro x hxk hx
  have h : degreeProj k x = 0 := by
    have hle : (⨆ j ≠ k, Space.degreePart H j) ≤ LinearMap.ker (degreeProj k) :=
      iSup₂_le fun j hj y hy => by
        rw [LinearMap.mem_ker, degreeProj_of_mem k j hy, if_neg hj]
    exact hle hx
  rw [degreeProj_of_mem k k hxk, if_pos rfl] at h
  exact h

/-- Every element is a sum of homogeneous ones. -/
theorem iSup_degreePart : ⨆ k, Space.degreePart H k = ⊤ :=
  eq_top_iff.mpr fun x _ => by
    induction x using Space.induction_on with
    | h0 => exact Submodule.zero_mem _
    | hof n m D c =>
      exact Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨_, _, _, rfl⟩)
    | hadd x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
    | hsmul r x hx => exact Submodule.smul_mem _ r (hx trivial)

theorem tripod_connected : tripod.Connected := by
  refine ⟨⟨Sum.inl 0⟩, ?_⟩
  have h : ∀ a, tripod.Linked a (Sum.inl 0) := by
    rintro (v | l)
    · exact Diagram.Linked.of_eq (by rw [Subsingleton.elim v 0])
    · exact (tripod.linked_pair (Sum.inr l))
  exact fun a b => (h a).trans (h b).symm

/-- The tripod is connected of internal degree one. -/
theorem tripod_mem (c : Fin 3 → H) : Space.ofFin tripod c ∈ Space.connectedPart H 1 :=
  Submodule.subset_span ⟨3, tripod, c, tripod_connected, rfl⟩

theorem connectedPart_le (k : ℕ) : Space.connectedPart H k ≤ Space.degreePart H k :=
  Submodule.span_mono fun _ ⟨m, D, c, _, h⟩ => ⟨m, D, c, h⟩

/-- There is no connected diagram without trivalent vertices. -/
theorem connectedPart_zero : Space.connectedPart H 0 = ⊥ := by
  rw [Space.connectedPart, Submodule.span_eq_bot]
  rintro x ⟨m, D, c, hD, rfl⟩
  rcases hD.1 with ⟨v | l⟩
  · exact v.elim0
  · exact strut_eq_zero D c l.pos

/-- The tripod, with its colours, lies in the part of the connected diagrams. -/
theorem tripod_mem_connected (c : Fin 3 → H) : Space.ofFin tripod c ∈ Space.connected H :=
  Submodule.mem_iSup_of_mem 1 (tripod_mem c)

theorem theta_connected : theta.Connected := by
  refine ⟨⟨Sum.inl 0⟩, ?_⟩
  have h : ∀ a, theta.Linked a (Sum.inl 0) := by
    rintro (v | l)
    · fin_cases v
      · exact Diagram.Linked.of_eq rfl
      · exact theta.linked_pair (Sum.inl (1, 0))
    · exact l.elim0
  exact fun a b => (h a).trans (h b).symm

/-- Connected diagrams with loops and without legs count: theta is in the connected part of
internal degree two, and it is not zero. -/
theorem theta_mem :
    Space.ofFin theta (fun l => e (l.elim0)) ∈ Space.connectedPart V3 2 ∧
      Space.ofFin theta (fun l => e (l.elim0)) ∈ Space.connected V3 ∧
      Space.ofFin theta (fun l => e (l.elim0)) ≠ 0 := by
  have hmem : Space.ofFin theta (fun l => e (l.elim0)) ∈ Space.connectedPart V3 2 :=
    Submodule.subset_span ⟨0, theta, _, theta_connected, rfl⟩
  refine ⟨hmem, Submodule.mem_iSup_of_mem 2 hmem, fun h => ?_⟩
  have h6 := theta_value
  rw [h, map_zero] at h6
  norm_num at h6

open Classical in
/-- The projection that keeps the connected diagrams and kills the others. It respects all the
relations, so a combination of connected diagrams is zero in the space only by the relations
among connected diagrams. -/
def connProj : Space H →ₗ[ℚ] Space H :=
  Space.lift (fun _ _ _ c => (Space.ofSpace c).comp
      (Jacobi.Space.lift (fun n D => if D.Connected then Jacobi.Space.of ℚ n D else 0)
        (fun n D f => by
          rw [Jacobi.Space.of_relabel]
          exact if_congr (Diagram.connected_relabel_iff f) rfl rfl)
        (fun n D v i j hij => by
          rw [Jacobi.Space.of_swap_slots _ _ _ hij,
            if_congr (Diagram.connected_conj_swap_slots_iff v i j) rfl rfl]
          split_ifs <;> simp)
        (fun n D v w hvw h => by
          rw [if_congr (Diagram.connected_conj_swap_ihx_iff h (by decide) (by decide)) rfl rfl,
            if_congr (Diagram.connected_conj_swap_ihx_iff h (by decide) (by decide)) rfl rfl]
          split_ifs
          · exact Jacobi.Space.of_ihx n D hvw h
          · rw [add_zero])))
    (fun L L' _ _ _ _ e c x => by
      induction x using Jacobi.Space.induction_on with
      | h0 => simp
      | hof n D =>
        simp only [LinearMap.comp_apply, Jacobi.Space.relabelLegs_of, Jacobi.Space.lift_of]
        have hiff : (D.relabelLegs e).Connected ↔ D.Connected :=
          ⟨fun h => by
            have h' := h.relabelLegs e.symm
            rwa [show (D.relabelLegs e).relabelLegs e.symm = D by
              ext z; rcases z with ⟨v, i⟩ | l <;> simp [Diagram.relabelLegs, Diagram.legEquiv]] at h',
           fun h => h.relabelLegs e⟩
        rw [if_congr hiff rfl rfl]
        split_ifs <;> simp [← Space.ofSpace_relabelLegs]
      | hadd x y hx hy => simp only [map_add, hx, hy]
      | hsmul r x hx => simp only [map_smul, hx])
    (fun _ _ _ c l a b => by
      rw [← LinearMap.add_comp, Space.ofSpace_update_add])
    (fun _ _ _ c l r a => by
      rw [← LinearMap.smul_comp, Space.ofSpace_update_smul])
    (fun n m D c h => by
      simp only [LinearMap.comp_apply, Jacobi.Space.lift_of]
      split_ifs <;> simp [Space.ofFin_eq_zero h])

open Classical in
theorem connProj_ofFin {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) :
    connProj (Space.ofFin D c) = if D.Connected then Space.ofFin D c else 0 := by
  rw [connProj, Space.lift_ofFin]
  simp only [LinearMap.comp_apply, Jacobi.Space.lift_of]
  split_ifs <;> simp

/-- The connected part is the image of a projection that fixes it and kills every disconnected
diagram. -/
theorem connProj_of_mem {x : Space H} (hx : x ∈ Space.connected H) : connProj x = x := by
  classical
  have hle : Space.connected H ≤ LinearMap.eqLocus connProj LinearMap.id :=
    iSup_le fun k => Submodule.span_le.mpr fun x ⟨m, D, c, hD, hx⟩ => by
      subst hx
      simp [connProj_ofFin, hD]
  exact hle hx

/-- The empty diagram has internal degree zero. -/
theorem empty_mem_degree_zero :
    Space.emptyDiagram (H := Fin 3 → ℚ) ∈
      Space.degreePart (Fin 3 → ℚ) 0 :=
  Submodule.subset_span ⟨0, _, _, rfl⟩

/-- The weight of the empty diagram is one, the empty product. -/
theorem empty_value : so3Weight coord (Space.emptyDiagram (H := Fin 3 → ℚ)) = 1 := by
  classical
  rw [Space.emptyDiagram, show (Fin.elim0 : Fin 0 → V3) = fun l => l.elim0 from
      funext fun l => l.elim0, so3Weight_ofFin coord _ fun l => l.elim0]
  simp [colourProduct, Diagram.stateSum, Diagram.vertexProd, Diagram.IsColoring]

/-- The empty diagram, the unit of the product, is not zero. -/
theorem empty_ne_zero : Space.emptyDiagram (H := Fin 3 → ℚ) ≠ 0 := fun h => by
  simpa [h] using empty_value

/-- The empty diagram is not connected. -/
theorem empty_notMem_connected :
    Space.emptyDiagram (H := Fin 3 → ℚ) ∉
      Space.connected (Fin 3 → ℚ) := by
  intro h
  have h' := connProj_of_mem h
  rw [Space.emptyDiagram, connProj_ofFin,
    if_neg fun hc => hc.1.elim fun a => a.elim Fin.elim0 Fin.elim0] at h'
  exact empty_ne_zero h'.symm

/-- The completion by internal degree is the graded completion of the space for this degree. -/
theorem series_eq_gradedCompletion :
    Series H = DirectSum.GradedCompletion (Space.degreePart H) :=
  rfl

/-- A series may start in internal degree zero, as the empty diagram does. -/
theorem series_empty : ∃ f : Series (Fin 3 → ℚ), f.component 0 ≠ 0 := by
  refine ⟨Pi.single 0 ⟨_, empty_mem_degree_zero⟩, ?_⟩
  rw [Series.component, Pi.single_eq_same]
  exact empty_ne_zero

/-- Each term of a series is homogeneous of its own internal degree. -/
theorem series_component_mem :
    ∀ (f : Series (Fin 3 → ℚ)) (k : ℕ), f.component k ∈ Space.degreePart (Fin 3 → ℚ) k :=
  fun f k => (f k).2

/-- A series is determined by its terms in the internal degrees. -/
theorem series_extensional (f g : Series H) (h : ∀ k, f.component k = g.component k) : f = g :=
  funext fun k => Subtype.ext (h k)

/-- There is a series with any given homogeneous terms. -/
theorem series_exists (x : ℕ → Space H) (hx : ∀ k, x k ∈ Space.degreePart H k) :
    ∃! f : Series H, ∀ k, f.component k = x k :=
  ⟨fun k => ⟨x k, hx k⟩, fun _ => rfl, fun g hg => series_extensional g _ hg⟩

/-- In each even internal degree there is a diagram without legs that is not zero. -/
theorem exists_ne_zero_even (k : ℕ) :
    ∃ x ∈ Space.degreePart V3 (2 * k), x ≠ 0 := by
  suffices h : ∃ D : Diagram (Fin (2 * k)) (Fin 0),
      Diagram.stateSum (epsilon ℚ) D Fin.elim0 ≠ 0 by
    obtain ⟨D, hD⟩ := h
    refine ⟨Space.ofFin D fun l => e (l.elim0), Submodule.subset_span ⟨0, D, _, rfl⟩,
      fun h => hD ?_⟩
    have h' := congrArg (so3Weight coord) h
    rw [so3Weight_ofFin coord D fun l => l.elim0, map_zero, Fintype.sum_unique] at h'
    simp only [colourProduct, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at h'
    convert h' using 2
  induction k with
  | zero =>
    exact ⟨Diagram.nil (Fin 0) (Fin 0), by
      simp [Diagram.stateSum, Diagram.vertexProd, Diagram.IsColoring]⟩
  | succ k ih =>
    obtain ⟨D, hD⟩ := ih
    refine ⟨((D.sum theta).relabel (finSumFinEquiv : Fin (2 * k) ⊕ Fin 2 ≃ Fin (2 * (k + 1))))
      |>.relabelLegs (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0), ?_⟩
    rw [Diagram.stateSum_relabelLegs, Diagram.stateSum_relabel,
      show ((Fin.elim0 : Fin 0 → Fin 3) ∘ (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0)) =
        Sum.elim Fin.elim0 Fin.elim0 by funext l; rcases l with l | l <;> exact l.elim0,
      Diagram.stateSum_sum]
    refine mul_ne_zero hD fun h => ?_
    have h6 := theta_value
    rw [so3Weight_ofFin coord theta theta_legsOnVertices,
      Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Fin 3), h, mul_zero] at h6
    norm_num at h6

/-- The completion holds infinite sums: a series may be non-zero in every even degree. -/
theorem series_infinite : ∃ f : Series V3, ∀ k, f.component (2 * k) ≠ 0 := by
  classical
  choose x hx hx0 using exists_ne_zero_even
  refine ⟨fun j => if h : ∃ k, 2 * k = j then h.choose_spec ▸ ⟨x h.choose, hx h.choose⟩ else 0,
    fun k => ?_⟩
  have h : ∃ i, 2 * i = 2 * k := ⟨k, rfl⟩
  simp only [Series.component, dif_pos h]
  have hk : h.choose = k := by have := h.choose_spec; omega
  generalize h.choose_spec = hs
  revert hs
  rw [hk]
  intro hs
  exact hx0 k

/-- A series is not a finite combination: it may have a non-zero term in every degree in which
the space is not zero; here the tripod in degree one beside the theta graph in degree two. -/
theorem series_terms : ∃ f : Series V3, (f 1 : Space V3) ≠ 0 ∧ (f 2 : Space V3) ≠ 0 := by
  classical
  refine ⟨fun k =>
    if h : k = 1 then h ▸ ⟨_, connectedPart_le 1 (tripod_mem fun l => e (![0, 1, 2] l))⟩
    else if h' : k = 2 then h' ▸ ⟨Space.ofFin theta (fun l => e (l.elim0)),
      Submodule.subset_span ⟨0, _, _, rfl⟩⟩
    else 0, ?_, ?_⟩
  · simpa using tripod_ne_zero
  · intro h
    have := theta_value
    simp only [show (2 : ℕ) ≠ 1 by decide, dif_neg, dif_pos, not_false_eq_true] at h
    rw [h, map_zero] at this
    norm_num at this

/-- Two theta graphs side by side. -/
def twoTheta : Diagram (Fin 4) (Fin 0) where
  pair := Function.Involutive.toPerm
    (Sum.elim (fun p => Sum.inl (![1, 0, 3, 2] p.1, p.2)) Fin.elim0)
    (by unfold Function.Involutive; decide)
  pair_pair := by decide
  pair_ne := by decide

theorem twoTheta_legsOnVertices : twoTheta.LegsOnVertices := fun l => l.elim0

/-- Two theta graphs side by side are not connected. -/
theorem twoTheta_not_connected : ¬ twoTheta.Connected := by
  intro h
  have hside : ∀ a b, twoTheta.Linked a b →
      (a = Sum.inl 0 ∨ a = Sum.inl 1) → (b = Sum.inl 0 ∨ b = Sum.inl 1) := by
    intro a b hab
    induction hab with
    | refl => exact id
    | tail _ hbc ih =>
      intro ha
      obtain ⟨x, hx, hy⟩ := hbc
      subst hx hy
      have key : ∀ x : HalfEdge (Fin 4) (Fin 0),
          (Diagram.vertexOf x = Sum.inl 0 ∨ Diagram.vertexOf x = Sum.inl 1) →
          (Diagram.vertexOf (twoTheta.pair x) = Sum.inl 0 ∨
            Diagram.vertexOf (twoTheta.pair x) = Sum.inl 1) := by decide
      exact key x (ih ha)
  simpa using hside _ _ (h.2 (Sum.inl 0) (Sum.inl 2)) (Or.inl rfl)

theorem twoTheta_value :
    so3Weight coord (Space.ofFin twoTheta fun l => e (l.elim0)) = 36 := by
  rw [so3Weight_basis _ twoTheta_legsOnVertices,
    Diagram.stateSum_eq_sum_comp (K := Fin 2 × Fin 3) _ _ _
      (Sum.elim (fun p => (![0, 0, 1, 1] p.1, p.2)) Fin.elim0) (by decide) (by decide)]
  simp only [Diagram.vertexProd, epsilon, Fin.prod_univ_four, IsEmpty.forall_iff, if_true,
    Function.comp_apply, Sum.elim_inl]
  rw [show (36 : ℚ) = ((∑ x : Fin 2 × Fin 3 → Fin 3,
      epsilonInt (x (0, 0)) (x (0, 1)) (x (0, 2)) * epsilonInt (x (0, 0)) (x (0, 1)) (x (0, 2)) *
      epsilonInt (x (1, 0)) (x (1, 1)) (x (1, 2)) * epsilonInt (x (1, 0)) (x (1, 1)) (x (1, 2))
        : ℤ) : ℚ) by
    rw [show (∑ x : Fin 2 × Fin 3 → Fin 3,
      epsilonInt (x (0, 0)) (x (0, 1)) (x (0, 2)) * epsilonInt (x (0, 0)) (x (0, 1)) (x (0, 2)) *
      epsilonInt (x (1, 0)) (x (1, 1)) (x (1, 2)) * epsilonInt (x (1, 0)) (x (1, 1)) (x (1, 2))) = 36 by decide +kernel]
    norm_num]
  push_cast
  rfl

/-- **A disjoint union is not in the connected part**: two theta graphs are a non-zero element of
internal degree four outside it. -/
theorem twoTheta_notMem_connected :
    Space.ofFin twoTheta (fun l => e (l.elim0)) ∉ Space.connected V3 := by
  intro h
  have h' := connProj_of_mem h
  rw [connProj_ofFin, if_neg twoTheta_not_connected] at h'
  have := twoTheta_value
  rw [← h', map_zero] at this
  norm_num at this

/-- So it is not in the connected part of degree four. -/
theorem twoTheta_notMem_connectedPart :
    Space.ofFin twoTheta (fun l => e (l.elim0)) ∉ Space.connectedPart V3 4 := fun h =>
  twoTheta_notMem_connected (le_iSup (Space.connectedPart V3) 4 h)

/-- A diagram with coloured legs, read with the colours sent to the standard basis. -/
def ofBasisColours {m : ℕ} : DiagramSpace ℚ (Fin m) →ₗ[ℚ] Space (Fin m → ℚ) :=
  DiagramSpace.lift (fun _ _ _ col => Space.ofSpace fun l => (Pi.single (col l) 1 : Fin m → ℚ))
    fun _ _ _ _ _ _ e col x => Space.ofSpace_relabelLegs _ e x

/-- The colours written out in the standard basis. -/
def toBasisColours {m : ℕ} : Space (Fin m → ℚ) →ₗ[ℚ] DiagramSpace ℚ (Fin m) :=
  Space.lift (fun L _ _ c => ∑ col : L → Fin m,
      (∏ l, c l (col l)) • (DiagramSpace.ofSpace ℚ col).comp strutFree)
    (fun _ _ _ _ _ _ e c x => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        strutFree_relabelLegs, DiagramSpace.ofSpace_relabelLegs]
      refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl _)) _ _ fun col => ?_
      congr 1
      exact Fintype.prod_equiv e.symm _ _ fun i => by simp)
    (fun L _ _ c l a b => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [← add_smul]
      congr 1
      have h : ∀ x, ∏ i, Function.update c l x i (col i) =
          x (col l) * ∏ i ∈ Finset.univ.erase l, c i (col i) := fun x => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [h, h, h, Pi.add_apply, add_mul])
    (fun L _ _ c l r a => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [smul_smul]
      congr 1
      have h : ∀ x, ∏ i, Function.update c l x i (col i) =
          x (col l) * ∏ i ∈ Finset.univ.erase l, c i (col i) := fun x => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [h, h, Pi.smul_apply, smul_eq_mul, mul_assoc])
    (fun n m D c h => by simp [h])

/-- With the colours of a basis, `A(H)` is the space of diagrams with coloured legs without its
struts: writing out the colours is inverse to reading them in the basis. -/
theorem ofBasisColours_toBasisColours {m : ℕ} (x : Space (Fin m → ℚ)) :
    ofBasisColours (toBasisColours x) = x := by
  suffices h : ofBasisColours.comp toBasisColours = LinearMap.id (M := Space (Fin m → ℚ)) from
    LinearMap.congr_fun h x
  refine Space.hom_ext fun n j D c => ?_
  rw [LinearMap.comp_apply, toBasisColours, Space.lift_ofFin, LinearMap.id_apply]
  by_cases hD : D.LegsOnVertices
  swap
  · simp [hD, Space.ofFin_eq_zero hD]
  let f : MultilinearMap ℚ (fun _ : Fin j => Fin m → ℚ) (Space (Fin m → ℚ)) :=
    { toFun := Space.ofFin D
      map_update_add' := fun c l a b => by
        convert Space.ofFin_update_add D c l a b
      map_update_smul' := fun c l r a => by
        convert Space.ofFin_update_smul D c l r a }
  have hc : c = fun l => ∑ i, c l i • (Pi.single i 1 : Fin m → ℚ) := funext fun l => by
    ext i; simp [Pi.single_apply]
  conv_rhs => rw [hc]; change f fun l => ∑ i, c l i • (Pi.single i 1 : Fin m → ℚ)
  rw [MultilinearMap.map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [MultilinearMap.map_smul_univ, LinearMap.smul_apply, map_smul, LinearMap.comp_apply, strutFree_of, if_pos hD,
    DiagramSpace.ofSpace_of, ofBasisColours, DiagramSpace.lift_of, Diagram.cls_fin,
    Space.ofSpace_of]
  rfl

/-- The other way round it only leaves out the diagrams with a strut component. -/
theorem toBasisColours_ofBasisColours {m n j : ℕ} (G : Diagram (Fin n) (Fin j))
    (col : Fin j → Fin m) :
    toBasisColours (ofBasisColours (DiagramSpace.of ℚ G col)) =
      DiagramSpace.ofSpace ℚ col (strutFree (G.cls ℚ)) := by
  rw [ofBasisColours, DiagramSpace.lift_of, Diagram.cls_fin, Space.ofSpace_of, toBasisColours,
    Space.lift_ofFin, LinearMap.sum_apply, Finset.sum_eq_single col]
  · simp
  · intro col' _ hne
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl]), zero_smul,
      LinearMap.zero_apply]
  · simp

end FiniteTypeFoundations.SymplecticJacobi.SpaceSanity

end
