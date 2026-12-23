/-
Tests for string operators along paths.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathViolation
import Canon.Lemmas.FurtherNotions.BoundaryStrings.TwinCurves
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.OpenStringValues
import Canon.Models.FurtherNotions.BoundaryStrings.Arcs
import Canon.FurtherNotions.BoundaryStrings.StringPath

/-!
# Tests for string operators along paths

The junctions from which the two ends of an open string hang show the string and the labels of the
edges on which it begins and ends.

Arcs of plaquette curves are paths, and the operators along them are those of the strings on the
surface: closed strings multiply by the fusion rules, and a string with the unit label acts
trivially. In the toric code an open string makes defects at the vertices at its two ends. A path
over two edges of the theta graph, with steps sideways or without, is evaluated in the semion
theory, where a string over an edge and one under it have opposite phases.
-/

namespace FurtherNotions.BoundaryStrings.StringPathTest

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 2000

open CombinatorialMapB CombinatorialMapB.ThetaSphere FusionTheory FusionTheory.WalkerWangTest
  LatticeConjectures LatticeConjectures.SignModel FurtherNotions.WalkerWang

universe u

section Path

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q} (C : StringPath K)

/-- A path comes from its source along the edge on which it starts. -/
theorem vert_start : Γ.vert (if C.start.2.1 then C.start.1 else Γ.flip C.start.1) = C.source := by
  rw [C.ends_mid.1, C.source_eq]
  rfl

/-- A path goes on along an edge or round a corner of the vertex at which it is. -/
theorem isChain_vert : (C.start :: (C.inner ++ [C.stop])).IsChain fun x y =>
    Γ.vert x.1 = Γ.vert (if y.2.1 then y.1 else Γ.flip y.1) :=
  C.isChain.imp fun x y h => by
    have hv : ∀ z : Γ.SidePoint K.mid K.corner, Γ.vert (if (joinPoint z).2.1 then (joinPoint z).1
        else Γ.flip (joinPoint z).1) = Γ.vert z.1 := by
      rintro ⟨d, _ | _, top, i⟩
      · exact congrArg Γ.vert (Γ.flip_flip d)
      · rfl
    obtain rfl | ⟨d, top, i, j, h, rfl⟩ := h
    · exact ((hv _).trans (K.chord_vert x)).symm
    · refine ((hv _).trans (K.chord_vert x)).symm.trans ?_
      rw [PlaquetteCurves.next] at h
      rw [h]

/-- The source of a closed path is the last vertex that it passes, and its target the first one. -/
theorem source_eq_of_closed (hC : C.stop = C.start) :
    C.source = Γ.vert ((C.start :: C.inner).getLast (List.cons_ne_nil _ _)).1 ∧
      C.target = Γ.vert C.start.1 := by
  have h := (List.isChain_append.1 (show ((C.start :: C.inner) ++ [C.stop]).IsChain _ from
    isChain_vert C)).2.2 _ (List.getLast?_eq_some_getLast (List.cons_ne_nil C.start C.inner)) _ rfl
  rw [hC] at h
  exact ⟨(h.trans (vert_start C)).symm, C.target_eq.trans (by rw [hC])⟩

/-- Round a corner a path changes the sheet, along an edge it does not. -/
theorem isChain_sheet : (C.start :: (C.inner ++ [C.stop])).IsChain fun x y =>
    y.2.2.1 = (x.2.2.1 ^^ y.2.1) :=
  C.isChain.imp fun x y h => by
    have hj : ∀ z : Γ.SidePoint K.mid K.corner,
        (joinPoint z).2.2.1 = (z.2.2.1 ^^ (joinPoint z).2.1) := by
      rintro ⟨d, _ | _, _ | _, i⟩ <;> rfl
    rw [← K.chord_sheet x]
    obtain rfl | ⟨d, top, i, j, h, rfl⟩ := h
    · exact hj _
    · have h' := hj (K.chord x)
      rw [PlaquetteCurves.next] at h
      rwa [h] at h'

/-- A path runs along no edge twice: there are as many edges along it as it meets middles of edges,
with those on which an open path starts and ends. -/
theorem natCard_edge (l : List (Γ.SidePoint K.mid K.corner))
    (hl : l = C.start :: C.inner ∨ C.stop ≠ C.start ∧ l = C.start :: (C.inner ++ [C.stop])) :
    Nat.card {e // ∃ x ∈ l, x.2.1 = false ∧ Γ.edge x.1 = e} =
      (l.filter fun x => x.2.1 = false).length := by
  classical
  have h : ((l.filter fun x => x.2.1 = false).map fun x => Γ.edge x.1).Nodup := by
    rw [List.Nodup, List.pairwise_map, List.pairwise_filter]
    refine List.Pairwise.imp (R := fun x y => x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 ≠ Γ.edge y.1) (fun h hx hy => h (by simpa using hx) (by simpa using hy)) ?_
    obtain rfl | ⟨hC, rfl⟩ := hl
    · exact C.once
    · rw [← List.cons_append, List.pairwise_append]
      exact ⟨C.once, List.pairwise_singleton _ _, fun x hx y hy hx0 _ =>
        List.mem_singleton.1 hy ▸ ((C.closed_or_open.resolve_left hC) x hx).1 hx0⟩
  rw [← List.length_map (fun x => Γ.edge x.1), ← List.toFinset_card_of_nodup h]
  exact Nat.subtype_card _ fun e => by simp [and_assoc]

/-- An open path passes neither its source nor its target. -/
theorem notMem_vertices [DecidableEq V] (hC : C.stop ≠ C.start) :
    C.source ∉ C.vertices ∧ C.target ∉ C.vertices := by
  have h := C.closed_or_open.resolve_left hC
  simp only [StringPath.vertices, List.mem_toFinset, List.mem_map, not_exists, not_and]
  exact ⟨fun x hx => (h x hx).2.1, fun x hx => (h x hx).2.2⟩

/-- A leg along which a path runs is at a vertex that it passes or at one of its ends. -/
theorem eq_or_mem_vertices [DecidableEq V] {d : D} (h : ∃ x ∈ C.stop :: C.start :: C.inner,
      x.2.1 = false ∧ Γ.edge x.1 = Γ.edge d) :
    d = Γ.flip C.start.1 ∨ d = C.stop.1 ∨ Γ.vert d ∈ C.vertices := by
  obtain ⟨x, hx, hx0, he⟩ := h
  have hmem : ∀ y ∈ C.start :: C.inner, Γ.vert y.1 ∈ C.vertices := fun y hy =>
    List.mem_toFinset.2 (List.mem_map_of_mem (f := fun x => Γ.vert x.1) hy)
  have hprev : x ∈ C.inner ++ [C.stop] → Γ.vert (Γ.flip x.1) ∈ C.vertices := by
    intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h := List.isChain_iff_getElem.1 (isChain_vert C) i (by simpa using hi)
    rw [List.getElem_cons_succ, hx0] at h
    have hi' : i < (C.start :: C.inner).length := by simpa using hi
    have := List.getElem_append_left (bs := [C.stop]) (h' := by rw [List.length_append]; omega) hi'
    exact (h.symm.trans (congrArg (fun y => Γ.vert y.1) this)) ▸ hmem _ (List.getElem_mem hi')
  rcases (Γ.edge_eq_iff _ _).1 he with rfl | rfl
  · rcases List.mem_cons.1 hx with rfl | hx
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (hmem x hx))]
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inr (Or.inr (hprev (by simp)))
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [Or.inl rfl, Or.inr (Or.inr (hprev (List.mem_append_left _ hx)))]

/-- The images under the operator of a path are admissible at the vertices that the path passes. -/
theorem op_single_apply_eq_zero {M : Type u} [Fintype M] [DecidableEq M] [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M) (B : T.Braiding)
    (b : {dir : E → D // Γ.IsBranching dir}) (s : M) {c c' : (x : E ⊕ V) → T.SiteBasis Γ x} {v : V}
    (hv : v ∈ C.vertices) (hc' : ¬ T.IsAdmissibleAt Γ b.1 c' v) :
    (C.op T B b s (EuclideanSpace.single c 1)).ofLp c' = 0 := by
  have h0 : ∀ ψ' ψ, (C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1)).ofLp c' = 0 := by
    intro ψ' ψ
    rw [StringPath.endOp, toEuclideanCLM_single]
    refine ite_eq_right_iff.2 fun _ => Finset.sum_eq_zero fun X' _ => Finset.sum_eq_zero fun X _ =>
      if_neg fun hX => hc' ?_
    rintro r rfl (hr | hr)
    · exact ⟨_, (hX ⟨_, hv⟩ r rfl hr).1⟩
    · obtain ⟨r', hr', -⟩ := b.2.existsUnique_isRoot K.trivalent (Γ.vert r)
      exact absurd hr'.2 (hr r' hr'.1)
  rw [StringPath.op]
  split_ifs <;> simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply, h0, Finset.sum_const_zero]

/-- **The junctions of an open string.** The operator with prescribed junctions is zero unless these
show the label `U` that the edge gets and the label `D` that it had if the string runs along the
branching there, and the other way round if it runs against the branching. -/
theorem labels_of_endOp_single_ne_zero {M : Type u} [Fintype M] [DecidableEq M] [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M) (B : T.Braiding)
    (b : {dir : E → D // Γ.IsBranching dir}) (s : M) (hC : C.stop ≠ C.start)
    {ψ' ψ : Σ x y, T.V s x y} {c c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : (C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1)).ofLp c' ≠ 0) :
    ∀ p ∈ [(C.start.1, ψ), (C.stop.1, ψ')], (p.2.1, p.2.2.1) =
      if b.1 (Γ.edge p.1) = p.1 then
        (T.dartLabel Γ c' (b.1 (Γ.edge p.1)), T.dartLabel Γ c (b.1 (Γ.edge p.1)))
      else (T.dartLabel Γ c (b.1 (Γ.edge p.1)), T.dartLabel Γ c' (b.1 (Γ.edge p.1))) := by
  obtain ⟨c₁, hc, -, -, ⟨-, h₁⟩, -, h₂⟩ :=
    StringPath.exists_of_layOp_apply_ne_zero (ψ' := ⟨s, ψ'⟩) (ψ := ⟨s, ψ⟩) hC h
  obtain rfl : c₁ = c := by_contra fun h => hc (by simp [h])
  have hl : ∀ (x : Γ.SidePoint K.mid K.corner) (j : Σ x y, T.V s x y), x.2.1 = false →
      T.innerLabel Γ b (x.1, K.sideOfEnd b x) ⟨s, j⟩ = T.dartLabel Γ c₁ (b.1 (Γ.edge x.1)) ∧
        T.outerLabel Γ b (x.1, K.sideOfEnd b x) ⟨s, j⟩ = T.dartLabel Γ c' (b.1 (Γ.edge x.1)) →
      (j.1, j.2.1) = if b.1 (Γ.edge x.1) = x.1 then
        (T.dartLabel Γ c' (b.1 (Γ.edge x.1)), T.dartLabel Γ c₁ (b.1 (Γ.edge x.1)))
      else (T.dartLabel Γ c₁ (b.1 (Γ.edge x.1)), T.dartLabel Γ c' (b.1 (Γ.edge x.1))) := by
    intro x j hx hj
    obtain ⟨-, l₂, l₃⟩ := StringPath.labels_junction (T := T) (b := b) hx ⟨s, j⟩
    rw [l₂, l₃] at hj
    rw [← hj.1, ← hj.2]
    by_cases hb : b.1 (Γ.edge x.1) = x.1 <;> simp [hb, FurtherTheorems.WalkerWang.runsAlong,
      junctionOld, junctionNew]
  simpa using ⟨hl _ ψ C.ends_mid.1 h₁, hl _ ψ' C.ends_mid.2 h₂⟩

end Path

section Arc

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P}

variable {M : Type u} [Fintype M] [DecidableEq M] [Fintype V] [Fintype E] [DecidableEq E]
  (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})
  (C : SurfaceString L)

/-- Along arcs of regular curves the operators are those of the strings on the surface. -/
theorem op_arc (s : M) : (arc C).op T B b s = C.op T B b s :=
  BoundaryStrings.op_arc T B b C s

/-- A string along a whole curve is laid as the plaquette operators lay theirs. -/
theorem op_arc_closed (hC : C.stop = C.curves.start none) (s : M) :
    (arc C).op T B b s = C.curves.loopOp T B b none s :=
  (op_arc T B b C s).trans (C.op_eq_loopOp T B b hC s)

/-- Closed strings multiply by the fusion rules. -/
theorem op_arc_mul (hC : C.stop = C.curves.start none) (s t : M) :
    (arc C).op T B b s * (arc C).op T B b t =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) • (arc C).op T B b u := by
  simp only [op_arc]
  exact C.op_mul_op T B b hC s t

open scoped Classical in
/-- The string with the unit label, open or closed, is the projection onto the configurations that
are admissible at the vertices it passes. -/
theorem op_arc_one : (arc C).op T B b T.one = Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun c : (x : E ⊕ V) → T.SiteBasis Γ x =>
      if ∀ v ∈ (arc C).vertices, T.IsAdmissibleAt Γ b.1 c v then (1 : ℂ) else 0) :=
  (op_arc T B b C T.one).trans (C.op_one T B b)

/-- **The toric code.** An open string with the label `s` multiplies the labels of the edges along
its path by `s`, those at its two ends included, and changes nothing else. -/
theorem exists_op_toric {D V E F P : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P}
    (C : SurfaceString L) (hC : (arc C).stop ≠ (arc C).start)
    (b : {dir : E → D // Γ.IsBranching dir}) (s : ℤˣ)
    {c : (x : E ⊕ V) → (signTheory false).SiteBasis Γ x}
    (hc : ∀ v ∈ (arc C).vertices, (signTheory false).IsAdmissibleAt Γ b.1 c v) :
    ∃ c' : (x : E ⊕ V) → (signTheory false).SiteBasis Γ x,
      (∀ d, (signTheory false).dartLabel Γ c' d =
        if ∃ x ∈ (arc C).stop :: (arc C).start :: (arc C).inner,
            x.2.1 = false ∧ Γ.edge x.1 = Γ.edge d then
          s * (signTheory false).dartLabel Γ c d else (signTheory false).dartLabel Γ c d) ∧
      (arc C).op (signTheory false) (signBraiding false) b s (EuclideanSpace.single c 1) =
        EuclideanSpace.single c' 1 := by
  obtain ⟨c', z, -, hz, h, h'⟩ := C.exists_op_single false hC b s hc
  exact ⟨c', h, by rw [op_arc, h', hz rfl, one_smul]⟩

/-- A configuration of the toric code is admissible at a vertex if the product of the labels of its
three legs is `1`. -/
theorem isAdmissibleAt_iff_prod {D V E F : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
    {Γ : CombinatorialMapB D V E F} (hΓ : Γ.IsTrivalent) (b : {dir : E → D // Γ.IsBranching dir})
    (c : (x : E ⊕ V) → (signTheory false).SiteBasis Γ x) (v : V) :
    (signTheory false).IsAdmissibleAt Γ b.1 c v ↔
      ∏ d with Γ.vert d = v, (signTheory false).dartLabel Γ c d = 1 := by
  obtain ⟨r, ⟨rfl, hr⟩, hr'⟩ := b.2.existsUnique_isRoot hΓ v
  have h3 := hΓ.rot_rot_rot r
  have hs : ({d | Γ.vert d = Γ.vert r} : Finset D) = {r, Γ.rot r, Γ.rot (Γ.rot r)} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h => hΓ.eq_or_eq_or_eq_of_vert_eq h, ?_⟩
    rintro (rfl | rfl | rfl) <;> simp only [Γ.vert_rot_apply]
  have h1 : Γ.rot r ≠ r := (hΓ r).2
  have h2 : Γ.rot (Γ.rot r) ≠ Γ.rot r := (hΓ (Γ.rot r)).2
  have h4 : Γ.rot (Γ.rot r) ≠ r := fun h => (hΓ (Γ.rot (Γ.rot r))).2 (h3.trans h.symm)
  rw [hs, Finset.prod_insert (by simp [h1.symm, h4.symm]), Finset.prod_pair h2.symm]
  have hn : c (Sum.inr (Γ.vert r)) = none := by
    rcases h : c (Sum.inr (Γ.vert r)) with _ | ⟨⟨x, y, z, i⟩, hx⟩
    · rfl
    · exact absurd hx (not_lt.2 (Fintype.card_le_one_iff_subsingleton.2
        ⟨fun i j => Subsingleton.elim (α := PLift _) i j⟩))
  have hadm : (signTheory false).IsAdmissibleAt Γ b.1 c (Γ.vert r) ↔
      ∃ x, (signTheory false).IsStateAt Γ b.1 c r x := by
    refine ⟨fun h => h r rfl (Or.inl hr), ?_⟩
    rintro h r' hv (h' | h')
    · rwa [hr' r' ⟨hv, h'⟩]
    · exact absurd hr (h' r rfl)
  have hsign : ∀ p q t : ℤˣ, (q * t = p ↔ p * (q * t) = 1) ∧ (t * q = p ↔ p * (q * t) = 1) := by
    decide
  have hstate : (∃ x, (signTheory false).IsStateAt Γ b.1 c r x) ↔
      ((signTheory false).stateLabels Γ b.1 c r).1 * ((signTheory false).stateLabels Γ b.1 c r).2.1
        = ((signTheory false).stateLabels Γ b.1 c r).2.2 := by
    constructor
    · rintro ⟨⟨x, y, z, ⟨h⟩⟩, hx, -⟩
      rw [← hx]
      exact h
    · intro h
      refine ⟨⟨_, _, _, ⟨h⟩⟩, rfl, ?_⟩
      rw [hn]
      exact Fintype.card_eq_one_iff.2 ⟨⟨h⟩, fun _ => Subsingleton.elim (α := PLift _) _ _⟩
  have hd : ∀ x : ℤˣ, (signTheory false).dual x = x := fun x => Int.units_inv_eq_self x
  rw [hadm, hstate, stateLabels]
  split_ifs
  · simp only [hd]
    exact (hsign _ _ _).1
  · simp only [hd]
    exact (hsign _ _ _).2

/-- **Vertex defects.** In the toric code an open string with the label `-1` takes a configuration
without vertex defects to one that has them at the two ends of the path and nowhere else. -/
theorem exists_op_toric_defects {D V E F P : Type} [Fintype D] [DecidableEq D] [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
    {L : PlaquetteCurves Γ P} (C : SurfaceString L) (hC : (arc C).stop ≠ (arc C).start)
    (hne : (arc C).source ≠ (arc C).target) (b : {dir : E → D // Γ.IsBranching dir})
    {c : (x : E ⊕ V) → (signTheory false).SiteBasis Γ x}
    (hc : ∀ v, (signTheory false).IsAdmissibleAt Γ b.1 c v) :
    ∃ c' : (x : E ⊕ V) → (signTheory false).SiteBasis Γ x,
      (∀ v, (signTheory false).IsAdmissibleAt Γ b.1 c' v ↔
        v ≠ (arc C).source ∧ v ≠ (arc C).target) ∧
      (arc C).op (signTheory false) (signBraiding false) b (-1) (EuclideanSpace.single c 1) =
        EuclideanSpace.single c' 1 := by
  obtain ⟨c', h, h'⟩ := exists_op_toric C hC b (-1) fun v _ => hc v
  obtain ⟨hs, ht⟩ := notMem_vertices (arc C) hC
  refine ⟨c', fun v => ?_, h'⟩
  have hflip : ∀ d₀, Γ.vert d₀ = v → (∀ d, Γ.vert d = v →
      ((∃ x ∈ (arc C).stop :: (arc C).start :: (arc C).inner,
        x.2.1 = false ∧ Γ.edge x.1 = Γ.edge d) ↔ d = d₀)) →
      ¬ (signTheory false).IsAdmissibleAt Γ b.1 c' v := by
    intro d₀ hd₀ hd
    have hp := (isAdmissibleAt_iff_prod L.trivalent b c v).1 (hc v)
    rw [isAdmissibleAt_iff_prod L.trivalent b c' v]
    have hm : d₀ ∈ ({d | Γ.vert d = v} : Finset D) := by simp [hd₀]
    rw [← Finset.mul_prod_erase _ _ hm] at hp ⊢
    rw [h, if_pos ((hd d₀ hd₀).2 rfl), Finset.prod_congr rfl fun d hd' => ?_, mul_assoc, hp]
    · decide
    · rw [Finset.mem_erase, Finset.mem_filter] at hd'
      rw [h, if_neg fun hx => hd'.1 ((hd d hd'.2.2).1 hx)]
  by_cases hv : v ∈ (arc C).vertices
  · refine iff_of_true ?_ ⟨fun h => hs (h ▸ hv), fun h => ht (h ▸ hv)⟩
    by_contra hadm
    have h0 := op_single_apply_eq_zero (arc C) (signTheory false) (signBraiding false) b (-1)
      (c := c) hv hadm
    rw [h'] at h0
    simp at h0
  · have hon := fun d => eq_or_mem_vertices (arc C) (d := d)
    by_cases hvs : v = (arc C).source
    · refine iff_of_false (hflip (Γ.flip (arc C).start.1) ?_ fun d hd => ?_) fun h => h.1 hvs
      · rw [hvs, (arc C).source_eq]
      · refine ⟨fun hx => ?_, ?_⟩
        · rcases hon d hx with h1 | rfl | h1
          · exact h1
          · exact absurd (hvs.symm.trans (hd.symm.trans (arc C).target_eq.symm)) hne
          · exact absurd (hd ▸ h1) hv
        · rintro rfl
          exact ⟨(arc C).start, by simp, (arc C).ends_mid.1, (Γ.edge_eq_iff _ _).2 (Or.inr rfl)⟩
    · by_cases hvt : v = (arc C).target
      · refine iff_of_false (hflip (arc C).stop.1 ?_ fun d hd => ?_) fun h => h.2 hvt
        · rw [hvt, (arc C).target_eq]
        · refine ⟨fun hx => ?_, ?_⟩
          · rcases hon d hx with rfl | h1 | h1
            · exact absurd (hd.symm.trans (arc C).source_eq.symm) hvs
            · exact h1
            · exact absurd (hd ▸ h1) hv
          · rintro rfl
            exact ⟨(arc C).stop, by simp, C.stop_mid, rfl⟩
      · refine iff_of_true ?_ ⟨hvs, hvt⟩
        have hp := (isAdmissibleAt_iff_prod L.trivalent b c v).1 (hc v)
        rw [isAdmissibleAt_iff_prod L.trivalent b c' v, ← hp]
        refine Finset.prod_congr rfl fun d hd => ?_
        rw [Finset.mem_filter] at hd
        rw [h, if_neg fun hx => ?_]
        rcases hon d hx with rfl | rfl | h1
        · exact hvs (hd.2.symm.trans (arc C).source_eq.symm)
        · exact hvt (hd.2.symm.trans (arc C).target_eq.symm)
        · exact hv (hd.2 ▸ h1)

end Arc

section Theta

/-- A path over the edges `1` and `0` of the theta graph, in the sheet `top`: the part at the vertex
`0`, which crosses the edge `2`, or all of the way round. On the edge `0` it steps sideways to the
parallel curve if `aside`, and back on the edge `1`. -/
def thetaPath (top closed aside : Bool) : StringPath (twinCurves top) where
  start := (twinCurves top).start 0
  inner := bif closed then [twinPass top aside] else []
  stop := bif closed then (twinCurves top).start 0 else twinPass top aside
  source := 1
  target := bif closed then 0 else 1
  ends_mid := by revert top closed aside; decide
  source_eq := by revert top; decide
  target_eq := by revert top closed aside; decide
  isChain := by revert top closed aside; decide +kernel
  once := by revert top closed aside; decide +kernel
  closed_or_open := by revert top closed aside; decide +kernel

/-- A path can leave its curve. -/
theorem exists_aside (top : Bool) : ∃ C : StringPath (twinCurves top),
    C.start = (twinCurves top).start 0 ∧ C.inner = [] ∧ C.stop = twinPass top true :=
  ⟨thetaPath top false true, rfl, rfl, rfl⟩

/-- The part passes the vertex `0`, and the way round passes both vertices. -/
theorem vertices_thetaPath (top closed aside : Bool) :
    (thetaPath top closed aside).vertices = bif closed then Finset.univ else {0} := by
  revert top closed aside
  decide

/-- The part runs along the edges `0` and `1`. -/
theorem edge_thetaPath (top aside : Bool) (e : Fin 3) : (∀ x ∈ (thetaPath top false aside).stop ::
      (thetaPath top false aside).start :: (thetaPath top false aside).inner,
        x.2.1 = false → thetaSphere.edge x.1 ≠ e) ↔ e = 2 := by
  revert top aside e
  decide

/-- At the vertex `0` the end of the string crosses the edge `2`. -/
theorem transferMatrix_thetaPath (w top aside : Bool) (s : ℤˣ) :
    (thetaPath top false aside).transferMatrix (signTheory w) (signBraiding w) thetaAlong s =
      ((thetaSteps top).map
        (stringStep thetaAlong w s (thetaPath top false aside).vertices)).reverse.prod :=
  congrArg (fun l : List (LoopStep (Fin 6)) => (l.map ((thetaPath top false aside).stepMatrix
    (signTheory w) (signBraiding w) thetaAlong s)).reverse.prod) (chordSteps_twinCurves top)

/-- **A semion string with prescribed junctions.** Only one pair of junctions fits: with the string
they carry the old and the new label of the edge on which they are. The string flips the labels of
the edges `0` and `1`. If the leg `2` has the label `-1`, then a string over it has the phase `i`
and one under it the phase `-i`. Steps sideways change nothing. -/
theorem endOp_thetaPath (top aside : Bool) (k₀ k₁ x' x : ℤˣ) :
    (thetaPath top false aside).endOp (signTheory true) (signBraiding true) thetaAlong (-1)
        (semionEnd x') (semionEnd x)
        (EuclideanSpace.single (signConfig true ![k₀, k₁, k₀ * k₁]) 1) =
      (if x' = -k₀ ∧ x = -k₁ then
        if k₀ * k₁ = 1 then 1 else bif top then Complex.I else -Complex.I else 0) •
        EuclideanSpace.single (signConfig true ![-k₀, -k₁, k₀ * k₁]) 1 := by
  refine PiLp.ext fun c' => ?_
  obtain ⟨l, rfl⟩ := exists_eq_signConfig true c'
  rw [StringPath.endOp, toEuclideanCLM_single, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  simp only [Matrix.of_apply, edge_thetaPath, forall_eq, signConfig_inj]
  rw [transferMatrix_thetaPath]
  by_cases hl : l 2 = k₀ * k₁
  · refine (if_pos ⟨hl, fun _ _ => rfl⟩).trans ((junctionSum_theta top k₀ k₁ hl x' x
      (vertices_thetaPath top false aside)).trans ?_)
    rw [ite_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and]
  · refine (if_neg fun h => hl h.1).trans ?_
    rw [if_neg fun h : l = _ => hl (h ▸ rfl), mul_zero]

/-- **The phases of the semions**, with all junctions at the two ends. -/
theorem op_thetaPath (top aside : Bool) (k₀ k₁ : ℤˣ) :
    (thetaPath top false aside).op (signTheory true) (signBraiding true) thetaAlong (-1)
        (EuclideanSpace.single (signConfig true ![k₀, k₁, k₀ * k₁]) 1) =
      (if k₀ * k₁ = 1 then 1 else bif top then Complex.I else -Complex.I) •
        EuclideanSpace.single (signConfig true ![-k₀, -k₁, k₀ * k₁]) 1 := by
  have hopen : (thetaPath top false aside).stop ≠ (thetaPath top false aside).start := by
    revert top aside
    decide
  have h0 : ∀ ψ' ψ, ψ' ≠ semionEnd (-k₀) ∨ ψ ≠ semionEnd (-k₁) →
      (thetaPath top false aside).endOp (signTheory true) (signBraiding true) thetaAlong (-1) ψ' ψ
        (EuclideanSpace.single (signConfig true ![k₀, k₁, k₀ * k₁]) 1) = 0 := by
    rintro ⟨x', _, ⟨rfl⟩⟩ ⟨x, _, ⟨rfl⟩⟩ h
    refine (endOp_thetaPath top aside k₀ k₁ x' x).trans ?_
    rw [if_neg, zero_smul]
    rintro ⟨rfl, rfl⟩
    exact h.elim (· rfl) (· rfl)
  rw [StringPath.op, if_neg hopen, sum_apply, Fintype.sum_eq_single (semionEnd (-k₀)),
    sum_apply, Fintype.sum_eq_single (semionEnd (-k₁))]
  · exact (endOp_thetaPath top aside k₀ k₁ (-k₀) (-k₁)).trans (by rw [if_pos ⟨rfl, rfl⟩])
  · exact fun ψ hψ => h0 _ _ (Or.inr hψ)
  · exact fun ψ' hψ' => (sum_apply _ _ _).trans
      (Finset.sum_eq_zero fun ψ _ => h0 _ _ (Or.inl hψ'))

end Theta

end FurtherNotions.BoundaryStrings.StringPathTest
