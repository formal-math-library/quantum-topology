/-
The strata of complexes modelled on defect data are closed downwards.
-/
import Canon.DefectTQFT.Bord.Bordism
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.Bord.Invariants

/-!
# The frontier condition

A stratified complex satisfies the frontier condition on labels when the stratum of a face of a
simplex is that of the simplex or has a smaller index, so that the closure of a stratum adds only
strata of smaller dimension.  Complexes modelled on defect data satisfy it, and so do decorated
bordisms.

## Main results

* `DefectTQFT.StratifiedComplex.frontier_of_isModelledAt`: complexes modelled at every vertex.
* `DefectTQFT.DefectBordism.frontier`: decorated bordisms.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- A face of a simplex lies in the same stratum or in one of smaller index. -/
def Frontier (P : StratifiedComplex L c) : Prop :=
  ∀ ⦃s t : Finset ℕ⦄ ⦃x y : Σ i, L i⦄, P.label s = some x → t ⊆ s → P.label t = some y →
    y = x ∨ y.1 < x.1

/-- The frontier condition is invariant under isomorphism. -/
theorem Frontier.of_iso (hQ : Q.Frontier) (e : Iso P Q) : P.Frontier := by
  intro s t x y hs hts ht
  have hsP : s ∈ P.faces := by rw [mem_faces, hs]; rfl
  obtain ⟨a, ha⟩ := exists_support_eq (P := P) (s := t) (by rw [mem_faces, ht]; rfl)
  obtain ⟨b, hb⟩ := exists_support_eq hsP
  let U : Set Q.Space := ⋂ v ∈ Q.support (e.toHomeomorph a).1, {z | z.1 v ≠ 0}
  have hU : IsOpen U := isOpen_biInter_finset fun v _ =>
    isOpen_ne_fun ((continuous_apply v).comp continuous_subtype_val) continuous_const
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (hU.preimage e.toHomeomorph.continuous)
  have haO : a.1 ∈ O := (Set.ext_iff.1 hOU a).2 (Set.mem_iInter₂.2 fun v hv => (mem_filter.1 hv).2)
  have hγ : Continuous fun τ : ℝ => (1 - τ) • a.1 + τ • b.1 := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hγ) 0 (by simpa using haO)
  set τ := min (ε / 2) (1 / 2) with hτ
  have h0 : 0 < τ := lt_min (by linarith) (by norm_num)
  have h1 : τ ≤ 1 / 2 := min_le_right _ _
  have hsupp : ∀ (z : P.Space) v, v ∉ s → P.support z.1 ⊆ s → z.1 v = 0 := fun z v hv hz =>
    eq_zero_of_support_subset z hz hv
  have hcs : ∀ v, v ∉ s → ((1 - τ) • a.1 + τ • b.1) v = 0 := fun v hv => by
    simp [hsupp a v hv (ha ▸ hts), hsupp b v hv hb.le]
  have hm : (1 - τ) • a.1 + τ • b.1 ∈ P.points :=
    mem_points_of_mem_faces hsP (fun v => by
        have := a.2.1 v
        have := b.2.1 v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith) hcs (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum,
        sum_eq_one P a (subset_vertexFinset hsP) (ha ▸ hts),
        sum_eq_one P b (subset_vertexFinset hsP) hb.le]
      ring)
  have hsuppm : P.support ((1 - τ) • a.1 + τ • b.1) = s := by
    ext v
    simp only [support, mem_filter]
    refine ⟨fun hv => by_contra fun h => hv.2 (hcs v h),
      fun hv => ⟨subset_vertexFinset hsP hv, ?_⟩⟩
    have hbv : 0 < b.1 v := lt_of_le_of_ne (b.2.1 v) fun h => by
      rw [← hb] at hv
      exact (mem_filter.1 hv).2 h.symm
    have := a.2.1 v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hmU : (⟨_, hm⟩ : P.Space) ∈ e.toHomeomorph ⁻¹' U := (Set.ext_iff.1 hOU _).1 (hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos h0]
    linarith [min_le_left (ε / 2) (1 / 2)]))
  have hl := e.labelAt_eq a
  have hl' := e.labelAt_eq ⟨_, hm⟩
  rw [labelAt, labelAt, ha, ht] at hl
  rw [labelAt, labelAt, hsuppm, hs] at hl'
  exact hQ hl' (fun v hv => mem_filter.2
    ⟨(mem_filter.1 hv).1, Set.mem_iInter₂.1 hmU v hv⟩) hl

/-- A join satisfies the frontier condition when its transverse sphere does. -/
theorem Frontier.joinSphere {x : Σ i, L i} (o : ℤˣ) {S : StratifiedComplex L (x.1 + 1)}
    (hS : S.Frontier) : (StratifiedComplex.joinSphere c x o S).Frontier := by
  intro u w y z hu hwu hw
  have hO : oddPart w ⊆ oddPart u := image_subset_image (filter_subset_filter _ hwu)
  change joinLabel c x S u = some y at hu
  change joinLabel c x S w = some z at hw
  simp only [joinLabel] at hu hw
  split_ifs at hu hw with h1 h2 h3 h4 h5
  all_goals first
    | exact Or.inl ((Option.some_inj.1 hw).symm.trans (Option.some_inj.1 hu))
    | exact hS hu hO hw
    | skip
  · exact absurd (subset_empty.1 (h2 ▸ hO)) ‹¬oddPart w = ∅›
  · have h := S.card_le hu
    have : 0 < (oddPart u).card := card_pos.2 (nonempty_iff_ne_empty.2 h2)
    obtain rfl := Option.some_inj.1 hw
    right
    change (x.1 : ℕ) < y.1
    omega

/-- A label in a join is that of the stratum or has a larger index. -/
theorem index_lt_of_label_joinSphere {x : Σ i, L i} {o : ℤˣ} {S : StratifiedComplex L (x.1 + 1)}
    {u : Finset ℕ} {y : Σ i, L i} (hu : (StratifiedComplex.joinSphere c x o S).label u = some y) :
    x = y ∨ x.1 < y.1 := by
  change joinLabel c x S u = some y at hu
  simp only [joinLabel] at hu
  split_ifs at hu with h1 h2
  · exact Or.inl (Option.some_inj.1 hu)
  · have h := S.card_le hu
    have : 0 < (oddPart u).card := card_pos.2 (nonempty_iff_ne_empty.2 h2)
    right
    change (x.1 : ℕ) < y.1
    omega

/-- A cone at an end satisfies the frontier condition when the end does. -/
theorem Frontier.endCone {M : StratifiedComplex L (c + 1)} (hM : M.Frontier) (v : ℕ) (κ : ℤˣ) :
    (M.endCone v κ).Frontier := by
  intro u w y z hu hwu hw
  change (if _ then none else _) = some y at hu
  change (if _ then none else _) = some z at hw
  split_ifs at hu hw
  exact hM hu (insert_subset_insert v (image_subset_image (erase_subset_erase 0 hwu))) hw

/-- A vertex and its link: the frontier condition on the simplices at the vertex. -/
theorem frontier_at {v : ℕ} {x : Σ i, L i} (hv : P.label {v} = some x) {K : StratifiedComplex L _}
    (e : Iso (P.link v) K) (hK : K.Frontier)
    (hx : ∀ u y, K.label u = some y → x = y ∨ x.1 < y.1) {s t : Finset ℕ} {y z : Σ i, L i}
    (hs : P.label s = some y) (hts : t ⊆ s) (ht : P.label t = some z) (hvt : v ∈ t) :
    z = y ∨ z.1 < y.1 := by
  have key : ∀ {r : Finset ℕ} {w : Σ i, L i}, P.label r = some w → v ∈ r → r ≠ {v} →
      (P.link v).label (r.erase v) = some w := fun {r w} hr hvr hne => by
    have hne' : r.erase v ≠ ∅ := fun h =>
      hne ((erase_eq_empty_iff _ _).1 h |>.resolve_left (ne_empty_of_mem hvr))
    change (if v ∈ r.erase v ∨ r.erase v = ∅ then none else P.label (insert v (r.erase v))) = _
    rw [if_neg (not_or.2 ⟨notMem_erase v r, hne'⟩), insert_erase hvr, hr]
  by_cases hsv : s = {v}
  · subst hsv
    rw [(subset_singleton_iff.1 hts).resolve_left (ne_empty_of_mem hvt), hs] at ht
    exact Or.inl (Option.some_inj.1 ht).symm
  by_cases htv : t = {v}
  · subst htv
    obtain rfl : x = z := Option.some_inj.1 (hv.symm.trans ht)
    obtain ⟨u, hu⟩ := e.exists_label_eq (key hs (hts hvt) hsv)
    exact hx u y hu
  exact hK.of_iso e (key hs (hts hvt) hsv) (erase_subset_erase v hts) (key ht hvt htv)

/-- A complex modelled on adjacency maps at every vertex, the spheres of which are decorated
spheres of those maps, satisfies the frontier condition. -/
theorem frontier_of_isModelledAt {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    (hadj : ∀ (i : Fin n) (y : L i.castSucc) (ε : ℤˣ),
      ∃ S : StratifiedComplex L (i + 1), Class.mk S = adj i y ε ∧ IsDefectSphere adj (i := i) S) :
    ∀ {c : ℕ} (P : StratifiedComplex L c),
      (∀ v ∈ P.vertices, IsModelledAt adj P v) → P.Frontier := by
  intro c
  induction hk : n + 1 - c using Nat.strong_induction_on generalizing c with
  | _ k ih =>
    intro P hP s t y z hs hts ht
    obtain ⟨v, hvt⟩ := nonempty_of_mem_faces (s := t) (P := P) (by rw [mem_faces, ht]; rfl)
    obtain ⟨x, o, hx, hc, ⟨-, -, ⟨e⟩⟩ | ⟨i, w, ε, S, hxw, hS, -, -, -, ⟨e⟩⟩⟩ :=
      hP v (mem_vertices_of_mem (s := t) (by rw [mem_faces, ht]; rfl) hvt)
    · refine frontier_at hx e (Frontier.joinSphere o ?_) (fun u y hu =>
        index_lt_of_label_joinSphere hu) hs hts ht hvt
      intro u u' a b hu
      exact nomatch hu
    · subst hxw
      obtain ⟨S', hS', hmod, -⟩ := hadj i w ε
      obtain ⟨f⟩ := class_mk_eq_mk_iff.1 (hS.trans hS'.symm)
      have hlt : n + 1 - ((i : ℕ) + 1) < k := by
        have := i.isLt
        simp only [Fin.val_castSucc] at hc
        omega
      exact frontier_at hx e ((((ih _ hlt rfl) S' hmod).of_iso f).joinSphere (x := ⟨_, w⟩) o)
        (fun u y hu => index_lt_of_label_joinSphere (x := ⟨_, w⟩) hu) hs hts ht hvt

end StratifiedComplex

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n}

/-- Decorated closed manifolds satisfy the frontier condition. -/
theorem DefectObj.frontier (M : DefectObj D) : M.complex.Frontier :=
  frontier_of_isModelledAt D.exists_isDefectSphere M.complex M.isModelled

/-- Decorated bordisms satisfy the frontier condition. -/
theorem DefectBordism.frontier {M N : DefectObj D} (W : DefectBordism M N) :
    W.complex.Frontier := by
  intro s t y z hs hts ht
  have hts' : t ∈ W.complex.faces := by rw [mem_faces, ht]; rfl
  obtain ⟨v, hvt⟩ := nonempty_of_mem_faces hts'
  have hend : ∀ (E : DefectObj D) (φ : ℕ → ℕ) (κ : ℤˣ),
      (∀ r ∈ E.complex.faces, W.complex.label (r.image φ) = E.complex.label r) →
      (∀ a ∈ E.complex.vertices, EquivalentRel (E.complex.link a).faces
        (W.complex.link (φ a), φ) (E.complex.endCone a κ, (· + 1))) →
      v ∈ φ '' E.complex.vertices → z = y ∨ z.1 < y.1 := by
    rintro E φ κ hlab hcone ⟨a, ha, rfl⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (show (E.complex.label {a}).isSome from ha)
    obtain ⟨e, -⟩ := hcone a ha
    refine frontier_at (x := x) ((congrArg _ (image_singleton φ a).symm).trans
      ((hlab {a} ha).trans hx)) e (E.frontier.endCone a κ) (fun u w hu => ?_) hs hts ht hvt
    change (if _ then none else _) = some w at hu
    split_ifs at hu
    exact E.frontier hu (singleton_subset_iff.2 (mem_insert_self a _)) hx
  by_cases h1 : v ∈ W.inMap '' M.complex.vertices
  · exact hend M W.inMap (-1) W.label_in W.cone_in h1
  by_cases h2 : v ∈ W.outMap '' N.complex.vertices
  · exact hend N W.outMap 1 W.label_out W.cone_out h2
  obtain ⟨x, o, hx, -, ⟨-, -, ⟨e⟩⟩ | ⟨i, w, ε, S, hxw, hS, -, -, -, ⟨e⟩⟩⟩ :=
    W.isModelled v (mem_vertices_of_mem hts' hvt) h1 h2
  · exact frontier_at hx e (Frontier.joinSphere o fun u u' a b hu => nomatch hu)
      (fun u y hu => index_lt_of_label_joinSphere hu) hs hts ht hvt
  · subst hxw
    obtain ⟨S', hS', hmod, -⟩ := D.exists_isDefectSphere i w ε
    obtain ⟨f⟩ := class_mk_eq_mk_iff.1 (hS.trans hS'.symm)
    exact frontier_at hx e
      (((frontier_of_isModelledAt D.exists_isDefectSphere S' hmod).of_iso f).joinSphere
        (x := ⟨_, w⟩) o)
      (fun u y hu => index_lt_of_label_joinSphere (x := ⟨_, w⟩) hu) hs hts ht hvt

end DefectTQFT

end
