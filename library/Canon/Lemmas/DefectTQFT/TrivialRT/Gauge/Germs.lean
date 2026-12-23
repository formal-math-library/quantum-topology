/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TrivialRT.Data
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.DefectTQFT.Bord.LocalLink
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres

/-!
# Germs of edges under isomorphisms

An isomorphism that carries a vertex to a vertex carries the germ of every edge there into the
germ of one edge with the same label, compatibly with composition and inversion.

## Main results

* `DefectTQFT.StratifiedComplex.Iso.exists_germMapsTo`: the image of a germ;
* `DefectTQFT.StratifiedComplex.Iso.GermMapsTo.unique`: there is only one;
* `DefectTQFT.StratifiedComplex.Iso.GermMapsTo.trans`, `GermMapsTo.symm`.
-/

universe u

open Finset Filter Topology

noncomputable section

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q R : StratifiedComplex L c} {u u' : ℕ}

/-- Points inside an edge as close to one of its ends as one wants. -/
theorem exists_support_eq_near {s : Finset ℕ} (hs : s ∈ P.faces) (hc : s.card = 2) (hu : u ∈ s)
    {δ : ℝ} (hδ : 0 < δ) : ∃ x : P.Space, P.support x.1 = s ∧ 1 - δ < x.1 u := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc
  obtain ⟨w, hwu, hsw⟩ : ∃ w, w ≠ u ∧ ({a, b} : Finset ℕ) = {u, w} := by
    rcases mem_insert.1 hu with rfl | hu
    · exact ⟨b, hab.symm, rfl⟩
    · obtain rfl := mem_singleton.1 hu
      exact ⟨a, hab, pair_comm a u⟩
  rw [hsw] at hs ⊢
  obtain ⟨τ, hτ0, hτ1, hτδ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ τ < δ :=
    ⟨min δ 1 / 2, by have := lt_min hδ one_pos; linarith,
      by have := min_le_right δ (1 : ℝ); linarith,
      by have := min_le_left δ (1 : ℝ); linarith⟩
  have huV : u ∈ P.vertexFinset := subset_vertexFinset hs (by simp)
  have hwV : w ∈ P.vertexFinset := subset_vertexFinset hs (by simp)
  let f : ℕ → ℝ := fun v => if v = u then 1 - τ else if v = w then τ else 0
  have hf : f ∈ P.points := mem_points_of_mem_faces hs
    (fun v => by simp only [f]; split_ifs <;> linarith)
    (fun v hv => by
      simp only [mem_insert, mem_singleton, not_or] at hv
      simp [f, hv.1, hv.2])
    (by rw [sum_pair hwu.symm]; simp [f, hwu])
  refine ⟨⟨f, hf⟩, ?_, by simp only [f, if_true]; linarith⟩
  ext v
  simp only [support, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨-, hv⟩
    by_contra h
    rw [not_or] at h
    exact hv (by simp [f, h.1, h.2])
  · rintro (rfl | rfl)
    · exact ⟨huV, by simp only [f, if_true]; linarith⟩
    · exact ⟨hwV, by simp only [f, if_neg hwu, if_true]; linarith⟩

/-- A point carried by a vertex goes where the vertex goes. -/
theorem Iso.MapsTo.apply_eq {Φ : P.Iso Q} (hΦ : Φ.MapsTo {u} {u'}) {x : P.Space}
    (hx : P.support x.1 = {u}) : (Φ.toHomeomorph x).1 = Pi.single u' 1 :=
  eq_single_of_support_subset_singleton _ (hΦ x hx).subset

/-- Composites. -/
theorem Iso.MapsTo.trans {Φ : P.Iso Q} {Ψ : Q.Iso R} {s t r : Finset ℕ} (h : Φ.MapsTo s t)
    (h' : Ψ.MapsTo t r) : (Φ.trans Ψ).MapsTo s r :=
  fun x hx => h' _ (h x hx)

/-- A vertex goes back where it came from. -/
theorem Iso.MapsTo.symm {Φ : P.Iso Q} (hu : u ∈ P.vertices) (hΦ : Φ.MapsTo {u} {u'}) :
    Φ.symm.MapsTo {u'} {u} := by
  intro y hy
  obtain ⟨a, ha⟩ := exists_support_eq (P := P) (s := {u}) hu
  obtain rfl : Φ.toHomeomorph a = y := Subtype.ext ((hΦ.apply_eq ha).trans
    (eq_single_of_support_subset_singleton y hy.subset).symm)
  change P.support (Φ.toHomeomorph.symm (Φ.toHomeomorph a)).1 = {u}
  rw [Homeomorph.symm_apply_apply, ha]

/-- The germ of an edge at a vertex that goes to a vertex goes into the germ of one edge, with the
same label. -/
theorem Iso.exists_germMapsTo (Φ : P.Iso Q) (hΦ : Φ.MapsTo {u} {u'}) {s : Finset ℕ}
    (hs : s ∈ P.faces) (hc : s.card = 2) (hu : u ∈ s) :
    ∃ t : Finset ℕ, Φ.GermMapsTo u s t ∧ u' ∈ t ∧ Q.label t = P.label s := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, s.erase u = {w} :=
    card_eq_one.1 (by rw [card_erase_of_mem hu, hc])
  have hwu : w ≠ u := fun h => notMem_erase u s (by rw [hw, h]; exact mem_singleton_self u)
  have hsw : s = insert u {w} := by rw [← hw, insert_erase hu]
  obtain ⟨a, ha⟩ := exists_support_eq (P := P) (s := {u})
    (mem_vertices_of_mem hs hu : u ∈ P.vertices)
  have haeq := eq_single_of_support_subset_singleton a ha.subset
  have hqeq := hΦ.apply_eq ha
  obtain ⟨U, hU, A, hA⟩ := Φ.isPL a
  obtain ⟨e, he0, he1, B, -, hray⟩ := exists_linear_on_rays (P := Q) (Q := P) (v := u') (w := u)
    (Φ.toHomeomorph a) hqeq a haeq hU (fun y => Φ.toHomeomorph y) rfl
    Φ.toHomeomorph.continuous.continuousOn A hA
  have hwl : w ∈ (P.link u).vertices :=
    mem_faces_link.2 ⟨by simpa using hwu.symm, singleton_nonempty w, by rwa [← hsw]⟩
  let z : (P.link u).Space := ⟨_, single_mem_points (P := P.link u) hwl⟩
  let γ : (r : ℝ) → 0 ≤ r → r ≤ 1 → P.Space := fun r h0 h1 =>
    ⟨ray u r z.1, ray_mem_points z h0 h1⟩
  have hγu : ∀ r, ray u r z.1 u = 1 - r := fun r => ray_self (by simp [z, hwu.symm]) r
  have hγsupp : ∀ r h0 h1, 0 < r → r < 1 → P.support (γ r h0 h1).1 = s := by
    intro r h0 h1 hr hr1
    ext v
    simp only [support, mem_filter, γ]
    by_cases hvu : v = u
    · subst hvu
      rw [hγu]
      exact iff_of_true ⟨subset_vertexFinset hs hu, by linarith⟩ hu
    · rw [ray_of_ne hvu]
      by_cases hvw : v = w
      · subst hvw
        refine iff_of_true ⟨subset_vertexFinset hs ?_, by simp [z, hr.ne']⟩ ?_ <;>
          (rw [hsw]; simp)
      · exact iff_of_false (fun h => h.2 (by simp [z, hvw])) (by rw [hsw]; simp [hvu, hvw])
  have hmono : ∀ r h0 h1, 0 < r → r < e →
      Q.support (Φ.toHomeomorph (γ r h0 h1)).1 =
        insert u' (Q.support (Φ.toHomeomorph (γ e he0.le he1.le)).1) := by
    intro r h0 h1 hr hre
    have h := hray z r hr hre.le (γ r h0 h1) (γ e he0.le he1.le) rfl rfl
    have hρ : r / e < 1 := (div_lt_one he0).2 hre
    have hρ0 : 0 < r / e := div_pos hr he0
    set q := (Φ.toHomeomorph (γ e he0.le he1.le)).1 with hq
    have hq0 : ∀ v, 0 ≤ q v := (Φ.toHomeomorph (γ e he0.le he1.le)).2.1
    rw [h]
    ext v
    simp only [support, mem_filter, mem_insert]
    by_cases hv : v = u'
    · subst hv
      refine iff_of_true ⟨?_, ?_⟩ (Or.inl rfl)
      · exact subset_vertexFinset (s := {v})
          (by have := hΦ a ha; rw [← this]; exact (Φ.toHomeomorph a).2.2.2.1) (mem_singleton_self v)
      · have := hq0 v
        simp only [ray, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
        nlinarith
    · rw [ray_of_ne hv]
      simp [hv, hρ0.ne']
  set t := insert u' (Q.support (Φ.toHomeomorph (γ e he0.le he1.le)).1) with ht
  obtain ⟨r₀, hr₀, hr₀e⟩ : ∃ r, 0 < r ∧ r < e := ⟨e / 2, half_pos he0, half_lt_self he0⟩
  have hlab : Q.label t = P.label s := by
    rw [← hmono r₀ hr₀.le (by linarith) hr₀ hr₀e,
      ← hγsupp r₀ hr₀.le (by linarith) hr₀ (by linarith)]
    exact Φ.labelAt_eq _
  refine ⟨t, ⟨e, he0, fun x hx hxu => ?_⟩, mem_insert_self _ _, hlab⟩
  have hsum : x.1 u + x.1 w = 1 := by
    have h := x.2.2.2.2
    rw [← sum_subset (subset_vertexFinset hs) fun v _ hv =>
      eq_zero_of_support_subset x hx.subset hv] at h
    rwa [hsw, sum_insert (by simpa using hwu.symm), sum_singleton] at h
  have hw0 : x.1 w ≠ 0 := (ne_zero_iff_mem_support x w).2 (by rw [hx, hsw]; simp)
  have hwpos : 0 < x.1 w := (x.2.1 w).lt_of_ne' hw0
  have hxγ : x = γ (x.1 w) hwpos.le (by linarith [x.2.1 u]) := by
    refine Subtype.ext (funext fun v => ?_)
    simp only [γ]
    by_cases hvu : v = u
    · subst hvu; rw [hγu]; linarith
    · rw [ray_of_ne hvu]
      by_cases hvw : v = w
      · subst hvw; simp [z]
      · rw [eq_zero_of_support_subset x hx.subset (by rw [hsw]; simp [hvu, hvw])]
        simp [z, hvw]
  rw [hxγ]
  exact hmono (x.1 w) hwpos.le (by linarith [x.2.1 u]) hwpos (by linarith)

/-- A germ goes into only one open simplex. -/
theorem Iso.GermMapsTo.unique {Φ : P.Iso Q} {s t t' : Finset ℕ} (hs : s ∈ P.faces)
    (hc : s.card = 2) (hu : u ∈ s) (h : Φ.GermMapsTo u s t) (h' : Φ.GermMapsTo u s t') :
    t = t' := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨δ', hδ', h'⟩ := h'
  obtain ⟨x, hx, hxu⟩ := exists_support_eq_near hs hc hu (lt_min hδ hδ')
  rw [← h x hx (by linarith [min_le_left δ δ']), ← h' x hx (by linarith [min_le_right δ δ'])]

/-- Composites. -/
theorem Iso.GermMapsTo.trans {Φ : P.Iso Q} {Ψ : Q.Iso R} {s t r : Finset ℕ}
    (hu : u ∈ P.vertices) (hΦ : Φ.MapsTo {u} {u'}) (h : Φ.GermMapsTo u s t)
    (h' : Ψ.GermMapsTo u' t r) : (Φ.trans Ψ).GermMapsTo u s r := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨δ', hδ', h'⟩ := h'
  obtain ⟨a, ha⟩ := exists_support_eq (P := P) (s := {u}) hu
  have hev : ∀ᶠ x in 𝓝 a, 1 - δ' < (Φ.toHomeomorph x).1 u' :=
    ((continuous_apply u').comp
      (continuous_subtype_val.comp Φ.toHomeomorph.continuous)).continuousAt.eventually
      (lt_mem_nhds (show 1 - δ' < (Φ.toHomeomorph a).1 u' by
        rw [hΦ.apply_eq ha, Pi.single_eq_same]; linarith))
  obtain ⟨η, hη, hη'⟩ :=
    exists_forall_mem_of_mem_nhds a (eq_single_of_support_subset_singleton a ha.subset) hev
  exact ⟨min δ η, lt_min hδ hη, fun x hx hxu =>
    h' _ (h x hx (by linarith [min_le_left δ η])) (hη' x (by linarith [min_le_right δ η]))⟩

/-- A germ of an edge that goes to the germ of an edge goes back. -/
theorem Iso.GermMapsTo.symm {Φ : P.Iso Q} {s t : Finset ℕ} (hΦ : Φ.MapsTo {u} {u'})
    (hs : s ∈ P.faces) (hc : s.card = 2) (hu : u ∈ s) (ht : t.card = 2) (hu' : u' ∈ t)
    (h : Φ.GermMapsTo u s t) : Φ.symm.GermMapsTo u' t s := by
  have huV : u ∈ P.vertices := mem_vertices_of_mem hs hu
  obtain ⟨δ, hδ, h₀⟩ := id h
  obtain ⟨x, hx, hxu⟩ := exists_support_eq_near hs hc hu hδ
  have htQ : t ∈ Q.faces := h₀ x hx hxu ▸ (Φ.toHomeomorph x).2.2.2.1
  obtain ⟨r, hr, -, -⟩ := Φ.symm.exists_germMapsTo (hΦ.symm huV) htQ ht hu'
  have hid : (Φ.trans Φ.symm).GermMapsTo u s s :=
    ⟨1, one_pos, fun x hx _ => by
      change P.support (Φ.toHomeomorph.symm (Φ.toHomeomorph x)).1 = s
      rw [Homeomorph.symm_apply_apply, hx]⟩
  rwa [← Iso.GermMapsTo.unique hs hc hu (h.trans huV hΦ hr) hid]

end DefectTQFT.StratifiedComplex
