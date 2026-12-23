import Canon.DefectTQFT.Bord.Complex
import Canon.Lemmas.DefectTQFT.Bord.Examples.Bordisms
import Canon.Lemmas.DefectTQFT.Bord.Gluing
import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.DefectTQFT.Bord.SubdivisionIso
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.DecoratedFacets
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Tests for stratified complexes and their isomorphisms

* Strata: the interval crossing a point defect has three strata, the defect a point and the two
  sides open edges with their own labels; a stratum of index `i` seen in shift `c` has no simplex
  of dimension above `i - c`.
* Orientations: an oriented edge induces opposite signs on its two ends, the end at the arrow
  counting positive; reversing a point stratum of any index gives a complex not isomorphic to it,
  and reflecting an interval reverses it.
* Complexes modelled on defect data satisfy the frontier condition and have coherently oriented
  strata: two edges of one stratum that both point at their common vertex are not modelled.
* The laws of a stratified polyhedron: where every vertex is modelled, the pieces of bounded
  index are closed in the realisation and every simplex of codimension one in a stratum has two
  cofaces there with opposite induced signs, or one at an end of a bordism.  Both laws exclude
  complexes: an edge with ends of higher index, and a tetrahedral sphere with all signs positive.
* Orientations live on top simplices only: labels and these signs determine a complex.
* Isomorphisms keep labels, compose, are an equivalence relation, and need not be simplicial: an
  interval is isomorphic to a finer subdivision of it, and every complex to each of its
  subdivisions, with the induced labels and orientations, by the identity.  They are piecewise
  linear: a homeomorphism that squares one coordinate along an edge is none, though it may keep
  labels and orientations.
* Mathlib: the simplices of a complex are a finite abstract simplicial complex of Mathlib, with the
  same realisation, and every such complex on vertices in `ℕ` arises.
-/

noncomputable section

open Finset

namespace DefectTQFT.ComplexSanity

open StratifiedComplex Witness

theorem no_simplices_above_dimension :
    ∀ (n c : ℕ) (L : Fin (n + 1) → Type) (P : StratifiedComplex L c), n < c →
      ∀ u, P.label u = none := by
  intro n c L P h u
  rw [eq_empty_of_lt P h]
  rfl

theorem boundary_of_edge :
    ∀ (n : ℕ) (L : Fin (n + 1) → Type) (P : StratifiedComplex L 0) (v w : ℕ), v < w →
      P.IsTop {v, w} →
      (P.link v).orient {w} = -P.orient {v, w} ∧ (P.link w).orient {v} = P.orient {v, w} := by
  intro n L P v w hvw htop
  have hmem : ({v, w} : Finset ℕ) ∈ P.faces := htop.mem_faces
  have hw : ({w} : Finset ℕ) ∈ (P.link v).faces :=
    mem_faces_link.2 ⟨by simp [hvw.ne], singleton_nonempty w, hmem⟩
  have hswap : (insert w {v} : Finset ℕ) = {v, w} := pair_comm w v
  have hv : ({v} : Finset ℕ) ∈ (P.link w).faces :=
    mem_faces_link.2 ⟨by simp [hvw.ne'], singleton_nonempty v, hswap ▸ hmem⟩
  constructor
  · rw [orient_link ((isTop_link hw).2 htop)]
    simp [shuffleSign, filter_singleton, hvw]
  · rw [orient_link ((isTop_link hv).2 (hswap ▸ htop)), hswap]
    simp [shuffleSign, filter_singleton, hvw.not_gt]

theorem crossing_strata :
    (crossing false true 1).label {2} = some wall ∧
    (crossing false true 1).label {1, 2} = some (phase false) ∧
    (crossing false true 1).label {2, 3} = some (phase true) ∧
    (crossing false true 1).label {1, 3} = none ∧
    (crossing false true 1).IsTop {2} ∧ (crossing false true 1).IsTop {1, 2} ∧
    ¬ (crossing false true 1).IsTop {1} := by
  refine ⟨rfl, rfl, rfl, rfl, ⟨wall, rfl, rfl⟩, ⟨phase false, rfl, rfl⟩, ?_⟩
  rintro ⟨x, hx, hc⟩
  obtain rfl : x = phase false := Option.some_inj.1 (hx.symm.trans rfl)
  simp at hc

theorem labelAt_midpoint :
    ∀ x : (crossing false true 1).Space, x.1 1 = 1 / 2 → x.1 2 = 1 / 2 →
      (crossing false true 1).labelAt x = some (phase false) := by
  intro x h1 h2
  have h3 : x.1 3 = 0 := by
    have hs : ({1, 2, 3} : Finset ℕ) ⊆ (crossing false true 1).vertexFinset := fun v hv =>
      mem_vertexFinset.2 (mem_vertices_segment.2 (by simpa using hv))
    have h := sum_eq_one _ x hs fun v hv => by
      simpa using mem_vertices_segment.1 (mem_vertexFinset.1 (filter_subset _ _ hv))
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, h1, h2] at h
    linarith
  have hsupp : (crossing false true 1).support x.1 = {1, 2} := by
    ext v
    simp only [StratifiedComplex.support, mem_filter, mem_vertexFinset, crossing,
      mem_vertices_segment, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hv⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd h3 hv
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by rw [h1]; norm_num⟩
      · exact ⟨Or.inr (Or.inl rfl), by rw [h2]; norm_num⟩
  rw [labelAt, hsupp]
  rfl

theorem frontier_of_modelled : ∀ (n c : ℕ) (D : DefectData.{0} n)
    (P : StratifiedComplex D.Label c), (∀ v ∈ P.vertices, IsModelledAt D.adjacency P v) →
    ∀ (s t : Finset ℕ) (x y : Σ i, D.Label i), P.label s = some x → t ⊆ s → P.label t = some y →
      y = x ∨ y.1 < x.1 :=
  fun _ _ D P hP _ _ _ _ hs hts ht =>
    frontier_of_isModelledAt D.exists_isDefectSphere P hP hs hts ht

theorem frontier_of_bordism : ∀ (n : ℕ) (D : DefectData.{0} n) (M N : DefectObj D)
    (W : DefectBordism M N) (s t : Finset ℕ) (x y : Σ i, D.Label i),
    W.complex.label s = some x → t ⊆ s → W.complex.label t = some y → y = x ∨ y.1 < x.1 :=
  fun _ _ _ _ W _ _ _ _ hs hts ht => W.frontier hs hts ht

theorem incoherent_stratum_not_modelled :
    ∀ (b : Bool) (P : StratifiedComplex wallLabel 0),
      P.label = (segment b b (phase b) 1).label → P.orient {1, 2} = 1 → P.orient {2, 3} = -1 →
      ∀ adj, ¬ IsModelledAt adj P 2 := by
  intro b P hl h12 h23 adj
  rintro ⟨x, o, hx, -, ⟨-, -, he⟩ | ⟨i, y, δ, S, hxy, -⟩⟩
  · rw [hl] at hx
    obtain rfl : x = phase b := Option.some_inj.1 (hx.symm.trans rfl)
    obtain ⟨h0, h2, e0, e2⟩ := joinSphere_pair (wallPhase b) o
      (StratifiedComplex.empty wallLabel _)
    have hK : ∀ w z, (P.link 2).label {w} = some z → (P.link 2).orient {w} = 1 := by
      intro w z hw
      have hmem : ({w} : Finset ℕ) ∈ (P.link 2).faces := by rw [mem_faces, hw]; rfl
      obtain ⟨hw2, -, h⟩ := mem_faces_link.1 hmem
      rw [mem_faces, hl] at h
      have hw13 : w = 1 ∨ w = 3 := by
        by_contra hne
        change (segmentLabel b b (phase b) (insert 2 {w})).isSome at h
        unfold segmentLabel at h
        by_cases hm : (insert 2 {w} : Finset ℕ) ∈ segmentFaces
        · simp only [segmentFaces, mem_insert, mem_singleton] at hm
          rcases hm with hm | hm | hm | hm | hm <;>
            have h1 := (Finset.ext_iff.1 hm w).1 (by simp) <;>
            simp at h1 hw2 <;> omega
        · rw [if_neg hm] at h
          simp at h
      have htop : P.IsTop (insert 2 {w}) := by
        rcases hw13 with rfl | rfl
        · exact ⟨phase b, by rw [hl]; rfl, rfl⟩
        · exact ⟨phase b, by rw [hl]; rfl, rfl⟩
      rw [orient_link ((isTop_link hmem).2 htop)]
      rcases hw13 with rfl | rfl
      · rw [show (insert 2 {1} : Finset ℕ) = {1, 2} by decide, h12]
        decide
      · rw [show (insert 2 {3} : Finset ℕ) = {2, 3} by decide, h23]
        decide
    obtain ⟨a, ha, hao⟩ := exists_of_equivalent (equivalence_equivalent.symm he) h0
    obtain ⟨c, hc, hco⟩ := exists_of_equivalent (equivalence_equivalent.symm he) h2
    rw [hK a _ ha] at hao
    rw [hK c _ hc] at hco
    have := e0.symm.trans (hao.symm.trans (hco.trans e2))
    rcases Int.units_eq_one_or o with rfl | rfl <;> simp at this
  · rw [hl] at hx
    obtain rfl : x = phase b := Option.some_inj.1 (hx.symm.trans rfl)
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact absurd (congrArg (fun z => (z.1 : ℕ)) hxy) (by simp)

theorem points_are_top : ∀ (n : ℕ) (L : Fin (n + 1) → Type) (P : StratifiedComplex L n) (v : ℕ),
    (P.label {v}).isSome → P.IsTop {v} := by
  intro n L P v hv
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv
  exact (index_eq_last hx).2

theorem vertices_are_points :
    ∀ (n c : ℕ) (L : Fin (n + 1) → Type) (P : StratifiedComplex L c) (v : ℕ),
      (P.label {v}).isSome → ∃ x : P.Space, x.1 v = 1 := by
  intro n c L P v hv
  exact ⟨⟨Pi.single v 1, mem_points_of_mem_faces (s := {v}) hv
    (fun q => by by_cases hq : q = v <;> simp [hq])
    (fun q hq => by simp [Finset.notMem_singleton.1 hq]) (by simp)⟩, by simp⟩

theorem not_iso_reverse_point :
    ∀ (n c : ℕ) (L : Fin (n + 1) → Type) (P : StratifiedComplex L c) (v : ℕ),
      P.IsTop {v} → (∀ u, (P.label u).isSome → u = {v}) → IsEmpty (Iso P P.reverse) := by
  intro n c L P v hv hP
  refine ⟨fun e => ?_⟩
  let z : P.Space := ⟨_, single_mem_points hv.mem_faces⟩
  have hs : P.reverse.support (e.toHomeomorph z).1 = {v} := hP _ (e.toHomeomorph z).2.2.2.1
  have h1 : (e.toHomeomorph z).1 v = 1 := by
    simpa using sum_eq_one _ (e.toHomeomorph z) (hs ▸ filter_subset _ _) hs.le
  have h := e.orientation_eq {v} {v} 1 (card_singleton v) (card_singleton v) (fun _ => z) hv hv
    (fun _ => (hP _ z.2.2.2.1).le) (fun _ => hs.le)
    (fun w hw => ⟨z, by simp [show w 0 = 1 by simpa using hw.2],
      by simp [show w 0 = 1 by simpa using hw.2]⟩)
    (by simp [frameDet, z]) (by simp [frameDet, h1])
  rcases Int.units_eq_one_or (P.orient {v}) with ho | ho <;>
    norm_num [orient_reverse hv, ho, frameDet, z, h1] at h

theorem label_of_equivalent :
    ∀ (n c : ℕ) (L : Fin (n + 1) → Type) (P Q : StratifiedComplex L c) (s : Finset ℕ)
      (x : Σ i, L i), Equivalent P Q → P.label s = some x → ∃ t, Q.label t = some x :=
  fun _ _ _ _ _ _ _ ⟨e⟩ hs => e.exists_label_eq hs

theorem squared_coordinate_not_iso :
    ∀ (n c : ℕ) (L : Fin (n + 1) → Type) (P : StratifiedComplex L c) (v w : ℕ)
      (h : P.Space ≃ₜ P.Space), v ≠ w → ({v, w} : Finset ℕ) ∈ P.faces →
      (∀ x, (h x).1 w = x.1 w ^ 2) → ∀ e : Iso P P, e.toHomeomorph ≠ h := by
  intro n c L P v w h hvw hvwP hsq e he
  have hmem : ∀ t : Set.Icc (0 : ℝ) 1,
      (fun u => if u = v then 1 - (t : ℝ) else if u = w then (t : ℝ) else 0) ∈ P.points := fun t =>
    mem_points_of_mem_faces hvwP
      (fun u => by have := t.2.1; have := t.2.2; split_ifs <;> linarith)
      (fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        simp [hu.1, hu.2])
      (by rw [sum_pair hvw]; simp [hvw.symm])
  let γ : Set.Icc (0 : ℝ) 1 → P.Space := fun t => ⟨_, hmem t⟩
  have hγ : Continuous γ := (continuous_pi fun u => by split_ifs <;> fun_prop).subtype_mk _
  obtain ⟨N, hN, A, hA⟩ := e.isPL (γ 0)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hγ.continuousAt hN)
  set J : Set ℝ := Set.Ioo 0 (min δ 1)
  let ev : ℝ → ℕ → ℝ := fun r u => if u = v then 1 - r else if u = w then r else 0
  have hcov : J ⊆ ⋃ a ∈ A, {r | a (ev r) w = r ^ 2} := by
    intro r hr
    have hr1 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans (min_le_right _ _)⟩
    obtain ⟨a, ha, hae⟩ := hA (γ ⟨r, hr1⟩) (hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      simp [abs_of_pos hr.1, hr.2.trans_le (min_le_left _ _)]))
    refine Set.mem_iUnion₂.2 ⟨a, ha, ?_⟩
    show a (ev r) w = r ^ 2
    rw [show ev r = (γ ⟨r, hr1⟩).1 from rfl, ← hae, Function.comp_apply, he, hsq]
    simp [γ, hvw.symm]
  refine (Set.Ioo_infinite (lt_min hδ one_pos)).mono hcov (A.finite_toSet.biUnion fun a _ => ?_)
  rcases Set.eq_empty_or_nonempty {r | a (ev r) w = r ^ 2} with h0 | ⟨r, hr⟩
  · rw [h0]; exact Set.finite_empty
  · refine (Set.toFinite {r, (a (ev 1) w - a (ev 0) w) - r}).subset fun s hs => ?_
    have hline : ∀ r : ℝ, a (ev r) w = a (ev 0) w + r * (a (ev 1) w - a (ev 0) w) := fun r => by
      have : ev r = AffineMap.lineMap (ev 0) (ev 1) r := funext fun u => by
        simp only [ev, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [this, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      simp
      ring
    change a (ev s) w = s ^ 2 at hs
    change a (ev r) w = r ^ 2 at hr
    rw [hline] at hs hr
    have : (s - r) * (s + r - (a (ev 1) w - a (ev 0) w)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by simp only [Set.mem_singleton_iff]; linarith)

theorem equivalence : ∀ (n c : ℕ) (L : Fin (n + 1) → Type),
    Equivalence (Equivalent (L := L) (c := c)) :=
  fun _ _ _ => equivalence_equivalent

/-- The composite of two isomorphisms is one. -/
theorem exists_iso_trans : ∀ (n c : ℕ) (L : Fin (n + 1) → Type) (P Q R : StratifiedComplex L c)
    (e : Iso P Q) (e' : Iso Q R),
      ∃ f : Iso P R, f.toHomeomorph = e.toHomeomorph.trans e'.toHomeomorph :=
  fun _ _ _ _ _ _ e e' => ⟨e.trans e', rfl⟩

theorem reflect_crossing :
    ∀ (p q : Bool) (ε : ℤˣ), Equivalent (crossing p q ε) (crossing q p (-ε)).reverse := by
  intro p q ε
  have hf : Set.InjOn (fun v => 4 - v) (crossing p q ε).vertices := fun a ha b hb h => by
    have := mem_vertices_segment.1 ha
    have := mem_vertices_segment.1 hb
    simp only at h
    omega
  have hfaces : ∀ u, (crossing q p (-ε)).label u ≠ none → u ∈ segmentFaces := fun u hu => by
    by_contra h
    exact hu (if_neg h)
  have hkey : ∀ u ∈ segmentFaces, (crossing q p (-ε)).label (u.image (4 - ·)) =
      (crossing p q ε).label u := by
    intro u hu
    simp only [segmentFaces, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> rfl
  have h : (crossing q p (-ε)).reverse = (crossing p q ε).map (4 - ·) := by
    refine eq_map hf (fun u hu => ?_) (fun t ht => ?_) fun u hu => ?_
    · exact hkey u (by by_contra h; exact absurd (if_neg h) (Option.isSome_iff_ne_none.1 hu))
    · have hmem := hfaces t (Option.isSome_iff_ne_none.1 ht)
      refine ⟨t.image (4 - ·), ?_, ?_⟩
      · simp only [segmentFaces, mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp only [segmentFaces, mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide
    · have hmem : u ∈ segmentFaces := by
        by_contra h
        exact absurd (if_neg h) (Option.isSome_iff_ne_none.1 hu.mem_faces)
      have hT : (crossing q p (-ε)).IsTop (u.image (4 - ·)) := by
        obtain ⟨x, hx, hc⟩ := hu
        exact ⟨x, (hkey u hmem).trans hx,
          by rwa [card_image_of_injOn (hf.mono (coe_subset_vertices (by rw [mem_faces, hx]; rfl)))]⟩
      have hu' : (segment p q wall ε).IsTop u := hu
      rw [orient_reverse hT, crossing, orient_segment hT, crossing, orient_segment hu']
      simp only [segmentFaces, mem_insert, mem_singleton] at hmem
      obtain ⟨x, hx, hc⟩ := hu
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · obtain rfl : x = phase p := Option.some_inj.1 (hx.symm.trans rfl)
        simp at hc
      · rw [show relabelSign (4 - ·) ({1, 2} : Finset ℕ) = -1 by decide, if_neg (by decide),
          if_neg (by decide), one_mul]
      · obtain rfl : x = phase q := Option.some_inj.1 (hx.symm.trans rfl)
        simp at hc
      · rw [show relabelSign (4 - ·) ({2, 3} : Finset ℕ) = -1 by decide, if_neg (by decide),
          if_neg (by decide), one_mul]
      · rw [show relabelSign (4 - ·) ({2} : Finset ℕ) = 1 by decide, if_pos (by decide), if_pos rfl,
          mul_one, neg_neg]
  obtain ⟨e, -⟩ := exists_iso_map (crossing p q ε) hf
  exact h ▸ ⟨e⟩

theorem equivalent_finer_subdivision :
    ∃ P Q : StratifiedComplex wallLabel 0,
      Equivalent P Q ∧ P.vertexFinset.card ≠ Q.vertexFinset.card := by
  let M := wallObj false 1
  obtain ⟨e, -, -⟩ := Prebordism.isoRelEnds_cylinder_comp_cylinder M
  refine ⟨_, _, ⟨e⟩, ?_⟩
  have hM : M.complex.vertices = {0} := Set.ext fun v => by
    rw [Set.mem_singleton_iff]
    change v ∈ (dots (n := 1) wallLabel {0} (fun _ => wallPhase false) fun _ => 1).vertices ↔ v = 0
    rw [mem_vertices_dots, mem_singleton]
  have h2 : ((Prebordism.cylinder M).complex.vertexFinset) ⊆ {0, 1, 2} := fun v hv => by
    have h := hM.le (mem_vertices_prism.1 (mem_vertexFinset.1 hv))
    simp only [Set.mem_singleton_iff] at h
    simp only [mem_insert, mem_singleton]
    omega
  have h3 : ({0, 2, 5, 8} : Finset ℕ) ⊆
      ((Prebordism.cylinder M).comp (Prebordism.cylinder M)).complex.vertexFinset := by
    intro v hv
    rw [mem_vertexFinset, Prebordism.comp_complex, vertices_union, vertices_union,
      vertices_map (Prebordism.injOn_three _), vertices_map (Prebordism.injOn_three_add_two _)]
    simp only [mem_insert, mem_singleton] at hv
    have hp : ∀ p, p < 3 → p ∈ (Prebordism.prism M.complex).vertices := fun p hp =>
      mem_vertices_prism.2 (hM.ge (by simp only [Set.mem_singleton_iff]; omega))
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨0, hp 0 (by omega), rfl⟩)
    · exact Or.inr ⟨0, hp 0 (by omega), rfl⟩
    · exact Or.inr ⟨1, hp 1 (by omega), rfl⟩
    · exact Or.inr ⟨2, hp 2 (by omega), rfl⟩
  have h4 := card_le_card h2
  have h5 := card_le_card h3
  simp at h4 h5
  omega

/-- **Subdivisions.**  Place the vertices `v` of `Q` at points `g v` of the realisation of `P`, so
that the simplices of `Q` subdivide it.  If each has the label of the simplex that carries it, and
those top in their strata have the signs induced from `P`, then the identity of the common
realisation is an isomorphism. -/
theorem exists_iso_subdivision :
    ∀ (n c : ℕ) (L : Fin (n + 1) → Type) (P Q : StratifiedComplex L c) (g : ℕ → ℕ → ℝ),
      Set.BijOn (fun x => ∑ v ∈ Q.vertexFinset, x v • g v) Q.points P.points →
      (∀ t ∈ Q.faces, Q.label t = P.label (t.biUnion fun v => P.support (g v))) →
      (∀ (s t : Finset ℕ) (k : ℕ) (hs : s.card = k) (ht : t.card = k), P.IsTop s → Q.IsTop t →
        (∀ v ∈ t, P.support (g v) ⊆ s) → 0 < ((P.orient s : ℤ) : ℝ) * ((Q.orient t : ℤ) : ℝ) *
          frameDet s hs fun i => g (t.orderEmbOfFin ht i)) →
      ∃ e : Iso P Q, ∀ x, ∑ v ∈ Q.vertexFinset, (e.toHomeomorph x).1 v • g v = x.1 :=
  fun _ _ _ _ _ _ h hlab ho => exists_iso_of_subdivision
    (fun x y hxy => Subtype.ext (h.injOn x.2 y.2 hxy))
    ((Set.image_eq_range _ _).symm.trans h.image_eq) hlab ho

theorem eq_of_top_data :
    ∀ (n c : ℕ) (L : Fin (n + 1) → Type) (P Q : StratifiedComplex L c),
      P.label = Q.label → (∀ s, P.IsTop s → P.orient s = Q.orient s) → P = Q := by
  intro n c L P Q hl ho
  refine StratifiedComplex.ext hl (funext fun s => ?_)
  by_cases h : P.IsTop s
  · exact ho s h
  · rw [P.orient_eq_one s fun x hx hc => h ⟨x, hx, hc⟩,
      Q.orient_eq_one s fun x hx hc => h ⟨x, hl ▸ hx, hc⟩]

theorem closed_pieces_of_modelled : ∀ (n c : ℕ) (D : DefectData.{0} n)
    (P : StratifiedComplex D.Label c), (∀ v ∈ P.vertices, IsModelledAt D.adjacency P v) →
    ∀ k : ℕ, IsClosed {x : P.Space | ∃ y, P.labelAt x = some y ∧ (y.1 : ℕ) ≤ k} := by
  intro n c D P hP k
  have heq : {x : P.Space | ∃ y, P.labelAt x = some y ∧ (y.1 : ℕ) ≤ k} =
      ⋃ s ∈ {s : Finset ℕ | ∃ y, P.label s = some y ∧ (y.1 : ℕ) ≤ k},
        {x : P.Space | P.support x.1 ⊆ s} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun h => ⟨_, h, subset_rfl⟩, ?_⟩
    rintro ⟨s, ⟨y, hy, hk⟩, hsub⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1
      (show (P.label (P.support x.1)).isSome from x.2.2.2.1)
    refine ⟨z, hz, ?_⟩
    rcases frontier_of_isModelledAt D.exists_isDefectSphere P hP hy hsub hz with rfl | h
    · exact hk
    · exact (Fin.lt_def.1 h).le.trans hk
  rw [heq]
  refine Set.Finite.isClosed_biUnion (P.finite_faces.subset fun s ⟨y, hy, _⟩ => by simp [hy])
    fun s _ => ?_
  have hs : {x : P.Space | P.support x.1 ⊆ s} =
      ⋂ v ∈ {v : ℕ | v ∉ s}, {x : P.Space | x.1 v = 0} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h v hv => eq_zero_of_support_subset x h hv, fun h v hv => by_contra fun hvs => ?_⟩
    exact (mem_filter.1 hv).2 (h v hvs)
  rw [hs]
  exact isClosed_biInter fun v _ =>
    isClosed_eq ((continuous_apply v).comp continuous_subtype_val) continuous_const

theorem strata_coherent_of_modelled : ∀ (n c : ℕ) (D : DefectData.{0} n)
    (P : StratifiedComplex D.Label c), (∀ v ∈ P.vertices, IsModelledAt D.adjacency P v) →
    ∀ (f : Finset ℕ) (x : Σ i, D.Label i), P.label f = some x → f.card + c = x.1 →
      ∃ a b, a ≠ b ∧ (∀ d, (d ∉ f ∧ P.label (insert d f) = some x) ↔ d = a ∨ d = b) ∧
        P.orient (insert b f) * shuffleSign f {b} =
          -(P.orient (insert a f) * shuffleSign f {a}) := by
  intro n c D P hP f x hf hc
  obtain ⟨a, b, hab, hall, hs⟩ :=
    isClosedFacets_of_isModelledAt D.exists_isDefectSphere P hP f x hf hc
  rw [cofaceSign_eq, cofaceSign_eq] at hs
  exact ⟨a, b, hab, fun d => by rw [← hall, IsCoface, hf], hs⟩

theorem strata_coherent_of_bordism : ∀ (n : ℕ) (D : DefectData.{0} n) (M N : DefectObj D)
    (W : DefectBordism M N) (f : Finset ℕ) (x : Σ i, D.Label i),
    W.complex.label f = some x → f.card = x.1 →
      (((∃ s ∈ M.complex.faces, s.image W.inMap = f) ∨
          ∃ s ∈ N.complex.faces, s.image W.outMap = f) →
        ∃ a, ∀ d, (d ∉ f ∧ W.complex.label (insert d f) = some x) ↔ d = a) ∧
      (¬ ((∃ s ∈ M.complex.faces, s.image W.inMap = f) ∨
          ∃ s ∈ N.complex.faces, s.image W.outMap = f) →
        ∃ a b, a ≠ b ∧ (∀ d, (d ∉ f ∧ W.complex.label (insert d f) = some x) ↔ d = a ∨ d = b) ∧
          W.complex.orient (insert b f) * shuffleSign f {b} =
            -(W.complex.orient (insert a f) * shuffleSign f {a})) := by
  intro n D M N W f x hf hc
  have h : W.complex.HasFacets ((·.image W.inMap) '' M.complex.faces ∪
      (·.image W.outMap) '' N.complex.faces) :=
    (Prebordism.isDecorated_toPrebordism W).hasFacets
  constructor
  · intro hE
    obtain ⟨a, ha⟩ := h.exists_one f hE x hf hc
    exact ⟨a, fun d => by rw [← ha, IsCoface, hf]⟩
  · intro hE
    obtain ⟨a, b, hab, hall, hs⟩ := h.exists_two f hE x hf hc
    rw [cofaceSign_eq, cofaceSign_eq] at hs
    exact ⟨a, b, hab, fun d => by rw [← hall, IsCoface, hf], hs⟩

/-- An edge of index `1` with both ends of index `2`. -/
def highFace : StratifiedComplex (fun _ : Fin 3 => Unit) 0 where
  label u := if u = {0, 1} then some ⟨1, ()⟩ else
    if u = {0} ∨ u = {1} then some ⟨2, ()⟩ else none
  label_empty := by decide
  finite_faces := (Set.toFinite ({{0, 1}, {0}, {1}} : Set (Finset ℕ))).subset fun u hu => by
    simp only [Set.mem_ofPred_eq] at hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs at hu with h h' <;> simp_all
  isSome_of_subset s t hs hts ht := by
    have key : ∀ s ∈ ({{0, 1}, {0}, {1}} : Finset (Finset ℕ)), ∀ t ∈ s.powerset, t.Nonempty →
        (if t = {0, 1} then some (⟨1, ()⟩ : Σ _ : Fin 3, Unit) else
          if t = {0} ∨ t = {1} then some ⟨2, ()⟩ else none).isSome := by decide
    refine key s ?_ t (mem_powerset.2 hts) ht
    split_ifs at hs with h h' <;> simp_all
  card_le s x hx := by
    split_ifs at hx with h h'
    · obtain rfl := Option.some_inj.1 hx
      subst h
      decide
    · obtain rfl := Option.some_inj.1 hx
      rcases h' with rfl | rfl <;> decide
  orient _ := 1
  orient_eq_one _ _ := rfl

theorem high_face_not_modelled :
    highFace.label {0} = some ⟨2, ()⟩ ∧ highFace.label {0, 1} = some ⟨1, ()⟩ ∧
      ∀ adj : ∀ i : Fin 2, Unit → ℤˣ → Class (fun _ : Fin 3 => Unit) (i + 1),
        (∀ i y ε, ∃ S, Class.mk S = adj i y ε ∧ IsDefectSphere adj (i := i) S) →
          ¬ ∀ v ∈ highFace.vertices, IsModelledAt adj highFace v := by
  refine ⟨rfl, rfl, fun adj hadj hP => ?_⟩
  rcases frontier_of_isModelledAt hadj highFace hP (s := {0, 1}) (t := {0})
    (x := ⟨1, ()⟩) (y := ⟨2, ()⟩) rfl (by decide) rfl with h | h
  · exact absurd (congrArg Sigma.fst h) (by decide)
  · exact absurd h (by decide)

/-- The boundary of a tetrahedron on the even numbers below `8`, oriented as a sphere. -/
def tetrahedron : StratifiedComplex (fun _ : Fin 3 => Unit) 0 :=
  joinSphere 0 ⟨2, ()⟩ 1 (StratifiedComplex.empty _ _)

/-- The same tetrahedron with all four triangles positive. -/
def positiveTetrahedron : StratifiedComplex (fun _ : Fin 3 => Unit) 0 :=
  { tetrahedron with
    orient := topOrient tetrahedron.label 0 fun _ => 1
    orient_eq_one := topOrient_eq_one _ _ _ }

theorem coherence_separates_tetrahedra :
    (∀ f x, tetrahedron.label f = some x → f.card = x.1 →
      ∃ a b, a ≠ b ∧ (∀ d, (d ∉ f ∧ tetrahedron.label (insert d f) = some x) ↔ d = a ∨ d = b) ∧
        tetrahedron.orient (insert b f) * shuffleSign f {b} =
          -(tetrahedron.orient (insert a f) * shuffleSign f {a})) ∧
    positiveTetrahedron.label = tetrahedron.label ∧
    ¬ ∃ a b, a ≠ b ∧ (∀ d, (d ∉ ({0, 2} : Finset ℕ) ∧
        positiveTetrahedron.label (insert d {0, 2}) = some ⟨2, ()⟩) ↔ d = a ∨ d = b) ∧
      positiveTetrahedron.orient (insert b {0, 2}) * shuffleSign {0, 2} {b} =
        -(positiveTetrahedron.orient (insert a {0, 2}) * shuffleSign {0, 2} {a}) := by
  refine ⟨fun f x hf hc => ?_, rfl, ?_⟩
  · obtain ⟨a, b, hab, hall, hs⟩ :=
      isClosedFacets_empty.joinSphere 0 (⟨2, ()⟩ : Σ _ : Fin 3, Unit) 1 f x hf (by simpa using hc)
    rw [cofaceSign_eq, cofaceSign_eq] at hs
    exact ⟨a, b, hab, fun d => (show _ ↔ _ from by rw [← hf]; rfl).trans (hall d), hs⟩
  rintro ⟨a, b, -, hall, hs⟩
  have key : ∀ d, d ∉ ({0, 2} : Finset ℕ) →
      tetrahedron.label (insert d {0, 2}) = some ⟨2, ()⟩ → d = 4 ∨ d = 6 := by
    intro d hd hl
    obtain ⟨-, hE, -, ⟨hO, -⟩ | ⟨-, h⟩⟩ := label_joinSphere_eq hl
    · have h := subset_of_parts hE.1 hO.le (mem_insert_self d {0, 2})
      obtain ⟨m, hm, rfl⟩ := mem_image.1 ((mem_union.1 h).resolve_right (by simp))
      have := mem_range.1 hm
      simp only [mem_insert, mem_singleton] at hd
      change m < 4 at this
      omega
    · exact absurd h (Option.some_ne_none _).symm
  have hval : ∀ d, d = a ∨ d = b →
      positiveTetrahedron.orient (insert d {0, 2}) * shuffleSign {0, 2} {d} = 1 := by
    intro d hd
    obtain ⟨hd, hl⟩ := (hall d).2 hd
    rcases key d hd hl with rfl | rfl <;> decide
  rw [hval a (Or.inl rfl), hval b (Or.inr rfl)] at hs
  exact absurd hs (by decide)

theorem positive_tetrahedron_not_modelled :
    ∀ adj : ∀ i : Fin 2, Unit → ℤˣ → Class (fun _ : Fin 3 => Unit) (i + 1),
      (∀ i y ε, ∃ S, Class.mk S = adj i y ε ∧ IsDefectSphere adj (i := i) S) →
        ¬ ∀ v ∈ positiveTetrahedron.vertices, IsModelledAt adj positiveTetrahedron v := by
  intro adj hadj hP
  have hlabel : positiveTetrahedron.label {0, 2} = some ⟨2, ()⟩ := by decide
  obtain ⟨a, b, hab, hall, hs⟩ :=
    isClosedFacets_of_isModelledAt hadj positiveTetrahedron hP {0, 2} _ hlabel (by decide)
  rw [cofaceSign_eq, cofaceSign_eq] at hs
  exact coherence_separates_tetrahedra.2.2
    ⟨a, b, hab, fun d => (show _ ↔ _ from by rw [← hlabel]; rfl).trans (hall d), hs⟩

/-- **The realisation is Mathlib's.**  The simplices of a complex are a finite abstract simplicial
complex of Mathlib, and the points of its realisation are those of Mathlib's realisation of it. -/
theorem realisation_of_faces : ∀ (n c : ℕ) (L : Fin (n + 1) → Type) (P : StratifiedComplex L c),
    ∃ K : PreAbstractSimplicialComplex ℕ, K.faces = P.faces ∧ K.faces.Finite ∧
      (⇑) '' (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space = P.points := by
  intro n c L P
  refine ⟨⟨P.faces, fun s hs => ⟨nonempty_of_mem_faces hs, fun t hts ht =>
    P.isSome_of_subset hs hts ht⟩⟩, rfl, P.finite_faces, Set.ext fun w => ⟨?_, fun hw => ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    let C : Set (ℕ →₀ ℝ) := {y | (∀ v, 0 ≤ y v) ∧ (∀ v ∉ s, y v = 0) ∧ ∑ v ∈ s, y v = 1}
    have hC : Convex ℝ C := by
      rintro y ⟨hy0, hys, hy1⟩ z ⟨hz0, hzs, hz1⟩ a b ha hb hab
      refine ⟨fun v => ?_, fun v hv => by simp [hys v hv, hzs v hv], ?_⟩
      · simpa using add_nonneg (mul_nonneg ha (hy0 v)) (mul_nonneg hb (hz0 v))
      · simp [sum_add_distrib, ← mul_sum, hy1, hz1, hab]
    have hsC : ∀ y ∈ s.image fun i => Finsupp.single i (1 : ℝ), y ∈ C := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
      · rw [Finsupp.single_apply]
        split_ifs <;> norm_num
      · exact Finsupp.single_eq_of_ne (by rintro rfl; exact hv hi)
      · simp [Finsupp.single_apply, hi]
    obtain ⟨h0, hs', h1⟩ := convexHull_min hsC hC hx
    exact mem_points_of_mem_faces hs h0 hs' h1
  · obtain ⟨h0, -, hs, -⟩ := id hw
    have hout : ∀ v ∉ P.support w, w v = 0 := fun v hv =>
      eq_zero_of_support_subset (⟨w, hw⟩ : P.Space) subset_rfl hv
    refine ⟨Finsupp.onFinset (P.support w) w fun v hv => by_contra fun h => hv (hout v h),
      Geometry.SimplicialComplex.mem_space_iff.2 ⟨_, ⟨P.support w, hs, rfl⟩, ?_⟩, rfl⟩
    have hx : Finsupp.onFinset (P.support w) w (fun v hv => by_contra fun h => hv (hout v h)) =
        ∑ v ∈ P.support w, w v • Finsupp.single v (1 : ℝ) := by
      ext u
      by_cases hu : u ∈ P.support w <;> simp [Finsupp.single_apply, hu, hout]
    rw [hx]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => h0 v)
      (sum_eq_one P ⟨w, hw⟩ (filter_subset _ _) subset_rfl) fun v hv =>
        subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ hv))

open Classical in
/-- Every finite abstract simplicial complex on vertices in `ℕ` is the complex of the simplices of
a complex with the bulk label only. -/
theorem exists_bulk_complex : ∀ (n : ℕ) (K : PreAbstractSimplicialComplex ℕ), K.faces.Finite →
    (∀ s ∈ K.faces, s.card ≤ n + 1) →
      ∃ P : StratifiedComplex (bulkLabels.{0} n) 0, P.faces = K.faces := by
  intro n K hfin hdim
  have hl : ∀ s, (if s ∈ K.faces then some (⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ : Σ i, bulkLabels.{0} n i)
      else none).isSome ↔ s ∈ K.faces := fun s => by split_ifs with h <;> simp [h]
  refine ⟨{ label := fun s => if s ∈ K.faces then some ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ else none
            label_empty := if_neg fun h => (K.isRelLowerSet_faces h).1.ne_empty rfl
            finite_faces := hfin.subset fun s hs => (hl s).1 hs
            isSome_of_subset := fun s t hs hts ht =>
              (hl t).2 ((K.isRelLowerSet_faces ((hl s).1 hs)).2 hts ht)
            card_le := fun s x hx => ?_
            orient := fun _ => 1
            orient_eq_one := fun _ _ => rfl }, Set.ext hl⟩
  split_ifs at hx with h
  obtain rfl := Option.some_inj.1 hx
  exact hdim s h

end DefectTQFT.ComplexSanity

end
