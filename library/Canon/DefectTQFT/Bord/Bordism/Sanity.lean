import Canon.DefectTQFT.Bord.Bordism
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Bord.Examples.Bordisms
import Canon.Lemmas.DefectTQFT.Bord.Examples.LineCircle
import Canon.Lemmas.DefectTQFT.Bord.Validity
import Canon.Lemmas.DefectTQFT.Bord.CategoryLaws
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.DefectTQFT.Bord.SignCount

/-!
# Tests for decorated manifolds, bordisms and their equivalence

* Examples: signed points in phases, the circle, the wall between two phases as a bordism of a
  point to a point, the cylinder on any object.
* Non-examples: a one-manifold with a free end, a wall of the wrong sign, ends of the wrong
  orientation, a circle through a line with the two sides of the line exchanged.
* In dimension one every finite set of signed labelled points is an object, whatever the data, and
  a bordism keeps their number, counted with signs.
* The prisms over an edge are oriented as the product with the interval, the interval last.
* Gluing joins the ends through a cylinder, keeps both parts with their orientations, is associative
  and has the cylinder as unit up to isomorphism relative to the ends or equivalence; it respects
  equivalence and its class is the composite in the category of bordisms.
* Equivalence: stacked cylinders are equivalent to one cylinder; two cylinders on two like points
  that join them differently are neither isomorphic relative to the ends nor equivalent, although
  their complexes are the same.
-/

noncomputable section

open Finset

namespace DefectTQFT.BordismSanity

open StratifiedComplex Witness

theorem signed_points_are_objects : ∀ (s : Finset ℕ) (b : ℕ → Bool) (o : ℕ → ℤˣ),
    ∃ M : DefectObj wallData, ∀ v ∈ s,
      M.complex.label {v} = some (phase (b v)) ∧ M.complex.orient {v} = o v :=
  fun s b o => ⟨pointsObj s b o, fun _ hv => ⟨label_dots (n := 1) (L := wallLabel) hv,
    orient_dots (n := 1) (L := wallLabel) hv⟩⟩

theorem circle_is_object :
    ∃ M : DefectObj (DefectData.closed.{0} 2), M.complex.vertices = {0, 1, 2} := by
  refine ⟨circle, Set.ext fun v => ?_⟩
  change (if {v} ∈ circleFaces then _ else none : Option (Σ i, bulkLabels.{0} 2 i)).isSome ↔ _
  by_cases h : ({v} : Finset ℕ) ∈ circleFaces
  · rw [if_pos h]
    simp only [circleFaces, mem_insert, mem_singleton] at h
    refine iff_of_true rfl ?_
    rcases h with h | h | h | h | h | h <;>
      first | (simp [singleton_injective h]) | (simpa using congrArg card h)
  · rw [if_neg h]
    refine iff_of_false (by simp) ?_
    rintro (rfl | rfl | rfl) <;> exact h (by decide)

theorem no_free_ends :
    ∀ (D : DefectData.{0} 2) (M : DefectObj D) (v w : ℕ) (y : D.Label (Fin.last 2)),
      M.complex.label {v} = some ⟨Fin.last 2, y⟩ →
      (∀ u ∈ (M.complex.link v).vertices, u = w) → False := by
  intro D M v w y hy hw
  obtain ⟨x, o, hx, -, ⟨-, -, he⟩ | ⟨i, z, δ, S, hxz, -⟩⟩ :=
    M.isModelled v (show (M.complex.label {v}).isSome by rw [hy]; rfl)
  · obtain rfl : x = ⟨Fin.last 2, y⟩ := Option.some_inj.1 (hx.symm.trans hy)
    obtain ⟨h0, h2, e0, e2⟩ := joinSphere_pair (L := D.Label) y o (StratifiedComplex.empty _ _)
    obtain ⟨a, ha, hao⟩ := exists_of_equivalent (equivalence_equivalent.symm he) h0
    obtain ⟨b, hb, hbo⟩ := exists_of_equivalent (equivalence_equivalent.symm he) h2
    have hmem : ∀ u z, (M.complex.link v).label {u} = some z → u = w := fun u z h => hw u (by
      change ((M.complex.link v).label {u}).isSome
      rw [h]; rfl)
    rw [hmem a _ ha] at hao
    rw [hmem b _ hb] at hbo
    have := e0.symm.trans (hao.symm.trans (hbo.trans e2))
    rcases Int.units_eq_one_or o with rfl | rfl <;> simp at this
  · obtain rfl : x = ⟨Fin.last 2, y⟩ := Option.some_inj.1 (hx.symm.trans hy)
    have h := congrArg (fun z => (z.1 : ℕ)) hxz
    simp only [Fin.val_last, Fin.val_castSucc] at h
    omega

theorem one_dimensional_objects : ∀ (D : DefectData.{0} 1) (P : StratifiedComplex D.Label 1),
    ∃ M : DefectObj D, M.complex = P :=
  fun D P => ⟨⟨P, fun _ hv => isModelledAt_of_shift_eq (n := 1) D.adjacency hv⟩, rfl⟩

theorem line_circle_is_object_iff : ∀ (L : Fin 3 → Type) (f₁ : L 1 → L 2 × L 2) (f₀ : L 0 → L 2)
    (x : L 1) (p q : L 2),
    (∃ M : DefectObj (planeData L f₁ f₀), M.complex = lineCircle x p q) ↔ f₁ x = (p, q) := by
  intro L f₁ f₀ x p q
  have hadj : (planeData L f₁ f₀).adjacency 1 x 1 =
      Class.mk (sidePair (m := 1) (f₁ x).1 (f₁ x).2) :=
    show (if (1 : ℤˣ) = 1 then Class.mk (sidePair (m := 1) (f₁ x).1 (f₁ x).2)
      else Class.mk (sidePair (m := 1) (f₁ x).2 (f₁ x).1)) = _ from if_pos rfl
  constructor
  · rintro ⟨M, hM⟩
    have h0 : (lineCircle x p q).label {0} = some ⟨1, x⟩ := (label_lineCircle x p q).1
    have hv : (0 : ℕ) ∈ M.complex.vertices := by
      rw [hM]
      show ((lineCircle x p q).label {0}).isSome
      rw [h0]; rfl
    have h := M.isModelled 0 hv
    rw [hM] at h
    obtain ⟨rfl, rfl⟩ := sides_of_isModelledAt x p q _ hadj h
    rfl
  · intro h
    obtain rfl : p = (f₁ x).1 := (congrArg Prod.fst h).symm
    obtain rfl : q = (f₁ x).2 := (congrArg Prod.snd h).symm
    exact ⟨⟨lineCircle x (f₁ x).1 (f₁ x).2, fun _ hv => isModelledAt_lineCircle x _ hadj hv⟩, rfl⟩

theorem crossing_isBordism :
    ∃ W : DefectBordism (wallObj false 1) (wallObj true 1),
      W.complex = crossing false true 1 ∧ W.inMap 0 = 1 ∧ W.outMap 0 = 3 :=
  ⟨crossingBordism, rfl, rfl, rfl⟩

theorem crossing_fits :
    ∀ (M N : DefectObj wallData) (W : DefectBordism M N) (p q b b' : Bool) (ε o o' : ℤˣ),
      M.complex = dots (n := 1) wallLabel {0} (fun _ => wallPhase b) (fun _ => o) →
      N.complex = dots (n := 1) wallLabel {0} (fun _ => wallPhase b') (fun _ => o') →
      W.complex = crossing p q ε → W.inMap 0 = 1 → W.outMap 0 = 3 →
      (b = p ∧ b' = q ∧ o = 1 ∧ o' = 1) ∧
        ((ε = 1 ∧ p = false ∧ q = true) ∨ (ε = -1 ∧ p = true ∧ q = false)) := by
  intro M N W p q b b' ε o o' hM hN hW hi ho
  obtain ⟨⟨l1, o1, v1⟩, ⟨l3, o3, v3⟩⟩ := link_crossing_end p q ε
  have h0M : (0 : ℕ) ∈ M.complex.vertices := by
    rw [hM]; exact mem_vertices_dots.2 (mem_singleton_self 0)
  have h0N : (0 : ℕ) ∈ N.complex.vertices := by
    rw [hN]; exact mem_vertices_dots.2 (mem_singleton_self 0)
  have key : ∀ (a : ℕ) (c : Bool) (s κ : ℤˣ) (d : Bool) (σ : ℤˣ),
      ((crossing p q ε).link a).label {2} = some (phase d) →
      ((crossing p q ε).link a).orient {2} = σ →
      Equivalent ((crossing p q ε).link a)
        ((dots (n := 1) wallLabel {0} (fun _ => wallPhase c) fun _ => s).endCone 0 κ) →
      c = d ∧ κ * s = σ := by
    intro a c s κ d σ hl hs he
    obtain ⟨hcl, hco, hcv⟩ := endCone_point c s κ
    obtain ⟨w, hw, hwo⟩ := exists_of_equivalent he hl
    obtain rfl : w = 0 := hcv w (by
      change (StratifiedComplex.label _ {w}).isSome
      rw [hw]; rfl)
    exact ⟨phase_injective (Option.some_inj.1 (hcl.symm.trans hw)),
      hco.symm.trans (hwo.trans hs)⟩
  obtain ⟨e, -⟩ := W.cone_in 0 h0M
  obtain ⟨e', -⟩ := W.cone_out 0 h0N
  have k1 : Equivalent ((crossing p q ε).link 1)
      ((dots (n := 1) wallLabel {0} (fun _ => wallPhase b) fun _ => o).endCone 0 (-1)) := by
    have h : Equivalent (W.complex.link (W.inMap 0)) (M.complex.endCone 0 (-1)) := ⟨e⟩
    rwa [hW, hi, hM] at h
  have k3 : Equivalent ((crossing p q ε).link 3)
      ((dots (n := 1) wallLabel {0} (fun _ => wallPhase b') fun _ => o').endCone 0 1) := by
    have h : Equivalent (W.complex.link (W.outMap 0)) (N.complex.endCone 0 1) := ⟨e'⟩
    rwa [hW, ho, hN] at h
  obtain ⟨hb, ho1⟩ := key 1 b o (-1) p (-1) l1 o1 k1
  obtain ⟨hb', ho3⟩ := key 3 b' o' 1 q 1 l3 o3 k3
  refine ⟨⟨hb, hb', by simpa using ho1, by simpa using ho3⟩, ?_⟩
  have hM0 : ∀ v ∈ M.complex.vertices, v = 0 := fun v hv => by
    rw [hM] at hv
    exact mem_singleton.1 (mem_vertices_dots.1 hv)
  have hN0 : ∀ v ∈ N.complex.vertices, v = 0 := fun v hv => by
    rw [hN] at hv
    exact mem_singleton.1 (mem_vertices_dots.1 hv)
  have h := W.isModelled 2 (by rw [hW]; exact mem_vertices_segment.2 (Or.inr (Or.inl rfl)))
    (by rintro ⟨v, hv, h⟩; rw [hM0 v hv, hi] at h; omega)
    (by rintro ⟨v, hv, h⟩; rw [hN0 v hv, ho] at h; omega)
  rw [hW] at h
  exact (isModelledAt_crossing_iff p q ε).1 h

/-- In dimension one a bordism keeps the number of points, counted with their signs. -/
theorem signed_points_preserved :
    ∀ (D : DefectData.{0} 1) (M N : DefectObj D), Nonempty (DefectBordism M N) →
      ∑ v ∈ M.complex.vertexFinset, (M.complex.orient {v} : ℤ) =
        ∑ v ∈ N.complex.vertexFinset, (N.complex.orient {v} : ℤ) :=
  fun _ _ _ ⟨W⟩ => W.sum_orient_eq

theorem cylinder_isBordism : ∀ (n : ℕ) (D : DefectData.{0} n) (M : DefectObj D),
    ∃ W : DefectBordism M M, W.toPrebordism = Prebordism.cylinder M := by
  intro n D M
  have h := Prebordism.isDecorated_cylinder M
  exact ⟨⟨(Prebordism.cylinder M).complex, (Prebordism.cylinder M).inMap,
    (Prebordism.cylinder M).outMap, h.injOn_in, h.injOn_out, h.label_in, h.label_out,
    h.disjoint_ends, h.isModelled, h.cone_in, h.cone_out⟩, rfl⟩

theorem stacked_cylinders_equivalent : ∀ (n : ℕ) (D : DefectData.{0} n) (M : DefectObj D)
    (W W' : DefectBordism M M),
    W.toPrebordism = (Prebordism.cylinder M).comp (Prebordism.cylinder M) →
    W'.toPrebordism = Prebordism.cylinder M → W.Equivalent W' := by
  intro n D M W W' hW hW'
  have hc := Prebordism.hasEnds_cylinder M
  change W.toPrebordism.CollarEquiv W'.toPrebordism
  rw [hW, hW']
  exact Prebordism.cylinder_comp_collarEquiv hc

theorem equivalent_equivalence : ∀ (n : ℕ) (D : DefectData.{0} n) (M N : DefectObj D),
    Equivalence (DefectBordism.Equivalent (M := M) (N := N)) :=
  fun _ _ _ _ =>
    ⟨fun W => Prebordism.CollarEquiv.refl (Prebordism.isDecorated_toPrebordism W).toHasEnds,
      fun h => Prebordism.IsoRelEnds.symm h, fun h h' => Prebordism.IsoRelEnds.trans h h'⟩

theorem cylinder_orientation :
    ∀ (M : DefectObj wallData) (o : ℤˣ),
      M.complex = dots (n := 1) wallLabel {0} (fun _ => wallPhase false) (fun _ => o) →
      (Prebordism.cylinder M).complex.orient {0, 1} = o ∧
        (Prebordism.cylinder M).complex.orient {1, 2} = o := by
  intro M o hM
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, ∀ q ∈ s, p % 3 ≤ q % 3 + 1) ∧
      (∀ p ∈ s, ∀ q ∈ s, p % 3 < q % 3 → p / 3 ≤ q / 3) → s.image (· / 3) = {0} → s.card = 2 →
      (Prebordism.prism M.complex).orient s =
        o * (-1) ^ ((s.filter fun p => ∃ q ∈ s, q % 3 < p % 3).card + 1) := by
    intro s hs hi hc
    have hl : (Prebordism.prism M.complex).label s = some (phase false) := by
      change Prebordism.prismLabel M.complex s = _
      rw [Prebordism.prismLabel, if_pos hs, hi, hM, label_dots (by simp)]
    have htop : (Prebordism.prism M.complex).IsTop s := ⟨phase false, hl, by rw [hc]; rfl⟩
    rw [show (Prebordism.prism M.complex).orient s = M.complex.orient (s.image (· / 3)) *
      (-1) ^ ((s.filter fun p => ∃ q ∈ s, q % 3 < p % 3).card + 1) from if_pos htop,
      hi, hM, orient_dots (by simp)]
  constructor
  · refine (key {0, 1} (by decide) (by decide) (by decide)).trans ?_
    rw [show (({0, 1} : Finset ℕ).filter fun p => ∃ q ∈ ({0, 1} : Finset ℕ), q % 3 < p % 3).card = 1
      by decide]
    simp
  · refine (key {1, 2} (by decide) (by decide) (by decide)).trans ?_
    rw [show (({1, 2} : Finset ℕ).filter fun p => ∃ q ∈ ({1, 2} : Finset ℕ), q % 3 < p % 3).card = 1
      by decide]
    simp

theorem cylinder_edge_orientation :
    ∀ M : DefectObj (DefectData.closed.{0} 2), M.complex = circleComplex →
      (Prebordism.cylinder M).complex.orient {0, 1, 4} = -1 ∧
        (Prebordism.cylinder M).complex.orient {0, 3, 4} = 1 := by
  intro M hM
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, ∀ q ∈ s, p % 3 ≤ q % 3 + 1) ∧
      (∀ p ∈ s, ∀ q ∈ s, p % 3 < q % 3 → p / 3 ≤ q / 3) → s.image (· / 3) = {0, 1} → s.card = 3 →
      (Prebordism.prism M.complex).orient s =
        (-1) ^ ((s.filter fun p => ∃ q ∈ s, q % 3 < p % 3).card + 1) := by
    intro s hs hi hc
    have hC : circleComplex.label {0, 1} = some ⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩ := by
      simp only [circleComplex]
      rw [if_pos (show ({0, 1} : Finset ℕ) ∈ circleFaces by decide)]
    have hM' : M.complex.label {0, 1} = some ⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩ := by
      rw [hM]
      exact hC
    have hl : (Prebordism.prism M.complex).label s = some ⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩ := by
      change Prebordism.prismLabel M.complex s = _
      rw [Prebordism.prismLabel, if_pos hs, hi, hM']
    have htop : (Prebordism.prism M.complex).IsTop s := ⟨_, hl, by rw [hc]; rfl⟩
    have ho : M.complex.orient {0, 1} = 1 := by
      rw [hM]
      have htop' : circleComplex.IsTop {0, 1} := ⟨_, hC, rfl⟩
      change topOrient circleComplex.label 1 circleSign {0, 1} = 1
      unfold topOrient
      rw [if_pos (show ∃ x, circleComplex.label {0, 1} = some x ∧ _ from htop')]
      decide
    rw [show (Prebordism.prism M.complex).orient s = M.complex.orient (s.image (· / 3)) *
      (-1) ^ ((s.filter fun p => ∃ q ∈ s, q % 3 < p % 3).card + 1) from if_pos htop, hi, ho,
      one_mul]
  constructor
  · refine (key {0, 1, 4} (by decide) (by decide) (by decide)).trans ?_
    decide
  · refine (key {0, 3, 4} (by decide) (by decide) (by decide)).trans ?_
    decide

theorem swap_not_isoRelEnds :
    ∀ M : DefectObj wallData,
      M.complex = dots (n := 1) wallLabel {0, 1} (fun _ => wallPhase false) (fun _ => 1) →
      ¬ Prebordism.IsoRelEnds
        (Prebordism.mk (Prebordism.prism M.complex) (fun v => 3 * v) (fun v => 3 * v + 2) :
          Prebordism M M)
        (Prebordism.mk (Prebordism.prism M.complex) (fun v => 3 * v)
          fun v => 3 * (1 - v) + 2) := by
  rintro M hM ⟨e, hin, hout⟩
  have hv : ∀ v ∈ M.complex.vertices, v = 0 ∨ v = 1 := fun v h => by
    rw [hM] at h
    simpa using mem_vertices_dots.1 h
  have h0 : ({0} : Finset ℕ) ∈ M.complex.faces := by
    rw [hM]
    exact mem_vertices_dots.2 (by simp)
  have hedge : ∀ t, t = 0 ∨ t = 1 → ({t, t + 1} : Finset ℕ) ∈
      (Prebordism.prism M.complex).faces := fun t ht => by
    change (Prebordism.prismLabel M.complex _).isSome
    have h2 : (({t, t + 1} : Finset ℕ).image (· / 3)) = {0} := by
      rcases ht with rfl | rfl <;> decide
    rw [Prebordism.prismLabel, if_pos (by rcases ht with rfl | rfl <;> decide), h2]
    exact h0
  -- `φ` is `1` on the strand of `0` and `0` on that of `1`
  let φ : (ℕ → ℝ) → ℝ := fun w => w 0 + w 1 + w 2
  have h01 : ∀ y : (Prebordism.prism M.complex).Space, φ y.1 = 0 ∨ φ y.1 = 1 := by
    intro y
    set s := (Prebordism.prism M.complex).support y.1
    have hs : s ∈ (Prebordism.prism M.complex).faces := y.2.2.2.1
    have hs' := hs
    change (Prebordism.prismLabel M.complex s).isSome at hs'
    unfold Prebordism.prismLabel at hs'
    split_ifs at hs' with h
    · obtain ⟨v, hvs⟩ := exists_eq_singleton (n := 1) (L := wallData.Label) hs'
      have hdiv : ∀ p ∈ s, p / 3 = v := fun p hp =>
        mem_singleton.1 (hvs ▸ mem_image_of_mem (· / 3) hp)
      have hout : ∀ p, p ∉ s → y.1 p = 0 := fun p hp =>
        eq_zero_of_support_subset y subset_rfl hp
      rcases Nat.eq_zero_or_pos v with rfl | hpos
      · right
        have hsub : s ⊆ ({0, 1, 2} : Finset ℕ) := fun p hp => by
          have := hdiv p hp
          simp only [mem_insert, mem_singleton]
          omega
        have h1 := sum_eq_one (Prebordism.prism M.complex) y (s := s)
          (filter_subset _ _) subset_rfl
        rw [sum_subset hsub fun p _ hp => hout p hp, sum_insert (by decide),
          sum_insert (by decide), sum_singleton] at h1
        change y.1 0 + y.1 1 + y.1 2 = 1
        linarith
      · left
        have hz : ∀ p < 3, y.1 p = 0 := fun p hp => hout p fun h => by
          have := hdiv p h
          omega
        change y.1 0 + y.1 1 + y.1 2 = 0
        rw [hz 0 (by omega), hz 1 (by omega), hz 2 (by omega)]
        norm_num
    · simp at hs'
  have hφ : Continuous φ := by fun_prop
  have hpt : ∀ a : ℕ, a < 3 → Pi.single a 1 ∈ (Prebordism.prism M.complex).points := fun a ha => by
    refine mem_points_of_mem_faces (s := {a})
      (mem_vertices_of_mem (hedge (if a = 2 then 1 else 0) (by split_ifs <;> simp)) ?_)
      (fun v => by by_cases h : v = a <;> simp [h])
      (fun v hv => by simp [Finset.notMem_singleton.1 hv]) (by simp)
    split_ifs <;> simp only [mem_insert, mem_singleton] <;> omega
  let P : ∀ a, a < 3 → (Prebordism.prism M.complex).Space := fun a ha => ⟨_, hpt a ha⟩
  have c1 := value_eq_of_edge e (by omega : (0 : ℕ) ≠ 0 + 1) (hedge 0 (Or.inl rfl)) φ hφ h01
    (x := P 0 (by omega)) (y := P 1 (by omega)) rfl rfl
  have c2 := value_eq_of_edge e (by omega : (1 : ℕ) ≠ 1 + 1) (hedge 1 (Or.inr rfl)) φ hφ h01
    (x := P 1 (by omega)) (y := P 2 (by omega)) rfl rfl
  have hw : (∀ v, 0 ≤ (Pi.single 0 1 : ℕ → ℝ) v) ∧
      ∑ v ∈ ({0} : Finset ℕ), (Pi.single 0 1 : ℕ → ℝ) v = 1 :=
    ⟨fun v => by by_cases h : v = 0 <;> simp [h], by simp⟩
  have hmark : ∀ f : ℕ → ℕ, markPoint f {0} (Pi.single 0 1) = Pi.single (f 0) 1 := fun f => by
    funext p
    by_cases hp : f 0 = p
    · simp [markPoint, filter_singleton, hp]
    · simp [markPoint, filter_singleton, hp, Ne.symm hp]
  obtain ⟨x, hx, hx'⟩ := hin {0} h0 _ hw.1 hw.2
  obtain ⟨z, hz, hz'⟩ := hout {0} h0 _ hw.1 hw.2
  rw [hmark] at hx hx' hz hz'
  obtain rfl : x = P 0 (by omega) := Subtype.ext hx
  obtain rfl : z = P 2 (by omega) := Subtype.ext hz
  have c3 := c1.trans c2
  rw [hx', hz'] at c3
  simp [φ] at c3

theorem swap_not_equivalent :
    ∀ (M : DefectObj wallData) (W W' : DefectBordism M M),
      M.complex = dots (n := 1) wallLabel {0, 1} (fun _ => wallPhase false) (fun _ => 1) →
      W.complex = Prebordism.prism M.complex → (∀ v, W.inMap v = 3 * v) →
      (∀ v, W.outMap v = 3 * v + 2) →
      W'.complex = Prebordism.prism M.complex → (∀ v, W'.inMap v = 3 * v) →
      (∀ v, W'.outMap v = 3 * (1 - v) + 2) → ¬ W.Equivalent W' := by
  intro M W W' hM hc hi ho hc' hi' ho' h
  have hmem : ∀ v, v ∈ M.complex.vertices ↔ v = 0 ∨ v = 1 := fun v => by
    rw [hM]
    exact mem_vertices_dots.trans (by simp)
  let f : ℕ → ℕ := fun v => 1 - v
  have hf : Set.InjOn f M.complex.vertices := fun a ha b hb hab => by
    have := (hmem a).1 ha
    have := (hmem b).1 hb
    simp only [f] at hab
    omega
  have hN : M.complex = M.complex.map f := by
    refine eq_map hf (fun s hs => ?_) (fun t ht => ?_) fun s hs => ?_
    · obtain ⟨v, rfl⟩ := exists_eq_singleton (n := 1) hs
      rw [image_singleton, hM]
      rcases (hmem v).1 hs with rfl | rfl <;>
        rw [label_dots (by simp [f]), label_dots (by simp)]
    · obtain ⟨v, rfl⟩ := exists_eq_singleton (n := 1) ht
      refine ⟨{1 - v}, (hmem (1 - v)).2 (by omega), ?_⟩
      have := (hmem v).1 ht
      rw [image_singleton, singleton_inj]
      simp only [f]
      omega
    · obtain ⟨v, rfl⟩ := exists_eq_singleton (n := 1) hs.mem_faces
      rw [image_singleton, hM]
      rcases (hmem v).1 hs.mem_faces with rfl | rfl <;>
        rw [orient_dots (by simp [f]), orient_dots (by simp)] <;>
        simp [relabelSign, filter_singleton]
  have hC := Prebordism.hasEnds_cylinder M
  have hW : W.toPrebordism = Prebordism.cylinder M :=
    Prebordism.ext hc (funext hi) (funext ho)
  -- the second bordism reads the outgoing end of the cylinder through `f`
  have hW' : W'.toPrebordism.IsoRelEnds ((Prebordism.cylinder M).twistOut M f) := by
    refine Prebordism.isoRelEnds_of_eqOn (Prebordism.isDecorated_toPrebordism W').toHasEnds
      hc'.symm (fun v _ => (hi' v).symm) fun v hv => ?_
    have hex : ∃ a ∈ M.complex.vertices, f a = v :=
      ⟨1 - v, (hmem _).2 (by omega), by have := (hmem v).1 hv; simp only [f]; omega⟩
    have hinv : Function.invFunOn f M.complex.vertices v = 1 - v := by
      have := Function.invFunOn_eq hex
      have := (hmem _).1 (Function.invFunOn_mem hex)
      have := (hmem v).1 hv
      simp only [f] at *
      omega
    show 3 * Function.invFunOn f M.complex.vertices v + 2 = _
    rw [hinv]; exact (ho' v).symm
  have hsimp : (Prebordism.cylinder M).collared.IsoRelEnds (Prebordism.cylinder M) :=
    (Prebordism.IsoRelEnds.comp (hC.comp hC) hC hC hC
      (Prebordism.isoRelEnds_cylinder_comp_cylinder M) (.refl hC)).trans
      (Prebordism.isoRelEnds_cylinder_comp_cylinder M)
  have hT := hC.twistOut hf hN
  have h1 : (Prebordism.cylinder M).IsoRelEnds ((Prebordism.cylinder M).twistOut M f) := by
    refine hsimp.symm.trans ?_
    have h' : (Prebordism.cylinder M).CollarEquiv ((Prebordism.cylinder M).twistOut M f) :=
      (hW ▸ h : (Prebordism.cylinder M).CollarEquiv W'.toPrebordism).trans
        (Prebordism.CollarEquiv.of_iso (Prebordism.isDecorated_toPrebordism W').toHasEnds hT hW')
    have h'' : (Prebordism.cylinder M).collared.IsoRelEnds
        ((Prebordism.cylinder M).twistOut M f).collared := h'
    exact h''.trans ((Prebordism.isoRelEnds_collared_twistOut hC hf hN).trans
      (hsimp.twistOut hf hN))
  refine swap_not_isoRelEnds M hM (h1.trans ?_)
  refine Prebordism.isoRelEnds_of_eqOn hT rfl (fun _ _ => rfl) fun v hv => ?_
  have hex : ∃ a ∈ M.complex.vertices, f a = v :=
    ⟨1 - v, (hmem _).2 (by omega), by have := (hmem v).1 hv; simp only [f]; omega⟩
  show 3 * (1 - v) + 2 = 3 * Function.invFunOn f M.complex.vertices v + 2
  have := Function.invFunOn_eq hex
  have := (hmem _).1 (Function.invFunOn_mem hex)
  have := (hmem v).1 hv
  simp only [f] at *
  omega

theorem cylinder_vertices : ∀ (n : ℕ) (D : DefectData.{0} n) (M : DefectObj D) (p : ℕ),
    p ∈ (Prebordism.cylinder M).complex.vertices ↔ p / 3 ∈ M.complex.vertices :=
  fun _ _ _ _ => mem_vertices_prism

theorem gluing_joins_the_ends : ∀ M : DefectObj wallData,
    M.complex = dots (n := 1) wallLabel {0} (fun _ => wallPhase false) (fun _ => 1) →
    ((Prebordism.cylinder M).comp (Prebordism.cylinder M)).complex.label {1, 2} =
        some (phase false) ∧
      ((Prebordism.cylinder M).comp (Prebordism.cylinder M)).complex.label {1, 6} =
        some (phase false) := by
  intro M hM
  have hC := Prebordism.hasEnds_cylinder M
  have hmid := (Prebordism.subs_comp hC hC).2.1
  have hi := Prebordism.injOn_collarMap hC hC
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, ∀ q ∈ s, p % 3 ≤ q % 3 + 1) ∧
      (∀ p ∈ s, ∀ q ∈ s, p % 3 < q % 3 → p / 3 ≤ q / 3) → s.image (· / 3) = {0} →
      ((Prebordism.cylinder M).comp (Prebordism.cylinder M)).complex.label
        (s.image (Prebordism.collarMap (Prebordism.cylinder M) (Prebordism.cylinder M))) =
          some (phase false) := by
    intro s hs hd
    have hl : (Prebordism.prism M.complex).label s = some (phase false) := by
      change Prebordism.prismLabel M.complex s = _
      rw [Prebordism.prismLabel, if_pos hs, hd, hM, label_dots (by simp)]
    have hf : s ∈ (Prebordism.prism M.complex).faces := by rw [mem_faces, hl]; rfl
    rw [hmid.label_eq _ ((mem_faces_map hi).2 ⟨s, hf, rfl⟩),
      label_map_image hi (subset_vertexFinset hf), hl]
  exact ⟨key {1, 2} (by decide) (by decide), key {1, 0} (by decide) (by decide)⟩

theorem gluing_reaches_the_far_end : ∀ M : DefectObj wallData,
    M.complex = dots (n := 1) wallLabel {1} (fun _ => wallPhase false) (fun _ => 1) →
    ((Prebordism.cylinder M).comp (Prebordism.cylinder M)).complex.label {4, 11} =
        some (phase false) ∧
      ((Prebordism.cylinder M).comp (Prebordism.cylinder M)).complex.label {17} =
        some (phase false) := by
  intro M hM
  have hC := Prebordism.hasEnds_cylinder M
  have hmid := (Prebordism.subs_comp hC hC).2.1
  have hi := Prebordism.injOn_collarMap hC hC
  have hl : ∀ s : Finset ℕ, (∀ p ∈ s, ∀ q ∈ s, p % 3 ≤ q % 3 + 1) ∧
      (∀ p ∈ s, ∀ q ∈ s, p % 3 < q % 3 → p / 3 ≤ q / 3) → s.image (· / 3) = {1} →
      (Prebordism.prism M.complex).label s = some (phase false) := by
    intro s hs hd
    change Prebordism.prismLabel M.complex s = _
    rw [Prebordism.prismLabel, if_pos hs, hd, hM, label_dots (by simp)]
  constructor
  · have hf : ({4, 5} : Finset ℕ) ∈ (Prebordism.prism M.complex).faces := by
      rw [mem_faces, hl _ (by decide) (by decide)]; rfl
    have h := hmid.label_eq _ ((mem_faces_map hi).2 ⟨_, hf, rfl⟩)
    rw [label_map_image hi (subset_vertexFinset hf), hl _ (by decide) (by decide)] at h
    exact h
  · have hf : ({5} : Finset ℕ) ∈ (Prebordism.cylinder M).complex.faces := by
      change ({5} : Finset ℕ) ∈ (Prebordism.prism M.complex).faces
      rw [mem_faces, hl _ (by decide) (by decide)]; rfl
    exact (Prebordism.label_comp_right hC hC hf).trans (hl {5} (by decide) (by decide))

theorem gluing_keeps_both : ∀ (n : ℕ) (D : DefectData.{0} n) (M N P : DefectObj D)
    (W : DefectBordism M N) (V : DefectBordism N P) (s t : Finset ℕ),
    s ∈ W.complex.faces → t ∈ V.complex.faces →
    (W.toPrebordism.comp V.toPrebordism).complex.label (s.image (3 * ·)) = W.complex.label s ∧
      (W.toPrebordism.comp V.toPrebordism).complex.label (t.image (3 * · + 2)) =
        V.complex.label t :=
  fun _ _ _ _ _ W V _ _ hs ht =>
    ⟨Prebordism.label_comp_left (Prebordism.isDecorated_toPrebordism W).toHasEnds
        (Prebordism.isDecorated_toPrebordism V).toHasEnds hs,
      Prebordism.label_comp_right (Prebordism.isDecorated_toPrebordism W).toHasEnds
        (Prebordism.isDecorated_toPrebordism V).toHasEnds ht⟩

theorem gluing_gives_bordism : ∀ (n : ℕ) (D : DefectData.{0} n) (M N P : DefectObj D)
    (W : DefectBordism M N) (V : DefectBordism N P),
    ∃ U : DefectBordism M P, U.toPrebordism = W.toPrebordism.comp V.toPrebordism := by
  intro n D M N P W V
  have h := (Prebordism.isDecorated_toPrebordism W).comp (Prebordism.isDecorated_toPrebordism V)
  exact ⟨⟨(W.toPrebordism.comp V.toPrebordism).complex, (W.toPrebordism.comp V.toPrebordism).inMap,
    (W.toPrebordism.comp V.toPrebordism).outMap, h.injOn_in, h.injOn_out, h.label_in, h.label_out,
    h.disjoint_ends, h.isModelled, h.cone_in, h.cone_out⟩, rfl⟩

theorem gluing_keeps_orientation : ∀ M : DefectObj wallData,
    M.complex = dots (n := 1) wallLabel {1} (fun _ => wallPhase false) (fun _ => 1) →
    ((Prebordism.cylinder M).comp (Prebordism.cylinder M)).complex.orient {14, 17} = 1 := by
  intro M hM
  have hC := Prebordism.hasEnds_cylinder M
  have hs := (Prebordism.subs_comp hC hC).2.2
  have hl : (Prebordism.prism M.complex).label {4, 5} = some (phase false) := by
    change Prebordism.prismLabel M.complex ({4, 5} : Finset ℕ) = some (phase false)
    rw [Prebordism.prismLabel, if_pos (by decide),
      show ({4, 5} : Finset ℕ).image (· / 3) = {1} by decide, hM, label_dots (by simp)]
  have htop : (Prebordism.prism M.complex).IsTop {4, 5} := ⟨phase false, hl, rfl⟩
  have ho : (Prebordism.prism M.complex).orient {4, 5} = 1 := by
    rw [show (Prebordism.prism M.complex).orient {4, 5} = _ from if_pos htop,
      show ({4, 5} : Finset ℕ).image (· / 3) = {1} by decide, hM, orient_dots (by simp),
      show (({4, 5} : Finset ℕ).filter fun p => ∃ q ∈ ({4, 5} : Finset ℕ), q % 3 < p % 3).card = 1
        by decide]
    simp
  obtain ⟨hT, hor⟩ := orient_map_image (Prebordism.injOn_three_add_two _)
    (P := (Prebordism.prism M.complex)) htop
  have h := hs.orient_eq _ hT
  rw [show (Prebordism.cylinder M).complex = Prebordism.prism M.complex from rfl, hor, ho, show (({4, 5} : Finset ℕ).image fun v => 3 * v + 2) = {14, 17} by decide] at h
  rw [h, one_mul]
  decide

theorem gluing_class_is_composite : ∀ (n : ℕ) (D : DefectData.{0} n) (M N P : DefectObj D)
    (W : DefectBordism M N) (V : DefectBordism N P) (U : DefectBordism M P),
    U.toPrebordism = W.toPrebordism.comp V.toPrebordism →
    CategoryTheory.CategoryStruct.comp W.toHom V.toHom = U.toHom := by
  intro n D M N P W V U hU
  rw [DefectBordism.toHom_comp, DefectBordism.toHom_eq_toHom_iff]
  change (W.comp V).toPrebordism.CollarEquiv U.toPrebordism
  rw [hU]
  exact Prebordism.CollarEquiv.refl (W.hasEnds.comp V.hasEnds)

theorem gluing_respects_equivalence : ∀ (n : ℕ) (D : DefectData.{0} n) (M N P : DefectObj D)
    (W W' : DefectBordism M N) (V V' : DefectBordism N P), W.Equivalent W' → V.Equivalent V' →
    (W.toPrebordism.comp V.toPrebordism).CollarEquiv (W'.toPrebordism.comp V'.toPrebordism) :=
  fun _ _ _ _ _ W W' V V' h h' =>
    Prebordism.CollarEquiv.comp W.hasEnds W'.hasEnds V.hasEnds V'.hasEnds h h'

theorem gluing_assoc : ∀ (n : ℕ) (D : DefectData.{0} n) (M N P Q : DefectObj D)
    (W : DefectBordism M N) (V : DefectBordism N P) (U : DefectBordism P Q),
    ((W.toPrebordism.comp V.toPrebordism).comp U.toPrebordism).IsoRelEnds
      (W.toPrebordism.comp (V.toPrebordism.comp U.toPrebordism)) :=
  fun _ _ _ _ _ _ W V U => Prebordism.isoRelEnds_comp_assoc
    (Prebordism.isDecorated_toPrebordism W).toHasEnds
    (Prebordism.isDecorated_toPrebordism V).toHasEnds
    (Prebordism.isDecorated_toPrebordism U).toHasEnds

theorem gluing_unit : ∀ (n : ℕ) (D : DefectData.{0} n) (M N : DefectObj D)
    (W : DefectBordism M N),
    ((Prebordism.cylinder M).comp W.toPrebordism).CollarEquiv W.toPrebordism ∧
      (W.toPrebordism.comp (Prebordism.cylinder N)).CollarEquiv W.toPrebordism :=
  fun _ _ _ _ W => ⟨Prebordism.cylinder_comp_collarEquiv
      (Prebordism.isDecorated_toPrebordism W).toHasEnds,
    Prebordism.comp_cylinder_collarEquiv (Prebordism.isDecorated_toPrebordism W).toHasEnds⟩

end DefectTQFT.BordismSanity

end
