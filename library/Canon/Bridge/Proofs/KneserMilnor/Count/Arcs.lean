/-
Arcs of the zeros of one transverse function on the triangles of a complex.
-/
import Canon.Bridge.Proofs.KneserMilnor.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Traces
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.TraceOrder
import Mathlib.Logic.Relation

/-!
# Arcs and corners of one normal trace

The zeros of a transverse function on a triangle that reach the sides are arcs joining two
sides, and normal arcs are nested at each corner.  A connected set covered by finitely many
closed sets links these sets through their meetings.

* `KneserMilnor.existsUnique_partner`, `KneserMilnor.exists_arc`.
* `KneserMilnor.partner_mem_side`, `KneserMilnor.partner_between`.
* `KneserMilnor.reflTransGen_of_isPreconnected`.
-/

open Set Metric Topology Geometry Canon Canon.Chartwise
open scoped unitInterval

noncomputable section

namespace KneserMilnor

/-- The closed sets of a finite cover of a preconnected set are linked by their meetings in it. -/
theorem reflTransGen_of_isPreconnected {X ι : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsPreconnected M) {A : Set ι} (hA : A.Finite) {F : ι → Set X}
    (hF : ∀ i ∈ A, IsClosed (F i)) (hcov : M ⊆ ⋃ i ∈ A, F i) {R : ι → ι → Prop}
    (hR : ∀ i ∈ A, ∀ j ∈ A, (M ∩ (F i ∩ F j)).Nonempty → R i j) {i j : ι} (hi : i ∈ A)
    (hj : j ∈ A) (hiM : (M ∩ F i).Nonempty) (hjM : (M ∩ F j).Nonempty) :
    Relation.ReflTransGen R i j := by
  by_contra hij
  set G := {k ∈ A | Relation.ReflTransGen R i k}
  have hcl : ∀ B ⊆ A, IsClosed (⋃ k ∈ B, F k) := fun B hB =>
    (hA.subset hB).isClosed_biUnion fun k hk => hF k (hB hk)
  obtain ⟨z, hzM, hz, hz'⟩ := isPreconnected_closed_iff.1 hM _ _
    (hcl G (sep_subset _ _)) (hcl (A \ G) sdiff_subset) (fun z hz => by
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 (hcov hz)
      by_cases hkG : k ∈ G
      exacts [.inl (mem_biUnion hkG hzk), .inr (mem_biUnion ⟨hk, hkG⟩ hzk)])
    (hiM.mono (inter_subset_inter_right _ (subset_biUnion_of_mem ⟨hi, .refl⟩)))
    (hjM.mono (inter_subset_inter_right _ (subset_biUnion_of_mem ⟨hj, fun hjG => hij hjG.2⟩)))
  obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz
  obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hz'
  exact hl.2 ⟨hl.1, hk.2.tail (hR k hk.1 l hl.1 ⟨z, hzM, hzk, hzl⟩)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {f : E → ℝ} {s : Finset E}

omit [FiniteDimensional ℝ E] in
/-- The points of the sides of a triangle are those of the segments of two of its vertices. -/
theorem exists_side_iff (h3 : s.card = 3) (z : E) :
    (∃ p ∈ s, z ∈ convexHull ℝ (↑(s.erase p) : Set E)) ↔
      ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ z ∈ segment ℝ p q := by
  constructor
  · rintro ⟨v, hv, hz⟩
    obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.1
      (show (s.erase v).card = 2 by rw [Finset.card_erase_of_mem hv, h3])
    rw [he, Finset.coe_pair, convexHull_pair] at hz
    exact ⟨p, Finset.mem_of_mem_erase (he.symm ▸ Finset.mem_insert_self p {q} : p ∈ s.erase v),
      q, Finset.mem_of_mem_erase
        (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q) : q ∈ s.erase v),
      hpq, hz⟩
  · rintro ⟨p, hp, q, hq, hpq, hz⟩
    obtain ⟨r, hr, hr'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({p, q} : Finset E).card < s.card by
        rw [h3, Finset.card_pair hpq]; norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
    refine ⟨r, hr, segment_subset_convexHull (Finset.mem_coe.2 (Finset.mem_erase.2
      ⟨Ne.symm hr'.1, hp⟩)) (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨Ne.symm hr'.2, hq⟩)) hz⟩

omit [FiniteDimensional ℝ E] in
/-- The three segments of a triangle. -/
private theorem segment_cases {p q r u v z : E}
    (hu : u ∈ ({p, q, r} : Finset E))
    (hv : v ∈ ({p, q, r} : Finset E)) (huv : u ≠ v)
    (hz : z ∈ segment ℝ u v) :
    z ∈ segment ℝ p q ∨ z ∈ segment ℝ q r ∨ z ∈ segment ℝ p r := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have hz' : z ∈ segment ℝ v u := segment_symm ℝ u v ▸ hz
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> subst hu hv <;>
    first
      | exact absurd rfl huv
      | exact Or.inl hz
      | exact Or.inl hz'
      | exact Or.inr (Or.inl hz)
      | exact Or.inr (Or.inl hz')
      | exact Or.inr (Or.inr hz)
      | exact Or.inr (Or.inr hz')

omit [FiniteDimensional ℝ E] in
/-- An edge with a zero in a face belongs to the face. -/
theorem edge_subset (hf : IsTransverseTo K f)
    {t : Finset E} (ht : t ∈ K.faces) (h2 : t.card = 2) (hs : s ∈ K.faces)
    {z : E} (h0 : f z = 0)
    (hzt : z ∈ convexHull ℝ (t : Set E))
    (hzs : z ∈ convexHull ℝ (s : Set E)) : t ⊆ s := by
  have hz := K.inter_subset_convexHull ht hs ⟨hzt, hzs⟩
  rw [← Finset.coe_inter] at hz
  by_contra hts
  obtain ⟨v, hv⟩ : (t ∩ s).Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨z, hz⟩
  have hlt : (t ∩ s).card < t.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun e =>
      hts (e ▸ Finset.inter_subset_right)⟩)
  obtain ⟨v', hv'⟩ := Finset.card_eq_one.1 (show (t ∩ s).card = 1 by
    have := Finset.card_pos.2 ⟨v, hv⟩; omega)
  rw [hv', Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hz
  subst hz
  refine hf.apply_vertex_ne_zero (K.down_closed ht (Finset.singleton_subset_iff.2 ?_)
    (Finset.singleton_nonempty _)) h0
  exact (Finset.mem_inter.1 (hv'.symm ▸ Finset.mem_singleton_self z : z ∈ t ∩ s)).1

/-- An arc of a trace, run from one of its side points to the other. -/
private theorem exists_run (hf : IsTransverseTo K f)
    (hd : IsSmoothNear K f) (hs : s ∈ K.faces) (h3 : s.card = 3) {a : E}
    (ha : a ∈ {z | f z = 0} ∩ convexHull ℝ (s : Set E))
    (haside : ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ a ∈ segment ℝ p q) :
    ∃ γ : C(I, E), Function.Injective γ ∧ γ 0 = a ∧
      range γ = connectedComponentIn
        ({z | f z = 0} ∩ convexHull ℝ (s : Set E)) a ∧
      ∀ t, (∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ γ t ∈ segment ℝ p q) ↔ t = 0 ∨ t = 1 := by
  have haC := mem_connectedComponentIn ha
  obtain ⟨p, hp, hap⟩ := (exists_side_iff h3 a).2 haside
  rcases hf.component hd hs h3 ha with ⟨e, he⟩ | ⟨-, hoff⟩
  swap
  · exact absurd hap (hoff a haC p hp)
  have hev : ∀ τ : I, (∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ (e τ).1 ∈ segment ℝ p q) ↔ τ = 0 ∨ τ = 1 :=
    fun τ => by
      rw [← exists_side_iff h3, he]
      exact or_congr ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
        ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
  have hrange : ∀ ρ : I ≃ₜ I, range (fun t => (e (ρ t)).1) = connectedComponentIn
      ({z | f z = 0} ∩ convexHull ℝ (s : Set E)) a := by
    intro ρ
    refine Subset.antisymm (range_subset_iff.2 fun t => (e _).2) fun z hz => ?_
    exact ⟨ρ.symm (e.symm ⟨z, hz⟩), by simp⟩
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : I ≃ₜ I, (e (ρ 0)).1 = a ∧ ∀ t, (ρ t = 0 ∨ ρ t = 1) ↔
      t = 0 ∨ t = 1 := by
    rcases (hev (e.symm ⟨a, haC⟩)).1 (by rw [e.apply_symm_apply]; exact haside) with h0 | h1
    · exact ⟨Homeomorph.refl _, by simp [← h0], fun t => Iff.rfl⟩
    · refine ⟨unitInterval.symmHomeomorph, ?_, fun t => ?_⟩
      · show (e (unitInterval.symm 0)).1 = a
        rw [unitInterval.symm_zero, ← h1, e.apply_symm_apply]
      · show unitInterval.symm t = 0 ∨ unitInterval.symm t = 1 ↔ _
        rw [← unitInterval.symm_one, unitInterval.symm_inj, unitInterval.symm_one,
          ← unitInterval.symm_zero, unitInterval.symm_inj, unitInterval.symm_zero, or_comm]
  refine ⟨⟨fun t => (e (ρ t)).1, continuous_subtype_val.comp (e.continuous.comp ρ.continuous)⟩,
    fun t t' htt' => ρ.injective (e.injective (Subtype.ext htt')), hρ0, hrange ρ, fun t => ?_⟩
  rw [← hρ t]
  exact hev _

/-- Partners are the two ends of an arc, which meets the sides in them only. -/
theorem exists_arc {a b : E} (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hs : s ∈ K.faces) (h3 : s.card = 3) (hab : ArePartners (fun _ => f) 1 s a b) :
    ∃ γ : C(I, E), Function.Injective γ ∧ γ 0 = a ∧ γ 1 = b ∧
      range γ = connectedComponentIn
        ({z | f z = 0} ∩ convexHull ℝ (s : Set E)) a ∧
      ∀ t, (∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ γ t ∈ segment ℝ p q) ↔ t = 0 ∨ t = 1 := by
  obtain ⟨hne, hb, haside, hbside⟩ := hab
  obtain ⟨γ, hi, h0, hr, hend⟩ :=
    exists_run hf hd hs h3 (connectedComponentIn_nonempty_iff.1 ⟨b, hb⟩) haside
  obtain ⟨t, rfl⟩ := hr.ge hb
  refine ⟨γ, hi, h0, ?_, hr, hend⟩
  rcases (hend t).1 hbside with rfl | rfl
  · exact absurd h0.symm hne
  · rfl

/-- A zero on a side of a triangle has exactly one partner. -/
theorem existsUnique_partner (hf : IsTransverseTo K f)
    (hd : IsSmoothNear K f) (hs : s ∈ K.faces) (h3 : s.card = 3)
    {p q a : E} (hp : p ∈ s) (hq : q ∈ s) (hne : p ≠ q)
    (ha : a ∈ {z | f z = 0} ∩ segment ℝ p q) : ∃! b, ArePartners (fun _ => f) 1 s a b := by
  have haT : a ∈ {z | f z = 0} ∩ convexHull ℝ (s : Set E) :=
    ⟨ha.1, segment_subset_convexHull (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) ha.2⟩
  have haside : ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ a ∈ segment ℝ p q := ⟨p, hp, q, hq, hne, ha.2⟩
  obtain ⟨γ, hi, h0, hr, hend⟩ :=
    exists_run hf hd hs h3 haT haside
  refine ⟨γ 1, ⟨fun e => zero_ne_one (hi (h0.trans e)), hr.subset (mem_range_self 1), haside,
    (hend 1).2 (Or.inr rfl)⟩, fun b hab => ?_⟩
  obtain ⟨t, rfl⟩ := hr.ge hab.2.1
  rcases (hend t).1 hab.2.2.2 with rfl | rfl
  · exact absurd h0.symm hab.1
  · rfl

omit [FiniteDimensional ℝ E] in
/-- With normal traces the partner of a zero on a side lies on exactly one of the other sides. -/
theorem partner_mem_side (hf : IsTransverseTo K f) (hN : HasNormalTrace K f) {p q r : E}
    (hs : ({p, q, r} : Finset E) ∈ K.faces) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) {a b : E} (ha : a ∈ segment ℝ p q)
    (hab : ArePartners (fun _ => f) 1 {p, q, r} a b) :
    (b ∈ segment ℝ p r ∧ b ∉ segment ℝ q r) ∨ (b ∈ segment ℝ q r ∧ b ∉ segment ℝ p r) := by
  have h3 : ({p, q, r} : Finset E).card = 3 :=
    Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  have hnot : b ∉ segment ℝ p q := fun hb => hab.1 (hN 1 (by simp) _ hs h3 p (by simp) q (by simp)
    hpq a
    ⟨hab.eq_zero.1, ha⟩ b hb hab.2.1).symm
  have hone : b ∈ segment ℝ p r → b ∉ segment ℝ q r := fun h1 h2 => by
    have hqf : ({q, r} : Finset E) ∈ K.faces :=
      K.down_closed hs (by simp) (Finset.insert_nonempty _ _)
    have hpf : ({p, r} : Finset E) ∈ K.faces :=
      K.down_closed hs (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)
    rw [← convexHull_pair, ← Finset.coe_pair] at h1 h2
    have := edge_subset hf hpf (Finset.card_pair hpr) hqf hab.eq_zero.2 h1 h2
      (Finset.mem_insert_self p {r})
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    exacts [hpq h, hpr h]
  obtain ⟨u, hu, v, hv, huv, hb⟩ := hab.2.2.2
  rcases segment_cases hu hv huv hb with h' | h' | h'
  · exact absurd h' hnot
  · exact Or.inr ⟨h', fun hb' => hone hb' h'⟩
  · exact Or.inl ⟨h', hone h'⟩

/-- **Nesting at a corner**: of two arcs from one side to two others, the one starting nearer a
corner across which the other turns ends on the other side of this corner, nearer it. -/
theorem partner_between (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hN : HasNormalTrace K f)
    {p q r : E} (hs : ({p, q, r} : Finset E) ∈ K.faces) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) {a a₂ b b₂ : E} (ha₂ : a₂ ∈ segment ℝ p q)
    (ha : a ∈ segment ℝ p a₂) (hne : a ≠ a₂) (hab : ArePartners (fun _ => f) 1 {p, q, r} a b)
    (hab₂ : ArePartners (fun _ => f) 1 {p, q, r} a₂ b₂) (hb₂ : b₂ ∈ segment ℝ p r) :
    b ∈ segment ℝ p r ∧ b ∈ segment ℝ p b₂ ∧ b ≠ b₂ := by
  have h3 : ({p, q, r} : Finset E).card = 3 :=
    Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  set s' : Finset E := {p, q, r}
  have hsub : segment ℝ p a₂ ⊆ segment ℝ p q :=
    (convex_segment p q).segment_subset (left_mem_segment ℝ p q) ha₂
  have hsub₂ : segment ℝ p b₂ ⊆ segment ℝ p r :=
    (convex_segment p r).segment_subset (left_mem_segment ℝ p r) hb₂
  -- the two arcs have no common point
  have hdisj : ∀ z,
      z ∈ connectedComponentIn
        ({y | f y = 0} ∩ convexHull ℝ (s' : Set E)) a →
      z ∈ connectedComponentIn
        ({y | f y = 0} ∩ convexHull ℝ (s' : Set E)) a₂ → False := by
    intro z hz hz₂
    refine hne (hN 1 (by simp) s' hs h3 p (by simp [s']) q (by simp [s']) hpq a₂
      ⟨hab₂.eq_zero.1, ha₂⟩ a (hsub ha) ?_)
    exact ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz₂).symm).le
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩))
  obtain ⟨γ, -, hγ0, hγ1, hγr, -⟩ :=
    exists_arc hf hd hs h3 hab
  obtain ⟨δ, hδi, hδ0, hδ1, hδr, hδend⟩ :=
    exists_arc hf hd hs h3 hab₂
  have hbb : b ≠ b₂ := by
    rintro rfl
    exact hdisj b hab.2.1 hab₂.2.1
  have hnotpq : b ∉ segment ℝ p q := fun hb => hab.1 (hN 1 (by simp) s' hs h3 p (by simp [s']) q
    (by simp [s']) hpq a ⟨hab.eq_zero.1, hsub ha⟩ b hb hab.2.1).symm
  suffices hmem : b ∈ segment ℝ a₂ p ∪ segment ℝ p b₂ by
    rcases hmem with hb | hb
    · exact absurd (hsub (segment_symm ℝ a₂ p ▸ hb)) hnotpq
    · exact ⟨hsub₂ hb, hb, hbb⟩
  by_contra hout
  have hset : ({q, p, r} : Set E) = (s' : Set _) := by
    simp [s', Set.insert_comm]
  have hind : AffineIndependent ℝ
      ((↑) : ({q, p, r} : Finset E) → E) := by
    rw [show ({q, p, r} : Finset E) = s' from Finset.insert_comm q p {r}]
    exact K.indep hs
  have hmaps : ∀ (c : E) (π : C(I, E)),
      range π = connectedComponentIn
        ({y | f y = 0} ∩ convexHull ℝ (s' : Set E)) c →
      MapsTo (IccExtend zero_le_one π) (Icc 0 1) (convexHull ℝ {q, p, r}) := fun c π hπ t ht => by
    rw [hset, IccExtend_of_mem _ _ ht]
    exact (connectedComponentIn_subset _ _ (hπ.subset (mem_range_self _))).2
  obtain ⟨t, ht, t', ht', he⟩ := exists_meet_of_separated hpq.symm hqr hpr hind
    (u := IccExtend zero_le_one δ) (v := IccExtend zero_le_one γ)
    δ.continuous.Icc_extend'.continuousOn
    (fun x hx y hy hxy => by
      rw [IccExtend_of_mem _ _ hx, IccExtend_of_mem _ _ hy] at hxy
      exact congrArg Subtype.val (hδi hxy))
    (hmaps a₂ δ hδr)
    (fun t ht => by
      rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self ht)]
      have hno := fun u (hu : u ∈ s') v (hv : v ∈ s') (huv : u ≠ v)
          (hm' : δ ⟨t, Ioo_subset_Icc_self ht⟩ ∈ segment ℝ u v) =>
        ((hδend _).1 ⟨u, hu, v, hv, huv, hm'⟩).elim
          (fun e => ht.1.ne' (congrArg Subtype.val e)) fun e => ht.2.ne (congrArg Subtype.val e)
      exact ⟨hno q (by simp [s']) p (by simp [s']) hpq.symm,
        hno p (by simp [s']) r (by simp [s']) hpr, hno q (by simp [s']) r (by simp [s']) hqr⟩)
    (by
      rw [IccExtend_left, show δ ⟨0, _⟩ = a₂ from hδ0]
      exact segment_symm ℝ p q ▸ ha₂)
    (by
      rw [IccExtend_right, show δ ⟨1, _⟩ = b₂ from hδ1]
      exact hb₂)
    γ.continuous.Icc_extend'.continuousOn (hmaps a γ hγr)
    (by
      rw [IccExtend_right, show γ ⟨1, _⟩ = b from hγ1]
      obtain ⟨u, hu, v, hv, huv, hb⟩ := hab.2.2.2
      rcases segment_cases hu hv huv hb with h' | h' | h'
      · exact Or.inl (segment_symm ℝ p q ▸ h')
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl h'))
    (by
      rw [IccExtend_left, IccExtend_left, IccExtend_right, show δ ⟨0, _⟩ = a₂ from hδ0,
        show δ ⟨1, _⟩ = b₂ from hδ1, show γ ⟨0, _⟩ = a from hγ0]
      exact Or.inl (segment_symm ℝ p a₂ ▸ ha))
    (by
      rw [IccExtend_left, IccExtend_right, IccExtend_right, show δ ⟨0, _⟩ = a₂ from hδ0,
        show δ ⟨1, _⟩ = b₂ from hδ1, show γ ⟨1, _⟩ = b from hγ1]
      exact hout)
  rw [IccExtend_of_mem _ _ ht, IccExtend_of_mem _ _ ht'] at he
  exact hdisj _ (he ▸ hγr.subset (mem_range_self _)) (hδr.subset (mem_range_self _))

end KneserMilnor
