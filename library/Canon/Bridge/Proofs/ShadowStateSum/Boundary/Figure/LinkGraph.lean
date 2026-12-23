import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LocalKinds
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineGraphs
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Propagation

/-!
# The figures of the links of a spine complex

A figure whose nodes and bands are the vertices and edges of a subdivided circle, theta graph or
tetrahedral graph is connected, has at most three bands at a node and any two of its trivalent
nodes are linked: a cycle through two branch vertices is the union of two of the three arcs of a
theta graph, or of the arcs avoiding a fourth vertex of a tetrahedron.

Route: the sources see the cycles in their pictures of the three local models; here they are the
even sets of edges of spine links.

## Main results

* `Canon.ShadowRow.RibbonFigure.connected_of_isSpineLink`,
  `ncard_endsAt_le_of_isSpineLink`, `linked_of_isSpineLink`: the hypotheses of rigidity.
* `Canon.ShadowRow.RibbonFigure.rigidity_hyps_of_isSpineComplex`: at a vertex of a spine complex.
-/

open Set Relation Canon.GluingSpines Geometry

noncomputable section

namespace Canon.ShadowRow

variable {α : Type*} [DecidableEq α] {Γ z : Finset (Finset α)} {n : ℕ} {u v : α}

/-- Two distinct points of a set on one edge of a family of edges. -/
def StepOn (P : Set (Finset α)) (A : Set α) (x y : α) : Prop :=
  x ≠ y ∧ x ∈ A ∧ y ∈ A ∧ ∃ f ∈ P, x ∈ f ∧ y ∈ f

/-- The points of an arc in a set that contains its inner vertices are joined inside the set. -/
theorem reflTransGen_stepOn {P : Set (Finset α)} {A : Set α} {e f : Finset α}
    (hef : ArcLinked Γ e f) (hP : ∀ g, ArcLinked Γ e g → g ∈ P)
    (hA : ∀ g, ArcLinked Γ e g → ∀ x ∈ g, (Γ.filter (x ∈ ·)).card = 2 → x ∈ A) {x y : α}
    (hx : x ∈ e) (hxA : x ∈ A) (hy : y ∈ f) (hyA : y ∈ A) :
    ReflTransGen (StepOn P A) x y := by
  induction hef generalizing y with
  | refl =>
    by_cases hxy : x = y
    · exact hxy ▸ .refl
    · exact .single ⟨hxy, hxA, hyA, e, hP e .refl, hx, hy⟩
  | @tail p q hp hpq ih =>
    have hq : ArcLinked Γ e q := ReflTransGen.tail hp hpq
    obtain ⟨-, -, w, hwp, hwq, hd⟩ := hpq
    have hwA := hA p hp w hwp hd
    refine (ih hwp hwA).trans ?_
    by_cases hwy : w = y
    · exact hwy ▸ .refl
    · exact .single ⟨hwy, hwA, hyA, q, hP q hq, hwq, hy⟩

omit [DecidableEq α] in
theorem StepOn.symm {P : Set (Finset α)} {A : Set α} {x y : α} (h : StepOn P A x y) :
    StepOn P A y x :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.imp fun _ hf => ⟨hf.1, hf.2.2, hf.2.1⟩⟩

omit [DecidableEq α] in
theorem reflTransGen_stepOn_symm {P : Set (Finset α)} {A : Set α} {x y : α}
    (h : ReflTransGen (StepOn P A) x y) : ReflTransGen (StepOn P A) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hb ih => exact .head hb.symm ih

/-- A spine link has at most three edges at each vertex. -/
theorem card_filter_le_three (h : IsSpineLink Γ n) (x : α) :
    (Γ.filter (x ∈ ·)).card ≤ 3 := by
  rcases (Γ.filter (x ∈ ·)).eq_empty_or_nonempty with h0 | ⟨g, hg⟩
  · simp [h0]
  · obtain ⟨hg, hxg⟩ := Finset.mem_filter.1 hg
    by_cases hb : x ∈ branchVertices Γ
    · exact (h.branch_three x hb).le
    · exact (degree_eq_two_of_notMem_branch hg hxg hb).trans_le (by omega)

/-- An even set has two edges at each of its vertices. -/
theorem card_filter_of_isEvenSet (h : IsSpineLink Γ n) (hz : IsEvenSet Γ z) {x : α} {f : Finset α}
    (hf : f ∈ z) (hxf : x ∈ f) : (z.filter (x ∈ ·)).card = 2 := by
  obtain ⟨k, hk⟩ := hz.2 x
  have hle := (Finset.card_le_card (Finset.filter_subset_filter (x ∈ ·) hz.1)).trans
    (card_filter_le_three h x)
  have hpos := Finset.card_pos.2
    ⟨f, (Finset.mem_filter (p := fun g => x ∈ g)).2 ⟨hf, hxf⟩⟩
  omega

/-- An inner vertex of an arc off an even set is on no edge of the even set. -/
theorem notMem_of_isEvenSet (hz : IsEvenSet Γ z) {g : Finset α} (hg : g ∈ Γ) (hgz : g ∉ z)
    {x : α} (hxg : x ∈ g) (hd : (Γ.filter (x ∈ ·)).card = 2) : ¬∃ f ∈ z, x ∈ f :=
  fun ⟨_, hf, hxf⟩ => hgz (hz.mem_of_linked (.single ⟨hz.1 hf, hg, x, hxf, hxg, hd⟩) hf)

/-- What a cycle through two branch vertices with joined remaining edges is. -/
def IsLinkingCycle (Γ z : Finset (Finset α)) (u v : α) : Prop :=
  IsEvenSet Γ z ∧ (∃ f ∈ z, u ∈ f) ∧ (∃ f ∈ z, v ∈ f) ∧
    (∀ x, x ≠ v → (∃ f ∈ z, x ∈ f) → ReflTransGen (StepOn ↑z {x | x ≠ v}) u x) ∧
    ∃ eu ∈ Γ, ∃ ev ∈ Γ, eu ∉ z ∧ ev ∉ z ∧ u ∈ eu ∧ v ∈ ev ∧
      (eu = ev ∨ ∀ x ∈ eu, x ≠ u → ∀ y ∈ ev, y ≠ v → (¬∃ f ∈ z, x ∈ f) ∧ (¬∃ f ∈ z, y ∈ f) ∧
        ReflTransGen (StepOn ↑Γ {w | ¬∃ f ∈ z, w ∈ f}) x y)

/-- **A linking cycle through two branch vertices.** -/
theorem exists_isLinkingCycle (h : IsSpineLink Γ n) (hu : u ∈ branchVertices Γ)
    (hv : v ∈ branchVertices Γ) (huv : u ≠ v) : ∃ z, IsLinkingCycle Γ z u v := by
  classical
  have hn : n ≠ 0 := fun h0 => by
    have := Finset.card_pos.2 ⟨u, hu⟩
    rw [h.card_branch, h0] at this
    omega
  -- some vertices of an arc are joined off a branch vertex
  have hclass : ∀ {z : Finset (Finset α)}, IsEvenSet Γ z → ∀ {e f : Finset α}, e ∈ z →
      ArcLinked Γ e f → ∀ {x y : α}, x ∈ e → x ≠ v → y ∈ f → y ≠ v →
      ReflTransGen (StepOn (↑z : Set (Finset α)) {x | x ≠ v}) x y :=
    fun {z} hz {e f} he hef {x y} hx hxv hy hyv =>
      reflTransGen_stepOn hef (fun g hg => hz.mem_of_linked hg he)
        (fun g hg w hwg hd (e : w = v) => (Finset.mem_filter.1 hv).2 (e ▸ hd)) hx hxv hy hyv
  -- the free ends of two arcs with a common free vertex are joined off the even set
  have hoff : ∀ {z : Finset (Finset α)}, IsEvenSet Γ z → ∀ {e f : Finset α}, e ∈ Γ → e ∉ z →
      ArcLinked Γ e f → ∀ {x y : α}, x ∈ e → (¬∃ g ∈ z, x ∈ g) → y ∈ f → (¬∃ g ∈ z, y ∈ g) →
      ReflTransGen (StepOn (↑Γ : Set (Finset α)) {w | ¬∃ g ∈ z, w ∈ g}) x y :=
    fun {z} hz {e f} he hez hef {x y} hx hxz hy hyz =>
      reflTransGen_stepOn hef (fun g hg => ArcLinked.mem hg he)
        (fun g hg w hwg hd => notMem_of_isEvenSet hz (ArcLinked.mem hg he)
          (fun hgz => hez (hz.mem_of_linked (ArcLinked.symm hg) hgz)) hwg hd) hx hxz hy hyz
  -- the other vertex of an edge off the even set at one of the two
  have hfree : ∀ {z : Finset (Finset α)}, IsEvenSet Γ z → ∀ {e : Finset α}, e ∈ Γ → e ∉ z →
      ∀ {x : α}, x ∈ e → (x ∈ branchVertices Γ → ¬∃ g ∈ z, x ∈ g) → ¬∃ g ∈ z, x ∈ g :=
    fun {z} hz {e} he hez {x} hx hb => by
      by_cases hxb : x ∈ branchVertices Γ
      · exact hb hxb
      · exact notMem_of_isEvenSet hz he hez hx (degree_eq_two_of_notMem_branch he hx hxb)
  rcases h.count with h0 | h2 | h4
  · exact absurd h0 hn
  · -- a theta graph: two of the three arcs
    have hbr : branchVertices Γ = {u, v} := (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hu, hv])
      (by rw [h.card_branch, h2, Finset.card_pair huv])).symm
    obtain ⟨eu, heu⟩ := Finset.card_pos.1 (show 0 < (Γ.filter (u ∈ ·)).card by
      rw [h.branch_three u hu]; omega)
    obtain ⟨heuΓ, hueu⟩ := Finset.mem_filter.1 heu
    obtain ⟨ev, ⟨hvev, hlink⟩, huniq⟩ := h.existsUnique_edge_at h2 hv heuΓ
    set z := Γ.filter fun g => ¬ArcLinked Γ eu g
    have hz : IsEvenSet Γ z := h.isEvenSet_offArc h2 heuΓ
    have heuz : eu ∉ z := fun h' => (Finset.mem_filter.1 h').2 .refl
    have hevΓ : ev ∈ Γ := ArcLinked.mem hlink heuΓ
    have hevz : ev ∉ z := fun h' => (Finset.mem_filter.1 h').2 hlink
    have hat : ∀ {w : α}, w ∈ branchVertices Γ → ∀ {e : Finset α}, e ∈ z →
        ∃ f ∈ z, w ∈ f ∧ ArcLinked Γ e f := fun {w} hw {e} he => by
      obtain ⟨f, ⟨hwf, hf⟩, -⟩ := h.existsUnique_edge_at h2 hw (hz.1 he)
      exact ⟨f, hz.mem_of_linked hf he, hwf, hf⟩
    obtain ⟨e₁, he₁⟩ : z.Nonempty := by
      obtain ⟨g, hg, hne⟩ := Finset.exists_mem_ne
        (show 1 < (Γ.filter (u ∈ ·)).card by rw [h.branch_three u hu]; omega) eu
      obtain ⟨hg, hug⟩ := Finset.mem_filter.1 hg
      exact ⟨g, Finset.mem_filter.2
        ⟨hg, fun h' => hne (h.eq_of_linked_at hn hu heuΓ hueu hug h').symm⟩⟩
    refine ⟨z, hz, (hat hu he₁).imp fun f hf => ⟨hf.1, hf.2.1⟩,
      (hat hv he₁).imp fun f hf => ⟨hf.1, hf.2.1⟩, ?_, eu, heuΓ, ev, hevΓ, heuz, hevz, hueu, hvev,
      ?_⟩
    · rintro x hxv ⟨f, hf, hxf⟩
      obtain ⟨g, hg, hug, hfg⟩ := hat hu hf
      exact reflTransGen_stepOn_symm (hclass hz hf hfg hxf hxv hug huv)
    · by_cases hee : eu = ev
      · exact .inl hee
      refine .inr fun x hx hxu y hy hyv => ?_
      have hxv : x ≠ v := fun e => hee (huniq eu ⟨e ▸ hx, .refl⟩)
      have hyu : y ≠ u := fun e => hee (h.eq_of_linked_at hn hu heuΓ hueu (e ▸ hy) hlink)
      have hxz := hfree hz heuΓ heuz hx fun hb => by simp [hbr, hxu, hxv] at hb
      have hyz := hfree hz hevΓ hevz hy fun hb => by simp [hbr, hyu, hyv] at hb
      exact ⟨hxz, hyz, hoff hz heuΓ heuz hlink hx hxz hy hyz⟩
  · -- a tetrahedral graph: the arcs avoiding a fourth vertex
    obtain ⟨d, hd, hdu, hdv⟩ : ∃ d ∈ branchVertices Γ, d ≠ u ∧ d ≠ v := by
      obtain ⟨d, hd, hd'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({u, v} : Finset α).card < (branchVertices Γ).card by
          rw [h.card_branch, h4, Finset.card_pair huv]; omega)
      exact ⟨d, hd, by simpa using hd'⟩
    set z := Γ.filter fun g => d ∉ arcEnds Γ g
    have hz : IsEvenSet Γ z := h.isEvenSet_avoid h4 hd
    have hdz : ¬∃ g ∈ z, d ∈ g := fun ⟨g, hg, hdg⟩ =>
      (Finset.mem_filter.1 hg).2 (mem_arcEnds_of_mem hd hdg)
    -- the edge at one branch vertex towards another
    have hedge : ∀ {a b : α}, a ∈ branchVertices Γ → b ∈ branchVertices Γ → a ≠ b →
        ∃ f ∈ Γ, a ∈ f ∧ arcEnds Γ f = {a, b} := fun {a b} ha hb hab => by
      obtain ⟨other, hbij, hends⟩ := h.arcEnds_at h4 ha
      obtain ⟨f, hf, hfb⟩ := hbij.surjOn (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hab.symm, hb⟩))
      obtain ⟨hfΓ, haf⟩ := Finset.mem_filter.1 hf
      exact ⟨f, hfΓ, haf, by rw [hends f hf, hfb]⟩
    have hmemz : ∀ {f : Finset α}, f ∈ Γ → ∀ {a b : α}, arcEnds Γ f = {a, b} → a ≠ d → b ≠ d →
        f ∈ z := fun {f} hf {a b} he ha hb =>
      Finset.mem_filter.2 ⟨hf, by simp [he, Ne.symm ha, Ne.symm hb]⟩
    obtain ⟨eu, heu, hueu, heud⟩ := hedge hu hd hdu.symm
    obtain ⟨ev, hev, hvev, hevd⟩ := hedge hv hd hdv.symm
    have heuz : eu ∉ z := fun h' => (Finset.mem_filter.1 h').2 (by simp [heud])
    have hevz : ev ∉ z := fun h' => (Finset.mem_filter.1 h').2 (by simp [hevd])
    obtain ⟨g₁, hg₁, hug₁, hg₁e⟩ := hedge hu hv huv
    obtain ⟨g₂, hg₂, hvg₂, hg₂e⟩ := hedge hv hu huv.symm
    refine ⟨z, hz, ⟨g₁, hmemz hg₁ hg₁e hdu.symm hdv.symm, hug₁⟩,
      ⟨g₂, hmemz hg₂ hg₂e hdv.symm hdu.symm, hvg₂⟩, ?_,
      eu, heu, ev, hev, heuz, hevz, hueu, hvev, .inr ?_⟩
    · rintro x hxv ⟨f, hf, hxf⟩
      obtain ⟨a, b, hab, hends⟩ := h.ends hn f (hz.1 hf)
      have hdab : d ∉ ({a, b} : Set α) := hends ▸ (Finset.mem_filter.1 hf).2
      obtain ⟨w, hw, hwv⟩ : ∃ w ∈ arcEnds Γ f, w ≠ v := by
        rcases eq_or_ne a v with rfl | ha
        · exact ⟨b, by simp [hends], hab.symm⟩
        · exact ⟨a, by simp [hends], ha⟩
      obtain ⟨hwb, f', hff', hwf'⟩ := hw
      have hxw : ReflTransGen (StepOn (↑z : Set (Finset α)) {x | x ≠ v}) x w :=
        hclass hz hf hff' hxf hxv hwf' hwv
      refine reflTransGen_stepOn_symm (hxw.trans ?_)
      by_cases hwu : w = u
      · exact hwu ▸ .refl
      have hwd : w ≠ d := fun e => hdab (e ▸ hends ▸ ⟨hwb, f', hff', hwf'⟩)
      obtain ⟨g, hg, hwg, hge⟩ := hedge hwb hu hwu
      obtain ⟨-, g', hgg', hug'⟩ : u ∈ arcEnds Γ g := by simp [hge]
      exact hclass hz (hmemz hg hge hwd hdu.symm) hgg' hwg hwv hug' huv
    · intro x hx hxu y hy hyv
      have hfar : ∀ {a : α}, a ∈ branchVertices Γ → ∀ {e : Finset α}, e ∈ Γ → e ∉ z →
          arcEnds Γ e = {a, d} → ∀ {w : α}, w ∈ e → w ≠ a → ¬∃ g ∈ z, w ∈ g :=
        fun {a} _ {e} he hez hends {w} hw hwa => hfree hz he hez hw fun hb => by
          have := hends ▸ mem_arcEnds_of_mem hb hw
          rcases this with rfl | rfl
          exacts [absurd rfl hwa, hdz]
      have hxz := hfar hu heu heuz heud hx hxu
      have hyz := hfar hv hev hevz hevd hy hyv
      obtain ⟨-, g, hg, hdg⟩ : d ∈ arcEnds Γ eu := by simp [heud]
      obtain ⟨-, g', hg', hdg'⟩ : d ∈ arcEnds Γ ev := by simp [hevd]
      exact ⟨hxz, hyz, (hoff hz heu heuz hg hx hxz hdg hdz).trans
        (reflTransGen_stepOn_symm (hoff hz hev hevz hg' hy hyz hdg' hdz))⟩

namespace RibbonFigure

variable {X : Type*} [TopologicalSpace X] {N B : Type*} (F : RibbonFigure X N B)

/-- The nodes and bands of the figure are the vertices and edges of the graph. -/
structure IsGraphFigure (Γ : Finset (Finset α)) (ν : N → α) (β : B → Finset α) : Prop where
  node_injective : Function.Injective ν
  band_injective : Function.Injective β
  band_range : range β = ↑Γ
  band_eq : ∀ e, β e = {ν (F.ends e false), ν (F.ends e true)}
  node_used : ∀ m, ∃ e b, F.ends e b = m

variable {F} {ν : N → α} {β : B → Finset α}

theorem IsGraphFigure.node_mem (hg : F.IsGraphFigure Γ ν β) (e : B) (b : Bool) :
    ν (F.ends e b) ∈ β e := by
  rw [hg.band_eq]
  cases b <;> simp

theorem IsGraphFigure.exists_end (hg : F.IsGraphFigure Γ ν β) {e : B} {x : α} (hx : x ∈ β e) :
    ∃ b, ν (F.ends e b) = x := by
  rw [hg.band_eq, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

theorem IsGraphFigure.band_mem (hg : F.IsGraphFigure Γ ν β) (e : B) : β e ∈ Γ :=
  Finset.mem_coe.1 (hg.band_range ▸ mem_range_self e)

theorem IsGraphFigure.ends_ne (hg : F.IsGraphFigure Γ ν β) (h : IsSpineLink Γ n) (e : B)
    (b : Bool) : F.ends e b ≠ F.ends e (!b) := by
  intro he
  have := h.card_eq _ (hg.band_mem e)
  rw [hg.band_eq, show ν (F.ends e false) = ν (F.ends e true) by
    cases b <;> simp only [Bool.not_false, Bool.not_true] at he
    · rw [he]
    · rw [← he]] at this
  simp at this

/-- The ends at a node with bands of a family correspond to the edges of the family at it. -/
theorem IsGraphFigure.ncard_endsAt_inter (hg : F.IsGraphFigure Γ ν β) (h : IsSpineLink Γ n)
    (hzΓ : z ⊆ Γ) (m : N) :
    (F.endsAt m ∩ {p | β p.1 ∈ z}).ncard = (z.filter (ν m ∈ ·)).card := by
  have him : (fun p : B × Bool => β p.1) '' (F.endsAt m ∩ {p | β p.1 ∈ z}) =
      ↑(z.filter (ν m ∈ ·)) := by
    ext f
    simp only [Finset.coe_filter, mem_image, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨e, b⟩, ⟨hm, hz⟩, rfl⟩
      exact ⟨hz, (show F.ends e b = m from hm) ▸ hg.node_mem e b⟩
    · rintro ⟨hf, hmf⟩
      obtain ⟨e, rfl⟩ : f ∈ range β := hg.band_range ▸ Finset.mem_coe.2 (hzΓ hf)
      obtain ⟨b, hb⟩ := hg.exists_end hmf
      exact ⟨(e, b), ⟨hg.node_injective hb, hf⟩, rfl⟩
  rw [← ncard_coe_finset, ← him, InjOn.ncard_image]
  rintro ⟨e, b⟩ ⟨hm, -⟩ ⟨e', b'⟩ ⟨hm', -⟩ he
  obtain rfl := hg.band_injective he
  rcases Bool.eq_or_eq_not b' b with rfl | rfl
  · rfl
  · exact absurd ((hm : F.ends e b = m).trans (hm' : F.ends e (!b) = m).symm) (hg.ends_ne h e b)

theorem ncard_endsAt_eq_of_isSpineLink (hg : F.IsGraphFigure Γ ν β) (h : IsSpineLink Γ n)
    (m : N) : (F.endsAt m).ncard = (Γ.filter (ν m ∈ ·)).card := by
  rw [← hg.ncard_endsAt_inter h subset_rfl m, inter_eq_left.2 fun p _ => hg.band_mem p.1]

/-- At most three bands at a node. -/
theorem ncard_endsAt_le_of_isSpineLink (hg : F.IsGraphFigure Γ ν β) (h : IsSpineLink Γ n)
    (m : N) : (F.endsAt m).ncard ≤ 3 :=
  (ncard_endsAt_eq_of_isSpineLink hg h m).trans_le (card_filter_le_three h _)

/-- The figure of a spine link is connected. -/
theorem connected_of_isSpineLink (hg : F.IsGraphFigure Γ ν β) (h : IsSpineLink Γ n) :
    F.Connected := by
  intro S ⟨s, hs⟩ hne
  by_contra hclosed
  push Not at hclosed
  have hboth : ∀ e b, F.ends e b ∈ S → ∀ c, F.ends e c ∈ S := fun e b hb c => by
    rcases Bool.eq_or_eq_not c b with rfl | rfl
    exacts [hb, hclosed e b hb]
  obtain ⟨e₀, b₀, he₀⟩ := hg.node_used s
  refine hne (eq_univ_of_forall fun m => ?_)
  obtain ⟨e, b, rfl⟩ := hg.node_used m
  suffices ∀ f, ReflTransGen (fun a b => a ∈ Γ ∧ b ∈ Γ ∧ (a ∩ b).Nonempty) (β e₀) f →
      ∀ e', β e' = f → ∀ c, F.ends e' c ∈ S from
    this _ (h.connected _ (hg.band_mem e₀) _ (hg.band_mem e)) e rfl b
  intro f hf
  induction hf with
  | refl => exact fun e' he' => hg.band_injective he' ▸ hboth e₀ b₀ (he₀.symm ▸ hs)
  | @tail p q _ hpq ih =>
    intro e' he' c
    obtain ⟨hp, -, x, hx⟩ := hpq
    obtain ⟨hxp, hxq⟩ := Finset.mem_inter.1 hx
    obtain ⟨e'', rfl⟩ : p ∈ range β := hg.band_range ▸ Finset.mem_coe.2 hp
    obtain ⟨c₁, hc₁⟩ := hg.exists_end hxp
    obtain ⟨c₂, hc₂⟩ := hg.exists_end (he'.symm ▸ hxq : x ∈ β e')
    exact hboth e' c₂ (hg.node_injective (hc₁.trans hc₂.symm) ▸ ih e'' rfl c₁) c

/-- A step of the graph between vertices of an allowed set is one of the figure. -/
theorem IsGraphFigure.exists_band_of_stepOn (hg : F.IsGraphFigure Γ ν β) {P : Set (Finset α)}
    (hP : P ⊆ ↑Γ) {A : Set α} {m : N} {y : α} (hs : StepOn P A (ν m) y) :
    ∃ e b, β e ∈ P ∧ F.ends e b = m ∧ ν (F.ends e (!b)) = y := by
  obtain ⟨hne, -, -, f, hf, hmf, hyf⟩ := hs
  obtain ⟨e, rfl⟩ : f ∈ range β := hg.band_range ▸ hP hf
  obtain ⟨b, hb⟩ := hg.exists_end hmf
  obtain ⟨c, hc⟩ := hg.exists_end hyf
  refine ⟨e, b, hf, hg.node_injective hb, ?_⟩
  rcases Bool.eq_or_eq_not c b with rfl | rfl
  exacts [absurd (hb.symm.trans hc) hne, hc]

/-- **Any two trivalent nodes are linked.** -/
theorem linked_of_isSpineLink (hg : F.IsGraphFigure Γ ν β) (h : IsSpineLink Γ n) (m m' : N)
    (hm : (F.endsAt m).ncard = 3) (hm' : (F.endsAt m').ncard = 3) :
    ReflTransGen F.Linked m m' := by
  rcases eq_or_ne m m' with rfl | hne
  · exact .refl
  refine .single ?_
  have hb : ∀ {k : N}, (F.endsAt k).ncard = 3 → ν k ∈ branchVertices Γ := fun {k} hk => by
    rw [ncard_endsAt_eq_of_isSpineLink hg h] at hk
    obtain ⟨f, hf⟩ := Finset.card_pos.1 (show 0 < (Γ.filter (ν k ∈ ·)).card by omega)
    obtain ⟨hf, hkf⟩ := Finset.mem_filter.1 hf
    exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨f, hf, hkf⟩, by omega⟩
  obtain ⟨z, hz, hu, hv, hconn, eu, heu, ev, hev, heuz, hevz, hueu, hvev, hfar⟩ :=
    exists_isLinkingCycle h (hb hm) (hb hm') fun e => hne (hg.node_injective e)
  set Q : Set N := {k | ∃ f ∈ z, ν k ∈ f}
  set Z : Set B := {e | β e ∈ z}
  obtain ⟨e₁, rfl⟩ : eu ∈ range β := hg.band_range ▸ Finset.mem_coe.2 heu
  obtain ⟨e₂, rfl⟩ : ev ∈ range β := hg.band_range ▸ Finset.mem_coe.2 hev
  obtain ⟨b₁, hb₁⟩ := hg.exists_end hueu
  obtain ⟨b₂, hb₂⟩ := hg.exists_end hvev
  have hm1 : F.ends e₁ b₁ = m := hg.node_injective hb₁
  have hm2 : F.ends e₂ b₂ = m' := hg.node_injective hb₂
  refine ⟨hne, Q, Z, (e₁, b₁), (e₂, b₂), hu, hv, fun e he b => ⟨_, he, hg.node_mem e b⟩,
    fun k hk => ?_, fun e he => ?_, ?_, hm1, hm2, heuz, hevz, ?_⟩
  · obtain ⟨f, hf, hkf⟩ := hk
    rw [show {p : B × Bool | p.1 ∈ Z} = {p | β p.1 ∈ z} from rfl,
      hg.ncard_endsAt_inter h hz.1, card_filter_of_isEvenSet h hz hf hkf]
  · by_contra hall
    push Not at hall
    exact hg.ends_ne h e false ((hall false).trans (hall _).symm)
  · -- joined away from the second node
    have hto : ∀ y, ReflTransGen (StepOn ↑z {x | x ≠ ν m'}) (ν m) y → ∀ k, ν k = y →
        ReflTransGen (F.AdjAvoiding Z m') m k ∧ ReflTransGen (F.AdjAvoiding Z m') k m := by
      intro y hy
      induction hy with
      | refl => exact fun k hk => hg.node_injective hk ▸ ⟨.refl, .refl⟩
      | @tail p q _ hpq ih =>
        intro k hk
        obtain ⟨-, hpA, hqA, f, hf, hpf, -⟩ := id hpq
        obtain ⟨e, rfl⟩ : f ∈ range β := hg.band_range ▸ Finset.mem_coe.2 (hz.1 hf)
        obtain ⟨c, hc⟩ := hg.exists_end hpf
        rw [← hc] at hpq
        obtain ⟨e', b', he', hb', hb''⟩ := hg.exists_band_of_stepOn (Finset.coe_subset.2 hz.1) hpq
        obtain ⟨h1, h2⟩ := ih _ hc
        have hk' : F.ends e' (!b') = k := hg.node_injective (hb''.trans hk.symm)
        have hp' : F.ends e c ≠ m' := fun hh => hpA (by rw [← hc, hh])
        have hq' : k ≠ m' := fun hh => hqA (by rw [← hk, hh])
        exact ⟨h1.tail ⟨hp', hq', e', he', b', hb', hk'⟩,
          h2.head ⟨hq', hp', e', he', !b', hk', by rw [Bool.not_not]; exact hb'⟩⟩
    intro k hk hkv l hl hlv
    exact ((hto _ (hconn _ (fun e => hkv (hg.node_injective e)) hk) k rfl).2).trans
      (hto _ (hconn _ (fun e => hlv (hg.node_injective e)) hl) l rfl).1
  · rcases hfar with he | hfar
    · exact .inl (hg.band_injective he)
    · have hx : ν (F.ends e₁ (!b₁)) ≠ ν m := fun e =>
        hg.ends_ne h e₁ b₁ (hm1.trans (hg.node_injective e).symm)
      have hy : ν (F.ends e₂ (!b₂)) ≠ ν m' := fun e =>
        hg.ends_ne h e₂ b₂ (hm2.trans (hg.node_injective e).symm)
      obtain ⟨hxQ, hyQ, hpath⟩ := hfar _ (hg.node_mem e₁ _) hx _ (hg.node_mem e₂ _) hy
      refine .inr ⟨hxQ, hyQ, ?_⟩
      suffices ∀ y, ReflTransGen (StepOn ↑Γ {w | ¬∃ f ∈ z, w ∈ f}) (ν (F.ends e₁ (!b₁))) y →
          ∀ k, ν k = y → ReflTransGen (F.AdjWithin Qᶜ univ) (F.ends e₁ (!b₁)) k from
        this _ hpath _ rfl
      intro y hy
      induction hy with
      | refl => exact fun k hk => hg.node_injective hk ▸ .refl
      | @tail p q _ hpq ih =>
        intro k hk
        obtain ⟨-, hpA, hqA, f, hf, hpf, -⟩ := id hpq
        obtain ⟨e, rfl⟩ : f ∈ range β := hg.band_range ▸ hf
        obtain ⟨c, hc⟩ := hg.exists_end hpf
        rw [← hc] at hpq
        obtain ⟨e', b', -, hb', hb''⟩ := hg.exists_band_of_stepOn Subset.rfl hpq
        have hk' : F.ends e' (!b') = k := hg.node_injective (hb''.trans hk.symm)
        refine (ih _ hc).tail ⟨e', trivial, b', hb', hk', ?_, ?_⟩
        · exact fun hh => hpA (hc ▸ (hh : ∃ f ∈ z, ν (F.ends e c) ∈ f))
        · exact fun hh => hqA (hk ▸ (hh : ∃ f ∈ z, ν k ∈ f))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E}

/-- **At a vertex of a spine complex.** A figure with a node for each edge at the vertex and a band
for each triangle there, each band ending at the nodes of the two edges of its triangle, meets
the hypotheses of rigidity; its trivalent nodes are those of the edges in three triangles, and
there are none at a vertex off the singular set. -/
theorem rigidity_hyps_of_isSpineComplex (hL : IsSpineComplex L) {q : E} (hq : {q} ∈ L.faces)
    {ν : N → E} (hν : Function.Injective ν) (hνq : ∀ m, ν m ≠ q)
    (hνL : ∀ m, {q, ν m} ∈ L.faces) {τ : B → Finset E} (hτ : Function.Injective τ)
    (hτr : range τ = {t | t ∈ L.faces ∧ t.card = 3 ∧ q ∈ t})
    (hends : ∀ e, τ e = {q, ν (F.ends e false), ν (F.ends e true)}) :
    F.Connected ∧ (∀ m, (F.endsAt m).ncard ≤ 3) ∧
      (∀ u v, (F.endsAt u).ncard = 3 → (F.endsAt v).ncard = 3 → ReflTransGen F.Linked u v) ∧
      (∀ m, (F.endsAt m).ncard = (trianglesAt hL.finite {q, ν m}).card) ∧
      (q ∉ singularSet hL.finite → ∀ m, (F.endsAt m).ncard ≤ 2) := by
  classical
  obtain ⟨n, hn⟩ := hL.link q hq
  have hmem : ∀ e, τ e ∈ L.faces ∧ (τ e).card = 3 ∧ q ∈ τ e := fun e =>
    (Set.ext_iff.1 hτr (τ e)).1 (mem_range_self e)
  have herase : ∀ e, (τ e).erase q = {ν (F.ends e false), ν (F.ends e true)} := fun e => by
    rw [hends, Finset.erase_insert]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(hνq _).symm, (hνq _).symm⟩
  have hg : F.IsGraphFigure (linkEdges hL.finite q) ν fun e => (τ e).erase q :=
    { node_injective := hν
      band_injective := fun a b h => hτ (by
        rw [← Finset.insert_erase (hmem a).2.2, ← Finset.insert_erase (hmem b).2.2]
        exact congrArg (insert q) h)
      band_range := by
        ext f
        simp only [mem_range, Finset.mem_coe, linkEdges, Finset.mem_image, Finset.mem_filter,
          mem_topFaces]
        constructor
        · rintro ⟨e, rfl⟩
          exact ⟨τ e, ⟨⟨(hmem e).1, by simp [(hmem e).2.1]⟩, (hmem e).2.2⟩, rfl⟩
        · rintro ⟨t, ⟨⟨ht, htc⟩, hqt⟩, rfl⟩
          obtain ⟨e, rfl⟩ : t ∈ range τ := hτr ▸ ⟨ht, by omega, hqt⟩
          exact ⟨e, rfl⟩
      band_eq := herase
      node_used := fun m => by
        obtain ⟨t, ht, hsub, htc⟩ := hL.exists_triangle _ (hνL m)
        obtain ⟨e, rfl⟩ : t ∈ range τ := hτr ▸ ⟨ht, htc, hsub (by simp)⟩
        have : ν m ∈ (τ e).erase q := Finset.mem_erase.2 ⟨hνq m, hsub (by simp)⟩
        rw [herase, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        exacts [⟨e, false, (hν h).symm⟩, ⟨e, true, (hν h).symm⟩] }
  refine ⟨connected_of_isSpineLink hg hn, ncard_endsAt_le_of_isSpineLink hg hn,
    linked_of_isSpineLink hg hn, fun m => by
      rw [ncard_endsAt_eq_of_isSpineLink hg hn, card_filter_linkEdges hL.finite (hνq m)],
    fun hsing m => ?_⟩
  rw [ncard_endsAt_eq_of_isSpineLink hg hn]
  obtain ⟨e, b, rfl⟩ := hg.node_used m
  refine (degree_eq_two_of_notMem_branch (hg.band_mem e) (hg.node_mem e b) fun hb => ?_).le
  have h0 : n = 0 := by_contra fun h' => hsing ((mem_singularSet_iff_ne_zero hL.finite hq hn).2 h')
  have := Finset.card_pos.2 ⟨_, hb⟩
  rw [hn.card_branch, h0] at this
  omega

end RibbonFigure

end Canon.ShadowRow

end
