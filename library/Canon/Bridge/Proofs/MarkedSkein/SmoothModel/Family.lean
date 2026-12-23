/-
A smooth family of charts round a tame graph, for the smooth models of marked surfaces.
-/
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Tame

/-!
# Charts round a tame graph

A tame graph has a smooth family of adapted charts covering it in each of which every curve is,
near each of its points, made of straight rays from the point: two opposite rays at an unmarked
point, rays into the region at a point of the rim.

## Main definitions

* `Canon.GraphData.IsRayShape`: a curve near a point in a chart is a union of rays from it.

## Main results

* `Canon.GraphData.IsTame.exists_graphFamily`: the family.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

/-- Near a point of one of its rays other than the centre a star is the line of that ray. -/
theorem eventually_mem_star_iff_line {dirs : Finset ℂ} (hdirs : ∀ v ∈ dirs, ‖v‖ = 1) {u : ℂ}
    (hu : u ∈ dirs) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 ((r : ℂ) * u), z ∈ _root_.MarkedSurface.star dirs ↔
      ∃ v ∈ ({u, -u} : Finset ℂ), ∃ s : ℝ, (0 < s ∨ s = 0) ∧ z = (r : ℂ) * u + (s : ℂ) * v := by
  classical
  have hne : ∀ v ∈ dirs, v ≠ 0 := fun v hv h0 => by
    have := hdirs v hv
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hopen : IsOpen ((_root_.MarkedSurface.star (dirs.erase u))ᶜ ∩
      {z : ℂ | 0 < (z / u).re}) :=
    (_root_.MarkedSurface.isClosed_star_of_ne_zero fun v hv =>
      hne v (Finset.mem_of_mem_erase hv)).isOpen_compl.inter
      (isOpen_Ioi.preimage (Complex.continuous_re.comp (continuous_id.div_const u)))
  have hmem : ((r : ℂ) * u) ∈ (_root_.MarkedSurface.star (dirs.erase u))ᶜ ∩
      {z : ℂ | 0 < (z / u).re} := by
    refine ⟨?_, by simp [hne u hu, hr]⟩
    rintro ⟨v, hv, s, hs, heq⟩
    have hs0 : 0 < s := hs.lt_of_ne (by rintro rfl; simp [hne u hu, hr.ne'] at heq)
    exact Finset.ne_of_mem_erase hv (eq_and_eq_of_pos_mul_eq (hdirs u hu)
      (hdirs v (Finset.mem_of_mem_erase hv)) hr hs0 heq).2.symm
  filter_upwards [hopen.mem_nhds hmem] with z hz
  constructor
  · rintro ⟨v, hv, s, hs, rfl⟩
    obtain rfl : v = u := by
      by_contra hvu
      exact hz.1 ⟨v, Finset.mem_erase.2 ⟨hvu, hv⟩, s, hs, rfl⟩
    rcases le_total r s with hle | hle
    · exact ⟨v, by simp, s - r, (sub_nonneg.2 hle).lt_or_eq.imp id Eq.symm, by push_cast; ring⟩
    · exact ⟨-v, by simp, r - s, (sub_nonneg.2 hle).lt_or_eq.imp id Eq.symm, by push_cast; ring⟩
  · rintro ⟨v, hv, s, -, rfl⟩
    have hz2 : 0 < (((r : ℂ) * u + (s : ℂ) * v) / u).re := hz.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · have hval : (r : ℂ) * v + (s : ℂ) * v = ((r + s : ℝ) : ℂ) * v := by push_cast; ring
      rw [hval, mul_div_cancel_right₀ _ (hne v hu), Complex.ofReal_re] at hz2
      exact ⟨v, hu, r + s, hz2.le, hval⟩
    · have hval : (r : ℂ) * u + (s : ℂ) * -u = ((r - s : ℝ) : ℂ) * u := by push_cast; ring
      rw [hval, mul_div_cancel_right₀ _ (hne u hu), Complex.ofReal_re] at hz2
      exact ⟨u, hu, r - s, hz2.le, hval⟩

namespace GraphData

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The `i`-th curve is near `x` in the chart `e` the union of the rays from `x` in the
directions `D`, unit vectors, two opposite ones off the marked points and pointing up on the
rim. -/
structure IsRayShape (G : GraphData X n) (i : Fin n) (e : OpenPartialHomeomorph X ℂ) (x : X)
    (D : Finset ℂ) : Prop where
  norm_eq_one : ∀ u ∈ D, ‖u‖ = 1
  inward : x ∈ G.rim → ∀ u ∈ D, 0 < u.im
  line : x ∉ G.marks → ∃ u, D = {u, -u}
  curve_iff : ∀ᶠ y in 𝓝 x, y ≠ x →
    (y ∈ G.curve i ↔ ∃ u ∈ D, ∃ r : ℝ, 0 < r ∧ e y = e x + (r : ℂ) * u)

variable {G : GraphData X n}

/-- The local form at a point gives the shape of each curve through it. -/
theorem IsLocalForm.isRayShape [T2Space X] {x : X} {χ : OpenPartialHomeomorph X ℂ}
    {dirs : Finset ℂ} {D : Fin n → Finset ℂ} (hf : G.IsLocalForm x χ dirs D) (i : Fin n)
    (hline : x ∉ G.marks → ∃ ℓ : OpenPartialHomeomorph X ℂ,
      x ∈ ℓ.source ∧ ℓ x = 0 ∧ ∀ y ∈ ℓ.source, y ∈ G.curve i ↔ (ℓ y).im = 0) :
    G.IsRayShape i χ x (D i) where
  norm_eq_one u hu := hf.norm_eq_one u (hf.subset i hu)
  inward hr := hf.inward hr i
  line hm := by
    classical
    obtain ⟨ℓ, hℓx, hℓ0, hℓ⟩ := hline hm
    have hcard : (D i).card = 2 := card_eq_two_of_substar_line hf.mem_source hf.apply_eq
      (fun u hu => hf.norm_eq_one u (hf.subset i hu)) one_pos
      (fun y hy _ hne => hf.curve_iff i y hy hne) hℓx hℓ0 hℓ
    obtain ⟨u, v, huv, hD⟩ := Finset.card_eq_two.1 hcard
    have hv : v = -u := hf.opposite hm i u (by simp [hD]) v (by simp [hD]) huv
    exact ⟨u, hv ▸ hD⟩
  curve_iff := by
    filter_upwards [χ.open_source.mem_nhds hf.mem_source] with y hy hne
    rw [hf.curve_iff i y hy hne, hf.apply_eq]
    simp only [zero_add]
    constructor
    · intro hs
      exact exists_pos_of_mem_star hs fun h0 =>
        hne (χ.injOn hy hf.mem_source (h0.trans hf.apply_eq.symm))
    · rintro ⟨u, hu, r, hr, hval⟩
      exact ⟨u, hu, r, hr.le, hval⟩

/-- Where the graph is a line and one curve passes, that curve has the shape of the line. -/
theorem IsTame.isRayShape_of_line (hG : G.IsTame) {x : X}
    {e : OpenPartialHomeomorph X ℂ} (hxe : x ∈ e.source) {i : Fin n} (hi : x ∈ G.curve i)
    (hns : x ∉ G.special) {u : ℂ} (hu : ‖u‖ = 1)
    (hL : ∀ᶠ y in 𝓝 x, y ∈ G.graph ↔
      ∃ v ∈ ({u, -u} : Finset ℂ), ∃ s : ℝ, (0 < s ∨ s = 0) ∧ e y = e x + (s : ℂ) * v) :
    G.IsRayShape i e x {u, -u} := by
  have hnm : x ∉ G.marks := fun hm => hns ⟨G.curve_subset_graph i hi, Or.inl hm⟩
  have hnr : x ∉ G.rim := fun hr => hnm (hG.curve_inter_rim i ⟨hi, hr⟩)
  have hoff : ∀ᶠ y in 𝓝 x, y ∉ G.rim ∧ ∀ j : {j // j ≠ i}, y ∉ G.curve j.1 := by
    refine Filter.Eventually.and (show ∀ᶠ y in 𝓝 x, y ∉ G.rim from
      hG.isClosed_rim.isOpen_compl.mem_nhds hnr) (eventually_all.2 fun j => ?_)
    exact (hG.isClosed_curve j.1).isOpen_compl.mem_nhds fun hj =>
      hns ⟨G.curve_subset_graph i hi, Or.inr ⟨j.1, i, j.2, hj, hi⟩⟩
  refine ⟨fun v hv => ?_, fun hr => absurd hr hnr, fun _ => ⟨u, rfl⟩, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hu
    · rw [norm_neg, hu]
  filter_upwards [hL, hoff, e.open_source.mem_nhds hxe] with y hy hoff hye hne
  have hyi : y ∈ G.curve i ↔ y ∈ G.graph := by
    refine ⟨fun h => G.curve_subset_graph i h, fun h => ?_⟩
    rcases h with h | h
    · exact absurd h hoff.1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rcases eq_or_ne j i with rfl | hji
      · exact hj
      · exact absurd hj (hoff.2 ⟨j, hji⟩)
  rw [hyi, hy]
  constructor
  · rintro ⟨v, hv, s, hs | rfl, hval⟩
    · exact ⟨v, hv, s, hs, hval⟩
    · exact absurd (e.injOn hye hxe (by simpa using hval)) hne
  · rintro ⟨v, hv, s, hs, hval⟩
    exact ⟨v, hv, s, Or.inl hs, hval⟩

/-- **Charts round a tame graph exist.** -/
theorem IsTame.exists_graphFamily [T2Space X] (hG : G.IsTame)
    (hline : ∀ i, ∀ x ∈ G.curve i, x ∉ G.marks → ∃ ℓ : OpenPartialHomeomorph X ℂ,
      x ∈ ℓ.source ∧ ℓ x = 0 ∧ ∀ y ∈ ℓ.source, y ∈ G.curve i ↔ (ℓ y).im = 0) :
    ∃ 𝒜 : Set (OpenPartialHomeomorph X ℂ), IsSmoothFamily 𝒜 ∧ (∀ e ∈ 𝒜, G.IsAdapted e) ∧
      (∀ x ∈ G.graph, ∃ e ∈ 𝒜, x ∈ e.source) ∧
      ∀ e ∈ 𝒜, ∀ i, ∀ x ∈ G.curve i, x ∈ e.source → ∃ D, G.IsRayShape i e x D := by
  classical
  obtain ⟨k, h, hc, hi, hun, hends, hns, hψ⟩ := hG.exists_edges
  choose ψ hψ hhψ using hψ
  have hsub : ∀ j, h j '' Icc 0 1 ⊆ G.graph := fun j =>
    hun ▸ subset_iUnion (fun j => h j '' Icc 0 1) j
  -- the vertices, with disjoint charts of local forms
  set V : Set X := (range fun j => h j 0) ∪ range fun j => h j 1
  have hV : V.Finite := (finite_range _).union (finite_range _)
  have hVG : V ⊆ G.graph := by
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact hsub j (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩)
    · exact hsub j (mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩)
  have hspec : G.special ⊆ V := by
    intro x hx
    obtain ⟨j, s, hs, rfl⟩ : ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, h j s = x := by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hun.symm ▸ hx.1)
      exact ⟨j, hj⟩
    rcases hs.1.eq_or_lt with rfl | h0
    · exact Or.inl ⟨j, rfl⟩
    rcases hs.2.eq_or_lt with rfl | h1
    · exact Or.inr ⟨j, rfl⟩
    exact absurd hx (hns j s ⟨h0, h1⟩)
  have : Finite V := hV.to_subtype
  obtain ⟨O, hO, hdisj⟩ := hV.t2_separation
  have hform : ∀ v : V, ∃ χ dirs D, G.IsLocalForm v.1 χ dirs D ∧ χ.source ⊆ O v.1 := by
    intro v
    obtain ⟨χ, dirs, D, hf⟩ := hG.exists_localForm v.1 (hVG v.2)
    exact ⟨χ.restrOpen (O v.1) (hO v.1).2, dirs, D, hf.restrOpen (hO v.1).2 (hO v.1).1,
      inter_subset_right⟩
  choose χ dirs D hform hχO using hform
  let end₀ : Fin k → V := fun j => ⟨h j 0, Or.inl ⟨j, rfl⟩⟩
  let end₁ : Fin k → V := fun j => ⟨h j 1, Or.inr ⟨j, rfl⟩⟩
  have hedge : ∀ j, ∃ (α β : ℝ) (E : OpenPartialHomeomorph X ℂ),
      IsEdgeChart G.graph (χ (end₀ j)) (χ (end₁ j)) (h j) α β E ∧ G.IsAdapted E :=
    fun j => hG.exists_adapted_edgeChart (hc j) (hi j) (hsub j) (hns j) (hψ j) (hhψ j)
      (hform (end₀ j)) (hform (end₁ j))
  choose α β E hE hEad using hedge
  -- the cores
  set e : V ⊕ Fin k → OpenPartialHomeomorph X ℂ := Sum.elim χ E
  set K : V ⊕ Fin k → Set X := Sum.elim (fun v =>
    (⋃ j ∈ {j | end₀ j = v}, h j '' Icc 0 (α j)) ∪ ⋃ j ∈ {j | end₁ j = v}, h j '' Icc (β j) 1)
    (fun j => h j '' Icc (α j) (β j))
  have hl : ∀ j, Icc 0 (α j) ⊆ Icc (0 : ℝ) 1 := fun j =>
    Icc_subset_Icc le_rfl ((hE j).lt.trans (hE j).lt_one).le
  have hr : ∀ j, Icc (β j) 1 ⊆ Icc (0 : ℝ) 1 := fun j =>
    Icc_subset_Icc ((hE j).pos.trans (hE j).lt).le le_rfl
  have hm : ∀ j, Icc (α j) (β j) ⊆ Ioo (0 : ℝ) 1 := fun j t ht =>
    ⟨(hE j).pos.trans_le ht.1, ht.2.trans_lt (hE j).lt_one⟩
  have hK : ∀ a, IsCompact (K a) := by
    rintro (v | j)
    · exact ((toFinite _).isCompact_biUnion fun j _ =>
        isCompact_Icc.image_of_continuousOn ((hc j).mono (hl j))).union
          ((toFinite _).isCompact_biUnion fun j _ =>
            isCompact_Icc.image_of_continuousOn ((hc j).mono (hr j)))
    · exact isCompact_Icc.image_of_continuousOn ((hc j).mono ((hm j).trans Ioo_subset_Icc_self))
  have hKv : ∀ v x, x ∈ K (Sum.inl v) → ∃ j s, h j s = x ∧
      ((end₀ j = v ∧ s ∈ Icc 0 (α j)) ∨ (end₁ j = v ∧ s ∈ Icc (β j) 1)) := by
    intro v x hx
    simp only [K, Sum.elim_inl, mem_union, mem_iUnion, mem_ofPred_eq, mem_image,
      exists_prop] at hx
    rcases hx with ⟨j, hj, s, hs, rfl⟩ | ⟨j, hj, s, hs, rfl⟩
    · exact ⟨j, s, rfl, Or.inl ⟨hj, hs⟩⟩
    · exact ⟨j, s, rfl, Or.inr ⟨hj, hs⟩⟩
  have hKe : ∀ a, K a ⊆ (e a).source := by
    rintro (v | j) x hx
    · obtain ⟨j, s, rfl, ⟨rfl, hs⟩ | ⟨rfl, hs⟩⟩ := hKv v x hx
      · exact (hE j).left s hs
      · exact (hE j).right s hs
    · obtain ⟨t, ht, rfl⟩ := hx
      exact (hE j).mem_source t ht
  -- two parameters of one point inside an edge
  have huniq : ∀ j j' s t, s ∈ Ioo (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → h j s = h j' t →
      j' = j ∧ t = s := by
    intro j j' s t hs ht hst
    by_cases hjj : j = j'
    · subst hjj
      exact ⟨rfl, (hi j (Ioo_subset_Icc_self hs) ht hst).symm⟩
    · rcases (hends j j' hjj s (Ioo_subset_Icc_self hs) t ht hst).1 with h' | h'
      · exact absurd h' hs.1.ne'
      · exact absurd h' hs.2.ne
  have hvm : ∀ v j x, x ∈ K (Sum.inl v) → x ∈ K (Sum.inr j) → AgreesAffinely (χ v) (E j) x := by
    rintro v j x hx ⟨t, ht, rfl⟩
    obtain ⟨j', s, hst, hcase⟩ := hKv v _ hx
    have hsI : s ∈ Icc (0 : ℝ) 1 := hcase.elim (fun h => hl j' h.2) fun h => hr j' h.2
    obtain ⟨rfl, rfl⟩ := huniq j j' t s (hm j ht) hsI hst.symm
    rcases hcase with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · obtain rfl : s = α j' := le_antisymm hs.2 ht.1
      exact (hE j').agrees_left
    · obtain rfl : s = β j' := le_antisymm ht.2 hs.1
      exact (hE j').agrees_right
  have hag : ∀ a b, a ≠ b → ∀ x ∈ K a ∩ K b, AgreesAffinely (e a) (e b) x := by
    rintro (v | j) (v' | j') hab x ⟨hx, hx'⟩
    · have hne : v.1 ≠ v'.1 := fun he => hab (congrArg Sum.inl (Subtype.ext he))
      exact absurd (hχO v' (hKe (Sum.inl v') hx'))
        (disjoint_left.1 (hdisj v.2 v'.2 hne) (hχO v (hKe (Sum.inl v) hx)))
    · exact hvm v j' x hx hx'
    · exact (hvm v' j x hx' hx).symm
    · obtain ⟨t, ht, rfl⟩ := hx
      obtain ⟨t', ht', htt⟩ := hx'
      obtain ⟨rfl, -⟩ := huniq j j' t t' (hm j ht) (Ioo_subset_Icc_self (hm j' ht')) htt.symm
      exact absurd rfl hab
  obtain ⟨U, hU, hKU, hUe, hUag⟩ := exists_windows_agreesAffinely e hK hKe hag
  set e' : V ⊕ Fin k → OpenPartialHomeomorph X ℂ := fun a => (e a).restrOpen (U a) (hU a)
  refine ⟨range e', ?_, ?_, ?_, ?_⟩
  · refine isSmoothFamily_of_agreesAffinely ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ x hx hx'
    exact hUag a b x ⟨hx.2, hx'.2⟩
  · rintro _ ⟨v | j, rfl⟩
    · exact (hform v).isAdapted.restrOpen _
    · exact (hEad j).restrOpen _
  · intro x hx
    obtain ⟨a, ha⟩ : ∃ a, x ∈ K a := by
      rw [← hun] at hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      obtain ⟨t, ht, rfl⟩ := hj
      rcases le_total t (α j) with h1 | h1
      · exact ⟨Sum.inl (end₀ j), Or.inl (mem_biUnion rfl (mem_image_of_mem _ ⟨ht.1, h1⟩))⟩
      rcases le_total t (β j) with h2 | h2
      · exact ⟨Sum.inr j, mem_image_of_mem _ ⟨h1, h2⟩⟩
      · exact ⟨Sum.inl (end₁ j), Or.inr (mem_biUnion rfl (mem_image_of_mem _ ⟨h2, ht.2⟩))⟩
    exact ⟨e' a, mem_range_self a, hKe a ha, hKU a ha⟩
  rintro _ ⟨v | j, rfl⟩ i x hxi hxe
  · -- in the chart of a vertex
    have hxv : x ∈ (χ v).source := hxe.1
    by_cases hx : x = v.1
    · subst hx
      have hs := (hform v).isRayShape i (hline i _ hxi)
      exact ⟨D v i, hs.norm_eq_one, hs.inward, hs.line, hs.curve_iff⟩
    have hns' : x ∉ G.special := fun hs =>
      disjoint_left.1 (hdisj (hspec hs) v.2 hx) (hO x).1 (hχO v hxv)
    obtain ⟨u, hu, r, hr, hval⟩ := exists_pos_of_mem_star
      (((hform v).graph_iff x hxv).1 (G.curve_subset_graph i hxi))
      fun h0 => hx ((χ v).injOn hxv (hform v).mem_source (h0.trans (hform v).apply_eq.symm))
    refine ⟨{u, -u}, hG.isRayShape_of_line hxe hxi hns' ((hform v).norm_eq_one u hu) ?_⟩
    have ht : Tendsto (χ v) (𝓝 x) (𝓝 ((r : ℂ) * u)) := hval ▸ (χ v).continuousAt hxv
    filter_upwards [ht.eventually (eventually_mem_star_iff_line (hform v).norm_eq_one hu hr),
      (χ v).open_source.mem_nhds hxv] with y hy hys
    rw [(hform v).graph_iff y hys, hy]
    show _ ↔ ∃ w ∈ ({u, -u} : Finset ℂ), ∃ s : ℝ, (0 < s ∨ s = 0) ∧
      χ v y = χ v x + (s : ℂ) * w
    rw [hval]
  · -- in the chart along an edge
    have hxE : x ∈ (E j).source := hxe.1
    obtain ⟨t, ht, htx⟩ := (hE j).source_inter ⟨hxE, G.curve_subset_graph i hxi⟩
    subst htx
    refine ⟨{1, -1}, hG.isRayShape_of_line hxe hxi (hns j t ht) norm_one ?_⟩
    filter_upwards [(E j).open_source.mem_nhds hxE] with y hy
    rw [(hE j).graph_iff y hy]
    show _ ↔ ∃ w ∈ ({1, -1} : Finset ℂ), ∃ s : ℝ, (0 < s ∨ s = 0) ∧
      E j y = E j (h j t) + (s : ℂ) * w
    have h0x : (E j (h j t)).im = 0 :=
      ((hE j).graph_iff _ hxE).1 (G.curve_subset_graph i hxi)
    constructor
    · intro h0
      rcases le_total ((E j (h j t)).re) (E j y).re with hle | hle
      · exact ⟨1, by simp, (E j y).re - (E j (h j t)).re,
          (sub_nonneg.2 hle).lt_or_eq.imp id Eq.symm,
          Complex.ext (by simp) (by simp [h0, h0x])⟩
      · exact ⟨-1, by simp, (E j (h j t)).re - (E j y).re,
          (sub_nonneg.2 hle).lt_or_eq.imp id Eq.symm,
          Complex.ext (by simp) (by simp [h0, h0x])⟩
    · rintro ⟨w, hw, s, -, hval⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [hval, h0x]

end GraphData

end Canon

end
