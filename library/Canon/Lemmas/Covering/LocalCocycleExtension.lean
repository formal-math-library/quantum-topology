/-
Extending a local cocycle across a thin closed set.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.Covering.LocalCocycle
import Mathlib.Tactic.Group

/-!
# Local cocycles across a thin closed set

A local cocycle with values in a group that is given off a closed set `L` extends to the whole
space when every point of `L` has arbitrarily small open neighbourhoods whose part off `L` is
simply connected, as for a subset of codimension three.  Off `L` the cocycle has a potential on
each of these neighbourhoods, by continuation; at two points of `L` the potentials differ near
the second by a constant, which is the value of the extension.

## Main results

* `exists_isLocalCocycle_extension`: the extension.
-/

open Filter Topology Set

variable {E G : Type*} [TopologicalSpace E] [Group G] {L : Set E} {ψ : E → E → G}

/-- On an open simply connected set off `L` the cocycle has a potential. -/
private theorem exists_potential (hself : ∀ x ∉ L, ψ x x = 1)
    (htrans : ∀ x ∉ L, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ψ x z = ψ x y * ψ y z)
    {S : Set E} (hS : IsOpen S) (hSL : Disjoint S L) [SimplyConnectedSpace S]
    [LocallyPathConnectedSpace S] :
    ∃ k : E → G, ∀ x ∈ S, ∀ᶠ y in 𝓝 x, k y = k x * ψ x y := by
  classical
  have hnot : ∀ x : S, (x : E) ∉ L := fun x => Set.disjoint_left.1 hSL x.2
  have hv : ∀ (x : S) {p : E → Prop}, (∀ᶠ y in 𝓝 (x : E), p y) →
      ∀ᶠ y : S in 𝓝 x, p y := fun x p h => continuous_subtype_val.continuousAt.eventually h
  choose V hV hVopen hVmem using fun i : S => eventually_nhds_iff.1 (htrans i (hnot i))
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul (B := S) (G := G) (Y := G) (ι := S)
    (U := fun i => Subtype.val ⁻¹' V i) (f := fun i y => ψ i y)
    (fun i => (hVopen i).preimage continuous_subtype_val) (fun x => ⟨x, hVmem x⟩)
    (fun i j x hx => ⟨ψ j x * (ψ i x)⁻¹, by
      filter_upwards [hv x (hV i _ hx.1), hv x (hV j _ hx.2)] with y hi hj
      rw [hi, hj, smul_eq_mul]
      group⟩)
    (fun i x _ g hg => by simpa using hg.self_of_nhds)
  refine ⟨fun y => if hy : y ∈ S then dev ⟨y, hy⟩ else 1, fun x hx => ?_⟩
  obtain ⟨g, hg⟩ := hdev ⟨x, hx⟩ ⟨x, hx⟩ (hVmem _)
  have h0 : dev ⟨x, hx⟩ = g := by
    have := hg.self_of_nhds
    rwa [hself x (hnot ⟨x, hx⟩), smul_eq_mul, mul_one] at this
  obtain ⟨N, hN, hNopen, hNmem⟩ := eventually_nhds_iff.1 hg
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hNopen
  filter_upwards [hO.mem_nhds hNmem, hS.mem_nhds hx] with y hyO hyS
  rw [dif_pos hyS, dif_pos hx, h0]
  exact hN ⟨y, hyS⟩ hyO

/-- **Extension of a local cocycle across a thin closed set.** -/
theorem exists_isLocalCocycle_extension (hL : IsClosed L) (hself : ∀ x ∉ L, ψ x x = 1)
    (htrans : ∀ x ∉ L, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ψ x z = ψ x y * ψ y z)
    (hgood : ∀ x ∈ L, ∀ N ∈ 𝓝 x, ∃ W : Set E, W ⊆ N ∧ IsOpen W ∧ x ∈ W ∧
      SimplyConnectedSpace ↥(W \ L) ∧ LocallyPathConnectedSpace ↥(W \ L)) :
    ∃ φ : E → E → G, IsLocalCocycle φ ∧ ∀ x ∉ L, ∀ y ∉ L, φ x y = ψ x y := by
  classical
  have hW : ∀ x : L, ∃ W : Set E, IsOpen W ∧ (x : E) ∈ W ∧
      ∃ k : E → G, ∀ y ∈ W \ L, ∀ᶠ z in 𝓝 y, k z = k y * ψ y z := fun x => by
    obtain ⟨W, -, hWo, hxW, h1, h2⟩ := hgood x x.2 univ univ_mem
    exact ⟨W, hWo, hxW, exists_potential hself htrans (hWo.sdiff hL) disjoint_sdiff_left⟩
  choose W hWo hWmem k hk using hW
  have hdense : ∀ x ∈ L, ∀ N ∈ 𝓝 x, ∃ y ∈ N, y ∉ L := fun x hx N hN => by
    obtain ⟨W', hW', -, -, hsc, -⟩ := hgood x hx N hN
    obtain ⟨⟨y, hy⟩⟩ : Nonempty ↥(W' \ L) := PathConnectedSpace.nonempty
    exact ⟨y, hW' hy.1, hy.2⟩
  have huniq : ∀ (f : E → G) (x : L) (g g' : G),
      (∀ᶠ y in 𝓝 (x : E), y ∉ L → f y = g * k x y) →
      (∀ᶠ y in 𝓝 (x : E), y ∉ L → f y = g' * k x y) → g = g' := fun f x g g' h h' => by
    obtain ⟨y, ⟨hy, hy'⟩, hyL⟩ := hdense x x.2 _ (h.and h')
    exact mul_right_cancel ((hy hyL).symm.trans (hy' hyL))
  have hexists : ∀ (x y : L), (y : E) ∈ W x →
      ∃ g, ∀ᶠ z in 𝓝 (y : E), z ∉ L → k x z = g * k y z := fun x y hy => by
    obtain ⟨W', hW', hW'o, hyW', hsc, -⟩ :=
      hgood y y.2 (W x ∩ W y) (((hWo x).inter (hWo y)).mem_nhds ⟨hy, hWmem y⟩)
    have hlc : IsLocallyConstant fun z : ↥(W' \ L) => k x z * (k y z)⁻¹ := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
      filter_upwards [continuous_subtype_val.continuousAt.eventually (hk x z ⟨(hW' z.2.1).1, z.2.2⟩),
        continuous_subtype_val.continuousAt.eventually (hk y z ⟨(hW' z.2.1).2, z.2.2⟩)] with z' h h'
      rw [h, h']
      group
    obtain ⟨z₀⟩ : Nonempty ↥(W' \ L) := PathConnectedSpace.nonempty
    refine ⟨k x z₀ * (k y z₀)⁻¹, ?_⟩
    filter_upwards [hW'o.mem_nhds hyW'] with z hz hzL
    have := hlc.apply_eq_of_preconnectedSpace ⟨z, hz, hzL⟩ z₀
    dsimp only at this
    rw [← this]
    group
  let φ : E → E → G := fun x y =>
    if hx : x ∈ L then
      if hy : y ∈ L then
        if h : ∃ g, ∀ᶠ z in 𝓝 y, z ∉ L → k ⟨x, hx⟩ z = g * k ⟨y, hy⟩ z then h.choose else 1
      else k ⟨x, hx⟩ y
    else if y ∈ L then 1 else ψ x y
  have hspec : ∀ (x y : L), (y : E) ∈ W x →
      ∀ᶠ z in 𝓝 (y : E), z ∉ L → k x z = φ x y * k y z := fun x y hy => by
    have h := hexists x y hy
    simp only [φ, dif_pos x.2, dif_pos y.2, dif_pos h]
    exact h.choose_spec
  have hoff : ∀ (x : L) (y : E), y ∉ L → φ x y = k x y := fun x y hy => by
    simp only [φ, dif_pos x.2, dif_neg hy]
  have hψ : ∀ x ∉ L, ∀ y ∉ L, φ x y = ψ x y := fun x hx y hy => by
    simp only [φ, dif_neg hx, if_neg hy]
  refine ⟨φ, ⟨fun x => ?_, fun x => ?_⟩, hψ⟩
  · by_cases hx : x ∈ L
    · exact huniq (k ⟨x, hx⟩) ⟨x, hx⟩ _ 1 (hspec ⟨x, hx⟩ ⟨x, hx⟩ (hWmem _))
        (Eventually.of_forall fun z _ => (one_mul _).symm)
    · rw [hψ x hx x hx, hself x hx]
  by_cases hx : x ∈ L
  · filter_upwards [(hWo ⟨x, hx⟩).mem_nhds (hWmem ⟨x, hx⟩)] with y hy
    by_cases hyL : y ∈ L
    · obtain ⟨N, hN, hNo, hyN⟩ := eventually_nhds_iff.1 (hspec ⟨x, hx⟩ ⟨y, hyL⟩ hy)
      filter_upwards [hNo.mem_nhds hyN, (hWo ⟨x, hx⟩).mem_nhds hy,
        (hWo ⟨y, hyL⟩).mem_nhds (hWmem _)] with z hzN hzx hzy
      by_cases hzL : z ∈ L
      · refine huniq (k ⟨x, hx⟩) ⟨z, hzL⟩ _ _ (hspec ⟨x, hx⟩ ⟨z, hzL⟩ hzx) ?_
        filter_upwards [hspec ⟨y, hyL⟩ ⟨z, hzL⟩ hzy, hNo.mem_nhds hzN] with w hw hwN hwL
        rw [hN w hwN hwL, hw hwL, mul_assoc]
      · rw [hoff ⟨x, hx⟩ z hzL, hoff ⟨y, hyL⟩ z hzL]
        exact hN z hzN hzL
    · filter_upwards [hk ⟨x, hx⟩ y ⟨hy, hyL⟩, hL.isOpen_compl.mem_nhds hyL] with z hz hzL
      rw [hoff ⟨x, hx⟩ z hzL, hoff ⟨x, hx⟩ y hyL, hψ y hyL z hzL]
      exact hz
  · filter_upwards [htrans x hx, hL.isOpen_compl.mem_nhds hx] with y hy hyL
    filter_upwards [hy, hL.isOpen_compl.mem_nhds hyL] with z hz hzL
    rw [hψ x hx z hzL, hψ x hx y hyL, hψ y hyL z hzL]
    exact hz
