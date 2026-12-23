/-
Bands between retracting levels of a lifted circle-valued map.
-/
import Canon.Lemmas.Topology.Grid.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Bands of a covering between retracting levels

Let `p : X → N` be a covering with `X` simply connected and `L` a real lift of a map `F` of `N`
to the circle. If the levels of `L` over the two ends `a < b < a + 1` of an arc are retracts of
`X`, then so are the bands between them, and a component of the preimage of the arc in `N` is the
image of one band: it meets each end in one connected set, whose fundamental group maps
bijectively to that of the component and injectively to that of `N`.

## Main results

* `Set.IsRetractOf.isSimplyConnected`, `Set.IsRetractOf.preimage_Icc`
* `IsCoveringMap.injective_map_val_image`: the image of a simply connected sheet is
  `π₁`-injective.
* `IsCoveringMap.surjective_map_inclusion_image`
* `IsCoveringMap.connectedComponentIn_preimage_arc`,
  `IsCoveringMap.exists_band_eq_connectedComponentIn`
* `IsCoveringMap.bijective_map_inclusion_band`
* `IsCoveringMap.injective_map_val_level`
-/

open Set Topology Function
open scoped unitInterval Real

namespace Set.IsRetractOf

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-- A retract of a simply connected space is simply connected. -/
theorem isSimplyConnected [SimplyConnectedSpace X] (h : A.IsRetractOf univ) :
    IsSimplyConnected A := by
  obtain ⟨-, r, hr, hmaps, hid⟩ := h
  rw [continuousOn_univ] at hr
  have himage : r '' univ = A :=
    (hmaps.image_subset).antisymm fun x hx => ⟨x, mem_univ x, hid hx⟩
  refine isSimplyConnected_iff_exists_homotopy_refl_forall_mem.2
    ⟨himage ▸ (pathConnectedSpace_iff_univ.1 inferInstance).image hr, fun x γ hγ => ?_⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic γ (.refl x)
  have hx : x ∈ A := γ.source ▸ hγ 0
  exact ⟨{
      toFun := fun t => r (H t)
      continuous_toFun := hr.comp H.continuous
      map_zero_left := fun s => by simpa using hid (hγ s)
      map_one_left := fun s => by simpa using hid hx
      prop' := fun t s hs => by
        rcases hs with rfl | rfl <;> simpa using hid hx },
    fun t => hmaps (mem_univ _)⟩

/-- The band between two levels of a function that are retracts of the whole space is one too. -/
theorem preimage_Icc {L : X → ℝ} (hL : Continuous L) {t₀ t₁ : ℝ} (hle : t₀ ≤ t₁)
    (h₀ : (L ⁻¹' {t₀}).IsRetractOf univ) (h₁ : (L ⁻¹' {t₁}).IsRetractOf univ) :
    (L ⁻¹' Icc t₀ t₁).IsRetractOf univ := by
  obtain ⟨-, r₀, hr₀, hm₀, hid₀⟩ := h₀
  obtain ⟨-, r₁, hr₁, hm₁, hid₁⟩ := h₁
  rw [continuousOn_univ] at hr₀ hr₁
  refine ⟨subset_univ _, fun x => if L x ≤ t₀ then r₀ x else if t₁ ≤ L x then r₁ x else x,
    continuousOn_univ.2 ?_, fun x _ => ?_, fun x hx => ?_⟩
  · refine Continuous.if (fun x hx => ?_) hr₀ (Continuous.if (fun x hx => ?_) hr₁ continuous_id)
    · have heq : L x = t₀ := frontier_le_subset_eq hL continuous_const hx
      rw [hid₀ (show x ∈ L ⁻¹' {t₀} from heq)]
      split_ifs with h
      · exact (hid₁ (show x ∈ L ⁻¹' {t₁} from le_antisymm (heq.trans_le hle) h)).symm
      · rfl
    · exact hid₁ (show x ∈ L ⁻¹' {t₁} from (frontier_le_subset_eq continuous_const hL hx).symm)
  · have h0 : L (r₀ x) = t₀ := hm₀ (mem_univ x)
    have h1 : L (r₁ x) = t₁ := hm₁ (mem_univ x)
    simp only [mem_preimage, mem_Icc]
    split_ifs <;> constructor <;> linarith
  · simp only [id]
    split_ifs with h h'
    · exact hid₀ (le_antisymm h hx.1)
    · exact hid₁ (le_antisymm hx.2 h')
    · rfl

end Set.IsRetractOf

namespace IsCoveringMap

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] {p : X → N}

/-- The image of a simply connected set that is closed under lifting of paths in its image is
injective on fundamental groups. -/
theorem injective_map_val_image (hp : IsCoveringMap p) {A : Set X} (hA : IsSimplyConnected A)
    (hlift : ∀ γ : C(I, X), γ 0 ∈ A → (∀ s, p (γ s) ∈ p '' A) → ∀ s, γ s ∈ A)
    (y : ↥(p '' A)) :
    Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p '' A), N)) y) := by
  obtain ⟨_, x, hx, rfl⟩ := y
  rw [injective_iff_map_eq_one]
  intro g hg
  induction g using Quotient.inductionOn with
  | h γ =>
  let δ : C(I, N) := ⟨fun s => (γ s : N), continuous_subtype_val.comp γ.continuous⟩
  have hδ : δ 0 = p x := congrArg Subtype.val γ.source
  set Γ := hp.liftPath δ x hδ with hΓ
  have hpΓ : ∀ s, p (Γ s) = γ s := congrFun (hp.liftPath_lifts δ x hδ)
  have hΓA : ∀ s, Γ s ∈ A := hlift Γ (by rw [hp.liftPath_zero]; exact hx) fun s => by
    rw [hpΓ]; exact (γ s).2
  have hnull : δ.HomotopicRel (ContinuousMap.const I (p x)) {0, 1} :=
    Path.Homotopic.Quotient.eq.1 hg
  have hΓ1 : Γ 1 = x := by
    rw [hΓ, hp.liftPath_apply_one_eq_of_homotopicRel hnull x hδ rfl, hp.liftPath_const rfl]
    rfl
  obtain ⟨H, hH⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.1 hA).2 x
    ⟨Γ, hp.liftPath_zero δ x hδ, hΓ1⟩ hΓA
  refine Quotient.sound ⟨{
    toFun := fun t => ⟨p (H t), mem_image_of_mem p (hH t)⟩
    continuous_toFun := (hp.continuous.comp H.continuous).subtype_mk _
    map_zero_left := fun s => Subtype.ext ?_
    map_one_left := fun s => Subtype.ext ?_
    prop' := fun t s hs => Subtype.ext ?_ }⟩
  · show p (H (0, s)) = _
    rw [H.apply_zero]
    exact hpΓ s
  · show p (H (1, s)) = _
    rw [H.apply_one]
    rfl
  · show p (H (t, s)) = _
    rw [H.eq_fst t hs]
    exact hpΓ s

/-- For simply connected `B` and path connected `A ⊆ B` in a covering space, with `B` closed under
lifting of paths in its image and `A` its part over the image of `A`, the fundamental group of
the image of `A` maps onto that of the image of `B`. -/
theorem surjective_map_inclusion_image (hp : IsCoveringMap p) {A B : Set X}
    (hB : IsSimplyConnected B) (hA : IsPathConnected A) (hAB : A ⊆ B)
    (hlift : ∀ γ : C(I, X), γ 0 ∈ B → (∀ s, p (γ s) ∈ p '' B) → ∀ s, γ s ∈ B)
    (hfibre : ∀ x ∈ B, p x ∈ p '' A → x ∈ A) (y : ↥(p '' A)) :
    Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (image_mono hAB : p '' A ⊆ p '' B)) y) := by
  obtain ⟨_, x, hx, rfl⟩ := y
  intro g
  induction g using Quotient.inductionOn with
  | h γ =>
  let δ : C(I, N) := ⟨fun s => (γ s : N), continuous_subtype_val.comp γ.continuous⟩
  have hδ : δ 0 = p x := congrArg Subtype.val γ.source
  set Γ := hp.liftPath δ x hδ with hΓ
  have hpΓ : ∀ s, p (Γ s) = γ s := congrFun (hp.liftPath_lifts δ x hδ)
  have hΓB : ∀ s, Γ s ∈ B := hlift Γ (by rw [hp.liftPath_zero]; exact hAB hx) fun s => by
    rw [hpΓ]; exact (γ s).2
  have hΓ1 : p (Γ 1) = p x := (hpΓ 1).trans (congrArg Subtype.val γ.target)
  have h1A : Γ 1 ∈ A := hfibre _ (hΓB 1) ⟨x, hx, hΓ1.symm⟩
  obtain ⟨β, hβ⟩ := hA.joinedIn x hx (Γ 1) h1A
  let β' : Path (⟨p x, mem_image_of_mem p hx⟩ : ↥(p '' A)) ⟨p x, mem_image_of_mem p hx⟩ :=
    { toFun := fun s => ⟨p (β s), mem_image_of_mem p (hβ s)⟩
      continuous_toFun := (hp.continuous.comp β.continuous).subtype_mk _
      source' := Subtype.ext (congrArg p β.source)
      target' := Subtype.ext ((congrArg p β.target).trans hΓ1) }
  refine ⟨Path.Homotopic.Quotient.mk β', ?_⟩
  have := hB.simplyConnectedSpace
  let x₀ : ↥B := ⟨x, hAB hx⟩
  let x₁ : ↥B := ⟨Γ 1, hΓB 1⟩
  let Γ' : Path x₀ x₁ :=
    { toFun := fun s => ⟨Γ s, hΓB s⟩
      continuous_toFun := Γ.continuous.subtype_mk _
      source' := Subtype.ext (hp.liftPath_zero δ x hδ)
      target' := rfl }
  let β'' : Path x₀ x₁ :=
    { toFun := fun s => ⟨β s, hAB (hβ s)⟩
      continuous_toFun := β.continuous.subtype_mk _
      source' := Subtype.ext β.source
      target' := Subtype.ext β.target }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic β'' Γ'
  refine Quotient.sound ⟨{
    toFun := fun t => ⟨p (H t), mem_image_of_mem p (H t).2⟩
    continuous_toFun :=
      (hp.continuous.comp (continuous_subtype_val.comp H.continuous)).subtype_mk _
    map_zero_left := fun s => Subtype.ext ?_
    map_one_left := fun s => Subtype.ext ?_
    prop' := fun t s hs => Subtype.ext ?_ }⟩
  · show p (H (0, s) : X) = _
    rw [H.apply_zero]
    rfl
  · show p (H (1, s) : X) = _
    rw [H.apply_one]
    exact hpΓ s
  · show p (H (t, s) : X) = _
    rw [H.eq_fst t hs]
    rfl

/-! ### Bands over an arc of the circle -/

variable {F : N → Circle} {L : X → ℝ} {a b : ℝ}

omit [TopologicalSpace X] [TopologicalSpace N] in
/-- A point over the arc from `a` to `b` lies in a band. -/
theorem exists_mem_band (hLF : ∀ x, Circle.exp (2 * π * L x) = F (p x)) {x : X}
    (hx : F (p x) ∈ (fun t => Circle.exp (2 * π * t)) '' Icc a b) :
    ∃ m : ℤ, L x ∈ Icc (a + m) (b + m) := by
  obtain ⟨t, ht, hte⟩ := hx
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hLF x).trans hte.symm)
  have : L x = t + m := by
    have h2 : (2 * π) * L x = (2 * π) * (t + m) := by rw [hm]; ring
    exact mul_left_cancel₀ (by positivity) h2
  exact ⟨m, by rw [this]; constructor <;> linarith [ht.1, ht.2]⟩

omit [TopologicalSpace X] [TopologicalSpace N] in
/-- A band lies over the arc. -/
theorem image_band_subset (hLF : ∀ x, Circle.exp (2 * π * L x) = F (p x)) (m : ℤ) :
    p '' (L ⁻¹' Icc (a + m) (b + m)) ⊆ F ⁻¹' ((fun t => Circle.exp (2 * π * t)) '' Icc a b) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨L x - m, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  rw [← hLF x]
  exact Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩

omit [TopologicalSpace N] in
/-- A path over the arc that starts in a band stays in it. -/
theorem mem_band_of_path (hL : Continuous L) (hLF : ∀ x, Circle.exp (2 * π * L x) = F (p x))
    (hab1 : b < a + 1) {m : ℤ} (γ : C(I, X)) (h0 : L (γ 0) ∈ Icc (a + m) (b + m))
    (hγ : ∀ s, F (p (γ s)) ∈ (fun t => Circle.exp (2 * π * t)) '' Icc a b) (s : I) :
    L (γ s) ∈ Icc (a + m) (b + m) := by
  obtain ⟨k, hk⟩ := exists_mem_band hLF (hγ s)
  rcases lt_trichotomy k m with h | rfl | h
  · exfalso
    have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
    obtain ⟨u, hu⟩ : ∃ u, L (γ u) = (b + (m - 1) + (a + m)) / 2 :=
      intermediate_value_univ s 0 (hL.comp γ.continuous)
        ⟨by show L (γ s) ≤ _; linarith [hk.2], by show _ ≤ L (γ 0); linarith [h0.1]⟩
    obtain ⟨j, hj⟩ := exists_mem_band hLF (hγ u)
    rw [hu] at hj
    have h1 : (j : ℝ) < m := by linarith [hj.1]
    have h2 : (m : ℝ) - 1 < j := by linarith [hj.2]
    have h1' : j < m := by exact_mod_cast h1
    have h2' : m - 1 < j := by exact_mod_cast h2
    omega
  · exact hk
  · exfalso
    have hkm : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
    obtain ⟨u, hu⟩ : ∃ u, L (γ u) = (b + m + (a + (m + 1))) / 2 :=
      intermediate_value_univ 0 s (hL.comp γ.continuous)
        ⟨by show L (γ 0) ≤ _; linarith [h0.2], by show _ ≤ L (γ s); linarith [hk.1]⟩
    obtain ⟨j, hj⟩ := exists_mem_band hLF (hγ u)
    rw [hu] at hj
    have h1 : (j : ℝ) < m + 1 := by linarith [hj.1]
    have h2 : (m : ℝ) < j := by linarith [hj.2]
    have h1' : j < m + 1 := by exact_mod_cast h1
    have h2' : m < j := by exact_mod_cast h2
    omega

omit [TopologicalSpace N] in
/-- A path over one point of the circle stays on one level. -/
theorem mem_level_of_path (hL : Continuous L) (hLF : ∀ x, Circle.exp (2 * π * L x) = F (p x))
    {t : ℝ} (γ : C(I, X)) (h0 : L (γ 0) = t)
    (hγ : ∀ s, p (γ s) ∈ p '' (L ⁻¹' {t})) (s : I) : L (γ s) = t := by
  have h : L (γ s) ∈ Icc (t + (0 : ℤ)) (t + (0 : ℤ)) := by
    refine mem_band_of_path hL hLF (by linarith) γ (by simp [h0]) (fun u => ⟨t, ⟨le_rfl, le_rfl⟩, ?_⟩) s
    obtain ⟨x, hx, hxu⟩ := hγ u
    rw [← hxu, ← hLF x, show L x = t from hx]
  simpa [le_antisymm_iff, and_comm] using h

omit [TopologicalSpace X] [TopologicalSpace N] in
/-- The point of a band over an end of the arc lies at that end of the band. -/
theorem eq_add_of_mem_band (hLF : ∀ x, Circle.exp (2 * π * L x) = F (p x)) (hab1 : b < a + 1)
    {c : ℝ} (hc : c ∈ Icc a b) {m : ℤ} {x : X} (hx : L x ∈ Icc (a + m) (b + m))
    (hFx : F (p x) = Circle.exp (2 * π * c)) : L x = c + m := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hLF x).trans hFx)
  have : L x = c + k := mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by rw [hk]; ring)
  rw [this] at hx ⊢
  have h1 : (k : ℝ) < m + 1 := by linarith [hx.2, hc.1, hc.2]
  have h2 : (m : ℝ) < k + 1 := by linarith [hx.1, hc.1, hc.2]
  have h1' : k < m + 1 := by exact_mod_cast h1
  have h2' : m < k + 1 := by exact_mod_cast h2
  rw [show k = m by omega]

variable [SimplyConnectedSpace X]

/-- The image of a band is the component of the preimage of the arc at each of its points. -/
theorem connectedComponentIn_preimage_arc (hp : IsCoveringMap p) (hL : Continuous L)
    (hLF : ∀ x, Circle.exp (2 * π * L x) = F (p x)) (hab : a ≤ b) (hab1 : b < a + 1)
    (ha : ∀ m : ℤ, (L ⁻¹' {a + m}).IsRetractOf univ)
    (hb : ∀ m : ℤ, (L ⁻¹' {b + m}).IsRetractOf univ) (hsurj : Surjective p) {m : ℤ} {x : X}
    (hx : L x ∈ Icc (a + m) (b + m)) :
    connectedComponentIn (F ⁻¹' ((fun t => Circle.exp (2 * π * t)) '' Icc a b)) (p x) =
      p '' (L ⁻¹' Icc (a + m) (b + m)) := by
  set R := F ⁻¹' ((fun t => Circle.exp (2 * π * t)) '' Icc a b) with hR
  have hband : ∀ k : ℤ, IsPathConnected (L ⁻¹' Icc (a + k) (b + k)) := fun k =>
    ((Set.IsRetractOf.preimage_Icc hL (by linarith) (ha k) (hb k)).isSimplyConnected).isPathConnected
  set B : ℤ → Set X := fun k => L ⁻¹' Icc (a + k) (b + k) with hBdef
  have key : ∀ k l : ℤ, ∀ u ∈ B k, ∀ v ∈ B l, p u = p v → p '' B k ⊆ p '' B l := by
    rintro k l u hu v hv huv _ ⟨w, hw, rfl⟩
    obtain ⟨β, hβ⟩ := (hband k).joinedIn u hu w hw
    let δ : C(I, N) := ⟨fun s => p (β s), hp.continuous.comp β.continuous⟩
    have hδ : δ 0 = p v := (congrArg p β.source).trans huv
    have hl : ∀ s, p (hp.liftPath δ v hδ s) = p (β s) := congrFun (hp.liftPath_lifts δ v hδ)
    refine ⟨hp.liftPath δ v hδ 1, mem_band_of_path hL hLF hab1 _ (by rw [hp.liftPath_zero]; exact hv)
      (fun s => ?_) 1, (hl 1).trans (congrArg p β.target)⟩
    rw [hl]
    exact image_band_subset hLF k (mem_image_of_mem p (hβ s))
  refine Subset.antisymm ?_ (((hband m).image hp.continuous).isConnected.isPreconnected
    |>.subset_connectedComponentIn (mem_image_of_mem p hx) (image_band_subset hLF m))
  set O : ℤ → Set X := fun k => L ⁻¹' Ioo (b + k - 1) (a + k + 1) with hO
  have hOopen : ∀ k, IsOpen (O k) := fun k => isOpen_Ioo.preimage hL
  have hBO : ∀ k, B k ⊆ O k := fun k u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hOB : ∀ k u, u ∈ O k → p u ∈ R → u ∈ B k := by
    intro k u hu hpu
    obtain ⟨l, hl⟩ := exists_mem_band hLF hpu
    have h1 : (l : ℝ) < k + 1 := by linarith [hu.2, hl.1]
    have h2 : (k : ℝ) < l + 1 := by linarith [hu.1, hl.2]
    have h1' : l < k + 1 := by exact_mod_cast h1
    have h2' : k < l + 1 := by exact_mod_cast h2
    obtain rfl : l = k := by omega
    exact hl
  set S := connectedComponentIn R (p x)
  have hSR : S ⊆ R := connectedComponentIn_subset _ _
  by_contra hcon
  obtain ⟨y, hyS, hy⟩ := not_subset.1 hcon
  let V : Set N := ⋃ k ∈ {k : ℤ | Disjoint (p '' B k) (p '' B m)}, p '' O k
  have hcover : S ⊆ p '' O m ∪ V := by
    intro z hz
    obtain ⟨w, rfl⟩ := hsurj z
    obtain ⟨k, hk⟩ := exists_mem_band hLF (hSR hz)
    by_cases hd : Disjoint (p '' B k) (p '' B m)
    · exact .inr (mem_biUnion hd (mem_image_of_mem p (hBO k hk)))
    · obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, huv⟩ := not_disjoint_iff.1 hd
      exact .inl (image_mono (hBO m) (key k m u hu v hv huv.symm (mem_image_of_mem p hk)))
  have hnonempty : (S ∩ V).Nonempty := ⟨y, hyS, (hcover hyS).resolve_left fun ⟨u, hu, huy⟩ =>
    hy ⟨u, hOB m u hu (huy ▸ hSR hyS), huy⟩⟩
  have hR' : p x ∈ R := image_band_subset hLF m (mem_image_of_mem p hx)
  obtain ⟨z, hzS, ⟨u, hu, rfl⟩, hzV⟩ := isPreconnected_connectedComponentIn (p '' O m) V
    (hp.isOpenMap _ (hOopen m)) (isOpen_biUnion fun k _ => hp.isOpenMap _ (hOopen k)) hcover
    ⟨p x, mem_connectedComponentIn hR', mem_image_of_mem p (hBO m hx)⟩ hnonempty
  obtain ⟨k, hk, v, hv, hvu⟩ := mem_iUnion₂.1 hzV
  exact (disjoint_left.1 hk) ⟨v, hOB k v hv (hvu ▸ hSR hzS), hvu⟩
    (mem_image_of_mem p (hOB m u hu (hSR hzS)))

omit [TopologicalSpace X] [TopologicalSpace N] [SimplyConnectedSpace X] in
/-- The image of a band meets the fibre over a point `c` of the arc in the image of one level. -/
theorem image_band_inter_preimage (hLF : ∀ x, Circle.exp (2 * π * L x) = F (p x))
    (hab1 : b < a + 1) {c : ℝ} (hc : c ∈ Icc a b) (m : ℤ) :
    p '' (L ⁻¹' Icc (a + m) (b + m)) ∩ F ⁻¹' {Circle.exp (2 * π * c)} =
      p '' (L ⁻¹' {c + m}) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hFx⟩
    exact ⟨x, eq_add_of_mem_band hLF hab1 hc hx hFx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    replace hx : L x = c + m := hx
    refine ⟨⟨x, ⟨by rw [hx]; linarith [hc.1], by rw [hx]; linarith [hc.2]⟩, rfl⟩, ?_⟩
    show F (p x) = _
    rw [← hLF x, hx]
    exact Circle.exp_eq_exp.2 ⟨m, by ring⟩

/-- The image of a retracting level is injective on fundamental groups in the base. -/
theorem injective_map_val_level (hp : IsCoveringMap p) (hL : Continuous L)
    (hLF : ∀ x, Circle.exp (2 * π * L x) = F (p x)) {t : ℝ}
    (ht : (L ⁻¹' {t}).IsRetractOf univ) (y : ↥(p '' (L ⁻¹' {t}))) :
    Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p '' (L ⁻¹' {t})), N)) y) :=
  hp.injective_map_val_image ht.isSimplyConnected (mem_level_of_path hL hLF) y

/-- The fundamental group of the image of a retracting level in a band is that of the image of
the band. -/
theorem bijective_map_inclusion_band (hp : IsCoveringMap p) (hL : Continuous L)
    (hLF : ∀ x, Circle.exp (2 * π * L x) = F (p x)) (hab : a ≤ b) (hab1 : b < a + 1)
    (ha : ∀ m : ℤ, (L ⁻¹' {a + m}).IsRetractOf univ)
    (hb : ∀ m : ℤ, (L ⁻¹' {b + m}).IsRetractOf univ) (m : ℤ) {c : ℝ} (hc : c = a ∨ c = b)
    (hsub : p '' (L ⁻¹' {c + m}) ⊆ p '' (L ⁻¹' Icc (a + m) (b + m)))
    (y : ↥(p '' (L ⁻¹' {c + m}))) :
    Bijective (FundamentalGroup.map (ContinuousMap.inclusion hsub) y) := by
  have hcI : c ∈ Icc a b := by rcases hc with rfl | rfl <;> constructor <;> linarith
  have ht : (L ⁻¹' {c + m}).IsRetractOf univ := by rcases hc with rfl | rfl <;> [exact ha m; exact hb m]
  refine ⟨?_, hp.surjective_map_inclusion_image
    (Set.IsRetractOf.preimage_Icc hL (by linarith) (ha m) (hb m)).isSimplyConnected
    ht.isSimplyConnected.isPathConnected
    (fun u hu => by
      simp only [mem_preimage, mem_singleton_iff] at hu
      exact ⟨by linarith [hcI.1], by linarith [hcI.2]⟩)
    (fun γ h0 hγ => mem_band_of_path hL hLF hab1 γ h0 fun s => image_band_subset hLF m (hγ s))
    (fun u hu hup => eq_add_of_mem_band hLF hab1 hcI hu ?_) y⟩
  · intro g g' h
    refine injective_map_val_level hp hL hLF ht y ?_
    have hfac : ∀ g : FundamentalGroup _ y,
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p '' (L ⁻¹' {c + m})), N))
          y g =
        FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p '' (L ⁻¹' Icc (a + m) (b + m))), N))
          (ContinuousMap.inclusion hsub y)
          (FundamentalGroup.map (ContinuousMap.inclusion hsub) y g) := by
      intro g
      induction g using Quotient.inductionOn with
      | h γ => rfl
    rw [hfac, hfac, h]
  · exact ((image_band_inter_preimage hLF hab1 hcI m).ge hup).2

/-- Every component over the arc is the image of a band and meets each end in a connected set,
the image of a level. -/
theorem exists_band_eq_connectedComponentIn (hp : IsCoveringMap p) (hL : Continuous L)
    (hLF : ∀ x, Circle.exp (2 * π * L x) = F (p x)) (hab : a ≤ b) (hab1 : b < a + 1)
    (ha : ∀ m : ℤ, (L ⁻¹' {a + m}).IsRetractOf univ)
    (hb : ∀ m : ℤ, (L ⁻¹' {b + m}).IsRetractOf univ) (hsurj : Surjective p) {y : N}
    (hy : F y ∈ (fun t => Circle.exp (2 * π * t)) '' Icc a b) :
    ∃ m : ℤ, ∀ c, (c = a ∨ c = b) →
      connectedComponentIn (F ⁻¹' ((fun t => Circle.exp (2 * π * t)) '' Icc a b)) y =
          p '' (L ⁻¹' Icc (a + m) (b + m)) ∧
        connectedComponentIn (F ⁻¹' ((fun t => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
            F ⁻¹' {Circle.exp (2 * π * c)} = p '' (L ⁻¹' {c + m}) ∧
        IsPathConnected (p '' (L ⁻¹' {c + m})) := by
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨m, hm⟩ := exists_mem_band hLF hy
  refine ⟨m, fun c hc => ?_⟩
  have h := hp.connectedComponentIn_preimage_arc hL hLF hab hab1 ha hb hsurj hm
  have hcI : c ∈ Icc a b := by rcases hc with rfl | rfl <;> constructor <;> linarith
  refine ⟨h, by rw [h, image_band_inter_preimage hLF hab1 hcI m], ?_⟩
  rcases hc with rfl | rfl
  · exact (ha m).isSimplyConnected.isPathConnected.image hp.continuous
  · exact (hb m).isSimplyConnected.isPathConnected.image hp.continuous

end IsCoveringMap
