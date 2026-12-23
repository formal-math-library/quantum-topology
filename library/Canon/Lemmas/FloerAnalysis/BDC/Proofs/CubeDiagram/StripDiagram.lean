/-
The circles over a layout in strips form a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripSheets

/-!
# The diagram of a layout

The lower arcs other than the gaps and the root, and a lift of the loop of each gap, give the
lower circles; the long upper arcs other than the root, the stub before each crossing on the under
strand, and a lift of each loop about a short upper arc give the upper circles.  Near each of
their points the circles are the preimage of one plane curve of a strip or of an upper arc.

## Main definitions

* `FloerAnalysis.BDC.StripLayout.IsLowerFamily`, `FloerAnalysis.BDC.StripLayout.IsUpperFamily`:
  what each circle and each neighbourhood of a point of the circles looks like.

## Main results

* `FloerAnalysis.BDC.StripLayout.exists_circles`: the circles form a Heegaard diagram.
-/

open Set Metric Topology Manifold Manifold3 BranchedCover BranchedCover.BridgeModel Filter

noncomputable section

namespace FloerAnalysis.BDC.StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (root : X)

/-- The plane curves of the lower circles in a strip. -/
def IsLowerCurve (x : X) (C : Set ℂ) : Prop :=
  C = gapRim ∨ ∃ r, r ≠ LowerRole.gap ∧ L.lowerIdx ⟨x, r⟩ ≠ L.rootLower root ∧
    C = lowerArc (L.turn x) (n := L.num x) r

/-- The upper arcs whose preimages are circles. -/
def IsFullUpper (i : Fin (g + 1)) : Prop :=
  i ≠ L.rootUpper root ∧ ∀ x r, r ≠ UpperRole.south → i ≠ L.upperIdx ⟨x, r⟩

/-- The lower circles are, near each point, over one curve of a strip; each covers a loop of a
gap or is the whole preimage of an arc. -/
structure IsLowerFamily (α : Fin g → Circle → Y) : Prop where
  local_eq : ∀ y ∈ ⋃ a, range (α a), ∃ x C z, L.IsLowerCurve root x C ∧ z ∈ C ∧
    π y = L.stripPoint x z ∧
      ∀ᶠ w in 𝓝 y, w ∈ (⋃ a, range (α a)) ↔ π w ∈ equatorPoint '' (L.place x '' C)
  circle : ∀ a, (∃ x, ∀ z ∈ gapRim, ∃ y ∈ range (α a), π y = L.stripPoint x z) ∨
    ∃ x r, r ≠ LowerRole.gap ∧ L.lowerIdx ⟨x, r⟩ ≠ L.rootLower root ∧
      range (α a) = π ⁻¹' (equatorPoint '' (L.place x '' lowerArc (L.turn x) (n := L.num x) r))

/-- The upper circles are, near each point, over one upper arc or one loop; each covers a loop or
is the whole preimage of an arc. -/
structure IsUpperFamily (β : Fin g → Circle → Y) : Prop where
  local_eq : ∀ y ∈ ⋃ b, range (β b),
    (∃ i, L.IsFullUpper root i ∧ π y ∈ equatorPoint '' L.data.upper i ∧
      ∀ᶠ w in 𝓝 y, w ∈ (⋃ b, range (β b)) ↔ π w ∈ equatorPoint '' L.data.upper i) ∨
    ∃ x r z, r ≠ UpperRole.south ∧ z ∈ upperRim (L.turn x) (n := L.num x) r ∧
      π y = L.stripPoint x z ∧ ∀ᶠ w in 𝓝 y, w ∈ (⋃ b, range (β b)) ↔
        π w ∈ equatorPoint '' (L.place x '' upperRim (L.turn x) (n := L.num x) r)
  circle : ∀ b, (∃ x r, r ≠ UpperRole.south ∧
      ∀ z ∈ upperRim (L.turn x) (n := L.num x) r, ∃ y ∈ range (β b), π y = L.stripPoint x z) ∨
    ∃ i, L.IsFullUpper root i ∧ range (β b) = π ⁻¹' (equatorPoint '' L.data.upper i)

/-- The circles lie over the arcs and over the boundaries of laminar discs, one for each arc but
the roots. -/
def IsOverLayout (α β : Fin g → Circle → Y) : Prop :=
  (∃ (σ : Fin g ≃ {i : Fin (g + 1) // i ≠ L.rootLower root})
      (Δ : Fin (g + 1) → closedBall (0 : ℂ) 1 → ℂ),
      (∀ x, Δ (L.lowerIdx ⟨x, .gap⟩) '' {v | ‖(v : ℂ)‖ = 1} = L.place x '' gapRim) ∧
      AreOverArcs π L.data.lower (L.rootLower root) L.lowerDiscs Δ σ α) ∧
    ∃ (σ : Fin g ≃ {i : Fin (g + 1) // i ≠ L.rootUpper root})
      (Δ : Fin (g + 1) → closedBall (0 : ℂ) 1 → ℂ),
      IsLaminar L.data.upper (L.rootUpper root) L.upperDiscs Δ ∧
      AreOverArcs π L.data.upper (L.rootUpper root) L.upperDiscs Δ σ β

variable {π}

omit [T2Space Y] in
/-- A lift of the boundary of a placed disc as a lift of a set of the plane. -/
theorem exists_rimLift {x : X} {f : ℂ ≃ₜ ℂ} {R : Set ℂ} (hf : f '' sphere 0 1 = R)
    {Δ : closedBall (0 : ℂ) 1 → ℂ} (hΔ : Δ = L.placedDisc x f) {γ : Circle → Y}
    (hγ : Continuous γ) (hlift : ∀ v, π (γ v) = equatorPoint (Δ (rimPoint v))) :
    ∃ τ : ℂ → Y, ContinuousOn τ R ∧
      (∀ z ∈ R, π (τ z) = L.stripPoint x z ∧ τ z ∈ range γ) ∧
      ∀ v : Circle, f v ∈ R ∧ π (γ v) = L.stripPoint x (f v) ∧ τ (f v) = γ v := by
  classical
  have hmem : ∀ z ∈ R, f.symm z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    obtain ⟨v, hv, rfl⟩ := hf.ge hz
    rwa [f.symm_apply_apply]
  have hlift' : ∀ v : Circle, π (γ v) = L.stripPoint x (f v) := fun v => by
    rw [hlift, hΔ]; rfl
  let τ : ℂ → Y := fun z => if h : f.symm z ∈ sphere (0 : ℂ) 1 then γ ⟨f.symm z, h⟩ else γ 1
  have hτ : ∀ z, ∀ h : f.symm z ∈ sphere (0 : ℂ) 1, τ z = γ ⟨f.symm z, h⟩ := fun z h => dif_pos h
  refine ⟨τ, ?_, fun z hz => ?_, fun v => ⟨hf.le (mem_image_of_mem _ v.2), hlift' v, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hγ.comp (Continuous.subtype_mk (f.symm.continuous.comp continuous_subtype_val)
      fun z : R => hmem z z.2)).congr fun z => (hτ z (hmem z z.2)).symm
  · rw [hτ z (hmem z hz)]
    exact ⟨(hlift' _).trans (by simp), mem_range_self _⟩
  · have h : f.symm (f (v : ℂ)) ∈ sphere (0 : ℂ) 1 := by rw [f.symm_apply_apply]; exact v.2
    rw [hτ _ h]
    exact congrArg γ (Subtype.ext (f.symm_apply_apply _))

/-- The boundary of an embedded disc in a strip comes from one point of the strip. -/
theorem rim_eq_of_stripPoint {x x' : X} {z z' : ℂ} (hz : z ∈ strip (L.turn x) (L.num x))
    (hz' : z' ∈ strip (L.turn x') (L.num x')) (h : L.stripPoint x z = L.stripPoint x' z') :
    x = x' ∧ z = z' :=
  L.place_inj hz hz' (equatorPoint_injective h)

variable {s : Fin 2 → C(L.data.upperOff, Y)}

/-- **The circles.**  There are circles as named, forming a Heegaard diagram. -/
theorem exists_circles (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hs : ∀ i x, π (s i x) = (x : sphere _ _)) (hne : ∀ x, s 0 x ≠ s 1 x)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ i, s i ⟨π y, hy⟩ = y) :
    ∃ α β : Fin g → Circle → Y, L.IsStripCircles π root s α β ∧
      IsHeegaardDiagram g (π ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)))
        (π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1)) α β ∧
      L.IsLowerFamily π root α ∧ L.IsUpperFamily π root β ∧ L.IsOverLayout π root α β := by
  classical
  obtain ⟨Δ, f, hl, hΔ⟩ := L.exists_isLaminar_lower root
  obtain ⟨Δ', f', hu, hΔ'⟩ := L.exists_isLaminar_upper root
  let sA := finSuccAboveEquiv (L.rootLower root)
  let sB := finSuccAboveEquiv (L.rootUpper root)
  -- a point off the axes of the loop of a gap
  let z₀ : ℂ := ⟨83 / 10, 1 / 2⟩
  have hz₀ : z₀ ∈ gapCorner (83 / 10) (7 / 10) := by
    refine ⟨mem_gapRim.2 ⟨?_, Or.inr (Or.inl rfl)⟩, ?_, ?_⟩ <;> norm_num [z₀]
  have hoff₀ : ∀ x, L.stripPoint x z₀ ∈ L.data.upperOff := fun x =>
    (L.stripPoint_mem_upperOff_iff (gapDisc_subset_strip hz₀.1.1)).2 fun h =>
      ((mem_upperSet_iff_of_mem_gapRim hz₀.1).1 h).elim (by norm_num [z₀]) (by norm_num [z₀])
  have hrimoff : ∀ x, ∀ r : UpperRole (L.num x), ∀ z ∈ upperRim (L.turn x) r,
      L.stripPoint x z ∈ L.data.upperOff := fun x r z hz =>
    (L.stripPoint_mem_upperOff_iff (upperDisc_subset_strip r hz.1)).2
      (notMem_upperSet_of_mem_upperRim hz)
  have honSheet : ∀ i x z, L.stripPoint x z ∈ L.data.upperOff →
      π (L.onSheet s i x z) = L.stripPoint x z := fun i x z h => by
    rw [L.onSheet_eq s i h, hs]
  -- the points through which the loops are lifted
  let yA : Fin g → Y := fun a => if h : ∃ x, L.lowerIdx ⟨x, .gap⟩ = (sA a).1 then
    L.onSheet s (gapSheet (L.turn h.choose) (L.num h.choose) z₀) h.choose z₀
    else s 0 ⟨_, L.pole_mem_upperOff⟩
  let yB : Fin g → Y := fun b =>
    if h : ∃ q : {q : Σ x, UpperRole (L.num x) // q.2 ≠ .south}, L.upperIdx q.1 = (sB b).1 then
      L.onSheet s (upperSheet h.choose.1.2) h.choose.1.1 (f' h.choose.1 1)
    else s 0 ⟨_, L.pole_mem_upperOff⟩
  obtain ⟨α, hα, hαl⟩ := L.data.exists_areOverArcs hπ (ε := -1) (ε' := 1) (by decide)
    L.data.isArc_lower L.data.disjoint_lower L.data.points_eq_lower
    L.data.hemisphere_neg_one_mem_carrier_iff hl sA yA (fun a ha => by
      have h : ∃ x, L.lowerIdx ⟨x, .gap⟩ = (sA a).1 := ha
      obtain ⟨hfs, hfd⟩ := hΔ h.choose
      obtain ⟨v, hv, hvz⟩ := hfs.ge hz₀.1
      refine ⟨⟨v, hv⟩, ?_⟩
      rw [show yA a = _ from dif_pos h, honSheet _ _ _ (hoff₀ _),
        show Δ (sA a).1 = _ from (congrArg Δ h.choose_spec.symm).trans hfd, ← hvz]
      rfl)
  obtain ⟨β, hβ, hβl⟩ := L.data.exists_areOverArcs hπ (ε := 1) (ε' := -1) (by decide)
    L.data.isArc_upper L.data.disjoint_upper rfl L.data.hemisphere_one_mem_carrier_iff hu sB yB
    (fun b hb => by
      have h : ∃ q : {q : Σ x, UpperRole (L.num x) // q.2 ≠ .south},
          L.upperIdx q.1 = (sB b).1 := hb
      obtain ⟨hfs, hfd⟩ := hΔ' h.choose.1.1 h.choose.1.2 h.choose.2
      have hmem : f' h.choose.1 1 ∈ upperRim (L.turn h.choose.1.1) h.choose.1.2 :=
        hfs.le ⟨1, by simp, rfl⟩
      refine ⟨1, ?_⟩
      rw [show yB b = _ from dif_pos h, honSheet _ _ _ (hrimoff _ _ _ hmem),
        show Δ' (sB b).1 = _ from (congrArg Δ' h.choose_spec.symm).trans hfd]
      rfl)
  have hD := L.data.isHeegaardDiagram hπ hl hα hu hβ
  -- the loop circles follow the named sheets
  have hgap : ∀ a x, (sA a).1 = L.lowerIdx ⟨x, .gap⟩ → ∃ τ : ℂ → Y,
      (∀ z ∈ gapRim, π (τ z) = L.stripPoint x z ∧ τ z ∈ range (α a)) ∧
      (∀ y ∈ range (α a), ∃ z ∈ gapRim, π y = L.stripPoint x z ∧ y = τ z) ∧
      ∀ z ∈ gapRim, z.re ≠ 0 → z.im ≠ 0 →
        τ z = L.onSheet s (gapSheet (L.turn x) (L.num x) z) x z := by
    intro a x hax
    obtain ⟨hlift, w, hw⟩ := hαl a ⟨x, hax.symm⟩
    obtain ⟨hfs, hfd⟩ := hΔ x
    obtain ⟨τ, hτc, hτ, hτf⟩ := L.exists_rimLift hfs (hax ▸ hfd) (hα.isEmbedding a).continuous hlift
    refine ⟨τ, hτ, ?_, fun z hz hre him => L.gapLift_eq hs hne hπ hall hτc
      (fun z hz => (hτ z hz).1) hz₀ ?_ hz hre him⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨_, (hτf v).1, (hτf v).2.1, (hτf v).2.2.symm⟩
    · have h : ∃ x, L.lowerIdx ⟨x, .gap⟩ = (sA a).1 := ⟨x, hax.symm⟩
      have hx : h.choose = x :=
        congrArg Sigma.fst (L.lowerIdx.injective (h.choose_spec.trans hax))
      rw [show yA a = _ from dif_pos h, hx] at hw
      obtain ⟨h1, h2, h3⟩ := hτf w
      have hwz : f x w = z₀ := (L.rim_eq_of_stripPoint (gapDisc_subset_strip h1.1)
        (gapDisc_subset_strip hz₀.1.1) (h2.symm.trans (by rw [hw, honSheet _ _ _ (hoff₀ x)]))).2
      rw [← hwz, h3, hw, hwz]
  have hloop : ∀ b x r, r ≠ UpperRole.south → (sB b).1 = L.upperIdx ⟨x, r⟩ → ∃ τ : ℂ → Y,
      (∀ z ∈ upperRim (L.turn x) (n := L.num x) r,
        π (τ z) = L.stripPoint x z ∧ τ z ∈ range (β b)) ∧
      (∀ y ∈ range (β b), ∃ z ∈ upperRim (L.turn x) (n := L.num x) r,
        π y = L.stripPoint x z ∧ y = τ z) ∧
      ∀ z ∈ upperRim (L.turn x) (n := L.num x) r, τ z = L.onSheet s (upperSheet r) x z := by
    intro b x r hr hbx
    obtain ⟨hlift, w, hw⟩ := hβl b ⟨⟨⟨x, r⟩, hr⟩, hbx.symm⟩
    obtain ⟨hfs, hfd⟩ := hΔ' x r hr
    obtain ⟨τ, hτc, hτ, hτf⟩ := L.exists_rimLift hfs (hbx ▸ hfd) (hβ.isEmbedding b).continuous hlift
    refine ⟨τ, hτ, ?_, fun z hz => ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨_, (hτf v).1, (hτf v).2.1, (hτf v).2.2.symm⟩
    · have h : ∃ q : {q : Σ x, UpperRole (L.num x) // q.2 ≠ .south}, L.upperIdx q.1 = (sB b).1 :=
        ⟨⟨⟨x, r⟩, hr⟩, hbx.symm⟩
      have hq : h.choose.1 = ⟨x, r⟩ := L.upperIdx.injective (h.choose_spec.trans hbx)
      rw [show yB b = _ from dif_pos h, hq] at hw
      simp only at hw
      obtain ⟨h1, h2, h3⟩ := hτf w
      have hone : f' ⟨x, r⟩ 1 ∈ upperRim (L.turn x) r := hfs.le ⟨1, by simp, rfl⟩
      have hwz : f' ⟨x, r⟩ w = f' ⟨x, r⟩ 1 := (L.rim_eq_of_stripPoint
        (upperDisc_subset_strip r h1.1) (upperDisc_subset_strip r hone.1)
        (h2.symm.trans (by rw [hw, honSheet _ _ _ (hrimoff x r _ hone)]))).2
      have hpre : IsPreconnected (upperRim (L.turn x) (n := L.num x) r) := by
        rw [← hfs]
        exact (isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _).image _
          (f' ⟨x, r⟩).continuous.continuousOn
      obtain ⟨i, hi⟩ := L.exists_eqOn_onSheet hs hne hπ hall hpre hone (hrimoff x r) hτc
        (fun z hz => (hτ z hz).1)
      have hi1 : i = upperSheet r := L.sheet_injective hne ⟨_, hrimoff x r _ hone⟩ (by
        show s i _ = s (upperSheet r) _
        rw [← L.onSheet_eq s i (hrimoff x r _ hone), ← L.onSheet_eq s _ (hrimoff x r _ hone),
          ← hi hone, ← hw, ← hwz, h3])
      rw [hi hz, hi1]
  -- the circles over arcs
  have hαarc : ∀ i, i ≠ L.rootLower root → (∀ x, i ≠ L.lowerIdx ⟨x, .gap⟩) →
      ∃ a, (sA a).1 = i ∧ range (α a) = π ⁻¹' (equatorPoint '' L.data.lower i) := fun i hi hi' => by
    refine ⟨sA.symm ⟨i, hi⟩, by rw [Equiv.apply_symm_apply], ?_⟩
    have := hα.range_eq (sA.symm ⟨i, hi⟩) (by
      rw [Equiv.apply_symm_apply]
      rintro ⟨x, hx⟩
      exact hi' x hx.symm)
    rwa [Equiv.apply_symm_apply] at this
  have hβarc : ∀ i, L.IsFullUpper root i →
      ∃ b, (sB b).1 = i ∧ range (β b) = π ⁻¹' (equatorPoint '' L.data.upper i) := fun i hi => by
    refine ⟨sB.symm ⟨i, hi.1⟩, by rw [Equiv.apply_symm_apply], ?_⟩
    have := hβ.range_eq (sB.symm ⟨i, hi.1⟩) (by
      rw [Equiv.apply_symm_apply]
      rintro ⟨⟨⟨x, r⟩, hr⟩, hq⟩
      exact hi.2 x r hr hq.symm)
    rwa [Equiv.apply_symm_apply] at this
  have hαcases : ∀ a, (∃ x, (sA a).1 = L.lowerIdx ⟨x, .gap⟩) ∨
      ((sA a).1 ∉ L.lowerDiscs ∧ ∃ x r, r ≠ LowerRole.gap ∧
        L.lowerIdx ⟨x, r⟩ ≠ L.rootLower root ∧ (sA a).1 = L.lowerIdx ⟨x, r⟩ ∧
        range (α a) = π ⁻¹' (equatorPoint '' (L.place x '' lowerArc (L.turn x) r))) := by
    intro a
    by_cases ha : (sA a).1 ∈ L.lowerDiscs
    · obtain ⟨x, hx⟩ := ha
      exact Or.inl ⟨x, hx.symm⟩
    · obtain ⟨⟨x, r⟩, hxr⟩ := L.lowerIdx.surjective (sA a).1
      refine Or.inr ⟨ha, x, r, fun h => ha ⟨x, by rw [← hxr, h]⟩, hxr ▸ (sA a).2, hxr.symm, ?_⟩
      rw [hα.range_eq a ha, ← L.lower_eq, hxr]
  have hβcases : ∀ b, (∃ x r, r ≠ UpperRole.south ∧ (sB b).1 = L.upperIdx ⟨x, r⟩) ∨
      ((sB b).1 ∉ L.upperDiscs ∧ L.IsFullUpper root (sB b).1 ∧
        range (β b) = π ⁻¹' (equatorPoint '' L.data.upper (sB b).1)) := by
    intro b
    by_cases hb : (sB b).1 ∈ L.upperDiscs
    · obtain ⟨⟨⟨x, r⟩, hr⟩, hq⟩ := hb
      exact Or.inl ⟨x, r, hr, hq.symm⟩
    · exact Or.inr ⟨hb, ⟨(sB b).2, fun x r hr h => hb ⟨⟨⟨x, r⟩, hr⟩, h.symm⟩⟩,
        hβ.range_eq b hb⟩
  -- which circle lies over a point of a loop
  have hαrim : ∀ a x, ∀ z ∈ gapRim, ∀ y ∈ range (α a), π y = L.stripPoint x z →
      (sA a).1 = L.lowerIdx ⟨x, .gap⟩ := by
    intro a x z hz y hy hyz
    rcases hαcases a with ⟨x', hx'⟩ | ⟨-, x', r, -, -, -, hr⟩
    · obtain ⟨τ, -, hτ, -⟩ := hgap a x' hx'
      obtain ⟨z', hz', e, -⟩ := hτ y hy
      rw [hx', (L.rim_eq_of_stripPoint (gapDisc_subset_strip hz.1) (gapDisc_subset_strip hz'.1)
        (hyz.symm.trans e)).1]
    · rw [hr] at hy
      obtain ⟨_, ⟨z', hz', rfl⟩, e⟩ := hy
      obtain ⟨rfl, rfl⟩ := L.place_inj (lowerArc_subset_strip r hz') (gapDisc_subset_strip hz.1)
        (equatorPoint_injective (e.trans hyz))
      exact absurd hz (disjoint_left.1 (disjoint_lowerArc_gapRim r) hz')
  have hβrim : ∀ b x r, r ≠ UpperRole.south → ∀ z ∈ upperRim (L.turn x) (n := L.num x) r,
      ∀ y ∈ range (β b), π y = L.stripPoint x z → (sB b).1 = L.upperIdx ⟨x, r⟩ := by
    intro b x r hr z hz y hy hyz
    rcases hβcases b with ⟨x', r', hr', hb⟩ | ⟨-, -, hb⟩
    · obtain ⟨τ, -, hτ, -⟩ := hloop b x' r' hr' hb
      obtain ⟨z', hz', e, -⟩ := hτ y hy
      obtain ⟨rfl, rfl⟩ := L.rim_eq_of_stripPoint (upperDisc_subset_strip r hz.1)
        (upperDisc_subset_strip r' hz'.1) (hyz.symm.trans e)
      rcases lt_trichotomy (rank r) (rank r') with h | h | h
      · exact absurd (upperDisc_subset_inside hr hr' h hz.1) hz'.2
      · rw [rank_injective hr hr' h]
        exact hb
      · exact absurd (upperDisc_subset_inside hr' hr h hz'.1) hz.2
    · rw [hb, mem_preimage, hyz] at hy
      exact absurd ((equatorPoint_injective.mem_set_image).1 hy) fun hy =>
        notMem_upperSet_of_mem_upperRim hz
          (L.mem_upperSet_of_mem_upper (upperDisc_subset_strip r hz.1) hy)
  refine ⟨α, β, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hD, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨sA, Δ, fun x => by rw [(hΔ x).2, L.image_placedDisc_sphere (hΔ x).1], hα⟩, sB, Δ', hu, hβ⟩
  · intro i hi hi' y hy
    obtain ⟨a, -, ha⟩ := hαarc i hi hi'
    exact mem_iUnion.2 ⟨a, ha.ge hy⟩
  · intro y hy
    obtain ⟨a, ha⟩ := mem_iUnion.1 hy
    rcases hαcases a with ⟨x, hx⟩ | ⟨-, x, r, hr, hr', -, he⟩
    · obtain ⟨τ, -, hτ, -⟩ := hgap a x hx
      obtain ⟨z, hz, e, -⟩ := hτ y ha
      exact ⟨x, z, e, Or.inl hz⟩
    · rw [he] at ha
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := ha
      exact ⟨x, z, e.symm, Or.inr ⟨r, hr, hr', hz⟩⟩
  · intro x z hz hzoff y hy
    have hre : z.re ≠ 0 ∧ z.im ≠ 0 := by
      have := (L.stripPoint_mem_upperOff_iff (gapDisc_subset_strip hz.1)).1 hzoff
      rwa [mem_upperSet_iff_of_mem_gapRim hz, not_or] at this
    rw [← L.onSheet_eq s _ hzoff]
    constructor
    · intro hyU
      obtain ⟨a, ha⟩ := mem_iUnion.1 hyU
      obtain ⟨τ, -, hτ, hτs⟩ := hgap a x (hαrim a x z hz y ha hy)
      obtain ⟨z', hz', e, rfl⟩ := hτ y ha
      obtain ⟨-, rfl⟩ := L.rim_eq_of_stripPoint (gapDisc_subset_strip hz'.1)
        (gapDisc_subset_strip hz.1) (e.symm.trans hy)
      exact hτs _ hz hre.1 hre.2
    · rintro rfl
      have hx : L.lowerIdx ⟨x, .gap⟩ ≠ L.rootLower root := fun h => hl.root_notMem ⟨x, h⟩
      obtain ⟨τ, hτ, -, hτs⟩ := hgap (sA.symm ⟨_, hx⟩) x (by rw [Equiv.apply_symm_apply])
      exact mem_iUnion.2 ⟨_, hτs z hz hre.1 hre.2 ▸ (hτ z hz).2⟩
  · intro i hi hi' y hy
    obtain ⟨b, -, hb⟩ := hβarc i ⟨hi, hi'⟩
    exact mem_iUnion.2 ⟨b, hb.ge hy⟩
  · intro y hy
    obtain ⟨b, hb⟩ := mem_iUnion.1 hy
    rcases hβcases b with ⟨x, r, hr, hbx⟩ | ⟨-, hfull, he⟩
    · obtain ⟨τ, -, hτ, -⟩ := hloop b x r hr hbx
      obtain ⟨z, hz, e, -⟩ := hτ y hb
      exact Or.inr ⟨x, r, z, hr, hz, e⟩
    · exact Or.inl ⟨_, hfull.1, hfull.2, he.le hb⟩
  · intro x r hr z hz hzoff y hy
    rw [← L.onSheet_eq s _ hzoff]
    constructor
    · intro hyU
      obtain ⟨b, hb⟩ := mem_iUnion.1 hyU
      obtain ⟨τ, -, hτ, hτs⟩ := hloop b x r hr (hβrim b x r hr z hz y hb hy)
      obtain ⟨z', hz', e, rfl⟩ := hτ y hb
      obtain ⟨-, rfl⟩ := L.rim_eq_of_stripPoint (upperDisc_subset_strip r hz'.1)
        (upperDisc_subset_strip r hz.1) (e.symm.trans hy)
      exact hτs _ hz
    · rintro rfl
      have hx : L.upperIdx ⟨x, r⟩ ≠ L.rootUpper root := fun h =>
        hu.root_notMem ⟨⟨⟨x, r⟩, hr⟩, h⟩
      obtain ⟨τ, hτ, -, hτs⟩ := hloop (sB.symm ⟨_, hx⟩) x r hr (by rw [Equiv.apply_symm_apply])
      exact mem_iUnion.2 ⟨_, hτs z hz ▸ (hτ z hz).2⟩
  · intro y hy
    obtain ⟨a, ha⟩ := mem_iUnion.1 hy
    rcases hαcases a with ⟨x, hx⟩ | ⟨hnot, x, r, hr, hr', hxr, he⟩
    · obtain ⟨τ, -, hτ, -⟩ := hgap a x hx
      obtain ⟨z, hz, e, -⟩ := hτ y ha
      have h := L.data.eventually_mem_circles_iff_loop hπ L.data.isArc_lower L.data.points_eq_lower
        hl hα hD.lower_disjoint (show (sA a).1 ∈ L.lowerDiscs from ⟨x, hx.symm⟩)
        (hαl a ⟨x, hx.symm⟩).1 ha
      rw [hx, (hΔ x).2, L.image_placedDisc_sphere (hΔ x).1] at h
      exact ⟨x, gapRim, z, Or.inl rfl, hz, e, h⟩
    · have h := BridgeData.eventually_mem_circles_iff_arc hα hD.lower_disjoint hnot ha
      rw [hxr, L.lower_eq] at h
      rw [he] at ha
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := ha
      exact ⟨x, _, z, Or.inr ⟨r, hr, hr', rfl⟩, hz, e.symm, h⟩
  · intro a
    rcases hαcases a with ⟨x, hx⟩ | ⟨-, x, r, hr, hr', -, he⟩
    · obtain ⟨τ, hτ, -, -⟩ := hgap a x hx
      exact Or.inl ⟨x, fun z hz => ⟨τ z, (hτ z hz).2, (hτ z hz).1⟩⟩
    · exact Or.inr ⟨x, r, hr, hr', he⟩
  · intro y hy
    obtain ⟨b, hb⟩ := mem_iUnion.1 hy
    rcases hβcases b with ⟨x, r, hr, hbx⟩ | ⟨hnot, hfull, he⟩
    · obtain ⟨τ, -, hτ, -⟩ := hloop b x r hr hbx
      obtain ⟨z, hz, e, -⟩ := hτ y hb
      have hmem : (sB b).1 ∈ L.upperDiscs := ⟨⟨⟨x, r⟩, hr⟩, hbx.symm⟩
      have h := L.data.eventually_mem_circles_iff_loop hπ L.data.isArc_upper rfl
        hu hβ hD.upper_disjoint hmem (hβl b hmem).1 hb
      rw [hbx, (hΔ' x r hr).2, L.image_placedDisc_sphere (hΔ' x r hr).1] at h
      exact Or.inr ⟨x, r, z, hr, hz, e, h⟩
    · exact Or.inl ⟨_, hfull, he.le hb,
        BridgeData.eventually_mem_circles_iff_arc hβ hD.upper_disjoint hnot hb⟩
  · intro b
    rcases hβcases b with ⟨x, r, hr, hbx⟩ | ⟨-, hfull, he⟩
    · obtain ⟨τ, hτ, -, -⟩ := hloop b x r hr hbx
      exact Or.inl ⟨x, r, hr, fun z hz => ⟨τ z, (hτ z hz).2, (hτ z hz).1⟩⟩
    · exact Or.inr ⟨_, hfull, he⟩

end FloerAnalysis.BDC.StripLayout
