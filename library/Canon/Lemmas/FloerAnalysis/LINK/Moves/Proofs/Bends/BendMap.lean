/-
Circles and discs carried to the surface of a bend.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.BendNode
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendPush
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendStabilises
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.Uniqueness

/-!
# The map of surfaces at a bend

The surface of a side without the centre of a bend is identified with the surface of the bend
without two ovals.  Families and systems off the centre go, with an oval added, to families and
systems of the bend, and discs go back and forth.

## Main definitions

* `FloerAnalysis.Link.IsFrontierSurface U e`: a surface parametrising the frontier of `U`.
* `FloerAnalysis.Link.IsBendMap`: the identification with its two ovals.
* `FloerAnalysis.Link.bendFamily`: a carried family with an oval in front.

## Main results

* `FloerAnalysis.Link.exists_isBendMap`: the identification exists.
* `FloerAnalysis.Link.IsFrontierSurface.genus_eq`: the genus of such a surface is that of a node.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon Canon.BirthModel MOV Bridge.Stable

variable {M : Canon.ClosedOrientedManifold 3} {K U V : Set M.carrier}
  {ψ : OpenPartialHomeomorph M.carrier Space}

/-- The surface `S` parametrises the frontier of `U` by `e`, the normal out of `U` coming last. -/
structure IsFrontierSurface {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (U : Set M.carrier) (e : S → M.carrier) : Prop where
  isEmbedding : IsEmbedding e
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e
  injective_mfderiv : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x)
  range_eq : range e = frontier U
  oriented : ∀ (x : S) (v : EuclideanSpace ℝ (Fin 3)),
    (∃ h : M.carrier → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (e x) ∧
      (∀ᶠ y in 𝓝 (e x), y ∈ U ↔ h y < 0) ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h (e x) v) →
    IsPositiveFrame (M.orientation.orient (e x)) fun i =>
      ![differential 𝓘(ℝ, ℂ) (𝓡 3) e x 1, differential 𝓘(ℝ, ℂ) (𝓡 3) e x Complex.I, v]
        (Fin.cast finrank_euclideanSpace_fin i)

/-- The surface of a placed diagram parametrises the frontier. -/
theorem IsFrontierSurface.of_isPlaced {D : PointedDiagram} {e : D.Surface → M.carrier}
    (h : IsPlaced D K U e) : IsFrontierSurface U e :=
  ⟨h.isEmbedding, h.contMDiff, h.injective_mfderiv, h.range_eq, h.oriented⟩

/-- A product neighbourhood of the frontier of a set to which a low side is moved by flows, with
the set at the negative heights. -/
private theorem exists_collar {N : SplittingNode M} {U : Set M.carrier}
    (hU : IsFlowMovable 3 N.middle.lowSide U) :
    ∃ C : N.middle.surface.carrier × ℝ → M.carrier,
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧
        (∀ p t, C (p, t) ∈ U ↔ t < 0) ∧ range (Diag.level C) = frontier U := by
  induction hU with
  | refl =>
    refine ⟨N.middle.collar, N.middle.isLocalDiffeomorph, N.middle.injective, fun p t => ?_, ?_⟩
    · refine ⟨fun h => ?_, fun h => .inr ⟨(p, t), ⟨mem_univ _, h⟩, rfl⟩⟩
      rcases h with h | ⟨⟨q, r⟩, ⟨-, hr⟩, he⟩
      · have : N.middle.collar (p, t) ∈ (N.flow.lowGraph ∪ N.flow.highGraph)ᶜ :=
          N.middle.range_eq ▸ mem_range_self _
        exact absurd (Or.inl h) this
      · obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (N.middle.injective he)
        exact hr
    · rw [N.middle.closure_lowSide.1]
      ext x
      simp [Diag.level]
  | @tail A B _ hAB ih =>
    obtain ⟨ψ, Y, hY, hψ, rfl⟩ := hAB
    obtain ⟨C, hC, hinj, hmem, hr⟩ := ih
    set h := hψ.timeDiffeo 1
    refine ⟨h ∘ C, h.isLocalDiffeomorph_diffeomorph_comp_iff.2 hC, h.injective.comp hinj,
      fun p t => h.injective.mem_set_image.trans (hmem p t), ?_⟩
    rw [show ψ 1 '' A = h '' A from rfl,
      show frontier (h '' A) = h '' frontier A from (h.toHomeomorph.image_frontier A).symm, ← hr]
    exact range_comp h (Diag.level C)

variable {S₀ S : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [TopologicalSpace S]
  [ChartedSpace ℂ S] {e₀ : S₀ → M.carrier} {e : S → M.carrier}

/-- The genus of a surface on the frontier of a moved low side is that of the node. -/
theorem IsFrontierSurface.genus_eq {N : SplittingNode M} {D : PointedDiagram}
    {e : D.Surface → M.carrier} (h : IsFrontierSurface U e)
    (hU : IsFlowMovable 3 N.middle.lowSide U) : D.genus = N.genus := by
  obtain ⟨C₁, hC₁, hC₁inj, -, hC₁r⟩ := exists_collar hU
  have hι : IsEmbedding (Diag.level C₁) :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hC₁.contMDiff.continuous hC₁inj
      hC₁.isOpenMap).isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  exact D.isOfType.genus_unique (Surface.IsOfType.of_homeomorph (isOfType_middle N)
    ((hι.toHomeomorph.trans (Homeomorph.setCongr (hC₁r.trans h.range_eq.symm))).trans
      h.isEmbedding.toHomeomorph.symm))

/-- The map `φ` identifies the surface of a side without `q` with that of a bend without the
ovals `a`, `b`. -/
structure IsBendMap (ψ : OpenPartialHomeomorph M.carrier Space) (e₀ : S₀ → M.carrier)
    (e : S → M.carrier) (q : S₀) (φ : OpenPartialHomeomorph S₀ S) (a b : Circle → S) : Prop where
  apply_eq : e₀ q = ψ.symm 0
  source_eq : φ.source = {q}ᶜ
  target_eq : φ.target = (range a ∪ range b)ᶜ
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ φ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm φ.target
  orientation : IsOrientationPreservingOn φ φ.source
  isSmoothEmbedding_left : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a
  isSmoothEmbedding_right : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b
  left_eq : ∀ u, e (a u) = ψ.symm (BendLevel.ovalLoop 1 1 u)
  right_eq : ∀ u, e (b u) = ψ.symm (BendLevel.ovalLoop (-1) 2 u)
  inter : ∃ c, range a ∩ range b = {c}
  crosses : ∀ s t, a s = b t → ((starRingEnd ℂ) (HeegaardFloer.velocity a s) *
    HeegaardFloer.velocity b t).im ≠ 0
  subset_closure : range b \ range a ⊆ closure φ.target
  fix : ∀ x, e₀ x ∉ ψ.source → x ∈ φ.source ∧ e (φ x) = e₀ x

/-- A surface of a side without a point is identified with one of a bend without two ovals. -/
theorem exists_isBendMap [RiemannSurface S₀] [CompactSpace S₀] [ConnectedSpace S₀]
    [RiemannSurface S] [CompactSpace S] [Nonempty S] (hU : IsFlatSide U)
    (h : IsBendChart K U V ψ) (h₀ : IsFrontierSurface U e₀) (h₁ : IsFrontierSurface V e) :
    ∃ (q : S₀) (φ : OpenPartialHomeomorph S₀ S) (a b : Circle → S),
      IsBendMap ψ e₀ e q φ a b := by
  obtain ⟨q, φ, a, b, c, hq, hsrc, htgt, hφ, hφ', hor, hae, hbe, hea, heb, hab, hX, hba, hfix⟩ :=
    exists_bendIdentification hU h h₀.isEmbedding h₀.contMDiff h₀.injective_mfderiv h₀.range_eq
      h₀.oriented h₁.isEmbedding h₁.contMDiff h₁.injective_mfderiv h₁.range_eq h₁.oriented
  exact ⟨q, φ, a, b, hq, hsrc, htgt, hφ, hφ', hor, hae, hbe, hea, heb, ⟨c, hab⟩, hX, hba,
    fun x hx => hfix x fun hs => absurd hs hx⟩

section

variable {X Y : Type*}

/-- The family `G` carried by `φ`, with the circle `a` in front. -/
def bendFamily {n m : ℕ} (φ : X → Y) (a : Circle → Y) (G : Fin n → Circle → X)
    (h : m = n + 1) : Fin m → Circle → Y :=
  fun i => (Fin.cons a fun j => φ ∘ G j : Fin (n + 1) → Circle → Y) (Fin.cast h i)

/-- The circle in front. -/
theorem bendFamily_zero {n m : ℕ} (φ : X → Y) (a : Circle → Y) (G : Fin n → Circle → X)
    (h : m = n + 1) : bendFamily φ a G h (Fin.cast h.symm 0) = a := by
  subst h
  rfl

/-- Each circle is the one in front or a carried one. -/
theorem bendFamily_cases {n m : ℕ} (φ : X → Y) (a : Circle → Y) (G : Fin n → Circle → X)
    (h : m = n + 1) (i : Fin m) :
    bendFamily φ a G h i = a ∨ ∃ j, bendFamily φ a G h i = φ ∘ G j := by
  subst h
  induction i using Fin.cases with
  | zero => exact .inl rfl
  | succ j => exact .inr ⟨j, rfl⟩

/-- The circles fill the images of the carried ones and the one in front. -/
theorem iUnion_bendFamily {n m : ℕ} (φ : X → Y) (a : Circle → Y) (G : Fin n → Circle → X)
    (h : m = n + 1) :
    (⋃ i, range (bendFamily φ a G h i)) = φ '' (⋃ j, range (G j)) ∪ range a := by
  subst h
  exact iUnion_range_cons_comp φ a G

/-- The ranges of the circles. -/
theorem range_range_bendFamily {n m : ℕ} (φ : X → Y) (a : Circle → Y) (G : Fin n → Circle → X)
    (h : m = n + 1) : range (range ∘ bendFamily φ a G h) =
      insert (range a) (range fun j => range (φ ∘ G j)) := by
  subst h
  show range (range ∘ (Fin.cons a fun j => φ ∘ G j : Fin (n + 1) → Circle → Y)) = _
  rw [Fin.comp_cons]
  exact Fin.range_cons _ _

end

namespace IsBendMap

variable {q : S₀} {φ : OpenPartialHomeomorph S₀ S} {a b : Circle → S}

/-- Points other than the centre are in the source. -/
theorem mem_source (hm : IsBendMap ψ e₀ e q φ a b) {x : S₀} (hx : x ≠ q) : x ∈ φ.source :=
  hm.source_eq ▸ hx

/-- An image is off both ovals. -/
theorem apply_notMem (hm : IsBendMap ψ e₀ e q φ a b) {x : S₀} (hx : x ≠ q) :
    φ x ∉ range a ∪ range b :=
  (hm.target_eq ▸ φ.map_source (hm.mem_source hx) : φ x ∈ (range a ∪ range b)ᶜ)

/-- The first oval is in the chart. -/
theorem left_mem (hm : IsBendMap ψ e₀ e q φ a b) (h : IsBendChart K U V ψ) (u : Circle) :
    e (a u) ∈ ψ.source :=
  hm.left_eq u ▸ ψ.map_target (h.2.1 (mem_closedBall_zero_iff.2
    ((norm_ovalDisc_le (by norm_num) _ _).trans (by norm_num))))

/-- The second oval is in the chart. -/
theorem right_mem (hm : IsBendMap ψ e₀ e q φ a b) (h : IsBendChart K U V ψ) (u : Circle) :
    e (b u) ∈ ψ.source :=
  hm.right_eq u ▸ ψ.map_target (h.2.1 (mem_closedBall_zero_iff.2
    ((norm_ovalDisc_le (by norm_num) _ _).trans (by norm_num))))

/-- The centre is in the chart. -/
theorem center_mem (hm : IsBendMap ψ e₀ e q φ a b) (h : IsBendChart K U V ψ) :
    e₀ q ∈ ψ.source :=
  hm.apply_eq ▸ ψ.map_target (h.2.1 (mem_closedBall_self (by norm_num)))

/-- Off the chart the surface of the bend comes from that of the side, in the same place. -/
theorem symm_apply_eq (hm : IsBendMap ψ e₀ e q φ a b) (h : IsBendChart K U V ψ)
    (h₀ : IsFrontierSurface U e₀) (h₁ : IsFrontierSurface V e) {y : S} (hy : e y ∉ ψ.source) :
    y ∈ φ.target ∧ e₀ (φ.symm y) = e y := by
  obtain ⟨x, hx⟩ : e y ∈ range e₀ :=
    h₀.range_eq.ge ((h.mem_frontier_iff_out hy).1 (h₁.range_eq.le (mem_range_self y)))
  obtain ⟨hxs, hfix⟩ := hm.fix x (hx ▸ hy)
  obtain rfl : φ x = y := h₁.isEmbedding.injective (hfix.trans hx)
  exact ⟨φ.map_source hxs, by rw [φ.left_inv hxs]; exact hx⟩

/-- What lies in a set holding the chart is on an oval or comes from the part of the old surface
in that set. -/
theorem eq_or_exists_of_mem (hm : IsBendMap ψ e₀ e q φ a b) {C : Set M.carrier}
    (hC : ψ.source ⊆ C) {y : S} (hy : e y ∈ C) :
    y ∈ range a ∪ range b ∨ ∃ x, e₀ x ∈ C ∧ x ≠ q ∧ φ x = y := by
  by_cases hab : y ∈ range a ∪ range b
  · exact .inl hab
  have ht : y ∈ φ.target := hm.target_eq ▸ hab
  refine .inr ⟨φ.symm y, ?_, hm.source_eq.le (φ.map_target ht), φ.right_inv ht⟩
  by_cases hs : e₀ (φ.symm y) ∈ ψ.source
  · exact hC hs
  · rwa [← (hm.fix _ hs).2, φ.right_inv ht]

variable {n m k : ℕ} {G H : Fin n → Circle → S₀} {w : Fin k → S₀}

/-- A pointed family goes, with the first oval in front, to a pointed family. -/
theorem isPointedFamily_left [RiemannSurface S₀] [CompactSpace S₀] [RiemannSurface S]
    (hm : IsBendMap ψ e₀ e q φ a b) (h : m = n + 1) (hG : INV.IsPointedFamily w G)
    (hq : q ∉ ⋃ i, range (G i)) (hw : ∀ i, w i ≠ q) :
    INV.IsPointedFamily (φ ∘ w) (bendFamily φ a G h) := by
  subst h
  exact isPointedFamily_stabilised hm.contMDiffOn hm.orientation hm.source_eq hm.target_eq
    hm.isSmoothEmbedding_left hm.subset_closure hG hq hw

/-- A pointed family goes, with the second oval in front, to a pointed family. -/
theorem isPointedFamily_right [RiemannSurface S₀] [CompactSpace S₀]
    [RiemannSurface S] (hm : IsBendMap ψ e₀ e q φ a b) (h : m = n + 1)
    (hG : INV.IsPointedFamily w G) (hq : q ∉ ⋃ i, range (G i)) (hw : ∀ i, w i ≠ q) :
    INV.IsPointedFamily (φ ∘ w) (bendFamily φ b G h) := by
  subst h
  refine isPointedFamily_stabilised hm.contMDiffOn hm.orientation hm.source_eq (B := range a)
    (by rw [hm.target_eq, union_comm]) hm.isSmoothEmbedding_right ?_ hG hq hw
  rw [hm.target_eq, union_comm]
  exact sdiff_subset_closure_compl hm.isSmoothEmbedding_left.contMDiff
    (isCompact_range hm.isSmoothEmbedding_right.contMDiff.continuous).isClosed

/-- Crossing families go, with the two ovals, to crossing families. -/
theorem crosses_bendFamily (hm : IsBendMap ψ e₀ e q φ a b) (h : m = n + 1)
    (hG : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (G i)) (hH : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (H i))
    (hGq : q ∉ ⋃ i, range (G i)) (hHq : q ∉ ⋃ i, range (H i))
    (hx : HeegaardFloer.CurveFamily.Crosses G H) :
    HeegaardFloer.CurveFamily.Crosses (bendFamily φ a G h) (bendFamily φ b H h) := by
  subst h
  exact crosses_stabilised hm.contMDiffOn hm.orientation hm.target_eq hm.crosses hG hH
    (fun i u => hm.mem_source fun e => hGq (mem_iUnion.2 ⟨i, u, e⟩))
    (fun i u => hm.mem_source fun e => hHq (mem_iUnion.2 ⟨i, u, e⟩)) hx

/-- Systems go, with either oval in front, to systems. -/
theorem isSystem_bendFamily [RiemannSurface S₀] [CompactSpace S₀] [RiemannSurface S]
    (hm : IsBendMap ψ e₀ e q φ a b) (h : m = n + 1) (hG : IsSystem ∅ G)
    (hq : q ∉ ⋃ i, range (G i)) :
    IsSystem ∅ (bendFamily φ a G h) ∧ IsSystem ∅ (bendFamily φ b G h) := by
  obtain ⟨δ, O, hδ, hO, hδ0, hδW⟩ := BP.exists_disc_within q
    ((isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hG.isSmoothEmbedding i).contMDiff.continuous).isClosed)
        |>.isOpen_compl.mem_nhds
        hq)
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 2 := by simp
  have hw : ∀ _ : Fin 1, δ 1 ≠ q := fun _ he => one_ne_zero (α := ℂ)
    (hδ.injOn (hO h1) (hO (mem_closedBall_self zero_le_two)) (he.trans hδ0.symm))
  have hwG : δ 1 ∉ ⋃ i, range (G i) := hδW (mem_image_of_mem δ h1)
  have hGp : INV.IsPointedFamily (fun _ : Fin 1 => δ 1) G :=
    ⟨hG.isSmoothEmbedding, hG.disjoint, fun _ => hwG, fun p hp => ⟨0,
      hG.isPreconnected_compl.subset_connectedComponentIn hp Subset.rfl hwG,
      fun _ _ => Subsingleton.elim _ _⟩⟩
  have hl := hm.isPointedFamily_left h hGp hq hw
  have hr := hm.isPointedFamily_right h hGp hq hw
  exact ⟨⟨hl.isSmoothEmbedding, hl.disjoint, fun _ => disjoint_empty _,
      isPreconnected_of_component rfl hl.component⟩,
    ⟨hr.isSmoothEmbedding, hr.disjoint, fun _ => disjoint_empty _,
      isPreconnected_of_component rfl hr.component⟩⟩

/-- A system with either oval in front leaves the other oval out of a connected set. -/
theorem isPreconnected_compl_bendFamily [T1Space S₀] (hm : IsBendMap ψ e₀ e q φ a b)
    (h : m = n + 1) (hG : IsSystem ∅ G) (hq : q ∉ ⋃ i, range (G i))
    (hGc : IsClosed (⋃ i, range (G i))) :
    IsPreconnected ((⋃ i, range (bendFamily φ a G h i)) ∪ range b)ᶜ ∧
      IsPreconnected ((⋃ i, range (bendFamily φ b G h i)) ∪ range a)ᶜ := by
  have hpre : IsPreconnected (φ '' ((⋃ i, range (G i))ᶜ \ {q})) :=
    (isPreconnected_sdiff_singleton hGc.isOpen_compl hG.isPreconnected_compl q).image _
      (φ.continuousOn.mono fun x hx => hm.mem_source hx.2)
  suffices key : ∀ {c d : Circle → S}, range c ∪ range d = range a ∪ range b →
      ((⋃ i, range (bendFamily φ c G h i)) ∪ range d)ᶜ = φ '' ((⋃ i, range (G i))ᶜ \ {q}) from
    ⟨key rfl ▸ hpre, key (union_comm _ _) ▸ hpre⟩
  intro c d hcd
  rw [iUnion_bendFamily, union_assoc, hcd]
  ext y
  constructor
  · intro hy
    have ht : y ∈ φ.target := hm.target_eq ▸ fun hab => hy (.inr hab)
    exact ⟨φ.symm y, ⟨fun hG' => hy (.inl ⟨_, hG', φ.right_inv ht⟩),
      hm.source_eq.le (φ.map_target ht)⟩, φ.right_inv ht⟩
  · rintro ⟨x, ⟨hxG, hxq⟩, rfl⟩ (⟨x', hx', he⟩ | hab)
    · exact hxG (φ.injOn (hm.mem_source fun h' => hq (h' ▸ hx')) (hm.mem_source hxq) he ▸ hx')
    · exact hm.apply_notMem hxq hab

/-- A disc in the surface of the bend is read on the old surface. -/
theorem isDisc_symm_comp [RiemannSurface S₀] [RiemannSurface S]
    (hm : IsBendMap ψ e₀ e q φ a b) {ξ : ℂ → S} {O : Set ℂ} (hξ : BP.IsDisc ξ O) :
    BP.IsDisc (φ.symm ∘ ξ) (O ∩ ξ ⁻¹' φ.target) := by
  have ho : IsOpen (O ∩ ξ ⁻¹' φ.target) :=
    hξ.contMDiffOn.continuousOn.isOpen_inter_preimage hξ.isOpen φ.open_target
  refine ⟨ho, hm.contMDiffOn_symm.comp (hξ.contMDiffOn.mono inter_subset_left) fun z hz => hz.2,
    fun x hx y hy he => hξ.injOn hx.1 hy.1 (φ.symm.injOn hx.2 hy.2 he), fun z hz => ?_⟩
  exact BP.det_mfderiv_comp_pos (hξ.mdifferentiableAt hz.1)
    ((hm.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hz.2)).mdifferentiableAt (by simp))
    (hξ.det_pos z hz.1)
    (Stab.det_mfderiv_symm_pos φ hm.contMDiffOn hm.contMDiffOn_symm hm.orientation hz.2)

/-- A disc of the old surface off the centre is read on the surface of the bend. -/
theorem isDisc_comp [RiemannSurface S₀] [RiemannSurface S]
    (hm : IsBendMap ψ e₀ e q φ a b) {δ : ℂ → S₀} {O : Set ℂ} (hδ : BP.IsDisc δ O)
    (hO : ∀ z ∈ O, δ z ≠ q) : BP.IsDisc (φ ∘ δ) O :=
  ⟨hδ.isOpen, hm.contMDiffOn.comp hδ.contMDiffOn fun z hz => hm.mem_source (hO z hz),
    fun _ hx _ hy he => hδ.injOn hx hy (φ.injOn (hm.mem_source (hO _ hx))
      (hm.mem_source (hO _ hy)) he),
    fun z hz => BP.det_mfderiv_comp_pos (hδ.mdifferentiableAt hz)
      ((hm.contMDiffOn.contMDiffAt
        (φ.open_source.mem_nhds (hm.mem_source (hO z hz)))).mdifferentiableAt (by simp))
      (hδ.det_pos z hz) (hm.orientation _ (hm.mem_source (hO z hz)))⟩

/-- Carried circles off the chart bound in the closed bend, as does the first oval. -/
theorem null_left (hm : IsBendMap ψ e₀ e q φ a b) (h : IsBendChart K U V ψ) (hn : m = n + 1)
    (hGs : ∀ i u, e₀ (G i u) ∉ ψ.source)
    (hnull : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U \ K ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e₀ (G i u)) (j : Fin m) :
    ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure V \ K ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = e (bendFamily φ a G hn j u) := by
  rcases bendFamily_cases φ a G hn j with hj | ⟨i, hj⟩
  · obtain ⟨F, hF, hFb⟩ := exists_disc_oval_lower h
    exact ⟨F, hF, fun ζ u hu => by rw [hj]; exact (hFb ζ u hu).trans (hm.left_eq u).symm⟩
  · obtain ⟨F, hF, hFb⟩ := exists_disc_lower h (fun u => e₀ (G i u))
      (disjoint_right.2 fun _ ⟨u, hu⟩ => hu ▸ hGs i u) (hnull i)
    exact ⟨F, hF, fun ζ u hu => by
      rw [hj]; exact (hFb ζ u hu).trans (hm.fix _ (hGs i u)).2.symm⟩

/-- Carried circles off the chart bound outside the bend, as does the second oval. -/
theorem null_right (hm : IsBendMap ψ e₀ e q φ a b) (h : IsBendChart K U V ψ) (hn : m = n + 1)
    (hGs : ∀ i u, e₀ (G i u) ∉ ψ.source)
    (hnull : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ \ K ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e₀ (G i u)) (j : Fin m) :
    ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Vᶜ \ K ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = e (bendFamily φ b G hn j u) := by
  rcases bendFamily_cases φ b G hn j with hj | ⟨i, hj⟩
  · obtain ⟨F, hF, hFb⟩ := exists_disc_oval_upper h
    exact ⟨F, hF, fun ζ u hu => by rw [hj]; exact (hFb ζ u hu).trans (hm.right_eq u).symm⟩
  · obtain ⟨F, hF, hFb⟩ := exists_disc_upper h (fun u => e₀ (G i u))
      (disjoint_right.2 fun _ ⟨u, hu⟩ => hu ▸ hGs i u) (hnull i)
    exact ⟨F, hF, fun ζ u hu => by
      rw [hj]; exact (hFb ζ u hu).trans (hm.fix _ (hGs i u)).2.symm⟩

end IsBendMap

end FloerAnalysis.Link

end
