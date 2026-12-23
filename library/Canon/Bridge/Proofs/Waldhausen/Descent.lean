/-
The step from a minimal pair to the layer below it.
-/
import Canon.Bridge.Proofs.Waldhausen.FreeSide
import Canon.Bridge.Proofs.Waldhausen.PairWall

/-!
# Descending below a wall

For a minimal pair whose doubly cut surface bounds a piece in which it and the first boundary
inject, the side below that surface is a layer of smaller weight.  Either of its outcomes, a
reducing band or a complete system with a compressing band below off its rims, lifts: the first to
a reducing band of the layer, the second to a smaller pair, which there is not.

## Main definitions

* `WaldhausenSphere.HasCompleteSystem f₀ h`, `WaldhausenSphere.Resolves f₀ h`.

## Main results

* `WaldhausenSphere.PairCut.reducesIn_of_lower`, `WaldhausenSphere.PairCut.reducesIn_of_resolves`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise Manifold3.Sweep
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h f₀ : N → ℝ}

/-- A system of the lower part in which every band off its rims that is null there is null in the
surface with the discs, and an essential band null below, off the rims. -/
def HasCompleteSystem (f₀ h : N → ℝ) : Prop :=
  ∃ D : DiscSystem h, D.slabs ⊆ {x | f₀ x < 0} ∧
    (∀ a : Band h, Disjoint a.core D.rims → a.IsNullIn (lower f₀ h) →
      a.IsNullIn ({x | h x = 0} ∪ D.discs)) ∧
    ∃ d : Band h, d.IsEssential ∧ d.IsNullIn {x | h x ≤ 0} ∧ Disjoint d.core D.rims

/-- A layer with free groups below whose first boundary injects in the lower part and above but
not in the layer is reduced or has a complete system. -/
def Resolves (f₀ h : N → ℝ) : Prop :=
  IsLayer f₀ h (fun _ => 1) →
    (∀ x : {x // h x ≤ 0}, IsFreeGroup (FundamentalGroup {x // h x ≤ 0} x)) →
    InjectsIn f₀ (lower f₀ h) → InjectsIn f₀ {x | 0 ≤ f₀ x} →
    ¬ InjectsIn f₀ (body f₀ fun _ => 1) → ReducesIn f₀ h ∨ HasCompleteSystem f₀ h

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Sets with the same points have free groups together. -/
theorem isFreeGroup_congr {p q : N → Prop} (hpq : ∀ x, p x ↔ q x)
    (hq : ∀ x : {x // q x}, IsFreeGroup (FundamentalGroup {x // q x} x)) (x : {x // p x}) :
    IsFreeGroup (FundamentalGroup {x // p x} x) :=
  isFreeGroup_of_homotopyEquiv ((Homeomorph.refl N).subtype hpq).toHomotopyEquiv x hq

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

namespace PairCut

variable {P : SystemPair f₀ h} (C : PairCut P)

/-- The surface surgered along the second system has a collar below, inside the outside of the
doubly cut surface. -/
theorem nonempty_collarLeft : Nonempty (Collar C.left' C.g fun _ => 1) :=
  C.left'.nonempty_collar C.isCut_right.contMDiff.neg (regular_neg C.isCut_right.regular)
    C.isCut_left' contMDiff_const (fun _ hx => absurd hx one_ne_zero) fun _ _ => one_pos

/-- Where both cuts inject in the piece between them, the doubly cut surface injects above. -/
theorem injectsIn_nonneg (hl : IsLayer f₀ h fun _ => 1)
    (hf : InjectsIn f₀ (body f₀ C.g)) (hg : InjectsIn C.g (body f₀ C.g))
    (hout : InjectsIn f₀ {x | 0 ≤ f₀ x}) : InjectsIn C.g {x | 0 ≤ C.g x} := by
  intro F γ hF hFA hγF
  have hint : ∀ x, f₀ x = 0 → x ∈ interior {x | 0 ≤ C.g x} := fun x hx =>
    mem_interior.2 ⟨{x | 0 < C.g x}, fun y (hy : 0 < C.g y) => hy.le,
      isOpen_lt continuous_const C.isCut_left'.contMDiff.continuous, (C.pos_of_nonneg hl hx.ge).2⟩
  obtain ⟨F', hF', hF'A, hF'F⟩ := exists_disc_nonpos hl.contMDiff₀ hl.regular₀ hint
    (hf.mono fun x hx => ⟨hx.2, hx.1⟩) (hout.mono inter_subset_right) hF hFA fun z hz => by
      show f₀ (F z) ≤ 0
      refine le_of_not_gt fun hlt => (C.pos_of_nonneg hl hlt.le).2.ne' ?_
      rw [← hγF ⟨z, hz⟩]
      exact (γ ⟨z, hz⟩).2
  exact hg F' γ hF' (fun z hz => ⟨(hF'A hz).2, (hF'A hz).1⟩) fun u =>
    (hγF u).trans (hF'F u.2).symm

/-- An outcome for the layer below the doubly cut surface reduces the layer of a minimal pair. -/
theorem reducesIn_of_lower (o : Manifold.Orientation (𝓡 3) N) (hl : IsLayer f₀ h fun _ => 1)
    (hP : P.IsMinimal) (Cb : Collar C.left' C.g fun _ => 1)
    (hres : ReducesIn C.g Cb.fn ∨ HasCompleteSystem C.g Cb.fn) : ReducesIn f₀ h := by
  have hk : Continuous fun x => -C.g₂ x := C.isCut_right.contMDiff.continuous.neg
  have hDE : Disjoint P.left.rims P.right.slabs :=
    C.disjoint_slabs.mono_left P.left.rims_subset_slabs
  have hneg : ∀ x : N, (fun y => -h y) x = -h x := fun _ => rfl
  have hS2 : IsClosed P.right.slabs := isClosed_iUnion_of_finite P.right.isClosed_slab
  have hoff : ∀ x, x ∉ P.right.slabs → -C.g₂ x = 0 → -h x = 0 := fun x hx h0 =>
    (C.isCut_right.eq_zero_iff x hx).1 (neg_eq_zero.1 h0)
  rcases hres with ⟨a, hae, haL, haB⟩ | ⟨D, hD, hcomplete, d, hde, hdB, hdD⟩
  · -- a reducing band below lifts to a rim
    obtain ⟨a₀, ha₀⟩ := Cb.exists_raises a
    have ha₀e : a₀.IsEssential := (Cb.isEssential_iff hk ha₀).2 hae
    have ha₀n : a₀.IsNullIn ({x | -C.g₂ x = 0} ∪ P.left.discs) := by
      rw [← C.left'_discs, ← Cb.isNullIn_lower_iff ha₀]
      exact haL
    obtain ⟨D', Φ, hR, hj⟩ := exists_lift_bands (k := fun x => -C.g₂ x) o hl.contMDiff
      hl.regular hneg C.isCut_right (fun _ => rfl) hl.contMDiff₀ hl.regular₀ hl.pos_of_nonneg₀
      P.left_subset hDE ![a₀] (fun i j hij => absurd (Subsingleton.elim i j) hij) fun i => by
        rw [Subsingleton.elim i 0]
        exact ha₀n
    obtain ⟨j, hjr⟩ := hj 0
    obtain ⟨r, -, hrc, hrn⟩ := D'.exists_rimBand j
    have hΦ := hR.isLevelMove
    set a₁ := a₀.map (h' := fun x => -C.g₂ x) Φ fun x hx => (hΦ.apply_eq x).trans hx
    have hra : r.core = a₁.core := by
      rw [hrc, hjr, Band.core_map]
      rfl
    have hiff : ∀ A : Set N, {x | -C.g₂ x = 0} ⊆ A → (a₀.IsNullIn A ↔ a₁.IsNullIn A) :=
      fun A hA => hΦ.isNullIn_map_iff a₀ (b := a₁) (fun _ _ => rfl) hA
    refine ⟨r, r.isEssential_iff.2 fun hn => ?_, hrn.mono fun x hx => ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨F, hF, hFA, hFr⟩ := hn
      obtain ⟨F', hF', hF'A, hF'F⟩ := P.right.exists_disc_zeros hF
        (hFA.mono_right fun x hx => Or.inl (neg_eq_zero.2 hx))
        fun z hz => by
          rw [hFr (mem_sphere_zero_iff_norm.2 hz)]
          exact disjoint_left.1 hR.rims_disjoint (mem_iUnion.2
            ⟨j, hrc ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)⟩)
      have hr0 : r.IsNullIn {x | -C.g₂ x = 0} := by
        refine ⟨F', hF', fun z hz => ?_, fun z hz =>
          (hF'F z (mem_sphere_zero_iff_norm.1 hz)).trans (hFr hz)⟩
        have : F' z ∈ {x | C.g₂ x = 0} := C.isCut_right.zeros_eq ▸ hF'A hz
        exact neg_eq_zero.2 this
      exact a₀.isEssential_iff.1 ha₀e ((hiff _ Subset.rfl).2 (hr0.of_core_eq hra.symm))
    · exact (hR.slabs_subset (D'.discs_subset_slabs (mem_iUnion.2 ⟨j, hx⟩)) : f₀ x < 0).le
    · exact D'.disc_subset_nonneg j hx
    · have h1 : a₁.IsNullIn {x | -C.g₂ x ≤ 0} :=
        (hiff _ fun x hx => le_of_eq hx).1 ((Cb.isNullIn_nonpos_iff ha₀).1 haB)
      exact (h1.of_core_eq hra).mono fun x (hx : -C.g₂ x ≤ 0) =>
        neg_nonneg.1 (C.isCut_right.nonneg_of_nonneg (neg_nonpos.1 hx))
  · -- a complete system below gives a smaller pair
    exfalso
    choose r hrz hrc hrn using D.exists_rimBand
    choose b hb using fun i => Cb.exists_raises (r i)
    obtain ⟨c, hc⟩ := Cb.exists_raises d
    have hbd : Pairwise (Disjoint on fun i => (b i).core) := fun i j hij =>
      (Cb.disjoint_core_iff (hb i) (hb j)).2 ((hrc i).symm ▸ (hrc j).symm ▸
        (D.pairwise_disjoint hij).mono ((D.rim_subset_disc i).trans (D.disc_subset_slab i))
          ((D.rim_subset_disc j).trans (D.disc_subset_slab j)))
    have hbn : ∀ i, (b i).IsNullIn ({x | -C.g₂ x = 0} ∪ P.left.discs) := fun i => by
      rw [← C.left'_discs, ← Cb.isNullIn_lower_iff (hb i)]
      exact (hrn i).mono fun x hx =>
        ⟨(hD (D.discs_subset_slabs (mem_iUnion.2 ⟨i, hx⟩)) : C.g x < 0).le,
          D.disc_subset_nonneg i hx⟩
    have hcb : ∀ i, Disjoint c.core (b i).core := fun i =>
      (Cb.disjoint_core_iff hc (hb i)).2 ((hrc i).symm ▸ hdD.mono_right (subset_iUnion D.rim i))
    have hcompl : ∀ a : Band fun x => -C.g₂ x, (∀ i, Disjoint a.core (b i).core) →
        a.IsNullIn ({x | -C.g₂ x = 0} ∪ P.left.discs) →
        ∀ A : Set N, {x | -C.g₂ x = 0} ⊆ A → (∀ i, (b i).IsNullIn A) → a.IsNullIn A := by
      intro a had han A hA hbA
      obtain ⟨a', ha'⟩ := Cb.exists_lowers a
      have hoffD : Disjoint a'.core D.rims := disjoint_iUnion_right.2 fun i =>
        hrc i ▸ (Cb.disjoint_core_iff ha' (hb i)).1 (had i)
      obtain ⟨F, hF, hFA, hFa⟩ := hcomplete a' hoffD (by
        rw [Cb.isNullIn_lower_iff ha', C.left'_discs]
        exact han)
      obtain ⟨φ, hφ, hφm, hφb⟩ := Cb.exists_top hk
      have hmem : ∀ (e : Band fun x => -C.g₂ x), ∀ z ∈ sphere (0 : ℂ) 1,
          -C.g₂ (e.toFun z) = 0 := fun e z hz =>
        e.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))
      obtain ⟨F', hF', hF'A, hF'φ⟩ := DiscSystem.exists_disc_of_rims_null (D := D) hφ
        (fun x hx => hA (hφm hx)) (hk.add continuous_const) (fun i => by
          obtain ⟨G, hG, hGA, hGb⟩ := hbA i
          refine ⟨G, hG, hGA, fun z hz => ?_⟩
          rw [hGb hz, ← hrz i z hz, ← hb i z hz, hφb _ (hmem _ z hz)])
        hF hFA fun z hz => by
          rw [hFa (mem_sphere_zero_iff_norm.2 hz)]
          exact a'.map_eq_zero z (Band.norm_mem hz)
      refine ⟨F', hF', hF'A, fun z hz => ?_⟩
      rw [hF'φ z (mem_sphere_zero_iff_norm.1 hz), hFa hz, ← ha' z hz, hφb _ (hmem _ z hz)]
    obtain ⟨D', Φ, hR, -, hcD⟩ := exists_lift_complete (k := fun x => -C.g₂ x) o hl.contMDiff
      hl.regular hneg C.isCut_right (fun _ => rfl) hl.contMDiff₀ hl.regular₀ hl.pos_of_nonneg₀
      P.left_subset hDE b hbd hbn c hcb hcompl
    have hΦ := hR.isLevelMove
    set c₁ := c.map (h' := fun x => -C.g₂ x) Φ fun x hx => (hΦ.apply_eq x).trans hx
    have hiff : ∀ A : Set N, {x | -C.g₂ x = 0} ⊆ A → (c.IsNullIn A ↔ c₁.IsNullIn A) :=
      fun A hA => hΦ.isNullIn_map_iff c (b := c₁) (fun _ _ => rfl) hA
    obtain ⟨hcD', hc₁s⟩ := disjoint_union_right.1
      (show Disjoint c₁.core (D'.rims ∪ P.right.slabs) from (Band.core_map c Φ _).symm ▸ hcD)
    obtain ⟨ch, hch⟩ := exists_band_off hS2 hoff c₁ hc₁s
    have hchc : ch.core = c₁.core := Band.core_congr ch c₁ hch
    have hc₁n : c₁.IsNullIn {x | -C.g₂ x ≤ 0} :=
      (hiff _ fun x hx => le_of_eq hx).1 ((Cb.isNullIn_nonpos_iff hc).1 hdB)
    obtain ⟨D₂, -, hr₂, -, -, hlt₂, -⟩ := P.right.exists_cons_band hl.contMDiff.neg
      (regular_neg hl.regular) (f₀ := fun _ => -1) contMDiff_const
      (fun x hx => by norm_num at hx) (fun x hx => by norm_num at hx)
      (fun x _ => (by norm_num : (-1 : ℝ) < 0)) C.isCut_right ch (hchc ▸ hc₁s)
      ((SpansIn.congr hc₁n hch.symm).mono fun x (hx : -C.g₂ x ≤ 0) =>
        ⟨by norm_num, neg_nonpos.1 hx⟩)
    have hless : D₂.weight < P.right.weight := hlt₂ fun hd => by
      have h1 : ch.IsNullIn P.right.zeros := ch.isNullIn_of_boundsDiscIn hd
      refine c.isEssential_iff.1 ((Cb.isEssential_iff hk hc).2 hde)
        ((hiff _ Subset.rfl).2 (SpansIn.congr (h1.mono ?_) hch))
      rw [← C.isCut_right.zeros_eq]
      exact fun x (hx : C.g₂ x = 0) => neg_eq_zero.2 hx
    refine hless.not_ge ((hP ⟨D', D₂, hR.slabs_subset, ?_,
      hR.weight_le.trans_lt P.left_lt, hless.trans P.right_lt⟩).2 hR.weight_le)
    rw [hr₂, hchc]
    exact disjoint_union_right.2
      ⟨hR.rims_disjoint.mono_right P.right.rims_subset_slabs, hcD'.symm⟩

/-- The bottom of a collar below the surface surgered along the second system has the weight of
that system. -/
theorem weight_collarLeft (Cb : Collar C.left' C.g fun _ => 1) :
    (DiscSystem.empty Cb.fn).weight = P.right.weight := by
  refine ((surfaceWeight_congr (Homeomorph.setCongr (DiscSystem.zeros_empty Cb.fn))).trans
    (Cb.surfaceWeight_eq C.isCut_right.contMDiff.continuous.neg)).trans
      (surfaceWeight_congr (Homeomorph.setCongr ?_))
  rw [← C.isCut_right.zeros_eq]
  exact Set.ext fun x => neg_eq_zero

/-- Below that bottom the groups are free with those below the surface. -/
theorem isFreeGroup_collarLeft (hl : IsLayer f₀ h fun _ => 1)
    (hfree : ∀ x : {x // h x ≤ 0}, IsFreeGroup (FundamentalGroup {x // h x ≤ 0} x))
    (Cb : Collar C.left' C.g fun _ => 1) (x : {x // Cb.fn x ≤ 0}) :
    IsFreeGroup (FundamentalGroup {x // Cb.fn x ≤ 0} x) :=
  Cb.isFreeGroup_nonpos (isFreeGroup_congr (fun x => neg_nonpos)
    (P.right.isFreeGroup_of_isCut hl.contMDiff.neg (regular_neg hl.regular)
      (isFreeGroup_congr (fun x => neg_nonneg) hfree) C.isCut_right)) x

/-- If the layers of smaller weight resolve and the doubly cut surface of a minimal pair does not
inject below, the layer is reduced. -/
theorem reducesIn_of_resolves (o : Manifold.Orientation (𝓡 3) N) (hl : IsLayer f₀ h fun _ => 1)
    (hP : P.IsMinimal)
    (hfree : ∀ x : {x // h x ≤ 0}, IsFreeGroup (FundamentalGroup {x // h x ≤ 0} x))
    (ih : ∀ f₁ h₁ : N → ℝ, (DiscSystem.empty h₁).weight < (DiscSystem.empty h).weight →
      Resolves f₁ h₁)
    (hg : InjectsIn C.g {x | 0 ≤ C.g x}) (hno : ¬ InjectsIn C.g {x | C.g x ≤ 0}) :
    ReducesIn f₀ h := by
  obtain ⟨Cb⟩ := C.nonempty_collarLeft
  exact C.reducesIn_of_lower o hl hP Cb (ih _ _ (C.weight_collarLeft Cb ▸ P.right_lt) Cb.isLayer
    (C.isFreeGroup_collarLeft hl hfree Cb) Cb.injectsIn hg fun hin =>
      hno (hin.mono fun x hx => ⟨hx, zero_le_one⟩))

end PairCut

end WaldhausenSphere
