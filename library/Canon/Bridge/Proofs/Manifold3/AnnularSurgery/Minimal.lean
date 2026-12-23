/-
A least surface with an annulus to the cusp part: the core is parallel to a rim circle there.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Euler
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.RimCircles

/-!
# Least surfaces and annuli to the cusp part

Surgery of a surface along an essential annulus to the cusp part gives components that are no
discs. If none is an annulus the complexity drops. An annulus among them joins an edge of the band
to a rim circle; if that circle is outside the cusp part one of the components is a smaller
surface, as it has fewer circles outside. So in a least surface the core is freely homotopic in
the surface to a rim circle inside the cusp part.

## Main results

* `Manifold3.AnnularSlab.exists_rim_homotopic_core_of_le_component`
-/

noncomputable section

open Set Function Topology unitInterval
open scoped Manifold ContDiff

namespace Manifold3.AnnularSlab

open Canon NormalSurfaces.Haken.Hierarchy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M} (A : AnnularSlab S)

/-- **A surface no worse than a component of its surgery has its annuli at the cusp part only.**
If an annulus with injective core runs from a surface to a part `P` of the boundary, and some
component of the surgered surface, once this is injective with bounded components, has no less
complexity relative to `P` than the surface, then the core is freely homotopic in the surface into
a rim circle inside `P`. -/
theorem exists_rim_homotopic_core_of_le_component (hor : IsOrientableManifold 3 M)
    (hS : IsSmoothTwoSidedSurface S) (hc : IsConnected S)
    (hb : (S ∩ manifoldBoundary 3 M).Nonempty) (hinj : Canon.IsPi1Injective S)
    (hT : IsSmoothTwoSidedSurface A.surgered)
    (hcore : ∀ u, Injective (FundamentalGroup.map A.core u)) {P : Set M}
    (hP : ∀ s u, A.annulus (s, u, 0) ∈ P)
    (hcomp : Canon.IsPi1Injective A.surgered →
      (∀ x ∈ A.surgered, (connectedComponentIn A.surgered x ∩ manifoldBoundary 3 M).Nonempty) →
      ∃ x ∈ A.surgered,
        cuspComplexity P S ≤ cuspComplexity P (connectedComponentIn A.surgered x)) :
    ∃ R ∈ rims S, R ⊆ P ∧ ∃ γ : C(Circle, S), (∀ u, (γ u : M) ∈ R) ∧
      ContinuousMap.Homotopic
        (⟨fun u => ⟨A.core u, (A.mem_iff _).2 rfl⟩, by fun_prop⟩ : C(Circle, S)) γ := by
  classical
  have := hor.1.secondCountable
  obtain ⟨g, b, hb0, hSt, hSχ⟩ := exists_isSurfaceOfType hor hS hc hb
  set T := A.surgered
  have hS2 := hS.isTopologicalManifoldWithBoundary
  have hTinj : Canon.IsPi1Injective T := A.isPi1Injective_surgered hS.1 hinj hS2 hcore
  have hpc : IsPathConnected S := by
    have := hS2.locallyPathConnectedSpace
    have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hc
    have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
  let ann := A.newRim
  have hann := A.newRim_mem
  let E : Bool → Set M := fun s => range (A.newRim s)
  obtain ⟨hrimsT, hEdisj, hEinj⟩ := A.rims_surgered hS.1
  have hEP : ∀ s, E s ⊆ P := fun s => range_subset_iff.2 (hP s)
  have hbS := ncard_rims hS hSt
  have hfS : (rims S).Finite := finite_of_ncard_pos (hbS ▸ hb0)
  have hbT : (rims T).ncard = b + 2 := by
    rw [hrimsT, ncard_union_eq hEdisj hfS (finite_range _), hbS]
    have hrange : range (fun s => range (A.newRim s)) = {E true, E false} := by
      ext R
      simp only [mem_range, Bool.exists_bool, mem_insert_iff, mem_singleton_iff]
      constructor <;> rintro (h | h)
      exacts [.inr h.symm, .inl h.symm, .inr h.symm, .inl h.symm]
    rw [hrange, ncard_pair hEinj]
  -- the components
  let C : Bool → Set M := fun s => connectedComponentIn T (ann s 1)
  have hEC : ∀ s, E s ⊆ C s := A.range_newRim_subset_component
  have hcomps : ∀ x ∈ T, ∃ s, connectedComponentIn T x = C s := fun x hx => by
    obtain ⟨s, hs⟩ := A.exists_rim_subset_component hS.1 hpc hx
    exact ⟨s, connectedComponentIn_eq (hs 1)⟩
  have hTb : ∀ x ∈ T, (connectedComponentIn T x ∩ manifoldBoundary 3 M).Nonempty := fun x hx => by
    obtain ⟨s, hs⟩ := hcomps x hx
    exact ⟨ann s 1, hs ▸ hEC s ⟨1, rfl⟩, (hann s 1).2⟩
  have htype : ∀ s, ∃ g' b' : ℕ, 0 < b' ∧ IsSurfaceOfType g' b' (C s) ∧
      HasEulerChar (C s) (surfaceEulerChar g' b') ∧ (rims (C s)).ncard = b' := fun s => by
    obtain ⟨g', b', hb', ht, hχ'⟩ := exists_isSurfaceOfType hor (hT.component (ann s 1))
      (isConnected_connectedComponentIn_iff.2 (hann s 1).1)
      ⟨ann s 1, hEC s ⟨1, rfl⟩, (hann s 1).2⟩
    exact ⟨g', b', hb', ht, hχ', ncard_rims (hT.component _) ht⟩
  choose gc bc hbc htc hχc hnc using htype
  have hnodisc : ∀ s, ¬ (gc s = 0 ∧ bc s = 1) := fun s h =>
    A.not_isSurfaceOfType_disc hcore s (by simpa [C, ann, h.1, h.2] using htc s)
  -- an annulus whose other circle is in the cusp part gives the result
  by_contra hgoal
  have hconc : ∀ s r, gc s = 0 → bc s = 2 → r ∈ rims (C s) → r ∈ rims S → ¬ r ⊆ P :=
    fun s r h1 h2 hr hrS hrP => hgoal ⟨r, hrS, hrP,
      A.exists_homotopic_core_rim hS.1 hT (by simpa [C, ann, h1, h2] using htc s) hr hrS⟩
  -- the Euler characteristics of the components add up to that of the surface
  have hsplitχ : ∀ w : Set T → ℤ, (∀ y : T, HasEulerChar (connectedComponent y)
      (w (connectedComponent y))) → ∀ hfin : (range (connectedComponent : T → Set T)).Finite,
      (∑ D ∈ hfin.toFinset, w D) = surfaceEulerChar g b := fun w hw hfin =>
    (A.hasEulerChar_of_surgered hS.1 (hasEulerChar_of_components hfin w hw)).unique hSχ
  have hcc : ∀ y : T, ∃ t, connectedComponent y = Subtype.val ⁻¹' C t := fun y => by
    obtain ⟨t, ht⟩ := hcomps y y.2
    exact ⟨t, by rw [← ht, connectedComponentIn_eq_image y.2, Subtype.coe_eta,
      preimage_image_eq _ Subtype.val_injective]⟩
  have hfin : (range (connectedComponent : T → Set T)).Finite :=
    (finite_range fun t => (Subtype.val ⁻¹' C t : Set T)).subset (range_subset_iff.2 fun y => by
      obtain ⟨t, ht⟩ := hcc y
      exact ⟨t, ht.symm⟩)
  let ψ : ∀ t, ↥(C t) ≃ₜ ↥(Subtype.val ⁻¹' C t : Set T) := fun t =>
    { toFun := fun z => ⟨⟨z, connectedComponentIn_subset _ _ z.2⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hχ : HasEulerChar T (surfaceEulerChar g b) := by
    have hex : ∀ y : T, ∃ χ, HasEulerChar (connectedComponent y) χ := fun y => by
      obtain ⟨t, ht⟩ := hcc y
      rw [ht]
      exact ⟨_, (hχc t).of_homeomorph (ψ t)⟩
    let w₀ : Set T → ℤ := fun D => if h : ∃ χ, HasEulerChar D χ then h.choose else 0
    have hw₀ : ∀ y : T, HasEulerChar (connectedComponent y) (w₀ (connectedComponent y)) :=
      fun y => by
        simp only [w₀, dif_pos (hex y)]
        exact (hex y).choose_spec
    exact hsplitχ w₀ hw₀ hfin ▸ hasEulerChar_of_components hfin w₀ hw₀
  obtain ⟨x, hx, hle⟩ := hcomp hTinj hTb
  have hsmall : ¬ ∀ y ∈ T, ∀ g' b' : ℕ,
      IsSurfaceOfType g' b' (connectedComponentIn T y) → 3 ≤ 2 * g' + b' := fun h =>
    false_of_surfaceComplexity_le_component hor hSt hT hTb hx
      (surfaceComplexity_le_of_cuspComplexity_le hle) hχ h
      fun _ g' b' ht => by
        have := ncard_rims hT ht
        omega
  have hall : ¬ ∀ s, 3 ≤ 2 * gc s + bc s := fun h => hsmall fun y hy g' b' ht => by
    obtain ⟨s, hs⟩ := hcomps y hy
    rw [hs] at ht
    obtain ⟨rfl, rfl⟩ := ht.unique (htc s)
    exact h s
  obtain ⟨s, hgs, hbs⟩ : ∃ s, gc s = 0 ∧ bc s = 2 := by
    obtain ⟨s, hs⟩ := not_forall.1 hall
    have := hbc s
    have := hnodisc s
    exact ⟨s, by omega, by omega⟩
  have hrimsC : ∀ s, rims (C s) = {R ∈ rims T | R ⊆ C s} := fun s =>
    rims_connectedComponentIn T _
  have hne : C true ≠ C false := fun h => by
    have hall : ∀ R ∈ rims T, R ⊆ C s := fun R hR => by
      obtain ⟨⟨y, hy⟩, hpre, hsub⟩ := rims_spec hR
      obtain ⟨s', hs'⟩ := hcomps y (hsub hy).1
      have hCs : C s' = C s := by cases s <;> cases s' <;> simp [h]
      exact (hpre.subset_connectedComponentIn hy (hsub.trans inter_subset_left)).trans
        (hs'.trans hCs).le
    have := hnc s
    rw [hrimsC, sep_eq_self_iff_mem_true.2 hall, hbT] at this
    omega
  have hdisj : Disjoint (C true) (C false) := disjoint_left.2 fun z h1 h2 =>
    hne ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)
  have hdisj' : ∀ t, Disjoint (C t) (C (!t)) := fun t => by
    cases t
    exacts [hdisj.symm, hdisj]
  have hunion : rims T = rims (C s) ∪ rims (C (!s)) := by
    rw [hrimsC, hrimsC]
    refine Subset.antisymm (fun R hR => ?_) (union_subset (sep_subset _ _) (sep_subset _ _))
    obtain ⟨⟨y, hy⟩, hpre, hsub⟩ := rims_spec hR
    obtain ⟨t, ht⟩ := hcomps y (hsub hy).1
    have hRC := (hpre.subset_connectedComponentIn hy (hsub.trans inter_subset_left)).trans ht.le
    rcases Bool.eq_or_eq_not t s with rfl | rfl
    exacts [.inl ⟨hR, hRC⟩, .inr ⟨hR, hRC⟩]
  have hdisjR : ∀ t, Disjoint (rims (C t)) (rims (C (!t))) := fun t => disjoint_left.2 fun R h1
    h2 =>
    have ⟨⟨y, hy⟩, _, hsub⟩ := rims_spec h1
    disjoint_left.1 (hdisj' t) (hsub hy).1 ((rims_spec h2).2.2 hy).1
  have hfC : ∀ t, (rims (C t)).Finite := fun t => finite_of_ncard_pos (hnc t ▸ hbc t)
  have hbsum : bc (!s) = b := by
    have h := congrArg Set.ncard hunion
    rw [hbT, ncard_union_eq (hdisjR s) (hfC _) (hfC _), hnc, hnc, hbs] at h
    omega
  -- the circle of the annulus on the old rim, outside the cusp part
  have hEmem : ∀ t, E t ∈ rims (C t) := fun t => by
    rw [hrimsC]
    exact ⟨hrimsT ▸ .inr ⟨t, rfl⟩, hEC t⟩
  have hann2 : ∀ t, gc t = 0 → bc t = 2 → {R ∈ rims (C t) | ¬ R ⊆ P}.ncard = 1 := fun t h1 h2 => by
    obtain ⟨r, hr, hrne⟩ := exists_ne_of_one_lt_ncard (by rw [hnc, h2]; norm_num) (E t)
    have hrS : r ∈ rims S := by
      have h := (hrimsC t ▸ hr).1
      rw [hrimsT] at h
      refine h.resolve_right ?_
      rintro ⟨t', rfl⟩
      obtain rfl : t' = !t := (Bool.eq_or_eq_not t' t).resolve_left fun h => hrne (h ▸ rfl)
      exact disjoint_left.1 (hdisj' t) ((rims_spec hr).2.2 ⟨1, rfl⟩).1 (hEC _ ⟨1, rfl⟩)
    have hpair : ({E t, r} : Set (Set M)) = rims (C t) :=
      eq_of_subset_of_ncard_le (pair_subset (hEmem t) hr)
        (by rw [ncard_pair hrne.symm, hnc, h2]) (hfC t)
    rw [ncard_eq_one]
    refine ⟨r, ?_⟩
    ext R
    rw [← hpair]
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨h, hR⟩ => h.resolve_left fun h' => hR (h' ▸ hEP t), fun h => ?_⟩
    exact ⟨.inr h, h.symm ▸ hconc t r h1 h2 hr hrS⟩
  have hn : rimsOutside P S = rimsOutside P (C s) + rimsOutside P (C (!s)) := by
    have h : {R ∈ rims S | ¬ R ⊆ P} =
        {R ∈ rims (C s) | ¬ R ⊆ P} ∪ {R ∈ rims (C (!s)) | ¬ R ⊆ P} := by
      ext R
      constructor
      · rintro ⟨hR, hRP⟩
        exact ((hunion ▸ hrimsT ▸ .inl hR : R ∈ rims (C s) ∪ rims (C (!s)))).imp
          (⟨·, hRP⟩) (⟨·, hRP⟩)
      · intro h
        have hR : R ∈ rims S ∪ range E ∧ ¬ R ⊆ P :=
          h.elim (fun h => ⟨hrimsT ▸ hunion ▸ .inl h.1, h.2⟩)
            fun h => ⟨hrimsT ▸ hunion ▸ .inr h.1, h.2⟩
        exact ⟨hR.1.resolve_right fun ⟨t, ht⟩ => hR.2 (ht ▸ hEP t), hR.2⟩
    simp only [rimsOutside, h]
    exact ncard_union_eq ((hdisjR s).mono (sep_subset _ _) (sep_subset _ _))
      ((hfC _).subset (sep_subset _ _)) ((hfC _).subset (sep_subset _ _))
  have hgsum : gc (!s) = g := by
    have hcc' : ∀ t, connectedComponent (⟨ann t 1, (hann t 1).1⟩ : T) = Subtype.val ⁻¹' C t :=
      fun t => by
        show _ = Subtype.val ⁻¹' connectedComponentIn T (ann t 1)
        rw [connectedComponentIn_eq_image (hann t 1).1, preimage_image_eq _ Subtype.val_injective]
    let w : Set T → ℤ := fun D =>
      if D = Subtype.val ⁻¹' C s then surfaceEulerChar (gc s) (bc s)
      else surfaceEulerChar (gc (!s)) (bc (!s))
    have hpre : (Subtype.val ⁻¹' C (!s) : Set T) ≠ Subtype.val ⁻¹' C s := fun h =>
      disjoint_left.1 (hdisj' s)
        (h.subset (show (⟨ann (!s) 1, (hann _ 1).1⟩ : T) ∈ Subtype.val ⁻¹' C (!s) from hEC _
          ⟨1, rfl⟩))
        (hEC _ ⟨1, rfl⟩)
    have hw : ∀ y : T, HasEulerChar (connectedComponent y) (w (connectedComponent y)) := fun y => by
      obtain ⟨t, ht⟩ := hcc y
      rw [ht]
      rcases Bool.eq_or_eq_not t s with rfl | rfl
      · simp only [w, if_true]
        exact (hχc _).of_homeomorph (ψ _)
      · simp only [w, if_neg hpre]
        exact (hχc _).of_homeomorph (ψ _)
    have hsum := hsplitχ w hw hfin
    have hfs : hfin.toFinset = {Subtype.val ⁻¹' C s, Subtype.val ⁻¹' C (!s)} := by
      ext D
      simp only [Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, mem_range]
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨t, ht⟩ := hcc y
        rcases Bool.eq_or_eq_not t s with rfl | rfl
        exacts [.inl ht, .inr ht]
      · rintro (rfl | rfl) <;> exact ⟨_, hcc' _⟩
    rw [hfs, Finset.sum_pair hpre.symm] at hsum
    simp only [w, if_true, if_neg hpre, hgs, hbs, hbsum, surfaceEulerChar] at hsum
    omega
  obtain ⟨t, ht⟩ := hcomps x hx
  rw [ht] at hle
  simp only [cuspComplexity, surfaceComplexity_eq hSt, surfaceComplexity_eq (htc t),
    Prod.Lex.toLex_le_toLex, EmbeddingLike.apply_eq_iff_eq, Prod.Lex.toLex_lt_toLex,
    Prod.mk.injEq] at hle
  have h1 : rimsOutside P (C s) = 1 := hann2 s hgs hbs
  rcases Bool.eq_or_eq_not t s with rfl | rfl
  · rw [hgs, hbs] at hle
    have hd := hnodisc (!t)
    rw [hgsum, hbsum] at hd
    by_cases hg : g = 0 ∧ b = 2
    · have : rimsOutside P (C (!t)) = 1 := hann2 _ (hgsum.trans hg.1) (hbsum.trans hg.2)
      omega
    · omega
  · rw [hgsum, hbsum] at hle
    omega

end Manifold3.AnnularSlab

end
