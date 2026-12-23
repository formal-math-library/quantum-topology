/-
The replacement of double points by crossings, written out in coordinates.
-/
import Canon.Lemmas.Checks.DoublePoints.Unfolding

/-!
# Resolutions of a singular link in coordinates

`Checks.DoublePoints.isResolution_iff` writes out what it means that a link is obtained from a
singular link by replacing each double point with a crossing of a given sign.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Clasper Filter

noncomputable section

namespace Checks.DoublePoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c k : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation I M}
  {γ : SingularLink I M P c} {ε : γ.doublePoints → Bool} {L : Link I M P c}

omit [IsManifold I 1 M] in
/-- A tangent vector is a multiple of a coordinate vector exactly when its coordinates are. -/
theorem eq_smul_coordVector_iff {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hφ : ContMDiffOn I (𝓡 3) ∞ φ φ.source) (hφs : ContMDiff (𝓡 3) I ∞ φ.symm) {y : M}
    (hy : y ∈ φ.source) {w : E} {r : ℝ} {i : Fin 3} : w = r • coordVector I φ i (φ y) ↔
      mfderiv I (𝓡 3) φ y w = r • EuclideanSpace.single i (1 : ℝ) := by
  have h1 : MDifferentiableAt I (𝓡 3) φ y :=
    (hφ.contMDiffAt (φ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) I φ.symm (φ y) := hφs.mdifferentiableAt (by simp)
  have h3 : (φ.symm ∘ φ) =ᶠ[𝓝 y] id := by
    filter_upwards [φ.open_source.mem_nhds hy] with z hz
    exact φ.left_inv hz
  have h4 : (φ ∘ φ.symm) =ᶠ[𝓝 (φ y)] id := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hy)] with z hz
    exact φ.right_inv hz
  have h5 := (mfderiv_comp y h2 h1).symm.trans (h3.mfderiv_eq.trans mfderiv_id)
  have h1' : MDifferentiableAt I (𝓡 3) φ (φ.symm (φ y)) := by rwa [φ.left_inv hy]
  have h6 := (mfderiv_comp (φ y) h1' h2).symm.trans (h4.mfderiv_eq.trans mfderiv_id)
  have h7 : ∀ w : E, mfderiv (𝓡 3) I φ.symm (φ y) (mfderiv I (𝓡 3) φ y w) = w := fun w =>
    DFunLike.congr_fun h5 w
  have h8 : ∀ e : EuclideanSpace ℝ (Fin 3),
      mfderiv I (𝓡 3) φ y (mfderiv (𝓡 3) I φ.symm (φ y) e) = e := fun e =>
    (congrArg (fun q => (mfderiv I (𝓡 3) φ q : E →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (mfderiv (𝓡 3) I φ.symm (φ y) e)) (φ.left_inv hy)).symm.trans (DFunLike.congr_fun h6 e)
  constructor
  · rintro rfl
    exact (map_smul (mfderiv I (𝓡 3) φ y) r _).trans (congrArg (r • ·) (h8 _))
  · intro h
    rw [← h7 w]
    exact (congrArg (mfderiv (𝓡 3) I φ.symm (φ y)) h).trans
      (map_smul (mfderiv (𝓡 3) I φ.symm (φ y)) r _)

/-- **Replacing the double points of a singular link with crossings.**  Around the double points
there are disjoint balls with positively oriented coordinates onto `ℝ³` in which `γ` consists of the
first two coordinate axes, run through in the direction in which the coordinate grows.  The link `L`
is `γ`, except that the first axis is lifted over the second one, by a function `h ≥ 0` with
`h 0 > 0`, or lowered beneath it by the same amount. -/
theorem isResolution_iff : IsResolution o γ ε L ↔
    ∃ (φ : γ.doublePoints → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (h : ℝ → ℝ),
      (∀ p, (p : M) ∈ (φ p).source ∧ φ p p = 0 ∧ (φ p).target = univ ∧
        ContMDiffOn I (𝓡 3) ∞ (φ p) (φ p).source ∧ ContMDiff (𝓡 3) I ∞ (φ p).symm ∧
        IsPositiveFrame o (p : M) fun i =>
          mfderiv (𝓡 3) I (φ p).symm 0 (EuclideanSpace.single i (1 : ℝ))) ∧
      (Pairwise fun p q => Disjoint (φ p).source (φ q).source) ∧
      ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ (∀ s, 0 ≤ h s) ∧ 0 < h 0 ∧
      (∀ x, (∀ p, γ.curves x ∉ (φ p).source) → L.curves x = γ.curves x) ∧
      ∀ p x, γ.curves x ∈ (φ p).source → ∃ s r : ℝ, 0 < r ∧
        ((φ p (γ.curves x) = !₂[s, 0, 0] ∧
            mfderiv I (𝓡 3) (φ p) (γ.curves x) (velocity I γ.curves x : E) = !₂[r, 0, 0] ∧
            L.curves x = (φ p).symm !₂[s, 0, if ε p then h s else -h s]) ∨
          (φ p (γ.curves x) = !₂[0, s, 0] ∧
            mfderiv I (𝓡 3) (φ p) (γ.curves x) (velocity I γ.curves x : E) = !₂[0, r, 0] ∧
            L.curves x = γ.curves x)) := by
  constructor
  · rintro ⟨b, h, hb, hs, hc, hn, h0, h1, h2⟩
    refine ⟨fun p => (b p).coord, h, fun p => ⟨(b p).mem_source, (b p).coord_self, (b p).target_eq,
      (b p).contMDiffOn_coord, (b p).contMDiff_symm, (b p).isPositiveFrame⟩, hb, hs, hc, hn, h0,
      fun x hx => h1 x fun p hp => hx p (mem_source hp), fun p x hx => ?_⟩
    have hx' := hx
    rw [← mem_preimage, ← (b p).union_eq] at hx'
    rcases hx' with hx' | hx'
    · obtain ⟨s, r, e, hr, hv⟩ := (b p).along_first x hx'
      rw [← e, eq_smul_coordVector_iff (b p).contMDiffOn_coord (b p).contMDiff_symm hx,
        smul_single_zero] at hv
      exact ⟨s, r, hr, Or.inl ⟨e, hv, h2 p x hx' s e⟩⟩
    · obtain ⟨s, r, e, hr, hv⟩ := (b p).along_second x hx'
      rw [← e, eq_smul_coordVector_iff (b p).contMDiffOn_coord (b p).contMDiff_symm hx,
        smul_single_one] at hv
      exact ⟨s, r, hr, Or.inr ⟨e, hv, h1 x (notMem_first hb hx')⟩⟩
  · rintro ⟨φ, h, hφ, hb, hsm, hc, hn, h0, h1, h2⟩
    have := γ.t2Space
    have hγ := continuous_curves γ
    have hL := L.continuous_curves
    let A : γ.doublePoints → Set (CurveParam a c) := fun p => {x | γ.curves x ∈ (φ p).source ∧
      ∃ s r : ℝ, φ p (γ.curves x) = !₂[s, 0, 0] ∧ 0 < r ∧
        velocity I γ.curves x = r • coordVector I (φ p) 0 !₂[s, 0, 0] ∧
        L.curves x = (φ p).symm !₂[s, 0, if ε p then h s else -h s]}
    let B : γ.doublePoints → Set (CurveParam a c) := fun p => {x | γ.curves x ∈ (φ p).source ∧
      ∃ s r : ℝ, φ p (γ.curves x) = !₂[0, s, 0] ∧ 0 < r ∧
        velocity I γ.curves x = r • coordVector I (φ p) 1 !₂[0, s, 0] ∧ L.curves x = γ.curves x}
    have hAB : ∀ p x, γ.curves x ∈ (φ p).source → x ∈ A p ∨ x ∈ B p := fun p x hx => by
      obtain ⟨s, r, hr, ⟨e, hv, hl⟩ | ⟨e, hv, hl⟩⟩ := h2 p x hx
      · rw [← smul_single_zero, ← eq_smul_coordVector_iff (hφ p).2.2.2.1 (hφ p).2.2.2.2.1 hx,
          e] at hv
        exact Or.inl ⟨hx, s, r, e, hr, hv, hl⟩
      · rw [← smul_single_one, ← eq_smul_coordVector_iff (hφ p).2.2.2.1 (hφ p).2.2.2.2.1 hx,
          e] at hv
        exact Or.inr ⟨hx, s, r, e, hr, hv, hl⟩
    have hd : ∀ p, Disjoint (A p) (B p) := fun p => disjoint_left.2 fun x hx hx' => by
      obtain ⟨-, s, r, hs, hr, hv, -⟩ := hx
      obtain ⟨-, s', r', hs', -, hv', -⟩ := hx'
      have e := hs.symm.trans hs'
      have e0 : s = 0 := by simpa using congrFun (congrArg WithLp.ofLp e) 0
      have e1 : s' = 0 := by simpa using (congrFun (congrArg WithLp.ofLp e) 1).symm
      rw [hv, e0, e1, vec_zero] at hv'
      have hl : LinearIndependent ℝ fun i => coordVector I (φ p) i 0 :=
        (hφ p).2.2.2.2.2.linearIndependent
      rw [Fintype.linearIndependent_iff] at hl
      refine hr.ne' (hl ![r, -r', 0] ?_ 0)
      simp [Fin.sum_univ_three, hv']
    have hU : ∀ p x, γ.curves x ∈ (φ p).source → ∀ᶠ y in 𝓝 x, γ.curves y ∈ (φ p).source :=
      fun p x hx => hγ.continuousAt.eventually ((φ p).open_source.mem_nhds hx)
    have hcoord : ∀ p (S : CurveParam a c → M), Continuous S → ∀ x, S x ∈ (φ p).source → ∀ i,
        ContinuousAt (fun y => φ p (S y) i) x := fun p S hS x hx i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt.comp
        (((φ p).continuousAt hx).comp hS.continuousAt)
    have hA : ∀ p, IsOpen (A p) := fun p => isOpen_iff_mem_nhds.2 fun x hx => by
      obtain ⟨hx, s, r, hs, hr, hv, hl⟩ := hx
      have h3 : ∀ᶠ y in 𝓝 x, y ∉ B p := by
        by_cases h4 : s = 0
        · subst h4
          have h5 : L.curves x ≠ γ.curves x := by
            intro h5
            rw [hl, ← (φ p).left_inv hx, hs] at h5
            have h6 := (φ p).symm.injOn (by simp [(hφ p).2.2.1]) (by simp [(hφ p).2.2.1]) h5
            have h7 := congrFun (congrArg WithLp.ofLp h6) 2
            cases hε : ε p <;> simp [hε, h0.ne'] at h7
          filter_upwards [(hL.prodMk hγ).continuousAt.eventually
            (isClosed_diagonal.isOpen_compl.mem_nhds h5)] with y hy hy'
          exact hy hy'.2.choose_spec.choose_spec.2.2.2
        · have h5 : φ p (γ.curves x) 0 ≠ 0 := by simpa [hs] using h4
          filter_upwards [(hcoord p _ hγ x hx 0).eventually_ne h5] with y hy hy'
          obtain ⟨-, s', -, hs', -⟩ := hy'
          exact hy (by simp [hs'])
      filter_upwards [h3, hU p x hx] with y hy hy'
      exact (hAB p y hy').resolve_right hy
    have hB : ∀ p, IsOpen (B p) := fun p => isOpen_iff_mem_nhds.2 fun x hx => by
      obtain ⟨hx, s, r, hs, hr, hv, hl⟩ := hx
      have h3 : ∀ᶠ y in 𝓝 x, y ∉ A p := by
        by_cases h4 : s = 0
        · subst h4
          have hlx : L.curves x ∈ (φ p).source := hl ▸ hx
          have h5 : |φ p (L.curves x) 2| - h (φ p (γ.curves x) 0) ≠ 0 := by
            simp [hl, hs, h0.ne']
          have h6 : ContinuousAt (fun y => |φ p (L.curves y) 2| - h (φ p (γ.curves y) 0)) x :=
            (hcoord p _ hL x hlx 2).abs.sub
              (hsm.continuous.continuousAt.comp (hcoord p _ hγ x hx 0))
          filter_upwards [h6.eventually_ne h5] with y hy hy'
          obtain ⟨-, s', -, hs', -, -, hl'⟩ := hy'
          refine hy ?_
          rw [hl', (φ p).right_inv (by simp [(hφ p).2.2.1]), hs']
          cases ε p <;> simp [abs_of_nonneg (hn s')]
        · have h5 : φ p (γ.curves x) 1 ≠ 0 := by simpa [hs] using h4
          filter_upwards [(hcoord p _ hγ x hx 1).eventually_ne h5] with y hy hy'
          obtain ⟨-, s', -, hs', -⟩ := hy'
          exact hy (by simp [hs'])
      filter_upwards [h3, hU p x hx] with y hy hy'
      exact (hAB p y hy').resolve_left hy
    refine ⟨fun p =>
      { coord := φ p, first := A p, second := B p, target_eq := (hφ p).2.2.1
        contMDiffOn_coord := (hφ p).2.2.2.1, contMDiff_symm := (hφ p).2.2.2.2.1
        mem_source := (hφ p).1, coord_self := (hφ p).2.1, isPositiveFrame := (hφ p).2.2.2.2.2
        isOpen_first := hA p, isOpen_second := hB p, disjoint := hd p
        union_eq := Subset.antisymm (union_subset (fun x hx => hx.1) fun x hx => hx.1)
          fun x hx => hAB p x hx
        along_first := fun x ⟨_, s, r, e, hr, hv, _⟩ => ⟨s, r, e, hr, hv⟩
        along_second := fun x ⟨_, s, r, e, hr, hv, _⟩ => ⟨s, r, e, hr, hv⟩ },
      h, hb, hsm, hc, hn, h0, fun x hx => ?_, fun p x hx s hs => ?_⟩
    · by_cases hx' : ∃ p, γ.curves x ∈ (φ p).source
      · obtain ⟨p, hp⟩ := hx'
        exact ((hAB p x hp).resolve_left (hx p)).2.choose_spec.choose_spec.2.2.2
      · exact h1 x (not_exists.1 hx')
    · obtain ⟨-, s', -, hs', -, -, hl⟩ := hx
      have e := hs'.symm.trans hs
      obtain rfl : s' = s := by simpa using congrFun (congrArg WithLp.ofLp e) 0
      exact hl

end Checks.DoublePoints
