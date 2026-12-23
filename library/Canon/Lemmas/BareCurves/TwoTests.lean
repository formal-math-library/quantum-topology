/-
Two tests of loops of frames.
-/
import Canon.Lemmas.BareCurves.Neck.FrameTwist
import Canon.Lemmas.HigherFusion.Ribbon.DetPosLoopInduction
import Canon.Lemmas.Manifold.SpinTorsor

/-!
# Two tests of loops of frames

Two spin structures agree on the loops of frames over one point.  So whether they agree on a loop of
frames depends on the loop of its base points only, up to homotopy.

## Main results

* `VanKampen.IsCocycleOn.eq_one_of_rotationLoop`: cocycles on the matrices of positive determinant.
* `BareCurves.IsSpinTest.comp_zpow_iff`: loops that are run several times.
* `BareCurves.IsSpinTest.iff_iff_of_homotopic`: loops of frames with homotopic loops of base points.
-/

open Manifold Set
open scoped ContDiff

namespace VanKampen

/-- A cocycle on the matrices of positive determinant in three dimensions is trivial on all loops if
it is trivial on one turn of a coordinate plane. -/
theorem IsCocycleOn.eq_one_of_rotationLoop {n : ℕ} (hn : n = 3) {H : Type*} [Group H]
    {Φ : ∀ A B : Matrix.DetPos (Fin n), Path A B → H} (hΦ : IsCocycleOn univ Φ) {i j : Fin n}
    (hij : i ≠ j) (h : Φ _ _ (FundamentalGroup.circleLoop (Matrix.rotationLoop i j hij)) = 1)
    (p : Path (1 : Matrix.DetPos (Fin n)) 1) : Φ _ _ p = 1 := by
  subst hn
  have h1 (q : {q : Fin 3 × Fin 3 // q.1 ≠ q.2}) :
      Φ _ _ (HigherFusion.planeTurn q.1.1 q.1.2 q.2) = 1 :=
    (hΦ.eq_of_homotopic ((HigherFusion.planeTurn_homotopic _ _ q.2).symm.trans
      (HigherFusion.planeTurn_homotopic i j hij))).trans
        ((congr_of_forall_eq Φ (HigherFusion.planeTurn i j hij)
          (FundamentalGroup.circleLoop (Matrix.rotationLoop i j hij)) fun _ => rfl).trans h)
  have h2 : FundamentalGroup.fromPath (.mk p) ∈ Subgroup.closure (Set.range
      fun q : {q : Fin 3 × Fin 3 // q.1 ≠ q.2} => Matrix.rotationClass q.1.1 q.1.2 q.2) :=
    Matrix.DetPos.closure_rotationClass 3 ▸ Subgroup.mem_top _
  have key : ∀ q : Path (1 : Matrix.DetPos (Fin 3)) 1,
      FundamentalGroup.fromPath (.mk q) = FundamentalGroup.fromPath (.mk p) → Φ _ _ q = 1 := by
    refine Subgroup.closure_induction (p := fun x _ => ∀ q : Path (1 : Matrix.DetPos (Fin 3)) 1,
      FundamentalGroup.fromPath (.mk q) = x → Φ _ _ q = 1) ?_ ?_ ?_ ?_ h2
    · rintro _ ⟨r, rfl⟩ q hq
      exact (hΦ.eq_of_homotopic (Path.Homotopic.Quotient.eq.1 hq)).trans (h1 r)
    · intro q hq
      exact (hΦ.eq_of_homotopic (Path.Homotopic.Quotient.eq.1 hq)).trans (hΦ.refl (mem_univ _))
    · intro x y _ _ hx hy q hq
      obtain ⟨a, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective y
      rw [hΦ.eq_of_homotopic (q := b.trans a) (Path.Homotopic.Quotient.eq.1
        (hq.trans (Path.Homotopic.Quotient.mk_trans _ _).symm)),
        hΦ.1 _ _ (fun _ => mem_univ _) fun _ => mem_univ _, hx a rfl, hy b rfl, one_mul]
    · intro x _ hx q hq
      have h3 := hx q.symm (by
        rw [← inv_inv x, ← hq]
        rfl)
      have h4 := hΦ.1 q q.symm (fun _ => mem_univ _) fun _ => mem_univ _
      rw [h3, mul_one, hΦ.eq_of_homotopic ⟨(Path.Homotopy.reflTransSymm q).symm⟩,
        hΦ.refl (mem_univ _)] at h4
      exact h4.symm
  exact key p rfl

end VanKampen

namespace BareCurves

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {closes closes₁ closes₂ : C(Circle, OrientedFrameBundle o) → Prop}

/-- A loop of frames that is run several times closes up if the loop does or if it is run an even
number of times. -/
theorem IsSpinTest.comp_zpow_iff (h : IsSpinTest closes) (c : C(Circle, OrientedFrameBundle o))
    (k : ℤ) : closes (c.comp ⟨fun z => z ^ k, continuous_zpow k⟩) ↔ closes c ∨ Even k := by
  have h12 : finCongr finrank_euclideanSpace_fin.symm (1 : Fin 3) ≠
      finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm (2 : Fin 3) := by
    simp
  by_cases hc : closes c
  · exact iff_of_true (h.pow c k hc) (.inl hc)
  · let c' : C(Circle, OrientedFrameBundle o) :=
      (OrientedFrameBundle.rotationMap _ _ h12).comp ((ContinuousMap.id Circle).prodMk c)
    have h1 : closes c' := (h.turn c c' 1 fun z => by rw [zpow_one]; rfl).2 (by simp [hc])
    have h2 := (h.turn (c.comp ⟨fun z => z ^ k, continuous_zpow k⟩) _ k fun z => rfl).1
      (h.pow c' k h1)
    simp [h2, hc]

/-- The signs of two tests differ by the same factor on paths of frames whose paths of base points
are homotopic. -/
theorem exists_isCocycleOn_pair (h₁ : IsSpinTest closes₁) (h₂ : IsSpinTest closes₂) :
    ∃ s : ∀ x y : OrientedFrameBundle o, Path x y → ℤˣ, VanKampen.IsCocycleOn univ s ∧
      (∀ c, (closes₁ c ↔ closes₂ c) ↔ s _ _ (FundamentalGroup.circleLoop c) = 1) ∧
      ∀ {p q} (γ γ' : Path p q), (γ.map OrientedFrameBundle.proj.continuous).Homotopic
        (γ'.map OrientedFrameBundle.proj.continuous) → s _ _ γ = s _ _ γ' := by
  have h12 : finCongr finrank_euclideanSpace_fin.symm (1 : Fin 3) ≠
      finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm (2 : Fin 3) := by
    simp
  obtain ⟨s₁, hs₁, hc₁⟩ := h₁.exists_isCocycleOn
  obtain ⟨s₂, hs₂, hc₂⟩ := h₂.exists_isCocycleOn
  let s (x y : OrientedFrameBundle o) (γ : Path x y) : ℤˣ := s₁ x y γ * s₂ x y γ
  have hs : VanKampen.IsCocycleOn univ s := ⟨fun p q hp hq => by
    simp only [s, hs₁.1 p q hp hq, hs₂.1 p q hp hq, mul_mul_mul_comm],
    fun p q hp hq h => by simp only [s, hs₁.2 p q hp hq h, hs₂.2 p q hp hq h]⟩
  -- the loops of frames over one point
  have h0 {p} (ℓ : Path p p) (hℓ : ∀ t, OrientedFrameBundle.proj (ℓ t) =
      OrientedFrameBundle.proj p) : s _ _ ℓ = 1 := by
    obtain ⟨μ, hμ⟩ := OrientedFrameBundle.exists_path_frameOfMatrix_eq p ℓ hℓ
    have h1 := (hs.comap (OrientedFrameBundle.frameOfMatrix p).continuous).eq_one_of_rotationLoop
      finrank_euclideanSpace_fin h12 ((VanKampen.congr_of_forall_eq s _
        (FundamentalGroup.circleLoop (OrientedFrameBundle.rotationLoop p _ _ h12))
          fun t => OrientedFrameBundle.frameOfMatrix_rotationLoop p _ _ h12 _).trans (by
        simp only [s]
        rw [h₁.sign_rotationLoop hs₁ hc₁, h₂.sign_rotationLoop hs₂ hc₂, Int.units_mul_self])) μ
    exact (VanKampen.congr_of_forall_eq s _ _ fun t => (hμ t).symm).trans h1
  refine ⟨s, hs, fun c => ?_, fun {p q} γ γ' h => ?_⟩
  · rw [hc₁, hc₂]
    obtain h1 | h1 := Int.units_eq_one_or (s₁ _ _ (FundamentalGroup.circleLoop c)) <;>
      obtain h2 | h2 := Int.units_eq_one_or (s₂ _ _ (FundamentalGroup.circleLoop c)) <;>
        simp [s, h1, h2]
  · obtain ⟨ℓ, hℓ, h1⟩ := FundamentalGroup.exists_path_fiber_of_map_eq_one
      OrientedFrameBundle.proj (OrientedFrameBundle.exists_isOpen_transport o) p
      (FundamentalGroup.fromPath (.mk (γ.trans γ'.symm))) (by
        refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.trans ?_
          ⟨(Path.Homotopy.reflTransSymm (γ'.map OrientedFrameBundle.proj.continuous)).symm⟩)
        change ((γ.trans γ'.symm).map OrientedFrameBundle.proj.continuous).Homotopic _
        rw [Path.map_trans]
        exact h.hcomp (.refl _))
    have h2 := hs.eq_of_homotopic (Path.Homotopic.Quotient.eq.1 h1)
    have h3 := hs.1 γ' γ'.symm (fun _ => mem_univ _) fun _ => mem_univ _
    rw [hs.eq_of_homotopic ⟨(Path.Homotopy.reflTransSymm γ').symm⟩, hs.refl (mem_univ _)] at h3
    rw [h0 ℓ hℓ, hs.1 _ _ (fun _ => mem_univ _) fun _ => mem_univ _, h3] at h2
    exact (mul_right_cancel h2).symm

/-- **Whether two tests agree on a loop of frames** depends on the homotopy class of the loop of
base points only. -/
theorem IsSpinTest.iff_iff_of_homotopic (h₁ : IsSpinTest closes₁) (h₂ : IsSpinTest closes₂)
    {c c' : C(Circle, OrientedFrameBundle o)}
    (h : (OrientedFrameBundle.proj.comp c).Homotopic (OrientedFrameBundle.proj.comp c')) :
    (closes₁ c ↔ closes₂ c) ↔ (closes₁ c' ↔ closes₂ c') := by
  obtain ⟨s, hs, hc, hp⟩ := exists_isCocycleOn_pair h₁ h₂
  obtain ⟨F⟩ := h
  obtain ⟨ℓ, h0, hℓ⟩ := OrientedFrameBundle.exists_lift o (F.evalAt 1).toContinuousMap (c 1)
    (F.evalAt 1).source.symm
  obtain ⟨δ, hδ⟩ := OrientedFrameBundle.exists_path_forall_proj_eq (ℓ 1) (c' 1)
    ((hℓ 1).trans (F.evalAt 1).target)
  obtain ⟨η, hη⟩ : ∃ η : Path (c 1) (c' 1),
      (η.map OrientedFrameBundle.proj.continuous).Homotopic (F.evalAt 1) := by
    let γ : Path (c 1) (ℓ 1) := ⟨ℓ, h0, rfl⟩
    have h1 : (γ.trans δ).map OrientedFrameBundle.proj.continuous =
        (F.evalAt 1).trans (Path.refl _) := by
      refine Path.ext (funext fun u => ?_)
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs with h
      · exact hℓ _
      · exact (hδ _).trans ((hℓ 1).trans (F.evalAt 1).target)
    exact ⟨γ.trans δ, h1 ▸ ⟨Path.Homotopy.transRefl _⟩⟩
  have h1 := hp ((FundamentalGroup.circleLoop c).trans η)
    (η.trans (FundamentalGroup.circleLoop c')) (by
      rw [Path.map_trans, Path.map_trans]
      exact ((Path.Homotopic.refl _).hcomp hη).trans ((Path.Homotopic.map_trans_evalAt F
        (FundamentalGroup.circleLoop (.id Circle))).trans (hη.symm.hcomp (.refl _))))
  rw [hs.1 _ _ (fun _ => mem_univ _) fun _ => mem_univ _,
    hs.1 _ _ (fun _ => mem_univ _) fun _ => mem_univ _, mul_comm, mul_right_inj] at h1
  rw [hc, hc, h1]

end BareCurves
