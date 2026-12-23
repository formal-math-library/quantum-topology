/-
The end of a realised handlebody as the standard surface.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelComparison
import Canon.Lemmas.Bordism.OutgoingRegion.Transport
import Canon.Lemmas.FusionFieldTheory.Closed.HandlebodyLoops
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# The end of a realised handlebody

A bijection from a closed manifold to the end of a region that is an immersion into the ambient
manifold is a diffeomorphism.  A surface in space that is a level of a height even in `z`, positive
with the gradient, is carried to itself with the opposite orientation by the reflection of `z`.
So, if the standard surface is such a level, the standard handlebody can be carried to a bordism
which realises a handlebody so that the standard surface goes to the end by a diffeomorphism which
preserves the orientations, whatever the orientation of the realisation.

## Main results

* `FusionFieldTheory.exists_diffeomorph_outEnd`: bijective immersions onto the end.
* `FusionFieldTheory.exists_diffeomorph_reflect`: **the reflection of a level.**
* `FusionFieldTheory.exists_standardEnd_of_homeomorph`: at a given end.
* `FusionFieldTheory.exists_standardEnd`: **the standard surface as the end.**
-/

open BordismB Module Set Function CategoryTheory Manifold3
open FusionFieldTheory.Handles.Tower (reflectZ)
open scoped Manifold ContDiff Topology Gradient

noncomputable section

namespace FusionFieldTheory

/-- A bijection to the end of a region which is an immersion into the ambient manifold is a
diffeomorphism. -/
theorem exists_diffeomorph_outEnd {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {P : Set X} {L S : ClosedOrientedManifold m}
    {W : BordismB (ClosedOrientedManifold.empty m) L} {j : W.carrier → X}
    (hW : IsOutgoingRegion o P W j) {u : S.carrier → X}
    (hu : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ u)
    (hud : ∀ y, Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) u y))
    {σ : S.carrier → L.carrier} (hσ : Bijective σ) (h : ∀ y, j (W.outEnd (σ y)) = u y) :
    ∃ γ : S.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ L.carrier, ∀ y, γ y = σ y := by
  have hcollar : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ W.outEnd :=
    W.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hσs : ContMDiff (𝓡 m) (𝓡 m) ∞ σ := fun y => by
    have hd := W.isLocalDiffeomorph_outCollar (Manifold.halfLineMk 0, σ y)
    have hv : ContMDiffAt (𝓡 m) (𝓡∂ (m + 1)) ∞ (fun z => W.outEnd (σ z)) y :=
      hW.contMDiffAt_of_comp ((hu y).congr_of_eventuallyEq (Filter.Eventually.of_forall h))
    have h1 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (fun z => (hd.localInverse (W.outEnd (σ z))).2) y :=
      contMDiffAt_snd.comp y ((ContMDiffAt.comp y hd.localInverse_contMDiffAt hv :
        ContMDiffAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) ∞ (fun z => hd.localInverse (W.outEnd (σ z))) y))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hv.continuousAt.eventually hd.localInverse_eventuallyEq_right] with z hz
    exact (congrArg Prod.snd (W.injective_outCollar hz)).symm
  have hjσ : (fun y => (j ∘ W.outEnd) (σ y)) = u := funext h
  have hinj : ∀ y, Injective (mfderiv (𝓡 m) (𝓡 m) σ y) := fun y v w hvw => hud y (by
    rw [← hjσ, show (fun y => (j ∘ W.outEnd) (σ y)) = (j ∘ W.outEnd) ∘ σ from rfl,
      mfderiv_comp (g := j ∘ W.outEnd) (f := σ) y
      ((hW.contMDiff.comp hcollar).mdifferentiable (by simp) _)
      (hσs.mdifferentiable (by simp) _)]
    exact congrArg (fun t => mfderiv (𝓡 m) (𝓡∂ (m + 1)) (j ∘ W.outEnd) (σ y) t) hvw)
  have hsur : ∀ A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m),
      Function.Injective A → Function.Surjective A := fun A hA =>
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hA
  obtain ⟨γ, hγ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp) hσs hσ
    fun y => ⟨hinj y, hsur _ (hinj y)⟩
  exact ⟨γ, fun y => congrFun hγ y⟩

/-- **The reflection of a level.** On a surface in space that is a level of a height even in `z`,
positive with the gradient, the reflection of `z` is a diffeomorphism which reverses the
orientation. -/
theorem exists_diffeomorph_reflect {S : ClosedOrientedManifold 2}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) (heven : ∀ q, T (reflectZ q) = T q)
    {c : ℝ} {Ψ : S.carrier → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Injective Ψ)
    (hΨd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) (hΨr : range Ψ = {q | T q = c})
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = S.orientation.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det) :
    ∃ τ : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier, (∀ x, Ψ (τ x) = reflectZ (Ψ x)) ∧
      S.orientation.Preserves (-S.orientation) τ := by
  obtain ⟨hΨ', -, -, -, -, hor'⟩ :=
    Handles.Tower.level_reflect hT heven hΨ hΨi hΨd hΨr hor
  have hex : ∀ x, ∃ y, Ψ y = reflectZ (Ψ x) := fun x =>
    hΨr.ge ((heven _).trans (hΨr.le (mem_range_self x)))
  choose τ hτ using hex
  have hinv : ∀ x, τ (τ x) = x := fun x => hΨi (by
    rw [hτ, hτ]
    ext i
    fin_cases i <;> simp [Surface.coordFlip_apply])
  have hτs : ContMDiff (𝓡 2) (𝓡 2) ∞ τ :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hΨ hΨi hΨd hΨ' hτ
  let τ' : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier := ⟨⟨τ, τ, hinv, hinv⟩, hτs, hτs⟩
  refine ⟨τ', hτ, fun x => ?_⟩
  refine (Manifold.Orientation.preservesAt_or_neg S.orientation S.orientation
    ((τ'.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_left
    fun hp => ?_
  obtain ⟨A, hA, hAo⟩ := hp
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡 2) x), b.orientation = S.orientation.toFun x :=
    ⟨_, (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation_adjustToOrientation
      (S.orientation.toFun x)⟩
  have hb' : (b.map A).orientation = S.orientation.toFun (τ x) := by
    rw [Basis.orientation_map, hb]
    refine Eq.trans ?_ hAo
    have key : ∀ {n : ℕ} (h : n = n)
        (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin n)),
        _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr h) w = w :=
      fun h w => by simp
    exact (key A.finrank_eq _).symm
  have hd : ∀ v, mfderiv (𝓡 2) (𝓡 3) Ψ (τ x) (A v) =
      mfderiv (𝓡 2) (𝓡 3) (reflectZ ∘ Ψ) x v := fun v => by
    rw [hA v, ← show Ψ ∘ τ = reflectZ ∘ Ψ from funext hτ,
      mfderiv_comp x (hΨ.mdifferentiable (by simp) _) (hτs.mdifferentiable (by simp) _)]
    rfl
  have h1 := hor (τ x) (b.map A) hb'
  have h2 := hor' x b hb
  simp only [Basis.map_apply, hd, hτ] at h1
  have hg : ∇ (fun q => -T q) (reflectZ (Ψ x)) = -∇ T (reflectZ (Ψ x)) := by
    rw [gradient, gradient, fderiv_fun_neg, map_neg]
  rw [hg] at h2
  simp [Matrix.det_fin_three] at h1 h2
  linarith

/-- The reflection of `z` fixes the standard handlebody. -/
theorem reflectZ_mem_smoothHandlebody_iff (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    reflectZ q ∈ smoothHandlebody g ↔ q ∈ smoothHandlebody g := by
  simp [smoothHandlebody, Surface.coordFlip_apply]

/-- The reflection of `z` fixes the standard surface. -/
theorem reflectZ_mem_carrier_iff (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    reflectZ q ∈ Surface.StandardModel.carrier g ↔ q ∈ Surface.StandardModel.carrier g := by
  simp [Surface.StandardModel.carrier, Surface.coordFlip_apply]

/-- **The standard surface at a given end.** If a bordism is identified with the standard
handlebody and its end with the standard surface, a surface in space which is the standard surface
goes to the end by an orientation preserving diffeomorphism that is this identification, possibly
after the reflection of `z`. -/
theorem exists_standardEnd_of_homeomorph {M : ClosedOrientedManifold 3} {g : ℕ}
    {K : Set M.carrier} {o : Manifold.Orientation (𝓡∂ 3) M.toBordism.carrier}
    {L : ClosedOrientedManifold 2} {W : BordismB (ClosedOrientedManifold.empty 2) L}
    {j : W.carrier → M.toBordism.carrier} (hW : IsOutgoingRegion o K W j)
    {f : EuclideanSpace ℝ (Fin 3) → M.carrier}
    (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (smoothHandlebody g))
    {e : smoothHandlebody g ≃ₜ W.carrier} (hj : ∀ q, j (e q) = (f q : M.toBordism.carrier))
    {s : Surface.StandardModel.carrier g ≃ₜ L.carrier}
    (hs : ∀ q : Surface.StandardModel.carrier g, W.outEnd (s q) = e ⟨q, le_of_eq q.2⟩)
    {S : ClosedOrientedManifold 2}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) (heven : ∀ q, T (reflectZ q) = T q)
    {c : ℝ} {Ψ : S.carrier → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Injective Ψ)
    (hΨd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) (hΨr : range Ψ = {q | T q = c})
    (hcarrier : Surface.StandardModel.carrier g = {q | T q = c})
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = S.orientation.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det) :
    ∃ γ : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier, S.orientation.Preserves L.orientation γ ∧
      ((∀ y, ∃ h, γ y = s ⟨Ψ y, h⟩) ∨ ∀ y, ∃ h, γ y = s ⟨reflectZ (Ψ y), h⟩) := by
  have hmem : ∀ y, Ψ y ∈ Surface.StandardModel.carrier g := fun y =>
    hcarrier.ge (hΨr.le (mem_range_self y))
  have hsub : Surface.StandardModel.carrier g ⊆ smoothHandlebody g := fun q hq => le_of_eq hq
  let Ψ₀ : S.carrier → Surface.StandardModel.carrier g := fun y => ⟨Ψ y, hmem y⟩
  have hbij : Bijective Ψ₀ := ⟨fun a b h => hΨi (congrArg Subtype.val h), fun q => by
    obtain ⟨y, hy⟩ := hΨr.ge (hcarrier.le q.2)
    exact ⟨y, Subtype.ext hy⟩⟩
  let Ψ₁ : S.carrier ≃ₜ Surface.StandardModel.carrier g :=
    (hΨ.continuous.subtype_mk hmem).homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ₀ hbij)
  have : ConnectedSpace S.carrier :=
    have : PathConnectedSpace (Surface.StandardModel.carrier g) :=
      isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g)
    Ψ₁.symm.surjective.connectedSpace Ψ₁.symm.continuous
  let D := Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞
  let F : EuclideanSpace ℝ (Fin 3) → M.toBordism.carrier := fun z => D (f z)
  have hfd : ∀ y, IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ 3) ∞ F (Ψ y) := fun y =>
    IsLocalDiffeomorphAt.comp (𝓡∂ 3) _ (hf ⟨Ψ y, hsub (hmem y)⟩) (D.isLocalDiffeomorph _)
  have hu : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (F ∘ Ψ) := fun y =>
    (hfd y).contMDiffAt.comp y (hΨ y)
  obtain ⟨γ, hγ⟩ := exists_diffeomorph_outEnd hW hu
    (fun y => by
      rw [mfderiv_comp (g := F) (f := Ψ) y ((hfd y).mdifferentiableAt (by simp))
        (hΨ.mdifferentiable (by simp) y)]
      exact ((hfd y).mfderivToContinuousLinearEquiv (by simp)).injective.comp (hΨd y))
    (σ := s ∘ Ψ₀) (s.bijective.comp hbij)
    (fun y => (congrArg j (hs (Ψ₀ y))).trans (hj _))
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg S.orientation L.orientation
      (n := ∞) (by simp) isPreconnected_univ (fun x _ => γ.isLocalDiffeomorph x) with hp | hn
  · exact ⟨γ, fun x => hp x (mem_univ x), Or.inl fun y => ⟨hmem y, hγ y⟩⟩
  obtain ⟨τ, hτ, hτo⟩ := exists_diffeomorph_reflect hT heven hΨ hΨi hΨd hΨr hor
  refine ⟨τ.trans γ, fun x => ?_, Or.inr fun y => ?_⟩
  · have h1 := (hn (τ x) (mem_univ _)).neg
    rw [Manifold.Orientation.neg_neg] at h1
    exact Manifold.Orientation.PreservesAt.comp (f := τ) (g := γ) h1 (hτo x)
      (γ.mdifferentiable (by simp) _) (τ.mdifferentiable (by simp) _)
  · exact ⟨(reflectZ_mem_carrier_iff g _).2 (hmem y),
      (hγ (τ y)).trans (congrArg s (Subtype.ext (hτ y)))⟩

/-- **The standard surface as the end.** A bordism which realises a handlebody is carried to the
standard one so that a surface in space which is the standard surface, as a level of a height
even in `z` with the orientation of the gradient, is carried to its end by a diffeomorphism which
preserves the orientations. -/
theorem exists_standardEnd {M : ClosedOrientedManifold 3} {g : ℕ} {K : Set M.carrier}
    (hK : IsSmoothHandlebody g K) {o : Manifold.Orientation (𝓡∂ 3) M.toBordism.carrier}
    {L : ClosedOrientedManifold 2} {W : BordismB (ClosedOrientedManifold.empty 2) L}
    {j : W.carrier → M.toBordism.carrier} (hW : IsOutgoingRegion o K W j)
    {S : ClosedOrientedManifold 2}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) (heven : ∀ q, T (reflectZ q) = T q)
    {c : ℝ} {Ψ : S.carrier → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Injective Ψ)
    (hΨd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) (hΨr : range Ψ = {q | T q = c})
    (hcarrier : Surface.StandardModel.carrier g = {q | T q = c})
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = S.orientation.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det) :
    ∃ (e : smoothHandlebody g ≃ₜ W.carrier) (s : Surface.StandardModel.carrier g ≃ₜ L.carrier)
      (γ : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier),
      (∀ q : Surface.StandardModel.carrier g, W.outEnd (s q) = e ⟨q, le_of_eq q.2⟩) ∧
      S.orientation.Preserves L.orientation γ ∧
      ∀ y, ∃ h, γ y = s ⟨Ψ y, h⟩ := by
  obtain ⟨f, e, s, hf, -, hj, hs⟩ := exists_homeomorph_of_isSmoothHandlebody hK hW
  obtain ⟨γ, hγ, hΨγ | hΨγ⟩ :=
    exists_standardEnd_of_homeomorph hW hf hj hs hT heven hΨ hΨi hΨd hΨr hcarrier hor
  · exact ⟨e, s, γ, hs, hγ, hΨγ⟩
  let R : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) := reflectZ.toHomeomorph
  let e₁ : smoothHandlebody g ≃ₜ smoothHandlebody g :=
    R.subtype fun q => (reflectZ_mem_smoothHandlebody_iff g q).symm
  let s₁ : Surface.StandardModel.carrier g ≃ₜ Surface.StandardModel.carrier g :=
    R.subtype fun q => (reflectZ_mem_carrier_iff g q).symm
  refine ⟨e₁.trans e, s₁.trans s, γ, fun q => hs (s₁ q), hγ, fun y => ?_⟩
  obtain ⟨h, hy⟩ := hΨγ y
  exact ⟨(reflectZ_mem_carrier_iff g _).1 h, hy.trans (congrArg s (Subtype.ext rfl))⟩

end FusionFieldTheory
