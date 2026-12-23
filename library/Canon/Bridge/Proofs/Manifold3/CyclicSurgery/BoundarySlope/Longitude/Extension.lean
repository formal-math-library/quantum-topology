/-
A stable letter over the spine of a split makes the group of a filling non-cyclic.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.FillingNotCyclic
import Canon.Lemmas.GroupTheory.HNNSubExtension

/-!
# The filling across a stable letter

Let the group of a manifold be an HNN extension of the first piece of a split with connected
surface, and let a group injected into that piece hold the loops of the spine and both associated
subgroups.  Together with the stable letter it generates a subgroup `H` that holds the second
piece, so the surface pushed off the torus is labelled by `H` at the torus.  A homomorphism of the
injected group with a value of the stable letter extends to `H`, and a closed surface group in `H`
conjugate into the injected group in the whole group is so inside `H`; when the homomorphism keeps
closed surface groups and kills the slope, the filling is not cyclic.  When the injected group has
no closed surface subgroups it is the whole group of the piece.

## Main results

* `CyclicSurgery.Split.not_isCyclic_filling_of_stableLetter`: the filling is not cyclic.
* `CyclicSurgery.Split.surjective_of_stableLetter`: without surface subgroups the injected group is
  the whole piece.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology Function Canon
open scoped Manifold ContDiff
open CyclicSurgery.Compress

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  [PathConnectedSpace S.surface] (x₀ : S.surface)
  {A B : Subgroup (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))}
  {φ : A ≃* B} {t : FundamentalGroup M (x₀ : M)}
  {hconj : ∀ a : A, t * S.pieceHomOne x₀ a = S.pieceHomOne x₀ (φ a : _) * t}
  {J : Type} [Group J]

/-- **The filling is not cyclic.** The group of the manifold is an HNN extension of the first piece
of a split; a group injected into that piece holds the loops of the spine and both associated
subgroups and with the stable letter holds the second piece; a homomorphism of it that keeps closed
surface groups and has two values that do not commute extends with a value of the stable letter
and then kills the slope.  So the filling is not cyclic. -/
theorem not_isCyclic_filling_of_stableLetter {W : Type} [TopologicalSpace W] {a b : ℤ} {j : M → W}
    {g : Unit → Metric.closedBall (0 : ℂ) 1 × Circle → W} {G : Type} [Group G]
    (o : ManifoldOrientation (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : range S.torus ⊆ manifoldBoundary 3 M)
    (hab : IsCoprime a b)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)) W)
    (hg : Manifold3.IsDehnFillingGluing j g (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)))
    (hlift : Bijective (HNNExtension.lift (S.pieceHomOne x₀) t hconj))
    (h : J →* FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hh : Injective h) (hA : A ≤ h.range) (hB : B ≤ h.range)
    (hspine : loopsIn (A := S.tubesOne) (x₀ := (x₀ : M)) (Or.inl x₀.2) ≤
      ((S.pieceHomOne x₀).comp h).range)
    (hP : (S.pieceHomTwo x₀).range ≤ ((S.pieceHomOne x₀).comp h).range ⊔ Subgroup.zpowers t)
    (ψ : J →* G) (T : G)
    (hT : ∀ (u v : J) (hu : h u ∈ A), h v = φ ⟨h u, hu⟩ → T * ψ u = ψ v * T)
    (hmem : S.periodHom x₀ (.ofAdd (a, b)) ∈
      ((S.pieceHomOne x₀).comp h).range ⊔ Subgroup.zpowers t)
    (hslope : ∀ f : ↥(((S.pieceHomOne x₀).comp h).range ⊔ Subgroup.zpowers t) →* G,
      (∀ u hu, f ⟨S.pieceHomOne x₀ (h u), hu⟩ = ψ u) → (∀ ht, f ⟨t, ht⟩ = T) →
        f ⟨S.periodHom x₀ (.ofAdd (a, b)), hmem⟩ = 1)
    (hψ : ∀ n, 1 ≤ n → ∀ κ : PresentedGroup {SurfaceWord.orientableWord n} →* J,
      Injective κ → Injective (ψ.comp κ))
    {x y : J} (hxy : ψ x * ψ y ≠ ψ y * ψ x) :
    ¬ IsCyclic (FundamentalGroup W (j x₀)) := by
  -- the same subgroup in the HNN extension, where the homomorphism lives
  let Θ := MulEquiv.ofBijective _ hlift
  set H := ((S.pieceHomOne x₀).comp h).range ⊔ Subgroup.zpowers t with hH
  set K := h.range.map (HNNExtension.of : _ →* HNNExtension _ A B φ) ⊔
    Subgroup.zpowers HNNExtension.t with hK
  have hΘof : ∀ u, Θ.symm (S.pieceHomOne x₀ u) = HNNExtension.of u := fun u =>
    Θ.symm_apply_eq.2 (by simp [Θ])
  have hΘt : Θ.symm t = HNNExtension.t := Θ.symm_apply_eq.2 (by simp [Θ])
  have hle : ∀ z : H, Θ.symm z ∈ K := fun z => by
    suffices H ≤ K.comap Θ.symm.toMonoidHom from this z.2
    refine sup_le ?_ (Subgroup.zpowers_le.2 ?_)
    · rintro _ ⟨u, rfl⟩
      exact Subgroup.mem_sup_left ⟨h u, ⟨u, rfl⟩, (hΘof (h u)).symm⟩
    · show Θ.symm t ∈ K
      exact hΘt ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  obtain ⟨f, hfJ, hft⟩ := HNNExtension.exists_hom_subExtension φ h hh hA hB ψ T hT
  let toK : H →* K := (Θ.symm.toMonoidHom.comp H.subtype).codRestrict K hle
  have htoK : Injective toK := fun u v huv =>
    Subtype.ext (Θ.symm.injective (congrArg Subtype.val huv :))
  let fH : H →* G := f.comp toK
  have hfH : ∀ u hu, fH ⟨S.pieceHomOne x₀ (h u), hu⟩ = ψ u := fun u hu =>
    (congrArg f (Subtype.ext (hΘof (h u)))).trans
      (hfJ u (Subgroup.mem_sup_left ⟨h u, ⟨u, rfl⟩, rfl⟩))
  have hfHt : ∀ ht, fH ⟨t, ht⟩ = T := fun ht =>
    (congrArg f (Subtype.ext hΘt)).trans (hft (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))
  let up : J →* H := ((S.pieceHomOne x₀).comp h).codRestrict H fun w =>
    Subgroup.mem_sup_left ⟨w, rfl⟩
  obtain ⟨E, V, actE, actV, S₀, hS₀, hS₀b, Ls, Lc, v₀, hactE, hactV, hLc⟩ :=
    S.exists_pushed_labelling_at_torus x₀ hbd h₂ hflat h hspine
  refine S.not_isCyclic_filling_of_subgroup x₀ o hirr hbd hab h₁ h₂ hW hg fH hmem
    (hslope fH hfH hfHt) (x := up x) (y := up y)
    (by rw [show fH (up x) = ψ x from hfH x _, show fH (up y) = ψ y from hfH y _]; exact hxy)
    hS₀ hS₀b Ls Lc v₀ (fun γ hγ => sup_le le_sup_left hP (hactV γ hγ)) hLc
    fun n hn κ hκ v hv => ?_
  -- a surface group fixing a label is conjugate inside the subgroup into the injected group
  obtain ⟨e, he⟩ := hactE v
  obtain ⟨k, hk, hkX⟩ := HNNExtension.exists_conj_mem_subExtension φ hA hB
    (X := range fun z => (toK (κ z) : HNNExtension _ A B φ))
    (by rintro _ ⟨z, rfl⟩; exact (toK (κ z)).2) (Θ.symm e) (by
      rintro _ ⟨z, rfl⟩
      obtain ⟨u, hu⟩ := he _ (hv z)
      refine ⟨h u, ?_⟩
      show HNNExtension.of (h u) = (Θ.symm e)⁻¹ * Θ.symm (κ z) * Θ.symm e
      rw [← map_inv, ← map_mul, ← map_mul, ← hu]
      exact (hΘof (h u)).symm)
  let ι : J →* K := ((HNNExtension.of (φ := φ)).comp h).codRestrict K fun w =>
    Subgroup.mem_sup_left ⟨h w, ⟨w, rfl⟩, rfl⟩
  have hι : Injective ι := fun u v huv =>
    hh (HNNExtension.of_injective φ (congrArg Subtype.val huv :))
  let c : PresentedGroup {SurfaceWord.orientableWord n} →* K :=
    (MulAut.conj (⟨k, hk⟩ : K)⁻¹).toMonoidHom.comp (toK.comp κ)
  have hc : ∀ z, c z ∈ ι.range := fun z => by
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hkX _ ⟨z, rfl⟩
    exact ⟨u, Subtype.ext (hu.trans (by simp [c]))⟩
  let θ : PresentedGroup {SurfaceWord.orientableWord n} →* J :=
    (MonoidHom.ofInjective hι).symm.toMonoidHom.comp (c.codRestrict ι.range hc)
  have hιθ : ∀ z, ι (θ z) = c z := fun z =>
    congrArg Subtype.val ((MonoidHom.ofInjective hι).apply_symm_apply ⟨c z, hc z⟩)
  have hθ : Injective θ := fun z z' hzz => hκ (htoK ((MulAut.conj _).injective
    ((hιθ z).symm.trans ((congrArg ι hzz).trans (hιθ z')))))
  refine fun z z' hzz => hψ n hn θ hθ ?_
  have hval : ∀ z, ψ (θ z) = f (c z) := fun z =>
    (hfJ (θ z) (ι (θ z)).2).symm.trans (congrArg f (hιθ z))
  show ψ (θ z) = ψ (θ z')
  rw [hval, hval]
  have hcf : ∀ z, f (c z) = (f ⟨k, hk⟩)⁻¹ * fH (κ z) * f ⟨k, hk⟩ := fun z => by
    simp [c, fH, mul_assoc]
  rw [hcf, hcf, show fH (κ z) = fH (κ z') from hzz]

/-- **Without surface subgroups nothing is outside.** If the injected group has no closed surface
subgroups it is the whole group of the first piece. -/
theorem surjective_of_stableLetter (o : ManifoldOrientation (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : range S.torus ⊆ manifoldBoundary 3 M)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hlift : Bijective (HNNExtension.lift (S.pieceHomOne x₀) t hconj))
    (h : J →* FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hh : Injective h) (hA : A ≤ h.range) (hB : B ≤ h.range)
    (hspine : loopsIn (A := S.tubesOne) (x₀ := (x₀ : M)) (Or.inl x₀.2) ≤
      ((S.pieceHomOne x₀).comp h).range)
    (hP : (S.pieceHomTwo x₀).range ≤ ((S.pieceHomOne x₀).comp h).range ⊔ Subgroup.zpowers t)
    (hnone : ∀ n, 1 ≤ n → ∀ κ : PresentedGroup {SurfaceWord.orientableWord n} →* J,
      ¬ Injective κ) :
    Surjective h := by
  have : PathConnectedSpace M := pathConnectedSpace_iff_univ.2
    (S.union_eq_univ ▸ h₁.union h₂ ⟨x₀, x₀.2⟩)
  have hp : Injective ((S.pieceHomOne x₀).comp h) := fun u v huv =>
    hh (HNNExtension.of_injective φ (hlift.1 (by simpa using huv)))
  obtain ⟨E, V, actE, actV, S₀, hS₀, hS₀b, Ls, Lc, v₀, hactE, hactV, hLc⟩ :=
    S.exists_pushed_labelling_at_torus x₀ hbd h₂ hflat h hspine
  have htop := S.eq_top_of_labelling x₀ o hirr hbd
    (((S.pieceHomOne x₀).comp h).range ⊔ Subgroup.zpowers t) hS₀ hS₀b Ls Lc v₀
    (fun γ hγ => sup_le le_sup_left hP (hactV γ hγ)) hLc fun n hn κ hκ v hv => by
      obtain ⟨e, he⟩ := hactE v
      let c := (MulAut.conj e⁻¹).toMonoidHom.comp κ
      have hc : ∀ z, c z ∈ ((S.pieceHomOne x₀).comp h).range := fun z => by
        simpa [c] using he _ (hv z)
      exact hnone n hn ((MonoidHom.ofInjective hp).symm.toMonoidHom.comp (c.codRestrict _ hc))
        ((MonoidHom.ofInjective hp).symm.injective.comp fun z z' hzz =>
          hκ ((MulAut.conj _).injective (congrArg Subtype.val hzz :)))
  intro u
  obtain ⟨g, l, ⟨w, rfl⟩, -, hl, hu⟩ := HNNExtension.exists_reducedWord_of_mem_subExtension φ hA hB
    (x := HNNExtension.of u) (by
      have hmem : S.pieceHomOne x₀ u ∈
          ((S.pieceHomOne x₀).comp h).range ⊔ Subgroup.zpowers t := htop ▸ Subgroup.mem_top _
      have hmap : ((S.pieceHomOne x₀).comp h).range ⊔ Subgroup.zpowers t =
          (h.range.map HNNExtension.of ⊔ Subgroup.zpowers HNNExtension.t).map
            (HNNExtension.lift (S.pieceHomOne x₀) t hconj) := by
        rw [Subgroup.map_sup, Subgroup.map_map, MonoidHom.map_zpowers, HNNExtension.lift_t,
          MonoidHom.range_comp]
        congr 2
      obtain ⟨z, hz, hzu⟩ := hmap ▸ hmem
      exact hlift.1 (hzu.trans (HNNExtension.lift_of _ _ _ u).symm) ▸ hz)
  obtain rfl := HNNExtension.eq_nil_of_mem_range φ hl hu.symm
  exact ⟨w, HNNExtension.of_injective φ (by simpa [HNNExtension.lettersProd] using hu.symm)⟩

end CyclicSurgery.Split

end
