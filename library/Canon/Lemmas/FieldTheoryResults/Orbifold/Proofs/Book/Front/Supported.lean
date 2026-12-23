/-
Placing thinned members along their parametrisations.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Thinning

/-!
# Supported diffeomorphisms along parametrisations

A diffeomorphism of space that preserves the orientation and is the identity off a compact part of
the domain of a parametrisation of an open part of an oriented manifold extends to the manifold
by the identity.  For finitely many parametrisations with disjoint images this thins the embedded
pieces at once.

## Main results

* `FieldTheoryResults.Orbifold.exists_diffeomorph_of_supported`: the extension.
* `FieldTheoryResults.Orbifold.exists_placeMembers`: pieces inside disjoint parametrised parts are carried to
  their thinnings by one diffeomorphism, for every proportion.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **A supported diffeomorphism of space, read through a parametrisation.** -/
theorem exists_diffeomorph_of_supported (o : Manifold.Orientation I M)
    {e : EuclideanSpace ℝ (Fin 3) → M} {V : Set (EuclideanSpace ℝ (Fin 3))}
    (hV : IsOpen V) (hinj : InjOn e V)
    (he : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) I ∞ e x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o e x)
    (f : (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (EuclideanSpace ℝ (Fin 3)))
    (hf : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) f)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C) (hCV : C ⊆ V) (hfix : ∀ x ∉ C, f x = x)
        :
    ∃ Ψ : M ≃ₘ^∞⟮I, I⟯ M, o.Preserves o Ψ ∧ (∀ y ∉ e '' C, Ψ y = y) ∧
      ∀ x ∈ V, Ψ (e x) = e (f x) := by
  have hfix' : ∀ x ∉ C, f.symm x = x := fun x hx => by
    conv_lhs => rw [← hfix x hx, f.symm_apply_apply]
  have hmaps : ∀ g : (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (EuclideanSpace ℝ (Fin 3)),
      (∀ x ∉ C, g x = x) → MapsTo g V V :=
    fun g hg x hx => by
      by_cases hgx : g x ∈ C
      · exact hCV hgx
      · exact ((g.injective (hg _ hgx)).symm ▸ hx : g x ∈ V)
  have hsm : ∀ g : (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (EuclideanSpace ℝ (Fin 3)),
      (∀ x ∉ C, g x = x) →
      ContMDiff I I ∞ (Manifold.implantOn e V g) := fun g hg =>
    (Manifold.contMDiff_implantOn (V := ℝ) hV (fun x hx => (he x hx).1) hinj hC hCV
      (h := fun p => g p.2) (g.contMDiff.contDiff.comp contDiff_snd) (fun _ => hg)
      fun _ => hmaps g hg).comp (contMDiff_const.prodMk contMDiff_id (f := fun _ : M => (0 : ℝ)))
  have hleft : ∀ g : (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (EuclideanSpace ℝ (Fin 3)),
      (∀ x ∉ C, g x = x) →
      LeftInverse (Manifold.implantOn e V g.symm) (Manifold.implantOn e V g) := fun g hg y => by
    by_cases hy : y ∈ e '' V
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [Manifold.implantOn_apply hinj _ hx, Manifold.implantOn_apply hinj _ (hmaps g hg hx),
        g.symm_apply_apply]
    · rw [Manifold.implantOn_of_notMem _ hy, Manifold.implantOn_of_notMem _ hy]
  let Ψ : M ≃ₘ^∞⟮I, I⟯ M :=
    { toFun := Manifold.implantOn e V f
      invFun := Manifold.implantOn e V f.symm
      left_inv := hleft f hfix
      right_inv := hleft f.symm hfix'
      contMDiff_toFun := hsm f hfix
      contMDiff_invFun := hsm f.symm hfix' }
  refine ⟨Ψ, fun y => ?_, fun y hy => Manifold.implantOn_of_notMem_image hinj hfix hy,
    fun x hx => Manifold.implantOn_apply hinj _ hx⟩
  by_cases hy : y ∈ e '' V
  · obtain ⟨x, hx, rfl⟩ := hy
    refine (he x hx).2.of_comp_right ?_ (Ψ.contMDiff.mdifferentiableAt (by simp))
      ((he x hx).1.mdifferentiableAt (by simp))
    refine (((he (f x) (hmaps f hfix hx)).2.comp (hf x)
      ((he (f x) (hmaps f hfix hx)).1.mdifferentiableAt (by simp))
      (f.contMDiff.mdifferentiableAt (by simp)))).congr_of_eventuallyEq ?_
    exact eventually_of_mem (hV.mem_nhds hx) fun z hz =>
      (Manifold.implantOn_apply hinj _ hz).symm
  · refine (o.preservesAt_id y).congr_of_eventuallyEq ?_
    filter_upwards [(Manifold.isClosed_image_of_isLocalDiffeomorphAt (fun x hx => (he x hx).1) hC
      hCV).isOpen_compl.mem_nhds fun h => hy (image_mono hCV h)] with z hz
    exact (Manifold.implantOn_of_notMem_image hinj hfix hz).symm

/-- **All members are placed at once.**  Compact pieces inside the domains of parametrisations
with disjoint images, which contain the upright segments of the pieces, are thinned by one
diffeomorphism which fixes the points off the images. -/
theorem exists_placeMembers (o : Manifold.Orientation I M) {J : Type*} [Finite J]
    {N : J → Type*} [∀ j, TopologicalSpace (N j)] [∀ j, CompactSpace (N j)]
    {ι : ∀ j, N j → EuclideanSpace ℝ (Fin 3)} (hι : ∀ j, Continuous (ι j))
        {e : J → EuclideanSpace ℝ (Fin 3) → M} {V : J → Set (EuclideanSpace ℝ (Fin 3))}
    (hV : ∀ j, IsOpen (V j)) (hseg : ∀ j w, ∀ s ∈ Icc (0 : ℝ) 1, scaleNormal s (ι j w) ∈ V j)
    (hinj : ∀ j, InjOn (e j) (V j))
    (he : ∀ j, ∀ x ∈ V j, IsLocalDiffeomorphAt (𝓡 3) I ∞ (e j) x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o (e j) x)
    (hdisj : Pairwise fun j k => Disjoint (e j '' V j) (e k '' V k))
    {i : ∀ j, N j → M} (hi : ∀ j w, e j (ι j w) = i j w) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Ψ : M ≃ₘ^∞⟮I, I⟯ M, o.Preserves o Ψ ∧ (∀ y, (∀ j, y ∉ e j '' V j) → Ψ y = y) ∧
      ∀ j, Ψ ∘ i j = e j ∘ scaleNormal ε ∘ ι j := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  cases nonempty_fintype J
  suffices key : ∀ S : Finset J, ∃ Ψ : M ≃ₘ^∞⟮I, I⟯ M, o.Preserves o Ψ ∧
      (∀ y, (∀ j ∈ S, y ∉ e j '' V j) → Ψ y = y) ∧
      ∀ j ∈ S, Ψ ∘ i j = e j ∘ scaleNormal ε ∘ ι j by
    obtain ⟨Ψ, h₁, h₂, h₃⟩ := key Finset.univ
    exact ⟨Ψ, h₁, fun y hy => h₂ y fun j _ => hy j, fun j => h₃ j (Finset.mem_univ j)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl I M ∞, o.preservesAt_id, fun _ _ => rfl, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨Φ, hΦo, hΦfix, hΦ⟩ := ih
    -- a compact part of the domain around the segments
    obtain ⟨L, hL, hsL, hLV⟩ := exists_compact_between
      ((isCompact_Icc.prod (isCompact_range (hι j))).image continuous_scaleNormal) (hV j)
      (show (fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => scaleNormal p.1 p.2) ''
          (Icc (0 : ℝ) 1 ×ˢ range (ι j)) ⊆ V j by
        rintro _ ⟨⟨s, _⟩, ⟨hs, w, rfl⟩, rfl⟩
        exact hseg j w s hs)
    obtain ⟨f, hfo, hfoff, hf⟩ := exists_thinning (isCompact_range (hι j)) isOpen_interior
      (fun x hx s hs => hsL ⟨(s, x), ⟨hs, hx⟩, rfl⟩) hε hε1
    obtain ⟨Θ, hΘo, hΘfix, hΘ⟩ := exists_diffeomorph_of_supported o (hV j) (hinj j) (he j) f hfo
      hL hLV fun x hx => hfoff x fun h => hx (interior_subset h)
    refine ⟨Φ.trans Θ, fun y => (hΘo (Φ y)).comp (hΦo y)
      (Θ.contMDiff.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp)),
      fun y hy => ?_, fun k hk => funext fun w => ?_⟩
    · rw [Finset.forall_mem_insert] at hy
      show Θ (Φ y) = y
      rw [hΦfix y hy.2, hΘfix y fun h => hy.1 (image_mono hLV h)]
    · show Θ (Φ (i k w)) = e k (scaleNormal ε (ι k w))
      have hmem : ∀ (l : J) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ w,
          e l (scaleNormal s (ι l w)) ∈ e l '' V l :=
        fun l s hs w => mem_image_of_mem _ (hseg l w s hs)
      rcases Finset.mem_insert.1 hk with rfl | hkS
      · have hw : ι k w ∈ V k := by simpa [scaleNormal] using hseg k w 1 (by simp)
        rw [← hi, hΦfix _ fun l hl h => disjoint_left.1 (hdisj fun he : l = k => hj (he ▸ hl)) h
          (mem_image_of_mem _ hw), hΘ _ hw, hf _ (mem_range_self w)]
      · have hΦw : Φ (i k w) = e k (scaleNormal ε (ι k w)) := congrFun (hΦ k hkS) w
        rw [hΦw]
        exact hΘfix _ fun h => disjoint_left.1 (hdisj fun he : k = j => hj (he ▸ hkS))
          (hmem k ε ⟨hε.le, hε1⟩ w) (image_mono hLV h)

end FieldTheoryResults.Orbifold

end
