/-
Irreducible three-manifolds: smooth spheres that bound smooth balls.
-/
import Canon.Bridge.Proofs.Checks.Manifold3.SmoothIrreducible
import Canon.Lemmas.ComplementaryLemmas.ProjectiveThree.BallNeighbourhood
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Round
import Canon.Lemmas.Manifold.InjectiveImage
import Canon.Lemmas.Manifold.InteriorManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphImmersion
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Manifold3.TorusDecomposition.Proofs.SmoothCollar
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Irreducible three-manifolds in the smooth category

In a smooth three-manifold the spheres and the balls in the definition of an irreducible manifold
can both be taken smooth.  A ball bounded by a smooth sphere is enlarged to an open copy of space,
which is diffeomorphic to space by the uniqueness of smooth structures, and there Alexander's
theorem makes the ball smooth.

## Main results

* `Checks.SmoothIrreducible.exists_diffeomorph_image_core`: Alexander's theorem for collared smooth
  spheres in space.
* `Checks.SmoothIrreducible.isIrreducible_iff_smoothBall`: a smooth three-manifold is irreducible
  exactly when every smoothly embedded sphere in its interior bounds a smoothly embedded ball.
-/

open Set Metric Function Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Checks.SmoothIrreducible

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **Alexander's theorem.** A collared smooth sphere in space is the image of the unit sphere under
a diffeomorphism of space. -/
theorem exists_diffeomorph_image_core {c : sphere (0 : E3) 1 × ℝ → E3}
    (hc : HandleCalculus.IsSphereChart c) :
    ∃ φ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3, φ '' sphere 0 1 = HandleCalculus.core c := by
  obtain ⟨ι, hι, hιi, hιr⟩ := HandleCalculus.Calculus.exists_puncture
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hιc : HandleCalculus.IsSphereChart (ι ∘ c) :=
    ⟨fun x => (hc.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := _) (hι _), hιi.comp hc.injective⟩
  obtain ⟨h, hh, himg⟩ := hιc.exists_isIsotopicToIdIn_round hι hιi hιr
    fun ⟨v, hv⟩ => hιr.subset (mem_range_self (c (v, 0))) hv
  have hfix := hh.apply_of_notMem (notMem_compl_iff.2 (mem_singleton _))
  obtain ⟨H, rfl⟩ := hh.exists_diffeomorph
  have hex : ∀ x, ∃ y, ι y = H (ι x) := fun x => hιr.superset fun hx =>
    hιr.subset (mem_range_self x) (H.injective (hx.trans hfix.symm))
  choose ψ hψ using hex
  have hιo : IsOpenEmbedding ι :=
    .of_continuous_injective_isOpenMap hι.contMDiff.continuous hιi hι.isLocalHomeomorph.isOpenMap
  have hψc : Continuous ψ := hιo.isEmbedding.continuous_iff.2
    ((H.continuous.comp hιo.continuous).congr fun x => (hψ x).symm)
  have hψd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ := fun x =>
    .of_comp_left hψc.continuousAt (hι _) (by
      rw [show ι ∘ ψ = H ∘ ι from funext hψ]
      exact (hι x).comp (K := 𝓡 3) (P := _) (H.isLocalDiffeomorph _))
  have hψb : Bijective ψ := by
    refine ⟨fun x y hxy => hιi (H.injective ((hψ x).symm.trans ((congrArg ι hxy).trans (hψ y)))),
      fun y => ?_⟩
    obtain ⟨x, hx⟩ : H.symm (ι y) ∈ range ι := hιr.superset fun hy =>
      hιr.subset (mem_range_self y) (by rw [← H.apply_symm_apply (ι y), hy.out, hfix]; rfl)
    exact ⟨x, hιi (by rw [hψ, hx, H.apply_symm_apply])⟩
  have hcore : ι '' HandleCalculus.core c = HandleCalculus.core (ι ∘ c) :=
    (range_comp ι fun v => c (v, 0)).symm
  refine ⟨hψd.diffeomorphOfBijective hψb, hιi.image_injective ?_⟩
  rw [hcore, ← himg, image_image, image_image]
  exact image_congr fun x _ => hψ x

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **Smooth balls.** A smoothly embedded sphere in the interior of a three-manifold that bounds a
ball is the boundary of a smoothly embedded ball, which even lies in a smooth copy of space. -/
theorem exists_isSmoothEmbedding_image_sphere {f : sphere (0 : E3) 1 → M}
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f) (hi : ∀ x, (𝓡∂ 3).IsInteriorPoint (f x))
    (hb : Manifold3.BoundsBall (range f)) :
    ∃ b : E3 → M, Manifold.IsSmoothEmbedding (𝓡 3) (𝓡∂ 3) ∞ b ∧ b '' sphere 0 1 = range f := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  obtain ⟨B, hB, -, hB0⟩ := KneserMilnor.exists_disjoint_collars (m := 1) (fun _ => hf)
    (fun _ => hi) fun i j hij => (hij (Subsingleton.elim i j)).elim
  have hrange : (range fun s => B 0 (s, 0)) = range f := congrArg range (funext (hB0 0))
  obtain ⟨g, hg, hgS⟩ :=
    ComplementaryLemmas.ProjectiveThree.exists_isOpenEmbedding_of_boundsBall (hB 0) (hrange ▸ hb)
  rw [hrange] at hgS
  -- the copy of space is diffeomorphic to space
  obtain ⟨X, _, _, _, _, ι, hι, hιo, hιr⟩ := Manifold.exists_interiorManifold (𝓡∂ 3) M
  have hgι : ∀ x, ∃ y, ι y = g x := fun x => hιr.superset
    ((Manifold.isOpen_image_and_isInteriorPoint (I := 𝓡 3) (I' := 𝓡∂ 3) rfl isOpen_univ
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hg.continuous.continuousOn
      hg.injective.injOn).2 x (mem_univ x))
  choose j hj using hgι
  have hjo : IsOpenEmbedding j := (hιo.of_comp_iff j).1 ((funext hj : ι ∘ j = g) ▸ hg)
  let W : Opens X := ⟨range j, hjo.isOpen_range⟩
  let e : E3 ≃ₜ W := hjo.isEmbedding.toHomeomorph
  have : SecondCountableTopology W := e.symm.isEmbedding.secondCountableTopology
  obtain ⟨φ⟩ := Manifold3.munkresWhitehead_nonempty_diffeomorph_proved e
  let F : E3 → M := fun x => ι (φ x)
  have hF : IsLocalDiffeomorph (𝓡 3) (𝓡∂ 3) ∞ F := fun x =>
    ((φ.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := X) (W.isLocalDiffeomorph_val _)).comp
      (K := 𝓡∂ 3) (P := M) (hι _)
  have hFi : Injective F := hιo.injective.comp (Subtype.val_injective.comp φ.injective)
  have hFo : IsOpenEmbedding F :=
    .of_continuous_injective_isOpenMap hF.contMDiff.continuous hFi hF.isLocalHomeomorph.isOpenMap
  -- the sphere and its sides in space
  have hfF : ∀ x, ∃ y, F y = f x := fun x => by
    obtain ⟨y, -, hy⟩ := hgS.superset (mem_range_self x)
    exact ⟨φ.symm (e y), by simp only [F, φ.apply_symm_apply, ← hy]; exact hj y⟩
  choose k hk using hfF
  have hkF : F ∘ k = f := funext hk
  have hkc : Continuous k := hFo.isEmbedding.continuous_iff.2 (hkF ▸ hf.contMDiff.continuous)
  have hks : ContMDiff (𝓡 2) (𝓡 3) ∞ k :=
    (hF.contMDiff_comp_iff_left hkc).1 (hkF ▸ hf.contMDiff)
  have hki : Injective k := fun x y h =>
    hf.isEmbedding.injective ((hk x).symm.trans ((congrArg F h).trans (hk y)))
  have hkd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) k x) := fun x => by
    have h := (hf.isImmersion.isImmersionAt x).mfderiv_injective (by simp)
    rw [← hkF, mfderiv_comp x ((hF _).contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
      (hks.mdifferentiableAt (by simp))] at h
    exact Injective.of_comp h
  have hside : ∀ s : Set ℝ, 0 ∈ closure s →
      range k ⊆ closure (F ⁻¹' (B 0 '' (Prod.snd ⁻¹' s))) := by
    rintro s hs _ ⟨x, rfl⟩
    rw [← hFo.isOpenMap.preimage_closure_eq_closure_preimage hFo.continuous, mem_preimage, hk,
      ← hB0 0]
    refine image_closure_subset_closure_image (hB 0).continuous (mem_image_of_mem _ ?_)
    rwa [← isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd]
  have hopen : ∀ s : Set ℝ, IsOpen s → IsOpen (F ⁻¹' (B 0 '' (Prod.snd ⁻¹' s))) := fun s hs =>
    ((hB 0).isOpenMap _ (hs.preimage continuous_snd)).preimage hFo.continuous
  have hneg : F ⁻¹' range (B 0) \ (F ⁻¹' (B 0 '' (Prod.snd ⁻¹' Ioi 0)) ∪ range k) =
      F ⁻¹' (B 0 '' (Prod.snd ⁻¹' Iio 0)) := by
    ext y
    constructor
    · rintro ⟨⟨⟨v, t⟩, h⟩, hn⟩
      refine ⟨(v, t), (lt_of_not_ge fun ht => hn ?_ : t < 0), h⟩
      rcases ht.lt_or_eq with ht | rfl
      · exact .inl ⟨(v, t), ht, h⟩
      · exact .inr ⟨v, hFi ((hk v).trans ((hB0 0 v).symm.trans h))⟩
    · rintro ⟨⟨v, t⟩, ht : t < 0, h⟩
      refine ⟨⟨_, h⟩, ?_⟩
      rintro (⟨⟨w, s⟩, hs : 0 < s, h'⟩ | ⟨w, rfl⟩)
      · exact (ht.trans hs).ne' (congrArg Prod.snd ((hB 0).injective (h'.trans h.symm)))
      · exact ht.ne (congrArg Prod.snd ((hB 0).injective (h.trans ((hk w).trans (hB0 0 w).symm))))
  obtain ⟨c, hc, -, hcd, hc0, -⟩ := NormalSurfaces.TorusIsotopy.exists_smoothCollar
    (hkc.isClosedEmbedding hki).isEmbedding hks hkd ((hB 0).isOpen_range.preimage hFo.continuous)
    (by
      rintro _ ⟨x, rfl⟩
      exact ⟨(x, 0), (hB0 0 x).trans (hk x).symm⟩)
    (hopen _ isOpen_Ioi) (hneg ▸ hopen _ isOpen_Iio)
    (disjoint_left.2 fun y hy hy' => by
      obtain ⟨⟨w, s⟩, hs : 0 < s, h⟩ := hy
      obtain ⟨x, rfl⟩ := hy'
      exact hs.ne' (congrArg Prod.snd ((hB 0).injective (h.trans ((hk x).trans (hB0 0 x).symm)))))
    (hside _ (by simp)) (hneg ▸ hside _ (by simp))
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_image_core ⟨hcd, hc.injective⟩
  refine ⟨F ∘ ψ, AdditionalLemmas.isSmoothEmbedding_of_isLocalDiffeomorph (by simp)
    (fun x => (ψ.isLocalDiffeomorph x).comp (K := 𝓡∂ 3) (P := M) (hF _)) (hFi.comp ψ.injective)
    (fun x => BoundarylessManifold.isInteriorPoint)
    fun x => hιr.subset (mem_range_self (φ (ψ x) : X)), ?_⟩
  rw [image_comp, hψ, HandleCalculus.core, ← range_comp]
  exact congrArg range (funext fun x => (congrArg F (hc0 x)).trans (hk x))

/-- **Irreducible three-manifolds in the smooth category.** A smooth three-manifold is irreducible
if and only if every smoothly embedded sphere in its interior is the boundary of a smoothly embedded
closed ball, the image of the unit ball under a smooth embedding of space. -/
theorem isIrreducible_iff_smoothBall : Manifold3.IsIrreducible M ↔
    ∀ f : sphere (0 : E3) 1 → M, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f →
      (∀ x, (𝓡∂ 3).IsInteriorPoint (f x)) →
        ∃ b : E3 → M, Manifold.IsSmoothEmbedding (𝓡 3) (𝓡∂ 3) ∞ b ∧
          b '' sphere 0 1 = range f := by
  refine ⟨fun h f hf hi =>
    exists_isSmoothEmbedding_image_sphere hf hi (isIrreducible_iff.1 h f hf hi), fun h =>
    isIrreducible_iff.2 fun f hf hi => ?_⟩
  obtain ⟨b, hb, hbf⟩ := h f hf hi
  have himage : ∀ P : ℝ → Prop, (∀ t, P t → t ≤ 1) → (fun x : closedBall (0 : E3) 1 => b x) ''
      {x | P ‖(x : E3)‖} = b '' {x | P ‖x‖} := fun P hP => by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, mem_closedBall_zero_iff.2 (hP _ hx)⟩, hx, rfl⟩
  refine ⟨fun x => b x, hb.isEmbedding.comp .subtypeVal, ?_, ?_⟩
  · rw [himage (· < 1) fun t ht => ht.le]
    refine (Manifold.isOpen_image_and_isInteriorPoint (I := 𝓡 3) (I' := 𝓡∂ 3) rfl
      (isOpen_lt continuous_norm continuous_const)
      (fun x _ => BoundarylessManifold.isInteriorPoint) hb.contMDiff.continuous.continuousOn
      hb.isEmbedding.injective.injOn).1
  · rw [himage (· = 1) fun t ht => ht.le, ← hbf]
    congr 1
    ext x
    simp

end Checks.SmoothIrreducible
