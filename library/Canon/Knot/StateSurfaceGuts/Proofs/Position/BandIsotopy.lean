/-
Families of discs with equal rims in a ball are isotopic.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.BallDisc
import Canon.Lemmas.Topology.AlexanderTrick
import Mathlib.Analysis.Complex.Isometry

/-!
# Disjoint discs with equal rims in a ball are isotopic

Let `B` be a ball in a space `X` that meets the rest of `X` in its sphere only.  Two families of
disjoint two-sided discs in `B` with equal rims on the sphere are carried onto one another by an
isotopy of `X` that is fixed outside the open ball: a homeomorphism of the ball fixing the sphere
carries one family onto the other, as each disc is a good cut, and by the Alexander trick it is
isotopic to the identity relative to the sphere.

## Main results

* `SkeinStructure.Guts.exists_isotopy_extend_of_frontier`: an isotopy of a compact piece fixed on
  its frontier extends.
* `SkeinStructure.Guts.exists_isotopy_extend`: an isotopy of a ball fixed on the sphere extends.
* `SkeinStructure.Guts.exists_isotopy_discs`: the isotopy of the discs.
-/

open Set Metric Function Topology Canon.DiscInBall BallCut
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X] {B : Set X}

/-- An isotopy of a compact piece fixed on its frontier extends by the identity to the ambient
space. -/
theorem exists_isotopy_extend_of_frontier {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (φ : B ≃ₜ K) (F : C(I × K, K)) (hF0 : ∀ x, F (0, x) = x)
    (hF : ∀ t, IsHomeomorph fun x => F (t, x))
    (hFfr : ∀ t (x : B), (x : X) ∈ frontier B → F (t, φ x) = φ x) :
    ∃ h : I → X ≃ₜ X, Continuous (fun p : I × X => h p.1 p.2) ∧ h 0 = Homeomorph.refl X ∧
      (∀ t x, x ∉ B → h t x = x) ∧ ∀ t (x : B), h t x = φ.symm (F (t, φ x)) := by
  classical
  have : CompactSpace B := φ.symm.compactSpace
  have hB : IsClosed B := (isCompact_iff_compactSpace.2 inferInstance).isClosed
  -- extending a map of the piece
  let ext : (K → K) → X → X := fun g x => if hx : x ∈ B then (φ.symm (g (φ ⟨x, hx⟩)) : X) else x
  have hextB : ∀ g (x : B), ext g x = φ.symm (g (φ x)) := fun g x => dif_pos x.2
  have hcont : ∀ {Z : Type} [TopologicalSpace Z] (G : C(Z × K, K)),
      (∀ z (x : B), (x : X) ∈ frontier B → G (z, φ x) = φ x) →
      Continuous fun p : Z × X => ext (fun y => G (p.1, y)) p.2 := by
    intro Z _ G hG
    have h1 : ContinuousOn (fun p : Z × X => ext (fun y => G (p.1, y)) p.2) (univ ×ˢ B) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (φ.symm.continuous.comp (G.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk (φ.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p :
            ↥((univ : Set Z) ×ˢ B) => p.2.2)))))).congr fun p => ?_
      exact (hextB (fun y => G (p.1.1, y)) ⟨p.1.2, p.2.2⟩).symm
    have h2 : ContinuousOn (fun p : Z × X => ext (fun y => G (p.1, y)) p.2)
        (univ ×ˢ closure Bᶜ) := by
      refine continuousOn_snd.congr fun p hp => ?_
      by_cases hx : p.2 ∈ B
      · rw [show ext (fun y => G (p.1, y)) p.2 = φ.symm (G (p.1, φ ⟨p.2, hx⟩)) from
          hextB (fun y => G (p.1, y)) ⟨p.2, hx⟩, hG p.1 ⟨p.2, hx⟩
          ((frontier_eq_closure_inter_closure (s := B)).symm ▸ ⟨subset_closure hx, hp.2⟩),
          φ.symm_apply_apply]
      · exact dif_neg hx
    refine continuousOn_univ.1 ((h1.union_of_isClosed h2 (isClosed_univ.prod hB)
      (isClosed_univ.prod isClosed_closure)).mono fun p _ => ?_)
    exact (em (p.2 ∈ B)).imp (fun h => ⟨mem_univ _, h⟩) fun h => ⟨mem_univ _, subset_closure h⟩
  let e : I → K ≃ₜ K := fun t => (hF t).homeomorph _
  have he : ∀ t x, e t x = F (t, x) := fun t x => rfl
  have hinv : ∀ g g' : K → K, (∀ y, g (g' y) = y) → ∀ x, ext g (ext g' x) = x := fun g g' h x => by
    by_cases hx : x ∈ B
    · rw [hextB g' ⟨x, hx⟩, hextB g, φ.apply_symm_apply, h, φ.symm_apply_apply]
    · simp only [ext, dif_neg hx]
  let h : I → X ≃ₜ X := fun t =>
    { toFun := ext fun y => F (t, y)
      invFun := ext (e t).symm
      left_inv := hinv _ _ (e t).symm_apply_apply
      right_inv := hinv _ _ (e t).apply_symm_apply
      continuous_toFun := (hcont F hFfr).comp (continuous_const.prodMk continuous_id)
      continuous_invFun := (hcont (Z := Unit)
        ⟨fun p => (e t).symm p.2, (e t).symm.continuous.comp continuous_snd⟩
        fun _ x hx => (e t).symm_apply_eq.2 (hFfr t x hx).symm).comp
          (continuous_const (y := ())|>.prodMk continuous_id) }
  refine ⟨h, hcont F hFfr, Homeomorph.ext fun x => ?_, fun t x hx => dif_neg hx,
    fun t x => hextB (fun y => F (t, y)) x⟩
  show ext (fun y => F (0, y)) x = x
  by_cases hx : x ∈ B
  · rw [show ext (fun y => F (0, y)) x = φ.symm (F (0, φ ⟨x, hx⟩)) from
      hextB (fun y => F (0, y)) ⟨x, hx⟩, hF0, φ.symm_apply_apply]
  · exact dif_neg hx

/-- An isotopy of a ball fixed on its sphere extends by the identity to the ambient space, if the
ball meets the rest of it in the sphere only. -/
theorem exists_isotopy_extend (φ : B ≃ₜ closedBall (0 : Space) 1)
    (hfr : ∀ x : B, (x : X) ∈ frontier B → ‖(φ x : Space)‖ = 1)
    (F : C(I × closedBall (0 : Space) 1, closedBall (0 : Space) 1)) (hF0 : ∀ x, F (0, x) = x)
    (hF : ∀ t, IsHomeomorph fun x => F (t, x))
    (hFS : ∀ t (x : closedBall (0 : Space) 1), ‖(x : Space)‖ = 1 → F (t, x) = x) :
    ∃ h : I → X ≃ₜ X, Continuous (fun p : I × X => h p.1 p.2) ∧ h 0 = Homeomorph.refl X ∧
      (∀ t x, (∀ hx : x ∈ B, ‖(φ ⟨x, hx⟩ : Space)‖ = 1) → h t x = x) ∧
      ∀ t (x : B), h t x = φ.symm (F (t, φ x)) := by
  have : CompactSpace (closedBall (0 : Space) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨h, hh, hh0, hout, heq⟩ :=
    exists_isotopy_extend_of_frontier φ F hF0 hF fun t x hx => hFS t _ (hfr x hx)
  refine ⟨h, hh, hh0, fun t x hx => ?_, heq⟩
  by_cases hxB : x ∈ B
  · rw [heq t ⟨x, hxB⟩, hFS t _ (hx hxB), φ.symm_apply_apply]
  · exact hout t x hxB

/-- The unit discs of the plane and of the complex numbers. -/
theorem exists_homeomorph_complexDisc :
    ∃ e : closedBall (0 : Plane) 1 ≃ₜ closedBall (0 : ℂ) 1,
      ∀ z, ‖(e z : ℂ)‖ = ‖(z : Plane)‖ :=
  ⟨Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype fun z => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    exact (iff_of_eq (congrArg (· ≤ 1) (Complex.orthonormalBasisOneI.repr.symm.norm_map z))).symm,
    fun z =>
    Complex.orthonormalBasisOneI.repr.symm.norm_map (z : Plane)⟩

/-- **Disjoint discs with equal rims in a ball are isotopic.**  The isotopy of the ambient space is
fixed outside the open ball and carries each disc of the first family onto the disc of the second
with the same rim. -/
theorem exists_isotopy_discs (φ : B ≃ₜ closedBall (0 : Space) 1)
    (hfr : ∀ x : B, (x : X) ∈ frontier B → ‖(φ x : Space)‖ = 1) {n : ℕ}
    {c c' : Fin n → closedBall (0 : ℂ) 1 × ℝ → B}
    (hc : ∀ i, IsOpenEmbedding (c i)) (hc' : ∀ i, IsOpenEmbedding (c' i))
    (hcn : ∀ i p, ‖(φ (c i p) : Space)‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 1)
    (hcn' : ∀ i p, ‖(φ (c' i p) : Space)‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 1)
    (hd : Pairwise fun i j => Disjoint (range fun z => c i (z, 0)) (range fun z => c j (z, 0)))
    (hd' : Pairwise fun i j => Disjoint (range fun z => c' i (z, 0)) (range fun z => c' j (z, 0)))
    (hrim : ∀ i, (fun z => c i (z, 0)) '' {z | ‖(z : ℂ)‖ = 1} =
      (fun z => c' i (z, 0)) '' {z | ‖(z : ℂ)‖ = 1}) :
    ∃ h : I → X ≃ₜ X, Continuous (fun p : I × X => h p.1 p.2) ∧ h 0 = Homeomorph.refl X ∧
      (∀ t x, (∀ hx : x ∈ B, ‖(φ ⟨x, hx⟩ : Space)‖ = 1) → h t x = x) ∧
      ∀ i, (h 1 '' range fun z => (c i (z, 0) : X)) = range fun z => (c' i (z, 0) : X) := by
  have : CompactSpace (closedBall (0 : Space) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨eP, heP⟩ := exists_homeomorph_complexDisc
  let S : Set (closedBall (0 : Space) 1) := {x | ‖(x : Space)‖ = 1}
  let D : (Fin n → closedBall (0 : ℂ) 1 × ℝ → B) → Fin n → Set (closedBall (0 : Space) 1) :=
    fun c i => range fun z => φ (c i (eP z, 0))
  have hD : ∀ (c : Fin n → closedBall (0 : ℂ) 1 × ℝ → B) i,
      D c i = φ '' range fun z => c i (z, 0) := fun c i => by
    rw [← range_comp]
    exact eP.surjective.range_comp (fun z => φ (c i (z, 0)))
  have hgood : ∀ (c : Fin n → closedBall (0 : ℂ) 1 × ℝ → B) i, IsOpenEmbedding (c i) →
      (∀ p, ‖(φ (c i p) : Space)‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 1) → IsGoodCut Space Plane S (D c i) :=
    fun c i hci hn => isGoodCut_of_disc (c := fun p => φ (c i (eP p.1, p.2)))
      (φ.isOpenEmbedding.comp (hci.comp (eP.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding))
      fun p => by rw [hn, heP]
  have hDS : ∀ (c : Fin n → closedBall (0 : ℂ) 1 × ℝ → B) i,
      (∀ p, ‖(φ (c i p) : Space)‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 1) →
      D c i ∩ S = φ '' ((fun z => c i (z, 0)) '' {z | ‖(z : ℂ)‖ = 1}) := fun c i hn => by
    rw [hD, image_image]
    ext x
    constructor
    · rintro ⟨⟨_, ⟨z, rfl⟩, rfl⟩, hx⟩
      exact ⟨z, (hn _).1 hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨_, ⟨z, rfl⟩, rfl⟩, (hn _).2 hz⟩
  have hX : IsBallPair Space (univ : Set (closedBall (0 : Space) 1)) S :=
    ⟨Homeomorph.Set.univ _, fun x => Iff.rfl⟩
  obtain ⟨g, hgS, hgD⟩ := exists_homeomorph_image_eq hX (D := D c) (D' := D c')
    (fun i j hij => by simp only [hD]; exact disjoint_image_of_injective φ.injective (hd hij))
    (fun i j hij => by simp only [hD]; exact disjoint_image_of_injective φ.injective (hd' hij))
    (fun i => let ⟨A, A', h, _⟩ := hgood c i (hc i) (hcn i); ⟨A, A', h⟩)
    (fun i => let ⟨A, A', h, _⟩ := hgood c' i (hc' i) (hcn' i); ⟨A, A', h⟩)
    (fun i _ _ => Or.inl ⟨hgood c i (hc i) (hcn i), hgood c' i (hc' i) (hcn' i)⟩)
    continuousOn_id (bijOn_id S) fun i => by
      rw [image_id, hDS c i (hcn i), hDS c' i (hcn' i), hrim]
  obtain ⟨F, hF0, hF1, hFh, hFS⟩ := g.exists_isotopy_of_forall_norm_eq_one fun x hx => hgS hx
  obtain ⟨h, hh, hh0, hfix, heq⟩ := exists_isotopy_extend φ hfr F hF0 hFh hFS
  refine ⟨h, hh, hh0, hfix, fun i => ?_⟩
  rw [show (fun z => (c i (z, 0) : X)) = Subtype.val ∘ fun z => c i (z, 0) from rfl,
    show (fun z => (c' i (z, 0) : X)) = Subtype.val ∘ fun z => c' i (z, 0) from rfl,
    range_comp, range_comp, image_image]
  have h1 : ∀ x : B, h 1 x = (φ.symm (g (φ x)) : X) := fun x => by rw [heq, hF1]
  simp only [h1]
  have h2 := congrArg (fun s => Subtype.val '' (φ.symm '' s)) (hgD i)
  simp only [hD, image_image, φ.symm_apply_apply] at h2
  simpa using h2

end SkeinStructure.Guts

end
