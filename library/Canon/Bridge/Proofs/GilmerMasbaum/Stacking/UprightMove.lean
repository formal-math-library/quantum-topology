/-
Links of the standard handlebody framed by the vertical vector, and their motions.
-/
import Canon.Other.Proofs.Lemmas.Skein.HorizontalLoop.Profile
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalVector

/-!
# Upright links of the standard handlebody

A link is upright on a set of space when its framed points are the points of the set with the
vertical vector of length two, as for flat nets.  A smooth motion that keeps such a link in the
handlebody and injective, and keeps the directions of the plane from vanishing, moves it to an
isotopic upright link.

## Main definitions

* `Canon.BHMVPlanar.upright`, `Canon.BHMVPlanar.IsUpright`;
* `Canon.BHMVPlanar.lifted`: a plane set at heights given by a function of its points.

## Main results

* `Canon.BHMVPlanar.IsUpright.exists_moved`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein.LineKink (Space framed)
open Skein.Encircling (planarLift)

/-- A point of space with the vertical vector of length two. -/
def upright (q : Space) : TangentBundle (𝓡 3) Space := ⟨q, !₂[0, 0, 2]⟩

/-- The points of a plane set at the heights of a function. -/
def lifted (h : ℝ × ℝ → ℝ) (T : Set (ℝ × ℝ)) : Set Space :=
  (fun p : ℝ × ℝ => (!₂[p.1, p.2, h p] : Space)) '' T

lemma mem_lifted {h : ℝ × ℝ → ℝ} {T : Set (ℝ × ℝ)} {q : Space} :
    q ∈ lifted h T ↔ (q 0, q 1) ∈ T ∧ q 2 = h (q 0, q 1) := by
  refine ⟨?_, fun hq => ⟨_, hq.1, ?_⟩⟩
  · rintro ⟨p, hp, rfl⟩
    simp [hp]
  · ext i
    fin_cases i <;> simp [hq.2]

lemma lifted_union (h : ℝ × ℝ → ℝ) (T T' : Set (ℝ × ℝ)) :
    lifted h (T ∪ T') = lifted h T ∪ lifted h T' :=
  image_union _ _ _

lemma lifted_congr {h h' : ℝ × ℝ → ℝ} {T : Set (ℝ × ℝ)} (e : ∀ p ∈ T, h p = h' p) :
    lifted h T = lifted h' T :=
  image_congr fun p hp => by rw [e p hp]

/-- The planar coordinates, the height and a vertical component give a smooth map into the tangent
bundle. -/
lemma contMDiff_vertical {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : F → Space}
    {τ : F → ℝ} (hp : ContDiff ℝ ∞ p) (hτ : ContDiff ℝ ∞ τ) :
    ContMDiff 𝓘(ℝ, F) (𝓡 3).tangent ∞
      fun x => (⟨p x, !₂[0, 0, τ x]⟩ : TangentBundle (𝓡 3) Space) := by
  have h : ContDiff ℝ ∞ fun x => (p x, (!₂[0, 0, τ x] : Space)) := hp.prodMk
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
    (contMDiff_iff_contDiff.2 h :
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Space × Space) ∞ fun x => (p x, (!₂[0, 0, τ x] : Space)))

/-- Flat framed points are upright at height one half. -/
lemma framed_planarLift_eq_upright (T : Set (ℝ × ℝ)) :
    framed (𝓡 3) (slabMap id) '' planarLift T = upright '' lifted (fun _ => 1 / 2) T := by
  have key : ∀ p : ℝ × ℝ, framed (𝓡 3) (slabMap id)
      ((!₂[p.1, p.2, 0] : Space), Skein.vertical) = upright !₂[p.1, p.2, 1 / 2] := fun p => by
    refine TotalSpace.ext ?_ (heq_of_eq ?_)
    · show slabMap id (!₂[p.1, p.2, 0] : Space) = (!₂[p.1, p.2, 1 / 2] : Space)
      ext i
      fin_cases i <;> simp
    · show mfderiv (𝓡 3) (𝓡 3) (slabMap id) (!₂[p.1, p.2, 0] : Space) Skein.vertical =
        (!₂[0, 0, 2] : Space)
      rw [mfderiv_eq_fderiv]
      refine (fderiv_slabMap contDiff_id _ _).trans ?_
      ext i
      fin_cases i <;> simp [Skein.vertical, fderiv_id]
  ext z
  simp only [lifted, image_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := Skein.Encircling.mem_planarLift.1 hq
    exact ⟨p, hp, (key p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, Skein.Encircling.mem_planarLift.2 ⟨p, hp, rfl⟩, key p⟩

variable {g : ℕ} {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} {S : Set Space}

/-- A link of the handlebody whose framed points in space are a set framed upright. -/
def IsUpright (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) (S : Set Space) : Prop :=
  (inSpace L).support = upright '' S

/-- A flat link is upright at height one half. -/
lemma isUpright_of_flat {T : Set (ℝ × ℝ)}
    (h : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift T) :
    IsUpright L (lifted (fun _ => 1 / 2) T) :=
  h.trans (framed_planarLift_eq_upright T)

/-- An upright link at height one half is flat. -/
lemma IsUpright.flat {T : Set (ℝ × ℝ)} (h : IsUpright L (lifted (fun _ => 1 / 2) T)) :
    (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift T :=
  h.trans (framed_planarLift_eq_upright T).symm

namespace IsUpright

lemma image_eq (h : IsUpright L S) : (inSpace L).image = S := by
  rw [FramedLink.image, h, image_image]
  exact image_id' S

lemma subset_handlebody (h : IsUpright L S) : S ⊆ standardHandlebodyUnion [g] :=
  h.image_eq ▸ image_inSpace_subset L

lemma isIsotopic {L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} (h : IsUpright L S)
    (h' : IsUpright L' S) : L.IsIsotopic L' :=
  isIsotopic_of_inSpace_support_eq (h.trans h'.symm)

end IsUpright

/-- A motion of space that is injective on a link framed by a positive vertical vector, keeps it in
the handlebody and keeps the directions of the plane moves it to an isotopic upright link. -/
theorem exists_moved_of_vertical {ν : ℝ} (hν : 0 < ν)
    (hL : (inSpace L).support =
      (fun q : Space => (⟨q, !₂[0, 0, ν]⟩ : TangentBundle (𝓡 3) Space)) '' S)
    {F : ℝ → Space → Space}
    (hF : ContDiff ℝ ∞ fun p : ℝ × Space => F p.1 p.2) (h0 : ∀ q ∈ S, F 0 q = q)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (F s) S)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (F s) S (standardHandlebodyUnion [g]))
    (hplane : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ S, ∀ v : Space,
      fderiv ℝ (F s) q v 0 = 0 → fderiv ℝ (F s) q v 1 = 0 → v 0 = 0 ∧ v 1 = 0) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      L.IsIsotopic L' ∧ IsUpright L' (F 1 '' S) := by
  set K := inSpace L
  have himg : K.image = S := by
    rw [FramedLink.image, hL, image_image]
    exact image_id' S
  set σ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hγ : ∀ i, ContDiff ℝ ∞ (K.curve i) := fun i => (K.contMDiff_curve i).contDiff
  have hmemS : ∀ i t, K.curve i t ∈ S := fun i t =>
    himg.subset (K.proj_band_mem_image i t)
  have hband : ∀ i t, K.band i t =
      (⟨K.curve i t, !₂[0, 0, ν]⟩ : TangentBundle (𝓡 3) Space) := fun i t => by
    obtain ⟨q, -, hq⟩ := hL.subset (show K.band i t ∈ K.support from mem_iUnion.2 ⟨i, t, rfl⟩)
    rw [FramedLink.curve, ← hq]
  set τ : ℝ → ℝ := fun s => ν + σ s * (2 - ν) with hτdef
  have hτ : ∀ s, 0 < τ s := fun s => by
    rcases (hσ s).2.eq_or_lt with h | h
    · simp [hτdef, h]
    · nlinarith [mul_nonneg (hσ s).1 (show (0 : ℝ) ≤ 2 by norm_num), mul_pos (sub_pos.2 h) hν]
  have hτc : ContDiff ℝ ∞ τ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  let Φ : Fin K.numComponents → ℝ × ℝ → TangentBundle (𝓡 3) Space := fun i p =>
    ⟨F (σ p.1) (K.curve i p.2), !₂[0, 0, τ p.1]⟩
  have hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F (σ p.1) (K.curve i p.2) := fun i =>
    hF.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((hγ i).comp contDiff_snd))
  have hΦc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (Φ i) := fun i =>
    contMDiff_vertical (hc i) (hτc.comp contDiff_fst)
  have hΦ : FramedLink.IsSmoothFamily Φ := by
    refine ⟨hΦc, fun s => ⟨fun i =>
      (hΦc i).comp (contDiff_prodMk_right s).contMDiff, fun i t => ?_,
      fun i j a b e => ?_, fun i t => ?_⟩⟩
    · show (⟨_, _⟩ : TangentBundle (𝓡 3) Space) = ⟨_, _⟩
      rw [show K.curve i (t + 1) = K.curve i t from
        congrArg TotalSpace.proj (K.isFramedLinkBand.periodic i t)]
    · exact K.isFramedLinkBand.injective i j a b (hinj _ (hσ s) (hmemS i a) (hmemS j b) e)
    · have hd : HasDerivAt (K.curve i) (deriv (K.curve i) t) t :=
        ((hγ i).differentiable (by simp) t).hasDerivAt
      have hFd : HasFDerivAt (F (σ s)) (fderiv ℝ (F (σ s)) (K.curve i t)) (K.curve i t) :=
        (((hF.comp (contDiff_prodMk_right (σ s))).differentiable (by simp))
          (K.curve i t)).hasFDerivAt
      have hv : curveVelocity (𝓡 3) (fun u => (Φ i (s, u)).proj) t =
          fderiv ℝ (F (σ s)) (K.curve i t) (deriv (K.curve i) t) := by
        show mfderiv 𝓘(ℝ) (𝓡 3) (F (σ s) ∘ K.curve i) t (1 : ℝ) = _
        rw [mfderiv_eq_fderiv]
        exact (fderiv_apply_one_eq_deriv (f := F (σ s) ∘ K.curve i) (x := t)).trans
          (hFd.comp_hasDerivAt t hd).deriv
      have hK := K.isFramedLinkBand.independent i t
      rw [show curveVelocity (𝓡 3) (fun u => (K.band i u).proj) t = deriv (K.curve i) t from by
          show mfderiv 𝓘(ℝ) (𝓡 3) (K.curve i) t (1 : ℝ) = _
          rw [mfderiv_eq_fderiv]
          exact fderiv_apply_one_eq_deriv (f := K.curve i) (x := t),
        show (K.band i t).2 = (!₂[0, 0, ν] : Space) from by rw [hband]] at hK
      rw [hv]
      show LinearIndependent ℝ (M := Space) ![_, (!₂[0, 0, τ s] : Space)]
      set u := deriv (K.curve i) t
      have hu : LinearIndependent ℝ (M := Space) ![u, (!₂[0, 0, ν] : Space)] := hK
      rw [LinearIndependent.pair_iff]
      intro α β hαβ
      have e0 := congrArg (fun w : Space => w 0) hαβ
      have e1 := congrArg (fun w : Space => w 1) hαβ
      have e2 := congrArg (fun w : Space => w 2) hαβ
      simp at e0 e1 e2
      obtain rfl : α = 0 := by
        by_contra hα
        obtain ⟨u0, u1⟩ := hplane _ (hσ s) _ (hmemS i t) u (e0.resolve_left hα)
          (e1.resolve_left hα)
        have h := (LinearIndependent.pair_iff.1 hu ν (-u 2) (by
          ext k
          fin_cases k <;> simp [u0, u1]
          ring)).1
        exact hν.ne' h
      exact ⟨rfl, by simpa [(hτ s).ne'] using e2⟩
  obtain ⟨L', hL'⟩ := exists_inSpace_eq (genera := [g]) (K := hΦ.member 1) (by
    rw [FramedLink.image]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
    exact hmem _ (hσ 1) (hmemS i t))
  have hsupp : ∀ s, (hΦ.member s).support =
      (fun q : Space => (⟨q, !₂[0, 0, τ s]⟩ : TangentBundle (𝓡 3) Space)) '' (F (σ s) '' S) :=
      fun s => by
    rw [image_image, ← himg, FramedLink.image, image_image, FramedLink.support,
      FramedLink.support, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← range_comp]
    rfl
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hL's : IsUpright L' (F 1 '' S) := by
    rw [IsUpright, hL', hsupp, hσ1]
    simp only [hτdef, hσ1, one_mul, add_sub_cancel]
    rfl
  refine ⟨L', ?_, hL's⟩
  rcases isEmpty_or_nonempty (standardHandlebodyUnion [g]) with h | h
  · exact FramedLink.isIsotopic_of_support_eq (eq_of_subset_of_subset
      (fun z => isEmptyElim z.proj) fun z => isEmptyElim z.proj)
  obtain ⟨Ψ, hΨ, hm⟩ := hΦ.exists_lift
    (j := (Subtype.val : standardHandlebodyUnion [g] → Space))
    contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.bijective_differential_val _) fun s => by
      rw [FramedLink.image, hsupp, image_image, Subtype.range_coe_subtype]
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨q', hq', rfl⟩ := hq
      exact hmem _ (hσ s) hq'
  have e : ∀ (M : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) (s : ℝ),
      (inSpace M).support = (hΦ.member s).support → M.IsIsotopic (hΨ.member s) := fun M s hM =>
    isIsotopic_of_inSpace_support_eq (by rw [hM, ← hm, inSpace, FramedLink.support_map])
  exact .trans _ _ _ (e L 0 (by
      rw [hsupp, hσ0, image_congr h0, image_id', hL]
      simp [hτdef, hσ0]))
    (.trans _ _ _ hΨ.isIsotopic (.symm _ _ (e L' 1 (congrArg FramedLink.support hL'))))

namespace IsUpright

/-- A motion of space that is injective on an upright link, keeps it in the handlebody and keeps
the directions of the plane moves it to an isotopic upright link. -/
theorem exists_moved (hL : IsUpright L S) {F : ℝ → Space → Space}
    (hF : ContDiff ℝ ∞ fun p : ℝ × Space => F p.1 p.2) (h0 : ∀ q ∈ S, F 0 q = q)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (F s) S)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (F s) S (standardHandlebodyUnion [g]))
    (hplane : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ S, ∀ v : Space,
      fderiv ℝ (F s) q v 0 = 0 → fderiv ℝ (F s) q v 1 = 0 → v 0 = 0 ∧ v 1 = 0) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      L.IsIsotopic L' ∧ IsUpright L' (F 1 '' S) :=
  exists_moved_of_vertical two_pos hL hF h0 hinj hmem hplane

end IsUpright

end Canon.BHMVPlanar

end
