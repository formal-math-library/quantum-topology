import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Kirby.HandleSlide
import Canon.Lemmas.Skein.SphereRotation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubePieces

/-!
# A handle slide of the sphere read in space

The band, the solid torus and the links of a handle slide do not fill the 3-sphere. A rotation
carries a point off all of them to the pole, so the slide is one of links in space, up to isotopy.

## Main results

* `Kirby.IsHandleSlideAt.exists_space`: the data of a handle slide in space.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Metric Function

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Link (𝓡 3) M n}

/-- A tube composed with a smooth embedding of the disc coordinate that fixes the centre. -/
def reparamDisc (T : Tube L) (q : ℂ → ℂ) (hq : ContDiff ℝ ∞ q) (hqi : Injective q)
    (hqd : ∀ z, Injective (fderiv ℝ q z)) (hq0 : q 0 = 0) : Tube L where
  toFun i p := T i (p.1, q p.2)
  contMDiff' i := by
    have h := (T.contMDiff_self i).comp
      (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk (hq.comp contDiff_snd)) :
        ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ fun p : ℝ × ℂ => (p.1, q p.2))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  periodic' i t w := T.periodic i t _
  mfderiv_injective' i p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, q p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((fderiv ℝ q p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
      hasFDerivAt_fst.prodMk
        (((hq.differentiable (by simp)) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
    intro v v' hv
    have hc : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ fun p : ℝ × ℂ => (p.1, q p.2)) p =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (p.1, q p.2)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun p : ℝ × ℂ => (p.1, q p.2)) p) :=
      mfderiv_comp p ((T.contMDiff_self i).mdifferentiable (by simp) _)
        hd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.fderiv] at hc
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ fun p : ℝ × ℂ => (p.1, q p.2)) p v =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ fun p : ℝ × ℂ => (p.1, q p.2)) p v' := hv
    rw [hc] at h2
    have h3 := T.mfderiv_self_injective i _ h2
    obtain ⟨h4, h5⟩ := Prod.mk.inj
      (show (v.1, fderiv ℝ q p.2 v.2) = (v'.1, fderiv ℝ q p.2 v'.2) from h3)
    exact Prod.ext h4 (hqd p.2 h5)
  injective' i j s t w w' h := by
    obtain ⟨rfl, hw, hk⟩ := T.injective h
    exact ⟨rfl, hqi hw, hk⟩
  core' i t := by
    show T i (t, q 0) = L i t
    rw [hq0, T.core]

/-- The points of a tube with disc coordinate of norm at most a given number do not fill the
sphere: there is a nonempty open set off them. -/
theorem exists_open_compl {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (T : Tube L) (r : ℝ) :
    ∃ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen U ∧ U.Nonempty ∧
      ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → T i p ∉ U := by
  classical
  set C := ⋃ i, T i '' (Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) r) with hCdef
  have hC : IsClosed C :=
    isClosed_iUnion_of_finite fun i =>
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image (T.contMDiff i).continuous).isClosed
  have hmem : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → T i p ∈ C := fun i p hp => by
    have hper : Function.Periodic (fun t => T i (t, p.2)) (2 * Real.pi) := fun t =>
      T.periodic i t p.2
    obtain ⟨y, hy, hy'⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos p.1
    exact mem_iUnion.2 ⟨i, (y, p.2), ⟨⟨hy.1, hy.2.le⟩, mem_closedBall_zero_iff.2 hp⟩, hy'.symm⟩
  refine ⟨Cᶜ, hC.isOpen_compl, ?_, fun i p hp h => h (hmem i p hp)⟩
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i⟩⟩
  · exact ⟨spherePole, fun h => (isEmptyElim (mem_iUnion.1 h).choose : False)⟩
  · refine ⟨T i (0, ((|r| + 1 : ℝ) : ℂ)), fun h => ?_⟩
    obtain ⟨j, q, hq, hqT⟩ := mem_iUnion.1 h
    have h2 := (T.injective (show T j (q.1, q.2) = T i (0, ((|r| + 1 : ℝ) : ℂ)) from hqT)).2.1
    have h3 := mem_closedBall_zero_iff.1 hq.2
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h3
    linarith [le_abs_self r]

end Knot.Tube

namespace Kirby

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A band in the image under an injective smooth map is the image of a band. -/
theorem IsBandSum.of_comp {f : M → M'} (hf : ContMDiff I I' ∞ f) (hi : Injective f)
    {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) {K₁ K₂ K : Knot.Link I M 1}
    {K₁' K₂' K' : Knot.Link I' M' 1} (h₁ : K₁'.carrier = f '' K₁.carrier)
    (h₂ : K₂'.carrier = f '' K₂.carrier) (h : K'.carrier = f '' K.carrier)
    (hB : IsBandSum (f ∘ b) K₁' K₂' K') : IsBandSum b K₁ K₂ K := by
  obtain ⟨⟨-, hinj, hd, hB₁, hB₂⟩, hdis, hsub, hK₁, hK₂, havoid⟩ := hB
  rw [h₁, h₂, disjoint_image_iff hi] at hdis
  simp only [h₁, h₂, h, image_comp, ← image_union, ← image_sdiff hi,
    image_subset_image_iff hi, disjoint_image_iff hi] at hsub hK₁ hK₂ havoid
  refine ⟨⟨hb, fun x hx y hy e => hinj hx hy (congrArg f e), fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_⟩, hdis, hsub, hK₁, hK₂, havoid⟩
  · intro v v' hv
    have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) I' (f ∘ b) p =
        (mfderiv I I' f (b p)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I b p) :=
      mfderiv_comp p (hf.mdifferentiable (by simp) _) (hb.mdifferentiable (by simp) p)
    apply hd p hp
    rw [hc]
    exact congrArg (mfderiv I I' f (b p)) hv
  · rw [← hB₁ p hp, h₁]
    exact hi.mem_set_image.symm
  · rw [← hB₂ p hp, h₂]
    exact hi.mem_set_image.symm

/-- Knots whose images run in one direction run in one direction. -/
theorem Codirected.of_comp {f : M → M'} (hf : ContMDiff I I' ∞ f)
    (hd : ∀ x, Injective (mfderiv I I' f x)) {K K₀ : Knot.Link I M 1}
    {K' K₀' : Knot.Link I' M' 1} (h : ∀ t, K' 0 t = f (K 0 t)) (h₀ : ∀ t, K₀' 0 t = f (K₀ 0 t))
    (hC : Codirected K' K₀') : Codirected K K₀ := by
  intro s t hst
  obtain ⟨c, hc, he⟩ := hC s t (by rw [h, h₀, hst])
  refine ⟨c, hc, ?_⟩
  have key : ∀ (J : Knot.Link I M 1) (J' : Knot.Link I' M' 1), (∀ t, J' 0 t = f (J 0 t)) →
      ∀ u, mfderiv 𝓘(ℝ, ℝ) I' (J' 0) u (1 : ℝ) =
        mfderiv I I' f (J 0 u) (mfderiv 𝓘(ℝ, ℝ) I (J 0) u (1 : ℝ)) := fun J J' hJ u => by
    have hcomp : (J' 0 : ℝ → M') = f ∘ J 0 := funext hJ
    rw [hcomp, mfderiv_comp u (hf.mdifferentiable (by simp) _)
      ((J.contMDiff 0).mdifferentiable (by simp) u)]
    rfl
  rw [key K K' h, key K₀ K₀' h₀] at he
  revert he
  rw [← hst]
  intro he
  exact hd (K 0 s) (he.trans (map_smul _ _ _).symm)

/-- **A handle slide in the sphere is, up to isotopy, a handle slide in space.** The links, the
tube and the band of the slide are the images of links, a tube and a band in space after a
rotation of the sphere. -/
theorem IsHandleSlideAt.exists_space {m n : ℕ} {e : Fin m ≃ Fin n} {i j : Fin m}
    {L : Knot.IntFramedLink (𝓡 3) S3 m} {L' : Knot.IntFramedLink (𝓡 3) S3 n}
    (h : IsHandleSlideAt e i j L L') :
    ∃ (K : Knot.IntFramedLink (𝓡 3) E3 m) (K' : Knot.IntFramedLink (𝓡 3) E3 n)
      (ε : Fin m → Bool) (T : Knot.Tube (K.toLink.reorient ε)) (b : ℝ × ℝ → E3),
      L.toLink.IsotopicB K.toLink.toSphere ∧ K.framing = L.framing ∧
      L'.toLink.IsotopicB K'.toLink.toSphere ∧ K'.framing = L'.framing ∧ i ≠ j ∧
      Codirected (L'.toLink.component (e i)) ((L.toLink.reorient ε).component i) ∧
      (∀ k, k ≠ i → K'.toLink (e k) = K.toLink k ∧ K'.framing (e k) = K.framing k) ∧
      (T.corePair j).linkingNumber 0 1 = K.framing j ∧
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ k, k ≠ i → b p ∉ range (K.toLink k)) ∧
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∉ T j '' (univ ×ˢ ball (0 : ℂ) 1)) ∧
      IsBandSum b ((K.toLink.reorient ε).component i) (T.parallel j)
        (K'.toLink.component (e i)) ∧
      Codirected (K'.toLink.component (e i)) ((K.toLink.reorient ε).component i) ∧
      Codirected (K'.toLink.component (e i)) (T.parallel j) ∧
      K'.framing (e i) =
        K.framing i + K.framing j + 2 * (K.toLink.reorient ε).linkingNumber i j := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨hij, hkeep, ε, T, b, hlk, hmiss, htor, hsum, hc₁, hc₂, hfr⟩ := h
  obtain ⟨q, hq, hqi, hqd, hqlt, hqfix⟩ := Canon.exists_discSquash
  -- a point off the band, the new link and the closed torus of radius two
  obtain ⟨U, hU, ⟨x₀, hx₀⟩, hUT⟩ := T.exists_open_compl 2
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  let G : Option (Fin n) → ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun a p =>
    Option.elim a (b p : EuclideanSpace ℝ (Fin 4)) fun l => L'.toLink l p.1
  have hG : ∀ a, ContDiff ℝ 1 (G a) := by
    rintro (_ | l)
    · exact (contMDiff_iff_contDiff.1
        (contMDiff_coe_sphere.comp hsum.1.1)).of_le (by simp)
    · have h1 : ContDiff ℝ ∞ fun t => (L'.toLink l t : EuclideanSpace ℝ (Fin 4)) :=
        contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (L'.toLink.contMDiff l))
      exact (h1.comp contDiff_fst).of_le (by simp)
  obtain ⟨p, hp1, hpd, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ × ℝ) hG
    (by simp [Module.finrank_prod]) (x := (x₀ : EuclideanSpace ℝ (Fin 4))) (by simp) hδ
  let P : S3 := ⟨p, mem_sphere_zero_iff_norm.2 hp1⟩
  have hPU : P ∈ U := hball hpd
  have hPL' : ∀ l t, L'.toLink l t ≠ P := fun l t e =>
    hp (some l) ⟨(t, 0), congrArg Subtype.val e⟩
  have hPb : ∀ x, b x ≠ P := fun x e => hp none ⟨x, congrArg Subtype.val e⟩
  have hPT : ∀ k x, (T k x : S3) ≠ P ∨ 2 < ‖x.2‖ := fun k x => by
    by_contra hc
    push Not at hc
    exact hUT k x hc.2 (hc.1 ▸ hPU)
  have hPL : ∀ k t, L.toLink k t ≠ P := fun k t e => by
    rcases hPT k (Knot.Link.flip (ε k) t, 0) with h0 | h0
    · refine h0 ?_
      rw [T.core, Knot.Link.reorient_apply, Knot.Link.flip_flip, e]
    · simp at h0; linarith
  -- the rotation that carries the point to the pole
  obtain ⟨R, hR0, hR1, hRs⟩ := Skein.exists_rotation_path_pole P
  set A := R 1
  have hA : ∀ y : S3, y ≠ P → Manifold.sphereEquiv A y ≠ Knot.spherePole := fun y hy e => by
    refine hy (Subtype.ext (A.injective ?_))
    refine (congrArg Subtype.val e).trans (Eq.trans ?_ hR1.symm)
    simp [Knot.spherePole]
  have hrot : ∀ {l : ℕ} (J : Knot.Link (𝓡 3) S3 l), J.IsotopicB (J.rotate A) := fun J => by
    refine ⟨fun u => J.rotate (R u),
      Knot.Link.IsSmoothFamily.rotate (Knot.Link.isSmoothFamily_const J) hRs, ?_, rfl⟩
    show J.rotate (R 0) = J
    rw [hR0, Knot.Link.rotate_refl]
  obtain ⟨k, hk, -⟩ := Knot.Link.exists_toSphere_eq (L.toLink.rotate A) fun l t =>
    hA _ (hPL l t)
  obtain ⟨k', hk', -⟩ := Knot.Link.exists_toSphere_eq (L'.toLink.rotate A) fun l t =>
    hA _ (hPL' l t)
  -- the tube in space
  let T₁ := T.reparamDisc q hq hqi (fun z => (hqd z).1) (hqfix 0 (by simp))
  let T₂ : Knot.Tube (k.reorient ε).toSphere := (T₁.rotate A).copy _ fun l t => by
    rw [Knot.Link.toSphere_reorient, Knot.Link.reorient_apply, hk]
    rfl
  have hT₂ : ∀ l x, T₂ l x ≠ Knot.spherePole := fun l x => by
    refine hA _ ((hPT l (x.1, q x.2)).resolve_right fun h2 => ?_)
    linarith [hqlt x.2]
  obtain ⟨S, hS⟩ := Knot.Tube.exists_toSphere_eq T₂ hT₂
  have hSv : ∀ l (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      Knot.stereoInv (S l (t, w)) = Manifold.sphereEquiv A (T l (t, w)) := fun l t w hw => by
    have := congrArg (fun Z : Knot.Tube _ => Z l (t, w)) hS
    refine this.trans ?_
    show Manifold.sphereEquiv A (T l (t, q w)) = _
    rw [hqfix w hw]
  -- the band in space
  let b' : ℝ × ℝ → E3 := fun x =>
    Knot.stereoProj (Manifold.sphereEquiv A (b x) : EuclideanSpace ℝ (Fin 4))
  have hb' : ∀ x, Knot.stereoInv (b' x) = Manifold.sphereEquiv A (b x) := fun x =>
    Knot.stereoInv_stereoProj_of_ne_spherePole (hA _ (hPb x))
  have hb's : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b' :=
    Knot.contMDiffOn_stereoProj_coe.comp_contMDiff
      (((Manifold.contMDiff_sphereEquiv A).of_le le_top).comp hsum.1.1)
      fun x => hA _ (hPb x)
  let f : E3 → S3 := Manifold.sphereEquiv A.symm ∘ Knot.stereoInv
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    ((Manifold.contMDiff_sphereEquiv A.symm).of_le le_top).comp Knot.contMDiff_stereoInv
  have hfi : Injective f :=
    (Manifold.sphereEquiv A.symm).injective.comp Knot.stereoInv_injective
  have hfd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x) := fun x => by
    rw [mfderiv_comp x ((((Manifold.contMDiff_sphereEquiv A.symm).of_le le_top :
      ContMDiff (𝓡 3) (𝓡 3) ∞ _)).mdifferentiable (by simp) _)
      (Knot.contMDiff_stereoInv.mdifferentiable (by simp) x)]
    exact (Knot.Link.injective_mfderiv_sphereEquiv A.symm _).comp
      (Knot.mfderiv_stereoInv_injective x)
  have hback : ∀ {x : E3} {y : S3}, Knot.stereoInv x = Manifold.sphereEquiv A y → y = f x :=
    fun {x y} e => by
      refine Subtype.ext ?_
      show (y : EuclideanSpace ℝ (Fin 4)) = A.symm (Knot.stereoInv x)
      rw [e]
      exact (A.symm_apply_apply _).symm
  have hfk : ∀ l t, L.toLink l t = f (k l t) := fun l t =>
    hback (congrArg (fun Z : Knot.Link (𝓡 3) S3 m => Z l t) hk)
  have hfk' : ∀ l t, L'.toLink l t = f (k' l t) := fun l t =>
    hback (congrArg (fun Z : Knot.Link (𝓡 3) S3 n => Z l t) hk')
  have hfb : (f ∘ b') = b := funext fun x => (hback (hb' x)).symm
  have hfS : ∀ l (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → T l (t, w) = f (S l (t, w)) := fun l t w hw =>
    hback (hSv l t w hw)
  have hcar : ∀ {J : Knot.Link (𝓡 3) E3 1} {J' : Knot.Link (𝓡 3) S3 1},
      (∀ t, J' 0 t = f (J 0 t)) → J'.carrier = f '' J.carrier := fun {J J'} hJ => by
    simp only [Knot.Link.carrier, image_iUnion, ← range_comp]
    exact iUnion_congr fun a => by
      rw [Fin.fin_one_eq_zero a]
      exact congrArg range (funext hJ)
  have hp₁ : ∀ t, ((L.toLink.reorient ε).component i) 0 t =
      f (((k.reorient ε).component i) 0 t) := fun t => hfk i _
  have hp₂ : ∀ t, (T.parallel j) 0 t = f ((S.parallel j) 0 t) := fun t =>
    hfS j t 1 (by simp)
  have hp₃ : ∀ t, (L'.toLink.component (e i)) 0 t = f ((k'.component (e i)) 0 t) := fun t =>
    hfk' (e i) t
  have hkk : k.toSphere.reorient ε = (L.toLink.reorient ε).rotate A := by
    rw [hk]
    exact Knot.Link.ext fun l t => rfl
  refine ⟨⟨k, L.framing⟩, ⟨k', L'.framing⟩, ε, S, b', ?_, rfl, ?_, rfl, hij, hc₁,
      fun l hl => ⟨?_, (hkeep l hl).2⟩,
    ?_, fun x hx l hl => ?_, fun x hx hmem => ?_,
    IsBandSum.of_comp hf hfi hb's (hcar hp₁) (hcar hp₂) (hcar hp₃) (hfb.symm ▸ hsum),
    Codirected.of_comp hf hfd hp₃ hp₁ hc₁, Codirected.of_comp hf hfd hp₃ hp₂ hc₂, ?_⟩
  · show L.toLink.IsotopicB k.toSphere
    rw [hk]
    exact hrot _
  · show L'.toLink.IsotopicB k'.toSphere
    rw [hk']
    exact hrot _
  · funext t
    refine hfi ?_
    rw [← hfk', ← hfk]
    exact congrFun (hkeep l hl).1 t
  · show _ = L.framing j
    rw [← hlk, ← Knot.Tube.sphereLinkingNumber_corePair_toSphere,
      (hrot (T.corePair j)).sphereLinkingNumber_eq]
    congr 1
    refine Knot.Link.ext fun a t => ?_
    have hw : ‖((a : ℕ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_natCast]
      exact_mod_cast Nat.le_of_lt_succ a.2
    exact hSv j t _ hw
  · intro ⟨t, ht⟩
    exact hmiss x hx l hl ⟨t, (hfk l t).trans ((congrArg f ht).trans (congrFun hfb x))⟩
  · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, hwT⟩ := hmem
    exact htor x hx ⟨(t, w), ⟨trivial, hw⟩,
      (hfS j t w (mem_ball_zero_iff.1 hw).le).trans
        ((congrArg f hwT).trans (congrFun hfb x))⟩
  · show L'.framing (e i) = L.framing i + L.framing j + 2 * _
    rw [hfr, ← Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.toSphere_reorient, hkk,
      ← (hrot (L.toLink.reorient ε)).sphereLinkingNumber_eq]

end Kirby
