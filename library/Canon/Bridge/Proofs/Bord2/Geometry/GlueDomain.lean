/-
Gluings of smooth domains of signed submanifolds along a straight seam.
-/
import Canon.Bordism.TwoGluing
import Canon.Bridge.Proofs.Bord2.Geometry.DomainMap
import Canon.Lemmas.Manifold.HalfLineProd

/-!
# Gluings of domains of signed submanifolds

The parts over a box `B` of two signed submanifolds are carried by two diffeomorphisms of the
ambient space into the part over `B` of a third.  If the two images lie on the two sides of a
seam, and the collars of the common face become the two halves of the lines of a diffeomorphism
`R : ℝ × V ≃ W`, then the third part is a gluing of the first two along the face.

## Main definitions

* `Bridge.Bord2.IsBoxEmbedding A C B F`: `F` carries the part of `A` over `B` into that of `C`;
  `IsBoxEmbedding.map` is the map of the parts.
* `Bridge.Bord2.IsSeamSplit`: the hypotheses on a seam.

## Main results

* `Bridge.Bord2.IsBoxEmbedding.preservesAt_map`: the map preserves the orientations by the signs.
* `Bridge.Bord2.IsSeamSplit.range_union`, `eq_iff`, `isLocalDiffeomorphAt_left`,
  `isLocalDiffeomorphAt_right`, `isLocalDiffeomorphAt_bicollar`: the clauses of a gluing.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {ε : Type*}
  [InvolutiveNeg ε]

/-- The diffeomorphism `F` carries `B` into itself, and over a neighbourhood of the image of `B`
the submanifold `C` is the image of `A`. -/
structure IsBoxEmbedding (A C : SignedSubmanifold ε d W) (B : Set W) (F : W ≃ₜ W) : Prop where
  contDiff : ContDiff ℝ ∞ F
  contDiff_symm : ContDiff ℝ ∞ F.symm
  mapsTo : MapsTo F B B
  exists_agree : ∃ U, IsOpen U ∧ F '' B ⊆ U ∧
    SignedSubmanifold.AgreeOn U C (A.transport F contDiff contDiff_symm)

namespace IsBoxEmbedding

variable {A C : SignedSubmanifold ε d W} {B : Set W} {F : W ≃ₜ W} (h : IsBoxEmbedding A C B F)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {K : Type} [TopologicalSpace K] [ChartedSpace H K]
  {K' : Type} [TopologicalSpace K'] [ChartedSpace H K'] {ιK : K → W} {ιK' : K' → W}

include h

omit [TopologicalSpace K] [TopologicalSpace K'] in
/-- The images of the points of the first part lie in the second. -/
theorem mem_range (hK : range ιK = A.carrier ∩ B) (hK' : range ιK' = C.carrier ∩ B) (k : K) :
    F (ιK k) ∈ range ιK' := by
  obtain ⟨hA, hB⟩ := hK.le (mem_range_self k)
  obtain ⟨U, -, hU, hag⟩ := h.exists_agree
  rw [hK']
  exact ⟨((hag _ (hU ⟨_, hB, rfl⟩)).1).2
    ((SignedSubmanifold.mem_transport _ _ _ _ _).2 (by rwa [F.symm_apply_apply])), h.mapsTo hB⟩

/-- The map of the parts. -/
def map (hK : range ιK = A.carrier ∩ B) (hK' : range ιK' = C.carrier ∩ B) : K → K' :=
  domainMap (h.mem_range hK hK')

variable (hK : range ιK = A.carrier ∩ B) (hK' : range ιK' = C.carrier ∩ B)

omit [TopologicalSpace K] [TopologicalSpace K'] in
/-- The map of the parts covers `F`. -/
theorem val_map (k : K) : ιK' (h.map hK hK' k) = F (ιK k) :=
  domainMap_spec _ k

omit [TopologicalSpace K] [TopologicalSpace K'] in
/-- The image of the map of the parts. -/
theorem range_map (hι' : Function.Injective ιK') :
    range (h.map hK hK') = {k | F.symm (ιK' k) ∈ B} := by
  ext k
  refine ⟨?_, fun hk => ?_⟩
  · rintro ⟨z, rfl⟩
    rw [mem_ofPred_eq, h.val_map hK hK', F.symm_apply_apply]
    exact (hK.le (mem_range_self z)).2
  obtain ⟨U, -, hU, hag⟩ := h.exists_agree
  have hmem := (SignedSubmanifold.mem_transport _ _ _ _ _).1
    ((hag _ (hU ⟨_, hk, F.apply_symm_apply _⟩)).1.1 (hK'.le (mem_range_self k)).1)
  obtain ⟨z, hz⟩ : F.symm (ιK' k) ∈ range ιK := hK ▸ ⟨hmem, hk⟩
  exact ⟨z, hι' (by rw [h.val_map hK hK', hz, F.apply_symm_apply])⟩

/-- The map of the parts is smooth. -/
theorem contMDiff_map (hι : IsSmoothDomain I ιK) (hι' : IsSmoothDomain I ιK') :
    ContMDiff I I ∞ (h.map hK hK') :=
  hι.contMDiff_of_ambient hι' h.contDiff (h.val_map hK hK')

omit [TopologicalSpace K'] [ChartedSpace H K'] in
/-- The map of the parts is injective. -/
theorem injective_map (hι : IsSmoothDomain I ιK) : Function.Injective (h.map hK hK') :=
  hι.injective_of_ambient F.injective (h.val_map hK hK')

/-- The map of the parts is a local diffeomorphism where its image is a neighbourhood. -/
theorem isLocalDiffeomorphAt_map (hι : IsSmoothDomain I ιK) (hι' : IsSmoothDomain I ιK') {k : K}
    (hk : range (h.map hK hK') ∈ 𝓝 (h.map hK hK' k)) :
    IsLocalDiffeomorphAt I I ∞ (h.map hK hK') k :=
  hι.isLocalDiffeomorphAt_of_ambient hι' h.contDiff h.contDiff_symm (h.val_map hK hK') hk

end IsBoxEmbedding

/-- The map of the parts preserves the orientations by the signs. -/
theorem IsBoxEmbedding.preservesAt_map {A C : SignedSubmanifold ℤˣ d W} {B : Set W} {F : W ≃ₜ W}
    (h : IsBoxEmbedding A C B F) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type} [TopologicalSpace K] [ChartedSpace H K] [IsManifold I 1 K]
    {K' : Type} [TopologicalSpace K'] [ChartedSpace H K'] [IsManifold I 1 K']
    {pK : K → A.Space} {pK' : K' → C.Space} (hK : range (A.incl ∘ pK) = A.carrier ∩ B)
    (hK' : range (C.incl ∘ pK') = C.carrier ∩ B) (hι : IsSmoothDomain I (A.incl ∘ pK))
    (hι' : IsSmoothDomain I (C.incl ∘ pK')) (hd : Module.finrank ℝ E = d)
    (hpd : ∀ k, Function.Bijective (mfderiv I (𝓡 d) pK k))
    (hpd' : ∀ k, Function.Bijective (mfderiv I (𝓡 d) pK' k)) (k : K) :
    ((Manifold.Orientation.ofOther A.orientation).comap pK
        ((A.contMDiff_of_incl hι.contMDiff).of_le (by simp)) hpd).PreservesAt
      ((Manifold.Orientation.ofOther C.orientation).comap pK'
        ((C.contMDiff_of_incl hι'.contMDiff).of_le (by simp)) hpd') (h.map hK hK') k := by
  have hp : ContMDiff I (𝓡 d) ∞ pK := A.contMDiff_of_incl hι.contMDiff
  have hp' : ContMDiff I (𝓡 d) ∞ pK' := C.contMDiff_of_incl hι'.contMDiff
  have hmap := (h.contMDiff_map hK hK' hι hι' k).mdifferentiableAt (by simp)
  set g := pK' ∘ h.map hK hK'
  have hg : MDifferentiableAt I (𝓡 d) g k :=
    ((hp' _).mdifferentiableAt (by simp)).comp k hmap
  choose b hb using fun i => (hpd k).2 (EuclideanSpace.basisFun (Fin d) ℝ i)
  refine Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_comap _ _ (hp'.of_le (by simp)) hpd' _)
    (SignedSubmanifold.preservesAt_of_hasSign hg hd b (s := A.frameSign (pK k)) ?_ ?_)
    ((hp' _).mdifferentiableAt (by simp)) hmap
  · have hpres := Manifold.Orientation.preserves_comap (Manifold.Orientation.ofOther A.orientation)
      pK (hp.of_le (by simp)) hpd k
    rw [Manifold.Orientation.preservesAt_iff_other] at hpres
    have hstd := A.isPositiveFrame_orientation (pK k)
    rcases Int.units_eq_one_or (A.frameSign (pK k)) with hs | hs <;>
      rw [hs] at hstd ⊢
    · rw [SignedSubmanifold.orientationOfSign, if_pos rfl] at hstd ⊢
      obtain ⟨hr, hiff⟩ := hpres
      refine (hiff _).2 ((congrArg (IsPositiveFrame _) (funext fun i => ?_)).mpr hstd)
      exact hb _
    · rw [SignedSubmanifold.orientationOfSign, if_neg (by decide)] at hstd ⊢
      obtain ⟨hr, hiff⟩ := preservesOrientation_neg_iff.2 hpres
      refine (hiff _).2 ((congrArg (IsPositiveFrame _) (funext fun i => ?_)).mpr hstd)
      exact hb _
  · have hfun : C.incl ∘ g = F ∘ (A.incl ∘ pK) := funext (h.val_map hK hK')
    have hder := ((h.contDiff.differentiable (by simp)
      (A.incl (pK k))).hasFDerivAt.hasMFDerivAt.comp k
        (((A.contMDiff_incl _).mdifferentiableAt (by simp)).hasMFDerivAt.comp k
          ((hp k).mdifferentiableAt (by simp)).hasMFDerivAt))
    have hval : ∀ i, differential I 𝓘(ℝ, W) (C.incl ∘ g) k (b i) =
        fderiv ℝ F (A.incl (pK k)) (A.stdFrame (pK k) i) := fun i => by
      rw [differential, hfun]
      refine (DFunLike.congr_fun hder.mfderiv (b i)).trans ?_
      exact congrArg (fun v => fderiv ℝ F (A.incl (pK k)) (A.tangentMap (pK k) v)) (hb i)
    rw [funext hval, show C.incl (g k) = F (A.incl (pK k)) from congrFun hfun k]
    obtain ⟨U, -, hU, hag⟩ := h.exists_agree
    refine ((hag _ (hU ⟨_, (hK.le (mem_range_self k)).2, rfl⟩)).2 _ _).2
      ((SignedSubmanifold.hasSign_transport _ _ _ _ _ _ _).2 ?_)
    have hid : ∀ v, fderiv ℝ F.symm (F (A.incl (pK k))) (fderiv ℝ F (A.incl (pK k)) v) = v :=
      fun v => by
      have hc := (h.contDiff_symm.differentiable (by simp)
        (F (A.incl (pK k)))).hasFDerivAt.comp (A.incl (pK k))
          (h.contDiff.differentiable (by simp) (A.incl (pK k))).hasFDerivAt
      have he : HasFDerivAt (F.symm ∘ F) (ContinuousLinearMap.id ℝ W) (A.incl (pK k)) := by
        rw [F.symm_comp_self]
        exact hasFDerivAt_id _
      exact DFunLike.congr_fun (hc.unique he) v
    rw [Homeomorph.symm_apply_apply]
    exact (congrArg (fun v => A.HasSign (A.incl (pK k)) v (A.frameSign (pK k)))
      (funext fun i => hid (A.stdFrame (pK k) i))).mpr (A.hasSign_stdFrame (pK k))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {Q : Type} [TopologicalSpace Q] [ChartedSpace H' Q]
  {K₁ K₂ : Type}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- The images of two maps `f₁` and `f₂` into a domain `ι : X → W` lie on the two sides of the
seam `(R⁻¹ q).1 = 0`, and near the seam the collars `c₁` and `c₂` of the face `j : Q → V` become
the halves of the lines of `R`. -/
structure IsSeamSplit (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (ι : X → W)
    (j : Q → V) (R : ℝ × V ≃ₜ W) (w : ℝ) (f₁ : K₁ → X) (f₂ : K₂ → X)
    (c₁ : EuclideanHalfSpace 1 × Q → K₁) (c₂ : EuclideanHalfSpace 1 × Q → K₂) : Prop where
  domain : IsSmoothDomain I ι
  face : IsSmoothDomain J j
  contDiff : ContDiff ℝ ∞ R
  contDiff_symm : ContDiff ℝ ∞ R.symm
  width_pos : 0 < w
  injective_left : Function.Injective f₁
  injective_right : Function.Injective f₂
  range_left : range f₁ = {x | (R.symm (ι x)).1 ≤ 0}
  range_right : range f₂ = {x | 0 ≤ (R.symm (ι x)).1}
  collar_left : ∀ r y, 0 ≤ r → r < w → ι (f₁ (c₁ (halfLineMk r, y))) = R (-r, j y)
  collar_right : ∀ r y, 0 ≤ r → r < w → ι (f₂ (c₂ (halfLineMk r, y))) = R (r, j y)
  product : ∀ x, (R.symm (ι x)).1 ∈ Ioo (-w) w → (R.symm (ι x)).2 ∈ range j

namespace IsSeamSplit

variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {ι : X → W} {j : Q → V}
  {R : ℝ × V ≃ₜ W} {w : ℝ} {f₁ : K₁ → X} {f₂ : K₂ → X} {c₁ : EuclideanHalfSpace 1 × Q → K₁}
  {c₂ : EuclideanHalfSpace 1 × Q → K₂} (h : IsSeamSplit I J ι j R w f₁ f₂ c₁ c₂)

include h

/-- The two images cover the domain. -/
theorem range_union : range f₁ ∪ range f₂ = univ := by
  rw [h.range_left, h.range_right]
  exact eq_univ_of_forall fun x => le_total (R.symm (ι x)).1 0

/-- The two collars send a point of the face to one point. -/
theorem collar_zero (y : Q) :
    ι (f₁ (c₁ (halfLineMk 0, y))) = R (0, j y) ∧ ι (f₂ (c₂ (halfLineMk 0, y))) = R (0, j y) :=
  ⟨by rw [h.collar_left 0 y le_rfl h.width_pos, neg_zero],
    h.collar_right 0 y le_rfl h.width_pos⟩

/-- A point on the seam comes from the face. -/
theorem exists_face {x : X} (hx : (R.symm (ι x)).1 = 0) : ∃ y, ι x = R (0, j y) := by
  obtain ⟨y, hy⟩ := h.product x (by rw [hx]; exact ⟨neg_neg_of_pos h.width_pos, h.width_pos⟩)
  refine ⟨y, ?_⟩
  rw [hy, ← hx]
  exact (R.apply_symm_apply (ι x)).symm

/-- The two images meet exactly in the face. -/
theorem eq_iff (a : K₁) (b : K₂) :
    f₁ a = f₂ b ↔ ∃ y, a = c₁ (halfLineMk 0, y) ∧ b = c₂ (halfLineMk 0, y) := by
  constructor
  · intro hab
    have ha : (R.symm (ι (f₁ a))).1 ≤ 0 := h.range_left.le (mem_range_self a)
    have hb : 0 ≤ (R.symm (ι (f₂ b))).1 := h.range_right.le (mem_range_self b)
    rw [← hab] at hb
    obtain ⟨y, hy⟩ := h.exists_face (le_antisymm ha hb)
    exact ⟨y, h.injective_left (h.domain.injective (hy.trans (h.collar_zero y).1.symm)),
      h.injective_right (h.domain.injective
        ((congrArg ι hab.symm).trans (hy.trans (h.collar_zero y).2.symm)))⟩
  · rintro ⟨y, rfl, rfl⟩
    exact h.domain.injective ((h.collar_zero y).1.trans (h.collar_zero y).2.symm)

/-- Off the face the image of the first map is a neighbourhood. -/
theorem range_left_mem_nhds {a : K₁} (ha : a ∉ c₁ '' {p | p.1.1 0 = 0}) :
    range f₁ ∈ 𝓝 (f₁ a) := by
  have hle : (R.symm (ι (f₁ a))).1 ≤ 0 := h.range_left.le (mem_range_self a)
  rcases hle.lt_or_eq with hlt | heq
  · rw [h.range_left]
    refine mem_of_superset ((isOpen_lt (continuous_fst.comp
      (R.symm.continuous.comp h.domain.contMDiff.continuous)) continuous_const).mem_nhds hlt) ?_
    exact fun x (hx : (R.symm (ι x)).1 < 0) => hx.le
  · obtain ⟨y, hy⟩ := h.exists_face heq
    exact absurd ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl,
      h.injective_left (h.domain.injective ((h.collar_zero y).1.trans hy.symm))⟩ ha

/-- Off the face the image of the second map is a neighbourhood. -/
theorem range_right_mem_nhds {b : K₂} (hb : b ∉ c₂ '' {p | p.1.1 0 = 0}) :
    range f₂ ∈ 𝓝 (f₂ b) := by
  have hle : 0 ≤ (R.symm (ι (f₂ b))).1 := h.range_right.le (mem_range_self b)
  rcases hle.lt_or_eq with hlt | heq
  · rw [h.range_right]
    refine mem_of_superset ((isOpen_lt continuous_const (continuous_fst.comp
      (R.symm.continuous.comp h.domain.contMDiff.continuous))).mem_nhds hlt) ?_
    exact fun x (hx : 0 < (R.symm (ι x)).1) => hx.le
  · obtain ⟨y, hy⟩ := h.exists_face heq.symm
    exact absurd ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl,
      h.injective_right (h.domain.injective ((h.collar_zero y).2.trans hy.symm))⟩ hb

/-- The bicollar of the face is a local diffeomorphism at the face. -/
theorem isLocalDiffeomorphAt_bicollar (y : Q) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ (BordismB.seamBicollar c₁ c₂ f₁ f₂) (0, y) := by
  set β := BordismB.seamBicollar c₁ c₂ f₁ f₂
  have hne : Nonempty Q := ⟨y⟩
  have hval : ∀ p : ℝ × Q, p.1 ∈ Ioo (-w) w → ι (β p) = R (p.1, j p.2) := by
    rintro ⟨s, q⟩ ⟨hs₁, hs₂⟩
    simp only at hs₁ hs₂
    rcases le_or_gt s 0 with hs | hs
    · rw [show β (s, q) = f₁ (c₁ (halfLineMk (-s), q)) from if_pos hs,
        h.collar_left _ q (by linarith) (by linarith), neg_neg]
    · rw [show β (s, q) = f₂ (c₂ (halfLineMk s, q)) from if_neg hs.not_ge,
        h.collar_right _ q hs.le hs₂]
  set τ : X → ℝ × V := fun x => R.symm (ι x)
  have hτ : ContMDiff I 𝓘(ℝ, ℝ × V) ∞ τ := h.contDiff_symm.contMDiff.comp h.domain.contMDiff
  have hU : IsOpen ((fun x => (τ x).1) ⁻¹' Ioo (-w) w) :=
    isOpen_Ioo.preimage (continuous_fst.comp hτ.continuous)
  have hj : ∀ x ∈ (fun x => (τ x).1) ⁻¹' Ioo (-w) w, j (Function.invFun j (τ x).2) = (τ x).2 :=
    fun x hx => Function.invFun_eq (h.product x hx)
  refine h.domain.isLocalDiffeomorphAt
    (γ := fun x => ((τ x).1, Function.invFun j (τ x).2)) (S := Ioo (-w) w ×ˢ univ)
    (isOpen_Ioo.prod isOpen_univ) hU (fun p hp => ?_) (fun x hx => ⟨hx, trivial⟩) (fun p hp => ?_)
    (fun x hx => ?_) ?_ ?_ ⟨⟨neg_neg_of_pos h.width_pos, h.width_pos⟩, trivial⟩
  · show (R.symm (ι (β p))).1 ∈ Ioo (-w) w
    rw [hval p hp.1, R.symm_apply_apply]
    exact hp.1
  · show ((R.symm (ι (β p))).1, Function.invFun j (R.symm (ι (β p))).2) = p
    rw [hval p hp.1, R.symm_apply_apply,
      Function.leftInverse_invFun h.face.injective p.2]
  · refine h.domain.injective ?_
    rw [hval ((τ x).1, Function.invFun j (τ x).2) hx, hj x hx]
    exact R.apply_symm_apply (ι x)
  · refine ContMDiffOn.congr ?_ fun p hp => hval p hp.1
    exact (h.contDiff.contMDiff.comp
      (contMDiff_fst.prodMk_space (h.face.contMDiff.comp contMDiff_snd))).contMDiffOn
  · refine ContMDiffOn.prodMk (((contMDiff_prod_module_iff τ).1 hτ).1).contMDiffOn
      (h.face.contMDiffOn_of_comp hU ?_)
    exact (((contMDiff_prod_module_iff τ).1 hτ).2.contMDiffOn).congr hj

end IsSeamSplit

end Bridge.Bord2
