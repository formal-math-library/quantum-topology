/-
The pair of linear maps of the height and a p₁-structure on the product of the line and a manifold.
-/
import Canon.Lemmas.Bordism.P1.AdaptedData
import Canon.Lemmas.Bordism.P1.SeamData
import Canon.Lemmas.Manifold.Pontryagin.CollarCoframe

/-!
# The pair of a p₁-structure and the height

A multiple `c` of the height and a complex coframe `ρ` of a manifold `M` give a complex coframe of
`ℝ × M`, hence a family of pairs of linear maps there.  Tangent data on a filling which are adapted
to a p₁-structure are pulled back to such a family along the collar, and the sign of `c` can be
changed without a change of their form.

## Main definitions

* `Manifold.complexPair`: the pair of a complex coframe.
* `Manifold.normalPair`: the pair of the height and a complex coframe of `M`.
* `Manifold.P1Lift.coframe`: the complex coframe of a p₁-structure.
* `Manifold.TangentData.reflect`: tangent data with the sign of the first coordinate changed.

## Main results

* `Manifold.isDataAt_normalPair`, `Manifold.P1Lift.isDataAt_normalPair`: smoothness.
* `Manifold.PullsBack.normalPair_comp`, `PullsBack.normalPair_comp_neg`: pull-backs along local
  diffeomorphisms of the second factor, and with the line reflected.
* `Manifold.PullsBack.reflect`: the change of the sign of the height.
* `Manifold.TangentData.IsAdapted.pullsBack_collar`: adapted data are known in the collar.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Module

noncomputable section

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The pair of a map `Θ` into a space with a complex structure and the real part of the inverse of
its complex-linear extension. -/
def complexPair (j : F →L[ℝ] F) (Θ : E →L[ℝ] F) : (E →L[ℝ] F) × (F →L[ℝ] E) :=
  (Θ, (ContinuousLinearMap.fst ℝ E E).comp (complexExtension j Θ).inverse)

/-- The complex-linear extension of a composite. -/
theorem complexExtension_comp (j : F →L[ℝ] F) (Θ : E →L[ℝ] F) (A : E' →L[ℝ] E) :
    complexExtension j (Θ.comp A) = (complexExtension j Θ).comp (A.prodMap A) := by
  ext v <;> simp [complexExtension]

/-- The pair of a composite with an invertible map. -/
theorem complexPair_comp (j : F →L[ℝ] F) (Θ : E →L[ℝ] F) {A : E' →L[ℝ] E} (hA : A.IsInvertible) :
    complexPair j (Θ.comp A) = (Θ.comp A, A.inverse.comp (complexPair j Θ).2) := by
  obtain ⟨e, rfl⟩ := hA
  refine Prod.ext rfl (ContinuousLinearMap.ext fun w => ?_)
  have h : (e : E' →L[ℝ] E).prodMap (e : E' →L[ℝ] E) =
      ((e.prodCongr e : (E' × E') ≃L[ℝ] E × E) : E' × E' →L[ℝ] E × E) := rfl
  show ((complexExtension j (Θ.comp (e : E' →L[ℝ] E))).inverse w).1 =
    (e : E' →L[ℝ] E).inverse ((complexExtension j Θ).inverse w).1
  rw [complexExtension_comp, h, ContinuousLinearMap.inverse_comp_equiv,
    ContinuousLinearMap.inverse_equiv]
  rfl

/-- The pair of a smooth complex coframe is smooth. -/
theorem IsSmoothCoframeAt.isDataAt_complexPair [CompleteSpace E] {j : F →L[ℝ] F}
    {Θ : M → E →L[ℝ] F} {x : M} (hΘ : IsSmoothCoframeAt I Θ x)
    (hi : ∀ᶠ y in 𝓝 x, (complexExtension j (Θ y)).IsInvertible) :
    IsDataAt I (fun y => complexPair j (Θ y)) x := by
  refine ⟨hΘ, ?_, fun v => ?_⟩
  · have hs : ContMDiffAt I 𝓘(ℝ, E × E →L[ℝ] F) ∞ (fun y => complexExtension j
        ((Θ y).comp (tangentCoordChange I x y y))) x := by
      have h : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞
        (fun y => (Θ y).comp (tangentCoordChange I x y y)) x := hΘ
      have h1 := (h.clm_comp (contMDiffAt_const (c := ContinuousLinearMap.fst ℝ E E))).add
        ((contMDiffAt_const (c := j)).clm_comp
          (h.clm_comp (contMDiffAt_const (c := ContinuousLinearMap.snd ℝ E E))))
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      ext v <;> simp [complexExtension]
    have key : ∀ᶠ y in 𝓝 x, (complexExtension j
          ((Θ y).comp (tangentCoordChange I x y y))).IsInvertible ∧
        (ContinuousLinearMap.fst ℝ E E).comp (complexExtension j
            ((Θ y).comp (tangentCoordChange I x y y))).inverse =
          (tangentCoordChange I y x y).comp (complexPair j (Θ y)).2 := by
      filter_upwards [hi, extChartAt_source_mem_nhds (I := I) x] with y hy hyx
      obtain ⟨B, hB, hB'⟩ := exists_coordChange_equiv (I := I) hyx
      rw [← hB, ← hB']
      refine ⟨?_, ?_⟩
      · rw [complexExtension_comp]
        exact hy.comp ⟨B.prodCongr B, rfl⟩
      · have h := congrArg Prod.snd (complexPair_comp j (Θ y) (A := (B : E →L[ℝ] E)) ⟨B, rfl⟩)
        rwa [ContinuousLinearMap.inverse_equiv] at h
    obtain ⟨e, he⟩ := key.self_of_nhds.1
    have hinv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (complexExtension j
        ((Θ x).comp (tangentCoordChange I x x x))) := by
      rw [← he]
      exact contDiffAt_map_inverse e
    refine ((contMDiffAt_const (c := ContinuousLinearMap.fst ℝ E E)).clm_comp
      (hinv.comp_contMDiffAt (f := fun y => complexExtension j
        ((Θ y).comp (tangentCoordChange I x y y))) hs)).congr_of_eventuallyEq ?_
    filter_upwards [key] with y hy
    exact hy.2.symm
  · have h : complexExtension j (Θ x) (v, 0) = Θ x v := by simp [complexExtension]
    show ((complexExtension j (Θ x)).inverse (Θ x v)).1 = v
    rw [← h, hi.self_of_nhds.inverse_apply_self]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The pair of a complex coframe is pulled back to that of its pull-back. -/
theorem pullsBack_complexPair {j : F →L[ℝ] F} {Θ : N → E' →L[ℝ] F} {f : M → N} {x : M}
    (hf : (show E →L[ℝ] E' from mfderiv I J f x).IsInvertible) :
    PullsBack I J (fun y => complexPair j (Θ y)) f x
      (complexPair j ((Θ (f x)).comp (show E →L[ℝ] E' from mfderiv I J f x))) := by
  rw [complexPair_comp j _ hf]
  exact ⟨rfl, ContinuousLinearMap.ext fun w => hf.self_apply_inverse _⟩

/-- A pair in a larger space. -/
def enlargePair (i : F →L[ℝ] F') (π : F' →L[ℝ] F) (q : (E →L[ℝ] F) × (F →L[ℝ] E)) :
    (E →L[ℝ] F') × (F' →L[ℝ] E) :=
  (i.comp q.1, q.2.comp π)

/-- Smooth pairs in a larger space. -/
theorem IsDataAt.enlargePair {p : M → (E →L[ℝ] F) × (F →L[ℝ] E)} {x : M} (h : IsDataAt I p x)
    {i : F →L[ℝ] F'} {π : F' →L[ℝ] F} (hπ : ∀ u, π (i u) = u) :
    IsDataAt I (fun y => enlargePair i π (p y)) x :=
  ⟨h.coframe.clm_comp i, h.frame.comp_clm π, fun v =>
    (congrArg (p x).2 (hπ _)).trans (h.left_inv v)⟩

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- Pull-backs in a larger space. -/
theorem PullsBack.enlargePair {p : N → (E' →L[ℝ] F) × (F →L[ℝ] E')} {f : M → N} {x : M}
    {q : (E →L[ℝ] F) × (F →L[ℝ] E)} (h : PullsBack I J p f x q) (i : F →L[ℝ] F')
    (π : F' →L[ℝ] F) :
    PullsBack I J (fun y => enlargePair i π (p y)) f x (enlargePair i π q) :=
  ⟨congrArg i.comp h.1, congrArg (fun L : F →L[ℝ] E' => L.comp π) h.2⟩

/-- The complex coframe of `ℝ × M` given by `c` times the height and a map `ρ` into `ℂ³`. -/
def normalCoframe (c : ℝ) (ρ : E →L[ℝ] (Fin 3 → ℂ)) : ℝ × E →L[ℝ] (Fin 4 → ℂ) :=
  ContinuousLinearMap.finCons (M := fun _ : Fin 4 => ℂ)
    ((c • Complex.ofRealCLM).comp (ContinuousLinearMap.fst ℝ ℝ E))
    (ρ.comp (ContinuousLinearMap.snd ℝ ℝ E))

theorem normalCoframe_apply (c : ℝ) (ρ : E →L[ℝ] (Fin 3 → ℂ)) (v : ℝ × E) :
    normalCoframe c ρ v = Fin.cons ((c * v.1 : ℝ) : ℂ) (ρ v.2) := by
  refine funext (Fin.cases ?_ fun i => ?_)
  · simp [normalCoframe]
  · simp [normalCoframe]

/-- **The pair of the height and a complex coframe**: the coframe given by `c` times the height and
`ρ`, with the real part of the inverse of its complex-linear extension, in a sum with `G`. -/
def normalPair (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] (c : ℝ)
    (ρ : E →L[ℝ] (Fin 3 → ℂ)) :
    (ℝ × E →L[ℝ] (Fin 4 → ℂ) × G) × ((Fin 4 → ℂ) × G →L[ℝ] ℝ × E) :=
  enlargePair (ContinuousLinearMap.inl ℝ _ G) (ContinuousLinearMap.fst ℝ _ G)
    (complexPair mulI (normalCoframe c ρ))

/-- The coframe of the height and a smooth map is smooth. -/
theorem isSmoothCoframeAt_normalCoframe (c : ℝ) {ρ : M → E →L[ℝ] (Fin 3 → ℂ)} {q : ℝ × M}
    (hρ : IsSmoothCoframeAt I ρ q.2) :
    IsSmoothCoframeAt (𝓘(ℝ, ℝ).prod I) (fun q : ℝ × M => normalCoframe c (ρ q.2)) q := by
  have hf := (isSmoothCoframeAt_model (I := 𝓘(ℝ, ℝ)) (x := q.1)
    (contMDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ))).comp_mfderiv (I := 𝓘(ℝ, ℝ).prod I)
      (g := Prod.fst) (x := q) contMDiffAt_fst
  have hs := hρ.comp_mfderiv (I := 𝓘(ℝ, ℝ).prod I) (g := Prod.snd) (x := q) contMDiffAt_snd
  have h := hf.clm_comp ((normalCoframe c (0 : E →L[ℝ] (Fin 3 → ℂ))).comp
    (ContinuousLinearMap.inl ℝ ℝ E))
  have h' := hs.clm_comp ((normalCoframe 0 (ContinuousLinearMap.id ℝ (Fin 3 → ℂ))).comp
    (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℂ)))
  unfold IsSmoothCoframeAt at h h' ⊢
  refine (h.add h').congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [Pi.add_apply]
  erw [mfderiv_fst, mfderiv_snd]
  have key (u : ℝ × E) : normalCoframe c (ρ r.2) u = normalCoframe c (0 : E →L[ℝ] (Fin 3 → ℂ))
      (u.1, 0) + normalCoframe 0 (ContinuousLinearMap.id ℝ (Fin 3 → ℂ)) (0, ρ r.2 u.2) := by
    simp only [normalCoframe_apply]
    refine funext (Fin.cases ?_ fun i => ?_) <;> simp
  exact ContinuousLinearMap.ext fun v => key _

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The coframe of the height and a complex coframe is a complex coframe. -/
theorem isInvertible_complexExtension_normalCoframe {c : ℝ} (hc : c ≠ 0)
    {ρ : E →L[ℝ] (Fin 3 → ℂ)}
    (hρ : (complexExtension (Complex.I • ContinuousLinearMap.id ℝ (Fin 3 → ℂ)) ρ).IsInvertible) :
    (complexExtension mulI (normalCoframe c ρ)).IsInvertible := by
  obtain ⟨e, he⟩ := hρ
  have he' : ∀ v w, e (v, w) = ρ v + Complex.I • ρ w := fun v w => DFunLike.congr_fun he (v, w)
  have h : ∀ z : (ℝ × E) × (ℝ × E), complexExtension mulI (normalCoframe c ρ) z =
      Fin.cons (((c * z.1.1 : ℝ) : ℂ) + Complex.I * ((c * z.2.1 : ℝ) : ℂ)) (e (z.1.2, z.2.2)) :=
    fun z => by
      rw [he']
      show normalCoframe c ρ z.1 + Complex.I • normalCoframe c ρ z.2 = _
      simp only [normalCoframe_apply]
      exact funext (Fin.cases rfl fun i => rfl)
  let t : (Fin 4 → ℂ) →L[ℝ] E × E := (e.symm : (Fin 3 → ℂ) →L[ℝ] E × E).comp
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ)
  refine .of_inverse (g := ((c⁻¹ • Complex.reCLM.comp (ContinuousLinearMap.proj 0)).prod
    ((ContinuousLinearMap.fst ℝ E E).comp t)).prod ((c⁻¹ • Complex.imCLM.comp
      (ContinuousLinearMap.proj 0)).prod ((ContinuousLinearMap.snd ℝ E E).comp t)))
    (ContinuousLinearMap.ext fun w => ?_) (ContinuousLinearMap.ext fun z => ?_)
  · refine (h _).trans (funext (Fin.cases ?_ fun i => ?_))
    · refine Complex.ext ?_ ?_ <;> simp [hc]
    · simp [t]
  · have h1 : t (complexExtension mulI (normalCoframe c ρ) z) = (z.1.2, z.2.2) := by
      rw [h]
      exact e.symm_apply_apply _
    refine Prod.ext (Prod.ext ?_ (congrArg Prod.fst h1)) (Prod.ext ?_ (congrArg Prod.snd h1 :))
    · show c⁻¹ * (complexExtension mulI (normalCoframe c ρ) z 0).re = z.1.1
      rw [h]
      simp [hc]
    · show c⁻¹ * (complexExtension mulI (normalCoframe c ρ) z 0).im = z.2.1
      rw [h]
      simp [hc]

/-- **The pair of the height and a smooth complex coframe is smooth.** -/
theorem isDataAt_normalPair [CompleteSpace E] (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : ℝ} (hc : c ≠ 0) {ρ : M → E →L[ℝ] (Fin 3 → ℂ)} {q : ℝ × M}
    (hρ : IsSmoothCoframeAt I ρ q.2)
    (hi : ∀ᶠ x in 𝓝 q.2, (complexExtension
      (Complex.I • ContinuousLinearMap.id ℝ (Fin 3 → ℂ)) (ρ x)).IsInvertible) :
    IsDataAt (𝓘(ℝ, ℝ).prod I) (fun q : ℝ × M => normalPair G c (ρ q.2)) q :=
  ((isSmoothCoframeAt_normalCoframe c hρ).isDataAt_complexPair ((continuousAt_snd.eventually
    hi).mono fun _ hr => isInvertible_complexExtension_normalCoframe hc hr)).enlargePair
      fun _ => rfl

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The pull-back of the pair of the height along a map whose differential is known. -/
theorem pullsBack_normalPair (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] {c c' : ℝ}
    {ρ : N → E' →L[ℝ] (Fin 3 → ℂ)} {ρ' : E →L[ℝ] (Fin 3 → ℂ)} {f : ℝ × M → ℝ × N} {q : ℝ × M}
    (hf : (show ℝ × E →L[ℝ] ℝ × E' from
      mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) f q).IsInvertible)
    (h : (normalCoframe c (ρ (f q).2)).comp (show ℝ × E →L[ℝ] ℝ × E' from
      mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) f q) = normalCoframe c' ρ') :
    PullsBack (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) (fun q : ℝ × N => normalPair G c (ρ q.2)) f q
      (normalPair G c' ρ') := by
  have h1 := (pullsBack_complexPair (j := mulI) (Θ := fun q : ℝ × N => normalCoframe c (ρ q.2))
    hf).enlargePair (ContinuousLinearMap.inl ℝ _ G) (ContinuousLinearMap.fst ℝ _ G)
  rw [h] at h1
  exact h1

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The pair of the height is pulled back along a local diffeomorphism of the second factor. -/
theorem pullsBack_normalPair_prodMap (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] (c : ℝ)
    (ρ : N → E' →L[ℝ] (Fin 3 → ℂ)) {f : M → N} {q : ℝ × M} (hf : IsLocalDiffeomorphAt I J ∞ f q.2) :
    PullsBack (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) (fun q : ℝ × N => normalPair G c (ρ q.2))
      (Prod.map id f) q
      (normalPair G c ((ρ (f q.2)).comp (show E →L[ℝ] E' from mfderiv I J f q.2))) := by
  have h1 : (show ℝ × E →L[ℝ] ℝ × E' from
      mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) (Prod.map id f) q) =
      (ContinuousLinearMap.id ℝ ℝ).prodMap (show E →L[ℝ] E' from mfderiv I J f q.2) := by
    refine (mfderiv_prodMap (p := q) mdifferentiableAt_id
      (hf.mdifferentiableAt (by simp))).trans ?_
    rw [mfderiv_id]
    rfl
  obtain ⟨e, he⟩ := isInvertible_mfderiv hf
  refine pullsBack_normalPair G ?_ ?_
  · rw [h1, ← he]
    exact ⟨(ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e, rfl⟩
  · rw [h1]
    exact ContinuousLinearMap.ext fun v =>
      (normalCoframe_apply _ _ _).trans (normalCoframe_apply _ _ _).symm

omit [IsManifold I ∞ M] in
/-- The pair of the height is pulled back along the reflection of the line. -/
theorem pullsBack_normalPair_neg (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] (c : ℝ)
    (ρ : M → E →L[ℝ] (Fin 3 → ℂ)) (q : ℝ × M) :
    PullsBack (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (fun q : ℝ × M => normalPair G c (ρ q.2))
      (fun q : ℝ × M => (-q.1, q.2)) q (normalPair G (-c) (ρ q.2)) := by
  have h1 : (show ℝ × E →L[ℝ] ℝ × E from
      mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (fun q : ℝ × M => (-q.1, q.2)) q) =
      (-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ E) := by
    refine (mfderiv_prodMap (f := ⇑(-ContinuousLinearMap.id ℝ ℝ)) (g := (id : M → M)) (p := q)
      (-ContinuousLinearMap.id ℝ ℝ).mdifferentiableAt mdifferentiableAt_id).trans ?_
    rw [mfderiv_id, ContinuousLinearMap.mfderiv_eq]
    rfl
  refine pullsBack_normalPair G ?_ ?_
  · rw [h1]
    exact ⟨(ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ E), rfl⟩
  · rw [h1]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [normalCoframe_apply]

section Comp

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H'' Q]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {p : Q → (E'' →L[ℝ] (Fin 4 → ℂ) × G) × ((Fin 4 → ℂ) × G →L[ℝ] E'')} {g : ℝ × N → Q} {f : M → N}
  {q : ℝ × M} {c : ℝ} {ρ : E' →L[ℝ] (Fin 3 → ℂ)}

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- **A pair known on `ℝ × N`** is known on `ℝ × M` for a local diffeomorphism of `M` into `N`. -/
theorem PullsBack.normalPair_comp
    (h : PullsBack (𝓘(ℝ, ℝ).prod J) K p g (q.1, f q.2) (normalPair G c ρ))
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) K g (q.1, f q.2))
    (hf : IsLocalDiffeomorphAt I J ∞ f q.2) :
    PullsBack (𝓘(ℝ, ℝ).prod I) K p (fun r : ℝ × M => g (r.1, f r.2)) q
      (normalPair G c (ρ.comp (show E →L[ℝ] E' from mfderiv I J f q.2))) :=
  (pullsBack_normalPair_prodMap G c (fun _ => ρ) hf).comp h
    (mdifferentiableAt_id.prodMap (hf.mdifferentiableAt (by simp))) hg

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The same with the line reflected, which changes the sign of the height. -/
theorem PullsBack.normalPair_comp_neg
    (h : PullsBack (𝓘(ℝ, ℝ).prod J) K p g (-q.1, f q.2) (normalPair G c ρ))
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) K g (-q.1, f q.2))
    (hf : IsLocalDiffeomorphAt I J ∞ f q.2) :
    PullsBack (𝓘(ℝ, ℝ).prod I) K p (fun r : ℝ × M => g (-r.1, f r.2)) q
      (normalPair G (-c) (ρ.comp (show E →L[ℝ] E' from mfderiv I J f q.2))) :=
  (pullsBack_normalPair_neg G c (fun _ => ρ.comp (show E →L[ℝ] E' from mfderiv I J f q.2)) q).comp
    (PullsBack.normalPair_comp (q := (-q.1, q.2)) h hg hf)
    (mdifferentiableAt_fst.neg.prodMk mdifferentiableAt_snd)
    (hg.comp (-q.1, q.2) (mdifferentiableAt_id.prodMap (hf.mdifferentiableAt (by simp))))

end Comp

/-- The reflection of the first coordinate of `ℂ⁴`. -/
def negFirst : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
  ContinuousLinearMap.finCons (M := fun _ : Fin 4 => ℂ) (-ContinuousLinearMap.proj 0)
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ)

theorem negFirst_negFirst (w : Fin 4 → ℂ) : negFirst (negFirst w) = w :=
  funext (Fin.cases (neg_neg _) fun _ => rfl)

theorem negFirst_normalCoframe (c : ℝ) (ρ : E →L[ℝ] (Fin 3 → ℂ)) (v : ℝ × E) :
    negFirst (normalCoframe c ρ v) = normalCoframe (-c) ρ v := by
  simp only [normalCoframe_apply]
  exact funext (Fin.cases (by simp [negFirst]) fun _ => rfl)

/-- The pair of the height with the sign of the first coordinate changed. -/
theorem enlargePair_negFirst_normalPair {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : ℝ) (ρ : E →L[ℝ] (Fin 3 → ℂ)) :
    enlargePair (negFirst.prodMap (ContinuousLinearMap.id ℝ G))
      (negFirst.prodMap (ContinuousLinearMap.id ℝ G)) (normalPair G c ρ) = normalPair G (-c) ρ := by
  let e : (Fin 4 → ℂ) ≃L[ℝ] (Fin 4 → ℂ) :=
    ContinuousLinearEquiv.equivOfInverse negFirst negFirst negFirst_negFirst negFirst_negFirst
  have h : complexExtension mulI (normalCoframe (-c) ρ) =
      (e : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ)).comp (complexExtension mulI (normalCoframe c ρ)) := by
    refine ContinuousLinearMap.ext fun z => ?_
    show normalCoframe (-c) ρ z.1 + Complex.I • normalCoframe (-c) ρ z.2 =
      negFirst (normalCoframe c ρ z.1 + Complex.I • normalCoframe c ρ z.2)
    rw [← negFirst_normalCoframe, ← negFirst_normalCoframe, map_add]
    exact congrArg _ (funext (Fin.cases (mul_neg _ _) fun _ => rfl))
  refine Prod.ext (ContinuousLinearMap.ext fun v => Prod.ext (negFirst_normalCoframe c ρ v) rfl)
    (ContinuousLinearMap.ext fun w => ?_)
  show ((complexExtension mulI (normalCoframe c ρ)).inverse (negFirst w.1)).1 =
    ((complexExtension mulI (normalCoframe (-c) ρ)).inverse w.1).1
  rw [h, ContinuousLinearMap.inverse_equiv_comp]
  rfl

/-- Tangent data with the sign of the first coordinate changed. -/
def TangentData.reflect {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (D : TangentData I M ((Fin 4 → ℂ) × G)) : TangentData I M ((Fin 4 → ℂ) × G) :=
  D.enlarge (negFirst.prodMap (ContinuousLinearMap.id ℝ G))
    (negFirst.prodMap (ContinuousLinearMap.id ℝ G)) fun u => Prod.ext (negFirst_negFirst u.1) rfl

/-- The form does not change with the sign of the first coordinate. -/
theorem TangentData.form_reflect {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (D : TangentData I M ((Fin 4 → ℂ) × G)) : D.reflect.form = D.form :=
  D.form_enlarge _ _ _

omit [IsManifold I ∞ M] in
/-- **The sign of the height in data known as a pair** is changed by a change of the data. -/
theorem PullsBack.reflect {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : TangentData J N ((Fin 4 → ℂ) × G)} {f : ℝ × M → N} {q : ℝ × M} {c : ℝ}
    {ρ : E →L[ℝ] (Fin 3 → ℂ)} (h : PullsBack (𝓘(ℝ, ℝ).prod I) J D.toPair f q (normalPair G c ρ)) :
    PullsBack (𝓘(ℝ, ℝ).prod I) J D.reflect.toPair f q (normalPair G (-c) ρ) := by
  rw [← enlargePair_negFirst_normalPair]
  exact h.enlargePair _ _

end General

/-- The coordinate of the half line has the coordinate of the line as its differential. -/
private theorem hasMFDerivAt_halfLineCoord (p : EuclideanHalfSpace 1) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord p
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
  refine ⟨continuous_halfLineCoord.continuousAt, ?_⟩
  have key : ∀ u ∈ range (𝓡∂ 1),
      writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) p halfLineCoord u = u 0 := by
    rintro _ ⟨q, rfl⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      ModelWithCorners.toPartialEquiv_coe_symm, Function.comp_apply, ModelWithCorners.left_inv]
    rfl
  exact (EuclideanSpace.proj (0 : Fin 1) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin key)
      (key _ ⟨chartAt (EuclideanHalfSpace 1) p p, rfl⟩)

section P1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] {o : Orientation I P}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The map of a p₁-structure on the tangent space of a manifold of dimension three. -/
def P1Lift.coframe (α : P1Lift o 0) (x : P) : E →L[ℝ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((show (Fin 0 → ℝ) × E →ₗ[ℝ] (Fin 3 → ℂ) from α.toFun x) ∘ₗ LinearMap.inr ℝ _ _)

/-- The coframe of a smooth p₁-structure is smooth. -/
theorem P1Lift.isSmoothCoframeAt_coframe {α : P1Lift o 0}
    (hα : P1Lift.IsSmoothFamily fun _ : ℝ => α) (x : P) : IsSmoothCoframeAt I α.coframe x :=
  isSmoothCoframeAt_of_contMDiff (P1Lift.isSmoothFamily_const_iff.1 hα) x

/-- The coframe of a p₁-structure is complex. -/
theorem P1Lift.isInvertible_complexExtension_coframe (α : P1Lift o 0) (x : P) :
    (complexExtension (Complex.I • ContinuousLinearMap.id ℝ (Fin 3 → ℂ))
      (α.coframe x)).IsInvertible := by
  have hinj : Injective (complexExtension (Complex.I • ContinuousLinearMap.id ℝ (Fin 3 → ℂ))
      (α.coframe x)) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h1 := P1Lift.eq_zero_of_add_I_smul_eq_zero α
      (w := (0, (show TangentSpace I x from w.1))) (w' := (0, (show TangentSpace I x from w.2))) hw
    exact Prod.ext (congrArg Prod.snd h1.1 :) (congrArg Prod.snd h1.2 :)
  have hd : finrank ℝ (E × E) = finrank ℝ (Fin 3 → ℂ) := by
    have h3 : finrank ℝ E = 3 := (zero_add _).symm.trans α.add_finrank
    simp [finrank_prod, finrank_pi_fintype ℝ, Complex.finrank_real_complex, h3]
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (complexExtension (Complex.I •
    ContinuousLinearMap.id ℝ (Fin 3 → ℂ)) (α.coframe x)).toLinearMap hinj
      hd).toContinuousLinearEquiv, rfl⟩

/-- **The pair of the height and a smooth p₁-structure is smooth.** -/
theorem P1Lift.isDataAt_normalPair (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α : P1Lift o 0} (hα : P1Lift.IsSmoothFamily fun _ : ℝ => α) {c : ℝ} (hc : c ≠ 0)
    (q : ℝ × P) : IsDataAt (𝓘(ℝ, ℝ).prod I) (fun q : ℝ × P => normalPair G c (α.coframe q.2)) q :=
  have := FiniteDimensional.complete ℝ E
  Manifold.isDataAt_normalPair G hc (α.isSmoothCoframeAt_coframe hα q.2)
    (Eventually.of_forall α.isInvertible_complexExtension_coframe)

/-- The differential of the map which takes positive reals for heights. -/
theorem mfderiv_halfLineMk_prod {q : ℝ × P} (hq : 0 < q.1) (v : ℝ × E) :
    (show EuclideanSpace ℝ (Fin 1) × E from mfderiv (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I)
      (fun q : ℝ × P => (halfLineMk q.1, q.2)) q v).1 0 = v.1 ∧
    (show EuclideanSpace ℝ (Fin 1) × E from mfderiv (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I)
      (fun q : ℝ × P => (halfLineMk q.1, q.2)) q v).2 = v.2 := by
  have hmk : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I)
      (fun q : ℝ × P => (halfLineMk q.1, q.2)) q :=
    (BordismB.isLocalDiffeomorphAt_halfLineMk_prod (e := id)
      ((Diffeomorph.refl I P ∞).isLocalDiffeomorph q.2) hq).mdifferentiableAt (by simp)
  have h0 := hmk.hasMFDerivAt
  constructor
  · have h1 : (halfLineCoord ∘ Prod.fst) ∘ (fun q : ℝ × P => (halfLineMk q.1, q.2)) =ᶠ[𝓝 q]
        Prod.fst := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hq] with r hr
      exact halfLineCoord_mk_of_nonneg (le_of_lt hr)
    have h2 := hasMFDerivAt_unique ((((hasMFDerivAt_halfLineCoord (halfLineMk q.1)).comp
      (I' := 𝓡∂ 1) (halfLineMk q.1, q.2) (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := I) _)).comp q h0))
      ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) q).congr_of_eventuallyEq h1)
    exact DFunLike.congr_fun h2 v
  · have h2 := hasMFDerivAt_unique ((hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := I) _).comp q h0)
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) q)
    exact DFunLike.congr_fun h2 v

/-- **Adapted data are known in the collar**: they are pulled back there to the pair of minus the
height and the p₁-structure. -/
theorem TangentData.IsAdapted.pullsBack_collar {W : BordismB.Bounding I P o}
    {D : TangentData ((𝓡∂ 1).prod I) W.carrier ((Fin 4 → ℂ) × G)} {α : P1Lift o 0}
    {hα : P1Lift.IsSmoothFamily fun _ : ℝ => α} {R : ℝ} (hD : D.IsAdapted hα R) {q : ℝ × P}
    (hq : 0 < q.1) (hqR : q.1 < R) :
    PullsBack (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) D.toPair
      (fun q : ℝ × P => W.collar (halfLineMk q.1, q.2)) q (normalPair G (-1) (α.coframe q.2)) := by
  have := FiniteDimensional.complete ℝ E
  have hmk : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) ∞
      (fun q : ℝ × P => (halfLineMk q.1, q.2)) q :=
    BordismB.isLocalDiffeomorphAt_halfLineMk_prod (e := id)
      ((Diffeomorph.refl I P ∞).isLocalDiffeomorph q.2) hq
  have h1 := D.pullsBack_comap W.isLocalDiffeomorph_collar (halfLineMk q.1, q.2)
  have h2 : (D.comap W.isLocalDiffeomorph_collar).toPair (halfLineMk q.1, q.2) =
      ((collarData hα).inSum G).toPair (halfLineMk q.1, q.2) := by
    obtain ⟨h3, h4⟩ := hD (halfLineMk q.1, q.2) (by
      rw [← halfLineCoord_mk_of_nonneg hq.le] at hqR
      exact hqR)
    exact Prod.ext h3 h4
  rw [h2] at h1
  refine PullsBack.comp ?_ h1 (hmk.mdifferentiableAt (by simp))
    ((W.isLocalDiffeomorph_collar _).mdifferentiableAt (by simp))
  have h5 := (pullsBack_complexPair (j := mulI)
    (Θ := fun p : EuclideanHalfSpace 1 × P => collarP1 (I := I) (fun _ => α) p)
    (isInvertible_mfderiv hmk)).enlargePair (ContinuousLinearMap.inl ℝ _ G)
      (ContinuousLinearMap.fst ℝ _ G)
  have h6 : (collarP1 (I := I) (fun _ => α) (halfLineMk q.1, q.2)).comp
      (show ℝ × E →L[ℝ] CollarModel E from mfderiv (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I)
        (fun q : ℝ × P => (halfLineMk q.1, q.2)) q) =
      normalCoframe (-1) (α.coframe q.2) := by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨h7, h8⟩ := mfderiv_halfLineMk_prod (I := I) hq v
    refine (collarP1_apply (fun _ => α) (halfLineMk q.1, q.2) _).trans
      (Eq.trans ?_ (normalCoframe_apply _ _ _).symm)
    refine congrArg₂ (fun (a : ℂ) (b : Fin 3 → ℂ) => (Fin.cons a b : Fin 4 → ℂ)) ?_ ?_
    · refine (congrArg (fun r : ℝ => -(r : ℂ)) h7).trans ?_
      simp
    · exact congrArg (α.coframe q.2) h8
  rw [h6] at h5
  exact h5

end P1

end Manifold

end
