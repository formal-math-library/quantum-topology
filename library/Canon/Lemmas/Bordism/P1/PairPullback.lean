/-
Local tangent data as pairs of linear maps, and their pull-backs.
-/
import Canon.Lemmas.Manifold.Pontryagin.DataTransfer

/-!
# Pairs of linear maps pulled back from another manifold

Tangent data assign to a point the pair of an injection of the tangent space into a fixed space and
of a left inverse.  Such pairs, defined on an open part of a manifold only, are pulled back along
immersions of codimension zero, which need not be local diffeomorphisms at boundary points, and are
glued from local pieces.

## Main definitions

* `Manifold.IsDataAt`: a family of pairs is smooth at a point, with a left inverse there.
* `Manifold.PullsBack`: a pair is pulled back from a family of pairs.

## Main results

* `Manifold.PullsBack.comp`, `PullsBack.of_comp`: composites.
* `Manifold.exists_isDataAt_of_local`: families of pairs from local ones.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H'' Q] [IsManifold K ∞ Q]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A family of pairs of linear maps between the tangent spaces and `F` is smooth at a point, and
the second map is there a left inverse of the first. -/
structure IsDataAt (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (p : M → (E →L[ℝ] F) × (F →L[ℝ] E)) (x : M) : Prop where
  coframe : IsSmoothCoframeAt I (fun y => (p y).1) x
  frame : IsSmoothFrameAt I (fun y => (p y).2) x
  left_inv : ∀ v, (p x).2 ((p x).1 v) = v

/-- The pair `q` at `x` is pulled back along `f` from the family `p` of pairs. -/
def PullsBack (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (p : N → (E' →L[ℝ] F) × (F →L[ℝ] E')) (f : M → N) (x : M)
    (q : (E →L[ℝ] F) × (F →L[ℝ] E)) : Prop :=
  (p (f x)).1.comp (show E →L[ℝ] E' from mfderiv I J f x) = q.1 ∧
    (show E →L[ℝ] E' from mfderiv I J f x).comp q.2 = (p (f x)).2

/-- The family of pairs of tangent data. -/
def TangentData.toPair (D : TangentData I M F) (x : M) : (E →L[ℝ] F) × (F →L[ℝ] E) :=
  (D.incl x, D.proj x)

omit [IsManifold I ∞ M] in
/-- Being pulled back depends on the value of the family at the image alone. -/
theorem PullsBack.congr_value {p p' : N → (E' →L[ℝ] F) × (F →L[ℝ] E')} {f : M → N} {x : M}
    {q : (E →L[ℝ] F) × (F →L[ℝ] E)} (h : PullsBack I J p f x q) (hp : p (f x) = p' (f x)) :
    PullsBack I J p' f x q := by
  unfold PullsBack at h ⊢
  rwa [← hp]

/-- Smoothness of a family of pairs is local. -/
theorem IsDataAt.congr {p p' : M → (E →L[ℝ] F) × (F →L[ℝ] E)} {x : M} (h : IsDataAt I p x)
    (hp : p =ᶠ[𝓝 x] p') : IsDataAt I p' x :=
  ⟨h.coframe.congr_of_eventuallyEq (hp.mono fun y hy => by simp only [hy]),
    h.frame.congr_of_eventuallyEq (hp.mono fun y hy => by simp only [hy]),
    hp.self_of_nhds ▸ h.left_inv⟩

theorem TangentData.isDataAt_toPair (D : TangentData I M F) (x : M) : IsDataAt I D.toPair x :=
  ⟨D.smooth_incl x, D.smooth_proj x, D.proj_incl x⟩

/-- A family of pairs which is everywhere smooth with left inverses is that of tangent data. -/
def TangentData.ofPair {p : M → (E →L[ℝ] F) × (F →L[ℝ] E)} (hp : ∀ x, IsDataAt I p x) :
    TangentData I M F where
  incl x := (p x).1
  proj x := (p x).2
  proj_incl x := (hp x).left_inv
  smooth_incl x := (hp x).coframe
  smooth_proj x := (hp x).frame

section Algebra

variable {p : N → (E' →L[ℝ] F) × (F →L[ℝ] E')} {f g : M → N} {x : M}
  {q q' : (E →L[ℝ] F) × (F →L[ℝ] E)}

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The pull-back depends on the germ of the map. -/
theorem PullsBack.congr (h : PullsBack I J p f x q) (hfg : f =ᶠ[𝓝 x] g) :
    PullsBack I J p g x q := by
  have h0 : f x = g x := hfg.self_of_nhds
  have h1 : (show E →L[ℝ] E' from mfderiv I J f x) = (show E →L[ℝ] E' from mfderiv I J g x) :=
    hfg.mfderiv_eq
  unfold PullsBack at h ⊢
  rwa [← h0, ← h1]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- Pulled back pairs are unique. -/
theorem PullsBack.unique (h : PullsBack I J p f x q) (h' : PullsBack I J p f x q')
    (hi : Injective (show E →L[ℝ] E' from mfderiv I J f x)) : q = q' := by
  refine Prod.ext (h.1.symm.trans h'.1) (ContinuousLinearMap.ext fun w => hi ?_)
  exact DFunLike.congr_fun (h.2.trans h'.2.symm) w

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- A pair is determined by its pull-back along a submersion. -/
theorem PullsBack.eq_of_surjective {p' : N → (E' →L[ℝ] F) × (F →L[ℝ] E')}
    (h : PullsBack I J p f x q) (h' : PullsBack I J p' f x q)
    (hs : Surjective (show E →L[ℝ] E' from mfderiv I J f x)) : p (f x) = p' (f x) := by
  refine Prod.ext (ContinuousLinearMap.ext fun v => ?_) (h.2.symm.trans h'.2)
  obtain ⟨u, rfl⟩ := hs v
  exact DFunLike.congr_fun (h.1.trans h'.1.symm) u

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- Left inverses pull back. -/
theorem PullsBack.left_inv (h : PullsBack I J p f x q)
    (hi : Injective (show E →L[ℝ] E' from mfderiv I J f x))
    (hp : ∀ v, (p (f x)).2 ((p (f x)).1 v) = v) (v : E) : q.2 (q.1 v) = v := by
  refine hi ?_
  rw [← h.1]
  exact (DFunLike.congr_fun h.2 _).trans (hp _)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [IsManifold K ∞ Q] in
/-- Pull-back along a composite. -/
theorem PullsBack.comp {r : Q → (E'' →L[ℝ] F) × (F →L[ℝ] E'')} {k : N → Q}
    (h : PullsBack I J p f x q) (h' : PullsBack J K r k (f x) (p (f x)))
    (hf : MDifferentiableAt I J f x) (hk : MDifferentiableAt J K k (f x)) :
    PullsBack I K r (k ∘ f) x q := by
  have hc : (show E →L[ℝ] E'' from mfderiv I K (k ∘ f) x) =
      (show E' →L[ℝ] E'' from mfderiv J K k (f x)).comp (show E →L[ℝ] E' from mfderiv I J f x) :=
    mfderiv_comp x hk hf
  constructor
  · rw [hc, ← h.1, ← h'.1]
    rfl
  · rw [hc, ContinuousLinearMap.comp_assoc, h.2, h'.2]
    rfl

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [IsManifold K ∞ Q] in
/-- The pull-back to an intermediate manifold. -/
theorem PullsBack.of_comp {r : Q → (E'' →L[ℝ] F) × (F →L[ℝ] E'')} {k : N → Q}
    (h : PullsBack I K r (k ∘ f) x q) (h' : PullsBack J K r k (f x) (p (f x)))
    (hf : MDifferentiableAt I J f x) (hk : MDifferentiableAt J K k (f x))
    (hi : Injective (show E' →L[ℝ] E'' from mfderiv J K k (f x))) :
    PullsBack I J p f x q := by
  have hc : (show E →L[ℝ] E'' from mfderiv I K (k ∘ f) x) =
      (show E' →L[ℝ] E'' from mfderiv J K k (f x)).comp (show E →L[ℝ] E' from mfderiv I J f x) :=
    mfderiv_comp x hk hf
  constructor
  · rw [← h.1, hc, ← h'.1]
    rfl
  · refine ContinuousLinearMap.ext fun w => hi ?_
    have h2 := h.2
    rw [hc, ContinuousLinearMap.comp_assoc] at h2
    exact (DFunLike.congr_fun h2 w).trans (DFunLike.congr_fun h'.2 w).symm

end Algebra

section Data

variable {x : M} {q : (E →L[ℝ] F) × (F →L[ℝ] E)}

omit [IsManifold I ∞ M] in
/-- The pull-back along the identity. -/
theorem pullsBack_id_iff {p : M → (E →L[ℝ] F) × (F →L[ℝ] E)} :
    PullsBack I I p id x q ↔ q = p x := by
  have h : (show E →L[ℝ] E from mfderiv I I (id : M → M) x) = ContinuousLinearMap.id ℝ E :=
    mfderiv_id
  unfold PullsBack
  rw [h]
  exact ⟨fun hq => Prod.ext hq.1.symm hq.2, fun hq => ⟨congrArg Prod.fst hq.symm,
    congrArg Prod.snd hq⟩⟩

/-- The pull-back of tangent data along a local diffeomorphism is a pull-back of pairs. -/
theorem TangentData.pullsBack_comap [CompleteSpace E] (D : TangentData J N F) {h : M → N}
    (hh : IsLocalDiffeomorph I J ∞ h) (x : M) :
    PullsBack I J D.toPair h x ((D.comap hh).toPair x) :=
  ⟨rfl, ContinuousLinearMap.ext fun _ => (isInvertible_mfderiv (hh x)).self_apply_inverse _⟩

end Data

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- Pairs pull back along maps with invertible differentials. -/
theorem exists_pullsBack_of_isInvertible (p : N → (E' →L[ℝ] F) × (F →L[ℝ] E')) {f : M → N} {x : M}
    (h : (show E →L[ℝ] E' from mfderiv I J f x).IsInvertible) :
    ∃ q : (E →L[ℝ] F) × (F →L[ℝ] E), PullsBack I J p f x q :=
  ⟨((p (f x)).1.comp (show E →L[ℝ] E' from mfderiv I J f x),
    (show E →L[ℝ] E' from mfderiv I J f x).inverse.comp (p (f x)).2), rfl,
    ContinuousLinearMap.ext fun _ => h.self_apply_inverse _⟩

section Smooth

variable {p : N → (E' →L[ℝ] F) × (F →L[ℝ] E')} {f : M → N} {x : M}

/-- The pull-back of a smooth family of pairs along a smooth map with invertible differentials. -/
theorem IsDataAt.exists_pullsBack [CompleteSpace E] (hp : IsDataAt J p (f x))
    (hf : ContMDiffAt I J ∞ f x)
    (hi : ∀ᶠ y in 𝓝 x, (show E →L[ℝ] E' from mfderiv I J f y).IsInvertible) :
    ∃ q : M → (E →L[ℝ] F) × (F →L[ℝ] E), IsDataAt I q x ∧
      ∀ᶠ y in 𝓝 x, PullsBack I J p f y (q y) := by
  refine ⟨fun y => ((p (f y)).1.comp (show E →L[ℝ] E' from mfderiv I J f y),
    (show E →L[ℝ] E' from mfderiv I J f y).inverse.comp (p (f y)).2),
    ⟨hp.coframe.comp_mfderiv hf, hp.frame.mfderiv_inverse_comp hf hi, fun v => ?_⟩, ?_⟩
  · show (show E →L[ℝ] E' from mfderiv I J f x).inverse ((p (f x)).2 ((p (f x)).1 _)) = v
    rw [hp.left_inv]
    exact hi.self_of_nhds.inverse_apply_self v
  · filter_upwards [hi] with y hy
    exact ⟨rfl, ContinuousLinearMap.ext fun w => hy.self_apply_inverse _⟩

/-- **Families of pairs from local ones**, on an open set, when their values are determined by a
relation. -/
theorem exists_isDataAt_of_local {R : M → (E →L[ℝ] F) × (F →L[ℝ] E) → Prop} {S : Set M}
    (hS : IsOpen S) (hR : ∀ x ∈ S, ∀ q q', R x q → R x q' → q = q')
    (h : ∀ x ∈ S, ∃ q : M → (E →L[ℝ] F) × (F →L[ℝ] E), IsDataAt I q x ∧
      ∀ᶠ y in 𝓝 x, R y (q y)) :
    ∃ p : M → (E →L[ℝ] F) × (F →L[ℝ] E), ∀ x ∈ S, IsDataAt I p x ∧ R x (p x) := by
  classical
  choose! q hq hqR using h
  refine ⟨fun x => q x x, fun x hx => ?_⟩
  have he : q x =ᶠ[𝓝 x] fun y => q y y := by
    filter_upwards [hqR x hx, hS.mem_nhds hx] with y hy hyS
    exact hR y hyS _ _ hy (hqR y hyS).self_of_nhds
  exact ⟨⟨(hq x hx).coframe.congr_of_eventuallyEq (he.mono fun y hy => by simp only [← hy]),
    (hq x hx).frame.congr_of_eventuallyEq (he.mono fun y hy => by simp only [← hy]),
    (hq x hx).left_inv⟩, (hqR x hx).self_of_nhds⟩

/-- **Families of pairs go along embeddings of open sets.** -/
theorem exists_isDataAt_push [CompleteSpace E'] {h : M → N} {O : Set M} (hO : IsOpen O)
    (hh : ∀ x ∈ O, IsLocalDiffeomorphAt I J ∞ h x) (hinj : InjOn h O)
    {q : M → (E →L[ℝ] F) × (F →L[ℝ] E)} (hq : ∀ x ∈ O, IsDataAt I q x) :
    IsOpen (h '' O) ∧ ∃ p : N → (E' →L[ℝ] F) × (F →L[ℝ] E'),
      ∀ x ∈ O, IsDataAt J p (h x) ∧ PullsBack I J p h x (q x) := by
  have hopen : IsOpen (h '' O) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := hh x hx
    have he : map h (𝓝 x) = 𝓝 (h x) := by
      rw [map_congr (eventuallyEq_of_mem (Φ.open_source.mem_nhds hxΦ) hΦ), hΦ hxΦ]
      exact Φ.toOpenPartialHomeomorph.map_nhds_eq hxΦ
    exact he ▸ image_mem_map (hO.mem_nhds hx))
  obtain ⟨p, hp⟩ := exists_isDataAt_of_local (I := J) (M := N) (F := F)
    (R := fun y r => ∀ x ∈ O, h x = y → PullsBack I J (fun _ => r) h x (q x)) hopen (by
      rintro _ ⟨x, hx, rfl⟩ r r' hr hr'
      exact (hr x hx rfl).eq_of_surjective (hr' x hx rfl)
        (isInvertible_mfderiv (hh x hx)).surjective)
    (by
      rintro _ ⟨x, hx, rfl⟩
      set g := (hh x hx).localInverse
      have hgx : g (h x) = x := (hh x hx).localInverse_eventuallyEq_left.self_of_nhds
      obtain ⟨r, hr, hrg⟩ := (show IsDataAt I q (g (h x)) from hgx.symm ▸ hq x hx).exists_pullsBack
        (hh x hx).localInverse_contMDiffAt (by
          filter_upwards [g.open_source.mem_nhds (hh x hx).localInverse_mem_source] with y hy
          exact isInvertible_mfderiv (g.isLocalDiffeomorphAt _ _ _ hy))
      refine ⟨r, hr, ?_⟩
      have hgO : ∀ᶠ y in 𝓝 (h x), g y ∈ O ∧ h (g y) = y := by
        refine ((hh x hx).localInverse_contMDiffAt.continuousAt.eventually
          (hO.mem_nhds (hgx.symm ▸ hx))).and ?_
        exact (hh x hx).localInverse_eventuallyEq_right
      filter_upwards [hrg, hgO, g.open_source.mem_nhds (hh x hx).localInverse_mem_source]
        with y hy hyO hys z hz hzy
      obtain rfl : z = g y := hinj hz hyO.1 (hzy.trans hyO.2.symm)
      have hid : g ∘ h =ᶠ[𝓝 (g y)] id := eventuallyEq_of_mem
        (g.open_target.mem_nhds (g.map_source hys)) (hh x hx).localInverse_eqOn_left
      have hg' : IsLocalDiffeomorphAt J I ∞ g (h (g y)) := hyO.2.symm ▸
        g.isLocalDiffeomorphAt _ _ _ hys
      exact ((pullsBack_id_iff.2 rfl).congr hid.symm).of_comp (by rw [hyO.2]; exact hy)
        ((hh _ hz).mdifferentiableAt (by simp)) (hg'.mdifferentiableAt (by simp))
        (isInvertible_mfderiv hg').injective)
  exact ⟨hopen, p, fun x hx => ⟨(hp _ ⟨x, hx, rfl⟩).1, (hp _ ⟨x, hx, rfl⟩).2 x hx rfl⟩⟩

end Smooth

end Manifold

end
