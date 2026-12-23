/-
Discs tubed into parallels of their algebraic duals until their counts vanish on every sheet.
-/
import Canon.Lemmas.DiscEmbedding.Dual.TubingSheets
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.CrossingCharts
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEndSheets.FreshSheets
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.TubedDisc
import Canon.Lemmas.Geometry.GX.Developing

/-!
# Tubing discs into their algebraic duals

Discs and spheres lifted to a quotient covering by `G` have the sheet numbers of dual families.  A
double point of two discs on the sheet `X` is traded for the points of a fresh parallel of the dual
of one of them: the other disc is tubed into the parallel along an arc, and its lift into the
translate by `X` of the lifted parallel.  The count of the two discs on the sheet `X` drops by the
sign of the double point, all other counts stay.  Repeated, all counts of the discs vanish on all
sheets.  The trivial covering gives the statement for the intersection numbers of `M`.

## Main results

* `DiscEmbedding.exists_tubingStep_of_sheets`: one double point.
* `DiscEmbedding.exists_zeroDiscCounts_of_sheets`: all of them.
* `DiscEmbedding.exists_zeroDiscCounts`: all of them, without a covering.
-/

open Set Function Filter Metric Module Manifold
open Manifold.Orientation (euclidean)
open OpenPartialHomeomorph (univUnitBall)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {o : Manifold.Orientation (𝓡∂ 4) M} {f : ι → Plane → M}
  {F : ι → Plane × Plane → M} {g : ι → TwoSphere → M} {T : ι → TwoSphere × Plane → M}
  {E : Type*} [TopologicalSpace E] {p : E → M} {G : Type*} [Group G] [MulAction G E]
  {fl : ι → Plane → E} {gl : ι → TwoSphere → E}

open scoped Classical in
omit [TopologicalSpace E] in
/-- If the count of two surfaces on a sheet is not zero, some pair on the sheet has its sign. -/
private theorem exists_sign_eq {A B : Type} [TopologicalSpace A] [ChartedSpace Plane A]
    [IsManifold (𝓡 2) 1 A] [TopologicalSpace B] [ChartedSpace Plane B] [IsManifold (𝓡 2) 1 B]
    {oA : Manifold.Orientation (𝓡 2) A} {oB : Manifold.Orientation (𝓡 2) B} {φ : A → M}
    {ψ : B → M} {φl : A → E} {ψl : B → E} {x : G}
    (h : sheetNumber oA oB o φ ψ φl ψl x ≠ 0) :
    ∃ a b, φl a = x • ψl b ∧
      intersectionSign oA oB o φ ψ a b = (sheetNumber oA oB o φ ψ φl ψl x).sign := by
  by_contra! hno
  have hm := fun q : A × B => intersectionSign_mem oA oB o φ ψ q.1 q.2
  rcases lt_or_gt_of_ne h with hN | hN
  · have h0 : 0 ≤ sheetNumber oA oB o φ ψ φl ψl x := finsum_nonneg fun q => by
      split_ifs with hq
      · have := hno q.1 q.2 hq
        rw [Int.sign_eq_neg_one_of_neg hN] at this
        rcases hm q with e | e | e <;> simp_all
      · rfl
    omega
  · have h0 : 0 ≤ ∑ᶠ q : A × B,
        -(if φl q.1 = x • ψl q.2 then intersectionSign oA oB o φ ψ q.1 q.2 else 0) :=
      finsum_nonneg fun q => by
        split_ifs with hq
        · have := hno q.1 q.2 hq
          rw [Int.sign_eq_one_of_pos hN] at this
          rcases hm q with e | e | e <;> simp_all
        · simp
    rw [finsum_neg_distrib] at h0
    change 0 ≤ -sheetNumber oA oB o φ ψ φl ψl x at h0
    omega

open scoped Classical in
omit [TopologicalSpace E] in
/-- On a sheet which is its own inverse a surface has an even count with itself. -/
private theorem two_dvd_sheetNumber {φ : Plane → M} {φl : Plane → E} {x : G} (hx : x⁻¹ = x) :
    2 ∣ sheetNumber (euclidean 2) (euclidean 2) o φ φ φl φl x := by
  set S : Plane × Plane → ℤ := fun q => if φl q.1 = x • φl q.2 then
    intersectionSign (euclidean 2) (euclidean 2) o φ φ q.1 q.2 else 0 with hS
  rw [show sheetNumber (euclidean 2) (euclidean 2) o φ φ φl φl x = ∑ᶠ q, S q from rfl]
  by_cases hfin : S.HasFiniteSupport
  swap
  · rw [finsum_of_not_hasFiniteSupport hfin]
    exact dvd_zero 2
  rw [finsum_eq_sum S hfin]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  rw [Int.cast_sum]
  have hswap : ∀ q, S q.swap = S q := fun q => by
    simp only [hS, Prod.fst_swap, Prod.snd_swap]
    refine if_congr ?_ (intersectionSign_symm_of_finrank_eq_two finrank_euclideanSpace_fin _ o φ
      q.1 q.2) rfl
    rw [eq_comm, ← eq_inv_smul_iff, hx]
  refine Finset.sum_involution (fun q _ => q.swap) (fun q _ => ?_) (fun q _ h he => h ?_)
    (fun q hq => ?_) (fun q _ => Prod.swap_swap q)
  · rw [hswap, CharTwo.add_self_eq_zero]
  · simp [hS, (congrArg Prod.fst he).symm, intersectionSign_diag]
  · exact (Set.Finite.mem_toFinset _).2 (show S q.swap ≠ 0 from
      (hswap q).symm ▸ (Set.Finite.mem_toFinset _).1 hq)

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- A sign through a chart of a sheet is not lost. -/
private theorem bijective_sumDeriv_arc {B : Type} [TopologicalSpace B] [ChartedSpace Plane B]
    {φ : Plane → M} {ψ : B → M} {σ : ℂ → Plane} {t : ℂ} {b : B}
    (hσ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ σ t)
    (hφ : MDifferentiableAt (𝓡 2) (𝓡∂ 4) φ (σ t))
    (hb : Bijective (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) φ ψ (σ t) b)) :
    Bijective (sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) (𝓡∂ 4) (φ ∘ σ) ψ t b) := by
  have he : ⇑(sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) (𝓡∂ 4) (φ ∘ σ) ψ t b) =
      sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) φ ψ (σ t) b ∘
        Prod.map (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) σ t) id := funext fun p => by
    simp only [sumDeriv, mfderiv_comp t hφ (hσ.contMDiffAt.mdifferentiableAt (by simp))]
    rfl
  rw [he]
  exact hb.comp (((hσ.mfderivToContinuousLinearEquiv (by simp)).bijective).prodMap bijective_id)

/-- A closed disc has finitely many points in coincidences with the family or a fresh sphere. -/
private theorem finite_special_disc [T2Space M] [Finite ι] (h : IsTubeFamily f F g T)
    (hf : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1)) (hc : HasSimpleCrossings f g)
    {k : TwoSphere → M} {c : ι} (hk : IsFreshSphere o f g k c) (d : ι) :
    {z : Plane | z ∈ closedBall 0 1 ∧
      ((∃ e, ∃ w ∈ closedBall (0 : Plane) 1, (d, z) ≠ (e, w) ∧ f d z = f e w) ∨
        (∃ b y, f d z = g b y) ∨ ∃ y, f d z = k y)}.Finite := by
  have hrim : InjOn (fun z : ι × Plane => f z.1 z.2) {z | z.2 ∈ Metric.sphere 0 1} :=
    fun z hz w hw he => Prod.ext_iff.2 (h.rim z.1 z.2 hz w.1 w.2 hw he)
  have hinj : ∀ s : Set Plane, InjOn (fun z : Plane => (d, z)) s := fun _ _ _ _ _ he =>
    congrArg Prod.snd he
  refine (((((finite_doublePairs_disc h.disc hrim hf).image Prod.fst).preimage (hinj _)).union
    (((hc.finite.image Prod.fst)).preimage (hinj _))).union
    ((hk.disc_finite d).image Prod.fst)).subset ?_
  rintro z ⟨hz, ⟨e, w, hw, hne, he⟩ | ⟨b, y, he⟩ | ⟨y, he⟩⟩
  · exact Or.inl (Or.inl ⟨((d, z), (e, w)), ⟨hz, hw, hne, he⟩, rfl⟩)
  · exact Or.inl (Or.inr ⟨((d, z), (b, y)), ⟨hz, he⟩, rfl⟩)
  · exact Or.inr ⟨(z, y), ⟨hz, he⟩, rfl⟩

/-- A fresh sphere has finitely many points in coincidences with the family or itself. -/
private theorem finite_special_sphere [Finite ι] {k : TwoSphere → M}
    {c : ι} (hk : IsFreshSphere o f g k c) :
    {y : TwoSphere | (∃ d, ∃ w ∈ closedBall (0 : Plane) 1, f d w = k y) ∨
      (∃ b z, g b z = k y) ∨ ∃ y', y' ≠ y ∧ k y' = k y}.Finite := by
  refine ((finite_iUnion fun d => (hk.disc_finite d).image Prod.snd).union
    ((finite_iUnion fun b => (hk.sphere_finite b).image Prod.snd).union
      (hk.double_finite.image Prod.snd))).subset ?_
  rintro y (⟨d, w, hw, he⟩ | ⟨b, z, he⟩ | ⟨y', hne, he⟩)
  · exact Or.inl (mem_iUnion.2 ⟨d, (w, y), ⟨hw, he⟩, rfl⟩)
  · exact Or.inr (Or.inl (mem_iUnion.2 ⟨b, (z, y), he, rfl⟩))
  · exact Or.inr (Or.inr ⟨(y', y), ⟨hne, he⟩, rfl⟩)

/-- A small compact neighbourhood of a point holds no other point of a finite set. -/
private theorem exists_small_nhds {X : Type*} [TopologicalSpace X] [T1Space X]
    [LocallyCompactSpace X] {P : Set X} (hP : P.Finite) {x : X} {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ D ∈ 𝓝 x, IsCompact D ∧ D ⊆ V ∧ ∀ z ∈ D, z ∈ P → z = x := by
  obtain ⟨D, hD, hsub, hc⟩ := local_compact_nhds (inter_mem hV
    ((hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (x := x) (s := (P \ {x})ᶜ)
      fun hh => hh.2 rfl))
  exact ⟨D, hD, hc, fun z hz => (hsub hz).1, fun z hz hzP =>
    by_contra fun hne => (hsub hz).2 ⟨hzP, hne⟩⟩

/-- The projection of a thickening in the covering is a thickening. -/
private theorem isNormalThickening_comp [ChartedSpace (EuclideanHalfSpace 4) E]
    [IsManifold (𝓡∂ 4) ∞ E] (hd : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ p) {φ : Plane → M}
    {φl : Plane → E} {Φl : Plane × Plane → E} (h : Manifold.IsNormalThickening φl Φl)
    (he : ∀ z ∈ closedBall (0 : Plane) 1, p (φl z) = φ z) :
    Manifold.IsNormalThickening φ (p ∘ Φl) := by
  have hu : UniqueMDiffOn ((𝓡 2).prod (𝓡 2))
      (closedBall (0 : Plane) 1 ×ˢ (univ : Set Plane)) :=
    (uniqueDiffOn_convex (convex_closedBall (0 : Plane) 1)
      ⟨0, by simp [interior_closedBall _ one_ne_zero]⟩).uniqueMDiffOn.prod uniqueMDiffOn_univ
  refine ⟨hd.contMDiff.comp_contMDiffOn h.contMDiffOn, fun z hz v => ?_,
    fun z hz => (congrArg p (h.apply_zero z hz)).trans (he z hz), fun z hz v => ?_⟩
  · have hq : (z, v) ∈ closedBall (0 : Plane) 1 ×ˢ (univ : Set Plane) := ⟨hz, mem_univ v⟩
    exact (bijective_mfderivWithin_lift_iff (r := p ∘ Φl) (q := Φl) hd
      ((h.contMDiffOn _ hq).mdifferentiableWithinAt (by simp)) (fun _ _ => rfl) hq (hu _ hq)).2
      (h.bijective_mfderivWithin z hz v)
  · rw [comp_apply, ← mem_boundary_lift_iff hd]
    exact h.mem_boundary_iff z hz v

/-- Two lifts meet with bijective sum of differentials where the maps do. -/
private theorem bijective_sumDeriv_lift [ChartedSpace (EuclideanHalfSpace 4) E]
    [IsManifold (𝓡∂ 4) ∞ E] (hd : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ p) {B : Type}
    [TopologicalSpace B] [ChartedSpace Plane B] [IsManifold (𝓡 2) 1 B] {φ : ℂ → M}
    {ψ : B → M} {φl : ℂ → E} {ψl : B → E} {t : ℂ} {b : B}
    (hφl : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 4) φl t) (hψl : MDifferentiableAt (𝓡 2) (𝓡∂ 4) ψl b)
    (hφ : p ∘ φl =ᶠ[𝓝 t] φ) (hψ : p ∘ ψl =ᶠ[𝓝 b] ψ) (he : φl t = ψl b)
    (hbij : Bijective (sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) (𝓡∂ 4) φ ψ t b)) :
    Bijective (sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) (𝓡∂ 4) φl ψl t b) := by
  have hs := (surjective_sumDeriv_lift_iff (IA := 𝓘(ℝ, ℂ)) (IB := 𝓡 2)
    (hd.contMDiff.of_le (by simp)) (IsLocalDiffeomorph.bijective_mfderiv hd) he hφl hψl).1 (by
      unfold sumDeriv
      rw [hφ.mfderiv_eq, hψ.mfderiv_eq]
      exact hbij.2)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hs, hs⟩

open scoped Classical in
/-- **One double point traded.**  The disc `a` is tubed into a parallel of the dual of `c`; on the
sheet `X` of their double point the count of `a` and `c` drops by its sign, and on every sheet the
other counts stay. -/
theorem exists_tubingStep_of_sheets [T2Space M] [Finite ι]
    (o : Manifold.Orientation (𝓡∂ 4) M) (hp : IsQuotientCoveringMap p G)
    (h : IsTubeFamily f F g T) (hf : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1))
    (hg : IsGenericFamilyOn (𝓡 2) g univ) (hc : HasSimpleCrossings f g)
    (hfl : ∀ d, ContinuousOn (fl d) (closedBall 0 1))
    (hlift : ∀ d, ∀ z ∈ closedBall (0 : Plane) 1, p (fl d z) = f d z)
    (hgl : ∀ b, Continuous (gl b)) (hlifts : ∀ b y, p (gl b y) = g b y)
    (hlam : ∀ d b (y : G), sheetNumber (euclidean 2) (sphereOrientation 2) o (f d ∘ univUnitBall)
      (g b) (fl d ∘ univUnitBall) (gl b) y = if d = b ∧ y = 1 then 1 else 0)
    (hsph : ∀ b b' (y : G), sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (g b)
      (g b') (gl b) (gl b') y = 0) {a c : ι} {u u' : Plane} {X : G} (hne : (a, u) ≠ (c, u'))
    (hX : fl a (univUnitBall u) = X • fl c (univUnitBall u'))
    (hs : intersectionSign (euclidean 2) (euclidean 2) o
      (f a ∘ univUnitBall) (f c ∘ univUnitBall) u u' ≠ 0) :
    ∃ (f' : ι → Plane → M) (F' : ι → Plane × Plane → M) (fl' : ι → Plane → E),
      IsTubeFamily f' F' g T ∧ (∀ d, IsRescaledNearRim (F d) (F' d)) ∧
      IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1) ∧ HasSimpleCrossings f' g ∧
      (∀ d, ContinuousOn (fl' d) (closedBall 0 1)) ∧
      (∀ d, ∀ z ∈ closedBall (0 : Plane) 1, p (fl' d z) = f' d z) ∧
      (∀ d b (y : G), sheetNumber (euclidean 2) (sphereOrientation 2) o (f' d ∘ univUnitBall)
        (g b) (fl' d ∘ univUnitBall) (gl b) y = if d = b ∧ y = 1 then 1 else 0) ∧
      ∀ d e (y : G), sheetNumber (euclidean 2) (euclidean 2) o (f' d ∘ univUnitBall)
          (f' e ∘ univUnitBall) (fl' d ∘ univUnitBall) (fl' e ∘ univUnitBall) y =
        sheetNumber (euclidean 2) (euclidean 2) o (f d ∘ univUnitBall) (f e ∘ univUnitBall)
            (fl d ∘ univUnitBall) (fl e ∘ univUnitBall) y -
          ((if d = a ∧ e = c ∧ y = X then 1 else 0) +
            (if d = c ∧ e = a ∧ y = X⁻¹ then 1 else 0)) *
            intersectionSign (euclidean 2) (euclidean 2) o
              (f a ∘ univUnitBall) (f c ∘ univUnitBall) u u' := by
  -- the double point
  have hUb : ∀ w : Plane, univUnitBall w ∈ ball (0 : Plane) 1 := fun w =>
    bijOn_univUnitBall.mapsTo (mem_univ w)
  have hd : ∀ d, ∀ z ∈ ball (0 : Plane) 1, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (f d) z :=
    fun d z hz => mdifferentiableAt_of_isNormalThickening (h.disc d) hz
  have hev : Even (finrank ℝ Plane * finrank ℝ Plane) := ⟨2, by simp⟩
  have hsx : intersectionSign (euclidean 2) (euclidean 2) o
        (f a ∘ univUnitBall) (f c ∘ univUnitBall) u u' =
      intersectionSign (euclidean 2) (euclidean 2) o (f a) (f c)
        (univUnitBall u) (univUnitBall u') := by
    rw [intersectionSign_comp_univUnitBall (hd a _ (hUb u))
        ((hd c _ (hUb u')).comp u' ((OpenPartialHomeomorph.contDiff_univUnitBall
          (n := 1)).differentiable one_ne_zero u').mdifferentiableAt),
      ← intersectionSign_comm hev, intersectionSign_comp_univUnitBall (hd c _ (hUb u'))
        (hd a _ (hUb u)), intersectionSign_comm hev]
  rw [hsx] at hs ⊢
  obtain ⟨x, hxdef⟩ : ∃ x, x = univUnitBall u := ⟨_, rfl⟩
  obtain ⟨x', hx'def⟩ : ∃ x', x' = univUnitBall u' := ⟨_, rfl⟩
  have hxne : (a, x) ≠ (c, x') := fun hh => hne (Prod.ext (congrArg Prod.fst hh :)
    (univUnitBall.injOn (mem_univ u) (mem_univ u')
      (hxdef.symm.trans ((congrArg Prod.snd hh).trans hx'def))))
  rw [← hxdef, ← hx'def] at hs hX ⊢
  have hxb : x ∈ ball (0 : Plane) 1 := hxdef ▸ hUb u
  have hx'b : x' ∈ ball (0 : Plane) 1 := hx'def ▸ hUb u'
  clear hne hsx hxdef hx'def u u'
  have hdbl : f a x = f c x' := (intersectionSign_ne_zero_iff.1 hs).1
  -- the fresh sphere and its end
  obtain ⟨v, kl, hk, hklc, hkll, hkd, hks, hkk⟩ :=
    exists_freshPushoff_of_sheets hp h hf hg hc hfl hlift hgl hlifts hlam hsph c
  set k : TwoSphere → M := fun y => T c (y, v) with hkdef
  obtain ⟨w₀, y₀, hw₁, hw₀⟩ := exists_sign_eq (φ := f c ∘ univUnitBall) (ψ := k) (o := o)
    (φl := fl c ∘ univUnitBall) (ψl := kl) (x := (1 : G))
    (oA := euclidean 2) (oB := sphereOrientation 2)
    (by rw [hkd c, if_pos ⟨rfl, rfl⟩]; exact one_ne_zero)
  rw [one_smul] at hw₁
  rw [hkd c, if_pos ⟨rfl, rfl⟩, Int.sign_one,
    intersectionSign_comp_univUnitBall (hd c _ (hUb w₀))
      (hk.contMDiff.mdifferentiableAt (by simp))] at hw₀
  obtain ⟨x'', hx''def⟩ : ∃ x'', x'' = univUnitBall w₀ := ⟨_, rfl⟩
  rw [← hx''def] at hw₀
  replace hw₁ : fl c x'' = kl y₀ := hx''def ▸ hw₁
  have hx''b : x'' ∈ ball (0 : Plane) 1 := hx''def ▸ hUb w₀
  have hpos : intersectionSign (euclidean 2) (sphereOrientation 2) o (f c) k x'' y₀ ≠ 0 := by
    rw [hw₀]
    exact one_ne_zero
  have hmeet : f c x'' = k y₀ := (intersectionSign_ne_zero_iff.1 hpos).1
  have hkx : ∀ y, k y ≠ f a x := fun y he => by
    obtain ⟨e1, e2⟩ := hk.disc_double y a x (ball_subset_closedBall hxb) c x'
      (ball_subset_closedBall hx'b) he.symm (hdbl.symm.trans he.symm)
    exact hxne (Prod.ext e1 e2)
  have hgx : ∀ b y, g b y ≠ f a x := fun b y he => hxne (hc.disc_unique ((a, x), (b, y))
    ⟨ball_subset_closedBall hxb, he.symm⟩ c x' (ball_subset_closedBall hx'b) hdbl.symm).symm
  have hx'x'' : x' ≠ x'' := fun he => hkx y₀ (hmeet.symm.trans (he ▸ hdbl.symm))
  -- the points to avoid
  set P : ι → Set Plane := fun d => {z | z ∈ closedBall 0 1 ∧
    ((∃ e, ∃ w ∈ closedBall (0 : Plane) 1, (d, z) ≠ (e, w) ∧ f d z = f e w) ∨
      (∃ b y, f d z = g b y) ∨ ∃ y, f d z = k y)} with hPdef
  have hP : ∀ d, (P d).Finite := finite_special_disc h hf hc hk
  set Pk : Set TwoSphere := {y | (∃ d, ∃ w ∈ closedBall (0 : Plane) 1, f d w = k y) ∨
    (∃ b z, g b z = k y) ∨ ∃ y', y' ≠ y ∧ k y' = k y} with hPkdef
  have hPk : Pk.Finite := finite_special_sphere hk
  -- the arc
  obtain ⟨σ, hσ, hσinj, hσb, hσl, hσr, hσP⟩ := exists_discChart (hP c) hx'b hx''b hx'x''
  have hσc : ∀ t, σ t ∈ closedBall (0 : Plane) 1 := fun t => ball_subset_closedBall (hσb t)
  have hx'P : x' ∈ P c := ⟨ball_subset_closedBall hx'b,
    Or.inl ⟨a, x, ball_subset_closedBall hxb, hxne.symm, hdbl.symm⟩⟩
  have hseg : ∀ t ∈ (fun t : ℝ => (t : ℂ)) '' Icc (-1) 1,
      t ∉ σ ⁻¹' (P c \ {x', x''}) := by
    rintro _ ⟨t, ht, rfl⟩ hh
    rcases hσP t ht hh.1 with rfl | rfl
    · exact hh.2 (Or.inl (by simp [hσl]))
    · exact hh.2 (Or.inr (by simp [hσr]))
  obtain ⟨Z₀, hZ₀, hsegI, hZP⟩ := exists_compact_between
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image Complex.continuous_ofReal)
    (((hP c).subset sdiff_subset).isClosed.preimage hσ.contMDiff.continuous).isOpen_compl hseg
  have hsegZ : ∀ t : ℝ, t ∈ Icc (-1) 1 → (t : ℂ) ∈ interior Z₀ := fun t ht =>
    hsegI ⟨t, ht, rfl⟩
  have hZP' : ∀ w ∈ Z₀, σ w ∈ P c → σ w = x' ∨ σ w = x'' := fun w hw hwP => by
    by_contra hh
    exact hZP hw ⟨hwP, fun he => hh he⟩
  have hhinj : InjOn (f c ∘ σ) Z₀ := fun z hz w hw he => by
    by_contra hne
    have h1 := hZP' z hz ⟨hσc z, Or.inl ⟨c, σ w, hσc w,
      fun hh => hne (hσinj (congrArg Prod.snd hh)), he⟩⟩
    have h2 := hZP' w hw ⟨hσc w, Or.inl ⟨c, σ z, hσc z,
      fun hh => hne (hσinj (congrArg Prod.snd hh)).symm, he.symm⟩⟩
    simp only [comp_apply] at he
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at he
    · exact hne (hσinj (h1.trans h2.symm))
    · exact hkx y₀ (hmeet.symm.trans (he.symm.trans hdbl.symm))
    · exact hkx y₀ (hmeet.symm.trans (he.trans hdbl.symm))
    · exact hne (hσinj (h1.trans h2.symm))
  -- the arc in the covering and a neighbourhood of it without two points of a fibre
  have hloc := hp.isCoveringMap.isLocalHomeomorph
  let _ : ChartedSpace (EuclideanHalfSpace 4) E := hloc.pullbackChartedSpace
  have := hloc.isManifold_pullbackChartedSpace (𝓡∂ 4) ∞
  have := hp.isCoveringMap.t2Space
  have hdl := hloc.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞
  set hE : ℂ → E := fun t => X • fl c (σ t) with hEdef
  have hEp : ∀ t, p (hE t) = f c (σ t) := fun t => (hp.map_smul X).trans (hlift c _ (hσc t))
  have hEc : Continuous hE :=
    (hp.continuous_const_smul X).comp ((hfl c).comp_continuous hσ.contMDiff.continuous hσc)
  set seg : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc (-1) 1 with hsegdef
  have hsegc : IsCompact seg := isCompact_Icc.image Complex.continuous_ofReal
  have hNinj : InjOn p (hE '' seg) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    rw [hEp, hEp] at he
    rw [hhinj (interior_subset (hsegI hz)) (interior_subset (hsegI hw)) he]
  obtain ⟨N, hN, hsegN, hpN⟩ := hNinj.exists_isOpen_superset (hsegc.image hEc)
    (fun e _ => hloc.continuous.continuousAt) fun e _ => by
      obtain ⟨e', he', rfl⟩ := hloc e
      exact ⟨e'.source, e'.open_source.mem_nhds he', e'.injOn⟩
  obtain ⟨Z₁, hZ₁, hsegI₁, hZ₁sub⟩ := exists_compact_between hsegc
    (isOpen_interior.inter (hN.preimage hEc))
    fun z hz => ⟨hsegI hz, hsegN ⟨z, hz, rfl⟩⟩
  have hsub₁ : Z₁ ⊆ Z₀ := fun z hz => interior_subset (hZ₁sub hz).1
  have hsegZ₁ : ∀ t : ℝ, t ∈ Icc (-1) 1 → (t : ℂ) ∈ interior Z₁ := fun t ht =>
    hsegI₁ ⟨t, ht, rfl⟩
  -- the small discs
  have hxP : x ∈ P a := ⟨ball_subset_closedBall hxb,
    Or.inl ⟨c, x', ball_subset_closedBall hx'b, hxne, hdbl⟩⟩
  obtain ⟨D, hD, hDc, hDV, hDP⟩ := exists_small_nhds (hP a) (x := x)
    (V := (ball (0 : Plane) 1 ∩ if a = c then (σ '' Z₀)ᶜ else univ) ∩ fl a ⁻¹' N) (by
      refine inter_mem (inter_mem (isOpen_ball.mem_nhds hxb) ?_)
        (((hfl a).continuousAt (mem_of_superset (isOpen_ball.mem_nhds hxb)
          ball_subset_closedBall)).preimage_mem_nhds (hN.mem_nhds ?_))
      swap
      · have h1 := hsegN ⟨((-1 : ℝ) : ℂ), ⟨-1, by simp, rfl⟩, rfl⟩
        simpa [hEdef, hσl, ← hX] using h1
      split_ifs with hac
      · refine (hZ₀.image hσ.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds ?_
        rintro ⟨w, hw, he⟩
        rcases hZP' w hw (he ▸ hac ▸ hxP) with h1 | h1
        · exact hxne (Prod.ext hac (he.symm.trans h1))
        · exact hkx y₀ (by rw [← hmeet, ← h1, he, hac])
      · exact univ_mem)
  have hDb : D ⊆ closedBall 0 1 := fun z hz => ball_subset_closedBall (hDV hz).1.1
  obtain ⟨Dk, hDk, hDkc, hDkN, hDkP⟩ := exists_small_nhds hPk (x := y₀)
    (V := (fun y => X • kl y) ⁻¹' N)
    (((hp.continuous_const_smul X).comp hklc).continuousAt.preimage_mem_nhds (hN.mem_nhds (by
      have h1 := hsegN ⟨((1 : ℝ) : ℂ), ⟨1, by simp, rfl⟩, rfl⟩
      simpa [hEdef, hσr, hw₁] using h1)))
  have hDinj : InjOn (f a) D := fun z hz w hw he => by
    by_contra hne
    exact hne ((hDP z hz ⟨hDb hz, Or.inl ⟨a, w, hDb hw, fun hh => hne (congrArg Prod.snd hh),
      he⟩⟩).trans (hDP w hw ⟨hDb hw, Or.inl ⟨a, z, hDb hz,
        fun hh => hne (congrArg Prod.snd hh).symm, he.symm⟩⟩).symm)
  have hDkinj : InjOn k Dk := fun y hy y' hy' he => by
    by_contra hne
    exact hne ((hDkP y hy (Or.inr (Or.inr ⟨y', Ne.symm hne, he.symm⟩))).trans
      (hDkP y' hy' (Or.inr (Or.inr ⟨y, hne, he⟩))).symm)
  have hDh : ∀ z ∈ D, ∀ w ∈ Z₀, f a z = f c (σ w) → z = x := fun z hz w hw he => by
    by_cases hh : (a, z) = (c, σ w)
    · obtain ⟨hac, hzw⟩ := Prod.mk.inj hh
      have := (hDV hz).1.2
      rw [if_pos hac] at this
      exact absurd ⟨w, hw, hzw.symm⟩ this
    · exact hDP z hz ⟨hDb hz, Or.inl ⟨c, σ w, hσc w, hh, he⟩⟩
  -- the room of the neck
  set S : ι → Set Plane := fun d =>
    (if d = a then interior D else ∅) ∪ if d = c then σ '' interior Z₁ else ∅ with hSdef
  have hS : ∀ d, IsOpen (S d) := fun d => by
    simp only [hSdef]
    refine IsOpen.union ?_ ?_ <;> split_ifs <;>
      first | exact isOpen_empty | exact isOpen_interior | exact hσ.isOpenMap _ isOpen_interior
  set C : Set M := ((⋃ d, f d '' (closedBall 0 1 \ S d)) ∪ ⋃ b, range (g b)) ∪
    k '' (interior Dk)ᶜ with hCdef
  have hgs : ∀ b, Continuous (g b) := fun b => by
    rw [← funext (h.core b)]
    exact (h.sphere b).contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hC : IsClosed C := ((isClosed_iUnion_of_finite fun d =>
    (((isCompact_closedBall (0 : Plane) 1).diff (hS d)).image_of_continuousOn
      ((isTubeOn_of_isNormalThickening (h.disc d)).contMDiffOn_core.continuousOn.mono
        sdiff_subset)).isClosed).union (isClosed_iUnion_of_finite fun b =>
      (isCompact_range (hgs b)).isClosed)).union
    ((isOpen_interior.isClosed_compl.isCompact.image hk.contMDiff.continuous).isClosed)
  have harc : ∀ t : ℝ, t ∈ Icc (-1) 1 → (f c ∘ σ) t ∈ Cᶜ := fun t ht => by
    have hspecial : σ t ∈ P c → σ t = x' ∨ σ t = x'' := fun hh =>
      hZP' _ (interior_subset (hsegZ t ht)) hh
    rintro ((hh | hh) | hh)
    · obtain ⟨d, w, ⟨hw, hwS⟩, he⟩ := mem_iUnion.1 hh
      simp only [comp_apply] at he
      have hne : (c, σ t) ≠ (d, w) := fun hh => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
        exact hwS (Or.inr (by rw [if_pos rfl]; exact ⟨t, hsegZ₁ t ht, rfl⟩))
      rcases hspecial ⟨hσc _, Or.inl ⟨d, w, hw, hne, he.symm⟩⟩ with h1 | h1 <;>
        rw [h1] at he hne
      · rcases eq_or_eq_of_encard_le (hf.encard_le (f a x)) (u := (a, x)) (v := (c, x'))
          (w := (d, w)) ⟨ball_subset_closedBall hxb, rfl⟩
          ⟨ball_subset_closedBall hx'b, hdbl.symm⟩ ⟨hw, he.trans hdbl.symm⟩ hxne with h2 | h2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          exact hwS (Or.inl (by rw [if_pos rfl]; exact mem_interior_iff_mem_nhds.2 hD))
        · exact hne h2.symm
      · obtain ⟨e1, e2⟩ := hk.disc_double y₀ d w hw c x'' (ball_subset_closedBall hx''b)
          (he.trans hmeet) hmeet
        exact hne (Prod.ext e1 e2).symm
    · obtain ⟨b, y, he⟩ := mem_iUnion.1 hh
      simp only [comp_apply] at he
      rcases hspecial ⟨hσc _, Or.inr (Or.inl ⟨b, y, he.symm⟩)⟩ with h1 | h1 <;> rw [h1] at he
      · exact hgx b y (he.trans hdbl.symm)
      · exact hk.crossing y₀ c x'' (ball_subset_closedBall hx''b) b y hmeet (he.trans hmeet)
    · obtain ⟨y, hy, he⟩ := hh
      simp only [comp_apply] at he
      rcases hspecial ⟨hσc _, Or.inr (Or.inr ⟨y, he.symm⟩)⟩ with h1 | h1 <;> rw [h1] at he
      · exact hkx y (he.trans hdbl.symm)
      · exact hk.double_disc y y₀ (fun hh => hy (hh ▸ mem_interior_iff_mem_nhds.2 hDk))
          (he.trans hmeet) c x'' (ball_subset_closedBall hx''b) he.symm
  -- the tubed disc
  have hh : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (f c ∘ σ) :=
    (contMDiffOn_ball_of_isNormalThickening (h.disc c)).comp_contMDiff hσ.contMDiff hσb
  have hhi : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (f c ∘ σ) z) := fun z => by
    rw [mfderiv_comp z (hd c _ (hσb z)) (hσ.contMDiff.mdifferentiableAt (by simp))]
    have hi := (isTubeOn_of_isNormalThickening (h.disc c)).injective_mfderivWithin_core
      (uniqueDiffOn_convex (convex_closedBall (0 : Plane) 1)
        ⟨0, by simp [interior_closedBall _ one_ne_zero]⟩).uniqueMDiffOn (hσc z)
    rw [mfderivWithin_of_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds (hσb z)) ball_subset_closedBall)] at hi
    exact hi.comp
      ((hσ z).mfderivToContinuousLinearEquiv (by simp)).bijective.1
  have hhint : ∀ z, (𝓡∂ 4).IsInteriorPoint ((f c ∘ σ) z) := fun z => by
    show f c (σ z) ∈ (𝓡∂ 4).interior M
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← (h.disc c).apply_zero _ (hσc z)]
    exact fun hb => (mem_sphere_zero_iff_norm.1
      (((h.disc c).mem_boundary_iff _ (hσc z) _).1 hb)).not_lt (mem_ball_zero_iff.1 (hσb z))
  have hEs : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ hE :=
    (hdl.contMDiff_comp_iff_left hEc).1 (by
      rwa [show p ∘ hE = f c ∘ σ from funext hEp])
  have hEi : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) hE z) := fun z => by
    have := hhi z
    rw [show f c ∘ σ = p ∘ hE from (funext hEp).symm,
      mfderiv_comp z (hdl.contMDiff.mdifferentiableAt (by simp))
        (hEs.mdifferentiableAt (by simp))] at this
    exact fun v w he => this (congrArg (mfderiv (𝓡∂ 4) (𝓡∂ 4) p (hE z)) he)
  have hEint : ∀ z, (𝓡∂ 4).IsInteriorPoint (hE z) := fun z => by
    show hE z ∈ (𝓡∂ 4).interior E
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_lift_iff hdl, hEp,
      ← mem_compl_iff, ModelWithCorners.compl_boundary]
    exact hhint z
  obtain ⟨Fl, hFl, hlF⟩ := exists_lift_thickening_of_lift hp.isCoveringMap hdl (h.disc a) (hfl a)
    (hlift a)
  obtain ⟨Γ, hΓ, hΓ0, -⟩ := exists_lift_sphereTube hp.isCoveringMap hdl
    (isSphereTube_translate (h.sphere c) v)
    ((hp.continuous_const_smul X).comp hklc : Continuous fun y => X • kl y)
    fun y => by simp [hp.map_smul, hkll]
  have hflD : ∀ z ∈ ball (0 : Plane) 1, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fl a) z := fun z hz =>
    mdifferentiableAt_of_isNormalThickening hFl hz
  have hkE : ∀ y, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun y => X • kl y) y := fun y =>
    ((hdl.contMDiff_comp_iff_left (f := fun y => X • kl y)
      ((hp.continuous_const_smul X).comp hklc)).1 (by
        rw [show (p ∘ fun y => X • kl y) = k from
          funext fun y => (hp.map_smul X).trans (hkll y)]
        exact hk.contMDiff) y).mdifferentiableAt (by simp)
  obtain ⟨e₁, E₁, Cx, inner, Ck, j, hE₁, hrim, hCxc, hCxD, hxC, hout, hinn, hinc, hinC, hCkD,
      hyC, hinner, hbij, hinj, hneck⟩ :=
    exists_tubedDisc hFl hΓ (k := fun y => X • kl y) hΓ0 hEs hEi hEint hZ₁
      (fun t ht => interior_subset (hsegZ₁ t ht))
      (fun z hz w hw he => hhinj (hsub₁ hz) (hsub₁ hw) (by
        simpa [hEp] using congrArg p he))
      hxb (x := x) (y₀ := y₀)
      (by simp [hEdef, hσl, hX]) (by simp [hEdef, hσr, hw₁])
      (bijective_sumDeriv_lift hdl (φ := f c ∘ σ) (ψ := f a) (hEs.mdifferentiableAt (by simp))
        (hflD x hxb) (Eventually.of_forall hEp)
        (eventually_of_mem (isOpen_ball.mem_nhds hxb) fun z hz =>
          hlift a z (ball_subset_closedBall hz))
        (by simp [hEdef, hσl, hX])
        (bijective_sumDeriv_arc (hσ _) (hd c _ (hσb _)) (by
          rw [hσl]
          exact (intersectionSign_ne_zero_iff.1 (by rw [intersectionSign_comm hev]; exact hs :
            intersectionSign (euclidean 2) (euclidean 2) o (f c) (f a) x' x ≠ 0)).2)))
      (bijective_sumDeriv_lift hdl (φ := f c ∘ σ) (ψ := k) (hEs.mdifferentiableAt (by simp))
        (hkE y₀) (Eventually.of_forall hEp)
        (Eventually.of_forall fun y => (hp.map_smul X).trans (hkll y))
        (by simp [hEdef, hσr, hw₁])
        (bijective_sumDeriv_arc (hσ _) (hd c _ (hσb _)) (by
          rw [hσr]
          exact (intersectionSign_ne_zero_iff.1 hpos).2)))
      ((hC.isOpen_compl.preimage hloc.continuous).inter hN)
      (fun t ht => ⟨by
        show p (hE t) ∉ C
        rw [hEp]
        exact harc t ht, hsegN ⟨_, ⟨t, ht, rfl⟩, rfl⟩⟩)
      hD hDc hDb
      (fun z hz w hw he => hDinj hz hw (by
        simpa [hlift a _ (hDb hz), hlift a _ (hDb hw)] using congrArg p he))
      (fun z hz w hw he => hDh z hz w (hsub₁ hw) (by
        simpa [hlift a _ (hDb hz), hEp] using congrArg p he))
      hDk hDkc
      (fun y hy y' hy' he => hDkinj hy hy' (by
        simpa [hp.map_smul, hkll] using congrArg p he))
      (fun y hy w _ he => hDkP y hy (Or.inl ⟨c, σ w, hσc w, by
        simpa [hp.map_smul, hkll, hEp] using (congrArg p he).symm⟩))
  have hCb : Cx ⊆ ball (0 : Plane) 1 := fun z hz => (hCxD hz).2
  have hout' : ∀ z ∉ Cx, e₁ z = fl a z := fun z hz => (hout z hz).eq_of_nhds
  have hinner' : ∀ z ∈ inner, e₁ z = X • kl (j z) := fun z hz => (hinner z hz).1.eq_of_nhds
  -- its projection
  set f₁ : Plane → M := fun z => if z ∈ Cx then p (e₁ z) else f a z with hf₁def
  have hf₁ : ∀ z ∈ closedBall (0 : Plane) 1, p (e₁ z) = f₁ z := fun z hz => by
    by_cases hzC : z ∈ Cx
    · simp [hf₁def, hzC]
    · simp [hf₁def, hzC, hout' z hzC, hlift a z hz]
  have hF₁ := isNormalThickening_comp hdl hE₁ hf₁
  have hin : ∀ z ∈ Cx, f₁ z = p (e₁ z) := fun z hz => if_pos hz
  have hparts : IsTubedDisc f g k a f₁ Cx inner Ck j := by
    refine ⟨hCxc, hCb, fun z hz => eventually_of_mem (hCxc.isOpen_compl.mem_nhds hz)
      fun w hw => if_neg hw, hinn, hinc, hinC, fun z hz => ⟨?_, (hinner z hz).2⟩, hbij, ?_, ?_, ?_,
      ?_⟩
    · filter_upwards [hinn.mem_nhds hz] with w hw
      rw [hin w (hinC hw), hinner' w hw, hp.map_smul, hkll]
      rfl
    · intro z hz w hw he
      rw [hin z hz.1, hin w hw.1] at he
      exact hinj hz hw (hpN (hneck z hz).1.2 (hneck w hw).1.2 he)
    · intro z hz d w hw hdw he
      rw [hin z hz.1] at he
      by_cases hwS : w ∈ S d
      · rcases hwS with hm | hm
        · split_ifs at hm with hda
          · subst hda
            have hwD := interior_subset hm
            refine (hneck z hz).2.1 w ⟨hwD, hdw.resolve_left (not_not.2 rfl)⟩
              (hpN (hneck z hz).1.2 (hDV hwD).2 ?_)
            rw [he, hlift d w hw]
          · exact hm
        · split_ifs at hm with hdc
          · subst hdc
            obtain ⟨t, ht, rfl⟩ := hm
            refine (hneck z hz).2.2.2 t (interior_subset ht)
              (hpN (hneck z hz).1.2 (hZ₁sub (interior_subset ht)).2 ?_)
            rw [he, hEp]
          · exact hm
      · exact (hneck z hz).1.1 (Or.inl (Or.inl (mem_iUnion.2 ⟨d, w, ⟨hw, hwS⟩, he.symm⟩)))
    · intro z hz y hy he
      rw [hin z hz.1] at he
      by_cases hyD : y ∈ interior Dk
      · refine (hneck z hz).2.2.1 y ⟨interior_subset hyD, hy⟩
          (hpN (hneck z hz).1.2 (hDkN (interior_subset hyD)) ?_)
        rw [he, hp.map_smul, hkll]
      · exact (hneck z hz).1.1 (Or.inr ⟨y, hyD, he.symm⟩)
    · intro z hz b y he
      rw [hin z hz.1] at he
      exact (hneck z hz).1.1 (Or.inl (Or.inr (mem_iUnion.2 ⟨b, y, he.symm⟩)))
  have hT : IsTubing o f F g T k a c x x' x'' y₀ f₁ Cx inner Ck j := by
    refine ⟨h, hf, hg, hc, hk, hparts, fun z hz => mdifferentiableAt_of_isNormalThickening hF₁ hz,
      hxC, ball_subset_closedBall hx'b, hxne, hdbl, hyC, ball_subset_closedBall hx''b, hmeet,
      hw₀, fun z hz hzx => ?_, fun y hy hyy => ?_⟩
    · have hzP : z ∉ P a := fun hh => hzx (hDP z (hCxD hz).1 hh)
      have hzb := ball_subset_closedBall (hCb hz)
      exact ⟨fun d w hw he => by_contra fun hne =>
          hzP ⟨hzb, Or.inl ⟨d, w, hw, fun hh => hne hh.symm, he.symm⟩⟩,
        fun b y he => hzP ⟨hzb, Or.inr (Or.inl ⟨b, y, he.symm⟩)⟩,
        fun y he => hzP ⟨hzb, Or.inr (Or.inr ⟨y, he.symm⟩)⟩⟩
    · have hyP : y ∉ Pk := fun hh => hyy (hDkP y (hCkD hy) hh)
      exact ⟨fun d w hw he => hyP (Or.inl ⟨d, w, hw, he⟩),
        fun b z he => hyP (Or.inr (Or.inl ⟨b, z, he⟩)),
        fun y' he => by_contra fun hne => hyP (Or.inr (Or.inr ⟨y', hne, he⟩))⟩
  have L : IsLiftedTubing o p f g k a c x x' x'' y₀ f₁ Cx inner j fl gl kl e₁ X :=
    ⟨hfl, hlift, hgl, hlifts, hklc, hkll,
      (isTubeOn_of_isNormalThickening hE₁).contMDiffOn_core.continuousOn, hf₁, hout', hinner', hX,
      hw₁, hkd, hks, hkk⟩
  refine ⟨update f a f₁, update F a (p ∘ E₁), update fl a e₁, ⟨fun d => ?_, h.sphere, h.core, ?_⟩,
    fun d => ?_, hT.isGenericFamilyOn, hT.hasSimpleCrossings, fun d => ?_, fun d z hz => ?_,
    fun d b y => (L.sphereCount hT hp d b y).trans (hlam d b y), L.discCount hT hp⟩
  · by_cases hd : d = a
    · subst hd
      simpa only [update_self] using hF₁
    · simpa only [update_of_ne hd] using h.disc d
  · have heq : ∀ d, ∀ z ∈ Metric.sphere (0 : Plane) 1, update f a f₁ d z = f d z := fun d z hz => by
      by_cases hd : d = a
      · subst hd
        rw [update_self]
        exact if_neg fun hh => (mem_sphere_zero_iff_norm.1 hz).not_lt
          (mem_ball_zero_iff.1 (hCb hh))
      · rw [update_of_ne hd]
    intro d z hz e w hw he
    rw [heq d z hz, heq e w hw] at he
    exact h.rim d z hz e w hw he
  · by_cases hd : d = a
    · subst hd
      obtain ⟨δ, τ, hδ, hτ, hτi, hτr, hnear⟩ := hrim
      simp only [update_self]
      exact ⟨δ, τ, hδ, hτ, hτi, hτr, fun z hz hz1 w => by
        rw [comp_apply, hnear z hz hz1 w, hlF z (mem_closedBall_zero_iff.2 hz1)]⟩
    · rw [update_of_ne hd]
      exact IsRescaledNearRim.refl _
  · by_cases hd : d = a
    · subst hd
      simpa only [update_self] using L.continuousOn_new
    · simpa only [update_of_ne hd] using hfl d
  · by_cases hd : d = a
    · subst hd
      simpa only [update_self] using hf₁ z hz
    · simpa only [update_of_ne hd] using hlift d z hz

open scoped Classical in
/-- **All counts of the discs removed on every sheet.**  Discs with lifted spheres whose sheet
numbers are those of dual families are tubed into parallels of the spheres until all their counts
with each other and with themselves vanish on every sheet. -/
theorem exists_zeroDiscCounts_of_sheets [T2Space M] [Finite ι]
    (o : Manifold.Orientation (𝓡∂ 4) M) (hp : IsQuotientCoveringMap p G)
    (h : IsTubeFamily f F g T) (hf : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1))
    (hg : IsGenericFamilyOn (𝓡 2) g univ) (hc : HasSimpleCrossings f g)
    (hfl : ∀ d, ContinuousOn (fl d) (closedBall 0 1))
    (hlift : ∀ d, ∀ z ∈ closedBall (0 : Plane) 1, p (fl d z) = f d z)
    (hgl : ∀ b, Continuous (gl b)) (hlifts : ∀ b y, p (gl b y) = g b y)
    (hlam : ∀ d b (y : G), sheetNumber (euclidean 2) (sphereOrientation 2) o (f d ∘ univUnitBall)
      (g b) (fl d ∘ univUnitBall) (gl b) y = if d = b ∧ y = 1 then 1 else 0)
    (hsph : ∀ b b' (y : G), sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (g b)
      (g b') (gl b) (gl b') y = 0) :
    ∃ (f' : ι → Plane → M) (F' : ι → Plane × Plane → M) (fl' : ι → Plane → E),
      IsTubeFamily f' F' g T ∧ (∀ d, IsRescaledNearRim (F d) (F' d)) ∧
      IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1) ∧ HasSimpleCrossings f' g ∧
      (∀ d, ContinuousOn (fl' d) (closedBall 0 1)) ∧
      (∀ d, ∀ z ∈ closedBall (0 : Plane) 1, p (fl' d z) = f' d z) ∧
      (∀ d b (y : G), sheetNumber (euclidean 2) (sphereOrientation 2) o (f' d ∘ univUnitBall)
        (g b) (fl' d ∘ univUnitBall) (gl b) y = if d = b ∧ y = 1 then 1 else 0) ∧
      ∀ d e (y : G), sheetNumber (euclidean 2) (euclidean 2) o (f' d ∘ univUnitBall)
        (f' e ∘ univUnitBall) (fl' d ∘ univUnitBall) (fl' e ∘ univUnitBall) y = 0 := by
  have := Fintype.ofFinite ι
  -- the sheet numbers of a family are finitely many
  have hfin : ∀ (f : ι → Plane → M) (F : ι → Plane × Plane → M) (fl : ι → Plane → E),
      IsTubeFamily f F g T → IsGenericFamilyOn (𝓡 2) f (closedBall 0 1) →
      (∀ d, ∀ z ∈ closedBall (0 : Plane) 1, p (fl d z) = f d z) → ∀ d e,
      (support fun y : G => sheetNumber (euclidean 2) (euclidean 2) o (f d ∘ univUnitBall)
        (f e ∘ univUnitBall) (fl d ∘ univUnitBall) (fl e ∘ univUnitBall) y).Finite := by
    intro f F fl h hf hlift d e
    have hUc : ∀ w, univUnitBall w ∈ closedBall (0 : Plane) 1 := fun w =>
      ball_subset_closedBall (bijOn_univUnitBall.mapsTo (mem_univ w))
    have hrim : InjOn (fun z : ι × Plane => f z.1 z.2) {z | z.2 ∈ Metric.sphere 0 1} :=
      fun z hz w hw he => Prod.ext_iff.2 (h.rim z.1 z.2 hz w.1 w.2 hw he)
    refine (intersectionNumber_eq_finsum_sheetNumber (oN := o) hp
      (fun w => hlift d _ (hUc w)) (fun w => hlift e _ (hUc w)) ?_).1
    refine ((finite_doublePairs_disc h.disc hrim hf).preimage
      (f := fun q : Plane × Plane => ((d, univUnitBall q.1), (e, univUnitBall q.2)))
      fun q _ q' _ he => ?_).subset fun q hq =>
        ⟨hUc _, hUc _, fun he => ?_, (intersectionSign_ne_zero_iff.1 hq).1⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      exact Prod.ext (univUnitBall.injOn (mem_univ _) (mem_univ _) (Prod.mk.inj h1).2)
        (univUnitBall.injOn (mem_univ _) (mem_univ _) (Prod.mk.inj h2).2)
    · obtain ⟨rfl, he'⟩ := Prod.mk.inj he
      exact hq (by
        show intersectionSign _ _ _ _ _ q.1 q.2 = 0
        rw [univUnitBall.injOn (mem_univ _) (mem_univ _) he', intersectionSign_diag])
  suffices hmain : ∀ (n : ℕ) (f : ι → Plane → M) (F : ι → Plane × Plane → M)
      (fl : ι → Plane → E),
      ∑ q : ι × ι, ∑ᶠ y : G, (sheetNumber (euclidean 2) (euclidean 2) o (f q.1 ∘ univUnitBall)
        (f q.2 ∘ univUnitBall) (fl q.1 ∘ univUnitBall) (fl q.2 ∘ univUnitBall) y).natAbs ≤ n →
      IsTubeFamily f F g T → IsGenericFamilyOn (𝓡 2) f (closedBall 0 1) →
      HasSimpleCrossings f g → (∀ d, ContinuousOn (fl d) (closedBall 0 1)) →
      (∀ d, ∀ z ∈ closedBall (0 : Plane) 1, p (fl d z) = f d z) →
      (∀ d b (y : G), sheetNumber (euclidean 2) (sphereOrientation 2) o (f d ∘ univUnitBall)
        (g b) (fl d ∘ univUnitBall) (gl b) y = if d = b ∧ y = 1 then 1 else 0) →
      ∃ (f' : ι → Plane → M) (F' : ι → Plane × Plane → M) (fl' : ι → Plane → E),
        IsTubeFamily f' F' g T ∧ (∀ d, IsRescaledNearRim (F d) (F' d)) ∧
        IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1) ∧ HasSimpleCrossings f' g ∧
        (∀ d, ContinuousOn (fl' d) (closedBall 0 1)) ∧
        (∀ d, ∀ z ∈ closedBall (0 : Plane) 1, p (fl' d z) = f' d z) ∧
        (∀ d b (y : G), sheetNumber (euclidean 2) (sphereOrientation 2) o (f' d ∘ univUnitBall)
          (g b) (fl' d ∘ univUnitBall) (gl b) y = if d = b ∧ y = 1 then 1 else 0) ∧
        ∀ d e (y : G), sheetNumber (euclidean 2) (euclidean 2) o (f' d ∘ univUnitBall)
          (f' e ∘ univUnitBall) (fl' d ∘ univUnitBall) (fl' e ∘ univUnitBall) y = 0 from
    hmain _ f F fl le_rfl h hf hc hfl hlift hlam
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f F fl hn h hf hc hfl hlift hlam
    obtain ⟨N, hN⟩ : ∃ N : ι → ι → G → ℤ, ∀ d e y, sheetNumber (euclidean 2) (euclidean 2) o
        (f d ∘ univUnitBall) (f e ∘ univUnitBall) (fl d ∘ univUnitBall) (fl e ∘ univUnitBall) y =
          N d e y :=
      ⟨_, fun _ _ _ => rfl⟩
    by_cases hall : ∀ d e y, N d e y = 0
    · exact ⟨f, F, fl, h, fun d => IsRescaledNearRim.refl _, hf, hc, hfl, hlift, hlam,
        fun d e y => (hN d e y).trans (hall d e y)⟩
    push Not at hall
    obtain ⟨a, c, X, hac⟩ := hall
    obtain ⟨u, u', hX, hs⟩ := exists_sign_eq (o := o) (x := X) (by rw [hN a c X]; exact hac)
    have hsymm : ∀ d e y, N e d y = N d e y⁻¹ := fun d e y => by
      rw [← hN, ← hN, sheetNumber_swap]
      simp
    have heven : ∀ d y, y⁻¹ = y → 2 ∣ N d d y := fun d y hy => hN d d y ▸ two_dvd_sheetNumber hy
    have hsne : intersectionSign (euclidean 2) (euclidean 2) o (f a ∘ univUnitBall)
        (f c ∘ univUnitBall) u u' ≠ 0 := by
      rw [hs]
      exact mt Int.sign_eq_zero_iff_zero.1 (by rw [hN]; exact hac)
    have hne : (a, u) ≠ (c, u') := fun hh => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
      exact hsne (intersectionSign_diag _ _)
    obtain ⟨f₁, F₁, fl₁, h1, hres, hf1, hc1, hfl1, hlift1, hlam1, hcount⟩ :=
      exists_tubingStep_of_sheets o hp h hf hg hc hfl hlift hgl hlifts hlam hsph hne hX hsne
    obtain ⟨s, hsval, hsg⟩ : ∃ s, (N a c X).sign = s ∧
        (0 < N a c X ∧ s = 1 ∨ N a c X < 0 ∧ s = -1) :=
      ⟨_, rfl, (lt_or_gt_of_ne hac).elim
        (fun hh => Or.inr ⟨hh, Int.sign_eq_neg_one_of_neg hh⟩)
        (fun hh => Or.inl ⟨hh, Int.sign_eq_one_of_pos hh⟩)⟩
    simp only [hs, hN, hsval] at hcount
    have hle : ∀ d e y, (sheetNumber (euclidean 2) (euclidean 2) o (f₁ d ∘ univUnitBall)
        (f₁ e ∘ univUnitBall) (fl₁ d ∘ univUnitBall) (fl₁ e ∘ univUnitBall) y).natAbs ≤
          (N d e y).natAbs ∧ ((d = a ∧ e = c ∧ y = X) →
          (sheetNumber (euclidean 2) (euclidean 2) o (f₁ d ∘ univUnitBall)
            (f₁ e ∘ univUnitBall) (fl₁ d ∘ univUnitBall) (fl₁ e ∘ univUnitBall) y).natAbs <
          (N d e y).natAbs) := by
      intro d e y
      rw [hcount]
      split_ifs with h1 h2 h2
      · obtain ⟨rfl, rfl, rfl⟩ := h1
        obtain ⟨rfl, -, h3⟩ := h2
        obtain ⟨m, hm⟩ := heven d y h3.symm
        constructor <;> intros <;> omega
      · obtain ⟨rfl, rfl, rfl⟩ := h1
        constructor <;> intros <;> omega
      · obtain ⟨rfl, rfl, rfl⟩ := h2
        have := hsymm e d X⁻¹
        rw [inv_inv] at this
        constructor <;> intros <;> omega
      · exact ⟨by simp, fun hh => absurd hh h1⟩
    simp only [hN] at hn
    have hY : ∀ q : ι × ι, (support fun y => (N q.1 q.2 y).natAbs).Finite := fun q =>
      (hfin f F fl h hf hlift q.1 q.2).subset fun y hy => by
        simpa [hN] using hy
    have hlt : ∑ q : ι × ι, ∑ᶠ y : G, (sheetNumber (euclidean 2) (euclidean 2) o
        (f₁ q.1 ∘ univUnitBall) (f₁ q.2 ∘ univUnitBall) (fl₁ q.1 ∘ univUnitBall)
        (fl₁ q.2 ∘ univUnitBall) y).natAbs < n := by
      refine lt_of_lt_of_le (Finset.sum_lt_sum (fun q _ => ?_)
        ⟨(a, c), Finset.mem_univ _, ?_⟩) hn
      · rw [finsum_eq_sum_of_support_subset (s := (hY q).toFinset) _ fun y hy => ?_,
          finsum_eq_sum _ (hY q)]
        · exact Finset.sum_le_sum fun y _ => (hle q.1 q.2 y).1
        · refine (hY q).mem_toFinset.2 fun h0 => hy ?_
          exact Nat.le_zero.1 ((hle q.1 q.2 y).1.trans h0.le)
      · rw [finsum_eq_sum_of_support_subset (s := (hY (a, c)).toFinset) _ fun y hy => ?_,
          finsum_eq_sum _ (hY (a, c))]
        · exact Finset.sum_lt_sum (fun y _ => (hle a c y).1)
            ⟨X, (hY (a, c)).mem_toFinset.2 (by simpa using hac), (hle a c X).2 ⟨rfl, rfl, rfl⟩⟩
        · refine (hY (a, c)).mem_toFinset.2 fun h0 => hy ?_
          exact Nat.le_zero.1 ((hle a c y).1.trans h0.le)
    obtain ⟨f', F', fl', k1, k2, k3⟩ := ih _ hlt f₁ F₁ fl₁ le_rfl h1 hf1 hc1 hfl1 hlift1 hlam1
    exact ⟨f', F', fl', k1, fun d => (hres d).trans (k2 d), k3⟩

omit [TopologicalSpace E] in
open scoped Classical in
/-- For the trivial covering the sheet number is the intersection number. -/
private theorem sheetNumber_id {A B : Type} [TopologicalSpace A] [ChartedSpace Plane A]
    [IsManifold (𝓡 2) 1 A] [TopologicalSpace B] [ChartedSpace Plane B] [IsManifold (𝓡 2) 1 B]
    {oA : Manifold.Orientation (𝓡 2) A} {oB : Manifold.Orientation (𝓡 2) B} (φ : A → M)
    (ψ : B → M) (y : (⊥ : Subgroup (Equiv.Perm M))) :
    sheetNumber oA oB o φ ψ φ ψ y = intersectionNumber oA oB o φ ψ := by
  refine finsum_congr fun q => ?_
  rw [Subsingleton.elim y 1, one_smul]
  split_ifs with hq
  · rfl
  · exact (intersectionSign_of_ne hq).symm

open scoped Classical in
/-- **All counts of the discs removed.**  Discs with algebraically dual spheres are tubed into
parallels of the spheres until their intersection and self-intersection numbers vanish. -/
theorem exists_zeroDiscCounts [T2Space M] [Finite ι] (o : Manifold.Orientation (𝓡∂ 4) M)
    (h : IsTubeFamily f F g T) (hf : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1))
    (hg : IsGenericFamilyOn (𝓡 2) g univ) (hc : HasSimpleCrossings f g)
    (hlam : ∀ a b, intersectionNumber (euclidean 2) (sphereOrientation 2) o (f a ∘ univUnitBall)
      (g b) = if a = b then 1 else 0)
    (hgg : ∀ a b, a ≠ b →
      intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o (g a) (g b) = 0)
    (hmu : ∀ b, selfIntersectionNumber (sphereOrientation 2) o (g b) = 0) :
    ∃ f' F', IsTubeFamily f' F' g T ∧ (∀ d, IsRescaledNearRim (F d) (F' d)) ∧
      IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1) ∧ HasSimpleCrossings f' g ∧
      (∀ d b, intersectionNumber (euclidean 2) (sphereOrientation 2) o (f' d ∘ univUnitBall) (g b) =
        if d = b then 1 else 0) ∧
      (∀ d e, intersectionNumber (euclidean 2) (euclidean 2) o (f' d ∘ univUnitBall)
        (f' e ∘ univUnitBall) = 0) ∧
      ∀ d, selfIntersectionNumber (euclidean 2) o (f' d ∘ univUnitBall) = 0 := by
  have hp : IsQuotientCoveringMap (id : M → M) (⊥ : Subgroup (Equiv.Perm M)) :=
    GX.isQuotientCoveringMap_id_bot
  obtain ⟨f', F', fl', k1, k2, k3, k4, -, k5, k6, k7⟩ :=
    exists_zeroDiscCounts_of_sheets (fl := f) (gl := g) o hp h hf hg hc
      (fun d => (isTubeOn_of_isNormalThickening (h.disc d)).contMDiffOn_core.continuousOn)
      (fun _ _ _ => rfl)
      (fun b => by
        rw [← funext (h.core b)]
        exact (h.sphere b).contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
      (fun _ _ => rfl)
      (fun d b y => by simp [sheetNumber_id, hlam, Subsingleton.elim y 1])
      (fun b b' y => by
        rw [sheetNumber_id]
        rcases eq_or_ne b b' with rfl | hb
        · rw [intersectionNumber_self (by simp), hmu, mul_zero]
        · exact hgg b b' hb)
  have hfl' : ∀ d, fl' d ∘ univUnitBall = f' d ∘ univUnitBall := fun d => funext fun w =>
    k5 d _ (ball_subset_closedBall (bijOn_univUnitBall.mapsTo (mem_univ w)))
  have h7 : ∀ d e, intersectionNumber (euclidean 2) (euclidean 2) o (f' d ∘ univUnitBall)
      (f' e ∘ univUnitBall) = 0 := fun d e => by
    have := k7 d e 1
    rwa [hfl', hfl', sheetNumber_id] at this
  refine ⟨f', F', k1, k2, k3, k4, fun d b => ?_, h7, fun d => ?_⟩
  · have := k6 d b 1
    rw [hfl', sheetNumber_id] at this
    simpa using this
  · have := (intersectionNumber_self (oA := euclidean 2) (oN := o) (by simp)
      (f' d ∘ univUnitBall)).symm.trans (h7 d d)
    omega

end DiscEmbedding
