/-
The effect of one tubing on the counts sorted by the sheets of a covering.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.DiscEmbedding.Dual.SheetLift
import Canon.Lemmas.DiscEmbedding.Dual.TubingCount

/-!
# The effect of one tubing, sheet by sheet

Let `p : E → M` be a quotient covering by `G` and let a disc `a` be tubed from a double point with
the disc `c` on the sheet `X`, along `c`, into a fresh sphere of `c` which meets the lift of `c`
on the sheet `1`.  The lift of the new disc consists of that of `a` and the `X`-translate of that
of the sphere.  So on every sheet the counts with the spheres stay, and the counts of the discs
drop by the sign of the double point on the sheet `X` for `(a, c)` and `X⁻¹` for `(c, a)`.

## Main definitions and results

* `DiscEmbedding.IsLiftedTubing`: the lifts of the data of one tubing.
* `DiscEmbedding.IsLiftedTubing.sphereCount`, `DiscEmbedding.IsLiftedTubing.discCount`: its effect.
-/

open OpenPartialHomeomorph (univUnitBall)
open Manifold.Orientation (euclidean)
open Set Function Filter Metric Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {E : Type*} [TopologicalSpace E] {G : Type*} [Group G] [MulAction G E]

open scoped Classical in
/-- Lifts of the discs, the spheres, the fresh sphere and the new disc of a tubing: the double
point lies on the sheet `X`, the end of the arc on the sheet `1`, and the new lift consists of
that of `a` and the translate by `X` of that of the fresh sphere, whose counts are those of a dual
sphere of `c` on the sheet `1`. -/
structure IsLiftedTubing (o : Manifold.Orientation (𝓡∂ 4) M) (p : E → M) (f : ι → Plane → M)
    (g : ι → TwoSphere → M) (k : TwoSphere → M) (a c : ι) (x x' x'' : Plane) (y₀ : TwoSphere)
    (f' : Plane → M) (Cx inner : Set Plane) (j : Plane → TwoSphere) (fl : ι → Plane → E)
    (gl : ι → TwoSphere → E) (kl : TwoSphere → E) (fl' : Plane → E) (X : G) : Prop where
  /-- The lifts of the discs are continuous. -/
  continuousOn : ∀ d, ContinuousOn (fl d) (closedBall 0 1)
  /-- They are lifts. -/
  lift : ∀ d, ∀ z ∈ closedBall (0 : Plane) 1, p (fl d z) = f d z
  /-- The lifts of the spheres are continuous. -/
  continuous_spheres : ∀ b, Continuous (gl b)
  /-- They are lifts. -/
  lift_spheres : ∀ b y, p (gl b y) = g b y
  /-- The lift of the fresh sphere is continuous. -/
  continuous_sphere : Continuous kl
  /-- It is a lift. -/
  lift_sphere : ∀ y, p (kl y) = k y
  /-- The lift of the new disc is continuous. -/
  continuousOn_new : ContinuousOn fl' (closedBall 0 1)
  /-- It is a lift. -/
  lift_new : ∀ z ∈ closedBall (0 : Plane) 1, p (fl' z) = f' z
  /-- Off the changed part it is the old lift. -/
  eq_old : ∀ z ∉ Cx, fl' z = fl a z
  /-- On the part of the sphere it is the translate of the sphere. -/
  eq_sphere : ∀ z ∈ inner, fl' z = X • kl (j z)
  /-- The double point is on the sheet `X`. -/
  double : fl a x = X • fl c x'
  /-- The end of the arc is on the sheet `1`. -/
  meeting : fl c x'' = kl y₀
  /-- The sphere has the counts of a dual sphere with the discs. -/
  disc_count : ∀ d (y : G), sheetNumber (euclidean 2) (sphereOrientation 2) o (f d ∘ univUnitBall) k
      (fl d ∘ univUnitBall) kl y =
    if d = c ∧ y = 1 then 1 else 0
  /-- It has none with the spheres. -/
  sphere_count : ∀ b (y : G), sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (g b) k
      (gl b) kl y = 0
  /-- It has none with itself. -/
  self_count : ∀ y : G, sheetNumber (sphereOrientation 2) (sphereOrientation 2) o k k kl kl y = 0

variable {o : Manifold.Orientation (𝓡∂ 4) M} {f : ι → Plane → M} {F : ι → Plane × Plane → M}
  {g : ι → TwoSphere → M} {T : ι → TwoSphere × Plane → M} {k : TwoSphere → M} {a c : ι}
  {x x' x'' : Plane} {y₀ : TwoSphere} {f' : Plane → M} {Cx inner : Set Plane}
  {Ck : Set TwoSphere} {j : Plane → TwoSphere} {p : E → M} {fl : ι → Plane → E}
  {gl : ι → TwoSphere → E} {kl : TwoSphere → E} {fl' : Plane → E} {X : G}

namespace IsLiftedTubing

section Charted

variable [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) ∞ E]
  (L : IsLiftedTubing o p f g k a c x x' x'' y₀ f' Cx inner j fl gl kl fl' X)
  (h : IsTubing o f F g T k a c x x' x'' y₀ f' Cx inner Ck j)
  (hp : IsQuotientCoveringMap p G) (hd : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ p)
  {hc : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 p} {hb : ∀ e, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) p e)}

omit [IsManifold (𝓡∂ 4) ∞ E] in
include L h hp hd in
/-- The translated lifts of the old discs are differentiable inside. -/
theorem mdiff_disc (d : ι) (y : G) {z : Plane} (hz : z ∈ ball (0 : Plane) 1) :
    MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun w => y • fl d w) z :=
  mdifferentiableAt_lift hd
    (((hp.continuous_const_smul y).comp_continuousOn (L.continuousOn d)).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall))
    (h.mdiff_disc d hz) (eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw =>
      (hp.map_smul y).trans (L.lift d w (ball_subset_closedBall hw)))

omit [IsManifold (𝓡∂ 4) ∞ E] in
include L h hp hd in
/-- The translated lifts of the new disc are differentiable inside. -/
theorem mdiff_new (y : G) {z : Plane} (hz : z ∈ ball (0 : Plane) 1) :
    MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun w => y • fl' w) z :=
  mdifferentiableAt_lift hd
    (((hp.continuous_const_smul y).comp_continuousOn L.continuousOn_new).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall))
    (h.mdifferentiableAt z hz) (eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw =>
      (hp.map_smul y).trans (L.lift_new w (ball_subset_closedBall hw)))

omit [IsManifold (𝓡∂ 4) ∞ E] in
include L h hp hd in
/-- The translated lift of the fresh sphere is smooth. -/
theorem contMDiff_sphere (y : G) : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ fun u => y • kl u :=
  (hd.contMDiff_comp_iff_left (f := fun u => y • kl u)
    ((hp.continuous_const_smul y).comp L.continuous_sphere)).1 (by
      rw [show (p ∘ fun u => y • kl u) = k from
        funext fun u => (hp.map_smul y).trans (L.lift_sphere u)]
      exact h.fresh.contMDiff)

omit [IsManifold (𝓡∂ 4) ∞ E] in
include L h hp hd in
/-- The translated lifts of the spheres are differentiable. -/
theorem mdiff_spheres (b : ι) (y : G) (u : TwoSphere) :
    MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun u => y • gl b u) u :=
  mdifferentiableAt_lift hd
    ((hp.continuous_const_smul y).comp (L.continuous_spheres b)).continuousAt
    (h.mdiff_spheres b u) (Eventually.of_forall fun v => (hp.map_smul y).trans (L.lift_spheres b v))

include hp in
omit [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
  [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) ∞ E] in
/-- Two translates of one point lie on one sheet only. -/
theorem eq_of_smul_eq {y y' : G} {e : E} (he : y • e = y' • e) : y = y' := by
  have := hp.isCancelSMul
  exact IsCancelSMul.right_cancel _ _ _ he

/-- The sign in the covering at a common point is that downstairs. -/
theorem sign_lift {A B : Type} [TopologicalSpace A] [ChartedSpace Plane A]
    [IsManifold (𝓡 2) ∞ A] [TopologicalSpace B] [ChartedSpace Plane B] [IsManifold (𝓡 2) ∞ B]
    {oA : Manifold.Orientation (𝓡 2) A} {oB : Manifold.Orientation (𝓡 2) B}
    {φ : A → E} {ψ : B → E} {φ₀ : A → M} {ψ₀ : B → M} {q : A} {r : B}
    (hφ : MDifferentiableAt (𝓡 2) (𝓡∂ 4) φ q) (hψ : MDifferentiableAt (𝓡 2) (𝓡∂ 4) ψ r)
    (hφ₀ : ∀ᶠ z in 𝓝 q, p (φ z) = φ₀ z) (hψ₀ : ∀ᶠ z in 𝓝 r, p (ψ z) = ψ₀ z) (he : φ q = ψ r) :
    intersectionSign oA oB (o.comap p hc hb) φ ψ q r = intersectionSign oA oB o φ₀ ψ₀ q r := by
  have hev : Even (finrank ℝ Plane * finrank ℝ Plane) := ⟨2, by simp⟩
  rw [intersectionSign_comap_of_eq o hc hb he hφ hψ,
    Manifold.intersectionSign_congr_of_eventuallyEq (f := p ∘ φ) (f' := φ₀) hφ₀,
    ← intersectionSign_comm (oA := oA) (oB := oB) hev φ₀ (p ∘ ψ) q r,
    ← intersectionSign_comm (oA := oA) (oB := oB) hev φ₀ ψ₀ q r]
  exact Manifold.intersectionSign_congr_of_eventuallyEq hψ₀

/-- A sign in the covering gives a sign downstairs. -/
theorem sign_lift_ne_zero {A B : Type} [TopologicalSpace A] [ChartedSpace Plane A]
    [IsManifold (𝓡 2) ∞ A] [TopologicalSpace B] [ChartedSpace Plane B] [IsManifold (𝓡 2) ∞ B]
    {oA : Manifold.Orientation (𝓡 2) A} {oB : Manifold.Orientation (𝓡 2) B}
    {φ : A → E} {ψ : B → E} {φ₀ : A → M} {ψ₀ : B → M} {q : A} {r : B}
    (hφ : MDifferentiableAt (𝓡 2) (𝓡∂ 4) φ q) (hψ : MDifferentiableAt (𝓡 2) (𝓡∂ 4) ψ r)
    (hφ₀ : ∀ᶠ z in 𝓝 q, p (φ z) = φ₀ z) (hψ₀ : ∀ᶠ z in 𝓝 r, p (ψ z) = ψ₀ z)
    (hs : intersectionSign oA oB (o.comap p hc hb) φ ψ q r ≠ 0) :
    intersectionSign oA oB o φ₀ ψ₀ q r ≠ 0 := by
  rw [← sign_lift hφ hψ hφ₀ hψ₀ (intersectionSign_ne_zero_iff.1 hs).1]
  exact hs

include L hp in
omit [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) ∞ E] in
/-- Near an inner point of the disc the translated lift lies over the disc. -/
theorem eventually_lift (d : ι) (y : G) {z : Plane} (hz : z ∈ ball (0 : Plane) 1) :
    ∀ᶠ w in 𝓝 z, p (y • fl d w) = f d w :=
  eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw =>
    (hp.map_smul y).trans (L.lift d w (ball_subset_closedBall hw))

include L hp in
omit [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) ∞ E] in
/-- The translated lift of the sphere lies over the sphere. -/
theorem eventually_lift_sphere (y : G) (u : TwoSphere) : ∀ᶠ v in 𝓝 u, p (y • kl v) = k v :=
  Eventually.of_forall fun v => (hp.map_smul y).trans (L.lift_sphere v)

omit [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) ∞ E] in
include L h hp in
/-- The parts of the translated lift of the new disc. -/
theorem parts (y : G) : IsTubedDisc (fun d z => y • fl d z) (fun b u => y • gl b u)
    (fun u => (y * X) • kl u) a (fun z => y • fl' z) Cx inner Ck j where
  isClosed := h.parts.isClosed
  subset_ball := h.parts.subset_ball
  eq_old := fun z hz => eventually_of_mem (h.parts.isClosed.isOpen_compl.mem_nhds hz) fun w hw =>
    congrArg (y • ·) (L.eq_old w hw)
  isOpen := h.parts.isOpen
  isPreconnected := h.parts.isPreconnected
  inner_subset := h.parts.inner_subset
  eq_sphere := fun z hz => ⟨eventually_of_mem (h.parts.isOpen.mem_nhds hz) fun w hw => by
    show y • fl' w = (y * X) • kl (j w)
    rw [L.eq_sphere w hw, mul_smul], (h.parts.eq_sphere z hz).2⟩
  bijOn := h.parts.bijOn
  injOn := fun z hz w hw he => by
    refine h.parts.injOn hz hw ?_
    have hcb : ∀ {u}, u ∈ Cx \ inner → u ∈ closedBall (0 : Plane) 1 := fun hu =>
      ball_subset_closedBall (h.parts.subset_ball hu.1)
    rw [← L.lift_new z (hcb hz), ← L.lift_new w (hcb hw), ← hp.map_smul y]
    exact (congrArg p he).trans (hp.map_smul y)
  neck_disc := fun z hz d w hw hdw he => by
    refine h.parts.neck_disc z hz d w hw hdw ?_
    rw [← L.lift_new z (ball_subset_closedBall (h.parts.subset_ball hz.1)), ← L.lift d w hw,
      ← hp.map_smul y]
    exact (congrArg p he).trans (hp.map_smul y)
  neck_sphere := fun z hz u hu he => by
    refine h.parts.neck_sphere z hz u hu ?_
    rw [← L.lift_new z (ball_subset_closedBall (h.parts.subset_ball hz.1)), ← L.lift_sphere u,
      ← hp.map_smul y]
    exact (congrArg p he).trans (hp.map_smul _)
  neck_spheres := fun z hz b u he => by
    refine h.parts.neck_spheres z hz b u ?_
    rw [← L.lift_new z (ball_subset_closedBall (h.parts.subset_ball hz.1)), ← L.lift_spheres b u,
      ← hp.map_smul y]
    exact (congrArg p he).trans (hp.map_smul _)

/-- Two signs of surfaces are symmetric. -/
theorem sign_comm {A B : Type} [TopologicalSpace A] [ChartedSpace Plane A]
    [IsManifold (𝓡 2) 1 A] [TopologicalSpace B] [ChartedSpace Plane B] [IsManifold (𝓡 2) 1 B]
    {oA : Manifold.Orientation (𝓡 2) A} {oB : Manifold.Orientation (𝓡 2) B}
    (φ : A → E) (ψ : B → E) (q : A) (r : B) :
    intersectionSign oB oA (o.comap p hc hb) ψ φ r q =
      intersectionSign oA oB (o.comap p hc hb) φ ψ q r :=
  intersectionSign_comm ⟨2, by simp⟩ φ ψ q r

/-- The signed pairs of two surfaces in either order. -/
theorem pairSum_comm {A B : Type} [TopologicalSpace A] [ChartedSpace Plane A]
    [IsManifold (𝓡 2) 1 A] [TopologicalSpace B] [ChartedSpace Plane B] [IsManifold (𝓡 2) 1 B]
    {oA : Manifold.Orientation (𝓡 2) A} {oB : Manifold.Orientation (𝓡 2) B}
    (φ : A → E) (ψ : B → E) (Y : Set A) (Z : Set B) :
    pairSum oB oA (o.comap p hc hb) ψ φ Z Y = pairSum oA oB (o.comap p hc hb) φ ψ Y Z :=
  pairSum_swap ⟨2, by simp⟩

variable (hc hb)

include L h hp hd

/-- Signed pairs of translated old discs are finitely many. -/
theorem finite_disc [T2Space M] [Finite ι] (d e : ι) (y y' : G) :
    {q : Plane × Plane | q ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1 ∧
      intersectionSign (euclidean 2) (euclidean 2) (o.comap p hc hb) (fun z => y • fl d z)
          (fun z => y' • fl e z)
        q.1 q.2 ≠ 0}.Finite :=
  (h.finite_disc d e).subset fun _ hq => ⟨hq.1, sign_lift_ne_zero (L.mdiff_disc h hp hd d y hq.1.1)
    (L.mdiff_disc h hp hd e y' hq.1.2) (L.eventually_lift hp d y hq.1.1)
    (L.eventually_lift hp e y' hq.1.2) hq.2⟩

omit hd in
/-- Signed pairs of translates of the sphere and an old disc are finitely many. -/
theorem finite_sphere_disc (e : ι) (y y' : G) :
    {q : TwoSphere × Plane | q ∈ (univ : Set TwoSphere) ×ˢ ball (0 : Plane) 1 ∧
      intersectionSign (sphereOrientation 2) (euclidean 2) (o.comap p hc hb) (fun u => y • kl u)
          (fun z => y' • fl e z)
        q.1 q.2 ≠ 0}.Finite :=
  ((h.fresh.disc_finite e).image Prod.swap).subset fun q hq => ⟨q.swap,
    ⟨ball_subset_closedBall hq.1.2, by
      have := congrArg p (intersectionSign_ne_zero_iff.1 hq.2).1
      rw [hp.map_smul, hp.map_smul, L.lift_sphere,
        L.lift e _ (ball_subset_closedBall hq.1.2)] at this
      exact this.symm⟩, q.swap_swap⟩

/-- Signed pairs of two translates of the sphere are finitely many. -/
theorem finite_sphere_sphere (y y' : G) :
    {q : TwoSphere × TwoSphere | q ∈ (univ : Set TwoSphere) ×ˢ (univ : Set TwoSphere) ∧
      intersectionSign (sphereOrientation 2) (sphereOrientation 2) (o.comap p hc hb)
          (fun u => y • kl u) (fun u => y' • kl u)
        q.1 q.2 ≠ 0}.Finite :=
  h.fresh.double_finite.subset fun q hq => by
    have hs := sign_lift_ne_zero ((L.contMDiff_sphere h hp hd y).mdifferentiableAt (by simp))
      ((L.contMDiff_sphere h hp hd y').mdifferentiableAt (by simp))
      (L.eventually_lift_sphere hp y q.1) (L.eventually_lift_sphere hp y' q.2) hq.2
    exact ⟨fun hh => hs (by rw [hh, intersectionSign_diag]),
      (intersectionSign_ne_zero_iff.1 hs).1⟩

/-- The counts of the old discs are those on the sheets. -/
theorem pairSum_old (d e : ι) (y y' : G) :
    pairSum (euclidean 2) (euclidean 2) (o.comap p hc hb) (fun z => y • fl d z)
        (fun z => y' • fl e z) (ball 0 1)
        (ball 0 1) =
      sheetNumber (euclidean 2) (euclidean 2) o (f d ∘ univUnitBall) (f e ∘ univUnitBall)
          (fl d ∘ univUnitBall) (fl e ∘ univUnitBall) (y⁻¹ * y') := by
  have hU : ∀ u, univUnitBall u ∈ closedBall (0 : Plane) 1 := fun u =>
    ball_subset_closedBall (bijOn_univUnitBall.mapsTo (mem_univ u))
  rw [← sheetNumber_smul_left (fl := fl d ∘ univUnitBall) y y',
    sheetNumber_eq_intersectionNumber (f := f d ∘ univUnitBall) (g := f e ∘ univUnitBall)
        (gl := fl e ∘ univUnitBall)
      (fl := fun u => y • (fl d ∘ univUnitBall) u) hp hc hb o
      (mdifferentiableAt_smul_lift hp hd (h.family.disc d) (L.continuousOn d) (L.lift d) y)
      (fun y b => mdifferentiableAt_smul_lift hp hd (h.family.disc e) (L.continuousOn e)
        (L.lift e) y b) (fun u => (hp.map_smul y).trans (L.lift d _ (hU u)))
      (fun u => L.lift e _ (hU u)) y']
  exact (intersectionNumber_comp_comp_univUnitBall
    (fun z hz => L.mdiff_disc h hp hd d y hz) (fun z hz => L.mdiff_disc h hp hd e y' hz)).symm

open scoped Classical in
/-- The removed disc meets a translate with the sign of the double point on its sheet only. -/
theorem pairSum_left (e : ι) (y y' : G) :
    pairSum (euclidean 2) (euclidean 2) (o.comap p hc hb) (fun z => y • fl a z)
        (fun z => y' • fl e z) {x} (ball 0 1) =
      if e = c ∧ y * X = y' then intersectionSign (euclidean 2) (euclidean 2) o (f a) (f c) x x'
          else 0 := by
  have hxb : x ∈ ball (0 : Plane) 1 := h.parts.subset_ball h.mem_left
  have key : ∀ w ∈ ball (0 : Plane) 1,
      intersectionSign (euclidean 2) (euclidean 2) (o.comap p hc hb) (fun z => y • fl a z)
          (fun z => y' • fl e z) x w
          ≠ 0 →
        e = c ∧ w = x' ∧ y * X = y' := fun w hw hs => by
    have hs' := sign_lift_ne_zero (L.mdiff_disc h hp hd a y hxb) (L.mdiff_disc h hp hd e y' hw)
      (L.eventually_lift hp a y hxb) (L.eventually_lift hp e y' hw) hs
    rcases h.eq_or_eq_of_double (ball_subset_closedBall hw)
      (intersectionSign_ne_zero_iff.1 hs').1.symm with hh | hh
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
      exact absurd (intersectionSign_diag _ _) hs'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
      have he := (intersectionSign_ne_zero_iff.1 hs).1
      simp only [L.double, smul_smul] at he
      exact ⟨rfl, rfl, eq_of_smul_eq hp he⟩
  split_ifs with hec
  · obtain ⟨rfl, rfl⟩ := hec
    rw [pairSum_singleton (fun w hw hs => (key w hw hs).2.1) h.other_mem_ball]
    exact sign_lift (L.mdiff_disc h hp hd a y hxb) (L.mdiff_disc h hp hd e _ h.other_mem_ball)
      (L.eventually_lift hp a y hxb) (L.eventually_lift hp e _ h.other_mem_ball)
      (by simp only [L.double, smul_smul])
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun q hq => ?_
    rw [mem_singleton_iff.1 hq.1]
    by_contra hs
    exact hec ⟨(key q.2 hq.2 hs).1, (key q.2 hq.2 hs).2.2⟩

open scoped Classical in
/-- The removed disc of the sphere meets a translate on the sheet of the arc only, positively. -/
theorem pairSum_right (e : ι) (y y' : G) :
    pairSum (sphereOrientation 2) (euclidean 2) (o.comap p hc hb) (fun u => y • kl u)
        (fun z => y' • fl e z) {y₀} (ball 0 1) =
      if e = c ∧ y = y' then 1 else 0 := by
  have key : ∀ w ∈ ball (0 : Plane) 1, y • kl y₀ = y' • fl e w → e = c ∧ w = x'' ∧ y = y' :=
    fun w hw he => by
      have hM := congrArg p he
      rw [hp.map_smul, hp.map_smul, L.lift_sphere, L.lift e w (ball_subset_closedBall hw)] at hM
      obtain ⟨rfl, rfl⟩ := h.fresh.disc_double y₀ e w (ball_subset_closedBall hw) c x'' h.mem_end
        hM.symm h.meeting
      rw [← L.meeting] at he
      exact ⟨rfl, rfl, eq_of_smul_eq hp he⟩
  split_ifs with hec
  · obtain ⟨rfl, rfl⟩ := hec
    rw [pairSum_singleton (f := fun u => y • kl u) (g := fun z => y • fl e z) (a := y₀) (b := x'')
      (fun w hw hs => (key w hw (intersectionSign_ne_zero_iff.1 hs).1).2.1)
      h.end_mem_ball, sign_lift (φ := fun u => y • kl u) (ψ := fun z => y • fl e z)
        ((L.contMDiff_sphere h hp hd y).mdifferentiableAt (by simp))
        (L.mdiff_disc h hp hd e y h.end_mem_ball) (L.eventually_lift_sphere hp y y₀)
        (L.eventually_lift hp e y h.end_mem_ball) (congrArg (y • ·) L.meeting.symm),
      IsTubing.sign_comm (f e) k]
    exact h.positive
  · exact pairSum_eq_zero fun u hu w hw he => by
      obtain ⟨h1, -, h3⟩ := key w hw (by rw [← mem_singleton_iff.1 hu]; exact he)
      exact hec ⟨h1, h3⟩

open scoped Classical in
/-- The sphere less its disc has no count with any translate of an old disc. -/
theorem pairSum_sphere_disc (e : ι) (y y' : G) :
    pairSum (sphereOrientation 2) (euclidean 2) (o.comap p hc hb) (fun u => y • kl u)
        (fun z => y' • fl e z) Ckᶜ (ball 0 1) =
      0 := by
  have hU : ∀ u, univUnitBall u ∈ closedBall (0 : Plane) 1 := fun u =>
    ball_subset_closedBall (bijOn_univUnitBall.mapsTo (mem_univ u))
  have hk : ∀ y : G, ∀ u, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun u => y • kl u) u := fun y u =>
    (L.contMDiff_sphere h hp hd y).mdifferentiableAt (by simp)
  have hsheet := sheetNumber_eq_intersectionNumber (oA := (euclidean 2))
      (oB := (sphereOrientation 2)) (f := f e ∘ univUnitBall) (g := k)
    (fl := fun u => y' • (fl e ∘ univUnitBall) u) hp hc hb o
    (mdifferentiableAt_smul_lift hp hd (h.family.disc e) (L.continuousOn e) (L.lift e) y') hk
    (fun u => (hp.map_smul y').trans (L.lift e _ (hU u))) L.lift_sphere y
  rw [compl_eq_univ_sdiff, pairSum_diff (mem_univ y₀) h.mem_sphere
      (fun u hu w hw hs => by_contra fun hne => (h.only_right u hu hne).1 e w
        (ball_subset_closedBall hw) (intersectionSign_ne_zero_iff.1 (sign_lift_ne_zero (hk y u)
          (L.mdiff_disc h hp hd e y' hw) (L.eventually_lift_sphere hp y u)
          (L.eventually_lift hp e y' hw) hs)).1.symm)
      (L.finite_sphere_disc h hp hc hb e y y'), L.pairSum_right h hp hd hc hb e y y',
    pairSum_comm, ← intersectionNumber_comp_univUnitBall
      (fun z hz => L.mdiff_disc h hp hd e y' hz) (hk y)]
  refine (congrArg (· - _) (hsheet.symm.trans ?_)).trans (sub_self _)
  rw [sheetNumber_smul_left (fl := fl e ∘ univUnitBall), L.disc_count e (y'⁻¹ * y)]
  simp only [inv_mul_eq_one, eq_comm (a := y') (b := y)]

open scoped Classical in
/-- An old disc less the removed disc has the old count less the double point. -/
theorem pairSum_disc_disc [T2Space M] [Finite ι] (e : ι) (y y' : G) :
    pairSum (euclidean 2) (euclidean 2) (o.comap p hc hb) (fun z => y • fl a z)
        (fun z => y' • fl e z) (ball 0 1 \ Cx)
        (ball 0 1) =
      sheetNumber (euclidean 2) (euclidean 2) o (f a ∘ univUnitBall) (f e ∘ univUnitBall)
          (fl a ∘ univUnitBall) (fl e ∘ univUnitBall) (y⁻¹ * y') -
        if e = c ∧ y * X = y' then intersectionSign (euclidean 2) (euclidean 2) o (f a) (f c) x x'
            else 0 := by
  rw [← L.pairSum_old h hp hd hc hb a e y y', ← L.pairSum_left h hp hd hc hb e y y']
  exact pairSum_diff (h.parts.subset_ball h.mem_left) h.mem_left
    (fun z hz w hw hs => by_contra fun hne => by
      have hzb := h.parts.subset_ball hz
      have hs' := sign_lift_ne_zero (L.mdiff_disc h hp hd a y hzb)
        (L.mdiff_disc h hp hd e y' hw) (L.eventually_lift hp a y hzb)
        (L.eventually_lift hp e y' hw) hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((h.only_left z hz hne).1 e w (ball_subset_closedBall hw)
        (intersectionSign_ne_zero_iff.1 hs').1.symm)
      exact hs' (intersectionSign_diag _ _)) (L.finite_disc h hp hd hc hb a e y y')

open scoped Classical in
/-- The count of a translate of the new disc with one of an unchanged disc. -/
theorem pairSum_new_old [T2Space M] [Finite ι] {e : ι} (hea : e ≠ a) (y y' : G) :
    pairSum (euclidean 2) (euclidean 2) (o.comap p hc hb) (fun z => y • fl' z)
        (fun z => y' • fl e z) (ball 0 1)
        (ball 0 1) =
      sheetNumber (euclidean 2) (euclidean 2) o (f a ∘ univUnitBall) (f e ∘ univUnitBall)
          (fl a ∘ univUnitBall) (fl e ∘ univUnitBall) (y⁻¹ * y') -
        if e = c ∧ y * X = y' then intersectionSign (euclidean 2) (euclidean 2) o (f a) (f c) x x'
            else 0 := by
  have hpy := L.parts h hp y
  obtain ⟨ε, -, hsign⟩ := hpy.exists_sign (o := o.comap p hc hb)
    (L.contMDiff_sphere h hp hd (y * X))
  rw [hpy.pairSum_eq
      (fun z hz w hw => hsign (euclidean 2) _ z hz w (L.mdiff_disc h hp hd e y' hw))
      (fun z hz w hw => intersectionSign_of_ne fun he => by
        refine h.parts.neck_disc z hz e w (ball_subset_closedBall hw) (Or.inl hea) ?_
        have hM := congrArg p he
        rwa [hp.map_smul, hp.map_smul, L.lift e w (ball_subset_closedBall hw),
          L.lift_new z (ball_subset_closedBall (h.parts.subset_ball hz.1))] at hM)
      ((L.finite_disc h hp hd hc hb a e y y').subset fun q hq =>
        ⟨⟨hq.1.1.1, hq.1.2⟩, hq.2⟩)
      ((L.finite_sphere_disc h hp hc hb e (y * X) y').subset fun q hq =>
        ⟨⟨mem_univ _, hq.1.2⟩, hq.2⟩),
    L.pairSum_sphere_disc h hp hd hc hb e (y * X) y', L.pairSum_disc_disc h hp hd hc hb e y y',
    mul_zero, add_zero]

/-- The disc less the removed disc has no count with the sphere less its disc. -/
theorem pairSum_disc_sphere (y y' : G) :
    pairSum (euclidean 2) (sphereOrientation 2) (o.comap p hc hb) (fun z => y • fl a z)
        (fun u => y' • kl u) (ball 0 1 \ Cx)
      Ckᶜ = 0 := by
  have hxb : x ∈ ball (0 : Plane) 1 := h.parts.subset_ball h.mem_left
  rw [pairSum_diff hxb h.mem_left (fun z hz u _ hs => by_contra fun hne =>
      (h.only_left z hz hne).2.2 u (intersectionSign_ne_zero_iff.1 (sign_lift_ne_zero
        (L.mdiff_disc h hp hd a y (h.parts.subset_ball hz))
        ((L.contMDiff_sphere h hp hd y').mdifferentiableAt (by simp))
        (L.eventually_lift hp a y (h.parts.subset_ball hz))
        (L.eventually_lift_sphere hp y' u) hs)).1.symm)
      (((L.finite_sphere_disc h hp hc hb a y' y).image Prod.swap).subset fun q hq =>
        ⟨q.swap, ⟨⟨mem_univ _, hq.1.1⟩, by
            rw [Prod.fst_swap, Prod.snd_swap, sign_comm]; exact hq.2⟩,
          q.swap_swap⟩),
    ← pairSum_comm, L.pairSum_sphere_disc h hp hd hc hb a y' y,
    pairSum_eq_zero (X := {x}) fun z hz u _ he => ?_, sub_self]
  rw [mem_singleton_iff.1 hz] at he
  have hM := congrArg p he
  rw [hp.map_smul, hp.map_smul, L.lift_sphere, L.lift a x (ball_subset_closedBall hxb)] at hM
  exact h.sphere_ne_double u hM.symm

/-- The sphere less its disc has no count with itself on any sheet. -/
theorem pairSum_sphere_sphere (y y' : G) :
    pairSum (sphereOrientation 2) (sphereOrientation 2) (o.comap p hc hb) (fun u => y • kl u)
        (fun u => y' • kl u) Ckᶜ Ckᶜ = 0 := by
  have hk : ∀ y : G, ∀ u, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun u => y • kl u) u := fun y u =>
    (L.contMDiff_sphere h hp hd y).mdifferentiableAt (by simp)
  have hdown : ∀ (y y' : G) u v,
      intersectionSign (sphereOrientation 2) (sphereOrientation 2) (o.comap p hc hb)
          (fun u => y • kl u) (fun u => y' • kl u) u v ≠ 0 →
        intersectionSign (sphereOrientation 2) (sphereOrientation 2) o k k u v ≠ 0 := fun y y' u v
            hs =>
    sign_lift_ne_zero (hk y u) (hk y' v) (L.eventually_lift_sphere hp y u)
      (L.eventually_lift_sphere hp y' v) hs
  have hky : ∀ u ∈ Ck, ∀ v, intersectionSign (sphereOrientation 2) (sphereOrientation 2) o k k u v ≠
      0 → u = y₀ := fun u hu v hs =>
    by_contra fun hne => hs (by
      rw [(h.only_right u hu hne).2.2 v (intersectionSign_ne_zero_iff.1 hs).1.symm,
        intersectionSign_diag])
  have h0 : ∀ (y y' : G) (Y : Set TwoSphere),
      pairSum (sphereOrientation 2) (sphereOrientation 2) (o.comap p hc hb) (fun u => y • kl u)
          (fun u => y' • kl u) {y₀} Y = 0 :=
    fun y y' Y => finsum_mem_eq_zero_of_forall_eq_zero fun q hq => by
      rw [mem_singleton_iff.1 hq.1]
      by_contra hs
      have hs' := hdown y y' _ _ hs
      by_cases he : q.2 = y₀
      · exact hs' (by rw [he, intersectionSign_diag])
      · exact h.fresh.double_disc y₀ q.2 (Ne.symm he) (intersectionSign_ne_zero_iff.1 hs').1 c x''
          h.mem_end h.meeting
  have h1 : ∀ (y y' : G) (Y : Set TwoSphere),
      pairSum (sphereOrientation 2) (sphereOrientation 2) (o.comap p hc hb) (fun u => y • kl u)
          (fun u => y' • kl u) Ckᶜ Y =
        pairSum (sphereOrientation 2) (sphereOrientation 2) (o.comap p hc hb) (fun u => y • kl u)
            (fun u => y' • kl u) univ Y :=
    fun y y' Y => by
      rw [compl_eq_univ_sdiff, pairSum_diff (mem_univ y₀) h.mem_sphere
          (fun u hu v _ hs => hky u hu v (hdown y y' u v hs))
          ((L.finite_sphere_sphere h hp hd hc hb y y').subset fun q hq =>
            ⟨⟨mem_univ _, mem_univ _⟩, hq.2⟩), h0, sub_zero]
  rw [h1 y y', ← pairSum_comm, h1 y' y, pairSum_univ,
    ← sheetNumber_eq_intersectionNumber (f := k) (g := k) (gl := kl) (fl := fun u => y' • kl u)
      hp hc hb o (hk y') hk (fun u => (hp.map_smul y').trans (L.lift_sphere u)) L.lift_sphere y,
    sheetNumber_smul_left]
  exact L.self_count _

open scoped Classical in
/-- An old disc less the removed disc against another translate of itself less it. -/
theorem pairSum_self_parts [T2Space M] [Finite ι] (y y' : G) :
    pairSum (euclidean 2) (euclidean 2) (o.comap p hc hb) (fun z => y • fl a z)
        (fun z => y' • fl a z) (ball 0 1 \ Cx)
        (ball 0 1 \ Cx) =
      sheetNumber (euclidean 2) (euclidean 2) o (f a ∘ univUnitBall) (f a ∘ univUnitBall)
          (fl a ∘ univUnitBall) (fl a ∘ univUnitBall) (y⁻¹ * y') -
        ((if a = c ∧ y * X = y' then 1 else 0) + if a = c ∧ y' * X = y then 1 else 0) *
          intersectionSign (euclidean 2) (euclidean 2) o (f a) (f c) x x' := by
  have hxb : x ∈ ball (0 : Plane) 1 := h.parts.subset_ball h.mem_left
  have hx' : pairSum (euclidean 2) (euclidean 2) (o.comap p hc hb) (fun z => y • fl a z)
      (fun z => y' • fl a z) {x}
      (ball 0 1 \ Cx) =
        if a = c ∧ y * X = y' then intersectionSign (euclidean 2) (euclidean 2) o (f a) (f c) x x'
            else 0 := by
    rw [← L.pairSum_left h hp hd hc hb a y y']
    refine finsum_mem_inter_support_eq' _ _ _ fun q hq => ?_
    simp only [mem_prod, mem_singleton_iff]
    refine ⟨fun hh => ⟨hh.1, hh.2.1⟩, fun hh => ⟨hh.1, hh.2, fun hC => ?_⟩⟩
    rw [Function.mem_support, hh.1] at hq
    have hs' := sign_lift_ne_zero (L.mdiff_disc h hp hd a y hxb)
      (L.mdiff_disc h hp hd a y' hh.2) (L.eventually_lift hp a y hxb)
      (L.eventually_lift hp a y' hh.2) hq
    have he := (intersectionSign_ne_zero_iff.1 hs').1
    by_cases hne : q.2 = x
    · exact hs' (by rw [hne, intersectionSign_diag])
    · exact hne (congrArg Prod.snd ((h.only_left q.2 hC hne).1 a x (ball_subset_closedBall hxb)
        he)).symm
  rw [pairSum_diff hxb h.mem_left (fun z hz w hw hs => by_contra fun hne => by
      have hzb := h.parts.subset_ball hz
      have hs' := sign_lift_ne_zero (L.mdiff_disc h hp hd a y hzb)
        (L.mdiff_disc h hp hd a y' hw.1) (L.eventually_lift hp a y hzb)
        (L.eventually_lift hp a y' hw.1) hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj ((h.only_left z hz hne).1 a w
        (ball_subset_closedBall hw.1) (intersectionSign_ne_zero_iff.1 hs').1.symm)
      exact hs' (intersectionSign_diag _ _))
      ((L.finite_disc h hp hd hc hb a a y y').subset fun q hq => ⟨⟨hq.1.1, hq.1.2.1⟩, hq.2⟩),
    hx', ← pairSum_comm, L.pairSum_disc_disc h hp hd hc hb a y' y,
    ← L.pairSum_old h hp hd hc hb a a y' y, pairSum_comm, L.pairSum_old h hp hd hc hb a a y y']
  split_ifs <;> ring

open scoped Classical in
/-- The count of two translates of the new disc. -/
theorem pairSum_new_new [T2Space M] [Finite ι] (y y' : G) :
    pairSum (euclidean 2) (euclidean 2) (o.comap p hc hb) (fun z => y • fl' z) (fun z => y' • fl' z)
        (ball 0 1)
        (ball 0 1) =
      sheetNumber (euclidean 2) (euclidean 2) o (f a ∘ univUnitBall) (f a ∘ univUnitBall)
          (fl a ∘ univUnitBall) (fl a ∘ univUnitBall) (y⁻¹ * y') -
        ((if a = c ∧ y * X = y' then 1 else 0) + if a = c ∧ y' * X = y then 1 else 0) *
          intersectionSign (euclidean 2) (euclidean 2) o (f a) (f c) x x' := by
  have hpy := L.parts h hp y
  have hpy' := L.parts h hp y'
  obtain ⟨ε, -, hsign⟩ := hpy.exists_sign (o := o.comap p hc hb)
    (L.contMDiff_sphere h hp hd (y * X))
  obtain ⟨ε', -, hsign'⟩ := hpy'.exists_sign (o := o.comap p hc hb)
    (L.contMDiff_sphere h hp hd (y' * X))
  set A' : Set Plane := ball 0 1 \ Cx
  have hmk : ∀ y : G, ∀ u, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun u => y • kl u) u := fun y u =>
    (L.contMDiff_sphere h hp hd y).mdifferentiableAt (by simp)
  -- the second disc against the two parts of the first
  have hneckA : ∀ z ∈ Cx \ inner, ∀ w ∈ A', intersectionSign (euclidean 2) (euclidean 2)
      (o.comap p hc hb)
      (fun z => y' • fl' z) (fun z => y • fl a z) z w = 0 := fun z hz w hw =>
    intersectionSign_of_ne fun he => by
      refine h.parts.neck_disc z hz a w (ball_subset_closedBall hw.1) (Or.inr hw.2) ?_
      have hM := congrArg p he
      rwa [hp.map_smul, hp.map_smul, L.lift a w (ball_subset_closedBall hw.1),
        L.lift_new z (ball_subset_closedBall (h.parts.subset_ball hz.1))] at hM
  have hneckK : ∀ z ∈ Cx \ inner, ∀ u ∈ Ckᶜ, intersectionSign (euclidean 2) (sphereOrientation 2)
      (o.comap p hc hb)
      (fun z => y' • fl' z) (fun u => (y * X) • kl u) z u = 0 := fun z hz u hu =>
    intersectionSign_of_ne fun he => by
      refine h.parts.neck_sphere z hz u hu ?_
      have hM := congrArg p he
      rwa [hp.map_smul, hp.map_smul, L.lift_sphere,
        L.lift_new z (ball_subset_closedBall (h.parts.subset_ball hz.1))] at hM
  have hsA : ∀ z ∈ inner, ∀ w ∈ A', intersectionSign (euclidean 2) (euclidean 2) (o.comap p hc hb)
      (fun z => y' • fl' z) (fun z => y • fl a z) z w = ε' * intersectionSign (sphereOrientation 2)
          (euclidean 2)
        (o.comap p hc hb) (fun u => (y' * X) • kl u) (fun z => y • fl a z) (j z) w :=
    fun z hz w hw => hsign' (euclidean 2) _ z hz w (L.mdiff_disc h hp hd a y hw.1)
  have hsK : ∀ z ∈ inner, ∀ u ∈ Ckᶜ, intersectionSign (euclidean 2) (sphereOrientation 2)
      (o.comap p hc hb)
      (fun z => y' • fl' z) (fun u => (y * X) • kl u) z u = ε' * intersectionSign
          (sphereOrientation 2) (sphereOrientation 2)
        (o.comap p hc hb) (fun u => (y' * X) • kl u) (fun u => (y * X) • kl u) (j z) u :=
    fun z hz u _ => hsign' (sphereOrientation 2) _ z hz u (hmk _ u)
  have hfA : {q : Plane × Plane | q ∈ A' ×ˢ A' ∧ intersectionSign (euclidean 2) (euclidean 2)
      (o.comap p hc hb)
      (fun z => y' • fl a z) (fun z => y • fl a z) q.1 q.2 ≠ 0}.Finite :=
    (L.finite_disc h hp hd hc hb a a y' y).subset fun q hq => ⟨⟨hq.1.1.1, hq.1.2.1⟩, hq.2⟩
  have hkA : {q : TwoSphere × Plane | q ∈ Ckᶜ ×ˢ A' ∧ intersectionSign (sphereOrientation 2)
      (euclidean 2) (o.comap p hc hb)
      (fun u => (y' * X) • kl u) (fun z => y • fl a z) q.1 q.2 ≠ 0}.Finite :=
    (L.finite_sphere_disc h hp hc hb a (y' * X) y).subset fun q hq =>
      ⟨⟨mem_univ _, hq.1.2.1⟩, hq.2⟩
  have hfK : {q : Plane × TwoSphere | q ∈ A' ×ˢ Ckᶜ ∧ intersectionSign (euclidean 2)
      (sphereOrientation 2) (o.comap p hc hb)
      (fun z => y' • fl a z) (fun u => (y * X) • kl u) q.1 q.2 ≠ 0}.Finite :=
    ((L.finite_sphere_disc h hp hc hb a (y * X) y').image Prod.swap).subset fun q hq =>
      ⟨q.swap, ⟨⟨mem_univ _, hq.1.1.1⟩, by
          rw [Prod.fst_swap, Prod.snd_swap, sign_comm]; exact hq.2⟩,
        q.swap_swap⟩
  have hkK : {q : TwoSphere × TwoSphere | q ∈ Ckᶜ ×ˢ Ckᶜ ∧ intersectionSign (sphereOrientation 2)
      (sphereOrientation 2)
      (o.comap p hc hb) (fun u => (y' * X) • kl u) (fun u => (y * X) • kl u) q.1 q.2 ≠ 0}.Finite :=
    (L.finite_sphere_sphere h hp hd hc hb (y' * X) (y * X)).subset fun q hq =>
      ⟨⟨mem_univ _, mem_univ _⟩, hq.2⟩
  rw [hpy.pairSum_eq (fun z hz w hw => hsign (euclidean 2) _ z hz w (L.mdiff_new h hp hd y' hw))
      (fun z hz w hw => ?_) ?_ ?_,
    ← pairSum_comm, hpy'.pairSum_eq hsA hneckA hfA hkA,
    pairSum_comm (φ := fun w => y' • fl' w), hpy'.pairSum_eq hsK hneckK hfK hkK,
    L.pairSum_disc_sphere h hp hd hc hb y' (y * X), L.pairSum_sphere_sphere h hp hd hc hb,
    pairSum_comm (φ := fun z => y • fl a z), pairSum_comm (φ := fun z => y • fl a z),
    L.pairSum_disc_sphere h hp hd hc hb y (y' * X), L.pairSum_self_parts h hp hd hc hb y y']
  · ring
  · refine ((hpy'.finite_pairs hsA hneckA hfA hkA).image Prod.swap).subset fun q hq =>
      ⟨q.swap, ⟨⟨hq.1.2, hq.1.1⟩, ?_⟩, q.swap_swap⟩
    rw [Prod.fst_swap, Prod.snd_swap, sign_comm]
    exact hq.2
  · refine ((hpy'.finite_pairs hsK hneckK hfK hkK).image Prod.swap).subset fun q hq =>
      ⟨q.swap, ⟨⟨hq.1.2, hq.1.1⟩, ?_⟩, q.swap_swap⟩
    rw [Prod.fst_swap, Prod.snd_swap, sign_comm]
    exact hq.2
  · by_contra hs
    have hs' := sign_lift_ne_zero
      (φ₀ := f') (ψ₀ := f') (L.mdiff_new h hp hd y (h.parts.subset_ball hz.1))
      (L.mdiff_new h hp hd y' hw)
      (eventually_of_mem (isOpen_ball.mem_nhds (h.parts.subset_ball hz.1)) fun u hu =>
        (hp.map_smul y).trans (L.lift_new u (ball_subset_closedBall hu)))
      (eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu =>
        (hp.map_smul y').trans (L.lift_new u (ball_subset_closedBall hu))) hs
    exact hs' (by
      rw [h.parts.eq_of_neck hz (ball_subset_closedBall hw) (intersectionSign_ne_zero_iff.1 hs').1,
        intersectionSign_diag])

end Charted

open scoped Classical in
/-- **The counts of the discs drop by the sign of the double point on its sheet**, the others
stay. -/
theorem discCount [T2Space M] [Finite ι]
    (L : IsLiftedTubing o p f g k a c x x' x'' y₀ f' Cx inner j fl gl kl fl' X)
    (h : IsTubing o f F g T k a c x x' x'' y₀ f' Cx inner Ck j)
    (hp : IsQuotientCoveringMap p G) (d e : ι) (y : G) :
    sheetNumber (euclidean 2) (euclidean 2) o (update f a f' d ∘ univUnitBall)
        (update f a f' e ∘ univUnitBall) (update fl a fl' d ∘ univUnitBall)
        (update fl a fl' e ∘ univUnitBall) y =
      sheetNumber (euclidean 2) (euclidean 2) o (f d ∘ univUnitBall) (f e ∘ univUnitBall)
          (fl d ∘ univUnitBall) (fl e ∘ univUnitBall) y -
        ((if d = a ∧ e = c ∧ y = X then 1 else 0) + (if d = c ∧ e = a ∧ y = X⁻¹ then 1 else 0)) *
          intersectionSign (euclidean 2) (euclidean 2) o (f a) (f c) x x' := by
  have hloc := hp.isCoveringMap.isLocalHomeomorph
  let _ : ChartedSpace (EuclideanHalfSpace 4) E := hloc.pullbackChartedSpace
  have := hloc.isManifold_pullbackChartedSpace (𝓡∂ 4) ∞
  have hd' := hloc.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞
  have hc : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 p := hd'.contMDiff.of_le (by simp)
  have hb := IsLocalDiffeomorph.bijective_mfderiv hd'
  have hU : ∀ u, univUnitBall u ∈ ball (0 : Plane) 1 := fun u => bijOn_univUnitBall.mapsTo
      (mem_univ u)
  have hUc : ∀ u, univUnitBall u ∈ closedBall (0 : Plane) 1 := fun u => ball_subset_closedBall
      (hU u)
  have hfun : ∀ i z, z ∈ closedBall (0 : Plane) 1 →
      p (update fl a fl' i z) = update f a f' i z := fun i z hz => by
    by_cases hi : i = a
    · simp only [hi, update_self]
      exact L.lift_new z hz
    · simp only [update_of_ne hi]
      exact L.lift i z hz
  have hdiff : ∀ i (y : G), ∀ z ∈ ball (0 : Plane) 1,
      MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun w => y • update fl a fl' i w) z := fun i y z hz => by
    by_cases hi : i = a
    · simp only [hi, update_self]
      exact L.mdiff_new h hp hd' y hz
    · simp only [update_of_ne hi]
      exact L.mdiff_disc h hp hd' i y hz
  have hdiffU : ∀ i (y : G) u,
      MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun u => y • update fl a fl' i (univUnitBall u)) u := fun i y
          u =>
    MDifferentiableAt.comp (g := fun w => y • update fl a fl' i w) (f := univUnitBall) u
        (hdiff i y _ (hU u))
      ((OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable one_ne_zero
        u).mdifferentiableAt
  have hdiff1 : ∀ z ∈ ball (0 : Plane) 1,
      MDifferentiableAt (𝓡 2) (𝓡∂ 4) (update fl a fl' d) z := fun z hz => by
    simpa only [one_smul] using! hdiff d 1 z hz
  rw [sheetNumber_eq_intersectionNumber (f := update f a f' d ∘ univUnitBall)
      (g := update f a f' e ∘ univUnitBall)
      (fl := update fl a fl' d ∘ univUnitBall) (gl := update fl a fl' e ∘ univUnitBall) hp hc hb o
      (fun u => by simpa only [one_smul] using! hdiffU d 1 u) (fun y u => hdiffU e y u)
      (fun u => hfun d _ (hUc u)) (fun u => hfun e _ (hUc u)) y]
  refine (intersectionNumber_comp_comp_univUnitBall (g := fun w => y • update fl a fl' e w)
    hdiff1 (hdiff e y)).trans ?_
  have hone : ∀ i, (fun z => (1 : G) • fl i z) = fl i := fun i => funext fun z => one_smul G _
  have hone' : (fun z => (1 : G) • fl' z) = fl' := funext fun z => one_smul G _
  have hX : ∀ y : G, y * X = 1 ↔ y = X⁻¹ := fun y => mul_eq_one_iff_eq_inv
  by_cases hd : d = a <;> by_cases he : e = a
  · subst hd he
    simp only [update_self]
    have hh := L.pairSum_new_new h hp hd' hc hb (1 : G) y
    simp only [hone', one_mul, inv_one] at hh
    rw [hh]
    simp only [true_and, hX, eq_comm (a := X) (b := y)]
  · subst hd
    simp only [update_self, update_of_ne he]
    have hh := L.pairSum_new_old h hp hd' hc hb he (1 : G) y
    simp only [hone', one_mul, inv_one] at hh
    rw [hh]
    simp only [he, true_and, false_and, and_false, if_false, add_zero, eq_comm (a := X) (b := y)]
    split_ifs <;> ring
  · subst he
    simp only [update_self, update_of_ne hd]
    have hh := L.pairSum_new_old h hp hd' hc hb hd y (1 : G)
    simp only [hone, mul_one] at hh
    rw [← pairSum_comm, hh, sheetNumber_swap]
    simp only [inv_inv, hd, false_and, if_false, zero_add, true_and, hX]
    simp only [finrank_euclideanSpace_fin]
    split_ifs <;> ring
  · simp only [update_of_ne hd, update_of_ne he]
    have hh := L.pairSum_old h hp hd' hc hb d e (1 : G) y
    simp only [hone, one_mul, inv_one] at hh
    rw [hh]
    simp [hd, he]

open scoped Classical in
/-- **The counts with the spheres stay** on every sheet. -/
theorem sphereCount [T2Space M]
    (L : IsLiftedTubing o p f g k a c x x' x'' y₀ f' Cx inner j fl gl kl fl' X)
    (h : IsTubing o f F g T k a c x x' x'' y₀ f' Cx inner Ck j)
    (hp : IsQuotientCoveringMap p G) (d b : ι) (y : G) :
    sheetNumber (euclidean 2) (sphereOrientation 2) o (update f a f' d ∘ univUnitBall) (g b)
        (update fl a fl' d ∘ univUnitBall) (gl b) y =
      sheetNumber (euclidean 2) (sphereOrientation 2) o (f d ∘ univUnitBall) (g b)
          (fl d ∘ univUnitBall) (gl b) y := by
  by_cases hd : d = a
  swap
  · rw [update_of_ne hd, update_of_ne hd]
  subst hd
  have hloc := hp.isCoveringMap.isLocalHomeomorph
  let _ : ChartedSpace (EuclideanHalfSpace 4) E := hloc.pullbackChartedSpace
  have := hloc.isManifold_pullbackChartedSpace (𝓡∂ 4) ∞
  have hd' := hloc.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞
  have hc : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 p := hd'.contMDiff.of_le (by simp)
  have hb := IsLocalDiffeomorph.bijective_mfderiv hd'
  have hU : ∀ u, univUnitBall u ∈ ball (0 : Plane) 1 := fun u => bijOn_univUnitBall.mapsTo
      (mem_univ u)
  have hUc : ∀ u, univUnitBall u ∈ closedBall (0 : Plane) 1 := fun u => ball_subset_closedBall
      (hU u)
  have hcomp : ∀ {φ : Plane → E}, (∀ z ∈ ball (0 : Plane) 1, MDifferentiableAt (𝓡 2) (𝓡∂ 4) φ z) →
      ∀ u, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (φ ∘ univUnitBall) u := fun hφ u =>
    MDifferentiableAt.comp u (hφ _ (hU u))
      ((OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable one_ne_zero
        u).mdifferentiableAt
  have hn : ∀ z ∈ ball (0 : Plane) 1, MDifferentiableAt (𝓡 2) (𝓡∂ 4) fl' z := fun z hz => by
    simpa only [one_smul] using! L.mdiff_new h hp hd' 1 hz
  have ha : ∀ z ∈ ball (0 : Plane) 1, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fl d) z := fun z hz => by
    simpa only [one_smul] using! L.mdiff_disc h hp hd' d 1 hz
  have hg : ∀ (y : G) u, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun u => y • gl b u) u :=
    fun y u => L.mdiff_spheres h hp hd' b y u
  rw [update_self, update_self,
    sheetNumber_eq_intersectionNumber (f := f' ∘ univUnitBall) (g := g b) (gl := gl b) hp hc hb o
      (hcomp hn) hg (fun u => L.lift_new _ (hUc u)) (L.lift_spheres b) y,
    sheetNumber_eq_intersectionNumber (f := f d ∘ univUnitBall) (g := g b) (gl := gl b) hp hc hb o
      (hcomp ha) hg (fun u => L.lift d _ (hUc u)) (L.lift_spheres b) y,
    intersectionNumber_comp_univUnitBall hn (hg y), intersectionNumber_comp_univUnitBall ha (hg y)]
  have hpy := L.parts h hp (1 : G)
  have hone : (fun z => (1 : G) • fl' z) = fl' := funext fun z => one_smul G _
  obtain ⟨ε, -, hsign⟩ := hpy.exists_sign (o := o.comap p hc hb)
    (L.contMDiff_sphere h hp hd' (1 * X))
  simp only [hone] at hsign
  have hk : ∀ u, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun u => (1 * X) • kl u) u := fun u =>
    (L.contMDiff_sphere h hp hd' _).mdifferentiableAt (by simp)
  have hdown : ∀ {z u}, z ∈ closedBall (0 : Plane) 1 → fl d z = y • gl b u → f d z = g b u :=
    fun {z u} hz he => by
      have hM := congrArg p he
      rwa [hp.map_smul, L.lift d z hz, L.lift_spheres] at hM
  have hkdown : ∀ {v u}, (1 * X) • kl v = y • gl b u → k v = g b u := fun {v u} he => by
    have hM := congrArg p he
    rwa [hp.map_smul, hp.map_smul, L.lift_sphere, L.lift_spheres] at hM
  have hkfin : {q : TwoSphere × TwoSphere | q ∈ (univ : Set TwoSphere) ×ˢ (univ : Set TwoSphere) ∧
      intersectionSign (sphereOrientation 2) (sphereOrientation 2) (o.comap p hc hb)
          (fun u => (1 * X) • kl u) (fun u => y • gl b u)
        q.1 q.2 ≠ 0}.Finite :=
    ((h.fresh.sphere_finite b).image Prod.swap).subset fun q hq =>
      ⟨q.swap, (hkdown (intersectionSign_ne_zero_iff.1 hq.2).1).symm, q.swap_swap⟩
  have hffin : {q : Plane × TwoSphere | q ∈ ball (0 : Plane) 1 ×ˢ (univ : Set TwoSphere) ∧
      intersectionSign (euclidean 2) (sphereOrientation 2) (o.comap p hc hb) (fl d)
          (fun u => y • gl b u) q.1 q.2 ≠ 0}.Finite :=
    (h.finite_crossing d b).subset fun q hq => ⟨hq.1, sign_lift_ne_zero (ha _ hq.1.1) (hg y _)
      (eventually_of_mem (isOpen_ball.mem_nhds hq.1.1) fun u hu =>
        L.lift d u (ball_subset_closedBall hu))
      (Eventually.of_forall fun u => (hp.map_smul y).trans (L.lift_spheres b u)) hq.2⟩
  have hold : (fun z => (1 : G) • fl d z) = fl d := funext fun z => one_smul G _
  have hmain := hpy.pairSum_eq (oB := (sphereOrientation 2)) (o := o.comap p hc hb)
      (ψ := fun u => y • gl b u)
    (Y := univ) (fun z hz u _ => by rw [hone]; exact hsign (sphereOrientation 2) _ z hz u (hg y u))
    (fun z hz u _ => intersectionSign_of_ne fun he => by
      refine h.parts.neck_spheres z hz b u ?_
      have hM := congrArg p he
      rwa [hp.map_smul, hp.map_smul, L.lift_spheres,
        L.lift_new z (ball_subset_closedBall (h.parts.subset_ball hz.1))] at hM)
    (hffin.subset fun q hq => ⟨⟨hq.1.1.1, hq.1.2⟩, by simpa only [hold] using! hq.2⟩)
    (hkfin.subset fun q hq => ⟨⟨mem_univ _, hq.1.2⟩, hq.2⟩)
  simp only [hone, hold] at hmain
  rw [hmain, pairSum_diff (h.parts.subset_ball h.mem_left) h.mem_left
      (fun z hz u _ hs => by_contra fun hne => (h.only_left z hz hne).2.1 b u
        (hdown (ball_subset_closedBall (h.parts.subset_ball hz))
          (intersectionSign_ne_zero_iff.1 hs).1).symm) hffin,
    pairSum_eq_zero (X := {x}) (fun z hz u _ he => by
      rw [mem_singleton_iff.1 hz] at he
      exact h.spheres_ne_double b u (hdown
        (ball_subset_closedBall (h.parts.subset_ball h.mem_left)) he).symm),
    compl_eq_univ_sdiff, pairSum_diff (mem_univ y₀) h.mem_sphere
      (fun v hv u _ hs => by_contra fun hne => (h.only_right v hv hne).2.1 b u
        (hkdown (intersectionSign_ne_zero_iff.1 hs).1).symm) hkfin,
    pairSum_eq_zero (X := {y₀}) (fun v hv u _ he => by
      rw [mem_singleton_iff.1 hv] at he
      exact h.fresh.crossing y₀ c x'' h.mem_end b u h.meeting (hkdown he).symm),
    pairSum_univ, intersectionNumber_swap (sphereOrientation 2) (sphereOrientation 2)
        (o.comap p hc hb) (fun u => y • gl b u)]
  have hz : sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (g b) k (fun u => y • gl b u)
      kl (1 * X) = 0 := by
    rw [sheetNumber_smul_left]
    exact L.sphere_count b _
  rw [sheetNumber_eq_intersectionNumber (f := g b) (g := k) (gl := kl)
    (fl := fun u => y • gl b u) hp hc hb o (hg y)
    (fun z u => (L.contMDiff_sphere h hp hd' z).mdifferentiableAt (by simp))
    (fun u => (hp.map_smul y).trans (L.lift_spheres b u)) L.lift_sphere] at hz
  rw [hz]
  ring

end IsLiftedTubing

end DiscEmbedding
