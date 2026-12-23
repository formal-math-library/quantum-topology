/-
A family of discs and dual spheres after one disc was tubed into a fresh sphere.
-/
import Canon.Lemmas.DiscEmbedding.Dual.TubingParts

/-!
# One tubing

A disc `a` is tubed along an arc in the disc `c` from a double point into a fresh sphere of `c`.
Genericity and simple crossings are kept.  The counts are followed on the sheets of a covering in
`Canon.Lemmas.DiscEmbedding.Dual.TubingSheets`.

## Main definitions and results

* `DiscEmbedding.IsTubing`: the data of one tubing.
* `DiscEmbedding.IsTubing.isGenericFamilyOn`, `DiscEmbedding.IsTubing.hasSimpleCrossings`: what
  is kept.
-/

open Set Function Filter Metric Module Manifold
open Manifold.Orientation (euclidean)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- The disc `f'` comes from the disc `a` by tubing from its point `x`, which lies over the point
`x'` of the disc `c`, along `c` to the point `y₀` of the fresh sphere `k`, which lies over `x''`.
The removed discs hold no other double point or crossing. -/
structure IsTubing (o : Manifold.Orientation (𝓡∂ 4) M) (f : ι → Plane → M)
    (F : ι → Plane × Plane → M) (g : ι → TwoSphere → M) (G : ι → TwoSphere × Plane → M)
    (k : TwoSphere → M) (a c : ι) (x x' x'' : Plane) (y₀ : TwoSphere) (f' : Plane → M)
    (Cx inner : Set Plane) (Ck : Set TwoSphere) (j : Plane → TwoSphere) : Prop where
  /-- The family. -/
  family : IsTubeFamily f F g G
  /-- The discs are generic. -/
  discs : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1)
  /-- The spheres are generic. -/
  spheres : IsGenericFamilyOn (𝓡 2) g univ
  /-- The crossings are simple. -/
  crossings : HasSimpleCrossings f g
  /-- The sphere is fresh. -/
  fresh : IsFreshSphere o f g k c
  /-- The new disc has its three parts. -/
  parts : IsTubedDisc f g k a f' Cx inner Ck j
  /-- It is differentiable inside. -/
  mdifferentiableAt : ∀ z ∈ ball (0 : Plane) 1, MDifferentiableAt (𝓡 2) (𝓡∂ 4) f' z
  /-- The double point is in the removed disc. -/
  mem_left : x ∈ Cx
  /-- Its other preimage is in the disc. -/
  mem_other : x' ∈ closedBall (0 : Plane) 1
  /-- They are different. -/
  ne : (a, x) ≠ (c, x')
  /-- They make a double point. -/
  double : f a x = f c x'
  /-- The end on the sphere is in the removed disc. -/
  mem_sphere : y₀ ∈ Ck
  /-- The other end is in the disc. -/
  mem_end : x'' ∈ closedBall (0 : Plane) 1
  /-- They make a meeting. -/
  meeting : f c x'' = k y₀
  /-- It is positive. -/
  positive : intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
    (f c) k x'' y₀ = 1
  /-- The removed part of the disc meets nothing else. -/
  only_left : ∀ z ∈ Cx, z ≠ x → (∀ d, ∀ w ∈ closedBall (0 : Plane) 1,
    f d w = f a z → (d, w) = (a, z)) ∧ (∀ b y, g b y ≠ f a z) ∧ ∀ y, k y ≠ f a z
  /-- The removed part of the sphere meets nothing else. -/
  only_right : ∀ y ∈ Ck, y ≠ y₀ → (∀ d, ∀ w ∈ closedBall (0 : Plane) 1, f d w ≠ k y) ∧
    (∀ b z, g b z ≠ k y) ∧ ∀ y', k y' = k y → y' = y

variable {o : Manifold.Orientation (𝓡∂ 4) M} {f : ι → Plane → M} {F : ι → Plane × Plane → M}
  {g : ι → TwoSphere → M} {G : ι → TwoSphere × Plane → M} {k : TwoSphere → M} {a c : ι}
  {x x' x'' : Plane} {y₀ : TwoSphere} {f' : Plane → M} {Cx inner : Set Plane}
  {Ck : Set TwoSphere} {j : Plane → TwoSphere}

namespace IsTubing

/-- A point of the plane over another point lies inside. -/
theorem mem_ball_of_eq (h : IsTubeFamily f F g G) {d e : ι} {z w : Plane}
    (hz : z ∈ closedBall (0 : Plane) 1) (hw : w ∈ closedBall (0 : Plane) 1)
    (hne : (d, z) ≠ (e, w)) (he : f d z = f e w) : z ∈ ball (0 : Plane) 1 := by
  refine h.mem_openPoints (u := discPoint d z) (v := discPoint e w) hz hw (fun hh => hne ?_) he
  simpa [discPoint, Prod.ext_iff] using hh

/-- Two signs of the discs are symmetric. -/
theorem sign_comm {A : Type*} [TopologicalSpace A] [ChartedSpace Plane A]
    [IsManifold (𝓡 2) 1 A] {B : Type*} [TopologicalSpace B] [ChartedSpace Plane B]
    [IsManifold (𝓡 2) 1 B] {oA : Manifold.Orientation (𝓡 2) A}
    {oB : Manifold.Orientation (𝓡 2) B} (φ : A → M) (ψ : B → M) (p : A) (q : B) :
    intersectionSign oB oA o ψ φ q p = intersectionSign oA oB o φ ψ p q :=
  intersectionSign_comm ⟨2, by simp⟩ φ ψ p q

variable (h : IsTubing o f F g G k a c x x' x'' y₀ f' Cx inner Ck j)
include h

/-- The sphere is differentiable. -/
theorem mdiff_sphere (y : TwoSphere) : MDifferentiableAt (𝓡 2) (𝓡∂ 4) k y :=
  h.fresh.contMDiff.mdifferentiableAt (by simp)

/-- The spheres of the family are differentiable. -/
theorem mdiff_spheres (b : ι) (y : TwoSphere) : MDifferentiableAt (𝓡 2) (𝓡∂ 4) (g b) y := by
  rw [← funext (h.family.core b)]
  exact (((h.family.sphere b).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)) y
    ).mdifferentiableAt (by simp)

/-- The discs of the family are differentiable inside. -/
theorem mdiff_disc (d : ι) {z : Plane} (hz : z ∈ ball (0 : Plane) 1) :
    MDifferentiableAt (𝓡 2) (𝓡∂ 4) (f d) z :=
  mdifferentiableAt_of_isNormalThickening (h.family.disc d) hz

/-- A double point of the old discs has a sign. -/
theorem sign_disc {d e : ι} {z w : Plane} (hz : z ∈ closedBall (0 : Plane) 1)
    (hw : w ∈ closedBall (0 : Plane) 1) (hne : (d, z) ≠ (e, w)) (he : f d z = f e w) :
    intersectionSign (euclidean 2) (euclidean 2) o (f d) (f e) z w ≠ 0 :=
  (surjective_sumDeriv_iff_intersectionSign_ne_zero (euclidean 2) (euclidean 2) o (by simp) he).1
    (h.discs.transverse d z hz e w hw hne he)

/-- A crossing with a sphere of the family has a sign. -/
theorem sign_crossing {d b : ι} {z : Plane} {y : TwoSphere} (hz : z ∈ closedBall (0 : Plane) 1)
    (he : f d z = g b y) :
    intersectionSign (euclidean 2) (sphereOrientation 2) o (f d) (g b) z y ≠ 0 :=
  (surjective_sumDeriv_iff_intersectionSign_ne_zero (euclidean 2) (sphereOrientation 2) o (by simp)
    he).1
    (h.crossings.transverse ((d, z), (b, y)) ⟨hz, he⟩)

/-- A point of the new disc off the neck has the signs of the point of a part over it. -/
theorem sign_left {ε : ℤ} {B : Type} [TopologicalSpace B] [ChartedSpace Plane B]
    [IsManifold (𝓡 2) ∞ B] {oB : Manifold.Orientation (𝓡 2) B} {ψ : B → M} {b : B} {z : Plane}
    (hε : ε = 1 ∨ ε = -1) (hψ : MDifferentiableAt (𝓡 2) (𝓡∂ 4) ψ b)
    (hsign : ∀ {B : Type} [TopologicalSpace B] [ChartedSpace Plane B]
      [IsManifold (𝓡 2) ∞ B] (oB : Manifold.Orientation (𝓡 2) B) (ψ : B → M), ∀ z ∈ inner, ∀ b,
      MDifferentiableAt (𝓡 2) (𝓡∂ 4) ψ b →
        intersectionSign (euclidean 2) oB o f' ψ z b = ε * intersectionSign (sphereOrientation 2) oB
          o k ψ (j z) b)
    (hneck : z ∉ Cx \ inner)
    (hout : z ∉ Cx → intersectionSign (euclidean 2) oB o (f a) ψ z b ≠ 0)
    (hinn : z ∈ inner → intersectionSign (sphereOrientation 2) oB o k ψ (j z) b ≠ 0) :
    intersectionSign (euclidean 2) oB o f' ψ z b ≠ 0 := by
  by_cases hz : z ∈ inner
  · rw [hsign oB ψ z hz b hψ]
    exact mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) (hinn hz)
  · have hzC : z ∉ Cx := fun hC => hneck ⟨hC, hz⟩
    rw [Manifold.intersectionSign_congr_of_eventuallyEq (h.parts.eq_old z hzC)]
    exact hout hzC

open scoped Classical in
/-- **The new discs are generic.** -/
theorem isGenericFamilyOn :
    IsGenericFamilyOn (𝓡 2) (update f a f') (closedBall (0 : Plane) 1) := by
  refine ⟨fun p => h.parts.encard_le h.discs.encard_le h.fresh.encard_le h.fresh.disc_double
    h.fresh.double_disc p, ?_⟩
  intro d z hz e w hw hne he
  refine (surjective_sumDeriv_iff_intersectionSign_ne_zero (euclidean 2) (euclidean 2) o (by simp)
    he).2 ?_
  obtain ⟨ε, hε, hsign⟩ := h.parts.exists_sign (o := o) h.fresh.contMDiff
  have hinb : ∀ {u}, u ∈ inner → u ∈ ball (0 : Plane) 1 := fun hu =>
    h.parts.subset_ball (h.parts.inner_subset hu)
  -- the new disc with an old one
  have hmixed : ∀ z ∈ closedBall (0 : Plane) 1, ∀ e ≠ a, ∀ w ∈ closedBall (0 : Plane) 1,
      f' z = f e w → intersectionSign (euclidean 2) (euclidean 2) o f' (f e) z w ≠ 0 :=
    fun z hz e hea w hw he => by
    have hneck : z ∉ Cx \ inner := fun hn => h.parts.neck_disc z hn e w hw (Or.inl hea) he
    have hwb : w ∈ ball (0 : Plane) 1 := by
      by_cases hzi : z ∈ inner
      · exact h.fresh.mem_ball _ e w hw (he.symm.trans (h.parts.apply_inner hzi).1)
      · exact mem_ball_of_eq h.family hw hz (fun hh => hea (congrArg Prod.fst hh))
          (he.symm.trans (h.parts.eq_old z fun hC => hneck ⟨hC, hzi⟩).eq_of_nhds)
    refine h.sign_left hε (h.mdiff_disc e hwb) hsign hneck (fun hzC => ?_) fun hzi => ?_
    · exact h.sign_disc hz hw (fun hh => hea (congrArg Prod.fst hh).symm)
        ((h.parts.eq_old z hzC).eq_of_nhds.symm.trans he)
    · rw [sign_comm (f e) k]
      exact h.fresh.disc_sign _ e w hwb (he.symm.trans (h.parts.apply_inner hzi).1)
  by_cases hd : d = a <;> by_cases hea : e = a
  · subst hd hea
    simp only [update_self] at he ⊢
    have hzw : z ≠ w := fun hh => hne (Prod.ext rfl hh)
    have hzn : z ∉ Cx \ inner := fun hn => hzw (h.parts.eq_of_neck hn hw he)
    have hwn : w ∉ Cx \ inner := fun hn => hzw (h.parts.eq_of_neck hn hz he.symm).symm
    have hwb : w ∈ ball (0 : Plane) 1 := by
      by_cases hwC : w ∈ Cx
      · exact h.parts.subset_ball hwC
      by_cases hzi : z ∈ inner
      · exact h.fresh.mem_ball _ e w hw
          (((h.parts.eq_old w hwC).eq_of_nhds.symm.trans he.symm).trans
            (h.parts.apply_inner hzi).1)
      · exact mem_ball_of_eq h.family hw hz (fun hh => hzw (congrArg Prod.snd hh).symm)
          (((h.parts.eq_old w hwC).eq_of_nhds.symm.trans he.symm).trans
            (h.parts.eq_old z fun hC => hzn ⟨hC, hzi⟩).eq_of_nhds)
    refine h.sign_left hε (h.mdifferentiableAt w hwb) hsign hzn (fun hzC => ?_) fun hzi => ?_
    · have hz' := (h.parts.eq_old z hzC).eq_of_nhds
      have hzb : w ∈ inner → z ∈ ball (0 : Plane) 1 := fun hwi =>
        h.fresh.mem_ball _ e z hz
          ((hz'.symm.trans he).trans (h.parts.apply_inner hwi).1)
      by_cases hwC : w ∈ Cx
      · have hwi : w ∈ inner := by_contra fun hi => hwn ⟨hwC, hi⟩
        rw [sign_comm f' (f e)]
        refine h.sign_left hε (h.mdiff_disc e (hzb hwi)) hsign hwn (fun hC => absurd hwC hC)
          fun _ => ?_
        rw [sign_comm (f e) k]
        exact h.fresh.disc_sign _ e z (hzb hwi) ((hz'.symm.trans he).trans
          (h.parts.apply_inner hwi).1)
      · rw [sign_comm f' (f e), Manifold.intersectionSign_congr_of_eventuallyEq
          (h.parts.eq_old w hwC), sign_comm (f e) (f e)]
        exact h.sign_disc hz hw hne (hz'.symm.trans (he.trans (h.parts.eq_old w hwC).eq_of_nhds))
    · have hz' := (h.parts.apply_inner hzi).1
      rw [sign_comm f' k]
      refine h.sign_left hε (h.mdiff_sphere _) hsign hwn (fun hwC => ?_) fun hwi => ?_
      · exact h.fresh.disc_sign _ e w hwb
          ((h.parts.eq_old w hwC).eq_of_nhds.symm.trans (he.symm.trans hz'))
      · exact h.fresh.double_sign _ _ (fun hh => hzw (h.parts.bijOn.injOn hzi hwi hh.symm))
          ((h.parts.apply_inner hwi).1.symm.trans (he.symm.trans hz'))
  · subst hd
    simp only [update_self, update_of_ne hea] at he ⊢
    exact hmixed z hz e hea w hw he
  · subst hea
    simp only [update_self, update_of_ne hd] at he ⊢
    rw [sign_comm f' (f d)]
    exact hmixed w hw d hd z hz he.symm
  · simp only [update_of_ne hd, update_of_ne hea] at he ⊢
    exact h.sign_disc hz hw hne he

open scoped Classical in
/-- **The crossings stay simple.** -/
theorem hasSimpleCrossings [Finite ι] : HasSimpleCrossings (update f a f') g := by
  obtain ⟨ε, hε, hsign⟩ := h.parts.exists_sign (o := o) h.fresh.contMDiff
  have hcases : ∀ q ∈ DiscEmbedding.crossings (update f a f') g,
      (q ∈ DiscEmbedding.crossings f g ∧ update f a f' q.1.1 =ᶠ[𝓝 q.1.2] f q.1.1) ∨
      (q.1.1 = a ∧ q.1.2 ∈ inner ∧ k (j q.1.2) = g q.2.1 q.2.2) := by
    rintro ⟨⟨d, z⟩, b, y⟩ ⟨hz, he⟩
    by_cases hd : d = a
    · subst hd
      simp only [update_self] at he ⊢
      by_cases hzi : z ∈ inner
      · exact Or.inr ⟨trivial, hzi, (h.parts.apply_inner hzi).1.symm.trans he⟩
      · have hzC : z ∉ Cx := fun hC => h.parts.neck_spheres z ⟨hC, hzi⟩ b y he
        exact Or.inl ⟨⟨hz, (h.parts.eq_old z hzC).eq_of_nhds.symm.trans he⟩,
          h.parts.eq_old z hzC⟩
    · simp only [update_of_ne hd] at he ⊢
      exact Or.inl ⟨⟨hz, he⟩, EventuallyEq.rfl⟩
  have hfin : (⋃ b, (fun p : TwoSphere × TwoSphere => (p.2, (b, p.1))) ''
      {p | g b p.1 = k p.2}).Finite := finite_iUnion fun b => (h.fresh.sphere_finite b).image _
  refine
    { finite := ?_
      mem_ball := fun q hq => (hcases q hq).elim (fun h' => h.crossings.mem_ball q h'.1)
        fun h' => h.parts.subset_ball (h.parts.inner_subset h'.2.1)
      transverse := fun q hq => ?_
      disc_unique := fun q hq d w hw he => ?_
      sphere_unique := fun q hq b y he => ?_ }
  · have hinn : {q : (ι × Plane) × (ι × TwoSphere) |
        q.1.1 = a ∧ q.1.2 ∈ inner ∧ k (j q.1.2) = g q.2.1 q.2.2}.Finite := by
      refine Finite.of_finite_image (f := fun q : (ι × Plane) × (ι × TwoSphere) => (j q.1.2, q.2))
        (hfin.subset ?_) ?_
      · rintro _ ⟨q, hq, rfl⟩
        exact mem_iUnion.2 ⟨q.2.1, (q.2.2, j q.1.2), hq.2.2.symm, rfl⟩
      · intro q hq r hr he
        obtain ⟨e1, e2⟩ := Prod.mk.inj he
        exact Prod.ext (Prod.ext (hq.1.trans hr.1.symm) (h.parts.bijOn.injOn hq.2.1 hr.2.1 e1)) e2
    exact (h.crossings.finite.union hinn).subset fun q hq =>
      (hcases q hq).imp (fun h' => h'.1) id
  · refine (surjective_sumDeriv_iff_intersectionSign_ne_zero (euclidean 2) (sphereOrientation 2) o
      (by simp) hq.2).2 ?_
    rcases hcases q hq with ⟨h1, h2⟩ | ⟨ha, hi, hk⟩
    · rw [Manifold.intersectionSign_congr_of_eventuallyEq h2]
      exact h.sign_crossing h1.1 h1.2
    · rw [ha, update_self]
      rw [hsign (sphereOrientation 2) (g q.2.1) _ hi _ (h.mdiff_spheres _ _), sign_comm (g q.2.1) k]
      exact mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num)
        (h.fresh.sphere_sign _ _ _ hk.symm)
  · have hw' : ((d, w), q.2) ∈ DiscEmbedding.crossings (update f a f') g := ⟨hw, he.trans hq.2⟩
    rcases hcases q hq with ⟨h1, h2⟩ | ⟨ha, hi, hk⟩ <;>
      rcases hcases _ hw' with ⟨g1, g2⟩ | ⟨ga, gi, gk⟩
    · exact h.crossings.disc_unique q h1 d w hw (g1.2.trans h1.2.symm)
    · exact absurd (h1.2.trans gk.symm)
        fun hh => h.fresh.crossing (j w) q.1.1 q.1.2 h1.1 q.2.1 q.2.2 hh gk.symm
    · exact absurd (g1.2.trans hk.symm)
        fun hh => h.fresh.crossing (j q.1.2) d w hw q.2.1 q.2.2 hh hk.symm
    · refine Prod.ext (ga.trans ha.symm) (h.parts.bijOn.injOn gi hi ?_)
      by_contra hne
      exact h.fresh.double_sphere _ _ hne (gk.trans hk.symm) q.2.1 q.2.2 gk.symm
  · rcases hcases q hq with ⟨h1, h2⟩ | ⟨ha, hi, hk⟩
    · exact h.crossings.sphere_unique q h1 b y he
    · obtain ⟨e1, e2⟩ := h.fresh.sphere_double (j q.1.2) b y q.2.1 q.2.2 (he.trans hk.symm) hk.symm
      exact Prod.ext e1 e2

/-- The points over the double point. -/
theorem eq_or_eq_of_double {d : ι} {w : Plane} (hw : w ∈ closedBall (0 : Plane) 1)
    (he : f d w = f a x) : (d, w) = (a, x) ∨ (d, w) = (c, x') :=
  eq_or_eq_of_encard_le (h.discs.encard_le (f a x)) (u := (a, x)) (v := (c, x')) (w := (d, w))
    ⟨ball_subset_closedBall (h.parts.subset_ball h.mem_left), rfl⟩ ⟨h.mem_other, h.double.symm⟩
    ⟨hw, he⟩ h.ne

/-- No sphere of the family is over the double point. -/
theorem spheres_ne_double (b : ι) (y : TwoSphere) : g b y ≠ f a x := fun he =>
  h.ne (h.crossings.disc_unique ((a, x), (b, y))
    ⟨ball_subset_closedBall (h.parts.subset_ball h.mem_left), he.symm⟩ c x' h.mem_other
    h.double.symm).symm

/-- The fresh sphere is not over the double point. -/
theorem sphere_ne_double (y : TwoSphere) : k y ≠ f a x := fun he => by
  obtain ⟨e1, e2⟩ := h.fresh.disc_double y a x
    (ball_subset_closedBall (h.parts.subset_ball h.mem_left)) c x' h.mem_other he.symm
    (h.double.symm.trans he.symm)
  exact h.ne (Prod.ext e1 e2)

/-- The other preimage of the double point is inside. -/
theorem other_mem_ball : x' ∈ ball (0 : Plane) 1 :=
  mem_ball_of_eq h.family h.mem_other (ball_subset_closedBall (h.parts.subset_ball h.mem_left))
    h.ne.symm h.double.symm

/-- The end of the arc is inside. -/
theorem end_mem_ball : x'' ∈ ball (0 : Plane) 1 := h.fresh.mem_ball y₀ c x'' h.mem_end h.meeting

/-- The pairs with signs of two old discs are finitely many. -/
theorem finite_disc [T2Space M] [Finite ι] (d e : ι) :
    {p : Plane × Plane | p ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1 ∧
      intersectionSign (euclidean 2) (euclidean 2) o (f d) (f e) p.1 p.2 ≠ 0}.Finite := by
  have hrim : InjOn (fun z : ι × Plane => f z.1 z.2) {z | z.2 ∈ Metric.sphere 0 1} :=
    fun z hz w hw he => Prod.ext_iff.2 (h.family.rim z.1 z.2 hz w.1 w.2 hw he)
  refine ((finite_doublePairs_disc h.family.disc hrim h.discs).preimage
    (f := fun p : Plane × Plane => ((d, p.1), (e, p.2))) fun p _ q _ he => ?_).subset fun p hp =>
      ⟨ball_subset_closedBall hp.1.1, ball_subset_closedBall hp.1.2, fun hh => hp.2 ?_,
        (intersectionSign_ne_zero_iff.1 hp.2).1⟩
  · simp only [Prod.mk.injEq, true_and] at he
    exact Prod.ext he.1 he.2
  · simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, hh⟩ := hh
    rw [hh, intersectionSign_diag]

/-- The pairs with signs of an old disc and a sphere of the family are finitely many. -/
theorem finite_crossing (d b : ι) :
    {p : Plane × TwoSphere | p ∈ ball (0 : Plane) 1 ×ˢ (univ : Set TwoSphere) ∧
      intersectionSign (euclidean 2) (sphereOrientation 2) o (f d) (g b) p.1 p.2 ≠ 0}.Finite :=
  (h.crossings.finite.preimage (f := fun p : Plane × TwoSphere => ((d, p.1), (b, p.2)))
    fun p _ q _ he => by
      simp only [Prod.mk.injEq, true_and] at he
      exact Prod.ext he.1 he.2).subset fun _ hp =>
    ⟨ball_subset_closedBall hp.1.1, (intersectionSign_ne_zero_iff.1 hp.2).1⟩

end IsTubing

end DiscEmbedding
