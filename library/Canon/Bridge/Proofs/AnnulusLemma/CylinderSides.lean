/-
The sides of an essential band in a cylinder.
-/
import Canon.Bridge.Proofs.AnnulusLemma.CylinderCurve
import Canon.Bridge.Proofs.AnnulusLemma.DualSurface
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The sides of an essential band in a cylinder

The cylinder is the plane without the origin, where an essential simple closed curve has the origin
inside. So a band with such a core between the heights `-1` and `1` has the circle below on one of
its sides and the circle above on the other.

## Main results

* `AnnulusLemma.exists_side_of_essential`: in the cylinder.
* `AnnulusLemma.exists_side_of_parallel`: for a band inside another band.
-/

open Set Filter Function Topology
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Real

noncomputable section

namespace AnnulusLemma

/-- An essential simple closed curve of the cylinder has the two ends on different sides. -/
theorem not_joinedIn_of_essential (e : C(Circle, Circle × ℝ)) (he : Injective e)
    (hne : Canon.curveClass e ≠ 1) (hh : ∀ z, |(e z).2| < 1) :
    ¬ JoinedIn (range e)ᶜ ((1 : Circle), (-1 : ℝ)) (1, 1) := by
  have hq : IsCoveringMap bandCover := Circle.isCoveringMap_exp.prodMap IsCoveringMap.id
  obtain ⟨v, hv⟩ : ∃ v, bandCover v = e (Circle.exp 0) :=
    ⟨(Complex.arg (((e (Circle.exp 0)).1 : Circle) : ℂ), (e (Circle.exp 0)).2),
      Prod.ext (Circle.exp_arg _) rfl⟩
  obtain ⟨P, ⟨hP0, hP⟩, -⟩ :=
    hq.existsUnique_continuousMap_lifts (e.comp Circle.exp) (0 : ℝ) v hv
  have hPe : ∀ θ, bandCover (P θ) = e (Circle.exp θ) := congrFun hP
  have hexp : ∀ θ : ℝ, Circle.exp (θ + 2 * π) = Circle.exp θ := Circle.periodic_exp
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (P (0 + 2 * π)).1 = Circle.exp (P 0).1 from
    congrArg Prod.fst (show bandCover (P (0 + 2 * π)) = bandCover (P 0) by rw [hPe, hPe, hexp]))
  have hper : ∀ θ, P (θ + 2 * π) = P θ + (2 * π * m, 0) := fun θ => congrFun
    (hq.eq_of_comp_eq (g₁ := fun θ => P (θ + 2 * π)) (g₂ := fun θ => P θ + (2 * π * m, 0))
      (by fun_prop) (by fun_prop) (funext fun θ => by
        show bandCover (P (θ + 2 * π)) = bandCover (P θ + (2 * π * m, 0))
        rw [bandCover_add, hPe, hPe, hexp]) 0 (Prod.ext (hm.trans (by simp; ring))
          ((congrArg Prod.snd (show bandCover (P (0 + 2 * π)) = bandCover (P 0) by
            rw [hPe, hPe, hexp])).trans (add_zero _).symm))) θ
  have hm0 : m ≠ 0 := by
    rintro rfl
    refine hne ?_
    have hv' : bandCover v = e 1 := hv.trans (by rw [Circle.exp_zero])
    let Q : Path v v := ⟨⟨fun t => P (2 * π * t), by fun_prop⟩, by simpa using hP0, by
      simpa [hP0, Prod.mk_zero_zero] using hper 0⟩
    show qmk (Canon.circlePath.map e.continuous) = qmk (Path.refl (e 1))
    exact qmk_eq_of_lift Q (Path.refl v) (fun t => hPe _) fun t => hv'
  let u : ℝ → ℝ := fun θ => (P θ).1
  let s : ℝ → ℝ := fun θ => (P θ).2
  have hm1 : m.natAbs = 1 := natAbs_eq_one_of_simple (u := u) (s := s) (by fun_prop) (by fun_prop)
    (fun θ => by simp [u, hper θ]) (fun θ => by simp [s, hper θ])
    (fun θ φ h1 h2 => he ((hPe θ).symm.trans
      ((Prod.ext h1 h2 : bandCover (P θ) = bandCover (P φ)).trans (hPe φ)))) hm0
  have hm2 : (m : ℝ) * m = 1 := by
    rcases Int.natAbs_eq_iff.1 hm1 with h | h <;> simp [h]
  -- the cylinder as the plane without the origin
  let J : Circle × ℝ → ℂ := fun p => (Real.exp p.2 : ℂ) * (p.1 : ℂ)
  have hJc : Continuous J := by fun_prop
  have hJn : ∀ p, ‖J p‖ = Real.exp p.2 := fun p => by simp [J, Circle.norm_coe]
  have hJi : Injective J := fun p q hpq => by
    have h2 : p.2 = q.2 := Real.exp_injective (by rw [← hJn, ← hJn, hpq])
    refine Prod.ext (Subtype.ext (mul_left_cancel₀ ?_ (hpq.trans (by rw [h2]) :
      (Real.exp p.2 : ℂ) * (p.1 : ℂ) = Real.exp p.2 * (q.1 : ℂ)))) h2
    exact_mod_cast (Real.exp_pos _).ne'
  let w : ℝ → ℂ := fun θ => (s (m * θ) : ℂ) + (u (m * θ) : ℝ) * Complex.I
  have hmul : ∀ θ, P (m * (θ + 2 * π)) = P (m * θ) + (2 * π, 0) := fun θ => by
    rcases Int.natAbs_eq_iff.1 hm1 with h | h
    · subst h
      simpa using hper θ
    · subst h
      have h := hper (-θ - 2 * π)
      simp only [sub_add_cancel] at h
      have e1 : ((-((1 : ℕ) : ℤ) : ℤ) : ℝ) * (θ + 2 * π) = -θ - 2 * π := by push_cast; ring
      rw [e1, show ((-((1 : ℕ) : ℤ) : ℤ) : ℝ) * θ = -θ by simp, h, add_assoc]
      ext <;> simp
  have hw0 := zero_mem_inside_of_turn (w := w) (by fun_prop) fun θ => by
    simp only [w, u, s, hmul θ, Prod.fst_add, Prod.snd_add, add_zero]
    push_cast
    ring
  have hK : (range fun θ => Complex.exp (w θ)) = J '' range e := by
    have h1 : ∀ θ, J (e (Circle.exp θ)) = Complex.exp ((s θ : ℂ) + (u θ : ℝ) * Complex.I) :=
      fun θ => by
        rw [← hPe, Complex.exp_add, ← Complex.ofReal_exp]
        show (Real.exp (s θ) : ℂ) * (Circle.exp (u θ) : ℂ) = _
        rw [Circle.coe_exp]
    refine Subset.antisymm (range_subset_iff.2 fun θ => ⟨_, mem_range_self _, h1 (m * θ)⟩) ?_
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    refine ⟨m * θ, ?_⟩
    simp only [w, ← mul_assoc, hm2, one_mul]
    exact (h1 θ).symm
  rw [hK] at hw0
  set K : Set ℂ := J '' range e
  -- the circle below is inside, the one above outside
  have hsub : Metric.closedBall (0 : ℂ) (Real.exp (-1)) ⊆ Kᶜ := by
    rintro _ hz ⟨_, ⟨z, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff, hJn, Real.exp_le_exp] at hz
    linarith [(abs_lt.1 (hh z)).1]
  have hin : J (1, -1) ∈ Jordan.inside K :=
    Jordan.connectedComponentIn_subset_inside hw0
      ((convex_closedBall (0 : ℂ) _).isPreconnected.subset_connectedComponentIn
        (Metric.mem_closedBall_self (Real.exp_pos _).le) hsub
        (mem_closedBall_zero_iff.2 (hJn _).le))
  obtain ⟨z₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_snd.comp e.continuous).continuousOn
  have hout : J (1, 1) ∈ Jordan.outside K :=
    Jordan.compl_closedBall_subset_outside (c := 0) (R := Real.exp (e z₀).2) (by
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff, hJn, Real.exp_le_exp]
      exact hmax (mem_univ z)) (by
      rw [mem_compl_iff, mem_closedBall_zero_iff, hJn, Real.exp_le_exp, not_le]
      exact (abs_lt.1 (hh z₀)).2)
  rintro ⟨γ, hγ⟩
  have hKc : IsClosed K :=
    ((isCompact_range e.continuous).image hJc).isClosed
  obtain ⟨x, -, hxi, hxo⟩ := (isPreconnected_range (hJc.comp γ.continuous)) _ _
    (Jordan.isOpen_inside hKc) (Jordan.isOpen_outside hKc) (by
      rintro _ ⟨t, rfl⟩
      rw [Jordan.inside_union_outside]
      rintro ⟨y, hy, hyt⟩
      exact hγ t (hJi hyt ▸ hy))
    ⟨_, ⟨0, rfl⟩, by simpa using hin⟩ ⟨_, ⟨1, rfl⟩, by simpa using hout⟩
  exact Set.disjoint_left.1 (Jordan.disjoint_inside_outside K) hxi hxo

/-- **The sides of an essential band in the cylinder**: the circles below and above its core are
on different sides of it. -/
theorem exists_side_of_essential (b : C(Circle × ℝ, Circle × ℝ)) (hb : IsOpenEmbedding b)
    (hne : Canon.curveClass (b.comp ((ContinuousMap.id Circle).prodMk (.const Circle 0))) ≠ 1)
    (hh : ∀ z, |(b (z, 0)).2| < 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ JoinedIn (b '' {z | z.2 = 0})ᶜ ((1 : Circle), s) (b (1, 1)) ∧
      JoinedIn (b '' {z | z.2 = 0})ᶜ ((1 : Circle), -s) (b (1, -1)) := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  set K := b '' {z | z.2 = 0}
  let e : C(Circle, Circle × ℝ) := b.comp ((ContinuousMap.id Circle).prodMk (.const Circle 0))
  have hKe : K = range e := by
    ext x
    exact ⟨fun ⟨⟨z, r⟩, (hr : r = 0), hx⟩ => ⟨z, by subst hr; exact hx⟩,
      fun ⟨z, hx⟩ => ⟨(z, 0), rfl, hx⟩⟩
  have hKc : IsClosed K := hKe ▸ (isCompact_range e.continuous).isClosed
  have hsep : ¬ JoinedIn Kᶜ ((1 : Circle), (-1 : ℝ)) (1, 1) :=
    hKe ▸ not_joinedIn_of_essential e (hb.injective.comp fun a c h => (Prod.ext_iff.1 h).1) hne hh
  -- every point off the core reaches a half of the band
  have hhalf : ∀ x ∈ Kᶜ, JoinedIn Kᶜ x (b (1, 1)) ∨ JoinedIn Kᶜ x (b (1, -1)) := by
    intro x hx
    set Z := pathComponentIn Kᶜ x
    have hZo : IsOpen Z := hKc.isOpen_compl.pathComponentIn x
    have hxZ : x ∈ Z := mem_pathComponentIn_self hx
    obtain ⟨k, hkZ, hkK⟩ : (closure Z ∩ K).Nonempty := by
      by_contra h
      have hcl : IsClosed Z := isClosed_of_closure_subset fun a ha => by
        have haK : a ∈ Kᶜ := fun haK => h ⟨a, ha, haK⟩
        obtain ⟨c, hc, hcZ⟩ := mem_closure_iff.1 ha _ (hKc.isOpen_compl.pathComponentIn a)
          (mem_pathComponentIn_self haK)
        exact (show JoinedIn Kᶜ x c from hcZ).trans (show JoinedIn Kᶜ a c from hc).symm
      have huniv := IsClopen.eq_univ ⟨hcl, hZo⟩ ⟨x, hxZ⟩
      exact (show b (1, 0) ∈ Z by rw [huniv]; trivial).target_mem ⟨(1, 0), rfl, rfl⟩
    obtain ⟨_, ⟨⟨z, r⟩, rfl⟩, hqZ⟩ :=
      mem_closure_iff.1 hkZ _ hb.isOpen_range (image_subset_range _ _ hkK)
    have hxq : JoinedIn Kᶜ x (b (z, r)) := hqZ
    have hr : r ≠ 0 := fun h => hxq.target_mem ⟨(z, r), h, rfl⟩
    obtain ⟨α⟩ := PathConnectedSpace.joined z (1 : Circle)
    have hseg : ∀ t : ℝ, 0 < r * t → JoinedIn Kᶜ (b (z, r)) (b (1, t)) := fun t ht => by
      refine ⟨(α.prod (Path.segment r t)).map b.continuous, fun u => ?_⟩
      rintro ⟨q, (hq : q.2 = 0), hqe⟩
      have hu : (Path.segment r t) u = 0 := (congrArg Prod.snd (hb.injective hqe)).symm.trans hq
      have hu' : (1 - (u : ℝ)) * r + (u : ℝ) * t = 0 := by
        simpa [Path.segment, AffineMap.lineMap_apply_module] using hu
      have h1 : (1 - (u : ℝ)) * (r * r) + (u : ℝ) * (r * t) = 0 := by
        linear_combination r * hu'
      have h2 : 0 < r * r := mul_self_pos.2 hr
      rcases u.2.1.eq_or_lt with h | h
      · rw [← h] at h1
        linarith
      · linarith [mul_pos h ht, mul_nonneg (sub_nonneg.2 u.2.2) h2.le]
    rcases hr.lt_or_gt with h | h
    · exact Or.inr (hxq.trans (hseg _ (by linarith)))
    · exact Or.inl (hxq.trans (hseg _ (by linarith)))
  have hend : ∀ t : ℝ, |t| = 1 → ((1 : Circle), t) ∈ Kᶜ := fun t ht ⟨⟨z, r⟩, (hr : r = 0), he⟩ => by
    subst hr
    exact absurd (hh z) (by rw [he]; simp [ht])
  rcases hhalf _ (hend 1 (by simp)) with hu | hu <;>
    rcases hhalf _ (hend (-1) (by simp)) with hd | hd
  · exact absurd (hd.trans hu.symm) hsep
  · exact ⟨1, Or.inl rfl, hu, hd⟩
  · exact ⟨-1, Or.inr rfl, hd, (neg_neg (1 : ℝ)).symm ▸ hu⟩
  · exact absurd (hd.trans hu.symm) hsep

/-- **The sides of a parallel band**: a band inside another with a core that is not null-homotopic
has the two sides of that band on its two sides. -/
theorem exists_side_of_parallel {X : Type} [TopologicalSpace X] {B : Set X}
    (η₀ η : C(Circle × ℝ, X)) (hη₀ : IsEmbedding η₀) (hη₀B : range η₀ ⊆ B) (hη : IsEmbedding η)
    (hsub : range η ⊆ range η₀) (hηo : IsOpen (Subtype.val ⁻¹' range η : Set B))
    (hne : coreClass η ≠ 1) (hh : ∀ z w, η₀ w = η (z, 0) → |w.2| < 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      JoinedIn (range η₀ \ η '' {z | z.2 = 0}) (η₀ (1, s)) (η (1, 1)) ∧
      JoinedIn (range η₀ \ η '' {z | z.2 = 0}) (η₀ (1, -s)) (η (1, -1)) := by
  let b : C(Circle × ℝ, Circle × ℝ) :=
    ⟨fun z => hη₀.toHomeomorph.symm ⟨η z, hsub (mem_range_self z)⟩, by fun_prop⟩
  have hηb : ∀ z, η₀ (b z) = η z := fun z =>
    congrArg Subtype.val (hη₀.toHomeomorph.apply_symm_apply ⟨η z, hsub (mem_range_self z)⟩)
  have hbo : IsOpenEmbedding b := by
    refine ⟨IsEmbedding.of_comp b.continuous η₀.continuous ?_, ?_⟩
    · rw [show η₀ ∘ b = η from funext hηb]
      exact hη
    · have he : range b = (fun w => (⟨η₀ w, hη₀B (mem_range_self w)⟩ : B)) ⁻¹'
          (Subtype.val ⁻¹' range η) := by
        ext w
        exact ⟨fun ⟨z, hz⟩ => ⟨z, (hηb z).symm.trans (congrArg η₀ hz)⟩,
          fun ⟨z, hz⟩ => ⟨z, hη₀.injective ((hηb z).trans hz)⟩⟩
      rw [he]
      exact hηo.preimage (by fun_prop)
  have himg : ∀ {x : Circle × ℝ}, x ∈ (b '' {z | z.2 = 0})ᶜ →
      η₀ x ∈ range η₀ \ η '' {z | z.2 = 0} := fun {x} hx =>
    ⟨mem_range_self x, fun ⟨z, hz, hze⟩ =>
      hx ⟨z, hz, hη₀.injective ((hηb z).trans hze)⟩⟩
  have hjoin : ∀ {x : Circle × ℝ} {z}, JoinedIn (b '' {z | z.2 = 0})ᶜ x (b z) →
      JoinedIn (range η₀ \ η '' {z | z.2 = 0}) (η₀ x) (η z) := fun {x z} ⟨γ, hγ⟩ =>
    hηb z ▸ ⟨γ.map η₀.continuous, fun u => himg (hγ u)⟩
  have hb1 : Canon.curveClass
      (b.comp ((ContinuousMap.id Circle).prodMk (.const Circle 0))) ≠ 1 := fun h => by
    refine hne ?_
    have hq := (congrArg (FundamentalGroup.map η₀ _) h).trans (map_one _)
    change qmk (Canon.circlePath.map (η₀.comp _).continuous) = qmk (Path.refl _) at hq
    show qmk (Canon.circlePath.map (η.comp ((ContinuousMap.id Circle).prodMk
      (.const Circle 0))).continuous) = qmk (Path.refl _)
    refine Eq.trans ?_ ((congrArg (Path.Homotopic.Quotient.cast · (hηb (1, 0)).symm
      (hηb (1, 0)).symm) hq).trans ?_)
    · exact congrArg qmk (Path.ext (funext fun t => (hηb _).symm))
    · exact congrArg qmk (Path.ext (funext fun _ => hηb (1, 0)))
  obtain ⟨s, hs, h1, h2⟩ := exists_side_of_essential b hbo hb1 fun z => hh z _ (hηb (z, 0))
  exact ⟨s, hs, hjoin h1, hjoin h2⟩

end AnnulusLemma

end
