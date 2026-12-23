/-
Compact oriented surfaces with parametrised boundary as the bodies of extended surfaces.
-/
import Canon.Lemmas.Bordism.DiscCopies
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Bordism.ParametrizedGluingUnique
import Canon.Lemmas.Links2.ExtendedSurface.Lagrangian
import Canon.Lemmas.Manifold.InjectiveImage
import Canon.Lemmas.PlanarDomain.PreservesOrientation

/-!
# Surfaces with parametrised boundary and their capped surfaces

An extended surface with parametrised boundary is given by its capped surface.  Discs close every
compact oriented surface whose boundary circles are parametrised, so every such surface occurs.
Homeomorphisms which respect orientations and parametrisations, and isotopies of them, extend over
the discs in one way.

## Main results

* `BordismB.ParametrizedSurface.exists_range_eq_body`: every compact oriented surface with
  parametrised boundary occurs.
* `BordismB.ParametrizedSurface.existsUnique_discHomeo`: homeomorphisms extend.
* `BordismB.ParametrizedSurface.isotopic_iff`: isotopies extend.
-/

open BordismPresentation.ModularFunctor (exists_preservesOrientationAt)
open BordismPresentation.OneHoledTorus (preservesOrientationAt_of_preservesAt)
open Filter Function Metric Set Topology
open TopologicalFour.Lasagna (circles circlePoint circlePoint_circleIndex)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace BordismB.ParametrizedSurface

/-- **Every compact oriented surface with parametrised boundary is the body of an extended
surface.**  The surface `A` is smooth, and `n` circles parametrise its boundary, positively for the
outward normal first. -/
theorem exists_range_eq_body {n : ℕ} (A : SigmaManifold (circles n)) :
    ∃ (S : ParametrizedSurface) (e : Fin n ≃ S.index) (f : A.carrier → S.surface.carrier),
      IsEmbedding f ∧ range f = S.body ∧ A.orientation.Preserves S.surface.orientation f ∧
        ∀ k w, f (A.boundaryMap (circlePoint k w)) = S.disc (e k) (conj (w : ℂ)) := by
  obtain ⟨B, δ, hδ, hδi, hδs, hδb, hδo⟩ := exists_discs n
  obtain ⟨a, ha⟩ := A.exists_isCollar
  obtain ⟨b, hb⟩ := B.exists_isCollar
  obtain ⟨X, i, j, -, -, hi, hj, hii, hji, hcov, heq, hio, hjo, -⟩ :=
    SigmaManifold.exists_isUnionAlong ha hb
  obtain ⟨L, hL⟩ := Published2.ExtendedSurface.exists_isLagrangianB X
  have hconj : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → conj z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    simpa using hz
  let S : ParametrizedSurface :=
    { surface := X
      lagrangian := L
      isLagrangian := hL
      index := Fin n
      disc := fun k z => j (δ k (conj z))
      continuousOn_disc := fun k => hj.continuous.comp_continuousOn
        ((hδ k).comp Complex.continuous_conj.continuousOn hconj)
      injOn_disc := fun k z hz w hw h =>
        (starRingEnd ℂ).injective (hδi k k _ (hconj z hz) _ (hconj w hw) (hji h)).2
      disjoint_disc := fun k l hkl => disjoint_left.2 (by
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
        exact hkl (hδi l k _ (hconj w hw) _ (hconj z hz) (hji h)).1.symm)
      preserves_disc := fun k z hz => by
        have hconj' : ∀ w ∈ ball (0 : ℂ) 1, conj w ∈ ball (0 : ℂ) 1 := fun w hw => by simpa using hw
        have hd : ∀ w ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (j ∘ δ k) (conj w) :=
          fun w hw => ((hj _).mdifferentiableAt (by simp)).comp _
            ((hδo k _ (hconj' w hw)).1.mdifferentiableAt (by simp))
        have hc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (starRingEnd ℂ) z :=
          Complex.conjCLE.differentiableAt.mdifferentiableAt
        refine preservesOrientationAt_of_preservesAt ((hd z hz).comp z hc) ?_ ?_
        · filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          exact (hd w hw).continuousAt.comp Complex.continuous_conj.continuousAt
        · have h1 := (hjo _).comp (hδo k _ (hconj' z hz)).2 ((hj _).mdifferentiableAt (by simp))
            ((hδo k _ (hconj' z hz)).1.mdifferentiableAt (by simp))
          have h2 := Manifold.Orientation.preservesAt_neg_neg_iff.2 h1
          rw [Manifold.Orientation.neg_neg] at h2
          exact h2.comp (PlanarDomain.preservesAt_neg_conj z) (hd z hz) hc }
  refine ⟨S, _root_.Equiv.refl _, i, (hi.continuous.isClosedEmbedding hii).isEmbedding, ?_, hio,
    fun k w => ?_⟩
  · have hsphere : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1,
        j (δ k z) ∈ range i ↔ z ∉ ball (0 : ℂ) 1 := by
      intro k z hz
      constructor
      · rintro ⟨x, hx⟩ hz'
        obtain ⟨p, -, hp⟩ := (heq _ _).1 hx
        rw [← circlePoint_circleIndex p, hδb] at hp
        have h1 := (hδi _ _ _ hz _ (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le) hp).2
        rw [h1] at hz'
        exact (mem_ball_zero_iff.1 hz').ne (Circle.norm_coe _)
      · intro hz'
        have h1 : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hz)
          (not_lt.1 fun h => hz' (mem_ball_zero_iff.2 h))
        let w : Circle := ⟨z, mem_sphere_zero_iff_norm.2 h1⟩
        exact ⟨_, (heq _ _).2 ⟨circlePoint k w, rfl, (hδb k w).symm⟩⟩
    ext x
    constructor
    · intro hx hx'
      obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hx'
      have hz' : conj z ∈ ball (0 : ℂ) 1 := by simpa using hz
      exact (hsphere k _ (ball_subset_closedBall hz')).1 hx hz'
    · intro hx
      rcases hcov.ge (mem_univ x) with h | ⟨y, rfl⟩
      · exact h
      · obtain ⟨k, z, hz, rfl⟩ := hδs y
        refine (hsphere k z hz).2 fun hz' => hx (mem_iUnion.2 ⟨k, conj z, by simpa using hz', ?_⟩)
        exact congrArg (fun v => j (δ k v)) (Complex.conj_conj z)
  · show i (A.boundaryMap (circlePoint k w)) = j (δ k (conj (conj (w : ℂ))))
    rw [Complex.conj_conj, heq]
    exact ⟨_, rfl, (hδb k w).symm⟩

variable {S T : ParametrizedSurface} {σ : S.index ≃ T.index}

/-- The surface is closed in the capped surface. -/
private theorem isClosed_body (S : ParametrizedSurface) : IsClosed S.body :=
  (isOpen_iUnion fun i => (Manifold.isOpen_image_and_isInteriorPoint (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2)
    (by simp) isOpen_ball (fun _ _ => BoundarylessManifold.isInteriorPoint)
    ((S.continuousOn_disc i).mono ball_subset_closedBall)
    ((S.injOn_disc i).mono ball_subset_closedBall)).1).isClosed_compl

/-- A point of a disc is the image of one parameter of one disc. -/
private theorem disc_eq_disc {i j : S.index} {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) (h : S.disc i z = S.disc j w) : i = j ∧ z = w := by
  have hij : i = j := by_contra fun hij =>
    disjoint_left.1 (S.disjoint_disc hij) (mem_image_of_mem _ hz) ⟨w, hw, h.symm⟩
  subst hij
  exact ⟨rfl, S.injOn_disc i hz hw h⟩

/-- The circles lie on the surface. -/
private theorem disc_mem_body (i : S.index) {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    S.disc i w ∈ S.body := fun h => by
  obtain ⟨j, z, hz, e⟩ := mem_iUnion.1 h
  obtain ⟨-, rfl⟩ := disc_eq_disc (ball_subset_closedBall hz) (sphere_subset_closedBall hw) e
  exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)

/-- A family of maps of the surface which respect the parametrisations extends over the discs. -/
theorem exists_extension {P : Type*} [TopologicalSpace P]
    {H : P × S.surface.carrier → T.surface.carrier} (hH : ContinuousOn H (univ ×ˢ S.body))
    (hσ : ∀ t i, ∀ w ∈ Metric.sphere (0 : ℂ) 1, H (t, S.disc i w) = T.disc (σ i) w) :
    ∃ K : C(P × S.surface.carrier, T.surface.carrier), EqOn K H (univ ×ˢ S.body) ∧
      ∀ t i, ∀ z ∈ closedBall (0 : ℂ) 1, K (t, S.disc i z) = T.disc (σ i) z := by
  classical
  have hd : ∀ i, IsClosedEmbedding fun z : closedBall (0 : ℂ) 1 => S.disc i z := fun i =>
    (continuousOn_iff_continuous_domRestrict.1 (S.continuousOn_disc i)).isClosedEmbedding
      (injOn_iff_injective.1 (S.injOn_disc i))
  have key : ∀ x, ∃ y : P → T.surface.carrier, ∀ t, (x ∈ S.body → y t = H (t, x)) ∧
      ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, S.disc i z = x → y t = T.disc (σ i) z := by
    intro x
    by_cases hx : x ∈ S.body
    · refine ⟨fun t => H (t, x), fun t => ⟨fun _ => rfl, ?_⟩⟩
      rintro i z hz rfl
      refine hσ t i z ?_
      by_contra hs
      refine hx (mem_iUnion.2 ⟨i, z, ?_, rfl⟩)
      rw [← ball_union_sphere] at hz
      exact hz.resolve_right hs
    · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
      refine ⟨fun _ => T.disc (σ i) z, fun t => ⟨fun h => absurd h hx, fun j w hw h => ?_⟩⟩
      obtain ⟨rfl, rfl⟩ := disc_eq_disc hw (ball_subset_closedBall hz) h
      rfl
  choose K hK using key
  refine ⟨⟨fun p => K p.2 p.1, ?_⟩, fun p hp => (hK p.2 p.1).1 hp.2,
    fun t i z hz => (hK _ t).2 i z hz rfl⟩
  let A : Option S.index → Set (P × S.surface.carrier) := fun
    | none => univ ×ˢ S.body
    | some i => univ ×ˢ (S.disc i '' closedBall 0 1)
  refine (locallyFinite_of_finite A).continuous ?_ ?_ ?_
  · refine eq_univ_of_forall fun p => ?_
    by_cases hx : p.2 ∈ S.body
    · exact mem_iUnion.2 ⟨none, mem_univ _, hx⟩
    · obtain ⟨i, z, hz, h⟩ := mem_iUnion.1 (not_not.1 hx)
      exact mem_iUnion.2 ⟨some i, mem_univ _, z, ball_subset_closedBall hz, h⟩
  · rintro (_ | i)
    · exact isClosed_univ.prod (isClosed_body S)
    · refine isClosed_univ.prod ?_
      exact ((isCompact_closedBall _ _).image_of_continuousOn (S.continuousOn_disc i)).isClosed
  · rintro (_ | i)
    · exact hH.congr fun p hp => (hK p.2 p.1).1 hp.2
    · choose! r hr hrx using fun x (hx : x ∈ S.disc i '' closedBall 0 1) => hx
      have hrc : ContinuousOn r (S.disc i '' closedBall 0 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have h : Continuous fun x : S.disc i '' closedBall 0 1 =>
            (⟨r x, hr x x.2⟩ : closedBall (0 : ℂ) 1) := by
          rw [(hd i).isInducing.continuous_iff]
          exact continuous_subtype_val.congr fun x => (hrx x x.2).symm
        exact continuous_subtype_val.comp h
      refine (((T.continuousOn_disc (σ i)).comp hrc hr).comp continuousOn_snd
        fun p hp => hp.2).congr fun p hp => ?_
      exact (hK p.2 p.1).2 i _ (hr _ hp.2) (hrx _ hp.2)

/-- **Homeomorphisms of surfaces with parametrised boundary extend uniquely over the discs**, if
they preserve orientation and the parametrisations. -/
theorem existsUnique_discHomeo {g : S.surface.carrier → T.surface.carrier}
    (hg : ContinuousOn g S.body) (hb : BijOn g S.body T.body)
    (hσ : ∀ i, ∀ w ∈ Metric.sphere (0 : ℂ) 1, g (S.disc i w) = T.disc (σ i) w)
    (ho : ∀ (χ : ℂ → S.surface.carrier) z, χ z ∈ S.openBody → ContinuousAt χ z →
      Surface.PreservesOrientationAt S.surface.orientation χ z →
        Surface.PreservesOrientationAt T.surface.orientation (g ∘ χ) z) :
    ∃! h : DiscHomeo σ, EqOn h.1 g S.body := by
  obtain ⟨K, hK, hKd⟩ := exists_extension (P := Unit) (H := fun p => g p.2) (σ := σ)
    (hg.comp continuousOn_snd fun p hp => hp.2) fun _ => hσ
  let h : S.surface.carrier → T.surface.carrier := fun x => K ((), x)
  have hh : Continuous h := K.continuous.comp (by fun_prop)
  have hbody : EqOn h g S.body := fun x hx => hK ⟨mem_univ (), hx⟩
  have hdisc : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, h (S.disc i z) = T.disc (σ i) z := hKd ()
  have hcase : ∀ (S : ParametrizedSurface) (x : S.surface.carrier),
      x ∈ S.body ∨ ∃ i, ∃ z ∈ ball (0 : ℂ) 1, S.disc i z = x := fun S x =>
    (em (x ∈ S.body)).imp_right fun hx => by
      obtain ⟨i, z, hz, h⟩ := mem_iUnion.1 (not_not.1 hx)
      exact ⟨i, z, hz, h⟩
  have hout : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, T.disc i z ∉ T.body := fun i z hz h =>
    h (mem_iUnion.2 ⟨i, z, hz, rfl⟩)
  have hbij : Bijective h := by
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · rcases hcase S x with hx | ⟨i, z, hz, rfl⟩ <;> rcases hcase S y with hy | ⟨j, w, hw, rfl⟩
      · exact hb.injOn hx hy (by rw [← hbody hx, ← hbody hy, e])
      · rw [hbody hx, hdisc j w (ball_subset_closedBall hw)] at e
        exact absurd (e ▸ hb.mapsTo hx) (hout _ w hw)
      · rw [hbody hy, hdisc i z (ball_subset_closedBall hz)] at e
        exact absurd (e ▸ hb.mapsTo hy) (hout _ z hz)
      · rw [hdisc i z (ball_subset_closedBall hz), hdisc j w (ball_subset_closedBall hw)] at e
        obtain ⟨h1, h2⟩ :=
          disc_eq_disc (ball_subset_closedBall hz) (ball_subset_closedBall hw) e
        rw [σ.injective h1, h2]
    · rcases hcase T y with hy | ⟨i, z, hz, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
        exact ⟨x, hbody hx⟩
      · exact ⟨S.disc (σ.symm i) z, by
          rw [hdisc _ z (ball_subset_closedBall hz), σ.apply_symm_apply]⟩
  let k : S.surface.carrier ≃ₜ T.surface.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := _root_.Equiv.ofBijective h hbij) hh
  have hk : IsDiscHomeo σ k := by
    refine ⟨Surface.homeomorphPreserves_of_forall_isOpen fun V hV ⟨x, hx⟩ => ?_, hdisc⟩
    have hV' : (∃ s ∈ S.openBody, s ∈ V) ∨ ∃ i, ∃ z ∈ ball (0 : ℂ) 1, S.disc i z ∈ V := by
      by_cases hxo : x ∈ S.openBody
      · exact Or.inl ⟨x, hxo, hx⟩
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hxo)
      rw [← ball_union_sphere] at hz
      rcases hz with hz | hz
      · exact Or.inr ⟨i, z, hz, hx⟩
      · obtain ⟨s, hs, hs'⟩ := mem_closure_iff.1 (S.disc_mem_closure_openBody i hz) V hV hx
        exact Or.inl ⟨s, hs', hs⟩
    rcases hV' with ⟨s, hs, hsV⟩ | ⟨i, z, hz, hzV⟩
    · obtain ⟨ψ, U, z, hU, hz, hc, hi, rfl, hψ⟩ :=
        exists_preservesOrientationAt S.surface.orientation s
      have hψc := hc.continuousAt (hU.mem_nhds hz)
      refine ⟨ψ, U, z, hU, hz, hc, hi, hsV, hψ, (ho ψ z hs hψc hψ).congr ?_⟩
      have hopen : IsOpen S.openBody := (isClosed_iUnion_of_finite fun i =>
        ((isCompact_closedBall _ _).image_of_continuousOn
          (S.continuousOn_disc i)).isClosed).isOpen_compl
      filter_upwards [hψc.eventually_mem (hopen.mem_nhds hs)] with w hw
      exact (hbody (compl_subset_compl.2
        (iUnion_mono fun _ => image_mono ball_subset_closedBall) hw)).symm
    · refine ⟨S.disc i, ball 0 1, z, isOpen_ball, hz,
        (S.continuousOn_disc i).mono ball_subset_closedBall,
        (S.injOn_disc i).mono ball_subset_closedBall, hzV, S.preserves_disc i z hz,
        (T.preserves_disc (σ i) z hz).congr ?_⟩
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (hdisc i w (ball_subset_closedBall hw)).symm
  refine ⟨⟨k, hk⟩, hbody, fun k' hk' => Subtype.ext (Homeomorph.ext fun x => ?_)⟩
  rcases hcase S x with hx | ⟨i, z, hz, rfl⟩
  · exact (hk' hx).trans (hbody hx).symm
  · exact (k'.2.2 i z (ball_subset_closedBall hz)).trans
      (hdisc i z (ball_subset_closedBall hz)).symm

/-- **Isotopies of homeomorphisms of surfaces with parametrised boundary extend over the discs.** -/
theorem isotopic_iff {f g : DiscHomeo σ} : Isotopic f g ↔
    ∃ H : unitInterval × S.surface.carrier → T.surface.carrier, ContinuousOn H (univ ×ˢ S.body) ∧
      (∀ x ∈ S.body, H (0, x) = f.1 x) ∧ (∀ x ∈ S.body, H (1, x) = g.1 x) ∧
        ∀ t, ∃ k : DiscHomeo σ, ∀ x ∈ S.body, H (t, x) = k.1 x := by
  constructor
  · rintro ⟨H, h0, h1, hH⟩
    exact ⟨H, H.continuous.continuousOn, fun x _ => h0 x, fun x _ => h1 x, fun t =>
      (hH t).imp fun k hk x _ => hk x⟩
  · rintro ⟨H, hH, h0, h1, hk⟩
    obtain ⟨K, hK, hKd⟩ := exists_extension (σ := σ) hH fun t i w hw => by
      obtain ⟨k, hk⟩ := hk t
      rw [hk _ (disc_mem_body i hw), k.2.2 i w (sphere_subset_closedBall hw)]
    have key : ∀ t (k : DiscHomeo σ), (∀ x ∈ S.body, H (t, x) = k.1 x) → ∀ x, K (t, x) = k.1 x := by
      intro t k hk x
      by_cases hx : x ∈ S.body
      · exact (hK ⟨mem_univ _, hx⟩).trans (hk x hx)
      · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
        rw [hKd t i z (ball_subset_closedBall hz), k.2.2 i z (ball_subset_closedBall hz)]
    exact ⟨K, key 0 f h0, key 1 g h1, fun t => (hk t).imp fun k hk => key t k hk⟩

end BordismB.ParametrizedSurface
