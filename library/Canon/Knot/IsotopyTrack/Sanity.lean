/-
Tests for tracks of isotopies and for isotopies carried to the 3-sphere.
-/
import Canon.Knot.CobordismCategory
import Canon.Knot.CobordismStack
import Canon.Knot.IsotopyTrack
import Canon.Knot.LinkIsotopy.Sanity
import Canon.Lemmas.Knot.Cobordism.TrackOrientation

/-!
# Tests for tracks of isotopies

* Every isotopy has a track, and two tracks of one isotopy are isotopic.
* The cylinder over a link is the track of the isotopy that does not move, the stack of two
  tracks is the track of the composite, and the track of an exchange of two circles is no
  track of the isotopy at rest.
* The cylinder over a reversed knot, which has the same points, is no track of the knot at rest.
* Carrying isotopies to the 3-sphere respects rest, composition and isotopy of isotopies, is
  injective, and its values avoid the pole.
-/

namespace Knot.IsotopyTrack.Sanity

open scoped Manifold ContDiff Topology
open Metric Knot.Link Knot.Link.Isotopy

noncomputable section

variable {n : ℕ} {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- An isotopy of `ℝ³` is smooth in the time and the parameter together. -/
theorem contDiff_toFun (f : Isotopy L L') (i : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => f.toFun p.1 i p.2 :=
  Link.contMDiff_prod_iff_contDiff.1 (f.contMDiff' i)

/-- At negative times an isotopy is its first link. -/
theorem toFun_of_neg (f : Isotopy L L') {t : ℝ} (ht : t < 0) : f.toFun t = L := by
  obtain ⟨ε, hε, h⟩ := f.start'
  exact h t (by linarith)

/-- The last link of an isotopy has the points of the link it leads to. -/
theorem carrier_toFun_one (f : Isotopy L L') : (f.toFun 1).carrier = L'.carrier := by
  have h : f.toFun 1 = (L'.reindex f.endPerm).reparam f.endParam (fun i => (f.endParam_spec i).1)
      (fun i => (f.endParam_spec i).2.1) fun i => (f.endParam_spec i).2.2.1 :=
    Link.ext fun i t => (f.endParam_spec i).2.2.2 t
  rw [h, carrier_reparam, carrier_reindex]

/-- Two tracks of one isotopy between the same ends are isotopic: nothing is left to choose, not
even the orientation. -/
theorem isotopic_of_isTrackOf {n₀ n₁ : ℕ} {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {S S' : LinkCobordism K K'} {f : Isotopy L L'}
    (h : S.IsTrackOf f) (h' : S'.IsTrackOf f) : S.IsotopicB S' := by
  obtain ⟨⟨e, he⟩, hS⟩ := h
  refine LinkCobordism.isotopic_of_levels_of_relabelled S S' (contDiff_toFun f) hS h'.2
    fun t ht i => ⟨e i, fun s => ?_⟩
  rw [toFun_of_neg f ht, he]

/-- Between the ends of the isotopy itself, to be its track is to have its levels. -/
theorem isTrackOf_iff {S : LinkCobordism L L'} {f : Isotopy L L'} :
    S.IsTrackOf f ↔ ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (f.toFun t).carrier :=
  ⟨And.right, fun h => ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, h⟩⟩

/-- The track of an isotopy begins at its first link: a cobordism from a link with another number
of components is none. -/
theorem eq_of_isTrackOf {n₀ n₁ : ℕ} {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {S : LinkCobordism K K'} {f : Isotopy L L'}
    (h : S.IsTrackOf f) : n = n₀ ∧ L.carrier = K.carrier := by
  obtain ⟨⟨e, he⟩, -⟩ := h
  refine ⟨by simpa using Fintype.card_congr e, ?_⟩
  ext x
  simp only [mem_carrier, he]
  exact ⟨fun ⟨i, s, hs⟩ => ⟨e i, s, hs⟩, fun ⟨j, s, hs⟩ => ⟨e.symm j, s, by simpa using hs⟩⟩

/-- Every isotopy has a track. -/
theorem exists_isTrackOf (f : Isotopy L L') : ∃ S : LinkCobordism L L', S.IsTrackOf f := by
  obtain ⟨ε, hε, h0⟩ := f.start'
  obtain ⟨ε', hε', h1⟩ := f.finish'
  set δ := min (min ε ε') (1 / 2)
  have hδ : 0 < δ := by positivity
  have hδε : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hδε' : δ ≤ ε' := (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  let S₀ := LinkCobordism.ofFamily f.toFun (contDiff_toFun f) hδ
    (fun t ht => by rw [h0 t (by linarith), h0 0 hε]) (fun t ht => h1 t (by linarith))
  let c : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
    fun p => if p.2 ≤ 1 - δ then collarCoframe ((f.toFun p.2).velocityAt p.1)
      else collarCoframe (L'.velocityAt p.1)
  refine ⟨⟨{p | p.1 ∈ (f.toFun p.2).carrier}, c, ?_, S₀.isCompact', ?_, ?_⟩,
    ⟨Equiv.refl _, fun _ _ => rfl⟩, fun t x => Iff.rfl⟩
  · intro p hp
    obtain ⟨i, s₀, hs₀⟩ := Set.mem_iUnion.1 hp
    obtain ⟨hV, hsm, hinj, hopen, hpos⟩ :=
      isPositiveChart_traceMap f.toFun (contDiff_toFun f) i s₀
    refine ⟨_, _, ⟨hV, hsm, hinj, hopen, fun q hq => ?_⟩,
      (s₀, p.2), ⟨by constructor <;> linarith [Real.pi_pos], Set.mem_univ _⟩, Prod.ext hs₀ rfl⟩
    by_cases hq2 : q.2 ≤ 1 - δ
    · simp only [c, hq2, if_true]
      exact hpos q hq
    · simp only [c, hq2, if_false]
      rw [fderiv_traceMap_fst f.toFun (contDiff_toFun f i),
        fderiv_traceMap_snd f.toFun (contDiff_toFun f i)]
      have e : f.toFun q.2 = f.toFun 1 := h1 _ (by linarith [not_le.1 hq2])
      simp only [e]
      obtain ⟨hθ, hθ', -, hend⟩ := f.endParam_spec i
      set u := f.endParam i q.1
      have hv : deriv (f.toFun 1 i) q.1 = deriv (f.endParam i) q.1 • deriv (L' (f.endPerm i)) u := by
        rw [show f.toFun 1 i = fun t => L' (f.endPerm i) (f.endParam i t) from funext hend]
        exact ((((L'.contDiff (f.endPerm i)).differentiable (by simp) u).hasDerivAt.scomp q.1
          ((hθ.differentiable (by simp) q.1).hasDerivAt)).deriv)
      have hne := L'.deriv_ne_zero (f.endPerm i) u
      have hd := hθ' q.1
      rw [hend q.1, velocityAt_apply, hv]
      have e1 : ∀ (w a : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
          wedge (collarCoframe w) (r • w, 0) (a, 1) = r * ‖w‖ ^ 2 := fun w a r => by
        simp [wedge, collarCoframe]
      rw [e1]
      positivity
  · refine ⟨δ, hδ, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · show x ∈ (f.toFun t).carrier ↔ x ∈ L.carrier
      rw [h0 t (by linarith)]
    · simp only [c, show t ≤ 1 - δ by linarith, if_true, h0 t (by linarith), velocityAt_apply]
  · refine ⟨δ, hδ, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · show x ∈ (f.toFun t).carrier ↔ x ∈ L'.carrier
      rw [h1 t (by linarith), carrier_toFun_one]
    · simp only [c, not_le.2 (show 1 - δ < t from ht), if_false, velocityAt_apply]

/-- The cylinder over a link is the track of the isotopy that does not move. -/
theorem cylinder_isTrackOf_refl (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (LinkCobordism.cylinder L).IsTrackOf (Isotopy.refl L) :=
  isTrackOf_iff.2 fun _ _ => Iff.rfl

/-- The numbering of the components of the ends does not matter: the cylinder over a link is the
track of the isotopy at rest of the link renumbered. -/
theorem cylinder_isTrackOf_refl_reindex (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) :
    (LinkCobordism.cylinder L).IsTrackOf (Isotopy.refl (L.reindex σ)) :=
  ⟨⟨σ, fun i s => by rw [reindex_apply]⟩, fun t x => by
    show x ∈ L.carrier ↔ x ∈ (L.reindex σ).carrier
    rw [carrier_reindex]⟩

/-- Only the points of the last link count: the link at rest has a track to each of its
reparametrizations. -/
theorem exists_isTrackOf_refl (h : L'.IsReparametrization L) :
    ∃ S : LinkCobordism L L', S.IsTrackOf (Isotopy.refl L) :=
  exists_isTrackOf (L' := L') ⟨fun _ => L, (Isotopy.refl L).contMDiff', (Isotopy.refl L).start',
    (Isotopy.refl L).finish', h⟩

/-- The stack of two tracks is the track of the composite isotopy. -/
theorem stack_isTrackOf_trans {S : LinkCobordism L L'} {S' : LinkCobordism L' L''}
    {f : Isotopy L L'} {g : Isotopy L' L''} (hS : S.IsTrackOf f) (hS' : S'.IsTrackOf g) :
    (S.stack S').IsTrackOf (f.trans g) := by
  refine isTrackOf_iff.2 fun t x => ?_
  have hfol : (f.follow g (2 * t - 1)).carrier = (g.toFun (2 * t - 1)).carrier := by
    rw [follow, carrier_reparam, carrier_reindex]
  show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ S.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ S'.carrier) ↔
    x ∈ (if t ≤ 1 / 2 then f.toFun (2 * t) else f.follow g (2 * t - 1)).carrier
  rw [hS.2, hS'.2]
  rcases lt_trichotomy t (1 / 2) with ht | ht | ht
  · rw [if_pos ht.le]; simp only [ht.le, not_le.2 ht, true_and, false_and, or_false]
  · obtain ⟨ε, hε, hg⟩ := g.start'
    have h2 : g.toFun (2 * t - 1) = L' := hg _ (by rw [ht]; linarith)
    have h1 : (f.toFun (2 * t)).carrier = L'.carrier := by
      rw [ht, show (2 : ℝ) * (1 / 2) = 1 by norm_num, carrier_toFun_one]
    rw [if_pos ht.le, h1]; simp only [ht.le, ht.ge, true_and, h2, or_self]
  · rw [if_neg (not_le.2 ht), hfol]; simp only [ht.le, not_le.2 ht, true_and, false_and, false_or]

/-- A cobordism is the track of two isotopies only if these have the same links as sets at every
time. -/
theorem carrier_eq_of_isTrackOf {S : LinkCobordism L L'} {f g : Isotopy L L'}
    (hf : S.IsTrackOf f) (hg : S.IsTrackOf g) (t : ℝ) :
    (f.toFun t).carrier = (g.toFun t).carrier :=
  Set.ext fun x => (hf.2 t x).symm.trans (hg.2 t x)

/-- A track of the exchange of two circles is no track of the isotopy at rest: in the middle of
the exchange the circles are elsewhere. -/
theorem not_isTrackOf_refl_of_exchange {S : LinkCobordism (Link.Isotopy.Sanity.twoCircles 0)
    (Link.Isotopy.Sanity.twoCircles 0)} (h : S.IsTrackOf Link.Isotopy.Sanity.exchange) :
    ¬ S.IsTrackOf (Isotopy.refl (Link.Isotopy.Sanity.twoCircles 0)) := by
  intro h'
  have hmid : Link.Isotopy.Sanity.exchange.toFun (1 / 2) 0 (Real.pi / 2) ∈
      (Link.Isotopy.Sanity.twoCircles 0).carrier :=
    (h'.2 _ _).1 ((h.2 _ _).2 (Set.mem_iUnion.2 ⟨0, _, rfl⟩))
  obtain ⟨j, s, hs⟩ := Set.mem_iUnion.1 hmid
  have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hs
  simp [Link.Isotopy.Sanity.exchange, Link.Isotopy.Sanity.twoCircles,
    Link.Isotopy.Sanity.circleAt, Link.ofContDiff] at hy
  have hstep : TangleB.Curve.smoothStep 2⁻¹ = 1 / 2 :=
    TangleB.Curve.smoothStep_eq_half_iff.2 (by norm_num)
  rw [hstep, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hy
  linarith [Real.sin_le_one s]

/-- A track is oriented as the moving link is: the cylinder over the reversed unknot has the same
points and is no track of the unknot at rest. -/
theorem not_isTrackOf_cylinder_reverse :
    ¬ (LinkCobordism.cylinder (unlink 1).reverse).IsTrackOf (Isotopy.refl (unlink 1)) := by
  rintro ⟨⟨e, he⟩, -⟩
  have h := he 0 (Real.pi / 2)
  rw [Subsingleton.elim (e 0) 0, reverse, reorient_apply] at h
  obtain ⟨-, k, hk⟩ := (unlink 1).injective h
  rw [flip_true] at hk
  have hpi := Real.pi_pos
  have h2 : (1 : ℝ) = k * 2 := by nlinarith
  have h3 : (1 : ℤ) = k * 2 := by exact_mod_cast h2
  omega

/-- The isotopy in the sphere is at each time and parameter the inverse stereographic image. -/
theorem toSphere_apply (f : Isotopy L L') (t : ℝ) (i : Fin n) (s : ℝ) :
    f.toSphere.toFun t i s = stereoInv (f.toFun t i s) :=
  associatedSphereLink_coe _ i s

/-- An isotopy of `ℝ³` is determined by its isotopy in the sphere. -/
theorem toSphere_injective {f g : Isotopy L L'} (h : f.toSphere = g.toSphere) : f = g := by
  refine Link.Isotopy.Sanity.eq_of_toFun (funext fun t => Link.ext fun i s => ?_)
  exact stereoInv_injective (by rw [← toSphere_apply, ← toSphere_apply, h])

/-- The isotopy at rest goes to the isotopy at rest. -/
theorem toSphere_refl (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (Isotopy.refl L).toSphere = Isotopy.refl L.associatedSphereLink :=
  Link.Isotopy.Sanity.eq_of_toFun rfl

/-- Composites go to composites. -/
theorem toSphere_trans (f : Isotopy L L') (g : Isotopy L' L'') :
    (f.trans g).toSphere = f.toSphere.trans g.toSphere := by
  refine Link.Isotopy.Sanity.eq_of_toFun (funext fun t => Link.ext fun i s => ?_)
  rw [toSphere_apply]
  by_cases ht : t ≤ 1 / 2
  · rw [f.trans_apply_of_le g ht, f.toSphere.trans_apply_of_le g.toSphere ht, toSphere_apply]
  · have hend := (f.endParam_spec i).2.2.2 s
    rw [f.trans_apply_of_gt g (not_le.1 ht) i s hend,
      f.toSphere.trans_apply_of_gt g.toSphere (not_le.1 ht) i s
        (j := f.endPerm i) (u := f.endParam i s)
        (by rw [toSphere_apply, hend, associatedSphereLink_coe]),
      toSphere_apply]

/-- Isotopic isotopies stay isotopic in the sphere. -/
theorem toSphere_isIsotopic {f g : Isotopy L L'} (h : f.IsIsotopic g) :
    f.toSphere.IsIsotopic g.toSphere := by
  obtain ⟨F, rfl, rfl, hF⟩ := h
  refine ⟨fun u => (F u).toSphere, rfl, rfl, fun i => ?_⟩
  simp only [toSphere_apply]
  exact contMDiff_stereoInv.comp (hF i)

/-- An isotopy that comes from `ℝ³` never meets the pole. -/
theorem toSphere_ne_pole (f : Isotopy L L') (t : ℝ) (i : Fin n) (s : ℝ) :
    (f.toSphere.toFun t i s : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := by
  rw [toSphere_apply]
  exact stereoInv_apply_three_ne_one _

end

end Knot.IsotopyTrack.Sanity
