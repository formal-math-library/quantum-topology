/-
The value of a curve whose domain is changed near a node.
-/
import Canon.Lemmas.BareCurves.ComponentChange

/-!
# The value of a curve under a change of the domain

The value of a curve is a product over the components without boundary, times a factor of the other
components.  After a change near a node, the first product is still taken over the components of the
old domain, and only the numbers of hits can be different.

## Main definitions and results

* `BareCurves.closedFactor`: the factor of a component for given numbers of hits.
* `BareCurves.ChainSystem.valueAt_eq`: the value after a change.
* `BareCurves.ChainSystem.valueAt_eq_of_isOrientedDiffeo`: the value of a curve that moves.
* `BareCurves.eventually_exists_homotopy`: smooth families are homotopies.
-/

open AlgebraicTopology Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **The maps of a smooth family** near a compact set are homotopic. -/
theorem eventually_exists_homotopy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {f : ℝ → S → X} {K : Set S}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × S => f q.1 q.2) (0, x)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∃ H : ℝ × S → X, ContinuousOn H (univ ×ˢ K) ∧
      (∀ p ∈ K, H (0, p) = f 0 p) ∧ ∀ p ∈ K, H (1, p) = f r p := by
  have h1 : ∀ᶠ q in 𝓝 (0 : ℝ) ×ˢ 𝓝ˢ K, ContinuousAt (fun q : ℝ × S => f q.1 q.2) q := by
    refine hK.mem_prod_nhdsSet_of_forall fun x hx => ?_
    rw [← nhds_prod_eq]
    have : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by norm_cast)
    have : IsManifold (𝓡∂ 2) 1 S := .of_le (n := ∞) (by norm_cast)
    exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 ((hf x hx).of_le (m := 1)
      (by norm_cast))).mono fun q hq => hq.continuousAt
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.curry)
  filter_upwards [ball_mem_nhds (0 : ℝ) hε] with r hr
  let g : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) * r
  refine ⟨fun q => f (g q.1) q.2, fun q hq => ?_, fun p _ => ?_, fun p _ => ?_⟩
  · have h3 : g q.1 ∈ ball (0 : ℝ) ε := by
      rw [mem_ball_zero_iff] at hr ⊢
      rw [norm_mul, Real.norm_of_nonneg (projIcc (0 : ℝ) 1 zero_le_one q.1).2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (projIcc (0 : ℝ) 1 zero_le_one q.1).2.2).trans_lt hr
    have h4 : ContinuousAt (fun q : ℝ × S => f q.1 q.2) (g q.1, q.2) :=
      (h2 _ h3).self_of_nhdsSet _ hq.2
    exact (ContinuousAt.comp (f := fun q : ℝ × S => (g q.1, q.2)) h4
      (by fun_prop)).continuousWithinAt
  · simp [g]
  · simp [g]

attribute [local instance] StatementNotions.OpenModuli.borderedRiemannSurface_opens

section Surface

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [BorderedRiemannSurface S']

/-- A map that embeds an open part, with its orientation and its boundary, is an oriented
diffeomorphism to the image. -/
theorem exists_isOrientedDiffeo {U : Opens S} {U' : Opens S'} {φ : S → S'}
    (hφ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ φ U) (hinj : InjOn φ U) (him : φ '' U = U')
    (ho : ∀ p ∈ U, (BorderedRiemannSurface.orientation S).PreservesAt
      (BorderedRiemannSurface.orientation S') φ p)
    (hb : ∀ p ∈ U, p ∈ (𝓡∂ 2).boundary S → φ p ∈ (𝓡∂ 2).boundary S') :
    ∃ e : U → U', IsOrientedDiffeo e ∧ ∀ p, (e p : S') = φ p := by
  let e : U → U' := fun p => ⟨φ p, him.subset ⟨p, p.2, rfl⟩⟩
  have he : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e := (ContMDiff.subtypeVal_comp_iff _ _).1
    (hφ.comp_contMDiff contMDiff_subtype_val fun p => p.2)
  have heo : (BorderedRiemannSurface.orientation U).Preserves
      (BorderedRiemannSurface.orientation U') e := fun p =>
    .of_comp_left (preserves_val U' _) ((ho p p.2).comp (preserves_val U p)
        ((hφ.contMDiffAt (U.isOpen.mem_nhds p.2)).mdifferentiableAt (by simp))
        (contMDiff_subtype_val (n := 1) |>.mdifferentiableAt one_ne_zero))
      (contMDiff_subtype_val (n := 1) |>.mdifferentiableAt one_ne_zero)
      (he.mdifferentiableAt (by simp))
  refine ⟨e, ⟨⟨(heo.isLocalDiffeomorph_halfSpace he ?_).diffeomorphOfBijective
    ⟨fun p q hpq => ?_, fun q => ?_⟩, rfl⟩, heo⟩, fun _ => rfl⟩
  · intro p hp
    rw [ModelWithCorners.boundary_open] at hp ⊢
    exact hb p p.2 hp
  · exact Subtype.ext (hinj p.2 q.2 (congrArg Subtype.val hpq))
  · obtain ⟨p, hp, hpq⟩ := him.superset q.2
    exact ⟨⟨p, hp⟩, Subtype.ext hpq⟩

omit [BorderedRiemannSurface S] in
/-- The signs of the components without boundary do not change. -/
theorem IsChange.closedSign_eq [CompactSpace S] {D N : Set S} {φ : S → S'} (h : IsChange D N φ)
    {p : S} (hp : p ∈ closedPart N) : closedSign (φ p) = closedSign p := by
  have h1 : ¬ (connectedComponent (φ p) ∩ (𝓡∂ 2).boundary S').Nonempty := h.notMem_openPart hp
  have h2 : ¬ (connectedComponent p ∩ (𝓡∂ 2).boundary S).Nonempty := BareCurves.notMem_openPart hp
  rw [closedSign, closedSign, if_neg h1, if_neg h2]
  have hN : connectedComponent p ⊆ Nᶜ := fun q hq hqN => disjoint_left.1 hp hq (.inr hqN)
  have hc := h.continuousOn.mono (hN.trans (compl_subset_compl.2 h.subset))
  have hcomp := isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := p)).isCompact
  have he : IsClosedEmbedding (domRestrict (connectedComponent p) φ) :=
    (continuousOn_iff_continuous_domRestrict.1 hc).isClosedEmbedding fun x y hxy =>
      Subtype.ext (h.eq_of_eq x (hN x.2) y (fun hy => hN y.2 (h.subset hy)) hxy)
  have h3 := eulerCharacteristic_eq_of_homeomorph he.isEmbedding.toHomeomorph
  rw [range_domRestrict, h.image_connectedComponent hp] at h3
  rw [h3]

end Surface

variable {X : Type} [TopologicalSpace X] {L : Set X} {R : Type*} {b : BareMap (∅ : Set X) → R}
  {u v : BareMap L} {D N : Set u.carrier} {φ : u.carrier → v.carrier}

/-- The values of the components without boundary do not change. -/
theorem IsHomotopyInvariant.closedComponent_eq (hb : IsHomotopyInvariant b) (h : IsChange D N φ)
    {p : u.carrier} (hp : p ∈ closedPart N)
    (hφ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ φ (connectedComponent p))
    (ho : ∀ q ∈ connectedComponent p, (BorderedRiemannSurface.orientation u.carrier).PreservesAt
      (BorderedRiemannSurface.orientation v.carrier) φ q)
    {H : ℝ × u.carrier → X} (hH : ContinuousOn H (univ ×ˢ connectedComponent p))
    (h0 : ∀ q ∈ connectedComponent p, H (0, q) = u.toFun q)
    (h1 : ∀ q ∈ connectedComponent p, H (1, q) = v.toFun (φ q)) :
    b (closedComponent v (φ p) (h.notMem_openPart hp)) =
      b (closedComponent u p (notMem_openPart hp)) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) v.carrier
  have hN : connectedComponent p ⊆ Nᶜ := fun q hq hqN => disjoint_left.1 hp hq (.inr hqN)
  obtain ⟨e, he, hef⟩ := exists_isOrientedDiffeo
    (U := ⟨connectedComponent p, isOpen_connectedComponent⟩)
    (U' := ⟨connectedComponent (φ p), isOpen_connectedComponent⟩) hφ
    (fun x hx y hy hxy => h.eq_of_eq x (hN hx) y (fun hyD => hN hy (h.subset hyD)) hxy)
    (h.image_connectedComponent hp) ho fun q hq hqb => (h.mem_boundary_iff q (hN hq)).2 hqb
  exact (hb (closedComponent u p (notMem_openPart hp))
    (closedComponent v (φ p) (h.notMem_openPart hp)) e he (fun q => H (q.1, q.2.1))
    (hH.comp_continuous (by fun_prop) fun q => ⟨trivial, q.2.2⟩) (fun q => h0 q.1 q.2)
    fun q => (h1 q.1 q.2).trans (congrArg v.toFun (hef q).symm)).symm

/-- The points of a component define one closed component. -/
theorem closedComponent_eq_of_mem {p q : u.carrier} (hp : p ∉ openPart u.carrier)
    (hq : q ∉ openPart u.carrier) (h : q ∈ connectedComponent p) :
    closedComponent u q hq = closedComponent u p hp := by
  have h1 {U U' : Opens u.carrier} (h : U = U') (hU hU' h2 h2') :
      part (L' := (∅ : Set X)) u U hU h2 = part u U' hU' h2' := by subst h; rfl
  exact h1 (Opens.ext (connectedComponent_eq h).symm) _ _ _ _

variable {ι : Type} [Fintype ι] {R : Type*} [CommRing R]

/-- The factor of a component without boundary that has the numbers `n` of hits. -/
def closedFactor (a : ι → Rˣ) (b : BareMap (∅ : Set X) → R) (u : BareMap L) (n : ι → ℤ)
    (p : u.carrier) : R := by
  classical exact if hp : p ∈ openPart u.carrier then 1 else
    ((closedSign p : ℤ) : R) * (((∏ k, a k ^ n k : Rˣ) : R) - b (closedComponent u p hp))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X] {F : Set ℂ}
  {part : EuclideanSpace ℝ (Fin 3) → ι} {J : ℝ → EndoField E X} {i : thickening F → X} {V : Type*}
  [AddCommGroup V] [Module R V] {a : ι → Rˣ} {z : Rˣ} {b : BareMap (∅ : Set X) → R}
  {Φ : Homfly.ClosedLink F → V}

/-- The points of a component define one factor. -/
theorem ChainSystem.factor_eq_of_mem (C : ChainSystem part J i) {u : BareMap (range i)}
    {q : ℝ × EuclideanSpace ℝ (Fin 3)} {x y : u.carrier} (h : y ∈ connectedComponent x) :
    C.factor a b q u y = C.factor a b q u x := by
  have h1 : y ∈ openPart u.carrier ↔ x ∈ openPart u.carrier := by
    rw [openPart, mem_ofPred, mem_ofPred, connectedComponent_eq h]
  rw [ChainSystem.factor, ChainSystem.factor]
  by_cases hx : x ∈ openPart u.carrier
  · rw [dif_pos hx, dif_pos (h1.2 hx)]
  · rw [dif_neg hx, dif_neg (h1.not.2 hx), closedComponent_eq_of_mem hx _ h, closedSign, closedSign,
      connectedComponent_eq h]

/-- **The value of a curve after a change** of its domain. -/
theorem ChainSystem.valueAt_eq (C : ChainSystem part J i) (hb : IsHomotopyInvariant b)
    {u v : BareMap (range i)} {D N : Set u.carrier} {φ : u.carrier → v.carrier}
    (h : IsChange D N φ) (hφ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ φ (closedPart N))
    (ho : ∀ p ∈ closedPart N, (BorderedRiemannSurface.orientation u.carrier).PreservesAt
      (BorderedRiemannSurface.orientation v.carrier) φ p)
    {H : ℝ × u.carrier → X} (hH : ContinuousOn H (univ ×ˢ closedPart N))
    (h0 : ∀ p ∈ closedPart N, H (0, p) = u.toFun p)
    (h1 : ∀ p ∈ closedPart N, H (1, p) = v.toFun (φ p)) (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    C.valueAt a z b Φ q v =
      (∏ᶠ c ∈ closedComponents N, closedFactor a b u
        (fun k => C.hits k q v (φ '' connectedComponent (Quotient.out c))) (Quotient.out c)) •
      (z ^ (-eulerCharacteristic v.carrier) * ∏ k, a k ^ C.hits k q v (openPart v.carrier)) •
        C.boundaryClass Φ q v := by
  rw [ChainSystem.valueAt, h.finprod_eq]
  · congr 1
    refine finprod_mem_congr rfl fun c hc => ?_
    have hcc := connectedComponent_subset_closedPart hc
    rw [ChainSystem.factor, closedFactor, dif_neg (h.notMem_openPart hc),
      dif_neg (BareCurves.notMem_openPart hc), h.closedSign_eq hc, h.image_connectedComponent hc,
      hb.closedComponent_eq h hc (hφ.mono hcc) (fun p hp => ho p (hcc hp))
        (hH.mono (prod_mono_right hcc)) (fun p hp => h0 p (hcc hp)) fun p hp => h1 p (hcc hp)]
  · exact fun y w hw => C.factor_eq_of_mem hw
  · intro y hy
    rw [ChainSystem.factor, dif_pos hy]

/-- **The value of a curve that moves**. -/
theorem ChainSystem.valueAt_eq_of_isOrientedDiffeo (C : ChainSystem part J i)
    (hb : IsHomotopyInvariant b) {u v : BareMap (range i)} {e : u.carrier → v.carrier}
    (he : IsOrientedDiffeo e) {H : ℝ × u.carrier → X} (hH : Continuous H)
    (h0 : ∀ p, H (0, p) = u.toFun p) (h1 : ∀ p, H (1, p) = v.toFun (e p))
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    C.valueAt a z b Φ q v =
      (∏ᶠ c ∈ closedComponents ∅, closedFactor a b u
        (fun k => C.hits k q v (e '' connectedComponent (Quotient.out c))) (Quotient.out c)) •
      (z ^ (-eulerCharacteristic u.carrier) * ∏ k, a k ^ C.hits k q v (e '' (closedPart ∅)ᶜ)) •
        C.boundaryClass Φ q v := by
  obtain ⟨⟨Ψ, hΨ⟩, ho⟩ := id he
  have h2 : eulerCharacteristic v.carrier = eulerCharacteristic u.carrier :=
    (eulerCharacteristic_eq_of_homeomorph Ψ.toHomeomorph).symm
  have h3 : openPart v.carrier = e '' (closedPart ∅)ᶜ := by
    rw [he.isChange.openPart_eq, sdiff_empty]
  rw [C.valueAt_eq hb he.isChange (hΨ ▸ Ψ.contMDiff.contMDiffOn) (fun p _ => ho p) hH.continuousOn
    (fun p _ => h0 p) fun p _ => h1 p, h2, h3]

end BareCurves
