/-
Maps near a given one whose boundary lies on a totally real threefold.
-/
import Canon.Lemmas.BareCurves.NearTangent
import Canon.Lemmas.BareCurves.Position
import Canon.Lemmas.BareCurves.Position.Corners

/-!
# Maps near a given one

Let `u` be a map of a surface with boundary on a closed, totally real threefold.  Near a given point
the maps near `u` are immersed and injective, and they meet the threefold at the boundary only or
only once, if `u` does so to first order.  What holds near each point of a compact set holds on it.

## Main definition

* `BareCurves.nearMaps`: the smooth maps near `u` with boundary on the threefold.

## Main results

* `BareCurves.IsMapFamily.eventually_of_nearMaps`: families with finitely many parameters.
* `BareCurves.NearMaps.eventually_mem_boundary_of_eq`: double points near the boundary.
* `BareCurves.NearMaps.eventually_eq_of_mem_range`: inner points on the threefold.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Compact

variable {κ Z : Type*} [TopologicalSpace Z] {l : Filter κ} {D : κ → Z → Prop} {K : Set Z}

/-- What holds near each point of a compact set holds on it. -/
theorem eventually_forall_of_isCompact (hK : IsCompact K)
    (h : ∀ P ∈ K, ∀ᶠ q in l ×ˢ 𝓝 P, D q.1 q.2) : ∀ᶠ k in l, ∀ P ∈ K, D k P :=
  eventually_prod_principal_iff.1 (prod_mono le_rfl principal_le_nhdsSet
    (hK.mem_prod_nhdsSet_of_forall h))

/-- What holds near each point of a compact space holds everywhere. -/
theorem eventually_forall_of_nhds [CompactSpace Z] (h : ∀ P, ∀ᶠ q in l ×ˢ 𝓝 P, D q.1 q.2) :
    ∀ᶠ k in l, ∀ P, D k P :=
  (eventually_forall_of_isCompact isCompact_univ fun P _ => h P).mono
    fun _ hk P => hk P (mem_univ P)

/-- If bad points `P` have bad neighbourhoods, the good ones are in a compact set. -/
theorem exists_isCompact_of_eventually {O : Set Z} (hK : IsCompact K) (hO : IsOpen O)
    (h : ∀ P ∈ K \ O, ∀ᶠ q in l ×ˢ 𝓝 P, ¬ D q.1 q.2) :
    ∃ T ⊆ K ∩ O, IsCompact T ∧ ∀ᶠ k in l, ∀ P ∈ K, D k P → P ∈ T := by
  have h1 : {q : κ × Z | ¬ D q.1 q.2} ∈ l ×ˢ 𝓝ˢ (K \ O) :=
    (hK.diff hO).mem_prod_nhdsSet_of_forall h
  obtain ⟨U, hU, N, hN, hUN⟩ := mem_prod_iff.1 h1
  obtain ⟨N', hN', hKN, hNN⟩ := mem_nhdsSet_iff_exists.1 hN
  refine ⟨K \ N', fun P hP => ⟨hP.1, by_contra fun h => hP.2 (hKN ⟨hP.1, h⟩)⟩, hK.diff hN', ?_⟩
  filter_upwards [hU] with k hk P hP hD
  exact ⟨hP, fun hPN => hUN (mk_mem_prod hk (hNN hPN)) hD⟩

end Compact

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

variable (E S i) in
/-- The smooth maps of `S` with boundary on the threefold `i`. -/
abbrev EdgedMaps : Type :=
  {v : S → X // ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v ∧ MapsTo v ((𝓡∂ 2).boundary S) (range i)}

variable (E i) in
/-- Those near `u`, with their tangent planes. -/
abbrev nearMaps [IsManifold (𝓡∂ 2) ∞ S] (u : S → X) : Filter (EdgedMaps E S i) :=
  comap Subtype.val (nearTangent E u)

variable (E i) in
/-- The tangent space of the threefold `i`. -/
abbrev threefoldTangent (m : M) : Submodule ℝ E :=
  LinearMap.range (threefoldDeriv (E := E) i m).toLinearMap

section Family

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V → EndoField E X} {U : Set V}
  {w : V → S → X} (h : IsMapFamily J i U w)

include h

/-- The maps of a family are smooth. -/
theorem IsMapFamily.contMDiff {z : V} (hz : z ∈ U) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w z) := fun p =>
  (h.contMDiffOn.contMDiffAt (x := (z, p)) (prod_mem_nhds (h.isOpen.mem_nhds hz) univ_mem)).comp p
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-- One map of a family, as a family with no parameters. -/
theorem IsMapFamily.const {z : V} (hz : z ∈ U) :
    IsMapFamily (fun _ : Fin 0 → ℝ => J z) i univ fun _ => w z where
  finrank_eq := h.finrank_eq
  isSmoothEmbedding := h.isSmoothEmbedding
  isClosed_range := h.isClosed_range
  isOpen := isOpen_univ
  isSmoothFamily _ _ := by
    obtain ⟨O, hO, hO', hOJ⟩ := h.isSmoothFamily z hz
    exact ⟨univ, univ_mem, fun _ _ => hO' z (mem_of_mem_nhds hO), hOJ.comp
      (contMDiffOn_const.prodMk contMDiffOn_snd) fun q _ => ⟨mem_of_mem_nhds hO, mem_univ _⟩⟩
  isTotallyReal _ _ := h.isTotallyReal z hz
  contMDiffOn := ((h.contMDiff hz).comp contMDiff_snd).contMDiffOn
  mapsTo _ _ := h.mapsTo z hz
  isHolomorphic _ _ := h.isHolomorphic z hz
  injective_or _ _ := h.injective_or z hz

/-- What holds for the maps near one map of a family holds in the family near it. -/
theorem IsMapFamily.eventually_of_nearMaps [IsManifold (𝓡∂ 2) ∞ S] {z₀ : V} (hz : z₀ ∈ U)
    {P : (S → X) → Prop} (hP : ∀ᶠ v in nearMaps E i (w z₀), P v.1) : ∀ᶠ z in 𝓝 z₀, P (w z) := by
  filter_upwards [(tendsto_nearTangent (h.isOpen.mem_nhds hz) h.contMDiffOn).eventually
    (eventually_comap.1 hP), h.isOpen.mem_nhds hz] with z hz hzU
  exact hz ⟨w z, h.contMDiff hzU, h.mapsTo z hzU⟩ rfl

end Family

namespace NearMaps

variable {J₀ : EndoField E X} {u : S → X}
  (hu : IsMapFamily (fun _ : Fin 0 → ℝ => J₀) i univ fun _ => u)

include hu

/-- The complex structure turns the tangent vectors of the threefold into other ones. -/
theorem eq_zero_of_mem_threefoldTangent {m : M} {x : E} (hx : x ∈ threefoldTangent E i m)
    (hx' : structureAt J₀ (i m) x ∈ threefoldTangent E i m) : x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, hb⟩ := hx'
  obtain ⟨O, hO, hOJ, -⟩ := hu.isSmoothFamily 0 (mem_univ _)
  have h1 := congrArg (fun T : E →L[ℝ] E => T (threefoldDeriv i m a))
    ((hOJ 0 (mem_of_mem_nhds hO)).comp_self (i m))
  have h2 : structureAt J₀ (i m) (threefoldDeriv i m a) = 0 := by
    refine hb.symm.trans ?_
    rw [hu.isTotallyReal 0 (mem_univ _) m b a hb, map_zero]
  exact neg_eq_zero.1 (h1.symm.trans ((congrArg (structureAt J₀ (i m)) h2).trans (map_zero _)))

/-- If `α` and `β` are multiples of `J a` and `J b`, up to tangent vectors of the threefold, for
independent tangent vectors `a` and `b`, they are independent up to tangent vectors. -/
theorem eq_zero_of_sub_mem_threefoldTangent {m : M} {a b α β : E} (ha : a ∈ threefoldTangent E i m)
    (hb : b ∈ threefoldTangent E i m) (hab : LinearIndependent ℝ ![a, b]) {c d : ℝ} (hc : c ≠ 0)
    (hd : d ≠ 0) (hα : α - c • structureAt J₀ (i m) a ∈ threefoldTangent E i m)
    (hβ : β - d • structureAt J₀ (i m) b ∈ threefoldTangent E i m) {y z : ℝ}
    (h : y • α - z • β ∈ threefoldTangent E i m) : y = 0 ∧ z = 0 := by
  have h1 := eq_zero_of_mem_threefoldTangent hu (x := (y * c) • a - (z * d) • b)
    (sub_mem (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)) (by
      rw [map_sub, map_smul, map_smul]
      convert! sub_mem h (sub_mem (Submodule.smul_mem _ y hα) (Submodule.smul_mem _ z hβ)) using 1
      module)
  rw [sub_eq_add_neg, ← neg_smul] at h1
  obtain ⟨h2, h3⟩ := LinearIndependent.pair_iff.1 hab _ _ h1
  exact ⟨(mul_eq_zero.1 h2).resolve_right hc, (mul_eq_zero.1 (neg_eq_zero.1 h3)).resolve_right hd⟩

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- The maps near `u` tend to `u`. -/
theorem tendsC1_nearMaps : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) (nearMaps E i u) (fun v => v.1) u univ :=
  (tendsto_nearTangent_iff (hu.contMDiff (mem_univ 0))).1 tendsto_comap

variable [T2Space X]

/-- Points that `u` separates are separated by the maps near it. -/
theorem eventually_ne {p q : S} (h : u p ≠ u q) :
    ∀ᶠ r in nearMaps E i u ×ˢ 𝓝 (p, q), r.1.1 r.2.1 ≠ r.1.1 r.2.2 :=
  ((((tendsC1_nearMaps hu).tendsto (mem_univ p)).comp (tendsto_fst.prodMk
    ((continuous_fst.tendsto (p, q)).comp tendsto_snd))).prodMk_nhds
      (((tendsC1_nearMaps hu).tendsto (mem_univ q)).comp (tendsto_fst.prodMk
        ((continuous_snd.tendsto (p, q)).comp tendsto_snd)))).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds h)

variable [FiniteDimensional ℝ E]

/-- The boundary of the surface runs along the threefold, and up to vectors tangent to the threefold
the complex structure turns its direction to a multiple of the normal direction of the surface. -/
theorem exists_edge {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) {m : M} (hm : i m = u p) :
    edgeDeriv E u p ∈ threefoldTangent E i m ∧ ∃ c : ℝ, c ≠ 0 ∧ curveDeriv (E := E) u p
      (EuclideanSpace.single 0 (1 : ℝ)) - c • structureAt J₀ (i m) (edgeDeriv E u p) ∈
        threefoldTangent E i m := by
  have h1 : edgeDeriv E u p ∈ threefoldTangent E i m :=
    mfderiv_mem_range_threefoldDeriv hu.isSmoothEmbedding
      ((hu.contMDiff (mem_univ 0)).mdifferentiableAt (by simp)) (hu.mapsTo 0 (mem_univ _)) hp hm
        (by simp)
  obtain ⟨b, hb, h2⟩ := hu.isHolomorphic 0 (mem_univ _) p hp
  refine ⟨h1, ((b 0)⁻¹ : ℝ), inv_ne_zero hb, ?_⟩
  have h3 : curveDeriv (E := E) u p b = b 0 • curveDeriv u p (EuclideanSpace.single 0 (1 : ℝ)) +
      b 1 • edgeDeriv E u p := by
    rw [edgeDeriv, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext j
    fin_cases j <;> simp
  rw [hm, edgeDeriv, ← h2, h3, smul_add, inv_smul_smul₀ hb, sub_add_cancel_left, neg_mem_iff]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h1)

/-- Near a point where `u` is immersed, the maps near `u` are immersed. -/
theorem eventually_curveDeriv_ne_zero {p : S} (hp : curveDeriv (E := E) u p ≠ 0) :
    ∀ᶠ q in nearMaps E i u ×ˢ 𝓝 p, curveDeriv (E := E) q.1.1 q.2 ≠ 0 := by
  filter_upwards [(tendsC1_nearMaps hu).eventually_injective
    (fun v => v.2.1.mdifferentiable (by simp)) ((hu.contMDiff (mem_univ 0)).mdifferentiable
      (by simp)) (mem_univ p) ((hu.injective_or 0 (mem_univ _) p).resolve_right hp)] with q hq hq0
  have h1 : curveDeriv (E := E) q.1.1 q.2 (EuclideanSpace.single 0 (1 : ℝ)) =
      curveDeriv (E := E) q.1.1 q.2 0 := by
    rw [hq0, zero_apply, zero_apply]
  exact (PiLp.single_eq_zero_iff _ _).not.2 one_ne_zero (hq h1)

/-- Near a point where `u` is immersed, the maps near `u` are injective. -/
theorem eventually_eq_of_eq {p : S} (hp : curveDeriv (E := E) u p ≠ 0) :
    ∀ᶠ q in nearMaps E i u ×ˢ 𝓝 (p, p), q.1.1 q.2.1 = q.1.1 q.2.2 → q.2.1 = q.2.2 :=
  (tendsC1_nearMaps hu).eventually_eq_of_eq (fun v => v.2.1.mdifferentiable (by simp))
    ((hu.contMDiff (mem_univ 0)).mdifferentiable (by simp)) (mem_univ p)
      ((hu.injective_or 0 (mem_univ _) p).resolve_right hp)

/-- Near a boundary point where `u` is immersed, the maps near `u` meet the threefold at the
boundary only. -/
theorem eventually_mem_boundary {p : S} (hpS : p ∈ (𝓡∂ 2).boundary S)
    (hp : curveDeriv (E := E) u p ≠ 0) :
    ∀ᶠ q in nearMaps E i u ×ˢ 𝓝 p, q.1.1 q.2 ∈ range i → q.2 ∈ (𝓡∂ 2).boundary S := by
  obtain ⟨m, hm⟩ := hu.mapsTo 0 (mem_univ _) hpS
  refine (tendsC1_nearMaps hu).eventually_mem_boundary (fun v => v.2.1)
    ((hu.contMDiff (mem_univ 0)).mdifferentiable (by simp)) (fun v => v.2.2) hpS
      hu.isSmoothEmbedding hm fun h => ?_
  obtain ⟨h1, c, hc, h2⟩ := exists_edge hu hpS hm
  have h3 : edgeDeriv E u p = 0 := eq_zero_of_mem_threefoldTangent hu h1
    ((Submodule.smul_mem_iff _ hc).1 ((Submodule.sub_mem_iff_right _ h).1 h2))
  have h4 := (hu.injective_or 0 (mem_univ _) p).resolve_right hp (h3.trans (map_zero _).symm)
  exact (PiLp.single_eq_zero_iff _ _).not.2 one_ne_zero h4

/-- Near a double point on the boundary with two tangents, the maps near `u` have double points on
the boundary only. -/
theorem eventually_mem_boundary_of_eq {p q : S} (hp : p ∈ (𝓡∂ 2).boundary S)
    (hq : q ∈ (𝓡∂ 2).boundary S) (hpq : u p = u q)
    (h : LinearIndependent ℝ ![edgeDeriv E u p, edgeDeriv E u q]) :
    ∀ᶠ r in nearMaps E i u ×ˢ 𝓝 (p, q), r.1.1 r.2.1 = r.1.1 r.2.2 →
      r.2.1 ∈ (𝓡∂ 2).boundary S ∧ r.2.2 ∈ (𝓡∂ 2).boundary S := by
  obtain ⟨m, hm⟩ := hu.mapsTo 0 (mem_univ _) hp
  have hd := (hu.contMDiff (mem_univ 0)).mdifferentiable (n := ∞) (by simp)
  refine (tendsC1_nearMaps hu).eventually_mem_boundary_of_eq (fun v => v.2.1) hd (fun v => v.2.2) hp
    (tendsC1_nearMaps hu) (fun v => v.2.1) hd (fun v => v.2.2) hq hu.isSmoothEmbedding hm
      (hm.trans hpq) fun y z hyz => ?_
  obtain ⟨h1, c, hc, h2⟩ := exists_edge hu hp hm
  obtain ⟨h3, d, hd, h4⟩ := exists_edge hu hq (hm.trans hpq)
  exact eq_zero_of_sub_mem_threefoldTangent hu h1 h3 h hc hd h2 h4 hyz

/-- Double points of the maps near `u` that are near a boundary point are on the boundary. -/
theorem eventually_mem_boundary_of_ne (hk : ∀ j < 4, defects (E := E) i u j = ∅) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) (q : S) :
    ∀ᶠ r in nearMaps E i u ×ˢ 𝓝 (p, q), r.1.1 r.2.1 = r.1.1 r.2.2 → r.2.1 ≠ r.2.2 →
      (r.2.1 ∈ (𝓡∂ 2).boundary S ∧ r.2.2 ∈ (𝓡∂ 2).boundary S) ∧ q ∈ (𝓡∂ 2).boundary S ∧ p ≠ q ∧
        u p = u q := by
  have h0 (j) (hj : j < 4) (Q) : Q ∉ defects (E := E) i u j := (hk j hj).symm ▸ notMem_empty Q
  rcases eq_or_ne p q with rfl | hpq
  · filter_upwards [eventually_eq_of_eq hu fun h => h0 1 (by simp) {p} ⟨p, rfl, h⟩] with r hr h1 h2
      using (h2 (hr h1)).elim
  by_cases h : u p = u q
  · have hq : q ∈ (𝓡∂ 2).boundary S := by_contra fun hq => h0 3 (by simp) {q, p}
      ⟨q, ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint q).2 hq, p, hp, rfl, h.symm⟩
    filter_upwards [eventually_mem_boundary_of_eq hu hp hq h
      (by_contra fun hl => h0 2 (by simp) {p, q} ⟨p, hp, q, hq, rfl, hpq, h, hl⟩)] with r hr h1 _
      using ⟨hr h1, hq, hpq, h⟩
  · exact (eventually_ne hu h).mono fun r hr h1 => (hr h1).elim

section Transverse

variable {p : S} (h : ∀ m, i m = u p → ∀ b ≠ 0, curveDeriv (E := E) u p b ∉ threefoldTangent E i m)

include h

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A function that defines the threefold and has an injective derivative along the surface. -/
theorem exists_injective_mfderiv_comp {m : M} (hm : i m = u p) :
    ∃ F : X → E, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F ∧ (∀ᶠ x in 𝓝 (u p), x ∈ range i → F x = 0) ∧
      Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (F ∘ u) p) := by
  obtain ⟨F, hF, h1, h2⟩ := exists_defining_function hu.isSmoothEmbedding m
  refine ⟨F, hF, hm ▸ h1, ?_⟩
  rw [mfderiv_comp p (hF.mdifferentiable (by simp) _)
    ((hu.contMDiff (mem_univ 0)).mdifferentiable (by simp) _)]
  refine (injective_iff_map_eq_zero (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from _)).2 fun b hb =>
    by_contra fun hb0 => h m hm b hb0 (h2 _ ?_)
  rw [hm]
  exact hb

/-- Near an inner point where `u` is transverse to the threefold, the maps near `u` are, too. -/
theorem eventually_notMem_threefoldTangent :
    ∀ᶠ q in nearMaps E i u ×ˢ 𝓝 p, ∀ m, i m = q.1.1 q.2 → ∀ b ≠ 0,
      curveDeriv (E := E) q.1.1 q.2 b ∉ threefoldTangent E i m := by
  by_cases hp : u p ∈ range i
  swap
  · exact (((tendsC1_nearMaps hu).tendsto (mem_univ p)).eventually
      (hu.isClosed_range.isOpen_compl.mem_nhds hp)).mono fun q hq m hm => (hq ⟨m, hm⟩).elim
  obtain ⟨m, hm⟩ := hp
  obtain ⟨F, hF, h1, h2⟩ := exists_injective_mfderiv_comp hu h hm
  have hFd := hF.mdifferentiable (n := ∞) (by simp)
  filter_upwards [((tendsC1_nearMaps hu).comp (hF.of_le (by simp))
    (fun v => v.2.1.mdifferentiable (by simp))
      ((hu.contMDiff (mem_univ 0)).mdifferentiable (by simp))).eventually_injective
        (fun v => hFd.comp (v.2.1.mdifferentiable (by simp)))
          (hFd.comp ((hu.contMDiff (mem_univ 0)).mdifferentiable (by simp))) (mem_univ p) h2,
    ((tendsC1_nearMaps hu).tendsto (mem_univ p)).eventually (eventually_eventually_nhds.2 h1)] with
    q h3 h4 m' hm' b hb ⟨a, ha⟩
  rw [← hm'] at h4
  have hi := hu.isSmoothEmbedding.contMDiff
  have h5 : F ∘ i =ᶠ[𝓝 m'] fun _ => 0 :=
    ((hi.continuous.tendsto m').eventually h4).mono fun x hx => hx (mem_range_self x)
  let D (x : X) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x
  have h6 : D (i m') (threefoldDeriv i m' a) = 0 :=
    (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E => L a)
      (mfderiv_comp m' (hFd _) (hi.mdifferentiable (by simp) m'))).symm.trans
        (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E => L a)
          (h5.mfderiv_eq.trans mfderiv_const))
  refine hb (h3 (Eq.trans ?_ (map_zero _).symm))
  rw [mfderiv_comp q.2 (hFd _) (q.1.2.1.mdifferentiable (by simp) _), ← hm']
  exact (congrArg (D (i m')) ha.symm).trans h6

/-- Near an inner point where `u` is transverse to the threefold, the maps near `u` meet it at most
once, and only if `u` meets it. -/
theorem eventually_eq_of_mem_range :
    ∀ᶠ r in nearMaps E i u ×ˢ 𝓝 (p, p), r.1.1 r.2.1 ∈ range i → r.1.1 r.2.2 ∈ range i →
      u p ∈ range i ∧ r.2.1 = r.2.2 := by
  have h0 := (tendsC1_nearMaps hu).tendsto (mem_univ p)
  have h0' : Tendsto (fun r : EdgedMaps E S i × S × S => r.1.1 r.2.1) (nearMaps E i u ×ˢ 𝓝 (p, p))
      (𝓝 (u p)) := h0.comp (tendsto_fst.prodMk ((continuous_fst.tendsto (p, p)).comp tendsto_snd))
  have h0'' : Tendsto (fun r : EdgedMaps E S i × S × S => r.1.1 r.2.2) (nearMaps E i u ×ˢ 𝓝 (p, p))
      (𝓝 (u p)) := h0.comp (tendsto_fst.prodMk ((continuous_snd.tendsto (p, p)).comp tendsto_snd))
  by_cases hp : u p ∈ range i
  swap
  · exact (h0'.eventually (hu.isClosed_range.isOpen_compl.mem_nhds hp)).mono
      fun r hr h => (hr h).elim
  obtain ⟨m, hm⟩ := hp
  obtain ⟨F, hF, h1, h2⟩ := exists_injective_mfderiv_comp hu h hm
  have hFd := hF.mdifferentiable (n := ∞) (by simp)
  filter_upwards [((tendsC1_nearMaps hu).comp (hF.of_le (by simp))
    (fun v => v.2.1.mdifferentiable (by simp))
      ((hu.contMDiff (mem_univ 0)).mdifferentiable (by simp))).eventually_eq_of_eq
        (fun v => hFd.comp (v.2.1.mdifferentiable (by simp)))
          (hFd.comp ((hu.contMDiff (mem_univ 0)).mdifferentiable (by simp))) (mem_univ p) h2,
    h0'.eventually h1, h0''.eventually h1] with r h3 h4 h5 h6 h7
  exact ⟨⟨m, hm⟩, h3 ((h4 h6).trans (h5 h7).symm)⟩

end Transverse

end NearMaps

end BareCurves
