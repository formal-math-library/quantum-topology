/-
Regular curves with a node move through it.
-/
import Canon.Lemmas.BareCurves.CleanFamily
import Canon.Lemmas.BareCurves.FamilyVelocities
import Canon.Lemmas.BareCurves.FreezeNode
import Canon.Lemmas.BareCurves.Position

/-!
# The motion of a curve with a node

A regular holomorphic curve moves when the almost complex structure does, and its velocity solves
the linearised equation.  If all solutions of this equation move the node, then the curve is a
crossing for suitable structures.

## Main results

* `BareCurves.HasSignFor.exists_isMotion`: regular curves move with the structures.
* `BareCurves.exists_structure_crossing`: structures for which a curve with a node is a crossing.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {i : M → X} {u : BareMap (range i)} {t : ℝ}

/-- A curve with one node has a double point on its boundary, or an interior point on the
threefold. -/
private theorem IsMovingNode.or {η : u.carrier → E}
    (h : IsMovingNode i u.toFun η) :
    ((∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∉ range i) ∧
      ∃ p ∈ (𝓡∂ 2).boundary u.carrier, ∃ q ∈ (𝓡∂ 2).boundary u.carrier, p ≠ q ∧
        (∀ x y, u.toFun x = u.toFun y ↔ x = y ∨ s(x, y) = s(p, q)) ∧
        LinearIndependent ℝ ![edgeDeriv E u.toFun p, edgeDeriv E u.toFun q, η p - η q]) ∨
    Injective u.toFun ∧ ∃ p ∈ (𝓡∂ 2).interior u.carrier,
      (∀ q ∈ (𝓡∂ 2).interior u.carrier, u.toFun q ∈ range i ↔ q = p) ∧
      ∀ m, i m = u.toFun p → LinearIndependent ℝ
        ![curveDeriv u.toFun p (EuclideanSpace.single 0 (1 : ℝ)), edgeDeriv E u.toFun p,
          threefoldDeriv i m (EuclideanSpace.single 0 (1 : ℝ)),
          threefoldDeriv i m (EuclideanSpace.single 1 (1 : ℝ)),
          threefoldDeriv i m (EuclideanSpace.single 2 (1 : ℝ)), η p] := by
  obtain ⟨p, hp, q, hq, hpq, huv, hn, hl⟩ | ⟨p, hp, hn, hl⟩ := h
  · refine .inl ⟨fun x hx hxi => ?_, p, hp, q, hq, hpq, fun x y => ⟨fun hxy => ?_, ?_⟩, hl⟩
    · have h1 : x ∈ nodes i u.toFun := .inr ⟨hx, hxi⟩
      rw [hn] at h1
      have h2 : x ∈ (𝓡∂ 2).boundary u.carrier := by
        obtain rfl | rfl := h1
        exacts [hp, hq]
      exact (ModelWithCorners.disjoint_interior_boundary).notMem_of_mem_right h2 hx
    · refine or_iff_not_imp_left.2 fun hne => ?_
      have h1 : x ∈ nodes i u.toFun := .inl ⟨y, Ne.symm hne, hxy.symm⟩
      have h2 : y ∈ nodes i u.toFun := .inl ⟨x, hne, hxy⟩
      rw [hn] at h1 h2
      obtain rfl | rfl := h1 <;> obtain rfl | rfl := h2
      exacts [(hne rfl).elim, rfl, Sym2.eq_swap, (hne rfl).elim]
    · rintro (rfl | h1)
      · rfl
      · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 h1
        exacts [huv, huv.symm]
  · have hinj : Injective u.toFun := fun x y hxy => by
      by_contra hne
      have h1 : x ∈ nodes i u.toFun := .inl ⟨y, Ne.symm hne, hxy.symm⟩
      have h2 : y ∈ nodes i u.toFun := .inl ⟨x, hne, hxy⟩
      rw [hn] at h1 h2
      exact hne (h1.trans h2.symm)
    refine .inr ⟨hinj, p, hp, fun q hq => ⟨fun h => ?_, ?_⟩, hl⟩
    · exact hn.subset (.inr ⟨hq, h⟩ : q ∈ nodes i u.toFun)
    · rintro rfl
      obtain ⟨x, hx, hxq⟩ | h := hn.symm.subset (mem_singleton q)
      exacts [(hx (hinj hxq)).elim, h.2]

variable [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J' : ℝ → EndoField E X}

/-- **Regular curves move** with the structures, and the velocity solves the linearised equation, up
to tangent vectors of the curve. -/
theorem HasSignFor.exists_isMotion {s : ℤˣ} (hs : HasSignFor (J' t) i closes u.toFun s)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hσ : σ.IsTamed (J' t)) (hJ : IsSmoothFamily J' t)
    (hu : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) :
    ∃ w, IsMotion J' t u w ∧
      (fun p => velocity E (fun s => w s p) t) ∈ bundleSections i u.toFun (fun _ => .id ℝ E) ∧
      ∀ p b, sheetEquation (fun s _ => J' s) t u.toFun 1 (fun p => velocity E (fun s => w s p) t)
        p b ∈ range (curveDeriv (E := E) u.toFun p) := by
  obtain ⟨W, hW, hW', hWi⟩ := exists_isOpen_closure_subset_interior (S := u.carrier)
  obtain ⟨O, hO, w, hw0, hw, hwO, -⟩ := exists_persistence hi hu hJ hσ hs hW hW'
  obtain ⟨O', hO', hJO, -⟩ := id hJ
  -- the time stays in a small interval
  obtain ⟨δ, hδ, hδO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (interior_mem_nhds.2 hO)
  let f : ContDiffBump t := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let g (s : ℝ) : ℝ := t + f s * (s - t)
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (f.contDiff.mul (contDiff_id.sub contDiff_const))
  have hgt : ∀ᶠ s in 𝓝 t, g s = s := by
    filter_upwards [f.eventuallyEq_one] with s hs
    simp [g, hs]
  have hgO (s : ℝ) : g s ∈ interior O := by
    refine hδO ?_
    rw [mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg f.nonneg]
    obtain h | h := lt_or_ge (dist s t) δ
    · exact (mul_le_of_le_one_left (abs_nonneg _) f.le_one).trans h.le
    · rw [f.zero_of_le_dist h, zero_mul]
      exact hδ.le
  let w' (s : ℝ) : u.carrier → X := w (g s)
  have hws : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ fun q : ℝ × u.carrier => w' q.1 q.2 :=
    fun q => (hw.contMDiffAt (x := (g q.1, q.2)) (prod_mem_nhds (mem_interior_iff_mem_nhds.1
      (hgO q.1)) univ_mem)).comp q ((hg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd q)
  have hw't : w' t = u.toFun := (congrArg w hgt.self_of_nhds).trans hw0
  have hb := isBorderedCurve_of_isHolomorphic hi (hJO t (mem_of_mem_nhds hO')) hσ hs.isHolomorphic
    hu
  have hV : {s | g s = s} ∩ O' ∈ 𝓝 t := inter_mem hgt hO'
  have hV' : ∀ s ∈ {s | g s = s} ∩ O', w' s = w s ∧ (∀ p, HasComplexPlaneAt (J' s) (w s) p) ∧
      MapsTo (w s) ((𝓡∂ 2).boundary u.carrier) (range i) ∧ ∀ p ∉ W, ∀ v,
        curveDeriv (E := E) (w s) p (turn v) = structureAt (J' s) (w s p) (curveDeriv (w s) p v) :=
    fun s hs => ⟨congrArg w hs.1, hwO s ((congrArg (· ∈ O) hs.1).mp (interior_subset (hgO s)))⟩
  have hWb : (closure W)ᶜ ∈ 𝓝ˢ ((𝓡∂ 2).boundary u.carrier) :=
    isClosed_closure.isOpen_compl.mem_nhdsSet.2 fun p hp h =>
      ((𝓡∂ 2).compl_boundary.symm.le (hWi h)) hp
  have hv := familyVelocity_mem_bundleSections (w := w') (O := {s | g s = s} ∩ O') hV
    hws.contMDiffOn hb.isSmoothEmbedding (fun s hs => (hV' s hs).1 ▸ (hV' s hs).2.2.1) 1
  have hv' := sheetEquation_familyVelocity_mem_range (w := w') hJ hV hws.contMDiffOn
    (hw't ▸ hb) (fun s hs p v => ?_) 1
  · rw [hw't] at hv hv'
    refine ⟨w', ⟨hws, hw't, ?_⟩, hv, hv'⟩
    filter_upwards [hV] with s hs
    obtain ⟨h1, h2, h3, h4⟩ := hV' s hs
    obtain ⟨v, e, hv, he⟩ := exists_bareMap_of_hasComplexPlaneAt (hJO s hs.2) (w := w s)
      (h1 ▸ hws.comp (contMDiff_const.prodMk contMDiff_id)) h2 h3
      (mem_of_superset hWb fun p hp => h4 p fun h => hp (subset_closure h))
    exact ⟨v, hv, e, he.trans h1.symm⟩
  · rw [(hV' s hs).1]
    obtain rfl | hv := eq_or_ne v 0
    · exact ⟨0, by simp⟩
    · obtain ⟨v', h, -⟩ := ((hV' s hs).2.1 p).2 v hv
      exact ⟨v', h.symm⟩

/-- **A curve with a node is a crossing** for structures near the given one: if a path of structures
begins in this way and all solutions of the linearised equation move the node, then the curve moves
through it, and the curves that branch off at the node do not stay at one time. -/
theorem exists_structure_crossing {J J₀ : EndoField E X}
    {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hJ₀ : IsAlmostComplexStructure J₀)
    (hσ₀ : σ.IsTamed J₀) (hcl : IsSpinTest closes) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hΩ : IsRealVolumeForm J i Ω)
    (hu : u.IsHolomorphic fun _ => J)
    (hu' : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {U : Set X} (hU : IsOpen U)
    (hUu : ∀ p, ∃ q ∈ connectedComponent p, q ∈ (𝓡∂ 2).interior u.carrier ∧ u.toFun q ∈ U ∧
      ∀ q', u.toFun q' = u.toFun q → q' = q) {ε : ℝ} (hε : 0 < ε) {η : u.carrier → E}
    (hη : IsMovingNode i u.toFun η) :
    ∃ J₁ : EndoField E X, IsAlmostComplexStructure J₁ ∧ σ.IsTamed J₁ ∧
      (∀ p, J₁ (u.toFun p) = J (u.toFun p)) ∧ (∀ x ∉ U, J₁ x = J x) ∧
      (∀ x, IsWithin σ J₀ ε x (J₁ x) (J x)) ∧ (∃ s, HasSignFor J₁ i closes u.toFun s) ∧
      ∀ (J' : ℝ → EndoField E X) (t : ℝ), IsSmoothFamily J' t → J' t = J₁ →
        (∀ ξ ∈ bundleSections i u.toFun fun _ => .id ℝ E, (∀ p b,
          sheetEquation (fun s _ => J' s) t u.toFun 1 ξ p b ∈
            range (curveDeriv (E := E) u.toFun p)) → IsMovingNode i u.toFun ξ) →
          ∃ w, IsMotion J' t u w ∧ (IsHyperbolic E t u w ∧ (∀ B : Band J' i t u,
            (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) →
              deriv B.time 0 ≠ 0) ∨
          IsElliptic E t u w ∧ ∀ B : Hole J' i t u,
            (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) →
              deriv B.time 0 ≠ 0) := by
  obtain ⟨-, p, hp, q, -, hpq, h1, -⟩ | ⟨hinj, p, hp, h1, -⟩ := hη.or
  · obtain ⟨J₁, h2, h3, h4, h5, h6, ⟨s, hs⟩, h7⟩ := exists_structure_band hJ₀ hσ₀ hcl hi hJ hσ hΩ hu
      hu' hU hUu hε hp hpq ((h1 p q).2 (.inr rfl)) fun x y => (h1 x y).1
    refine ⟨J₁, h2, h3, h4, h5, h6, ⟨s, hs⟩, fun J' t hJ' ht hξ => ?_⟩
    subst ht
    obtain ⟨w, hw, hv, hv'⟩ := hs.exists_isMotion hi h3 hJ' hu'
    refine ⟨w, hw, .inl ⟨?_, h7 J' t hJ' rfl⟩⟩
    exact (hξ _ hv hv').or.resolve_right fun h => hpq (h.1 ((h1 p q).2 (.inr rfl)))
  · obtain ⟨J₁, h2, h3, h4, h5, h6, ⟨s, hs⟩, h7⟩ := exists_structure_hole hJ₀ hσ₀ hcl hi hJ hσ hΩ hu
      hu' hU hUu hε hp hinj fun x hx => (h1 x hx).1
    refine ⟨J₁, h2, h3, h4, h5, h6, ⟨s, hs⟩, fun J' t hJ' ht hξ => ?_⟩
    subst ht
    obtain ⟨w, hw, hv, hv'⟩ := hs.exists_isMotion hi h3 hJ' hu'
    refine ⟨w, hw, .inr ⟨?_, h7 J' t hJ' rfl⟩⟩
    refine (hξ _ hv hv').or.resolve_left fun ⟨_, x, _, y, _, hxy, h, _⟩ => ?_
    exact hxy (hinj ((h x y).2 (.inr rfl)))

end BareCurves
