/-
The number of points of the manifold of curves that belong to a regular solution.
-/
import Canon.Lemmas.BareCurves.CurveManifold.Basic
import Canon.Lemmas.BareCurves.Value.SplitValue
import Canon.Lemmas.Manifold.SignedZeros.ManyValued.Labels
import Canon.Lemmas.FurtherProofs.SkeinCount.SignComp

/-!
# Regular solutions in the manifold of curves

## Main result

* `BareCurves.IsCurveManifold.exists_hasManyNumber_sub`: near a regular solution the number of
  points with `c x = b x k` is the sum of the signs of the branches that it solves.
-/

open Filter Manifold Set SignedZeros SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {J' : P → EndoField E X} {O : Set P}
  {𝓜 : Type} [TopologicalSpace 𝓜] {κ : 𝓜 → OpenPartialHomeomorph 𝓜 P} {c : 𝓜 → P}
  {v : 𝓜 → BareMap (range i)}

namespace IsCurveManifold

variable [FiniteDimensional ℝ P] (h : IsCurveManifold i closes J' O κ c v)
include h

/-- At a regular curve the points with the same structure are isolated. -/
theorem eventually_isIsomorphic {x₀ : 𝓜} {s : ℤˣ}
    (hs : HasSignFor (J' (c x₀)) i closes (v x₀).toFun s) :
    ∀ᶠ x in 𝓝 x₀, (v x).IsHolomorphic (fun _ => J' (c x₀)) → (v x).IsIsomorphic (v x₀) := by
  obtain ⟨A, hA⟩ := h.exists_tendsto x₀
  obtain ⟨U, hU, hinj⟩ := (h.isOrientedAtlas.exists_injOn (h.smoothAt x₀)
    (by simp [h.jacobianSign_eq x₀ s hs])).1
  have h1 := (h.eventually_exists_eq x₀ U hU A).curry.self_of_nhds
  have h2 : ∀ᶠ w in ((v x₀).exactApproach A).map Sigma.fst, w.IsHolomorphic (fun _ => J' (c x₀)) →
      ∃ x' ∈ U, c x' = c x₀ ∧ w.IsIsomorphic (v x') := eventually_map.2 h1
  filter_upwards [hA.eventually h2] with x hx hxJ
  obtain ⟨x', hx'U, hx', hxx'⟩ := hx hxJ
  rwa [← hinj hx'U (mem_of_mem_nhds hU) hx']

/-- **Regular solutions.**  Let `β` be the labels of the solution `u`, and `ε k` its sign for the
branch `k`, if it solves this branch.  If the structures of the branches do not change near `u`
while their labels are drawn to those of `u`, then the number of points `x` with `c x = b x k` that
belong to `u` is the sum of these signs. -/
theorem exists_hasManyNumber_sub [T2Space 𝓜] {u : BareMap (range i)} {N : ℕ} {β : Fin N → P}
    {ε : Fin N → ℤˣ} (hβ : ∀ k, u.IsHolomorphic (fun _ => J' (β k)) → β k ∈ O ∧
      IsFreeCurve i J' (β k) u ∧ HasSignFor (J' (β k)) i closes u.toFun (ε k))
    (hJ : ∀ e ∈ O, IsAlmostComplexStructure (J' e)) {b : 𝓜 → Fin N → P}
    (hb : ∀ x, (v x).IsIsomorphic u → ∃ π : Equiv.Perm (Fin N), ∀ k, b x (π k) = β k)
    (hb' : ∀ x, (v x).IsIsomorphic u → c x ∈ range β → ∀ᶠ y in 𝓝 x, IsManyContinuousAt b y)
    (hfr : ∀ x, (v x).IsIsomorphic u → c x ∈ range β → ∀ᶠ q in 𝓝 (c x, x), (∃ k, b q.2 k = q.1) →
      ∀ s ∈ Icc (0 : ℝ) 1, c q.2 = q.1 + s • (c x - q.1) →
        (v q.2).IsHolomorphic fun _ => J' (c x)) {U : Set 𝓜}
    (hU : U ∈ 𝓝ˢ {x | (v x).IsIsomorphic u ∧ ∃ k, c x = b x k}) :
    ∃ V ⊆ U, IsOpen V ∧ {x | (v x).IsIsomorphic u ∧ ∃ k, c x = b x k} ⊆ V ∧
      HasManyNumber κ V (fun x k => c x - b x k)
        (∑ᶠ (k) (_ : u.IsHolomorphic fun _ => J' (β k)), (ε k : ℤ)) := by
  classical
  -- the points of the solution
  let S : Set P := β '' {k | u.IsHolomorphic fun _ => J' (β k)}
  have hS : S.Finite := toFinite _
  let : Fintype S := hS.fintype
  have h1 (e : S) : ∃ x, c x = e ∧ (v x).IsIsomorphic u := by
    obtain ⟨_, k, hk, rfl⟩ := e
    exact (h.exists_eq _ (hβ k hk).1 _ (hβ k hk).2.1).imp fun x hx => ⟨hx.1, hx.2.symm⟩
  choose y hy hyu using h1
  have hsolved {e : P} (he : e ∈ S) (k) (hk : β k = e) : u.IsHolomorphic fun _ => J' (β k) := by
    obtain ⟨k', hk', rfl⟩ := he
    exact hk ▸ hk'
  have hsign (e : S) (k) (hk : β k = e) :
      HasSignFor (J' (c (y e))) i closes (v (y e)).toFun (ε k) := by
    obtain ⟨f, hf, hvf⟩ := hyu e
    rw [hy, ← hk, ← hvf]
    exact (hβ k (hsolved e.2 k hk)).2.2.comp hf
  have hbβ {x} (hx : (v x).IsIsomorphic u) (k) : b x k ∈ range β := by
    obtain ⟨π, hπ⟩ := hb x hx
    exact ⟨π.symm k, by rw [← hπ, π.apply_symm_apply]⟩
  have hZ {x} (hx : (v x).IsIsomorphic u ∧ ∃ k, c x = b x k) : ∃ e, y e = x := by
    obtain ⟨hx, l, hl⟩ := hx
    obtain ⟨k, hk⟩ := hbβ hx l
    obtain ⟨f, hf, hvf⟩ := hx.symm
    have hu : u.IsHolomorphic fun _ => J' (β k) := hk ▸ hl ▸
      (h.isFreeCurve x).2.isHolomorphic.comp hf hvf fun _ => (hJ _ (h.isFreeCurve x).1).comp_self
    exact ⟨⟨_, k, hu, rfl⟩, h.eq_of_isIsomorphic _ _ ((hy _).trans (hk.trans hl.symm))
      ((hyu _).trans hx.symm)⟩
  have hyβ (e : S) : c (y e) ∈ range β := by
    obtain ⟨k, -, hk⟩ := e.2
    exact ⟨k, hk.trans (hy e).symm⟩
  -- they are isolated while the labels are drawn to their values
  have hiso (e : S) : ∀ᶠ q in 𝓝 (c (y e), y e), (∃ k, b q.2 k = q.1) → ∀ s ∈ Icc (0 : ℝ) 1,
      c q.2 = q.1 + s • (c (y e) - q.1) → q.2 = y e := by
    obtain ⟨k, -, hk⟩ := e.2
    have h3 : ∀ᶠ p in 𝓝 (c (y e)), p ∈ range β → p = c (y e) := by
      filter_upwards [((finite_range β).subset (sdiff_subset (t := {c (y e)})))
        |>.isClosed.isOpen_compl.mem_nhds (by simp)] with p hp hpβ
      exact by_contra fun hne => hp ⟨hpβ, hne⟩
    filter_upwards [hfr (y e) (hyu e) (hyβ e), continuousAt_fst.eventually h3,
      continuousAt_snd.eventually (h.eventually_isIsomorphic (hsign e k hk))] with
      q hq hq1 hq2 hqb s hs hcs
    have h4 := hq2 (hq hqb s hs hcs)
    obtain ⟨l, hl⟩ := hqb
    exact h.eq_of_isIsomorphic _ _ (by rw [hcs, hq1 (hl ▸ hbβ (h4.trans (hyu e)) l)]; simp) h4
  have hyb (e : S) : ∃ k, c (y e) = b (y e) k := by
    obtain ⟨k, -, hk⟩ := e.2
    obtain ⟨π, hπ⟩ := hb _ (hyu e)
    exact ⟨π k, by rw [hπ, hk, hy]⟩
  let V := interior {x | x ∈ U ∧ IsManyContinuousAt b x ∧ ((∃ k, c x = b x k) → ∃ e, y e = x)}
  have hyV (e : S) : y e ∈ V := by
    refine mem_interior_iff_mem_nhds.2 (inter_mem ?_ (inter_mem (hb' _ (hyu e) (hyβ e)) ?_))
    · exact mem_nhdsSet_iff_forall.1 hU _ ⟨hyu e, hyb e⟩
    · have h3 : ContinuousAt (fun x => (c x, x)) (y e) :=
        (h.isOrientedAtlas.continuousAt (h.smoothAt _)).prodMk continuousAt_id
      filter_upwards [h3.eventually (hiso e)] with x hx ⟨k, hk⟩
      exact ⟨e, (hx ⟨k, hk.symm⟩ 0 (by simp) (by simp)).symm⟩
  refine ⟨V, fun x hx => (interior_subset hx).1, isOpen_interior, fun x hx => ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := hZ hx
    exact hyV e
  have h2 := h.isOrientedAtlas.hasManyNumber_sub_of_finite isOpen_interior h.smoothAt
    (fun x hx => (interior_subset hx).2.1) (y := y)
    (fun e e' he => Subtype.ext (by rw [← hy, he, hy])) hyV
    (fun x hx k hk => (interior_subset hx).2.2 ⟨k, hk⟩) fun e => ⟨?_, hiso e⟩
  · have h3 (e : S) : (∑ᶠ (k) (_ : b (y e) k = c (y e)), jacobianSign κ c (y e)) =
        ∑ k, if β k = e then (ε k : ℤ) else 0 := by
      obtain ⟨π, hπ⟩ := hb _ (hyu e)
      simp only [finsum_eq_if, finsum_eq_sum_of_fintype]
      rw [← Equiv.sum_comp π]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hπ, hy]
      split_ifs with hk
      · exact h.jacobianSign_eq _ _ (hsign e k hk)
      · rfl
    rw [Finset.sum_congr rfl fun e _ => h3 e, Finset.sum_comm] at h2
    convert h2 using 1
    simp only [finsum_eq_if, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨β k, k, hk, rfl⟩ (fun e _ he => if_neg fun hke =>
        he (Subtype.ext hke.symm)) (by simp), if_pos rfl]
    · exact (Finset.sum_eq_zero fun e _ => if_neg fun hke => hk (hsolved e.2 k hke)).symm
  · obtain ⟨k, -, hk⟩ := e.2
    rw [h.jacobianSign_eq _ _ (hsign e k hk)]
    exact (ε k).ne_zero

end IsCurveManifold

end BareCurves
