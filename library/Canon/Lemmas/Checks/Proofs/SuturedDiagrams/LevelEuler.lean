/-
The Euler characteristic of the surface of a balanced diagram.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Adapter
import Canon.Bridge.Proofs.Sutured.NotTaut.SideCount
import Canon.Lemmas.SingularCohomology.CompactRetractFinite
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram

/-!
# The Euler characteristic of the surface of a balanced diagram

The surface of a balanced diagram with `d` lower and `d` upper circles is the middle level of a
height whose saddles above it are `d` in number and of index two. So compression along the upper
circles turns it into `R₊`, and its Euler characteristic is that of `R₊` less `2 d`.

## Main results

* `Checks.SuturedDiagrams.hasFiniteEuler_level`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Sutured Sutured.EndFlow HandleCalculus AlgebraicTopology

noncomputable section

namespace Checks.SuturedDiagrams

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The middle level of a height from `R₋` to `R₊` without zeros at that level has homology of
finite type. -/
theorem exists_isHomologyFinite_level {P : Type} [TopologicalSpace P] [T2Space P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
    {v : M → EuclideanSpace ℝ (Fin 3)} {f : M → ℝ} (h : IsEndPair ι v f)
    (hm : ∀ q, f q = -1 ↔ q ∈ γ.rMinus) (hp : ∀ q, f q = 1 ↔ q ∈ γ.rPlus)
    (hne : ∀ y, pullField ι v y = 0 → f (ι y) ≠ 0) :
    ∃ N, IsHomologyFinite {q | f q = 0} N := by
  obtain ⟨Θ, φ, hF⟩ := h.exists_isPairFlow
  have hinc : Θ.Increases f := fun q => (em (v q = 0)).imp (hF.eq_self h) (hF.strictMono_height h)
  have hf : Continuous f := h.contMDiff_height.continuous
  choose! i hi using h.linear
  choose! j hj using h.neg.linear
  -- a band without zeros
  obtain ⟨ε, ⟨hε, hε1⟩, hεy⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (Ioo_mem_nhdsGT (one_pos (α := ℝ))) (h.finite_zero.eventually_all.2 fun y hy =>
      nhdsWithin_le_nhds (Iio_mem_nhds (_root_.abs_pos.2 (hne y hy)))))
  have hband : ∀ z, (∀ t, Θ t z = z) → f z ∉ Icc (-ε) ε := fun z hz hzf => by
    have hv : v z = 0 := by_contra fun hv => by
      have := hF.strictMono_height h hv (show (0 : ℝ) < 1 from one_pos)
      simp [hz] at this
    obtain ⟨y, rfl, hy⟩ := h.exists_of_eq_zero hv ((_root_.abs_le.2 hzf).trans_lt hε1).ne
    exact (hεy y hy).not_ge (_root_.abs_le.2 hzf)
  have hhalf : ∀ y, pullField ι v y = 0 → |f (ι y)| ≠ ε / 2 := fun y hy he => by
    linarith [show ε < |f (ι y)| from hεy y hy]
  -- the closed band of half the width
  obtain ⟨N₁, hN₁, -⟩ := h.hasFiniteEuler_height γ.isSide_rMinus hm i hi (c := ε / 2)
    ⟨by linarith, by linarith⟩ fun y hy he => hhalf y hy (by rw [he, abs_of_pos (half_pos hε)])
  obtain ⟨N₂, hN₂, -⟩ := h.neg.hasFiniteEuler_height γ.isSide_rPlus
    (fun q => by rw [neg_inj]; exact hp q) j hj (c := ε / 2) ⟨by linarith, by linarith⟩
    fun y hy he => hhalf y (by
      rwa [h.isInteriorModel.pullField_neg, neg_eq_zero] at hy)
      (by rw [← abs_neg, he, abs_of_pos (half_pos hε)])
  obtain ⟨N₃, hN₃, -⟩ := h.hasFiniteEuler_space γ.isSide_rMinus hm i hi
  have hI := IsHomologyFinite.inter_of_cover (eq_univ_of_forall fun q =>
      (le_or_gt (f q) 0).imp (fun hq => interior_maximal (fun q hq => le_of_lt hq)
        (isOpen_lt hf continuous_const) (show f q < ε / 2 by linarith [half_pos hε]))
        fun hq => interior_maximal (fun q hq => le_of_lt hq) (isOpen_lt hf.neg continuous_const)
          (show -f q < ε / 2 by linarith [half_pos hε]))
    (hN₃.mono ((le_max_right N₂ N₃).trans (le_max_right N₁ _)))
    (hN₁.mono (le_max_left N₁ (max N₂ N₃)))
    (hN₂.mono ((le_max_left N₂ N₃).trans (le_max_right N₁ _)))
  -- retracts onto the level
  obtain ⟨-, H, -, h1, hfix⟩ := hinc.deformsTo_level hf (c := 0) ⟨neg_lt_zero.2 hε, hε⟩ hband
  have hsub : {q | f q ≤ ε / 2} ∩ {q | -f q ≤ ε / 2} ⊆ {q | f q ∈ Ioo (-ε) ε} := fun q hq =>
    ⟨by linarith [show -f q ≤ ε / 2 from hq.2], by linarith [show f q ≤ ε / 2 from hq.1]⟩
  refine ⟨_, hI.of_retract ⟨inclusion fun q (hq : f q = 0) =>
      ⟨show f q ≤ ε / 2 by linarith, show -f q ≤ ε / 2 by linarith⟩, continuous_inclusion _⟩
    ⟨fun q => ⟨H (inclusion hsub q, 1), h1 _⟩, by fun_prop⟩
    (ContinuousMap.ext fun q => Subtype.ext ?_)⟩
  have hq : f (q : M) ∈ Ioo (-ε) ε := by
    rw [show f (q : M) = 0 from q.2]
    exact ⟨neg_lt_zero.2 hε, hε⟩
  exact (congrArg Subtype.val (hfix ⟨q, hq⟩ q.2 1) :)

/-- **The surface of a balanced diagram.** Its homology is of finite type, and its Euler
characteristic is that of `R₊` less twice the number of upper circles. -/
theorem hasFiniteEuler_level (D : BalancedDiagram γ) :
    HasFiniteEuler {q | D.height q = 0} (eulerCharacteristic γ.rPlus - 2 * D.size) := by
  classical
  obtain ⟨hw, hf, ⟨-, hib, hab⟩, hzero, hlz, huz, ⟨hI, hm, hp, -⟩, hinc, hbv⟩ := D.isGradientLike
  have hint : ∀ q ∈ (𝓡∂ 3).interior M, D.height q ∈ Ioo (-1 : ℝ) 1 := fun q hq => abs_lt.1
    (D.isGradientLike.abs_lt_one_of_interior
      (fun _ h0 => D.isGradientLike.abs_lt_one_of_zero h0) hq)
  have hfin : {q | D.field q = 0}.Finite :=
    ((finite_range D.lowerZero).union (finite_range D.upperZero)).subset fun q hq => (hzero q).1 hq
  obtain ⟨P, _, _, _, _, ι, hι⟩ := EndFlow.exists_interiorModel M
  obtain ⟨ρ, -, -, hρ, hρ1, hpair, hmiff, hpiff⟩ :=
    γ.exists_isEndPair_slowed D.tori_eq_empty hι hf hw hm hp hI hint hbv hfin (fun q hq => by
      rcases (hzero q).1 hq with ⟨i, rfl⟩ | ⟨j, rfl⟩
      exacts [⟨1, by norm_num, (hlz i).1⟩, ⟨2, by norm_num, (huz j).1⟩]) hinc
  set V : M → EuclideanSpace ℝ (Fin 3) := fun q =>
    ρ (D.height q) • (show EuclideanSpace ℝ (Fin 3) from D.field q)
  have hV : ∀ y, pullField ι V y = 0 ↔ ι y ∈ range D.lowerZero ∪ range D.upperZero := fun y => by
    rw [hι.pullField_eq_zero_iff, ← hzero]
    exact smul_eq_zero_iff_right ((hρ _).2 (hpair.abs_lt y)).ne'
  have hVD : ∀ q, D.field q = 0 → ∀ᶠ r in 𝓝 q, V r = D.field r := fun q hq =>
    (hρ1 q hq).mono fun r hr => by simp only [V, hr]; exact one_smul ℝ _
  have hne : ∀ y, pullField ι V y = 0 → D.height (ι y) ≠ 0 := fun y hy => by
    rcases (hV y).1 hy with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact hi ▸ (hlz i).2.ne
    · exact hj ▸ (huz j).2.ne'
  choose b hb using fun j => hι.range_eq.ge (huz j).1.1
  let ind : P → ℕ := fun y => if ι y ∈ range D.lowerZero then 1 else 2
  have hχ := hpair.eulerCharacteristic_level hmiff hpiff ind (fun y hy => by
    have h0 := (hzero _).2 ((hV y).1 hy)
    by_cases hy1 : ι y ∈ range D.lowerZero
    · simp only [ind, hy1, if_true]
      obtain ⟨i, hi⟩ := hy1
      exact (hi ▸ (hlz i).1 : HasStandardZero D.field (ι y) 1).isLinearZero_pullField hι
        (by norm_num) (hVD _ h0)
    · simp only [ind, hy1, if_false]
      obtain ⟨j, hj⟩ := ((hV y).1 hy).resolve_left hy1
      exact (hj ▸ (huz j).1 : HasStandardZero D.field (ι y) 2).isLinearZero_pullField hι
        (by norm_num) (hVD _ h0)) hne
  have hZ : hpair.finite_zero.toFinset.filter (fun y => 0 < D.height (ι y)) =
      Finset.univ.image b := by
    ext y
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨hy, h0⟩ => ?_, ?_⟩
    · rcases (hV y).1 hy with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact absurd (hi ▸ (hlz i).2) h0.not_gt
      · exact ⟨j, hι.isOpenEmbedding.injective ((hb j).trans hj)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(hV _).2 (.inr ⟨j, (hb j).symm⟩), hb j ▸ (huz j).2⟩
  have hind : ∀ j, ind (b j) = 2 := fun j =>
    if_neg fun hj => disjoint_left.1 hab hj ⟨j, (hb j).symm⟩
  rw [hZ, Finset.sum_image fun i _ j _ he => hib (by rw [← hb, he, hb])] at hχ
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_level hpair hmiff hpiff hne
  refine ⟨N, hN, ?_⟩
  simp [hind] at hχ
  linarith

end Checks.SuturedDiagrams

end
