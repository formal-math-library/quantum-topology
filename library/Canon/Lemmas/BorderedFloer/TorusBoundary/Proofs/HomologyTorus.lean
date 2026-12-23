/-
The punctured boundary torus as the first real homology modulo the integral classes, without zero.
-/
import Canon.BorderedFloer.TorusBoundary
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Models.FirstHomology

/-!
# The punctured torus as a quotient of homology

A torus `X` is the quotient `H₁(X; ℝ) / H₁(X; ℤ)`, by a homeomorphism that carries `0` to a given
point and induces the identity on homology: the closed curve that runs from `0` straight to an
integral class `v` has the class `v`.  So the complement of a point in the boundary torus of a
three-manifold is this quotient without `0`.

## Main results

* `BorderedFloer.exists_homeomorph_homology`: a torus as a quotient of its homology.
* `BorderedFloer.exists_homeomorph_image_eq_puncturedTorus`: the punctured torus.
-/

open Set Topology FirstHomology
open scoped Manifold ContDiff Real

namespace BorderedFloer

section Torus

variable {X : Type} [TopologicalSpace X]

/-- The curve of slope `(m, n)` in a torus has `m` times the class of the first and `n` times the
class of the second circle. -/
theorem clsMap_powMap_prodMk (T : Torus ≃ₜ X) (m n : ℤ) :
    clsMap ℝ ((T : C(Torus, X)).comp ((powMap m).prodMk (powMap n))) =
      (m : ℝ) • clsMap ℝ ((T : C(Torus, X)).comp in1) +
        (n : ℝ) • clsMap ℝ ((T : C(Torus, X)).comp in2) := by
  have h (k : ℤ) : circleEquiv ℝ (clsMap ℝ (powMap k)) = k := by
    rw [clsMap, H1map_powMap, map_zsmul, circleEquiv_circPath, zsmul_one]
  simp only [← H1map_clsMap ℝ (T : C(Torus, X)), ← map_smul, ← map_add]
  congr 1
  rw [← deg_decomp ℝ (clsMap ℝ ((powMap m).prodMk (powMap n))), deg1_apply, deg2_apply,
    H1map_clsMap, H1map_clsMap, ← H1map_in1_circPath, ← H1map_in2_circPath]
  rw [show pr1.comp ((powMap m).prodMk (powMap n)) = powMap m from rfl,
    show pr2.comp ((powMap m).prodMk (powMap n)) = powMap n from rfl, h, h]
  rfl

/-- The classes of closed curves in a torus are the integral combinations of the classes of its two
circles. -/
theorem exists_clsMap_eq (T : Torus ≃ₜ X) (γ : C(Circle, X)) : ∃ m n : ℤ, clsMap ℝ γ =
    (m : ℝ) • clsMap ℝ ((T : C(Torus, X)).comp in1) +
      (n : ℝ) • clsMap ℝ ((T : C(Torus, X)).comp in2) := by
  have h (c : C(Circle, Circle)) : ∃ k : ℤ, circleEquiv ℝ (clsMap ℝ c) = k :=
    ⟨_, by rw [circleEquiv_apply, clsMap_eq, circleDeg_cls]⟩
  obtain ⟨m, hm⟩ := h (pr1.comp ((T.symm : C(X, Torus)).comp γ))
  obtain ⟨n, hn⟩ := h (pr2.comp ((T.symm : C(X, Torus)).comp γ))
  refine ⟨m, n, ?_⟩
  have e : γ = (T : C(Torus, X)).comp ((T.symm : C(X, Torus)).comp γ) := by
    ext1 z
    simp
  conv_lhs => rw [e]
  simp only [← H1map_clsMap ℝ (T : C(Torus, X)), ← map_smul, ← map_add]
  congr 1
  rw [← deg_decomp ℝ (clsMap ℝ ((T.symm : C(X, Torus)).comp γ)), deg1_apply, deg2_apply,
    H1map_clsMap, H1map_clsMap, hm, hn, ← H1map_in1_circPath, ← H1map_in2_circPath]
  rfl

/-- The integral classes of a torus are those of closed curves, of all slopes. -/
theorem mem_closure_range_clsMap_iff (T : Torus ≃ₜ X) {v : H1 ℝ X} :
    v ∈ AddSubgroup.closure (range (clsMap ℝ (X := X))) ↔ ∃ m n : ℤ, v =
      (m : ℝ) • clsMap ℝ ((T : C(Torus, X)).comp in1) +
        (n : ℝ) • clsMap ℝ ((T : C(Torus, X)).comp in2) := by
  refine ⟨fun hv => ?_, ?_⟩
  · induction hv using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨γ, rfl⟩ := hv
      exact exists_clsMap_eq T γ
    | zero => exact ⟨0, 0, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨m, n, rfl⟩ := hv
      obtain ⟨m', n', rfl⟩ := hw
      refine ⟨m + m', n + n', ?_⟩
      push_cast
      module
    | neg v _ hv =>
      obtain ⟨m, n, rfl⟩ := hv
      refine ⟨-m, -n, ?_⟩
      push_cast
      module
  · rintro ⟨m, n, rfl⟩
    exact AddSubgroup.subset_closure ⟨_, clsMap_powMap_prodMk T m n⟩

/-- The classes of the two circles of a torus are a basis of its first real homology. -/
theorem exists_linearEquiv_homology (T : Torus ≃ₜ X) : ∃ l : (ℝ × ℝ) ≃ₗ[ℝ] H1 ℝ X, ∀ x y : ℝ,
    l (x, y) = x • clsMap ℝ ((T : C(Torus, X)).comp in1) +
      y • clsMap ℝ ((T : C(Torus, X)).comp in2) := by
  let f : ℝ × ℝ →ₗ[ℝ] H1 ℝ Torus := (LinearMap.toSpanSingleton ℝ _ (cls ℝ muLoop)).coprod
    (LinearMap.toSpanSingleton ℝ _ (cls ℝ lamLoop))
  have h1 : f.comp ((deg1 ℝ).prod (deg2 ℝ)) = LinearMap.id := LinearMap.ext (deg_decomp ℝ)
  have h2 : ((deg1 ℝ).prod (deg2 ℝ)).comp f = LinearMap.id :=
    LinearMap.ext fun p => Prod.ext (by simp [f]) (by simp [f])
  let e : (ℝ × ℝ) ≃ₗ[ℝ] H1 ℝ Torus := LinearEquiv.ofLinearMap f _ h1 h2
  refine ⟨e.trans (H1equiv ℝ T), fun x y => ?_⟩
  simp only [← H1map_clsMap ℝ (T : C(Torus, X)), ← map_smul, ← map_add]
  simp only [clsMap, H1map_in1_circPath, H1map_in2_circPath]
  rfl

/-- **A torus is the quotient of its first real homology by the integral classes**, by a
homeomorphism that carries `0` to a given point `z` and induces the identity on homology: the closed
curve that runs straight from `0` to an integral class `v` has the class `v`. -/
theorem exists_homeomorph_homology [TopologicalSpace (H1 ℝ X)] [IsModuleTopology ℝ (H1 ℝ X)]
    (T : Torus ≃ₜ X) (z : X) :
    ∃ F : H1 ℝ X ⧸ AddSubgroup.closure (range fun γ : C(Circle, X) => clsMap ℝ γ) ≃ₜ X, F 0 = z ∧
      ∀ v ∈ AddSubgroup.closure (range fun γ : C(Circle, X) => clsMap ℝ γ),
        ∃ γ : C(Circle, X), clsMap ℝ γ = v ∧
          ∀ t : ℝ, γ (Circle.exp (2 * π * t)) = F (QuotientAddGroup.mk (t • v)) := by
  have := IsModuleTopology.topologicalAddGroup ℝ (H1 ℝ X)
  -- the torus with the two circles through the point `z`
  let T' : Torus ≃ₜ X := (Homeomorph.mulRight (T.symm z)).trans T
  obtain ⟨l, hl⟩ := exists_linearEquiv_homology T'
  have hL (v : H1 ℝ X) : v ∈ AddSubgroup.closure (range (clsMap ℝ (X := X))) ↔
      ∃ m n : ℤ, v = l (m, n) := by
    simp only [hl, mem_closure_range_clsMap_iff T']
  -- the plane covers both spaces, with the same fibres
  have hexp : IsOpenQuotientMap fun t : ℝ => Circle.exp (2 * π * t) :=
    IsOpenQuotientMap.comp ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isOpenMap⟩
      (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isOpenQuotientMap
  have he (s t : ℝ) : Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ ∃ i : ℤ, s = t + i := by
    rw [Circle.exp_eq_exp]
    refine exists_congr fun i => ?_
    rw [show 2 * π * t + i * (2 * π) = 2 * π * (t + i) by ring]
    exact mul_right_inj' (by positivity)
  have h1 : IsOpenQuotientMap (QuotientAddGroup.mk ∘ l :
      ℝ × ℝ → H1 ℝ X ⧸ AddSubgroup.closure (range (clsMap ℝ (X := X)))) :=
    QuotientAddGroup.isOpenQuotientMap_mk.comp
      (IsModuleTopology.isOpenQuotientMap_of_surjective (φ := l.toLinearMap) l.surjective)
  have h2 := T'.isOpenQuotientMap.comp (hexp.prodMap hexp)
  let F := h1.isQuotientMap.homeomorphOfKerEq h2.isQuotientMap fun p q => by
    rw [Function.comp_apply, Function.comp_apply, QuotientAddGroup.eq_iff_sub_mem, ← map_sub, hL]
    simp only [l.injective.eq_iff, Function.comp_apply, T'.injective.eq_iff, Prod.map, he,
      Prod.ext_iff, Prod.fst_add, Prod.snd_add, exists_and_left, exists_and_right,
      sub_eq_iff_eq_add']
  have hF (x y : ℝ) : F (QuotientAddGroup.mk (l (x, y))) =
      T' (Circle.exp (2 * π * x), Circle.exp (2 * π * y)) :=
    h1.isQuotientMap.homeomorphOfKerEq_apply h2.isQuotientMap _ (x, y)
  refine ⟨F, ?_, fun v hv => ?_⟩
  · have h := hF 0 0
    rw [Prod.mk_zero_zero, map_zero, mul_zero, Circle.exp_zero] at h
    simpa [T', Prod.mk_one_one] using h
  · obtain ⟨m, n, rfl⟩ := (hL v).1 hv
    refine ⟨_, (clsMap_powMap_prodMk T' m n).trans (hl m n).symm, fun t => ?_⟩
    rw [← map_smul, Prod.smul_mk, hF, smul_eq_mul, smul_eq_mul]
    have h (k : ℤ) : powMap k (Circle.exp (2 * π * t)) = Circle.exp (2 * π * (t * k)) := by
      rw [← mul_assoc, mul_comm _ (k : ℝ), ← zsmul_eq_mul]
      exact (congrArg Additive.toMul (map_zsmul Circle.expHom k (2 * π * t))).symm
    rw [← h, ← h]
    rfl

end Torus

/-- **The punctured torus of the source**: the complement of a point `z` in the boundary torus of a
three-manifold `M` is the torus `H₁(∂M; ℝ) / H₁(∂M; ℤ)` without `0`, identified with `∂M` so that
the closed curve that runs straight from `0` to an integral class has this class. -/
theorem exists_homeomorph_image_eq_puncturedTorus {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (T : Torus ≃ₜ (𝓡∂ 3).boundary M) {z : M}
    (hz : z ∈ (𝓡∂ 3).boundary M) [TopologicalSpace (H1 ℝ ((𝓡∂ 3).boundary M))]
    [IsModuleTopology ℝ (H1 ℝ ((𝓡∂ 3).boundary M))] :
    ∃ F : H1 ℝ ((𝓡∂ 3).boundary M) ⧸
        AddSubgroup.closure (range fun γ : C(Circle, (𝓡∂ 3).boundary M) => clsMap ℝ γ) ≃ₜ
          (𝓡∂ 3).boundary M,
      (fun p => (F p : M)) '' {0}ᶜ = puncturedTorus z ∧
      ∀ v ∈ AddSubgroup.closure (range fun γ : C(Circle, (𝓡∂ 3).boundary M) => clsMap ℝ γ),
        ∃ γ : C(Circle, (𝓡∂ 3).boundary M), clsMap ℝ γ = v ∧
          ∀ t : ℝ, γ (Circle.exp (2 * π * t)) = F (QuotientAddGroup.mk (t • v)) := by
  obtain ⟨F, h0, hF⟩ := exists_homeomorph_homology T ⟨z, hz⟩
  refine ⟨F, ?_, hF⟩
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(F p).2, fun h => hp (F.injective (h0.trans (Subtype.ext h.symm)).symm)⟩
  · rintro ⟨hy, hne⟩
    refine ⟨F.symm ⟨y, hy⟩, fun h => hne ?_, by simp⟩
    rw [mem_singleton_iff, F.symm_apply_eq, h0] at h
    exact congrArg Subtype.val h

end BorderedFloer
