/-
Lemmas only: solutions on charts are transverse, if the coefficients cut them out so.
-/
import Canon.Lemmas.BareCurves.Exact.CarriedLabels
import Canon.Lemmas.BareCurves.Exact.FreeCurves
import Canon.Lemmas.BareCurves.Exact.SheetFunctions
import Canon.Lemmas.BareCurves.StructureNorm

/-!
# Transverse solutions

The solutions of a simple family near a given one lie in a chart, and they are those of its curves
whose coefficients are given by functions of maps.  If these equations are transverse, so is the
solution: on a curve without defects, labels with finitely many values are functions of the target.

## Main result

* `BareCurves.isTransverseWith_of_solutionChart`
-/

open AlgebraicTopology Filter Function Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {i : M → X}

/-- Curves without defects have no double points off the threefold. -/
theorem eq_of_defects_eq_empty {u : BareMap (range i)}
    (hu : ∀ k < 6, defects (E := E) i u.toFun k = ∅) {p q : u.carrier} (hp : u.toFun p ∉ range i)
    (h : u.toFun q = u.toFun p) : q = p := by
  have h1 {p} (hp : u.toFun p ∉ range i) : p ∈ (𝓡∂ 2).interior u.carrier :=
    (𝓡∂ 2).compl_boundary.le fun h => hp (u.mapsTo_boundary h)
  by_contra hne
  exact (hu 4 (by lia)).le ⟨q, h1 (h ▸ hp), p, h1 hp, rfl, h, fun h => absurd h hne⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The sum of the identity and a **convex combination** of small maps is invertible. -/
theorem isUnit_one_add_sum_smul [FiniteDimensional ℝ E] {σ : SymplecticForm 𝓘(ℝ, E) X}
    {J : EndoField E X} (hσ : σ.IsTamed J) {x : X} {r : ℕ} {c : Fin r → ℝ} (hc : ∀ l, 0 ≤ c l)
    (hc' : ∑ l, c l ≤ 1) {A : Fin r → E →L[ℝ] E} (hA : ∀ l, IsWithin σ J (1 / 2) x (A l) 0) :
    IsUnit (1 + ∑ l, c l • A l) := by
  refine isUnit_one_add_of_le (p := structureNorm hσ x)
    (fun v => eq_zero_of_structureNorm_eq_zero hσ) one_half_lt_one fun v => ?_
  have h1 (l) : structureNorm hσ x (A l v) ≤ 1 / 2 * structureNorm hσ x v := by
    have h := (isWithin_iff_structureNorm hσ (by norm_num)).1 (hA l) v
    exact (congrArg (structureNorm hσ x) (sub_zero (A l v))).ge.trans h
  calc structureNorm hσ x ((∑ l, c l • A l) v)
    _ = structureNorm hσ x (∑ l, c l • A l v) := by simp
    _ ≤ ∑ l, structureNorm hσ x (c l • A l v) :=
        Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _
    _ ≤ ∑ l, c l * (1 / 2 * structureNorm hσ x v) := Finset.sum_le_sum fun l _ => by
        rw [map_smul_eq_mul, Real.norm_of_nonneg (hc l)]
        exact mul_le_mul_of_nonneg_left (h1 l) (hc l)
    _ ≤ 1 / 2 * structureNorm hσ x v := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (by positivity) hc'

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {N : ℕ}

section Charts

variable {n k : ℕ} {R : Fin N → EndoField E X} {a : Labels σ J (range i) n (Fin N → ℝ)}
  (α : SolutionChart i R J₀ a k) {z : Fin α.d → ℝ} (hz : z ∈ ball 0 α.r)

include hz

/-- **The chart at one of its curves**, if templates `R'` of the target replace the labels. -/
theorem SolutionChart.exists_isChart [FiniteDimensional ℝ E] [T2Space X] {t : T}
    {v : BareMap (range i)} {l : Fin n} (hv : α.IsCurve z t v l) (hJ₀ : IsSmoothFamily J₀ t)
    (hα : ∀ j ∉ range α.β, α.coeff z j = 0) {R' : Fin α.m → EndoField E X}
    (hR' : IsTemplate (range i) R')
    (hRR' : ∀ p, ∀ᶠ x in 𝓝 (v.toFun p), ∀ j, R' j x = a.label t v l p (α.β j) • R (α.β j) x)
    (hu : ∀ x, IsUnit (1 + ∑ j, α.coeff z (α.β j) • structureAt (R' j) x : E →L[ℝ] E)) :
    ∃ (r' : ℝ) (θ' : ∀ z', v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (α.v (z + z')).carrier)
      (g : (α.v z).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier),
      BorderedRiemannSurface.IsBiholomorphism g ∧ v.toFun ∘ g = (α.v z).toFun ∧
        (∀ z' p, θ' z' (g (α.θ z p)) = α.θ (z + z') p) ∧
        IsChart i v (fun e _ => movedField R' (J₀ (t + e.1)) (α.coeff z ∘ α.β + e.2)) r'
          (fun z' => α.y (z + z') - α.y z) (fun z' => α.v (z + z')) θ' := by
  obtain ⟨rfl, g, hg, hgv, ha⟩ := hv
  have h1 : IsSmoothFamily (fun e : T × (Fin α.m → ℝ) => movedField R' (J₀ e.1) e.2)
      (α.t + (α.y z).1, α.coeff z ∘ α.β) := hR'.isSmoothFamily_movedField hJ₀ hu
  have h2 : IsSmoothFamily (fun e : T × (Fin α.m → ℝ) =>
      movedField R' (J₀ (α.t + (α.y z).1 + e.1)) (α.coeff z ∘ α.β + e.2)) 0 := by
    let f (e : T × (Fin α.m → ℝ)) : T × (Fin α.m → ℝ) :=
      (α.t + (α.y z).1 + e.1, α.coeff z ∘ α.β + e.2)
    have h3 : f 0 = (α.t + (α.y z).1, α.coeff z ∘ α.β) := Prod.ext (add_zero _) (add_zero _)
    have h4 : ContDiff ℝ ∞ f := by fun_prop
    rw [← h3] at h1
    exact h1.comp (g := f) univ_mem h4.contDiffOn
  obtain ⟨Q, hQ, hQJ, hQs⟩ := h2
  -- the structures near the curve
  have hJ (p) : ∀ᶠ e in 𝓝 ((0 : T × (Fin α.m → ℝ)), p, (α.v z).toFun (α.θ z p)),
      movedField R' (J₀ (α.t + (α.y z).1 + e.1.1)) (α.coeff z ∘ α.β + e.1.2) e.2.2 =
        movedSheets R J₀ α.t α.e (extendBy α.β) (a.label α.t α.u α.l) (α.y z + e.1) e.2.1
          e.2.2 := by
    let x₀ := v.toFun (g (α.θ z p))
    have hx₀ : (α.v z).toFun (α.θ z p) = x₀ := (congrFun hgv _).symm
    have h4 : Continuous fun e : (T × (Fin α.m → ℝ)) × α.u.carrier × X => (α.y z + e.1, e.2) := by
      fun_prop
    have h5 := h4.tendsto (0, p, x₀)
    rw [add_zero] at h5
    have h6 := (α.isChart.isSheetFamily z hz).2 p
    rw [comp_apply, hx₀] at h6
    have h7 : Continuous fun e : (T × (Fin α.m → ℝ)) × α.u.carrier × X => e.2.2 := by fun_prop
    rw [hx₀]
    filter_upwards [h5.eventually h6, (h7.tendsto (0, p, x₀)).eventually
      ((eventually_mem_closure_or R x₀).and (hRR' _))] with e he ⟨h8, h9⟩
    refine Eq.trans ?_ he.symm
    rw [movedSheets, Prod.fst_add, ← add_assoc, Prod.snd_add, map_add, ← add_assoc]
    refine congrArg (conjugateStructure _) (Fintype.sum_of_injective α.β α.β.injective _ _
      (fun j hj => ?_) fun j => ?_)
    · have h10 : extendBy α.β e.1.2 j = 0 := extend_apply' _ _ _ hj
      have h11 : (α.e + extendBy α.β (α.y z).2 + extendBy α.β e.1.2) j = 0 := by
        rw [Pi.add_apply, h10, add_zero]
        exact hα j hj
      rw [Pi.mul_apply, h11, zero_mul, zero_smul]
    · have h10 : extendBy α.β e.1.2 (α.β j) = e.1.2 j := α.β.injective.extend_apply _ _ _
      have h11 : structureAt (R' j) e.2.2 = a.label _ v l (g (α.θ z p)) (α.β j) •
        structureAt (R (α.β j)) e.2.2 := h9 j
      rw [h11, Pi.mul_apply, Pi.add_apply _ (extendBy α.β e.1.2), h10, smul_smul]
      obtain h12 | h12 := h8 (α.β j)
      · rw [ha _ ⟨j, rfl⟩ p h12]
        rfl
      · have h13 : structureAt (R (α.β j)) e.2.2 = 0 := h12
        rw [h13, smul_zero, smul_zero]
  obtain ⟨r', θ', h, hθ'⟩ := α.isChart.exists_translate hz hg hgv
    (J₂ := fun e _ => movedField R' (J₀ (α.t + (α.y z).1 + e.1)) (α.coeff z ∘ α.β + e.2))
      ((eventually_mem_nhds_iff.2 hQ).mono fun e he _ => ⟨Q, he, hQJ, hQs⟩) hJ
  exact ⟨r', θ', g, hg, hgv, hθ', h⟩

variable {v : BareMap (range i)}
  {θ' : ∀ z', v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (α.v (z + z')).carrier}
  {g : (α.v z).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier}
  (hθ' : ∀ z' p, θ' z' (g (α.θ z p)) = α.θ (z + z') p)

include hθ'

/-- The velocities of the chart at one of its curves. -/
private theorem familyVelocity_translate (b : Fin α.d → ℝ) (p : α.u.carrier) :
    familyVelocity E (fun z' q => (α.v (z + z')).toFun (θ' z' q)) 0 b (g (α.θ z p)) =
      familyVelocity E (fun z p => (α.v z).toFun (α.θ z p)) z b p := by
  obtain ⟨L, hL⟩ : ∃ L : (Fin α.d → ℝ) →L[ℝ] E, HasMFDerivAt 𝓘(ℝ, Fin α.d → ℝ) 𝓘(ℝ, E)
      (fun z => (α.v z).toFun (α.θ z p)) z L :=
    ⟨_, (((α.isChart.contMDiffOn.contMDiffAt (x := (z, p)) (prod_mem_nhds (isOpen_ball.mem_nhds hz)
      univ_mem)).comp z (f := fun z => (z, p))
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have h1 : HasFDerivAt (fun z' => z + z') (.id ℝ _) 0 := (hasFDerivAt_id 0).const_add z
  have h2 : (fun z' => (α.v (z + z')).toFun (θ' z' (g (α.θ z p)))) =
      (fun z => (α.v z).toFun (α.θ z p)) ∘ fun z' => z + z' :=
    funext fun z' => congrArg (α.v (z + z')).toFun (hθ' z' p)
  have hL' := hL
  rw [← add_zero z] at hL'
  have h3 := hL'.comp 0 h1.hasMFDerivAt
  rw [← h2] at h3
  exact (congrArg (fun L : (Fin α.d → ℝ) →L[ℝ] E => L b) h3.mfderiv).trans
    (congrArg (fun L : (Fin α.d → ℝ) →L[ℝ] E => L b) hL.mfderiv).symm

/-- The curves near one of the curves of a chart move in all directions at some point. -/
theorem SolutionChart.exists_familyVelocity (hv : v.toFun ∘ g = (α.v z).toFun)
    (hne : Nonempty v.carrier) : ∃ p ∈ (𝓡∂ 2).interior v.carrier, ∀ x : E, ∃ b,
      x - familyVelocity E (fun z' q => (α.v (z + z')).toFun (θ' z' q)) 0 b p ∈
        range (curveDeriv (E := E) v.toFun p) := by
  obtain ⟨p, hp, h1⟩ := α.exists_hasVelocities (hne.map fun q => (α.θ z).symm (g.symm q))
  refine ⟨g (α.θ z p), (BorderedRiemannSurface.apply_mem_interior_iff g _).2
    ((BorderedRiemannSurface.apply_mem_interior_iff (α.θ z) p).2 hp), fun x => ?_⟩
  have h2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ fun p => (α.v z).toFun (α.θ z p) := fun q =>
    (α.isChart.contMDiffOn.contMDiffAt (x := (z, q)) (prod_mem_nhds (isOpen_ball.mem_nhds hz)
      univ_mem)).comp q (contMDiffAt_const.prodMk contMDiffAt_id)
  obtain ⟨ξ, hξ, rfl, hξb⟩ := exists_isSmoothAlong_eq α.isMapFamily.isSmoothEmbedding h2
    (α.isMapFamily.mapsTo z hz) (p₀ := p) (e := x) fun h =>
      absurd hp ((𝓡∂ 2).compl_interior.ge h)
  obtain ⟨b, η, -, -, h3⟩ := h1 z hz ξ (fun _ => 0) hξ fun q hq => ⟨rfl, hξb q hq⟩
  refine ⟨b, ?_⟩
  rw [familyVelocity_translate α hz hθ', ← (h3 p rfl).1, add_sub_cancel_left,
    ← range_curveDeriv_comp (e := g) (u := v.toFun), hv, ← range_curveDeriv_comp (e := α.θ z)]
  exact ⟨_, rfl⟩

end Charts

variable [FiniteDimensional ℝ E] [T2Space X] [IsManifold (𝓡 3) ∞ M] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V} {W : Fin N → Set X}

/-- **Labels with finitely many values** do not change over compact sets, also if only their
products with functions `κ` of maps are near. -/
theorem IsTamedFamily.eventually_exists_diffeomorph_mul (h : IsTamedFamily w σ J J₀ i) {n : ℕ}
    {D a : Labels σ J (range i) n (Fin N → ℝ)} {κ : T → BareMap (range i) → Fin N → ℝ}
    (hκ : IsMapContinuous σ J (range i) κ)
    (hD : ∀ t u k p, D.label t u k p = κ t u * a.label t u k p) (hW : ∀ j, IsOpen (W j))
    {C : Fin N → Set X} (hC : ∀ j, IsCompact (C j) ∧ C j ⊆ W j) {t : T} {u : BareMap (range i)}
    (ha : ∀ j, κ t u j ≠ 0 → a.IsDiscreteAt W t u j) (k : Fin n) (P : Finset u.carrier)
    {𝓑 : Set (Σ v : BareMap (range i), u.carrier → v.carrier)} (h𝓑 : 𝓑 ∈ u.exactApproach P) :
    ∀ᶠ x in D.near t u k P, eulerCharacteristic u.carrier ≤ eulerCharacteristic x.1.2.1.carrier →
      ∃ θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ x.1.2.1.carrier,
        (⟨x.1.2.1, θ⟩ : Σ v : BareMap (range i), u.carrier → v.carrier) ∈ 𝓑 ∧
          ∀ j, κ t u j ≠ 0 → ∀ p, x.1.2.1.toFun (θ p) ∈ C j →
            a.label x.1.1 x.1.2.1 x.2 (θ p) j = a.label t u k p j := by
  let B : Set (Fin N) := {j | κ t u j ≠ 0}
  choose! F hF hFa using fun j hj => id (ha j hj)
  have hB := B.toFinite
  have h1 : ∀ᶠ q in nearLevel σ J t u, ∀ j ∈ B, ∀ k p, q.2.toFun p ∈ W j →
      a.label q.1 q.2 k p j ∈ F j := (eventually_all_finite hB).2 hFa
  have h2 : ∀ᶠ q in nearLevel σ J t u, ∀ j ∈ B, ∀ k p, q.2.toFun p ∈ W j →
      ∀ᶠ p' in 𝓝 p, D.label q.1 q.2 k p' j = D.label q.1 q.2 k p j := by
    refine (eventually_all_finite hB).2 fun j hj => ((ha j hj).eventually_forall_eq (hW j)).mono
      fun q hq k p hp => (hq k p hp).mono fun p' h => ?_
    rw [hD, hD, Pi.mul_apply, Pi.mul_apply, h]
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝 (κ t u), ∀ j ∈ B, ∀ x ∈ F j, ∀ y ∈ F j,
      |s j * x - κ t u j * y| ≤ ε → x = y := by
    refine (Eventually.curry (p := fun q : ℝ × (Fin N → ℝ) => ∀ j ∈ B, ∀ x ∈ F j, ∀ y ∈ F j,
      |q.2 j * x - κ t u j * y| ≤ q.1 → x = y) ?_).filter_mono nhdsWithin_le_nhds
    rw [← nhds_prod_eq]
    refine (eventually_all_finite hB).2 fun j hj => (eventually_all_finite (hF j hj)).2 fun x _ =>
      (eventually_all_finite (hF j hj)).2 fun y _ => ?_
    by_cases hxy : x = y
    · exact .of_forall fun _ _ => hxy
    · have h : IsOpen {q : ℝ × (Fin N → ℝ) | q.1 < |q.2 j * x - κ t u j * y|} :=
        isOpen_lt (by fun_prop) (by fun_prop)
      have hj' : κ t u j ≠ 0 := hj
      filter_upwards [h.mem_nhds (by simp [← mul_sub, sub_ne_zero.2 hxy, hj'])] with q h h'
        using absurd h' (not_le.2 h)
  obtain ⟨ε, h3, hε⟩ := (h3.and self_mem_nhdsWithin).exists
  have hfst : Tendsto Prod.fst (D.near t u k P) (𝓝 t ×ˢ nearly (σ t) (J t) u P) :=
    tendsto_fst.mono_left inf_le_left
  filter_upwards [h.eventually_exists_diffeomorph hW hC h2 k P h𝓑 hε,
    hfst.eventually (eventually_of_nearLevel h1 P),
    hfst.eventually ((hκ t u P).eventually h3)] with x hx hx1 hx3 hχ
  obtain ⟨θ, hθ, hx⟩ := hx hχ
  refine ⟨θ, hθ, fun j hj p hp => ?_⟩
  obtain ⟨h4, h5⟩ := hx j hj p hp
  rw [hD, hD] at h5
  exact hx3 j hj _ (hx1 hχ j hj _ _ ((hC j).2 hp)) _ (self_of_nearLevel h1 j hj k p h4) h5

/-- **Solutions on charts are transverse** if the coefficients cut them out transversely. -/
theorem isTransverseWith_of_solutionChart [SecondCountableTopology X]
    (h : IsTamedFamily w σ J J₀ i) {Λ : Family σ J J₀ (range i)} {O : Set X}
    {R : Fin N → EndoField E X} (hR : IsWindowed (range i) O R W) (hO : Disjoint O (range i))
    {D a : Labels σ J (range i) Λ.number (Fin N → ℝ)} {κ : T → BareMap (range i) → Fin N → ℝ}
    (hκ : IsMapContinuous σ J (range i) κ)
    (hD : ∀ t u k p, D.label t u k p = κ t u * a.label t u k p) {t : T} {u : BareMap (range i)}
    (hA : ∀ k p x, IsWithin (σ t) (J t) (1 / 2) x (∑ j, D.label t u k p j • R j x) 0)
    (hdef : ∀ k < 6, defects (E := E) i u.toFun k = ∅)
    (hκ0 : ∀ j, κ t u j = 0 → ∀ᶠ q in nearLevel σ J t u, κ q.1 q.2 j = 0)
    (ha : ∀ j, κ t u j ≠ 0 → a.IsDiscreteAt W t u j)
    {C : Set (BareMap (range i))} {G : (u.carrier → E) → Prop}
    (hchart : ∀ l, u.IsHolomorphic (Λ.branch t u l) →
      ∃ (α : SolutionChart i R J₀ a 6), ∃ z ∈ ball 0 α.r, α.coeff z = κ t u ∧
        (∀ j, j ∈ range α.β ↔ κ t u j ≠ 0) ∧ α.IsCurve z t u l ∧
        ∃ B : (Fin α.d → ℝ) →L[ℝ] (Fin α.m → ℝ), Surjective B ∧
          HasFDerivWithinAt (fun z => (α.coeff z - κ (α.t + (α.y z).1) (α.v z)) ∘ α.β) B
            {z | α.v z ∈ C} z ∧
          ∀ b ≠ 0, B b = 0 → ∀ g : (α.v z).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier,
            BorderedRiemannSurface.IsBiholomorphism g → u.toFun ∘ g = (α.v z).toFun →
              ∀ η : u.carrier → E, (∀ p, η (g (α.θ z p)) =
                familyVelocity E (fun z p => (α.v z).toFun (α.θ z p)) z b p) → G η) :
    IsTransverseWith Λ R D O t u C G := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have := u.neBot_punctured
  have := ChartedSpace.locallyCompactSpace E X
  choose K hK hKW hRK using hR.exists_support
  -- the coefficients that are not zero
  obtain ⟨m, β, hβ, hβκ⟩ : ∃ (m : ℕ) (β : Fin m ↪ Fin N), StrictMono β ∧
      ∀ j, j ∈ range β ↔ κ t u j ≠ 0 := by
    let s := Finset.univ.filter fun j => κ t u j ≠ 0
    exact ⟨_, (s.orderEmbOfFin rfl).toEmbedding, (s.orderEmbOfFin rfl).strictMono, fun j => by
      simp [s]⟩
  -- the labels as functions of the target
  obtain ⟨r, q, χ, -, hχ, hχ0, hχ1, U, hU, huU, hχU⟩ := exists_sheetFunctions (E := E)
    u.continuous_toFun hR.isOpen (fun j => ⟨hK j, (hKW j).trans inter_subset_left⟩)
      (fun j p q hp hq => eq_of_defects_eq_empty hdef (disjoint_left.1 hO (hKW j hp).2) hq)
        finite_empty
  let R' (k : Fin Λ.number) (j : Fin m) : EndoField E X := fun x =>
    (∑ l, χ l x * a.label t u k (q l) (β j)) • R (β j) x
  have hR' (k j) {p x} (hx : (p, x) ∈ U) : R' k j x = a.label t u k p (β j) • R (β j) x := by
    by_cases hxK : x ∈ K (β j)
    · have h1 := (ha _ ((hβκ _).1 ⟨j, rfl⟩)).eventually_forall_eq (hR.isOpen _)
      exact congrArg (· • R (β j) x) (hχU (β j) (fun p => a.label t u k p (β j))
        (self_of_nearLevel h1 k) _ hx hxK)
    · simp [R', hRK _ x hxK]
  have hR'W (k) : IsWindowed (range i) O (R' k) (W ∘ β) := by
    obtain ⟨C, hC, hCi, hRC⟩ := hR.isTemplate.exists_support
    refine ⟨⟨fun j x => (hR.isTemplate.isSmoothEndoAt (β j) x).smul (contMDiffAt_finsetSum
      fun l _ => (hχ l x).mul contMDiffAt_const), C, hC, hCi, fun j x hx => ?_⟩,
        fun j => hR.isOpen _, fun j => ⟨K (β j), hK _, hKW _, fun x hx => ?_⟩⟩
    · simp [R', hRC _ x hx]
    · simp [R', hRK _ x hx]
  refine ⟨m, R', fun t u => κ t u ∘ β, fun t u P =>
    ((continuous_pi fun j => continuous_apply (β j)).tendsto _).comp (hκ t u P),
      fun k hk => ⟨⟨_, hR'W k⟩, fun P => ?_, ?_⟩⟩
  · have hfst : Tendsto Prod.fst (D.near t u k P) (𝓝 t ×ˢ nearly (σ t) (J t) u P) :=
      tendsto_fst.mono_left inf_le_left
    filter_upwards [h.eventually_exists_diffeomorph_mul hκ hD hR.isOpen
      (fun j => ⟨hK j, (hKW j).trans inter_subset_left⟩) ha k P
        (eventually_forall_mem_of_isHomeomorph u P hU huU), hfst.eventually (eventually_of_nearLevel
          (eventually_all.2 fun j => eventually_imp_distrib_left.2 (hκ0 j)) P)] with x hx hx0 hχ p
    obtain ⟨θ, hθ, hx⟩ := hx hχ
    obtain ⟨p, rfl⟩ : ∃ p', θ p' = p := θ.surjective p
    refine (Fintype.sum_of_injective β β.injective _ _ (fun j hj => ?_) fun j => ?_).symm
    · rw [hD, Pi.mul_apply, hx0 hχ j (not_not.1 fun h => hj ((hβκ j).2 h)), zero_mul, zero_smul]
    · rw [hR' k j (hθ θ.toHomeomorph.isHomeomorph p), smul_smul, hD]
      by_cases hxK : x.1.2.1.toFun (θ p) ∈ K (β j)
      · rw [← hx _ ((hβκ _).1 ⟨j, rfl⟩) p hxK]
        rfl
      · simp [hRK _ _ hxK]
  · obtain ⟨α, z, hz, hzκ, hαβ, hαu, B, hB, hBd, hker⟩ := hchart k hk
    have hr : range α.β = range β := Set.ext fun j => (hαβ j).trans (hβκ j).symm
    obtain rfl : α.m = m := by
      rw [← Nat.card_fin α.m, ← Nat.card_range_of_injective α.β.injective, hr,
        Nat.card_range_of_injective β.injective, Nat.card_fin]
    obtain rfl : α.β = β := DFunLike.coe_injective ((α.strictMono.range_inj hβ).1 hr)
    have hunit (x) :
        IsUnit (1 + ∑ j, (κ t u ∘ α.β) j • structureAt (R' k j) x : E →L[ℝ] E) := by
      have h1 : ∑ j, (κ t u ∘ α.β) j • structureAt (R' k j) x =
          ∑ l, χ l x • ∑ j, D.label t u k (q l) j • structureAt (R j) x := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Fintype.sum_of_injective α.β α.β.injective _ _ (fun j hj => ?_) fun j => ?_
        · simp [hD, not_not.1 fun h => hj ((hαβ j).2 h)]
        · refine (congrArg (κ t u (α.β j) • ·) Finset.sum_smul).trans (Finset.smul_sum.trans
            (Finset.sum_congr rfl fun l _ => ?_))
          rw [hD, Pi.mul_apply, smul_smul, mul_left_comm, ← smul_smul]
          rfl
      rw [h1]
      exact isUnit_one_add_sum_smul (h.isTamed t) (hχ0 · x) (hχ1 x) fun l => hA k (q l) x
    have hα (j) (hj : j ∉ range α.β) : α.coeff z j = 0 := by
      rw [hzκ]
      exact not_not.1 fun h => hj ((hαβ j).2 h)
    have hRR' (p) : ∀ᶠ x in 𝓝 (u.toFun p), ∀ j,
        R' k j x = a.label t u k p (α.β j) • R (α.β j) x := by
      filter_upwards [(Continuous.prodMk_right p).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (huU p))] with x hx j using hR' k j hx
    obtain ⟨r', θ', g, hg, hgu, hθ', hu⟩ := α.exists_isChart hz hαu (h.isSmoothFamily' t) hα
      (hR'W k).isTemplate hRR' (by simpa [hzκ] using hunit)
    rw [hzκ] at hu
    refine ⟨α.d, r', _, _, θ', hu, α.exists_familyVelocity hz hθ' hgu, B, hB, ?_, fun b hb hBb =>
      hker b hb hBb g hg hgu _ fun p => familyVelocity_translate α hz hθ' b p⟩
    have h3 : HasFDerivAt (fun z' => z + z') (.id ℝ _) (0 : Fin α.d → ℝ) :=
      (hasFDerivAt_id 0).const_add z
    rw [← add_zero z] at hBd
    have h4 := hBd.comp 0 (s := {z' | α.v (z + z') ∈ C}) h3.hasFDerivWithinAt fun z' hz' => hz'
    rw [ContinuousLinearMap.comp_id] at h4
    have h5 (z') : κ t u ∘ α.β + (α.y (z + z') - α.y z).2 -
        κ (t + (α.y (z + z') - α.y z).1) (α.v (z + z')) ∘ α.β =
          (α.coeff (z + z') - κ (α.t + (α.y (z + z')).1) (α.v (z + z'))) ∘ α.β := by
      have h6 : t + (α.y (z + z') - α.y z).1 = α.t + (α.y (z + z')).1 := by
        rw [← hαu.1, Prod.fst_sub]
        abel
      have h7 (c j) : extendBy α.β c (α.β j) = c j := α.β.injective.extend_apply _ _ _
      rw [h6, ← hzκ]
      ext j
      simp [SolutionChart.coeff, h7]
    exact h4.congr (fun z' _ => h5 z') (h5 0)

end BareCurves
