/-
A connected surface of the slope of the longitude with coherent circles.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.LevelLabels
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.NotFibred
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.FillingModel
import Canon.Bridge.Proofs.Manifold3.TopSurface.Nonseparating
import Canon.Bridge.Proofs.TwistedAlexander.DualSplitting
import Canon.Manifold3.Hierarchy.Proofs.Bounded.CircleMaps
import Canon.Lemmas.Alexander.GroupPolynomial
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.Manifold3.SlopeCurve
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusSide
import Canon.Lemmas.Topology.CircleClass
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.DualSurface
import Canon.Bridge.Proofs.Manifold3.TopSurface.Cases

/-!
# A surface of the slope of the longitude with coherent circles

Let a class onto the integers of a manifold bounded by one torus kill a slope and be `d ≠ 0` on a
curve crossing it once.  A map to the circle in the class may be taken equal to `z ^ d` on the
torus, and an injective surface cut out by it has boundary in the `|d|` circles over one value.
One component does not separate; its class is again the given one, so going once across the circles
it is crossed `|d|` times in all, hence at each circle once and always in one direction.

## Main results

* `Manifold3.CyclicSurgery.exists_mem_of_lift_steps`: where a lift of degree `k` steps.
* `Manifold3.CyclicSurgery.exists_component_preconnected_compl`: a component that does not
  separate.
* `Manifold3.CyclicSurgery.mem_and_side_of_lift`: the sides at the circles.
* `Manifold3.CyclicSurgery.exists_coherentSurface`: the surface, with its collar.
-/

noncomputable section

open Set Filter Function Metric Topology Real
open scoped Manifold ContDiff unitInterval

namespace Manifold3.CyclicSurgery

open Canon (windingHom)

/-- **Where a lift steps.** A continuous function that gains `2π k` over `k` turns and is a
multiple of `2π` only at whole turns is one at each whole turn, and gains exactly one turn between
two of them. -/
theorem exists_mem_of_lift_steps {L : ℝ → ℝ} (hL : Continuous L) {k : ℕ} (hk : 0 < k)
    (hdeg : ∀ x, L (x + 2 * π * k) = L x + 2 * π * k)
    (hZ : ∀ x (m : ℤ), L x = 2 * π * m → ∃ i : ℤ, x = 2 * π * i) (n : ℤ) :
    ∃ m : ℤ, L (2 * π * n) = 2 * π * m ∧ L (2 * π * (n + 1)) = 2 * π * (m + 1) ∧
      ∀ x ∈ Ioo (2 * π * n) (2 * π * (n + 1)), L x ∈ Ioo (2 * π * m) (2 * π * (m + 1)) := by
  have hπ := Real.two_pi_pos
  have hstep : ∀ j : ℤ, ∃ m : ℤ,
      L (2 * π * j) ∈ Icc (2 * π * m) (2 * π * (m + 1)) ∧
      L (2 * π * (j + 1)) ∈ Icc (2 * π * m) (2 * π * (m + 1)) ∧
      ∀ x ∈ Ioo (2 * π * j) (2 * π * (j + 1)), L x ∈ Ioo (2 * π * m) (2 * π * (m + 1)) := by
    intro j
    set J := Ioo (2 * π * j) (2 * π * (j + 1))
    have hne : 2 * π * j < 2 * π * (j + 1) := by linarith
    set x₀ : ℝ := 2 * π * j + π
    have hx₀ : x₀ ∈ J := ⟨by linarith, by simp only [x₀]; linarith⟩
    have havoid : ∀ x ∈ J, ∀ m : ℤ, L x ≠ 2 * π * m := fun x hx m h => by
      obtain ⟨i, rfl⟩ := hZ x m h
      obtain ⟨h1, h2⟩ := hx
      have a1 : (j : ℝ) < (i : ℝ) := by nlinarith
      have a2 : (i : ℝ) < ((j + 1 : ℤ) : ℝ) := by push_cast; nlinarith
      have := Int.cast_lt.1 a1
      have := Int.cast_lt.1 a2
      omega
    set m := ⌊L x₀ / (2 * π)⌋
    have hm1 : 2 * π * m < L x₀ := by
      refine lt_of_le_of_ne ?_ fun h => havoid x₀ hx₀ m h.symm
      have := (le_div_iff₀ hπ).1 (Int.floor_le (L x₀ / (2 * π)))
      linarith
    have hm2 : L x₀ < 2 * π * (m + 1) := by
      have := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one (L x₀ / (2 * π)))
      linarith
    have hin : ∀ x ∈ J, L x ∈ Ioo (2 * π * m) (2 * π * (m + 1)) := by
      intro x hx
      have hord : OrdConnected (L '' J) :=
        (isPreconnected_Ioo.image L hL.continuousOn).ordConnected
      refine ⟨not_le.1 fun h => ?_, not_le.1 fun h => ?_⟩
      · obtain ⟨y, hy, hLy⟩ := hord.out (mem_image_of_mem L hx) (mem_image_of_mem L hx₀)
          ⟨h, hm1.le⟩
        exact havoid y hy m hLy
      · obtain ⟨y, hy, hLy⟩ := hord.out (mem_image_of_mem L hx₀) (mem_image_of_mem L hx)
          ⟨hm2.le, h⟩
        exact havoid y hy (m + 1) (by push_cast; exact hLy)
    have hcl : ∀ x ∈ Icc (2 * π * j) (2 * π * (j + 1)),
        L x ∈ Icc (2 * π * m) (2 * π * (m + 1)) := by
      intro x hx
      rw [← closure_Ioo hne.ne] at hx
      exact closure_minimal (t := L ⁻¹' Icc (2 * π * m) (2 * π * (m + 1)))
        (fun y hy => Ioo_subset_Icc_self (hin y hy)) (isClosed_Icc.preimage hL) hx
    exact ⟨m, hcl _ ⟨le_rfl, hne.le⟩, hcl _ ⟨hne.le, le_rfl⟩, hin⟩
  let a : ℕ → ℝ := fun i => L (2 * π * ((n : ℝ) + i))
  have hle : ∀ i, a (i + 1) - a i ≤ 2 * π := fun i => by
    obtain ⟨m, h1, h2, -⟩ := hstep (n + i)
    push_cast at h1 h2
    simp only [a, Nat.cast_add, Nat.cast_one, ← add_assoc]
    linarith [h1.1, h1.2, h2.1, h2.2]
  have hsum : ∑ i ∈ Finset.range k, (a (i + 1) - a i) = 2 * π * k := by
    rw [Finset.sum_range_sub]
    simp only [a, Nat.cast_zero, add_zero]
    rw [mul_add, hdeg]
    ring
  have hone : a 1 - a 0 = 2 * π := by
    refine le_antisymm (hle 0) ?_
    by_contra hlt
    have := Finset.sum_lt_sum (s := Finset.range k) (fun i _ => hle i)
      ⟨0, Finset.mem_range.2 hk, not_le.1 hlt⟩
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  obtain ⟨m, h1, h2, h3⟩ := hstep n
  simp only [a, Nat.cast_one, Nat.cast_zero, add_zero] at hone
  exact ⟨m, by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2], h3⟩

/-- The degree on the class of a slope is the degree along its curve. -/
theorem windingHom_slopeClass (f : C(Circle × Circle, Circle)) (t : ℤ × ℤ) :
    windingHom f (1, 1) (slopeClass t) =
      windingHom (f.comp (circlesCurve t.1 t.2)) 1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Canon.circlePath)) := by
  have key : ∀ {y} (h : circlesCurve t.1 t.2 1 = y) (g : FundamentalGroup Circle 1),
      windingHom f y (FundamentalGroup.mapOfEq (circlesCurve t.1 t.2) h g) =
        windingHom (f.comp (circlesCurve t.1 t.2)) 1 g := by
    rintro _ rfl g
    rw [Canon.windingHom_map, FundamentalGroup.mapOfEq_apply]
    induction g using Path.Homotopic.Quotient.ind with | mk l => rfl
  rw [← mapOfEq_circlesCurve t]
  exact key _ _

/-- A map of the torus to the circle with a lift on a meridian is a power of the first coordinate
times an exponential. -/
theorem exists_zpow_mul_exp (H : C(Circle × Circle, Circle)) (θ₀ : C(Circle, ℝ))
    (hθ₀ : ∀ u, Circle.exp (θ₀ u) = H (1, u)) :
    ∃ (d : ℤ) (θ : C(Circle × Circle, ℝ)), ∀ q, H q = q.1 ^ d * Circle.exp (θ q) := by
  set g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Canon.circlePath) with hg
  let fz : C(Circle, Circle) := ⟨fun z => H (z, 1), by fun_prop⟩
  set d := (windingHom fz 1 g).toAdd with hd
  let P : C(Circle × Circle, Circle) := ⟨fun q => q.1 ^ (-d), by fun_prop⟩
  have h10 : windingHom (H * P) (1, 1) (slopeClass (1, 0)) = 1 := by
    rw [windingHom_slopeClass, ← hg]
    rw [show (H * P).comp (circlesCurve (1, (0 : ℤ)).1 (1, (0 : ℤ)).2) =
      fz * ⟨fun z => z ^ (-d), by fun_prop⟩ from ContinuousMap.ext fun z => by
        simp [circlesCurve, fz, P, Circle.zpowMap]]
    rw [Canon.windingHom_mul, MonoidHom.mul_apply,
      show windingHom (⟨fun z => z ^ (-d), by fun_prop⟩ : C(Circle, Circle)) 1 g =
          Multiplicative.ofAdd (-d) from
        Canon.windingHom_of_lift _ _ ⟨fun s => ((-d : ℤ) : ℝ) * (2 * π * (s : ℝ)), by fun_prop⟩
          (fun s => by
            show Circle.exp (((-d : ℤ) : ℝ) * (2 * π * (s : ℝ))) =
              Circle.exp (2 * π * (s : ℝ)) ^ (-d)
            rw [← Circle.exp_zsmul, zsmul_eq_mul]) (by simp; ring)]
    refine Multiplicative.toAdd.injective ?_
    simp [hd]
  have h01 : windingHom (H * P) (1, 1) (slopeClass (0, 1)) = 1 := by
    rw [windingHom_slopeClass]
    exact DFunLike.congr_fun (Canon.windingHom_eq_one_of_lift
      ((H * P).comp (circlesCurve (0, (1 : ℤ)).1 (0, (1 : ℤ)).2)) θ₀ (fun u => by
        simp [circlesCurve, P, Circle.zpowMap, hθ₀]) 1) _
  have hall : windingHom (H * P) (1, 1) = 1 := MonoidHom.ext fun γ => by
    obtain ⟨t, rfl⟩ := exists_slopeClass_eq γ
    rw [show t = t.1 • ((1, 0) : ℤ × ℤ) + t.2 • ((0, 1) : ℤ × ℤ) by simp, slopeClass_add,
      slopeClass_zsmul, slopeClass_zsmul, map_mul, map_zpow, map_zpow, h10, h01, one_zpow,
      one_zpow, mul_one]
    rfl
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  obtain ⟨θ, hθ⟩ := Canon.exists_circleLift_of_windingHom_eq_one (H * P) (1, 1) hall
  refine ⟨d, θ, fun q => ?_⟩
  rw [hθ]
  simp [P, mul_comm (H q)]

/-- The degree of a loop is the class of its image in the circle. -/
theorem fundamentalGroupEquiv_map_eq_windingHom {X : Type*} [TopologicalSpace X]
    (f : C(X, Circle)) (x : X) (γ : FundamentalGroup X x) :
    Circle.fundamentalGroupEquiv (f x) (FundamentalGroup.map f x γ) = windingHom f x γ := by
  induction γ using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨k, L, hL, hd⟩ := Canon.exists_lift_loop f l
  refine ((Circle.fundamentalGroupEquiv_apply_eq_iff (l.map f.continuous) L hL k).2
    (by linarith)).trans ?_
  exact (Canon.windingHom_of_lift f l L hL hd).symm

/-- A map to the circle of degree zero on the loops of a locally path connected space has a
lift. -/
theorem exists_lift_of_forall_windingHom {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, Circle))
    (h : ∀ (x : X) (γ : FundamentalGroup X x), windingHom f x γ = 1) :
    ∃ L : C(X, ℝ), ∀ x, Circle.exp (L x) = f x :=
  Canon.exists_circleLift_of_loops f fun x _ => (Circle.fundamentalGroupEquiv (f x)).injective
    (((fundamentalGroupEquiv_map_eq_windingHom f x _).trans (h x _)).trans (map_one _).symm)

/-- A map to the circle which winds once along the collar of a set that does not separate, and is
one on the set alone, has degrees all the integers. -/
theorem surjective_windingHom_of_collar {X : Type} [TopologicalSpace X] [T2Space X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (E : Canon.TwoSidedCut X)
    (hne : E.surface.Nonempty) (hpre : IsPreconnected E.surfaceᶜ) (f : C(X, Circle))
    (hf : ∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, f (E.collar (s, t)) = Circle.exp (π * t))
    (hf1 : ∀ y ∉ E.surface, f y ≠ 1) (x : X) : Surjective (windingHom f x) := by
  obtain ⟨p, hp⟩ := hne
  let s : E.surface := ⟨p, hp⟩
  have ha : (1 : ℝ) ≠ 0 := one_ne_zero
  have hb : (-1 : ℝ) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hu₀ : E.collar (s, 1) ∈ E.surfaceᶜ := fun h => ha (E.collar_mem_surface_iff.1 h)
  have hopen : IsOpen E.surfaceᶜ := E.isCompact.isClosed.isOpen_compl
  have := hopen.locallyPathConnectedSpace
  have : ConnectedSpace ↥E.surfaceᶜ := isConnected_iff_connectedSpace.1 ⟨⟨_, hu₀⟩, hpre⟩
  have : PathConnectedSpace ↥E.surfaceᶜ := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hcr := E.windingNumber_crossing hu₀ ha hb (s := s) (PathConnectedSpace.somePath _ _)
    (PathConnectedSpace.somePath _ _) rfl rfl f (k := 1) (Or.inl rfl)
    (fun t ht => by rw [hf s t ht, Int.cast_one, one_mul]) hf1
  set g := E.crossing hu₀ ha hb (s := s) (PathConnectedSpace.somePath _ _)
    (PathConnectedSpace.somePath _ _)
  have hg : windingHom f (E.collar (s, 1)) g = Multiplicative.ofAdd 1 :=
    ((fundamentalGroupEquiv_map_eq_windingHom f _ g).symm.trans
      (Circle.ofAdd_round_monodromy_exp _ _).symm).trans hcr
  intro n
  refine ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath x (E.collar (s, 1)))).symm (g ^ n.toAdd), ?_⟩
  rw [Canon.windingHom_conj_path, map_zpow, hg, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

/-- The angles of the roots: a number whose power is the given one is on one of finitely many
angles. -/
theorem finite_setOf_zpow_eq {d : ℤ} (hd : d ≠ 0) (c : Circle) :
    {z : Circle | z ^ d = c}.Finite := by
  obtain ⟨α, rfl⟩ := Circle.exp_surjective c
  refine (finite_range fun i : Fin d.natAbs => Circle.exp ((α + 2 * π * i) / d)).subset
    fun z hz => ?_
  obtain ⟨β, rfl⟩ := Circle.exp_surjective z
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    ((by rw [← Circle.exp_zsmul, zsmul_eq_mul] : Circle.exp ((d : ℝ) * β) =
      Circle.exp β ^ d).trans hz)
  have h0 := Int.emod_nonneg m hd
  have h1 := Int.emod_lt_abs m hd
  rw [Int.abs_eq_natAbs] at h1
  refine ⟨⟨(m % d).toNat, by omega⟩, Circle.exp_eq_exp.2 ⟨-(m / d), ?_⟩⟩
  have hdr : (d : ℝ) ≠ 0 := Int.cast_ne_zero.2 hd
  have hc : ((m % d).toNat : ℝ) = ((m % d : ℤ) : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg h0)
  have hm' : (m : ℝ) = (m % d : ℤ) + d * (m / d : ℤ) := by
    exact_mod_cast (Int.emod_add_mul_ediv m d).symm
  rw [hm'] at hm
  simp only [hc, Int.cast_neg]
  field_simp
  linarith

open _root_.CyclicSurgery (HasSlope) in
/-- A set that meets a torus in the circles over the roots of one value, in coordinates in which
the slope is vertical, has that slope. -/
theorem hasSlope_of_levels {X : Type*} {τ : Circle × Circle → X} {a b : ℤ}
    {ψ : (Circle × Circle) ≃ₜ (Circle × Circle)}
    (hψ : ∀ z : Circle, (⟨fun u => ψ (z, u), by fun_prop⟩ : C(Circle, Circle × Circle)).Homotopic
      ⟨fun u => (u ^ a, u ^ b), by fun_prop⟩) {G : Set X} {d : ℤ} (hd : d ≠ 0) {c : Circle}
    (hG : ∀ z u, τ (ψ (z, u)) ∈ G → z ^ d = c) : HasSlope τ a b G := fun f hf hfG => by
  have hfz : ∀ u, (ψ.symm (f u)).1 ∈ {z : Circle | z ^ d = c} := fun u => hG _ (ψ.symm (f u)).2
    (by rw [Prod.mk.eta, ψ.apply_symm_apply]; exact hfG u)
  obtain ⟨z, hz⟩ : ∃ z, ∀ u, (ψ.symm (f u)).1 = z := by
    refine ⟨(ψ.symm (f 1)).1, fun u => ?_⟩
    have hconn : IsPreconnected (range fun u => (ψ.symm (f u)).1) :=
      isPreconnected_range (by fun_prop)
    by_contra hne
    exact (hconn.infinite_of_nontrivial ⟨_, mem_range_self u, _, mem_range_self 1, hne⟩)
      ((finite_setOf_zpow_eq hd c).subset (range_subset_iff.2 hfz))
  let g : C(Circle, Circle) := ⟨fun u => (ψ.symm (f u)).2, by fun_prop⟩
  let fz : C(Circle, Circle × Circle) := ⟨fun u => ψ (z, u), by fun_prop⟩
  have hfg : f = fz.comp g := ContinuousMap.ext fun u => by
    show f u = ψ (z, (ψ.symm (f u)).2)
    rw [← hz u, Prod.mk.eta, ψ.apply_symm_apply]
  have hdeg := Circle.degree_eq_one_or_neg_one_of_injective g fun u v huv =>
    hf (ψ.symm.injective (Prod.ext ((hz u).trans (hz v).symm) huv))
  obtain ⟨p, q, hpq⟩ := Canon.exists_homotopic_torusCurve f
  replace hpq : f.Homotopic ⟨fun z => (z ^ q, z ^ p), by fun_prop⟩ := hpq
  have hcls := Torus.loopClass_eq_of_homotopic hpq
  rw [Torus.loopClass_slopeMap] at hcls
  have h2 : Torus.loopClass f = Torus.loopClass
      ((⟨fun u => (u ^ a, u ^ b), by fun_prop⟩ : C(Circle, Circle × Circle)).comp g) :=
    Torus.loopClass_eq_of_homotopic (hfg ▸ (hψ z).comp (.refl g))
  have ha : q = a * Circle.degree g := by
    rw [← Circle.degree_zpow a, ← Circle.degree_comp]
    exact (congrFun hcls 0).symm.trans (congrFun h2 0)
  have hb : p = b * Circle.degree g := by
    rw [← Circle.degree_zpow b, ← Circle.degree_comp]
    exact (congrFun hcls 1).symm.trans (congrFun h2 1)
  rcases hdeg with hdeg | hdeg <;> rw [hdeg] at ha hb <;> subst p q
  · left
    simpa using hpq
  · right
    simpa using hpq

/-- For an angle of a point on the right half circle the step function `⌊-t / 2π⌋` agrees with
that shifted by half a turn up below the real axis, and down above it. -/
theorem floor_neg_div_eq_of_exp_eq {w : Circle} (hre : 0 < (w : ℂ).re) {t : ℝ}
    (ht : Circle.exp t = w) :
    ((w : ℂ).im < 0 → ⌊-t / (2 * π) + 0⌋ = ⌊-t / (2 * π) + 1 / 2⌋) ∧
      (0 < (w : ℂ).im → ⌊-t / (2 * π) + 0⌋ = ⌊-t / (2 * π) + -(1 / 2)⌋) := by
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, (m : ℝ) * (2 * π) - π ≤ t ∧ t < m * (2 * π) + π := by
    refine ⟨⌊t / (2 * π) + 1 / 2⌋, ?_, ?_⟩
    · have h := Int.floor_le (t / (2 * π) + 1 / 2)
      have := (le_div_iff₀ Real.two_pi_pos).1
        (by linarith : (⌊t / (2 * π) + 1 / 2⌋ : ℝ) - 1 / 2 ≤ t / (2 * π))
      linarith
    · have h := Int.lt_floor_add_one (t / (2 * π) + 1 / 2)
      have := (div_lt_iff₀ Real.two_pi_pos).1
        (by linarith : t / (2 * π) < (⌊t / (2 * π) + 1 / 2⌋ : ℝ) + 1 / 2)
      linarith
  set β := t - m * (2 * π) with hβ
  have hcs : (w : ℂ).re = Real.cos β ∧
      (w : ℂ).im = Real.sin β := by
    rw [← ht, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hβ,
      Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  rw [hcs.1] at hre
  have hb1 : -(π / 2) < β := not_le.1 fun h => by
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -β) (by linarith) (by linarith [hm1])
    rw [Real.cos_neg] at this
    linarith
  have hb2 : β < π / 2 := not_le.1 fun h => by
    have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hm2])
    linarith
  have hval : ∀ o, -t / (2 * π) + o = -β / (2 * π) + o - m := fun o => by
    rw [hβ]; field_simp; ring
  simp only [hval, Int.floor_sub_intCast, sub_left_inj]
  have e1 : -β / (2 * π) < 1 / 4 := by rw [div_lt_iff₀ Real.two_pi_pos]; linarith
  have e2 : -(1 / 4) < -β / (2 * π) := by rw [lt_div_iff₀ Real.two_pi_pos]; linarith
  rw [hcs.2]
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have hb : 0 < -β / (2 * π) := by
      refine div_pos (neg_pos.2 (not_le.1 fun h => hs.not_ge ?_)) Real.two_pi_pos
      exact Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith)
    rw [Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩,
      Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩]
  · have hb : -β / (2 * π) < 0 := by
      refine div_neg_of_neg_of_pos (neg_lt_zero.2 (not_le.1 fun h => hs.not_ge ?_))
        Real.two_pi_pos
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith)
    rw [show ⌊-β / (2 * π) + 0⌋ = -1 from Int.floor_eq_iff.2
        ⟨by push_cast; linarith, by push_cast; linarith⟩,
      show ⌊-β / (2 * π) + -(1 / 2)⌋ = -1 from Int.floor_eq_iff.2
        ⟨by push_cast; linarith, by push_cast; linarith⟩]

/-- **The collapse of a class.** When the classes onto the integers form one line, a
collared set that does not separate has a collar along which a map to the circle in a given one
winds once, being one on the set alone. -/
theorem exists_collapse_eq {X : Type} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {x : X}
    (hrank : ∀ a b : FundamentalGroup X x, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup X x))
    {φ : FundamentalGroup X x →* Multiplicative ℤ} (hφ : Surjective φ) (E : Canon.TwoSidedCut X)
    (hne : E.surface.Nonempty) (hpre : IsPreconnected E.surfaceᶜ) :
    ∃ (E' : Canon.TwoSidedCut X) (f : C(X, Circle)),
      E'.surface = E.surface ∧ windingHom f x = φ ∧
      (∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, f (E'.collar (s, t)) = Circle.exp (π * t)) ∧
      ∀ y ∉ E'.surface, f y ≠ 1 := by
  obtain ⟨f, hfc, hf1, -⟩ :=
    Manifold3.exists_collapse_fibre E.isCompact E.isOpenEmbedding E.collar_zero
  have hsurj := surjective_windingHom_of_collar E hne hpre f hfc hf1 (x)
  rcases Alexander.eq_or_eq_inv_of_ker_eq hφ hsurj (ker_eq_ker_of_rank_le_one hrank hφ hsurj)
    with h | h
  · exact ⟨E, f, rfl, h, hfc, hf1⟩
  · refine ⟨{ E with
      collar := fun q => E.collar (q.1, -q.2)
      isOpenEmbedding := E.isOpenEmbedding.comp
        ((Homeomorph.refl ↥E.surface).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
      collar_zero := fun s => by rw [neg_zero, E.collar_zero] }, f⁻¹, rfl,
      by rw [Canon.windingHom_inv, h, inv_inv], fun s t ht => ?_, fun y hy h1 => hf1 y hy ?_⟩
    · show (f (E.collar (s, -t)))⁻¹ = _
      rw [hfc s (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, mul_neg, Circle.exp_neg, inv_inv]
    · exact inv_eq_one.1 h1

/-- **A component that does not separate.** If the degrees of a map to the circle vanish on the
loops off an injective surface and the map has no lift on the boundary, some component of the
surface has a collar and does not separate. -/
theorem exists_component_preconnected_compl {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {S : Set M} (hS : Canon.IsSmoothTwoSidedSurface S) {x₀ : M}
    (G : C(M, Circle))
    (Lc : Canon.Labelling (fun (g : FundamentalGroup M x₀) (n : ℤ) =>
      (windingHom G x₀ g).toAdd + n) Sᶜ)
    (hno : ¬ ∃ L : M → ℝ, ContinuousOn L (Canon.manifoldBoundary 3 M) ∧
      ∀ y ∈ Canon.manifoldBoundary 3 M, Circle.exp (L y) = G y) :
    ∃ E : Canon.TwoSidedCut M, (∃ a ∈ S, E.surface = connectedComponentIn S a) ∧
      Canon.IsSmoothTwoSidedSurface E.surface ∧ IsPathConnected E.surface ∧
      IsPreconnected E.surfaceᶜ := by
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M)
  -- the lift off the surface
  have := (hS.1.isOpen_compl).locallyPathConnectedSpace
  let Gc : C(↥Sᶜ, Circle) := G.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨Lg, hLg⟩ := exists_lift_of_forall_windingHom Gc fun y γ => by
    induction γ using Path.Homotopic.Quotient.ind with | mk q => ?_
    obtain ⟨k, L, hL, hk⟩ := Canon.exists_lift_loop G (q.map continuous_subtype_val)
    have hp := Lc.eq_one_of_loop
      (PathConnectedSpace.somePath _ y.1) (q.map continuous_subtype_val) fun t => (q t).2
    rw [Canon.windingHom_conj G _ _ L hL hk] at hp
    exact (Canon.windingHom_of_lift Gc q L hL hk).trans hp
  -- the component
  have hunion : ⋃₀ (hS.finite_components.toFinset : Set (Set M)) = S := by
    ext y
    rw [Finite.coe_toFinset]
    refine ⟨?_, fun hy => ⟨_, ⟨y, hy, rfl⟩, mem_connectedComponentIn hy⟩⟩
    rintro ⟨_, ⟨z, -, rfl⟩, hy⟩
    exact connectedComponentIn_subset _ _ hy
  obtain ⟨C, hC, g, θg, hθg, hθgg, hnog⟩ :=
    NormalSurfaces.Haken.Hierarchy.exists_lift_off_one hS.finite_components.toFinset
    (fun C hC => by
      obtain ⟨y, -, rfl⟩ := hS.finite_components.mem_toFinset.1 hC
      exact (hS.isClosed_component y).1)
    (fun C hC C' hC' hne' => by
      obtain ⟨y, -, rfl⟩ := hS.finite_components.mem_toFinset.1 hC
      obtain ⟨z, -, rfl⟩ := hS.finite_components.mem_toFinset.1 hC'
      exact disjoint_left.2 fun w hw hw' => hne'
        ((connectedComponentIn_eq hw).trans (connectedComponentIn_eq hw').symm))
    (K := Canon.manifoldBoundary 3 M) G (θ := extend Subtype.val Lg 0)
    (by
      rw [hunion]
      exact continuousOn_iff_continuous_domRestrict.2
        (Lg.continuous.congr fun y => (Subtype.val_injective.extend_apply Lg 0 y).symm))
    (fun y hy => by
      rw [hunion] at hy
      exact (congrArg Circle.exp (Subtype.val_injective.extend_apply Lg 0 ⟨y, hy⟩)).trans
        (hLg ⟨y, hy⟩))
    hno
  obtain ⟨a, ha, rfl⟩ := hS.finite_components.mem_toFinset.1 hC
  have hCsub := connectedComponentIn_subset S a
  have hCs : Canon.IsSmoothTwoSidedSurface (connectedComponentIn S a) := hS.component a
  have hCne : (connectedComponentIn S a).Nonempty := ⟨a, mem_connectedComponentIn ha⟩
  have : PathConnectedSpace ↥(connectedComponentIn S a) := by
    choose ch hch _ using fun y : ↥(connectedComponentIn S a) => hCs.exists_surfaceChart y
    let _ : ChartedSpace (EuclideanHalfSpace 2) ↥(connectedComponentIn S a) :=
      { atlas := range ch
        chartAt := ch
        mem_chart_source := hch
        chart_mem_atlas := fun y => ⟨y, rfl⟩ }
    have : LocallyPathConnectedSpace ↥(connectedComponentIn S a) :=
      Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2)
    have := isConnected_iff_connectedSpace.1
      ⟨hCne, isPreconnected_connectedComponentIn (F := S) (x := a)⟩
    exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, hE⟩ := hCs.isTwoSided.exists_twoSidedCut hCs.1.isCompact
  rw [← hE] at hCsub hCs hCne hθg hθgg this
  have hconn : IsPathConnected E.surface := isPathConnected_iff_pathConnectedSpace.2 this
  have hpre : IsPreconnected E.surfaceᶜ := E.isPreconnected_compl hloc hconn g hθg hθgg fun L => by
    by_contra! h
    exact hnog ⟨L, L.continuous.continuousOn, fun y _ => h y⟩
  exact ⟨E, ⟨a, ha, hE⟩, hCs, hconn, hpre⟩

/-- **The sides at the circles.** Let a map to the circle wind once along the collar of a set, be
one on the set alone, and differ by an exponential from `z ^ d` on a torus that meets the set in
circles over roots of `c` alone.  Then every such circle is in the set and at it the positive side
of the collar is that on which `z ^ d` turns forwards. -/
theorem mem_and_side_of_lift {X : Type*} [TopologicalSpace X] (E : Canon.TwoSidedCut X)
    (f : C(X, Circle)) (hfc : ∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, f (E.collar (s, t)) = Circle.exp (π * t))
    (hf1 : ∀ y ∉ E.surface, f y ≠ 1) (τ' : C(Circle × Circle, X)) {d : ℤ} (hd : d ≠ 0)
    {c : Circle} (Θd : C(X, ℝ)) (hfτ : ∀ q, f (τ' q) = q.1 ^ d * Circle.exp (Θd (τ' q)))
    (hmem : ∀ z u, τ' (z, u) ∈ E.surface → z ^ d = c) (z u : Circle) (hz : z ^ d = c) :
    τ' (z, u) ∈ E.surface ∧ ∀ᶠ θ in 𝓝 (0 : ℝ), ∃ s t,
      E.collar (s, t) = τ' (z * Circle.exp (θ / d), u) ∧ (0 < θ → 0 < t) ∧ (θ < 0 → t < 0) := by
  have hstep : ∃ (m : ℤ) (L : ℝ → ℝ), Continuous L ∧
      (∀ x, Circle.exp (L x) = f (τ' (z * Circle.exp (x / d), u))) ∧ L 0 = 2 * π * m ∧
      (∀ x ∈ Ioo 0 (2 * π), L x ∈ Ioo (2 * π * m) (2 * π * (m + 1))) ∧
      ∀ x ∈ Ioo (-(2 * π)) 0, L x ∈ Ioo (2 * π * (m - 1)) (2 * π * m) := by
    obtain ⟨α, hα⟩ := Circle.exp_surjective c
    let L : ℝ → ℝ := fun x => α + x + Θd (τ' (z * Circle.exp (x / d), u))
    have hdr : (d : ℝ) ≠ 0 := Int.cast_ne_zero.2 hd
    have hpowx : ∀ x : ℝ, (z * Circle.exp (x / d)) ^ d = c * Circle.exp x := fun x => by
      rw [mul_zpow, hz, ← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ x hdr]
    have hL : ∀ x, Circle.exp (L x) = f (τ' (z * Circle.exp (x / d), u)) := fun x => by
      rw [hfτ, hpowx, Circle.exp_add, Circle.exp_add, hα]
    have hLc : Continuous L :=
      (continuous_const.add continuous_id).add (Θd.continuous.comp (by fun_prop))
    have hdeg : ∀ x, L (x + 2 * π * d.natAbs) = L x + 2 * π * d.natAbs := fun x => by
      have he : Circle.exp ((x + 2 * π * d.natAbs) / d) = Circle.exp (x / d) := by
        refine Circle.exp_eq_exp.2 ⟨d.sign, ?_⟩
        have : (d.natAbs : ℝ) = (d.sign : ℝ) * d := by
          have h := congrArg (Int.cast : ℤ → ℝ) (Int.sign_mul_self_eq_natAbs d)
          rw [Int.cast_mul, Int.cast_natCast] at h
          exact h.symm
        rw [this]
        field_simp
      simp only [L, he]
      ring
    have hZ : ∀ x (m : ℤ), L x = 2 * π * m → ∃ i : ℤ, x = 2 * π * i := fun x m hm => by
      have h1 : f (τ' (z * Circle.exp (x / d), u)) = 1 := by
        rw [← hL, hm, mul_comm (2 * π), Circle.exp_int_mul_two_pi]
      have h2 := hmem _ u (not_not.1 fun h => hf1 _ h h1)
      rw [hpowx, mul_eq_left] at h2
      obtain ⟨i, hi⟩ := Circle.exp_eq_one.1 h2
      exact ⟨i, by rw [hi]; ring⟩
    obtain ⟨m, h0, -, hpos⟩ :=
      exists_mem_of_lift_steps hLc (Int.natAbs_pos.2 hd) hdeg hZ 0
    obtain ⟨m', -, h0', hneg⟩ :=
      exists_mem_of_lift_steps hLc (Int.natAbs_pos.2 hd) hdeg hZ (-1)
    norm_num at h0 hpos h0' hneg
    have hm' : (m' : ℝ) + 1 = m :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (h0'.symm.trans h0)
    refine ⟨m, L, hLc, hL, h0, fun x hx => hpos x hx.1 hx.2, fun x hx => ?_⟩
    have := hneg x hx.1 hx.2
    rw [show (2 * π * ((m : ℝ) - 1)) = 2 * π * m' by rw [← hm']; ring, ← hm']
    exact this
  have hon : τ' (z, u) ∈ E.surface := by
    obtain ⟨m, L, -, hL, h0, -⟩ := hstep
    refine not_not.1 fun h => hf1 _ h ?_
    have := hL 0
    rw [h0, mul_comm (2 * π), Circle.exp_int_mul_two_pi, zero_div, Circle.exp_zero,
      mul_one] at this
    exact this.symm
  refine ⟨hon, ?_⟩
  obtain ⟨m, L, hLc, hL, h0, hpos, hneg⟩ := hstep
  have : Nonempty (↥E.surface × ℝ) := ⟨(⟨_, hon⟩, 0)⟩
  let Q := E.isOpenEmbedding.toOpenPartialHomeomorph E.collar
  let γ : ℝ → X := fun x => τ' (z * Circle.exp (x / d), u)
  have hγc : Continuous γ := τ'.continuous.comp (by fun_prop)
  have hγ0 : γ 0 = E.collar (⟨τ' (z, u), hon⟩, 0) := by
    rw [E.collar_zero]
    simp [γ]
  have hmemγ : ∀ᶠ x in 𝓝 (0 : ℝ), γ x ∈ range E.collar :=
    hγc.continuousAt.preimage_mem_nhds
      (E.isOpenEmbedding.isOpen_range.mem_nhds (hγ0 ▸ mem_range_self _))
  let ht : ℝ → ℝ := fun x => (Q.symm (γ x)).2
  have hts : ContinuousAt ht 0 := continuous_snd.continuousAt.comp
    ((Q.continuousAt_symm (by simp [Q, hγ0])).comp hγc.continuousAt)
  have ht0 : ht 0 = 0 := by
    show (Q.symm (γ 0)).2 = 0
    rw [hγ0, show E.collar (⟨τ' (z, u), hon⟩, 0) = Q (⟨τ' (z, u), hon⟩, 0)
      from rfl, Q.left_inv (by simp [Q])]
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℝ), ht x ∈ Ioo (-1 : ℝ) 1 :=
    hts.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Ioo (-(2 * π)) (2 * π) ∧
      L x - L 0 ∈ Ioo (-π) π :=
    Filter.inter_mem (Ioo_mem_nhds (neg_lt_zero.2 Real.two_pi_pos) Real.two_pi_pos)
      ((hLc.sub continuous_const).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos])))
  filter_upwards [hmemγ, hsmall, hnear] with x ⟨q, hq⟩ hx ⟨hx2, hxL⟩
  have hqt : ht x = q.2 := by
    show (Q.symm (γ x)).2 = q.2
    rw [← hq, show E.collar q = Q q from rfl, Q.left_inv (by simp [Q])]
  rw [hqt] at hx
  have hkey : π * q.2 = L x - L 0 := by
    have h1 : Circle.exp (π * q.2) = Circle.exp (L x - L 0) := by
      rw [← hfc q.1 q.2 (Ioo_subset_Icc_self hx), Prod.mk.eta, hq, Circle.exp_sub, hL x, h0,
        mul_comm (2 * π), Circle.exp_int_mul_two_pi, div_one]
    have h2 : Complex.arg (Circle.exp (π * q.2)) = π * q.2 :=
      Circle.arg_exp (by nlinarith [Real.pi_pos, hx.1]) (by nlinarith [Real.pi_pos, hx.2])
    rw [← h2, h1, Circle.arg_exp hxL.1 hxL.2.le]
  refine ⟨q.1, q.2, hq, fun hxp => ?_, fun hxn => ?_⟩
  · have := (hpos x ⟨hxp, hx2.2⟩).1
    refine pos_of_mul_pos_right (b := q.2) ?_ Real.pi_pos.le
    linarith
  · have := (hneg x ⟨hx2.1, hxn⟩).2
    refine neg_of_mul_neg_right (b := q.2) ?_ Real.pi_pos.le
    linarith

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open _root_.CyclicSurgery (HasSlope)

/-- **A coherent surface.** If a class onto the integers of a compact irreducible
manifold bounded by one torus kills a slope and not the torus, and the slope has a filling with
cyclic group, some connected two-sided π₁-injective surface does not separate, meets the torus in
the circles `z ^ d = c` of coordinates in which the slope is vertical, and has a collar, along
which a map to the circle in the class winds once, whose positive side is at each circle that on
which `z ^ d` turns forwards. -/
theorem exists_coherentSurface (hirr : IsIrreducible M)
    (T : BoundaryTori M 1) {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
    (hrank : ∀ a b : FundamentalGroup M (T.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      a ^ m * b ^ n ∈ commutator (FundamentalGroup M (T.torus 0 (1, 1))))
    {W : Type} [TopologicalSpace W]
    (hW : IsDehnFilling M (fun _ : Unit => range (T.torus 0)) (fun _ => T.curve 0 r.1 r.2) W)
    (x : W) [IsCyclic (FundamentalGroup W x)]
    {φ : FundamentalGroup M (T.torus 0 (1, 1)) →* Multiplicative ℤ} (hφ : Surjective φ)
    (hslope : φ (FundamentalGroup.map ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ (1, 1)
      (slopeClass r)) = 1)
    (hne : ∃ δ, φ (FundamentalGroup.map ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ (1, 1) δ) ≠ 1) :
    ∃ (E : Canon.TwoSidedCut M) (f : C(M, Circle)) (ψ : (Circle × Circle) ≃ₜ (Circle × Circle))
      (d : ℤ) (c : Circle), d ≠ 0 ∧
      (∀ z : Circle, (⟨fun u => ψ (z, u), by fun_prop⟩ : C(Circle, Circle × Circle)).Homotopic
        ⟨fun u => (u ^ r.1, u ^ r.2), by fun_prop⟩) ∧
      (∀ u, windingHom (f.comp ⟨fun z : Circle => T.torus 0 (ψ (z, u)),
          (T.isEmbedding 0).continuous.comp (by fun_prop)⟩) 1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Canon.circlePath)) =
          Multiplicative.ofAdd d) ∧
      Canon.IsSmoothTwoSidedSurface E.surface ∧ IsPathConnected E.surface ∧
      IsPreconnected E.surfaceᶜ ∧ Canon.IsPi1Injective E.surface ∧
      HasSlope (T.torus 0) r.1 r.2 E.surface ∧
      (∀ z u, T.torus 0 (ψ (z, u)) ∈ E.surface ↔ z ^ d = c) ∧
      windingHom f (T.torus 0 (1, 1)) = φ ∧
      (∀ s, ∀ t ∈ Icc (-1 : ℝ) 1, f (E.collar (s, t)) = Circle.exp (π * t)) ∧
      (∀ y ∉ E.surface, f y ≠ 1) ∧
      ∀ z u, z ^ d = c → ∀ᶠ θ in 𝓝 (0 : ℝ), ∃ s t,
        E.collar (s, t) = T.torus 0 (ψ (z * Circle.exp (θ / d), u)) ∧
          (0 < θ → 0 < t) ∧ (θ < 0 → t < 0) := by
  have : LocallyPathConnectedSpace M := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M)
  obtain ⟨Wm, _, _, _, _, _, j, ν, ψ, hν, -, hjψ, hψ⟩ := exists_fillingModel T hr hW x
  let τ : C(Circle × Circle, M) := ⟨T.torus 0, (T.isEmbedding 0).continuous⟩
  let τ' : C(Circle × Circle, M) := τ.comp (ψ : C(Circle × Circle, Circle × Circle))
  have hbd : ∀ y : M, y ∈ Canon.manifoldBoundary 3 M ↔ ∃ q, τ' q = y := fun y => by
    rw [Canon.manifoldBoundary_eq_boundary, ← T.iUnion_range, mem_iUnion]
    exact ⟨fun ⟨i, q, hq⟩ => ⟨ψ.symm q, by
      show T.torus 0 (ψ (ψ.symm q)) = y
      rw [ψ.apply_symm_apply, ← hq, Subsingleton.elim i 0]⟩, fun ⟨q, hq⟩ => ⟨0, ψ q, hq⟩⟩
  have hτ'e : IsClosedEmbedding τ' :=
    τ'.continuous.isClosedEmbedding ((T.isEmbedding 0).injective.comp ψ.injective)
  -- the map, a power of the first coordinate on the torus
  have hlocs : ∀ y : M, ∃ U : Set M, IsOpen U ∧ y ∈ U ∧ SimplyConnectedSpace U := fun y => by
    obtain ⟨U, -, hU, hyU, hs⟩ :=
      Canon.exists_isOpen_isSimplyConnected_subset (𝓡∂ 3) y _ Filter.univ_mem
    exact ⟨U, hU, hyU, hs.simplyConnectedSpace⟩
  obtain ⟨G₀, hG₀⟩ := Canon.exists_windingHom_eq hlocs (T.torus 0 (1, 1)) φ
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : C(Circle, ℝ), ∀ u, Circle.exp (θ₀ u) = G₀ (τ' (1, u)) := by
    have h1 : windingHom ((G₀.comp τ).comp (circlesCurve r.1 r.2)) 1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Canon.circlePath)) = 1 := by
      rw [← windingHom_slopeClass, Canon.windingHom_map]
      exact hG₀ ▸ hslope
    have hall : windingHom ((G₀.comp τ).comp (circlesCurve r.1 r.2)) 1 = 1 :=
      MonoidHom.ext fun γ => by
        obtain ⟨n, rfl⟩ := Canon.exists_zpow_circlePath γ
        exact (map_zpow _ _ n).trans ((congrArg (· ^ n) h1).trans (one_zpow n))
    have : LocallyPathConnectedSpace Circle :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
    obtain ⟨θ₁, hθ₁⟩ := Canon.exists_circleLift_of_windingHom_eq_one _ 1 hall
    refine Circle.exists_lift_of_nullhomotopic (G₀.comp (τ'.comp ⟨fun u => (1, u), by fun_prop⟩)) ?_
    have hn : ((G₀.comp τ).comp (circlesCurve r.1 r.2)).Nullhomotopic := by
      rw [show (G₀.comp τ).comp (circlesCurve r.1 r.2) =
        (⟨Circle.exp, Circle.exp.continuous⟩ : C(ℝ, Circle)).comp θ₁ from
          ContinuousMap.ext fun u => (hθ₁ u).symm]
      exact ((id_nullhomotopic ℝ).comp_left θ₁).comp_right _
    obtain ⟨a, ha⟩ := hn
    exact ⟨a, ((ContinuousMap.Homotopic.refl (G₀.comp τ)).comp (hψ 1)).trans ha⟩
  obtain ⟨d, θ, hθ⟩ := exists_zpow_mul_exp (G₀.comp τ') θ₀ hθ₀
  obtain ⟨Θ, hΘ⟩ := ContinuousMap.exists_extension hτ'e θ
  let G : C(M, Circle) := G₀ * ⟨fun y => Circle.exp (-Θ y), by fun_prop⟩
  have hGφ : windingHom G (T.torus 0 (1, 1)) = φ := by
    rw [Canon.windingHom_mul, Canon.windingHom_eq_one_of_lift
      ⟨fun y => Circle.exp (-Θ y), by fun_prop⟩ (-Θ) (fun y => rfl), mul_one, hG₀]
  have hGτ : ∀ q, G (τ' q) = q.1 ^ d := fun q => by
    show G₀ (τ' q) * Circle.exp (-Θ (τ' q)) = _
    rw [show G₀ (τ' q) = q.1 ^ d * Circle.exp (θ q) from hθ q,
      show Θ (τ' q) = θ q from DFunLike.congr_fun hΘ q, mul_assoc, ← Circle.exp_add,
      add_neg_cancel, Circle.exp_zero, mul_one]
  -- the map has no lift on the torus
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨δ, hδ⟩ := hne
    refine hδ ?_
    rw [← hGφ]
    refine (Canon.windingHom_map G τ (1, 1) δ).symm.trans ?_
    refine DFunLike.congr_fun (Canon.windingHom_eq_one_of_lift _ 0 (fun q => ?_) (1, 1)) δ
    obtain ⟨q, rfl⟩ := ψ.surjective q
    show Circle.exp 0 = G (τ' q)
    rw [hGτ, zpow_zero, Circle.exp_zero]
  have hno : ¬ ∃ L : M → ℝ, ContinuousOn L (Canon.manifoldBoundary 3 M) ∧
      ∀ y ∈ Canon.manifoldBoundary 3 M, Circle.exp (L y) = G y := by
    obtain ⟨δ, hδ⟩ := hne
    rintro ⟨L, hL, hLG⟩
    refine hδ ?_
    rw [← hGφ]
    refine (Canon.windingHom_map G τ (1, 1) δ).symm.trans ?_
    exact DFunLike.congr_fun (Canon.windingHom_eq_one_of_lift _
      ⟨fun q => L (T.torus 0 q), hL.comp_continuous (T.isEmbedding 0).continuous
        (T.mem_manifoldBoundary 0)⟩ (fun q => hLG _ (T.mem_manifoldBoundary 0 q)) (1, 1)) δ
  -- the strip and its height
  let P := hν.isOpenEmbedding.toOpenPartialHomeomorph ν
  let zc : M → Circle := fun y => (P.symm (j y)).1
  have hzτ : ∀ q, zc (τ' q) = q.1 := fun q => by
    show (P.symm (j (T.torus 0 (ψ (q.1, q.2))))).1 = q.1
    rw [hjψ, show ν (q.1, (q.2 : ℂ)) = P (q.1, (q.2 : ℂ)) from rfl, P.left_inv (by simp [P])]
  have hzs : ContMDiffOn (𝓡∂ 3) (𝓡 1) ∞ (fun y => zc y ^ d) (j ⁻¹' range ν) := by
    have hpow : ContMDiff (𝓡 1) (𝓡 1) ∞ fun w : Circle => w ^ d := by
      cases d with
      | ofNat m =>
        simpa using (contMDiff_pow m : ContMDiff (𝓡 1) (𝓡 1) ∞ fun w : Circle => w ^ m)
      | negSucc m =>
        simpa using (contMDiff_pow (m + 1) :
          ContMDiff (𝓡 1) (𝓡 1) ∞ fun w : Circle => w ^ (m + 1)).inv
    refine hpow.comp_contMDiffOn (fun y hy => ?_)
    obtain ⟨q, hq⟩ := hy
    have hloc' := hν.isLocalDiffeomorph q
    have hP : P.symm =ᶠ[𝓝 (ν q)] hloc'.localInverse := by
      filter_upwards [hloc'.localInverse_eventuallyEq_right,
        hν.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self q)] with w hw hw'
      conv_lhs => rw [← show ν (hloc'.localInverse w) = w from hw]
      exact P.left_inv (by simp [P])
    have h1 : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ P.symm (ν q) :=
      hloc'.localInverse_contMDiffAt.congr_of_eventuallyEq hP
    exact ((contMDiffAt_fst.comp (ν q) h1).comp_of_eq (hν.contMDiff_incl y)
      hq.symm).contMDiffWithinAt
  set U : Set M := j ⁻¹' range ν ∩ (fun y => ((zc y ^ d : Circle) : ℂ).re) ⁻¹' Ioi 0 ∩
    {y | 0 < (G y : ℂ).re} with hUdef
  have hU : IsOpen U := ((Complex.continuous_re.comp_continuousOn
    (continuous_subtype_val.comp_continuousOn hzs.continuousOn)).isOpen_inter_preimage
      (hν.isOpenEmbedding.isOpen_range.preimage j.continuous) isOpen_Ioi).inter
    (isOpen_lt continuous_const (by fun_prop))
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ)) :=
    contMDiff_coe_sphere (n := 1)
  let hgt : M → ℝ := fun y => ((zc y ^ d : Circle) : ℂ).im
  have hσ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ hgt U :=
    ((Complex.imCLM.contDiff.contMDiff (n := ∞)).comp_contMDiffOn
      (hcoe.comp_contMDiffOn hzs)).mono fun y hy => hy.1.1
  have hUτ : ∀ q, τ' q ∈ U ↔ 0 < ((q.1 ^ d : Circle) : ℂ).re := fun q => by
    simp only [hUdef, mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq, hzτ, hGτ]
    exact ⟨fun h => h.2, fun h => ⟨⟨⟨(q.1, (q.2 : ℂ)), (hjψ q.1 q.2).symm⟩, h⟩, h⟩⟩
  have hστ : ∀ q, hgt (τ' q) = ((q.1 ^ d : Circle) : ℂ).im := fun q => by simp only [hgt, hzτ]
  have hnorm : ∀ w : Circle, (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := fun w => by
    rw [sq, sq, ← Complex.normSq_apply]
    exact Circle.normSq_coe w
  have hσI : ∀ y ∈ U, hgt y ∈ Ioo (-1) 1 := fun y hy => by
    have h1 : 0 < ((zc y ^ d : Circle) : ℂ).re := hy.1.2
    have h2 := hnorm (zc y ^ d)
    constructor <;> nlinarith
  have hK : IsCompact {y ∈ U ∩ Canon.manifoldBoundary 3 M | |hgt y| ≤ 1 / 2} := by
    have hq : Continuous fun q : Circle × Circle => ((q.1 ^ d : Circle) : ℂ) :=
      continuous_subtype_val.comp
        ((continuous_fst : Continuous fun q : Circle × Circle => q.1).zpow d)
    convert ((isClosed_le (continuous_const (y := (0 : ℝ))) (Complex.continuous_re.comp hq)).inter
      (isClosed_le (continuous_abs.comp (Complex.continuous_im.comp hq))
        (continuous_const (y := (1 / 2 : ℝ))))).isCompact.image τ'.continuous using 1
    ext y
    constructor
    · rintro ⟨⟨hyU, hyb⟩, hy⟩
      obtain ⟨q, rfl⟩ := (hbd y).1 hyb
      exact ⟨q, ⟨((hUτ q).1 hyU).le, (congrArg abs (hστ q).symm).trans_le hy⟩, rfl⟩
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      refine ⟨⟨(hUτ q).2 ?_, (hbd _).2 ⟨q, rfl⟩⟩, (congrArg abs (hστ q)).trans_le hq2⟩
      have h2 := hnorm (q.1 ^ d)
      have h3 := abs_le.1 (show |((q.1 ^ d : Circle) : ℂ).im| ≤ 1 / 2 from hq2)
      refine lt_of_le_of_ne hq1 fun h => ?_
      rw [← h] at h2
      nlinarith
  have hcross : ∀ y ∈ U ∩ Canon.manifoldBoundary 3 M, |hgt y| < 1 / 2 → ∀ O : Set M, IsOpen O →
      y ∈ O → ∃ a ∈ O ∩ Canon.manifoldBoundary 3 M, ∃ b ∈ O ∩ Canon.manifoldBoundary 3 M,
        hgt a < hgt y ∧ hgt y < hgt b := by
    rintro y ⟨hyU, hyb⟩ - O hO hyO
    obtain ⟨⟨z, u⟩, rfl⟩ := (hbd y).1 hyb
    obtain ⟨α, hα⟩ := Circle.exp_surjective (z ^ d)
    let γ : ℝ → M := fun θ => τ' (z * Circle.exp (θ / d), u)
    have hγ : ∀ θ, hgt (γ θ) = Real.sin (α + θ) := fun θ => by
      rw [hστ, mul_zpow, ← hα, ← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ θ
        (Int.cast_ne_zero.2 hd), ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hcos : 0 < Real.cos α := by
      have h := (hUτ _).1 hyU
      rwa [← hα, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h
    have hγ0 : γ 0 = τ' (z, u) := by simp [γ]
    have hγc : Continuous γ := τ'.continuous.comp (by fun_prop)
    have hev : ∀ᶠ θ in 𝓝 (0 : ℝ), γ θ ∈ O ∧ 0 < Real.cos (α + θ) :=
      Filter.inter_mem (hγc.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hO.mem_nhds hyO))
        ((isOpen_lt continuous_const (Real.continuous_cos.comp
          (continuous_const.add continuous_id))).mem_nhds (by simpa using hcos))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hsin : StrictMonoOn (fun θ => Real.sin (α + θ)) (Ioo (-ε) ε) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _) (by fun_prop)
        (f' := fun θ => Real.cos (α + θ)) (fun θ _ => ?_) fun θ hθ => ?_
      · simpa using (((hasDerivAt_id θ).const_add α).sin).hasDerivWithinAt
      · rw [interior_Ioo] at hθ
        exact (hball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hθ)).2
    have hmem : ∀ θ ∈ Ioo (-ε) ε, γ θ ∈ O ∩ Canon.manifoldBoundary 3 M := fun θ hθ =>
      ⟨(hball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hθ)).1, (hbd _).2 ⟨_, rfl⟩⟩
    refine ⟨γ (-(ε / 2)), hmem _ ⟨by linarith, by linarith⟩, γ (ε / 2),
      hmem _ ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;>
      rw [← hγ0, hγ, hγ] <;>
      exact hsin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  -- the labels
  obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (G (T.torus 0 (1, 1)))
  let A : Circle.exp ⁻¹' {G (T.torus 0 (1, 1))} := ⟨a₀, ha₀⟩
  let hh : ℝ → ℝ → ℤ := fun o t => ⌊-t / (2 * π) + o⌋
  have hper : ∀ o t (k : ℤ), hh o (t + 2 * π * k) = hh o t - k := fun o t k => by
    show ⌊-(t + 2 * π * k) / (2 * π) + o⌋ = _
    rw [show -(t + 2 * π * k) / (2 * π) + o = -t / (2 * π) + o - k by field_simp; ring,
      Int.floor_sub_intCast]
  have hconst : ∀ o t, (∀ n : ℤ, -t / (2 * π) + o ≠ n) → ∀ᶠ s in 𝓝 t, hh o s = hh o t :=
    fun o t hn => by
      have hc : ContinuousAt (fun s : ℝ => -s / (2 * π) + o) t := by fun_prop
      filter_upwards [hc.preimage_mem_nhds (Ioo_mem_nhds
        (lt_of_le_of_ne (Int.floor_le _) fun h => hn _ h.symm)
        (Int.lt_floor_add_one (-t / (2 * π) + o)))] with s hs
      exact Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩
  obtain ⟨La, hLa⟩ := Canon.exists_labelling_liftEnd (G := G) A (hh (1 / 2)) (hper _) (W := U)
    fun y hy t ht => hconst _ t fun n hn => by
      have h : 0 < (G y : ℂ).re := hy.2
      rw [← ht, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        show t = π - (n : ℝ) * (2 * π) by field_simp at hn ⊢; linarith,
        Real.cos_sub_int_mul_two_pi, Real.cos_pi] at h
      linarith
  obtain ⟨Lb, hLb⟩ := Canon.exists_labelling_liftEnd (G := G) A (hh (-(1 / 2))) (hper _) (W := U)
    fun y hy t ht => hconst _ t fun n hn => by
      have h : 0 < (G y : ℂ).re := hy.2
      rw [← ht, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        show t = π - ((n + 1 : ℤ) : ℝ) * (2 * π) by push_cast; field_simp at hn ⊢; linarith,
        Real.cos_sub_int_mul_two_pi, Real.cos_pi] at h
      linarith
  obtain ⟨L₀, hL₀⟩ := Canon.exists_labelling_liftEnd (G := G) A (hh 0) (hper _)
    (W := Canon.manifoldBoundary 3 M \ {y ∈ U | hgt y = 0})
    fun y hy t ht => hconst _ t fun n hn => by
      obtain ⟨q, rfl⟩ := (hbd y).1 hy.1
      have h1 : q.1 ^ d = 1 := by
        rw [← hGτ, ← ht, show t = ((-n : ℤ) : ℝ) * (2 * π) by
          push_cast; field_simp at hn ⊢; linarith, Circle.exp_int_mul_two_pi]
      exact hy.2 ⟨(hUτ q).2 (by simp [h1]), by simp [hστ, h1]⟩
  let : MulAction (FundamentalGroup M (T.torus 0 (1, 1))) ℤ :=
    MulAction.compHom ℤ (windingHom G (T.torus 0 (1, 1)))
  have hsmul : ∀ (g : FundamentalGroup M (T.torus 0 (1, 1))) (n : ℤ),
      g • n = (windingHom G (T.torus 0 (1, 1)) g).toAdd + n := fun _ _ => rfl
  obtain ⟨s₀, hs₀, S, hS, htr, hinj, -, Lc, -, -⟩ :=
    Canon.exists_dualSurface (M := M) (x₀ := T.torus 0 (1, 1))
      (fun S hS y _ hy =>
        (hirr.toOther (.ofOther Canon.isTopologicalManifoldWithBoundary_of_chartedSpace)).2
          _ hy (hS.component y).isTwoSided)
      Canon.isTree_intLine
      (fun g a b h => by
        rw [Canon.intLine_adj_iff] at h ⊢
        rw [hsmul, hsmul]
        omega)
      (pos := fun u v : ℤ => u = v + 1)
      (fun g u v => by rw [hsmul, hsmul]; omega)
      (fun u v h => by rw [Canon.intLine_adj_iff] at h; omega)
      hU hσ hσI (by norm_num : (0 : ℝ) < 1 / 2) hK hcross La Lb
      (fun y hy p => by
        rw [hLa, hLb, Canon.intLine_adj_iff]
        have : hh (1 / 2) (Canon.liftEnd G A p) = hh (-(1 / 2)) (Canon.liftEnd G A p) + 1 := by
          simp only [hh]
          rw [show -Canon.liftEnd G A p / (2 * π) + 1 / 2 =
            -Canon.liftEnd G A p / (2 * π) + -(1 / 2) + 1 by ring, Int.floor_add_one]
        omega)
      L₀
      (fun y hy₀ hy hneg p => by
        obtain ⟨q, rfl⟩ := (hbd y).1 hy₀.1
        rw [hL₀, hLa]
        exact (floor_neg_div_eq_of_exp_eq ((hUτ q).1 hy)
          ((Canon.exp_liftEnd A p).trans (hGτ q))).1 (hστ q ▸ hneg))
      (fun y hy₀ hy hpos p => by
        obtain ⟨q, rfl⟩ := (hbd y).1 hy₀.1
        rw [hL₀, hLb]
        exact (floor_neg_div_eq_of_exp_eq ((hUτ q).1 hy)
          ((Canon.exp_liftEnd A p).trans (hGτ q))).2 (hστ q ▸ hpos))
  -- the component
  obtain ⟨E, ⟨a, ha, hE⟩, hCs, hconn, hpre⟩ :=
    exists_component_preconnected_compl hS G
      (show Canon.Labelling (fun (g : FundamentalGroup M (T.torus 0 (1, 1))) (n : ℤ) =>
        (windingHom G (T.torus 0 (1, 1)) g).toAdd + n) Sᶜ from Lc) hno
  have hCne : E.surface.Nonempty := hconn.nonempty
  have hCsub : E.surface ⊆ S := hE ▸ connectedComponentIn_subset S a
  -- the collapse, with the given class
  obtain ⟨E', f, hE', hfφ, hfc, hf1⟩ := exists_collapse_eq hrank hφ E hCne hpre
  rw [← hE'] at hCsub hCs hCne hconn hpre
  obtain ⟨Θd, hΘd⟩ := Canon.exists_circleLift_of_windingHom_eq_one (f * G⁻¹) (T.torus 0 (1, 1))
    (by rw [Canon.windingHom_mul, Canon.windingHom_inv, hfφ, hGφ, mul_inv_cancel])
  have hfG : ∀ y, f y = G y * Circle.exp (Θd y) := fun y => by
    rw [hΘd]
    show f y = G y * (f y * (G y)⁻¹)
    rw [mul_comm (f y), mul_inv_cancel_left]
  -- the value
  set c := Circle.exp (Real.arcsin s₀) with hc
  have hmem : ∀ z u, τ' (z, u) ∈ E'.surface → z ^ d = c := fun z u h => by
    obtain ⟨⟨hU', -⟩, hs'⟩ := htr.le ⟨hCsub h, (hbd _).2 ⟨_, rfl⟩⟩
    have hre := (hUτ _).1 hU'
    rw [hστ] at hs'
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hs₀
    have hsin : Real.sin (Real.arcsin s₀) = s₀ := Real.sin_arcsin (by linarith) (by linarith)
    have hcos : 0 < Real.cos (Real.arcsin s₀) := by
      rw [Real.cos_arcsin]
      exact Real.sqrt_pos.2 (by nlinarith)
    have h1 : (c : ℂ).im = ((z ^ d : Circle) : ℂ).im := by
      rw [hc, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hsin]
      exact hs'.symm
    have h2 : 0 < (c : ℂ).re := by
      rw [hc, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact hcos
    have h3 := hnorm c
    have h4 := hnorm (z ^ d)
    rw [h1] at h3
    exact Circle.ext (Complex.ext
      ((sq_eq_sq₀ hre.le h2.le).1 (by linarith)) h1.symm)
  have hsides := mem_and_side_of_lift E' f hfc hf1 τ' hd Θd (fun q => by rw [hfG, hGτ]) hmem
  refine ⟨E', f, ψ, d, c, hd, hψ, fun u => ?_, hCs, hconn, hpre,
    by rw [hE', hE]; exact hinj.connectedComponentIn a,
    hasSlope_of_levels hψ hd hmem, fun z u => ⟨hmem z u, fun hz => (hsides z u hz).1⟩, hfφ,
    hfc, hf1, fun z u hz => (hsides z u hz).2⟩
  -- the degree along the horizontal circle
  refine Canon.windingHom_of_lift _ Canon.circlePath
    ⟨fun s => (d : ℝ) * (2 * π * (s : ℝ)) + Θd (τ' (Circle.exp (2 * π * (s : ℝ)), u)),
      by fun_prop⟩ (fun s => ?_) ?_
  · show Circle.exp ((d : ℝ) * (2 * π * (s : ℝ)) + _) = f (τ' (Circle.exp (2 * π * (s : ℝ)), u))
    rw [hfG, hGτ, Circle.exp_add, ← Circle.exp_zsmul, zsmul_eq_mul]
  · simp
    ring

end Manifold3.CyclicSurgery

end
