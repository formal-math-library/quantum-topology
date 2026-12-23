/-
The first homology of the complement of the cores of disjoint open solid tori.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.LoopWinding
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.SingularHomology.ZerothHomologyMap
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Removing cores of solid tori and the first homology

Let `c i : Circle × ball 0 1 → X` be disjoint open embeddings into an open set `S`, each with
its core removed.  By the Mayer–Vietoris sequence the first homology of what is left surjects
onto that of `S`, and the kernel is spanned by the meridians.

## Main definitions

* `FiniteTypeFoundations.circuit`: the class of a map of the circle.

## Main results

* `FiniteTypeFoundations.circuit_circle`: a self-map of the circle multiplies by its degree.
* `FiniteTypeFoundations.surjective_incl_compl_cores`: the complement of the cores carries the
  first homology.
* `FiniteTypeFoundations.exists_eq_sum_meridians`: the kernel is spanned by the meridians.
-/

open Set Metric Topology CategoryTheory AlgebraicTopology SingularHomology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class in first homology of a map of the circle. -/
def circuit (ℓ : C(Circle, X)) : integralH1 X :=
  integralH1.map ℓ (loopClassInt (Circle.loop 0 1))

/-- The class of a map of the circle is natural. -/
theorem map_circuit (φ : C(X, Y)) (ℓ : C(Circle, X)) :
    integralH1.map φ (circuit ℓ) = circuit (φ.comp ℓ) :=
  (integralH1.map_comp_apply φ ℓ _).symm

/-- Homotopic maps of the circle have one class. -/
theorem circuit_eq_of_homotopic {ℓ ℓ' : C(Circle, X)} (h : ℓ.Homotopic ℓ') :
    circuit ℓ = circuit ℓ' := by
  rw [circuit, circuit, integralH1.map_eq_of_homotopic h]

/-- A map of the circle which is homotopic to a constant has the class zero. -/
theorem circuit_eq_zero {ℓ : C(Circle, X)} (x : X)
    (h : ℓ.Homotopic (ContinuousMap.const Circle x)) : circuit ℓ = 0 := by
  rw [circuit, integralH1.map_eq_zero_of_homotopic_const h]
  rfl

/-- The class of a self-map of the circle is counted by its degree. -/
theorem circleHomologyOneEquiv_circuit (f : C(Circle, Circle)) :
    Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (circuit f) =
      Circle.degree f := by
  have h : circuit f = loopClassInt ((Circle.loop 0 1).map f.continuous) :=
    firstHomologyMap_loopClassInt f _
  rw [h]
  erw [Hurewicz.circleHomologyOneEquiv_loopClass]
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  have h1 : Circle.fundamentalGroupEquiv (f (Circle.exp 0))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((Circle.loop 0 1).map f.continuous))) = Multiplicative.ofAdd (Circle.degree f) := by
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff _
      ⟨fun t : I => F ((t : ℝ) * (2 * Real.pi)), by fun_prop⟩ (fun t => ?_) _).2 ?_
    · show Circle.exp (F _) = f (Circle.loop 0 1 t)
      rw [hF]
      simp [Circle.loop]
    · show F ((1 : ℝ) * (2 * Real.pi)) = F ((0 : ℝ) * (2 * Real.pi)) + _
      have h2 := Circle.lift_add_two_pi F.continuous hF 0
      rw [one_mul, zero_mul]
      rwa [zero_add] at h2
  rw [h1]
  simp

/-- The identity of the circle generates. -/
theorem exists_eq_zsmul_circuit (x : integralH1 Circle) :
    ∃ n : ℤ, x = n • circuit (ContinuousMap.id Circle) := by
  refine ⟨Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x, ?_⟩
  apply (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))).injective
  rw [map_zsmul]
  erw [circleHomologyOneEquiv_circuit]
  rw [Circle.degree_id]
  simp

/-- The class of a self-map of the circle is its degree times the class of the identity. -/
theorem circuit_circle (f : C(Circle, Circle)) :
    circuit f = Circle.degree f • circuit (ContinuousMap.id Circle) := by
  apply (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))).injective
  rw [map_zsmul]
  erw [circleHomologyOneEquiv_circuit, circleHomologyOneEquiv_circuit]
  rw [Circle.degree_id]
  simp

/-- The class of the identity of the circle has infinite order. -/
theorem eq_zero_of_zsmul_circuit_eq_zero {n : ℤ}
    (h : n • circuit (ContinuousMap.id Circle) = 0) : n = 0 := by
  have h1 := congrArg (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))) h
  rw [map_zsmul, map_zero] at h1
  erw [circleHomologyOneEquiv_circuit] at h1
  simpa [Circle.degree_id] using h1

/-- A map of the circle run backwards has the opposite class. -/
theorem circuit_comp_inv (ℓ : C(Circle, X)) :
    circuit (ℓ.comp (Circle.zpowMap (-1))) = -circuit ℓ := by
  rw [← map_circuit, circuit_circle, map_zsmul, map_circuit, ContinuousMap.comp_id]
  rw [show Circle.degree (Circle.zpowMap (-1)) = -1 from Circle.degree_zpow (-1)]
  exact neg_one_zsmul _

/-- The two coordinate circles generate the first homology of the torus. -/
theorem exists_eq_torus (x : integralH1 (Circle × Circle)) :
    ∃ a b : ℤ, x = a • circuit ⟨fun z => (z, Circle.exp 0), by fun_prop⟩ +
      b • circuit ⟨fun z => (Circle.exp 0, z), by fun_prop⟩ := by
  obtain ⟨γ, rfl⟩ := TubeCores.exists_loopClass_eq (Circle.exp 0, Circle.exp 0) x
  set e := FundamentalGroup.torusEquiv (Circle.exp 0) (Circle.exp 0) with he
  refine ⟨(e γ).1.toAdd, (e γ).2.toAdd, ?_⟩
  let p (k l : ℤ) : FundamentalGroup (Circle × Circle) (Circle.exp 0, Circle.exp 0) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.torusLoop 0 0 k l))
  have hp : ∀ k l, e (p k l) = (Multiplicative.ofAdd k, Multiplicative.ofAdd l) :=
    FundamentalGroup.torusEquiv_torusLoop 0 0
  have hγ : γ = p 1 0 ^ (e γ).1.toAdd * p 0 1 ^ (e γ).2.toAdd := by
    apply e.injective
    rw [map_mul, map_zpow, map_zpow, hp, hp]
    ext <;> simp [← ofAdd_zsmul]
  have h1 : loopClassInt (FundamentalGroup.torusLoop 0 0 1 0) =
      circuit ⟨fun z => (z, Circle.exp 0), by fun_prop⟩ := by
    rw [circuit]
    refine Eq.trans ?_ (firstHomologyMap_loopClassInt _ _).symm
    congr 1
    ext t <;> simp [FundamentalGroup.torusLoop_apply, Circle.loop]
  have h2 : loopClassInt (FundamentalGroup.torusLoop 0 0 0 1) =
      circuit ⟨fun z => (Circle.exp 0, z), by fun_prop⟩ := by
    rw [circuit]
    refine Eq.trans ?_ (firstHomologyMap_loopClassInt _ _).symm
    congr 1
    ext t <;> simp [FundamentalGroup.torusLoop_apply, Circle.loop]
  rw [← h1, ← h2]
  conv_lhs => rw [hγ, ofMul_mul, ofMul_zpow, ofMul_zpow, map_add, map_zsmul, map_zsmul]

/-- A map out of a path connected space is injective on homology in degree zero. -/
theorem injective_map_zero [PathConnectedSpace X] (φ : C(X, Y)) :
    Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom φ)).hom := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h := mapDomain_singularHomologyZeroLinearEquiv_map (ModuleCat.of ℤ (ULift.{0} ℤ)) φ
    (fun _ => PUnit.unit.{1}) (fun _ => PUnit.unit.{1}) (fun _ => rfl) z
  rw [hz, map_zero, Finsupp.mapDomain_zero] at h
  apply (singularHomologyZeroLinearEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) X).injective
  rw [map_zero]
  exact Finsupp.mapDomain_injective (fun a b _ => Subsingleton.elim a b)
    (h.symm.trans Finsupp.mapDomain_zero.symm)

/-! ### One solid torus -/

/-- Half of a point of the circle, in the open disc. -/
def halfCircle : C(Circle, ball (0 : ℂ) 1) :=
  ⟨fun z => ⟨(1 / 2 : ℂ) * z, by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe]
    norm_num⟩, by fun_prop⟩

/-- Half of a point of the circle is off the centre. -/
theorem halfCircle_ne_zero (z : Circle) : (halfCircle z : ℂ) ≠ 0 :=
  mul_ne_zero (by norm_num) z.coe_ne_zero

variable {K S : Set X} {c : Circle × ball (0 : ℂ) 1 → X} (hS : IsOpen S) (hK : IsClosed K)
  (hc : IsOpenEmbedding c) (hcS : range c ⊆ S) (hcK : ∀ p, c p ∈ K ↔ (p.2 : ℂ) = 0)
  (hKc : K ⊆ range c)

include hS hK hc hcS hKc in
/-- The square of the complement of one core and of its solid torus. -/
theorem isCoverSquare_core : IsCoverSquare (range c \ K) (S \ K) (range c) S :=
  ⟨hS.sdiff hK, hc.isOpen_range, by
    ext y
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hcS h.1, h.2⟩, h.1⟩⟩, by
    ext y
    refine ⟨fun h => h.elim And.left fun hy => hcS hy, fun hy => ?_⟩
    exact (em (y ∈ K)).elim (fun h => Or.inr (hKc h)) fun h => Or.inl ⟨hy, h⟩⟩

include hc hcK in
/-- The punctured solid torus has the homology of the torus at the radius one half. -/
theorem exists_torus_punctured :
    ∃ q : C(Circle × Circle, ↥(range c \ K)),
      (∀ p, (q p : X) = c (p.1, halfCircle p.2)) ∧ Function.Surjective (integralH1.map q) := by
  let q : C(Circle × Circle, ↥(range c \ K)) :=
    ⟨fun p => ⟨c (p.1, halfCircle p.2), mem_range_self _,
      fun h => halfCircle_ne_zero _ ((hcK _).1 h)⟩,
      (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  refine ⟨q, fun p => rfl, ?_⟩
  let e : C(↥(range c \ K), Circle × ball (0 : ℂ) 1) :=
    ⟨fun y => hc.isEmbedding.toHomeomorph.symm ⟨y.1, y.2.1⟩,
      hc.isEmbedding.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hce : ∀ y, c (e y) = y.1 := fun y =>
    congrArg Subtype.val (hc.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.1, y.2.1⟩)
  have h0 : ∀ y, ((e y).2 : ℂ) ≠ 0 := fun y h => y.2.2 (hce y ▸ (hcK _).2 h)
  let r : C(↥(range c \ K), Circle × Circle) :=
    ⟨fun y => ((e y).1, ⟨(‖((e y).2 : ℂ)‖⁻¹ : ℝ) • ((e y).2 : ℂ), mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 y))])⟩),
      (by fun_prop : Continuous fun y => (e y).1).prodMk ((Continuous.smul
        ((show Continuous fun y => ‖((e y).2 : ℂ)‖ by fun_prop).inv₀
          fun y => norm_ne_zero_iff.2 (h0 y)) (by fun_prop)).subtype_mk _)⟩
  let ρ : I × ↥(range c \ K) → ℝ := fun a =>
    (1 - (a.1 : ℝ)) * (‖((e a.2).2 : ℂ)‖⁻¹ / 2) + a.1
  have hρc : Continuous ρ := by
    have := (show Continuous fun a : I × ↥(range c \ K) => ‖((e a.2).2 : ℂ)‖ by fun_prop).inv₀
      fun a => norm_ne_zero_iff.2 (h0 a.2)
    have h1 : Continuous fun a : I × ↥(range c \ K) => (a.1 : ℝ) := by fun_prop
    exact ((continuous_const.sub h1).mul (this.div_const 2)).add h1
  have hρ : ∀ a, 0 < ρ a ∧ ρ a * ‖((e a.2).2 : ℂ)‖ < 1 := fun a => by
    have hn := norm_pos_iff.2 (h0 a.2)
    have hlt : ‖((e a.2).2 : ℂ)‖ < 1 := mem_ball_zero_iff.1 (e a.2).2.2
    have hi := inv_pos.2 hn
    have h1 := mul_inv_cancel₀ hn.ne'
    constructor
    · rcases a.1.2.2.lt_or_eq with h | h
      · simp only [ρ]
        nlinarith [a.1.2.1]
      · simp only [ρ, h]
        norm_num
    · have h2 : ρ a * ‖((e a.2).2 : ℂ)‖ = (1 - (a.1 : ℝ)) / 2 + a.1 * ‖((e a.2).2 : ℂ)‖ := by
        simp only [ρ]
        field_simp
      rw [h2]
      nlinarith [a.1.2.1, a.1.2.2]
  have hb : ∀ a, ρ a • ((e a.2).2 : ℂ) ∈ ball (0 : ℂ) 1 := fun a => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hρ a).1.le]
    exact (hρ a).2
  let P : C(I × ↥(range c \ K), Circle × ball (0 : ℂ) 1) :=
    ⟨fun a => ((e a.2).1, ⟨ρ a • ((e a.2).2 : ℂ), hb a⟩),
      (by fun_prop : Continuous fun a : I × ↥(range c \ K) => (e a.2).1).prodMk
        ((show Continuous fun a : I × ↥(range c \ K) => ρ a • ((e a.2).2 : ℂ) from
          hρc.smul (by fun_prop)).subtype_mk hb)⟩
  refine integralH1.surjective_map_of_comp_homotopic_id (g := r)
    ⟨⟨⟨fun a => ⟨c (P a), mem_range_self _,
      fun h => smul_ne_zero (hρ a).1.ne' (h0 a.2) ((hcK _).1 h)⟩,
      (hc.continuous.comp P.continuous).subtype_mk _⟩, fun y => Subtype.ext ?_,
      fun y => Subtype.ext ?_⟩⟩
  · show c (P (0, y)) = c ((r y).1, halfCircle (r y).2)
    refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
    show ρ (0, y) • ((e y).2 : ℂ) = (1 / 2 : ℂ) * ((‖((e y).2 : ℂ)‖⁻¹ : ℝ) • ((e y).2 : ℂ))
    simp only [ρ, Complex.real_smul]
    push_cast
    simp
    ring
  · show c (P (1, y)) = y.1
    rw [← hce y]
    refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
    show ρ (1, y) • ((e y).2 : ℂ) = _
    simp [ρ]

include hS hK hc hcS hcK hKc in
/-- **The complement of one core carries the first homology.** -/
theorem surjective_incl_core :
    Function.Surjective (integralH1.map
      (restrictPair (ContinuousMap.id X) (show MapsTo id (S \ K) S from fun _ h => h.1))) := by
  intro x
  let M := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hsq := isCoverSquare_core hS hK hc hcS hKc
  obtain ⟨q, hq, -⟩ := exists_torus_punctured hc hcK
  -- the punctured solid torus is path connected
  have : PathConnectedSpace ↥(range c \ K) := by
    have h1 : IsPathConnected ({w : ball (0 : ℂ) 1 | (w : ℂ) ≠ 0}) := by
      have h2 : {w : ball (0 : ℂ) 1 | (w : ℂ) ≠ 0} =
          range fun p : Circle × Ioo (0 : ℝ) 1 => (⟨(p.2 : ℂ) * p.1, by
            rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
              Real.norm_of_nonneg p.2.2.1.le]
            exact p.2.2.2⟩ : ball (0 : ℂ) 1) := by
        ext w
        constructor
        · intro hw
          refine ⟨(Circle.exp (w : ℂ).arg, ⟨‖(w : ℂ)‖, norm_pos_iff.2 hw,
            mem_ball_zero_iff.1 w.2⟩), Subtype.ext ?_⟩
          simp [Circle.coe_exp]
        · rintro ⟨p, rfl⟩
          exact mul_ne_zero (Complex.ofReal_ne_zero.2 p.2.2.1.ne') p.1.coe_ne_zero
      have : PathConnectedSpace (Ioo (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.1
        ((convex_Ioo 0 1).isPathConnected ⟨1 / 2, by norm_num⟩)
      rw [h2]
      exact isPathConnected_range (by fun_prop)
    have h3 : range c \ K = c '' (univ ×ˢ {w : ball (0 : ℂ) 1 | (w : ℂ) ≠ 0}) := by
      ext y
      constructor
      · rintro ⟨⟨p, rfl⟩, hy⟩
        exact ⟨p, ⟨trivial, fun h => hy ((hcK p).2 h)⟩, rfl⟩
      · rintro ⟨p, ⟨-, hp⟩, rfl⟩
        exact ⟨mem_range_self p, fun h => hp ((hcK p).1 h)⟩
    rw [← isPathConnected_iff_pathConnectedSpace, h3]
    exact ((pathConnectedSpace_iff_univ.1 inferInstance).prod h1).image hc.continuous
  have hbd : hsq.bd M 0 x = 0 :=
    injective_map_zero (restrictPair (ContinuousMap.id X) hsq.subset_right)
      ((hsq.incl_right_bd M 0 x).trans (map_zero _).symm)
  obtain ⟨u, v, huv⟩ := (hsq.bd_eq_zero_iff M 0 x).1 hbd
  -- the solid torus retracts on a parallel
  let e : C(range c, Circle × ball (0 : ℂ) 1) := hc.isEmbedding.toHomeomorph.symm
  have hce : ∀ y, c (e y) = y.1 := fun y =>
    congrArg Subtype.val (hc.isEmbedding.toHomeomorph.apply_symm_apply y)
  let s : C(Circle, range c) :=
    ⟨fun z => ⟨c (z, halfCircle (Circle.exp 0)), mem_range_self _⟩,
      (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  let p : C(range c, Circle) := ⟨fun y => (e y).1, by fun_prop⟩
  have hhom : (s.comp p).Homotopic (ContinuousMap.id _) := by
    have hd : ∀ a : I × range c,
        (1 - (a.1 : ℝ)) • (halfCircle (Circle.exp 0) : ℂ) + (a.1 : ℝ) • ((e a.2).2 : ℂ) ∈
          ball (0 : ℂ) 1 := fun a =>
      (convex_ball _ _) (halfCircle _).2 (e a.2).2.2 (by linarith [a.1.2.2]) a.1.2.1 (by ring)
    refine ⟨⟨⟨fun a => ⟨c ((e a.2).1, ⟨_, hd a⟩), mem_range_self _⟩,
      (hc.continuous.comp (by fun_prop)).subtype_mk _⟩, fun y => Subtype.ext ?_,
      fun y => Subtype.ext ?_⟩⟩
    · show c _ = c _
      simp [p]
    · show c _ = y.1
      rw [← hce y]
      simp
  obtain ⟨w, rfl⟩ := integralH1.surjective_map_of_comp_homotopic_id hhom v
  let t : C(Circle, ↥(S \ K)) := (restrictPair (ContinuousMap.id X) hsq.subset_left).comp
    (q.comp ⟨fun z => (z, Circle.exp 0), by fun_prop⟩)
  refine ⟨u - integralH1.map t w, ?_⟩
  rw [map_sub, ← integralH1.map_comp_apply, ← huv]
  refine congrArg₂ (· - ·) rfl ?_
  refine Eq.trans ?_ (integralH1.map_comp_apply
    (restrictPair (ContinuousMap.id X) hsq.right_subset) s w)
  congr 2
  ext z
  exact hq _

include hS hK hc hcS hcK hKc in
/-- **The classes which die when one core is filled in are multiples of the meridian.** -/
theorem exists_eq_zsmul_meridian (m : C(Circle, ↥(S \ K)))
    (hm : ∀ z, (m z : X) = c (1, halfCircle z)) (u : integralH1 ↥(S \ K))
    (h : integralH1.map (restrictPair (ContinuousMap.id X)
      (show MapsTo id (S \ K) S from fun _ hy => hy.1)) u = 0) :
    ∃ n : ℤ, u = n • circuit m := by
  let M := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hsq := isCoverSquare_core hS hK hc hcS hKc
  obtain ⟨q, hq, hqs⟩ := exists_torus_punctured hc hcK
  obtain ⟨z, hzu, hz0⟩ := (hsq.incl_eq_incl_iff M 1 u 0).1 (h.trans (map_zero _).symm)
  obtain ⟨y, rfl⟩ := hqs z
  obtain ⟨a, b, rfl⟩ := exists_eq_torus y
  let jA : C(↥(range c \ K), ↥(S \ K)) := restrictPair (ContinuousMap.id X) hsq.subset_left
  let jV : C(↥(range c \ K), range c) := restrictPair (ContinuousMap.id X) hsq.subset_right
  change integralH1.map jA _ = u at hzu
  change integralH1.map jV _ = 0 at hz0
  let e : C(range c, Circle × ball (0 : ℂ) 1) := hc.isEmbedding.toHomeomorph.symm
  have he : ∀ p, e ⟨c p, mem_range_self p⟩ = p := fun p =>
    hc.isEmbedding.toHomeomorph.symm_apply_apply p
  let pr : C(range c, Circle) := ⟨fun y => (e y).1, by fun_prop⟩
  have hpq : ∀ p, pr (jV (q p)) = p.1 := fun p => by
    have : jV (q p) = ⟨c (p.1, halfCircle p.2), mem_range_self _⟩ := Subtype.ext (hq p)
    show (e (jV (q p))).1 = _
    rw [this, he]
  have ha : a = 0 := by
    apply eq_zero_of_zsmul_circuit_eq_zero
    have h2 := congrArg (integralH1.map pr) hz0
    rw [(integralH1.map pr).map_zero] at h2
    simp only [map_add, map_zsmul, map_circuit] at h2
    rw [circuit_eq_zero (Circle.exp 0) (ℓ := pr.comp (jV.comp (q.comp
      ⟨fun z => (Circle.exp 0, z), by fun_prop⟩))) (by
        rw [show pr.comp (jV.comp (q.comp ⟨fun z => (Circle.exp 0, z), by fun_prop⟩)) =
          ContinuousMap.const Circle (Circle.exp 0) from ContinuousMap.ext fun z => hpq _])] at h2
    rw [show pr.comp (jV.comp (q.comp ⟨fun z => (z, Circle.exp 0), by fun_prop⟩)) =
      ContinuousMap.id Circle from ContinuousMap.ext fun z => hpq _] at h2
    refine Eq.trans ?_ h2
    erw [zsmul_zero, add_zero]
  refine ⟨b, ?_⟩
  rw [← hzu, ha]
  simp only [map_zsmul, map_circuit, zero_smul, zero_add]
  congr 2
  ext z
  show (q (Circle.exp 0, z) : X) = m z
  rw [hq, hm, Circle.exp_zero]

omit [TopologicalSpace Y] in
/-- Removing one more core. -/
theorem sdiff_biUnion_insert {ι : Type} [DecidableEq ι] (S : Set Y) (K : ι → Set Y) (j : ι)
    (s : Finset ι) : S \ ⋃ i ∈ insert j s, K i = (S \ ⋃ i ∈ s, K i) \ K j := by
  rw [Finset.set_biUnion_insert, union_comm, sdiff_sdiff]

/-! ### Finitely many solid tori -/

variable {ι : Type} [Finite ι] {T : Set X} {L : ι → Set X}
  {d : ι → Circle × ball (0 : ℂ) 1 → X} (hT : IsOpen T) (hL : ∀ i, IsClosed (L i))
  (hd : ∀ i, IsOpenEmbedding (d i))
  (hdd : Pairwise (Function.onFun Disjoint fun i => range (d i))) (hdT : ∀ i, range (d i) ⊆ T)
  (hdL : ∀ i p, d i p ∈ L i ↔ (p.2 : ℂ) = 0) (hLd : ∀ i, L i ⊆ range (d i))

omit [Finite ι] in
include hT hL in
/-- The complement of some of the cores is open. -/
theorem isOpen_sdiff_cores (s : Finset ι) : IsOpen (T \ ⋃ i ∈ s, L i) :=
  hT.sdiff ((s.finite_toSet).isClosed_biUnion fun i _ => hL i)

omit [TopologicalSpace X] [Finite ι] in
include hdd hdT hLd in
/-- A solid torus lies in the complement of the other cores. -/
theorem range_subset_sdiff_cores {j : ι} {s : Finset ι} (hj : j ∉ s) :
    range (d j) ⊆ T \ ⋃ i ∈ s, L i := fun _ hy =>
  ⟨hdT j hy, fun h => by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (hdd fun h : i = j => hj (h ▸ hi)) (hLd i hyi) hy⟩

include hT hL hd hdd hdT hdL hLd in
/-- **The complement of the cores carries the first homology.** -/
theorem surjective_incl_compl_cores {A : Set X} (hA : A = T \ ⋃ i, L i) (hAT : MapsTo id A T) :
    Function.Surjective (integralH1.map (restrictPair (ContinuousMap.id X) hAT)) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ (s : Finset ι) (A : Set X) (_ : A = T \ ⋃ i ∈ s, L i) (hAT : MapsTo id A T),
      Function.Surjective (integralH1.map (restrictPair (ContinuousMap.id X) hAT)) by
    exact h Finset.univ A (by simp [hA]) hAT
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A hA hAT
    obtain rfl : A = T := by simpa using hA
    have : restrictPair (ContinuousMap.id X) hAT = ContinuousMap.id _ := rfl
    rw [this, integralH1.map_id]
    exact Function.surjective_id
  | insert j s hj ih =>
    intro A hA hAT x
    rw [sdiff_biUnion_insert] at hA
    subst hA
    let i₀ : C(↥((T \ ⋃ i ∈ s, L i) \ L j), ↥(T \ ⋃ i ∈ s, L i)) :=
      restrictPair (ContinuousMap.id X) fun _ h => h.1
    let i₁ : C(↥(T \ ⋃ i ∈ s, L i), T) := restrictPair (ContinuousMap.id X) fun _ h => h.1
    obtain ⟨y, hy⟩ := ih _ rfl (fun _ h => h.1) x
    obtain ⟨z, hz⟩ := surjective_incl_core (isOpen_sdiff_cores hT hL s) (hL j) (hd j)
      (range_subset_sdiff_cores hdd hdT hLd hj) (hdL j) (hLd j) y
    refine ⟨z, ?_⟩
    have e : restrictPair (ContinuousMap.id X) hAT = i₁.comp i₀ := rfl
    have hy' : integralH1.map i₁ y = x := hy
    have hz' : integralH1.map i₀ z = y := hz
    rw [e, integralH1.map_comp_apply, hz', hy']

omit [Finite ι] in
include hT hL hd hdd hdT hdL hLd in
/-- **The classes which die when the cores are filled in are sums of meridians.** -/
theorem exists_eq_sum_meridians [Fintype ι] {A : Set X} (hA : A = T \ ⋃ i, L i)
    (hAT : MapsTo id A T) (m : ι → C(Circle, A))
    (hm : ∀ i z, (m i z : X) = d i (1, halfCircle z)) (u : integralH1 A)
    (h : integralH1.map (restrictPair (ContinuousMap.id X) hAT) u = 0) :
    ∃ n : ι → ℤ, u = ∑ i, n i • circuit (m i) := by
  classical
  suffices H : ∀ (s : Finset ι) (A : Set X) (_ : A = T \ ⋃ i ∈ s, L i) (hAT : MapsTo id A T)
      (m : ι → C(Circle, A)), (∀ i ∈ s, ∀ z, (m i z : X) = d i (1, halfCircle z)) →
      ∀ u : integralH1 A, integralH1.map (restrictPair (ContinuousMap.id X) hAT) u = 0 →
      ∃ n : ι → ℤ, u = ∑ i ∈ s, n i • circuit (m i) by
    obtain ⟨n, hn⟩ := H Finset.univ A (by simp [hA]) hAT m (fun i _ => hm i) u h
    exact ⟨n, hn⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A hA hAT m _ u hu
    obtain rfl : A = T := by simpa using hA
    refine ⟨0, ?_⟩
    rw [Finset.sum_empty]
    have : restrictPair (ContinuousMap.id X) hAT = ContinuousMap.id _ := rfl
    rw [this, integralH1.map_id] at hu
    exact hu
  | insert j s hj ih =>
    intro A hA hAT m hm u hu
    rw [sdiff_biUnion_insert] at hA
    subst hA
    let i₀ : C(↥((T \ ⋃ i ∈ s, L i) \ L j), ↥(T \ ⋃ i ∈ s, L i)) :=
      restrictPair (ContinuousMap.id X) fun _ h => h.1
    obtain ⟨n, hn⟩ := ih _ rfl (fun _ h => h.1) (fun i => i₀.comp (m i))
      (fun i hi => hm i (Finset.mem_insert_of_mem hi)) (integralH1.map i₀ u)
      ((integralH1.map_comp_apply _ i₀ u).symm.trans hu)
    obtain ⟨k, hk⟩ := exists_eq_zsmul_meridian (isOpen_sdiff_cores hT hL s) (hL j) (hd j)
      (range_subset_sdiff_cores hdd hdT hLd hj) (hdL j) (hLd j) (m j)
      (hm j (Finset.mem_insert_self j s)) (u - ∑ i ∈ s, n i • circuit (m i)) (by
        show integralH1.map i₀ _ = 0
        rw [map_sub, map_sum, hn]
        simp only [map_zsmul, map_circuit]
        exact sub_self _)
    refine ⟨Function.update n j k, ?_⟩
    rw [Finset.sum_insert hj, Function.update_self, ← hk]
    have : ∑ i ∈ s, Function.update n j k i • circuit (m i) = ∑ i ∈ s, n i • circuit (m i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne fun h : i = j => hj (h ▸ hi)]
    rw [this, sub_add_cancel]

end FiniteTypeFoundations
