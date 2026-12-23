/-
The vector of the fibre on the torus of a toral level with one torus.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandClass
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ClassTorus
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.LineWinding
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.MeridianLattice

/-!
# The vector of the fibre

On the torus of a toral level with one torus the periods over the two sides are the multiples of
two pairs with determinant one.  The vector killed by the pair of the outside normally generates
the group, so it is a basis with the fibre's vector.  So the outside winds once along the fibre,
and the inside at most as often as a bounded class on short generators allows: the vector of the
fibre is bounded.

## Main results

* `LowDimensionalTopology.Tower.exists_bounded_windingClass`: a bounded class on short generators.
* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_fibreVector`: **the bounded vector of the fibre.**
-/

open Set Topology Real Complex Diagram
open scoped unitInterval
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (walkVal mem_tetrahedraSpace)
open LowDimensionalTopology.ListedGroup
open LowDimensionalTopology.SeifertBordered
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The class of the torus of a pair of integers. -/
def torusPairClass : Multiplicative (ℤ × ℤ) →* FundamentalGroup (Circle × Circle) (1, 1) :=
  (FundamentalGroup.torusEquiv (1 : Circle) 1).symm.toMonoidHom.comp
    (MulEquiv.prodMultiplicative ℤ ℤ).toMonoidHom

/-- The class of a pair is that of the straight loop. -/
theorem exists_straight_loop (a b : ℤ) :
    ∃ l : Path ((1, 1) : Circle × Circle) (1, 1),
      (∀ s : I, l s = (Circle.exp (2 * π * (s * a)), Circle.exp (2 * π * (s * b)))) ∧
        fromPath (qmk l) = torusPairClass (.ofAdd (a, b)) := by
  let Γ : ℤ → C(I, ℝ) := fun m => ⟨fun s => 2 * π * (s * m), by fun_prop⟩
  have hend : ∀ m : ℤ, Circle.exp (2 * π * m) = 1 := fun m => by
    rw [← Circle.exp_zero]
    exact Circle.exp_eq_exp.2 ⟨m, by ring⟩
  refine ⟨⟨⟨fun s => (Circle.exp (Γ a s), Circle.exp (Γ b s)), by fun_prop⟩, by simp [Γ],
    by simp [Γ, hend]⟩, fun s => rfl, (FundamentalGroup.torusEquiv 1 1).injective ?_⟩
  refine Eq.trans ((FundamentalGroup.torusEquiv_apply_eq_iff _ (Γ a) (Γ b) (fun _ => rfl)
    (fun _ => rfl) a b).2 ⟨by simp [Γ]; ring, by simp [Γ]; ring⟩) ?_
  exact ((FundamentalGroup.torusEquiv 1 1).apply_symm_apply _).symm

variable {X : Set (EuclideanSpace ℝ (Fin 3))} {N : ℕ} {T : Set (EuclideanSpace ℝ (Fin 3))}
  {c : ℂ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3) → ℂ}

/-- The torus of a chart, as a map. -/
theorem IsTorusChart.exists_torus (hc : IsTorusChart N T c d) (hTX : T ⊆ X) :
    ∃ τ : C(Circle × Circle, X), IsEmbedding τ ∧ Subtype.val '' range τ = T ∧
      ∀ r r' : ℝ, (τ (Circle.exp (2 * π * r), Circle.exp (2 * π * r')) :
        EuclideanSpace ℝ (Fin 3)) = c (r + r' * Complex.I) := by
  have hπ : 2 * π ≠ 0 := by positivity
  let f : Circle × Circle → X := fun w => ⟨c ((((w.1 : ℂ).arg / (2 * π) : ℝ) : ℂ) +
    (((w.2 : ℂ).arg / (2 * π) : ℝ) : ℂ) * Complex.I), hTX (hc.apply_mem _)⟩
  have hf : ∀ r r' : ℝ,
      (f (Circle.exp r, Circle.exp r') : EuclideanSpace ℝ (Fin 3)) =
        c ((r / (2 * π) : ℝ) + (r' / (2 * π) : ℝ) * Complex.I) := fun r r' => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp r))
    obtain ⟨m', hm'⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp r'))
    refine (hc.eq_iff _ _).2 ⟨m, m', ?_⟩
    rw [hm, hm', add_div, add_div, mul_div_cancel_right₀ _ hπ, mul_div_cancel_right₀ _ hπ]
    push_cast
    ring
  have hq : IsOpenQuotientMap (Prod.map (fun r => Circle.exp r) fun r => Circle.exp r) :=
    have h : IsOpenQuotientMap fun r => Circle.exp r :=
      ⟨Circle.exp_surjective, Circle.exp.continuous, Circle.isCoveringMap_exp.isOpenMap⟩
    h.prodMap h
  have hcont : Continuous f := by
    refine hq.isQuotientMap.continuous_iff.2 (continuous_induced_rng.2 ?_)
    rw [show Subtype.val ∘ f ∘ Prod.map (fun r => Circle.exp r) (fun r => Circle.exp r) =
      fun w : ℝ × ℝ => c ((w.1 / (2 * π) : ℝ) + (w.2 / (2 * π) : ℝ) * Complex.I) from
        funext fun w => hf w.1 w.2]
    exact hc.continuous.comp (by fun_prop)
  have hval : ∀ r r' : ℝ, (f (Circle.exp (2 * π * r), Circle.exp (2 * π * r')) :
      EuclideanSpace ℝ (Fin 3)) = c (r + r' * Complex.I) := fun r r' => by
    rw [hf, mul_div_cancel_left₀ _ hπ, mul_div_cancel_left₀ _ hπ]
  have hsurj : ∀ w : Circle × Circle,
      ∃ r r' : ℝ, w = (Circle.exp (2 * π * r), Circle.exp (2 * π * r')) := fun ⟨w, w'⟩ => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective w'
    exact ⟨θ / (2 * π), θ' / (2 * π), by rw [mul_div_cancel₀ _ hπ, mul_div_cancel₀ _ hπ]⟩
  refine ⟨⟨f, hcont⟩, (hcont.isClosedEmbedding fun w w' e => ?_).isEmbedding, ?_, hval⟩
  · obtain ⟨r, r', rfl⟩ := hsurj w
    obtain ⟨s, s', rfl⟩ := hsurj w'
    obtain ⟨m, n, hmn⟩ := (hc.eq_iff _ _).1
      ((hval r r').symm.trans ((congrArg Subtype.val e).trans (hval s s')))
    have hre := congrArg Complex.re hmn
    have him := congrArg Complex.im hmn
    simp at hre him
    exact Prod.ext (exp_turn_eq.2 ⟨m, by linarith⟩) (exp_turn_eq.2 ⟨n, by linarith⟩)
  · rw [← range_comp]
    refine Subset.antisymm (range_subset_iff.2 fun w => hc.apply_mem _) fun y hy => ?_
    obtain ⟨z, rfl⟩ := hc.range_eq.symm.subset hy
    exact ⟨(Circle.exp (2 * π * z.re), Circle.exp (2 * π * z.im)), by
      show (f _ : EuclideanSpace ℝ (Fin 3)) = _
      rw [hval, Complex.re_add_im]⟩

/-- The winding of a map of the torus along the class of a pair is given by its periods. -/
theorem circleHom_torusPairClass {c' : C(ℂ, T)} (hcover : IsLatticeCover c')
    (hcc : ∀ z, (c' z : EuclideanSpace ℝ (Fin 3)) = c z) {τ : Circle × Circle → T}
    (hτ : ∀ r r' : ℝ, (τ (Circle.exp (2 * π * r), Circle.exp (2 * π * r')) :
      EuclideanSpace ℝ (Fin 3)) = c (r + r' * Complex.I))
    (g₀ : C(T, Circle)) (g : C(Circle × Circle, Circle)) (hg : ∀ w, g w = g₀ (τ w)) (m : ℤ × ℤ) :
    circleHom g (1, 1) (torusPairClass (.ofAdd m)) =
      .ofAdd ((periods c' g₀).1 * m.1 + (periods c' g₀).2 * m.2) := by
  obtain ⟨G, hG, hG'⟩ := hcover.exists_lift_periods g₀
  obtain ⟨l, hl, hlc⟩ := exists_straight_loop m.1 m.2
  rw [show m = (m.1, m.2) from rfl, ← hlc]
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (l.map g.continuous)
    ⟨fun s => 2 * π * G ((s : ℝ) • ((m.1 : ℂ) + m.2 * Complex.I)), by fun_prop⟩ (fun s => ?_)
    _).2 ?_
  · show Circle.exp (2 * π * G _) = g (l s)
    rw [hG, hg, hl]
    refine congrArg g₀ (Subtype.ext ?_)
    rw [hcc, hτ, Complex.real_smul]
    push_cast
    ring_nf
  · have := hG' 0 m.1 m.2
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, one_smul, zero_smul]
    rw [zero_add] at this
    rw [this]
    push_cast
    ring

/-- Two tori of one range have groups that are conjugate along any path. -/
theorem exists_conj_range {Y : Type*} [TopologicalSpace Y] {φ τ : C(Circle × Circle, Y)}
    (hφ : IsEmbedding φ) (hτ : IsEmbedding τ) (hr : range τ = range φ)
    (p : Path (φ (1, 1)) (τ (1, 1))) :
    ∃ γ : FundamentalGroup Y (τ (1, 1)), (FundamentalGroup.map τ (1, 1)).range =
      ((FundamentalGroup.map φ (1, 1)).range.map
        (fundamentalGroupMulEquivOfPath p).toMonoidHom).map (MulAut.conj γ).toMonoidHom := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let e : Circle × Circle ≃ₜ Circle × Circle :=
    (hτ.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hφ.toHomeomorph.symm
  have he : τ = φ.comp (e : C(Circle × Circle, Circle × Circle)) := ContinuousMap.ext fun u =>
    (congrArg Subtype.val (hφ.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hr (hτ.toHomeomorph u)))).symm
  clear_value e
  clear hτ hr
  subst he
  let η : Path ((1, 1) : Circle × Circle) (e (1, 1)) := PathConnectedSpace.somePath _ _
  refine ⟨fromPath (qmk (p.symm.trans (η.map φ.continuous))), ?_⟩
  rw [Subgroup.map_map, ← MonoidHom.range_comp]
  have hback : ∀ f, fundamentalGroupMulEquivOfPath p.symm (fundamentalGroupMulEquivOfPath p f) =
      f := fun f => by
    rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
    exact (congrArg (fun g => MulAut.conj g f)
      (rfl : fromPath _ = (1 : FundamentalGroup Y _))).trans (by rw [map_one]; rfl)
  have key : ∀ w, FundamentalGroup.map φ (e (1, 1)) (fundamentalGroupMulEquivOfPath η w) =
      MulAut.conj (fromPath (qmk (p.symm.trans (η.map φ.continuous))))
        (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map φ (1, 1) w)) := fun w => by
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      ← FundamentalGroup.fundamentalGroupMulEquivOfPath_loop,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hback]
  ext y
  simp only [MonoidHom.mem_range, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨w, hw⟩ := (fundamentalGroupMulEquivOfPath η).surjective
      (FundamentalGroup.map (e : C(Circle × Circle, Circle × Circle)) (1, 1) u)
    exact ⟨w, (key w).symm.trans ((congrArg _ hw).trans
      (FundamentalGroup.map_comp_apply φ (e : C(Circle × Circle, Circle × Circle)) (1, 1) u).symm)⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := (FundamentalGroup.map_homeomorph_bijective e (1, 1)).2
      (fundamentalGroupMulEquivOfPath η w)
    exact ⟨u, (FundamentalGroup.map_comp_apply φ (e : C(Circle × Circle, Circle × Circle))
      (1, 1) u).trans
      ((congrArg _ hu).trans (key w))⟩

/-- The bound of a class on short generators. -/
def windingBound (n : ℕ) : ℕ :=
  6 * ((n + 1) * (n + 1) *
    (2 * ((n + 3) * ((2 * (n + 1) + 1) * cramerBound ((n + 1) * (n + 1)) 3)) + 1))

/-- **A bounded class on short generators.**  A connected listed complex with a class that is not
trivial has a short presentation and a class that is not trivial and is bounded on the
generators. -/
theorem exists_bounded_windingClass {c : ℕ × List (List ℕ)} {Y : Type} [TopologicalSpace Y]
    [PathConnectedSpace Y] (e : tetrahedraSpace c ≃ₜ Y) (y : Y)
    {F : FundamentalGroup Y y →* Multiplicative ℤ} (hF : F ≠ 1) :
    ∃ (pres : FreeGroup (Fin (pairBound c)) →* FundamentalGroup Y y)
      (R : Set (FreeGroup (Fin (pairBound c)))) (ψ : FundamentalGroup Y y →* Multiplicative ℤ),
      Function.Surjective pres ∧ pres.ker ≤ Subgroup.normalClosure R ∧ ψ ≠ 1 ∧
      (∀ s, (ψ (pres (FreeGroup.of s))).toAdd.natAbs ≤
        (2 * (c.1 + 1) + 1) * cramerBound ((c.1 + 1) * (c.1 + 1)) 3) ∧
      ∀ w ∈ R, pres w = 1 ∧ ∃ L, FreeGroup.mk L = w ∧ L.length ≤ c.1 + 3 := by
  have : PathConnectedSpace (tetrahedraSpace c) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  obtain ⟨a₀, ha₀⟩ : ∃ a, SameMember c a a := by
    obtain ⟨m, hm, hs, h0⟩ := mem_tetrahedraSpace.1 (e.symm y).2
    obtain ⟨o, ho⟩ : ∃ o : Fin (c.1 + 1), (o : ℕ) ∈ m := by
      by_contra! hno
      simpa [fun i => h0 i (hno i)] using hs.2
    exact ⟨o, Nat.lt_succ_iff.1 o.isLt, Nat.lt_succ_iff.1 o.isLt, m, hm, ho, ho⟩
  have hid : ∀ m ∈ c.2, ∃ M ∈ c.2, m ⊆ M := fun m hm => ⟨m, hm, List.Subset.refl m⟩
  let P := fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (e (labelVertex ha₀)) y)
  have hb := FundamentalGroup.map_homeomorph_bijective e (labelVertex ha₀)
  let E := P.toMonoidHom.comp (FundamentalGroup.map (e : C(tetrahedraSpace c, Y)) (labelVertex ha₀))
  have hE : Function.Surjective E := P.surjective.comp hb.2
  -- a class that is not exact
  obtain ⟨z', hz', hne'⟩ : ∃ z', IsListCocycle c z' ∧
      (fun u v => (z' u v : ℚ)) ∉ potentialCochains c c.2 := by
    obtain ⟨z', hz', hzF⟩ := exists_cocycle_of_hom ha₀ (F.comp E)
    refine ⟨z', hz', fun hU => hF (MonoidHom.ext fun g => ?_)⟩
    obtain ⟨G', hG'⟩ := exists_affine_circleMap hz'
    obtain ⟨q, rfl⟩ := hE g
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    have h1 := hzF G' hG' (fromPath (qmk γ))
    obtain ⟨l, hl, -, hlG⟩ := exists_walk_winding (c := c) (L := c.2) hid ha₀ γ
    have h2 := hlG z' G' hz' hG'
    rw [cocycleWalkSum_eq_zero_of_mem hU hl, ofAdd_zero] at h2
    exact h1.symm.trans h2
  obtain ⟨z, hz, -, hzU, hzb⟩ := exists_bounded_cocycle_vanishing (c := c) []
    (potentialCochains c c.2) (fun y y' ⟨f, hf⟩ hy => ⟨f, fun u v huv => by
      rw [← hy u v huv.1 huv.2.1]; exact hf u v huv⟩)
    ⟨z', hz', fun u v ⟨_, _, m, hm, _⟩ => absurd hm (List.not_mem_nil), hne'⟩
  obtain ⟨G, hG⟩ := exists_affine_circleMap hz
  set GY : C(Y, Circle) := G.comp (e.symm : C(Y, tetrahedraSpace c))
  have hGE : ∀ q, circleHom GY y (E q) = circleHom G (labelVertex ha₀) q := fun q => by
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    refine (circleHom_mulEquivOfPath _ _ _).trans ?_
    exact circleHom_eq_of_values GY G (γ.map e.continuous) γ fun s =>
      congrArg G (e.symm_apply_apply _)
  have hnt : circleHom GY y ≠ 1 := fun h1 => hzU <| by
    obtain ⟨f, hf⟩ := exists_potential (c := c) (L := c.2) hid hz fun a l hl => by
      have ha := sameMember_left hl
      obtain ⟨γ, hγ⟩ := exists_path_of_walk hl ha ha
      obtain ⟨l', -, hlv', hlG⟩ := exists_walk_winding (c := c) (L := c.2) hid ha γ
      have hv := congrArg (cocycleHom hz) (hγ.symm.trans hlv')
      rw [cocycleHom_walkVal, cocycleHom_walkVal, Multiplicative.ofAdd.injective.eq_iff] at hv
      rw [hv]
      refine Multiplicative.ofAdd.injective ((hlG z G hz hG).symm.trans ?_)
      refine (circleHom_eq_of_values _ GY γ (γ.map e.continuous) fun s => ?_).trans ?_
      · exact congrArg G (e.symm_apply_apply _).symm
      obtain ⟨v, hv⟩ := (fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath y (e (labelVertex ha)))).surjective
          (fromPath (qmk (γ.map e.continuous)))
      rw [← hv, circleHom_mulEquivOfPath, h1]
      rfl
    exact ⟨fun v => (f v : ℚ), fun u v huv => by
      show ((z u v : ℤ) : ℚ) = _
      rw [hf u v huv]
      push_cast
      rfl⟩
  obtain ⟨pres₀, hπ₀, ⟨R, hR, hRlen⟩, -, hgen⟩ := exists_bounded_presentation (c := c) ha₀
  refine ⟨E.comp pres₀, R, circleHom GY y, hE.comp hπ₀, fun w hw => ?_, hnt, fun s => ?_,
    fun w hw => ⟨?_, _, FreeGroup.mk_toWord, hRlen w hw⟩⟩
  · rw [← hR, MonoidHom.mem_ker]
    refine hb.1 (P.injective ?_)
    refine (MonoidHom.mem_ker.1 hw : E (pres₀ w) = 1).trans ?_
    rw [map_one, map_one]
  · obtain ⟨l, -, hllen, hlv⟩ := hgen s
    show (circleHom GY y (E (pres₀ _))).toAdd.natAbs ≤ _
    rw [hGE, circleHom_eq_cocycleHom hz hG, hlv, cocycleHom_walkVal,
      toAdd_inv, toAdd_ofAdd, Int.natAbs_neg]
    exact (natAbs_walkSum_le hzb l).trans (Nat.mul_le_mul_right _ hllen)
  · have h1 : pres₀ w = 1 := MonoidHom.mem_ker.1 (by
      rw [hR]; exact Subgroup.subset_normalClosure hw)
    rw [MonoidHom.comp_apply, h1, map_one]

/-- The bound of the class lies below a tower. -/
theorem windingBound_le {k x n : ℕ} (hx : 10 ≤ x) (hn : n ≤ iteratedExp k x) :
    windingBound n ≤ iteratedExp (k + 30) x := by
  have hx0 : 0 < x := by omega
  have small : ∀ {a : ℕ} (j : ℕ), a ≤ 10 → a ≤ iteratedExp j x := fun j ha =>
    (ha.trans hx).trans (self_le_iteratedExp j x)
  have lift : ∀ {a i j : ℕ}, i ≤ j → a ≤ iteratedExp i x → a ≤ iteratedExp j x :=
    fun hij ha => ha.trans (iteratedExp_le_iteratedExp hij le_rfl)
  have h1 : 2 * (n + 1) + 1 ≤ iteratedExp (k + 3) x := by
    have := iteratedExp_linear_le hx0 (small k (show 2 ≤ 10 by norm_num)) hn
      (small k (show 3 ≤ 10 by norm_num))
    omega
  have hn1 : n + 1 ≤ iteratedExp (k + 3) x := by omega
  have hn3 : n + 3 ≤ iteratedExp (k + 6) x := by
    rw [show k + 6 = k + 3 + 3 from rfl]
    have := iteratedExp_linear_le hx0 (small (k + 3) (show 1 ≤ 10 by norm_num)) hn1
      (small (k + 3) (show 2 ≤ 10 by norm_num))
    omega
  set M := (n + 1) * (n + 1)
  have hM : M ≤ iteratedExp (k + 5) x := iteratedExp_mul_le hx0 hn1 hn1
  have hcr : cramerBound M 3 ≤ iteratedExp (k + 10) x :=
    iteratedExp_mul_le hx0
      (lift le_rfl ((Nat.factorial_le_pow M).trans (iteratedExp_pow_le hx0 hM hM)))
      (lift le_rfl (iteratedExp_pow_le hx0 (small (k + 5) (show 3 + 1 ≤ 10 by norm_num)) hM))
  have h2 : (2 * (n + 1) + 1) * cramerBound M 3 ≤ iteratedExp (k + 12) x :=
    iteratedExp_mul_le hx0 (lift (by omega) h1) hcr
  have h3 : (n + 3) * ((2 * (n + 1) + 1) * cramerBound M 3) ≤ iteratedExp (k + 14) x :=
    iteratedExp_mul_le hx0 (lift (by omega) hn3) h2
  have h4 : 2 * ((n + 3) * ((2 * (n + 1) + 1) * cramerBound M 3)) + 1 ≤ iteratedExp (k + 17) x :=
    iteratedExp_linear_le hx0 (small _ (by norm_num)) h3 (small _ (by norm_num))
  exact lift (by omega) (iteratedExp_mul_le hx0 (small (k + 19) (by norm_num))
    (iteratedExp_mul_le hx0 (lift (by omega) hM) h4))

/-- The constants of the vector lie below towers. -/
theorem fibreVectorBound_le {t n U : ℕ} (hn : n ≤ 4 * (128 * t + 4) ^ 12)
    (hU : U ≤ iteratedExp 16 (iteratedExp 12 (t + 10) + 10)) :
    windingBound n * U + U ≤ iteratedExp 40 (t + 10) := by
  have hx : 0 < t + 10 := by omega
  have small : ∀ {a : ℕ} (j : ℕ), a ≤ 10 → a ≤ iteratedExp j (t + 10) := fun j ha =>
    (ha.trans (by omega)).trans (self_le_iteratedExp j _)
  have hn' : n ≤ iteratedExp 5 (t + 10) := hn.trans (by
    have := polyhedron_size_le_iteratedExp t
    exact (Nat.le_add_right _ 0).trans (iteratedExp_linear_le hx (small 2 (by norm_num))
      (by omega) (Nat.zero_le _)))
  have hU' : U ≤ iteratedExp 31 (t + 10) := hU.trans (by
    rw [show 31 = 16 + 15 from rfl, iteratedExp_add]
    refine iteratedExp_mono_right 16 ?_
    have h := iteratedExp_linear_le hx (small 12 (show 1 ≤ 10 by norm_num))
      (le_refl (iteratedExp 12 (t + 10))) (small 12 (le_refl 10))
    rw [show 15 = 12 + 3 from rfl]
    omega)
  have hw := windingBound_le (by omega) hn'
  exact (iteratedExp_linear_le hx hw (hU'.trans (iteratedExp_le_iteratedExp (by norm_num) le_rfl))
    (hU'.trans (iteratedExp_le_iteratedExp (by norm_num) le_rfl))).trans
      (iteratedExp_le_iteratedExp (by norm_num) le_rfl)

/-- If the generator of the outer periods vanishes on a normal generator, the vector it kills
normally generates. -/
theorem normalClosure_meridian_eq_top {G : Type*} [Group G] (Λ : Multiplicative (ℤ × ℤ) →* G)
    {u w : ℤ × ℤ} (hdet : |u.1 * w.2 - u.2 * w.1| = 1) {δ : Multiplicative (ℤ × ℤ)}
    (h0 : w.1 * δ.toAdd.1 + w.2 * δ.toAdd.2 = 0) (hδ : Subgroup.normalClosure {Λ δ} = ⊤) :
    Subgroup.normalClosure {Λ (.ofAdd (-w.2, w.1))} = ⊤ := by
  obtain ⟨j, hj⟩ : ∃ j : ℤ, δ = .ofAdd (j • (-w.2, w.1)) := by
    set z := δ.toAdd
    rcases (abs_eq (zero_le_one' ℤ)).1 hdet with hd | hd
    · refine ⟨-(u.1 * z.1 + u.2 * z.2), congrArg Multiplicative.ofAdd
        (show z = _ from Prod.ext ?_ ?_)⟩ <;>
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · linear_combination -z.1 * hd - u.2 * h0
      · linear_combination -z.2 * hd + u.1 * h0
    · refine ⟨u.1 * z.1 + u.2 * z.2, congrArg Multiplicative.ofAdd
        (show z = _ from Prod.ext ?_ ?_)⟩ <;>
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · linear_combination z.1 * hd + u.2 * h0
      · linear_combination z.2 * hd - u.1 * h0
  rw [eq_top_iff, ← hδ]
  refine Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_)
  rw [hj, ofAdd_zsmul, map_zpow]
  exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (mem_singleton _)) j

/-- The generator of the periods over a side is bounded. -/
theorem natAbs_generator_le {A : Set (EuclideanSpace ℝ (Fin 3))} {c' : C(ℂ, T)}
    (hc : IsTorusChart N T c d) (hcc : ∀ z, (c' z : EuclideanSpace ℝ (Fin 3)) = c z)
    (hA : IsClosed A) (hTA : T ⊆ A) (hfr : frontier A ⊆ T) {u : ℤ × ℤ} (hu0 : u ≠ 0)
    (hu : sidePeriods c' A = range (fun j : ℤ => j • u)) :
    u.1.natAbs ≤ iteratedExp 16 (N + 10) ∧ u.2.natAbs ≤ iteratedExp 16 (N + 10) := by
  obtain ⟨v, hv, hv0, h1, h2⟩ := exists_small_mem_sidePeriods hc.isPolyhedronWith hc hcc hA hTA
    hfr (show u ∈ sidePeriods c' A from hu ▸ ⟨1, one_smul _ u⟩) hu0
  rw [hu] at hv
  obtain ⟨j, rfl⟩ := hv
  have hj : j ≠ 0 := fun h => hv0 (by simp [h])
  have hbound : ∀ {m : ℤ}, |j * m| ≤
      (iteratedExp 4 ((6 * N ^ 2 + 128 * 200 ^ 12 + 2) ^ 12 + N + 10) : ℕ) →
      m.natAbs ≤ iteratedExp 16 (N + 10) := fun {m} h => by
    refine le_trans ?_ (generatorBound_le N)
    rw [Int.abs_eq_natAbs, Int.natAbs_mul] at h
    exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hj)).trans (by exact_mod_cast h)
  exact ⟨hbound h1, hbound h2⟩

/-- A vector on which two pairs with determinant one are bounded is bounded. -/
theorem coordinates_le {t n : ℕ} {u w : ℤ × ℤ} {a b : ℤ} (hdet : |u.1 * w.2 - u.2 * w.1| = 1)
    (hs : |-w.2 * b - w.1 * a| = 1) (hn : n ≤ 4 * (128 * t + 4) ^ 12)
    (hr : (u.1 * a + u.2 * b).natAbs ≤ windingBound n)
    (hu1 : u.1.natAbs ≤ iteratedExp 16 (iteratedExp 12 (t + 10) + 10))
    (hu2 : u.2.natAbs ≤ iteratedExp 16 (iteratedExp 12 (t + 10) + 10))
    (hw1 : w.1.natAbs ≤ iteratedExp 16 (iteratedExp 12 (t + 10) + 10))
    (hw2 : w.2.natAbs ≤ iteratedExp 16 (iteratedExp 12 (t + 10) + 10)) :
    a.natAbs ≤ iteratedExp 40 (t + 10) ∧ b.natAbs ≤ iteratedExp 40 (t + 10) := by
  set r := u.1 * a + u.2 * b with hrdef
  set s := w.1 * a + w.2 * b with hsdef
  have hs1 : s.natAbs = 1 := by
    have h : |s| = 1 := by rw [← hs, ← abs_neg, hsdef]; ring_nf
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hmax : ∀ {A x y : ℤ}, |A| = |r * x + -s * y| → x.natAbs ≤
      iteratedExp 16 (iteratedExp 12 (t + 10) + 10) →
      y.natAbs ≤ iteratedExp 16 (iteratedExp 12 (t + 10) + 10) →
      A.natAbs ≤ iteratedExp 40 (t + 10) := fun {A x y} hA hx hy => by
    refine le_trans ?_ (fibreVectorBound_le hn le_rfl)
    rw [← Int.natAbs_abs, hA, Int.natAbs_abs]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul hr hx
    · rw [Int.natAbs_mul, Int.natAbs_neg, hs1, one_mul]
      exact hy
  constructor
  · refine hmax (x := w.2) (y := u.2) ?_ hw2 hu2
    rw [show r * w.2 + -s * u.2 = a * (u.1 * w.2 - u.2 * w.1) by rw [hrdef, hsdef]; ring, abs_mul,
      hdet, mul_one]
  · refine hmax (x := -w.1) (y := -u.1) ?_ (by rwa [Int.natAbs_neg]) (by rwa [Int.natAbs_neg])
    rw [show r * -w.1 + -s * -u.1 = b * (u.1 * w.2 - u.2 * w.1) by rw [hrdef, hsdef]; ring, abs_mul,
      hdet, mul_one]

/-- **The bounded vector of the fibre.**  The torus of a toral level with one torus has a bounded
chart in which the fibre is the straight loop of a bounded primitive vector, from every point. -/
theorem IsSeifertLevel.exists_fibreVector {t : ℕ} {h : ∀ x : X, FundamentalGroup X x}
    (hX : IsSeifertLevel t X h) (hconn : IsConnected (frontier X)) (hT : IsToralPiece X)
    (S : Manifold3.SeifertFibration X) :
    ∃ c d, ∃ a b : ℤ, IsTorusChart (iteratedExp 12 (t + 10)) (frontier X) c d ∧ IsCoprime a b ∧
      a.natAbs ≤ iteratedExp 40 (t + 10) ∧ b.natAbs ≤ iteratedExp 40 (t + 10) ∧
      ∀ (z : ℂ) (x : X), (x : EuclideanSpace ℝ (Fin 3)) = c z → ∃ l : Path x x,
        (∀ s : I, (l s : EuclideanSpace ℝ (Fin 3)) =
          c (z + (s : ℝ) • ((a : ℂ) + b * Complex.I))) ∧ fromPath (qmk l) = h x := by
  obtain ⟨p₀, hp₀⟩ := hconn.nonempty
  obtain ⟨c, d, hc⟩ := hX.exists_boundedChart hp₀
  rw [hconn.isPreconnected.connectedComponentIn hp₀] at hc
  have hclosed := hX.polyhedron.isCompact.isClosed
  have hTX : frontier X ⊆ X := hclosed.frontier_subset
  obtain ⟨a, b, hab, hloop⟩ := hX.isFibreClass.exists_chartPeriod hc hTX
    (hconn.isPreconnected.connectedComponentIn (hc.apply_mem 0))
  refine ⟨c, d, a, b, hc, hab, ?_⟩
  suffices key : a.natAbs ≤ iteratedExp 40 (t + 10) ∧ b.natAbs ≤ iteratedExp 40 (t + 10) from
    ⟨key.1, key.2, hloop⟩
  -- the torus
  obtain ⟨τ, hτ, hτr, hτv⟩ := hc.exists_torus hTX
  have hτT : ∀ w, (τ w : EuclideanSpace ℝ (Fin 3)) ∈ frontier X := fun w =>
    hτr.subset (mem_image_of_mem _ (mem_range_self w))
  set x₀ : X := τ (1, 1)
  have hx₀ : (x₀ : EuclideanSpace ℝ (Fin 3)) = c 0 := by
    have := hτv 0 0
    simpa using this
  let Λ : Multiplicative (ℤ × ℤ) →* FundamentalGroup X x₀ :=
    (FundamentalGroup.map τ (1, 1)).comp torusPairClass
  have hlat : Function.Bijective torusPairClass :=
    ((MulEquiv.prodMultiplicative ℤ ℤ).trans
      (FundamentalGroup.torusEquiv (1 : Circle) 1).symm).bijective
  have hinj : Function.Injective Λ := (hX.injective_map_torus hT hτ (by
    rw [hτr, hconn.isPreconnected.connectedComponentIn (hτT _)])).comp hlat.1
  have hΛr : Λ.range = (FundamentalGroup.map τ (1, 1)).range := by
    rw [show Λ = (FundamentalGroup.map τ (1, 1)).comp torusPairClass from rfl, MonoidHom.range_comp,
      MonoidHom.range_eq_top.2 hlat.2, ← MonoidHom.range_eq_map]
  have hv : Λ (.ofAdd (a, b)) = h x₀ := by
    obtain ⟨l, hl, hlc⟩ := exists_straight_loop a b
    obtain ⟨l', hl', hlh⟩ := hloop 0 x₀ hx₀
    rw [← hlh]
    show FundamentalGroup.map τ (1, 1) (torusPairClass _) = _
    rw [← hlc]
    refine congrArg fromPath (congrArg qmk (Path.ext (funext fun s => Subtype.ext ?_)))
    show (τ (l s) : EuclideanSpace ℝ (Fin 3)) = l' s
    rw [hl, hτv, hl', zero_add, Complex.real_smul]
    push_cast
    ring_nf
  -- the periods of the two sides
  obtain ⟨c', hcover, hcc⟩ := hc.exists_isLatticeCover
  have hne : (X \ frontier X).Nonempty := by
    rw [self_sdiff_frontier]
    exact interior_nonempty_of_isTopologicalManifold hX.isManifold hX.isConnected.nonempty
  obtain ⟨u, w, hdet, hu, hw⟩ := hcover.exists_slopes (A := X) (B := closure Xᶜ)
    hX.polyhedron.isCompact isClosed_closure
    (eq_univ_of_forall fun x => (em (x ∈ X)).imp_right fun h => subset_closure h)
    (by rw [frontier_eq_closure_inter_closure, hclosed.closure_eq]) hne
  obtain ⟨hu1, hu2⟩ := natAbs_generator_le hc hcc hclosed hTX Subset.rfl
    (fun h => by simp [h] at hdet) hu
  obtain ⟨hw1, hw2⟩ := natAbs_generator_le hc hcc isClosed_closure
    (frontier_compl X ▸ frontier_subset_closure) (frontier_compl X ▸ frontier_closure_subset)
    (fun h => by simp [h] at hdet) hw
  obtain ⟨fu, gu, hfu, hgu, hpu⟩ : u ∈ sidePeriods c' X := hu ▸ ⟨1, one_smul _ u⟩
  obtain ⟨fw, gw, hfw, hgw, hpw⟩ : w ∈ sidePeriods c' (closure Xᶜ) := hw ▸ ⟨1, one_smul _ w⟩
  -- the windings
  let τT : C(Circle × Circle, frontier X) :=
    ⟨fun z => ⟨τ z, hτT z⟩, (continuous_subtype_val.comp τ.continuous).subtype_mk _⟩
  let FX : C(X, Circle) := ⟨X.domRestrict fu, hfu.domRestrict⟩
  let F := circleHom FX x₀
  have hFΛ : ∀ m : ℤ × ℤ, F (Λ (.ofAdd m)) = .ofAdd (u.1 * m.1 + u.2 * m.2) := fun m => by
    show circleHom FX (τ (1, 1)) (FundamentalGroup.map τ (1, 1) _) = _
    rw [← circleHom_comp, circleHom_torusPairClass hcover hcc (τ := τT) hτv gu _
      (fun z => (hgu (τT z)).symm) m, hpu]
  set k : ℤ × ℤ := (-w.2, w.1)
  have hFk : (F (Λ (.ofAdd k))).toAdd.natAbs = 1 := by
    rw [hFΛ, toAdd_ofAdd]
    rcases (abs_eq (zero_le_one' ℤ)).1 hdet with h | h <;> simp [k] <;> omega
  -- the meridian
  have hr : range τ = TopManifold.boundary 3 X := by
    rw [boundary_eq_preimage_frontier hX.isManifold]
    refine Subset.antisymm (range_subset_iff.2 hτT) fun y hy => ?_
    obtain ⟨y', hy', he⟩ := hτr.symm.subset hy
    exact Subtype.ext he ▸ hy'
  obtain ⟨δ, hδ, hout⟩ := exists_killing_class hX.polyhedron.isCompact hX.isConnected hX.isManifold
    τ hτ hr
  obtain ⟨δ, rfl⟩ := hlat.2 δ
  have hk : Subgroup.normalClosure {Λ (.ofAdd k)} = ⊤ := by
    refine normalClosure_meridian_eq_top Λ (δ := δ) hdet ?_ hδ
    have h0 := hout fw (gw.comp τT) hfw fun z => hgw (τT z)
    rw [show δ = Multiplicative.ofAdd δ.toAdd from rfl,
      circleHom_torusPairClass hcover hcc (τ := τT) hτv gw _ (fun _ => rfl), hpw,
      ofAdd_eq_one] at h0
    exact h0
  -- the basis and the bound
  obtain ⟨α, β, φ, p, e, q, hα, hco, -, hφ, hφr, hper, -, hq⟩ :=
    hX.exists_borderedGroup_fibre hconn hT S x₀
  obtain ⟨γ, hγ⟩ := exists_conj_range hφ.isEmbedding hτ (hr.trans hφr.symm) p
  let E := (MulAut.conj γ).symm.trans e
  have hrange : Λ.range.map E.toMonoidHom = peripheralSubgroup 0 := by
    rw [hΛr, hγ, Subgroup.map_map, ← hper]
    congr 1
    ext g
    exact congrArg e ((MulAut.conj γ).symm_apply_apply _)
  have hEh : E (Λ (.ofAdd (a, b))) = fibre ^ q := by
    rw [hv, ← hq]
    refine congrArg e ((MulEquiv.symm_apply_eq _).2 ?_)
    rw [MulAut.conj_apply, hX.commute_fibreClass x₀ γ, mul_inv_cancel_right]
  obtain ⟨hbasis, hbound⟩ := abs_det_eq_one_and_natAbs_fibre_le hα hco E Λ hinj hrange hab hEh hk F
    hFk
  obtain ⟨T, hcard, hTs, hint, hXT, -⟩ := hX.polyhedron.exists_complex_affine
    (hasPiecesOn_affine (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) (0 : ℝ)) _)
    continuous_const.continuousOn
  obtain ⟨cc, pt, hc1, -, -, -, eX, -⟩ := exists_listedComplex T (fun s hs => (hTs s hs).2.2.1) hint
  have := isPathConnected_iff_pathConnectedSpace.1 hX.isPathConnected
  obtain ⟨pres, R, ψ, hπ, hker, hψ, hM, hR⟩ := exists_bounded_windingClass
    (eX.trans (Homeomorph.setCongr hXT.symm)) x₀ (F := F) fun h1 => by
      rw [h1] at hFk
      simp at hFk
  have hn : cc.1 ≤ 4 * (128 * t + 4) ^ 12 := by
    rw [hc1]
    refine le_trans ?_ (Nat.mul_le_mul_left 4 (hcard.trans (le_of_eq (by simp))))
    rw [mul_comm]
    exact @Finset.card_biUnion_le_card_mul _ _ (fun a b => Classical.propDecidable (a = b)) T id 4
      fun s hs => (hTs s hs).2.1
  have hr6 := hbound pres hπ R hker ψ hψ _ _ hM hR
  rw [hFΛ, toAdd_ofAdd, Fintype.card_fin, pairBound] at hr6
  -- both coordinates
  exact coordinates_le hdet (by simpa [k] using hbasis) (hn := hn) hr6 hu1 hu2 hw1 hw2

end LowDimensionalTopology.Tower
