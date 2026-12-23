/-
The rank of the periodic domains of a code of the cover of a trivial link.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Mirror
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexDomains
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.SurfacePairing
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.SurfacePeriodicDomains
import Canon.Lemmas.FloerAnalysis.HAT.CodeTransfer
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CodeDiagram

/-!
# The rank of the periodic domains

The maps to the circle of degree zero along the upper circles of a Heegaard surface, modulo those
with a logarithm, are the homomorphisms of the first homology of the manifold to the integers,
and each gives a periodic domain.  In the other direction a periodic domain of a nice code is
determined by its jumps along the upper circles, a vector killed by the signed crossing matrix.
So on a nice admissible code of the double cover of a trivial link of `r + 1` components the
periodic domains form a module of rank `r`.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Proposition 2.15.

## Main results

* `FloerAnalysis.BDC.le_finrank_periodicDomains`: there are so many periodic domains.
* `FloerAnalysis.BDC.finrank_periodicDomains_le`: there are no more.
* `FloerAnalysis.BDC.finrank_periodicDomains_of_unlink`: the rank.
-/

open Set Metric Function Topology Module Bruschlinsky Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.BDC

open CodeDarts (IsDartCode endColour jump)
open Gadget (periodicDomains mem_periodicDomains isVertexDomain_iff_isDomain)

/-- The class of a product of powers. -/
private theorem cls_prod_zpow {X : Type*} [TopologicalSpace X] {κ : Type*} (s : Finset κ)
    (θ : κ → C(X, Circle)) (l : κ → ℤ) :
    cls (∏ k ∈ s, θ k ^ l k) = ∑ k ∈ s, l k • cls (θ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, cls_mul, cls_zsmul, ih]

/-- A product of powers of exponentials is the exponential of the combination. -/
private theorem prod_zpow_exp {κ : Type*} (s : Finset κ) (x : κ → ℝ) (l : κ → ℤ) :
    ∏ k ∈ s, Circle.exp (x k) ^ l k = Circle.exp (∑ k ∈ s, (l k : ℝ) * x k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, Circle.exp_add]
    congr 1
    have h := map_zsmul Circle.expHom (l k) (x k)
    rw [zsmul_eq_mul] at h
    exact (congrArg Additive.toMul h).symm

variable {M : Type} [TopologicalSpace M] [T2Space M] {g m r : ℕ} {H₁ H₂ : Set M}
  {a b : Fin g → Circle → M} {w : M} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin g} {P : Finset (Fin m × ZMod 4)} {ι : Type*} [Fintype ι] [IsEmpty ι]
  {a' b' : ι → Fin m} {t : ι → Bool}

/-- **There are so many periodic domains**: a homomorphism of the first homology onto a free
group of rank `r` gives `r` independent periodic domains. -/
theorem le_finrank_periodicDomains (h : IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P)
    (hH : ∀ x : M, Nonempty (Additive (Abelianization (FundamentalGroup M x)) ≃+ (Fin r → ℤ))) :
    r ≤ finrank ℤ (periodicDomains edge P a' b' t) := by
  classical
  obtain ⟨u, γ, bC, hu, hdual, hnull, hπ⟩ := exists_surfacePairing_of_isCellCode h hcode
  obtain ⟨w', q, hw', hdom⟩ := exists_isDomain_of_isSplit hcode
  set A : Set ↥(H₁ ∩ H₂) := Subtype.val ⁻¹' range (uncurry a) with hA
  set B : Set ↥(H₁ ∩ H₂) := Subtype.val ⁻¹' range (uncurry b) with hB
  obtain ⟨E⟩ := hπ w'
  obtain ⟨E'⟩ := hH (w' : M)
  let ψ : (Fin g → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
    ((E.symm.trans E').toAddMonoidHom.comp (QuotientAddGroup.mk' _)).toIntLinearMap
  have hψ : Surjective ψ :=
    (E.symm.trans E').surjective.comp (QuotientAddGroup.mk'_surjective _)
  let c : Fin r → Fin g → ℤ := fun k i => ψ (fun j => if i = j then 1 else 0) k
  have hψc : ∀ v k, ψ v k = ∑ i, v i * c k i := fun v k => by
    rw [LinearMap.pi_apply_eq_sum_univ ψ v, Finset.sum_apply]
    rfl
  have hψ0 : ∀ j, ψ (fun i => Circle.degree ((u i).comp (bC j))) = 0 := fun j => by
    show (E.symm.trans E') (QuotientAddGroup.mk _) = 0
    rw [(QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (mem_range_self j)),
      map_zero]
  -- the maps
  choose θ hθ using fun k => cls_surjective (∑ i, c k i • cls (u i))
  have hdeg : ∀ k (σ : C(Circle, ↥(H₁ ∩ H₂))),
      Circle.degree ((θ k).comp σ) = ∑ i, c k i * Circle.degree ((u i).comp σ) := fun k σ => by
    rw [← degree_cls σ (θ k), hθ, map_sum]
    simp only [map_smul, degree_cls, smul_eq_mul]
  have hθA : ∀ k, IsNull ((θ k).comp (⟨Subtype.val, continuous_subtype_val⟩ :
      C({x : ↥(H₁ ∩ H₂) // x ∉ A}, ↥(H₁ ∩ H₂)))) := fun k => by
    rw [← cls_eq_zero_iff, ← pullback_cls, hθ, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_zsmul, pullback_cls,
      cls_eq_zero_iff.2 (isNull_of_forall_ne_neg_one _ fun x => hu i x.1 x.2), smul_zero]
  have hθB : ∀ k, IsNull ((θ k).comp (⟨Subtype.val, continuous_subtype_val⟩ :
      C({x : ↥(H₁ ∩ H₂) // x ∉ B}, ↥(H₁ ∩ H₂)))) := fun k => by
    refine hnull (θ k) fun j => ?_
    have := congrFun (hψ0 j) k
    rw [hψc, Pi.zero_apply] at this
    rw [hdeg, ← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  choose F hF hF' using fun k => exists_log_of_isNull_restrict (θ k) (hθA k)
  choose G hG hG' using fun k => exists_log_of_isNull_restrict (θ k) (hθB k)
  choose φ hφ hφ' using fun k => exists_isSplit_of_logs (θ k) (hF k) (hF' k) (hG k) (hG' k)
  -- the domains
  let p : Fin r → periodicDomains edge P a' b' t := fun k =>
    ⟨(fun d => φ k (q d) - φ k w', 0),
      mem_periodicDomains.2 (isVertexDomain_iff_isDomain.2 (hdom (φ k) (hφ k)).1)⟩
  suffices hli : LinearIndependent ℤ p by
    simpa using hli.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro l hl
  have hzero : ∀ d, ∑ k, l k * (φ k (q d) - φ k w') = 0 := fun d => by
    have := congrFun (congrArg (fun x : periodicDomains edge P a' b' t => x.1.1) hl) d
    simpa [p, Finset.sum_apply, Prod.fst_sum] using this
  set n₀ : ℤ := ∑ k, l k * φ k w' with hn₀
  -- the combined map and its logarithms
  let Θ : C(↥(H₁ ∩ H₂), Circle) := ∏ k, θ k ^ l k
  have hΘ : ∀ x, Θ x = ∏ k, θ k x ^ l k := fun x => by
    simp only [Θ, ContinuousMap.prod_apply, ContinuousMap.zpow_apply]
  have hΘA : ∀ x ∉ A, Θ x = Circle.exp (∑ k, (l k : ℝ) * F k x) := fun x hx => by
    rw [hΘ, ← prod_zpow_exp]
    exact Finset.prod_congr rfl fun k _ => by rw [hF' k x hx]
  have hΘB : ∀ x ∉ B, Θ x = Circle.exp (∑ k, (l k : ℝ) * G k x) := fun x hx => by
    rw [hΘ, ← prod_zpow_exp]
    exact Finset.prod_congr rfl fun k _ => by rw [hG' k x hx]
  have hFl : ContinuousOn (fun x => ∑ k, (l k : ℝ) * F k x) Aᶜ :=
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hF k)
  have hGl : ContinuousOn (fun x => ∑ k, (l k : ℝ) * G k x) Bᶜ :=
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hG k)
  -- the combined function is constant
  have hΦ : ∀ x ∉ A ∪ B, (∑ k, (l k : ℝ) * F k x) - ∑ k, (l k : ℝ) * G k x =
      (∑ k, l k * φ k x : ℤ) * (2 * π) := fun x hx => by
    rw [← Finset.sum_sub_distrib, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, hφ' k x hx]
    push_cast
    ring
  have hconst : ∀ x ∉ A ∪ B, ∑ k, l k * φ k x = n₀ := by
    have hs : IsSplit A B fun x => ∑ k, l k * φ k x := by
      obtain ⟨ψ', hψ', hψ''⟩ := exists_isSplit_of_logs Θ
        hFl hΘA
        hGl hΘB
      intro x
      obtain ⟨U, hU, hxU, f, f', hf, hf', e⟩ := hψ' x
      refine ⟨U, hU, hxU, f, f', hf, hf', fun y hy => ?_⟩
      rw [← e y hy]
      exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne'
        ((hΦ y hy.2).symm.trans (hψ'' y hy.2))
    intro x hx
    refine ((hdom _ hs).2 (fun d => ?_) x hx)
    simpa [mul_sub, sub_eq_zero] using hzero d
  have hAc : IsClosed A := by
    refine IsClosed.preimage continuous_subtype_val ?_
    rw [show range (uncurry a) = ⋃ i, range (a i) by ext; simp [uncurry]]
    exact isClosed_iUnion_of_finite fun i =>
      (isCompact_range (h.lower_isEmbedding i).continuous).isClosed
  have hBc : IsClosed B := by
    refine IsClosed.preimage continuous_subtype_val ?_
    rw [show range (uncurry b) = ⋃ i, range (b i) by ext; simp [uncurry]]
    exact isClosed_iUnion_of_finite fun i =>
      (isCompact_range (h.upper_isEmbedding i).continuous).isClosed
  let L : ↥(H₁ ∩ H₂) → ℝ := fun x => if x ∈ A then
    (∑ k, (l k : ℝ) * G k x) + n₀ * (2 * π) else ∑ k, (l k : ℝ) * F k x
  have hdiff : ∀ x ∉ A ∪ B,
      ∑ k, (l k : ℝ) * F k x = (∑ k, (l k : ℝ) * G k x) + n₀ * (2 * π) := fun x hx => by
    rw [← sub_eq_iff_eq_add', hΦ x hx, hconst x hx]
  have hΘnull : IsNull Θ := by
    refine isNull_of_log_off_crossings hcode Θ (hAc.inter hBc) (L := L) ?_ fun x hx => ?_
    · intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      by_cases hxA : x ∈ A
      · have hxB : x ∉ B := fun hb => hx ⟨hxA, hb⟩
        refine ((hGl.add (continuousOn_const (c := (n₀ : ℝ) * (2 * π)))).continuousAt
          (hBc.isOpen_compl.mem_nhds hxB)).congr ?_
        filter_upwards [hBc.isOpen_compl.mem_nhds hxB] with y hy
        by_cases hyA : y ∈ A
        · simp only [L, if_pos hyA]; rfl
        · simp only [L, if_neg hyA, hdiff y fun hc => hc.elim hyA hy]; rfl
      · refine (hFl.continuousAt
          (hAc.isOpen_compl.mem_nhds hxA)).congr ?_
        filter_upwards [hAc.isOpen_compl.mem_nhds hxA] with y hy
        simp only [L, if_neg (show y ∉ A from hy)]
    · by_cases hxA : x ∈ A
      · simp only [L, if_pos hxA, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
        exact hΘB x fun hb => hx ⟨hxA, hb⟩
      · simp only [L, if_neg hxA]
        exact hΘA x hxA
  -- the degrees along the further loops
  have hrow : ∀ i, ∑ k, l k * c k i = 0 := fun i => by
    have e := congrArg (degree (γ i)) ((cls_prod_zpow Finset.univ θ l).symm.trans
      (cls_eq_zero_iff.2 hΘnull))
    rw [map_sum, map_zero] at e
    rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, degree_cls, hdeg]
    simp [hdual]
  intro k₀
  obtain ⟨v, hv⟩ := hψ (Pi.single k₀ 1)
  have : ∑ k, l k * ψ v k = 0 := by
    simp only [hψc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← mul_zero (v i), ← hrow i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simpa [hv, Pi.single_apply] using this

variable [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **A periodic domain without jumps along the upper circles vanishes.** -/
theorem eq_zero_of_isDomain_of_no_upper_jump (o : Manifold.Orientation (𝓡 3) M)
    (h : IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P)
    (hbs : HasBigonSquareFaces edge P) (hadm : IsAdmissibleCode edge P)
    (hc : IsDartCode edge circ) {f : Fin m × ZMod 4 → ℤ}
    (hf : HeegaardFloer.IsDomain edge P f ∅ ∅) (hjump : ∀ p, jump f (p, 1) = 0) : f = 0 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact funext fun d => (circ (d.1, false)).elim0
  have hup : ∀ d, endColour d = true → f (edge d) = f d := by
    rintro ⟨p, j⟩ hd
    have h1 := hjump p
    have h3 := hf.2.2 p
    have hj : j = 1 ∨ j = 3 := of_decide_eq_true hd
    rw [CodeDarts.apply_edge hc.edge_edge hf.1]
    simp only [jump, show (1 : ZMod 4) - 1 = 0 from rfl] at h1
    simp only [Finset.notMem_empty, if_false, sub_self] at h3
    rcases hj with rfl | rfl
    · simp only [show (1 : ZMod 4) - 1 = 0 from rfl]; omega
    · simp only [show (3 : ZMod 4) - 1 = 2 from rfl]; omega
  obtain ⟨D, e, w', hk, -, -, hw, hc'⟩ :=
    Surgery.exists_pointedDiagram_of_isCellCode o h hcode hadm hg
  subst e
  simp only [Fin.cast_refl, id_comp] at hc'
  have hoff : w' ∈ (Cells.cellPair D).off :=
    Cells.range_w_subset_off D ⟨⟨0, by omega⟩, hw _⟩
  have hcomp : ∀ c, ∀ x ∉ (Cells.cellPair D).union c,
      w' ∈ connectedComponentIn ((Cells.cellPair D).union c)ᶜ x := fun c x hx => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Cells.exists_w_mem_component D c x hx
    exact hw i ▸ hi
  rcases CodeCells.exists_isReading (P := Cells.cellPair D) hc' with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · exact hσ.eq_zero_of_no_jump hbs hoff hcomp true f hf.1 hf.2.1 hup
  · obtain ⟨h1, h2, -⟩ := hf.mirror hc.edge_edge
    have h0 := hσ.eq_zero_of_no_jump ((hasBigonSquareFaces_mirror hc.edge_edge).2 hbs) hoff hcomp
      true _ h1 h2 fun d hd => by
        have hd' : endColour (mirrorEnd d) = true := (Gadget.endColour_mirrorEnd d).trans hd
        have e1 : ∀ x : Fin m × ZMod 4, mirrorCorner (mirrorEnd x) = (x.1, x.2 - 1) := fun x =>
          Prod.ext rfl (show - -x.2 - 1 = x.2 - 1 by rw [neg_neg])
        have e2 : mirrorCorner d = ((mirrorEnd d).1, (mirrorEnd d).2 - 1) := rfl
        simp only [comp_apply, mirrorEdge, e1]
        rw [CodeDarts.apply_edge_sub_one hf.1, e2, ← CodeDarts.apply_edge hc.edge_edge hf.1,
          hup _ hd']
    funext d
    simpa using congrFun h0 (mirrorCorner d)

/-- **There are no more periodic domains** than the rank of the first homology. -/
theorem finrank_periodicDomains_le (o : Manifold.Orientation (𝓡 3) M)
    (h : IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P)
    (hbs : HasBigonSquareFaces edge P) (hadm : IsAdmissibleCode edge P)
    (hc : IsDartCode edge circ)
    (hH : ∀ x : M, Nonempty (Additive (Abelianization (FundamentalGroup M x)) ≃+ (Fin r → ℤ))) :
    finrank ℤ (periodicDomains edge P a' b' t) ≤ r := by
  classical
  obtain ⟨s, hs, hE⟩ := exists_endOrientation_equiv_coker h hcode
  set N := (crossingMatrix circ (crossingSign s)).mulVecLin with hN
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨E⟩ := hE x₀
  obtain ⟨E'⟩ := hH x₀
  have hq : finrank ℤ ((Fin g → ℤ) ⧸ LinearMap.range N) = r := by
    rw [hN, Matrix.range_mulVecLin]
    exact (E.symm.trans E').toIntLinearEquiv.finrank_eq.trans (finrank_fin_fun ℤ)
  have hker : finrank ℤ (LinearMap.ker N) = r := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range N)
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker N)
    rw [N.quotKerEquivRange.finrank_eq, finrank_fin_fun] at h2
    rw [hq, finrank_fin_fun] at h1
    omega
  let Ψ : periodicDomains edge P a' b' t →ₗ[ℤ] (Fin m → ℤ) :=
    { toFun := fun x p => (s (p, 1) : ℤ) * jump x.1.1 (p, 1)
      map_add' := fun x y => funext fun p => by
        simp only [Submodule.coe_add, Prod.fst_add, jump, Pi.add_apply]
        ring
      map_smul' := fun k x => funext fun p => by
        simp only [Submodule.coe_smul, Prod.smul_fst, jump, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  let R : (Fin g → ℤ) →ₗ[ℤ] (Fin m → ℤ) := LinearMap.funLeft ℤ ℤ fun p => circ (p, true)
  have hrange : LinearMap.range Ψ ≤ (LinearMap.ker N).map R := by
    rintro _ ⟨x, rfl⟩
    have hd := isVertexDomain_iff_isDomain.1 x.2
    obtain ⟨c, hj⟩ := CodeDarts.exists_jump_eq hc hs hd
    refine ⟨c true, CodeDarts.crossingMatrix_mulVec hc hs hd hj, funext fun p => ?_⟩
    show c true (circ (p, true)) = (s (p, 1) : ℤ) * jump x.1.1 (p, 1)
    have hcol : endColour (p, (1 : ZMod 4)) = true := by rw [endColour]; rfl
    rw [hj, hcol, ← mul_assoc, Int.units_coe_mul_self, one_mul]
  have hinj : LinearMap.ker Ψ = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
    refine Subtype.ext (Prod.ext ?_ (Subsingleton.elim _ _))
    refine eq_zero_of_isDomain_of_no_upper_jump o h hcode hbs hadm hc
      (isVertexDomain_iff_isDomain.1 x.2) fun p => ?_
    exact (mul_eq_zero.1 (congrFun hx p)).resolve_left (Units.ne_zero _)
  calc finrank ℤ (periodicDomains edge P a' b' t)
      = finrank ℤ (LinearMap.range Ψ) :=
        (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 hinj)).symm
    _ ≤ finrank ℤ ((LinearMap.ker N).map R) := Submodule.finrank_mono hrange
    _ ≤ finrank ℤ (LinearMap.ker N) := Submodule.finrank_map_le _ _
    _ = r := hker

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (r + 1)}
  {Y : Type*} [TopologicalSpace Y] {π₀ : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The rank**: on a nice admissible code of a manifold homeomorphic to a double cover branched
along a trivial link of `r + 1` components the periodic domains form a module of rank `r`. -/
theorem finrank_periodicDomains_of_unlink (o : Manifold.Orientation (𝓡 3) M)
    (hL : L.IsotopicB (Knot.unlink (r + 1)).toSphere) (hπ : IsDoubleBranchedCover π₀ L.carrier)
    (e : M ≃ₜ Y) (h : IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P)
    (hbs : HasBigonSquareFaces edge P) (hadm : IsAdmissibleCode edge P)
    (hc : IsDartCode edge circ) :
    finrank ℤ (periodicDomains edge P a' b' t) = r := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hH := fun x => nonempty_abelianization_equiv_of_unlink hL hπ e x
  exact le_antisymm (finrank_periodicDomains_le o h hcode hbs hadm hc hH)
    (le_finrank_periodicDomains h hcode hH)

end FloerAnalysis.BDC

end
