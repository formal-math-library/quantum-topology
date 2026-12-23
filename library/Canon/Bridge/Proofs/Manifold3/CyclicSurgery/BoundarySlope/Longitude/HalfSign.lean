/-
The circles of a half of a doubled surface bound it with one sign.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledHalves
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.RimSign
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.StableMappingClass.SeparatingCurve.BorderPiece

/-!
# One sign on the circles of a half

In an orientable manifold the circles of a half of a flat doubled surface run alike round it: the
half is a closed surface off a row of discs, with its circles on the rims with one sense.  So a map
to the circle has degree one on a given circle, minus one on another one and zero on the rest, and
in a free basis in which the circles are the peripheral words up to inversion all the inversions
are one.

## Main results

* `CyclicSurgery.Split.DoubledHalves.exists_circleDegree`: the degree between two circles.
* `CyclicSurgery.Split.DoubledHalves.exists_coherentBasis`: the basis.
-/

open Set Function Metric Topology FundamentalGroup Surface

noncomputable section

namespace CyclicSurgery.Split.DoubledHalves

variable {M : Type} [TopologicalSpace M] [CompactSpace M] {S : Split M}
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  (H : S.DoubledHalves)

include hor hbd hflat in
/-- **The degree between two circles.**  The group of a half maps to `ℤ` with one on the class of
one circle, minus one on another one and zero on the other circles. -/
theorem exists_circleDegree (b : Bool) (y : H.half b) {k k' : ℕ} (hk : decide (Odd k) = b)
    (hk' : decide (Odd k') = b) (hne : ¬ k ≡ k' [MOD 2 * S.num]) :
    ∃ χ : FundamentalGroup (H.half b) y →* Multiplicative ℤ,
      ∀ (l : ℕ) (f : C(Circle, H.half b)), (∀ u, (f u : M) = S.circle l u) →
        ∀ c, RepresentsLoop c f → χ c = Multiplicative.ofAdd
          (if l ≡ k [MOD 2 * S.num] then 1 else if l ≡ k' [MOD 2 * S.num] then -1 else 0) := by
  classical
  obtain ⟨W, _, j, P, _, _, _, hW, hWor, hj, hnum, -, hsurfP, hpos, hflatP⟩ :=
    S.exists_filling_position hor hbd hflat
  obtain ⟨C, hC, -, hone⟩ := P.exists_twoSidedCut hW hflatP
  have hn := S.num_pos
  -- the circles of the parity
  let idx : Fin S.num → ℕ := fun i => 2 * (i : ℕ) + cond b 1 0
  have hidx : ∀ i, idx i < 2 * S.num := fun i => by
    have := i.2
    cases b <;> simp only [idx, cond_true, cond_false] <;> omega
  have hpar : ∀ i, decide (Odd (idx i)) = b := fun i => by
    cases b <;> simp [idx, parity_simps]
  have hclass : ∀ {l : ℕ}, decide (Odd l) = b → ∃ i, l ≡ idx i [MOD 2 * S.num] := fun {l} hl => by
    have h2 : l % (2 * S.num) % 2 = l % 2 := Nat.mod_mul_right_mod l 2 S.num
    have hlt := Nat.mod_lt l (show 0 < 2 * S.num by omega)
    refine ⟨⟨l % (2 * S.num) / 2, by omega⟩, (Nat.mod_modEq l _).symm.trans ?_⟩
    have hlp : l % 2 = cond b 1 0 := by
      cases b <;> simp [Nat.odd_iff] at hl ⊢ <;> omega
    rw [show idx ⟨l % (2 * S.num) / 2, by omega⟩ = l % (2 * S.num) by simp only [idx]; omega]
  have heq : ∀ {i i'}, idx i ≡ idx i' [MOD 2 * S.num] → i = i' := fun {i i'} h => by
    have := h.eq_of_lt_of_lt (hidx i) (hidx i')
    exact Fin.ext (by simp only [idx] at this; omega)
  have hmem : ∀ i u, S.circle (idx i) u ∈ H.half b := fun i u => by
    have h := H.circle_mem (idx i) u
    rwa [hpar i] at h
  let γ : Fin S.num → C(Circle, H.half b) := fun i =>
    ⟨fun u => ⟨S.circle (idx i) u, hmem i u⟩, (S.circle _).continuous.subtype_mk _⟩
  have hcinj : ∀ {l : ℕ}, Injective (S.circle l) := fun {l} u v h =>
    congrArg (fun q : (Circle × Circle) × NNReal => q.1.1) (S.isOpenEmbedding_collar.injective h)
  -- the half off a row of discs
  obtain ⟨c, E, hc, hE, hEd, hEc, hEu⟩ := exists_discRow H.genus S.num
  obtain ⟨Hm, ε, hHm⟩ := (show IsOfType (H.half b) H.genus (S.num + 0) 0 from H.isOfType b)
    |>.exists_homeomorph_compl_discs_of_circles (k := S.num) (m := 0) (γ := fun i => γ i)
      (fun i => (γ i).continuous) (fun i u v h => hcinj (congrArg Subtype.val h))
      (fun i z => (H.not_isPlanarAt_iff b _).2 ⟨_, z, rfl⟩)
      (fun i i' hii => disjoint_left.2 fun x ⟨u, hu⟩ ⟨v, hv⟩ => hii (heq (S.modEq_of_circle_eq
        (congrArg Subtype.val (hu.trans hv.symm)))))
      (M := standard H.genus) ⟨Homeomorph.refl _⟩ (E := E) hE hEd
  let rim : Fin S.num → Circle → ℂ := fun i u => ((3 * i : ℕ) : ℂ) + rowRadius • (u : ℂ)
  have hrim : ∀ i u, (Hm (γ i u) : standard H.genus) = c (rim i (u ^ (ε i : ℤ))) := fun i u =>
    (hHm i u).trans (hEc i _)
  have hoff : ∀ z ∈ (⋃ i : Fin S.num, ball ((3 * i : ℕ) : ℂ) rowRadius)ᶜ,
      c z ∈ (⋃ i, E i '' ball 0 1)ᶜ := fun z hz h => by
    rw [hEu, hc.injective.mem_set_image] at h
    exact hz h
  let x₀ : H.half b := γ ⟨0, hn⟩ 1
  have hjs : ∀ x : H.half b, j x ∈ P.surface := fun x =>
    hsurfP ▸ mem_image_of_mem j (H.half_subset_surface b x.2)
  have hjt : ∀ x : H.half b, j x ∈ C.surface := fun x => hC.symm ▸ Or.inl (hjs x)
  let F : ℂ → C.surface := fun z =>
    if h : z ∈ (⋃ i : Fin S.num, ball ((3 * i : ℕ) : ℂ) rowRadius)ᶜ then
      ⟨j (Hm.symm ⟨c z, hoff z h⟩), hjt _⟩
    else ⟨j x₀, hjt x₀⟩
  have hFc : ContinuousOn F (⋃ i : Fin S.num, ball ((3 * i : ℕ) : ℂ) rowRadius)ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ((hj.continuous.comp (continuous_subtype_val.comp
      (Hm.symm.continuous.comp ((hc.continuous.comp continuous_subtype_val).subtype_mk
        fun z => hoff z z.2)))).subtype_mk fun z => hjt _) fun z => ?_
    show _ = F z
    simp only [F, dif_pos z.2, comp_apply]
  have hFi : InjOn F (⋃ i : Fin S.num, ball ((3 * i : ℕ) : ℂ) rowRadius)ᶜ := fun z hz z' hz' h => by
    simp only [F, dif_pos hz, dif_pos hz', Subtype.mk.injEq] at h
    exact hc.injective (congrArg Subtype.val
      (Hm.symm.injective (Subtype.ext (hj.injective h))))
  have hFs : ∀ z ∈ (⋃ i : Fin S.num, ball ((3 * i : ℕ) : ℂ) rowRadius)ᶜ,
      (F z : W) ∈ P.surface := fun z hz => by
    simp only [F, dif_pos hz]
    exact hjs _
  have hF : ∀ i u, (F (rim i (u ^ (ε i : ℤ))) : W) = P.rimPoint (idx i) u := fun i u => by
    have hz : rim i (u ^ (ε i : ℤ)) ∈ (⋃ i : Fin S.num, ball ((3 * i : ℕ) : ℂ) rowRadius)ᶜ :=
      fun h => (Hm (γ i u)).2 (hEu.symm.subset ⟨_, h, (hrim i u).symm⟩)
    have e : (⟨c (rim i (u ^ (ε i : ℤ))), hoff _ hz⟩ : ↥(⋃ i, E i '' ball 0 1)ᶜ) = Hm (γ i u) :=
      Subtype.ext (hrim i u).symm
    simp only [F, dif_pos hz, e, Homeomorph.symm_apply_apply]
    show j (S.circle (idx i) u) = _
    simpa [TubedPosition.rimPoint, hnum, Split.torus, Split.circle] using
      (hpos (u, Circle.exp (Real.pi * (idx i : ℝ) / S.num)) 0).symm
  have hε : ∀ i i', ε i = ε i' := fun i i' =>
    P.units_eq_of_parity hWor hC hone hFc hFi hFs (fun i => hnum ▸ hidx i) hF
      (decide_eq_decide.1 ((hpar i).trans (hpar i').symm))
  -- the map of degree one and minus one
  obtain ⟨i₀, hi₀⟩ := hclass hk
  obtain ⟨i₁, hi₁⟩ := hclass hk'
  obtain ⟨d, hd⟩ := exists_degreeMap_discRow hc (i₀ := i₀) (i₁ := i₁)
    fun h => hne (hi₀.trans (h ▸ hi₁.symm))
  let D : C(H.half b, Circle) := d.comp
    ⟨fun x => ⟨Hm x, hEu ▸ (Hm x).2⟩, (continuous_subtype_val.comp Hm.continuous).subtype_mk _⟩
  refine ⟨(zpowGroupHom (ε i₀ : ℤ)).comp
    ((Circle.fundamentalGroupEquiv (D y)).toMonoidHom.comp (FundamentalGroup.map D y)),
    fun l f hf g hg => ?_⟩
  obtain ⟨i, hi⟩ := hclass (H.decide_odd_eq (u := 1) (hf 1 ▸ (f 1).2))
  obtain rfl : f = γ i := ContinuousMap.ext fun u => Subtype.ext
    ((hf u).trans (DFunLike.congr_fun (S.circle_eq_of_modEq hi) u))
  have hval := (Circle.representsLoop_iff _ _).1 (hg.map D)
  rw [show D.comp (γ i) = d.comp ⟨fun u => ⟨Hm (γ i u), hEu ▸ (Hm (γ i u)).2⟩,
      (continuous_subtype_val.comp (Hm.continuous.comp (γ i).continuous)).subtype_mk _⟩ from rfl,
    hd i (ε i) _ (hrim i)] at hval
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, zpowGroupHom_apply]
  rw [hval, ← ofAdd_zsmul, smul_eq_mul, hε i i₀]
  have hiff : ∀ {k : ℕ} {i' : Fin S.num}, k ≡ idx i' [MOD 2 * S.num] →
      (i = i' ↔ l ≡ k [MOD 2 * S.num]) := fun {k i'} hki =>
    ⟨fun h => hi.trans (h ▸ hki.symm), fun h => heq (hi.symm.trans (h.trans hki))⟩
  have hsq : ((ε i₀ : ℤ) * (ε i₀ : ℤ)) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  simp only [hiff hi₀, hiff hi₁, mul_ite, mul_neg, hsq, mul_zero]

include hor hbd hflat in
/-- **The basis.**  The group of a half at every point is free so that its circles are the
peripheral words, all inverted or none, the same at every point. -/
theorem exists_coherentBasis {m : ℕ} (hm : S.num = m + 1) (b : Bool) :
    ∃ δ : ℤˣ, ∀ y : H.half b, ∃ Φ : FundamentalGroup (H.half b) y ≃*
        FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m),
      ∀ (j : Fin (m + 1)) (f : C(Circle, H.half b)),
        (∀ u, (f u : M) = S.circle (2 * (j : ℕ) + cond b 1 2) u) →
          RepresentsLoop (Φ.symm (peripheralWord H.genus m j ^ (δ : ℤ))) f := by
  classical
  have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected b)
  obtain ⟨y⟩ : Nonempty (H.half b) := inferInstance
  let p : ℕ := cond b 1 2
  have hpar : ∀ j : ℕ, decide (Odd (2 * j + p)) = b := fun j => by
    cases b <;> simp [p, parity_simps]
  have heq : ∀ {i i' : Fin (m + 1)},
      2 * (i : ℕ) + p ≡ 2 * (i' : ℕ) + p [MOD 2 * S.num] → i = i' := fun {i i'} h => by
    have h' := (Nat.ModEq.add_right_cancel' p h).eq_of_lt_of_lt
      (by have := i.2; omega) (by have := i'.2; omega)
    exact Fin.ext (by omega)
  have hmem : ∀ (j : ℕ) u, S.circle (2 * j + p) u ∈ H.half b := fun j u => by
    have h := H.circle_mem (2 * j + p) u
    rwa [hpar j] at h
  let γ : Fin (m + 1) → C(Circle, H.half b) := fun j =>
    ⟨fun u => ⟨S.circle (2 * (j : ℕ) + p) u, hmem j u⟩, (S.circle _).continuous.subtype_mk _⟩
  obtain ⟨Φ, hΦ⟩ := StableMappingClass.exists_mulEquiv_circles
    (show IsOfType (H.half b) H.genus (m + 1) 0 from hm ▸ H.isOfType b) γ
    (fun j u v h => congrArg (fun q : (Circle × Circle) × NNReal => q.1.1)
      (S.isOpenEmbedding_collar.injective (congrArg Subtype.val h)))
    (fun j z => (H.not_isPlanarAt_iff b _).2 ⟨_, z, rfl⟩)
    (fun i i' hii => disjoint_left.2 fun x ⟨u, hu⟩ ⟨v, hv⟩ => hii (heq (S.modEq_of_circle_eq
      (congrArg Subtype.val (hu.trans hv.symm))))) y
  choose δ c hc hval using hΦ
  have hδ : ∀ j, δ j = δ 0 := fun j => by
    by_contra hj
    have hj0 : j ≠ 0 := fun h => hj (h ▸ rfl)
    obtain ⟨χ, hχ⟩ := H.exists_circleDegree hor hbd hflat b y
      (hpar (j : ℕ)) (hpar ((0 : Fin (m + 1)) : ℕ)) fun h => hj0 (heq h)
    let ψ : FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m) →* Multiplicative ℤ :=
      χ.comp Φ.symm.toMonoidHom
    let v : Fin (m + 1) → ℤ := fun i => if i = j then 1 else if i = 0 then -1 else 0
    have hψ : ∀ i, ψ (peripheralWord H.genus m i) = Multiplicative.ofAdd ((δ i : ℤ) * v i) :=
      fun i => by
      have h := hχ _ (γ i) (fun _ => rfl) _ (hc i)
      rw [← Φ.symm_apply_apply (c i), hval i, map_zpow, map_zpow] at h
      have hw : ψ (peripheralWord H.genus m i) =
          ((ψ (peripheralWord H.genus m i)) ^ (δ i : ℤ)) ^ (δ i : ℤ) := by
        rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
      rw [hw, show ψ (peripheralWord H.genus m i) ^ (δ i : ℤ) = _ from h, ← ofAdd_zsmul,
        smul_eq_mul]
      have hiff : ∀ i' : Fin (m + 1),
          (2 * (i : ℕ) + p ≡ 2 * (i' : ℕ) + p [MOD 2 * S.num]) = (i = i') := fun i' =>
        propext ⟨heq, fun h => h ▸ Nat.ModEq.refl _⟩
      simp only [hiff, v]
    have hrel : ∏ i, ψ (peripheralWord H.genus m i) = 1 := by
      rw [Fin.prod_univ_castSucc, peripheralWord_last, map_inv, map_mul, map_list_prod,
        List.map_ofFn, List.prod_ofFn]
      have hr : ψ (FreeGroup.map Sum.inl (surfaceRelator H.genus)) = 1 := by
        rw [surfaceRelator, map_list_prod, map_list_prod]
        exact List.prod_eq_one fun x hx => by
          simp only [List.map_map, List.mem_map, List.mem_ofFn] at hx
          obtain ⟨a, ⟨i, rfl⟩, rfl⟩ := hx
          simp
      simp [hr]
    have hsum : ∑ i, (δ i : ℤ) * v i = 0 := by
      have h := congrArg Multiplicative.toAdd hrel
      simpa [hψ, toAdd_prod, mul_comm] using h
    rw [Finset.sum_eq_add j 0 hj0 (fun i _ hi => by simp [v, hi.1, hi.2]) (by simp) (by simp)]
      at hsum
    simp only [v, if_neg hj0.symm, if_true, mul_one, mul_neg] at hsum
    exact hj (Units.ext (by linarith))
  refine ⟨δ 0, fun y' => ?_⟩
  let e := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath y' y)
  refine ⟨e.trans Φ, fun j f hf => (representsLoop_mulEquivOfPath_iff
    (PathConnectedSpace.somePath y' y)).1 ?_⟩
  obtain rfl : f = γ j := ContinuousMap.ext fun u => Subtype.ext (hf u)
  show RepresentsLoop (e (e.symm (Φ.symm _))) _
  rw [e.apply_symm_apply, ← hδ j, ← hval j, Φ.symm_apply_apply]
  exact hc j

end CyclicSurgery.Split.DoubledHalves

end
