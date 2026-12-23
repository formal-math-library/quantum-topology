import Canon.Lemmas.DefectTQFT.AGS.BandOutside
import Canon.Lemmas.DefectTQFT.AGS.BandPunctured
import Canon.Lemmas.DefectTQFT.AGS.SeparatingBand
import Canon.Lemmas.Surface.PuncturedBasis.Basic
import Canon.Lemmas.Surface.TypeNormalForm

/-!
# The group of a surface less a point, cut along a band that does not separate

A band that does not separate a closed surface of genus `k + 1` and carries the removed point at
height one.  The group of the surface outside the strip is free on the handles and one circle, and
together with one loop through the strip it generates the group of the surface less the point; in
these generators the rim is a product of the relator of the outside and a commutator with the
core.

## Main results

* `DefectTQFT.AGS.exists_basis_of_two_circles`: the group of a surface with two boundary circles.
* `DefectTQFT.AGS.exists_generators_of_nonseparating`
-/

open Function Set Topology Surface FundamentalGroup
open Surface.FiniteOrderSimple (annulusMap core)
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace DefectTQFT.AGS

/-- **A surface with two boundary circles.**  Its group at a point of the first circle is free on
the handles and one generator, which is the first circle up to inversion; the second circle is,
up to inversion and along some path, the product of the relator and this generator. -/
theorem exists_basis_of_two_circles {A : Type} [TopologicalSpace A] {k : ℕ}
    (hA : IsOfType A k 2 0) (γ₀ γ₁ : C(Circle, A)) (h₀ : Injective γ₀) (h₁ : Injective γ₁)
    (hb₀ : ∀ z, ¬ IsPlanarAt (γ₀ z)) (hb₁ : ∀ z, ¬ IsPlanarAt (γ₁ z))
    (hd : Disjoint (range γ₀) (range γ₁)) :
    ∃ (e : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1) ≃* FundamentalGroup A (γ₀ 1)) (δ₀ δ₁ : ℤˣ)
      (p : Path (γ₀ 1) (γ₁ 1)),
      e (FreeGroup.of (Sum.inr 0) ^ (δ₀ : ℤ)) = circleClass γ₀ ∧
      fundamentalGroupMulEquivOfPath p
          (e ((FreeGroup.map Sum.inl (surfaceRelator k) * FreeGroup.of (Sum.inr 0)) ^ (δ₁ : ℤ))) =
        circleClass γ₁ := by
  have : ConnectedSpace A := hA.connectedSpace
  have : LocallyPathConnectedSpace A := hA.locallyPathConnectedSpace
  have : PathConnectedSpace A := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- the discs of the type
  obtain ⟨D, P, hD, hdisj, -, -, -⟩ := id hA
  have : CompactSpace (standard k) := isCompact_iff_compactSpace.1 (isCompact_standard k)
  have hT : IsOfType (standard k) k 0 0 := by
    refine ⟨fun j => j.elim0, ∅, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, rfl,
      ⟨((Homeomorph.setCongr ?_).trans (Homeomorph.Set.univ _)).symm⟩⟩
    simp
  let γ : Fin 2 → Circle → A := ![γ₀, γ₁]
  have hA' : IsOfType A k (2 + 0) 0 := hA
  obtain ⟨H, ε, hH⟩ := hA'.exists_homeomorph_compl_discs_of_circles
    (γ := γ) (by simp [Fin.forall_fin_two, γ, γ₀.continuous, γ₁.continuous])
    (by simp [Fin.forall_fin_two, γ, h₀, h₁])
    (by simp [Fin.forall_fin_two, γ, hb₀, hb₁])
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simpa [γ] using hd |
        simpa [γ] using hd.symm)
    (M := standard k) ⟨Homeomorph.refl _⟩ (E := D) hD hdisj
  -- off the centres of the discs
  let S : Set (standard k) := (range fun i => D i 0)ᶜ
  have hmem : ∀ a, (H a : standard k) ∈ S := fun a ⟨i, hi⟩ =>
    (H a).2 (mem_iUnion.2 ⟨i, 0, Metric.mem_ball_self one_pos, hi⟩)
  let κ : C(A, S) := ⟨fun a => ⟨H a, hmem a⟩, by fun_prop⟩
  obtain ⟨he, hhe⟩ := exists_homotopyEquiv_compl_balls hD hdisj IsEmbedding.subtypeVal
    (ι := ((↑) : S → standard k)) Subtype.range_coe κ
    (show IsEmbedding (fun a => (H a : standard k)) from
      IsEmbedding.subtypeVal.comp H.isEmbedding)
    (Set.ext fun y => ⟨fun ⟨a, ha⟩ => ha ▸ (H a).2, fun hy => ⟨H.symm ⟨y, hy⟩,
      congrArg Subtype.val (H.apply_symm_apply ⟨y, hy⟩)⟩⟩)
  have hbij : Bijective (FundamentalGroup.map κ (γ₀ 1)) :=
    hhe ▸ (mulEquivOfHomotopyEquiv he (γ₀ 1)).bijective
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_freeGroup_punctured (m := 1) hT
    (ι := ((↑) : S → standard k)) IsEmbedding.subtypeVal hD hdisj Subtype.range_coe (κ (γ₀ 1))
  let e₀ : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1) ≃* FundamentalGroup A (γ₀ 1) :=
    ψ.symm.trans (MulEquiv.ofBijective _ hbij).symm
  -- the two circles
  have hrep : ∀ (i : Fin 2) (c : C(Circle, A)), (∀ z, c z = γ i z) →
      ∃ δ : ℤˣ, RepresentsLoop (e₀ (peripheralWord k 1 i ^ (δ : ℤ))) c := by
    intro i c hc
    obtain ⟨η, hη⟩ := hψ i
    let c' : C(Circle, S) := κ.comp (c.comp ⟨fun z => z ^ ((ε i : ℤˣ) : ℤ), by fun_prop⟩)
    have h := hη c' fun z => by
      show (H (c (z ^ ((ε i : ℤˣ) : ℤ))) : standard k) = _
      rw [hc, hH]
      simp [← zpow_mul, ← Units.val_mul]
    refine ⟨η * ε i, ?_⟩
    have h' : RepresentsLoop (ψ.symm (peripheralWord k 1 i ^ (((η * ε i : ℤˣ)) : ℤ)))
        (κ.comp c) := by
      rcases Int.units_eq_one_or (ε i) with h1 | h1
      · rw [h1, mul_one]
        have hcc : c' = κ.comp c := ContinuousMap.ext fun z => by simp [c', h1]
        exact hcc ▸ h
      · rw [h1, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one, zpow_neg, map_inv]
        exact h.inv fun z => by simp [c', h1]
    -- pull back along the homotopy equivalence
    obtain ⟨q⟩ := PathConnectedSpace.joined (γ₀ 1) (c 1)
    have hq : RepresentsLoop ((fundamentalGroupMulEquivOfPath q).symm (circleClass c)) c :=
      representsLoop_symm_circleClass q
    obtain ⟨a, ha⟩ := isConj_iff.1 ((hq.map κ).isConj h')
    obtain ⟨a', rfl⟩ := hbij.2 a
    rw [← map_inv, ← map_mul, ← map_mul] at ha
    have e : e₀ (peripheralWord k 1 i ^ (((η * ε i : ℤˣ)) : ℤ)) =
        a' * (fundamentalGroupMulEquivOfPath q).symm (circleClass c) * a'⁻¹ := by
      show (MulEquiv.ofBijective _ hbij).symm (ψ.symm _) = _
      rw [MulEquiv.symm_apply_eq, ← ha]
      rfl
    exact e ▸ hq.conj a'
  obtain ⟨δ₀, hδ₀⟩ := hrep 0 γ₀ fun z => rfl
  obtain ⟨δ₁, hδ₁⟩ := hrep 1 γ₁ fun z => rfl
  obtain ⟨a, ha⟩ := isConj_iff.1 (hδ₀.isConj (representsLoop_circleClass γ₀))
  obtain ⟨p, hp⟩ := hδ₁.conj a
  refine ⟨e₀.trans (MulAut.conj a), δ₀, -δ₁, p, ?_, ?_⟩
  · rw [← ha, show peripheralWord k 1 0 = FreeGroup.of (Sum.inr 0) from
      peripheralWord_castSucc k 1 0]
    rfl
  · have hP : peripheralWord k 1 1 = (FreeGroup.map Sum.inl (surfaceRelator k) *
        FreeGroup.of (Sum.inr 0))⁻¹ := by
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, peripheralWord_last]
      simp [List.ofFn_succ]
    rw [hP, inv_zpow, ← zpow_neg, ← Units.val_neg] at hp
    exact hp

/-- If the rim is the core times a conjugate of the second circle inverted, and the second circle
is a relator times the first, then after conjugating the generators of the relator the rim is the
relator times a commutator with the core. -/
theorem exists_normalForm {G : Type*} [Group G] {k : ℕ} (Y : FreeGroup (Fin k ⊕ Fin k) →* G)
    {c t v q r : G} {δ₀ δ₁ : ℤˣ} (hq : q ^ (δ₀ : ℤ) = c)
    (hv : v = (Y (surfaceRelator k) * q) ^ (δ₁ : ℤ)) (hr : r = c * (t * v * t⁻¹)⁻¹)
    (htop : ∀ S : Subgroup G, Y.range ≤ S → c ∈ S → t ∈ S → S = ⊤) :
    ∃ (Y' : FreeGroup (Fin k ⊕ Fin k) →* G) (x x' z s : G),
      Y'.range ⊔ Subgroup.closure {x, s} = ⊤ ∧ (c = x ∨ c = x⁻¹) ∧
      (Y' (surfaceRelator k) = z ∨ Y' (surfaceRelator k) = z⁻¹) ∧ (x' = x ∨ x' = x⁻¹) ∧
      (r = z * (x * s * x' * s⁻¹) ∨ r⁻¹ = z * (x * s * x' * s⁻¹)) := by
  have htop' : ∀ a : G, a ∈ Subgroup.closure {c, t} →
      ((MulAut.conj a).toMonoidHom.comp Y).range ⊔ Subgroup.closure {c, t} = ⊤ := fun a ha => by
    refine htop _ ?_ (Subgroup.mem_sup_right (Subgroup.subset_closure (mem_insert _ _)))
      (Subgroup.mem_sup_right (Subgroup.subset_closure (mem_insert_of_mem _ rfl)))
    rintro _ ⟨y, rfl⟩
    have h : a⁻¹ * (MulAut.conj a).toMonoidHom.comp Y y * a = Y y := by simp [mul_assoc]
    rw [← h]
    exact mul_mem (mul_mem (inv_mem (Subgroup.mem_sup_right ha))
      (Subgroup.mem_sup_left ⟨y, rfl⟩)) (Subgroup.mem_sup_right ha)
  have hct : c * t ∈ Subgroup.closure {c, t} :=
    mul_mem (Subgroup.subset_closure (mem_insert _ _))
      (Subgroup.subset_closure (mem_insert_of_mem _ rfl))
  have hqc : q = c ∨ q = c⁻¹ := by
    rcases Int.units_eq_one_or δ₀ with rfl | rfl
    · exact Or.inl (by simpa using hq)
    · exact Or.inr (by simp [← hq])
  subst hr hv
  rcases Int.units_eq_one_or δ₁ with rfl | rfl
  · refine ⟨(MulAut.conj (c * t * q⁻¹)).toMonoidHom.comp Y, c, q⁻¹,
      (c * t * q⁻¹) * (Y (surfaceRelator k))⁻¹ * (c * t * q⁻¹)⁻¹, t, htop' _ (mul_mem hct ?_),
      Or.inl rfl, Or.inr ?_, ?_, Or.inl ?_⟩
    · rcases hqc with rfl | rfl
      · exact inv_mem (Subgroup.subset_closure (mem_insert _ _))
      · rw [inv_inv]
        exact Subgroup.subset_closure (mem_insert _ _)
    · simp [mul_assoc]
    · rcases hqc with rfl | rfl <;> simp
    · simp [mul_assoc]
  · refine ⟨(MulAut.conj (c * t)).toMonoidHom.comp Y, c, q,
      (c * t) * Y (surfaceRelator k) * (c * t)⁻¹, t, htop' _ hct,
      Or.inl rfl, Or.inl ?_, hqc, Or.inl ?_⟩
    · simp [mul_assoc]
    · simp [mul_assoc]

variable {g : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] {U : TopologicalSpace.Opens M}
  (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U)
  (hc : Continuous (annulusMap Ψ)) (hi : Injective (annulusMap Ψ))

omit [ConnectedSpace M] in
/-- **Generators along a band that does not separate.**  The group of a closed surface of genus
`g` less the point of the band is generated by a group of genus `g - 1`, the core and one more
element, and the rim is the relator of the first times a commutator with the core, up to
inversion. -/
theorem exists_generators_of_nonseparating (o : Manifold.Orientation (𝓡∂ 2) M)
    (hM : IsOfType M g 0 0) (hcon : IsPreconnected (core Ψ)ᶜ) :
    let c := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (bandCoreLoop hc hi))
    let r := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (bandRimLoop hc hi))
    ∃ (k : ℕ) (Y : FreeGroup (Fin k ⊕ Fin k) →* FundamentalGroup _ (bandBase hi))
      (x x' z t : FundamentalGroup _ (bandBase hi)),
      k + 1 = g ∧ Y.range ⊔ Subgroup.closure {x, t} = ⊤ ∧ (c = x ∨ c = x⁻¹) ∧
      (Y (surfaceRelator k) = z ∨ Y (surfaceRelator k) = z⁻¹) ∧
      (x' = x ∨ x' = x⁻¹) ∧
      (r = z * (x * t * x' * t⁻¹) ∨ r⁻¹ = z * (x * t * x' * t⁻¹)) := by
  intro c r
  have hΦ := FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ
  obtain ⟨k, hk, hA⟩ := exists_isOfType_outside Ψ o hM hcon
  have hin : ∀ h : ℝ, (h = 0 ∨ h = 2) → ∀ z, annulusMap Ψ (z, h) ∈ outsideBand Ψ := fun h hh z =>
    (annulusMap_mem_outsideBand Ψ _).2 (by rcases hh with rfl | rfl <;> simp)
  let γ₀ : C(Circle, ↥(outsideBand Ψ)) :=
    ⟨fun z => ⟨annulusMap Ψ (z, 0), hin 0 (Or.inl rfl) z⟩, by fun_prop⟩
  let γ₁ : C(Circle, ↥(outsideBand Ψ)) :=
    ⟨fun z => ⟨annulusMap Ψ (z, 2), hin 2 (Or.inr rfl) z⟩, by fun_prop⟩
  have hbd : ∀ h : ℝ, (h = 0 ∨ h = 2) → ∀ (z : Circle) (ha : annulusMap Ψ (z, h) ∈ outsideBand Ψ),
      ¬ IsPlanarAt (⟨_, ha⟩ : ↥(outsideBand Ψ)) := fun h hh z ha => by
    refine not_isPlanarAt_of_mem_closure_compl ha
      (FiniteOrderSimple.isPlanarAt_of_boundaryless _) ?_
    rw [outsideBand, compl_compl]
    refine image_closure_subset_closure_image hc ⟨(z, h), ?_, rfl⟩
    rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]
    rcases hh with rfl | rfl <;> simp
  obtain ⟨e, δ₀, δ₁, p, he₀, he₁⟩ := exists_basis_of_two_circles hA γ₀ γ₁
    (fun z z' h => (Prod.mk.inj (hi (show annulusMap Ψ (z, 0) = annulusMap Ψ (z', 0) from
      congrArg (fun a : ↥(outsideBand Ψ) => (a : M)) h))).1)
    (fun z z' h => (Prod.mk.inj (hi (show annulusMap Ψ (z, 2) = annulusMap Ψ (z', 2) from
      congrArg (fun a : ↥(outsideBand Ψ) => (a : M)) h))).1)
    (fun z => hbd 0 (Or.inl rfl) z _) (fun z => hbd 2 (Or.inr rfl) z _)
    (disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => by
      have h := (Prod.mk.inj (hi (show annulusMap Ψ (z, 0) = annulusMap Ψ (z', 2) from
        congrArg (fun a : ↥(outsideBand Ψ) => (a : M)) (hz.trans hz'.symm)))).2
      norm_num at h)
  have hne : ∀ a : ↥(outsideBand Ψ), (a : M) ∈ ({annulusMap Ψ (1, 1)}ᶜ : Set M) := fun a h =>
    a.2 ⟨(1, 1), ⟨mem_univ _, by norm_num⟩, h.symm⟩
  let iA : C(↥(outsideBand Ψ), ↥({annulusMap Ψ (1, 1)}ᶜ : Set M)) :=
    ⟨fun a => ⟨a, hne a⟩, by fun_prop⟩
  let X : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1) →* FundamentalGroup _ (bandBase hi) :=
    (FundamentalGroup.map iA (γ₀ 1)).comp e.toMonoidHom
  let β : Path (bandBase hi) (iA (γ₁ 1)) := bandArc hc hi 1 (Or.inl rfl) rfl
  let p' : Path (bandBase hi) (iA (γ₁ 1)) := p.map iA.continuous
  let l := p'.trans β.symm
  have hrel : r = c * (fromPath (Path.Homotopic.Quotient.mk l) *
      X ((FreeGroup.map Sum.inl (surfaceRelator k) * FreeGroup.of (Sum.inr 0)) ^ (δ₁ : ℤ)) *
      (fromPath (Path.Homotopic.Quotient.mk l))⁻¹)⁻¹ := by
    have h := bandRimLoop_eq_core_mul hc hi (x := iA (γ₁ 1)) rfl
      ((FundamentalGroup.circleLoop γ₁).map iA.continuous) (fun _ => rfl)
    refine h.trans (congrArg (fun y => c * y⁻¹) ?_)
    show fundamentalGroupMulEquivOfPath β.symm (FundamentalGroup.map iA (γ₁ 1) (circleClass γ₁)) = _
    rw [← he₁, map_fundamentalGroupMulEquivOfPath, ← fundamentalGroupMulEquivOfPath_trans]
    rfl
  obtain ⟨Y', x, x', z, s, h1, h2, h3, h4, h5⟩ := exists_normalForm
    (X.comp (FreeGroup.map Sum.inl)) (c := c) (t := fromPath (Path.Homotopic.Quotient.mk l))
    (q := X (FreeGroup.of (Sum.inr 0))) (δ₀ := δ₀) (δ₁ := δ₁) (r := r)
    (by
      rw [← map_zpow]
      exact congrArg (FundamentalGroup.map iA (γ₀ 1)) he₀)
    rfl (by rw [hrel]; simp only [map_zpow, map_mul, MonoidHom.comp_apply])
    (fun S hY hcS htS => by
      have hq : X (FreeGroup.of (Sum.inr 0)) ∈ S := by
        have h : X (FreeGroup.of (Sum.inr 0)) ^ (δ₀ : ℤ) = c := by
          rw [← map_zpow]
          exact congrArg (FundamentalGroup.map iA (γ₀ 1)) he₀
        rw [show X (FreeGroup.of (Sum.inr 0)) = c ^ (δ₀ : ℤ) by
          rw [← h, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]]
        exact zpow_mem hcS _
      have hX : ∀ w, X w ∈ S := fun w => by
        induction w using FreeGroup.induction_on with
        | C1 => rw [map_one]; exact one_mem S
        | of x =>
          rcases x with x | x
          · exact hY ⟨FreeGroup.of x, by rw [MonoidHom.comp_apply, FreeGroup.map.of]⟩
          · rwa [Subsingleton.elim x 0]
        | inv_of x hx => rw [map_inv]; exact inv_mem hx
        | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
      refine eq_top_of_band hΦ ?_ β p' (fun t => ?_) (fun t => (p t).2) hcS ?_ (fun ℓ hℓ => ?_) ?_
      · have : ConnectedSpace ↥(outsideBand Ψ) := hA.connectedSpace
        have : LocallyPathConnectedSpace ↥(outsideBand Ψ) := hA.locallyPathConnectedSpace
        have : PathConnectedSpace ↥(outsideBand Ψ) :=
          pathConnectedSpace_iff_connectedSpace.2 inferInstance
        have hr' : range iA = Subtype.val ⁻¹' outsideBand Ψ :=
          Set.ext fun y => ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
        exact hr' ▸ isPathConnected_range iA.continuous
      · refine ⟨_, ⟨mem_univ _, ?_⟩, (coe_bandArc hc hi 1 (Or.inl rfl) _ t).symm⟩
        exact ⟨by linarith [Real.cos_le_one (π * t)], by linarith [Real.neg_one_le_cos (π * t)]⟩
      · show r ∈ S
        rw [hrel]
        exact mul_mem hcS (inv_mem (mul_mem (mul_mem htS (hX _)) (inv_mem htS)))
      · let ℓ' : Path (γ₀ 1) (γ₀ 1) :=
          { toFun := fun t => ⟨ℓ t, hℓ t⟩
            continuous_toFun := by fun_prop
            source' := Subtype.ext (show (ℓ 0 : M) = _ by rw [ℓ.source]; rfl)
            target' := Subtype.ext (show (ℓ 1 : M) = _ by rw [ℓ.target]; rfl) }
        have h := hX (e.symm (fromPath (Path.Homotopic.Quotient.mk ℓ')))
        have h' : X (e.symm (fromPath (Path.Homotopic.Quotient.mk ℓ'))) =
            fromPath (Path.Homotopic.Quotient.mk ℓ) :=
          congrArg (FundamentalGroup.map iA (γ₀ 1))
            (e.apply_symm_apply (fromPath (Path.Homotopic.Quotient.mk ℓ')))
        exact h' ▸ h
      · have h : fromPath (Path.Homotopic.Quotient.mk (β.trans p'.symm)) =
            (fromPath (Path.Homotopic.Quotient.mk l))⁻¹ := by
          show Path.Homotopic.Quotient.mk _ = (Path.Homotopic.Quotient.mk l).symm
          rw [← Path.Homotopic.Quotient.mk_symm]
          exact congrArg _ ((Path.trans_symm p' β.symm).trans (by rw [Path.symm_symm])).symm
        exact h ▸ inv_mem htS)
  exact ⟨k, Y', x, x', z, s, hk, h1, h2, h3, h4, h5⟩

end DefectTQFT.AGS
