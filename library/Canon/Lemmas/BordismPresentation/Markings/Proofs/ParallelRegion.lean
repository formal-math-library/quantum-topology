/-
Two curves with an annular region between them are parallel.
-/
import Canon.Lemmas.BordismPresentation.Markings.Nerve.Parallel
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PlaneImage
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CutModel
import Canon.Lemmas.Surface.ClosedTypes.SmallGluings

/-!
# A piece of genus zero between two curves

A piece of a surface cut along curves whose model has genus zero and two boundary circles, on two
different curves, is with these curves a closed annulus.  Continued by outer halves of collars of
the curves it is a cylinder, so the two curves are parallel.

## Main results

* `BordismPresentation.Markings.CutModel.isParallelIn`
-/

noncomputable section

open Set Topology Surface Function
open scoped Manifold ContDiff

namespace BordismPresentation.Markings

variable {S : Type*} [TopologicalSpace S] {U V : Set S}

/-- With two boundary circles, each is one of any two different ones. -/
theorem eq_or_eq_of_eq_two {n : ℕ} (hn : n = 2) {k l : Fin n} (hkl : k ≠ l) (e : Fin n) :
    e = k ∨ e = l := by
  subst hn
  revert k l e
  decide

namespace CutModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  [ChartedSpace H S] {I : ModelWithCorners ℝ E H} {C : Set (Set S)} {W : Set S} {K : Type}
  [TopologicalSpace K] [CompactSpace K] [T2Space S] {T : CutModel I C W K} {k l : Fin T.holes}

/-- The closure of a piece of genus zero between two different curves is a closed cylinder. -/
theorem exists_cylinder (hg : T.genus = 0) (hh : T.holes = 2) (hkl : k ≠ l)
    (hd : Disjoint (range (T.toFun ∘ T.rim k)) (range (T.toFun ∘ T.rim l)))
    (hk : Disjoint W (range (T.toFun ∘ T.rim k))) (hl : Disjoint W (range (T.toFun ∘ T.rim l))) :
    ∃ (f : Circle × unitInterval → S) (ε ε' : ℤˣ), IsClosedEmbedding f ∧ range f = closure W ∧
      closure W = W ∪ (range (T.toFun ∘ T.rim k) ∪ range (T.toFun ∘ T.rim l)) ∧
      (∀ z, f (z, 0) = T.toFun (T.rim k (z ^ (ε : ℤ)))) ∧
      ∀ z, f (z, 1) = T.toFun (T.rim l (z ^ (ε' : ℤ))) := by
  classical
  have hall := eq_or_eq_of_eq_two hh hkl
  have hK : IsOfType K 0 2 0 := by
    have h := T.isOfType
    rwa [hg, hh] at h
  obtain ⟨H, ε, hH⟩ := hK.exists_homeomorph_of_circles isOfType_cylinder
    (γ := ![T.rim k, T.rim l])
    (fun e => by fin_cases e <;> exact T.continuous_rim _)
    (fun e => by fin_cases e <;> exact T.injective_rim _)
    (fun e z => by fin_cases e <;> exact T.not_isPlanarAt_rim _ _)
    (fun a b h => by
      fin_cases a <;> fin_cases b
      exacts [absurd rfl h, T.disjoint_rim hkl, T.disjoint_rim hkl.symm, absurd rfl h])
    (δ := fun e w => (w, if e = 1 then 1 else 0)) (fun e => by fun_prop)
    (fun e w w' h => congrArg Prod.fst h)
    (fun e w => not_isPlanarAt_cylinder_end w (by split_ifs <;> simp))
    (fun a b h => disjoint_left.2 (by
      rintro x ⟨z, rfl⟩ ⟨w, hw⟩
      fin_cases a <;> fin_cases b <;> simp at hw h))
  have h0 : ∀ w, H.symm (w, 0) = T.rim k (w ^ (ε 0 : ℤ)) := fun w => by
    rw [Homeomorph.symm_apply_eq]
    refine Eq.symm ((hH 0 _).trans ?_)
    rw [zpow_units_zpow_units]
    rfl
  have h1 : ∀ w, H.symm (w, 1) = T.rim l (w ^ (ε 1 : ℤ)) := fun w => by
    rw [Homeomorph.symm_apply_eq]
    refine Eq.symm ((hH 1 _).trans ?_)
    rw [zpow_units_zpow_units]
    rfl
  have hkind : ∀ x, IsPlanarAt x ∧ T.toFun x ∈ W ∨
      (∃ z, x = T.rim k z) ∨ ∃ z, x = T.rim l z := fun x => by
    by_cases hx : IsPlanarAt x
    · exact Or.inl ⟨hx, T.image_eq.subset (mem_image_of_mem _ hx)⟩
    · obtain ⟨e, z, rfl⟩ := T.exists_rim x hx
      rcases hall e with rfl | rfl
      exacts [Or.inr (Or.inl ⟨z, rfl⟩), Or.inr (Or.inr ⟨z, rfl⟩)]
  have hinj : Injective T.toFun := by
    intro x y h
    rcases hkind x with ⟨hx, hxV⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩ <;>
      rcases hkind y with ⟨hy, hyV⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact T.injOn hx hy h
    · exact absurd ⟨w, h.symm⟩ (disjoint_left.1 hk hxV)
    · exact absurd ⟨w, h.symm⟩ (disjoint_left.1 hl hxV)
    · exact absurd ⟨z, h⟩ (disjoint_left.1 hk hyV)
    · rw [T.injective_side k h]
    · exact absurd ⟨w, h.symm⟩ (disjoint_left.1 hd (mem_range_self z))
    · exact absurd ⟨z, h⟩ (disjoint_left.1 hl hyV)
    · exact absurd ⟨w, h.symm⟩ (disjoint_right.1 hd (mem_range_self z))
    · rw [T.injective_side l h]
  refine ⟨T.toFun ∘ H.symm, ε 0, ε 1,
    (T.continuous.isClosedEmbedding hinj).comp H.symm.isClosedEmbedding, ?_, ?_,
    fun z => by simp [h0], fun z => by simp [h1]⟩
  · rw [H.symm.surjective.range_comp, T.range_eq]
  · refine Subset.antisymm (fun y hy => ?_) (union_subset subset_closure ?_)
    · obtain ⟨x, rfl⟩ := T.range_eq.symm.subset hy
      rcases hkind x with ⟨-, hxV⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩
      exacts [Or.inl hxV, Or.inr (Or.inl (mem_range_self z)), Or.inr (Or.inr (mem_range_self z))]
    · rw [← T.range_eq]
      exact union_subset (range_comp_subset_range _ _) (range_comp_subset_range _ _)

end CutModel

/-- A curve on the rim of an embedded closed cylinder has a collar whose negative half misses
the cylinder and which lies in a given open set round the curve. -/
theorem exists_outerCollar {f : Circle × unitInterval → S} (hf : IsClosedEmbedding f)
    (hVo : IsOpen V) (hV : closure V = range f)
    {κ : Circle × ℝ → S} (hκ : IsOpenEmbedding κ)
    (hmeet : ∀ p : Circle × ℝ, κ p ∈ closure V → κ p ∉ V → p.2 = 0) {a : unitInterval}
    (ha : a = 0 ∨ a = 1) (hrim : ∀ z, ∃ w, f (w, a) = κ (z, 0)) (hUo : IsOpen U)
    (hU : ∀ z, κ (z, 0) ∈ U) (hpl : ∀ y ∈ U, IsPlanarAt y) :
    ∃ c : Circle × ℝ → S, Continuous c ∧ Injective c ∧ (∀ z, c (z, 0) = κ (z, 0)) ∧
      range c ⊆ range κ ∩ U ∧ ∀ z t, t < 0 → c (z, t) ∉ closure V := by
  -- one of the two halves of the collar misses the cylinder
  obtain ⟨σ, hσ, hout⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ z t, t < 0 → κ (z, σ * t) ∉ closure V := by
    have hhalf : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        (∀ z t, t < 0 → κ (z, σ * t) ∈ V) ∨ ∀ z t, t < 0 → κ (z, σ * t) ∉ closure V := by
      intro σ hσ
      have hc : IsPreconnected ((fun p : Circle × ℝ => κ (p.1, σ * p.2)) '' (univ ×ˢ Iio 0)) :=
        (isPreconnected_univ.prod isPreconnected_Iio).image _
          (hκ.continuous.comp (by fun_prop)).continuousOn
      have hcov : ∀ y ∈ (fun p : Circle × ℝ => κ (p.1, σ * p.2)) '' (univ ×ˢ Iio 0),
          y ∈ V ∨ y ∈ (closure V)ᶜ := by
        rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
        refine or_iff_not_imp_left.2 fun h1 h2 => ?_
        have h3 : σ * t = 0 := hmeet _ h2 h1
        rcases hσ with rfl | rfl <;> linarith [show t < 0 from ht]
      rcases hc.subset_or_subset hVo isClosed_closure.isOpen_compl
        (disjoint_left.2 fun y hy hy' => hy' (subset_closure hy)) hcov with h | h
      · exact Or.inl fun z t ht => h ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩
      · exact Or.inr fun z t ht => h ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩
    rcases hhalf 1 (Or.inl rfl) with h₁ | h₁
    swap; · exact ⟨1, Or.inl rfl, h₁⟩
    rcases hhalf (-1) (Or.inr rfl) with h₂ | h₂
    swap; · exact ⟨-1, Or.inr rfl, h₂⟩
    exfalso
    have hsub : range κ ⊆ range f := by
      rintro _ ⟨⟨z, t⟩, rfl⟩
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact hV ▸ subset_closure (by simpa using h₁ z t ht)
      · obtain ⟨w, hw⟩ := hrim z
        exact ⟨_, hw⟩
      · exact hV ▸ subset_closure (by simpa using h₂ z (-t) (by linarith))
    obtain ⟨w, hw⟩ := hrim 1
    refine not_isPlanarAt_cylinder_end w ha ?_
    have he : IsOpenEmbedding (fun x : f ⁻¹' range κ => (⟨f x, x.2⟩ : range κ)) := by
      refine (IsEmbedding.toHomeomorphOfSurjective (f := fun x : f ⁻¹' range κ =>
        (⟨f x, x.2⟩ : range κ)) ?_ ?_).isOpenEmbedding
      · exact .of_comp (by fun_prop) continuous_subtype_val
          (hf.isEmbedding.comp IsEmbedding.subtypeVal)
      · rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := hsub hy
        exact ⟨⟨x, hy⟩, rfl⟩
    have hwm : (w, a) ∈ f ⁻¹' range κ := ⟨(1, 0), hw.symm⟩
    have ho : IsOpen (f ⁻¹' range κ) := hκ.isOpen_range.preimage hf.continuous
    rw [show ((w, a) : Circle × unitInterval) = Subtype.val (⟨_, hwm⟩ : f ⁻¹' range κ) from rfl,
      isPlanarAt_iff_of_isOpenEmbedding ho.isOpenEmbedding_subtypeVal,
      ← isPlanarAt_iff_of_isOpenEmbedding he,
      ← isPlanarAt_iff_of_isOpenEmbedding hκ.isOpen_range.isOpenEmbedding_subtypeVal]
    show IsPlanarAt (f (w, a))
    rw [hw]
    exact hpl _ (hU 1)
  -- squeeze into the open set
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ))) (hUo.preimage hκ.continuous)
    fun ⟨z, t⟩ ⟨_, ht⟩ => (show t = 0 from ht) ▸ hU z
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  have hg0 : ((orderIsoIooNegOneOne ℝ 0 : Ioo (-1 : ℝ) 1) : ℝ) = 0 := by
    simp [orderIsoIooNegOneOne, Set.codRestrict]
  let g : ℝ → ℝ := fun t => σ * (δ * (orderIsoIooNegOneOne ℝ t : ℝ))
  have hgc : Continuous g :=
    continuous_const.mul (continuous_const.mul (continuous_subtype_val.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.continuous))
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨fun p => κ (p.1, g p.2), hκ.continuous.comp (by fun_prop), fun p q h => ?_,
    fun z => by simp [g, hg0], ?_, fun z t ht => hout z _ ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hκ.injective h)
    exact Prod.ext h1 ((orderIsoIooNegOneOne ℝ).injective (Subtype.ext
      (mul_left_cancel₀ hδ.ne' (mul_left_cancel₀ hσ0 h2))))
  · rintro _ ⟨⟨z, t⟩, rfl⟩
    refine ⟨mem_range_self _, huv (mk_mem_prod (hu (mem_univ z)) (hsub ?_))⟩
    have hb := abs_lt.2 (orderIsoIooNegOneOne ℝ t).2
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    rcases hσ with rfl | rfl <;>
      simpa [g, abs_mul, abs_of_pos hδ] using mul_lt_of_lt_one_right hδ hb
  · refine mul_neg_of_pos_of_neg hδ ?_
    have h := Subtype.coe_lt_coe.2 ((orderIsoIooNegOneOne ℝ).strictMono ht)
    rwa [hg0] at h

variable [T2Space S]

/-- An embedded closed cylinder which is the closure of an open set and ends on two collared
curves makes them parallel. -/
theorem isParallelIn_of_cylinder {f : Circle × unitInterval → S} (hf : IsClosedEmbedding f)
    (hVo : IsOpen V) (hfr : range f = closure V) {κ κ' : Circle × ℝ → S} (hκ : IsOpenEmbedding κ)
    (hκ' : IsOpenEmbedding κ') (hκd : Disjoint (range κ) (range κ'))
    (hcl : closure V ⊆
      V ∪ ((range fun z => κ (z, 0)) ∪ range fun z => κ' (z, 0))) {ε ε' : ℤˣ}
    (hf0 : ∀ z, f (z, 0) = κ (z ^ (ε : ℤ), 0)) (hf1 : ∀ z, f (z, 1) = κ' (z ^ (ε' : ℤ), 0))
    (hUo : IsOpen U) (hpl : ∀ y ∈ U, IsPlanarAt y) (hVU : V ⊆ U) (hU : ∀ z, κ (z, 0) ∈ U)
    (hU' : ∀ z, κ' (z, 0) ∈ U) :
    IsParallelIn U (range fun z => κ (z, 0)) (range fun z => κ' (z, 0)) := by
  have hmeet : ∀ {η η' : Circle × ℝ → S}, IsOpenEmbedding η → Disjoint (range η) (range η') →
      closure V ⊆ V ∪ ((range fun z => η (z, 0)) ∪ range fun z => η' (z, 0)) →
        ∀ p, η p ∈ closure V → η p ∉ V → p.2 = 0 := by
    intro η η' hη hd hcl p hp hpV
    rcases (hcl hp).resolve_left hpV with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact (congrArg Prod.snd (hη.injective hz)).symm
    · exact absurd ⟨(z, 0), hz⟩ (disjoint_left.1 hd (mem_range_self p))
  obtain ⟨a, hac, hai, ha0, haU, hout⟩ := exists_outerCollar hf hVo hfr.symm hκ
    (hmeet hκ hκd hcl) (a := 0) (Or.inl rfl)
    (fun z => ⟨z ^ (ε : ℤ), by rw [hf0, zpow_units_zpow_units]⟩) hUo hU hpl
  obtain ⟨b, hbc, hbi, hb0, hbU, hout'⟩ := exists_outerCollar hf hVo hfr.symm hκ'
    (hmeet hκ' hκd.symm (by rwa [union_comm (range fun z => κ' (z, 0))])) (a := 1) (Or.inr rfl)
    (fun z => ⟨z ^ (ε' : ℤ), by rw [hf1, zpow_units_zpow_units]⟩) hUo hU' hpl
  let φ : Circle × ℝ → S := fun p => if p.2 ≤ 0 then a (p.1 ^ (ε : ℤ), p.2) else
    if p.2 ≤ 1 then f (p.1, projIcc 0 1 zero_le_one p.2) else b (p.1 ^ (ε' : ℤ), 1 - p.2)
  have hmid : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, φ (z, t) = f (z, projIcc 0 1 zero_le_one t) := by
    intro z t ht
    simp only [φ]
    rw [if_pos ht.2]
    split_ifs with h
    · obtain rfl : t = 0 := le_antisymm h ht.1
      rw [ha0, ← hf0, projIcc_left]
      rfl
    · rfl
  have hφc : Continuous φ := by
    refine Continuous.if_le (hac.comp (by fun_prop)) ?_ continuous_snd continuous_const
      fun p hp => ?_
    · exact Continuous.if_le (hf.continuous.comp (by fun_prop)) (hbc.comp (by fun_prop))
        continuous_snd continuous_const fun p hp => by
          show f _ = b _
          rw [hp, sub_self, hb0, ← hf1, projIcc_right]
          rfl
    · show a _ = if p.2 ≤ 1 then _ else _
      rw [hp, if_pos zero_le_one, ha0, ← hf0, projIcc_left]
      rfl
  have hkind : ∀ p : Circle × ℝ,
      (p.2 < 0 ∧ φ p ∈ range κ ∧ φ p ∉ closure V ∧ φ p = a (p.1 ^ (ε : ℤ), p.2)) ∨
      (p.2 ∈ Icc (0 : ℝ) 1 ∧ φ p ∈ closure V ∧ φ p = f (p.1, projIcc 0 1 zero_le_one p.2)) ∨
      (1 < p.2 ∧ φ p ∈ range κ' ∧ φ p ∉ closure V ∧ φ p = b (p.1 ^ (ε' : ℤ), 1 - p.2)) := by
    intro p
    rcases lt_or_ge p.2 0 with h | h
    · have e : φ p = a (p.1 ^ (ε : ℤ), p.2) := if_pos h.le
      exact Or.inl ⟨h, e ▸ (haU (mem_range_self _)).1, e ▸ hout _ _ h, e⟩
    rcases le_or_gt p.2 1 with h' | h'
    · have e := hmid p.1 p.2 ⟨h, h'⟩
      exact Or.inr (Or.inl ⟨⟨h, h'⟩, hfr ▸ e ▸ mem_range_self _, e⟩)
    · have e : φ p = b (p.1 ^ (ε' : ℤ), 1 - p.2) := by
        simp only [φ]
        rw [if_neg (by linarith), if_neg h'.not_ge]
      exact Or.inr (Or.inr ⟨h', e ▸ (hbU (mem_range_self _)).1,
        e ▸ hout' _ _ (by linarith), e⟩)
  have hzpow : ∀ (u : ℤˣ) {z w : Circle}, z ^ (u : ℤ) = w ^ (u : ℤ) → z = w := fun u z w h => by
    rw [← zpow_units_zpow_units u z, h, zpow_units_zpow_units]
  have hφi : Injective φ := by
    intro p q h
    have hij' := disjoint_left.1 hκd
    rcases hkind p with ⟨hp, hpκ, hpV, ep⟩ | ⟨hp, hpV, ep⟩ | ⟨hp, hpκ, hpV, ep⟩ <;>
      rcases hkind q with ⟨hq, hqκ, hqV, eq⟩ | ⟨hq, hqV, eq⟩ | ⟨hq, hqκ, hqV, eq⟩ <;>
        rw [h] at hpV <;> try exact absurd hpV hqV
    all_goals first | exact absurd hqV hpV | skip
    · have := hai (ep.symm.trans (h.trans eq))
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (hzpow ε this.1) this.2
    · exact absurd (h ▸ hqκ) (hij' hpκ)
    · have := hf.injective (ep.symm.trans (h.trans eq))
      simp only [Prod.mk.injEq, projIcc_of_mem zero_le_one hp, projIcc_of_mem zero_le_one hq,
        Subtype.mk.injEq] at this
      exact Prod.ext this.1 this.2
    · exact absurd hpκ (hij' (h ▸ hqκ))
    · have := hbi (ep.symm.trans (h.trans eq))
      simp only [Prod.mk.injEq, sub_right_inj] at this
      exact Prod.ext (hzpow ε' this.1) this.2
  have hφU : range φ ⊆ U := by
    rintro _ ⟨p, rfl⟩
    rcases hkind p with ⟨-, -, -, e⟩ | ⟨-, hV', -⟩ | ⟨-, -, -, e⟩
    · exact e ▸ (haU (mem_range_self _)).2
    · exact union_subset hVU (union_subset (range_subset_iff.2 hU) (range_subset_iff.2 hU'))
        (hcl hV')
    · exact e ▸ (hbU (mem_range_self _)).2
  have hopen : IsOpenMap φ := fun W hW => by
    have hc : ContinuousOn Homeomorph.toCylinder ({0}ᶜ : Set ℂ) := fun w hw =>
      (Homeomorph.continuousAt_toCylinder hw).continuousWithinAt
    have hO : IsOpen ({0}ᶜ ∩ Homeomorph.toCylinder ⁻¹' W) :=
      hc.isOpen_inter_preimage isOpen_compl_singleton hW
    have himg : φ '' W =
        (φ ∘ Homeomorph.toCylinder) '' ({0}ᶜ ∩ Homeomorph.toCylinder ⁻¹' W) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨Homeomorph.toPlane p, ⟨Homeomorph.toPlane_ne_zero p,
          by rwa [mem_preimage, Homeomorph.toCylinder_toPlane]⟩,
          by rw [comp_apply, Homeomorph.toCylinder_toPlane]⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact mem_image_of_mem _ hw.2
    rw [himg]
    exact isOpen_image_of_injOn hO (hφc.comp_continuousOn (hc.mono inter_subset_left))
      (fun x hx y hy h => by
        rw [← Homeomorph.toPlane_toCylinder hx.1, ← Homeomorph.toPlane_toCylinder hy.1,
          hφi h]) fun w _ => hpl _ (hφU (mem_range_self _))
  refine ⟨φ, .of_continuous_injective_isOpenMap hφc hφi hopen, hφU, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
      rw [hmid z 0 (left_mem_Icc.2 zero_le_one), projIcc_left]
      exact ⟨_, (hf0 z).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨(z ^ (ε : ℤ), 0), ⟨mem_univ _, rfl⟩, ?_⟩
      rw [hmid _ 0 (left_mem_Icc.2 zero_le_one), projIcc_left]
      exact (hf0 _).trans (by rw [zpow_units_zpow_units])
  · ext y
    constructor
    · rintro ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
      rw [hmid z 1 (right_mem_Icc.2 zero_le_one), projIcc_right]
      exact ⟨_, (hf1 z).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨(z ^ (ε' : ℤ), 1), ⟨mem_univ _, rfl⟩, ?_⟩
      rw [hmid _ 1 (right_mem_Icc.2 zero_le_one), projIcc_right]
      exact (hf1 _).trans (by rw [zpow_units_zpow_units])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  [ChartedSpace H S] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ S] {C : Set (Set S)}
  {W : Set S} {K : Type} [TopologicalSpace K]

/-- A piece of genus zero with two sides on different curves of an open set makes them parallel
in it. -/
theorem CutModel.isParallelIn [CompactSpace K] (X : ESurface I S) (hC : C.Finite)
    (hCc : ∀ c ∈ C, IsSimpleClosedCurve c) (hCd : C.Pairwise Disjoint)
    (hCb : ∀ c ∈ C, Disjoint c (I.boundary S)) (hW : IsCutComponent I C W)
    (T : CutModel I C W K) (hg : T.genus = 0) (hh : T.holes = 2) {k l : Fin T.holes}
    (hkC : range (T.toFun ∘ T.rim k) ∈ C) (hlC : range (T.toFun ∘ T.rim l) ∈ C)
    (hne : range (T.toFun ∘ T.rim k) ≠ range (T.toFun ∘ T.rim l)) (hUo : IsOpen U)
    (hWU : W ⊆ U) (hkU : range (T.toFun ∘ T.rim k) ⊆ U) (hlU : range (T.toFun ∘ T.rim l) ⊆ U) :
    IsParallelIn U (range (T.toFun ∘ T.rim k)) (range (T.toFun ∘ T.rim l)) := by
  classical
  have hkl : k ≠ l := fun h => hne (h ▸ rfl)
  have hall := eq_or_eq_of_eq_two hh hkl
  set γ : Fin T.holes → Circle → S := fun e => T.toFun ∘ T.rim e with hγ
  -- collars in the interior
  have hbd : IsClosed (I.boundary S) :=
    ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞) (by simp)
  let O : TopologicalSpace.Opens S := ⟨(I.boundary S)ᶜ, hbd.isOpen_compl⟩
  have hplO : ∀ y ∈ (I.boundary S)ᶜ, IsPlanarAt y := fun y hy =>
    isPlanarAt_of_isInteriorPoint I X.finrank_eq_two
      ((I.isInteriorPoint_or_isBoundaryPoint y).resolve_right hy)
  have hmem : ∀ e z, γ e z ∈ O := fun e z => by
    rcases hall e with rfl | rfl
    exacts [disjoint_left.1 (hCb _ hkC) (mem_range_self z),
      disjoint_left.1 (hCb _ hlC) (mem_range_self z)]
  have hd : Pairwise fun e e' => Disjoint (range (γ e)) (range (γ e')) := fun e e' h => by
    rcases hall e with rfl | rfl <;> rcases hall e' with rfl | rfl
    exacts [absurd rfl h, hCd hkC hlC hne, hCd hlC hkC hne.symm, absurd rfl h]
  obtain ⟨κ, hκ, hκd, hκ0⟩ := exists_collars (Y := O) (X.orientation.restrictOpens O)
    X.finrank_eq_two
    (fun y => by
      obtain ⟨c, hc⟩ := (isPlanarAt_iff_of_isOpenEmbedding O.isOpen.isOpenEmbedding_subtypeVal).1
        (hplO y y.2)
      exact ⟨c.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph,
        by simpa using hc⟩)
    (γ := fun e z => (⟨γ e z, hmem e z⟩ : O))
    (fun e => (T.continuous.comp (T.continuous_rim e)).subtype_mk _)
    (fun e z w h => T.injective_side e (congrArg Subtype.val h))
    (fun e e' h => disjoint_left.2 (by
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      exact disjoint_left.1 (hd h) (mem_range_self z) ⟨w, congrArg Subtype.val hw⟩))
  have hκ0' : ∀ e, (fun z => (κ e (z, 0) : S)) = γ e := fun e =>
    funext fun z => congrArg Subtype.val (hκ0 e z)
  -- the piece
  have hWo : IsOpen W := by
    obtain ⟨x, -, rfl⟩ := hW
    have := locallyConnectedSpace I S
    exact ((hbd.union (by
      rw [sUnion_eq_biUnion]
      exact hC.isClosed_biUnion fun c hc => (hCc c hc).isCompact.isClosed)).isOpen_compl
      ).connectedComponentIn
  have hWd : ∀ x ∈ W, x ∉ I.boundary S ∧ x ∉ ⋃₀ C := fun x hx => by
    simpa [region] using subset_region hW hx
  obtain ⟨f, ε, ε', hf, hfr, hcl, hf0, hf1⟩ := T.exists_cylinder hg hh hkl (hCd hkC hlC hne)
    (disjoint_left.2 fun x hx h => (hWd x hx).2 ⟨_, hkC, h⟩)
    (disjoint_left.2 fun x hx h => (hWd x hx).2 ⟨_, hlC, h⟩)
  have h := isParallelIn_of_cylinder (U := U ∩ (I.boundary S)ᶜ) hf hWo hfr
    (O.isOpen.isOpenEmbedding_subtypeVal.comp (hκ k))
    (O.isOpen.isOpenEmbedding_subtypeVal.comp (hκ l))
    (by
      rw [range_comp, range_comp, disjoint_image_iff Subtype.val_injective]
      exact hκd hkl)
    (by simpa only [Function.comp_apply, hκ0'] using hcl.subset)
    (fun z => (hf0 z).trans (congrFun (hκ0' k) _).symm)
    (fun z => (hf1 z).trans (congrFun (hκ0' l) _).symm)
    (hUo.inter hbd.isOpen_compl) (fun y hy => hplO y hy.2)
    (fun x hx => ⟨hWU hx, (hWd x hx).1⟩)
    (fun z => by
      rw [comp_apply, show (κ k (z, 0) : S) = γ k z from congrFun (hκ0' k) z]
      exact ⟨hkU (mem_range_self z), hmem k z⟩)
    (fun z => by
      rw [comp_apply, show (κ l (z, 0) : S) = γ l z from congrFun (hκ0' l) z]
      exact ⟨hlU (mem_range_self z), hmem l z⟩)
  obtain ⟨φ, hφ⟩ := h
  simp only [Function.comp_apply, hκ0'] at hφ
  exact ⟨φ, hφ.isOpenEmbedding, hφ.range_subset.trans inter_subset_left, hφ.image_zero,
    hφ.image_one⟩

end BordismPresentation.Markings
