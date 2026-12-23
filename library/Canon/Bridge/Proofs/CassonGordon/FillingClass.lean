/-
A class of the boundary that survives in a filling with finite homology.
-/
import Canon.Bridge.Proofs.CassonGordon.SliceMetabolizer.RelativeCap
import Canon.Bridge.Proofs.AlgebraicTopology.MapChain
import Canon.Bridge.Proofs.CassonGordon.RationalSphereLinking
import Canon.Lemmas.CassonGordon.SliceCover.BranchedHomology
import Canon.Lemmas.CassonGordon.SliceCover.CycleRetract
import Canon.Lemmas.Duality.DirectedUnion
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FundamentalChain

/-!
# The boundary is seen by the first homology of a filling

Let a compact four-manifold `V` have first homology killed by an odd number and torsion second
homology.  By duality a class of the boundary `M` that dies in `V` is the cap product of the
fundamental cycle with the restriction of a two-cocycle of `V`; such a cocycle is the Bockstein
of a homomorphism to `ℚ/ℤ`, and only its values on the image of `H₁ M` matter.  So the number
of classes dying divides the number of those of the image, and if `H₁ M` is not zero some class
is not zero in `V`.

## Main results

* `CassonGordon.exists_kernel_cover_of_filling`, `CassonGordon.card_ker_dvd_card_range_of_filling`.
* `CassonGordon.exists_homologyMap_ne_zero_of_filling`.
-/

open CategoryTheory AlgebraicTopology SingularSimplex

noncomputable section

namespace CassonGordon

variable {V : Type} [TopologicalSpace V]

/-- A class is the class of a finitely supported cycle. -/
private theorem exists_cycleClass_symm_eq (d : ℕ)
    (y : (chainHomology (d + 1)).obj (TopCat.of V)) :
    ∃ c : singularChain V (d + 1), singularChainBoundary V (d + 1) c = 0 ∧
      cycleClass ℤ (singularChainComplexB ℤ V) (d + 1)
        ((singularChainLinearEquivFinsupp ℤ V (d + 1)).symm c) = y := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ (K := singularChainComplexB ℤ V) (d + 1) y
  refine ⟨singularChainLinearEquivFinsupp ℤ V (d + 1) x, ?_,
    by rw [LinearEquiv.symm_apply_apply]⟩
  refine (LinearMap.congr_fun
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := V) d) x).trans ?_
  exact (congrArg (singularChainLinearEquivFinsupp ℤ V d)
    (show ((singularChainComplexB ℤ V).d (d + 1) d).hom x = 0 from
      (isCycle_succ_iff ℤ (K := singularChainComplexB ℤ V) d x).1 hx)).trans (map_zero _)

/-- A cochain with values in a group in which `m` is injective vanishes on the cycles that are
killed by `m` in homology, if it is a cocycle. -/
private theorem linearCombination_eq_zero_of_torsion {A : Type} [AddCommGroup A] {d : ℕ} {m : ℤ}
    (hA : ∀ a : A, m • a = 0 → a = 0)
    (htor : ∀ x : (chainHomology (d + 1)).obj (TopCat.of V), m • x = 0)
    {φ : singularCochain V A (d + 1)} (hφ : singularCoboundary ℤ V A (d + 1) φ = 0)
    (z : singularChain V (d + 1)) (hz : singularChainBoundary V (d + 1) z = 0) :
    Finsupp.linearCombination ℤ φ z = 0 := by
  have hc := isCycle_singularChainLinearEquivFinsupp_symm z hz
  have h0 : cycleClass ℤ (singularChainComplexB ℤ V) (d + 1)
      ((singularChainLinearEquivFinsupp ℤ V (d + 1)).symm (m • z)) = 0 := by
    rw [LinearEquiv.map_smul]
    exact (cycleClass_smul ℤ (d + 1) m _ hc).trans
      ((int_smul_eq_zsmul inferInstance m _).trans (htor _))
  obtain ⟨B, hB⟩ := (cycleClass_symm_eq_iff (m • z) 0 (by rw [map_zsmul, hz, smul_zero])
    (map_zero _)).1 (by
      rw [h0, map_zero]
      exact (cycleClass_zero ℤ (K := singularChainComplexB ℤ V) (d + 1)).symm)
  refine hA _ ?_
  rw [← map_zsmul, ← sub_zero (m • z), ← hB, ← linearCombination_singularCoboundary_eq (R := ℤ),
    hφ]
  simp

variable [T2Space V] [CompactSpace V] [PathConnectedSpace V] {M : Type} [TopologicalSpace M]

/-- A boundary carries a cycle which bounds a fundamental chain, if the first homology of the
manifold is killed by an odd number. -/
private theorem exists_fundamentalChain (hV : Canon.IsTopologicalManifoldWithBoundary 4 V)
    {j : C(M, V)} (hj : Topology.IsEmbedding j)
    (hr : Set.range j = Canon.manifoldBoundary 4 V) {m : ℤ} (hm : Odd m)
    (h1 : ∀ x : (chainHomology 1).obj (TopCat.of V), m • x = 0) :
    ∃ (μ : singularChain V 4) (zM : singularChain M 3), singularChainBoundary M 3 zM = 0 ∧
      singularChainBoundary V 4 μ = singularChainPush 3 j zM ∧
      ∀ x, Canon.IsLocalGenerator (Canon.manifoldBoundary 4 V) x
        (Canon.scalarChain ℤ 4 (otherChainEquiv V 4 μ)) := by
  -- cocycles modulo two are coboundaries, so there is a fundamental chain
  obtain ⟨μ', hμ', hgen'⟩ := hV.exists_fundamentalChain_coeff (m := 2) (fun φ hφ => by
    let φ' : singularCochain V (ZMod 2) 1 := fun s => φ (toMap s)
    have hφe : (fun σ => φ' (ofMap σ)) = φ := funext fun σ => congrArg φ (toMap_ofMap σ)
    have hd : singularCoboundary ℤ V (ZMod 2) 1 φ' = 0 := funext fun s => by
      have h := congrFun (coboundary_comp_ofMap (R := ZMod 2) φ') (toMap s)
      rw [hφe, hφ, ofMap_toMap] at h
      exact h.symm
    have hodd : ∀ a : ZMod 2, m • a = 0 → a = 0 := fun a ha => by
      obtain ⟨t, rfl⟩ := hm
      rwa [add_smul, one_smul, mul_smul, two_smul, CharTwo.add_self_eq_zero, zero_add] at ha
    obtain ⟨ψ, hψ⟩ := exists_coboundary_eq_of_forall_cycle φ'
      (linearCombination_eq_zero_of_torsion hodd h1 hd)
    refine ⟨fun σ => ψ (ofMap σ), ?_⟩
    rw [coboundary_comp_ofMap (R := ZMod 2) ψ, ← hφe]
    exact funext fun σ => congrFun hψ (ofMap σ)) ℤ
  let μ : singularChain V 4 := (mapChain 4).symm μ'
  have hμe : mapChain 4 μ = μ' := LinearEquiv.apply_symm_apply _ _
  have hbd : singularChainBoundary V 4 μ ∈ singularChainsIn V (Set.range j) 3 := by
    have h : mapChain 3 (singularChainBoundary V 4 μ) ∈
        Canon.twistedWithin ℤ (Set.range j) 3 := by
      rw [mapChain_boundary, hμe, hr]
      exact hμ'
    rw [mem_singularChainsIn_iff]
    intro s hs t
    refine h (a := toMap s) ?_ ⟨t, rfl⟩
    rw [Finsupp.mem_support_iff] at hs
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    show singularChainBoundary V 4 μ (ofMap (toMap s)) ≠ 0
    rwa [ofMap_toMap]
  obtain ⟨zM, hzM⟩ := exists_singularChainPush_eq_of_isEmbedding hj hbd
  have hzM0 : singularChainBoundary M 3 zM = 0 := by
    refine singularChainPush_injective 2 hj.injective ?_
    rw [map_zero]
    refine (singularChainBoundary_singularChainPush 3 j zM).symm.trans ?_
    rw [hzM, singularChainBoundary_singularChainBoundary 2 μ]
  exact ⟨μ, zM, hzM0, hzM.symm, fun x => by rw [← mapChain_eq_scalarChain, hμe]; exact hgen' x⟩

variable [PathConnectedSpace M]

/-- **Half of the boundary is seen by the filling.**  The classes of the boundary which die in
the filling come from a group of homomorphisms to `ℚ/ℤ` of those which survive. -/
theorem exists_kernel_cover_of_filling
    (hV : Canon.IsTopologicalManifoldWithBoundary 4 V) {j : C(M, V)} (hj : Topology.IsEmbedding j)
    (hr : Set.range j = Canon.manifoldBoundary 4 V) {m : ℤ} (hm : Odd m)
    (h1 : ∀ x : (chainHomology 1).obj (TopCat.of V), m • x = 0) {m' : ℤ} (hm' : m' ≠ 0)
    (h2 : ∀ x : (chainHomology 2).obj (TopCat.of V), m' • x = 0) :
    ∃ (R : AddSubgroup (((chainHomology 1).map (TopCat.ofHom j)).hom.toAddMonoidHom.range →+
        AddCircle (1 : ℚ))) (δ : R →+ (chainHomology 1).obj (TopCat.of M)),
      ((chainHomology 1).map (TopCat.ofHom j)).hom.toAddMonoidHom.ker ≤ δ.range := by
  obtain ⟨μ, zM, hzM0, hμ, hgen⟩ := exists_fundamentalChain hV hj hr hm h1
  set f := ((chainHomology 1).map (TopCat.ofHom j)).hom.toAddMonoidHom
  -- cycles and their classes
  let Z := LinearMap.ker (singularChainBoundary M 1)
  have hZ : ∀ c : Z, singularChainBoundary M 1 (c : singularChain M 1) = 0 := fun c =>
    LinearMap.mem_ker.1 c.2
  let cls : singularChain M 1 → (chainHomology 1).obj (TopCat.of M) := fun c =>
    cycleClass ℤ (singularChainComplexB ℤ M) 1 ((singularChainLinearEquivFinsupp ℤ M 1).symm c)
  have hcls : ∀ {c d}, singularChainBoundary M 1 c = 0 → singularChainBoundary M 1 d = 0 →
      cls (c + d) = cls c + cls d := fun {c d} hc hd => by
    simp only [cls, map_add]
    exact cycleClass_add ℤ 1 _ _ (isCycle_singularChainLinearEquivFinsupp_symm _ hc)
      (isCycle_singularChainLinearEquivFinsupp_symm _ hd)
  let cl : Z →+ (chainHomology 1).obj (TopCat.of M) :=
    AddMonoidHom.mk' (fun c => cls c) fun a b => hcls (hZ a) (hZ b)
  have hclsurj : ∀ y, ∃ c : Z, cl c = y := fun y => by
    obtain ⟨c, hc, rfl⟩ := exists_cycleClass_symm_eq 0 y
    exact ⟨⟨c, LinearMap.mem_ker.2 hc⟩, rfl⟩
  have hrat : ∀ {n : ℤ}, n ≠ 0 → ∀ t : ℚ, n • t = 0 → t = 0 := fun hn t ht =>
    (smul_eq_zero.1 ht).resolve_left hn
  have hm0 : m ≠ 0 := fun h => by simp [h] at hm
  -- a rational primitive of an integral cocycle, unique on cycles
  let Y := LinearMap.ker (singularCoboundary ℤ V ℤ 2)
  have hY : ∀ η : Y, singularCoboundary ℤ V ℤ 2 (η : singularCochain V ℤ 2) = 0 := fun η =>
    LinearMap.mem_ker.1 η.2
  have hex : ∀ η : Y, ∃ Γ : singularCochain V ℚ 1,
      singularCoboundary ℤ V ℚ 1 Γ = fun σ => ((η.1 σ : ℤ) : ℚ) := fun η => by
    obtain ⟨Γ, hΓ⟩ := exists_cochain_eq_coboundary_on (W := Set.univ) (k := 1)
      (fun σ => ((η.1 σ : ℤ) : ℚ)) fun z _ hz => by
        refine linearCombination_eq_zero_of_torsion (hrat hm') h2 ?_ z hz
        exact (singularCoboundary_comp_addMonoidHom ℤ (Int.castAddHom ℚ) 2 η.1).trans
          (by rw [hY η]; funext σ; simp)
    exact ⟨Γ, funext fun σ => (hΓ σ fun _ => Set.mem_univ _).symm⟩
  choose Γ hΓ using hex
  let ev : Y → Z → ℚ := fun η c =>
    Finsupp.linearCombination ℤ (Γ η) (singularChainPush 1 j c.1)
  have hev : ∀ (η : Y) (Γ' : singularCochain V ℚ 1),
      (singularCoboundary ℤ V ℚ 1 Γ' = fun σ => ((η.1 σ : ℤ) : ℚ)) → ∀ c : Z,
      Finsupp.linearCombination ℤ Γ' (singularChainPush 1 j c.1) = ev η c := fun η Γ' hΓ' c => by
    have h := linearCombination_eq_zero_of_torsion (hrat hm0) h1 (φ := Γ' - Γ η)
      (by rw [map_sub, hΓ', hΓ, sub_self]) (singularChainPush 1 j c.1)
      (by rw [singularChainBoundary_singularChainPush, hZ, map_zero])
    rwa [linearCombination_sub_fun, sub_eq_zero] at h
  have hadd : ∀ a b c, ev (a + b) c = ev a c + ev b c := fun a b c => by
    rw [← hev (a + b) (Γ a + Γ b) (by rw [map_add, hΓ, hΓ]; funext σ; simp) c]
    exact linearCombination_add_fun _ _ _
  let Res : Y →+ Z →+ AddCircle (1 : ℚ) := AddMonoidHom.mk'
    (fun η => AddMonoidHom.mk' (fun c => ((ev η c : ℚ) : AddCircle (1 : ℚ)))
      fun c d => by simp [ev])
    fun a b => by ext c; simp [hadd]
  -- the values only depend on the image of a class in the filling
  let π : Z →+ f.range := f.rangeRestrict.comp cl
  have hπ : Function.Surjective π := fun ⟨y, x, hx⟩ => by
    obtain ⟨c, rfl⟩ := hclsurj x
    exact ⟨c, Subtype.ext hx⟩
  have hker : ∀ η, π.ker ≤ (Res η).ker := fun η c hc => by
    rw [AddMonoidHom.mem_ker] at hc ⊢
    have h0 : f (cl c) = 0 := congrArg Subtype.val hc
    obtain ⟨B, hB⟩ := (cycleClass_symm_eq_iff (singularChainPush 1 j c.1) 0
      (by rw [singularChainBoundary_singularChainPush, hZ, map_zero]) (map_zero _)).1 (by
        rw [← homologyMap_cycleClass_symm j c.1 (hZ c), map_zero]
        exact h0.trans (cycleClass_zero ℤ (K := singularChainComplexB ℤ V) 1).symm)
    refine (AddCircle.coe_eq_zero_iff _).2 ⟨Finsupp.linearCombination ℤ η.1 B, ?_⟩
    rw [zsmul_one]
    show _ = Finsupp.linearCombination ℤ (Γ η) (singularChainPush 1 j c.1)
    rw [← sub_zero (singularChainPush 1 j c.1), ← hB,
      ← linearCombination_singularCoboundary_eq (R := ℤ), hΓ]
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  let Φ : Y →+ f.range →+ AddCircle (1 : ℚ) := AddMonoidHom.mk'
    (fun η => π.liftOfSurjective hπ ⟨Res η, hker η⟩) fun a b => by
      ext y
      obtain ⟨c, rfl⟩ := hπ y
      simp
  have hΦ : ∀ η c, Φ η (π c) = ((ev η c : ℚ) : AddCircle (1 : ℚ)) := fun η c => by
    show π.liftOfSurjective hπ ⟨Res η, hker η⟩ (π c) = _
    simp [Res]
  -- the cap product
  have hcap : ∀ η : Y, singularChainBoundary M 1
      (capChain 1 2 3 (singularCochainMap ℤ ℤ 2 j η.1) zM) = 0 := fun η =>
    singularChainBoundary_capChain_eq_zero 1 2 3 rfl _
      (by rw [← singularCochainMap_singularCoboundary, hY, map_zero]) zM hzM0
  let Δ : Y →+ (chainHomology 1).obj (TopCat.of M) := AddMonoidHom.mk'
    (fun η => cls (capChain 1 2 3 (singularCochainMap ℤ ℤ 2 j η.1) zM)) fun a b => by
      rw [← hcls (hcap a) (hcap b), ← capChain_add_left, ← map_add, Submodule.coe_add]
  have hΔ : Φ.ker ≤ Δ.ker := fun η hη => by
    rw [AddMonoidHom.mem_ker] at hη ⊢
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    obtain ⟨L, hL⟩ := exists_cycle_retraction x₀
    have hint : ∀ c : Z, ∃ t : ℤ, (t : ℚ) = ev η c := fun c => by
      have h := hΦ η c
      rw [hη] at h
      obtain ⟨t, ht⟩ := (AddCircle.coe_eq_zero_iff _).1 h.symm
      exact ⟨t, by rw [← zsmul_one t]; exact ht⟩
    choose t ht using fun s => hint ⟨_, LinearMap.mem_ker.2 (hL (Finsupp.single s 1))⟩
    let Γ' : singularCochain M ℚ 1 := singularCochainMap ℤ ℚ 1 j (Γ η)
    have hpush : ∀ c, Finsupp.linearCombination ℤ Γ' c =
        Finsupp.linearCombination ℤ (Γ η) (singularChainPush 1 j c) :=
      fun c => linearCombination_singularCochainMap_eq (R := ℤ) _ _ _ _
    have hg : ∀ c : singularChain M 1, ((Finsupp.linearCombination ℤ t c : ℤ) : ℚ) =
        Finsupp.linearCombination ℤ Γ' (c - L (singularChainBoundary M 1 c)) := fun c => by
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, map_sub, Int.cast_add, ha, hb]; ring
      | single s r =>
        rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_zsmul, ← smul_sub, map_zsmul,
          Finsupp.linearCombination_single, one_smul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul,
          hpush, ht]
        rfl
    have hδg : singularCoboundary ℤ M ℤ 1 t = singularCochainMap ℤ ℤ 2 j η.1 :=
      funext fun σ => by
        refine Int.cast_injective (α := ℚ) ?_
        have h := hg (singularChainBoundary M 2 (Finsupp.single σ 1))
        rw [singularChainBoundary_singularChainBoundary_succ, map_zero, sub_zero,
          ← linearCombination_singularCoboundary_eq (R := ℤ) (φ := Γ'),
          Finsupp.linearCombination_single, one_smul,
          ← linearCombination_singularCoboundary_eq (R := ℤ) (φ := t),
          Finsupp.linearCombination_single, one_smul, ← singularCochainMap_singularCoboundary,
          hΓ] at h
        exact h
    show cls _ = 0
    rw [← hδg, ← singularChainBoundary_capChain_two 1 t zM hzM0]
    refine ((cycleClass_symm_eq_iff _ 0 (singularChainBoundary_singularChainBoundary_succ _ _)
      (map_zero _)).2 ⟨capChain (1 + 1) 1 3 t zM, (sub_zero _).symm⟩).trans ?_
    rw [map_zero]
    exact cycleClass_zero ℤ (K := singularChainComplexB ℤ M) 1
  refine ⟨Φ.range, Φ.rangeRestrict.liftOfSurjective Φ.rangeRestrict_surjective
    ⟨Δ, by rwa [AddMonoidHom.ker_rangeRestrict]⟩, fun x hx => ?_⟩
  obtain ⟨c, rfl⟩ := hclsurj x
  obtain ⟨B, hB⟩ := (cycleClass_symm_eq_iff (singularChainPush 1 j c.1) 0
    (by rw [singularChainBoundary_singularChainPush, hZ, map_zero]) (map_zero _)).1 (by
      rw [← homologyMap_cycleClass_symm j c.1 (hZ c), map_zero]
      exact (AddMonoidHom.mem_ker.1 hx).trans
        (cycleClass_zero ℤ (K := singularChainComplexB ℤ V) 1).symm)
  obtain ⟨η, hη, a, ha⟩ := exists_cocycle_capChain_sub_eq_boundary hV hj hr (μ := μ) hgen hzM0 hμ
    (hZ c) (hB.trans (sub_zero _))
  refine ⟨Φ.rangeRestrict ⟨η, LinearMap.mem_ker.2 hη⟩, ?_⟩
  erw [AddMonoidHom.liftOfRightInverse_comp_apply]
  exact (cycleClass_symm_eq_iff _ c.1 (hcap _) (hZ c)).2 ⟨a, ha⟩

/-- **The number of classes which die in the filling divides that of the classes of the image.** -/
theorem card_ker_dvd_card_range_of_filling
    (hV : Canon.IsTopologicalManifoldWithBoundary 4 V) {j : C(M, V)} (hj : Topology.IsEmbedding j)
    (hr : Set.range j = Canon.manifoldBoundary 4 V) {m : ℤ} (hm : Odd m)
    (h1 : ∀ x : (chainHomology 1).obj (TopCat.of V), m • x = 0) {m' : ℤ} (hm' : m' ≠ 0)
    (h2 : ∀ x : (chainHomology 2).obj (TopCat.of V), m' • x = 0)
    [Finite ((chainHomology 1).obj (TopCat.of M))] :
    Nat.card ((chainHomology 1).map (TopCat.ofHom j)).hom.toAddMonoidHom.ker ∣
      Nat.card ((chainHomology 1).map (TopCat.ofHom j)).hom.toAddMonoidHom.range := by
  set f := ((chainHomology 1).map (TopCat.ofHom j)).hom.toAddMonoidHom
  obtain ⟨R, δ, hδ⟩ : ∃ (R : AddSubgroup (f.range →+ AddCircle (1 : ℚ)))
      (δ : R →+ (chainHomology 1).obj (TopCat.of M)), f.ker ≤ δ.range :=
    exists_kernel_cover_of_filling hV hj hr hm h1 hm' h2
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨hfin, hdvd⟩ := AddMonoidHom.card_addCircle_rat_dvd f.range
  exact ((AddSubgroup.card_dvd_of_le hδ).trans (AddSubgroup.card_range_dvd δ)).trans
    ((AddSubgroup.card_addSubgroup_dvd_card R).trans hdvd)

/-- **The boundary is seen by the first homology of a filling.** -/
theorem exists_homologyMap_ne_zero_of_filling
    (hV : Canon.IsTopologicalManifoldWithBoundary 4 V) {j : C(M, V)} (hj : Topology.IsEmbedding j)
    (hr : Set.range j = Canon.manifoldBoundary 4 V) {m : ℤ} (hm : Odd m)
    (h1 : ∀ x : (chainHomology 1).obj (TopCat.of V), m • x = 0) {m' : ℤ} (hm' : m' ≠ 0)
    (h2 : ∀ x : (chainHomology 2).obj (TopCat.of V), m' • x = 0)
    (hM : Nontrivial ((chainHomology 1).obj (TopCat.of M))) :
    ∃ a : (chainHomology 1).obj (TopCat.of M),
      ((chainHomology 1).map (TopCat.ofHom j)).hom a ≠ 0 := by
  by_contra hzero
  push Not at hzero
  obtain ⟨R, δ, hδ⟩ := exists_kernel_cover_of_filling hV hj hr hm h1 hm' h2
  refine not_subsingleton_iff_nontrivial.2 hM ⟨fun a b => ?_⟩
  have key : ∀ y, y = (0 : (chainHomology 1).obj (TopCat.of M)) := fun y => by
    obtain ⟨r, rfl⟩ := hδ (AddMonoidHom.mem_ker.2 (hzero y))
    rw [show r = 0 from Subtype.ext (AddMonoidHom.ext fun z => ?_), map_zero]
    obtain ⟨z, x, rfl⟩ := z
    rw [show (⟨_, x, rfl⟩ : ((chainHomology 1).map (TopCat.ofHom j)).hom.toAddMonoidHom.range) = 0
      from Subtype.ext (hzero x), map_zero, map_zero]
  rw [key a, key b]

end CassonGordon

end
