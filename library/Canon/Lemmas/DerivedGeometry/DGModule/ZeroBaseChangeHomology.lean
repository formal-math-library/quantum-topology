import Canon.Lemmas.DerivedGeometry.DGModule.ConnectiveBaseChange
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges

/-!
# Homology in degree zero of a base change of a connective module

Let `f : A → B` be a map of commutative dg algebras without elements of negative degree and `M` a
semifree module over `A` without homology in negative degree.  Then `H₀(B ⊗ M)` is
`H₀(B) ⊗ H₀(M)`, with no flatness.  A map `s` homotopic to the identity that kills the negative
degrees sends the generators of degree zero to cycles, so `∑ bᵢ ⊗ eᵢ ↦ ∑ [bᵢ] ⊗ [s eᵢ]`, the sum
over these generators, is defined on classes and inverts the comparison.

## Main results

* `DerivedGeometry.SemifreeModule.isSemilinearBaseChange_baseChangeHomology_zero`;
* `DerivedGeometry.SemifreePair.isSemilinearBaseChange_homologyMapAlong_zero`: the same along a
  coCartesian edge of the family of modules.
-/

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SemifreeModule

open DGModule

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- **Right exactness.** The homology in degree zero of the base change of a connective module is
the base change of that of the module. -/
theorem isSemilinearBaseChange_baseChangeHomology_zero (f : A ⟶ B)
    (hA : ∀ m < 0, A.obj.deg m = ⊥) (hB : ∀ m < 0, B.obj.deg m = ⊥) {M : SemifreeModule A.obj}
    (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m) :
    (baseChangeHomology f M 0).IsSemilinearBaseChange := by
  classical
  let N := M.baseChange f.hom
  let g₀ := (CommDGAlgCat.zeroHomologyMap f).toRingHom
  let := g₀.toAlgebra
  let g := baseChangeHomology f M 0
  obtain ⟨s, hs, hsid, hsneg⟩ := exists_truncation hA hM
  obtain ⟨h, hh, e⟩ := AddSubgroup.mem_map.1 hsid
  have hsmul : ∀ (a : A.obj.carrier) (x : M.toDGModule.carrier), s (a • x) = a • s x :=
    map_smul_eq (⟨s, hs⟩ : homCycles M.toDGModule M.toDGModule 0)
  have hcyc : ∀ x ∈ M.toDGModule.deg 0, s x ∈ M.toDGModule.cycles 0 := fun x hx => by
    have hD : homD M.toDGModule M.toDGModule 0 s x = 0 := DFunLike.congr_fun hs.2 x
    rw [homD_apply, hsneg (0 - 1) (by norm_num) _ (M.toDGModule.d_mem hx), smul_zero,
      sub_zero] at hD
    exact ⟨by simpa using hs.1.1 hx, hD⟩
  let cl : M.toDGModule.deg 0 →+ M.toDGModule.homology 0 :=
    AddMonoidHom.mk' (fun x => QuotientAddGroup.mk ⟨s x.1, hcyc x.1 x.2⟩) fun x y =>
      congrArg QuotientAddGroup.mk (Subtype.ext (map_add s x.1 y.1))
  let v : M.basis → B.zeroHomology ⊗[A.zeroHomology] M.toDGModule.homology 0 := fun i =>
    if h : M.degree i = 0 then 1 ⊗ₜ cl ⟨(M.gen i).val, h ▸ M.gen_mem i⟩ else 0
  let π := toZeroHomology hB
  let Ψ : (M.basis →₀ B.obj.carrier) →+ B.zeroHomology ⊗[A.zeroHomology] M.toDGModule.homology 0 :=
    Finsupp.liftAddHom fun i =>
      AddMonoidHom.mk' (fun c => π c • v i) fun a b => by rw [map_add, add_smul]
  have hsingle : ∀ i c, Ψ (Finsupp.single i c) = π c • v i := fun i c =>
    Finsupp.liftAddHom_apply_single _ i c
  have hΨsmul : ∀ (c : B.obj.carrier) y, Ψ (c • y) = π c • Ψ y := fun c y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [smul_add, map_add, hy, hz]
    | single i b => rw [Finsupp.smul_single, smul_eq_mul, hsingle, hsingle, map_mul, mul_smul]
  -- at an element of degree zero the value is the class of its truncation
  have hbc : ∀ x : M.toDGModule.deg 0, Ψ (M.toBaseChange f.hom x.1) = 1 ⊗ₜ cl x := by
    intro x
    let y : M.basis →₀ A.obj.carrier := x.1
    have hmem : ∀ i, Finsupp.single i (y i) ∈ M.degSubgroup 0 := fun i =>
      M.single_mem (x.2 i) (sub_add_cancel _ _)
    have hsum : x = ∑ i ∈ y.support, (⟨Finsupp.single i (y i), hmem i⟩ : M.toDGModule.deg 0) :=
      Subtype.ext ((y.sum_single.symm : x.1 = y.sum Finsupp.single).trans
        (AddSubgroup.val_finsetSum (H := M.toDGModule.deg 0)
          (fun i => ⟨Finsupp.single i (y i), hmem i⟩) y.support).symm)
    let L : M.toDGModule.deg 0 →+ B.zeroHomology ⊗[A.zeroHomology] M.toDGModule.homology 0 :=
      Ψ.comp ((M.toBaseChange f.hom).comp (M.toDGModule.deg 0).subtype)
    let R : M.toDGModule.deg 0 →+ B.zeroHomology ⊗[A.zeroHomology] M.toDGModule.homology 0 :=
      (TensorProduct.mk A.zeroHomology B.zeroHomology _ 1).toAddMonoidHom.comp cl
    show L x = R x
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine ((congrArg Ψ (Finsupp.mapRange_single (hf := map_zero f.hom.toAlgHom))).trans
      (hsingle i _)).trans ?_
    rcases lt_trichotomy (M.degree i) 0 with hi | hi | hi
    · have h0 : cl ⟨Finsupp.single i (y i), hmem i⟩ = 0 := by
        refine (congrArg QuotientAddGroup.mk (Subtype.ext ?_)).trans (QuotientAddGroup.mk_zero _)
        refine (congrArg s (by rw [Finsupp.smul_single, smul_eq_mul, mul_one] :
          Finsupp.single i (y i) = y i • Finsupp.single i (1 : A.obj.carrier))).trans ?_
        exact (hsmul _ _).trans ((congrArg (y i • ·) (hsneg _ hi _ (M.gen_mem i))).trans
          (smul_zero _))
      simp [R, v, dif_neg hi.ne, h0]
    · have ha : y i ∈ A.obj.deg 0 := by simpa [hi] using x.2 i
      let a : CommDGAlgCat.zeroCycles A := ⟨y i, ha, (Submodule.mem_bot k).1
        (hA (0 - 1) (by norm_num) ▸ A.obj.d_mem ha)⟩
      have hπa : π (f.hom.toAlgHom (y i)) = g₀ (CommDGAlgCat.toZeroHomology A a) :=
        toZeroHomology_coe hB (CommDGAlgCat.zeroCyclesMap f a)
      have hcl : cl ⟨Finsupp.single i (y i), hmem i⟩ =
          CommDGAlgCat.toZeroHomology A a •
            cl ⟨(M.gen i).val, hi ▸ M.gen_mem i⟩ := by
        refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
        refine (congrArg s (by rw [Finsupp.smul_single, smul_eq_mul, mul_one] :
          Finsupp.single i (y i) = y i • Finsupp.single i (1 : A.obj.carrier))).trans ?_
        exact hsmul _ _
      simp only [R, v, dif_pos hi, AddMonoidHom.coe_comp, Function.comp_apply,
        LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply, hcl, TensorProduct.tmul_smul]
      exact congrArg (· • _) hπa
    · have h0 : y i = 0 := (Submodule.mem_bot k).1 (hA (0 - M.degree i) (by omega) ▸ x.2 i)
      have hz : (⟨Finsupp.single i (y i), hmem i⟩ : M.toDGModule.deg 0) = 0 :=
        Subtype.ext ((congrArg (Finsupp.single i) h0).trans (Finsupp.single_zero _))
      refine Eq.trans ?_ ((congrArg R hz).trans (map_zero R)).symm
      refine (congrArg (fun c => π (f.hom.toAlgHom c) • v i) h0).trans ?_
      simp
  have hclass : ∀ x : M.toDGModule.cycles 0, cl ⟨x.1, x.2.1⟩ = QuotientAddGroup.mk x := by
    intro x
    refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_)
    refine AddSubgroup.mem_addSubgroupOf.2 (AddSubgroup.mem_map.2
      ⟨-(h x.1), neg_mem (by simpa using hh.1 x.2.1), ?_⟩)
    have hx := DFunLike.congr_fun e x.1
    rw [homD_apply, show M.toDGModule.d x.1 = 0 from x.2.2, map_zero, smul_zero, sub_zero] at hx
    rw [map_neg, hx]
    simp
  -- boundaries go to zero
  have hd : ∀ w ∈ N.toDGModule.deg 1, Ψ (N.toDGModule.d w) = 0 := by
    intro (w : M.basis →₀ B.obj.carrier) hw
    refine (congrArg (fun z => Ψ (N.toDGModule.d z)) w.sum_single.symm).trans ?_
    refine (congrArg Ψ (map_sum N.toDGModule.d _ _)).trans ((map_sum Ψ _ _).trans ?_)
    refine Finset.sum_eq_zero fun j _ => ?_
    refine (congrArg Ψ (extendD_single _ j (w j))).trans ((map_add Ψ _ _).trans ?_)
    have key : π (Twist.twist B.obj (w j)) • Ψ (M.toBaseChange f.hom (M.differential j)) = 0 := by
      refine (congrArg (fun c => π c • Ψ (M.toBaseChange f.hom (M.differential j)))
        (Twist.twist_apply (hw j))).trans ?_
      rw [map_zsmul]
      rcases eq_or_ne (M.degree j) 1 with hj | hj
      · have hδ : (M.differential j : M.toDGModule.carrier) ∈ M.toDGModule.deg 0 := fun l => by
          simpa [hj] using M.differential_mem j l
        have h0 : cl ⟨_, hδ⟩ = 0 := by
          refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_map.2
            ⟨s (M.gen j).val, by simpa [hj] using hs.1.1 (M.gen_mem j), ?_⟩)
          have hD : homD M.toDGModule M.toDGModule 0 s (M.gen j).val = 0 :=
            DFunLike.congr_fun hs.2 _
          rw [homD_apply, M.d_gen j] at hD
          simpa [sub_eq_zero] using hD
        refine (congrArg (_ • ·) ((hbc ⟨_, hδ⟩).trans ?_)).trans (smul_zero _)
        rw [h0, TensorProduct.tmul_zero]
      · refine (congrArg (fun c : B.zeroHomology => (((1 - M.degree j).negOnePow : ℤ) • c) •
          Ψ (M.toBaseChange f.hom (M.differential j))) (toZeroHomology_of_ne hB
            (show (1 : ℤ) - M.degree j ≠ 0 by omega) (hw j))).trans ?_
        simp
    refine (congrArg₂ (· + ·) ((hsingle j _).trans ?_) ((hΨsmul _ _).trans key)).trans (add_zero _)
    rw [show π (B.obj.d (w j)) = 0 from toZeroHomology_d hB (hw j), zero_smul]
  refine (LinearMap.isSemilinearBaseChange_iff g).2 ⟨?_, fun c => ?_⟩
  · let ψ : (M.baseChange f.hom).toDGModule.homology 0 →+
        B.zeroHomology ⊗[A.zeroHomology] M.toDGModule.homology 0 :=
      QuotientAddGroup.lift _ (Ψ.comp (N.toDGModule.cycles 0).subtype) fun z hz => by
        obtain ⟨w, hw, e⟩ := AddSubgroup.mem_map.1 hz
        exact (congrArg Ψ e).symm.trans (hd w (by simpa using hw))
    refine Function.LeftInverse.injective (g := ψ) fun u => ?_
    induction u using TensorProduct.induction_on with
    | zero => exact (congrArg ψ (map_zero g.tensorLift)).trans (map_zero ψ)
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul r m =>
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective m
      show Ψ (b.1 • M.toBaseChange f.hom x.1) = _
      rw [hΨsmul, hbc ⟨x.1, x.2.1⟩, hclass, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      exact congrArg (· ⊗ₜ _) (toZeroHomology_coe hB b)
  · obtain ⟨⟨y, hy, hdy⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
    change M.basis →₀ B.obj.carrier at y
    let S : (M.basis →₀ B.obj.carrier) →+ (M.basis →₀ B.obj.carrier) :=
      homBaseChange (F := M) (G := M) f.hom 0 s
    -- the base change of a cycle of maps takes out coefficients
    have hbase : ∀ (σ : homCycles M.toDGModule M.toDGModule 0) (i : M.basis) (c : B.obj.carrier),
        (homBaseChange (F := M) (G := M) f.hom 0 σ.1 :
            (M.basis →₀ B.obj.carrier) →+ _) (Finsupp.single i c) =
          c • M.toBaseChange f.hom (σ.1 (M.gen i).val) := fun σ i c => by
      refine (congrArg _ (show Finsupp.single i c = c • M.toBaseChange f.hom (Finsupp.single i 1) by
        rw [toBaseChange_single_one, Finsupp.smul_single, smul_eq_mul, mul_one])).trans ?_
      refine (map_smul_eq (⟨_, homBaseChange_mem_homCycles f.hom σ.2⟩ :
        homCycles N.toDGModule N.toDGModule 0) c _).trans ?_
      exact congrArg (c • ·) (homBaseChange_toBaseChange σ.2.1 _)
    -- the truncated cycle is a combination of classes of the generators of degree zero
    have hSi : ∀ i, S (Finsupp.single i (y i)) ∈ N.toDGModule.cycles 0 ∧
        ∀ h, ∃ u, g.tensorLift u = QuotientAddGroup.mk ⟨S (Finsupp.single i (y i)), h⟩ := by
      intro i
      have hS : S (Finsupp.single i (y i)) = y i • M.toBaseChange f.hom (s (M.gen i).val) :=
        hbase ⟨s, hs⟩ i (y i)
      rcases lt_trichotomy (M.degree i) 0 with hi | hi | hi
      · have h0 : S (Finsupp.single i (y i)) = 0 := hS.trans ((congrArg
          (fun w => y i • M.toBaseChange f.hom w) (hsneg _ hi _ (M.gen_mem i))).trans
            ((congrArg (y i • ·) (map_zero _)).trans (smul_zero _)))
        exact ⟨h0 ▸ zero_mem _, fun h => ⟨0, (map_zero _).trans
          ((QuotientAddGroup.mk_zero _).symm.trans
            (congrArg QuotientAddGroup.mk (Subtype.ext h0.symm)))⟩⟩
      · have hb : y i ∈ B.obj.deg 0 :=
          (show (0 : ℤ) - M.degree i = 0 by omega) ▸ hy i
        let b : CommDGAlgCat.zeroCycles B := ⟨y i, hb, (Submodule.mem_bot k).1
          (hB (0 - 1) (by norm_num) ▸ B.obj.d_mem hb)⟩
        let x : M.toDGModule.cycles 0 := ⟨s (M.gen i).val, hcyc _ (hi ▸ M.gen_mem i)⟩
        let z := DGModule.cyclesMapAlong f (DGModule.toBaseChangeHom f.hom M) 0 x
        have hz : (y i • z.1 : N.toDGModule.carrier) ∈ N.toDGModule.cycles 0 := by
          refine ⟨by simpa using N.toDGModule.smul_mem hb z.2.1, ?_⟩
          show N.toDGModule.d (y i • z.1) = 0
          rw [N.toDGModule.d_smul z.1 hb, show N.toDGModule.d z.1 = 0 from z.2.2,
            show B.obj.d (y i) = 0 from b.2.2]
          simp
        exact ⟨hS.symm ▸ hz, fun h => ⟨CommDGAlgCat.toZeroHomology B b ⊗ₜ
          QuotientAddGroup.mk x, congrArg QuotientAddGroup.mk (Subtype.ext hS.symm)⟩⟩
      · have hy0 : y i ∈ B.obj.deg (0 - M.degree i) := hy i
        rw [hB (0 - M.degree i) (by omega)] at hy0
        have h0 : S (Finsupp.single i (y i)) = 0 := by
          rw [hS, (Submodule.mem_bot k).1 hy0]
          exact zero_smul _ _
        exact ⟨h0 ▸ zero_mem _, fun h => ⟨0, (map_zero _).trans
          ((QuotientAddGroup.mk_zero _).symm.trans
            (congrArg QuotientAddGroup.mk (Subtype.ext h0.symm)))⟩⟩
    choose u hu using fun i => (hSi i).2 (hSi i).1
    refine ⟨∑ i ∈ y.support, u i, ?_⟩
    rw [map_sum, Finset.sum_congr rfl fun i _ => hu i]
    refine (map_sum (QuotientAddGroup.mk' _)
      (fun i => (⟨S (Finsupp.single i (y i)), (hSi i).1⟩ : N.toDGModule.cycles 0)) _).symm.trans ?_
    let H : N.toDGModule.carrier →+ N.toDGModule.carrier :=
      homBaseChange (F := M) (G := M) f.hom 1 (-h)
    rw [zero_add] at hh e
    refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2
      (AddSubgroup.mem_map.2 ⟨H y, (homBaseChange_mem (φ := f.hom) (neg_mem hh)).1 hy, ?_⟩))
    have hid : ∀ z : M.basis →₀ B.obj.carrier,
        homBaseChange (F := M) (G := M) f.hom 0 (AddMonoidHom.id M.toDGModule.carrier) z = z :=
      fun z => by
      induction z using Finsupp.induction_linear with
      | zero => exact map_zero _
      | add a b ha hb => exact (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)
      | single i c =>
        refine (hbase ⟨_, mem_homCycles_of_hom (𝟙 M.toDGModule)⟩ i c).trans ?_
        show c • M.toBaseChange f.hom (Finsupp.single i 1) = _
        rw [toBaseChange_single_one, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hx := homBaseChange_comp_sub_id f.hom (g := AddMonoidHom.id _) hs (neg_mem hh)
      (show homD M.toDGModule M.toDGModule 1 (-h) = s.comp (AddMonoidHom.id _) - AddMonoidHom.id _
        by rw [map_neg, e, neg_sub, AddMonoidHom.comp_id]) y
    rw [hid] at hx
    have hDy : homD N.toDGModule N.toDGModule 1 H y = N.toDGModule.d (H y) := by
      refine (homD_apply _ _ _ _ _).trans ?_
      rw [show N.toDGModule.d y = 0 from hdy, map_zero, smul_zero, sub_zero]
    refine (hx.trans hDy).symm.trans ?_
    refine congrArg (fun z => z - y) ?_
    refine Eq.trans ?_ (AddSubgroup.val_finsetSum (H := N.toDGModule.cycles 0) _ _).symm
    exact (congrArg S y.sum_single.symm).trans (map_sum S _ _)

end DerivedGeometry.SemifreeModule

/-- Along a coCartesian edge out of a connective module the map on homology in degree zero is a
base change. -/
theorem DerivedGeometry.SemifreePair.isSemilinearBaseChange_homologyMapAlong_zero {k : Type u}
    [CommRing k] [Algebra ℚ k] {X Y : SemifreePair k} (f : X ⟶ Y)
    (hf : InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) (SemifreePair.edge f))
    (hX : ∀ m < 0, X.module.toDGModule.HomologyVanishes m) :
    (DGModule.homologyMapAlong (SemifreePair.algMap f) (DGModuleOver.Hom.map f)
      0).IsSemilinearBaseChange := by
  refine ((SemifreeModule.isSemilinearBaseChange_baseChangeHomology_zero (SemifreePair.algMap f)
    (IsSemifree.deg_eq_bot X.alg.2) (IsSemifree.deg_eq_bot Y.alg.2) hX).bijective_iff
    (DGModule.homologyMapDegree (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f)
      (DGModuleOver.Hom.map f)) 0) _ fun c => ?_).2
    ((DGModule.quasiIsomorphisms_iff_bijective_homologyMapDegree _).1
      ((SemifreePair.isCoCartesianEdge_edge_proj_iff f).1 hf) 0)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact congrArg QuotientAddGroup.mk (Subtype.ext (congrArg (fun e => e.toLinearMap x.1)
    (DGModule.toBaseChangeHom_baseChangeLift (DGModuleOver.Hom.algHom f)
      (DGModuleOver.Hom.map f))))
