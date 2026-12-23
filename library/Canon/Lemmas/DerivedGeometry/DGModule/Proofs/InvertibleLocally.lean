import Canon.Lemmas.DerivedGeometry.DGModule.ColourMaps
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObstruction
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeDualPair
import Canon.Lemmas.DerivedGeometry.DGModule.UnitShiftScalars
import Canon.Lemmas.DerivedGeometry.SingularSupport.PairTensorSupport

/-!
# Connective invertible modules have local generators

Let `M` and `N` be connective modules over a semifree algebra `R` whose tensor product is the
algebra.  Up to homotopy their identities kill the elements of negative degree, so the class of
the inverse isomorphism is a combination of products of cycles of degree zero.  Hence at each
prime of `H₀ R` some two cycles multiply to a function outside the prime.

See more: Lurie, *Higher algebra*, Section 7.2.2.

## Main results

* `DerivedGeometry.nonempty_unitShift_iso_unit`: the algebra is the unit;
* `DerivedGeometry.exists_scalar_tensor_of_connective`: the two cycles.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat InfinityCat.Operators
open DerivedGeometry.DGModule (homClass homCycleOfHom homHomology)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The shift by zero of the algebra is the unit of the homotopy category of modules. -/
theorem nonempty_unitShift_iso_unit :
    Nonempty (moduleColour R ((SemifreeModule.unit R.1.obj).shift 0) ≅ 𝟙_ (HomotopyMod R)) := by
  have hd : ∀ i, (SemifreeModule.unit R.1.obj).shiftDifferential 0 i = 0 := fun i => by
    show ((0 : ℤ).negOnePow : ℤ) • (SemifreeModule.unit R.1.obj).suspend 0 0 = 0
    rw [map_zero, smul_zero]
  rw [show (SemifreeModule.unit R.1.obj).shift 0 = SemifreeModule.unit R.1.obj by
    unfold SemifreeModule.shift
    simp only [funext hd]
    rfl]
  let hP := isOperatorCategory_homotopyIndex (modTensorCategory R)
  let E := (strictToHomotopy R).obj (emptyOperators R)
  refine ⟨descIso (f := strictOp (unitOperator R)) (g := unitOp hP E)
    (isUniversalArrow_of_isStronglyCocartesian
      (isStronglyCocartesian_unitOperator (isSymmetricMonoidal_modProj R)))
    (isUniversalArrow_unitOp hP E) ?_⟩
  rw [selection_unitOp, selection_strictOp]
  funext a
  exact (show Fin 0 from a).elim0

variable {R}

/-- The identity of a connective module is given by a map killing negative degrees. -/
theorem exists_chainColourHom_eq_id_of_connective {M : SemifreeModule R.1.obj}
    (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m) :
    ∃ S : M.toDGModule ⟶ M.toDGModule, chainColourHom (R := R) S = 𝟙 _ ∧
      ∀ m < 0, ∀ x ∈ M.toDGModule.deg m, S.toLinearMap x = 0 := by
  obtain ⟨s, hs, hb, hkill⟩ :=
    SemifreeModule.exists_truncation (M := M) (IsSemifree.deg_eq_bot R.2) hM
  obtain ⟨S, hS⟩ := exists_homCycleOfHom_eq (R := R) (P := M) (Q := M) ⟨s, hs⟩
  refine ⟨S, Eq.trans ((chainColourHom_eq_iff S (𝟙 _)).2 ?_) (chainColourHom_id M),
    fun m hm x hx => ?_⟩
  · refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_ : (QuotientAddGroup.mk (homCycleOfHom S) :
      homHomology M.toDGModule M.toDGModule 0) = QuotientAddGroup.mk _)
    rw [hS]
    refine AddSubgroup.mem_addSubgroupOf.2 ?_
    have := neg_mem hb
    rw [neg_sub] at this
    exact this
  · exact (DFunLike.congr_fun (congrArg Subtype.val hS) x).trans (hkill m hm x hx)

/-- Elements of degree zero of a semifree algebra are cycles. -/
def zeroCycleOfMem {a : R.1.obj.carrier} (ha : a ∈ R.1.obj.deg 0) :
    CommDGAlgCat.zeroCycles R.1 :=
  ⟨a, ha, (Submodule.mem_bot k).1 (IsSemifree.deg_eq_bot R.2 (0 - 1) (by decide) ▸
    R.1.obj.d_mem ha)⟩

/-- **Two cycles of degree zero multiply to a function outside a prime.** -/
theorem exists_scalar_tensor_of_connective {M N : SemifreeModule R.1.obj}
    (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m)
    (hN : ∀ m < 0, N.toDGModule.HomologyVanishes m)
    (φ : moduleColour R M ⊗ moduleColour R N ≅ 𝟙_ (HomotopyMod R))
    (p : Ideal R.1.zeroHomology) [p.IsPrime] :
    ∃ (c : CommDGAlgCat.zeroCycles R.1)
      (u : moduleColour R ((SemifreeModule.unit R.1.obj).shift 0) ⟶ moduleColour R M)
      (v : moduleColour R ((SemifreeModule.unit R.1.obj).shift 0) ⟶ moduleColour R N)
      (θ : moduleColour R ((SemifreeModule.unit R.1.obj).shift 0) ≅
        moduleColour R ((SemifreeModule.unit R.1.obj).shift 0) ⊗
          moduleColour R ((SemifreeModule.unit R.1.obj).shift 0))
      (ψ : moduleColour R M ⊗ moduleColour R N ≅
        moduleColour R ((SemifreeModule.unit R.1.obj).shift 0)),
      CommDGAlgCat.toZeroHomology R.1 c ∉ p ∧
        θ.hom ≫ (u ⊗ₘ v) ≫ ψ.hom = chainColourHom (SemifreeModule.unitShiftScalar 0 c) := by
  classical
  let U := (SemifreeModule.unit R.1.obj).shift 0
  let i₀ : U.basis := PUnit.unit
  let T := pairTensor M N
  have hA := IsSemifree.deg_eq_bot R.2
  have hgen : (U.gen i₀).val ∈ U.toDGModule.cycles 0 :=
    SemifreeModule.gen_mem_cycles_unitShift (A := R.1.obj) (n := 0) i₀
  obtain ⟨j⟩ := nonempty_unitShift_iso_unit R
  obtain ⟨G, hG⟩ := exists_chainColourHom_eq
    ((pairTensorIso M N).hom ≫ φ.hom ≫ j.inv)
  obtain ⟨Z, hZ⟩ := exists_chainColourHom_eq
    (j.hom ≫ φ.inv ≫ (pairTensorIso M N).inv)
  obtain ⟨S, hS, hSk⟩ := exists_chainColourHom_eq_id_of_connective hM
  obtain ⟨S', hS', hSk'⟩ := exists_chainColourHom_eq_id_of_connective hN
  obtain ⟨h, hh, hval⟩ := exists_pairTensor_map S S'
  have hh1 : chainColourHom (R := R) h = 𝟙 _ := by
    have := pairTensorIso_natural₂ S S' h hh
    rw [hS, hS', id_tensorHom_id, Category.comp_id] at this
    exact (cancel_mono (pairTensorIso M N).hom).1 (this.trans (Category.id_comp _).symm)
  -- the composite through the truncations is the identity up to a boundary
  have hone : (h ≫ G).toLinearMap (Z.toLinearMap (U.gen i₀).val) - (U.gen i₀).val ∈
      U.toDGModule.boundaries 0 := by
    have h1 : chainColourHom (R := R) (Z ≫ h ≫ G) = chainColourHom (𝟙 U.toDGModule) := by
      rw [chainColourHom_comp, chainColourHom_comp, hh1, Category.id_comp, hZ, hG,
        chainColourHom_id]
      simp [U]
    exact (SemifreeModule.homClass_eq_iff_unitShift (A := R.1.obj) (n := 0)
      (Z ≫ h ≫ G) (𝟙 _) i₀).1 ((chainColourHom_eq_iff _ _).1 h1)
  let z : T.basis →₀ R.1.obj.carrier := Z.toLinearMap (U.gen i₀).val
  have hz : z ∈ T.degSubgroup 0 := (DGModule.map_mem_cycles Z hgen).1
  have hzdeg : ∀ b ∈ z.support, T.degree b ≤ 0 := fun b hb =>
    SemifreeModule.degree_le_of_apply_ne_zero (M := T) hA hz (Finsupp.mem_support_iff.1 hb)
  -- the coefficient at the generator
  let coef : U.toDGModule.carrier →+ R.1.obj.carrier :=
    (Finsupp.applyAddHom i₀ : (U.basis →₀ R.1.obj.carrier) →+ R.1.obj.carrier)
  have hcoef_smul : ∀ (a : R.1.obj.carrier) (w : U.toDGModule.carrier),
      coef (a • w) = a * coef w := fun a w => rfl
  have hcoef_gen : coef (U.gen i₀).val = 1 := Finsupp.single_eq_same
  have hcoef_deg : ∀ {n : ℤ} {w : U.toDGModule.carrier}, w ∈ U.toDGModule.deg n →
      coef w ∈ R.1.obj.deg n := fun {n w} hw => by
    have := hw i₀
    rwa [SemifreeModule.degree_unitShift (A := R.1.obj) (n := 0) i₀, sub_zero] at this
  have hdecomp : ∀ w : U.toDGModule.carrier, w = coef w • (U.gen i₀).val := fun w =>
    Finsupp.ext fun i => by
      obtain rfl : i = i₀ := Subsingleton.elim (α := PUnit.{u + 1}) i i₀
      exact ((hcoef_smul _ _).trans ((congrArg (_ * ·) hcoef_gen).trans (mul_one _))).symm
  -- each pair of generators of degree zero has two cycles with the same product
  let F := h ≫ G
  let f : T.basis → R.1.obj.carrier := fun b => coef (F.toLinearMap (T.gen b).val)
  let pos : T.basis → Prop := fun b =>
    M.degree (b ⟨0, Finset.mem_univ _⟩) = 0 ∧ N.degree (b ⟨1, Finset.mem_univ _⟩) = 0
  let tuple : ∀ b : T.basis, ∀ a : Fin 2, ((pairTuple M N).obj a).toDGModule.Homog := fun b =>
    Fin.cases ⟨M.degree (b ⟨0, Finset.mem_univ _⟩),
        S.toLinearMap (M.gen (b ⟨0, Finset.mem_univ _⟩)).val, S.map_mem (M.gen_mem _)⟩
      (Fin.cases ⟨N.degree (b ⟨1, Finset.mem_univ _⟩),
        S'.toLinearMap (N.gen (b ⟨1, Finset.mem_univ _⟩)).val, S'.map_mem (N.gen_mem _)⟩
        fun a => a.elim0)
  have htuple : ∀ b, h.toLinearMap (T.gen b).val =
      (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).toFun (tuple b) := fun b =>
    hval b (tuple b) rfl rfl rfl rfl
  have hvanish : ∀ b ∈ z.support, ¬ pos b → f b = 0 := by
    intro b hb hpos
    have hsum := hzdeg b hb
    rw [degree_pairTensor] at hsum
    have hneg : M.degree (b ⟨0, Finset.mem_univ _⟩) < 0 ∨
        N.degree (b ⟨1, Finset.mem_univ _⟩) < 0 := by
      simp only [pos] at hpos
      omega
    have h0 : h.toLinearMap (T.gen b).val = 0 := by
      rw [htuple]
      rcases hneg with hn | hn
      · exact MultilinearMap.toFun_eq_zero _ (Finset.mem_univ (0 : Fin 2)) _
          (hSk _ hn _ (M.gen_mem _))
      · exact MultilinearMap.toFun_eq_zero _ (Finset.mem_univ (1 : Fin 2)) _
          (hSk' _ hn _ (N.gen_mem _))
    exact ((congrArg coef ((DGModule.comp_apply h G _).trans
      ((congrArg G.toLinearMap h0).trans (map_zero G.toLinearMap)))).trans (map_zero coef))
  have hf : ∀ b, pos b → f b ∈ R.1.obj.deg 0 := fun b hb => by
    refine hcoef_deg ?_
    have h' := F.map_mem (T.gen_mem b)
    rwa [degree_pairTensor, hb.1, hb.2, add_zero] at h'
  have hzc : ∀ b, pos b → z b ∈ R.1.obj.deg 0 := fun b hb => by
    have h' := hz b
    rwa [degree_pairTensor, hb.1, hb.2, add_zero, sub_zero] at h'
  let cls : T.basis → R.1.zeroHomology := fun b => if hb : pos b then
    CommDGAlgCat.toZeroHomology R.1 (zeroCycleOfMem (hf b hb)) else 0
  have hex : ∃ b, cls b ∉ p := by
    by_contra hall
    push Not at hall
    -- the combination is homologous to one
    let term : T.basis → CommDGAlgCat.zeroCycles R.1 := fun b => if hb : pos b then
      zeroCycleOfMem (hzc b hb) * zeroCycleOfMem (hf b hb) else 0
    have hterm : ∀ b ∈ z.support, (term b).1 = z b * f b := fun b hb => by
      by_cases hpb : pos b
      · simp only [term, dif_pos hpb]
        rfl
      · rw [hvanish b hb hpb, mul_zero]
        simp only [term, dif_neg hpb]
        rfl
    have hFz : coef (F.toLinearMap z) =
        (∑ b ∈ z.support, term b : CommDGAlgCat.zeroCycles R.1).1 := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl hterm]
      refine (congrArg coef ((T.apply_eq_extend F z).trans (Finsupp.linearCombination_apply _ z))
        ).trans ((map_sum coef _ _).trans ?_)
      exact Finset.sum_congr rfl fun b _ => hcoef_smul _ _
    have hclass : CommDGAlgCat.toZeroHomology R.1 (∑ b ∈ z.support, term b) = 1 := by
      refine Eq.trans ?_ (map_one (CommDGAlgCat.toZeroHomology R.1))
      refine Ideal.Quotient.eq.2 ?_
      obtain ⟨w, hw, hwd⟩ := hone
      refine ⟨coef w, hcoef_deg hw, ?_⟩
      have hd : U.toDGModule.d w = R.1.obj.d (coef w) • (U.gen i₀).val := by
        conv_lhs => rw [hdecomp w]
        rw [DGModule.d_smul _ _ (hcoef_deg hw), hgen.2, smul_zero, smul_zero, add_zero]
      have h' := congrArg coef (hd.symm.trans hwd)
      rw [hcoef_smul, hcoef_gen, mul_one, map_sub, hcoef_gen] at h'
      exact h'.trans (congrArg (· - 1) hFz)
    refine (inferInstance : p.IsPrime).ne_top ((Ideal.eq_top_iff_one p).2 ?_)
    rw [← hclass, map_sum]
    refine sum_mem fun b _ => ?_
    by_cases hpb : pos b
    · simp only [term, dif_pos hpb, map_mul]
      refine p.mul_mem_left _ ?_
      simpa only [cls, dif_pos hpb] using hall b
    · simp only [term, dif_neg hpb, map_zero]
      exact zero_mem _
  obtain ⟨b, hb⟩ := hex
  have hpb : pos b := by
    by_contra hn
    exact hb (by simp [cls, hn])
  simp only [cls, dif_pos hpb] at hb
  -- the two cycles
  have hx : S.toLinearMap (M.gen (b ⟨0, Finset.mem_univ _⟩)).val ∈ M.toDGModule.cycles 0 :=
    ⟨hpb.1 ▸ S.map_mem (M.gen_mem _), (S.map_d _).symm.trans (hSk (0 - 1) (by decide) _
      (M.toDGModule.d_mem (hpb.1 ▸ M.gen_mem _)))⟩
  have hy : S'.toLinearMap (N.gen (b ⟨1, Finset.mem_univ _⟩)).val ∈ N.toDGModule.cycles 0 :=
    ⟨hpb.2 ▸ S'.map_mem (N.gen_mem _), (S'.map_d _).symm.trans (hSk' (0 - 1) (by decide) _
      (N.toDGModule.d_mem (hpb.2 ▸ N.gen_mem _)))⟩
  obtain ⟨X, hX⟩ := SemifreeModule.exists_hom_unitShift (A := R.1.obj) hx
  obtain ⟨Y, hY⟩ := SemifreeModule.exists_hom_unitShift (A := R.1.obj) hy
  -- the algebra squared
  let W := pairTensor U U
  let g₀ : W.basis := pairGen i₀ i₀
  have hg : ∀ g : W.basis, g = g₀ := fun g =>
    pairGens_ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
      (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  have hWdeg : ∀ g : W.basis, W.degree g = 0 := fun g =>
    (degree_pairTensor g).trans ((congrArg₂ (· + ·)
      (SemifreeModule.degree_unitShift (A := R.1.obj) (n := 0) _)
      (SemifreeModule.degree_unitShift (A := R.1.obj) (n := 0) _)).trans (add_zero (0 : ℤ)))
  have hWd : ∀ g : W.basis, W.differential g = 0 := fun g => Finsupp.ext fun l =>
    (Submodule.mem_bot k).1 (hA (W.degree g - 1 - W.degree l)
      (by rw [hWdeg, hWdeg]; decide) ▸ W.differential_mem g l)
  have hg₀ : (W.gen g₀).val ∈ W.toDGModule.cycles 0 :=
    ⟨hWdeg g₀ ▸ W.gen_mem g₀, (W.d_gen g₀).trans (hWd g₀)⟩
  obtain ⟨Θ, hΘ⟩ := SemifreeModule.exists_hom_unitShift (A := R.1.obj) hg₀
  let Λ : W.toDGModule ⟶ U.toDGModule := W.lift (fun _ => (U.gen i₀).val)
    (fun g => hWdeg g ▸ hgen.1) fun g => by rw [hWd, map_zero]; exact hgen.2
  have hΘΛ : Θ ≫ Λ = 𝟙 _ := SemifreeModule.hom_ext _ fun i =>
    (DGModule.comp_apply _ _ _).trans ((congrArg Λ.toLinearMap (hΘ i)).trans
      (SemifreeModule.lift_gen _ _ _ _ g₀))
  have hΛΘ : Λ ≫ Θ = 𝟙 _ := SemifreeModule.hom_ext _ fun g =>
    (DGModule.comp_apply _ _ _).trans ((congrArg Θ.toLinearMap
      (SemifreeModule.lift_gen _ _ _ _ g)).trans ((hΘ i₀).trans (by rw [hg g]; rfl)))
  have : IsIso (chainColourHom (R := R) Θ) := ⟨chainColourHom Λ,
    by rw [← chainColourHom_comp, hΘΛ, chainColourHom_id],
    by rw [← chainColourHom_comp, hΛΘ, chainColourHom_id]⟩
  obtain ⟨H, hH, hHval⟩ := exists_pairTensor_map X Y
  refine ⟨zeroCycleOfMem (hf b hpb), chainColourHom X, chainColourHom Y,
    asIso (chainColourHom (R := R) Θ) ≪≫ pairTensorIso U U, φ ≪≫ j.symm, hb, ?_⟩
  have hcolour : chainColourHom (R := R) (Θ ≫ H ≫ G) = chainColourHom Θ ≫
      ((pairTensorIso U U).hom ≫ (chainColourHom X ⊗ₘ chainColourHom Y)) ≫ φ.hom ≫ j.inv := by
    rw [← pairTensorIso_natural₂ X Y H hH, chainColourHom_comp, chainColourHom_comp, hG]
    simp
  refine Eq.trans ?_ (congrArg (chainColourHom (R := R)) (SemifreeModule.hom_ext _ fun i => ?_ :
    Θ ≫ H ≫ G = SemifreeModule.unitShiftScalar 0 (zeroCycleOfMem (hf b hpb))))
  · rw [hcolour]
    simp
  · refine Eq.trans ?_ (SemifreeModule.unitShiftScalar_gen 0 _ i).symm
    obtain rfl : i = i₀ := Subsingleton.elim (α := PUnit.{u + 1}) i i₀
    refine ((DGModule.comp_apply _ _ _).trans ((congrArg (H ≫ G).toLinearMap (hΘ i₀)).trans
      ((DGModule.comp_apply H G _).trans (congrArg G.toLinearMap ?_)))).trans
        ((hdecomp _).trans rfl)
    refine (hHval g₀ (tuple b) ?_ (hX _).symm ?_ (hY _).symm).trans (htuple b).symm
    · exact hpb.1.trans (SemifreeModule.degree_unitShift _).symm
    · exact hpb.2.trans (SemifreeModule.degree_unitShift _).symm

end DerivedGeometry

end
