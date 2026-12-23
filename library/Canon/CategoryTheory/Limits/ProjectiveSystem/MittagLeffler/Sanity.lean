import Canon.CategoryTheory.Limits.ProjectiveSystem.MittagLeffler
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.SetTheory.Cardinal.Finite

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

noncomputable section

namespace ZMod

/-- The `n`-th term of `powSystem ℓ` has exactly `ℓⁿ` elements (`ℤ/ℓⁿ`, not `ℤ/ℓⁿ⁺¹` or `ℤ/ℓn`). -/
theorem card_powSystem_obj (ℓ n : ℕ) : Nat.card ((powSystem.{u} ℓ).obj (op n)) = ℓ ^ n := by
  change Nat.card (ULift.{u} (ZMod (ℓ ^ n))) = ℓ ^ n
  rw [Nat.card_ulift, Nat.card_zmod]

/-- The transition map `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ` of `powSystem ℓ` is reduction. -/
theorem powSystem_map_up (ℓ n : ℕ) (z : ZMod (ℓ ^ (n + 1))) :
    ((powSystem.{u} ℓ).map (homOfLE (Nat.le_succ n)).op (ULift.up z) : ULift.{u} (ZMod (ℓ ^ n))) =
      ULift.up (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) z) := by
  apply ULift.ext
  simp only [powSystem, AddCommGrpCat.uliftFunctor, RingHom.toAddMonoidHom_eq_coe, AddEquiv.ulift,
    AddEquiv.toAddMonoidHom_eq_coe, Nat.succ_eq_add_one, Functor.comp_obj, homOfLE_leOfHom,
    Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ, ConcreteCategory.hom_ofHom]
  rfl

/-- The `ℓ`-adic integers as a cone over `powSystem ℓ`, by the reductions `ℤ_ℓ → ℤ/ℓⁿ`. -/
def padicIntCone (p : ℕ) [Fact p.Prime] : Cone (powSystem.{u} p) where
  pt := AddCommGrpCat.of (ULift.{u} ℤ_[p])
  π := NatTrans.ofOpSequence
    (fun n => AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((PadicInt.toZModPow n).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom)))
    (fun n => by
      ext x
      change ULift.up (PadicInt.toZModPow n x.down) = (powSystem p).map
        (homOfLE (Nat.le_succ n)).op (ULift.up (PadicInt.toZModPow (n + 1) x.down))
      rw [powSystem_map_up, ZMod.castHom_apply,
        PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n)])

/-- The limit of `powSystem p` is `ℤ_p`, for `p` prime. -/
def limitPowSystemEquiv (p : ℕ) [Fact p.Prime] :
    (limit (powSystem.{u} p) : AddCommGrpCat.{u}) ≃+ ULift.{u} ℤ_[p] := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hπ : ∀ (n : ℕ) (x : ULift.{u} ℤ_[p]),
      limit.π (powSystem.{u} p) (op n) (limit.lift _ (padicIntCone.{u} p) x) =
        ULift.up (PadicInt.toZModPow n x.down) := fun n x => limit.lift_π_apply _ _ _
  refine (AddEquiv.ofBijective (limit.lift _ (padicIntCone.{u} p)).hom ⟨?_, fun y => ?_⟩).symm
  · refine (injective_iff_map_eq_zero _).2 fun x hx =>
      ULift.ext _ _ (PadicInt.ext_of_toZModPow.1 fun n => ?_)
    have h := hπ n x
    rw [hx, map_zero] at h
    exact (congrArg ULift.down h.symm).trans (map_zero _).symm
  · let a : ∀ n : ℕ, ZMod (p ^ n) := fun n => (limit.π (powSystem.{u} p) (op n) y).down
    have ha : ∀ n, ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) _ (a (n + 1)) = a n := fun n => by
      have h := limit.w_apply (powSystem.{u} p) (homOfLE (Nat.le_succ n)).op y
      exact (congrArg ULift.down (powSystem_map_up p n (a (n + 1)))).symm.trans
        (congrArg ULift.down h)
    let f : ℕ → ℤ := fun n => ((a n).val : ℤ)
    have hf : ∀ i, (p : ℤ) ^ i ∣ f (i + 1) - f i := fun i => by
      have h := (ZMod.intCast_eq_intCast_iff_dvd_sub (f i) (f (i + 1)) (p ^ i)).1 (by
        change (((a i).val : ℤ) : ZMod (p ^ i)) = (((a (i + 1)).val : ℤ) : ZMod (p ^ i))
        rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_val]
        exact (ha i).symm)
      rwa [Nat.cast_pow] at h
    refine ⟨ULift.up (PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f p hf)),
      Concrete.limit_ext _ _ _ fun ⟨n⟩ => ?_⟩
    refine (hπ n _).trans (ULift.ext _ _ ?_)
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f p hf]
    exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)

/-- The transition maps of `powSystem ℓ` are the reductions `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ` (not zero, not the
identity on representatives): the class of `k` goes to the class of `k`. -/
theorem powSystem_map_natCast (ℓ n k : ℕ) :
    ((powSystem.{u} ℓ).map (homOfLE (Nat.le_succ n)).op
      (ULift.up (k : ZMod (ℓ ^ (n + 1)))) : ULift.{u} (ZMod (ℓ ^ n))) =
      ULift.up (k : ZMod (ℓ ^ n)) :=
  (powSystem_map_up ℓ n _).trans (congrArg ULift.up (map_natCast _ k))

end ZMod

namespace SSet

/-- `H⁰(Δ[0]; M)` has the cardinality of `M` (the point has `H⁰ = M`). -/
theorem card_cohomology_zero_stdSimplex_zero (M : AddCommGrpCat.{u}) :
    Nat.card (((cohomologyFunctor 0).obj M).obj (op Δ[0])) = Nat.card M := by
  let Y : SimplicialObject AddCommGrpCat.{u} :=
    (SimplicialObject.whiskering _ _).obj AddCommGrpCat.free |>.obj Δ[0]
  let K := (cochainComplexFunctor.obj M).obj (op Δ[0])
  have hsub : ∀ n : ℕ, Subsingleton ((Δ[0] : SSet.{u}) _⦋n⦌) := fun n =>
    ⟨fun x y => stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩
  have hY : Y.δ (0 : Fin 2) = Y.δ 1 := by
    change AddCommGrpCat.free.map ((Δ[0] : SSet.{u}).map _) =
      AddCommGrpCat.free.map ((Δ[0] : SSet.{u}).map _)
    congr 1
    refine TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x => ?_))
    exact Subsingleton.elim _ _
  have hC : (AlgebraicTopology.AlternatingFaceMapComplex.obj Y).d (0 + 1) 0 = 0 := by
    rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq, Fin.sum_univ_two, hY]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, add_neg_cancel]
  have hd : K.d 0 1 = 0 := by
    change (preadditiveYoneda.obj M).map
      ((AlgebraicTopology.AlternatingFaceMapComplex.obj Y).d (0 + 1) 0).op = 0
    rw [hC, op_zero, Functor.map_zero]
  have hd0 : K.d 0 0 = 0 := K.shape 0 0 (fun h => Nat.succ_ne_zero 0 h)
  let e : K.homology 0 ≅ K.X 0 :=
    (K.isoHomologyπ 0 0 CochainComplex.prev_nat_zero hd0).symm ≪≫
      K.iCyclesIso 0 1 ((ComplexShape.up ℕ).next_eq' rfl) hd
  let x0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  let : Unique ((Δ[0] : SSet.{u}) _⦋0⦌) := uniqueOfSubsingleton x0
  let e1 : (AddCommGrpCat.free.obj ((Δ[0] : SSet.{u}) _⦋0⦌) ⟶ M) ≃
      (FreeAbelianGroup ((Δ[0] : SSet.{u}) _⦋0⦌) →+ M) :=
    ⟨fun f => f.hom, AddCommGrpCat.ofHom, fun _ => rfl, fun _ => rfl⟩
  let e2 := e1.trans (FreeAbelianGroup.lift.symm.trans (Equiv.funUnique _ _))
  change Nat.card (K.homology 0) = _
  exact Nat.card_congr (e.addCommGroupIsoToAddEquiv.toEquiv.trans e2)

/-- A simplicial set with finitely many `q`-simplices has finite `H^q(X; M)` for finite `M`. -/
theorem finite_cohomology (q : ℕ) (M : AddCommGrpCat.{u}) [Finite M] (X : SSet.{u})
    [Finite (X _⦋q⦌)] : Finite (((cohomologyFunctor q).obj M).obj (op X)) := by
  let K := (cochainComplexFunctor.obj M).obj (op X)
  let e1 : (AddCommGrpCat.free.obj (X _⦋q⦌) ⟶ M) ≃ (FreeAbelianGroup (X _⦋q⦌) →+ M) :=
    ⟨fun f => f.hom, AddCommGrpCat.ofHom, fun _ => rfl, fun _ => rfl⟩
  let e := e1.trans FreeAbelianGroup.lift.symm
  have hX : Finite (K.X q) := Finite.of_equiv _ e.symm
  have hZ : Finite (K.cycles q) :=
    Finite.of_injective _ ((AddCommGrpCat.mono_iff_injective (K.iCycles q)).1 inferInstance)
  change Finite (K.homology q)
  exact Finite.of_surjective _ ((AddCommGrpCat.epi_iff_surjective (K.homologyπ q)).1 inferInstance)

variable {J : Type u} [SmallCategory J] [IsFiltered J]

/-- If the index category has a terminal object `t`, then `H^q(X; M) ≅ H^q(X_t; M)`: the system
is computed by a colimit (not a limit) over the index. -/
theorem proCohomology_iso_of_isTerminal (X : Jᵒᵖ ⥤ SSet.{u}) (q : ℕ) (M : AddCommGrpCat.{u})
    {t : J} (ht : IsTerminal t) :
    Nonempty ((proCohomologyFunctor X q).obj M ≅
      ((cohomologyFunctor q).obj M).obj (op (X.obj (op t)))) :=
  ⟨colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal ht _⟩⟩

/-- A system with a terminal member having finitely many simplices in each degree satisfies (F)
(for `ℓ ≠ 0`); in particular the constant system at the point does, though its `H⁰(−, ℤ_ℓ)` is
infinite. -/
theorem satisfiesConditionF_of_isTerminal (X : Jᵒᵖ ⥤ SSet.{u}) (ℓ : ℕ) [NeZero ℓ] {t : J}
    (ht : IsTerminal t) (hfin : ∀ n : ℕ, Finite ((X.obj (op t)) _⦋n⦌)) :
    SatisfiesConditionF X ℓ := by
  intro n q
  obtain ⟨e⟩ := proCohomology_iso_of_isTerminal X q ((ZMod.powSystem.{u} ℓ).obj (op n)) ht
  have : Finite ((ZMod.powSystem.{u} ℓ).obj (op n)) := Nat.finite_of_card_ne_zero (by
    rw [ZMod.card_powSystem_obj]; exact pow_ne_zero n (NeZero.ne ℓ))
  have := hfin q
  have := finite_cohomology q ((ZMod.powSystem.{u} ℓ).obj (op n)) (X.obj (op t))
  exact Finite.of_equiv _ e.symm.addCommGroupIsoToAddEquiv.toEquiv

/-- Elements of `H^q(X, ℤ_ℓ)` are exactly the compatible sequences of elements of the
`H^q(X, ℤ/ℓⁿ)` under reduction (a limit, not a colimit). -/
theorem adicCohomology_equiv_sections (X : Jᵒᵖ ⥤ SSet.{u}) (ℓ q : ℕ) :
    Nonempty (adicCohomology X ℓ q ≃
      ((ZMod.powSystem.{u} ℓ ⋙ proCohomologyFunctor X q) ⋙ forget AddCommGrpCat).sections) :=
  ⟨(preservesLimitIso (forget AddCommGrpCat.{u}) _).toEquiv.trans (Types.limitEquivSections _)⟩

/-- Non-instance of (F): for `ℓ = 0` the coefficients `ℤ/0ⁿ = ℤ` (`n ≥ 1`) are integral, and
`H⁰(pt; ℤ) = ℤ` is infinite, so the constant system at the point fails (F). -/
theorem not_satisfiesConditionF_const_stdSimplex_zero_zero :
    ¬ SatisfiesConditionF ((Functor.const (Discrete PUnit.{u + 1})ᵒᵖ).obj Δ[0]) 0 := by
  intro h
  have hf := h 1 0
  obtain ⟨e⟩ := proCohomology_iso_of_isTerminal
    ((Functor.const (Discrete PUnit.{u + 1})ᵒᵖ).obj Δ[0]) 0 ((ZMod.powSystem.{u} 0).obj (op 1))
    (t := ⟨⟨⟩⟩) (IsTerminal.ofUniqueHom (fun _ => eqToHom (Subsingleton.elim _ _))
      (fun _ _ => Subsingleton.elim _ _))
  have hc := card_cohomology_zero_stdSimplex_zero ((ZMod.powSystem.{u} 0).obj (op 1))
  have : Finite (((cohomologyFunctor 0).obj ((ZMod.powSystem.{u} 0).obj (op 1))).obj (op Δ[0])) :=
    Finite.of_equiv _ e.addCommGroupIsoToAddEquiv.toEquiv
  have h0 : Nat.card ((ZMod.powSystem.{u} 0).obj (op 1)) = 0 := by
    change Nat.card (ULift.{u} (ZMod (0 ^ 1))) = 0
    rw [pow_one, Nat.card_ulift, Nat.card_eq_zero_of_infinite]
  rw [h0] at hc
  exact Nat.card_pos.ne' hc

/-- The degree-`0` coboundary of the cochain complex of the point vanishes (`d₀ - d₁ = 0`). -/
theorem cochain_d_zero_one_stdSimplex_zero (M : AddCommGrpCat.{u}) :
    ((cochainComplexFunctor.obj M).obj (op (Δ[0] : SSet.{u}))).d 0 1 = 0 := by
  let Y : SimplicialObject AddCommGrpCat.{u} :=
    (SimplicialObject.whiskering _ _).obj AddCommGrpCat.free |>.obj Δ[0]
  have hY : Y.δ (0 : Fin 2) = Y.δ 1 := by
    change AddCommGrpCat.free.map ((Δ[0] : SSet.{u}).map _) =
      AddCommGrpCat.free.map ((Δ[0] : SSet.{u}).map _)
    congr 1
    refine TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x => ?_))
    exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  have hC : (AlgebraicTopology.AlternatingFaceMapComplex.obj Y).d (0 + 1) 0 = 0 := by
    rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq, Fin.sum_univ_two, hY]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      add_neg_cancel]
  change (preadditiveYoneda.obj M).map
    ((AlgebraicTopology.AlternatingFaceMapComplex.obj Y).d (0 + 1) 0).op = 0
  rw [hC, op_zero, Functor.map_zero]

/-- `H¹(Δ[0]; M) = 0`: the degree-`1` coboundary of the point is `Hom(δ₀, M)`, which is injective
(a non-zero coboundary; with zero differentials `H¹` would be `C¹ = M`). -/
theorem cohomology_one_stdSimplex_zero (M : AddCommGrpCat.{u}) :
    Subsingleton (((cohomologyFunctor 1).obj M).obj (op (Δ[0] : SSet.{u}))) := by
  let Y : SimplicialObject AddCommGrpCat.{u} :=
    (SimplicialObject.whiskering _ _).obj AddCommGrpCat.free |>.obj Δ[0]
  let K := (cochainComplexFunctor.obj M).obj (op (Δ[0] : SSet.{u}))
  have hsub : ∀ n : ℕ, Subsingleton ((Δ[0] : SSet.{u}) _⦋n⦌) := fun n =>
    ⟨fun x y => stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩
  have hδ : ∀ i : Fin 3, Y.δ i = Y.δ 0 := fun i => by
    change AddCommGrpCat.free.map ((Δ[0] : SSet.{u}).map _) =
      AddCommGrpCat.free.map ((Δ[0] : SSet.{u}).map _)
    congr 1
    refine TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x => ?_))
    exact Subsingleton.elim _ _
  have hC : (AlgebraicTopology.AlternatingFaceMapComplex.obj Y).d (1 + 1) 1 =
      Y.δ (0 : Fin 3) := by
    rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq, Fin.sum_univ_three, hδ 1, hδ 2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
      neg_one_sq, add_neg_cancel, zero_add]
  have hepi : Epi (Y.δ (0 : Fin 3)) := by
    have x1 : (Δ[0] : SSet.{u}) _⦋2⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
    change Epi (AddCommGrpCat.free.map ((Δ[0] : SSet.{u}).map (SimplexCategory.δ 0).op))
    have : IsIso ((Δ[0] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 3)).op) :=
      (isIso_iff_bijective _).2 ⟨fun a b _ => Subsingleton.elim a b,
        fun y => ⟨x1, Subsingleton.elim _ _⟩⟩
    infer_instance
  have hd : K.d 1 2 = (preadditiveYoneda.obj M).map (Y.δ (0 : Fin 3)).op := by
    change (preadditiveYoneda.obj M).map
      ((AlgebraicTopology.AlternatingFaceMapComplex.obj Y).d (1 + 1) 1).op = _
    rw [hC]
  have hmono : Mono (K.d 1 2) := by
    rw [hd]
    refine (AddCommGrpCat.mono_iff_injective _).2 fun g h hgh => ?_
    exact (cancel_epi (Y.δ (0 : Fin 3))).1 hgh
  have hi : K.iCycles 1 = 0 := (cancel_mono (K.d 1 2)).1 (by
    simp only [HomologicalComplex.iCycles_d, zero_comp])
  have hz : IsZero (K.cycles 1) := by
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_mono (K.iCycles 1)).1 (by rw [hi, comp_zero, zero_comp])
  have hh : IsZero (K.homology 1) := by
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_epi (K.homologyπ 1)).1 (hz.eq_of_src _ _)
  change Subsingleton (K.homology 1)
  exact AddCommGrpCat.subsingleton_of_isZero hh

/-- Degree-`0` cochains on the point are the values at its vertex. -/
def cochainZeroStdSimplexZeroEquiv (M : AddCommGrpCat.{u}) :
    ((cochainComplexFunctor.obj M).obj (op (Δ[0] : SSet.{u}))).X 0 ≃+ M where
  toFun g := g.hom (FreeAbelianGroup.of (stdSimplex.objEquiv.symm (𝟙 _)))
  invFun m := AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun _ => m)
  left_inv g := AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun x => by
    have hx : x = stdSimplex.objEquiv.symm (𝟙 _) :=
      stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    rw [hx]
    exact FreeAbelianGroup.lift_apply_of _ _)
  right_inv m := FreeAbelianGroup.lift_apply_of (fun _ => m) _
  map_add' _ _ := rfl

/-- `H⁰(X; M) ≅ C⁰(X; M)`, naturally in `M`, when the degree-`0` coboundary vanishes. -/
def cohomologyZeroIsoOfD (X : SSet.{u})
    (hX : ∀ M, ((cochainComplexFunctor.obj M).obj (op X)).d 0 1 = 0) :
    cohomologyFunctor.{u} 0 ⋙ (evaluation _ _).obj (op X) ≅
      cochainComplexFunctor ⋙ (evaluation _ _).obj (op X) ⋙
        HomologicalComplex.eval _ _ 0 :=
  NatIso.ofComponents
    (fun M => ((cochainComplexFunctor.obj M).obj (op X)).isoHomologyπ₀.symm ≪≫
      ((cochainComplexFunctor.obj M).obj (op X)).iCyclesIso 0 1
        ((ComplexShape.up ℕ).next_eq' rfl) (hX M))
    (fun {M M'} f => by
      change HomologicalComplex.homologyMap ((cochainComplexFunctor.map f).app (op X)) 0 ≫
          ((cochainComplexFunctor.obj M').obj (op X)).isoHomologyπ₀.inv ≫
            ((cochainComplexFunctor.obj M').obj (op X)).iCycles 0 =
        (((cochainComplexFunctor.obj M).obj (op X)).isoHomologyπ₀.inv ≫
          ((cochainComplexFunctor.obj M).obj (op X)).iCycles 0) ≫
            ((cochainComplexFunctor.map f).app (op X)).f 0
      rw [CochainComplex.isoHomologyπ₀_inv_naturality_assoc, HomologicalComplex.cyclesMap_i,
        Category.assoc])

/-- `C⁰(Δ[0]; M) ≅ M`, naturally in `M`. -/
def cochainZeroStdSimplexZeroIso :
    cochainComplexFunctor.{u} ⋙ (evaluation _ _).obj (op (Δ[0] : SSet.{u})) ⋙
      HomologicalComplex.eval _ _ 0 ≅ 𝟭 AddCommGrpCat.{u} :=
  NatIso.ofComponents (fun M => (cochainZeroStdSimplexZeroEquiv M).toAddCommGrpIso)
    (fun _ => rfl)

/-- For the constant system indexed by the point, `H^q(X; M) ≅ H^q(X₀; M)`, naturally in `M`. -/
def proCohomologyConstIso (X : SSet.{u}) (q : ℕ) :
    cohomologyFunctor.{u} q ⋙ (evaluation _ _).obj (op X) ≅
      proCohomologyFunctor ((Functor.const (Discrete PUnit.{u + 1})ᵒᵖ).obj X) q :=
  have t : IsTerminal (⟨⟨⟩⟩ : Discrete PUnit.{u + 1}) :=
    IsTerminal.ofUniqueHom (fun _ => eqToHom (Subsingleton.elim _ _))
      (fun _ _ => Subsingleton.elim _ _)
  NatIso.ofComponents
    (fun M => @asIso _ _ _ _ (colimit.ι (((Functor.const _).obj X).rightOp ⋙
      (cohomologyFunctor q).obj M) ⟨⟨⟩⟩) (isIso_ι_of_isTerminal t _))
    (fun f => by
      simp only [Functor.comp_obj, evaluation_obj_obj, proCohomologyFunctor,
        Functor.whiskeringLeft_obj_obj, colim_obj, Functor.comp_map, evaluation_obj_map, asIso_hom,
        Functor.whiskeringLeft_obj_map, colim_map, ι_colimMap, Functor.rightOp_obj,
        Functor.const_obj_obj, Functor.whiskerLeft_app])

/-- `H⁰` of the constant system at the point is the coefficient group, naturally. -/
def proCohomologyConstStdSimplexZeroIso :
    proCohomologyFunctor ((Functor.const (Discrete PUnit.{u + 1})ᵒᵖ).obj Δ[0]) 0 ≅
      𝟭 AddCommGrpCat.{u} :=
  (proCohomologyConstIso _ 0).symm ≪≫ cohomologyZeroIsoOfD _ cochain_d_zero_one_stdSimplex_zero ≪≫
    cochainZeroStdSimplexZeroIso

/-- Transport of the `ℤ_p`-action along `lim (powSystem ⋙ F) ≅ lim powSystem ≅ ℤ_p`, for a
coefficient functor `F ≅ 𝟭`: multiplication by `a` on `ℤ_p` corresponds to the action induced by
`ZMod.powSystemEnd p a` through `F`. -/
private theorem lift_padicIntCone_comp_inv_comm (p : ℕ) [Fact p.Prime]
    (F : AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u}) (ψ : F ≅ 𝟭 _) (a : ℤ_[p])
    (m : (ZMod.padicIntCone.{u} p).pt ⟶ (ZMod.padicIntCone.{u} p).pt)
    (hm : ∀ y : ULift.{u} ℤ_[p], m y = a • y) :
    m ≫ limit.lift _ (ZMod.padicIntCone.{u} p) ≫
        (HasLimit.isoOfNatIso (Functor.isoWhiskerLeft _ ψ ≪≫ Functor.rightUnitor _)).inv =
      limit.lift _ (ZMod.padicIntCone.{u} p) ≫
        (HasLimit.isoOfNatIso (Functor.isoWhiskerLeft _ ψ ≪≫ Functor.rightUnitor _)).inv ≫
          lim.map (Functor.whiskerRight (ZMod.powSystemEnd.{u} p a) F) := by
  refine limit.hom_ext fun j => ?_
  simp only [lim_map, Category.assoc, limMap_π, HasLimit.isoOfNatIso_inv_π_assoc,
    HasLimit.isoOfNatIso_inv_π, limit.lift_π_assoc, Iso.trans_inv, NatTrans.comp_app,
    Functor.rightUnitor_inv_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp]
  rw [← ψ.inv.naturality, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (AddCommGrpCat.ext fun (y : ULift.{u} ℤ_[p]) => ?_)
  change (ZMod.padicIntCone.{u} p).π.app j (m y) = _
  rw [hm]
  change ULift.up (PadicInt.toZModPow j.unop (a * y.down)) =
    ULift.up (PadicInt.toZModPow j.unop a * PadicInt.toZModPow j.unop y.down)
  rw [map_mul]

/-- `H⁰(pt, ℤ_p) ≅ ℤ_p`, the limit of the `H⁰(pt, ℤ/pⁿ) = ℤ/pⁿ` along the reductions. -/
def adicCohomologyConstStdSimplexZeroEquiv (p : ℕ) [Fact p.Prime] :
    adicCohomology ((Functor.const (Discrete PUnit.{u + 1})ᵒᵖ).obj Δ[0]) p 0 ≃+
      ULift.{u} ℤ_[p] :=
  (HasLimit.isoOfNatIso (Functor.isoWhiskerLeft _ proCohomologyConstStdSimplexZeroIso ≪≫
    Functor.rightUnitor _)).addCommGroupIsoToAddEquiv.trans (ZMod.limitPowSystemEquiv p)

/-- Value (characterisation 4): for `p` prime, `H⁰(pt, ℤ_p) ≅ ℤ_p`, the limit of the
`H⁰(pt, ℤ/pⁿ) = ℤ/pⁿ` along the reductions. -/
theorem adicCohomology_const_stdSimplex_zero (p : ℕ) [Fact p.Prime] :
    Nonempty (adicCohomology ((Functor.const (Discrete PUnit.{u + 1})ᵒᵖ).obj Δ[0]) p 0 ≃+
      ULift.{u} ℤ_[p]) :=
  ⟨adicCohomologyConstStdSimplexZeroEquiv p⟩

/-- The `ℤ_p`-module structure on `H^q(X, ℤ_p)` extends its `ℤ`-module structure: an integer
`k`, viewed in `ℤ_p`, acts by `k • −` (zsmul). -/
theorem intCast_smul_adicCohomology (X : Jᵒᵖ ⥤ SSet.{u}) (p q : ℕ) [Fact p.Prime] (k : ℤ)
    (x : adicCohomology X p q) : ((k : ℤ_[p]) • x) = k • x := by
  change adicCohomologyEnd X p q (k : ℤ_[p]) x = k • x
  rw [map_intCast, AddMonoid.End.intCast_apply]

/-- `H⁰(pt, ℤ_p) ≅ ℤ_p` (`adicCohomologyConstStdSimplexZeroEquiv`) is `ℤ_p`-linear: `a ∈ ℤ_p`
acts on `H⁰(pt, ℤ_p)` through the coefficients as multiplication by `a` on `ℤ_p`. -/
theorem adicCohomologyConstStdSimplexZeroEquiv_map_smul (p : ℕ) [Fact p.Prime] (a : ℤ_[p])
    (x : adicCohomology ((Functor.const (Discrete PUnit.{u + 1})ᵒᵖ).obj Δ[0]) p 0) :
    adicCohomologyConstStdSimplexZeroEquiv p (a • x) =
      a • adicCohomologyConstStdSimplexZeroEquiv p x := by
  let e := adicCohomologyConstStdSimplexZeroEquiv.{u} p
  have key := lift_padicIntCone_comp_inv_comm p _ proCohomologyConstStdSimplexZeroIso a
    (AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom (ULift.{u} ℤ_[p]) a)) fun _ => rfl
  have hsymm : ∀ y, e.symm (a • y) = a • e.symm y := fun y =>
    ConcreteCategory.congr_hom key y
  calc e (a • x) = e (a • e.symm (e x)) := by rw [e.symm_apply_apply]
    _ = a • e x := by rw [← hsymm, e.apply_symm_apply]

end SSet

namespace ModuleCat

/-- `ℤ ⊗_ℤ ℤ/2 ≅ ℤ/2` is nonzero (whereas `Hom(ℤ/2, ℤ) = 0`): (354) tensors, it does not take
Hom. -/
theorem tensorFunctor_zmod_two_obj_int_nontrivial :
    Nontrivial ((tensorFunctor (ModuleCat.of ℤ (ZMod 2))).obj (ModuleCat.of ℤ ℤ)) := by
  change Nontrivial (TensorProduct ℤ ℤ (ZMod 2))
  exact (TensorProduct.lid ℤ (ZMod 2)).toEquiv.nontrivial

variable {A : Type u} [CommRing A]

/-- Characterisation of (355) in its easiest instance: for an index set with a top element,
`colim_i Hom(N_i, −) ≅ Hom(N_⊤, −)` (a colimit over the index, not a limit). -/
theorem colimHomFunctor_iso_of_top {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    [OrderTop I] (N : Iᵒᵖ ⥤ ModuleCat.{u} A) :
    Nonempty (colimHomFunctor N ≅ preadditiveCoyoneda.obj (op (N.obj (op ⊤)))) :=
  ⟨NatIso.ofComponents
    (fun L => colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal isTerminalTop _⟩)
    (fun {L L'} g => colimit.hom_ext fun i => by
      simp only [colimHomFunctor, Functor.comp_map, colim_map, ι_colimMap_assoc,
        colimit.isoColimitCocone_ι_hom, colimit.isoColimitCocone_ι_hom_assoc]
      exact ((N.rightOp ⋙ preadditiveCoyoneda).map (isTerminalTop.from i)).naturality g)⟩

/-- Degenerate case decided: over an empty index set (355) is the zero functor. -/
theorem colimHomFunctor_obj_subsingleton_of_isEmpty {I : Type u} [Preorder I]
    [IsDirected I (· ≤ ·)] [IsEmpty I] (N : Iᵒᵖ ⥤ ModuleCat.{u} A) (L : ModuleCat.{u} A) :
    Subsingleton ((colimHomFunctor N).obj L) := by
  have h : 𝟙 ((colimHomFunctor N).obj L) = 0 := colimit.hom_ext fun i => isEmptyElim i
  refine ⟨fun x y => ?_⟩
  have hx : x = 0 := by
    have hx := ConcreteCategory.congr_hom h x
    simp only [AddCommGrpCat.hom_id, AddMonoidHom.id_apply, AddCommGrpCat.hom_zero,
      AddMonoidHom.zero_apply] at hx
    exact hx
  have hy : y = 0 := by
    have hy := ConcreteCategory.congr_hom h y
    simp only [AddCommGrpCat.hom_id, AddMonoidHom.id_apply, AddCommGrpCat.hom_zero,
      AddMonoidHom.zero_apply] at hy
    exact hy
  rw [hx, hy]

/-- The forgetful functor is in class (354): it is `L ↦ L ⊗_A A`. -/
theorem isTensorFunctor_forget₂ :
    IsTensorFunctor (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) :=
  ⟨𝟙_ _, ⟨(Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (MonoidalCategory.rightUnitorNatIso _).symm _⟩⟩

/-- The forgetful functor is in class (355): it is `L ↦ Hom(A, L)` for the one-term system. -/
theorem isColimHomFunctor_forget₂ :
    IsColimHomFunctor (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) := by
  let e : preadditiveCoyoneda.obj (op (ModuleCat.of A A)) ≅
      forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} :=
    NatIso.ofComponents
      (fun L => (ModuleCat.homAddEquiv.trans
        (LinearMap.ringLmapEquivSelf A ℕ L).toAddEquiv).toAddCommGrpIso)
      (fun g => by ext f; rfl)
  exact ⟨PUnit, inferInstance, inferInstance,
    (Functor.const _).obj (ModuleCat.of A A),
    ⟨e.symm ≪≫ (colimHomFunctor_iso_of_top ((Functor.const _).obj (ModuleCat.of A A))).some.symm⟩⟩

/-- Non-instance of both classes: the constant functor with value `ℤ` is in neither (354) nor
(355), since every functor of either class vanishes at the zero module. -/
theorem constInt_not_mem_classes :
    ¬ IsTensorFunctor ((Functor.const (ModuleCat.{u} A)).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ∧
      ¬ IsColimHomFunctor
        ((Functor.const (ModuleCat.{u} A)).obj (AddCommGrpCat.of (ULift.{u} ℤ))) := by
  let Z : ModuleCat.{u} A := ModuleCat.of A PUnit.{u + 1}
  have hZ : ¬ Subsingleton (ULift.{u} ℤ) := fun h =>
    absurd (congrArg ULift.down (h.elim (ULift.up 0) (ULift.up 1))) (by decide)
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    have : Subsingleton ((tensorFunctor M).obj Z) := by
      change Subsingleton (TensorProduct A Z M)
      refine subsingleton_of_forall_eq 0 fun x => ?_
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul x m => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
      | add x y hx hy => rw [hx, hy, add_zero]
    exact hZ ((e.app Z).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.2 this)
  · rintro ⟨I, _, _, N, ⟨e⟩⟩
    have hz : IsZero ((colimHomFunctor N).obj Z) :=
      (IsZero.iff_id_eq_zero _).2 (colimit.hom_ext fun i =>
        (@AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (N.obj (op i) ⟶ Z))
          ⟨fun _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩).eq_of_src
            _ _)
    exact hZ ((e.app Z).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.2
      (AddCommGrpCat.subsingleton_of_isZero hz))

end ModuleCat

