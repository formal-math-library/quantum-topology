import Canon.DerivedGeometry.DG.DegreeZeroCycles
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareZeroShift
import Canon.Lemmas.DerivedGeometry.Postnikov.Truncation
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Split square-zero extensions as square-zero squares

For an algebra `T`, a module `N` and an integer `j` the square of the square-zero ideal `N` of
`T ⊕ N[j]` has as base `T ⊕ N[j + 1]` and has a section at its discrete corner.  A connective
algebra with zero differential and elements in degrees `0` and `m ≠ 0` alone is such an extension,
which applies to the bases of the squares of a Postnikov tower.

## Main definitions

* `DerivedGeometry.splitSquareZero`: the square-zero ideals, with `splitSection` and
  `splitBaseMap`.

## Main results

* `DerivedGeometry.splitBaseMap_bijective`: the base is the next extension.
* `DerivedGeometry.exists_squareZeroShift_bijective`: recognition of split extensions.
* `DerivedGeometry.exists_squareZeroShift_bijective_base`: the bases of a Postnikov tower.
-/

universe u

open CategoryTheory DirectSum TrivSqZeroExt

namespace DerivedGeometry

open DGQuotient OddExtension Twist

variable (k : Type u) [CommRing k] (T : Type u) [CommRing T] [Algebra k T] (N : Type u)
  [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
  [IsScalarTower k T N] (j : ℤ)

/-- The extension is connective when the degree of the module is not negative. -/
theorem squareZeroShift_connective {j : ℤ} (hj : 0 ≤ j) (i : ℤ) (hi : i < 0) :
    (squareZeroShift k T N j).obj.deg i = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx =>
    TrivSqZeroExt.ext (hx.1 (by omega)) (hx.2 (by omega))

/-- The extension by a module in degree zero is discrete. -/
theorem squareZeroShift_zero_discrete (i : ℤ) (hi : i ≠ 0) :
    (squareZeroShift k T N 0).obj.deg i = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx => TrivSqZeroExt.ext (hx.1 hi) (hx.2 hi)

/-- The part of a given degree. -/
theorem decompose_squareZeroShift (x : (squareZeroShift k T N j).obj.carrier) (n : ℤ) :
    (decompose (squareZeroShift k T N j).obj.deg x n : (squareZeroShift k T N j).obj.carrier) =
      shiftComponent k T N j n x := by
  classical
  induction x using DirectSum.Decomposition.inductionOn (squareZeroShift k T N j).obj.deg with
  | zero =>
    rw [decompose_zero]
    exact (map_zero (shiftComponent k T N j n)).symm
  | add x y hx hy =>
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy]
    exact (map_add (shiftComponent k T N j n) _ _).symm
  | @homogeneous m x =>
    refine Eq.trans ?_ (shiftComponent_of_mem x.2).symm
    by_cases h : m = n
    · subst h
      exact (decompose_of_mem_same _ x.2).trans (if_pos rfl).symm
    · exact (decompose_of_mem_ne _ x.2 h).trans (if_neg h).symm

/-- The module as an ideal. -/
noncomputable def shiftIdeal : TwoSidedIdeal (squareZeroShift k T N j).obj.carrier :=
  TwoSidedIdeal.ker (fstHom k T N)

variable {k T N j} in
/-- Membership of the module. -/
theorem mem_shiftIdeal {x : TrivSqZeroExt T N} : x ∈ shiftIdeal k T N j ↔ x.fst = 0 :=
  TwoSidedIdeal.mem_ker _

/-- The module is a dg ideal. -/
theorem isDGIdeal_shiftIdeal : IsDGIdeal (squareZeroShift k T N j).obj (shiftIdeal k T N j) where
  component_mem {x} hx n := by
    refine mem_shiftIdeal.2 ?_
    refine (congrArg TrivSqZeroExt.fst (decompose_squareZeroShift k T N j x n)).trans ?_
    show (inl (if n = 0 then x.fst else 0) + inr _ : TrivSqZeroExt T N).fst = 0
    rw [fst_add, fst_inl, fst_inr, add_zero, mem_shiftIdeal.1 hx, ite_self]
  d_mem _ := zero_mem _

/-- The square-zero ideals of a split extension: the module twice. -/
noncomputable def splitSquareZero : SquareZeroIdeals (squareZeroShift k T N j) where
  ker := shiftIdeal k T N j
  ann := shiftIdeal k T N j
  isDGIdeal_ker := isDGIdeal_shiftIdeal k T N j
  isDGIdeal_ann := isDGIdeal_shiftIdeal k T N j
  le := le_rfl
  mul_eq_zero x hx y hy := by
    refine TrivSqZeroExt.ext ?_ ?_
    · exact (fst_mul x y).trans (by rw [mem_shiftIdeal.1 hx, zero_mul]; rfl)
    · refine (snd_mul x y).trans ?_
      rw [mem_shiftIdeal.1 hx, mem_shiftIdeal.1 hy, zero_smul, MulOpposite.op_zero, zero_smul,
        add_zero]
      rfl

/-- The quotient by the module is discrete. -/
theorem splitSquareZero_quotient_discrete (i : ℤ) (hi : i ≠ 0) :
    (commQuotient (splitSquareZero k T N j).isDGIdeal_ann).obj.deg i = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun q hq => ?_
  obtain ⟨x, hx, rfl⟩ := exists_commQuotientMap_eq hq
  exact commQuotientMap_eq_zero_iff.2 (mem_shiftIdeal.2 (hx.1 hi))

/-- The section of the discrete corner. -/
noncomputable def splitSection :
    commQuotient (splitSquareZero k T N j).isDGIdeal_ann ⟶ squareZeroShift k T N j :=
  desc _ (squareZeroShiftBase k T N j) fun x hx => by
    refine (squareZeroShiftBase_apply k T N j x).trans ?_
    rw [mem_shiftIdeal.1 hx, inl_zero]
    rfl

/-- The section splits the quotient map. -/
@[reassoc]
theorem splitSection_commQuotientMap :
    splitSection k T N j ≫ commQuotientMap (splitSquareZero k T N j).isDGIdeal_ann = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun q => ?_))
  obtain ⟨x, rfl⟩ := commQuotientMap_surjective q
  show (commQuotientMap (splitSquareZero k T N j).isDGIdeal_ann).hom.toAlgHom
      ((splitSection k T N j).hom.toAlgHom (commQuotientMap _ |>.hom.toAlgHom x)) = _
  rw [splitSection, desc_commQuotientMap]
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (commQuotientMap_eq_zero_iff.2
    (mem_shiftIdeal.2 ?_)))
  exact (fst_sub _ _).trans (sub_eq_zero.2 (fst_inl N _))

/-- The sign of the degree does not change the algebra part. -/
theorem fst_twist (x : TrivSqZeroExt T N) :
    TrivSqZeroExt.fst (R := T) (M := N) (twist (squareZeroShift k T N j).obj x) = x.fst := by
  induction x using DirectSum.Decomposition.inductionOn (squareZeroShift k T N j).obj.deg with
  | zero => rw [map_zero]
  | add x y hx hy =>
    rw [map_add]
    exact (congrArg₂ (· + ·) hx hy)
  | @homogeneous m x =>
    rw [twist_apply x.2]
    by_cases hm : m = 0
    · subst hm
      simp
    · refine Eq.trans ?_ (x.2.1 hm).symm
      exact (congrArg (_ • ·) (x.2.1 hm)).trans (smul_zero _)

/-- The map from the cover of the square to the next extension, `a + e b ↦ a₀ + b`. -/
noncomputable def splitCoverMap :
    (splitSquareZero k T N j).cover ⟶ squareZeroShift k T N (j + 1) :=
  let S := splitSquareZero k T N j
  let L : S.cover.obj.carrier →ₗ[k] TrivSqZeroExt T N :=
    { toFun := fun c => inl (TrivSqZeroExt.fst ((S.coverVal c).fst : TrivSqZeroExt T N)) +
        inr (TrivSqZeroExt.snd ((S.coverVal c).snd : TrivSqZeroExt T N))
      map_add' := fun _ _ => TrivSqZeroExt.ext (by simp; rfl) (by simp; rfl)
      map_smul' := fun _ _ => TrivSqZeroExt.ext (by simp; rfl) (by simp; rfl) }
  ObjectProperty.homMk
    { toAlgHom := AlgHom.ofLinearMap L
        (TrivSqZeroExt.ext ((add_zero _).trans rfl) ((zero_add _).trans rfl))
        fun c c' => by
          let a : TrivSqZeroExt T N := (S.coverVal c).fst
          let b : TrivSqZeroExt T N := (S.coverVal c).snd
          let a' : TrivSqZeroExt T N := (S.coverVal c').fst
          let b' : TrivSqZeroExt T N := (S.coverVal c').snd
          have hb : b.fst = 0 := mem_shiftIdeal.1 (S.coverVal_snd_mem c)
          have hb' : b'.fst = 0 := mem_shiftIdeal.1 (S.coverVal_snd_mem c')
          let t : TrivSqZeroExt T N := twist (squareZeroShift k T N j).obj a
          have ht : t.fst = a.fst := fst_twist k T N j a
          show inl (TrivSqZeroExt.fst (a * a')) + inr (TrivSqZeroExt.snd
              (b * a' + t * b')) =
            (inl a.fst + inr b.snd) * (inl a'.fst + inr b'.snd)
          refine TrivSqZeroExt.ext ?_ ?_
          · simp
          · simp [hb, hb', ht, add_comm]
      map_mem := fun {i c} hc => ⟨fun h => by
          show TrivSqZeroExt.fst (inl _ + inr _ : TrivSqZeroExt T N) = 0
          rw [fst_add, fst_inl, fst_inr, add_zero]
          exact hc.1.1 h, fun h => by
          show TrivSqZeroExt.snd (inl _ + inr _ : TrivSqZeroExt T N) = 0
          rw [snd_add, snd_inl, snd_inr, zero_add]
          exact hc.2.2 (by omega)⟩
      map_d := fun c => by
        let b : TrivSqZeroExt T N := (S.coverVal c).snd
        show inl (TrivSqZeroExt.fst (0 + 1 * b)) +
          inr (TrivSqZeroExt.snd (-(0 : TrivSqZeroExt T N))) = (0 : TrivSqZeroExt T N)
        refine TrivSqZeroExt.ext ?_ ?_
        · simpa using mem_shiftIdeal.1 (S.coverVal_snd_mem c)
        · simp }

/-- The map from the base of the square to the next extension. -/
noncomputable def splitBaseMap :
    (splitSquareZero k T N j).base ⟶ squareZeroShift k T N (j + 1) :=
  desc (splitSquareZero k T N j).isDGIdeal_coverAnn (splitCoverMap k T N j) fun c hc => by
    obtain ⟨h₁, h₂⟩ := (splitSquareZero k T N j).mem_coverAnn.1 hc
    show inl _ + inr _ = (0 : TrivSqZeroExt T N)
    rw [mem_shiftIdeal.1 h₁, h₂, inl_zero, zero_add]
    exact inr_zero _

/-- The base of the square is the next extension. -/
theorem splitBaseMap_bijective : Function.Bijective (splitBaseMap k T N j).hom.toAlgHom := by
  let S := splitSquareZero k T N j
  refine ⟨(injective_iff_map_eq_zero (splitBaseMap k T N j).hom.toAlgHom).2 fun q hq => ?_,
    fun x => ?_⟩
  · obtain ⟨c, rfl⟩ := commQuotientMap_surjective (h := S.isDGIdeal_coverAnn) q
    replace hq : (splitCoverMap k T N j).hom.toAlgHom c = 0 := hq
    refine commQuotientMap_eq_zero_iff.2 (S.mem_coverAnn.2 ⟨mem_shiftIdeal.2 ?_, ?_⟩)
    · exact (add_zero _).symm.trans (congrArg TrivSqZeroExt.fst hq)
    · exact TrivSqZeroExt.ext (mem_shiftIdeal.1 (S.coverVal_snd_mem c))
        ((zero_add _).symm.trans (congrArg TrivSqZeroExt.snd hq))
  · refine ⟨S.toBase.hom.toAlgHom (S.coverMk (inl (TrivSqZeroExt.fst (x : TrivSqZeroExt T N)))
      (inr (TrivSqZeroExt.snd (x : TrivSqZeroExt T N))) (mem_shiftIdeal.2 (fst_inr _ _))), ?_⟩
    refine (desc_commQuotientMap _ _ _).trans ?_
    exact inl_fst_add_inr_snd_eq (x : TrivSqZeroExt T N)

variable {k}

/-- A commutative dg algebra with zero differential and elements in degrees `0` and `m ≠ 0` alone
is a split square-zero extension of its cycles of degree zero. -/
theorem exists_squareZeroShift_bijective {E : CommDGAlgCat.{u} k} {m : ℤ} (hm : m ≠ 0)
    (hdeg : ∀ i, i ≠ 0 → i ≠ m → E.obj.deg i = ⊥) (hd : ∀ x, E.obj.d x = 0) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra k T) (N : Type u) (_ : AddCommGroup N)
      (_ : Module k N) (_ : Module T N) (_ : Module Tᵐᵒᵖ N) (_ : IsCentralScalar T N)
      (_ : IsScalarTower k T N) (g : squareZeroShift k T N m ⟶ E),
      Function.Bijective g.hom.toAlgHom := by
  classical
  let T := CommDGAlgCat.zeroCycles E
  let _ : SMul T (E.obj.deg m) :=
    ⟨fun t x => ⟨t.1 * x.1, by simpa using SetLike.mul_mem_graded t.2.1 x.2⟩⟩
  let _ : Module T (E.obj.deg m) :=
    { one_smul := fun x => Subtype.ext (one_mul _)
      mul_smul := fun s t x => Subtype.ext (mul_assoc _ _ _)
      smul_zero := fun t => Subtype.ext (mul_zero _)
      smul_add := fun t x y => Subtype.ext (mul_add _ _ _)
      add_smul := fun s t x => Subtype.ext (add_mul _ _ _)
      zero_smul := fun x => Subtype.ext (zero_mul _) }
  let _ : Module Tᵐᵒᵖ (E.obj.deg m) :=
    Module.compHom _ ((RingHom.id T).fromOpposite fun x y => mul_comm x y)
  have : IsCentralScalar T (E.obj.deg m) := ⟨fun _ _ => rfl⟩
  have : IsScalarTower k T (E.obj.deg m) :=
    ⟨fun c t x => Subtype.ext (smul_mul_assoc c t.1 x.1)⟩
  let φ : TrivSqZeroExt T (E.obj.deg m) →ₐ[k] E.obj.carrier :=
    TrivSqZeroExt.lift (CommDGAlgCat.zeroCycles E).val (E.obj.deg m).subtype
      (fun x y => (Submodule.mem_bot k).1 (hdeg (m + m) (by omega) (by omega) ▸
        SetLike.mul_mem_graded x.2 y.2))
      (fun _ _ => rfl) (fun t x => (mul_comm_of_mem_zero t.2.1 x.2).symm)
  have hφ : ∀ z, φ z = (TrivSqZeroExt.fst z).1 + (TrivSqZeroExt.snd z).1 := fun z => rfl
  have hmem : ∀ z {i : ℤ}, z ∈ shiftDeg k T (E.obj.deg m) m i → φ z ∈ E.obj.deg i := by
    intro z i hz
    rw [hφ]
    refine add_mem ?_ ?_
    · by_cases hi : i = 0
      · subst hi
        exact (TrivSqZeroExt.fst z).2.1
      · rw [hz.1 hi]
        exact zero_mem _
    · by_cases hi : i = m
      · subst hi
        exact (TrivSqZeroExt.snd z).2
      · rw [hz.2 hi]
        exact zero_mem _
  refine ⟨T, inferInstance, inferInstance, E.obj.deg m, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ObjectProperty.homMk
      { toAlgHom := φ
        map_mem := fun hz => hmem _ hz
        map_d := fun z => (map_zero φ).trans (hd _).symm }, ?_, fun y => ?_⟩
  · refine (injective_iff_map_eq_zero φ).2 fun z hz => ?_
    rw [hφ] at hz
    have h₀ := congrArg (fun a => (decompose E.obj.deg a 0 : E.obj.carrier)) hz
    simp only [decompose_add, DirectSum.add_apply, Submodule.coe_add, decompose_zero,
      DirectSum.zero_apply, ZeroMemClass.coe_zero,
      decompose_of_mem_same _ (TrivSqZeroExt.fst z).2.1,
      decompose_of_mem_ne _ (TrivSqZeroExt.snd z).2 hm, add_zero] at h₀
    rw [h₀, zero_add] at hz
    exact TrivSqZeroExt.ext (Subtype.ext h₀) (Subtype.ext hz)
  · change ∃ z, φ z = y
    rw [← AlgHom.mem_range]
    rw [← sum_support_decompose E.obj.deg y]
    refine sum_mem fun i _ => ?_
    have hy := (decompose E.obj.deg y i).2
    by_cases h₀ : i = 0
    · subst h₀
      exact ⟨inl ⟨_, hy, hd _⟩, (hφ _).trans (by simp)⟩
    by_cases h₁ : i = m
    · subst h₁
      exact ⟨inr ⟨_, hy⟩, (hφ _).trans (by simp)⟩
    · rw [(Submodule.eq_bot_iff _).1 (hdeg i h₀ h₁) _ hy]
      exact zero_mem _

/-- The base of a square of a Postnikov tower is a split square-zero extension. -/
theorem exists_squareZeroShift_bijective_base {A : CommDGAlgCat.{u} k}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra k T) (N : Type u) (_ : AddCommGroup N)
      (_ : Module k N) (_ : Module T N) (_ : Module Tᵐᵒᵖ N) (_ : IsCentralScalar T N)
      (_ : IsScalarTower k T N)
      (g : squareZeroShift k T N ((n : ℤ) + 2) ⟶ (postnikovSquareZero hA n).base),
      Function.Bijective g.hom.toAlgHom := by
  classical
  let S := postnikovSquareZero hA n
  have hdeg : ∀ i, i ≠ 0 → i ≠ (n : ℤ) + 2 → S.base.obj.deg i = ⊥ := fun i h₀ h₂ => by
    refine (Submodule.eq_bot_iff _).2 fun q hq => ?_
    obtain ⟨c, hc, rfl⟩ := exists_commQuotientMap_eq (h := S.isDGIdeal_coverAnn) hq
    refine commQuotientMap_eq_zero_iff.2 (S.mem_coverAnn.2 ⟨mem_ann_of_ne_zero hA h₀ hc.1, ?_⟩)
    have h' : (S.coverVal c).snd ∈ homogeneousIdeal (topCycles hA n) (mul_mem_topCycles hA n)
        (mul_mem_topCycles' hA n) := S.coverVal_snd_mem c
    have h : (S.coverVal c).snd ∈ topCycles hA n (i - 1) :=
      mem_of_mem_homogeneousIdeal (topCycles_le hA n) hc.2 h'
    obtain h | ⟨h, -⟩ := mem_topCycles hA h
    · exact h
    · omega
  refine exists_squareZeroShift_bijective (by omega) hdeg fun x => ?_
  rw [← sum_support_decompose S.base.obj.deg x, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hx := S.base.obj.d_mem (decompose S.base.obj.deg x i).2
  by_cases h : i = 0 ∨ i = (n : ℤ) + 2
  · refine (Submodule.eq_bot_iff _).1 ?_ _ hx
    rcases h with rfl | rfl <;> exact hdeg _ (by omega) (by omega)
  · rw [(Submodule.eq_bot_iff _).1 (hdeg i (by omega) (by omega)) _
      (decompose S.base.obj.deg x i).2, map_zero]

end DerivedGeometry
