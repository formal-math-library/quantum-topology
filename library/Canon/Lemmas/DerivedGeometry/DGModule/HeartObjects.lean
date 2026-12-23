import Canon.DerivedGeometry.DG.Algebra
import Canon.DerivedGeometry.DG.HomologyModule
import Canon.Lemmas.DerivedGeometry.AnimatedDG.OrderedMonomial
import Canon.Lemmas.DerivedGeometry.DGModule.Resolution

/-!
# Semifree modules with prescribed homology in degree zero

Over a commutative dg algebra `R` without elements of negative degree, a module over `H₀(R)` is a
dg module concentrated in degree zero, through the projection `R → H₀(R)`; a semifree resolution
of it is a semifree module with homology in degree zero alone and that module as `H₀`.

## Main results

* `DerivedGeometry.DGModule.ofZeroHomology`: a module over `H₀(R)`, in degree zero.
* `DerivedGeometry.exists_semifree_of_zeroHomologyModule`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (hA : ∀ m < 0, R.obj.deg m = ⊥)

/-- The part of degree zero, as a cycle. -/
noncomputable def zeroPart : R.obj.carrier →+ CommDGAlgCat.zeroCycles R where
  toFun a := ⟨(decompose R.obj.deg a 0).1, (decompose R.obj.deg a 0).2,
    (Submodule.mem_bot k).1 (hA (0 - 1) (by norm_num) ▸ R.obj.d_mem (decompose R.obj.deg a 0).2)⟩
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

/-- The part of degree zero of a product is the product of the parts of degree zero. -/
theorem zeroPart_mul (a b : R.obj.carrier) :
    zeroPart hA (a * b) = zeroPart hA a * zeroPart hA b := by
  induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | @homogeneous m a =>
    induction b using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | @homogeneous n b =>
      refine Subtype.ext ?_
      show (decompose R.obj.deg (a.1 * b.1) 0).1 =
        (decompose R.obj.deg a.1 0).1 * (decompose R.obj.deg b.1 0).1
      rcases eq_or_ne a.1 0 with ha | ha
      · simp [ha]
      rcases eq_or_ne b.1 0 with hb | hb
      · simp [hb]
      have hm : 0 ≤ m := le_of_not_gt fun h => ha ((Submodule.mem_bot k).1 (hA m h ▸ a.2))
      have hn : 0 ≤ n := le_of_not_gt fun h => hb ((Submodule.mem_bot k).1 (hA n h ▸ b.2))
      have hab := SetLike.GradedMul.mul_mem a.2 b.2
      by_cases h : m = 0 ∧ n = 0
      · obtain ⟨rfl, rfl⟩ := h
        rw [decompose_of_mem_same R.obj.deg (show a.1 * b.1 ∈ R.obj.deg 0 by simpa using hab),
          decompose_of_mem_same R.obj.deg a.2, decompose_of_mem_same R.obj.deg b.2]
      · rw [decompose_of_mem_ne R.obj.deg hab (by omega)]
        rcases not_and_or.1 h with h | h
        · rw [decompose_of_mem_ne R.obj.deg a.2 h, zero_mul]
        · rw [decompose_of_mem_ne R.obj.deg b.2 h, mul_zero]

/-- The projection of a connective algebra to its homology in degree zero. -/
noncomputable def toZeroHomology : R.obj.carrier →+* CommDGAlgCat.zeroHomology R where
  toFun a := Ideal.Quotient.mk _ (zeroPart hA a)
  map_one' := (congrArg (Ideal.Quotient.mk _) (Subtype.ext
    (decompose_of_mem_same R.obj.deg (SetLike.one_mem_graded R.obj.deg)) :
      zeroPart hA 1 = 1)).trans (map_one _)
  map_mul' a b := (congrArg _ (zeroPart_mul hA a b)).trans (map_mul _ _ _)
  map_zero' := (congrArg _ (map_zero (zeroPart hA))).trans (map_zero _)
  map_add' a b := (congrArg _ (map_add (zeroPart hA) a b)).trans (map_add _ _ _)

/-- The projection kills the elements of nonzero degree. -/
theorem toZeroHomology_of_ne {m : ℤ} (hm : m ≠ 0) {a : R.obj.carrier} (ha : a ∈ R.obj.deg m) :
    toZeroHomology hA a = 0 :=
  (congrArg (Ideal.Quotient.mk _) (Subtype.ext (decompose_of_mem_ne R.obj.deg ha hm) :
    zeroPart hA a = 0)).trans (map_zero _)

/-- On a cycle of degree zero the projection is its class. -/
theorem toZeroHomology_coe (a : CommDGAlgCat.zeroCycles R) :
    toZeroHomology hA a.1 = Ideal.Quotient.mk _ a :=
  congrArg (Ideal.Quotient.mk _) (Subtype.ext (decompose_of_mem_same R.obj.deg a.2.1))

/-- The projection kills the boundaries. -/
theorem toZeroHomology_d {m : ℤ} {a : R.obj.carrier} (ha : a ∈ R.obj.deg m) :
    toZeroHomology hA (R.obj.d a) = 0 := by
  rcases eq_or_ne m 1 with rfl | hm
  · have hda : R.obj.d a ∈ R.obj.deg 0 := by simpa using R.obj.d_mem ha
    refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨a, ha, ?_⟩
    exact (decompose_of_mem_same R.obj.deg hda).symm
  · exact toZeroHomology_of_ne hA (by omega) (R.obj.d_mem ha)

namespace DGModule

variable (V : Type u) [AddCommGroup V] [Module (CommDGAlgCat.zeroHomology R) V]

/-- The pieces of a module in degree zero. -/
def zeroDeg (n : ℤ) : AddSubgroup V := if n = 0 then ⊤ else ⊥

/-- Every element has degree zero. -/
theorem mem_zeroDeg_zero (v : V) : v ∈ zeroDeg V 0 := by
  rw [zeroDeg, if_pos rfl]
  trivial

/-- A nonzero degree only has zero. -/
theorem eq_zero_of_mem_zeroDeg {n : ℤ} (hn : n ≠ 0) {v : V} (hv : v ∈ zeroDeg V n) : v = 0 := by
  rwa [zeroDeg, if_neg hn, AddSubgroup.mem_bot] at hv

/-- A module in degree zero is the direct sum of its pieces. -/
theorem isInternal_zeroDeg : DirectSum.IsInternal (zeroDeg V) := by
  classical
  refine ⟨fun x y h => ?_, fun v => ⟨DirectSum.of (fun n => zeroDeg V n) 0
    ⟨v, by simp [zeroDeg]⟩, DirectSum.coeAddMonoidHom_of _ _ _⟩⟩
  have hx : ∀ z : ⨁ n, zeroDeg V n, DirectSum.coeAddMonoidHom (zeroDeg V) z = (z 0).1 := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | of n a =>
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have ha : a.1 = 0 := by simpa [zeroDeg, hn] using a.2
        rw [DirectSum.coeAddMonoidHom_of, DirectSum.of_eq_of_ne _ _ _ hn.symm, ha]
        rfl
  refine DFinsupp.ext fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · exact Subtype.ext (by rw [← hx x, ← hx y, h])
  · exact Subtype.ext (((by simpa [zeroDeg, hn] using (x n).2 : (x n).1 = 0)).trans
      (by simpa [zeroDeg, hn] using (y n).2 : (y n).1 = 0).symm)

/-- A module over `H₀(R)` as a dg module over the connective algebra `R`, in degree zero. -/
noncomputable def ofZeroHomology : DGModule R.obj where
  carrier := V
  module := Module.compHom V (toZeroHomology hA)
  deg := zeroDeg V
  isInternal := isInternal_zeroDeg V
  smul_mem {m n a x} ha hx := by
    let _ := Module.compHom V (toZeroHomology hA)
    rcases eq_or_ne n 0 with rfl | hn
    · rcases eq_or_ne m 0 with rfl | hm
      · simp [zeroDeg]
      · have e : toZeroHomology hA a • x = 0 :=
          (congrArg (· • x) (toZeroHomology_of_ne hA hm ha)).trans
            (zero_smul (CommDGAlgCat.zeroHomology R) x)
        show toZeroHomology hA a • x ∈ _
        rw [e]
        exact zero_mem _
    · have : x = 0 := by simpa [zeroDeg, hn] using hx
      rw [this, smul_zero]
      exact zero_mem _
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_smul {m a} x ha := by
    let _ := Module.compHom V (toZeroHomology hA)
    have e : toZeroHomology hA (R.obj.d a) • x = 0 :=
      (congrArg (· • x) (toZeroHomology_d hA ha)).trans
        (zero_smul (CommDGAlgCat.zeroHomology R) x)
    show (0 : V) = toZeroHomology hA (R.obj.d a) • x + (m.negOnePow : ℤ) • (a • (0 : V))
    rw [e, smul_zero, smul_zero, add_zero]

/-- In the module in degree zero a scalar acts through the projection. -/
theorem ofZeroHomology_smul (a : R.obj.carrier) (v : V) :
    (a • (show (ofZeroHomology hA V).carrier from v) : (ofZeroHomology hA V).carrier) =
      (toZeroHomology hA a • v : V) :=
  rfl

end DGModule

open DGModule

include hA in
/-- **Every module over `H₀(R)` is the `H₀` of a semifree module with homology in degree zero
alone.** -/
theorem exists_semifree_of_zeroHomologyModule (V : Type u) [AddCommGroup V]
    [Module (CommDGAlgCat.zeroHomology R) V] :
    ∃ M : SemifreeModule R.obj, (∀ i ≠ 0, M.toDGModule.HomologyVanishes i) ∧
      Nonempty (M.toDGModule.homology 0 ≃ₗ[CommDGAlgCat.zeroHomology R] V) := by
  obtain ⟨M, f, hsurj, hker⟩ := exists_semifree_resolution (ofZeroHomology hA V)
  have hzero : ∀ {i : ℤ}, i ≠ 0 → ∀ {x}, x ∈ M.toDGModule.deg i → f.toLinearMap x = 0 :=
    fun {i} hi {x} hx => by
      have h := f.map_mem hx
      exact eq_zero_of_mem_zeroDeg V hi h
  have hd : ∀ x, f.toLinearMap (M.toDGModule.d x) = 0 := fun x => f.map_d x
  refine ⟨M, fun i hi x hx => ?_, ?_⟩
  · obtain ⟨w, hw, -, hdw⟩ := hker i x hx.1 (hzero hi hx.1) hx.2
    exact ⟨w, hw, hdw⟩
  let ev : M.toDGModule.homology 0 →+ V := QuotientAddGroup.lift _
    (f.toLinearMap.toAddMonoidHom.comp (M.toDGModule.cycles 0).subtype) fun x hx => by
      obtain ⟨y, -, e⟩ := AddSubgroup.mem_map.1 hx
      show f.toLinearMap x.1 = 0
      rw [← show M.toDGModule.d y = x.1 from e, hd]
  refine ⟨LinearEquiv.ofBijective ({ ev with map_smul' := fun r c => ?_ } :
    M.toDGModule.homology 0 →ₗ[CommDGAlgCat.zeroHomology R] V) ⟨?_, fun v => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine (map_smul f.toLinearMap a.1 x.1).trans ?_
    exact congrArg (fun r : CommDGAlgCat.zeroHomology R => r • (show V from f.toLinearMap x.1))
      (toZeroHomology_coe hA a)
  · refine (injective_iff_map_eq_zero ev).2 fun c hc => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨w, hw, -, hdw⟩ := hker 0 x.1 x.2.1 hc x.2.2
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_map.2 ⟨w, hw, hdw⟩)
  · obtain ⟨x, hx, e⟩ := hsurj 0 v (mem_zeroDeg_zero V v)
    obtain ⟨w, hw, hfw, hdw⟩ := hker (0 - 1) (M.toDGModule.d x) (M.toDGModule.d_mem hx) (hd x)
      (M.toDGModule.d_d x)
    have hxw : x - w ∈ M.toDGModule.deg 0 := sub_mem hx (by simpa using hw)
    refine ⟨QuotientAddGroup.mk ⟨x - w, hxw, ?_⟩, ?_⟩
    · show M.toDGModule.d (x - w) = 0
      rw [map_sub, hdw, sub_self]
    · show f.toLinearMap (x - w) = v
      rw [map_sub, hfw, sub_zero, e]

/-- A semifree algebra has no elements of negative degree, in the form used for the heart. -/
theorem IsSemifree.deg_eq_bot {S : CommDGAlgCat.{u} k} (h : IsSemifree S) :
    ∀ m < 0, S.obj.deg m = ⊥ :=
  fun m hm => by
    obtain ⟨ι, _, x, deg, hx, -, b, hb⟩ := h
    have htop : (⊤ : Submodule k S.obj.carrier) ≤ ⨆ (j : ℤ) (_ : j ≠ m), S.obj.deg j := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      rw [hb]
      exact Submodule.mem_iSup_of_mem _
        (Submodule.mem_iSup_of_mem (by omega) (orderedMonomial_mem_deg hx e.1))
    have hd := (DirectSum.Decomposition.isInternal S.obj.deg).submodule_iSupIndep m
    exact eq_bot_iff.2 fun y hy => by
      simpa using Submodule.disjoint_def.1 hd y hy (htop trivial)

end DerivedGeometry
