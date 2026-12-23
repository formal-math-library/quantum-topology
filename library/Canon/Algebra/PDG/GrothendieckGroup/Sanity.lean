/-
Tests for the Grothendieck group of a p-DG algebra.
-/
import Canon.Algebra.PDG.GrothendieckGroup
import Canon.Algebra.PDG.Cone.Sanity
import Canon.Lemmas.PDG.Derived.Compact
import Canon.Lemmas.PDG.Derived.Fractions
import Canon.Lemmas.PDG.Derived.GroundFieldOp
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Derived.TruncRelation
import Canon.Lemmas.PDG.Derived.K0
import Canon.Lemmas.PDG.Derived.Sums
import Canon.Lemmas.PDG.FieldTwo
import Canon.Lemmas.PDG.Morita.GroundAlg
import Canon.Lemmas.PDG.PComplex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tests for the Grothendieck group

For the field with two elements, `p = 2` and `δ = 1`, the derived category is the homotopy
category of complexes.  Finite complexes are compact, an infinite sum of copies of the field is
not, a compact complex has finite-dimensional cohomology, and the parity of that dimension is a
homomorphism on `K₀` that does not kill the class of the field.  For every prime `p` the group of
the ground field is `O_p`, the shift by one being multiplication by `q`; over any p-DG algebra over
a field the suspension negates classes, split extensions and quasi-isomorphisms are respected and
the `p` shifts by multiples of `δ` add up to zero.
-/

noncomputable section

open CategoryTheory Limits

namespace PDG

namespace GrothendieckGroupSanity

universe u v w

open FieldTwo

/-- The scalars of `base` are the field. -/
theorem algebraMap_surjective : Function.Surjective (algebraMap (ZMod 2) base.carrier) :=
  fun c => ⟨c, rfl⟩

section Surjective

variable {k : Type} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}
  (hA : Function.Surjective (algebraMap k A.carrier))

/-- Over a quotient of the ground ring a linear map over it is linear over the algebra. -/
def overAlg {M N : Mod A} (f : M.carrier →ₗ[k] N.carrier) : M.carrier →ₗ[A.carrier] N.carrier where
  toFun := f
  map_add' := f.map_add
  map_smul' a m := by
    obtain ⟨c, rfl⟩ := hA a
    rw [RingHom.id_apply, algebraMap_smul, algebraMap_smul, map_smul]

include hA in
/-- Over a quotient of the ground ring a quasi-isomorphism is invertible up to homotopy. -/
theorem quasiIso_inverts :
    (quasiIso A).IsInvertedBy (𝟭 (HomotopyCategory A)) := by
  rintro X Y φ ⟨f, ⟨g, hg, hgd, h₁, h₂⟩, rfl⟩
  have conv : ∀ {M N : Mod A} {u : M.carrier → N.carrier},
      IsNullHomotopic k (M := M) (N := N) u →
        IsNullHomotopic A.carrier (M := M) (N := N) u := by
    rintro M N u ⟨h, hh, he⟩
    exact ⟨overAlg hA h, hh, he⟩
  refine ⟨(Quotient.functor (homotopic A)).map
    (⟨overAlg hA g, hg, hgd⟩ : Y.as ⟶ X.as), ?_, ?_⟩
  · exact CategoryTheory.Quotient.sound _ ((conv h₁).congr fun m => rfl)
  · exact CategoryTheory.Quotient.sound _ ((conv h₂).congr fun m => rfl)

end Surjective

/-! ## The derived category of the field -/

/-- The functor from the derived category of the field back to the homotopy category. -/
def back : DerivedCategory base ⥤ HomotopyCategory base :=
  Localization.Construction.lift _ (quasiIso_inverts algebraMap_surjective)

/-- The derived category of the field is the homotopy category. -/
def derivedEquiv : HomotopyCategory base ≌ DerivedCategory base :=
  CategoryTheory.Equivalence.mk (derivedQ base) back
    (eqToIso (Localization.Construction.fac _ (quasiIso_inverts algebraMap_surjective)).symm)
    (eqToIso (Localization.Construction.uniq (W := quasiIso base)
      (back ⋙ derivedQ base) (𝟭 _) ((congrArg (· ⋙ derivedQ base)
        (Localization.Construction.fac _ (quasiIso_inverts algebraMap_surjective))).trans
          ((Functor.id_comp _).trans (Functor.comp_id _).symm))))

instance : HasCoproducts.{0} (DerivedCategory base) := fun _ =>
  Adjunction.hasColimitsOfShape_of_equivalence derivedEquiv.inverse

/-- Compactness in the homotopy category of the field passes to the derived category. -/
theorem isCompact_toDerived (M : Mod base)
    (h : IsCompact.{0} ((toHomotopy base).obj M)) : IsCompact.{0} (toDerived M) :=
  h.map derivedEquiv

/-- Compactness in the derived category of the field passes to the homotopy category. -/
theorem isCompact_back {X : DerivedCategory base} (h : IsCompact.{0} X) :
    IsCompact.{0} (back.obj X) :=
  h.map derivedEquiv.symm

/-! ## Finite and infinite complexes -/

open scoped Classical

variable {ι : Type} (Y : ι → Mod base)

/-- The projection of a sum to a summand. -/
def sumProj (i : ι) : Mod.sum Y ⟶ Y i :=
  Mod.sumDesc fun j => if h : j = i then eqToHom (congrArg Y h) else 0

theorem sumι_sumProj (i j : ι) :
    Mod.sumι Y j ≫ sumProj Y i = if h : j = i then eqToHom (congrArg Y h) else 0 :=
  Mod.sumι_desc _ j

/-- The projection to a summand takes a vector to its component. -/
theorem sumProj_apply (i : ι) (x : (Mod.sum Y).carrier) :
    (sumProj Y i).toLinearMap x = (x : Π₀ j, (Y j).carrier) i := by
  induction x using DirectSum.induction_on with
  | zero => exact (map_zero _).trans rfl
  | add a b ha hb => rw [map_add, ha, hb]; rfl
  | of j y =>
    refine ((congrArg (sumProj Y i).toLinearMap (DirectSum.lof_eq_of base.carrier ι (fun j => (Y j).carrier) j y).symm).trans
      ?_)
    refine (congrArg (fun g : Y j ⟶ Y i => g.toLinearMap y) (sumι_sumProj Y i j)).trans ?_
    rcases eq_or_ne j i with rfl | h
    · rw [DirectSum.of_eq_same, dif_pos rfl]; rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ h.symm, dif_neg h]; rfl

/-- A morphism from a compact object to a sum is null-homotopic on all but finitely many
summands. -/
theorem exists_finset_proj {M : Mod base}
    (hM : IsCompact.{0} ((toHomotopy base).obj M)) (f : M ⟶ Mod.sum Y) :
    ∃ s : Finset ι, ∀ i ∉ s, (toHomotopy base).map (f ≫ sumProj Y i) = 0 := by
  obtain ⟨s, c', hc', g, hg⟩ :=
    hM ι _ (sumCofan Y) (isColimitSumCofan Y) ((toHomotopy base).map f)
  refine ⟨s, fun i hi => ?_⟩
  refine ((toHomotopy base).map_comp _ _).trans ((congrArg (· ≫ _) hg.symm).trans
    ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (g ≫ ·) (Cofan.IsColimit.hom_ext hc' _ 0 fun j => ?_)).trans comp_zero
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Cofan.IsColimit.fac hc' _ j)).trans ?_)).trans comp_zero.symm
  refine ((toHomotopy base).map_comp (Mod.sumι Y j) _).symm.trans ?_
  rw [sumι_sumProj, dif_neg (fun h : (j : ι) = i => hi (h ▸ j.2)), Functor.map_zero]

/-- Membership in the pieces of a shifted point. -/
theorem mem_shiftPoint {t e : ℤ} {x : (ZMod 2)} :
    x ∈ (point.shift t).grading e ↔ (e - t ≠ 0 → x = 0) :=
  mem_degreeZero

/-- A map into a point that sends a cycle to `1` is not null-homotopic. -/
theorem map_ne_zero_of_cycle {M : Mod base} {t : ℤ} (f : M ⟶ point.shift t) {x : M.carrier}
    (hx : M.d x = 0) (hfx : f.toLinearMap x = (1 : (ZMod 2))) : (toHomotopy base).map f ≠ 0 := by
  intro hf
  rw [← (toHomotopy base).map_zero M (point.shift t)] at hf
  obtain ⟨h, -, he⟩ := (functor_map_eq_iff _ _).1 hf
  have e : f.toLinearMap x - (0 : M ⟶ point.shift t).toLinearMap x = (0 : (ZMod 2)) :=
    (he x).trans (Finset.sum_eq_zero fun i hi => ?_)
  · exact one_ne_zero (α := (ZMod 2)) (hfx.symm.trans ((sub_zero _).symm.trans e))
  · rcases eq_or_ne i 0 with rfl | h0
    · simp [hx]
    · have : i = 1 := by simp at hi; omega
      subst this
      rfl

/-- A point in any degree is compact in the homotopy category. -/
theorem isCompact_homotopy_point (t : ℤ) :
    IsCompact.{0} ((toHomotopy base).obj (point.shift t)) := by
  classical
  intro ι Z c hc f
  let Y : ι → Mod base := fun i => (Z i).as
  let e := hc.coconePointUniqueUpToIso (isColimitSumCofan Y)
  obtain ⟨φ, hφ⟩ := (toHomotopy base).map_surjective (f ≫ e.hom)
  let x : Π₀ i, (Y i).carrier := φ.toLinearMap (1 : (ZMod 2))
  let s := x.support
  refine ⟨s, sumCofan fun i : s => Y i, isColimitSumCofan fun i : s => Y i,
    (toHomotopy base).map (∑ i : s, φ ≫ sumProj Y i ≫ Mod.sumι (fun i : s => Y i) i), ?_⟩
  refine (cancel_mono e.hom).1 (Eq.trans ?_ hφ)
  have he : ∀ i, c.inj i ≫ e.hom = (toHomotopy base).map (Mod.sumι Y i) := fun i =>
    hc.comp_coconePointUniqueUpToIso_hom _ (Discrete.mk i)
  have hdesc : Cofan.IsColimit.desc (isColimitSumCofan fun i : s => Y i)
      (fun i => c.inj i) ≫ e.hom =
        (toHomotopy base).map (Mod.sumDesc fun i : s => Mod.sumι Y i) :=
    Cofan.IsColimit.hom_ext (isColimitSumCofan fun i : s => Y i) _ _ fun i => by
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom)
        (Cofan.IsColimit.fac (isColimitSumCofan fun i : s => Y i) _ i)).trans ((he i).trans
          ((congrArg (toHomotopy base).map
            (Mod.sumι_desc (fun i : s => Mod.sumι Y i) i)).symm.trans
            ((toHomotopy base).map_comp _ _))))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hdesc).trans
    (((toHomotopy base).map_comp _ _).symm.trans (congrArg _ ?_)))
  have hsum : ∀ (T : Finset ι) (g : ι → (point.shift t ⟶ Mod.sum Y)) (m : (ZMod 2)),
      (∑ i ∈ T, g i).toLinearMap m = ∑ i ∈ T, (g i).toLinearMap m := fun T g m => by
    induction T using Finset.induction with
    | empty => rfl
    | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [Preadditive.sum_comp]
  have hterm : ∀ i : s, (φ ≫ sumProj Y i ≫ Mod.sumι (fun i : s => Y i) i) ≫
      (Mod.sumDesc fun i : s => Mod.sumι Y i) = φ ≫ sumProj Y i ≫ Mod.sumι Y i := fun i => by
    rw [Category.assoc, Category.assoc, Mod.sumι_desc]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_coe_sort s
    fun i => φ ≫ sumProj Y i ≫ Mod.sumι Y i]
  refine Mod.hom_ext fun (m : (ZMod 2)) => ?_
  have hm : ∀ m : (ZMod 2), m = 0 ∨ m = 1 := by decide
  rcases hm m with rfl | rfl
  · exact (map_zero _).trans (map_zero _).symm
  · rw [hsum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (DirectSum.sum_support_of x)
    exact (congrArg ((Mod.sumι Y i).toLinearMap) (sumProj_apply Y i x)).trans
      (DirectSum.lof_eq_of base.carrier ι (fun j => (Y j).carrier) i (x i))

/-- Example. A point in any degree is compact in the derived category. -/
theorem isCompact_point (t : ℤ) : IsCompact.{0} (toDerived (point.shift t)) :=
  isCompact_toDerived _ (isCompact_homotopy_point t)

/-- Non-example. A sum of countably many points is not compact. -/
theorem not_isCompact_sum :
    ¬ IsCompact.{0} (toDerived (Mod.sum fun _ : ℕ => point.shift 0)) := fun h => by
  classical
  obtain ⟨s, hs⟩ := exists_finset_proj (fun _ : ℕ => point.shift 0) (isCompact_back h) (𝟙 _)
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset s
  refine map_ne_zero_of_cycle
    (x := (Mod.sumι (fun _ : ℕ => point.shift 0) i).toLinearMap (1 : (ZMod 2))) _ ?_ ?_ (hs i hi)
  · exact ((Mod.sumι (fun _ : ℕ => point.shift 0) i).map_d (1 : (ZMod 2))).symm.trans (map_zero _)
  · refine (congrArg (fun g : point.shift 0 ⟶ point.shift 0 => g.toLinearMap (1 : (ZMod 2)))
      (sumι_sumProj (fun _ : ℕ => point.shift 0) i i)).trans ?_
    simp
    rfl

/-! ## Cohomology -/

/-- The cohomology of a complex over the field. -/
abbrev H (M : Mod base) :=
  LinearMap.ker M.d ⧸ (LinearMap.range M.d).submoduleOf (LinearMap.ker M.d)

/-- The map on cohomology of a morphism. -/
def hMap {M N : Mod base} (f : M ⟶ N) : H M →ₗ[(ZMod 2)] H N :=
  Submodule.mapQ _ _ ((Mod.Hom.base f).restrict fun x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [Mod.Hom.base_apply, ← f.map_d, hx, map_zero]) fun x hx => by
    obtain ⟨z, hz⟩ := hx
    exact ⟨f.toLinearMap z, (f.map_d z).symm.trans (congrArg _ hz)⟩

/-- The class of a cycle. -/
def cls {M : Mod base} (x : M.carrier) (hx : M.d x = 0) : H M :=
  Submodule.Quotient.mk ⟨x, hx⟩

theorem cls_eq_cls_iff {M : Mod base} {x y : M.carrier} (hx : M.d x = 0) (hy : M.d y = 0) :
    cls x hx = cls y hy ↔ ∃ z, M.d z = x - y :=
  Submodule.Quotient.eq _

theorem exists_cls {M : Mod base} (c : H M) : ∃ x hx, cls (M := M) x hx = c := by
  induction c using Submodule.Quotient.induction_on with
  | _ x => exact ⟨x.1, x.2, rfl⟩

theorem hMap_cls {M N : Mod base} (f : M ⟶ N) (x : M.carrier) (hx : M.d x = 0) :
    hMap f (cls x hx) = cls (f.toLinearMap x) (by rw [← f.map_d, hx, map_zero]) :=
  rfl

/-- Homotopic morphisms agree on cohomology. -/
theorem hMap_eq {M N : Mod base} {f g : M ⟶ N}
    (h : (toHomotopy base).map f = (toHomotopy base).map g) : hMap f = hMap g := by
  obtain ⟨h', -, he⟩ := (functor_map_eq_iff _ _).1 h
  refine LinearMap.ext fun c => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls c
  rw [hMap_cls, hMap_cls, cls_eq_cls_iff]
  refine ⟨h' x, Eq.symm ((he x).trans ?_)⟩
  simp [Finset.sum_range_succ, hx]

/-- Isomorphic objects of the homotopy category have isomorphic cohomology. -/
def hEquiv {X Y : HomotopyCategory base} (e : X ≅ Y) : H X.as ≃ₗ[(ZMod 2)] H Y.as :=
  have key : ∀ {U V : HomotopyCategory base} (e : U ≅ V) (c : H U.as),
      hMap ((toHomotopy base).map_surjective (X := V.as) (Y := U.as) e.inv).choose
        (hMap ((toHomotopy base).map_surjective (X := U.as) (Y := V.as) e.hom).choose c) = c :=
    fun {U V} e c => by
      obtain ⟨x, hx, rfl⟩ := exists_cls c
      have h : (toHomotopy base).map
          (((toHomotopy base).map_surjective (X := U.as) (Y := V.as) e.hom).choose ≫
            ((toHomotopy base).map_surjective (X := V.as) (Y := U.as) e.inv).choose) =
          (toHomotopy base).map (𝟙 U.as) := by
        rw [Functor.map_comp, Exists.choose_spec ((toHomotopy base).map_surjective
          (X := U.as) (Y := V.as) e.hom), Exists.choose_spec ((toHomotopy base).map_surjective
          (X := V.as) (Y := U.as) e.inv)]
        exact e.hom_inv_id.trans ((toHomotopy base).map_id U.as).symm
      exact LinearMap.congr_fun (hMap_eq h) (cls x hx)
  LinearEquiv.ofLinearMap (hMap ((toHomotopy base).map_surjective (X := X.as) (Y := Y.as) e.hom).choose)
    (hMap ((toHomotopy base).map_surjective (X := Y.as) (Y := X.as) e.inv).choose)
    (LinearMap.ext fun c => key e.symm c) (LinearMap.ext fun c => key e c)

/-- Isomorphic objects of the derived category have isomorphic cohomology. -/
def derivedHEquiv {M N : Mod base} (e : toDerived M ≅ toDerived N) : H M ≃ₗ[(ZMod 2)] H N :=
  hEquiv (back.mapIso e)

/-- A compact complex has finite-dimensional cohomology. -/
theorem finite_H {M : Mod base} (hM : IsCompact.{0} ((toHomotopy base).obj M)) :
    _root_.Module.Finite (ZMod 2) (H M) := by
  classical
  let _ := M.isInternal.chooseDecomposition
  obtain ⟨T, a, deg, v, b, hv, hb⟩ :=
    PComplex.exists_string_basis M.grading M.map_mem M.pow_eq_zero
  let S := {t : T // a t = 0}
  let Y : S → Mod base := fun t => point.shift (deg t)
  have hd1 : ∀ x, M.d (b x) = (M.d ^ ((x.2 : ℕ) + 1)) (v x.1) := fun x => by
    rw [hb, pow_succ', Module.End.mul_apply]
  have hgrade : ∀ x, b x ∈ M.grading (deg x.1 + ((x.2 : ℕ) : ℤ) * 1) := fun x => by
    rw [hb]
    exact PComplex.pow_mem (δ := 1) (𝒜 := M.grading) M.map_mem _ (hv x.1).1
  let F : M.carrier →ₗ[(ZMod 2)] (Mod.sum Y).carrier :=
    b.constr (ZMod 2) fun x => if h : a x.1 = 0 then
      (Mod.sumι Y ⟨x.1, h⟩).toLinearMap (1 : (ZMod 2)) else 0
  have hF : ∀ x, F (b x) = if h : a x.1 = 0 then
      (Mod.sumι Y ⟨x.1, h⟩).toLinearMap (1 : (ZMod 2)) else 0 := fun x =>
    b.constr_basis (ZMod 2) _ x
  have hFd : ∀ m, F (M.d m) = 0 := by
    refine LinearMap.congr_fun (b.ext (f₁ := F.comp M.d) (f₂ := 0) fun x => ?_)
    obtain ⟨t, j⟩ := x
    rw [LinearMap.comp_apply, LinearMap.zero_apply, hd1]
    by_cases hj : (j : ℕ) + 1 ≤ a t
    · rw [← hb ⟨t, ⟨(j : ℕ) + 1, by omega⟩⟩, hF, dif_neg (show ¬ a t = 0 by omega)]
    · rw [show (j : ℕ) + 1 = a t + 1 by omega, (hv t).2.2, map_zero]
  have hFmem : ∀ i, ∀ m ∈ M.grading i, F m ∈ (Mod.sum Y).grading i := fun i m hm => by
    rw [PComplex.piece_eq_span b _ hgrade i] at hm
    refine (Submodule.span_le.2 ?_ hm : m ∈ ((Mod.sum Y).grading i).comap F)
    rintro _ ⟨⟨t, j⟩, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hF]
    split_ifs with h
    · have h' : a t = 0 := h
      refine (Mod.sumι Y _).map_mem i (1 : (ZMod 2)) (mem_shiftPoint.2 fun hne => absurd ?_ hne)
      show i + -deg t = 0
      have := j.2
      simp only [Set.mem_ofPred_eq] at hx
      omega
    · exact zero_mem _
  have hsumD : ∀ y : (Mod.sum Y).carrier, (Mod.sum Y).d y = 0 := fun y => by
    refine DFinsupp.ext fun t => ?_
    simp [Mod.sumD]
    rfl
  let f : M ⟶ Mod.sum Y :=
    ⟨overAlg algebraMap_surjective F, hFmem, fun m => (hFd m).trans (hsumD _).symm⟩
  obtain ⟨s, hs⟩ := exists_finset_proj Y hM f
  have hall : ∀ t : S, t ∈ s := fun t => by
    by_contra ht
    have ha := t.2
    refine map_ne_zero_of_cycle (x := b ⟨t.1, 0⟩) _ ?_ ?_ (hs t ht)
    · rw [hd1]
      have := (hv t.1).2.2
      rwa [ha] at this
    · show (sumProj Y t).toLinearMap (F (b ⟨t.1, 0⟩)) = (1 : (ZMod 2))
      rw [hF, dif_pos ha]
      refine (congrArg (fun g : Y t ⟶ Y t => g.toLinearMap (1 : (ZMod 2)))
        (sumι_sumProj Y t t)).trans ?_
      simp
      rfl
  let P : M.carrier →ₗ[(ZMod 2)] M.carrier := b.constr (ZMod 2) fun x => if a x.1 = 0 then b x else 0
  let G : M.carrier →ₗ[(ZMod 2)] M.carrier := b.constr (ZMod 2) fun x =>
    if (x.2 : ℕ) = 1 then b ⟨x.1, 0⟩ else 0
  have hid : ∀ m, m = P m + M.d (G m) + G (M.d m) := by
    refine LinearMap.congr_fun (b.ext (f₁ := LinearMap.id)
      (f₂ := P + M.d.comp G + G.comp M.d) fun x => ?_)
    obtain ⟨t, j⟩ := x
    have hlt := (hv t).2.1
    have hjlt := j.2
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, P, G,
      b.constr_basis]
    rcases Nat.eq_zero_or_pos (a t) with h0 | h0
    · have hz : (M.d ^ ((j : ℕ) + 1)) (v t) = 0 := by
        rw [show (j : ℕ) + 1 = a t + 1 by omega]
        exact (hv t).2.2
      rw [hd1, hz, map_zero, if_pos h0, if_neg (by omega), map_zero, add_zero, add_zero]
    · rw [if_neg (by omega), zero_add]
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
      · rw [if_neg (by omega), map_zero, zero_add, hd1, hj,
          show (M.d ^ (0 + 1)) (v t) = b ⟨t, ⟨1, by omega⟩⟩ by rw [hb], b.constr_basis,
          if_pos rfl]
        exact congrArg b (congrArg (Sigma.mk t) (Fin.ext (by simpa using hj)))
      · rw [if_pos (by omega), hd1, hd1,
          show (j : ℕ) + 1 = a t + 1 by omega, (hv t).2.2, map_zero, add_zero, hb]
        exact congrArg (fun q => (M.d ^ q) (v t)) (by simp; omega)
  have hfin : Finite S := Finite.of_injective (fun t => (⟨t, hall t⟩ : s)) fun x y h => by
    simpa using h
  let w : S → H M := fun t => cls (b ⟨t.1, 0⟩) (by
    rw [hd1]
    have := (hv t.1).2.2
    rwa [t.2] at this)
  have hP : ∀ m, ∃ c : H M, c ∈ Submodule.span (ZMod 2) (Set.range w) ∧
      ∃ h : M.d (P m) = 0, cls (P m) h = c := fun m => by
    induction b.mem_span m using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨t, j⟩, rfl⟩ := hy
      by_cases h : a t = 0
      · have e : P (b ⟨t, j⟩) = b ⟨t, 0⟩ := by
          simp only [P, b.constr_basis, if_pos h]
          exact congrArg b (congrArg (Sigma.mk t) (Fin.ext (by have := j.2; simp; omega)))
        refine ⟨w ⟨t, h⟩, Submodule.subset_span ⟨_, rfl⟩, ?_⟩
        rw [e]
        exact ⟨_, rfl⟩
      · have e : P (b ⟨t, j⟩) = 0 := by simp [P, h]
        exact ⟨0, zero_mem _, by rw [e]; exact ⟨map_zero _, rfl⟩⟩
    | zero => exact ⟨0, zero_mem _, by rw [map_zero]; exact ⟨map_zero _, rfl⟩⟩
    | add y z _ _ hy hz =>
      obtain ⟨c, hc, h, rfl⟩ := hy
      obtain ⟨c', hc', h', rfl⟩ := hz
      refine ⟨_, add_mem hc hc', ?_⟩
      rw [map_add]
      exact ⟨by rw [map_add, h, h', add_zero], rfl⟩
    | smul r y _ hy =>
      obtain ⟨c, hc, h, rfl⟩ := hy
      refine ⟨_, Submodule.smul_mem _ r hc, ?_⟩
      rw [map_smul]
      exact ⟨by rw [map_smul, h, smul_zero], rfl⟩
  refine _root_.Module.Finite.of_fg_top ⟨(Set.finite_range w).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  intro c _
  obtain ⟨x, hx, rfl⟩ := exists_cls c
  obtain ⟨c, hc, h, rfl⟩ := hP x
  convert hc using 1
  refine (cls_eq_cls_iff _ _).2 ⟨G x, ?_⟩
  have := hid x
  rw [hx, map_zero, add_zero] at this
  exact eq_sub_of_add_eq' this.symm

/-! ## The parity of the dimension -/

variable {M N : Mod base} (u : M ⟶ N)

/-- The embedding into a cone. -/
def incl : N ⟶ Mod.cone u :=
  (ConeSanity.exists_incl u).choose

/-- The projection of the cone on the cohomology of `M`. -/
def connect : H (Mod.cone u) →ₗ[(ZMod 2)] H M :=
  Submodule.mapQ _ _
    (((LinearMap.proj (0 : Fin (2 - 1))).comp
      (LinearMap.snd (ZMod 2) N.carrier (Fin (2 - 1) → M.carrier))).restrict
        fun x hx => by
      have := congrFun (congrArg Prod.snd (show (Mod.coneDiag M N x + Mod.coneStep u x :
        N.carrier × (Fin (2 - 1) → M.carrier)) = 0 from hx)) 0
      simpa [Mod.coneDiag, Mod.coneStep] using this)
    fun x hx => by
      obtain ⟨z, hz⟩ := hx
      refine ⟨(z : N.carrier × (Fin (2 - 1) → M.carrier)).2 0, ?_⟩
      have := congrFun (congrArg Prod.snd (show (Mod.coneDiag M N z + Mod.coneStep u z :
        N.carrier × (Fin (2 - 1) → M.carrier)) = x.1 from hz)) 0
      simp [Mod.coneDiag, Mod.coneStep] at this
      exact this

/-- The differential of a cone vanishes on a pair when both components do. -/
theorem cone_d_eq_zero_iff (n : N.carrier) (m : M.carrier) :
    (Mod.cone u).d (n, fun _ => m) = 0 ↔ N.d n + u.toLinearMap m = 0 ∧ M.d m = 0 := by
  rw [ConeSanity.cone_d_two]
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrFun (congrArg Prod.snd h) 0⟩,
    fun h => Prod.ext h.1 (funext fun _ => h.2)⟩

theorem add_self_eq_zero {P : Mod base} (x : P.carrier) : x + x = 0 := by
  rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2), CharP.cast_eq_zero, zero_smul]

theorem range_connect : LinearMap.range (connect u) = LinearMap.ker (hMap u) := by
  refine le_antisymm ?_ fun c hc => ?_
  · rintro _ ⟨c, rfl⟩
    obtain ⟨⟨n, f⟩, hx, rfl⟩ := exists_cls c
    obtain ⟨m, rfl⟩ : ∃ m, f = fun _ => m :=
      ⟨f 0, funext fun i => congrArg f (Fin.ext (by omega))⟩
    obtain ⟨h₁, h₂⟩ := (cone_d_eq_zero_iff u n m).1 hx
    rw [LinearMap.mem_ker]
    show cls (u.toLinearMap m) _ = cls 0 (map_zero _)
    refine (cls_eq_cls_iff _ _).2 ⟨n, ?_⟩
    rw [sub_zero]
    exact add_right_cancel (h₁.trans (add_self_eq_zero (u.toLinearMap m)).symm)
  · obtain ⟨m, hm, rfl⟩ := exists_cls c
    rw [LinearMap.mem_ker, hMap_cls] at hc
    obtain ⟨n, hn⟩ := (cls_eq_cls_iff (y := 0) _ (map_zero _)).1 hc
    rw [sub_zero] at hn
    exact ⟨cls (n, fun _ => m) ((cone_d_eq_zero_iff u n m).2 ⟨by rw [hn, add_self_eq_zero], hm⟩),
      rfl⟩

theorem incl_apply (n : N.carrier) : (incl u).toLinearMap n = (n, 0) :=
  (ConeSanity.exists_incl u).choose_spec n

theorem ker_connect : LinearMap.ker (connect u) = LinearMap.range (hMap (incl u)) := by
  refine le_antisymm (fun c hc => ?_) ?_
  · obtain ⟨⟨n, f⟩, hx, rfl⟩ := exists_cls c
    obtain ⟨m, rfl⟩ : ∃ m, f = fun _ => m :=
      ⟨f 0, funext fun i => congrArg f (Fin.ext (by omega))⟩
    obtain ⟨h₁, h₂⟩ := (cone_d_eq_zero_iff u n m).1 hx
    rw [LinearMap.mem_ker] at hc
    change cls m h₂ = cls 0 (map_zero _) at hc
    obtain ⟨z, hz⟩ := (cls_eq_cls_iff _ _).1 hc
    rw [sub_zero] at hz
    have hn : N.d (n - u.toLinearMap z) = 0 := by
      rw [map_sub, ← u.map_d, hz, sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left h₁]
      exact add_self_eq_zero _
    refine ⟨cls _ hn, ?_⟩
    rw [hMap_cls]
    refine (cls_eq_cls_iff _ _).2 ⟨(0, fun _ => z), ?_⟩
    rw [ConeSanity.cone_d_two, incl_apply]
    refine Prod.ext ?_ (funext fun _ => ?_)
    · show N.d 0 + u.toLinearMap z = n - u.toLinearMap z - n
      rw [map_zero, zero_add, sub_sub_cancel_left]
      exact eq_neg_of_add_eq_zero_left (add_self_eq_zero _)
    · show M.d z = 0 - m
      rw [hz, zero_sub]
      exact eq_neg_of_add_eq_zero_left (add_self_eq_zero _)
  · rintro _ ⟨c, rfl⟩
    obtain ⟨n, hn, rfl⟩ := exists_cls c
    rw [LinearMap.mem_ker, hMap_cls]
    have key : ∀ (y : (Mod.cone u).carrier) (hy : (Mod.cone u).d y = 0),
        y = (n, 0) → connect u (cls y hy) = 0 := by
      rintro y hy rfl
      rfl
    exact key _ _ (incl_apply u n)

theorem ker_hMap_incl : LinearMap.ker (hMap (incl u)) = LinearMap.range (hMap u) := by
  refine le_antisymm (fun c hc => ?_) ?_
  · obtain ⟨n, hn, rfl⟩ := exists_cls c
    rw [LinearMap.mem_ker, hMap_cls] at hc
    obtain ⟨⟨n', f⟩, hz⟩ := (cls_eq_cls_iff (y := 0) _ (map_zero _)).1 hc
    obtain ⟨m, rfl⟩ : ∃ m, f = fun _ => m :=
      ⟨f 0, funext fun i => congrArg f (Fin.ext (by omega))⟩
    rw [sub_zero, incl_apply, ConeSanity.cone_d_two] at hz
    have h₁ : N.d n' + u.toLinearMap m = n := congrArg Prod.fst hz
    have h₂ : M.d m = 0 := congrFun (congrArg Prod.snd hz) 0
    refine ⟨cls m h₂, ?_⟩
    rw [hMap_cls]
    refine (cls_eq_cls_iff _ _).2 ⟨n', ?_⟩
    rw [← h₁, sub_add_cancel_right]
    exact eq_neg_of_add_eq_zero_left (add_self_eq_zero _)
  · rintro _ ⟨c, rfl⟩
    obtain ⟨m, hm, rfl⟩ := exists_cls c
    rw [LinearMap.mem_ker, hMap_cls, hMap_cls]
    refine (cls_eq_cls_iff (y := 0) _ (map_zero _)).2 ⟨(0, fun _ => m), ?_⟩
    rw [ConeSanity.cone_d_two, incl_apply]
    refine Eq.trans ?_ (sub_zero _).symm
    rw [hm, map_zero, zero_add]
    rfl

/-- The long exact sequence bounds the cohomology of a cone. -/
theorem parity_cone [_root_.Module.Finite (ZMod 2) (H M)] [_root_.Module.Finite (ZMod 2) (H N)] :
    _root_.Module.Finite (ZMod 2) (H (Mod.cone u)) ∧
      (_root_.Module.finrank (ZMod 2) (H (Mod.cone u)) : ZMod 2) =
        _root_.Module.finrank (ZMod 2) (H M) + _root_.Module.finrank (ZMod 2) (H N) := by
  have hker : _root_.Module.Finite (ZMod 2) (LinearMap.ker (connect u)) := by
    rw [ker_connect]
    infer_instance
  have hquot := _root_.Module.Finite.equiv (connect u).quotKerEquivRange.symm
  have hfin : _root_.Module.Finite (ZMod 2) (H (Mod.cone u)) :=
    _root_.Module.Finite.of_submodule_quotient (LinearMap.ker (connect u))
  refine ⟨hfin, ?_⟩
  have h₁ := (connect u).finrank_range_add_finrank_ker
  have h₂ := (hMap u).finrank_range_add_finrank_ker
  have h₃ := (hMap (incl u)).finrank_range_add_finrank_ker
  rw [range_connect, ker_connect] at h₁
  rw [ker_hMap_incl] at h₃
  rw [← h₁, ← h₂, ← h₃]
  push_cast
  have : ∀ a b c : ZMod 2, a + b = c + a + (b + c) := by decide
  exact this _ _ _

/-- The module of an object of the derived category. -/
abbrev repr (X : DerivedCategory base) : Mod base :=
  (back.obj X).as

/-- The cohomology of the objects of an exact triple of compact objects. -/
theorem parity_triple {X Y Z : DerivedCategory base} (hX : IsCompact.{0} X)
    (hY : IsCompact.{0} Y) (h : ∃ f' g' w', IsExactTriple (X := X) (Y := Y) (Z := Z) f' g' w') :
    (_root_.Module.finrank (ZMod 2) (H (repr Z)) : ZMod 2) =
      _root_.Module.finrank (ZMod 2) (H (repr X)) + _root_.Module.finrank (ZMod 2) (H (repr Y)) := by
  obtain ⟨M, N, f, ⟨eX⟩, ⟨eY⟩, ⟨eZ⟩⟩ := exists_iso_of_isExactTriple h
  let iX : H (repr X) ≃ₗ[(ZMod 2)] H M := hEquiv (back.mapIso eX)
  let iY : H (repr Y) ≃ₗ[(ZMod 2)] H N := hEquiv (back.mapIso eY)
  let iZ : H (repr Z) ≃ₗ[(ZMod 2)] H (Mod.cone f) := hEquiv (back.mapIso eZ)
  have := finite_H (M := repr X) (isCompact_back hX)
  have := finite_H (M := repr Y) (isCompact_back hY)
  have := _root_.Module.Finite.equiv iX
  have := _root_.Module.Finite.equiv iY
  rw [iZ.finrank_eq, iX.finrank_eq, iY.finrank_eq]
  exact (parity_cone f).2

/-- The cohomology of a point is a line. -/
def hPoint (t : ℤ) : H (point.shift t) ≃ₗ[(ZMod 2)] (ZMod 2) :=
  (Submodule.quotEquivOfEqBot _ (by
      rw [Submodule.eq_bot_iff]
      rintro x ⟨z, hz⟩
      exact Subtype.ext hz.symm)).trans
    { toFun := fun x => (x.1 : (ZMod 2))
      invFun := fun c => ⟨c, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The zero module has zero cohomology. -/
theorem finrank_H_zero : _root_.Module.finrank (ZMod 2) (H nil) = 0 := by
  have : Subsingleton (H nil) := Quotient.instSubsingletonQuotient _
  exact _root_.Module.finrank_zero_of_subsingleton

/-- Example. A morphism, with its cone, gives an exact triple. -/
theorem isExactTriple_cone (f : M ⟶ N) :
    ∃ f' g' w', IsExactTriple (X := toDerived M) (Y := toDerived N)
      (Z := toDerived (Mod.cone f)) f' g' w' :=
  exists_isExactTriple f (Iso.refl _) (Iso.refl _) (Iso.refl _)

/-- Example. The zero module is compact. -/
theorem isCompact_zero : IsCompact.{0} (toDerived nil) := by
  refine isCompact_toDerived _ fun ι Z c hc f => ?_
  refine ⟨∅, sumCofan fun i : (∅ : Finset ι) => (Z i).as, isColimitSumCofan _,
    0, zero_comp.trans ?_⟩
  obtain ⟨g, rfl⟩ := (toHomotopy base).map_surjective (X := nil) (Y := c.pt.as) f
  have : g = 0 := Mod.hom_ext fun m => by
    rw [show m = 0 from Subsingleton.elim _ _, map_zero, map_zero]
  rw [this, Functor.map_zero]
  rfl

/-- Non-example. No exact triangle has terms `0`, a point and `0`. -/
theorem not_isExactTriple_zero_point_zero :
    ¬ ∃ f' g' w', IsExactTriple (X := toDerived nil) (Y := toDerived (point.shift 0))
      (Z := toDerived nil) f' g' w' := fun h => by
  have e := parity_triple isCompact_zero (isCompact_point 0) h
  rw [show repr (toDerived nil) = nil from rfl,
    show repr (toDerived (point.shift 0)) = point.shift 0 from rfl, finrank_H_zero,
    (hPoint 0).finrank_eq, _root_.Module.finrank_self] at e
  simp at e

/-- The parity of the dimension of the cohomology is a homomorphism on the group. -/
theorem exists_parity : ∃ φ : GrothendieckGroup base →+ ZMod 2,
    ∀ X h, φ (GrothendieckGroup.of X h) = (_root_.Module.finrank (ZMod 2) (H (repr X)) : ZMod 2) :=
  GrothendieckGroup.exists_lift _
    (fun X Y _ _ ⟨e⟩ => by rw [(hEquiv (back.mapIso e)).finrank_eq])
    fun X Y Z hX hY _ h => by
      have : ∀ a b c : ZMod 2, c = a + b → b = a + c := by decide
      exact this _ _ _ (parity_triple hX hY h)

/-- Value. The class of a point is not zero. -/
theorem of_point_ne_zero (t : ℤ) :
    GrothendieckGroup.of (toDerived (point.shift t)) (isCompact_point t) ≠ 0 := fun h => by
  obtain ⟨φ, hφ⟩ := exists_parity
  have e := congrArg φ h
  rw [hφ, map_zero, show repr (toDerived (point.shift t)) = point.shift t from rfl,
    (hPoint t).finrank_eq, _root_.Module.finrank_self, Nat.cast_one] at e
  exact one_ne_zero e

/-- Property. In an exact triangle the middle class is the sum of the others. -/
theorem of_cone (f : M ⟶ N) (hM : IsCompact.{0} (toDerived M))
    (hN : IsCompact.{0} (toDerived N)) (hC : IsCompact.{0} (toDerived (Mod.cone f))) :
    GrothendieckGroup.of (toDerived N) hN =
      GrothendieckGroup.of (toDerived M) hM + GrothendieckGroup.of (toDerived (Mod.cone f)) hC :=
  GrothendieckGroup.of_eq_add hM hN hC (isExactTriple_cone f)

/-- Property. Isomorphic objects have one class. -/
theorem of_iso {X Y : DerivedCategory base} (hX : IsCompact.{0} X) (hY : IsCompact.{0} Y)
    (e : X ≅ Y) : GrothendieckGroup.of X hX = GrothendieckGroup.of Y hY :=
  GrothendieckGroup.of_eq_of_iso hX hY e

/-- Give-back. A function on compact objects that is invariant under isomorphism and additive on
exact triangles extends to one homomorphism. -/
theorem existsUnique_lift {G : Type} [AddCommGroup G]
    (f : ∀ X : DerivedCategory base, IsCompact.{0} X → G)
    (hiso : ∀ X Y hX hY, Nonempty (X ≅ Y) → f X hX = f Y hY)
    (htri : ∀ X Y Z hX hY hZ, (∃ f' g' w', IsExactTriple (X := X) (Y := Y) (Z := Z) f' g' w') →
      f Y hY = f X hX + f Z hZ) :
    ∃! φ : GrothendieckGroup base →+ G, ∀ X hX, φ (GrothendieckGroup.of X hX) = f X hX := by
  obtain ⟨φ, hφ⟩ := GrothendieckGroup.exists_lift f hiso htri
  exact ⟨φ, hφ, fun ψ hψ =>
    GrothendieckGroup.hom_ext fun X hX => (hψ X hX).trans (hφ X hX).symm⟩

/-- Value. A point and its shift by one have opposite classes. -/
theorem of_point_add_of_shift :
    GrothendieckGroup.of (toDerived (point.shift 0)) (isCompact_point 0) +
      GrothendieckGroup.of (toDerived (point.shift (-1))) (isCompact_point (-1)) = 0 := by
  let f : point.shift 0 ⟶ nil := toNil _
  let to' : (Mod.cone f).carrier →ₗ[(ZMod 2)] (point.shift (-1)).carrier :=
    (LinearMap.proj (0 : Fin (2 - 1))).comp (LinearMap.snd (ZMod 2) PUnit (Fin (2 - 1) → (ZMod 2)))
  let from' : (point.shift (-1)).carrier →ₗ[(ZMod 2)] (Mod.cone f).carrier :=
    (LinearMap.inr (ZMod 2) PUnit (Fin (2 - 1) → (ZMod 2))).comp (LinearMap.pi fun _ => LinearMap.id)
  let toHom : Mod.cone f ⟶ point.shift (-1) :=
    ⟨overAlg algebraMap_surjective to', fun e x hx => mem_shiftPoint.2 fun hne =>
      mem_shiftPoint.1 (Submodule.mem_pi.1 (Submodule.mem_prod.1 hx).2 0 trivial)
        (by simpa using hne), fun x => by
      show (Mod.coneDiag (point.shift 0) nil x).2 0 +
        (Mod.coneStep f x).2 0 = (0 : (ZMod 2))
      simp [Mod.coneDiag, Mod.coneStep]
      rfl⟩
  let fromHom : point.shift (-1) ⟶ Mod.cone f :=
    ⟨overAlg algebraMap_surjective from', fun e x hx => Submodule.mem_prod.2
      ⟨Submodule.zero_mem _, Submodule.mem_pi.2 fun l _ => mem_shiftPoint.2 fun hne => by
        obtain rfl : l = 0 := Fin.ext (by omega)
        exact mem_shiftPoint.1 hx (by simpa using hne)⟩, fun x =>
      Prod.ext (Subsingleton.elim (α := PUnit) _ _) (funext fun l => by
        show (0 : (ZMod 2)) = (Mod.coneDiag (point.shift 0) nil
          (from' x)).2 l + (Mod.coneStep f (from' x)).2 l
        obtain rfl : l = 0 := Fin.ext (by omega)
        simp [Mod.coneDiag, Mod.coneStep]
        rfl)⟩
  let e : Mod.cone f ≅ point.shift (-1) :=
    ⟨toHom, fromHom, Mod.hom_ext fun x => Prod.ext (Subsingleton.elim (α := PUnit) _ _)
      (funext fun l => congrArg (x : PUnit × (Fin (2 - 1) → (ZMod 2))).2 (Fin.ext (by omega))),
      Mod.hom_ext fun x => rfl⟩
  have eD : toDerived (Mod.cone f) ≅ toDerived (point.shift (-1)) :=
    (derivedQ base).mapIso ((toHomotopy base).mapIso e)
  have h0 : GrothendieckGroup.of (toDerived nil) isCompact_zero = 0 := by
    let g : nil ⟶ nil := 𝟙 _
    have : Subsingleton (Mod.cone g).carrier :=
      inferInstanceAs (Subsingleton (PUnit × (Fin (2 - 1) → PUnit)))
    let e0 : Mod.cone g ≅ nil :=
      ⟨0, 0, Mod.hom_ext fun x => Subsingleton.elim _ _,
        Mod.hom_ext fun x => Subsingleton.elim (α := PUnit) _ _⟩
    have eD0 : toDerived (Mod.cone g) ≅ toDerived nil :=
      (derivedQ base).mapIso ((toHomotopy base).mapIso e0)
    exact left_eq_add.1 (GrothendieckGroup.of_eq_add isCompact_zero isCompact_zero isCompact_zero
      (exists_isExactTriple g (Iso.refl _) (Iso.refl _) eD0.symm))
  rw [← h0]
  exact (GrothendieckGroup.of_eq_add _ _ _
    (exists_isExactTriple f (Iso.refl _) (Iso.refl _) eD.symm)).symm

/-! ## Compactness in an additive category -/

/-- The comparison map from the sum of the groups of morphisms to the morphisms into a sum. -/
def comparison {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C] (X : C)
    {ι : Type u} (Y : ι → C) : DirectSum ι (fun i => X ⟶ Y i) →+ (X ⟶ ∐ Y) :=
  DirectSum.toAddMonoid fun i => Preadditive.rightComp X (Sigma.ι Y i)

/-- Give-back. In an additive category with coproducts an object is compact exactly when the
comparison map is bijective for every family. -/
theorem isCompact_iff_bijective {C : Type v} [Category.{w} C] [Preadditive C]
    [HasCoproducts.{u} C] (X : C) :
    IsCompact.{u} X ↔
      ∀ (ι : Type u) (Y : ι → C), Function.Bijective (comparison X Y) := by
  classical
  have happly : ∀ {ι : Type u} (Y : ι → C) (x : DirectSum ι (fun i => X ⟶ Y i)),
      comparison X Y x = ∑ i ∈ x.support, x i ≫ Sigma.ι Y i := fun Y x => by
    conv_lhs => rw [← DirectSum.sum_support_of x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [comparison, DirectSum.toAddMonoid_of]
    rfl
  have hinj : ∀ (ι : Type u) (Y : ι → C), Function.Injective (comparison X Y) := fun ι Y => by
    refine (injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun i => ?_
    have h : (comparison X Y x) ≫
        Sigma.desc (fun j => if h : j = i then eqToHom (congrArg Y h) else 0) = x i := by
      clear hx
      induction x using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, Preadditive.add_comp, ha, hb]; rfl
      | of j y =>
        rw [comparison, DirectSum.toAddMonoid_of]
        show (y ≫ Sigma.ι Y j) ≫ _ = _
        rw [Category.assoc, Sigma.ι_desc]
        rcases eq_or_ne j i with rfl | hj
        · simp
        · rw [dif_neg hj, comp_zero, DirectSum.of_eq_of_ne _ _ _ hj.symm]
    rw [hx, zero_comp] at h
    exact h.symm
  rw [isCompact_iff_exists_sigma]
  refine ⟨fun h ι Y => ⟨hinj ι Y, fun f => ?_⟩, fun h ι Y f => ?_⟩
  · obtain ⟨s, g, rfl⟩ := h ι Y f
    have hid : 𝟙 (∐ fun i : s => Y i) = ∑ i : s,
        Sigma.desc (fun j => if h : j = i then eqToHom (by rw [h]) else 0) ≫
          Sigma.ι (fun i : s => Y i) i :=
      Sigma.hom_ext _ _ fun j => by
        rw [Category.comp_id, Preadditive.comp_sum, Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          rw [Sigma.ι_desc_assoc, dif_neg hi.symm, zero_comp]
        · simp
    refine ⟨∑ i : s, DirectSum.of (fun i => X ⟶ Y i) i.1
      (g ≫ Sigma.desc fun j => if h : j = i then eqToHom (by rw [h]) else 0), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← Category.id_comp (Sigma.desc _), hid, Preadditive.sum_comp,
      Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [comparison, DirectSum.toAddMonoid_of]
    show (g ≫ _) ≫ _ = _
    simp
  · obtain ⟨x, rfl⟩ := (h ι Y).2 f
    refine ⟨x.support, ∑ i : x.support, x i.1 ≫ Sigma.ι (fun i : x.support => Y i) i, ?_⟩
    rw [happly, Preadditive.sum_comp]
    simp only [Category.assoc, Sigma.ι_desc]
    exact Finset.sum_coe_sort x.support fun i => x i ≫ Sigma.ι Y i

section Field

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {M N W : Mod A}

/-- Property. The suspension negates a class. -/
theorem of_suspension (h : IsCompact.{0} (toDerived M))
    (h' : IsCompact.{0} ((DerivedCategory.suspension A).obj (toDerived M))) :
    GrothendieckGroup.of ((DerivedCategory.suspension A).obj (toDerived M)) h' =
      -GrothendieckGroup.of (toDerived M) h := by
  have : HasCoproducts.{0} (DerivedCategory A) := hasCoproducts_derivedCategory
  have h0 : IsCompact.{0} (toDerived (Mod.zero A)) := IsCompact.of_subsingleton _
  have e := GrothendieckGroup.of_eq_add h h0 h'
    (exists_isExactTriple (0 : M ⟶ Mod.zero A) (Iso.refl _) (Iso.refl _)
      (DerivedCategory.suspensionIso M))
  rw [GrothendieckGroup.of_eq_zero_of_subsingleton] at e
  exact eq_neg_of_add_eq_zero_right e.symm

/-- Property. Quasi-isomorphic modules have one class. -/
theorem of_quasiIso (f : M ⟶ N) (hf : IsQuasiIso f) (hM : IsCompact.{0} (toDerived M))
    (hN : IsCompact.{0} (toDerived N)) :
    GrothendieckGroup.of (toDerived M) hM = GrothendieckGroup.of (toDerived N) hN :=
  have : IsIso (toDerivedMap f) :=
    Localization.inverts (derivedQ A) (quasiIso A) _ ⟨f, hf, rfl⟩
  GrothendieckGroup.of_eq_of_iso hM hN (asIso (toDerivedMap f))

/-- Property. A short exact sequence split over the algebra is additive. -/
theorem of_split {ι : M ⟶ N} {v : N ⟶ W} {r : N.carrier →ₗ[A.carrier] M.carrier}
    {σ : W.carrier →ₗ[A.carrier] N.carrier} (hr : ∀ i, ∀ y ∈ N.grading i, r y ∈ M.grading i)
    (hσ : ∀ i, ∀ w ∈ W.grading i, σ w ∈ N.grading i) (hrι : ∀ x, r (ι.toLinearMap x) = x)
    (hvσ : ∀ w, v.toLinearMap (σ w) = w)
    (hsum : ∀ y, ι.toLinearMap (r y) + σ (v.toLinearMap y) = y)
    (hM : IsCompact.{0} (toDerived M)) (hN : IsCompact.{0} (toDerived N))
    (hW : IsCompact.{0} (toDerived W)) :
    GrothendieckGroup.of (toDerived N) hN =
      GrothendieckGroup.of (toDerived M) hM + GrothendieckGroup.of (toDerived W) hW := by
  obtain ⟨φ, -, hφ⟩ := Mod.exists_isIso_of_split hr hσ hrι hvσ hsum
  exact GrothendieckGroup.of_eq_add hM hN hW
    (exists_isExactTriple ι (Iso.refl _) (Iso.refl _)
      ((derivedQ A).mapIso (asIso ((toHomotopy A).map φ))).symm)

/-- Property. The classes of the `p` shifts by multiples of `δ` add up to zero. -/
theorem sum_shifts (hM : IsCompact.{0} (toDerived M)) :
    ∃ h : ∀ i : ℕ, IsCompact.{0} (toDerived (M.shift (i * δ))),
      ∑ i ∈ Finset.range p, GrothendieckGroup.of (toDerived (M.shift (i * δ))) (h i) = 0 :=
  have : HasCoproducts.{0} (DerivedCategory A) := hasCoproducts_derivedCategory
  ⟨fun _ => hM.shift _, GrothendieckGroup.sum_of_shift_eq_zero hM⟩

end Field

/-- Value. For every prime `p` the group of the ground field is `O_p`: the field shifted by `n`
is `qⁿ`, and shifting by one multiplies by `q`. -/
theorem ground_eq_smallQuantumRing (p : ℕ) [Fact p.Prime] :
    ∃ ψ : GrothendieckGroup (Ground.alg (ZMod p) p 2) →+ SmallQuantumRing p,
      Function.Bijective ψ ∧
      (∀ (M : Mod (Ground.alg (ZMod p) p 2)) (h : IsCompact.{0} (toDerived M))
        (h' : IsCompact.{0} (toDerived (M.shift 1))),
        ψ (GrothendieckGroup.of (toDerived (M.shift 1)) h') =
          SmallQuantumRing.root p * ψ (GrothendieckGroup.of (toDerived M) h)) ∧
      ∀ n : ℤ, ∃ h : IsCompact.{0} (toDerived ((Mod.regular (Ground.alg (ZMod p) p 2)).shift n)),
        ψ (GrothendieckGroup.of (toDerived ((Mod.regular (Ground.alg (ZMod p) p 2)).shift n)) h) =
          ((SmallQuantumRing.q p ^ n : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) := by
  have hB := Ground.bijective_algebraMap (ZMod p) p 2
  obtain ⟨ψ, hψ, -, hs, hv⟩ := Ground.exists_cyclotomicHom hB
  exact ⟨ψ, hψ, hs, fun n => have := Ground.finite_regular hB n
    ⟨Ground.isCompact_toDerived hB _, hv n _⟩⟩

/-- Value. For `p = 3` the class of the field is not its own negative. -/
theorem ground_three_add_self_ne_zero :
    ∃ (_ : IsCompact.{0} (toDerived (Mod.zero (Ground.alg (ZMod 3) 3 2))))
      (h : IsCompact.{0} (toDerived ((Mod.regular (Ground.alg (ZMod 3) 3 2)).shift 0))),
      GrothendieckGroup.of (toDerived ((Mod.regular (Ground.alg (ZMod 3) 3 2)).shift 0)) h +
        GrothendieckGroup.of (toDerived ((Mod.regular (Ground.alg (ZMod 3) 3 2)).shift 0)) h ≠ 0 := by
  obtain ⟨ψ, -, -, hv⟩ := ground_eq_smallQuantumRing 3
  obtain ⟨h, hh⟩ := hv 0
  have : HasCoproducts.{0} (DerivedCategory (Ground.alg (ZMod 3) 3 2)) :=
    hasCoproducts_derivedCategory
  refine ⟨IsCompact.of_subsingleton _, h, fun e => ?_⟩
  have e' := congrArg ψ e
  rw [map_add, hh, zpow_zero, Units.val_one, map_zero] at e'
  let f : SmallQuantumRing 3 →+* ZMod 3 := AdjoinRoot.lift (Int.castRingHom _) 1
    (by simp [Finset.sum_range_succ]; decide)
  have e'' := congrArg f e'
  rw [map_add, map_one, map_zero] at e''
  exact absurd e'' (by decide)

/-- Value. For `p = 3` and a differential of degree two, the classes of the field shifted by `0`,
`1` and `2` do not add up to zero, while those of the field shifted by `0`, `2` and `4` do. -/
theorem ground_three_sum_shift_ne_zero :
    ∃ h : ∀ n : ℤ, IsCompact.{0} (toDerived ((Mod.regular (Ground.alg (ZMod 3) 3 2)).shift n)),
      ∑ i ∈ Finset.range 3, GrothendieckGroup.of
        (toDerived ((Mod.regular (Ground.alg (ZMod 3) 3 2)).shift i)) (h i) ≠ 0 ∧
      ∑ i ∈ Finset.range 3, GrothendieckGroup.of
        (toDerived ((Mod.regular (Ground.alg (ZMod 3) 3 2)).shift (i * 2))) (h (i * 2)) = 0 := by
  obtain ⟨ψ, -, -, hv⟩ := ground_eq_smallQuantumRing 3
  refine ⟨fun n => (hv n).choose, fun e => ?_, ?_⟩
  · have e' := congrArg ψ e
    rw [map_sum, Finset.sum_congr rfl fun (i : ℕ) _ => (hv i).choose_spec, map_zero] at e'
    let f : SmallQuantumRing 3 →+* ZMod 3 := AdjoinRoot.lift (Int.castRingHom _) 2
      (by simp [Finset.sum_range_succ]; decide)
    have hf : f (SmallQuantumRing.q 3 : SmallQuantumRing 3) = 2 := AdjoinRoot.lift_root _
    have e'' := congrArg f e'
    simp only [zpow_natCast, Units.val_pow_eq_pow_val, map_sum, map_pow, hf, map_zero] at e''
    exact absurd e'' (by decide)
  · obtain ⟨h, hs⟩ := sum_shifts (hv 0).choose
    exact (Finset.sum_congr rfl fun (i : ℕ) _ => GrothendieckGroup.of_eq_of_iso _ _
      (toDerivedIso (Mod.shiftShiftIso _ 0 _ _ (add_zero _))).symm).trans hs

end GrothendieckGroupSanity

end PDG

end
