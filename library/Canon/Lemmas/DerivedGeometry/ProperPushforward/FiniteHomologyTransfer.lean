import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Mathlib.RingTheory.FiniteType

/-!
# Transfer of finite homology

The finiteness conditions of an algebra almost of finite type, `H₀` of finite type and homology
finitely generated over it, pass along maps surjective on homology and to extensions by finitely
many variables of degree zero.

## Main results

* `DerivedGeometry.hasFiniteHomology_self_of_surjective`,
  `DerivedGeometry.finiteType_zeroHomology_of_surjective`: maps surjective on homology.
* `DerivedGeometry.hasFiniteHomology_self_of_generators`,
  `DerivedGeometry.finiteType_zeroHomology_of_generators`: generators over a source.
* `DerivedGeometry.DGModule.hasFiniteHomology_restrictScalars`: restriction along a map
  surjective on `H₀`.
* `DerivedGeometry.hasFiniteHomology_unit_iff`: an algebra as the free module on one generator.
* `DerivedGeometry.CellExtension.hasFiniteHomology_withVariables`,
  `DerivedGeometry.CellExtension.finiteType_withVariables`: variables of degree zero.
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map surjective on the homology of a degree carries generators of it to generators. -/
theorem hasFiniteHomology_self_of_surjective {A B : CommDGAlgCat.{u} k} (f : A ⟶ B) {n : ℤ}
    (hf : ∀ y ∈ B.obj.deg n, B.obj.d y = 0 → ∃ x ∈ A.obj.deg n, A.obj.d x = 0 ∧
      ∃ c ∈ B.obj.deg (n + 1), f.hom.toAlgHom x = y + B.obj.d c)
    (h : (DGModule.self A.obj).HasFiniteHomology n) :
    (DGModule.self B.obj).HasFiniteHomology n := by
  classical
  obtain ⟨s, hs, hgen⟩ := h
  let φ : (DGModule.self A.obj).carrier →+ (DGModule.self B.obj).carrier :=
    f.hom.toAlgHom.toRingHom.toAddMonoidHom
  refine ⟨s.image φ, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨f.hom.map_mem (hs ha).1, (f.hom.map_d a).symm.trans
      ((congrArg f.hom.toAlgHom (hs ha).2).trans (map_zero _))⟩
  · obtain ⟨x, hx₀, hx₁, c', hc', hfx⟩ := hf y hy.1 hy.2
    have hx : x ∈ (DGModule.self A.obj).cycles n := ⟨hx₀, hx₁⟩
    have hxy : φ x - y ∈ (DGModule.self B.obj).boundaries n :=
      ⟨c', hc', (eq_sub_of_add_eq' hfx.symm)⟩
    obtain ⟨p, hp, b, ⟨c, hc, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 (hgen hx)
    have hp' : φ p ∈ AddSubgroup.closure {y | ∃ a ∈ B.obj.deg 0, B.obj.d a = 0 ∧
        ∃ x ∈ s.image φ, a • x = y} := by
      refine AddSubgroup.closure_induction (p := fun p _ => φ p ∈ _) (fun q hq => ?_)
        ((map_zero φ).symm ▸ zero_mem _) (fun _ _ _ _ h h' => (map_add φ _ _).symm ▸ add_mem h h')
        (fun _ _ h => (map_neg φ _).symm ▸ neg_mem h) hp
      obtain ⟨a, ha, hda, z, hz, rfl⟩ := hq
      exact AddSubgroup.subset_closure ⟨f.hom.toAlgHom a, f.hom.map_mem ha,
        (f.hom.map_d a).symm.trans ((congrArg f.hom.toAlgHom hda).trans (map_zero _)), φ z,
        Finset.mem_image_of_mem _ hz, (map_mul f.hom.toAlgHom a z).symm⟩
    have hc' : φ ((DGModule.self A.obj).d c) ∈ (DGModule.self B.obj).boundaries n :=
      ⟨f.hom.toAlgHom c, f.hom.map_mem hc, (f.hom.map_d c).symm⟩
    rw [← sub_sub_cancel (φ (p + (DGModule.self A.obj).d c)) y]
    refine sub_mem ?_ (AddSubgroup.mem_sup_right hxy)
    rw [map_add]
    exact add_mem (AddSubgroup.mem_sup_left hp') (AddSubgroup.mem_sup_right hc')

/-- A map surjective on `H₀` carries finite type to finite type. -/
theorem finiteType_zeroHomology_of_surjective {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
    (hf : Function.Surjective (zeroHomologyMap f)) (h : Algebra.FiniteType k A.zeroHomology) :
    Algebra.FiniteType k B.zeroHomology :=
  h.of_surjective (zeroHomologyMap f) hf

/-- An isomorphism transports finite homology. -/
theorem hasFiniteHomology_self_of_iso {A B : CommDGAlgCat.{u} k} (e : A ≅ B) {n : ℤ}
    (h : (DGModule.self A.obj).HasFiniteHomology n) :
    (DGModule.self B.obj).HasFiniteHomology n := by
  have hid : ∀ y, e.hom.hom.toAlgHom (e.inv.hom.toAlgHom y) = y := fun y =>
    congrArg (fun F : B ⟶ B => F.hom.toAlgHom y) e.inv_hom_id
  refine hasFiniteHomology_self_of_surjective e.hom (fun y hy hdy =>
    ⟨e.inv.hom.toAlgHom y, e.inv.hom.map_mem hy, ?_, 0, zero_mem _, ?_⟩) h
  · rw [← e.inv.hom.map_d, hdy, map_zero]
  · rw [hid, map_zero, add_zero]

/-- An isomorphism transports finite type of `H₀`. -/
theorem finiteType_zeroHomology_of_iso {A B : CommDGAlgCat.{u} k} (e : A ≅ B)
    (h : Algebra.FiniteType k A.zeroHomology) : Algebra.FiniteType k B.zeroHomology :=
  finiteType_zeroHomology_of_surjective e.hom (fun x => ⟨zeroHomologyMap e.inv x, by
    rw [← AlgHom.comp_apply, ← zeroHomologyMap_comp, e.inv_hom_id, zeroHomologyMap_id]
    rfl⟩) h

/-- Generators over the cycles of degree zero of the source of a map generate the homology. -/
theorem hasFiniteHomology_self_of_generators {A B : CommDGAlgCat.{u} k} (ψ : A ⟶ B) {n : ℤ}
    (s : Finset B.obj.carrier) (hs : ∀ x ∈ s, x ∈ B.obj.deg n ∧ B.obj.d x = 0)
    (hgen : ∀ y ∈ B.obj.deg n, B.obj.d y = 0 → y ∈ AddSubgroup.closure
        {w | ∃ a ∈ A.obj.deg 0, A.obj.d a = 0 ∧ ∃ x ∈ s, ψ.hom.toAlgHom a * x = w} ⊔
      (DGModule.self B.obj).boundaries n) :
    (DGModule.self B.obj).HasFiniteHomology n :=
  ⟨s, fun x hx => hs x hx, fun y hy => (sup_le_sup_right ((AddSubgroup.closure_le _).2
    (by
      rintro _ ⟨a, ha, hda, x, hx, rfl⟩
      exact AddSubgroup.subset_closure ⟨ψ.hom.toAlgHom a, ψ.hom.map_mem ha,
        (ψ.hom.map_d a).symm.trans ((congrArg ψ.hom.toAlgHom hda).trans (map_zero _)),
        x, hx, rfl⟩)) _) (hgen y hy.1 hy.2)⟩

/-- `H₀` generated by finitely many classes over an image of one of finite type is of finite
type. -/
theorem finiteType_zeroHomology_of_generators {A B : CommDGAlgCat.{u} k} (ψ : A ⟶ B)
    (hA : Algebra.FiniteType k A.zeroHomology) (s : Finset B.obj.carrier)
    (hs : ∀ x ∈ s, x ∈ B.obj.deg 0 ∧ B.obj.d x = 0)
    (hgen : ∀ y ∈ B.obj.deg 0, B.obj.d y = 0 → y ∈ AddSubgroup.closure
        {w | ∃ a ∈ A.obj.deg 0, A.obj.d a = 0 ∧ ∃ x ∈ s, ψ.hom.toAlgHom a * x = w} ⊔
      (DGModule.self B.obj).boundaries 0) :
    Algebra.FiniteType k B.zeroHomology := by
  classical
  obtain ⟨t, ht⟩ := hA.out
  let T := (t.image (zeroHomologyMap ψ)) ∪ s.attach.image fun x =>
    CommDGAlgCat.toZeroHomology B ⟨x.1, hs x.1 x.2⟩
  refine ⟨⟨T, eq_top_iff.2 fun x _ => ?_⟩⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  let S := (Algebra.adjoin k (T : Set B.zeroHomology)).comap (CommDGAlgCat.toZeroHomology B)
  obtain ⟨p, hp, b, ⟨c, hc, rfl⟩, hpb⟩ := AddSubgroup.mem_sup.1 (hgen y.1 y.2.1 y.2.2)
  have hle : Subalgebra.map (zeroHomologyMap ψ) ⊤ ≤
      Algebra.adjoin k (T : Set B.zeroHomology) := by
    rw [← ht, AlgHom.map_adjoin, ← Finset.coe_image]
    exact Algebra.adjoin_mono (Finset.coe_subset.2 Finset.subset_union_left)
  obtain ⟨p', hp', hpp⟩ : p ∈ (S.map (zeroCycles B).val).toSubring.toAddSubgroup := by
    refine (AddSubgroup.closure_le _).2 ?_ hp
    rintro _ ⟨a, ha, hda, x, hx, rfl⟩
    refine ⟨zeroCyclesMap ψ ⟨a, ha, hda⟩ * ⟨x, hs x hx⟩, (Subalgebra.mem_comap _ _ _).2 ?_, rfl⟩
    rw [map_mul]
    exact mul_mem (hle ⟨CommDGAlgCat.toZeroHomology A ⟨a, ha, hda⟩, trivial, rfl⟩)
      (Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))))
  have he : CommDGAlgCat.toZeroHomology B y = CommDGAlgCat.toZeroHomology B p' :=
    toZeroHomology_eq_iff.2 ⟨c, hc, eq_sub_of_add_eq'
      ((congrArg (· + B.obj.d c) hpp).trans hpb)⟩
  exact he.symm ▸ (Subalgebra.mem_comap _ _ _).1 hp'

namespace DGModule

variable {A B : DGAlgCat.{u} k}

/-- Finitely generated homology restricts along a map onto `H₀`. -/
theorem hasFiniteHomology_restrictScalars (φ : A ⟶ B) (N : DGModule B)
    (hφ : ∀ b ∈ B.deg 0, B.d b = 0 → ∃ a ∈ A.deg 0, A.d a = 0 ∧
      ∃ c ∈ B.deg 1, φ.toAlgHom a + B.d c = b)
    {n : ℤ} (hN : N.HasFiniteHomology n) : (N.restrictScalars φ).HasFiniteHomology n := by
  obtain ⟨s, hs, hgen⟩ := hN
  refine ⟨(show Finset (N.restrictScalars φ).carrier from s), hs, fun y hy => ?_⟩
  refine (sup_le ((AddSubgroup.closure_le _).2 ?_) le_sup_right : _ ≤
    AddSubgroup.closure {y : (N.restrictScalars φ).carrier |
      ∃ a ∈ A.deg 0, A.d a = 0 ∧ ∃ x ∈ (show Finset (N.restrictScalars φ).carrier from s),
        a • x = y} ⊔ (N.restrictScalars φ).boundaries n)
    (hgen hy)
  rintro _ ⟨b, hb, hdb, x, hx, rfl⟩
  obtain ⟨a, ha, hda, c, hc, rfl⟩ := hφ b hb hdb
  refine AddSubgroup.mem_sup.2 ⟨φ.toAlgHom a • x, AddSubgroup.subset_closure
    ⟨a, ha, hda, x, hx, rfl⟩, B.d c • x, ⟨c • x, ?_, ?_⟩, (add_smul _ _ x).symm⟩
  · show c • x ∈ N.deg (n + 1)
    rw [add_comm]
    exact N.smul_mem hc (hs hx).1
  · show N.d (c • x) = _
    rw [N.d_smul x hc, (hs hx).2, smul_zero, smul_zero, add_zero]

end DGModule

/-- The free module on one generator has the homology of the algebra. -/
theorem hasFiniteHomology_unit_iff {A : DGAlgCat.{u} k} (n : ℤ) :
    (SemifreeModule.unit A).toDGModule.HasFiniteHomology n ↔
      (DGModule.self A).HasFiniteHomology n := by
  classical
  let U := (SemifreeModule.unit A).toDGModule
  let S := DGModule.self A
  let e : S.carrier →+ U.carrier :=
    (Finsupp.singleAddHom (PUnit.unit : PUnit.{u + 1}) : A.carrier →+ PUnit.{u + 1} →₀ A.carrier)
  let v : U.carrier →+ S.carrier :=
    (Finsupp.applyAddHom (PUnit.unit : PUnit.{u + 1}) : (PUnit.{u + 1} →₀ A.carrier) →+ A.carrier)
  have hev : ∀ x : U.carrier, e (v x) = x := fun x =>
    (Finsupp.unique_single (show PUnit.{u + 1} →₀ A.carrier from x)).symm
  have hve : ∀ x : S.carrier, v (e x) = x := fun x => Finsupp.single_eq_same
  have hsmul : ∀ (a : A.carrier) (x : S.carrier), e (a • x) = a • e x := fun a x =>
    (Finsupp.smul_single a _ x).symm
  have hvsmul : ∀ (a : A.carrier) (x : U.carrier), v (a • x) = a • v x := fun a x => rfl
  have hd : ∀ x : S.carrier, U.d (e x) = e (S.d x) := SemifreeModule.unit_d_single
  have hvd : ∀ x : U.carrier, S.d (v x) = v (U.d x) := fun x => by
    conv_rhs => rw [← hev x, hd, hve]
  refine ⟨fun ⟨s, hs, hgen⟩ => ⟨s.image v, fun x hx => ?_, fun y hy => ?_⟩,
    fun ⟨s, hs, hgen⟩ => ⟨s.image e, fun x hx => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨SemifreeModule.mem_deg_unit_iff.1 (hs hz).1,
      (hvd z).trans ((congrArg v (hs hz).2).trans (map_zero v))⟩
  · obtain ⟨p, hp, b, ⟨c, hc, rfl⟩, hpb⟩ := AddSubgroup.mem_sup.1
      (hgen ⟨SemifreeModule.single_mem_deg_unit hy.1, (hd y).trans
        ((congrArg e hy.2).trans (map_zero e))⟩ : e y ∈ _)
    rw [← hve y, ← hpb, map_add, ← hvd]
    refine add_mem (AddSubgroup.mem_sup_left ?_)
      (AddSubgroup.mem_sup_right ⟨v c, SemifreeModule.mem_deg_unit_iff.1 hc, rfl⟩)
    refine AddSubgroup.closure_induction (p := fun p _ => v p ∈ _) (fun q hq => ?_)
      ((map_zero v).symm ▸ zero_mem _) (fun _ _ _ _ h h' => (map_add v _ _).symm ▸ add_mem h h')
      (fun _ _ h => (map_neg v _).symm ▸ neg_mem h) hp
    obtain ⟨a, ha, hda, z, hz, rfl⟩ := hq
    exact AddSubgroup.subset_closure ⟨a, ha, hda, v z, Finset.mem_image_of_mem _ hz,
      (hvsmul a z).symm⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨SemifreeModule.single_mem_deg_unit (hs hz).1,
      (hd z).trans ((congrArg e (hs hz).2).trans (map_zero e))⟩
  · obtain ⟨p, hp, b, ⟨c, hc, rfl⟩, hpb⟩ := AddSubgroup.mem_sup.1
      (hgen ⟨SemifreeModule.mem_deg_unit_iff.1 hy.1,
        (hvd y).trans ((congrArg v hy.2).trans (map_zero v))⟩ : v y ∈ _)
    rw [← hev y, ← hpb, map_add, ← hd]
    refine add_mem (AddSubgroup.mem_sup_left ?_)
      (AddSubgroup.mem_sup_right ⟨e c, SemifreeModule.single_mem_deg_unit hc, rfl⟩)
    refine AddSubgroup.closure_induction (p := fun p _ => e p ∈ _) (fun q hq => ?_)
      ((map_zero e).symm ▸ zero_mem _) (fun _ _ _ _ h h' => (map_add e _ _).symm ▸ add_mem h h')
      (fun _ _ h => (map_neg e _).symm ▸ neg_mem h) hp
    obtain ⟨a, ha, hda, z, hz, rfl⟩ := hq
    exact AddSubgroup.subset_closure ⟨a, ha, hda, e z, Finset.mem_image_of_mem _ hz,
      (hsmul a z).symm⟩

namespace CellExtension

attribute [local instance] CellExtension.order

variable [Algebra ℚ k] {B : CommDGAlgCat.{u} k} {σ : Type u}

/-- A polynomial with cycles as coefficients in the extension by variables. -/
theorem exists_coeff_cycles {n : ℤ} {p : (withVariables B σ).total.obj.carrier}
    (hp : p ∈ (DGModule.self (withVariables B σ).total.obj).cycles n)
    (e : FreeExtension.Exponent (withVariables B σ).degree) :
    (show FreeExtension.Exponent (withVariables B σ).degree →₀ B.obj.carrier from p) e ∈
      (DGModule.self B.obj).cycles n := by
  have hw : ∀ e : σ →₀ ℕ, FreeExtension.weight (withVariables B σ).degree e = 0 := fun e =>
    Finset.sum_eq_zero fun i _ => mul_zero _
  refine ⟨?_, ?_⟩
  · have h := (FreeExtension.mem_deg.1 hp.1) e
    rwa [hw e.1, Nat.cast_zero, sub_zero] at h
  · exact (coeff_d_withVariables e.1 p).symm.trans
      ((congrArg (FreeExtension.coeff _) hp.2).trans (map_zero _))

/-- A monomial in the variables is a cycle of degree zero. -/
theorem monomial_mem_zeroCycles (e : σ →₀ ℕ) :
    (FreeExtension.monomial B (withVariables B σ).degree e 1 : (withVariables B σ).total.obj.carrier)
      ∈ zeroCycles (withVariables B σ).total := by
  let _ : LinearOrder σ := (withVariables B σ).order
  rw [← FreeExtension.orderedMonomial_gen]
  refine Subalgebra.list_prod_mem (R := k) (A := (withVariables B σ).total.obj.carrier) _ ?_
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact pow_mem (gen_mem_zeroCycles i) _

/-- A polynomial is the sum of its coefficients times the monomials. -/
theorem eq_sum_mul_withVariables (p : (withVariables B σ).total.obj.carrier) :
    p = ∑ e ∈ (show FreeExtension.Exponent (withVariables B σ).degree →₀ B.obj.carrier from
        p).support,
      (withVariables B σ).incl.hom.toAlgHom
          ((show FreeExtension.Exponent (withVariables B σ).degree →₀ B.obj.carrier from p) e) *
        (show (withVariables B σ).total.obj.carrier from
          FreeExtension.monomial B (withVariables B σ).degree e.1 1) := by
  let _ : LinearOrder σ := (withVariables B σ).order
  refine (Finsupp.sum_single (show FreeExtension.Exponent (withVariables B σ).degree →₀ B.obj.carrier
    from p)).symm.trans (Finset.sum_congr rfl fun e _ => ?_)
  rw [← FreeExtension.monomial_coe, FreeExtension.monomial_eq_mul]
  rfl

/-- The homology of an extension by variables of degree zero is finitely generated with that of
the coefficients. -/
theorem hasFiniteHomology_withVariables {n : ℤ} (h : (DGModule.self B.obj).HasFiniteHomology n) :
    (DGModule.self (withVariables B σ).total.obj).HasFiniteHomology n := by
  classical
  obtain ⟨s, hs, hgen⟩ := h
  let P := (withVariables B σ).total
  let φ : (DGModule.self B.obj).carrier →+ (DGModule.self P.obj).carrier :=
    (withVariables B σ).incl.hom.toAlgHom.toRingHom.toAddMonoidHom
  refine ⟨s.image φ, fun x hx => ?_, fun p hp => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨(withVariables B σ).incl.hom.map_mem (hs ha).1,
      ((withVariables B σ).incl.hom.map_d a).symm.trans
        ((congrArg _ (hs ha).2).trans (map_zero _))⟩
  rw [eq_sum_mul_withVariables p]
  refine sum_mem fun e _ => ?_
  let m : P.obj.carrier := FreeExtension.monomial B (withVariables B σ).degree e.1 1
  have hm : m ∈ zeroCycles P := monomial_mem_zeroCycles e.1
  obtain ⟨q, hq, b, ⟨c, hc, rfl⟩, hqb⟩ :=
    AddSubgroup.mem_sup.1 (hgen (exists_coeff_cycles hp e))
  let μ : (DGModule.self B.obj).carrier →+ (DGModule.self P.obj).carrier :=
    (AddMonoidHom.mulRight m : P.obj.carrier →+ P.obj.carrier).comp
      (withVariables B σ).incl.hom.toAlgHom.toRingHom.toAddMonoidHom
  show μ _ ∈ _
  rw [← hqb, map_add]
  refine add_mem (AddSubgroup.mem_sup_left ?_) (AddSubgroup.mem_sup_right ?_)
  · refine AddSubgroup.closure_induction (p := fun q _ => μ q ∈ _) (fun r hr => ?_)
      ((map_zero μ).symm ▸ zero_mem _) (fun _ _ _ _ h h' => (map_add μ _ _).symm ▸ add_mem h h')
      (fun _ _ h => (map_neg μ _).symm ▸ neg_mem h) hq
    obtain ⟨a, ha, hda, z, hz, rfl⟩ := hr
    have ha' : (withVariables B σ).incl.hom.toAlgHom a ∈ P.obj.deg 0 :=
      (withVariables B σ).incl.hom.map_mem ha
    have hda' : P.obj.d ((withVariables B σ).incl.hom.toAlgHom a) = 0 :=
      ((withVariables B σ).incl.hom.map_d a).symm.trans ((congrArg _ hda).trans (map_zero _))
    refine AddSubgroup.subset_closure ⟨(withVariables B σ).incl.hom.toAlgHom a * m,
      by simpa using SetLike.mul_mem_graded ha' hm.1, ?_, φ z, Finset.mem_image_of_mem _ hz, ?_⟩
    · show P.obj.d _ = 0
      rw [P.obj.d_mul _ ha', hda', hm.2]
      simp
    · show (withVariables B σ).incl.hom.toAlgHom a * m *
          (withVariables B σ).incl.hom.toAlgHom z =
        (withVariables B σ).incl.hom.toAlgHom (a * (show B.obj.carrier from z)) * m
      rw [map_mul, mul_assoc, mul_assoc, mul_comm_of_deg_zero hm.1 _]
  · refine ⟨(withVariables B σ).incl.hom.toAlgHom c * m, ?_, ?_⟩
    · have := SetLike.mul_mem_graded ((withVariables B σ).incl.hom.map_mem hc) hm.1
      rw [add_zero] at this
      exact this
    · show P.obj.d ((withVariables B σ).incl.hom.toAlgHom c * m) =
        (withVariables B σ).incl.hom.toAlgHom (B.obj.d c) * m
      rw [P.obj.d_mul m ((withVariables B σ).incl.hom.map_mem hc), hm.2, mul_zero, smul_zero,
        add_zero]
      exact congrArg (· * m) ((withVariables B σ).incl.hom.map_d c).symm

/-- Adjoining finitely many variables of degree zero keeps `H₀` of finite type. -/
theorem finiteType_withVariables [Finite σ] (h : Algebra.FiniteType k B.zeroHomology) :
    Algebra.FiniteType k (withVariables B σ).total.zeroHomology := by
  classical
  have := Fintype.ofFinite σ
  let P := (withVariables B σ).total
  obtain ⟨t, ht⟩ := h.out
  let ι := zeroHomologyMap (withVariables B σ).incl
  let v : σ → P.zeroHomology := fun i => toZeroHomology P ⟨_, gen_mem_zeroCycles i⟩
  refine ⟨⟨t.image ι ∪ Finset.univ.image v, eq_top_iff.2 fun x _ => ?_⟩⟩
  let A := Algebra.adjoin k (↑(t.image ι ∪ Finset.univ.image v) : Set P.zeroHomology)
  have hι : ∀ y, ι y ∈ A := fun y => by
    have : Subalgebra.map ι ⊤ ≤ A := by
      rw [← ht, AlgHom.map_adjoin]
      refine Algebra.adjoin_mono ?_
      rw [← Finset.coe_image]
      exact_mod_cast Finset.subset_union_left
    exact this ⟨y, trivial, rfl⟩
  have hv : ∀ i, v i ∈ A := fun i => Algebra.subset_adjoin
    (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i))))
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  let S : Subalgebra k (zeroCycles P) := A.comap (toZeroHomology P)
  suffices hp : p ∈ S from hp
  let f : FreeExtension.Exponent (withVariables B σ).degree → zeroCycles P := fun e =>
    zeroCyclesMap (withVariables B σ).incl
      ⟨_, exists_coeff_cycles (n := 0) (show p.1 ∈ (DGModule.self P.obj).cycles 0 from p.2) e⟩ *
      ⟨_, monomial_mem_zeroCycles e.1⟩
  have hpf : p = ∑ e ∈ (show FreeExtension.Exponent (withVariables B σ).degree →₀ B.obj.carrier
      from p.1).support, f e := by
    refine Subtype.ext ((eq_sum_mul_withVariables p.1).trans ?_)
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [hpf]
  refine sum_mem fun e _ => mul_mem (hι (toZeroHomology B _)) ?_
  let _ : LinearOrder σ := (withVariables B σ).order
  suffices h : (show P.obj.carrier from FreeExtension.monomial B (withVariables B σ).degree e.1 1)
      ∈ S.map (zeroCycles P).val by
    obtain ⟨y, hy, hye⟩ := h
    exact (Subtype.ext hye : y = ⟨_, monomial_mem_zeroCycles e.1⟩) ▸ hy
  rw [← FreeExtension.orderedMonomial_gen]
  refine (S.map (zeroCycles P).val).list_prod_mem fun y hy => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  exact pow_mem (show _ ∈ S.map (zeroCycles P).val from ⟨⟨_, gen_mem_zeroCycles i⟩, hv i, rfl⟩) _

end CellExtension

end DerivedGeometry
