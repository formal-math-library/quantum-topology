import Canon.Lemmas.DerivedGeometry.DGHom.AtiyahDerivation
import Canon.Lemmas.DerivedGeometry.DGHom.Lifting
import Canon.Lemmas.DerivedGeometry.SingularSupport.Thick

/-!
# Singular support read on a model

Let `q : F → M` be a quasi-isomorphism out of a semifree module. An additive `ψ` of degree `-1` on
`M` over the derivation of a cycle `ξ` carries the action of the class of `ξ` on `F` to the
operator `d ψ + ψ d` of `M`. Elements of the singularity ring carried to actual operators of `M`
form a system closed under sums and products, and those carried to zero cut out a closed set that
contains the singular support of `F`. On a chart `ψ` is a wedge and the operators are the
variables acting on the kernel, so what kills the graded module bounds the singular support.

## Main results

* `DerivedGeometry.SupportConditions.IsRealised`: an element carried to an operator of the model.
* `DerivedGeometry.SupportConditions.isRealised_ι`: the classes of degree two.
* `DerivedGeometry.SupportConditions.mapSupport_subset_zeroLocus`: the bound.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule DerivedGeometry.Twist

namespace DerivedGeometry.SupportConditions

section Comparison

variable {k : Type*} [CommRing k] {A : DGAlgCat.{u} k} (δ : oddDerivations A) (F : SemifreeModule A)
  {M : DGModule A} (ψ : M.carrier →+ M.carrier)
  (hdeg : ∀ {m : ℤ} {x : M.carrier}, x ∈ M.deg m → ψ x ∈ M.deg (m - 1))
  (hψ : ∀ (a : A.carrier) (x : M.carrier), ψ (a • x) = δ.1 a • x + twist A a • ψ x)

/-- The differential of a module and a scalar of any degree. -/
theorem d_smul_twist (a : A.carrier) (x : M.carrier) :
    M.d (a • x) = A.d a • x + twist A a • M.d x := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_smul, ha, hb]; abel
  | @homogeneous e a => rw [M.d_smul x a.2, twist_apply a.2, smul_assoc]

include hdeg hψ in
/-- The commutator of the differential with an operator over a derivation is a linear cycle. -/
theorem homD_mem_homCycles : homD M M (-1) ψ ∈ homCycles M M (-2) := by
  refine ⟨⟨fun {m x} hx => ?_, fun {e a} _ x => ?_⟩, ?_⟩
  · rw [homD_apply, show m + -2 = m - 1 - 1 by ring]
    exact sub_mem (M.d_mem (hdeg hx)) (zsmul_mem (hdeg (M.d_mem hx)) _)
  · rw [Int.negOnePow_even _ ⟨-e, by ring⟩, Units.val_one, one_smul]
    simp only [homD_apply, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
      neg_smul, one_smul, sub_neg_eq_add]
    simp only [d_smul_twist, hψ, map_add, smul_add, δ.2.2.2, twist_twist,
      oddDerivations_twist δ, Twist.d_twist, neg_smul]
    abel
  · change homD M M (-2) _ = 0
    rw [show (-2 : ℤ) = -1 - 1 from rfl]
    exact homD_homD _ _ (-1) _

include hdeg hψ in
/-- A map from a semifree module carries the operator of a derivation to the commutator of the
differential with any operator over that derivation. -/
theorem homComp_chi (q : homCycles F.toDGModule M 0) :
    homComp (show (-2 : ℤ) + 0 = -2 by norm_num) (homClass q) (F.chi δ) =
      homComp (show (0 : ℤ) + -2 = -2 by norm_num)
        (homClass ⟨homD M M (-1) ψ, homD_mem_homCycles δ ψ hdeg hψ⟩) (homClass q) := by
  have hq : homD F.toDGModule M 0 q.1 = 0 := q.2.2
  rw [SemifreeModule.chi, homComp_homClass, homComp_homClass]
  refine (QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)).symm
  refine ⟨ψ.comp q.1 - q.1.comp (F.connection δ), ⟨fun {m x} hx => ?_, fun {e a} ha x => ?_⟩, ?_⟩
  · rw [show m + (-2 + 1) = m - 1 by ring]
    exact sub_mem (hdeg (homCycles_zero_mem q hx)) (homCycles_zero_mem q (F.connection_mem δ hx))
  · have hqs : ∀ {e : ℤ} {a : A.carrier}, a ∈ A.deg e → ∀ y, q.1 (a • y) = a • q.1 y := by
      intro e a ha y
      simpa using q.2.1.2 ha y
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      SemifreeModule.connection_smul, map_add, hqs ha, hψ, hqs (δ.2.1 ha), twist_apply ha,
      smul_assoc, map_zsmul, smul_sub]
    rw [show ((-2 + 1) * e).negOnePow = e.negOnePow by
      rw [show (-2 + 1) * e = -e by ring, Int.negOnePow_neg]]
    abel
  · rw [show (-2 : ℤ) + 1 = -1 by norm_num, map_sub]
    have h₁ := homD_comp (M := F.toDGModule) (P := M) (-1) 0 ψ q.1
    have h₂ := homD_comp (M := F.toDGModule) (P := M) 0 (-1) q.1 (F.connection δ)
    rw [hq, AddMonoidHom.comp_zero, smul_zero, add_zero, zero_add] at h₁
    rw [hq, AddMonoidHom.zero_comp, zero_add, add_zero, Int.negOnePow_zero, Units.val_one,
      one_smul] at h₂
    rw [h₁, h₂]
    rfl

end Comparison

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {F : SemifreeModule R.obj}
  {M : DGModule R.obj} (q : homCycles F.toDGModule M 0)

/-- Composition after `q` on the total module of endomorphisms. -/
noncomputable def totalPostcomp :
    DG.TotalHom F F →+ ⨁ n : ℤ, homHomology F.toDGModule M n :=
  DirectSum.toAddMonoid fun n => (DirectSum.of _ n).comp (homComp (add_zero n) (homClass q))

theorem totalPostcomp_of (n : ℤ) (y : homHomology F.toDGModule F.toDGModule n) :
    totalPostcomp q (DirectSum.of _ n y) =
      DirectSum.of _ n (homComp (add_zero n) (homClass q) y) :=
  DirectSum.toAddMonoid_of _ n y

/-- Composition after a quasi-isomorphism is injective on the total module. -/
theorem totalPostcomp_injective {q : homCycles F.toDGModule M 0} (hq : IsQuasiIsoMap q) :
    Function.Injective (totalPostcomp q) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => DFinsupp.ext fun n => ?_
  refine (F.homComp_bijective hq n).1 ?_
  rw [DFinsupp.zero_apply, map_zero]
  have h : ∀ w, DFunLike.coe (F := ⨁ n : ℤ, homHomology F.toDGModule M n) (totalPostcomp q w) n =
      homComp (add_zero n) (homClass q) (w n) := fun w => by
    induction w using DirectSum.induction_on with
    | zero => rw [map_zero, DFinsupp.zero_apply, DFinsupp.zero_apply, map_zero]
    | add a b ha hb =>
      rw [map_add, DFinsupp.add_apply, DFinsupp.add_apply, map_add, ha, hb]
    | of m y =>
      rw [totalPostcomp_of]
      rcases eq_or_ne m n with rfl | hmn
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hmn.symm, DirectSum.of_eq_of_ne _ _ _ hmn.symm, map_zero]
  rw [← h z, hz]
  rfl

/-- An element of the singularity ring is *realised* by an operator of the model when `q` carries
its action to the composition with that operator. -/
def IsRealised [Fact (IsSemifree R)] (x : DG.SingularityRing R) {d : ℤ} (Φ : homHomology M M d) :
    Prop :=
  ∀ (n l : ℤ) (h : n + d = l) (y : homHomology F.toDGModule F.toDGModule n),
    totalPostcomp q (x • DirectSum.of _ n y) =
      DirectSum.of (fun m => homHomology F.toDGModule M m) l
        (homComp h Φ (homComp (add_zero n) (homClass q) y))

variable {q}

/-- The image of a class in the total module is read in any index equal to its degree. -/
theorem of_homComp_eq {a b l l' : ℤ} (h : a + b = l) (h' : a + b = l') (g : homHomology M M b)
    (f : homHomology F.toDGModule M a) :
    DirectSum.of (fun m => homHomology F.toDGModule M m) l (homComp h g f) =
      DirectSum.of _ l' (homComp h' g f) := by
  obtain rfl : l = l' := h.symm.trans h'
  rfl

/-- A class of degree two is realised by the commutator of the differential with an operator over
its derivation. -/
theorem isRealised_ι [Fact (IsSemifree R)]
    (ξ : homCycles (DG.differentials R) (DGModule.self R.obj) (-1)) (ψ : M.carrier →+ M.carrier)
    (hdeg : ∀ {m : ℤ} {x : M.carrier}, x ∈ M.deg m → ψ x ∈ M.deg (m - 1))
    (hψ : ∀ (a : R.obj.carrier) (x : M.carrier),
      ψ (a • x) = (DG.derivationOfCycle ξ).1 a • x + twist R.obj a • ψ x) :
    IsRealised q (SymmetricAlgebra.ι _ _ (homClass ξ))
      (homClass ⟨homD M M (-1) ψ, homD_mem_homCycles (DG.derivationOfCycle ξ) ψ hdeg hψ⟩) := by
  intro n l h y
  rw [DG.ι_smul_of, totalPostcomp_of]
  obtain rfl : n - 2 = l := by omega
  refine congrArg (DirectSum.of _ _) ?_
  rw [← DG.contractAtiyah_natural (show n + -2 = n - 2 by omega) (show -2 + n = n - 2 by omega),
    DG.contractAtiyah_homClass,
    homComp_assoc (hbc := show (-2 : ℤ) + 0 = -2 by norm_num) (h' := show n + -2 = n - 2 by omega),
    homComp_chi (DG.derivationOfCycle ξ) F ψ hdeg hψ q,
    ← homComp_assoc (hab := add_zero n) (h := h)]

/-- Elements of degree zero are realised by their scalars. -/
theorem isRealised_algebraMap [Fact (IsSemifree R)] (a : CommDGAlgCat.zeroCycles R) :
    IsRealised q (algebraMap _ (DG.SingularityRing R) (CommDGAlgCat.toZeroHomology R a))
      (homClass (scalarCycle M a)) := by
  intro n l h y
  rw [DG.algebraMap_smul_of, totalPostcomp_of, DG.smul_homHomology]
  obtain rfl : n = l := by omega
  refine congrArg (DirectSum.of _ _) ?_
  rw [homComp_assoc (hbc := zero_add 0) (h' := add_zero n),
    DG.scalarCycle_comm a (homClass q), ← homComp_assoc (hab := add_zero n) (h := h)]

/-- Realisations add. -/
theorem IsRealised.add [Fact (IsSemifree R)] {x x' : DG.SingularityRing R} {d : ℤ}
    {Φ Φ' : homHomology M M d} (hx : IsRealised q x Φ) (hx' : IsRealised q x' Φ') :
    IsRealised q (x + x') (Φ + Φ') := by
  intro n l h y
  rw [add_smul, map_add, hx n l h y, hx' n l h y, map_add, AddMonoidHom.add_apply, map_add]

/-- Zero is realised by zero in every degree. -/
theorem isRealised_zero [Fact (IsSemifree R)] (d : ℤ) : IsRealised q (0 : DG.SingularityRing R)
    (0 : homHomology M M d) := by
  intro n l h y
  rw [zero_smul, map_zero, map_zero, AddMonoidHom.zero_apply, map_zero]

/-- If `q` is a quasi-isomorphism then realisations multiply: the operator of a product is the
composite of the operators. -/
theorem IsRealised.mul [Fact (IsSemifree R)] (hq : IsQuasiIsoMap q) {x x' : DG.SingularityRing R}
    {d d' e : ℤ} {Φ : homHomology M M d} {Φ' : homHomology M M d'} (he : d' + d = e)
    (hx : IsRealised q x Φ) (hx' : IsRealised q x' Φ') :
    IsRealised q (x * x') (homComp he Φ Φ') := by
  intro n l h y
  obtain ⟨z, hz⟩ := (F.homComp_bijective hq (n + d')).2
    (homComp rfl Φ' (homComp (add_zero n) (homClass q) y))
  have h' : x' • DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) n y =
      DirectSum.of _ (n + d') z := by
    refine totalPostcomp_injective hq ?_
    rw [hx' n (n + d') rfl y, totalPostcomp_of, hz]
  rw [mul_smul, h', hx (n + d') l (by omega) z, hz]
  exact congrArg (DirectSum.of _ _) (homComp_assoc rfl he (by omega) h _ _ _)

/-- What is realised by zero cuts out a closed set containing the singular support. -/
theorem mapSupport_subset_zeroLocus [Fact (IsSemifree R)] (hq : IsQuasiIsoMap q)
    {x : DG.SingularityRing R} {d : ℤ} (hx : IsRealised q x (0 : homHomology M M d)) :
    DG.mapSupport F ⊆ PrimeSpectrum.zeroLocus {x} := by
  intro p hp
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  by_contra hxp
  refine hxp (DG.mapSupport_subset_zeroLocus hp ?_)
  refine totalPostcomp_injective hq ?_
  rw [map_zero, hx 0 d (zero_add d), map_zero, AddMonoidHom.zero_apply, map_zero]

end DerivedGeometry.SupportConditions
