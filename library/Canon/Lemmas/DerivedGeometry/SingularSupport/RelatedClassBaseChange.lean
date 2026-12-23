import Canon.Lemmas.DerivedGeometry.DGHom.AtiyahDerivation
import Canon.Lemmas.DerivedGeometry.DGHom.Lifting
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.DegreeTwoClass
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.HomFlatBaseChange

/-!
# Related classes and base change of the Atiyah class

Let `φ : R → R'` be a map of commutative dg algebras and `ξ`, `ξ'` related classes of degree two.
Then the odd derivations of their cycles differ by the commutator of a derivation `η : R → R'` of
degree zero with the differential, so on a semifree module `F` the operator of `ξ'` on the base
change and the base change of the operator of `ξ` differ by the boundary of the map taking each
generator to `η` of its differential.

## Main results

* `DerivedGeometry.DG.baseChangeHomHomology_contractAtiyah`: the two operators agree.
-/

universe u

open CategoryTheory DerivedGeometry.DGModule DerivedGeometry.Twist

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k}

/-- A linear map of degree zero on the differentials, composed with the universal derivation,
satisfies the Leibniz rule. -/
theorem apply_universalDerivation_mul (φ : R ⟶ R') {h : (differentials R).carrier →+
      ((DGModule.self R'.obj).restrictScalars φ.hom).carrier}
    (hh : h ∈ gradedHom (differentials R) ((DGModule.self R'.obj).restrictScalars φ.hom) 0)
    (a b : R.obj.carrier) :
    let η : R.obj.carrier →+ R'.obj.carrier := h.comp (universalDerivation R)
    η (a * b) = η a * φ.hom.toAlgHom b + φ.hom.toAlgHom a * η b := by
  intro η
  induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]; abel
  | @homogeneous m a =>
    have hlin : ∀ (r : R.obj.carrier) (w : (differentials R).carrier),
        h (r • w) = (φ.hom.toAlgHom r * show R'.obj.carrier from h w : R'.obj.carrier) :=
      fun r w => by
      refine (map_smul_twist hh r w).trans ?_
      rw [show twistPow R.obj 0 r = r by
        induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | @homogeneous e r =>
          rw [twistPow_apply 0 r.2, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]]
      rfl
    have hη : η a ∈ R'.obj.deg m := by
      have h' := hh.1 (universalDerivation_mem a.2)
      rw [add_zero] at h'
      exact h'
    change h (universalDerivation R (a * b)) = _
    rw [universalDerivation_mul a.2, map_add]
    refine congrArg₂ (fun s t : R'.obj.carrier => s + t) ?_ (hlin _ _)
    refine (hlin _ _).trans ?_
    rw [SemifreeModule.twistPow_map]
    exact (Twist.mul_eq_twistPow_mul hη _).symm

variable [Fact (IsSemifree R')] [Fact (IsSemifree R)] {φ : R ⟶ R'} {ξ : DegreeTwoClass R}
  {ξ' : DegreeTwoClass R'}

/-- The base change of the operator of a class is the operator of a related class. -/
theorem baseChangeHomHomology_contractAtiyah (F : SemifreeModule R.obj)
    (hr : IsRelatedClass φ ξ ξ') :
    SemifreeModule.baseChangeHomHomology φ F F (-2) (contractAtiyah F ξ) =
      contractAtiyah (F.baseChange φ.hom) ξ' := by
  obtain ⟨f, f', rfl, rfl, _, ⟨h, hh, rfl⟩, e⟩ := exists_cycles_of_isRelatedClass φ hr
  rw [contractAtiyah_homClass, contractAtiyah_homClass]
  let δ := derivationOfCycle f
  let δ' := derivationOfCycle f'
  let ψ := φ.hom.toAlgHom
  let η : R.obj.carrier →+ R'.obj.carrier := h.comp (universalDerivation R)
  have h₀ : (-1 : ℤ) + 1 = 0 := rfl
  rw [h₀] at hh e
  have hηmem : ∀ {m : ℤ} {a : R.obj.carrier}, a ∈ R.obj.deg m → η a ∈ R'.obj.deg m :=
    fun {m a} ha => by
      have h' := hh.1 (universalDerivation_mem ha)
      rw [add_zero] at h'
      exact h'
  have hηt : ∀ a, η (twist R.obj a) = twist R'.obj (η a) := fun a => by
    induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | @homogeneous m a => rw [twist_apply a.2, twist_apply (hηmem a.2), map_zsmul]
  have hδ : ∀ a, δ'.1 (ψ a) = ψ (δ.1 a) - (R'.obj.d (η a) - η (R.obj.d a)) := fun a => by
    refine eq_sub_of_add_eq ((congrArg (δ'.1 (ψ a) + ·) ?_).trans (e a).symm)
    change R'.obj.d (η a) - η (R.obj.d a) =
      ((DGModule.self R'.obj).restrictScalars φ.hom).d (h (universalDerivation R a)) -
        ((0 : ℤ).negOnePow : ℤ) • h ((differentials R).d (universalDerivation R a))
    rw [← universalDerivation_d, Int.negOnePow_zero, Units.val_one, one_smul]
    rfl
  let F' := F.baseChange φ.hom
  let K : F'.toDGModule.carrier →+ F'.toDGModule.carrier :=
    F'.extendDeg (-1) fun i : F.basis =>
      ((F.differential i).mapRange η (map_zero η) : F.basis →₀ R'.obj.carrier)
  have hK : K ∈ gradedHom F'.toDGModule F'.toDGModule (-1) := F'.extendDeg_mem (-1) fun i j => by
    rw [show F'.degree i + -1 - F'.degree j = F.degree i - 1 - F.degree j from
      congrArg (· - F.degree j) (sub_eq_add_neg _ 1).symm]
    exact hηmem (F.differential_mem i j)
  have hodd : ∀ a : R'.obj.carrier, twistPow R'.obj (-1) a = twist R'.obj a := fun a => by
    induction a using DirectSum.Decomposition.inductionOn R'.obj.deg with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | @homogeneous m a => rw [twistPow_apply _ a.2, twist_apply a.2, neg_one_mul, Int.negOnePow_neg]
  let D : (F.basis →₀ R'.obj.carrier) →+ (F.basis →₀ R'.obj.carrier) :=
    SemifreeModule.extendD R'.obj F'.differential
  let K₀ : (F.basis →₀ R'.obj.carrier) →+ (F.basis →₀ R'.obj.carrier) := K
  have key : ∀ x : F.basis →₀ R.obj.carrier,
      D (x.mapRange η (map_zero η)) + K₀ (x.mapRange ψ (map_zero ψ)) =
        x.mapRange (fun a => R'.obj.d (η a) - η (R.obj.d a)) (by simp) +
          (SemifreeModule.extendD R.obj F.differential x).mapRange η (map_zero η) := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [Finsupp.mapRange_add (map_add η), Finsupp.mapRange_add (map_add ψ), map_add, map_add,
        add_add_add_comm, hx, hy, Finsupp.mapRange_add (fun a b => by simp only [map_add]; abel),
        map_add, Finsupp.mapRange_add (map_add η), add_add_add_comm]
    | single i a =>
      refine Finsupp.ext fun j => ?_
      simp only [Finsupp.mapRange_single]
      rw [show K₀ (Finsupp.single i (ψ a)) = twistPow R'.obj (-1) (ψ a) •
        ((F.differential i).mapRange η (map_zero η) : F.basis →₀ R'.obj.carrier) from
          SemifreeModule.extendDeg_single (F := F') (-1) _ i (ψ a),
        show D (Finsupp.single i (η a)) = _ from SemifreeModule.extendD_single _ i (η a),
        SemifreeModule.extendD_single, hodd]
      change (Finsupp.single i (R'.obj.d (η a)) j + twist R'.obj (η a) * ψ (F.differential i j)) +
          twist R'.obj (ψ a) * η (F.differential i j) =
        Finsupp.single i (R'.obj.d (η a) - η (R.obj.d a)) j +
          η (Finsupp.single i (R.obj.d a) j + twist R.obj a * F.differential i j)
      rw [map_add, show η (twist R.obj a * F.differential i j) = _ from
        apply_universalDerivation_mul φ hh (twist R.obj a) (F.differential i j), Finsupp.single_sub,
        Finsupp.sub_apply, show η (Finsupp.single i (R.obj.d a) j) =
          Finsupp.single i (η (R.obj.d a)) j by
        rw [← Finsupp.mapRange_apply (f := η) (hf := map_zero η), Finsupp.mapRange_single],
        show η (twist R.obj a) = twist R'.obj (η a) from hηt a,
        show ψ (twist R.obj a) = twist R'.obj (ψ a) from Twist.map_twist φ.hom a]
      change _ = _ + (_ + (_ + twist R'.obj (ψ a) * η (F.differential i j)))
      abel
  refine (QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2 ?_))
  refine ⟨K, hK, ?_⟩
  let H : F'.toDGModule.carrier →+ F'.toDGModule.carrier :=
    SemifreeModule.homBaseChange (F := F) (G := F) φ.hom (-2) (F.chiMap δ)
  change homD F'.toDGModule F'.toDGModule (-1) K = H - F'.chiMap δ'
  have hc : H ∈ gradedHom F'.toDGModule F'.toDGModule (-2) :=
    SemifreeModule.homBaseChange_mem (F := F) (G := F) (φ := φ.hom) (F.chiMap_mem δ).1
  refine F'.gradedHom_ext (by simpa using homD_mem _ _ hK) (sub_mem hc (F'.chiMap_mem δ').1)
    fun i => ?_
  have hgen : F'.toDGModule.d (F'.gen i).val =
      ((F.differential i).mapRange ψ (map_zero ψ) : F.basis →₀ R'.obj.carrier) :=
    SemifreeModule.d_gen F' i
  have hgen₀ : F.toDGModule.d (F.gen i).val = F.differential i := SemifreeModule.d_gen F i
  have h₁ : H (F'.gen i).val =
        ((F.differential i).mapRange δ.1 (map_zero _)).mapRange ψ (map_zero ψ) := by
    refine Eq.trans ?_ ((SemifreeModule.homBaseChange_toBaseChange (φ := φ.hom) (F.chiMap_mem δ).1
      (Finsupp.single i 1)).trans ?_)
    · refine congrArg (SemifreeModule.homBaseChange (F := F) (G := F) φ.hom (-2) (F.chiMap δ)) ?_
      exact ((Finsupp.mapRange_single (hf := map_zero ψ) ..).trans
        (congrArg (Finsupp.single i) (map_one ψ))).symm
    · refine congrArg (F.toBaseChange φ.hom) ((F.chiMap_gen δ i).trans ?_)
      rw [hgen₀]
      rfl
  rw [AddMonoidHom.sub_apply, h₁, F'.chiMap_gen δ' i, hgen]
  change F'.toDGModule.d (K (F'.gen i).val) -
    ((-1 : ℤ).negOnePow : ℤ) • K (F'.toDGModule.d (F'.gen i).val) = _
  have hKg : K (F'.gen i).val =
      ((F.differential i).mapRange η (map_zero η) : F.basis →₀ R'.obj.carrier) :=
    SemifreeModule.extendDeg_gen (F := F') (-1) _ i
  rw [hgen, hKg, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul,
    one_smul, sub_neg_eq_add]
  refine (key (F.differential i)).trans ?_
  rw [F.differential_sq i, Finsupp.mapRange_zero, add_zero]
  refine Finsupp.ext fun j => ?_
  change R'.obj.d (η (F.differential i j)) - η (R.obj.d (F.differential i j)) =
    ψ (δ.1 (F.differential i j)) - δ'.1 (ψ (F.differential i j))
  rw [hδ, sub_sub_cancel]

end DerivedGeometry.DG
