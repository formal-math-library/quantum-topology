/-
Automorphism groups of the double cosets of a unipotent group on two charts are unipotent.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.AutFunctor
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalCospan
import Canon.Lemmas.ClassicalLanglands.SquareRoot.Limit
import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.RingTheory.HopfAlgebra.Radical
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic

/-!
# Unipotent automorphism groups of double cosets on two charts

An automorphism of an object over the field of the cospan `N(R₀ ⊗ A) → N(R ⊗ A) ← N(R₁ ⊗ A)` of a
positively graded group `N` is a pair of points on the charts. The values on the graded functions
of the universal automorphism have their coefficients along bases of `R₀` and `R₁` generating the
functions on the automorphism group, and right translation by a point changes such a value by
terms of lower degree. So every point of the automorphism group is unipotent.

## Main results

* `BunUnipotent.isUnipotentPoint_chartCospan`: the statement for a positively graded group.
* `HopfAlgebra.BorelTorus.isUnipotentPoint_radicalCospan`: the case of the unipotent radical.
-/

noncomputable section

universe u v w

open CategoryTheory TensorProduct

namespace AlgHom

variable {k : Type u} [CommRing k] {B : Type v} [CommRing B] [Algebra k B]

/-- The elements killed by a power of `ρ - 1` form a subalgebra. -/
def unipotentPart (ρ : B →ₐ[k] B) : Subalgebra k B where
  carrier := {b | ∃ n : ℕ, ((ρ.toLinearMap - 1) ^ n) b = 0}
  algebraMap_mem' c := ⟨1, by rw [pow_one, HopfPoint.sub_one_apply, ρ.commutes, sub_self]⟩
  add_mem' := fun ⟨n, hn⟩ ⟨m, hm⟩ => ⟨max n m, by
    rw [map_add, HopfPoint.pow_sub_one_eq_zero_of_le ρ hn (le_max_left _ _),
      HopfPoint.pow_sub_one_eq_zero_of_le ρ hm (le_max_right _ _), add_zero]⟩
  mul_mem' := fun ⟨n, hn⟩ ⟨m, hm⟩ =>
    ⟨n + m, HopfPoint.pow_sub_one_mul_eq_zero ρ _ _ _ n m le_rfl hn hm⟩

/-- Membership in the unipotent part. -/
theorem mem_unipotentPart {ρ : B →ₐ[k] B} {b : B} :
    b ∈ ρ.unipotentPart ↔ ∃ n : ℕ, ((ρ.toLinearMap - 1) ^ n) b = 0 := Iff.rfl

/-- An element moved by an element of the unipotent part is in it. -/
theorem mem_unipotentPart_of_sub_mem {ρ : B →ₐ[k] B} {b : B} (h : ρ b - b ∈ ρ.unipotentPart) :
    b ∈ ρ.unipotentPart := by
  obtain ⟨n, hn⟩ := mem_unipotentPart.mp h
  exact mem_unipotentPart.mpr ⟨n + 1, by
    rw [pow_succ, Module.End.mul_apply, HopfPoint.sub_one_apply, hn]⟩

/-- A fixed element is in the unipotent part. -/
theorem mem_unipotentPart_of_eq {ρ : B →ₐ[k] B} {b : B} (h : ρ b = b) : b ∈ ρ.unipotentPart :=
  mem_unipotentPart.mpr ⟨1, by rw [pow_one, HopfPoint.sub_one_apply, h, sub_self]⟩

/-- A linear map intertwining two endomorphisms preserves the unipotent parts. -/
theorem map_mem_unipotentPart {B' : Type*} [CommRing B'] [Algebra k B'] {ρ : B →ₐ[k] B}
    {ρ' : B' →ₐ[k] B'} (f : B →ₗ[k] B') (hf : ∀ b, f (ρ b) = ρ' (f b)) {b : B}
    (hb : b ∈ ρ.unipotentPart) : f b ∈ ρ'.unipotentPart := by
  obtain ⟨n, hn⟩ := mem_unipotentPart.mp hb
  have key : ∀ (j : ℕ) (c : B),
      ((ρ'.toLinearMap - 1) ^ j) (f c) = f (((ρ.toLinearMap - 1) ^ j) c) := fun j => by
    induction j with
    | zero => intro c; simp
    | succ j ih =>
      intro c
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, HopfPoint.sub_one_apply,
        HopfPoint.sub_one_apply, ← hf, ← map_sub, ih]
  exact mem_unipotentPart.mpr ⟨n, by rw [key, hn, map_zero]⟩

end AlgHom

namespace PositiveGradedBialgebra

open HopfAlgebra

variable {k : Type*} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜]
  {R : Type*} [CommRing R] [Algebra k R]

/-- If `S` carries a point to its product with a point that `S` fixes, then the values of the
point lie in the unipotent part of `S`. -/
theorem pointHom_mem_unipotentPart (hA : IsPositiveGrading deg 𝒜) (S : R →ₐ[k] R)
    (g g' : Points k H R) (hS : pointsMap k H S g = g * g')
    (hg' : ∀ y, S (pointHom g' y) = pointHom g' y) (y : H) :
    pointHom g y ∈ S.unipotentPart := by
  suffices key : ∀ (n : ℕ) (x : X), (deg x).toNat = n → ∀ y ∈ 𝒜 x,
      pointHom g y ∈ S.unipotentPart by
    induction y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rw [map_zero]; exact zero_mem _
    | homogeneous y => exact key _ _ rfl _ y.2
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn y hy
    by_cases hx : x = 0
    · subst hx
      obtain ⟨c, rfl⟩ := Submodule.mem_one.mp (hA.zero_le hy)
      rw [AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ c
    refine AlgHom.mem_unipotentPart_of_sub_mem ?_
    have e : S (pointHom g y) = pointHom (g * g') y := by rw [← hS]; rfl
    let L : H ⊗[k] H →ₐ[k] R :=
      Algebra.TensorProduct.lift (pointHom g) (pointHom g') fun _ _ => Commute.all _ _
    have hlow : ∀ s ∈ reducedTensorSpan 𝒜 x, L s ∈ S.unipotentPart := by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem s hs =>
        obtain ⟨y₁, y₂, hsum, h₁, h₂, a, ha, b, hb, rfl⟩ := hs
        by_cases ha0 : a = 0
        · rw [ha0, TensorProduct.zero_tmul, map_zero]; exact zero_mem _
        by_cases hb0 : b = 0
        · rw [hb0, TensorProduct.tmul_zero, map_zero]; exact zero_mem _
        have := hA.deg_pos h₁ ha ha0
        have := hA.deg_pos h₂ hb hb0
        have hdeg : deg x = deg y₁ + deg y₂ := by rw [← hsum, map_add]
        rw [show L (a ⊗ₜ[k] b) = pointHom g a * pointHom g' b from
          Algebra.TensorProduct.lift_tmul ..]
        exact mul_mem (ih _ (by omega) y₁ rfl a ha) (AlgHom.mem_unipotentPart_of_eq (hg' b))
      | zero => rw [map_zero]; exact zero_mem _
      | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
      | smul c s _ hs => rw [map_smul]; exact Subalgebra.smul_mem _ hs c
    have hd : S (pointHom g y) - pointHom g y =
        pointHom g' y + L (Coalgebra.comul y - (1 ⊗ₜ[k] y + y ⊗ₜ[k] 1)) := by
      have hL : L (1 ⊗ₜ[k] y + y ⊗ₜ[k] 1) = pointHom g' y + pointHom g y := by simp [L]
      rw [e, pointHom_mul, map_sub, hL]
      abel
    rw [hd]
    exact add_mem (AlgHom.mem_unipotentPart_of_eq (hg' y))
      (hlow _ (hA.comul_sub_mem hx hy))

end PositiveGradedBialgebra

namespace CommAlgCat.UniversalPoint

variable {k : Type u} [Field k] {Γ : CommAlgCat.{u} k ⥤ GrpCat.{u}} {A : Type u} [CommRing A]
  [Algebra k A] (U : UniversalPoint Γ A)

/-- Right translation by a point multiplies the universal element by the value of the point. -/
theorem value_rightTranslation (h : A →ₐ[k] k) : letI := U.hopfAlgebra
    U.value (HopfAlgebra.rightTranslation k h) =
      U.point * U.value ((Algebra.ofId k A).comp h) := by
  let := U.hopfAlgebra
  let g : A ⊗[k] A →ₐ[k] A := (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) h)
  have e : HopfAlgebra.rightTranslation k h = g.comp U.comul := rfl
  have h₁ : g.comp Algebra.TensorProduct.includeLeft = AlgHom.id k A := by
    ext a; simp [g]
  have h₂ : g.comp Algebra.TensorProduct.includeRight = (Algebra.ofId k A).comp h := by
    ext a; simp [g, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  rw [e, U.value_comp_comul, h₁, h₂, U.value_id]

end CommAlgCat.UniversalPoint

namespace BunUnipotent

open HopfAlgebra PositiveGradedBialgebra

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A]
  [Algebra k A]

/-- An element of `R ⊗ A` whose coefficients along a basis of `R` lie in a subalgebra `A'` comes
from `R ⊗ A'`. -/
theorem mem_range_map_val {ι : Type*} [DecidableEq ι] (b : Module.Basis ι k R) (A' : Subalgebra k A)
    {z : R ⊗[k] A} (hz : ∀ i, TensorProduct.equivFinsuppOfBasisLeft b z i ∈ A') :
    z ∈ (Algebra.TensorProduct.map (AlgHom.id k R) A'.val).range := by
  rw [← (TensorProduct.equivFinsuppOfBasisLeft (N := A) b).symm_apply_apply z,
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  exact Subalgebra.sum_mem _ fun i _ =>
    ⟨b i ⊗ₜ[k] ⟨_, hz i⟩, Algebra.TensorProduct.map_tmul _ _ _ _⟩

/-- The coefficients of a point with values in `R ⊗ A` that `T` translates by a constant point lie
in the unipotent part of `T`, so the point is defined over it. -/
theorem exists_point_unipotentPart {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
    [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜]
    (hA : IsPositiveGrading deg 𝒜) (T : A →ₐ[k] A) (h : A →ₐ[k] k) (g : Points k H (R ⊗[k] A))
    (hT : pointsMap k H (Algebra.TensorProduct.map (AlgHom.id k R) T) g =
      g * pointsMap k H
        (Algebra.TensorProduct.map (AlgHom.id k R) ((Algebra.ofId k A).comp h)) g) :
    ∃ g₀ : Points k H (R ⊗[k] T.unipotentPart),
      pointsMap k H (Algebra.TensorProduct.map (AlgHom.id k R) T.unipotentPart.val) g₀ = g := by
  classical
  set A' := T.unipotentPart
  let S := Algebra.TensorProduct.map (AlgHom.id k R) T
  let c := Algebra.TensorProduct.map (AlgHom.id k R) ((Algebra.ofId k A).comp h)
  have hSc : S.comp c = c := by
    refine Algebra.TensorProduct.ext' fun r a => ?_
    simp [S, c, Algebra.ofId_apply]
  let b := Module.Free.chooseBasis k R
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := A) b
  have he : ∀ i z, e (S z) i = T (e z i) := by
    intro i z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r a =>
      simp only [S, e, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
    | add x y hx hy => simp [map_add, hx, hy]
  have hmem : ∀ y, pointHom g y ∈
      (Algebra.TensorProduct.map (AlgHom.id k R) A'.val).range := fun y => by
    refine mem_range_map_val b A' fun i => ?_
    exact AlgHom.map_mem_unipotentPart ((Finsupp.lapply i) ∘ₗ e.toLinearMap)
      (fun z => he i z)
      (pointHom_mem_unipotentPart hA S g _ hT (fun y => DFunLike.congr_fun hSc (pointHom g y)) y)
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k R) A'.val) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := R) A'.val.toLinearMap
      Subtype.val_injective
  let f := (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.comp ((pointHom g).codRestrict _ hmem)
  have hf : (Algebra.TensorProduct.map (AlgHom.id k R) A'.val).comp f = pointHom g :=
    AlgHom.ext fun y =>
      congrArg Subtype.val ((AlgEquiv.ofInjective _ hinj).apply_symm_apply _)
  exact ⟨Points.ofAlgHom k H f, Units.ext (WithConv.ofConv_injective (AlgHom.ext fun y =>
    (DFunLike.congr_fun hf y)))⟩

/-- If the universal automorphism is defined over the elements that translation by a point moves
nilpotently, then the point is unipotent. -/
theorem Cospan.isUnipotentPoint_of_descends {d : Cospan k}
    {g : d.M.obj (CommAlgCat.of k k)} (U : CommAlgCat.UniversalPoint (d.autFunctor g) A)
    (h : A →ₐ[k] k) (A' : Subalgebra k A)
    (hA' : letI := U.hopfAlgebra; A' ≤ (HopfAlgebra.rightTranslation k h).unipotentPart)
    (hinj : Function.Injective (d.M.map (CommAlgCat.ofHom A'.val)))
    (p : d.pairs.obj (CommAlgCat.of k A'))
    (hp : d.pairs.map (CommAlgCat.ofHom A'.val) p = U.point.1) :
    letI := U.hopfAlgebra
    HopfAlgebra.IsUnipotentPoint k h := by
  let := U.hopfAlgebra
  have hmem : p ∈ d.autGroup g (CommAlgCat.of k A') := by
    refine hinj ?_
    rw [map_mul, map_mul, ← app_map, ← app_map, map_baseChange]
    have e := U.point.2
    rw [← hp] at e
    exact e
  obtain ⟨f, hf⟩ := (U.bijective (CommAlgCat.of k A')).2 ⟨p, hmem⟩
  have hid : A'.val.comp f.hom = AlgHom.id k A := U.value_injective (by
    rw [U.value_comp, U.value_id]
    exact (congrArg ((d.autFunctor g).map (CommAlgCat.ofHom A'.val)) hf).trans (Subtype.ext hp))
  intro a
  have e : (f.hom a : A) = a := DFunLike.congr_fun hid a
  have ha := hA' (f.hom a).2
  rw [e] at ha
  exact ha

section Chart

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [DecidableEq X]
  {deg : X →+ ℤ} {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜] {R₀ R₁ R' : CommAlgCat.{u} k}

/-- **The automorphism groups of double cosets of a positively graded group on two charts are
unipotent.** -/
theorem isUnipotentPoint_chartCospan (hA : IsPositiveGrading deg 𝒜) (a₀ : R₀ ⟶ R') (a₁ : R₁ ⟶ R')
    (τ : chartFunctor R' ⋙ pointsFunctor k H ⟶ chartFunctor R' ⋙ pointsFunctor k H)
    (g : (chartCospan (pointsFunctor k H) a₀ a₁ τ).M.obj (CommAlgCat.of k k))
    (U : CommAlgCat.UniversalPoint ((chartCospan (pointsFunctor k H) a₀ a₁ τ).autFunctor g) A)
    (h : A →ₐ[k] k) :
    letI := U.hopfAlgebra
    HopfAlgebra.IsUnipotentPoint k h := by
  let := U.hopfAlgebra
  let T : A →ₐ[k] A := rightTranslation k h
  have hv := congrArg Subtype.val (U.value_rightTranslation h)
  obtain ⟨l, hl⟩ := exists_point_unipotentPart (R := R₀) hA T h U.point.1.1
    (congrArg Prod.fst hv)
  obtain ⟨r, hr⟩ := exists_point_unipotentPart (R := R₁) hA T h U.point.1.2
    (congrArg Prod.snd hv)
  exact Cospan.isUnipotentPoint_of_descends U h T.unipotentPart le_rfl
    (pointsMap_injective (Module.Flat.lTensor_preserves_injective_linearMap (M := R')
      T.unipotentPart.val.toLinearMap Subtype.val_injective))
    (l, r) (Prod.ext hl hr)

end Chart

end BunUnipotent

namespace HopfAlgebra.BorelTorus

open PositiveGradedBialgebra BunUnipotent

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (P : BorelTorus k H X) [P.radical.IsHopfIdeal k]

/-- The automorphism groups of double cosets of the unipotent radical on two charts are
unipotent. -/
theorem isUnipotentPoint_radicalCospan (hH : IsReductive k (A := H)) {R₀ R₁ R : CommAlgCat.{u} k}
    (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) (t : Multiplicative X →* R)
    (g : (P.radicalCospan a₀ a₁ t).M.obj (CommAlgCat.of k k)) {A : Type u} [CommRing A]
    [Algebra k A] (U : CommAlgCat.UniversalPoint ((P.radicalCospan a₀ a₁ t).autFunctor g) A)
    (h : A →ₐ[k] k) :
    letI := U.hopfAlgebra
    HopfAlgebra.IsUnipotentPoint k h := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  exact isUnipotentPoint_chartCospan hA a₀ a₁ (P.radicalTwist t) g U h

end HopfAlgebra.BorelTorus
