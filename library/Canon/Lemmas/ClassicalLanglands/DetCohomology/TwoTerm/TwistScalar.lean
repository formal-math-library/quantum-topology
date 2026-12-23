import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Line
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Twist
import Mathlib.LinearAlgebra.Determinant

/-!
# The scalar of a twist in given bases

For an inclusion of two-term complexes whose cokernel has its cohomology identified with a module
`T` in degree `0`, resolutions `a` and `b` of the two complexes and a basis of `T` determine a
scalar: the determinant from the extension of `a` along lifts of the basis to `b`. It is a unit,
does not depend on the lifts, and transforms by the transition scalars of the resolutions and by
the determinant of the change of basis.

## Main statements

* `DetCohomology.Inclusion.Classes.exists_framing`: lifts of a basis.
* `DetCohomology.Inclusion.Classes.twistScalar_eq`: any lifts compute the scalar.
* `DetCohomology.Inclusion.Classes.twistScalar_change`: the transformation law.
-/

open Matrix Module

namespace DetCohomology

universe u v

variable {R : Type u} [CommRing R] {M₀ M₁ N₀ N₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁}

namespace Inclusion

/-- An identification of the cohomology of the cokernel in degree `0` with `T`: a surjection from
the elements whose differential comes from the subcomplex, with kernel the subcomplex. -/
structure Classes (I : Inclusion d d') (T : Type*) [AddCommGroup T] [Module R T] where
  /-- The class of an element. -/
  cls : Submodule.comap d' (LinearMap.range I.i₁) →ₗ[R] T
  surjective : Function.Surjective cls
  ker : ∀ x, cls x = 0 ↔ ↑x ∈ LinearMap.range I.i₀

namespace Classes

variable {I : Inclusion d d'} {T : Type*} [AddCommGroup T] [Module R T] (P : Classes I T)
  {a a' : Res d} {n : ℕ}

/-- A framing lifts the family `β` of classes. -/
def IsFramingOf (β : Fin n → T) (F : Framing I a.1 n) : Prop :=
  ∀ j, ∃ h : F.τ j ∈ Submodule.comap d' (LinearMap.range I.i₁), P.cls ⟨F.τ j, h⟩ = β j

/-- The class of an element of the subcomplex vanishes. -/
theorem cls_i₀ (z : M₀) (h : I.i₀ z ∈ Submodule.comap d' (LinearMap.range I.i₁)) :
    P.cls ⟨I.i₀ z, h⟩ = 0 :=
  (P.ker _).2 ⟨z, rfl⟩

/-- Elements with the same class differ by an element of the subcomplex. -/
theorem exists_eq_add {x y : Submodule.comap d' (LinearMap.range I.i₁)}
    (h : P.cls x = P.cls y) : ∃ z, (x : N₀) = y + I.i₀ z := by
  obtain ⟨z, hz⟩ := (P.ker (x - y)).1 (by rw [map_sub, h, sub_self])
  exact ⟨z, by rw [hz, Submodule.coe_sub, add_sub_cancel]⟩

/-- Lifts of a basis of classes, whose differentials are written through an approximation, form a
framing. -/
theorem exists_framing_of_lifts {a : Approx d} (β : Basis (Fin n) R T)
    (τ : Fin n → Submodule.comap d' (LinearMap.range I.i₁)) (hcls : ∀ j, P.cls (τ j) = β j)
    (e : Matrix (Fin a.cx.rk₁) (Fin n) R)
    (he : ∀ j, d' (τ j : N₀) = I.i₁ (a.ψ₁ (e *ᵥ Pi.single j 1))) :
    ∃ F : Framing I a n, (∀ j, F.τ j = τ j) ∧ F.e = e := by
  have hc : ∀ c : Fin n → R,
      ofColumns (fun j => (τ j : N₀)) c = ((∑ j, c j • τ j) : _) := fun c => by
    simp [ofColumns, Basis.constr_apply_fintype]
  have hsum : ∀ c : Fin n → R, P.cls (∑ j, c j • τ j) = ∑ j, c j • β j := fun c => by
    simp [hcls]
  refine ⟨⟨fun j => τ j, e, he, fun z l hz => ?_, fun c z hz => ?_⟩, fun j => rfl, rfl⟩
  · let z' : Submodule.comap d' (LinearMap.range I.i₁) := ⟨z, ⟨l, hz.symm⟩⟩
    obtain ⟨w, hw⟩ := P.exists_eq_add (x := z')
      (y := ∑ j, β.repr (P.cls z') j • τ j) (by rw [hsum, β.sum_repr])
    exact ⟨fun j => β.repr (P.cls z') j, w, by rw [hc]; exact hw⟩
  · have h0 : P.cls (∑ j, c j • τ j) = 0 := (P.ker _).2 ⟨z, by rw [← hz, hc]⟩
    rw [hsum] at h0
    exact funext (Fintype.linearIndependent_iff.1 β.linearIndependent c h0)

/-- A basis of classes has lifts forming a framing over any resolution. -/
theorem exists_framing (a : Res d) (β : Basis (Fin n) R T) :
    ∃ F : Framing I a.1 n, P.IsFramingOf β F := by
  choose x hx using fun j => P.surjective (β j)
  choose m hm using fun j => (x j).2
  choose y k hyk using fun j => a.2.surj₁ (m j)
  have hτ : ∀ j, d' ((x j : N₀) - I.i₀ (k j)) = I.i₁ (a.1.ψ₁ (y j)) := fun j => by
    rw [map_sub, I.comm, ← hm j, ← map_sub, hyk, add_sub_cancel_right]
  let τ : Fin n → Submodule.comap d' (LinearMap.range I.i₁) := fun j =>
    ⟨(x j : N₀) - I.i₀ (k j), ⟨_, (hτ j).symm⟩⟩
  have hcls : ∀ j, P.cls (τ j) = β j := fun j => by
    have hk : I.i₀ (k j) ∈ Submodule.comap d' (LinearMap.range I.i₁) :=
      ⟨d (k j), (I.comm _).symm⟩
    rw [← hx j, show τ j = x j - ⟨_, hk⟩ from Subtype.ext rfl, map_sub, P.cls_i₀, sub_zero]
  obtain ⟨F, hF, -⟩ := P.exists_framing_of_lifts (a := a.1) β τ hcls (Matrix.of fun i j => y j i)
    fun j => by
      show d' ((x j : N₀) - I.i₀ (k j)) = _
      rw [hτ]
      congr 2
      ext i
      simp
  refine ⟨F, fun j => ?_⟩
  rw [hF]
  exact ⟨(τ j).2, hcls j⟩

variable {a a' : Res d}

/-- Framings of two bases differ by the change of basis. -/
theorem exists_change {β β' : Basis (Fin n) R T} {F : Framing I a.1 n} {G : Framing I a'.1 n}
    (hF : P.IsFramingOf β F) (hG : P.IsFramingOf β' G) (j : Fin n) :
    ∃ z, F.τ j = ofColumns G.τ (β'.toMatrix β *ᵥ Pi.single j 1) + I.i₀ z := by
  choose hFm hFc using hF
  choose hGm hGc using hG
  let y : Fin n → Submodule.comap d' (LinearMap.range I.i₁) := fun i => ⟨G.τ i, hGm i⟩
  obtain ⟨z, hz⟩ := P.exists_eq_add (x := ⟨F.τ j, hFm j⟩)
    (y := ∑ i, β'.toMatrix β i j • y i) (by
      simp only [y, map_sum, map_smul, hFc, hGc]
      exact (β'.sum_toMatrix_smul_self β j).symm)
  refine ⟨z, hz.trans ?_⟩
  simp [y, ofColumns, Basis.constr_apply_fintype]

/-- The scalar of the twist in the resolutions `a`, `b` and the basis `β`. -/
noncomputable def twistScalar (a : Res d) (b : Res d') (β : Basis (Fin n) R T) : R :=
  TwoTerm.Hom.extSign a.1.cx (TwoTerm.degreeZero R n) *
    transition ⟨(P.exists_framing a β).choose.approx,
      (P.exists_framing a β).choose.isQuis_approx a.2⟩ b

/-- Two framings are compared by the transition scalar of their resolutions and the change of
basis. -/
theorem transition_approx_eq (b : Res d') {β β' : Basis (Fin n) R T} {F : Framing I a.1 n}
    {G : Framing I a'.1 n} (hF : P.IsFramingOf β F) (hG : P.IsFramingOf β' G) :
    TwoTerm.Hom.extSign a.1.cx (TwoTerm.degreeZero R n) *
        transition ⟨F.approx, F.isQuis_approx a.2⟩ b =
      transition a a' * β'.det β * (TwoTerm.Hom.extSign a'.1.cx (TwoTerm.degreeZero R n) *
        transition ⟨G.approx, G.isQuis_approx a'.2⟩ b) := by
  obtain ⟨f, h, hf⟩ := Approx.exists_lift a.1 a'.1 a'.2
  obtain ⟨T', k, hT⟩ := Approx.exists_lift F.approx G.approx (G.isQuis_approx a'.2)
  have hu : IsUnit (β'.toMatrix β).det := by rw [← Basis.det_apply]; exact β'.isUnit_det β
  have e := F.det_lift G a.2 a'.2 hf (P.exists_change hF hG) hu hT
  rw [det_eq_transition hf, det_eq_transition (a := ⟨F.approx, F.isQuis_approx a.2⟩)
    (b := ⟨G.approx, G.isQuis_approx a'.2⟩) hT, ← Basis.det_apply] at e
  have hs : ∀ C D : TwoTerm R, TwoTerm.Hom.extSign C D * TwoTerm.Hom.extSign C D = 1 := fun C D => by
    simp [TwoTerm.Hom.extSign, ← pow_add]
  rw [← transition_mul ⟨F.approx, F.isQuis_approx a.2⟩ ⟨G.approx, G.isQuis_approx a'.2⟩ b,
    ← e]
  linear_combination (-(TwoTerm.Hom.extSign a.1.cx (TwoTerm.degreeZero R n) *
    transition ⟨F.approx, F.isQuis_approx a.2⟩ ⟨G.approx, G.isQuis_approx a'.2⟩ *
    transition ⟨G.approx, G.isQuis_approx a'.2⟩ b)) * hs a'.1.cx (TwoTerm.degreeZero R n)

/-- Any framing of the basis computes the scalar. -/
theorem twistScalar_eq (b : Res d') {β : Basis (Fin n) R T} {F : Framing I a.1 n}
    (hF : P.IsFramingOf β F) :
    P.twistScalar a b β = TwoTerm.Hom.extSign a.1.cx (TwoTerm.degreeZero R n) *
      transition ⟨F.approx, F.isQuis_approx a.2⟩ b := by
  rw [twistScalar, P.transition_approx_eq b (P.exists_framing a β).choose_spec hF, transition_self,
    β.det_self, mul_one, one_mul]

/-- The scalar transforms by the transition scalars and the determinant of the change of basis. -/
theorem twistScalar_change (a a' : Res d) (b b' : Res d') (β β' : Basis (Fin n) R T) :
    P.twistScalar a b β =
      transition a a' * β'.det β * P.twistScalar a' b' β' * transition b' b := by
  obtain ⟨F, hF⟩ := P.exists_framing a β
  obtain ⟨G, hG⟩ := P.exists_framing a' β'
  rw [P.twistScalar_eq b hF, P.twistScalar_eq b' hG, P.transition_approx_eq b hF hG,
    ← transition_mul ⟨G.approx, G.isQuis_approx a'.2⟩ b' b]
  ring

/-- The scalar is a unit. -/
theorem isUnit_twistScalar (a : Res d) (b : Res d') (β : Basis (Fin n) R T) :
    IsUnit (P.twistScalar a b β) :=
  ((isUnit_one.neg).pow _).mul (isUnit_transition _ _)

end Classes

end Inclusion

end DetCohomology
