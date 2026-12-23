import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Canon.Lemmas.ClassicalLanglands.BunG.Family

/-!
# Presentations of families of torsors on two charts

Torsor algebras under an affine group of finite type are of finite type over their bases, so a
family of torsors on two charts is described by generators, their relations and the values of the
coaction and of the restrictions on the generators.  Families with one such description are
isomorphic, and the descriptions form a set in the universe of the parameter ring.

## Main definitions

* `ClassicalLanglands.BunG.FamilyCode`: generators, relations and values on generators.

## Main results

* `ClassicalLanglands.BunG.FamilyCode.exists_presents`: every family has a description.
* `ClassicalLanglands.BunG.FamilyCode.nonempty_hom`: it determines the family.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]

/-- Relations `I` and values `c` of the coaction present the torsor by the generators `π`. -/
def Presents {m : ℕ} (I : Ideal (MvPolynomial (Fin m) B))
    (c : Fin m → MvPolynomial (Fin m) B ⊗[k] H) (P : AffineTorsor k H B)
    (π : MvPolynomial (Fin m) B →ₐ[B] P.A) : Prop :=
  Function.Surjective π ∧ RingHom.ker π = I ∧
    ∀ i, P.coaction.coact (π (MvPolynomial.X i)) =
      Algebra.TensorProduct.map (π.restrictScalars k) (AlgHom.id k H) (c i)

/-- Every torsor has a presentation. -/
theorem exists_presents [Algebra.FinitePresentation k H] (P : AffineTorsor k H B) :
    ∃ (m : ℕ) (I : Ideal (MvPolynomial (Fin m) B)) (c : Fin m → MvPolynomial (Fin m) B ⊗[k] H)
      (π : MvPolynomial (Fin m) B →ₐ[B] P.A), Presents I c P π := by
  have := P.isTorsor.finitePresentation
  obtain ⟨m, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType B P.A)
  have hs : Function.Surjective
      (Algebra.TensorProduct.map (π.restrictScalars k) (AlgHom.id k H)) :=
    TensorProduct.map_surjective hπ Function.surjective_id
  choose c hc using fun i ↦ hs (P.coaction.coact (π (MvPolynomial.X i)))
  exact ⟨m, _, c, π, hπ, rfl, fun i ↦ (hc i).symm⟩

/-- Torsors with one presentation are isomorphic by a map carrying generators to generators. -/
theorem exists_hom_of_presents {m : ℕ} {I : Ideal (MvPolynomial (Fin m) B)}
    {c : Fin m → MvPolynomial (Fin m) B ⊗[k] H} {P P' : AffineTorsor k H B}
    {π : MvPolynomial (Fin m) B →ₐ[B] P.A} {π' : MvPolynomial (Fin m) B →ₐ[B] P'.A}
    (h : Presents I c P π) (h' : Presents I c P' π') :
    ∃ e : Hom (AlgHom.id k B) P P', ∀ q, e.toAlgHom (π q) = π' q := by
  obtain ⟨hπ, hI, hc⟩ := h
  obtain ⟨-, hI', hc'⟩ := h'
  have hle : ∀ q, π q = 0 → π' q = 0 := fun q hq ↦ by
    have : q ∈ RingHom.ker π' := hI'.symm ▸ hI ▸ (hq : q ∈ RingHom.ker π)
    exact this
  let f : P.A →ₐ[B] P'.A :=
    (Ideal.Quotient.liftₐ (RingHom.ker π) π' hle).comp
      (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom
  have hf : ∀ q, f (π q) = π' q := fun q ↦ by
    show Ideal.Quotient.liftₐ (RingHom.ker π) π' hle
      ((Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π q)) = _
    rw [show (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π q) =
      Ideal.Quotient.mk _ q from (AlgEquiv.symm_apply_eq _).2 rfl]
    rfl
  refine ⟨⟨f.restrictScalars k, LinearMap.ext fun a ↦ ?_, fun b ↦ f.commutes b⟩, hf⟩
  obtain ⟨q, rfl⟩ := hπ a
  have hmap : ∀ x, (f.restrictScalars k).toLinearMap.rTensor H x =
      Algebra.TensorProduct.map (f.restrictScalars k) (AlgHom.id k H) x := fun _ ↦ rfl
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars', hmap, hf]
  have key : ((Algebra.TensorProduct.map (f.restrictScalars k) (AlgHom.id k H)).comp
      P.isAlgebraCoaction.algHom).comp (π.restrictScalars k) =
      P'.isAlgebraCoaction.algHom.comp (π'.restrictScalars k) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun b ↦ ?_) fun i ↦ ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
        RightComodule.IsAlgebraCoaction.algHom_apply]
      rw [← MvPolynomial.algebraMap_eq, π.commutes, π'.commutes,
        RightComodule.mem_invariants.1 (P.isTorsor.isInvariantOver b),
        RightComodule.mem_invariants.1 (P'.isTorsor.isInvariantOver b)]
      simp
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
        RightComodule.IsAlgebraCoaction.algHom_apply, hc, hc']
      rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
      congr 1
      exact congrArg (fun g ↦ Algebra.TensorProduct.map g (AlgHom.id k H))
        (AlgHom.ext hf : (f.restrictScalars k).comp (π.restrictScalars k) = π'.restrictScalars k)
  exact DFunLike.congr_fun key q

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}

/-- Generators and relations of the three torsors of a family over `R`, with the values of the
coactions and of the restrictions on the generators. -/
structure FamilyCode (H : Type u) [CommRing H] [HopfAlgebra k H] (C : TwoChartCurve k)
    (R : Type u) [CommRing R] [Algebra k R] where
  /-- The number of generators over the first chart. -/
  m₀ : ℕ
  /-- The number of generators over the second chart. -/
  m₁ : ℕ
  /-- The number of generators over the overlap. -/
  m : ℕ
  /-- The relations over the first chart. -/
  I₀ : Ideal (MvPolynomial (Fin m₀) (R ⊗[k] C.A₀))
  /-- The relations over the second chart. -/
  I₁ : Ideal (MvPolynomial (Fin m₁) (R ⊗[k] C.A₁))
  /-- The relations over the overlap. -/
  I : Ideal (MvPolynomial (Fin m) (R ⊗[k] C.A))
  /-- The coaction over the first chart. -/
  c₀ : Fin m₀ → MvPolynomial (Fin m₀) (R ⊗[k] C.A₀) ⊗[k] H
  /-- The coaction over the second chart. -/
  c₁ : Fin m₁ → MvPolynomial (Fin m₁) (R ⊗[k] C.A₁) ⊗[k] H
  /-- The coaction over the overlap. -/
  c : Fin m → MvPolynomial (Fin m) (R ⊗[k] C.A) ⊗[k] H
  /-- The restrictions of the generators over the first chart. -/
  r₀ : Fin m₀ → MvPolynomial (Fin m) (R ⊗[k] C.A)
  /-- The restrictions of the generators over the second chart. -/
  r₁ : Fin m₁ → MvPolynomial (Fin m) (R ⊗[k] C.A)

namespace FamilyCode

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The code describes the family. -/
def Presents (d : FamilyCode H C R) (T : TwoChartTorsor H C R) : Prop :=
  ∃ π₀ π₁ π, AffineTorsor.Presents d.I₀ d.c₀ T.P₀ π₀ ∧ AffineTorsor.Presents d.I₁ d.c₁ T.P₁ π₁ ∧
    AffineTorsor.Presents d.I d.c T.P π ∧
    (∀ i, T.ι₀.toAlgHom (π₀ (MvPolynomial.X i)) = π (d.r₀ i)) ∧
    ∀ i, T.ι₁.toAlgHom (π₁ (MvPolynomial.X i)) = π (d.r₁ i)

/-- Every family is described by a code. -/
theorem exists_presents [Algebra.FinitePresentation k H] (T : TwoChartTorsor H C R) :
    ∃ d : FamilyCode H C R, d.Presents T := by
  obtain ⟨m₀, I₀, c₀, π₀, h₀⟩ := T.P₀.exists_presents
  obtain ⟨m₁, I₁, c₁, π₁, h₁⟩ := T.P₁.exists_presents
  obtain ⟨m, I, c, π, h⟩ := T.P.exists_presents
  choose r₀ hr₀ using fun i ↦ h.1 (T.ι₀.toAlgHom (π₀ (MvPolynomial.X i)))
  choose r₁ hr₁ using fun i ↦ h.1 (T.ι₁.toAlgHom (π₁ (MvPolynomial.X i)))
  exact ⟨⟨m₀, m₁, m, I₀, I₁, I, c₀, c₁, c, r₀, r₁⟩, π₀, π₁, π, h₀, h₁, h,
    fun i ↦ (hr₀ i).symm, fun i ↦ (hr₁ i).symm⟩

/-- Maps out of a torsor over one base and the same restrictions agree. -/
theorem comm_of_generators {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {χ : B →ₐ[k] B'} {P P' : AffineTorsor k H B} {Q Q' : AffineTorsor k H B'}
    {m : ℕ} {π : MvPolynomial (Fin m) B →ₐ[B] P.A} (hπ : Function.Surjective π)
    (j : AffineTorsor.Hom χ P Q) (j' : AffineTorsor.Hom χ P' Q')
    (e : AffineTorsor.Hom (AlgHom.id k B) P P') (e' : AffineTorsor.Hom (AlgHom.id k B') Q Q')
    (h : ∀ i, e'.toAlgHom (j.toAlgHom (π (MvPolynomial.X i))) =
      j'.toAlgHom (e.toAlgHom (π (MvPolynomial.X i)))) :
    e'.toAlgHom.comp j.toAlgHom = j'.toAlgHom.comp e.toAlgHom := by
  refine AlgHom.ext fun a ↦ ?_
  obtain ⟨q, rfl⟩ := hπ a
  suffices hq : (e'.toAlgHom.comp (j.toAlgHom.comp (π.restrictScalars k))).toRingHom =
      (j'.toAlgHom.comp (e.toAlgHom.comp (π.restrictScalars k))).toRingHom from RingHom.congr_fun hq q
  refine MvPolynomial.ringHom_ext (fun b ↦ ?_) h
  show e'.toAlgHom (j.toAlgHom (π (MvPolynomial.C b))) =
    j'.toAlgHom (e.toAlgHom (π (MvPolynomial.C b)))
  rw [← MvPolynomial.algebraMap_eq, π.commutes, j.map_algebraMap, e'.map_algebraMap,
    e.map_algebraMap, j'.map_algebraMap]
  rfl

/-- **Families described by one code are isomorphic.** -/
theorem nonempty_hom {d : FamilyCode H C R} {T T' : TwoChartTorsor H C R} (h : d.Presents T)
    (h' : d.Presents T') : Nonempty (TwoChartTorsor.Hom (AlgHom.id k R) T T') := by
  obtain ⟨π₀, π₁, π, h₀, h₁, h, hr₀, hr₁⟩ := h
  obtain ⟨π₀', π₁', π', h₀', h₁', h', hr₀', hr₁'⟩ := h'
  obtain ⟨e₀, he₀⟩ := AffineTorsor.exists_hom_of_presents h₀ h₀'
  obtain ⟨e₁, he₁⟩ := AffineTorsor.exists_hom_of_presents h₁ h₁'
  obtain ⟨e, he⟩ := AffineTorsor.exists_hom_of_presents h h'
  refine ⟨⟨e₀.toAlgHom, e₁.toAlgHom, e.toAlgHom, ?_, ?_, ?_, e₀.isEquivariant, e₁.isEquivariant,
    e.isEquivariant, comm_of_generators h₀.1 T.ι₀ T'.ι₀ e₀ e fun i ↦ ?_,
    comm_of_generators h₁.1 T.ι₁ T'.ι₁ e₁ e fun i ↦ ?_⟩⟩
  · intro b; rw [e₀.map_algebraMap, Algebra.TensorProduct.map_id]
  · intro b; rw [e₁.map_algebraMap, Algebra.TensorProduct.map_id]
  · intro b; rw [e.map_algebraMap, Algebra.TensorProduct.map_id]
  · rw [hr₀, he, he₀, hr₀']
  · rw [hr₁, he, he₁, hr₁']

end FamilyCode

end ClassicalLanglands.BunG
