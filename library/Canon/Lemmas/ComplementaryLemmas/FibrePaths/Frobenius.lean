/-
The Frobenius classes of a scheme over a finite field in its étale fundamental group.
-/
import Canon.Lemmas.ComplementaryLemmas.FibrePaths.Basic
import Canon.NumberTheory.GaloisRepresentation.AdicLocalSystem

/-!
# Frobenius classes in the étale fundamental group

Let `X` be a connected scheme with a geometric point `x̄`, and `y : Spec k ⟶ X` a point with values
in a finite field `k`, for instance a closed point of a scheme locally of finite type over a finite
field with `k` its residue field.  The Frobenius element at `y` lives in the fundamental group at a
geometric point `ȳ` over `y`.  Carried to `x̄` along a path it gives a conjugacy class that does not
depend on the path, and a path exists.  This class acts on constants by the inverse of `a ↦ a ^ #k`.

## Main results

All names are in `ComplementaryLemmas.FibrePaths`.

* `mk_along_eq`: the class of the image of an element along a path does not depend on the path.
* `const_act_along_frobeniusElement`: it acts on constants by the inverse of `a ↦ a ^ #k`.
* `card_residueField`: at a closed point, `#κ(x) = (#K) ^ [κ(x) : K]`.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

noncomputable section

namespace ComplementaryLemmas.FibrePaths

variable {X : Scheme.{u}}

/-! ### The fundamental group along a path -/

/-- The isomorphism of fundamental groups along a path between geometric points. -/
def along {x y : X.GeometricPoint} (γ : FiniteEtale.fiberFunctor x ≅ FiniteEtale.fiberFunctor y) :
    EtaleFundamentalGroup X x ≃* EtaleFundamentalGroup X y :=
  γ.conjAut

/-- The action of an element of the fundamental group on a fibre. -/
abbrev act {x : X.GeometricPoint} (σ : EtaleFundamentalGroup X x) {Y : X.FiniteEtale}
    (t : Fib x Y) : Fib x Y :=
  σ.hom.app Y t

/-- The image of `σ` along a path acts on the fibre over `ȳ` as `σ` does on the fibre over `x̄`. -/
theorem act_along {x y : X.GeometricPoint}
    (γ : FiniteEtale.fiberFunctor x ≅ FiniteEtale.fiberFunctor y) (σ : EtaleFundamentalGroup X x)
    {Y : X.FiniteEtale} (t : Fib x Y) :
    act (along γ σ) (γ.hom.app Y t) = γ.hom.app Y (act σ t) := by
  have h : γ.hom ≫ (along γ σ).hom = σ.hom ≫ γ.hom := by
    change γ.hom ≫ γ.inv ≫ σ.hom ≫ γ.hom = _
    rw [Iso.hom_inv_id_assoc]
  exact congr(NatTrans.app $h Y t)

/-- The conjugacy class of the image along a path does not depend on the path. -/
theorem mk_along_eq {x y : X.GeometricPoint}
    (γ γ' : FiniteEtale.fiberFunctor x ≅ FiniteEtale.fiberFunctor y)
    (σ : EtaleFundamentalGroup X x) :
    ConjClasses.mk (along γ σ) = ConjClasses.mk (along γ' σ) := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  refine ⟨(γ.symm ≪≫ γ' : Aut _), Iso.ext ?_⟩
  change (γ'.inv ≫ γ.hom) ≫ (γ.inv ≫ σ.hom ≫ γ.hom) ≫ γ.inv ≫ γ'.hom = γ'.inv ≫ σ.hom ≫ γ'.hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-! ### The action on constants -/

section Constants

variable {K : Type u} [Field K] (f : X ⟶ Spec (.of K)) (L : Type u) [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- The cover of constants `X ×_K Spec L ⟶ X`, for a finite separable extension `L` of the ground
field `K`. -/
def constCover : X.FiniteEtale :=
  MorphismProperty.Over.mk ⊤
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (by
      have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
        rw [IsFinite.SpecMap_iff]
        exact RingHom.finite_algebraMap.mpr ‹_›
      have : Algebra.Etale K L :=
        ⟨Algebra.FormallyEtale.of_isSeparable K L, Algebra.FinitePresentation.of_finiteType.mp
          inferInstance⟩
      have : Etale (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
        rw [HasRingHomProperty.Spec_iff (P := @Etale)]
        exact RingHom.etale_algebraMap.mpr ‹_›
      exact ⟨inferInstance, inferInstance⟩)

/-- The projection `X ×_K Spec L ⟶ Spec L` of the cover of constants. -/
def constSnd : (constCover f L).left ⟶ Spec (.of L) :=
  pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- The two ways from the cover of constants to `Spec K` agree. -/
lemma proj_constCover_comp : proj (constCover f L) ≫ f =
    constSnd f L ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) :=
  pullback.condition

variable {f L}

/-- A morphism to the cover of constants is determined by its two components. -/
lemma constCover_hom_ext {Z : Scheme.{u}} {a b : Z ⟶ (constCover f L).left}
    (h₁ : a ≫ proj (constCover f L) = b ≫ proj (constCover f L))
    (h₂ : a ≫ constSnd f L = b ≫ constSnd f L) : a = b :=
  pullback.hom_ext h₁ h₂

/-- Two compatible morphisms are the components of a morphism to the cover of constants. -/
lemma exists_constCover_lift {Z : Scheme.{u}} (a : Z ⟶ X) (b : Z ⟶ Spec (.of L))
    (h : a ≫ f = b ≫ Spec.map (CommRingCat.ofHom (algebraMap K L))) :
    ∃ c : Z ⟶ (constCover f L).left, c ≫ proj (constCover f L) = a ∧ c ≫ constSnd f L = b :=
  ⟨pullback.lift a b h, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

variable {x : X.GeometricPoint}

/-- The embedding of `L` into the field of `x̄` given by a point of the fibre of `X ×_K Spec L`. -/
def const (t : Fib x (constCover f L)) : L →+* x.field :=
  (Spec.preimage (toHom t ≫ constSnd f L)).hom

/-- The embedding of `L` on spectra. -/
lemma SpecMap_const (t : Fib x (constCover f L)) :
    Spec.map (CommRingCat.ofHom (const t)) = toHom t ≫ constSnd f L := by
  simp [const]

/-- A point of the fibre of the cover of constants is determined by its embedding. -/
theorem const_injective : Function.Injective (const : Fib x (constCover f L) → _) := by
  intro s t h
  apply toHom_injective
  apply constCover_hom_ext
  · exact (toHom_proj s).trans (toHom_proj t).symm
  · rw [← SpecMap_const, ← SpecMap_const, h]

variable (f) in
/-- An endomorphism of `L` over `K` acts on the cover of constants. -/
theorem exists_constMap (φ : L →ₐ[K] L) : ∃ T : constCover f L ⟶ constCover f L,
    ∀ (x : X.GeometricPoint) (t : Fib x (constCover f L)),
      const (fib x T t) = (const t).comp φ.toRingHom := by
  obtain ⟨c, h₁, h₂⟩ := exists_constCover_lift (f := f) (L := L) (proj (constCover f L))
    (constSnd f L ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
      rw [proj_constCover_comp, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
      exact φ.comp_algebraMap.symm)
  refine ⟨MorphismProperty.Over.homMk c h₁ trivial, fun x t ↦ RingHom.ext fun a ↦ ?_⟩
  have h : Spec.map (CommRingCat.ofHom
      (const (fib x (MorphismProperty.Over.homMk c h₁ trivial) t))) =
      Spec.map (CommRingCat.ofHom ((const t).comp φ.toRingHom)) := by
    rw [SpecMap_const, CommRingCat.ofHom_comp, Spec.map_comp, SpecMap_const, Category.assoc, ← h₂]
    rfl
  exact congr($(Spec.map_injective h) a)

/-- The Frobenius element at a point `y` with values in a finite field `k` acts on constants by the
inverse of `a ↦ a ^ #k`. -/
theorem const_act_frobeniusElement {k : Type u} [Field k] [Fintype k] (y : Spec (.of k) ⟶ X)
    (t : Fib ⟨AlgebraicClosure k, Spec.map (CommRingCat.ofHom
      (algebraMap k (AlgebraicClosure k))) ≫ y⟩ (constCover f L)) (a : L) :
    const (act (frobeniusElement y) t) a ^ Fintype.card k = const t a := by
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  have h : Spec.map (CommRingCat.ofHom (const (act (frobeniusElement y) t))) =
      Spec.map (CommRingCat.ofHom ((F⁻¹).toRingEquiv.toRingHom.comp (const t))) := by
    rw [SpecMap_const, CommRingCat.ofHom_comp, Spec.map_comp, SpecMap_const, ← Category.assoc]
    rfl
  have h' : const (act (frobeniusElement y) t) a = F⁻¹ (const t a) :=
    congr($(Spec.map_injective h) a)
  rw [h']
  exact F.apply_symm_apply (const t a)

/-- **Degree of the Frobenius class**: for a path from `ȳ` to any geometric point `x̄`, the image of
the Frobenius element at `y` acts on constants by the inverse of `a ↦ a ^ #k`. -/
theorem const_act_along_frobeniusElement {k : Type u} [Field k] [Fintype k] (y : Spec (.of k) ⟶ X)
    (γ : FiniteEtale.fiberFunctor ⟨AlgebraicClosure k, Spec.map (CommRingCat.ofHom
      (algebraMap k (AlgebraicClosure k))) ≫ y⟩ ≅ FiniteEtale.fiberFunctor x)
    (t : Fib x (constCover f L)) (a : L) :
    const (act (along γ (frobeniusElement y)) t) a ^ Fintype.card k = const t a := by
  let ι : K →+* k := (Spec.preimage (y ≫ f)).hom
  algebraize [ι]
  have : Finite K := Finite.of_injective ι ι.injective
  have := Fintype.ofFinite K
  let φ : L →ₐ[K] L := FiniteField.frobeniusAlgHom K L ^ Module.finrank K k
  have hφ (a : L) : φ a = a ^ Fintype.card k := by
    rw [Module.card_eq_pow_finrank (K := K) (V := k), AlgHom.coe_pow,
      FiniteField.coe_frobeniusAlgHom, pow_iterate]
  obtain ⟨T, hT⟩ := exists_constMap f φ
  have key (s) : fib _ T (act (frobeniusElement y) s) = s := by
    apply const_injective
    ext a
    rw [hT, RingHom.comp_apply]
    change const _ (φ a) = _
    rw [hφ, map_pow, const_act_frobeniusElement]
  obtain ⟨s, rfl⟩ : ∃ s, γ.hom.app _ s = t := ⟨γ.inv.app _ t, congr(NatTrans.app $γ.inv_hom_id _ t)⟩
  have key' : fib x T (act (along γ (frobeniusElement y)) (γ.hom.app _ s)) = γ.hom.app _ s := by
    rw [act_along]
    refine (congr($(γ.hom.naturality T) _)).symm.trans ?_
    exact congrArg (γ.hom.app _) (key s)
  have := congr($(congrArg const key') a)
  rw [hT, RingHom.comp_apply] at this
  change const _ (φ a) = _ at this
  rwa [hφ, map_pow] at this

/-- The residue field at a closed point of a scheme locally of finite type over a finite field `K`
is finite, with `(#K) ^ [κ(x) : K]` elements. -/
theorem card_residueField [Finite K] (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] {x : X}
    (hx : IsClosed {x}) :
    Finite (X.residueField x) ∧ Nat.card (X.residueField x) = Nat.card K ^ f.residueDegree x := by
  rw [isClosed_singleton_iff_isClosedImmersion] at hx
  have h1 : IsFinite (X.fromSpecResidueField x ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField] at h1
  have h2 := IsFinite.of_comp (Spec.map (f.residueFieldMap x)) (Scheme.fromSpecResidueField _ _)
  have h3 := (IsFinite.SpecMap_iff _).mp h2
  let z : PrimeSpectrum K := f x
  let e : K ≃ (Spec (.of K)).residueField (f x) :=
    (Ideal.algEquivResidueFieldOfField z.asIdeal).toEquiv.trans
      (Spec.residueFieldIso (.of K) (f x)).commRingCatIsoToRingEquiv.symm.toEquiv
  let _ := (f.residueFieldMap x).hom.toAlgebra
  have : Module.Finite ((Spec (.of K)).residueField (f x)) (X.residueField x) := h3
  have : Finite ((Spec (.of K)).residueField (f x)) := Finite.of_equiv K e
  rw [Nat.card_congr e]
  exact ⟨Module.finite_of_finite ((Spec (.of K)).residueField (f x)),
    Module.natCard_eq_pow_finrank⟩

end Constants

end ComplementaryLemmas.FibrePaths
