import Canon.ClassicalLanglands.DeRhamFourier
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TotalQuasiIso
import Canon.Lemmas.ClassicalLanglands.Fourier.FormsFrame
import Canon.Lemmas.ClassicalLanglands.Fourier.InductionExact
import Canon.Lemmas.ClassicalLanglands.Fourier.TensorExact
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The total de Rham complex preserves quasi-isomorphisms

For a flat `p : Z ⟶ X`, an invertible `P` with connection along `p` and a global frame of `n`
vector fields on `X`, each degree of `M ↦ DR(p^* M ⊗ P)` is an exact functor of the quasi-coherent
`D_X`-module `M`, and only the degrees from `-n` to `0` occur. So the transform of a
quasi-isomorphism is a quasi-isomorphism.

## Main results

* `ClassicalLanglands.ConnectionAlong.preservesHomology_deRhamFunctor_eval`
* `ClassicalLanglands.ConnectionAlong.quasiIso_totalDeRham_map`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

/-- Restricting to the functions pulled back from the base is exact. -/
theorem exact_map_restrictScalars_pulledBackInclusion {Z S : Scheme.{u}} (q : Z ⟶ S)
    {T : ShortComplex (SheafOfModules.{u} Z.ringCatSheaf)} (hT : T.Exact) :
    (T.map (SheafOfModules.restrictScalars.{u} (pulledBackInclusion q))).Exact :=
  exact_of_locally_exact _ fun U s hs x hx => exists_local_preimage_of_exact hT U s hs x hx

variable {k : Type u} [Field k] {X Z S : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X}
  {q : Z ⟶ S} {P : Z.left.Modules}

variable {n : ℕ} (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))

attribute [local instance] sectionsAlgebra

include hF in
/-- With a frame of `n` vector fields there are no forms of degree above `n`. -/
theorem isZero_relativeForms_of_lt {i : ℕ} (hi : n < i) (N : Z.left.Modules) :
    IsZero ((relativeForms p i).obj N) := by
  have : IsEmpty (Set.powersetCard (Fin n) i) := ⟨fun s => by
    have := s.1.card_le_univ
    rw [Fintype.card_fin, Set.powersetCard.mem_iff.1 s.2] at this
    omega⟩
  refine (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V =>
    ModuleCat.hom_ext (LinearMap.ext fun η => ?_)))
  obtain ⟨V⟩ := V
  exact (RelativeForm.frameEquiv (p := p) (N := N) (V := V) (i := i) F hF).injective
    (Subsingleton.elim _ _)

namespace ConnectionAlong

variable (C : ConnectionAlong p q P)

/-- The degree of the `i`-forms of `DR(p^* M ⊗ P)`. -/
def deRhamFunctorEvalIso (n i : ℕ) (j : ℤ) (hj : (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = j)
    [P.IsQuasicoherent] :
    (isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n ⋙ HomologicalComplex.eval _ _ j ≅
      forgetQuasicoherent X ⋙ relativeTensorQuasicoherent p P ⋙
        (Scheme.Modules.qcProp Z.left).ι ⋙ relativeForms p i ⋙
          SheafOfModules.restrictScalars (pulledBackInclusion q.left) :=
  NatIso.ofComponents (fun M => (C.tensor M.obj).deRhamComplexNat.extendXIso _ hj) fun {M N} f =>
    (congrArg (· ≫ ((C.tensor N.obj).deRhamComplexNat.extendXIso _ hj).hom)
      (HomologicalComplex.extendMap_f _ _ hj)).trans (by
        erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl)

include hF in
/-- Each degree of `M ↦ DR(p^* M ⊗ P)` is exact on quasi-coherent `D_X`-modules. -/
theorem preservesHomology_deRhamFunctor_eval (hflat : Flat p.left) (hP : P.IsInvertible) (j : ℤ) :
    ((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n ⋙
      HomologicalComplex.eval _ _ j).PreservesHomology := by
  refine Functor.preservesHomology_of_map_exact _ fun T hT => ?_
  by_cases hj : ∃ i, (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = j
  · obtain ⟨i, hi⟩ := hj
    have := hP.isQuasicoherent
    have := preservesHomology_relativeTensorQuasicoherent p P hflat hP
    have e := exact_map_restrictScalars_pulledBackInclusion q.left
      (exact_map_relativeForms F hF p i (((hT.map (forgetQuasicoherent X)).map
        (relativeTensorQuasicoherent p P)).map (Scheme.Modules.qcProp Z.left).ι))
    let η := C.deRhamFunctorEvalIso n i j hi
    exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (η.app T.X₁) (η.app T.X₂) (η.app T.X₃)
      (η.hom.naturality T.f).symm (η.hom.naturality T.g).symm)).2 e
  · exact ShortComplex.exact_of_isZero_X₂ _
      ((C.tensor T.X₂.obj).deRhamComplexNat.isZero_extend_X _ j fun i hi => hj ⟨i, hi⟩)

/-- Each degree of `M ↦ DR(p^* M ⊗ P)` is additive in the quasi-coherent `D_X`-module `M`. -/
theorem additive_deRhamFunctor_eval [P.IsQuasicoherent] (n : ℕ) (j : ℤ) :
    ((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n ⋙
      HomologicalComplex.eval _ _ j).Additive := by
  by_cases hj : ∃ i, (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = j
  · obtain ⟨i, hi⟩ := hj
    let G := forgetQuasicoherent X ⋙ relativeTensorQuasicoherent p P ⋙
      (Scheme.Modules.qcProp Z.left).ι ⋙ relativeForms p i
    let η := C.deRhamFunctorEvalIso n i j hi
    refine ⟨fun {M N f g} => (cancel_mono (η.hom.app N)).1 ?_⟩
    rw [Preadditive.add_comp, η.hom.naturality, η.hom.naturality, η.hom.naturality,
      ← Preadditive.comp_add]
    refine congrArg (η.hom.app M ≫ ·) ?_
    exact (congrArg (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
      (G.map_add (f := f) (g := g))).trans rfl
  · exact ⟨fun {M N _ _} => ((C.tensor N.obj).deRhamComplexNat.isZero_extend_X _ j
      fun i hi => hj ⟨i, hi⟩).eq_of_tgt _ _⟩

include hF in
/-- The total de Rham complex preserves quasi-isomorphisms, tested among all `D_X`-modules. -/
theorem quasiIso_totalDeRham_map (hflat : Flat p.left) (hP : P.IsInvertible)
    {K L : CochainComplex (DModule X) ℤ} (φ : K ⟶ L)
    (hφ : QuasiIso (((isQuasicoherentDModule X).ι.mapHomologicalComplex _).map φ)) :
    QuasiIso ((C.totalDeRham n).map φ) := by
  have := SheafOfModules.isGrothendieckAbelian (pulledBackSheaf q.left)
  have : (isQuasicoherentDModule X).ι.PreservesHomology := by
    have := (isQuasicoherentDModule X).preservesKernels_ι
    have := (isQuasicoherentDModule X).preservesCokernels_ι
    have := Functor.preservesFiniteLimits_of_preservesKernels (isQuasicoherentDModule X).ι
    have := Functor.preservesFiniteColimits_of_preservesCokernels (isQuasicoherentDModule X).ι
    exact inferInstance
  have : QuasiIso φ :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology φ (isQuasicoherentDModule X).ι).1 hφ
  refine DerivedTensor.quasiIso_total_map
    ((((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n).mapHomologicalComplex _).map φ)
    (fun a b hb => ?_) (fun a b hb => ?_) fun b => ?_
  iterate 2
    obtain ⟨i, hi⟩ : ∃ i, (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = b :=
      ⟨(b + n).toNat, by simp only [ComplexShape.embeddingUpIntGE_f]; omega⟩
    exact ((SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map_isZero
      (isZero_relativeForms_of_lt F hF
        (by simp only [ComplexShape.embeddingUpIntGE_f] at hi; omega) _)).of_iso
      ((C.tensor _).deRhamComplexNat.extendXIso _ hi)
  have := hP.isQuasicoherent
  have := C.additive_deRhamFunctor_eval n b
  have := C.preservesHomology_deRhamFunctor_eval F hF hflat hP b
  exact HomologicalComplex.quasiIso_map_of_preservesHomology φ
    ((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n ⋙ HomologicalComplex.eval _ _ b)

end ConnectionAlong

end ClassicalLanglands

end
