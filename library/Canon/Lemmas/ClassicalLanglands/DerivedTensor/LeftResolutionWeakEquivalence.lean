import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.QuasiIso

/-!
# Termwise functorial resolutions and weak equivalences

Let `a : A ⥤ B` be an exact functor of abelian categories and call a morphism of complexes in `A`
a weak equivalence when `a` sends it to a quasi-isomorphism. Let `F` be the functor of a
functorial left resolution and suppose that it preserves weak equivalences. By two out of three
for the kernels, each term of the resolution preserves them as well, and so does its composition
with every functor `H` for which `F ⋙ H` sends weak equivalences to quasi-isomorphisms.
-/

noncomputable section

open CategoryTheory Limits

namespace ClassicalLanglands.DerivedTensor

variable {A B D : Type*} [Category A] [Category B] [Category D] [Abelian A] [Abelian B]
  [HasZeroMorphisms D] [CategoryWithHomology D]

/-- In a morphism of short exact sequences of complexes, the first component is a
quasi-isomorphism if the other two are. -/
theorem quasiIso_τ₁ {S₁ S₂ : ShortComplex (CochainComplex B ℤ)} (φ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₁ := by
  rw [quasiIso_iff] at h₂ h₃ ⊢
  simp only [quasiIsoAt_iff_isIso_homologyMap] at h₂ h₃ ⊢
  intro j
  have hij : (ComplexShape.up ℤ).Rel (j - 1) j := by simp
  have := h₂ (j - 1); have := h₃ (j - 1); have := h₂ j; have := h₃ j
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₁ _ _ hij).δ₀
    (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₂ _ _ hij).δ₀
    (ComposableArrows.δ₀Functor.map
      (HomologicalComplex.HomologySequence.mapComposableArrows₅ φ hS₁ hS₂ _ _ hij))
    (inferInstanceAs (Epi (HomologicalComplex.homologyMap φ.τ₂ (j - 1)))) (h₃ (j - 1)) (h₂ j)
    (inferInstanceAs (Mono (HomologicalComplex.homologyMap φ.τ₃ j)))

/-- Naturally isomorphic functors send the same morphisms of complexes to quasi-isomorphisms. -/
theorem quasiIso_map_iff_of_natIso {A B : Type*} [Category A] [Category B] [HasZeroMorphisms A]
    [HasZeroMorphisms B] [CategoryWithHomology B] {F G : A ⥤ B} [F.PreservesZeroMorphisms]
    [G.PreservesZeroMorphisms] (e : F ≅ G) {K L : CochainComplex A ℤ} (φ : K ⟶ L) :
    QuasiIso ((F.mapHomologicalComplex _).map φ) ↔ QuasiIso ((G.mapHomologicalComplex _).map φ) :=
  quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk ((NatIso.mapHomologicalComplex e _).app K)
      ((NatIso.mapHomologicalComplex e _).app L)
      ((NatIso.mapHomologicalComplex e _).hom.naturality φ).symm)

/-- In a pointwise short exact sequence of functors, the first one sends a morphism of complexes
to a quasi-isomorphism if the other two do. -/
theorem quasiIso_map_of_shortExact {F₁ F₂ F₃ : A ⥤ B} [F₁.PreservesZeroMorphisms]
    [F₂.PreservesZeroMorphisms] [F₃.PreservesZeroMorphisms] (u : F₁ ⟶ F₂) (v : F₂ ⟶ F₃)
    (w : ∀ X, u.app X ≫ v.app X = 0)
    (h : ∀ X, (ShortComplex.mk (u.app X) (v.app X) (w X)).ShortExact)
    {K L : CochainComplex A ℤ} (φ : K ⟶ L)
    (h₂ : QuasiIso ((F₂.mapHomologicalComplex _).map φ))
    (h₃ : QuasiIso ((F₃.mapHomologicalComplex _).map φ)) :
    QuasiIso ((F₁.mapHomologicalComplex _).map φ) := by
  let S : CochainComplex A ℤ → ShortComplex (CochainComplex B ℤ) := fun K =>
    ShortComplex.mk ((NatTrans.mapHomologicalComplex u _).app K)
      ((NatTrans.mapHomologicalComplex v _).app K)
      (HomologicalComplex.hom_ext _ _ fun i => w (K.X i))
  have hS : ∀ K, (S K).ShortExact := fun K =>
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => h (K.X i)
  exact quasiIso_τ₁ (S₁ := S K) (S₂ := S L)
    { τ₁ := (F₁.mapHomologicalComplex _).map φ
      τ₂ := (F₂.mapHomologicalComplex _).map φ
      τ₃ := (F₃.mapHomologicalComplex _).map φ
      comm₁₂ := (NatTrans.mapHomologicalComplex u _).naturality φ
      comm₂₃ := (NatTrans.mapHomologicalComplex v _).naturality φ }
    (hS K) (hS L) h₂ h₃

/-- If `d = p ≫ m` with `p` epi and `m` mono then `ker d → X → Y` is short exact. -/
theorem shortExact_kernel_of_fac {X Y Z : A} (d : X ⟶ Z) (p : X ⟶ Y) (m : Y ⟶ Z) [Epi p] [Mono m]
    (h : p ≫ m = d) (w : kernel.ι d ≫ p = 0) : (ShortComplex.mk (kernel.ι d) p w).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (inferInstanceAs (Mono (kernel.ι d))) ‹Epi p›
  exact ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun {W} x hx =>
    ⟨kernel.lift d x (by rw [← h, ← Category.assoc, hx, zero_comp]), kernel.lift_ι _ _ _⟩)

variable {F G : A ⥤ A} (t : F ⟶ G)

/-- The kernels of the components of a natural transformation. -/
@[simps]
def kernelFunctor : A ⥤ A where
  obj X := kernel (t.app X)
  map f := kernel.map _ _ (F.map f) (G.map f) (t.naturality f).symm

/-- The inclusion of the kernel. -/
@[simps]
def kernelFunctorι : kernelFunctor t ⟶ F where
  app X := kernel.ι (t.app X)
  naturality _ _ _ := kernel.lift_ι _ _ _

instance [F.PreservesZeroMorphisms] : (kernelFunctor t).PreservesZeroMorphisms where
  map_zero X Y := (cancel_mono (kernel.ι (t.app Y))).1 <|
    (kernel.lift_ι _ _ _).trans (by rw [F.map_zero, comp_zero]; exact zero_comp.symm)

open Abelian (LeftResolution)

variable (Λ : LeftResolution (𝟭 A)) [Λ.F.PreservesZeroMorphisms]

/-- The term of a given degree of a functorial resolution. -/
abbrev resolutionTerm (n : ℕ) : A ⥤ A :=
  Λ.chainComplexFunctor ⋙ HomologicalComplex.eval _ _ n

instance : Λ.chainComplexFunctor.PreservesZeroMorphisms where
  map_zero X Y := Λ.chainComplexMap_zero X Y

/-- The differential of a functorial resolution, as a natural transformation. -/
@[simps]
def resolutionD (n : ℕ) : resolutionTerm Λ (n + 1) ⋙ 𝟭 A ⟶ resolutionTerm Λ n ⋙ 𝟭 A where
  app X := (𝟭 A).map ((Λ.chainComplex X).d (n + 1) n)
  naturality _ _ f := (Λ.chainComplexMap f).comm (n + 1) n

/-- The term of degree `1` is the covering of the kernel of the augmentation. -/
def resolutionTermOneIso : resolutionTerm Λ 1 ≅ kernelFunctor Λ.π ⋙ Λ.F :=
  NatIso.ofComponents (fun X => Λ.chainComplexXOneIso X) fun f =>
    (Iso.eq_comp_inv _).1 ((Λ.chainComplexMap_f_1 f).trans (Category.assoc _ _ _).symm)

/-- The term of degree `n + 2` is the covering of the kernel of the preceding differential. -/
def resolutionTermIso (n : ℕ) :
    resolutionTerm Λ (n + 2) ≅ kernelFunctor (resolutionD Λ n) ⋙ Λ.F :=
  NatIso.ofComponents (fun X => Λ.chainComplexXIso X n) fun f =>
    (Iso.eq_comp_inv _).1 ((Λ.chainComplexMap_f_succ_succ f n).trans (Category.assoc _ _ _).symm)

section

variable (a : A ⥤ B) [a.Additive] [a.PreservesHomology]

/-- If a functor sends every map `d` of a natural transformation to `p ≫ m` with `p` an epi onto
`P` and `m` mono, then its kernel functor inherits from the source and from `P` the property of
sending a morphism to a quasi-isomorphism after `a`. -/
theorem quasiIso_map_kernelFunctor {P : A ⥤ A} [F.PreservesZeroMorphisms]
    [P.PreservesZeroMorphisms] (p : F ⟶ P) (m : ∀ X, P.obj X ⟶ G.obj X)
    [∀ X, Epi (p.app X)] [∀ X, Mono (m X)] (hfac : ∀ X, p.app X ≫ m X = t.app X)
    {K L : CochainComplex A ℤ} (φ : K ⟶ L)
    (hF : QuasiIso (((F ⋙ a).mapHomologicalComplex _).map φ))
    (hP : QuasiIso (((P ⋙ a).mapHomologicalComplex _).map φ)) :
    QuasiIso (((kernelFunctor t ⋙ a).mapHomologicalComplex _).map φ) := by
  have w : ∀ X, kernel.ι (t.app X) ≫ p.app X = 0 := fun X => by
    rw [← cancel_mono (m X), Category.assoc, hfac, kernel.condition, zero_comp]
  refine quasiIso_map_of_shortExact (Functor.whiskerRight (kernelFunctorι t) a)
    (Functor.whiskerRight p a) (fun X => ?_) (fun X => ?_) φ hF hP
  · exact (a.map_comp _ _).symm.trans ((congrArg a.map (w X)).trans (a.map_zero _ _))
  · have := Functor.preservesFiniteLimits_of_preservesHomology a
    have := Functor.preservesFiniteColimits_of_preservesHomology a
    exact (shortExact_kernel_of_fac (t.app X) (p.app X) (m X) (hfac X) (w X)).map_of_exact a

variable {Λ} {a}

/-- If the covering functor of a resolution preserves weak equivalences, the kernel of each
differential preserves them. -/
theorem quasiIso_map_kernel_resolutionD
    (hF : ∀ {K L : CochainComplex A ℤ} (φ : K ⟶ L), QuasiIso ((a.mapHomologicalComplex _).map φ) →
      QuasiIso (((Λ.F ⋙ a).mapHomologicalComplex _).map φ))
    {K L : CochainComplex A ℤ} (φ : K ⟶ L) (hφ : QuasiIso ((a.mapHomologicalComplex _).map φ))
    (n : ℕ) :
    QuasiIso (((kernelFunctor (resolutionD Λ n) ⋙ a).mapHomologicalComplex _).map φ) := by
  have h₀ : QuasiIso (((kernelFunctor Λ.π ⋙ a).mapHomologicalComplex _).map φ) :=
    quasiIso_map_kernelFunctor Λ.π a Λ.π (fun X => 𝟙 X) (fun _ => Category.comp_id _) φ (hF φ hφ) hφ
  have hG : ∀ (P : A ⥤ A) [P.PreservesZeroMorphisms],
      QuasiIso (((P ⋙ a).mapHomologicalComplex _).map φ) →
        QuasiIso ((((P ⋙ Λ.F) ⋙ a).mapHomologicalComplex _).map φ) := fun P _ hP =>
    hF ((P.mapHomologicalComplex _).map φ) hP
  induction n with
  | zero =>
    let p : resolutionTerm Λ 1 ⋙ 𝟭 A ⟶ kernelFunctor Λ.π :=
      { app := fun X => (resolutionTermOneIso Λ).hom.app X ≫ Λ.π.app (kernel (Λ.π.app X))
        naturality := fun X Y f => ((resolutionTermOneIso Λ).hom.naturality_assoc f _).trans
          ((congrArg _ (Λ.π.naturality _)).trans (Category.assoc _ _ _).symm) }
    have : ∀ X, Epi (p.app X) := fun X =>
      @epi_comp _ _ _ _ _ ((resolutionTermOneIso Λ).hom.app X) inferInstance _ (Λ.epi_π_app _)
    let m : ∀ X, (kernelFunctor Λ.π).obj X ⟶ (resolutionTerm Λ 0 ⋙ 𝟭 A).obj X := fun X =>
      kernel.ι (Λ.π.app X) ≫ (Λ.chainComplexXZeroIso X).inv
    have : ∀ X, Mono (m X) := fun X =>
      @mono_comp _ _ _ _ _ (kernel.ι (Λ.π.app X))
        (inferInstanceAs (Mono (kernel.ι (Λ.π.app X)))) (Λ.chainComplexXZeroIso X).inv inferInstance
    refine quasiIso_map_kernelFunctor (resolutionD Λ 0) a p m (fun X => ?_) φ
      ((quasiIso_map_iff_of_natIso (Functor.isoWhiskerRight (resolutionTermOneIso Λ) a) φ).2
        (hG _ h₀)) h₀
    exact ((Category.assoc _ _ _).trans (Λ.map_chainComplex_d_1_0 X).symm)
  | succ n ih =>
    let p : resolutionTerm Λ (n + 2) ⋙ 𝟭 A ⟶ kernelFunctor (resolutionD Λ n) :=
      { app := fun X => (resolutionTermIso Λ n).hom.app X ≫
          Λ.π.app (kernel ((resolutionD Λ n).app X))
        naturality := fun X Y f => ((resolutionTermIso Λ n).hom.naturality_assoc f _).trans
          ((congrArg _ (Λ.π.naturality _)).trans (Category.assoc _ _ _).symm) }
    have : ∀ X, Epi (p.app X) := fun X =>
      @epi_comp _ _ _ _ _ ((resolutionTermIso Λ n).hom.app X) inferInstance _ (Λ.epi_π_app _)
    let m : ∀ X, (kernelFunctor (resolutionD Λ n)).obj X ⟶ (resolutionTerm Λ (n + 1) ⋙ 𝟭 A).obj X :=
      fun X => kernel.ι ((resolutionD Λ n).app X)
    have : ∀ X, Mono (m X) := fun X => inferInstanceAs (Mono (kernel.ι ((resolutionD Λ n).app X)))
    refine quasiIso_map_kernelFunctor (resolutionD Λ (n + 1)) a p m (fun X => ?_) φ
      ((quasiIso_map_iff_of_natIso (Functor.isoWhiskerRight (resolutionTermIso Λ n) a) φ).2
        (hG _ ih)) ih
    exact (Category.assoc _ _ _).trans (Λ.map_chainComplex_d X n).symm

/-- If the covering functor of a resolution preserves weak equivalences and its composite with `H`
sends them to quasi-isomorphisms, then so does every term of the resolution followed by `H`. -/
theorem quasiIso_map_resolutionTerm (H : A ⥤ D) [H.PreservesZeroMorphisms]
    (hF : ∀ {K L : CochainComplex A ℤ} (φ : K ⟶ L), QuasiIso ((a.mapHomologicalComplex _).map φ) →
      QuasiIso (((Λ.F ⋙ a).mapHomologicalComplex _).map φ))
    (hH : ∀ {K L : CochainComplex A ℤ} (φ : K ⟶ L), QuasiIso ((a.mapHomologicalComplex _).map φ) →
      QuasiIso (((Λ.F ⋙ H).mapHomologicalComplex _).map φ))
    {K L : CochainComplex A ℤ} (φ : K ⟶ L) (hφ : QuasiIso ((a.mapHomologicalComplex _).map φ)) :
    ∀ n, QuasiIso (((resolutionTerm Λ n ⋙ H).mapHomologicalComplex _).map φ)
  | 0 => (quasiIso_map_iff_of_natIso (Functor.isoWhiskerRight
      (NatIso.ofComponents (fun _ => Λ.chainComplexXZeroIso _) fun f =>
        (Iso.eq_comp_inv _).1 ((Λ.chainComplexMap_f_0 f).trans (Category.assoc _ _ _).symm) :
        resolutionTerm Λ 0 ≅ Λ.F) H) φ).2 (hH φ hφ)
  | 1 => (quasiIso_map_iff_of_natIso (Functor.isoWhiskerRight (resolutionTermOneIso Λ) H) φ).2
      (hH (((kernelFunctor Λ.π).mapHomologicalComplex _).map φ)
        (quasiIso_map_kernelFunctor Λ.π a Λ.π (fun X => 𝟙 X) (fun _ => Category.comp_id _) φ
          (hF φ hφ) hφ))
  | n + 2 => (quasiIso_map_iff_of_natIso (Functor.isoWhiskerRight (resolutionTermIso Λ n) H) φ).2
      (hH (((kernelFunctor (resolutionD Λ n)).mapHomologicalComplex _).map φ)
        (quasiIso_map_kernel_resolutionD hF φ hφ n))

end

/-- `quasiIso_map_resolutionTerm` for an abelian category whose zero morphisms are given by an
arbitrary instance. -/
theorem quasiIso_map_resolutionTerm' {A B D : Type*} [Category A] [Category B] [Category D]
    [Abelian A] [Abelian B] [z : HasZeroMorphisms A] [HasZeroMorphisms D] [CategoryWithHomology D]
    (Λ : LeftResolution (𝟭 A)) [Λ.F.PreservesZeroMorphisms]
    [Λ.chainComplexFunctor.PreservesZeroMorphisms]
    (a : A ⥤ B) [a.PreservesZeroMorphisms] [a.Additive] [a.PreservesHomology]
    (H : A ⥤ D) [H.PreservesZeroMorphisms]
    (hF : ∀ {K L : CochainComplex A ℤ} (φ : K ⟶ L), QuasiIso ((a.mapHomologicalComplex _).map φ) →
      QuasiIso (((Λ.F ⋙ a).mapHomologicalComplex _).map φ))
    (hH : ∀ {K L : CochainComplex A ℤ} (φ : K ⟶ L), QuasiIso ((a.mapHomologicalComplex _).map φ) →
      QuasiIso (((Λ.F ⋙ H).mapHomologicalComplex _).map φ))
    {K L : CochainComplex A ℤ} (φ : K ⟶ L) (hφ : QuasiIso ((a.mapHomologicalComplex _).map φ))
    (n : ℕ) :
    QuasiIso ((((Λ.chainComplexFunctor ⋙ HomologicalComplex.eval A (ComplexShape.down ℕ) n) ⋙
      H).mapHomologicalComplex _).map φ) := by
  obtain rfl : z = Preadditive.preadditiveHasZeroMorphisms := Subsingleton.elim _ _
  exact quasiIso_map_resolutionTerm (Λ := Λ) (a := a) H hF hH φ hφ n

end ClassicalLanglands.DerivedTensor
