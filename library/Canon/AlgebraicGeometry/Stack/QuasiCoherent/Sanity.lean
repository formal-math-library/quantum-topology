import Canon.AlgebraicGeometry.Stack.QuasiCoherent
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Finiteness.Cardinality

universe u u'

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry ChangeOfRings

namespace CategoryTheory.Pseudofunctor.QuasiCoherentSanity

set_option backward.isDefEq.respectTransparency false in
/-- For a ring map `φ : A → B`, a semilinear map `A^(I) → B^(I)` sending basis vectors to
basis vectors has adjoint `B ⊗_A A^(I) → B^(I)` an isomorphism. -/
theorem isIso_homEquiv_symm_of_single {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    {ι : Type u}
    (g : ModuleCat.of A (ι →₀ A) ⟶ (ModuleCat.restrictScalars φ).obj (ModuleCat.of B (ι →₀ B)))
    (hg : ∀ i : ι, g (Finsupp.single i 1) = Finsupp.single i (1 : B)) :
    IsIso ((ModuleCat.ExtendRestrictScalarsAdj.homEquiv φ).symm g) := by
  let : Module A B := Module.compHom B φ
  set g' := (ModuleCat.ExtendRestrictScalarsAdj.homEquiv φ).symm g
  have h1 : ∀ m : ι →₀ A, g' ((1 : B) ⊗ₜ[A,φ] m) = g m := fun m => one_smul B (g m)
  have hgm : ∀ (a : A) (m : ι →₀ A), (g (a • m) : ι →₀ B) = φ a • (g m : ι →₀ B) :=
    fun a m => map_smul g.hom a m
  let ψ : ModuleCat.of B (ι →₀ B) ⟶ (ModuleCat.extendScalars φ).obj (ModuleCat.of A (ι →₀ A)) :=
    ModuleCat.ofHom (Finsupp.linearCombination B fun i => (1 : B) ⊗ₜ[A,φ] Finsupp.single i (1 : A))
  have hψ : ∀ i : ι, ψ (Finsupp.single i 1) = (1 : B) ⊗ₜ[A,φ] Finsupp.single i (1 : A) :=
    fun i => (Finsupp.linearCombination_single B (1 : B) i).trans (one_smul B _)
  refine ⟨ψ, ?_, ?_⟩
  · apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change ψ (g' ((1 : B) ⊗ₜ[A,φ] m)) = (1 : B) ⊗ₜ[A,φ] m
    rw [h1]
    induction m using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, TensorProduct.tmul_zero]
    | add m n hm hn => rw [map_add, map_add, hm, hn, TensorProduct.tmul_add]
    | single i a =>
      have hs : Finsupp.single i a = a • Finsupp.single i (1 : A) :=
        (Finsupp.smul_single_one i a).symm
      have e : (g (Finsupp.single i a) : ι →₀ B) = φ a • Finsupp.single i (1 : B) := by
        rw [hs, hgm, hg]
      rw [e, map_smul, hψ, TensorProduct.smul_tmul', hs, ← TensorProduct.smul_tmul]
      try rfl
  · apply ModuleCat.hom_ext
    apply Finsupp.basisSingleOne.ext
    intro i
    change g' (ψ (Finsupp.single i 1)) = Finsupp.single i 1
    rw [hψ, h1, hg]

section Free

variable {Y : Scheme.{u}} (F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'})

set_option backward.isDefEq.respectTransparency false in
/-- The free sheaf `O_M^(I)` on a stack `M`, with `O_M^(I)(Spec A → M) = A^(I)` and
restrictions sending basis vectors to basis vectors. It is quasi-coherent because
`B ⊗_A A^(I) ≅ B^(I)`. -/
noncomputable def freeSheaf (ι : Type u) : F.QuasiCoherentSheaf where
  toPresheafOfModules := PresheafOfModules.freeObj ((Functor.const _).obj ι)
  isIso_baseChange _ := isIso_homEquiv_symm_of_single _ _ fun i => ModuleCat.freeDesc_apply _ i

/-- On any stack with an fpqc-presentation, the free sheaf `O_M^(I)` on a finite set `I`
is finitely presented. `isFinitePresentation_freeSheaf_fin_two` applies it. -/
theorem isFinitePresentation_freeSheaf (P : F.Presentation) (ι : Type u) [Finite ι] :
    (freeSheaf F ι).IsFinitePresentation :=
  ⟨P, fun T hT g => (inferInstance : Module.FinitePresentation
    (F.affineStructurePresheaf.obj (op (⟨⟨T, (F.map g.op.toLoc).toFunctor.obj P.x⟩, hT⟩ :
      F.AffineOver)))
    (ι →₀ F.affineStructurePresheaf.obj (op (⟨⟨T, (F.map g.op.toLoc).toFunctor.obj P.x⟩, hT⟩ :
      F.AffineOver))))⟩

/-- On a pseudofunctor with no fpqc-presentation no quasi-coherent sheaf is finitely
presented. The closed degenerate case `not_isFinitePresentation_freeSheaf_emptyStack` applies it. -/
theorem not_isFinitePresentation_of_isEmpty [IsEmpty F.Presentation] (Q : F.QuasiCoherentSheaf) :
    ¬ Q.IsFinitePresentation := by
  rintro ⟨P, -⟩
  exact isEmptyElim P

end Free

/-- The point stack over `Y`, in which every fibre is the one-object discrete category. -/
abbrev pointStack (Y : Scheme.{u}) : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  ((Functor.const (Over Y)ᵒᵖ).obj (Cat.of (Discrete PUnit.{u + 1}))).toPseudofunctor'

/-- The unique object of a fibre of the point stack. -/
def pointStackPt {Y : Scheme.{u}} (T : Over Y) : (pointStack Y).obj (.mk (op T)) :=
  Discrete.mk PUnit.unit

/-- In the point stack every Isom presheaf over `S` is represented by `S` itself. -/
noncomputable def pointStackRep (Y : Scheme.{u}) {S : Over Y}
    (a b : (pointStack Y).obj ⟨op S⟩) :
    ((pointStack Y).presheafHom a b).RepresentableBy (Over.mk (𝟙 S)) where
  homEquiv :=
    { toFun := fun _ => Discrete.eqToHom (Subsingleton.elim _ _)
      invFun := fun _ => Over.mkIdTerminal.from _
      left_inv := fun _ => Over.mkIdTerminal.hom_ext _ _
      right_inv := fun x => by rcases x with ⟨⟨⟩⟩; rfl }
  homEquiv_comp := fun _ _ => by rfl

/-- The identity `Y → Y` is an fpqc-presentation of the point stack over `Y`. -/
noncomputable def pointStackPresentation (Y : Scheme.{u}) : (pointStack Y).Presentation where
  X := Over.mk (𝟙 Y)
  x := pointStackPt _
  isRepresentableWith := by
    intro T t
    refine ⟨Over.mk (𝟙 _), pointStackRep Y _ _, ?_⟩
    have : IsIso (prod.snd : Over.mk (𝟙 Y) ⨯ T ⟶ T) :=
      (BinaryFan.isLimit_iff_isIso_snd Over.mkIdTerminal _).1 ⟨limit.isLimit _⟩
    have : IsIso (prod.snd : Over.mk (𝟙 Y) ⨯ T ⟶ T).left :=
      (Over.forget Y).map_isIso (prod.snd : Over.mk (𝟙 Y) ⨯ T ⟶ T)
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> dsimp <;> rw [Category.id_comp] <;>
      first | exact MorphismProperty.of_isIso _ _ | infer_instance

/-- Test (Goerss's exact-sequence form with `J = ∅`): on `Spec ℤ` viewed as a stack over
itself, the free sheaf `O^(2)` is finitely presented.
Catalogue: ht-def-finitely-presented-quasi-coherent-sheaf-on-an-fpqc-algebraic. -/
theorem isFinitePresentation_freeSheaf_fin_two :
    (freeSheaf (pointStack (Spec (CommRingCat.of ℤ))) (ULift.{0} (Fin 2))).IsFinitePresentation :=
  isFinitePresentation_freeSheaf _ (pointStackPresentation _) _

/-- Degenerate case (empty base): over an empty scheme `Y` every chart is empty and
`Γ(∅, O) = 0`, so even the free sheaf `O^(ℕ)` on the point stack is finitely presented. The
charts with `T = ∅` impose no condition (contrast `not_isFinitePresentation_freeSheaf_nat`).
Catalogue: ht-def-finitely-presented-quasi-coherent-sheaf-on-an-fpqc-algebraic. -/
theorem isFinitePresentation_freeSheaf_of_isEmpty (Y : Scheme.{u}) [IsEmpty Y] :
    (freeSheaf (pointStack Y) (ULift.{u} ℕ)).IsFinitePresentation := by
  refine ⟨pointStackPresentation Y, fun T hT g => ?_⟩
  have : IsEmpty T.left := ⟨fun t => isEmptyElim (T.hom t)⟩
  exact (inferInstance : Module.FinitePresentation Γ(T.left, ⊤) (ULift.{u} ℕ →₀ Γ(T.left, ⊤)))

/-- Non-instance: on the point stack over a non-empty scheme `Y`, the free sheaf `O^(ℕ)` of
countable rank is not finitely presented. Every presentation `X → Y` has `X ≠ ∅`, and on an affine
chart `Spec R → X` with `R ≠ 0` the module `R^(ℕ)` is not even finitely generated.
Catalogue: ht-def-finitely-presented-quasi-coherent-sheaf-on-an-fpqc-algebraic. -/
theorem not_isFinitePresentation_freeSheaf_nat (Y : Scheme.{u}) [Nonempty Y] :
    ¬ (freeSheaf (pointStack Y) (ULift.{u} ℕ)).IsFinitePresentation := by
  rintro ⟨P, hP⟩
  obtain ⟨W, -, hW⟩ := P.isRepresentableWith (Over.mk (𝟙 Y)) (pointStackPt _)
  obtain ⟨⟨hS, -⟩, -⟩ := hW
  obtain ⟨w, -⟩ := hS.surj (Classical.arbitrary Y)
  let x : P.X.left := (prod.fst : P.X ⨯ Over.mk (𝟙 Y) ⟶ P.X).left (W.hom.left w)
  obtain ⟨i, y, -⟩ := P.X.left.affineCover.exists_eq x
  let T : Over Y := Over.mk (P.X.left.affineCover.f i ≫ P.X.hom)
  have hT : IsAffine T.left := Scheme.isAffine_affineCover _ i
  have h : Module.FinitePresentation Γ(T.left, ⊤) (ULift.{u} ℕ →₀ Γ(T.left, ⊤)) :=
    hP T hT (Over.homMk (P.X.left.affineCover.f i) rfl)
  have : Nonempty (⊤ : T.left.Opens) := ⟨⟨y, trivial⟩⟩
  have : Nontrivial Γ(T.left, ⊤) := Scheme.component_nontrivial _ _
  exact Module.not_finite_of_infinite_basis (R := Γ(T.left, ⊤))
    (Finsupp.basisSingleOne (ι := ULift.{u} ℕ)) inferInstance

/-- The empty stack over `Y`, in which every fibre is empty. -/
abbrev emptyStack (Y : Scheme.{u}) : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  ((Functor.const (Over Y)ᵒᵖ).obj (Cat.of (Discrete PEmpty.{u + 1}))).toPseudofunctor'

/-- The empty stack has no fpqc-presentation (a presentation needs an object `x`). -/
instance (Y : Scheme.{u}) : IsEmpty (emptyStack Y).Presentation :=
  ⟨fun P => (P.x : Discrete PEmpty).as.elim⟩

/-- Degenerate case (empty stack): on the empty stack over any `Y` the free sheaf `O^(I)` is not
finitely presented, for any `I` (finite or not), since there is no presentation to read it through.
Catalogue: ht-def-finitely-presented-quasi-coherent-sheaf-on-an-fpqc-algebraic. -/
theorem not_isFinitePresentation_freeSheaf_emptyStack (Y : Scheme.{u}) (ι : Type u) :
    ¬ (freeSheaf (emptyStack Y) ι).IsFinitePresentation :=
  not_isFinitePresentation_of_isEmpty _ _

end CategoryTheory.Pseudofunctor.QuasiCoherentSanity
