import Canon.CategoryTheory.Triangulated.FiberCofiber
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.LinearAlgebra.Dimension.Constructions
import Canon.Models.NerveCofiberAb
import Canon.Models.NerveFiberAb

universe w u

open CategoryTheory Limits Opposite ZeroObject

namespace SSet

open Simplicial MonoidalCategory

section Sequences

variable {X : SSet.{u}} {x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y}
  {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y}

/-- In a stable ∞-category, a triangle is a fiber sequence if and only if it is a cofiber
sequence. -/
theorem IsStableCategory.isFiberSequence_iff_isCofiberSequence (hX : IsStableCategory X)
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) :
    IsFiberSequenceSquare τ₁ τ₂ ↔ IsCofiberSequence τ₁ τ₂ :=
  ⟨fun hs ↦ ⟨hs.1, (hX.pullback_iff_pushout τ₁ τ₂ hs.1).1 hs.2⟩,
    fun hs ↦ ⟨hs.1, (hX.pullback_iff_pushout τ₁ τ₂ hs.1).2 hs.2⟩⟩

/-- In any simplicial set (in particular any quasi-category, stable or not), a fiber sequence
exhibits `x''` as a limit of the cospan `x ⟶ y ⟵ y''`: there is a limit cone over it whose
naturality square along `f` is `τ₂`. A pushout square gives no such cone. -/
theorem IsFiberSequenceSquare.exists_isLimitCone {τ₁ : Edge.CompStruct f'' g h}
    {τ₂ : Edge.CompStruct g'' f h} (hs : IsFiberSequenceSquare τ₁ τ₂) :
    ∃ c : (coneSpace (hornCospan f g)) _⦋0⦌, IsLimitCone c ∧
      squareTriangle (coneSquare c horn₂₂.ι₀₂) 0 = τ₂.simplex := by
  obtain ⟨c, h₂, -, -, -, hc⟩ := hs.2
  exact ⟨c, hc, h₂⟩

/-- In any simplicial set (in particular any quasi-category, stable or not), a cofiber sequence
exhibits `y` as a colimit of the span `x ⟵ x'' ⟶ y''`: there is a colimit cocone under it whose
naturality square along `g''` is `τ₂`. A pullback square gives no such cocone. -/
theorem IsCofiberSequence.exists_isColimitCocone {τ₁ : Edge.CompStruct f'' g h}
    {τ₂ : Edge.CompStruct g'' f h} (hs : IsCofiberSequence τ₁ τ₂) :
    ∃ c : (coconeSpace (hornSpan g'' f'')) _⦋0⦌, IsColimitCocone c ∧
      squareTriangle (coconeSquare c horn₂₀.ι₀₁) 1 = τ₂.simplex := by
  obtain ⟨c, h₂, -, -, -, hc⟩ := hs.2
  exact ⟨c, hc, h₂⟩

end Sequences

variable {X : SSet.{u}}

/-- Every edge of a stable ∞-category has a fiber. -/
theorem IsStableCategory.nonempty_fiber (hX : IsStableCategory X) {x y : X _⦋0⦌}
    (f : Edge x y) : Nonempty f.Fiber := by
  obtain ⟨x'', y'', f'', g, g'', h, τ₁, τ₂, hz, hp⟩ := hX.exists_fiber f
  exact ⟨⟨x'', y'', g'', f'', g, h, τ₁, τ₂, hz, hp⟩⟩

/-- Every edge of a stable ∞-category has a cofiber. -/
theorem IsStableCategory.nonempty_cofiber (hX : IsStableCategory X) {x'' x : X _⦋0⦌}
    (g'' : Edge x'' x) : Nonempty g''.Cofiber := by
  obtain ⟨y'', y, f'', g, f, h, τ₁, τ₂, hz, hp⟩ := hX.exists_cofiber g''
  exact ⟨⟨y, y'', f, f'', g, h, τ₁, τ₂, hz, hp⟩⟩

/-- In a stable ∞-category every square of `M_Σ` is also a pullback square (`X ≃ Ω ΣX`). -/
theorem IsStableCategory.isPullbackSquare_of_mem_suspensionSquares (hX : IsStableCategory X)
    {F : ((ihom (Δ[1] ⊗ Δ[1])).obj X) _⦋0⦌} (hF : F ∈ (suspensionSquares X).obj (op ⦋0⦌)) :
    ∃ (x'' x y'' y : X _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y) (g'' : Edge x'' x)
      (f : Edge x y) (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h)
      (τ₂ : Edge.CompStruct g'' f h), τ₁.simplex = squareTriangle (homOfVertex F) 1 ∧
        τ₂.simplex = squareTriangle (homOfVertex F) 0 ∧ IsPullbackSquare τ₁ τ₂ := by
  have hF' := hF (𝟙 _)
  rw [op_id, Functor.map_id_apply] at hF'
  obtain ⟨x'', x, y'', y, f'', g, g'', f, h, τ₁, τ₂, h₁, h₂, -, hz, hp⟩ := hF'
  exact ⟨x'', x, y'', y, f'', g, g'', f, h, τ₁, τ₂, h₁, h₂,
    (hX.pullback_iff_pushout τ₁ τ₂ hz).2 hp⟩

/-- A fiber of `f : x ⟶ y` (in any simplicial set) is a limit of the cospan `x ⟶ y ⟵ 0`: there
is a limit cone over it whose naturality square along `f` is the fiber's triangle through `x`. -/
theorem Edge.Fiber.exists_isLimitCone {x y : X _⦋0⦌} {f : Edge x y} (F : f.Fiber) :
    ∃ c : (coneSpace (hornCospan f F.fromZero)) _⦋0⦌, IsLimitCone c ∧
      squareTriangle (coneSquare c horn₂₂.ι₀₂) 0 = F.τ₂.simplex :=
  F.isFiberSequence.exists_isLimitCone

/-- A cofiber of `g : x ⟶ x'` (in any simplicial set) is a colimit of the span `x' ⟵ x ⟶ 0`:
there is a colimit cocone under it whose naturality square along `g` is the cofiber's triangle
through `x'`. -/
theorem Edge.Cofiber.exists_isColimitCocone {x x' : X _⦋0⦌} {g : Edge x x'} (F : g.Cofiber) :
    ∃ c : (coconeSpace (hornSpan g F.toZero)) _⦋0⦌, IsColimitCocone c ∧
      squareTriangle (coconeSquare c horn₂₀.ι₀₁) 1 = F.τ₂.simplex :=
  F.isCofiberSequence.exists_isColimitCocone

/-- In any simplicial set, a square of `M_Σ` is the naturality square of a colimit cocone under
its span `0 ⟵ X ⟶ 0'` (its corner `(1, 1)` is a colimit, the suspension `ΣX`). -/
theorem exists_isColimitCocone_of_mem_suspensionSquares
    {F : ((ihom (Δ[1] ⊗ Δ[1])).obj X) _⦋0⦌} (hF : F ∈ (suspensionSquares X).obj (op ⦋0⦌)) :
    ∃ (x'' x y'' y : X _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y) (g'' : Edge x'' x)
      (f : Edge x y) (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h)
      (τ₂ : Edge.CompStruct g'' f h) (c : (coconeSpace (hornSpan g'' f'')) _⦋0⦌),
        τ₁.simplex = squareTriangle (homOfVertex F) 1 ∧
        τ₂.simplex = squareTriangle (homOfVertex F) 0 ∧ IsColimitCocone c ∧
        squareTriangle (coconeSquare c horn₂₀.ι₀₁) 1 = τ₂.simplex := by
  have hF' := hF (𝟙 _)
  rw [op_id, Functor.map_id_apply] at hF'
  obtain ⟨x'', x, y'', y, f'', g, g'', f, h, τ₁, τ₂, h₁, h₂, -, -, c, hc₂, -, -, -, hc⟩ := hF'
  exact ⟨x'', x, y'', y, f'', g, g'', f, h, τ₁, τ₂, c, h₁, h₂, hc, hc₂⟩

namespace FiberCofiberSanity

/-- A pullback of terminal simplicial sets is terminal. -/
noncomputable def isTerminalPullback {A B Z : SSet.{u}} (f : A ⟶ Z) (g : B ⟶ Z)
    (hA : IsTerminal A) (hB : IsTerminal B) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun T ↦ pullback.lift (hA.from T) (hB.from T) (hZ.hom_ext _ _))
    (fun _ _ ↦ pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _))

/-- A product of terminal simplicial sets is terminal. -/
noncomputable def isTerminalTensor {A B : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun T ↦ CartesianMonoidalCategory.lift (hA.from T) (hB.from T))
    (fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _))

/-- An exponential of a terminal simplicial set is terminal. -/
noncomputable def isTerminalIhom (A : SSet.{u}) {Z : SSet.{u}} (hZ : IsTerminal Z) :
    IsTerminal ((ihom A).obj Z) :=
  IsTerminal.ofUniqueHom (fun _ ↦ MonoidalClosed.curry (hZ.from _))
    (fun _ _ ↦ MonoidalClosed.uncurry_injective (hZ.hom_ext _ _))

/-- Mapping spaces of a terminal simplicial set are terminal. -/
noncomputable def isTerminalHomSpace {Q : SSet.{u}} (hQ : IsTerminal Q) (a b : Q _⦋0⦌) :
    IsTerminal (homSpace Q a b) :=
  isTerminalPullback _ _ (isTerminalIhom Δ[1] hQ) stdSimplex.isTerminalObj₀
    (isTerminalTensor hQ hQ)

/-- Cocone spaces in a terminal simplicial set are terminal. -/
noncomputable def isTerminalCoconeSpace {K Z : SSet.{u}} (hZ : IsTerminal Z) (p : K ⟶ Z) :
    IsTerminal (coconeSpace p) :=
  isTerminalPullback _ _ (isTerminalIhom K (isTerminalIhom Δ[1] hZ)) hZ
    (isTerminalTensor (isTerminalIhom K (isTerminalIhom Δ[0] hZ))
      (isTerminalIhom K (isTerminalIhom Δ[0] hZ)))

/-- Cone spaces in a terminal simplicial set are terminal. -/
noncomputable def isTerminalConeSpace {K Z : SSet.{u}} (hZ : IsTerminal Z) (p : K ⟶ Z) :
    IsTerminal (coneSpace p) :=
  isTerminalPullback _ _ (isTerminalIhom K (isTerminalIhom Δ[1] hZ)) hZ
    (isTerminalTensor (isTerminalIhom K (isTerminalIhom Δ[0] hZ))
      (isTerminalIhom K (isTerminalIhom Δ[0] hZ)))

/-- The map from a terminal simplicial set to the point is a trivial fibration. -/
theorem trivialFibrations_toUnit_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (CartesianMonoidalCategory.toUnit Y) := by
  have : IsIso (CartesianMonoidalCategory.toUnit Y) :=
    ⟨⟨hY.from _, hY.hom_ext _ _, CartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- Every vertex of a terminal simplicial set is a zero vertex. -/
theorem isZeroVertex_of_isTerminal {Z : SSet.{u}} (hZ : IsTerminal Z) (z : Z _⦋0⦌) :
    IsZeroVertex Z z :=
  ⟨fun w ↦ trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hZ z w),
    fun w ↦ trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hZ w z)⟩

/-- The `2`-simplices of `Δ[0]` form a subsingleton. -/
theorem subsingleton_stdSimplex_zero_two : Subsingleton ((Δ[0] : SSet.{u}) _⦋2⦌) :=
  stdSimplex.objEquiv.subsingleton

end FiberCofiberSanity

open FiberCofiberSanity

/-- Degenerate case: the constant square at the vertex of `Δ[0]` (a zero vertex of a
quasi-category) is a fiber sequence. -/
theorem isFiberSequenceSquare_stdSimplex_zero (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsFiberSequenceSquare (Edge.CompStruct.idCompId v) (Edge.CompStruct.idCompId v) := by
  have := subsingleton_stdSimplex_zero_two.{u}
  exact ⟨isZeroVertex_of_isTerminal stdSimplex.isTerminalObj₀ v,
    yonedaEquiv ((isTerminalConeSpace stdSimplex.isTerminalObj₀ _).from Δ[0]),
    Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
    fun w ↦ trivialFibrations_toUnit_of_isTerminal
      (isTerminalHomSpace (isTerminalConeSpace stdSimplex.isTerminalObj₀ _) w _)⟩

/-- Degenerate case: the constant square at the vertex of `Δ[0]` is a cofiber sequence. -/
theorem isCofiberSequence_stdSimplex_zero (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsCofiberSequence (Edge.CompStruct.idCompId v) (Edge.CompStruct.idCompId v) := by
  have := subsingleton_stdSimplex_zero_two.{u}
  exact ⟨isZeroVertex_of_isTerminal stdSimplex.isTerminalObj₀ v,
    yonedaEquiv ((isTerminalCoconeSpace stdSimplex.isTerminalObj₀ _).from Δ[0]),
    Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
    fun w ↦ trivialFibrations_toUnit_of_isTerminal
      (isTerminalHomSpace (isTerminalCoconeSpace stdSimplex.isTerminalObj₀ _) _ w)⟩

/-- Degenerate case: the identity of the vertex of `Δ[0]` has a fiber (itself). -/
theorem nonempty_fiber_stdSimplex_zero (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    Nonempty (Edge.id v).Fiber :=
  ⟨⟨v, v, Edge.id v, Edge.id v, Edge.id v, Edge.id v, Edge.CompStruct.idCompId v,
    Edge.CompStruct.idCompId v, isFiberSequenceSquare_stdSimplex_zero v⟩⟩

/-- Degenerate case: the identity of the vertex of `Δ[0]` has a cofiber (itself). -/
theorem nonempty_cofiber_stdSimplex_zero (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    Nonempty (Edge.id v).Cofiber :=
  ⟨⟨v, v, Edge.id v, Edge.id v, Edge.id v, Edge.id v, Edge.CompStruct.idCompId v,
    Edge.CompStruct.idCompId v, isCofiberSequence_stdSimplex_zero v⟩⟩

/-- Degenerate case: every square of `Δ[0]` (the constant square at its zero vertex) lies in
`M_Σ`. -/
theorem mem_suspensionSquares_stdSimplex_zero
    (F : ((ihom (Δ[1] ⊗ Δ[1])).obj (Δ[0] : SSet.{u})) _⦋0⦌) :
    F ∈ (suspensionSquares (Δ[0] : SSet.{u})).obj (op ⦋0⦌) := fun _ ↦ by
  have := subsingleton_stdSimplex_zero_two.{u}
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  exact ⟨v, v, v, v, Edge.id v, Edge.id v, Edge.id v, Edge.id v, Edge.id v,
    Edge.CompStruct.idCompId v, Edge.CompStruct.idCompId v, Subsingleton.elim _ _,
    Subsingleton.elim _ _, isZeroVertex_of_isTerminal stdSimplex.isTerminalObj₀ v,
    isZeroVertex_of_isTerminal stdSimplex.isTerminalObj₀ v,
    (isCofiberSequence_stdSimplex_zero v).2⟩

end SSet

namespace CategoryTheory

namespace Square

variable {C : Type*} [Category* C]

/-- The top map of a fiber sequence is a kernel of its right map. -/
theorem IsFiberSequence.isKernel [HasZeroMorphisms C] {sq : Square C}
    (h : sq.IsFiberSequence) :
    ∃ w : sq.f₁₂ ≫ sq.f₂₄ = 0, Nonempty (IsLimit (KernelFork.ofι sq.f₁₂ w)) := by
  have hp : IsPullback sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄ := h.2
  refine ⟨by rw [sq.fac, h.1.eq_of_src sq.f₃₄ 0, comp_zero], ⟨KernelFork.IsLimit.ofι _ _
    (fun k hk ↦ hp.lift k 0 (by simp [hk])) (fun k hk ↦ hp.lift_fst _ _ _)
    (fun k hk m hm ↦ hp.hom_ext (by rw [hm, hp.lift_fst]) (h.1.eq_of_tgt _ _))⟩⟩

/-- The fiber of an isomorphism is zero: a fiber sequence whose right map is invertible has a
zero top-left corner. -/
theorem IsFiberSequence.isZero_X₁_of_isIso [HasZeroMorphisms C] {sq : Square C}
    (h : sq.IsFiberSequence) [IsIso sq.f₂₄] : IsZero sq.X₁ := by
  obtain ⟨w, _⟩ := h.isKernel
  have h₁₂ : sq.f₁₂ = 0 := (cancel_mono sq.f₂₄).1 (by rw [w, zero_comp])
  have hp : IsPullback sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄ := h.2
  rw [IsZero.iff_id_eq_zero]
  exact hp.hom_ext (by simp [h₁₂]) (h.1.eq_of_tgt _ _)

/-- The right map of a cofiber sequence is a cokernel of its top map. -/
theorem IsCofiberSequence.isCokernel [HasZeroMorphisms C] {sq : Square C}
    (h : sq.IsCofiberSequence) :
    ∃ w : sq.f₁₂ ≫ sq.f₂₄ = 0, Nonempty (IsColimit (CokernelCofork.ofπ sq.f₂₄ w)) := by
  have hp : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄ := h.2
  refine ⟨by rw [sq.fac, h.1.eq_of_src sq.f₃₄ 0, comp_zero], ⟨CokernelCofork.IsColimit.ofπ _ _
    (fun k hk ↦ hp.desc k 0 (by simp [hk])) (fun k hk ↦ hp.inl_desc _ _ _)
    (fun k hk m hm ↦ hp.hom_ext (by rw [hm, hp.inl_desc]) (h.1.eq_of_src _ _))⟩⟩

/-- The cofiber of an isomorphism is zero: a cofiber sequence whose top map is invertible has a
zero bottom-right corner. -/
theorem IsCofiberSequence.isZero_X₄_of_isIso [HasZeroMorphisms C] {sq : Square C}
    (h : sq.IsCofiberSequence) [IsIso sq.f₁₂] : IsZero sq.X₄ := by
  obtain ⟨w, _⟩ := h.isCokernel
  have h₂₄ : sq.f₂₄ = 0 := (cancel_epi sq.f₁₂).1 (by rw [w, comp_zero])
  have hp : IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄ := h.2
  rw [IsZero.iff_id_eq_zero]
  exact hp.hom_ext (by simp [h₂₄]) (h.1.eq_of_src _ _)

end Square

namespace Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- The map `fib g ⟶ X` of a fiber of `g` is a kernel of `g`. -/
theorem Fiber.isKernel {X Y : C} {g : X ⟶ Y} (F : Fiber g) :
    ∃ w : F.ι ≫ g = 0, Nonempty (IsLimit (KernelFork.ofι F.ι w)) :=
  F.isFiberSequence.isKernel

/-- The fiber of an identity is zero. -/
theorem Fiber.isZero_obj_id {X : C} (F : Fiber (𝟙 X)) : IsZero F.obj :=
  haveI : IsIso (Square.mk F.ι F.toZero (𝟙 X) F.fromZero F.w).f₂₄ := inferInstanceAs (IsIso (𝟙 X))
  F.isFiberSequence.isZero_X₁_of_isIso

/-- The map `Y ⟶ cofib g` of a cofiber of `g` is a cokernel of `g`. -/
theorem Cofiber.isCokernel {X Y : C} {g : X ⟶ Y} (F : Cofiber g) :
    ∃ w : g ≫ F.π = 0, Nonempty (IsColimit (CokernelCofork.ofπ F.π w)) :=
  F.isCofiberSequence.isCokernel

/-- The cofiber of an identity is zero. -/
theorem Cofiber.isZero_obj_id {X : C} (F : Cofiber (𝟙 X)) : IsZero F.obj :=
  haveI : IsIso (Square.mk (𝟙 X) F.toZero F.π F.fromZero F.w).f₁₂ := inferInstanceAs (IsIso (𝟙 X))
  F.isCofiberSequence.isZero_X₄_of_isIso

end Limits

section Boundary

variable {C : Type*} [Category* C]

/-- Naturality in the target: the boundary map along `d ≫ c` is the one along `c` followed by
`H^{n+1}(d)`. -/
theorem cohomologyBoundary_comp {A : Type*} [Category* A] (S : C ⥤ C) (H : ℤ → Cᵒᵖ ⥤ A)
    (δ : ∀ n, H n ≅ S.op ⋙ H (n + 1)) {C' C'' D : C} (d : D ⟶ C'') (c : C'' ⟶ S.obj C')
    (n : ℤ) :
    cohomologyBoundary S H δ (d ≫ c) n = cohomologyBoundary S H δ c n ≫ (H (n + 1)).map d.op := by
  simp [cohomologyBoundary]

namespace Pretriangulated

variable [HasShift C ℤ] [HasZeroObject C] [HasZeroMorphisms C] {A : Type*} [Category* A]

/-- For the triangle `X ⟶ 0 ⟶ X⟦1⟧ ⟶ X⟦1⟧` with third map the identity, the boundary map is the
suspension isomorphism `δ^n_X` itself (no sign). -/
theorem cohomologyBoundary_shift_id [Preadditive A] (H : ℤ → Cᵒᵖ ⥤ A)
    (δ : ∀ n, H n ≅ (shiftFunctor C (1 : ℤ)).op ⋙ H (n + 1)) (X : C) (n : ℤ) :
    cohomologyBoundary H δ (Triangle.mk (0 : X ⟶ 0) (0 : 0 ⟶ X⟦(1 : ℤ)⟧) (𝟙 _)) n =
      (δ n).hom.app (op X) := by
  show (δ n).hom.app (op X) ≫ (H (n + 1)).map (𝟙 (X⟦(1 : ℤ)⟧)).op = _
  simp

end Pretriangulated

namespace Pretriangulated

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {A : Type*} [Category* A]
  [HasZeroMorphisms A]

/-- On a distinguished triangle `T`, the boundary map followed by `H^{n+1}(T.mor₂)` vanishes
(`∂` lands in the kernel of `H^{n+1}(C'') ⟶ H^{n+1}(C)`, part of the long exact sequence). -/
theorem cohomologyBoundary_comp_map_mor₂ (H : ℤ → Dᵒᵖ ⥤ A) [∀ n, (H n).PreservesZeroMorphisms]
    (δ : ∀ n, H n ≅ (shiftFunctor D (1 : ℤ)).op ⋙ H (n + 1)) (T : Triangle D)
    (hT : T ∈ distTriang D) (n : ℤ) :
    cohomologyBoundary H δ T n ≫ (H (n + 1)).map T.mor₂.op = 0 := by
  dsimp only [cohomologyBoundary, CategoryTheory.cohomologyBoundary]
  rw [Category.assoc, ← Functor.map_comp, ← op_comp, comp_distTriang_mor_zero₂₃ _ hT, op_zero,
    Functor.map_zero, comp_zero]

omit [HasZeroMorphisms A] in
/-- On the distinguished triangle `X ⟶ 0 ⟶ X⟦1⟧ ⟶ X⟦1⟧` (third map the identity, the cofiber
sequence `X → 0 → ΣX`), the boundary map is the suspension isomorphism `δ^n_X` (no sign). -/
theorem distCohomologyBoundary_contractible (H : ℤ → Dᵒᵖ ⥤ A)
    (δ : ∀ n, H n ≅ (shiftFunctor D (1 : ℤ)).op ⋙ H (n + 1)) (X : D) (n : ℤ) :
    distCohomologyBoundary H δ (Triangle.mk (0 : X ⟶ 0) 0 (𝟙 (X⟦(1 : ℤ)⟧)))
      (contractible_distinguished₂ X) n = (δ n).hom.app (op X) := by
  show (δ n).hom.app (op X) ≫ (H (n + 1)).map (𝟙 (X⟦(1 : ℤ)⟧)).op = _
  simp

/-- On a distinguished triangle, the boundary map followed by `H^{n+1}(T.mor₂)` vanishes. -/
theorem distCohomologyBoundary_comp_map_mor₂ (H : ℤ → Dᵒᵖ ⥤ A)
    [∀ n, (H n).PreservesZeroMorphisms]
    (δ : ∀ n, H n ≅ (shiftFunctor D (1 : ℤ)).op ⋙ H (n + 1)) (T : Triangle D)
    (hT : T ∈ distTriang D) (n : ℤ) :
    distCohomologyBoundary H δ T hT n ≫ (H (n + 1)).map T.mor₂.op = 0 := by
  dsimp only [distCohomologyBoundary, CategoryTheory.cohomologyBoundary]
  rw [Category.assoc, ← Functor.map_comp, ← op_comp, comp_distTriang_mor_zero₂₃ _ hT, op_zero,
    Functor.map_zero, comp_zero]

end Pretriangulated

namespace Pretriangulated.FiberCofiberSanity

/-- The complex `ℤ` in degree `0` is not zero in the homotopy category `K(ℤ-Mod)`. -/
theorem not_isZero_single :
    ¬ IsZero ((HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of ℤ ℤ))) := by
  intro h
  have h₀ := (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map_isZero h
  have h₁ := (h₀.of_iso ((HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} ℤ)
    (ComplexShape.up ℤ) 0).app _).symm).of_iso
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm
  have h₂ := congrArg (fun f ↦ f.hom (1 : ℤ)) (h₁.eq_of_src (𝟙 _) 0)
  simp at h₂

end Pretriangulated.FiberCofiberSanity

namespace Pretriangulated

/-- Lurie's cofiber sequence `X → 0 → ΣX` induces an equivalence `ΣX ≃ ΣX`, so the printed
boundary map is bijective. In `K(ℤ-Mod)`, with `H^n = (-)⟦-n⟧` (valued in `K(ℤ-Mod)ᵒᵖ`) and `δ`
from the shift isomorphisms, every distinguished triangle with zero middle object has an
isomorphism as boundary map: the triangle `X ⟶ 0 ⟶ X⟦1⟧` with third map `0` is not admitted. -/
theorem distCohomologyBoundary_isIso_of_isZero_obj₂ :
    ∀ (T : Triangle (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))) (hT : _),
      IsZero T.obj₂ →
        IsIso (distCohomologyBoundary (fun n ↦ (shiftFunctor _ (-n)).op)
          (fun n ↦ (NatIso.op (shiftFunctorAdd' _ (1 : ℤ) (-(n + 1)) (-n) (by omega))).symm)
          T hT 0) := by
  intro T hT h
  have := (Triangle.isZero₂_iff_isIso₃ T hT).1 h
  dsimp only [distCohomologyBoundary, CategoryTheory.cohomologyBoundary]
  infer_instance

/-- The near miss: `X ⟶ 0 ⟶ X⟦1⟧` with third map `0` has a zero middle object and is not
distinguished in `K(ℤ-Mod)` (`X` the complex `ℤ` in degree `0`). -/
theorem exists_not_distTriang_isZero_obj₂ :
    ∃ T : Triangle (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)),
      IsZero T.obj₂ ∧ T ∉ distTriang _ := by
  let X := (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj
    ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ))
  refine ⟨Triangle.mk (0 : X ⟶ 0) (0 : 0 ⟶ X⟦(1 : ℤ)⟧) 0, isZero_zero _, fun hT ↦ ?_⟩
  have h₃ : IsIso (0 : X⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧) :=
    (Triangle.isZero₂_iff_isIso₃ _ hT).1 (isZero_zero _)
  refine FiberCofiberSanity.not_isZero_single ?_
  exact ((shiftFunctor _ (-1 : ℤ)).map_isZero (IsZero.of_mono_zero (X⟦(1 : ℤ)⟧) (X⟦(1 : ℤ)⟧))).of_iso
    ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by omega)).app _).symm

end Pretriangulated

end Boundary

end CategoryTheory

namespace DerivedCategory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A]

/-- Compact elements are carried along isomorphisms of orders. -/
theorem isCompactElement_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β] (o : α ≃o β)
    {a : α} (h : IsCompactElement a) : IsCompactElement (o a) := by
  intro s u hs hd hu hau
  obtain ⟨x, hx, hax⟩ := h (o ⁻¹' s) (o.symm u) (hs.preimage o.surjective)
    (fun x hx y hy ↦ by
      obtain ⟨z, hz, h₁, h₂⟩ := hd _ hx _ hy
      exact ⟨o.symm z, by simpa using hz, o.le_symm_apply.2 h₁, o.le_symm_apply.2 h₂⟩)
    ⟨fun x hx ↦ o.le_symm_apply.2 (hu.1 hx), fun x hx ↦ o.symm_apply_le.2
      (hu.2 fun y hy ↦ o.symm_apply_le.1 (hx (by simpa using hy)))⟩ (o.le_symm_apply.2 hau)
  exact ⟨o x, hx, o.monotone hax⟩

omit [Abelian A] [HasDerivedCategory.{w} A] in
/-- Finite generation is carried along isomorphisms. -/
theorem isCompactElement_top_of_iso {P P' : A} (e : P ≅ P')
    (h : IsCompactElement (⊤ : Subobject P)) : IsCompactElement (⊤ : Subobject P') := by
  simpa using isCompactElement_of_orderIso (Subobject.mapIsoToOrderIso e) h

omit [Abelian A] [HasDerivedCategory.{w} A] in
/-- A Noetherian object is finitely generated. -/
theorem isCompactElement_top_of_isNoetherianObject (P : A) [IsNoetherianObject P] :
    IsCompactElement (⊤ : Subobject P) := by
  intro s u hs hd hu htop
  obtain ⟨x, hx, hmax⟩ := WellFounded.has_min (wellFounded_gt (α := Subobject P)) s hs
  refine ⟨x, hx, htop.trans (hu.2 fun y hy ↦ ?_)⟩
  obtain ⟨z, hz, hxz, hyz⟩ := hd x hx y hy
  rwa [eq_of_le_of_not_lt hxz (hmax z hz)]

/-- For modules over a ring, finitely generated has its usual sense. -/
theorem isCompactElement_top_iff_finite {R : Type u} [Ring R] (M : ModuleCat.{u} R) :
    IsCompactElement (⊤ : Subobject M) ↔ Module.Finite R M := by
  rw [Module.finite_def, Submodule.fg_iff_compact]
  exact ⟨fun h ↦ M.subobjectModule.map_top ▸ isCompactElement_of_orderIso M.subobjectModule h,
    fun h ↦ M.subobjectModule.symm.map_top ▸
      isCompactElement_of_orderIso M.subobjectModule.symm h⟩

/-- A finitely generated projective object placed in degree `0` is perfect. -/
theorem perfect_singleFunctor_obj (P : A) [Projective P]
    (hP : IsCompactElement (⊤ : Subobject P)) : perfect A ((singleFunctor A 0).obj P) := by
  refine ⟨(CochainComplex.singleFunctor A 0).obj P, ⟨0, 0, inferInstance, inferInstance⟩,
    fun i ↦ ?_, ⟨((singleFunctorIsoCompQ A 0).app P).symm⟩⟩
  by_cases hi : i = 0
  · subst hi
    exact ⟨Projective.of_iso (HomologicalComplex.singleObjXSelf _ 0 P).symm inferInstance,
      isCompactElement_top_of_iso (HomologicalComplex.singleObjXSelf _ 0 P).symm hP⟩
  · have h := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 P i hi
    refine ⟨Projective.of_iso h.isoZero.symm inferInstance, ?_⟩
    rintro s u ⟨x, hx⟩ - - -
    have : Epi x.arrow := ⟨fun f g _ ↦ h.eq_of_src f g⟩
    have : IsIso x.arrow := isIso_of_mono_of_epi _
    exact ⟨x, hx, (Subobject.eq_top_of_isIso_arrow x).ge⟩

/-- Over a Noetherian ring the homology of a perfect complex is finitely generated. -/
theorem perfect.finite_homology {R : Type u} [Ring R] [IsNoetherianRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] {X : DerivedCategory (ModuleCat.{u} R)}
    (h : perfect (ModuleCat.{u} R) X) (n : ℤ) :
    Module.Finite R ((homologyFunctor (ModuleCat.{u} R) n).obj X) := by
  obtain ⟨K, -, hK, ⟨e⟩⟩ := h
  have := (isCompactElement_top_iff_finite _).1 (hK n).2
  have : Module.Finite R (K.cycles n) := Module.Finite.of_injective (K.iCycles n).hom
    ((ModuleCat.mono_iff_injective _).1 inferInstance)
  have : Module.Finite R (K.homology n) := Module.Finite.of_surjective (K.homologyπ n).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  let i : K.homology n ≅ (homologyFunctor (ModuleCat.{u} R) n).obj X :=
    (homologyFunctorFactors _ n).symm.app K ≪≫ (homologyFunctor _ n).mapIso e
  exact Module.Finite.equiv i.toLinearEquiv

/-- A free abelian group of infinite rank, placed in degree `0`, is a bounded complex of
projective objects and is not perfect. -/
theorem not_perfect_singleFunctor_obj_finsupp [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    ¬ perfect (ModuleCat.{0} ℤ) ((singleFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ (ℕ →₀ ℤ))) := fun h ↦ by
  have := h.finite_homology 0
  let i : (homologyFunctor (ModuleCat.{0} ℤ) 0).obj ((singleFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ (ℕ →₀ ℤ))) ≅ ModuleCat.of ℤ (ℕ →₀ ℤ) :=
    (singleFunctorCompHomologyFunctorIso (ModuleCat.{0} ℤ) 0).app _
  have : Module.Finite ℤ (ℕ →₀ ℤ) := Module.Finite.equiv i.toLinearEquiv
  exact not_finite_iff_infinite.2 inferInstance
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ)))

/-- When every object is Noetherian, as for finite-dimensional modules, the perfect objects are
those of finite projective dimension. -/
theorem perfect_iff_of_isNoetherianObject (hA : ∀ P : A, IsNoetherianObject P)
    (X : DerivedCategory A) :
    perfect A X ↔ ∃ K : CochainComplex A ℤ, CochainComplex.bounded A K ∧
      (∀ i, Projective (K.X i)) ∧ Nonempty (Q.obj K ≅ X) :=
  ⟨fun ⟨K, hb, hK, e⟩ ↦ ⟨K, hb, fun i ↦ (hK i).1, e⟩, fun ⟨K, hb, hK, e⟩ ↦ ⟨K, hb, fun i ↦
    have := hA (K.X i); ⟨hK i, isCompactElement_top_of_isNoetherianObject _⟩, e⟩⟩

/-- Perfect objects are stable under the shift `[a]`, for every `a : ℤ`. -/
theorem perfect_shift {X : DerivedCategory A} (h : perfect A X) (a : ℤ) : perfect A (X⟦a⟧) := by
  obtain ⟨K, ⟨m, n, _, _⟩, hK, ⟨e⟩⟩ := h
  refine ⟨K⟦a⟧, ⟨m - a, n - a, K.isStrictlyGE_shift m a _ (by lia),
    K.isStrictlyLE_shift n a _ (by lia)⟩, fun i ↦ ?_,
    ⟨(Q.commShiftIso a).app K ≪≫ (shiftFunctor _ a).mapIso e⟩⟩
  exact ⟨Projective.of_iso (K.shiftFunctorObjXIso a i _ rfl).symm (hK _).1,
    isCompactElement_top_of_iso (K.shiftFunctorObjXIso a i _ rfl).symm (hK _).2⟩

/-- Perfect objects are bounded for the standard t-structure: `⊕ᵢ P[-i]` over infinitely many
`i`, or any object with unbounded cohomology, is not perfect. -/
theorem perfect.bounded {X : DerivedCategory A} (h : perfect A X) :
    (TStructure.t : Triangulated.TStructure (DerivedCategory A)).bounded X := by
  obtain ⟨K, ⟨m, n, _, _⟩, -, ⟨e⟩⟩ := h
  exact ⟨⟨m, TStructure.t.isGE_of_iso e m⟩, ⟨n, TStructure.t.isLE_of_iso e n⟩⟩

end DerivedCategory

namespace AlgebraicGeometry.Scheme

open DerivedCategory

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

omit [HasDerivedCategory.{w} X.Modules] in
/-- Finite presentation of sheaves of modules transports along isomorphisms. -/
theorem isFinitePresentation_of_iso {M N : SheafOfModules.{u} X.ringCatSheaf} (e : M ≅ N)
    (h : M.IsFinitePresentation) : N.IsFinitePresentation := by
  obtain ⟨σ, _⟩ := h.exists_quasicoherentData
  exact SheafOfModules.IsFinitePresentation.mk.{u, u, u}
    ⟨SheafOfModules.QuasicoherentData.ofIsIso.{u, u, u, u} e.hom σ, inferInstance⟩

/-- `D^b_coh(X)` is closed under isomorphisms in `D(𝒪_X-Mod)`. -/
theorem boundedCoherent_of_iso {K L : DerivedCategory X.Modules} (e : K ≅ L)
    (h : boundedCoherent X K) : boundedCoherent X L :=
  ⟨(TStructure.t : Triangulated.TStructure (DerivedCategory X.Modules)).bounded.prop_of_iso e h.1,
    fun n ↦ isFinitePresentation_of_iso ((homologyFunctor X.Modules n).mapIso e) (h.2 n)⟩

/-- `D^b_coh(X)` is stable under every shift `[a]`: it is not concentrated in degree `0`. -/
theorem boundedCoherent_shift {K : DerivedCategory X.Modules} (h : boundedCoherent X K) (a : ℤ) :
    boundedCoherent X (K⟦a⟧) :=
  ⟨(TStructure.t : Triangulated.TStructure (DerivedCategory X.Modules)).bounded.le_shift a _ h.1,
    fun n ↦ isFinitePresentation_of_iso
      (((homologyFunctor X.Modules 0).shiftIso a n (a + n) rfl).app K).symm (h.2 (a + n))⟩

/-- A sheaf of modules placed in degree `0` that is not finitely presented is not in
`D^b_coh(X)`. -/
theorem not_boundedCoherent_singleFunctor_obj {M : SheafOfModules.{u} X.ringCatSheaf}
    (hM : ¬ M.IsFinitePresentation) :
    ¬ boundedCoherent X ((singleFunctor X.Modules 0).obj M) := fun h ↦
  hM (isFinitePresentation_of_iso ((singleFunctorCompHomologyFunctorIso X.Modules 0).app M)
    (h.2 0))

end AlgebraicGeometry.Scheme

namespace CategoryTheory.Limits

section General

variable {C : Type*} [Category* C] [HasZeroObject C] [HasZeroMorphisms C]

/-- A kernel `ι : W ⟶ X` of `g : X ⟶ Y` (a limit kernel fork) is a fiber of `g`: the
square `ι`, `W ⟶ 0`, `g`, `0 ⟶ Y` is a pullback square with zero corner `0`. -/
noncomputable def Fiber.ofIsKernel {W X Y : C} (g : X ⟶ Y) (ι : W ⟶ X) (hw : ι ≫ g = 0)
    (h : IsLimit (KernelFork.ofι ι hw)) : Fiber g where
  obj := W
  zero := 0
  ι := ι
  toZero := 0
  fromZero := 0
  w := by rw [hw, zero_comp]
  isFiberSequence := ⟨isZero_zero C, Square.IsPullback.mk _ (PullbackCone.IsLimit.mk _
    (fun s ↦ h.lift (KernelFork.ofι s.fst (by rw [s.condition]; exact comp_zero)))
    (fun s ↦ by
      have := Fork.IsLimit.lift_ι h
        (t := KernelFork.ofι s.fst (by rw [s.condition]; exact comp_zero))
      simpa using this)
    (fun s ↦ (isZero_zero C).eq_of_tgt _ _)
    (fun s m hm _ ↦ Fork.IsLimit.hom_ext h (by rw [Fork.IsLimit.lift_ι h]; simpa using hm)))⟩

/-- A cokernel `π : Y ⟶ Z` of `g : X ⟶ Y` (a colimit cokernel cofork) is a cofiber of
`g`: the square `g`, `X ⟶ 0`, `π`, `0 ⟶ Z` is a pushout square with zero corner `0`. -/
noncomputable def Cofiber.ofIsCokernel {X Y Z : C} (g : X ⟶ Y) (π : Y ⟶ Z) (hw : g ≫ π = 0)
    (h : IsColimit (CokernelCofork.ofπ π hw)) : Cofiber g where
  obj := Z
  zero := 0
  π := π
  toZero := 0
  fromZero := 0
  w := by rw [hw, zero_comp]
  isCofiberSequence := ⟨isZero_zero C, Square.IsPushout.mk _ (PushoutCocone.IsColimit.mk _
    (fun s ↦ h.desc (CokernelCofork.ofπ s.inl (by rw [s.condition]; exact zero_comp)))
    (fun s ↦ by
      have := Cofork.IsColimit.π_desc h
        (t := CokernelCofork.ofπ s.inl (by rw [s.condition]; exact zero_comp))
      simpa using this)
    (fun s ↦ (isZero_zero C).eq_of_src _ _)
    (fun s m hm _ ↦ Cofork.IsColimit.hom_ext h
      (by rw [Cofork.IsColimit.π_desc h]; simpa using hm)))⟩

/-- The kernel of `g` as a fiber of `g`. -/
noncomputable def Fiber.ofKernel {X Y : C} (g : X ⟶ Y) [HasKernel g] : Fiber g :=
  Fiber.ofIsKernel g (kernel.ι g) (kernel.condition g) (kernelIsKernel g)

/-- The cokernel of `g` as a cofiber of `g`. -/
noncomputable def Cofiber.ofCokernel {X Y : C} (g : X ⟶ Y) [HasCokernel g] : Cofiber g :=
  Cofiber.ofIsCokernel g (cokernel.π g) (cokernel.condition g) (cokernelIsCokernel g)

/-- `Fiber.ofIsKernel` has the prescribed object. -/
theorem Fiber.ofIsKernel_obj {W X Y : C} (g : X ⟶ Y) (ι : W ⟶ X) (hw : ι ≫ g = 0)
    (h : IsLimit (KernelFork.ofι ι hw)) : (Fiber.ofIsKernel g ι hw h).obj = W := rfl

/-- `Cofiber.ofIsCokernel` has the prescribed object. -/
theorem Cofiber.ofIsCokernel_obj {X Y Z : C} (g : X ⟶ Y) (π : Y ⟶ Z) (hw : g ≫ π = 0)
    (h : IsColimit (CokernelCofork.ofπ π hw)) : (Cofiber.ofIsCokernel g π hw h).obj = Z := rfl

end General

namespace FiberCofiberSanity

/-- `ℚ²` as an object of `ModuleCat ℚ`: the rank-2 carrier of the models. -/
abbrev Q2 : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ)

/-- `ℚ` as an object of `ModuleCat ℚ`. -/
abbrev Q1 : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The projection `ℚ² → ℚ` onto the first factor. -/
abbrev projQ : Q2 ⟶ Q1 := ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ)

/-- The inclusion `ℚ → ℚ²` of the second factor: the kernel of `projQ`. -/
abbrev inrQ : Q1 ⟶ Q2 := ModuleCat.ofHom (LinearMap.inr ℚ ℚ ℚ)

/-- The inclusion `ℚ → ℚ²` of the first factor. -/
abbrev inlQ : Q1 ⟶ Q2 := ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)

/-- The projection `ℚ² → ℚ` onto the second factor: the cokernel of `inlQ`. -/
abbrev sndQ : Q2 ⟶ Q1 := ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ)

/-- The zero endomorphism of `ℚ²` (a `def`, so that the models on it print a name rather than
the literal `0`; disclosed here: it is the zero map). Its fiber and cofiber are both `ℚ²`. -/
def zeroEndoQ2 : Q2 ⟶ Q2 := 0

/-- `ℚ²` has rank `2`. -/
theorem finrank_Q2 : Module.finrank ℚ (ℚ × ℚ) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

theorem inrQ_comp_projQ : inrQ ≫ projQ = 0 := by
  ext
  simp

theorem inlQ_comp_sndQ : inlQ ≫ sndQ = 0 := by
  ext
  simp

theorem exact_inrQ_projQ : Function.Exact inrQ.hom projQ.hom :=
  LinearMap.exact_iff.mpr (LinearMap.ker_fst ℚ ℚ ℚ)

theorem exact_inlQ_sndQ : Function.Exact inlQ.hom sndQ.hom :=
  LinearMap.exact_iff.mpr (LinearMap.ker_snd ℚ ℚ ℚ)

theorem exact_id_zeroEndoQ2 : Function.Exact (ModuleCat.Hom.hom (𝟙 Q2)) zeroEndoQ2.hom :=
  LinearMap.exact_iff.mpr (by simp [zeroEndoQ2])

theorem exact_zeroEndoQ2_id : Function.Exact zeroEndoQ2.hom (ModuleCat.Hom.hom (𝟙 Q2)) :=
  LinearMap.exact_iff.mpr (by simp [zeroEndoQ2])

/-- The fiber of the projection `ℚ² → ℚ`: the inclusion `ℚ → ℚ²` of the second factor, exhibited
as the kernel of the projection; `fib(proj) = ℚ`, a rank-one subobject of the rank-2 source.
This realises the definition of the fiber of a morphism in Lurie, Higher Algebra,
Definition 1.1.1.6, printed and pdf p. 19. The source gives no specific morphism. -/
noncomputable def fiberProj : Fiber projQ :=
  Fiber.ofIsKernel projQ inrQ inrQ_comp_projQ
    (ModuleCat.isLimitKernelFork inrQ projQ exact_inrQ_projQ LinearMap.inr_injective)

noncomputable example : CategoryTheory.Limits.Fiber projQ := fiberProj

/-- The fiber of the zero endomorphism of `ℚ²`: `ℚ²` itself along the identity (the kernel of
`0` is everything). -/
noncomputable def fiberZeroEndo : Fiber zeroEndoQ2 :=
  Fiber.ofIsKernel zeroEndoQ2 (𝟙 Q2) (by simp [zeroEndoQ2])
    (ModuleCat.isLimitKernelFork (𝟙 Q2) zeroEndoQ2 exact_id_zeroEndoQ2 fun _ _ h ↦ by simpa using h)

noncomputable example : CategoryTheory.Limits.Fiber zeroEndoQ2 := fiberZeroEndo

/-- The cofiber of the inclusion `ℚ → ℚ²` of the first factor: the projection `ℚ² → ℚ` onto the
second factor, exhibited as the cokernel of the inclusion; `cofib(inl) = ℚ`.
This realises the definition of the cofiber of a morphism in Lurie, Higher Algebra,
Definition 1.1.1.6, printed and pdf p. 19. The source gives no specific morphism. -/
noncomputable def cofiberInl : Cofiber inlQ :=
  Cofiber.ofIsCokernel inlQ sndQ inlQ_comp_sndQ
    (ModuleCat.isColimitCokernelCofork inlQ sndQ exact_inlQ_sndQ LinearMap.snd_surjective)

noncomputable example : CategoryTheory.Limits.Cofiber inlQ := cofiberInl

/-- The cofiber of the zero endomorphism of `ℚ²`: `ℚ²` itself along the identity (the cokernel
of `0` is everything). -/
noncomputable def cofiberZeroEndo : Cofiber zeroEndoQ2 :=
  Cofiber.ofIsCokernel zeroEndoQ2 (𝟙 Q2) (by simp [zeroEndoQ2])
    (ModuleCat.isColimitCokernelCofork zeroEndoQ2 (𝟙 Q2) exact_zeroEndoQ2_id fun x ↦ ⟨x, by simp⟩)

noncomputable example : CategoryTheory.Limits.Cofiber zeroEndoQ2 := cofiberZeroEndo

/-- Projection of the constructor (`rfl`): the object of `fiberProj` is `Q1`. -/
theorem fiberProj_obj : fiberProj.obj = Q1 := rfl

/-- The fiber of the projection is the inclusion of the second factor. -/
theorem fiberProj_ι : fiberProj.ι = inrQ := rfl

/-- The fiber of the zero endomorphism is all of `ℚ²`. -/
theorem fiberZeroEndo_obj : fiberZeroEndo.obj = Q2 := rfl

/-- The cofiber of the first-factor inclusion is `ℚ`. -/
theorem cofiberInl_obj : cofiberInl.obj = Q1 := rfl

/-- The cofiber of the first-factor inclusion is the projection onto the second factor. -/
theorem cofiberInl_π : cofiberInl.π = sndQ := rfl

/-- The cofiber of the zero endomorphism is all of `ℚ²`. -/
theorem cofiberZeroEndo_obj : cofiberZeroEndo.obj = Q2 := rfl

/-- `ℚ` is not a zero object, so the fiber of the projection is a non-zero fiber. -/
theorem not_isZero_Q1 : ¬ IsZero Q1 := fun h ↦
  not_subsingleton ℚ (ModuleCat.isZero_iff_subsingleton.mp h)

/-- `ℚ²` is not a zero object. -/
theorem not_isZero_Q2 : ¬ IsZero Q2 := fun h ↦
  not_subsingleton (ℚ × ℚ) (ModuleCat.isZero_iff_subsingleton.mp h)

/-- Every fiber of the projection `ℚ² → ℚ` has object isomorphic to `ℚ`, the object of
`fiberProj`: its object is unique up to isomorphism. This is the dual of Remark 1.1.1.7 of Lurie,
Higher Algebra (printed and pdf p. 19, on cofibers only); the dual is not printed there. -/
theorem fiberProj_unique (F : Fiber projQ) : Nonempty (F.obj ≅ Q1) := by
  obtain ⟨_, ⟨hF⟩⟩ := F.isKernel
  obtain ⟨_, ⟨hP⟩⟩ := fiberProj.isKernel
  exact ⟨IsLimit.conePointUniqueUpToIso hF hP⟩

/-- Every cofiber of the inclusion `ℚ → ℚ²` of the first factor has object isomorphic to `ℚ`, the
object of `cofiberInl`. Cofibers are therefore unique up to isomorphism, as in Lurie,
Higher Algebra, Remark 1.1.1.7, printed and pdf p. 19. -/
theorem cofiberInl_unique (F : Cofiber inlQ) : Nonempty (F.obj ≅ Q1) := by
  obtain ⟨_, ⟨hF⟩⟩ := F.isCokernel
  obtain ⟨_, ⟨hP⟩⟩ := cofiberInl.isCokernel
  exact ⟨IsColimit.coconePointUniqueUpToIso hF hP⟩

/-- The square of `fiberZeroEndo` (`𝟙 : ℚ² ⟶ ℚ²`, `ℚ² ⟶ 0`, the zero endomorphism, `0 ⟶ ℚ²`) is
no cofiber sequence, since its top map is invertible and its
bottom-right corner `ℚ²` is not zero. -/
theorem not_isCofiberSequence_fiberZeroEndo :
    ¬ (Square.mk fiberZeroEndo.ι fiberZeroEndo.toZero zeroEndoQ2 fiberZeroEndo.fromZero
      fiberZeroEndo.w).IsCofiberSequence := fun h ↦ by
  have : IsIso (Square.mk fiberZeroEndo.ι fiberZeroEndo.toZero zeroEndoQ2
      fiberZeroEndo.fromZero fiberZeroEndo.w).f₁₂ := inferInstanceAs (IsIso (𝟙 Q2))
  exact not_isZero_Q2 h.isZero_X₄_of_isIso

/-- The square of `cofiberZeroEndo` (the zero endomorphism, `ℚ² ⟶ 0`, `𝟙 : ℚ² ⟶ ℚ²`, `0 ⟶ ℚ²`) is
no fiber sequence, since its right map is invertible and its
top-left corner `ℚ²` is not zero. -/
theorem not_isFiberSequence_cofiberZeroEndo :
    ¬ (Square.mk zeroEndoQ2 cofiberZeroEndo.toZero cofiberZeroEndo.π cofiberZeroEndo.fromZero
      cofiberZeroEndo.w).IsFiberSequence := fun h ↦ by
  have : IsIso (Square.mk zeroEndoQ2 cofiberZeroEndo.toZero cofiberZeroEndo.π
      cofiberZeroEndo.fromZero cofiberZeroEndo.w).f₂₄ := inferInstanceAs (IsIso (𝟙 Q2))
  exact not_isZero_Q2 h.isZero_X₁_of_isIso

end FiberCofiberSanity

end CategoryTheory.Limits

namespace SSet.FiberCofiberSanity

open Simplicial

/-- The vertex of `Δ[0]` (universe `0`). -/
def ptVertex : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- Degenerate witness of `Edge.Fiber`: the identity edge of
the vertex of `Δ[0]` has itself as a fiber — the constant square at the zero vertex of the
terminal quasi-category. It shows the fields are jointly satisfiable and clears nothing else. -/
noncomputable def fiberIdPt : (Edge.id ptVertex).Fiber :=
  ⟨ptVertex, ptVertex, Edge.id _, Edge.id _, Edge.id _, Edge.id _, Edge.CompStruct.idCompId _,
    Edge.CompStruct.idCompId _, isFiberSequenceSquare_stdSimplex_zero ptVertex⟩

noncomputable example : SSet.Edge.Fiber (Edge.id ptVertex) := fiberIdPt

/-- Degenerate witness of `Edge.Cofiber`: the identity edge of
the vertex of `Δ[0]` has itself as a cofiber — the constant square at the zero vertex of the
terminal quasi-category. It shows the fields are jointly satisfiable and clears nothing else. -/
noncomputable def cofiberIdPt : (Edge.id ptVertex).Cofiber :=
  ⟨ptVertex, ptVertex, Edge.id _, Edge.id _, Edge.id _, Edge.id _, Edge.CompStruct.idCompId _,
    Edge.CompStruct.idCompId _, isCofiberSequence_stdSimplex_zero ptVertex⟩

noncomputable example : SSet.Edge.Cofiber (Edge.id ptVertex) := cofiberIdPt

end SSet.FiberCofiberSanity

namespace SSet.FiberCofiberSanity

open Simplicial NervePushout NerveFiberLegs NerveCofiberAb NerveFiberAb

/-- The fiber of the second projection `g = snd : ℤ² → ℤ` as an edge of the nerve of abelian
groups. The source prints no example of a fiber. This term realises the definitions of fiber
sequence and fiber in Lurie, Higher Algebra, Definition 1.1.1.6, §1.1.1, printed and pdf p. 19.
The square is `ι = inl : ℤ → ℤ²`, `ℤ → 0`, `g`, `0 → ℤ`, with diagonal `ℤ → ℤ` the zero map.
On points `ι a = (a, 0)`, so `W = fib(g) = ℤ`, the kernel of `g`. The corner `0` is the zero
group, a zero vertex of `nerve AbS`, and the square is a pullback square of `nerve AbS`. The
sequence is split, so the same square is also a pushout square, and this term does not tell the
two apart. In a nerve the 2-simplices are unique fillers. -/
noncomputable def fiberSndNerve : (edgeOf sndA).Fiber :=
  ⟨_, _, _, _, _, _, pbτ₁ fiberCone, pbτ₂ fiberCone,
    ⟨isZeroVertex_Z0, isPullbackSquare_fiberCone⟩⟩

noncomputable example : SSet.Edge.Fiber (X := nerve AbS) (edgeOf sndA) := fiberSndNerve

/-- The fiber of `snd : ℤ² → ℤ` is the vertex `ℤ` of `nerve AbS`. -/
theorem fiberSndNerve_obj : fiberSndNerve.obj = nerveEquiv.symm Z1 := rfl

/-- The map `fib(snd) → ℤ²` is the edge of the first-factor inclusion. -/
theorem fiberSndNerve_ι : fiberSndNerve.ι = edgeOf inlA := rfl

/-- The zero corner of the fiber of `snd` is the zero group. -/
theorem fiberSndNerve_zero : fiberSndNerve.zero = nerveEquiv.symm Z0 := rfl

/-- `Edge.Fiber.exists_isLimitCone` read at the term (it holds of every fiber of every edge and
unfolds the field `isFiberSequence`; HA 1.1.1.4, printed and pdf p. 18, makes this the
definition): the fiber `ℤ` of `snd` is a limit of the cospan `ℤ² ⟶ ℤ ⟵ 0` of `nerve AbS`, by
a limit cone whose naturality square along `snd` is
the triangle through `ℤ²`. -/
theorem fiberSndNerve_isLimitCone :
    ∃ c : (coneSpace (hornCospan (edgeOf sndA) fiberSndNerve.fromZero)) _⦋0⦌,
      IsLimitCone c ∧ squareTriangle (coneSquare c horn₂₂.ι₀₂) 0 = fiberSndNerve.τ₂.simplex :=
  fiberSndNerve.exists_isLimitCone

/-- Separation from the degenerate term `fiberIdPt` (whose fiber is the zero vertex of `Δ[0]`):
the fiber of `snd` is not a zero object of abelian groups. -/
theorem not_isZero_fiberSndNerve_obj : ¬ IsZero (nerveEquiv fiberSndNerve.obj) := by
  rw [fiberSndNerve_obj, Equiv.apply_symm_apply]
  exact not_isZero_Z1

/-- Helper (a fact of the edge, not of the term): the edge `snd` is not invertible in
abelian groups (`inl ≫ snd = 0 ≫ snd` with `inl ≠ 0`), so this fiber is not that of an
identity. -/
theorem not_isIso_fiberSndNerve_edge : ¬ IsIso (nerve.homEquiv (edgeOf sndA)) := by
  rw [nerve.homEquiv_edgeMk]
  exact not_isIso_sndA

end SSet.FiberCofiberSanity

namespace SSet.FiberCofiberSanity

open Simplicial NervePushout NerveCofiberAb

/-- The cofiber of the first-factor inclusion `g = inl : ℤ → ℤ²` as an edge of the nerve of
abelian groups. The source prints no example of a cofiber. This term realises the definitions
of cofiber sequence and cofiber in Lurie, Higher Algebra, Definition 1.1.1.6, §1.1.1,
printed and pdf p. 19.
The square is `g`, `ℤ → 0`, `π = snd : ℤ² → ℤ`, `0 → ℤ`, with diagonal `ℤ → ℤ` the zero map.
On points `π (a, b) = b`, so `Z = cofib(g) = ℤ`. The corner `0` is the zero group, a zero
vertex of `nerve AbS`, and the square is a pushout square of `nerve AbS`. The sequence is
split, so the same square is also a pullback square, and this term does not tell the two apart.
In a nerve the 2-simplices are unique fillers. -/
noncomputable def cofiberInlNerve : (edgeOf inlA).Cofiber :=
  ⟨_, _, _, _, _, _, sqτ₁ cocone, sqτ₂ cocone, isZeroVertex_Z0, isPushoutSquare_cocone⟩

noncomputable example : SSet.Edge.Cofiber (X := nerve AbS) (edgeOf inlA) := cofiberInlNerve

/-- The cofiber of `inl : ℤ → ℤ²` is the vertex `ℤ` of `nerve AbS`. -/
theorem cofiberInlNerve_obj : cofiberInlNerve.obj = nerveEquiv.symm Z1 := rfl

/-- The map `ℤ² → cofib(inl)` is the edge of the second projection. -/
theorem cofiberInlNerve_π : cofiberInlNerve.π = edgeOf sndA := rfl

/-- The zero corner of the cofiber of `inl` is the zero group. -/
theorem cofiberInlNerve_zero : cofiberInlNerve.zero = nerveEquiv.symm Z0 := rfl

/-- `Edge.Cofiber.exists_isColimitCocone` specialised to this term. That lemma holds of every
cofiber of every edge and unfolds the field `isCofiberSequence`; see HA 1.1.1.4, printed and
pdf p. 18. The cofiber `ℤ` of `inl` is a colimit of the span `ℤ² ⟵ ℤ ⟶ 0` of `nerve AbS`. The
colimit cocone can be chosen so that its naturality square along `inl` is the triangle through
`ℤ²`. -/
theorem cofiberInlNerve_isColimitCocone :
    ∃ c : (coconeSpace (hornSpan (edgeOf inlA) cofiberInlNerve.toZero)) _⦋0⦌,
      IsColimitCocone c ∧
        squareTriangle (coconeSquare c horn₂₀.ι₀₁) 1 = cofiberInlNerve.τ₂.simplex :=
  cofiberInlNerve.exists_isColimitCocone

/-- Separation from the degenerate term `cofiberIdPt` (whose cofiber is the zero vertex of
`Δ[0]`): the cofiber of `inl` is not a zero object of abelian groups. -/
theorem not_isZero_cofiberInlNerve_obj : ¬ IsZero (nerveEquiv cofiberInlNerve.obj) := by
  rw [cofiberInlNerve_obj, Equiv.apply_symm_apply]
  exact not_isZero_Z1

/-- Helper (a fact of the edge, not of the term): the edge `inl` is not invertible in
abelian groups (`inl ≫ snd = inl ≫ 0` with `snd ≠ 0`: `inl` is not epi), so this cofiber is not
that of an identity. -/
theorem not_isIso_cofiberInlNerve_edge : ¬ IsIso (nerve.homEquiv (edgeOf inlA)) := by
  rw [nerve.homEquiv_edgeMk]
  exact not_isIso_inlA

end SSet.FiberCofiberSanity

