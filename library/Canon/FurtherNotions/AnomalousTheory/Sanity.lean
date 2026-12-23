/-
Tests for the anomalous theory of a boundary condition.
-/
import Canon.Bordism.Higher.BoundaryTheory.Sanity
import Canon.Bordism.Higher.DBrane
import Canon.DGGPR.SpineHandlebody.Sanity
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.DwyerKan
import Canon.Lemmas.HigherCat.ClosedCellsHomotopy
import Canon.Lemmas.Manifold.TorusMatrixCohomology
import Canon.Lemmas.FurtherNotions.AnomalousTheory.ScalarValue
import Canon.Lemmas.FurtherNotions.AnomalousTheory.TrivialCondition
import Canon.Lemmas.FurtherNotions.FilledBordism.DisjointUnion
import Canon.Lemmas.FurtherNotions.HoTensorStructure.Uniqueness
import Canon.FurtherNotions.AnomalousTheory
import Canon.FurtherNotions.FilledBordism.Sanity
import Canon.Lemmas.DGGPR.MappingCylinder
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.Lemmas.FurtherNotions.FilledBordism.FilledManifold
import Canon.PrTensor.FramedFieldTheory.StateSpace.Sanity

/-!
# Tests for the anomalous theory of a boundary condition

## Decorated surfaces and bordisms

* In homology the Lagrangian subspace of a filled surface is the kernel of the map to the filling
  (`map_lagrangian_decorated`).  The solid tori that fill the torus give the lines of all its slopes
  (`exists_lagrangian_decorated_torus`).
* A compact oriented 4-manifold with boundary `M` gives `M` with the signature of the 4-manifold
  (`exists_decorated_eq`), the complex projective plane the empty bordism with the integer `1`
  (`exists_decorated_eq_empty_one`), and a filling times an interval the cylinder with the integer
  `0` between two copies of one decorated surface (`exists_decorated_eq_cylinder`).

## Symmetric monoidal functors

* Tensor products of filled surfaces and of the bordisms between them go to tensor products
  (`exists_iso_forall_functor_tensor`), and the empty filling goes to the unit
  (`nonempty_iso_unit`), so the zero functor is no symmetric monoidal one (`functor_ne_zero`).
* The filled surfaces are all of the category of filled cobordisms (`isEquivalence_toFilledBord`),
  so a functor on them determines the functor there (`nonempty_iso_extension`).

## The theory

* The vector spaces and linear maps are the values of the boundary condition at closed 3-morphisms
  (`anomalousTheory_fst_eq`), and form a symmetric monoidal functor (`exists_tensorFunctor`).  The
  endomorphisms of the unit are read as vector spaces symmetric monoidally in one way up to a scalar
  (`exists_isMonoidalIso_vectorSpaces`).
* On closed 3-manifolds, the fillings of the empty surface, the theory of a boundary condition for a
  field theory is that field theory (`exists_functor_comp_anomalousTheory_iso`).  The empty surface
  with the empty filling has a line (`exists_finrank_anomalousTheory_eq_one`).
* The trivial theory is a boundary condition for the trivial field theory (`isDBrane_unitObj`), and
  gives `k` to every filled surface and the identity to every morphism
  (`nonempty_anomalousTheory_unitObj_iso`).
* A compact oriented 4-manifold is a filled cobordism between empty fillings, and acts on their
  lines by the number that the field theory gives to it
  (`exists_iso_forall_anomalousTheory_map_eq`).
* The vector spaces are the only ones, up to isomorphism, that come from functors with the values of
  the field theory (`nonempty_iso_anomalousTheory`).
* The vector space of a disjoint union of fillings is the tensor product
  (`exists_iso_anomalousTheory_sum`).
-/

namespace FurtherNotions.AnomalousTheorySanity

open AlgebraicTopology Bundle CategoryTheory MonoidalCategory HigherBord HigherCat BordismB DGGPR
open FurtherTheory.SolidTorus HigherCat.NUpleSimplicialSpace PrTensor Manifold.FlatTorus Opposite
open Simplicial PrTensor.BrTensPresentation.IsScalarValue FilledBordismSanity
open Checks.StateSpaceProduct
open scoped Manifold ContDiff

noncomputable section

universe w u

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}

/-- In homology the Lagrangian subspace is the one of the source: the kernel of the map from the
first homology of the surface to that of the filling. -/
theorem map_lagrangian_decorated (C : Type w) (N : FilledSurface hφ)
    {D : singularCohomologyB ℝ N.surface.carrier ℝ 1 ≃ₗ[ℝ] Checks.HomologyOne N.surface.carrier}
    (hD : Checks.IsDuality N.surface D) :
    (N.decorated C).lagrangian.map D.toLinearMap =
      LinearMap.ker (Checks.HomologyOne.map N.filling.outEnd) :=
  Checks.map_pushLagrangian_bot N.filling hD

/-- The classes of a bordism with relabelled outgoing end are carried along. -/
theorem pushLagrangian_relabelOut {m : ℕ} {M N N' : BordismB.ClosedOrientedManifold m}
    (W : BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    (W.relabelOut g hg).pushLagrangian L =
      (W.pushLagrangian L).map (singularCohomologyB.map ℝ ℝ 1 ⟨g.symm, g.symm.continuous⟩) := by
  unfold BordismB.pushLagrangian
  rw [← Submodule.map_comp, ← singularCohomologyB.map_comp]
  rfl

/-- The solid tori that fill the torus, one for each slope. -/
theorem exists_pushLagrangian_torus {p q : ℤ} (h : IsCoprime p q) :
    ∃ H : BordismB (ClosedOrientedManifold.empty 2) flatTorus, H.pushLagrangian ⊥ =
      Submodule.span ℝ {(p : ℝ) • windingClassOne ℝ + (q : ℝ) • windingClassTwo ℝ} := by
  obtain ⟨u, v, h⟩ := h
  let M : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![v, -u; p, q], by
    rw [Matrix.det_fin_two_of]
    linarith⟩
  let g : flatTorus.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ flatTorus.carrier := matrixDiffeo M
  have hg : flatTorus.orientation.Preserves flatTorus.orientation g := preserves_matrixDiffeo M
  let W : BordismB (ClosedOrientedManifold.empty 2) flatTorus := solid
  refine ⟨W.relabelOut g.symm (preserves_symm g hg),
    (pushLagrangian_relabelOut W g.symm (preserves_symm g hg) ⊥).trans ?_⟩
  have key : singularCohomologyB.map ℝ ℝ 1 (matrixContinuousMap M.1) (windingClassTwo ℝ) =
      (p : ℝ) • windingClassOne ℝ + (q : ℝ) • windingClassTwo ℝ := by
    refine eq_of_periodOne_eq_of_periodTwo_eq ℝ ?_ ?_
    · rw [periodOne_map_matrixContinuousMap]
      simp [M, periodOne_windingClassOne, periodOne_windingClassTwo, periodTwo_windingClassTwo]
    · rw [periodTwo_map_matrixContinuousMap]
      simp [M, periodTwo_windingClassOne, periodOne_windingClassTwo, periodTwo_windingClassTwo]
  exact (congrArg (Submodule.map _) SpineHandlebodyTest.pushLagrangian_solid).trans
    ((Submodule.map_span _ _).trans (congrArg (Submodule.span ℝ)
      (Set.image_singleton.trans (congrArg _ key))))

variable (hφ)

/-- The solid tori that fill the torus give the lines of all its slopes, so the Lagrangian subspace
depends on the filling. -/
theorem exists_lagrangian_decorated_torus (C : Type w) {p q : ℤ} (h : IsCoprime p q) :
    ∃ N : FilledSurface hφ, (⟨(N.decorated C).surface, (N.decorated C).lagrangian⟩ :
      Σ S : BordismB.ClosedOrientedManifold 2, Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) =
        ⟨flatTorus, Submodule.span ℝ
          {(p : ℝ) • windingClassOne ℝ + (q : ℝ) • windingClassTwo ℝ}⟩ := by
  obtain ⟨H, hH⟩ := exists_pushLagrangian_torus h
  obtain ⟨N, hN⟩ := exists_filledSurface_eq hφ H
  exact ⟨N, (congrArg (fun t : Σ S, BordismB (ClosedOrientedManifold.empty 2) S =>
    (⟨t.1, t.2.pushLagrangian ⊥⟩ : Σ S : BordismB.ClosedOrientedManifold 2,
      Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1))) hN).trans (congrArg (Sigma.mk _) hH)⟩

section Cobordism

variable (C : Type w) [Category.{u} C] [MonoidalCategory C] [RightRigidCategory C]

variable {C} in
/-- A bordism with empty ends, for any subspaces of their zero cohomology, is a bordism of the empty
surface to itself. -/
theorem mk_plain_eq {S S' : BordismB.ExtendedSurface} (W : BordismB S.surface S'.surface)
    {M : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)} (n : ℤ)
    (h : (⟨S.surface, S'.surface, W⟩ : Σ S S', BordismB S S') = ⟨_, _, M⟩) :
    (⟨.ofExtended S, .ofExtended S', .plain rfl rfl W n⟩ :
        Σ D D' : DecoratedSurface C, DecoratedCobordism D D') =
      ⟨.empty, .empty, .plain rfl rfl M n⟩ := by
  have : Subsingleton (singularCohomologyB ℝ (ClosedOrientedManifold.empty 2).carrier ℝ 1) :=
    subsingleton_singularCohomology_of_isEmpty (R := ℝ) (A := ℝ) 1
  obtain ⟨S, L, hL⟩ := S
  obtain ⟨S', L', hL'⟩ := S'
  cases h
  obtain rfl : L = ⊥ := Subsingleton.elim (α := Submodule ℝ (singularCohomologyB ℝ
    (ClosedOrientedManifold.empty 2).carrier ℝ 1)) _ _
  obtain rfl : L' = ⊥ := Subsingleton.elim (α := Submodule ℝ (singularCohomologyB ℝ
    (ClosedOrientedManifold.empty 2).carrier ℝ 1)) _ _
  rfl

/-- The closed 3-manifold `M` with the integer `s`, as a decorated cobordism. -/
abbrev closed (M : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
    (s : ℤ) : Σ D D' : DecoratedSurface C, DecoratedCobordism D D' :=
  ⟨.empty, .empty, .plain rfl rfl M s⟩

/-- A compact oriented 4-manifold `W` with boundary `M`, as a filled cobordism that is bounded by
`W`, gives the closed 3-manifold `M` with the signature of `W`. -/
theorem exists_decorated_eq {W : Type} [TopologicalSpace W] [T2Space W]
    [SecondCountableTopology W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    [CompactSpace W] {o : Manifold.Orientation (𝓡∂ 4) W}
    {M : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    (hM : IsBoundaryOf M o) {s : ℤ} (hs : Manifold.IsSignature 1 o s) :
    ∃ (N₀ N₁ : FilledSurface hφ) (f : N₀ ⟶ N₁) (F : FilledCobordism f),
      IsBoundedBy F o ∧ ⟨_, _, F.decorated C⟩ = closed C M s := by
  obtain ⟨N₀, N₁, f, F, hF, rfl, h⟩ := exists_filledCobordism hφ hM hs
  exact ⟨N₀, N₁, f, F, hF, mk_plain_eq _ _ h⟩

/-- The complex projective plane gives the empty bordism with the integer `1`. -/
theorem exists_decorated_eq_empty_one :
    ∃ (N₀ N₁ : FilledSurface hφ) (f : N₀ ⟶ N₁) (F : FilledCobordism f),
      (⟨_, _, F.decorated C⟩ : Σ D D' : DecoratedSurface C, DecoratedCobordism D D') =
        ⟨.empty, .empty, .empty 1⟩ := by
  obtain ⟨N₀, N₁, f, F, hF, h⟩ := exists_filledCobordism_projectivePlane hφ
  refine ⟨N₀, N₁, f, F, (mk_plain_eq _ _ h).trans ?_⟩
  rw [hF]
  rfl

/-- A filling of a closed surface times an interval gives the cylinder over the surface with the
integer `0`, between two copies of the surface with its filling. -/
theorem exists_decorated_eq_cylinder {S : BordismB.ClosedOrientedManifold 2}
    (H : BordismB (ClosedOrientedManifold.empty 2) S) :
    ∃ (N₀ N₁ : FilledSurface hφ) (f : N₀ ⟶ N₁) (F : FilledCobordism f),
      (⟨_, _, F.decorated C⟩ : Σ D D' : DecoratedSurface C, DecoratedCobordism D D') =
        ⟨.ofExtended ⟨S, H.pushLagrangian ⊥, isLagrangianB_pushLagrangian_bot H⟩,
          .ofExtended ⟨S, H.pushLagrangian ⊥, isLagrangianB_pushLagrangian_bot H⟩,
          .plain rfl rfl (cylinder S) 0⟩ := by
  obtain ⟨N₀, N₁, h₀, h₁, f, F, -, hF, h⟩ :=
    exists_filledCobordism_eq_cylinder hφ H
  let D : (Σ S, BordismB (ClosedOrientedManifold.empty 2) S) → DecoratedSurface C := fun t =>
    .ofExtended ⟨t.1, t.2.pushLagrangian ⊥, isLagrangianB_pushLagrangian_bot t.2⟩
  have key : ∀ (t t' : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) (M : BordismB t.1 t'.1)
      (n : ℤ), t = ⟨S, H⟩ → t' = ⟨S, H⟩ → n = 0 →
      (⟨t.1, t'.1, M⟩ : Σ S S', BordismB S S') = ⟨S, S, cylinder S⟩ →
      (⟨D t, D t', .plain rfl rfl M n⟩ : Σ D D' : DecoratedSurface C, DecoratedCobordism D D') =
        ⟨D ⟨S, H⟩, D ⟨S, H⟩, .plain rfl rfl (cylinder S) 0⟩ := by
    rintro _ _ M _ rfl rfl rfl h
    cases h
    rfl
  exact ⟨N₀, N₁, f, F, key ⟨_, N₀.filling⟩ ⟨_, N₁.filling⟩ F.bordism F.signature h₀ h₁ hF h⟩

end Cobordism

section Tensor

variable {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {D : Type*} [Category* D]
  (ι : D ⥤ hoCat (B.obj (1 : ℕ)))

/-- The object `z` is a tensor product of `x` and `y` by the object `T` over `⟨2⟩`. -/
structure IsTensor (T : hoCat (B.obj (2 : ℕ))) (x y z : D) : Prop where
  fst : (hoCat.map (B.map (SegalGamma.segalMorphism 2 0))).obj T = ι.obj x
  snd : (hoCat.map (B.map (SegalGamma.segalMorphism 2 1))).obj T = ι.obj y
  fold : (hoCat.map (B.map (SegalGamma.ofFun ![1, 1]))).obj T = ι.obj z

/-- The morphism `h` is a tensor product of `f` and `g` by the morphism `t` over `⟨2⟩`. -/
structure IsTensorHom {T T' : hoCat (B.obj (2 : ℕ))} {x y z x' y' z' : D} (hT : IsTensor ι T x y z)
    (hT' : IsTensor ι T' x' y' z') (t : T ⟶ T') (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') : Prop where
  fst : (hoCat.map (B.map (SegalGamma.segalMorphism 2 0))).map t ≫ eqToHom hT'.fst =
    eqToHom hT.fst ≫ ι.map f
  snd : (hoCat.map (B.map (SegalGamma.segalMorphism 2 1))).map t ≫ eqToHom hT'.snd =
    eqToHom hT.snd ≫ ι.map g
  fold : (hoCat.map (B.map (SegalGamma.ofFun ![1, 1]))).map t ≫ eqToHom hT'.fold =
    eqToHom hT.fold ≫ ι.map h

/-- A symmetric monoidal functor sends tensor products of objects and of morphisms to tensor
products. -/
theorem exists_iso_forall_tensor {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] {V : hoCat (B.obj (1 : ℕ)) ⥤ C} (τ : HoTensorStructure B V) :
    ∃ i : ∀ {T} {x y z : D}, IsTensor ι T x y z →
        ((ι ⋙ V).obj x ⊗ (ι ⋙ V).obj y ≅ (ι ⋙ V).obj z),
      ∀ {T T'} {x y z x' y' z' : D} (hT : IsTensor ι T x y z) (hT' : IsTensor ι T' x' y' z')
        {t : T ⟶ T'} {f : x ⟶ x'} {g : y ⟶ y'} {h : z ⟶ z'}, IsTensorHom ι hT hT' t f g h →
          ((ι ⋙ V).map f ⊗ₘ (ι ⋙ V).map g) ≫ (i hT').hom = (i hT).hom ≫ (ι ⋙ V).map h := by
  refine ⟨fun {T} x y z h => (V.mapIso (eqToIso h.fst.symm) ⊗ᵢ V.mapIso (eqToIso h.snd.symm)) ≪≫
    τ.tensorIso.app T ≪≫ V.mapIso (eqToIso h.fold), ?_⟩
  intro T T' x y z x' y' z' hT hT' t f g h H
  have e₁ : ι.map f ≫ eqToHom hT'.fst.symm = eqToHom hT.fst.symm ≫
      (hoCat.map (B.map (SegalGamma.segalMorphism 2 0))).map t := by
    rw [← cancel_epi (eqToHom hT.fst), ← Category.assoc, ← H.fst]
    simp
  have e₂ : ι.map g ≫ eqToHom hT'.snd.symm = eqToHom hT.snd.symm ≫
      (hoCat.map (B.map (SegalGamma.segalMorphism 2 1))).map t := by
    rw [← cancel_epi (eqToHom hT.snd), ← Category.assoc, ← H.snd]
    simp
  have n := τ.tensorIso.hom.naturality t
  simp only [Functor.comp_map, Functor.prod'_map, tensor_map, Functor.comp_obj, Functor.prod'_obj,
    tensor_obj] at n
  simp only [Iso.trans_hom, tensorIso_hom, Functor.mapIso_hom, eqToIso.hom, Iso.app_hom,
    Functor.comp_map, Functor.comp_obj, Category.assoc, tensorHom_comp_tensorHom_assoc,
    ← V.map_comp]
  rw [e₁, e₂, V.map_comp, V.map_comp, ← tensorHom_comp_tensorHom_assoc, reassoc_of% n,
    ← V.map_comp, H.fold]

end Tensor

/-- Every object of the category of filled cobordisms comes from a filled surface, so the filled
surfaces are the same category. -/
theorem isEquivalence_toFilledBord : (FilledSurface.toFilledBord hφ).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun c => by
    obtain ⟨N, hN⟩ := exists_cell_eq hφ c.as
    exact ⟨N, ⟨eqToIso (congrArg hoCat.mk hN)⟩⟩⟩

section TensorFunctor

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  (M : FilledSurface.TensorFunctor hφ C)

/-- The functor on the filled surfaces determines the functor on all of `filledBord E`, which is no
added datum. -/
theorem nonempty_iso_extension (M' : FilledSurface.TensorFunctor hφ C)
    (h : Nonempty (M.functor ≅ M'.functor)) : Nonempty (M.extension ≅ M'.extension) := by
  have := isEquivalence_toFilledBord hφ
  obtain ⟨_, V, _, rfl⟩ := M
  obtain ⟨_, V', _, rfl⟩ := M'
  exact h.map ((Functor.whiskeringLeft _ _ C).obj (FilledSurface.toFilledBord hφ)).preimageIso

/-- Tensor products of filled surfaces go to tensor products, and tensor products of the bordisms
between them to tensor products of morphisms. -/
theorem exists_iso_forall_functor_tensor :
    ∃ i : ∀ {T} {N₁ N₂ N : FilledSurface hφ}, IsTensor (FilledSurface.toFilledBord hφ) T N₁ N₂ N →
        (M.functor.obj N₁ ⊗ M.functor.obj N₂ ≅ M.functor.obj N),
      ∀ {T T'} {N₁ N₂ N N₁' N₂' N' : FilledSurface hφ}
        (hT : IsTensor (FilledSurface.toFilledBord hφ) T N₁ N₂ N)
        (hT' : IsTensor (FilledSurface.toFilledBord hφ) T' N₁' N₂' N') {t : T ⟶ T'} {f : N₁ ⟶ N₁'}
        {g : N₂ ⟶ N₂'} {h : N ⟶ N'}, IsTensorHom (FilledSurface.toFilledBord hφ) hT hT' t f g h →
          (M.functor.map f ⊗ₘ M.functor.map g) ≫ (i hT').hom = (i hT).hom ≫ M.functor.map h := by
  obtain ⟨_, V, τ, rfl⟩ := M
  exact exists_iso_forall_tensor _ τ

variable {hφ} in
/-- The filling of `N` comes from the empty bordisms. -/
abbrev HasEmptyFilling (N : FilledSurface hφ) : Prop :=
  ∃ d, N.cell = objMap (closedCells.ofZero 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)) d

/-- The closed cells of the unit part are the images of closed cells over `⟨0⟩`. -/
theorem exists_objMap_unitHom_eq (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 3))
    (d : (onesCells 3 (n := 1) (A.obj (0 : ℕ))).Obj) :
    ∃ e, objMap ((closedCellsGamma 3 (n := 1) A).map (SegalGamma.unitHom (1 : ℕ))) e =
      objMap (closedCells.ofZero 3 (n := 1) A) d :=
  ⟨objMap (relLooping.ofSource 3 (n := 1) (A.map (SegalGamma.unitHom (0 : ℕ)))) d,
    congrArg (fun f => objMap f d) (relLooping.ofSource_comp_relLoopingMap 3 (n := 1) (𝟙 _) _ (by
      rw [← A.map_comp, Category.id_comp]
      exact congrArg A.map (SegalGamma.hom_zero_ext _ _)))⟩

/-- The empty filling goes to the unit. -/
theorem nonempty_iso_unit {N : FilledSurface hφ} (hN : HasEmptyFilling N) :
    Nonempty (𝟙_ C ≅ M.functor.obj N) := by
  obtain ⟨F, V, τ, rfl⟩ := M
  obtain ⟨d, hd⟩ := hN
  obtain ⟨e, he⟩ := exists_objMap_unitHom_eq _ d
  exact ⟨τ.unitIso.app (hoCat.mk e) ≪≫ V.mapIso (eqToIso
    ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk (he.trans hd.symm))))⟩

/-- The empty surface has the empty filling. -/
theorem exists_hasEmptyFilling :
    ∃ N : FilledSurface hφ, IsEmpty N.filling.carrier ∧ HasEmptyFilling N := by
  have : SecondCountableTopology (Manifold.OverHalfSpace 4 Kirby.ProjectivePlane) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) Kirby.ProjectivePlane
  obtain ⟨p, -, r, J, h⟩ := Checks.BoundedManifold.exists_isOrientedManifold hφ
    (Manifold.OverHalfSpace.orientation 4 Kirby.ProjectivePlane.orientation)
  have hq := ClosedCells.hasUnitFaces_map (vertexMap fun _ => 0) (isClosed_loopCell h)
  have h' := map_loopCell_eq_empty h (vertexMap fun _ => 0)
  exact ⟨.ofEmpty hφ hq h', inferInstanceAs (IsEmpty (emptyBordism
    (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)).carrier),
    isUnitPart_obj_of_eq_empty hq h'⟩

/-- The functor that takes every filled surface to the zero space is not symmetric monoidal. -/
theorem functor_ne_zero {k : Type*} [Field k] (M : FilledSurface.TensorFunctor hφ (ModuleCat k)) :
    M.functor ≠ (Functor.const _).obj (ModuleCat.of k PUnit) := by
  intro h
  obtain ⟨N, -, hN⟩ := exists_hasEmptyFilling hφ
  obtain ⟨i⟩ := nonempty_iso_unit hφ M hN
  have : Subsingleton (M.functor.obj N) := h ▸ inferInstanceAs (Subsingleton PUnit)
  exact one_ne_zero (i.toLinearEquiv.injective
    (Subsingleton.elim (i.toLinearEquiv (1 : k)) (i.toLinearEquiv 0)))

end TensorFunctor

section Theory

variable {k : Type} [Field k] {S : SubBrTens k}

/-- An endofunctor of the category of vector spaces is read as its value at `k`, so an object with
the identity functor as its value has a line. -/
theorem finrank_ofValue {D : Type*} [Category* D] (V : D ⥤ BrTensPresentation.UnitEndofunctor S)
    (x : D) (i : V.obj x ≅ unitThree S) :
    Module.finrank k ((anomalousTheory.ofValue V).obj x) = 1 :=
  (BrTensPresentation.evalAtField.mapIso i).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
  {Q : BrTensPresentation S A} (hQ : Q.IsStrictAtUnit)
  (Z : (symmMonoidalFun (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) A).Obj)

/-- The values of a theory on closed cells are those of the symmetric monoidal functor that it
induces. -/
theorem comp_closedCellsValue_eq {d : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + d)}
    (Z : (symmMonoidalFun F A).Obj) {C D H : Type*} [Category* C] [Category* D] [Category* H]
    (J : D ⥤ hoCat ((closedCellsGamma d (n := 1) F).obj (1 : ℕ)))
    (V : hoCat (closedCells d (n := 1) (symmMonoidalFun.resolution A)) ⥤ C) (W : C ⥤ H) :
    J ⋙ onClosedCells ((hoCat.map (symmMonoidalFun.closedCellsValue d (n := 1) Z) ⋙ V) ⋙ W) =
      J ⋙ hoCat.map ((loopedFunctor d (n := 1) Z).app (1 : ℕ)) ⋙
        anomalousTheory.onEndomorphisms (V ⋙ W) :=
  rfl

/-- The values as vector spaces are those of the symmetric monoidal functor. -/
theorem comp_valueEndofunctor_eq {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
    (Z : (symmMonoidalFun F A).Obj) {D : Type*} [Category* D]
    (J : D ⥤ hoCat ((closedCellsGamma 3 (n := 1) F).obj (1 : ℕ))) :
    J ⋙ onClosedCells (d := 3) (BrTensPresentation.valueEndofunctor
        (isStrictAtUnitTwo_zeroHom hQ) Z ⋙ BrTensPresentation.evalAtField) =
      J ⋙ hoCat.map ((loopedFunctor 3 (n := 1) Z).app (1 : ℕ)) ⋙
        anomalousTheory.vectorSpaces hQ :=
  comp_closedCellsValue_eq (d := 3) Z J
    (BrTensPresentation.unitLoops (isStrictAtUnitTwo_zeroHom hQ)).inv BrTensPresentation.evalAtField

/-- The theory is the symmetric monoidal functor with its reading as vector spaces. -/
theorem anomalousTheory_eq : anomalousTheory hφ hQ Z =
    (anomalousTheory.read hQ (FilledSurface.toFilledBord hφ) (loopedFunctor 3 Z),
      loopedFunctor 3 Z) :=
  rfl

/-- The symmetric monoidal functor, read as vector spaces, has the values of `Z` at closed
3-morphisms as its values. -/
theorem read_loopedFunctor_eq :
    anomalousTheory.read hQ (FilledSurface.toFilledBord hφ) (loopedFunctor 3 Z) =
      FilledSurface.toFilledBord hφ ⋙ onClosedCells (d := 3) (BrTensPresentation.valueEndofunctor
        (isStrictAtUnitTwo_zeroHom hQ) Z ⋙ BrTensPresentation.evalAtField) := by
  have h₁ : anomalousTheory.read hQ (FilledSurface.toFilledBord hφ) (loopedFunctor 3 Z) =
    FilledSurface.toFilledBord hφ ⋙ hoCat.map ((loopedFunctor 3 (n := 1) Z).app (1 : ℕ)) ⋙
      anomalousTheory.vectorSpaces hQ := rfl
  have h₂ : FilledSurface.toFilledBord hφ ⋙ onClosedCells (d := 3)
      (BrTensPresentation.valueEndofunctor (isStrictAtUnitTwo_zeroHom hQ) Z ⋙
        BrTensPresentation.evalAtField) =
    FilledSurface.toFilledBord hφ ⋙ hoCat.map ((loopedFunctor 3 (n := 1) Z).app (1 : ℕ)) ⋙
      anomalousTheory.vectorSpaces hQ :=
    comp_valueEndofunctor_eq hQ Z (FilledSurface.toFilledBord hφ)
  exact h₁.trans h₂.symm

/-- **The values.**  The vector spaces and linear maps are the values of `Z` at closed 3-morphisms,
endofunctors of the category of vector spaces, at `k`. -/
theorem anomalousTheory_fst_eq : (anomalousTheory hφ hQ Z).1 = FilledSurface.toFilledBord hφ ⋙
    onClosedCells (d := 3) (BrTensPresentation.valueEndofunctor (isStrictAtUnitTwo_zeroHom hQ) Z ⋙
      BrTensPresentation.evalAtField) :=
  (congrArg Prod.fst (anomalousTheory_eq hφ hQ Z)).trans (read_loopedFunctor_eq hφ hQ Z)

variable {hφ} in
/-- The 4-morphism `p` is the bounding 4-manifold of `F`, with the bordism as its coloured boundary,
between two empty fillings. -/
def IsWholeCell {N₀ N₁ : FilledSurface hφ} {f : N₀ ⟶ N₁} (F : FilledCobordism f)
    (p : FourMorphism E) : Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
    (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W) (r : ℕ)
    (J : W → (Fin r → ℝ) × (Fin 4 → ℝ))
    (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o J), F.cell = arrow h

/-- The linear map `g` between two lines is multiplication by `z`. -/
abbrev IsScalar {V V' : ModuleCat k} (i : V ≅ ModuleCat.of k k) (j : V' ≅ ModuleCat.of k k)
    (g : V ⟶ V') (z : k) : Prop :=
  g ≫ j.hom = i.hom ≫ ModuleCat.ofHom (z • LinearMap.id)

/-- **The number of a compact 4-manifold.**  The empty fillings go to vector spaces identified with
`k`, such that a filled cobordism between two of them goes to multiplication by the number that `Z`
gives to the bounding 4-manifold with its boundary coloured. -/
theorem exists_iso_forall_anomalousTheory_map_eq :
    ∃ i : ∀ N : FilledSurface hφ, HasEmptyFilling N →
        ((anomalousTheory hφ hQ Z).1.obj N ≅ ModuleCat.of k k),
      ∀ {N₀ N₁ : FilledSurface hφ} (h₀ : HasEmptyFilling N₀) (h₁ : HasEmptyFilling N₁) {f : N₀ ⟶ N₁}
        (F : FilledCobordism f) {p : FourMorphism E} {z : k}, IsWholeCell F p →
          Q.IsScalarValue hQ Z p z →
            IsScalar (i N₀ h₀) (i N₁ h₁) ((anomalousTheory hφ hQ Z).1.map f) z := by
  rw [anomalousTheory_fst_eq]
  obtain ⟨i, hi⟩ := BrTensPresentation.exists_iso_forall_isScalarValue_iff hQ
    (isStrictAtUnitTwo_zeroHom hQ) Z
  let V : hoCat ((filledBord E).obj (1 : ℕ)) ⥤ BrTensPresentation.UnitEndofunctor S :=
    BrTensPresentation.valueEndofunctor (isStrictAtUnitTwo_zeroHom hQ) Z
  obtain ⟨j, hj⟩ := exists_iso_forall_map_filledCobordism_eq hφ V HEq.rfl i
  refine ⟨j, fun {N₀ N₁} h₀ h₁ {f} F p z ⟨W, _, _, _, o, r, J, h, hF⟩ hz => ?_⟩
  have hf : (FilledSurface.toFilledBord hφ).map f = hoCat.homOfEdge F.cell F.source F.target :=
    F.homOfEdge_eq.symm
  exact (congrArg (fun t => (V ⋙ BrTensPresentation.evalAtField).map t ≫ (j N₁ h₁).hom) hf).trans
    (hj h h₀ h₁ F hF z fun x y hs ht => (hi p (isTotal_loopCell h) x y hs ht z).1 hz)

/-- The vector spaces and linear maps form a symmetric monoidal functor. -/
theorem exists_tensorFunctor : ∃ M : FilledSurface.TensorFunctor hφ (ModuleCat k),
    M.functor = (anomalousTheory hφ hQ Z).1 := by
  obtain ⟨T⟩ := nonempty_hoTensorStructure_unitLoops (isStrictAtUnitTwo_zeroHom hQ)
  exact ⟨⟨_, onClosedCells (d := 3) (BrTensPresentation.valueEndofunctor
    (isStrictAtUnitTwo_zeroHom hQ) Z ⋙ BrTensPresentation.evalAtField), T.closedCellsValue Z,
      anomalousTheory_fst_eq hφ hQ Z⟩, rfl⟩

/-- The empty surface with the empty filling has a line. -/
theorem exists_finrank_anomalousTheory_eq_one : ∃ N : FilledSurface hφ, IsEmpty N.filling.carrier ∧
    Module.finrank k ((anomalousTheory hφ hQ Z).1.obj N) = 1 := by
  obtain ⟨N, h, hN⟩ := exists_hasEmptyFilling hφ
  obtain ⟨M, hM⟩ := exists_tensorFunctor hφ hQ Z
  obtain ⟨i⟩ := nonempty_iso_unit hφ M hN
  exact ⟨N, h, hM ▸ i.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self k)⟩

/-- The endomorphisms of the unit are read as vector spaces symmetric monoidally. -/
theorem nonempty_hoTensorStructure_vectorSpaces :
    Nonempty (HoTensorStructure (unitEndomorphisms 3 (n := 1) A)
      (anomalousTheory.vectorSpaces hQ)) :=
  nonempty_hoTensorStructure_unitLoops (isStrictAtUnitTwo_zeroHom hQ)

/-- The automorphism `θ` of `V` is an isomorphism of symmetric monoidal functors from `V` with the
structure `T` to `V` with the structure `T'`. -/
structure IsMonoidalIso {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    {V : hoCat (B.obj (1 : ℕ)) ⥤ ModuleCat k} (T T' : HoTensorStructure B V) (θ : V ≅ V) :
    Prop where
  tensor : ∀ X, (θ.hom.app _ ⊗ₘ θ.hom.app _) ≫ T'.tensorIso.hom.app X =
    T.tensorIso.hom.app X ≫ θ.hom.app _
  unit : ∀ p, T.unitIso.hom.app p ≫ θ.hom.app _ = T'.unitIso.hom.app p

/-- If two structures differ by a scalar, then multiplication by it is such an isomorphism. -/
theorem isMonoidalIso_scalarNatIso {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    {V : hoCat (B.obj (1 : ℕ)) ⥤ ModuleCat k} {T T' : HoTensorStructure B V} {c : k} (hc : c ≠ 0)
    (h : ∀ X, c • T'.tensorIso.hom.app X = T.tensorIso.hom.app X) :
    IsMonoidalIso T T' (scalarNatIso V hc) where
  tensor X := by
    simp [← h, scalarNatIso_hom_app, MonoidalCategory.tensorHom_def,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, smul_smul]
  unit p := by
    simp [HoTensorStructure.unitIso_eq_smul hc h p, scalarNatIso_hom_app]

/-- They are so in one way up to a scalar: between any two ways multiplication by a scalar is an
isomorphism of symmetric monoidal functors. -/
theorem exists_isMonoidalIso_vectorSpaces
    (T T' : HoTensorStructure (unitEndomorphisms 3 (n := 1) A)
      (anomalousTheory.vectorSpaces hQ)) :
    ∃ (c : k) (hc : c ≠ 0), IsMonoidalIso T T' (scalarNatIso _ hc) := by
  have := isEquivalence_onClosedCells
    (BrTensPresentation.unitLoops (isStrictAtUnitTwo_zeroHom hQ)).inv
  obtain ⟨c, hc, h⟩ := exists_smul_eq_comp_evalAtField
    (segalDiagram_closedCellsGamma_resolution 3 Q.symmetricMonoidal
      (objMap (A.map (SegalGamma.zeroHom (1 : ℕ))) (Q.obj (unitObj S))))
    (isMultiplicative_unitLoops_inv_three (isStrictAtUnitTwo_zeroHom hQ)) (onClosedCells_comp _ _)
    T T'
  exact ⟨c, hc, isMonoidalIso_scalarNatIso hc h⟩

/-- The values of a theory that restricts to another one, read as the values of this one. -/
theorem nonempty_comp_readValue_iso {F F' B : NUpleSimplicialSpace.{0} 1} {C : Type*} [Category* C]
    (a : F' ⟶ F) {f : F ⟶ B} {f' : F' ⟶ B} (L : C ⥤ hoCat B) [L.IsEquivalence]
    (h : Nonempty (hoCat.map a ⋙ hoCat.map f ≅ hoCat.map f')) :
    Nonempty (hoCat.map a ⋙ readValue f L ≅ readValue f' L) :=
  h.map fun i => (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i L.inv

/-- **The field theory `S'`.**  On closed 3-manifolds, which are the fillings of the surface without
points, and on the bordisms between them the anomalous theory of a boundary condition for `S'` is
`S'`. -/
theorem exists_functor_comp_anomalousTheory_iso
    {Z : (symmMonoidalFun (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) A).Obj}
    {S' : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) A).Obj}
    (h : IsDBrane Z S') :
    ∃ ι : hoCat (closedCells 3 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)) ⥤
        FilledSurface hφ,
      Nonempty (ι ⋙ FilledSurface.toFilledBord hφ ≅ hoCat.map (closedCellsMap 3 (n := 1)
        (PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin 4)) E 4 4))) ∧
      Nonempty (ι ⋙ (anomalousTheory hφ hQ Z).1 ≅
        BrTensPresentation.valueEndofunctor (isStrictAtUnitTwo_zeroHom hQ) S' ⋙
          BrTensPresentation.evalAtField) := by
  rw [anomalousTheory_fst_eq]
  have := isEquivalence_toFilledBord hφ
  have h : Nonempty (hoCat.map (closedCellsMap 3 (n := 1)
      (PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin 4)) E 4 4)) ⋙
        BrTensPresentation.valueEndofunctor (isStrictAtUnitTwo_zeroHom hQ) Z ≅
      BrTensPresentation.valueEndofunctor (isStrictAtUnitTwo_zeroHom hQ) S') :=
    nonempty_comp_readValue_iso _ (BrTensPresentation.unitLoops (isStrictAtUnitTwo_zeroHom hQ))
      (Supplements.nonempty_closedCellsMap_comp_closedCellsValue_iso (k := 3) Q.monoidal.2 _ h.2)
  let J := FilledSurface.toFilledBord hφ
  let a : _ ⥤ hoCat ((filledBord E).obj (1 : ℕ)) := hoCat.map (closedCellsMap 3 (n := 1)
    (PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin 4)) E 4 4))
  have i : (a ⋙ J.inv) ⋙ J ≅ a := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft a J.asEquivalence.counitIso ≪≫ Functor.rightUnitor a
  exact ⟨a ⋙ J.inv, ⟨i⟩, h.map fun j => (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight i _ ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight j BrTensPresentation.evalAtField⟩

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] in
/-- The trivial theory on the bordisms with coloured boundary is a boundary condition for the
trivial field theory. -/
theorem isDBrane_unitObj (hA : IsSymmetricMonoidalComplete A) (c : (A.obj (0 : ℕ)).Obj) :
    IsDBrane (symmMonoidalFun.unitObj (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) A c)
      (symmMonoidalFun.unitObj (PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) A c) :=
  ⟨hA, ((BoundaryTheorySanity.objMap_precomp_ofNatTrans _ _).trans
    (congrArg symmMonoidalFun.ofNatTrans (comp_unitTransFrom _ _ _))) ▸
      FurtherTheory.FusionLoops.HigherCat.IsEquivalentObj.refl _ _⟩

/-- A theory with one vector space as its value everywhere has a constant anomalous theory. -/
theorem nonempty_functor_iso_const
    {Z : (symmMonoidalFun (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) A).Obj}
    {V : ModuleCat k} (h : Nonempty (BrTensPresentation.valueEndofunctor
      (isStrictAtUnitTwo_zeroHom hQ) Z ⋙ BrTensPresentation.evalAtField ≅
        (Functor.const _).obj V)) :
    Nonempty ((anomalousTheory hφ hQ Z).1 ≅ (Functor.const _).obj V) := by
  rw [anomalousTheory_fst_eq]
  obtain ⟨i⟩ := h
  exact ⟨Functor.isoWhiskerLeft (FilledSurface.toFilledBord hφ) i⟩

/-- **The trivial theory.**  The trivial boundary condition for the trivial field theory gives `k`
to every filled surface and the identity to every morphism. -/
theorem nonempty_anomalousTheory_unitObj_iso (c : (A.obj (0 : ℕ)).Obj) :
    Nonempty ((anomalousTheory hφ hQ (symmMonoidalFun.unitObj
      (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) A c)).1 ≅
        (Functor.const _).obj (ModuleCat.of k k)) :=
  nonempty_functor_iso_const hφ hQ
    (nonempty_valueEndofunctor_unitObj_iso (isStrictAtUnitTwo_zeroHom hQ)
      (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) c)

/-- The theory is determined up to isomorphism by the values of `Z` at closed 3-morphisms: any
functor to endofunctors of the category of vector spaces whose loops are these values gives it. -/
theorem nonempty_iso_anomalousTheory
    (V : hoCat ((filledBord E).obj (1 : ℕ)) ⥤ BrTensPresentation.UnitEndofunctor S)
    (hV : Nonempty (V ⋙ BrTensPresentation.unitLoops (isStrictAtUnitTwo_zeroHom hQ) ≅
      hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z))) :
    Nonempty (FilledSurface.toFilledBord hφ ⋙ anomalousTheory.ofValue V ≅
      (anomalousTheory hφ hQ Z).1) := by
  rw [anomalousTheory_fst_eq]
  obtain ⟨i⟩ := hV
  let L := BrTensPresentation.unitLoops (isStrictAtUnitTwo_zeroHom hQ)
  exact ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight ((Functor.rightUnitor V).symm ≪≫
    Functor.isoWhiskerLeft V L.asEquivalence.unitIso ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight i L.inv) _)⟩

/-- Every two fillings have places among the filled surfaces where the vector space of the disjoint
union is the tensor product. -/
theorem exists_iso_anomalousTheory_sum {M M' : BordismB.ClosedOrientedManifold 2}
    (H : BordismB (ClosedOrientedManifold.empty 2) M)
    (H' : BordismB (ClosedOrientedManifold.empty 2) M') :
    ∃ N N' U : FilledSurface hφ,
      (⟨N.surface, N.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨M, H⟩ ∧
      (⟨N'.surface, N'.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨M', H'⟩ ∧
      (⟨U.surface, U.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) =
        ⟨M.sum M', Published3.nullBordismSum H H'⟩ ∧
      Nonempty ((anomalousTheory hφ hQ Z).1.obj N ⊗ (anomalousTheory hφ hQ Z).1.obj N' ≅
        (anomalousTheory hφ hQ Z).1.obj U) := by
  obtain ⟨N, N', T, h, h', h₀, h₁⟩ := exists_filledSurface_pair hφ H H'
  obtain ⟨U, hU, hU'⟩ := exists_filledSurface_fold h₀ h₁
  obtain ⟨M, hM⟩ := exists_tensorFunctor hφ hQ Z
  obtain ⟨i, -⟩ := exists_iso_forall_functor_tensor hφ M
  rw [← hM]
  refine ⟨N, N', U, h, h', hU'.trans ?_, ⟨i (T := hoCat.mk T) ⟨congrArg hoCat.mk h₀,
    congrArg hoCat.mk h₁, congrArg hoCat.mk hU⟩⟩⟩
  exact congrArg₂ (fun s t : Σ S, BordismB (ClosedOrientedManifold.empty 2) S =>
    (⟨s.1.sum t.1, Published3.nullBordismSum s.2 t.2⟩ :
      Σ S, BordismB (ClosedOrientedManifold.empty 2) S)) h h'

end Theory

end

end FurtherNotions.AnomalousTheorySanity
