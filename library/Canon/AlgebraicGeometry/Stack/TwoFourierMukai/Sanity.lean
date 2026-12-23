import Canon.AlgebraicGeometry.Stack.TwoFourierMukai
import Canon.AlgebraicGeometry.Prestack.ShvCat.Sanity
import Canon.Lemmas.ComplementaryLemmas.ShvCat.IsomorphicSections
import Canon.Lemmas.ComplementaryLemmas.ShvCat.StructureSheaf
import Canon.Lemmas.DerivedGeometry.FlatDescent.AnimatedMaps
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact

/-!
# Tests of gerbes and the 2-Fourier–Mukai transform

* The sheaves of categories with a trivialisation along all points are those equivalent to the
  structure sheaf; each gives a gerbe, the trivial one.
* On the product of two points the trivial gerbe is of 2-Fourier–Mukai type.
* On the product of a point with a prestack without points no gerbe is, over a nonzero ring.
* The 2-Fourier–Mukai transform is determined by the gerbe.

The assumptions on modules among presentable infinity-categories are theorems: see
`ComplementaryLemmas.isCoCartesianFamily_commutativeModules`, and
`ComplementaryLemmas.exists_isOfTwoFourierMukaiType` for an example without assumptions.
-/

namespace ComplementaryLemmas.TwoFourierMukaiSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Q : ModuleFunctor k} {Y : Prestack k}

/-- The constant map of points starts at its point. -/
theorem source_const {X : SSet.{u}} (y : Δ[0] ⟶ X) : stdSimplex.δ 1 ≫ stdSimplex.σ 0 ≫ y = y := by
  rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 1 ≫ stdSimplex.σ 0) (𝟙 _),
    Category.id_comp]

/-- Staying at a point is an étale covering of it. -/
theorem isEtalePointCover_const
    (y : Δ[0] ⟶ SSet.uliftFunctor.{u + 2, u + 1}.obj (simplicialPointsOf Y)) :
    IsEtalePointCover (stdSimplex.σ 0 ≫ y) := by
  have h : (yonedaEquiv (stdSimplex.σ 0 ≫ y)).down =
      (simplicialPointsOf Y : SSet.{u + 1}).σ 0 (yonedaEquiv y).down :=
    congrArg ULift.down ((congrArg (y.app (op ⦋1⦌)) (yonedaEquiv.symm.injective
      (stdSimplex.isTerminalObj₀.hom_ext _ _))).trans (σ_naturality_apply y 0 (yonedaEquiv (𝟙 _))))
  let a := (((simplicialPointsOf Y).ι ≫ fst _ _ ≫ Y.proj).app (op ⦋0⦌) (yonedaEquiv y).down)
  have h' : ((simplicialPointsOf Y).ι ≫ fst _ _ ≫ Y.proj).app (op ⦋1⦌)
      (yonedaEquiv (stdSimplex.σ 0 ≫ y)).down = (Edge.id a).edge := by
    rw [h]
    exact σ_naturality_apply _ _ _
  have hi := isInvertibleEdge_id a
  refine ⟨?_, ?_⟩
  · rw [h']
    exact animatedAlgebras.isEtale_of_isInvertibleEdge _ hi
  · rw [h']
    exact animatedAlgebras.isFaithfullyFlat_of_isInvertibleEdge _ hi

/-- **Two maps to the total space of an inner fibration are naturally equivalent over the base
exactly when there is a natural equivalence of one with the other.** -/
theorem areNaturallyEquivalentOver_iff_exists {B D S : SSet.{u}} {q : D ⟶ S} [InnerFibration q]
    {F G : B ⟶ D} :
    AreNaturallyEquivalentOver q F G ↔ ∃ h, IsNaturalEquivalenceOver q F G h :=
  areNaturallyEquivalentOver_iff.trans
    ⟨fun ⟨h, h₀, h₁, hq, hi⟩ => ⟨h, h₀, h₁, hq, hi⟩, fun ⟨h, h₀, h₁, hq, hi⟩ => ⟨h, h₀, h₁, hq, hi⟩⟩

/-- The identity is an equivalence. -/
theorem isNaturalEquivalenceOver_refl {B D S : SSet.{u}} (q : D ⟶ S) (F : B ⟶ D) :
    IsNaturalEquivalenceOver q F F (fst _ _ ≫ F) :=
  ⟨ι₀_fst_assoc _ _, ι₁_fst_assoc _ _, Category.assoc _ _ _, fun b =>
    isInvertibleEdge_of_edge_eq (f := Edge.id (F.app _ b)) (component_fst_comp F b).symm
      (isInvertibleEdge_id _)⟩

/-- A natural equivalence restricts along a map. -/
theorem isNaturalEquivalenceOver_restrict {B B' D S : SSet.{u}} {q : D ⟶ S} {F G : B ⟶ D}
    {h : B ⊗ Δ[1] ⟶ D} (hh : IsNaturalEquivalenceOver q F G h) (a : B' ⟶ B) :
    IsNaturalEquivalenceOver q (a ≫ F) (a ≫ G) (a ▷ Δ[1] ≫ h) :=
  ⟨by rw [← hh.source, ι₀_comp_assoc], by rw [← hh.target, ι₁_comp_assoc],
    by rw [Category.assoc, hh.over, whiskerRight_fst_assoc, Category.assoc],
    hh.invertible.restrict a⟩

/-- **The quasi-coherent sheaves at a point over an algebra `A`** are the algebra of `A`-modules, as
a module over itself. -/
theorem quasiCoherentSheaves_app
    (y : (SSet.uliftFunctor.{u + 2, u + 1}.obj (simplicialPointsOf Y)) _⦋0⦌) :
    (quasiCoherentSheaves Q Y).app _ y = ((regularAlgebra PrLTensor.proj.{u, u + 1}
      (Q.functor.app _ ((SSet.uliftFunctor.{u + 2, u + 1}.map (simplicialPointsOf.algebra Y)).app _
        y))).app _ (NFin.pt 1)).1 :=
  (congrArg ((regularModules PrLTensor.proj.{u, u + 1}).app (op ⦋0⦌)) (Prod.ext
    (SSet.const_app_vertex _ (NFin.pt 1)).symm (SSet.const_app_vertex (NFin.pt 1) y))).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (lift_const_regularModules _ _) _) (NFin.pt 1))

/-- So their category is that of the `A`-modules. -/
theorem exists_isEquivalence_quasiCoherentSheaves {A : SimplicialObject (CommAlgCat.{u} k)}
    {y : (SSet.uliftFunctor.{u + 2, u + 1}.obj (simplicialPointsOf Y)) _⦋0⦌}
    (hA : (SSet.uliftFunctor.{u + 2, u + 1}.map (simplicialPointsOf.algebra Y)).app _ y =
      ULift.up (nerveEquiv.symm A)) :
    ∃ F : (CatInfty.obj ((commutativeModules.forget PrLTensor.proj.{u, u + 1} ≫
        PrLTensor.inclusion ≫ CatInftyTimes.product).app _
          ((quasiCoherentSheaves Q Y).app _ y))).obj ⟶ ShvCat.modulesOver A, IsEquivalence F := by
  rw [quasiCoherentSheaves_app, hA]
  exact ShvCat.exists_isEquivalence_value Q A

/-- **The structure sheaf** is a sheaf of categories with a trivialisation along all points. -/
theorem exists_isTrivialisation [IsSymmetricMonoidal PrLTensor.proj.{u, u + 1}]
    (hM : IsCoCartesianFibration (commutativeModules.proj PrLTensor.proj.{u, u + 1})) :
    ∃ O : (ShvCat Q Y : SSet.{u + 2}) _⦋0⦌, IsUnitVertex (shvCatProj Q Y) O.1 ∧
      ∃ h, IsTrivialisation O (𝟙 _) h := by
  obtain ⟨O, hO, h⟩ := exists_structureSheaf Q Y hM
  refine ⟨O, hO, fst _ _ ≫ 𝟙 _ ≫ quasiCoherentSheaves Q Y, ?_⟩
  rw [IsTrivialisation, h]
  exact isNaturalEquivalenceOver_refl _ _

/-- **The sheaves of categories with a trivialisation along all points** are those equivalent to the
structure sheaf. -/
theorem vertexIso_iff_exists_isTrivialisation {O : (ShvCat Q Y : SSet.{u + 2}) _⦋0⦌}
    (hO : ShvCat.family O = quasiCoherentSheaves Q Y) (L : (ShvCat Q Y : SSet.{u + 2}) _⦋0⦌) :
    SSet.VertexIso _ O L ↔ ∃ h, IsTrivialisation L (𝟙 _) h := by
  have : InnerFibration PrLTensor.proj.{u, u + 1} := PrLTensor.innerFibration_proj
  have := commutativeModules.innerFibration_proj PrLTensor.proj.{u, u + 1}
  have : Quasicategory NFin.{u + 2} := inferInstanceAs (Quasicategory (nerve _))
  have := ShvCatSanity.quasicategory_commutativeAlgebras.{u}
  have := quasicategory_tensorObj
    (commutativeAlgebras PrLTensor.proj.{u, u + 1} : SSet.{u + 2}) NFin.{u + 2}
  change _ ↔ ∃ h, IsNaturalEquivalenceOver _ (𝟙 _ ≫ quasiCoherentSheaves Q Y) _ h
  rw [← hO]
  exact vertexIso_iff_exists_homotopy.trans
    ⟨fun ⟨h, h₀, h₁, hq, hi⟩ => ⟨h, h₀, h₁, hq, hi⟩, fun ⟨h, h₀, h₁, hq, hi⟩ => ⟨h, h₀, h₁, hq, hi⟩⟩

/-- A gerbe on the point has an object over some algebra. -/
theorem exists_nonempty_obj (G : GmGerbe Q (point k)) : ∃ y, (G.obj y).Nonempty := by
  obtain ⟨y, -, -⟩ := FurtherTheory.SimplicialQCohInitial.exists_initial_point k
  obtain ⟨e, -, -, h⟩ := G.locally_nonempty (yonedaEquiv.symm (ULift.up y))
  exact ⟨_, h⟩

/-- The trivial gerbe, given by a trivialised sheaf of categories. -/
def trivialGerbe {L : (ShvCat Q Y : SSet.{u + 2}) _⦋0⦌} {t} (ht : IsTrivialisation L (𝟙 _) t) :
    GmGerbe Q Y where
  twisted := L
  obj y := {y ▷ Δ[1] ≫ t}
  locally_nonempty y := ⟨stdSimplex.σ 0 ≫ y, source_const y, isEtalePointCover_const y, _, rfl⟩
  isTrivialisation := by
    rintro y _ rfl
    exact isNaturalEquivalenceOver_restrict ht y
  exists_restriction := by
    rintro e _ rfl
    exact ⟨_, isNaturalEquivalenceOver_restrict ht e, by rw [← comp_whiskerRight_assoc],
      by rw [← comp_whiskerRight_assoc]; rfl⟩
  locally_isomorphic := by
    rintro y _ _ rfl rfl
    have h := isNaturalEquivalenceOver_restrict ht (stdSimplex.σ 0 ≫ y)
    have h' : stdSimplex.δ 1 ▷ Δ[1] ≫ (stdSimplex.σ 0 ≫ y) ▷ Δ[1] ≫ t = y ▷ Δ[1] ≫ t := by
      rw [← comp_whiskerRight_assoc, source_const]
    exact ⟨_, _, _, source_const y, isEtalePointCover_const y, h, h', h, h', rfl⟩

/-- A map of prestacks that is bijective on points is an isomorphism. -/
theorem isIso_of_points {X Y : Prestack k} (f : X ⟶ Y) [h : IsIso (Hom.points f)] : IsIso f := by
  have : IsIso ((Over.forget _).map f.hom) := h
  have : IsIso ((ObjectProperty.ι _).map f) := isIso_of_reflects_iso f.hom (Over.forget _)
  exact isIso_of_reflects_iso f (ObjectProperty.ι _)

/-- An isomorphism is left adjoint to its inverse. -/
theorem isLeftAdjoint_inv {C D : SSet.{u}} [hC : Quasicategory C] [hD : Quasicategory D] (F : C ⟶ D)
    [IsIso F] : IsLeftAdjoint F (inv F) :=
  let F' : (⟨C, hC⟩ : SSet.QCat.{u}) ⟶ ⟨D, hD⟩ := ObjectProperty.homMk F
  let G' : (⟨D, hD⟩ : SSet.QCat.{u}) ⟶ ⟨C, hC⟩ := ObjectProperty.homMk (inv F)
  let a : InfinityCat.Adjunction F' G' :=
    { unit := fst _ _
      counit := fst _ _
      ι₀_unit := ι₀_fst _
      ι₁_unit := (ι₁_fst _).trans (IsIso.hom_inv_id F).symm
      ι₀_counit := (ι₀_fst _).trans (IsIso.inv_hom_id F).symm
      ι₁_counit := ι₁_fst _
      left_triangle := ⟨fst _ _ ≫ F, whiskerLeft_fst_assoc _ _ _,
        (whiskerLeft_fst_assoc _ _ _).trans (whiskerRight_fst _ _).symm,
        whiskerLeft_fst_assoc _ _ _⟩
      right_triangle := ⟨fst _ _ ≫ inv F, (whiskerLeft_fst_assoc _ _ _).trans
        (whiskerRight_fst _ _).symm, whiskerLeft_fst_assoc _ _ _, whiskerLeft_fst_assoc _ _ _⟩ }
  a.isLeftAdjoint

/-- The projections of the product with the point are isomorphisms. -/
theorem isIso_projections_point (Y : Prestack k) :
    IsIso (prod.fst Y (point k)) ∧ IsIso (prod.snd (point k) Y) := by
  have : IsIso (point k).proj := inferInstanceAs (IsIso (𝟙 _))
  have h₁ : IsIso (Hom.points (prod.fst Y (point k))) :=
    inferInstanceAs (IsIso (Limits.pullback.fst Y.proj (point k).proj))
  have h₂ : IsIso (Hom.points (prod.snd (point k) Y)) :=
    inferInstanceAs (IsIso (Limits.pullback.snd (point k).proj Y.proj))
  exact ⟨isIso_of_points _, isIso_of_points _⟩

/-- **On the product of two points the trivial gerbe is of 2-Fourier–Mukai type.** -/
theorem exists_isOfTwoFourierMukaiType [IsSymmetricMonoidal PrLTensor.proj.{u, u + 1}]
    (hM : IsCoCartesianFamily (commutativeModules.proj PrLTensor.proj.{u, u + 1})) :
    ∃ G : GmGerbe Q (prod (point k) (point k)), G.IsOfTwoFourierMukaiType := by
  obtain ⟨O, hO, t, ht⟩ := exists_isTrivialisation (Q := Q) (Y := prod (point k) (point k)) hM.1
  have hS := ShvCatSanity.isSymmetricMonoidal_shvCatProj Q hM
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct ⟨_, _, hS (prod (point k) (point k))⟩
  have hQ (Y : Prestack k) : Quasicategory (ShvCat Q Y : SSet.{u + 2}) :=
    FoundationalLemmas.quasicategory_underlying ⟨_, _, hS Y⟩
  have := (isIso_projections_point (point k)).1
  have := (isIso_projections_point (point k)).2
  have := ShvCatSanity.isIso_shvCatPullback Q (prod.fst (point k) (point k))
  have := ShvCatSanity.isIso_shvCatPullback Q (prod.snd (point k) (point k))
  have h := ((FoundationalLemmas.areNaturallyEquivalent_tensor_const hT
    (hO.isUnitObject (hS _))).symm.comp_right (inv (shvCatPullback Q (prod.snd _ _)))).comp_left
      (shvCatPullback Q (prod.fst _ _))
  rw [Category.id_comp, Category.assoc] at h
  exact ⟨trivialGerbe ht, _, ⟨hS _, T, _, hT, isLeftAdjoint_inv _, h⟩, isEquivalence_of_isIso _⟩

/-- **The transform is determined by the gerbe,** up to natural equivalence. -/
theorem areNaturallyEquivalent_of_isTwoFourierMukai
    (hM : IsCoCartesianFamily (commutativeModules.proj PrLTensor.proj.{u, u + 1}))
    {Y₁ Y₂ : Prestack k} {G : GmGerbe Q (prod Y₁ Y₂)}
    {Φ Φ' : (ShvCat Q Y₁ : SSet.{u + 2}) ⟶ ShvCat Q Y₂} (h : G.IsTwoFourierMukai Φ)
    (h' : G.IsTwoFourierMukai Φ') : AreNaturallyEquivalent Φ Φ' := by
  obtain ⟨hS, T, P, hT, hP, h⟩ := h
  obtain ⟨_, T', P', hT', hP', h'⟩ := h'
  have hQ (Y : Prestack k) : Quasicategory (ShvCat Q Y : SSet.{u + 2}) :=
    FoundationalLemmas.quasicategory_underlying
      ⟨_, _, ShvCatSanity.isSymmetricMonoidal_shvCatProj Q hM Y⟩
  let A : SSet.QCat.{u + 2} := ⟨_, hQ Y₂⟩
  let B : SSet.QCat.{u + 2} := ⟨_, hQ (prod Y₁ Y₂)⟩
  let F : A ⟶ B := ObjectProperty.homMk (shvCatPullback Q (prod.snd Y₁ Y₂))
  obtain ⟨a⟩ := IsLeftAdjoint.nonempty_adjunction (F := F) (G := ObjectProperty.homMk P) hP
  obtain ⟨a'⟩ := IsLeftAdjoint.nonempty_adjunction (F := F) (G := ObjectProperty.homMk P') hP'
  have hPP : AreNaturallyEquivalent P P' :=
    a.areNaturallyEquivalent_right a' (areNaturallyEquivalent_refl _)
  have hTT := FoundationalLemmas.areNaturallyEquivalent_of_isTensorProduct hT hT'
  refine h.trans (AreNaturallyEquivalent.trans ?_ h'.symm)
  exact (((hTT.comp_right P).trans (hPP.comp_left T')).comp_left _).comp_left _

/-- **Over a nonzero ring no gerbe on the product with an empty prestack is of 2-Fourier–Mukai
type,** as the point has sheaves of categories that are not equivalent. -/
theorem not_isOfTwoFourierMukaiType [IsSymmetricMonoidal PrLTensor.proj.{u, u + 1}] [Nontrivial k]
    (hM : IsCoCartesianFibration (commutativeModules.proj PrLTensor.proj.{u, u + 1}))
    (hY : ∀ n, IsEmpty (Y.points _⦋n⦌)) (G : GmGerbe Q (prod (point k) Y)) :
    ¬ G.IsOfTwoFourierMukaiType := by
  rintro ⟨Φ, -, _, _, Ψ, h, -⟩
  obtain ⟨L, M, hLM⟩ := ShvCatSanity.exists_not_vertexIso_point Q hM
  obtain ⟨i⟩ := h.nonempty_iso_hoFunctor
  obtain ⟨hu⟩ := ShvCatSanity.nonempty_unique_of_isEmpty Q hY
  have hΦ : Φ.app _ L = Φ.app _ M := Subsingleton.elim _ _
  have key (N : (ShvCat Q (point k) : SSet.{u + 2}) _⦋0⦌) :
      SSet.VertexIso _ N (Ψ.app _ (Φ.app _ N)) := ⟨i.app ((hoFunctor.obj.equiv _).symm N)⟩
  obtain ⟨a⟩ := key L
  obtain ⟨b⟩ := key M
  exact hLM ⟨a ≪≫ eqToIso (by rw [hΦ]) ≪≫ b.symm⟩

end ComplementaryLemmas.TwoFourierMukaiSanity
