import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.AlgebraicTopology.HomotopyColimit.Basic.Sanity
import Canon.AlgebraicTopology.SimplicialObject.Bar

universe u

open CategoryTheory Simplicial

namespace HT.Witnesses.AlgebraicTopology.HomotopyColimit.Basic

/-- The walking arrow `[1] = (0 → 1)` as an object of `Cat(Fin 2)`. -/
def walkingArrow : CategoryOn.{0} (Fin 2) :=
  CategoryOn.mk (Preorder.smallCategory (Fin 2))

/-- The indiscrete preorder on `Fin 2`: every `s ≤ t`. -/
abbrev indiscretePreorder : Preorder (Fin 2) where
  le _ _ := True
  lt _ _ := False
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun h ↦ h.2 trivial⟩

/-- The walking isomorphism `0 ≅ 1` (indiscrete category on `Fin 2`) as an object of
`Cat(Fin 2)`. -/
def walkingIso : CategoryOn.{0} (Fin 2) :=
  CategoryOn.mk (@Preorder.smallCategory (Fin 2) indiscretePreorder)

/-- The identity-on-objects functor `[1] → (0 ≅ 1)`, a morphism of `Cat(Fin 2)` (the
localization of the walking arrow at its arrow). -/
def arrowToIso : CategoryOn.Hom walkingArrow walkingIso where
  map _ := ⟨⟨trivial⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The constant simplicial category at a small category `S`, an object of `Cat(S)`. -/
abbrev constCat (S : Type u) [SmallCategory S] : SimplicialObject (CategoryOn.{u} S) :=
  (SimplicialObject.const _).obj (CategoryOn.mk ‹SmallCategory S›)

end HT.Witnesses.AlgebraicTopology.HomotopyColimit.Basic

universe uDK

namespace HomotopyColimitBasicModels

/-- The quiver on `Fin 3` of non-identity morphisms of `I = (0 < 1 < 2)`. -/
abbrev reducedQuiver : Quiver.{0} (Fin 3) :=
  (PointedGraphOn.nonBase (PointedGraphOn.forget.obj fin3Cat)).quiver

/-- The non-identity morphism `0 ⟶ 1` of `I`. -/
def r01 : PointedGraphOn.nonBase (PointedGraphOn.forget.obj fin3Cat) (0, 1) :=
  ⟨(⟨⟨by decide⟩⟩ : ULift (PLift ((0 : Fin 3) ≤ 1))), fun h => absurd h.1 (by decide)⟩

/-- The non-identity morphism `1 ⟶ 2` of `I`. -/
def r12 : PointedGraphOn.nonBase (PointedGraphOn.forget.obj fin3Cat) (1, 2) :=
  ⟨(⟨⟨by decide⟩⟩ : ULift (PLift ((1 : Fin 3) ≤ 2))), fun h => absurd h.1 (by decide)⟩

/-- The non-identity morphism `0 ⟶ 2` of `I`. -/
def r02 : PointedGraphOn.nonBase (PointedGraphOn.forget.obj fin3Cat) (0, 2) :=
  ⟨(⟨⟨by decide⟩⟩ : ULift (PLift ((0 : Fin 3) ≤ 2))), fun h => absurd h.1 (by decide)⟩

/-- The path `(0 → 1 → 2)` of length `2` of non-identity morphisms. -/
def reducedPath012 : @Quiver.Path _ reducedQuiver (0 : Fin 3) 2 :=
  @Quiver.Path.cons _ reducedQuiver 0 1 2 (@Quiver.Hom.toPath _ reducedQuiver 0 1 r01) r12

/-- The path `(0 → 2)` of length `1` of non-identity morphisms. -/
def reducedPath02 : @Quiver.Path _ reducedQuiver (0 : Fin 3) 2 :=
  @Quiver.Hom.toPath _ reducedQuiver 0 2 r02

/-- The two paths from `0` to `2` of non-identity morphisms are distinct. -/
theorem reducedPath012_ne : reducedPath012 ≠ reducedPath02 :=
  fun h => absurd (congrArg (@Quiver.Path.length _ reducedQuiver 0 2) h : 2 = 1) (by decide)

/-- The `1`-simplex of `Ĩ(0, 2)` given by the one-edge path of `(FU)² I` whose single generator is
the path `0 → 1 → 2` of `F U I`, a non-identity morphism of `F U I`. -/
noncomputable def reducedEdge012 :
    @Quiver.Hom (PointedGraphOn.freeAdjunction.toComonad.barObj fin3Cat 2).Obj _
      (0 : Fin 3) (2 : Fin 3) :=
  @Quiver.Hom.toPath _ (PointedGraphOn.nonBase (PointedGraphOn.forget.obj
    (PointedGraphOn.free.obj (PointedGraphOn.forget.obj fin3Cat)))).quiver 0 2
    ⟨reducedPath012, fun h => absurd h.1 (by decide)⟩

/-- The face `d_0 : F_1 I ⟶ F_0 I` of the reduced Dwyer–Kan resolution of `I = (0 < 1 < 2)`, a
morphism of `Cat(Fin 3)` from `(FU)² I` to `F U I`: it is the counit `ε_{F U I}`, which composes a
path of paths of non-identity morphisms of `I` into a single path. Both categories are free, and
in each of them the hom-set `(0, 2)` has at least two elements.
See more: Dugger, A primer on homotopy colimits, §16.7, unnumbered. -/
noncomputable def dwyerKanFace0 :
    CategoryOn.Hom (PointedGraphOn.freeAdjunction.toComonad.barObj fin3Cat 2)
      (PointedGraphOn.freeAdjunction.toComonad.barObj fin3Cat 1) :=
  PointedGraphOn.freeAdjunction.toComonad.barFace fin3Cat 1 (0 : Fin 2)

/-- Pin: the witness `dwyerKanFace0` is the counit `ε_{F U I}` of the adjunction `F ⊣ U`. -/
theorem dwyerKanFace0_eq_counit : dwyerKanFace0 =
    PointedGraphOn.freeAdjunction.counit.app
      (PointedGraphOn.freeAdjunction.toComonad.barObj fin3Cat 1) :=
  rfl

/-- The free/forgetful adjunction `F ⊣ U` between `Cat(S)` and `Graph∗(S)` (Dugger §16.7) as the
universal property of the unit, for an arbitrary `C : Cat(S)`: for every pointed graph `P` and
pointed map `ψ : P ⟶ U C` there is exactly one `Φ : F P ⟶ C` with `η_P ≫ U Φ = ψ`. -/
theorem reducedUnit_universal {S : Type uDK} (C : CategoryOn.{uDK} S) (P : PointedGraphOn S)
    (ψ : P ⟶ PointedGraphOn.forget.obj C) :
    ∃! Φ : PointedGraphOn.free.obj P ⟶ C,
      PointedGraphOn.freeAdjunction.unit.app P ≫ PointedGraphOn.forget.map Φ = ψ :=
  ⟨(PointedGraphOn.freeAdjunction.homEquiv P C).symm ψ,
    (PointedGraphOn.freeAdjunction.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _),
    fun _ hΦ => (Equiv.eq_symm_apply _).2
      ((PointedGraphOn.freeAdjunction.homEquiv_unit _ _ _).trans hΦ)⟩

/-- The free/forgetful adjunction `F ⊣ U` between `Cat(S)` and `Graph∗(S)` (Dugger §16.7) as the
universal property of the counit `ε_C`, for an arbitrary `C : Cat(S)`: every `Φ : F P ⟶ C` out of
a free category factors as `F ψ ≫ ε_C` for exactly one pointed map `ψ : P ⟶ U C`. -/
theorem reducedCounit_universal {S : Type uDK} (C : CategoryOn.{uDK} S) (P : PointedGraphOn S)
    (Φ : PointedGraphOn.free.obj P ⟶ C) :
    ∃! ψ : P ⟶ PointedGraphOn.forget.obj C,
      PointedGraphOn.free.map ψ ≫ PointedGraphOn.freeAdjunction.counit.app C = Φ :=
  ⟨PointedGraphOn.freeAdjunction.homEquiv P C Φ,
    (PointedGraphOn.freeAdjunction.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _),
    fun _ hψ => (Equiv.symm_apply_eq _).1
      ((PointedGraphOn.freeAdjunction.homEquiv_counit _ _ _).trans hψ)⟩

/-- First theorem at the witness (Dugger §16.7: `F` is left adjoint to `U`, with counit `ε`): the
witness is `ε_{F U I}`, it sends each generator (a non-identity morphism `e` of `F U I`) to `e`,
and it has the universal property of the counit: every `Φ : F P ⟶ F U I` out of a free category
is `F ψ ≫ dwyerKanFace0` for exactly one pointed map `ψ : P ⟶ U(F U I)`. The target `F U I` is a
free category, so the uniqueness is not automatic. -/
theorem dwyerKanFace0_first :
    dwyerKanFace0 = PointedGraphOn.freeAdjunction.counit.app
        (PointedGraphOn.freeAdjunction.toComonad.barObj fin3Cat 1) ∧
    (∀ (s t : Fin 3) (e : PointedGraphOn.nonBase (PointedGraphOn.forget.obj
        (PointedGraphOn.freeAdjunction.toComonad.barObj fin3Cat 1)) (s, t)),
      dwyerKanFace0.map (s := s) (t := t) (@Quiver.Hom.toPath _ (PointedGraphOn.nonBase
        (PointedGraphOn.forget.obj (PointedGraphOn.free.obj
          (PointedGraphOn.forget.obj fin3Cat)))).quiver s t e) = e.1) ∧
    ∀ (P : PointedGraphOn (Fin 3))
      (Φ : PointedGraphOn.free.obj P ⟶
        PointedGraphOn.freeAdjunction.toComonad.barObj fin3Cat 1),
      ∃! ψ : P ⟶ PointedGraphOn.forget.obj
          (PointedGraphOn.freeAdjunction.toComonad.barObj fin3Cat 1),
        PointedGraphOn.free.map ψ ≫ dwyerKanFace0 = Φ :=
  ⟨dwyerKanFace0_eq_counit, fun s t e => by
    rw [dwyerKanFace0_eq_counit]; exact Category.id_comp _,
    fun P Φ => by rw [dwyerKanFace0_eq_counit]; exact reducedCounit_universal _ P Φ⟩

/-- The generator of `(FU)² I` given by the one-edge path `0 → 1` of `F U I`. -/
noncomputable def gen01 : @Quiver.Hom (PointedGraphOn.freeAdjunction.toComonad.barObj fin3Cat 2).Obj
    _ (0 : Fin 3) (1 : Fin 3) :=
  @Quiver.Hom.toPath _ (PointedGraphOn.nonBase (PointedGraphOn.forget.obj
    (PointedGraphOn.free.obj (PointedGraphOn.forget.obj fin3Cat)))).quiver 0 1
    ⟨@Quiver.Hom.toPath _ reducedQuiver 0 1 r01, fun h => absurd h.1 (by decide)⟩

/-- The generator of `(FU)² I` given by the one-edge path `1 → 2` of `F U I`. -/
noncomputable def gen12 : @Quiver.Hom (PointedGraphOn.freeAdjunction.toComonad.barObj fin3Cat 2).Obj
    _ (1 : Fin 3) (2 : Fin 3) :=
  @Quiver.Hom.toPath _ (PointedGraphOn.nonBase (PointedGraphOn.forget.obj
    (PointedGraphOn.free.obj (PointedGraphOn.forget.obj fin3Cat)))).quiver 1 2
    ⟨@Quiver.Hom.toPath _ reducedQuiver 1 2 r12, fun h => absurd h.1 (by decide)⟩

/-- Separation: the witness is not injective on `(0, 2)`. The one-edge path `reducedEdge012` and
the two-edge path `gen01 ≫ gen12` of `(FU)² I` are distinct, and both go to the path `0 → 1 → 2`
of `F U I`; the identity of `(FU)² I` is injective. -/
theorem dwyerKanFace0_sep_not_injective :
    reducedEdge012 ≠ gen01 ≫ gen12 ∧
      dwyerKanFace0.map reducedEdge012 = reducedPath012 ∧
      dwyerKanFace0.map (gen01 ≫ gen12) = reducedPath012 := by
  refine ⟨fun h => absurd (congrArg (@Quiver.Path.length _ (PointedGraphOn.nonBase
    (PointedGraphOn.forget.obj (PointedGraphOn.free.obj
      (PointedGraphOn.forget.obj fin3Cat)))).quiver 0 2) h : 1 = 2) (by decide), ?_, ?_⟩
  · exact dwyerKanFace0_first.2.1 0 2 _
  · refine (dwyerKanFace0.map_comp gen01 gen12).trans ?_
    exact congrArg₂ (@CategoryStruct.comp
        (PointedGraphOn.freeAdjunction.toComonad.barObj fin3Cat 1).Obj _ _ _ _)
      (dwyerKanFace0_first.2.1 0 1 _) (dwyerKanFace0_first.2.1 1 2 _)

end HomotopyColimitBasicModels

