import Canon.AlgebraicGeometry.Stack.FormalGroups.Coordinate
import Canon.HT.Witnesses.AlgebraicGeometry.FormalGroup.Coordinate

universe u

open CategoryTheory Limits Opposite Pseudofunctor

namespace AlgebraicGeometry

open Scheme

/-- The object `(Ĝ_a / Spec ℚ, x)` of `M_coord`: the formal additive group `Ĝ_a = Spf ℚ[[x]]` over
`Spec ℚ` with its standard coordinate `x`, the function `f ↦ f` (Goerss Def. 2.13, Def. 2.17).
Catalogue: ht-def-moduli-stack-of-coordinatized-formal-groups. -/
noncomputable def CoordinatizedFormalGroupOverScheme.gaCoordinatized :
    CoordinatizedFormalGroupOverScheme.{0} where
  base := HT.Witnesses.AlgebraicGeometry.FormalGroup.Coordinate.base ℚ
  formalGroup := HT.Witnesses.AlgebraicGeometry.FormalGroup.Coordinate.formalGroup_ga ℚ
  coord := HT.Witnesses.AlgebraicGeometry.FormalGroup.Coordinate.gaCoord ℚ (Over.mk (𝟙 _))
  isCoordinate :=
    HT.Witnesses.AlgebraicGeometry.FormalGroup.Coordinate.isCoordinate_gaCoord (Over.mk (𝟙 _))

namespace FormalGroupModuli

open CoordinatizedFormalGroupOverScheme HT.Witnesses.AlgebraicGeometry.FormalGroup.Coordinate in
/-- Test (Goerss Def. 2.5 with Ex. 2.3 at `F(x, y) = x + y` over `ℚ`): `(Spec ℚ, Ĝ_a)` is an
object of `M_fg` over `Spec ℚ`, and `x = (f ↦ f)` is a coordinate of `Ĝ_a` in which the group
law is the additive law: `x(a + b) = x(a) + x(b)`. Catches a base other than `Spec ℚ`, a group
law other than addition of nilpotent functions, and a coordinate in which the law is not `F`.
Catalogue: ht-def-moduli-stack-of-formal-groups-2. -/
theorem ga_coord_add :
    toScheme.obj (⟨gaCoordinatized.base, gaCoordinatized.formalGroup⟩ : FormalGroupModuli.{0}) =
        Spec (.of ℚ) ∧
      gaCoordinatized.formalGroup.IsCoordinate gaCoordinatized.coord ∧
      ∀ (T : (Over gaCoordinatized.base)ᵒᵖ)
        (a b c : (⨆ n, gaCoordinatized.formalGroup.nbhd n).toFunctor.obj T)
        (v : T.unop ⟶ Over.mk (𝟙 _)), c.1 = a.1 + b.1 →
          gaCoordinatized.coord.app T (c, v) =
            gaCoordinatized.coord.app T (a, v) + gaCoordinatized.coord.app T (b, v) :=
  ⟨rfl, isCoordinate_gaCoord _, fun T a b c v h => by
    change gaVal _ c.1 = gaVal _ a.1 + gaVal _ b.1
    rw [h]
    rfl⟩

/-- Degenerate case: over an empty base every section of a formal group is `0` (the empty family
covers every scheme over `∅`, so `G(U)` is terminal). Catches a sheaf condition not imposed, or
the empty base excluded from `M_fg` only by accident of the definition.
Catalogue: ht-def-moduli-stack-of-formal-groups-2. -/
theorem subsingleton_sheaf_of_isEmpty (X : FormalGroupModuli.{u}) [IsEmpty X.1]
    (U : (Over X.1)ᵒᵖ) : Subsingleton (X.2.sheaf.obj.obj U) := by
  have : IsEmpty U.unop.left := Function.isEmpty U.unop.hom.base
  have hbot : ⊥ ∈ Scheme.fpqcTopology.over X.1 U.unop := by
    rw [GrothendieckTopology.mem_over_iff]
    have h0 : ⊥ ∈ Scheme.fpqcTopology U.unop.left := bot_mem_propQCTopology (P := @Flat) _
    simpa only [map_bot] using h0
  have h := (Sheaf.isTerminalOfBotCover X.2.sheaf U.unop hbot).isTerminalObj
    (CategoryTheory.forget AddCommGrpCat.{u})
  exact @Unique.instSubsingleton _ (Types.isTerminalEquivUnique _ h)

/-- The fibres of the pseudofunctor `M_fg` are groupoids (formal groups and their isomorphisms),
the fibre condition of `IsStackInGroupoids`. Catches fibres carrying all maps of sheaves.
Catalogue: ht-def-moduli-stack-of-formal-groups-2. -/
theorem isGroupoid_pseudofunctor_obj (Y : Scheme.{u}) (U : Over Y) :
    IsGroupoid ((pseudofunctor Y).obj (.mk (op U))) :=
  inferInstanceAs (IsGroupoid (Core _))

/-- Every object of `M_fg(U)` in the pseudofunctor form is (isomorphic to) a formal group over `U`.
Catches a pseudofunctor on all fpqc sheaves of abelian groups.
Catalogue: ht-def-moduli-stack-of-formal-groups-2. -/
theorem exists_iso_formalGroup_of_pseudofunctor_obj (Y : Scheme.{u}) (U : Over Y)
    (X : Core ((isFormalGroupSheaf Y).Obj (.mk (op U)))) :
    ∃ H : U.left.FormalGroup, Nonempty (H.sheaf ≅ X.of.obj) := by
  obtain ⟨H, ⟨e⟩⟩ := X.of.property (𝟙 U.left)
  exact ⟨H, ⟨e ≪≫ (Scheme.fpqcTopology.overMapPullbackId AddCommGrpCat.{u} U.left).app X.of.obj⟩⟩

/-- A morphism `(T, H) → (S, G)` of `M_fg` over `f : T → S` gives an isomorphism `H ≅ f^*G` of fpqc
sheaves over `T`, the pullback being of the target's formal group. Catches the wrong direction
(`f^*G → H` only) and non-invertible fibres.
Catalogue: ht-def-moduli-stack-of-formal-groups-2. -/
theorem nonempty_iso_overMapPullback {X Y : FormalGroupModuli.{u}} (f : X ⟶ Y) :
    Nonempty (X.2.sheaf ≅ (Scheme.fpqcTopology.overMapPullback AddCommGrpCat.{u}
      (toScheme.map f)).obj Y.2.sheaf) :=
  ⟨@asIso _ _ _ _ f.hom.hom.fiber f.hom.property⟩

variable {X Y : FormalGroupModuli.{u}} (m : X ⟶ Y) (hm : MapsFormalCompletion m) {U : Over X.1}

/-- The induced function is `x ∘ φ`: at `(p, v)` it is `x(φ p, g_! v)`. Catches a sign flip, a
power or any other function of `x(φ p)` in place of the pulled-back value.
Catalogue: ht-con-induced-coordinate-along-a-2-commuting-diagram-of-formal-gro. -/
theorem inducedFunction_app {x : Y.2.FunctionOver ((Over.map m.hom.hom.base).obj U)}
    (V : (Over X.1)ᵒᵖ) (p : (⨆ n, X.2.nbhd n).toFunctor.obj V) (v : V.unop ⟶ U) :
    (inducedFunction m hm x).app V (p, v) = x.app (op ((Over.map m.hom.hom.base).obj V.unop))
      (⟨m.hom.hom.fiber.hom.app V p.1, hm V p⟩, (Over.map m.hom.hom.base).map v) :=
  rfl

/-- Inducing along `(g, φ)` preserves changes of coordinates: if `x' = f(x)` on `Ĝ` then the
induced functions satisfy `x'∘φ = f(x∘φ)` on `Ĥ`, with the same series `f`. Catches a sign flip
(`-(x∘φ)`), which turns `f` into `-f(-X)`.
Catalogue: ht-con-induced-coordinate-along-a-2-commuting-diagram-of-formal-gro. -/
theorem inducedFunction_isCoordinateChange
    {x x' : Y.2.FunctionOver ((Over.map m.hom.hom.base).obj U)} {f : PowerSeries Γ(U.left, ⊤)}
    (h : Y.2.IsCoordinateChange x x' f) :
    X.2.IsCoordinateChange (inducedFunction m hm x) (inducedFunction m hm x') f :=
  fun T q N hN => h (op ((Over.map m.hom.hom.base).obj T.unop))
    ((⟨m.hom.hom.fiber.hom.app T q.1.1, hm T q.1⟩, (Over.map m.hom.hom.base).map q.2) :
      (⨆ n, Y.2.nbhd n).toFunctor.obj (op ((Over.map m.hom.hom.base).obj T.unop)) ×
        ((Over.map m.hom.hom.base).obj T.unop ⟶ (Over.map m.hom.hom.base).obj U)) N hN

/-- If `x` vanishes on the zero section of `Ĝ`, the induced function vanishes on that of `Ĥ`
(`φ` is additive, so `φ(0) = 0`). Catches an induced function not evaluated at `φ p`.
Catalogue: ht-con-induced-coordinate-along-a-2-commuting-diagram-of-formal-gro. -/
theorem inducedFunction_map_zero {x : Y.2.FunctionOver ((Over.map m.hom.hom.base).obj U)}
    (hx : ∀ (T : (Over Y.1)ᵒᵖ) (p : (⨆ n, Y.2.nbhd n).toFunctor.obj T)
      (v : T.unop ⟶ (Over.map m.hom.hom.base).obj U), p.1 = (0 : Y.2.sheaf.obj.obj T) →
        x.app T (p, v) = 0)
    (T : (Over X.1)ᵒᵖ) (p : (⨆ n, X.2.nbhd n).toFunctor.obj T) (v : T.unop ⟶ U)
    (hp : p.1 = (0 : X.2.sheaf.obj.obj T)) : (inducedFunction m hm x).app T (p, v) = 0 :=
  hx (op ((Over.map m.hom.hom.base).obj T.unop)) ⟨m.hom.hom.fiber.hom.app T p.1, hm T p⟩
    ((Over.map m.hom.hom.base).map v)
    ((congrArg (fun z => m.hom.hom.fiber.hom.app T z) hp).trans (map_zero _))

namespace OfFGL

variable (R : OfFGL.{u})

/-- A formal group law `F` over `X = Spec A` gives an object `(Spec A, G_F)` of `M_fg`, over
the same scheme. Catches a functor changing the base.
Catalogue: ht-def-moduli-stack-of-formal-groups-2. -/
theorem toScheme_obj_functor_obj (P : CoGrothendieck _root_.FormalGroup.moduliPrestack.{u}) :
    toScheme.obj (R.functor.obj P) = P.base.obj :=
  rfl

/-- `M_fgl → M_fg` lies over `Aff → Sch`: the morphism of `M_fg` of `(f, α)` lies over `f`. Catches
a carrier whose morphisms are not tied to the base maps.
Catalogue: ht-con-the-morphism-mfgl-to-mfg-sending-a-formal-group-law-to-its-a. -/
theorem toScheme_map_functor_map {P Q : CoGrothendieck _root_.FormalGroup.moduliPrestack.{u}}
    (m : P ⟶ Q) : toScheme.map (R.functor.map m) = AffineScheme.forgetToScheme.map m.base :=
  R.map_base m

/-- In the coordinate `x_F` the group law of `G_F` is `F`, which has no constant term: if
`x(a) = x(b) = 0` and `c = a + b` then `x(c) = F(0, 0) = 0`. Catches a law with a constant term.
Catalogue: ht-con-the-morphism-mfgl-to-mfg-sending-a-formal-group-law-to-its-a. -/
theorem coord_add_eq_zero (P : CoGrothendieck _root_.FormalGroup.moduliPrestack.{u})
    (T : (Over P.base.obj)ᵒᵖ) (a b c : (⨆ n, (R.formalGroup P).nbhd n).toFunctor.obj T)
    (v : T.unop ⟶ Over.mk (𝟙 _)) (hc : c.1 = a.1 + b.1) (ha : (R.coord P).app T (a, v) = 0)
    (hb : (R.coord P).app T (b, v) = 0) : (R.coord P).app T (c, v) = 0 := by
  have e₀ : v.left.appTop (MvPowerSeries.coeff 0 P.fiber.toFormalGroup.toPowerSeries) = 0 :=
    (congrArg (fun z => v.left.appTop z) ((MvPowerSeries.coeff_zero_eq_constantCoeff_apply _).trans
      P.fiber.toFormalGroup.zero_constantCoeff)).trans (map_zero _)
  rw [R.coord_add P T a b c v 0 hc (by rw [ha, zero_add, pow_one])
    (by rw [hb, zero_add, pow_one])]
  simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, Finsupp.single_zero, add_zero, e₀]

/-- Test, to second order: where `x(a)² = x(b)² = 0`, `x(a + b) = x(a) + x(b) + F₁₁ x(a) x(b)`
(`F = X + Y + F₁₁XY + ⋯`). Catches the law read as `F(X, X)` (both variables indexed `0`), which
gives `x(a) + x(b) + F₂₀ x(a) x(b)`, and a law read as the additive one.
Catalogue: ht-con-the-morphism-mfgl-to-mfg-sending-a-formal-group-law-to-its-a. -/
theorem coord_add_of_sq_eq_zero (P : CoGrothendieck _root_.FormalGroup.moduliPrestack.{u})
    (T : (Over P.base.obj)ᵒᵖ) (a b c : (⨆ n, (R.formalGroup P).nbhd n).toFunctor.obj T)
    (v : T.unop ⟶ Over.mk (𝟙 _)) (hc : c.1 = a.1 + b.1)
    (ha : (R.coord P).app T (a, v) ^ (1 + 1) = 0) (hb : (R.coord P).app T (b, v) ^ (1 + 1) = 0) :
    (R.coord P).app T (c, v) = (R.coord P).app T (a, v) + (R.coord P).app T (b, v) +
      v.left.appTop (MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
        P.fiber.toFormalGroup.toPowerSeries) * (R.coord P).app T (a, v) *
          (R.coord P).app T (b, v) := by
  have e₀ : v.left.appTop (MvPowerSeries.coeff 0 P.fiber.toFormalGroup.toPowerSeries) = 0 :=
    (congrArg (fun z => v.left.appTop z) ((MvPowerSeries.coeff_zero_eq_constantCoeff_apply _).trans
      P.fiber.toFormalGroup.zero_constantCoeff)).trans (map_zero _)
  have eX : v.left.appTop (MvPowerSeries.coeff (Finsupp.single 0 1)
      P.fiber.toFormalGroup.toPowerSeries) = 1 :=
    (congrArg (fun z => v.left.appTop z) P.fiber.toFormalGroup.lin_coeff_X).trans (map_one _)
  have eY : v.left.appTop (MvPowerSeries.coeff (Finsupp.single 1 1)
      P.fiber.toFormalGroup.toPowerSeries) = 1 :=
    (congrArg (fun z => v.left.appTop z) P.fiber.toFormalGroup.lin_coeff_Y).trans (map_one _)
  rw [R.coord_add P T a b c v 1 hc ha hb]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    mul_one, one_mul, Finsupp.single_zero, add_zero, e₀, eX, eY]
  ring

end OfFGL

end FormalGroupModuli

/-- The forgetful functor `M_coord → M_fg` is fully faithful: morphisms of coordinatized formal
groups are those of `M_fg`, the coordinates not being required to correspond (Def. 2.17). Catches
a category with fewer morphisms (coordinate-preserving ones only) or a different morphism type.
Catalogue: ht-def-moduli-stack-of-coordinatized-formal-groups. -/
theorem CoordinatizedFormalGroupModuli.nonempty_fullyFaithful_forget :
    Nonempty (inducedFunctor _ :
      CoordinatizedFormalGroupModuli.{u} ⥤ FormalGroupModuli.{u}).FullyFaithful :=
  ⟨fullyFaithfulInducedFunctor _⟩

/-- The coordinate of an object of `M_coord` vanishes on the zero section: it is a coordinate, not
an arbitrary function on `Ĝ`. Catches objects carrying any function (dropped `isCoordinate`).
Catalogue: ht-def-moduli-stack-of-coordinatized-formal-groups. -/
theorem CoordinatizedFormalGroupOverScheme.coord_map_zero
    (X : CoordinatizedFormalGroupOverScheme.{u})
    (T : (Over X.base)ᵒᵖ) (p : (⨆ n, X.formalGroup.nbhd n).toFunctor.obj T)
    (v : T.unop ⟶ Over.mk (𝟙 X.base)) (hp : p.1 = (0 : X.formalGroup.sheaf.obj.obj T)) :
    X.coord.app T (p, v) = 0 :=
  X.isCoordinate.map_zero T p v hp

/-- Changing the coordinate of `(G/S, x)` gives an isomorphic object of `M_coord` (Def. 2.17: the
morphisms ignore the coordinates). Catches coordinate-preserving morphisms only.
Catalogue: ht-def-moduli-stack-of-coordinatized-formal-groups. -/
theorem CoordinatizedFormalGroupModuli.nonempty_iso_change_coord
    (X : CoordinatizedFormalGroupOverScheme.{u})
    (x' : X.formalGroup.FunctionOver (Over.mk (𝟙 X.base))) (hx' : X.formalGroup.IsCoordinate x') :
    Nonempty (@Iso CoordinatizedFormalGroupModuli.{u} _ X
      ({ X with coord := x', isCoordinate := hx' } : CoordinatizedFormalGroupOverScheme.{u})) :=
  ⟨InducedCategory.isoMk (Iso.refl _)⟩

/-- The witness `(Ĝ_a / Spec ℚ, x)` is an object of `M_coord` (Goerss Def. 2.17).
Catalogue: ht-def-moduli-stack-of-coordinatized-formal-groups. -/
theorem CoordinatizedFormalGroupOverScheme.nonempty_ga :
    Nonempty CoordinatizedFormalGroupOverScheme.{0} :=
  ⟨gaCoordinatized⟩

open HT.Witnesses.AlgebraicGeometry.FormalGroup.Coordinate in
/-- Degenerate case excluded: an object of `M_coord` with base `Spec ℚ` and formal group `Ĝ_a` has a
non-zero coordinate, so `(Spec ℚ, Ĝ_a, 0)` is not an object: `x = 0` generates nothing, while `ω`
contains `ε` on `Ĝ_a ×_S Spec ℚ[ε]`. Catches objects carrying any function on `Ĝ` (dropped
`isCoordinate`) and a generation condition that holds vacuously.
Catalogue: ht-def-moduli-stack-of-coordinatized-formal-groups. -/
theorem CoordinatizedFormalGroupOverScheme.exists_coord_app_ne_zero_of_ga
    (X : CoordinatizedFormalGroupOverScheme.{0})
    (hX : (⟨X.base, X.formalGroup⟩ : Σ S : Scheme.{0}, S.FormalGroup) =
      ⟨gaCoordinatized.base, gaCoordinatized.formalGroup⟩) :
    ∃ T q, X.coord.app T q ≠ 0 := by
  obtain ⟨S, G, x, hx⟩ := X
  cases hX
  by_contra h0
  simp only [ne_eq, not_exists, not_not] at h0
  have hA : IsAffine (Over.mk (𝟙 (Spec (.of ℚ)))).left := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨a, ha⟩ := hx.generates (Over.mk (𝟙 (Spec (.of ℚ)))) hA (𝟙 _)
    (FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ Subfunctor.homOfLe (le_iSup _ 1))
      FunctorToTypes.prod.snd ≫ gaCoord ℚ (Over.mk (𝟙 (Spec (.of ℚ)))))
    (fun T p v hp => (isCoordinate_gaCoord _).map_zero T _ v hp)
  have h2 : @dualEps ℚ _ (Over.mk (𝟙 (Spec (.of ℚ)))) hA = 0 :=
    (ha (op (@dualOver ℚ _ _ hA)) (@dualPt ℚ _ _ hA) (@dualPr ℚ _ _ hA)).trans
      (mul_eq_zero_of_right _ (h0 _ _))
  have h3 : (DualNumber.eps : DualNumber Γ(Spec (.of ℚ), ⊤)) = 0 := by
    have h := congrArg (Scheme.ΓSpecIso (dualRing (Over.mk (𝟙 (Spec (.of ℚ)))))).hom h2
    rwa [dualEps, Iso.inv_hom_id_apply, map_zero] at h
  have h4 := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom (congrArg TrivSqZeroExt.snd h3)
  rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero, map_one, map_zero] at h4
  exact one_ne_zero h4

namespace Scheme.FormalGroup

variable {S : Scheme.{u}}

/-- `Iso_S(G₁, G₂)(U)` is the set of isomorphisms between the restrictions of `G₁`, `G₂` to schemes
over `U`: both composites of a pair are identities. Catches one-sided inverses (split monos) and a
presheaf of arbitrary maps.
Catalogue: ht-def-isomorphism-presheaf-of-formal-groups. -/
theorem nonempty_isoPresheaf_obj_equiv (G₁ G₂ : S.FormalGroup)
    (U : (ObjectProperty.FullSubcategory fun U : Over S => IsAffine U.left)ᵒᵖ) :
    Nonempty ((G₁.isoPresheaf G₂).obj U ≃
      ((Over.forget U.unop.obj).op ⋙ G₁.sheaf.obj ≅ (Over.forget U.unop.obj).op ⋙ G₂.sheaf.obj)) :=
  ⟨{ toFun := fun p => have h : _ ∧ _ := p.2; ⟨p.1.1, p.1.2, h.1, h.2⟩
     invFun := fun e => ⟨(e.hom, e.inv), show _ ∧ _ from ⟨e.hom_inv_id, e.inv_hom_id⟩⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- Degenerate case `G₁ = G₂`: `Iso_S(G, G)` has the identity at every affine `U → S`. Catches an
empty presheaf (e.g. non-identity automorphisms only).
Catalogue: ht-def-isomorphism-presheaf-of-formal-groups. -/
theorem nonempty_isoPresheaf_self (G : S.FormalGroup)
    (U : (ObjectProperty.FullSubcategory fun U : Over S => IsAffine U.left)ᵒᵖ) :
    Nonempty ((G.isoPresheaf G).obj U) :=
  ⟨⟨(𝟙 _, 𝟙 _), show _ ∧ _ from ⟨Category.id_comp _, Category.id_comp _⟩⟩⟩

/-- `Iso_S(G₁, G₂) ≃ Iso_S(G₂, G₁)` on each `U`, by `φ ↦ φ⁻¹`. Catches a one-sided condition
(`α ≫ β = 𝟙` only), which is not symmetric.
Catalogue: ht-def-isomorphism-presheaf-of-formal-groups. -/
theorem nonempty_isoPresheaf_obj_equiv_symm (G₁ G₂ : S.FormalGroup)
    (U : (ObjectProperty.FullSubcategory fun U : Over S => IsAffine U.left)ᵒᵖ) :
    Nonempty ((G₁.isoPresheaf G₂).obj U ≃ (G₂.isoPresheaf G₁).obj U) :=
  ⟨{ toFun := fun p => have h : _ ∧ _ := p.2; ⟨(p.1.2, p.1.1), show _ ∧ _ from ⟨h.2, h.1⟩⟩
     invFun := fun p => have h : _ ∧ _ := p.2; ⟨(p.1.2, p.1.1), show _ ∧ _ from ⟨h.2, h.1⟩⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

end Scheme.FormalGroup

end AlgebraicGeometry

