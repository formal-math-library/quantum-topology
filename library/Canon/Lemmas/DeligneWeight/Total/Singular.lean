/-
The singular cochains of the open parts of log pairs and hypercoverings.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Deligne
import Canon.Lemmas.DeligneWeight.Comparison.DirectImage
import Canon.Lemmas.DeligneWeight.Comparison.Singular
import Canon.Lemmas.DeligneWeight.Total.MapFunctor
import Canon.Lemmas.DeligneWeight.Total.PairFunctor

/-!
# Singular cochains of the open parts

The singular cochains of the source of a continuous map `j : U → X`, with their canonical
truncations, are a complex with local conditions on `X`: it computes `R j_*` of the constant sheaf.
The maps here are the inclusions of the complements of the divisors of log pairs, and those of the
levels `U_p` of a compactified hypercovering in their compactifications `X_p`.

## Main definitions

* `FurtherNotions.DeligneWeight.singularFunctor G`: the singular cochains with values in `G`, as a
  functor from continuous maps to complexes with local conditions.
* `FurtherNotions.DeligneWeight.singularMap φ`: the change of coefficients along `φ`.
* `FurtherNotions.DeligneWeight.openLevels H`: the inclusions `U_p → X_p`.
* `FurtherNotions.DeligneWeight.MapFunctor.pairFunctor F`: a functor from continuous maps gives one from
  log pairs, by the inclusions of the open parts.
* `FurtherNotions.DeligneWeight.openLevelsIso H p`: the inclusion `U_p → X_p` is that of the log pair.
-/

open AlgebraicTopology CategoryTheory Module Topology

noncomputable section

attribute [local instance] Grassmannian.classicalTopology

namespace FurtherNotions.DeligneWeight

universe v w

open LocalComplex

section

variable (G : Type v) [AddCommGroup G]

/-- The **singular cochains** of the source of a continuous map, with their canonical truncations,
as a complex with local conditions on the target. -/
abbrev singularFunctor : MapFunctor.{v} where
  obj j := ((singular j.left G).pushforward j.hom).truncate
  map f := ((singularPullBack G f.left.hom).pushforward fun y =>
    (congrArg (fun h => h y) f.w).symm).truncate
  map_comp _ _ _ := rfl

variable {G} {G' : Type w} [AddCommGroup G'] (φ : G →+ G')

/-- The change of the coefficients of the singular cochains of a space. -/
def singularCoefficients (U : Type) [TopologicalSpace U] : (singular U G).Hom (singular U G') where
  f := AddMonoidHom.mk' (fun a q σ => φ (a q σ)) fun _ _ =>
    funext fun _ => funext fun _ => map_add φ _ _
  f_d a := by
    funext q σ
    cases q with
    | zero => exact map_zero φ
    | succ q => simp [singularD_succ, singularCoboundary]
  f_mem {V n m a} ha := by
    refine ⟨fun q hq => funext fun σ => ?_, ?_⟩
    · exact (congrArg φ (congrFun (ha.1 q hq) σ)).trans (map_zero φ)
    · have h := ha.2
      split_ifs at h ⊢
      · trivial
      · exact fun q σ hσ => (congrArg φ (h q σ hσ)).trans (map_zero φ)

/-- The **change of coefficients** of singular cochains. -/
abbrev singularMap : (singularFunctor G).Hom (singularFunctor G') where
  app j := Hom.truncate
    { f := (singularCoefficients φ j.left).f
      f_d := (singularCoefficients φ j.left).f_d
      f_mem := (singularCoefficients φ j.left).f_mem }
  app_map _ _ := rfl

end

section

/-- The **open part** of a log pair: the complement of the divisor. -/
abbrev LogPair.openPart (P : LogPair) : Set P.variety.points := P.divisorᶜ

/-- The inclusion of the open part of a log pair. -/
abbrev LogPair.inclusion (P : LogPair) : Arrow TopCat.{0} :=
  Arrow.mk (TopCat.ofHom (X := P.openPart) (Y := P.variety.points)
    ⟨Subtype.val, continuous_subtype_val⟩)

/-- A map of log pairs, as a map of the inclusions. -/
def LogPair.Hom.inclusion {P Q : LogPair} (g : P.Hom Q) : P.inclusion ⟶ Q.inclusion :=
  Arrow.homMk (TopCat.ofHom ⟨Subtype.map g.toFun fun _ => mt fun h => g.preimage_divisor.le h,
    g.continuous.subtype_map _⟩) (TopCat.ofHom ⟨g.toFun, g.continuous⟩) rfl

variable (F : MapFunctor.{v}) {G : MapFunctor.{w}}

/-- A functor from continuous maps gives a **functor from log pairs**, by the inclusions of the open
parts. -/
abbrev MapFunctor.pairFunctor : PairFunctor.{v} where
  obj P := F.obj P.inclusion
  map g := F.map g.inclusion
  map_comp h g a := F.map_comp g.inclusion h.inclusion a

variable {F}

/-- A natural transformation of functors from continuous maps gives one of the functors from log
pairs. -/
def MapFunctor.Hom.pairFunctor (φ : F.Hom G) : F.pairFunctor.Hom G.pairFunctor where
  app P := φ.app P.inclusion
  app_map g a := φ.app_map g.inclusion a

end

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  (H : CompactifiedHypercovering X r)

/-- The **inclusions of the open parts** `U_p` of the levels of a hypercovering in their
compactifications `X_p`. -/
abbrev openLevels : MapLevels (r + 1) where
  obj p := Arrow.mk (TopCat.ofHom (X := H.openPart p) (Y := (H.levels.obj p).points)
    ⟨fun y => y.1.1, by fun_prop⟩)
  face p hp i := Arrow.homMk (TopCat.ofHom (H.openPartFace p hp i))
    (TopCat.ofHom ⟨H.levels.face p hp i, H.levels.continuous_face p hp i⟩) rfl
  face_face p hp i j hij := by
    refine Arrow.hom_ext _ _ ?_ ?_
    · ext y
      exact Subtype.ext (Prod.ext (H.levels.face_face p hp i j hij y.1.1) rfl)
    · ext y
      exact H.levels.face_face p hp i j hij y

/-- The open part of a level of a hypercovering, the points over the variety, is the complement of
the points over infinity. -/
def openPartHomeomorph (p : Fin (r + 1)) : H.openPart p ≃ₜ (level H p).openPart where
  toFun y := ⟨y.1.1, y.2.trans_ne (OnePoint.coe_ne_infty y.1.2)⟩
  invFun x := ⟨(x, (OnePoint.ne_infty_iff_exists.1 x.2).choose),
    (OnePoint.ne_infty_iff_exists.1 x.2).choose_spec.symm⟩
  left_inv y := Subtype.ext (Prod.ext rfl (OnePoint.coe_injective ((OnePoint.ne_infty_iff_exists.1
    (y.2.trans_ne (OnePoint.coe_ne_infty y.1.2))).choose_spec.trans y.2)))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := (continuous_subtype_val.prodMk
    (OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2
      (((H.continuous_toBase p).comp continuous_subtype_val).congr fun x =>
        (OnePoint.ne_infty_iff_exists.1 x.2).choose_spec.symm))).subtype_mk _

/-- The inclusion of the open part of a level of a hypercovering is that of the log pair. -/
def openLevelsIso (p : Fin (r + 1)) : (openLevels H).obj p ≅ (level H p).inclusion :=
  Arrow.isoMk (TopCat.isoOfHomeo (openPartHomeomorph H p)) (Iso.refl _) (by
    ext y
    rfl)

end FurtherNotions.DeligneWeight

end
