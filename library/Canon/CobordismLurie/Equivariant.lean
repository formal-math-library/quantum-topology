import Canon.CobordismLurie.MappingSpaceAction
import Canon.HigherCat.Equivariant
import Canon.HigherCat.EquivariantHomotopy
import Canon.Lemmas.CobordismLow.Equivariant.Target
import Canon.Lemmas.HigherCat.EquivariantHomotopy

/-!
# Free actions, composition of equivariant maps and the mapping space with its action

Let a simplicial group `G` act on simplicial sets `P` and `Y`. It then acts on the mapping space
`Map(P, Y)` by conjugation, and an equivariant map out of `Q × P` is the same thing as an
equivariant map from `Q` to `Map(P, Y)`. With `Q` the universal space `EG`, the projection
`EG × P → P` gives a map from the equivariant maps `Map_G(P, Y)` to the homotopy fixed points of
`Map(P, Y)`.

## Main definitions

* `CobordismLurie.IsLevelwiseFree G P`: the action is free at every level.
* `CobordismLurie.equivariantPostcompose`, `CobordismLurie.equivariantPrecompose`: the maps of
  equivariant mapping spaces given by an equivariant map of targets or of sources.
* `CobordismLurie.equivariantCurryIso G Q P Y`: `Map_G(Q × P, Y) ≅ Map_G(Q, Map(P, Y))`.
* `CobordismLurie.toHomotopyFixedPointsMappingSpace G P Y`: the map
  `Map_G(P, Y) → Map(P, Y)^{hG}` given by the projection `EG × P → P`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismLurie

/-- An action of a simplicial monoid `G` on a simplicial set `P` is levelwise free when, for
every dimension and every simplex `p` of `P` of that dimension, different simplices of `G` of
that dimension move `p` to different simplices. For a simplicial group this says that in every
dimension only the unit fixes a simplex.

See more: standard textbooks
Convention: stated for a simplicial monoid by injectivity of `g ↦ g • p`; for a simplicial group this is triviality of all stabilisers. -/
def IsLevelwiseFree (G P : SSet.{u}) [MonObj G] [ModObj G P] : Prop :=
  ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c), Function.Injective fun g : G.obj c => smulApp G P g p

section Compose

variable {G : SSet.{u}} [GrpObj G]

variable (P : SSet.{u}) [ModObj G P] in
/-- The map `Map_G(P, Y) → Map_G(P, Y')` induced by an equivariant map `f : Y → Y'`: an
equivariant map, or a simplex of equivariant maps, is followed by `f`.

See more: standard textbooks -/
def equivariantPostcompose {Y Y' : SSet.{u}} [ModObj G Y] [ModObj G Y'] (f : Y ⟶ Y')
    [IsModHom G f] : (equivariantHom G P Y).toSSet ⟶ (equivariantHom G P Y').toSSet :=
  CobordismLow.equivariantPostcomp P f

variable {P' P : SSet.{u}} [ModObj G P'] [ModObj G P] in
/-- The map `Map_G(P, Y) → Map_G(P', Y)` induced by an equivariant map `v : P' → P`: an
equivariant map, or a simplex of equivariant maps, is preceded by `v`.

See more: standard textbooks -/
def equivariantPrecompose (v : P' ⟶ P) [IsModHom G v] (Y : SSet.{u}) [ModObj G Y] :
    (equivariantHom G P Y).toSSet ⟶ (equivariantHom G P' Y).toSSet :=
  equivariantHom.precomp (CobordismLow.equivariantVertex v)

end Compose

variable (G : SSet.{u}) [GrpObj G] (Q P Y : SSet.{u}) [ModObj G Q] [ModObj G P] [ModObj G Y]

/-- The exponential law for equivariant maps: an isomorphism between the simplicial set of
equivariant maps from the product `Q × P`, with the diagonal action, to `Y` and the simplicial
set of equivariant maps from `Q` to the mapping space `Map(P, Y)`, with the conjugation action.
A map `φ` goes to `q ↦ (p ↦ φ (q, p))`.

See more: standard textbooks -/
def equivariantCurryIso :
    letI := tensorModObj G Q P
    letI := mappingSpaceModObj G P Y
    (equivariantHom G (Q ⊗ P) Y).toSSet ≅
      (equivariantHom G Q ((ihom P).obj Y)).toSSet :=
  letI := tensorModObj G Q P
  letI := mappingSpaceModObj G P Y
  { hom :=
      { app := fun n => ↾fun a =>
          ⟨{ app := fun c b => ↾fun q =>
              { app := fun d b' => ↾fun p => a.1.app d (b ≫ b') (Q.map b' q, p)
                naturality := fun {d e} θ b' => by
                  ext p
                  refine Eq.trans ?_
                    (congrArg (fun φ => φ (Q.map b' q, p)) (a.1.naturality θ (b ≫ b')))
                  change a.1.app e (b ≫ b' ≫ θ) (Q.map (b' ≫ θ) q, P.map θ p) =
                    a.1.app e ((b ≫ b') ≫ θ) (Q.map θ (Q.map b' q), P.map θ p)
                  rw [Category.assoc, Functor.map_comp_apply] }
             naturality := fun {c d} θ b => by
              ext q
              refine Functor.HomObj.ext (funext fun e => funext fun b' => ?_)
              ext p
              change a.1.app e ((b ≫ θ) ≫ b') (Q.map b' (Q.map θ q), p) =
                a.1.app e (b ≫ θ ≫ b') (Q.map (θ ≫ b') q, p)
              rw [Category.assoc, Functor.map_comp_apply] },
            fun c b g q => by
              refine Functor.HomObj.ext (funext fun d => funext fun b' => ?_)
              ext p
              have h : a.1.app d (b ≫ b') (smulApp G Q (G.map b' g) (Q.map b' q),
                    smulApp G P (G.map b' g) (smulApp G P (invApp G (G.map b' g)) p)) =
                  smulApp G Y (G.map b' g) (a.1.app d (b ≫ b')
                    (Q.map b' q, smulApp G P (invApp G (G.map b' g)) p)) :=
                a.2 d (b ≫ b') (G.map b' g)
                  (Q.map b' q, smulApp G P (invApp G (G.map b' g)) p)
              rw [← mulApp_smulApp, mulApp_invApp, oneApp_smulApp] at h
              change a.1.app d (b ≫ b') (Q.map b' (smulApp G Q g q), p) = _
              rw [map_smulApp]
              exact h⟩
        naturality := fun n m θ => by
          ext a
          refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
          ext q
          refine Functor.HomObj.ext (funext fun d => funext fun b' => ?_)
          ext p
          exact congrArg (fun β => a.1.app d β (Q.map b' q, p)) (Category.assoc θ b b').symm }
    inv :=
      { app := fun n => ↾fun h =>
          ⟨{ app := fun c b => ↾fun x => (h.1.app c b x.1).app c (𝟙 c) x.2
             naturality := fun {c d} θ b => by
              ext x
              have h₁ : h.1.app d (b ≫ θ) (Q.map θ x.1) =
                  ((ihom P).obj Y).map θ (h.1.app c b x.1) :=
                congrArg (fun φ => φ x.1) (h.1.naturality θ b)
              change (h.1.app d (b ≫ θ) (Q.map θ x.1)).app d (𝟙 d) (P.map θ x.2) =
                Y.map θ ((h.1.app c b x.1).app c (𝟙 c) x.2)
              rw [h₁]
              refine Eq.trans ?_
                (congrArg (fun φ => φ x.2) ((h.1.app c b x.1).naturality θ (𝟙 c)))
              exact congrArg (fun β => (h.1.app c b x.1).app d β (P.map θ x.2))
                ((Category.comp_id θ).trans (Category.id_comp θ).symm) },
            fun c b g x => by
              change (h.1.app c b (smulApp G Q g x.1)).app c (𝟙 c) (smulApp G P g x.2) = _
              rw [h.2 c b g x.1]
              change smulApp G Y (G.map (𝟙 c) g) ((h.1.app c b x.1).app c (𝟙 c)
                (smulApp G P (invApp G (G.map (𝟙 c) g)) (smulApp G P g x.2))) = _
              rw [Functor.map_id_apply, ← mulApp_smulApp, invApp_mulApp, oneApp_smulApp]
              rfl⟩
        naturality := fun n m θ => by
          ext h
          refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
          ext x
          rfl }
    hom_inv_id := by
      ext n a
      refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext x
      change a.1.app c (b ≫ 𝟙 c) (Q.map (𝟙 c) x.1, x.2) = a.1.app c b x
      rw [Category.comp_id, Functor.map_id_apply]
      exact congrArg (fun y : (Q ⊗ P).obj c => a.1.app c b y) (Prod.mk.eta (p := (x : Q.obj c × P.obj c)))
    inv_hom_id := by
      ext n h
      refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext q
      refine Functor.HomObj.ext (funext fun d => funext fun b' => ?_)
      ext p
      change (h.1.app d (b ≫ b') (Q.map b' q)).app d (𝟙 d) p = (h.1.app c b q).app d b' p
      have h₁ : h.1.app d (b ≫ b') (Q.map b' q) = ((ihom P).obj Y).map b' (h.1.app c b q) :=
        congrArg (fun φ => φ q) (h.1.naturality b' b)
      refine (congrArg (fun z : ((ihom P).obj Y).obj d => z.app d (𝟙 d) p) h₁).trans ?_
      exact congrArg (fun β => (h.1.app c b q).app d β p) (Category.comp_id b') }

/-- The map `Map_G(P, Y) → Map(P, Y)^{hG}` given by the projection `EG × P → P`: restriction of
equivariant maps along the projection, followed by the exponential law
`Map_G(EG × P, Y) ≅ Map_G(EG, Map(P, Y))`, the right-hand side being by definition the homotopy
fixed points of the mapping space with the conjugation action.

See more: standard textbooks
Convention: `EG` is the library's universal space and `Map(P, Y)` the internal hom with the conjugation action. -/
def toHomotopyFixedPointsMappingSpace :
    letI := mappingSpaceModObj G P Y
    (equivariantHom G P Y).toSSet ⟶ homotopyFixedPoints G ((ihom P).obj Y) :=
  letI := tensorModObj G (homotopyFixedPoints.universalSpace G) P
  letI := mappingSpaceModObj G P Y
  haveI := isModHom_snd_tensorModObj (G := G) (homotopyFixedPoints.universalSpace G) P
  equivariantPrecompose (snd (homotopyFixedPoints.universalSpace G) P) Y ≫
    (equivariantCurryIso G (homotopyFixedPoints.universalSpace G) P Y).hom

end CobordismLurie
