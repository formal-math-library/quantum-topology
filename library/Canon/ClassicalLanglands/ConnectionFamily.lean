import Canon.ClassicalLanglands.BunStack
import Canon.ClassicalLanglands.TorsorConnection
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Families of torsors with connection

For schemes `X` and `S` over a base, with `X` separated, a connection along `X` on a torsor on
`X × S` identifies the fibres at points with the same `S`-coordinate and infinitesimally close
`X`-coordinates.  For `S = Spec R` these are the `R`-points of the classical stack of local
systems of a curve.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst P`: connections along the first factor;
* `ClassicalLanglands.LocalSystemPoint X G`: the category of torsors with connection on the `X_R`,
  for a smooth curve `X`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  AlgebraicGeometry.Scheme.diagonalNeighbourhood

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G]

section Pullback

variable {Y Y' N N' : Over B} {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'}

/-- A map of torsors over `f` maps their inverse images along maps `p' : N' ⟶ Y'` and `p : N ⟶ Y`
over every `g : N' ⟶ N` with `p' ≫ f = g ≫ p`. -/
def MapOver.pulledBack {f : Y' ⟶ Y} (m : MapOver f Q P) (p' : N' ⟶ Y') (p : N ⟶ Y) (g : N' ⟶ N)
    (w : g ≫ p = p' ≫ f) : MapOver g (Q.pullback p') (P.pullback p) :=
  (MapOver.ofPullback P p).lift ((MapOver.ofPullback Q p').compOver m w.symm) g rfl

@[reassoc (attr := simp)]
lemma MapOver.pulledBack_fst {f : Y' ⟶ Y} (m : MapOver f Q P) (p' : N' ⟶ Y') (p : N ⟶ Y)
    (g : N' ⟶ N) (w : g ≫ p = p' ≫ f) :
    (m.pulledBack p' p g w).hom ≫ P.pullbackFst p = Q.pullbackFst p' ≫ m.hom :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
lemma MapOver.pulledBack_proj {f : Y' ⟶ Y} (m : MapOver f Q P) (p' : N' ⟶ Y') (p : N ⟶ Y)
    (g : N' ⟶ N) (w : g ≫ p = p' ≫ f) :
    (m.pulledBack p' p g w).hom ≫ (P.pullback p).proj = (Q.pullback p').proj ≫ g :=
  IsPullback.lift_snd _ _ _ _

lemma MapOver.pulledBack_hom_congr {f f' : Y' ⟶ Y} {m : MapOver f Q P} {m' : MapOver f' Q P}
    (hm : m.hom = m'.hom) {p' : N' ⟶ Y'} {p : N ⟶ Y} {g g' : N' ⟶ N} (hg : g = g')
    (w : g ≫ p = p' ≫ f) (w' : g' ≫ p = p' ≫ f') :
    (m.pulledBack p' p g w).hom = (m'.pulledBack p' p g' w').hom := by
  refine (P.isPullback_pullbackFst p).hom_ext ?_ ?_
  · rw [MapOver.pulledBack_fst, MapOver.pulledBack_fst, hm]
  · rw [MapOver.pulledBack_proj, MapOver.pulledBack_proj, hg]

lemma MapOver.pulledBack_idMap (P : SchemeTorsor G Y) {f : Y ⟶ Y} (hf : f = 𝟙 Y) (p : N ⟶ Y)
    {g : N ⟶ N} (hg : g = 𝟙 N) (w : g ≫ p = p ≫ f) :
    ((MapOver.idMap P hf).pulledBack p p g w).hom = 𝟙 _ := by
  refine (P.isPullback_pullbackFst p).hom_ext ?_ ?_
  · rw [MapOver.pulledBack_fst, MapOver.idMap_hom, Category.comp_id, Category.id_comp]
  · rw [MapOver.pulledBack_proj, hg, Category.comp_id, Category.id_comp]

lemma MapOver.pulledBack_compOver {Y'' N'' : Over B} {R : SchemeTorsor G Y''} {f' : Y'' ⟶ Y'}
    {f : Y' ⟶ Y} {f'' : Y'' ⟶ Y} (m' : MapOver f' R Q) (m : MapOver f Q P) (e : f' ≫ f = f'')
    (p'' : N'' ⟶ Y'') (p' : N' ⟶ Y') (p : N ⟶ Y) (g' : N'' ⟶ N') (g : N' ⟶ N) {g'' : N'' ⟶ N}
    (hg : g'' = g' ≫ g) (w' : g' ≫ p' = p'' ≫ f') (w : g ≫ p = p' ≫ f)
    (w'' : g'' ≫ p = p'' ≫ f'') :
    ((m'.compOver m e).pulledBack p'' p g'' w'').hom =
      (m'.pulledBack p'' p' g' w').hom ≫ (m.pulledBack p' p g w).hom := by
  refine (P.isPullback_pullbackFst p).hom_ext ?_ ?_
  · rw [MapOver.pulledBack_fst, Category.assoc, MapOver.pulledBack_fst,
      MapOver.pulledBack_fst_assoc]
    rfl
  · rw [MapOver.pulledBack_proj, Category.assoc, MapOver.pulledBack_proj,
      MapOver.pulledBack_proj_assoc, hg]

/-- An isomorphism of two inverse images of `P` is the identity on a common section `d`. -/
def IsIdOnSection (P : SchemeTorsor G Y) (d : Y ⟶ N) (p₂ p₁ : N ⟶ Y) (h₂ : d ≫ p₂ = 𝟙 Y)
    (h₁ : d ≫ p₁ = 𝟙 Y) (e : P.pullback p₂ ≅ P.pullback p₁) : Prop :=
  P.sectionLift d p₂ h₂ ≫ e.hom.hom = P.sectionLift d p₁ h₁

/-- A map of torsors commutes with identifications of their inverse images. -/
def MapOver.Commutes {f : Y' ⟶ Y} (m : MapOver f Q P) {p₂' p₁' : N' ⟶ Y'} {p₂ p₁ : N ⟶ Y}
    (g : N' ⟶ N) (w₂ : g ≫ p₂ = p₂' ≫ f) (w₁ : g ≫ p₁ = p₁' ≫ f)
    (e' : Q.pullback p₂' ≅ Q.pullback p₁') (e : P.pullback p₂ ≅ P.pullback p₁) : Prop :=
  e'.hom.hom ≫ (m.pulledBack p₁' p₁ g w₁).hom = (m.pulledBack p₂' p₂ g w₂).hom ≫ e.hom.hom

lemma MapOver.commutes_idMap (P : SchemeTorsor G Y) {f : Y ⟶ Y} (hf : f = 𝟙 Y) {p₂ p₁ : N ⟶ Y}
    {g : N ⟶ N} (hg : g = 𝟙 N) (w₂ : g ≫ p₂ = p₂ ≫ f) (w₁ : g ≫ p₁ = p₁ ≫ f)
    (e : P.pullback p₂ ≅ P.pullback p₁) :
    (MapOver.idMap P hf).Commutes g w₂ w₁ e e := by
  rw [MapOver.Commutes, MapOver.pulledBack_idMap P hf _ hg, MapOver.pulledBack_idMap P hf _ hg,
    Category.comp_id, Category.id_comp]

lemma MapOver.Commutes.compOver {Y'' N'' : Over B} {R : SchemeTorsor G Y''} {f' : Y'' ⟶ Y'}
    {f : Y' ⟶ Y} {f'' : Y'' ⟶ Y} {m' : MapOver f' R Q} {m : MapOver f Q P}
    {p₂'' p₁'' : N'' ⟶ Y''} {p₂' p₁' : N' ⟶ Y'} {p₂ p₁ : N ⟶ Y} {g' : N'' ⟶ N'} {g : N' ⟶ N}
    {w₂' : g' ≫ p₂' = p₂'' ≫ f'} {w₁' : g' ≫ p₁' = p₁'' ≫ f'} {w₂ : g ≫ p₂ = p₂' ≫ f}
    {w₁ : g ≫ p₁ = p₁' ≫ f} {e'' : R.pullback p₂'' ≅ R.pullback p₁''}
    {e' : Q.pullback p₂' ≅ Q.pullback p₁'} {e : P.pullback p₂ ≅ P.pullback p₁}
    (h' : m'.Commutes g' w₂' w₁' e'' e') (h : m.Commutes g w₂ w₁ e' e) (he : f' ≫ f = f'')
    {g'' : N'' ⟶ N} (hg : g'' = g' ≫ g) (w₂'' : g'' ≫ p₂ = p₂'' ≫ f'')
    (w₁'' : g'' ≫ p₁ = p₁'' ≫ f'') :
    (m'.compOver m he).Commutes g'' w₂'' w₁'' e'' e := by
  rw [MapOver.Commutes, MapOver.pulledBack_compOver m' m he p₁'' p₁' p₁ g' g hg w₁' w₁,
    MapOver.pulledBack_compOver m' m he p₂'' p₂' p₂ g' g hg w₂' w₂, reassoc_of% h']
  rw [show (m'.pulledBack p₂'' p₂' g' w₂').hom ≫ e'.hom.hom ≫ (m.pulledBack p₁' p₁ g w₁).hom =
    (m'.pulledBack p₂'' p₂' g' w₂').hom ≫ (m.pulledBack p₂' p₂ g w₂).hom ≫ e.hom.hom from
      congrArg _ h, Category.assoc]

end Pullback

variable {X S : Over B} [IsSeparated X.hom]

/-- The diagonal over `S`, followed by the first projection, is the identity. -/
lemma firstDiag_whisker_fst : firstDiag X ▷ S ≫ firstFst X ▷ S = 𝟙 (X ⊗ S) := by
  rw [← comp_whiskerRight, firstDiag_firstFst, id_whiskerRight]

/-- The diagonal over `S`, followed by the second projection, is the identity. -/
lemma firstDiag_whisker_snd : firstDiag X ▷ S ≫ firstSnd X ▷ S = 𝟙 (X ⊗ S) := by
  rw [← comp_whiskerRight, firstDiag_firstSnd, id_whiskerRight]

/-- A *connection along `X`* on a torsor `P` on `X × S`: an isomorphism from its inverse image
along the second projection of `D × S` to that along the first, `D` the first neighbourhood of
the diagonal of `X`, which is the identity over the diagonal.

See more: standard textbooks
Convention: for S a point this is a connection; flatness is not part of the notion and is automatic for a smooth curve X, whose relative two-forms vanish. -/
@[ext]
structure ConnectionAlongFst (P : SchemeTorsor G (X ⊗ S)) where
  /-- The identification of the fibres at infinitesimally close points. -/
  iso : P.pullback (firstSnd X ▷ S) ≅ P.pullback (firstFst X ▷ S)
  /-- It is the identity on the diagonal. -/
  iso_diag : P.IsIdOnSection (firstDiag X ▷ S) (firstSnd X ▷ S) (firstFst X ▷ S)
    firstDiag_whisker_snd firstDiag_whisker_fst iso

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands

variable {k : CommRingCat.{u}} (X G : Over (Spec k)) [GrpObj G] [IsSeparated X.hom]

/-- An `R`-point of the classical stack of `G`-local systems on a smooth curve `X`: a torsor on
`X_R` with a connection along `X`.  In the source `G` is affine and algebraic, and the ground field
is algebraically closed of characteristic zero; here `G` is any group scheme over any commutative
ring, and `X` is separated.

See more: arinkin-gaitsgory-singular-support p.92
Convention: local systems are read as torsors with connection, which are flat on a smooth curve; other X, where a connection need not be flat, are left out. Over a field of characteristic zero these are the torsors on the product of Spec R with the de Rham space of X. -/
structure LocalSystemPoint [SmoothOfRelativeDimension 1 X.hom] : Type (u + 1) where
  /-- The bundle on `X_R`, with its algebra `R`. -/
  toBunPoint : BunPoint X G
  /-- The connection along `X`. -/
  connection : toBunPoint.torsor.ConnectionAlongFst

namespace LocalSystemPoint

variable {X G}

theorem whiskerLeft_algSpec_id (Y : Over (Spec k)) (A : BunPoint X G) :
    Y ◁ (algSpec k).map (BunPoint.Hom.map (𝟙 A)).op = 𝟙 _ := by
  change Y ◁ (algSpec k).map (𝟙 (op A.algebra)) = _
  simp

theorem whiskerLeft_algSpec_comp (Y : Over (Spec k)) {A C E : BunPoint X G} (m : A ⟶ C)
    (n : C ⟶ E) :
    Y ◁ (algSpec k).map (BunPoint.Hom.map (m ≫ n)).op =
      Y ◁ (algSpec k).map n.map.op ≫ Y ◁ (algSpec k).map m.map.op := by
  change Y ◁ (algSpec k).map (n.map.op ≫ m.map.op) = _
  simp

variable [SmoothOfRelativeDimension 1 X.hom]

/-- A morphism: a morphism of the bundles that carries the one connection to the other. -/
@[ext]
structure Hom (A C : LocalSystemPoint X G) where
  /-- The morphism of bundles. -/
  toBunHom : A.toBunPoint ⟶ C.toBunPoint
  /-- It commutes with the connections. -/
  comm : toBunHom.torsor.Commutes (firstOver X ◁ (algSpec k).map toBunHom.map.op)
    (whisker_exchange (firstSnd X) _) (whisker_exchange (firstFst X) _)
    C.connection.iso A.connection.iso

instance category : Category.{u} (LocalSystemPoint X G) where
  Hom := Hom
  id A := ⟨𝟙 _, SchemeTorsor.MapOver.commutes_idMap _ (whiskerLeft_algSpec_id X _)
    (whiskerLeft_algSpec_id _ _) _ _ _⟩
  comp m n := ⟨m.toBunHom ≫ n.toBunHom, n.comm.compOver m.comm
    (whiskerLeft_algSpec_comp X _ _).symm (whiskerLeft_algSpec_comp _ _ _) _ _⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

variable (X G) in
/-- The algebra under a point: the projection of the points of the stack of local systems to
algebras.

See more: arinkin-gaitsgory-singular-support p.92 -/
def toAlgebra : LocalSystemPoint X G ⥤ CommAlgCat.{u} k where
  obj A := A.toBunPoint.algebra
  map m := m.toBunHom.map

end LocalSystemPoint

end ClassicalLanglands
