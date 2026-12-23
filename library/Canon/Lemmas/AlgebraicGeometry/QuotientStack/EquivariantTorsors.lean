import Canon.Lemmas.CategoryTheory.FiberedCategory.FullSubcategory
import Canon.Lemmas.CategoryTheory.FiberedCategory.TotalSpace
import Canon.Lemmas.CategoryTheory.FourierMukai.Convolution
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Stack
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Torsors with an equivariant map

Let a group scheme `G` act on `X` on the left, and on its torsors on the right. A map `h` from a
torsor to `X` is equivariant if `h (p g) = g⁻¹ h p`. The `G`-torsors on `C × T` with an equivariant
map to `X` form a category fibred in groupoids over the test schemes `T`. If `G` is affine, it is a
stack for the étale topology.

## Main results

* `ClassicalLanglands.Bun.isStackInGroupoids_equivariant`: torsors with an equivariant map to `X`
  form a stack.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open scoped MonObj

variable {B : Scheme.{u}} {C G X : Over B} [GrpObj G] [ModObj G X]

/-- A map from a torsor to a scheme with a left action of the group is equivariant. -/
def AlgebraicGeometry.SchemeTorsor.IsEquivariant {Y : Over B} (P : SchemeTorsor G Y)
    (x : P.tot ⟶ X) : Prop :=
  P.act ≫ x = (snd P.tot G)⁻¹ • (fst P.tot G ≫ x)

/-- Equivariance of the composite of a map of torsors with a map to `X`. -/
theorem AlgebraicGeometry.SchemeTorsor.isEquivariant_comp_iff {Y Y' : Over B} {f : Y' ⟶ Y}
    {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} (m : SchemeTorsor.MapOver f Q P)
    (x : P.tot ⟶ X) : Q.IsEquivariant (m.hom ≫ x) ↔
      lift (fst Q.tot G ≫ m.hom) (snd Q.tot G) ≫ P.act ≫ x =
        lift (fst Q.tot G ≫ m.hom) (snd Q.tot G) ≫ ((snd P.tot G)⁻¹ • (fst P.tot G ≫ x)) := by
  rw [IsEquivariant, reassoc_of% m.act_hom, ModObj.comp_smul, GrpObj.comp_inv, lift_snd,
    lift_fst_assoc, Category.assoc]

namespace ClassicalLanglands.Bun

/-- The total spaces of torsors. -/
def total : Bun C G ⥤ Over B where
  obj a := a.torsor.tot
  map f := f.map.hom

/-- The projection of the total spaces to the test schemes. -/
def totalProj : (total : Bun C G ⥤ Over B) ⟶ toBase where
  app a := a.torsor.proj ≫ snd C a.base
  naturality a b f := by
    change f.map.hom ≫ b.torsor.proj ≫ _ = (_ ≫ _) ≫ f.base
    rw [reassoc_of% f.map.isPullback.w, whiskerLeft_snd, Category.assoc]

/-- The total spaces are compatible with base change. -/
theorem isPullback_total {a b : Bun C G} (f : a ⟶ b) :
    IsPullback (total.map f) (totalProj.app a) (totalProj.app b) (toBase.map f) :=
  f.map.isPullback.paste_vert (FourierMukai.isPullback_snd_whiskerLeft C f.base).flip

omit [GrpObj G] [ModObj G X] in
/-- Schemes are sheaves for the étale topology. -/
theorem isSheaf_etale (X : Over B) :
    Presieve.IsSheaf (Scheme.etaleTopology.over B) (yoneda.obj X) := by
  have : Scheme.etaleTopology.{u}.Subcanonical := .of_le etaleTopology_le_fppfTopology
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

variable (C G X) in
/-- The torsors with an equivariant map to `X`. -/
def equivariant : ObjectProperty (CostructuredArrow (total : Bun C G ⥤ Over B) X) :=
  fun a ↦ a.left.torsor.IsEquivariant a.hom

/-- Equivariance passes to inverse images. -/
theorem equivariant_of_hom ⦃a b : CostructuredArrow (total : Bun C G ⥤ Over B) X⦄ (f : a ⟶ b)
    (hb : equivariant C G X b) : equivariant C G X a :=
  (congrArg a.left.torsor.IsEquivariant (CostructuredArrow.w f)).mp
    ((SchemeTorsor.isEquivariant_comp_iff f.left.map b.hom).2 (congrArg _ hb))

/-- Equivariance of a map from a torsor is local on the test scheme. -/
theorem equivariant_of_cover {J : GrothendieckTopology (Over B)}
    (hX : Presieve.IsSheaf J (yoneda.obj X))
    ⦃b : CostructuredArrow (total : Bun C G ⥤ Over B) X⦄ {R : Sieve b.left.base}
    (hR : R ∈ J b.left.base)
    (h : ∀ ⦃c⦄ (φ : c ⟶ b), R φ.left.base → equivariant C G X c) : equivariant C G X b := by
  let E : Bun C G ⥤ Over B :=
    { obj a := a.torsor.tot ⊗ G
      map f := lift (fst _ G ≫ f.map.hom) (snd _ G)
      map_id a := by simp
      map_comp f g := by
        rw [comp_hom, comp_lift, lift_snd, lift_fst_assoc, Category.assoc] }
  let q : E ⟶ total :=
    { app a := fst a.torsor.tot G
      naturality a b f := lift_fst _ _ }
  refine (Functor.existsUnique_total_glue (p := toBase) (π := q ≫ totalProj) (a := b.left)
    (fun f ↦ (isPullback_map_fst f.map.hom G).paste_vert (isPullback_total f)) hX hR
    (fun c φ _ ↦ E.map φ ≫ b.left.torsor.act ≫ b.hom) fun c c' ψ φ _ ↦ ?_).unique
      (fun c φ h ↦ rfl) fun c φ hφ ↦ ?_
  · rw [E.map_comp, Category.assoc]
  · have h' : equivariant C G X (.mk (total.map φ ≫ b.hom)) := h (CostructuredArrow.homMk φ) hφ
    exact ((SchemeTorsor.isEquivariant_comp_iff φ.map b.hom).1 h').symm

variable (C G X)

/-- The projection of the torsors with an equivariant map to `X` to the test schemes. -/
abbrev equivariantProj : (equivariant C G X).FullSubcategory ⥤ Over B :=
  (equivariant C G X).ι ⋙ CostructuredArrow.proj total X ⋙ toBase

instance : (equivariantProj C G X).IsFiberedInGroupoids :=
  Functor.IsFiberedInGroupoids.of_property equivariant_of_hom

/-- Maps of torsors with an equivariant map to `X` glue. -/
theorem gluesHom_equivariant :
    (equivariantProj C G X).GluesHom (Scheme.etaleTopology.over B) :=
  .of_property equivariant_of_hom (.costructuredArrow isPullback_total (isSheaf_etale X) gluesHom)

/-- Torsors with an equivariant map to `X` glue. -/
theorem gluesObj_equivariant [IsAffineHom G.hom] :
    (equivariantProj C G X).GluesObj (Scheme.etaleTopology.over B) :=
  .of_property equivariant_of_hom (.costructuredArrow isPullback_total (isSheaf_etale X) gluesObj)
    fun _ _ hR ↦ equivariant_of_cover (isSheaf_etale X) hR

/-- **Torsors with an equivariant map to `X` form a stack** for the étale topology. -/
theorem isStackInGroupoids_equivariant [IsAffineHom G.hom] :
    (equivariantProj C G X).IsStackInGroupoids (Scheme.etaleTopology.over B) :=
  Functor.isStackInGroupoids_of_descent (gluesHom_equivariant C G X) (gluesObj_equivariant C G X)

end ClassicalLanglands.Bun
