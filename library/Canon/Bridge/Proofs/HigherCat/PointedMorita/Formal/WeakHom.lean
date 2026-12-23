import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.StrictPaths

/-!
# Maps of calculi of squares

A map of data of squares sends chains and arrows to chains and arrows, strictly compatibly with
restrictions, composites and the tensor product.  A map of weak calculi also keeps paths, and then
it acts strictly on families, natural families and their paths.  Restrictions of the ambient
category give such maps, so that duality data can be pulled back along them.

## Main definitions

* `HigherCat.PointedMorita.SquareData.Hom`: maps of data of squares.
* `HigherCat.PointedMorita.WeakCalculus.Hom`: maps keeping paths.
* `HigherCat.PointedMorita.WeakCalculus.Hom.families`: the induced map of the data of families.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

namespace SquareData

/-- A strict map of categories of vertical arrows with restrictions and tensor products. -/
@[ext]
structure Hom (C D : SquareData.{u}) : Type u where
  /-- The image of a chain. -/
  ob {n : ℕ} : C.Ob n → D.Ob n
  /-- The image of an arrow. -/
  mor {n : ℕ} : C.Mor n → D.Mor n
  src_mor {n : ℕ} (f : C.Mor n) : D.src (mor f) = ob (C.src f)
  tgt_mor {n : ℕ} (f : C.Mor n) : D.tgt (mor f) = ob (C.tgt f)
  mor_one {n : ℕ} (x : C.Ob n) : mor (C.one x) = D.one (ob x)
  mor_comp {n : ℕ} (f g : C.Mor n) (h : C.tgt f = C.src g) :
    mor (C.comp f g h) = D.comp (mor f) (mor g)
      ((tgt_mor f).trans ((congrArg ob h).trans (src_mor g).symm))
  ob_res {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : C.Ob n) : ob (C.res θ x) = D.res θ (ob x)
  mor_resM {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (f : C.Mor n) : mor (C.resM θ f) = D.resM θ (mor f)
  ob_unit (n : ℕ) : ob (C.unit n) = D.unit n
  ob_ten {n : ℕ} (x y : C.Ob n) : ob (C.ten x y) = D.ten (ob x) (ob y)
  mor_tenM {n : ℕ} (f g : C.Mor n) : mor (C.tenM f g) = D.tenM (mor f) (mor g)

namespace Hom

variable {C D D' : SquareData.{u}} (F : C.Hom D) {m n : ℕ}

/-- The composite of two maps. -/
@[simps]
def comp (G : D.Hom D') : C.Hom D' where
  ob x := G.ob (F.ob x)
  mor f := G.mor (F.mor f)
  src_mor f := by rw [G.src_mor, F.src_mor]
  tgt_mor f := by rw [G.tgt_mor, F.tgt_mor]
  mor_one x := by rw [F.mor_one, G.mor_one]
  mor_comp f g h := by simp only [F.mor_comp, G.mor_comp]
  ob_res θ x := by rw [F.ob_res, G.ob_res]
  mor_resM θ f := by rw [F.mor_resM, G.mor_resM]
  ob_unit n := by rw [F.ob_unit, G.ob_unit]
  ob_ten x y := by rw [F.ob_ten, G.ob_ten]
  mor_tenM f g := by rw [F.mor_tenM, G.mor_tenM]

/-- The image of a degenerate chain. -/
theorem ob_deg (x : C.Ob 0) : F.ob (C.deg n x) = D.deg n (F.ob x) :=
  F.ob_res _ x

/-- The image of a degenerate arrow. -/
theorem mor_degM (f : C.Mor 0) : F.mor (C.degM n f) = D.degM n (F.mor f) :=
  F.mor_resM _ f

/-- Invertible arrows have invertible images. -/
theorem isIso_mor {f : C.Mor n} (hf : C.IsIso f) : D.IsIso (F.mor f) := by
  obtain ⟨g, h, h', e, e'⟩ := hf
  refine ⟨F.mor g, by rw [F.tgt_mor, F.src_mor, h], by rw [F.tgt_mor, F.src_mor, h'], ?_, ?_⟩
  · rw [← F.mor_comp f g h, e, F.mor_one, F.src_mor]
  · rw [← F.mor_comp g f h', e', F.mor_one, F.tgt_mor]

/-- Commutative squares have commutative images. -/
theorem commutes_mor {p a b q : C.Mor n} (hc : C.Commutes p a b q) :
    D.Commutes (F.mor p) (F.mor a) (F.mor b) (F.mor q) := by
  obtain ⟨h, k, e⟩ := hc
  exact ⟨by rw [F.tgt_mor, F.src_mor, h], by rw [F.tgt_mor, F.src_mor, k],
    (F.mor_comp p a h).symm.trans ((congrArg F.mor e).trans (F.mor_comp b q k))⟩

end Hom

end SquareData

namespace WeakCalculus

/-- A map of weak calculi: it keeps paths. -/
structure Hom (E E' : WeakCalculus.{u}) : Type u extends E.toSquareData.Hom E'.toSquareData where
  isPath_mor {n : ℕ} {f : E.Mor n} : E.IsPath f → E'.IsPath (mor f)

namespace Hom

variable {E E' E'' : WeakCalculus.{u}} (F : E.Hom E') {m n : ℕ}

/-- The composite of two maps. -/
def comp (G : E'.Hom E'') : E.Hom E'' where
  toHom := F.toHom.comp G.toHom
  isPath_mor hf := G.isPath_mor (F.isPath_mor hf)

/-- The image of a family. -/
@[simps]
def family (x : Family E n) : Family E' n where
  pt θ := F.ob (x.pt θ)
  cmp ψ θ := F.mor (x.cmp ψ θ)
  isPath_cmp ψ θ := F.isPath_mor (x.isPath_cmp ψ θ)
  src_cmp ψ θ := by rw [F.src_mor, x.src_cmp, F.ob_res]
  tgt_cmp ψ θ := by rw [F.tgt_mor, x.tgt_cmp]
  cmp_comp χ ψ θ := by
    rw [E'.comp_congr (F.mor_resM χ (x.cmp ψ θ)).symm rfl, ← x.cmp_comp χ ψ θ, F.mor_comp]

/-- The image of a natural family. -/
@[simps]
def familyHom (f : FamilyHom E n) : FamilyHom E' n where
  dom := F.family f.dom
  cod := F.family f.cod
  app θ := F.mor (f.app θ)
  src_app θ := by rw [F.src_mor, f.src_app, family_pt]
  tgt_app θ := by rw [F.tgt_mor, f.tgt_app, family_pt]
  natural ψ θ := by
    rw [← F.mor_resM]
    exact F.toHom.commutes_mor (f.natural ψ θ)

/-- The map induced on the data of families. -/
@[simps]
def families : E.families.Hom E'.families where
  ob := F.family
  mor := F.familyHom
  src_mor _ := rfl
  tgt_mor _ := rfl
  mor_one x := FamilyHom.ext_id rfl rfl (F.mor_one _)
  mor_comp f g h := FamilyHom.ext_id rfl rfl (F.mor_comp _ _ _)
  ob_res _ _ := rfl
  mor_resM _ _ := rfl
  ob_unit n := by
    refine Family.ext ?_ ?_
    · funext m θ
      change F.ob (E.res θ (E.unit n)) = E'.res θ (E'.unit n)
      rw [F.ob_res, F.ob_unit]
    · funext l m ψ θ
      change F.mor (E.one (E.res (ψ ≫ θ) (E.unit n))) = E'.one (E'.res (ψ ≫ θ) (E'.unit n))
      rw [F.mor_one, F.ob_res, F.ob_unit]
  ob_ten x y := by
    refine Family.ext ?_ ?_
    · funext m θ
      exact F.ob_ten _ _
    · funext l m ψ θ
      exact F.mor_tenM _ _
  mor_tenM f g := by
    refine FamilyHom.ext ?_ ?_ ?_
    · refine Family.ext ?_ ?_
      · funext m θ
        exact F.ob_ten _ _
      · funext l m ψ θ
        exact F.mor_tenM _ _
    · refine Family.ext ?_ ?_
      · funext m θ
        exact F.ob_ten _ _
      · funext l m ψ θ
        exact F.mor_tenM _ _
    · funext m θ
      exact F.mor_tenM _ _

/-- The image of the family of a chain is the family of its image. -/
theorem family_of (x : E.Ob n) : F.family (Family.of x) = Family.of (F.ob x) := by
  refine Family.ext ?_ ?_
  · funext m θ
    exact F.ob_res θ x
  · funext l m ψ θ
    change F.mor (E.one (E.res (ψ ≫ θ) x)) = E'.one (E'.res (ψ ≫ θ) (F.ob x))
    rw [F.mor_one, F.ob_res]

/-- The image of a path of families is a path. -/
theorem isPath_familyHom {f : FamilyHom E n} (hf : f.IsPath) : (F.familyHom f).IsPath :=
  F.isPath_mor hf

/-- Composite maps act on families by composites. -/
theorem families_comp (G : E'.Hom E'') : (F.comp G).families = F.families.comp G.families :=
  rfl

end Hom

end WeakCalculus

end HigherCat.PointedMorita
