import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaTriple
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SquareCalculus

/-!
# The data of squares of a family of categories over Segal's category

For a family of categories over `SegalGamma × SimplexCategoryᵒᵖ` with Segal equivalences, the
families of objects over `(⟨1⟩, [n])` are the chains of length `n` and the arrows between their
totals the vertical arrows.  Restrictions and concatenations of families are strict, so this is
data of squares with a strict tensor product.

## Main definitions and results

* `HigherCat.GammaFibred.Mor.one`, `HigherCat.GammaFibred.Mor.comp`,
  `HigherCat.GammaFibred.Mor.resM`, `HigherCat.GammaFibred.Mor.tenM`
* `HigherCat.GammaFibred.squareData`, with `HigherCat.GammaFibred.isIso_squareData_iff`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

/-- Pushes along identities are identifications. -/
theorem push_id {B : Type} [Category.{0} B] {P : B ⥤ Cat.{u, u}} {c : B} (t : c ⟶ c)
    (ht : t = 𝟙 c) (z : P.obj c)
    (h : (⟨c, (P.map t).toFunctor.obj z⟩ : Grothendieck P) = ⟨c, z⟩) :
    push t z ≫ eqToHom h = 𝟙 _ := by
  subst ht
  refine Grothendieck.ext _ _ ?_ ?_
  · rw [Grothendieck.comp_base, push_base, Grothendieck.base_eqToHom, eqToHom_refl,
      Category.comp_id, Grothendieck.id_base]
  · rw [Grothendieck.id_fiber]
    simp only [Grothendieck.comp_fiber, push]
    erw [(P.map (eqToHom h).base).toFunctor.map_id]
    simp
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

/-- Pushes along composites are composites of pushes. -/
theorem push_comp {B : Type} [Category.{0} B] {P : B ⥤ Cat.{u, u}} {b c d : B} (s : b ⟶ c)
    (t : c ⟶ d) (r : b ⟶ d) (hr : r = s ≫ t) (z : P.obj b)
    (h : (⟨d, (P.map t).toFunctor.obj ((P.map s).toFunctor.obj z)⟩ : Grothendieck P) =
      ⟨d, (P.map r).toFunctor.obj z⟩) :
    push s z ≫ push t _ ≫ eqToHom h = push r z := by
  subst hr
  refine Grothendieck.ext _ _ ?_ ?_
  · simp only [Grothendieck.comp_base, push_base, Grothendieck.base_eqToHom, eqToHom_refl]
    erw [Category.comp_id]
  · simp only [Grothendieck.comp_fiber, push]
    erw [(P.map _).toFunctor.map_id, (P.map (eqToHom h).base).toFunctor.map_id]
    simp
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

variable {K : Type} [Category.{0} K] {P : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P)

namespace Fam

variable {n m l : K}

/-- The restriction of the empty family is empty. -/
theorem res_nil (θ : n ⟶ m) : (nil P n).res θ = nil P m :=
  ext' rfl fun a => a.elim0

/-- The arrow of a restriction along an identity is an identification. -/
theorem resArr_id (X : Fam P n) :
    resArr hP (𝟙 n) X ≫ eqToHom (congrArg (lift hP) (res_id X)) = 𝟙 _ := by
  refine hom_ext_entries hP ?_ fun a => ?_
  · exact comp_base_snd (isFull_resArr hP (𝟙 n) X).2 (eqToHom_base_snd hP (res_id X))
  · rw [Category.id_comp, Category.assoc, eqToHom_proj hP (res_id X),
      reassoc_of% resArr_proj hP (𝟙 n) X]
    refine Eq.trans (congrArg (_ ≫ ·) (push_id _ rfl _ _)) ?_
    rw [Category.comp_id]
    rfl

/-- Arrows of restrictions compose. -/
theorem resArr_resArr (θ : n ⟶ m) (ψ : m ⟶ l) (X : Fam P n) :
    resArr hP θ X ≫ resArr hP ψ (X.res θ) ≫ eqToHom (congrArg (lift hP) (res_res θ ψ X)) =
      resArr hP (θ ≫ ψ) X := by
  refine hom_ext_entries hP ?_ fun a => ?_
  · refine Eq.trans ?_ (isFull_resArr hP (θ ≫ ψ) X).2.symm
    exact congrArg₂ (· ≫ ·) (isFull_resArr hP θ X).2
      ((congrArg₂ (· ≫ ·) (isFull_resArr hP ψ (X.res θ)).2
        (eqToHom_base_snd hP (res_res θ ψ X))).trans (Category.comp_id ψ))
  · rw [resArr_proj, Category.assoc, Category.assoc, eqToHom_proj hP (res_res θ ψ X),
      reassoc_of% resArr_proj hP ψ (X.res θ), reassoc_of% resArr_proj hP θ X]
    refine congrArg (X.proj hP a ≫ ·) (push_comp _ _ _ ?_ _ _)
    exact Prod.ext (Category.id_comp _).symm rfl

end Fam

namespace Mor

variable {n m l : K} {hP}

open Fam in
/-- Restrictions along identities. -/
theorem res_id (f : Mor hP n) :
    (⟨f.src.res (𝟙 n), f.tgt.res (𝟙 n), resHom hP (𝟙 n) f.hom⟩ : Mor hP n) = f :=
  ext_of_isSquare hP (f := ⟨_, _, resHom hP (𝟙 n) f.hom⟩) (g := f)
    (isCocart_resArr hP (𝟙 n) f.src) (isSquare_resHom hP (𝟙 n) f.hom) (isSquare_self hP f.hom)
    (Fam.res_id f.src) (Fam.res_id f.tgt) (resArr_id hP f.src) (resArr_id hP f.tgt)

open Fam in
/-- Restrictions compose. -/
theorem res_res (θ : n ⟶ m) (ψ : m ⟶ l) (f : Mor hP n) :
    (⟨_, _, resHom hP ψ (resHom hP θ f.hom)⟩ : Mor hP l) =
      ⟨_, _, resHom hP (θ ≫ ψ) f.hom⟩ :=
  ext_of_isSquare hP (f := ⟨_, _, resHom hP ψ (resHom hP θ f.hom)⟩)
    (g := ⟨_, _, resHom hP (θ ≫ ψ) f.hom⟩)
    ((isCocart_resArr hP θ f.src).comp (isCocart_resArr hP ψ _))
    ((isSquare_resHom hP θ f.hom).paste hP (isSquare_resHom hP ψ _))
    (isSquare_resHom hP (θ ≫ ψ) f.hom) (Fam.res_res θ ψ f.src) (Fam.res_res θ ψ f.tgt)
    ((Category.assoc _ _ _).trans (resArr_resArr hP θ ψ f.src))
    ((Category.assoc _ _ _).trans (resArr_resArr hP θ ψ f.tgt))

/-- The identity of a family. -/
@[simps]
noncomputable def one (X : Fam P n) : Mor hP n :=
  ⟨X, X, 𝟙 _⟩

/-- The composite of two arrows with one middle family. -/
@[simps]
noncomputable def comp (f g : Mor hP n) (h : f.tgt = g.src) : Mor hP n :=
  ⟨f.src, g.tgt, f.hom ≫ eqToHom (congrArg (Fam.total hP) h) ≫ g.hom⟩

/-- Composites of arrows written with their ends. -/
theorem comp_mk {X Y Z : Fam P n} (f : X.total hP ⟶ Y.total hP) (g : Y.total hP ⟶ Z.total hP)
    (h : (⟨X, Y, f⟩ : Mor hP n).tgt = (⟨Y, Z, g⟩ : Mor hP n).src) :
    comp ⟨X, Y, f⟩ ⟨Y, Z, g⟩ h = ⟨X, Z, f ≫ g⟩ := by
  simp [comp]

/-- The restriction of an arrow. -/
@[simps]
noncomputable def resM (θ : n ⟶ m) (f : Mor hP n) : Mor hP m :=
  ⟨f.src.res θ, f.tgt.res θ, Fam.resHom hP θ f.hom⟩

/-- The tensor product of two arrows. -/
@[simps]
noncomputable def tenM (f g : Mor hP n) : Mor hP n :=
  ⟨f.src.append g.src, f.tgt.append g.tgt, Fam.tenHom hP f.hom g.hom⟩

/-- Restriction keeps composites. -/
theorem resM_comp (θ : n ⟶ m) (f g : Mor hP n) (h : f.tgt = g.src) :
    resM θ (comp f g h) = comp (resM θ f) (resM θ g) (congrArg (Fam.res θ) h) := by
  obtain ⟨X, Y, f⟩ := f
  obtain ⟨Y', Z, g⟩ := g
  obtain rfl : Y = Y' := h
  rw [comp_mk]
  exact (congrArg (mk _ _) (Fam.resHom_comp hP θ f g)).trans (comp_mk _ _ rfl).symm

/-- The tensor product keeps composites. -/
theorem tenM_comp (f g f' g' : Mor hP n) (h : f.tgt = g.src) (h' : f'.tgt = g'.src) :
    tenM (comp f g h) (comp f' g' h') =
      comp (tenM f f') (tenM g g') (congrArg₂ Fam.append h h') := by
  obtain ⟨X, Y, f⟩ := f
  obtain ⟨Y₁, Z, g⟩ := g
  obtain ⟨X', Y', f'⟩ := f'
  obtain ⟨Y₁', Z', g'⟩ := g'
  obtain rfl : Y = Y₁ := h
  obtain rfl : Y' = Y₁' := h'
  rw [comp_mk, comp_mk]
  exact (congrArg (mk _ _) (Fam.tenHom_comp hP f g f' g')).trans (comp_mk _ _ rfl).symm

end Mor

section SquareData

open PointedMorita

variable {P : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} (hP : HasSegalEquivalences P)

/-- The families and the arrows of their totals, as data of squares. -/
noncomputable def squareData : SquareData.{u} where
  Ob n := Fam P (op ⦋n⦌)
  Mor n := Mor hP (op ⦋n⦌)
  src f := f.src
  tgt f := f.tgt
  one x := Mor.one x
  comp f g h := Mor.comp f g h
  src_one _ := rfl
  tgt_one _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  one_comp f := by
    obtain ⟨X, Y, f⟩ := f
    exact (Mor.comp_mk _ _ rfl).trans (congrArg (Mor.mk X Y) (Category.id_comp f))
  comp_one f := by
    obtain ⟨X, Y, f⟩ := f
    exact (Mor.comp_mk _ _ rfl).trans (congrArg (Mor.mk X Y) (Category.comp_id f))
  assoc f g k h h' := by
    simp only [Mor.comp, Category.assoc]
  res θ x := x.res θ.op
  resM θ f := Mor.resM θ.op f
  res_id x := Fam.res_id x
  res_res ψ θ x := Fam.res_res θ.op ψ.op x
  resM_id f := Mor.res_id f
  resM_resM ψ θ f := Mor.res_res θ.op ψ.op f
  src_resM _ _ := rfl
  tgt_resM _ _ := rfl
  resM_one θ x := congrArg (Mor.mk _ _) (Fam.resHom_id hP θ.op x)
  resM_comp θ f g h := Mor.resM_comp θ.op f g h
  unit n := Fam.nil P (op ⦋n⦌)
  ten x y := x.append y
  tenM f g := Mor.tenM f g
  ten_assoc x y z := Fam.append_assoc x y z
  unit_ten x := Fam.nil_append x
  ten_unit x := Fam.append_nil x
  tenM_assoc f g k := Fam.tenHom_assoc hP f.hom g.hom k.hom
  unit_tenM f := Fam.nil_tenHom hP f.hom
  tenM_unit f := Fam.tenHom_nil hP f.hom
  src_tenM _ _ := rfl
  tgt_tenM _ _ := rfl
  tenM_one x y := congrArg (Mor.mk _ _) (Fam.tenHom_id hP)
  tenM_comp f g f' g' h h' := Mor.tenM_comp f g f' g' h h'
  res_ten θ x y := Fam.res_append θ.op x y
  res_unit θ := Fam.res_nil θ.op
  resM_tenM θ f g := Fam.resHom_tenHom hP θ.op f.src g.src f.hom g.hom

/-- An arrow is invertible in the data of squares exactly when its arrow of totals is. -/
theorem isIso_squareData_iff {n : ℕ} (f : Mor hP (op ⦋n⦌)) :
    (squareData hP).IsIso (n := n) f ↔ IsIso f.hom := by
  obtain ⟨X, Y, f⟩ := f
  constructor
  · rintro ⟨⟨Y', X', g⟩, h, h', e, e'⟩
    obtain rfl : Y = Y' := h
    obtain rfl : X' = X := h'
    exact ⟨g, eq_of_heq (Mor.mk.inj ((Mor.comp_mk f g rfl).symm.trans e)).2.2,
      eq_of_heq (Mor.mk.inj ((Mor.comp_mk g f rfl).symm.trans e')).2.2⟩
  · intro
    exact ⟨⟨Y, X, inv f⟩, rfl, rfl,
      (Mor.comp_mk _ _ rfl).trans (congrArg (Mor.mk X X) (IsIso.hom_inv_id f)),
      (Mor.comp_mk _ _ rfl).trans (congrArg (Mor.mk Y Y) (IsIso.inv_hom_id f))⟩

end SquareData

end HigherCat.GammaFibred
