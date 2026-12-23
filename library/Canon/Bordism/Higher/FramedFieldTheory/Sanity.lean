import Canon.Bordism.Higher.FramedFieldTheory
import Canon.Bordism.Higher.PointEvaluation.Sanity
import Canon.HigherCat.MonoidalFunAction.Sanity
import Canon.Lemmas.Bordism.Higher.FramedFieldTheory

/-!
# Tests for the actions of the orthogonal group on framed bordisms and framed field theories

* The first action is the action of the orthogonal group on the framed bordisms by rotation of
  the framings: a simplex of the group rotates the framing of a tuple of bordisms, and a matrix
  other than the unit matrix moves the point with its standard framing.
* The second action is an action on the whole `n`-uple simplicial space of framed field
  theories: forgetting it gives that space, its structure maps are equivariant, and on every
  level the unit matrix acts as the identity and a product acts as one factor after the other.
  At level zero it is the action on the space of framed field theories induced by the rotation
  of the framings.
* A group element acts on the field theories by composing with the rotation of the framings:
  the translate of a field theory `Z` by an orthogonal matrix `g` takes at the point the value
  of `Z` at the point whose framing is changed by `g⁻¹`; for the field theory of a natural
  transformation `F` this is the image under `F` of that point, and for the identity field
  theory it is that point itself.  Equivalently the values of field theories at objects are
  invariant under the two actions together.
* The second action is not trivial: a matrix other than the unit matrix moves the identity
  field theory.  In dimension one the reflection acts as an involution.  A field theory that
  does not depend on the framings is fixed by the whole group, and in positive dimension the
  identity field theory is not of this kind.
* Simplices of the group of any dimension act: a path of orthogonal matrices changes the
  framing of the point parameter by parameter.
-/

namespace HigherBord

namespace FramedFieldTheorySanity

open CategoryTheory Simplicial Opposite MonoidalCategory
open HigherCat

/-- The first action is the action of the orthogonal group on the framed bordisms by rotation
of the framings. -/
theorem framedActionPair_fst (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (framedActionPair n C).1 = PBordFrGamma.mod n n :=
  rfl

/-- In the first action a simplex of the group, a family of orthogonal matrices, sends a
simplex of tuples of framed bordisms to the same bordisms with their framings rotated by the
family. -/
theorem fst_smul_app (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (γ : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj L)
    (p : (((PBordFrGamma n n).obj m).obj K).obj L) :
    (((framedActionPair n C).1.obj m).obj K).mod.smul.app L (γ, p) = StableStrTuple.rotate γ p :=
  rfl

/-- The first action moves the framed point: an orthogonal matrix other than the unit matrix
sends the point with its standard framing to another framed point. -/
theorem fst_smul_point_ne (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (hg : g ≠ 1) :
    (((framedActionPair n C).1.obj (1 : ℕ)).obj (op (zeroIndex n))).mod.smul.app (op ⦋0⦌)
        (ContinuousMap.const _ g, PBordFrGamma.point n) ≠ PBordFrGamma.point n :=
  PBordFrGamma.rotate_point_ne n hg

/-- Forgetting the second action gives the `n`-uple simplicial space of framed field theories:
the group acts on every level of it. -/
theorem framedActionPair_snd_comp_forget (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (framedActionPair n C).2 ⋙ Mod.forget _ = symmMonoidalFun (PBordFrGamma n n) C :=
  rfl

/-- The structure maps of the `n`-uple simplicial space of framed field theories commute with
the second action. -/
theorem snd_map_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    ((framedActionPair n C).2.obj k).mod.smul ≫ (symmMonoidalFun (PBordFrGamma n n) C).map f =
      ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ) ◁
          (symmMonoidalFun (PBordFrGamma n n) C).map f ≫
        ((framedActionPair n C).2.obj k').mod.smul :=
  ((framedActionPair n C).2.map f).isModHom.smul_hom

/-- At level zero the second action is the action of the orthogonal group on the space of
framed field theories induced by the rotation of the framings of the bordisms. -/
theorem framedActionPair_snd_mod_zeroIndex (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    ((framedActionPair n C).2.obj (op (zeroIndex n))).mod = PBordFrGamma.symmMonoidalFunModObj n C :=
  rfl

/-- On every level the unit matrix fixes every simplex of framed field theories. -/
theorem snd_one_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ)
    (Z : ((symmMonoidalFun (PBordFrGamma n n) C).obj k).obj Δ) :
    ((framedActionPair n C).2.obj k).mod.smul.app Δ (ContinuousMap.const _ 1, Z) = Z :=
  letI := ((framedActionPair n C).2.obj k).mod
  oneApp_smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    ((symmMonoidalFun (PBordFrGamma n n) C).obj k) Z

/-- On every level the product of two orthogonal matrices acts as the second followed by the
first. -/
theorem snd_mul_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (g h : Matrix.orthogonalGroup (Fin n) ℝ)
    (Δ : SimplexCategoryᵒᵖ) (Z : ((symmMonoidalFun (PBordFrGamma n n) C).obj k).obj Δ) :
    ((framedActionPair n C).2.obj k).mod.smul.app Δ (ContinuousMap.const _ (g * h), Z) =
      ((framedActionPair n C).2.obj k).mod.smul.app Δ (ContinuousMap.const _ g,
        ((framedActionPair n C).2.obj k).mod.smul.app Δ (ContinuousMap.const _ h, Z)) :=
  letI := ((framedActionPair n C).2.obj k).mod
  mulApp_smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    ((symmMonoidalFun (PBordFrGamma n n) C).obj k) (ContinuousMap.const _ g)
    (ContinuousMap.const _ h) Z

/-- The translate of a framed field theory `Z` by an orthogonal matrix `g` takes at the point
the value of `Z` at the point with its framing changed by `g⁻¹`: the matrix acts by composing
the field theory with the rotation of the framings. -/
theorem evalPoint_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (PBordFrGamma n n) C).core.obj Δ) :
    (PBordFrGamma.evalPoint n C).app Δ
        (((framedActionPair n C).2.obj (op (zeroIndex n))).mod.smul.app Δ
          (ContinuousMap.const _ g, Z)) =
      (symmMonoidalFun.evalObj C
        (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹)
          (PBordFrGamma.point n))).app Δ Z :=
  PointEvaluationSanity.evalPoint_smul n C g Δ Z

/-- The values of field theories at objects are invariant under the two actions together: the
translate of a framed field theory `Z` by an orthogonal matrix `g` takes at an object with its
framing rotated by `g` the value of `Z` at the object.  So the second action is the composition
of field theories with the first action. -/
theorem evalObj_rotate_smul (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ))) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (PBordFrGamma n n) C).core.obj Δ) :
    (symmMonoidalFun.evalObj C
        ((((framedActionPair n C).1.obj (1 : ℕ)).obj (op (zeroIndex n))).mod.smul.app (op ⦋0⦌)
          (ContinuousMap.const _ g, p))).app Δ
        (((framedActionPair n C).2.obj (op (zeroIndex n))).mod.smul.app Δ
          (ContinuousMap.const _ g, Z)) =
      (symmMonoidalFun.evalObj C p).app Δ Z := by
  refine (symmMonoidalFun.evalObj_smul
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (PBordFrGamma n n) C (ContinuousMap.const _ g)
    (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g) p) Δ Z).trans ?_
  have h : StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹)
      (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g) p) = p :=
    (StableStrTuple.rotate_mul (ContinuousMap.const (ExtSimplex 0) g⁻¹)
      (ContinuousMap.const (ExtSimplex 0) g) p).symm.trans
      ((congrArg (fun γ => StableStrTuple.rotate γ p)
        (ContinuousMap.ext fun _ => inv_mul_cancel g)).trans (StableStrTuple.rotate_one p))
  exact congrArg (fun q => (symmMonoidalFun.evalObj C q).app Δ Z) h

/-- The translate by an orthogonal matrix `g` of the field theory of a natural transformation
`F` from the framed bordisms takes at the point the value: the image under `F` of the point
with its framing changed by `g⁻¹`. -/
theorem evalPoint_smul_ofNatTrans (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (F : PBordFrGamma n n ⟶ C) (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    (PBordFrGamma.evalPoint n C).app (op ⦋0⦌)
        (((framedActionPair n C).2.obj (op (zeroIndex n))).mod.smul.app (op ⦋0⦌)
          (ContinuousMap.const _ g, symmMonoidalFun.ofNatTrans F)) =
      ((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
        (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹)
          (PBordFrGamma.point n)) :=
  (evalPoint_smul n C g (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F)).trans
    (MonoidalFunSanity.evalObj_ofNatTrans F _)

/-- A simplex `γ` of the orthogonal group, such as a path of orthogonal matrices, acts on the
degenerate simplex on the field theory of a natural transformation `F`, and the result takes at
the point the value: the image under `F` of the family of points whose framing is changed at
each parameter `s` by `(γ s)⁻¹`. -/
theorem evalPoint_smul_simplex_ofNatTrans (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (F : PBordFrGamma n n ⟶ C) (Δ : SimplexCategoryᵒᵖ)
    (γ : C(ExtSimplex Δ.unop.len, Matrix.orthogonalGroup (Fin n) ℝ)) :
    (PBordFrGamma.evalPoint n C).app Δ
        (((framedActionPair n C).2.obj (op (zeroIndex n))).mod.smul.app Δ
          (γ, (symmMonoidalFun (PBordFrGamma n n) C).core.map (Δ.unop.const ⦋0⦌ 0).op
            (symmMonoidalFun.ofNatTrans F))) =
      ((F.app (1 : ℕ)).app (op (zeroIndex n))).app Δ
        (StableStrTuple.rotate (extSing.invSimplex _ γ)
          ((((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n))).map
            (Δ.unop.const ⦋0⦌ 0).op (PBordFrGamma.point n))) :=
  (congrArg (fun e => e.app Δ
      (((framedActionPair n C).2.obj (op (zeroIndex n))).mod.smul.app Δ
        (γ, (symmMonoidalFun (PBordFrGamma n n) C).core.map (Δ.unop.const ⦋0⦌ 0).op
          (symmMonoidalFun.ofNatTrans F))))
    (PointEvaluationSanity.evalPoint_eq_evalObj n C)).trans
    (MonoidalFunActionSanity.evalObj_point_smul_ofNatTrans n C F Δ γ)

/-- The translate of the identity field theory by an orthogonal matrix `g` takes at the point
the value the point with its framing changed by `g⁻¹`. -/
theorem evalPoint_smul_id (n : ℕ) (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    (PBordFrGamma.evalPoint n (PBordFrGamma n n)).app (op ⦋0⦌)
        (((framedActionPair n (PBordFrGamma n n)).2.obj (op (zeroIndex n))).mod.smul.app (op ⦋0⦌)
          (ContinuousMap.const _ g, symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n)))) =
      StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹) (PBordFrGamma.point n) :=
  evalPoint_smul_ofNatTrans n (PBordFrGamma n n) (𝟙 _) g

/-- The second action is not trivial: an orthogonal matrix other than the unit matrix sends the
identity field theory of the framed bordisms to another framed field theory. -/
theorem smul_id_ne (n : ℕ) (g : Matrix.orthogonalGroup (Fin n) ℝ) (hg : g ≠ 1) :
    ((framedActionPair n (PBordFrGamma n n)).2.obj (op (zeroIndex n))).mod.smul.app (op ⦋0⦌)
        (ContinuousMap.const _ g, symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n))) ≠
      symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n)) :=
  MonoidalFunActionSanity.smul_ofNatTrans_id_ne n g hg

/-- In dimension one the reflection acts as an involution of the space of framed field
theories. -/
theorem neg_smul_neg_smul (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (PBordFrGamma 1 1) C).core.obj Δ) :
    ((framedActionPair 1 C).2.obj (op (zeroIndex 1))).mod.smul.app Δ (ContinuousMap.const _ (-1),
        ((framedActionPair 1 C).2.obj (op (zeroIndex 1))).mod.smul.app Δ
          (ContinuousMap.const _ (-1), Z)) = Z :=
  MonoidalFunActionSanity.neg_smul_neg_smul C Δ Z

/-- A field theory that does not depend on the framings is fixed by the orthogonal group: the
restriction to the framed bordisms of a natural transformation out of the bordisms without
framing is fixed by every orthogonal matrix. -/
theorem smul_ofNatTrans_forget (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (F : PBordGamma n n ⟶ C) (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    ((framedActionPair n C).2.obj (op (zeroIndex n))).mod.smul.app (op ⦋0⦌)
        (ContinuousMap.const _ g, symmMonoidalFun.ofNatTrans
          ((PBordStrGamma.forget _ _ n n : PBordFrGamma n n ⟶ PBordGamma n n) ≫ F)) =
      symmMonoidalFun.ofNatTrans
        ((PBordStrGamma.forget _ _ n n : PBordFrGamma n n ⟶ PBordGamma n n) ≫ F) :=
  MonoidalFunActionSanity.smul_ofNatTrans_forget n C F g

/-- In positive dimension the identity field theory of the framed bordisms depends on the
framings: it is not the restriction of a natural transformation out of the bordisms without
framing. -/
theorem ofNatTrans_forget_ne_id (n : ℕ) (hn : 1 ≤ n) (F : PBordGamma n n ⟶ PBordFrGamma n n) :
    symmMonoidalFun.ofNatTrans
        ((PBordStrGamma.forget _ _ n n : PBordFrGamma n n ⟶ PBordGamma n n) ≫ F) ≠
      symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma n n)) := fun h =>
  smul_id_ne n (-1) (neg_one_ne_one_orthogonalGroup hn)
    (h ▸ smul_ofNatTrans_forget n (PBordFrGamma n n) F (-1))

end FramedFieldTheorySanity

end HigherBord
