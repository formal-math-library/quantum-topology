import Canon.CategoryTheory.Bicategory.Semistrict.Fold

/-!
# Pivotal structures on monoidal planar pivotal 2-categories

A pivotal structure on a monoidal planar pivotal 2-category chooses for every object a dual
object, two fold 1-morphisms and two invertible cusp 2-morphisms, subject to the swallowtail
equations, compatibility with the tensor product and with the chosen adjoints, involutivity,
and the equality of the right-over and the left-under twist of every 1-morphism.

## Main definitions

* `CategoryTheory.Bicategory.SemistrictMonoidal.IsRightOverTwist`: the right-over twist `θ_f` of
  a 1-morphism, the composite of six 2-morphisms that enters the last condition.
* `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal P`: a pivotal structure on the monoidal
  planar pivotal 2-category `P`.
-/

namespace CategoryTheory.Bicategory.SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

section Twist

variable (M : SemistrictMonoidal B) (d : B → B)
  (i : ∀ A : B, M.tensorUnit ⟶ M.tensorObj (d A) A)
  (e : ∀ A : B, M.tensorObj A (d A) ⟶ M.tensorUnit) (dd : ∀ A : B, d (d A) = A)
  (P : M.PlanarPivotal) (cC : ∀ A : B, snake M d i e A ≅ 𝟙 A)
  (cD : ∀ A : B, 𝟙 (d A) ≅ dualSnake M d i e A)

/-- A 2-morphism `θ` from the left mate `#f` to the right mate `f#` of `f : A ⟶ X` is the
*right-over twist* `θ_f` when it is the vertical composite of `#f ∘ D_X`, `#f ∘ (η_{f*})#`,
`#f ∘ (f ∘ C_A⁻¹ ∘ f*)#`,
`#f ∘ (X# ⊠ e_X) ∘ (X# ⊠ f ⊠ X#) ∘ (X# ⊠ e_A ⊠ A ⊠ X#) ∘ (φ⁻¹_{(X# ⊠ f*) ∘ i_X, i_A} ⊠ X#)`,
`φ_{#f, e_X ∘ (f ⊠ X#)} ∘ ((f*)# ⊠ A ⊠ X#) ∘ (i_A ⊠ X#)` and
`(A# ⊠ e_X) ∘ (A# ⊠ f ⊠ X#) ∘ (ε_{#f} ⊠ A ⊠ X#) ∘ (i_A ⊠ X#)`, in this order, the target of each
being equal to the source of the next. -/
def IsRightOverTwist {A X : B} (f : A ⟶ X)
    (θ : leftMate M d i e dd f ⟶ rightMate M d i e f) : Prop :=
  ∃ (h₁ : _ = _) (h₂ : _ = _) (h₃ : _ = _) (h₄ : _ = _) (h₅ : _ = _) (h₆ : _ = _) (h₇ : _ = _),
    θ = eqToHom h₁ ≫ ((cD X).hom ▷ leftMate M d i e dd f) ≫ eqToHom h₂ ≫
      (rightMateMap M d i e (P.adj (P.dual f)).unit ▷ leftMate M d i e dd f) ≫ eqToHom h₃ ≫
      (rightMateMap M d i e (P.dual f ◁ ((cC A).inv ▷ f)) ▷ leftMate M d i e dd f) ≫
      eqToHom h₄ ≫
      (eqToHom (by rw [M.tensorObj_unit_left, M.tensorObj_unit_left] :
          d X = M.tensorObj (M.tensorObj M.tensorUnit M.tensorUnit) (d X)) ◁
        ((M.tensorRight (d X)).map
            (M.interchange (i X ≫ (M.tensorLeft (d X)).obj (P.dual f)) (i A)).inv ▷
          (eqToHom (by simp only [M.tensorObj_assoc] :
              M.tensorObj (M.tensorObj (M.tensorObj (d X) A) (M.tensorObj (d A) A)) (d X) =
                M.tensorObj (d X) (M.tensorObj (M.tensorObj A (d A)) (M.tensorObj A (d X)))) ≫
            (M.tensorLeft (d X)).obj ((M.tensorRight (M.tensorObj A (d X))).obj (e A)) ≫
            eqToHom (congrArg (M.tensorObj (d X))
              (M.tensorObj_unit_left (M.tensorObj A (d X)))) ≫
            (M.tensorLeft (d X)).obj ((M.tensorRight (d X)).obj f) ≫
            (M.tensorLeft (d X)).obj (e X) ≫ eqToHom (M.tensorObj_unit_right (d X)) ≫
            leftMate M d i e dd f))) ≫
      eqToHom h₅ ≫
      ((eqToHom (M.tensorObj_unit_left (d X)).symm ≫ (M.tensorRight (d X)).obj (i A) ≫
          eqToHom (M.tensorObj_assoc (d A) A (d X)) ≫
          (M.tensorRight (M.tensorObj A (d X))).obj (rightMate M d i e (P.dual f))) ◁
        ((M.interchange (leftMate M d i e dd f) ((M.tensorRight (d X)).obj f ≫ e X)).hom ▷
          eqToHom (M.tensorObj_unit_right (d A)))) ≫
      eqToHom h₆ ≫
      ((eqToHom (M.tensorObj_unit_left (d X)).symm ≫ (M.tensorRight (d X)).obj (i A) ≫
          eqToHom (M.tensorObj_assoc (d A) A (d X))) ◁
        ((M.tensorRight (M.tensorObj A (d X))).map (P.adj (leftMate M d i e dd f)).counit ▷
          ((M.tensorLeft (d A)).obj ((M.tensorRight (d X)).obj f) ≫
            (M.tensorLeft (d A)).obj (e X) ≫ eqToHom (M.tensorObj_unit_right (d A))))) ≫
      eqToHom h₇

end Twist

/-- A *pivotal structure* on a monoidal planar pivotal 2-category `P` with underlying Gray
monoid `M`, unit object `I` and tensor product `⊠`: for each object `A` a dual object
`A# = dualObj A`, fold 1-morphisms `i_A = coev A : I ⟶ A# ⊠ A` and `e_A = ev A : A ⊠ A# ⟶ I`,
and invertible cusp 2-morphisms `C_A = cuspC A` from `(e_A ⊠ A) ∘ (A ⊠ i_A)` to `𝟙 A` and
`D_A = cuspD A` from `𝟙 A#` to `(A# ⊠ e_A) ∘ (i_A ⊠ A#)`, such that

* (C1) the two swallowtail equations hold;
* (C2) `I# = I` and `(A ⊠ X)# = X# ⊠ A#`;
* (C3) `i_I = e_I = 𝟙 I`, `i_{A ⊠ X} = (X# ⊠ i_A ⊠ X) ∘ i_X` and
  `e_{A ⊠ X} = e_A ∘ (A ⊠ e_X ⊠ A#)`;
* (C4) `C_I` and `D_I` are identities, and `C_{A ⊠ X}` and `D_{A ⊠ X}` are the composites of
  the cusps of `A` and `X` with the interchangers `φ_{e_X, i_A}` and `φ_{i_A, e_X}`;
* (C5) the chosen adjoint of `e_A` is `i_{A#}`;
* (C6) the mate of `D_A` under the chosen adjunctions is `C_{A#}`;
* (C7) `A## = A`;
* (C8) for every 1-morphism `f` the right-over twist `θ_f` from the left mate `#f` to the right
  mate `f#` is the mate `(θ_{f*})*` of the right-over twist of the chosen adjoint `f*`.

A composite of 2-morphisms is formed when the target of each is equal to the source of the
next, and an equation between 2-morphisms with equal sources and equal targets is read along
these equalities.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.50
See more: douglas-reutter-fusion-2-categories-4-manifolds p.51 -/
structure Pivotal {M : SemistrictMonoidal B} (P : M.PlanarPivotal) where
  /-- The dual object `A#` of an object `A`. -/
  dualObj : B → B
  /-- The fold `i_A : I ⟶ A# ⊠ A`. -/
  coev (A : B) : M.tensorUnit ⟶ M.tensorObj (dualObj A) A
  /-- The fold `e_A : A ⊠ A# ⟶ I`. -/
  ev (A : B) : M.tensorObj A (dualObj A) ⟶ M.tensorUnit
  /-- The cusp `C_A` from `(e_A ⊠ A) ∘ (A ⊠ i_A)` to `𝟙 A`. -/
  cuspC (A : B) : snake M dualObj coev ev A ≅ 𝟙 A
  /-- The cusp `D_A` from `𝟙 A#` to `(A# ⊠ e_A) ∘ (i_A ⊠ A#)`. -/
  cuspD (A : B) : 𝟙 (dualObj A) ≅ dualSnake M dualObj coev ev A
  swallowtail_ev (A : B) :
    ∃ (h₁ : _ = _) (h₂ : _ = _) (h₃ : _ = _) (h₄ : _ = _),
      eqToHom h₁ ≫ ((M.tensorLeft A).map (cuspD A).hom ▷ ev A) ≫ eqToHom h₂ ≫
        ((eqToHom (congrArg (M.tensorObj A) (M.tensorObj_unit_left (dualObj A)).symm) ≫
            (M.tensorLeft A).obj ((M.tensorRight (dualObj A)).obj (coev A)) ≫
            eqToHom (by simp only [M.tensorObj_assoc] :
              M.tensorObj A (M.tensorObj (M.tensorObj (dualObj A) A) (dualObj A)) =
                M.tensorObj (M.tensorObj A (dualObj A)) (M.tensorObj A (dualObj A)))) ◁
          ((M.interchange (ev A) (ev A)).hom ▷
            eqToHom (M.tensorObj_unit_left M.tensorUnit))) ≫
        eqToHom h₃ ≫ ((M.tensorRight (dualObj A)).map (cuspC A).hom ▷ ev A) ≫ eqToHom h₄ =
      𝟙 (ev A)
  swallowtail_coev (A : B) :
    ∃ (h₁ : _ = _) (h₂ : _ = _) (h₃ : _ = _) (h₄ : _ = _),
      eqToHom h₁ ≫ (coev A ◁ (M.tensorRight A).map (cuspD A).hom) ≫ eqToHom h₂ ≫
        (eqToHom (M.tensorObj_unit_left M.tensorUnit).symm ◁
          ((M.interchange (coev A) (coev A)).hom ▷
            (eqToHom (by simp only [M.tensorObj_assoc] :
                M.tensorObj (M.tensorObj (dualObj A) A) (M.tensorObj (dualObj A) A) =
                  M.tensorObj (dualObj A) (M.tensorObj (M.tensorObj A (dualObj A)) A)) ≫
              (M.tensorLeft (dualObj A)).obj ((M.tensorRight A).obj (ev A)) ≫
              eqToHom (congrArg (M.tensorObj (dualObj A)) (M.tensorObj_unit_left A))))) ≫
        eqToHom h₃ ≫ (coev A ◁ (M.tensorLeft (dualObj A)).map (cuspC A).hom) ≫ eqToHom h₄ =
      𝟙 (coev A)
  dualObj_unit : dualObj M.tensorUnit = M.tensorUnit
  dualObj_tensorObj (A X : B) :
    dualObj (M.tensorObj A X) = M.tensorObj (dualObj X) (dualObj A)
  coev_unit : coev M.tensorUnit = eqToHom (by rw [dualObj_unit, M.tensorObj_unit_left])
  ev_unit : ev M.tensorUnit = eqToHom (by rw [dualObj_unit, M.tensorObj_unit_left])
  coev_tensorObj (A X : B) :
    coev (M.tensorObj A X) =
      coev X ≫ eqToHom (congrArg (M.tensorObj (dualObj X)) (M.tensorObj_unit_left X).symm) ≫
        (M.tensorLeft (dualObj X)).obj ((M.tensorRight X).obj (coev A)) ≫
        eqToHom (by simp only [dualObj_tensorObj, M.tensorObj_assoc])
  ev_tensorObj (A X : B) :
    ev (M.tensorObj A X) =
      eqToHom (by simp only [dualObj_tensorObj, M.tensorObj_assoc]) ≫
        (M.tensorLeft A).obj ((M.tensorRight (dualObj A)).obj (ev X)) ≫
        eqToHom (congrArg (M.tensorObj A) (M.tensorObj_unit_left (dualObj A))) ≫ ev A
  cuspC_unit : ∃ h : _ = _, (cuspC M.tensorUnit).hom = eqToHom h
  cuspD_unit : ∃ h : _ = _, (cuspD M.tensorUnit).hom = eqToHom h
  cuspC_tensorObj (A X : B) :
    ∃ (h₁ : _ = _) (h₂ : _ = _) (h₃ : _ = _),
      (cuspC (M.tensorObj A X)).hom =
        eqToHom h₁ ≫
        ((eqToHom (M.tensorObj_unit_right (M.tensorObj A X)).symm ≫
            (M.tensorLeft (M.tensorObj A X)).obj (coev X) ≫
            eqToHom (by
              simp only [M.tensorObj_assoc, M.tensorObj_unit_right] :
              M.tensorObj (M.tensorObj A X) (M.tensorObj (dualObj X) X) =
                M.tensorObj A (M.tensorObj
                  (M.tensorObj (M.tensorObj X (dualObj X)) M.tensorUnit) X))) ◁
          ((M.tensorLeft A).map ((M.tensorRight X).map (M.interchange (ev X) (coev A)).hom) ▷
            (eqToHom (by
                simp only [M.tensorObj_assoc, M.tensorObj_unit_left] :
                M.tensorObj A (M.tensorObj
                    (M.tensorObj M.tensorUnit (M.tensorObj (dualObj A) A)) X) =
                  M.tensorObj (M.tensorObj A (dualObj A)) (M.tensorObj A X)) ≫
              (M.tensorRight (M.tensorObj A X)).obj (ev A) ≫
              eqToHom (M.tensorObj_unit_left (M.tensorObj A X))))) ≫
        eqToHom h₂ ≫
        ((M.tensorLeft A).map (cuspC X).hom ▷
            (M.tensorRight X).obj (snake M dualObj coev ev A)) ≫
        ((M.tensorLeft A).obj (𝟙 X) ◁ (M.tensorRight X).map (cuspC A).hom) ≫ eqToHom h₃
  cuspD_tensorObj (A X : B) :
    ∃ (h₁ : _ = _) (h₂ : _ = _) (h₃ : _ = _),
      eqToHom (dualObj_tensorObj A X).symm ◁
          ((cuspD (M.tensorObj A X)).hom ▷ eqToHom (dualObj_tensorObj A X)) =
        eqToHom h₁ ≫
          ((M.tensorRight (dualObj A)).map (cuspD X).hom ▷
            (M.tensorLeft (dualObj X)).obj (𝟙 (dualObj A))) ≫
          ((M.tensorRight (dualObj A)).obj (dualSnake M dualObj coev ev X) ◁
            (M.tensorLeft (dualObj X)).map (cuspD A).hom) ≫
          eqToHom h₂ ≫
          ((eqToHom (M.tensorObj_unit_left (M.tensorObj (dualObj X) (dualObj A))).symm ≫
              (M.tensorRight (M.tensorObj (dualObj X) (dualObj A))).obj (coev X) ≫
              eqToHom (by
                simp only [M.tensorObj_assoc, M.tensorObj_unit_left] :
                M.tensorObj (M.tensorObj (dualObj X) X)
                    (M.tensorObj (dualObj X) (dualObj A)) =
                  M.tensorObj (dualObj X) (M.tensorObj
                    (M.tensorObj M.tensorUnit (M.tensorObj X (dualObj X))) (dualObj A)))) ◁
            ((M.tensorLeft (dualObj X)).map
                ((M.tensorRight (dualObj A)).map (M.interchange (coev A) (ev X)).hom) ▷
              (eqToHom (by
                  simp only [M.tensorObj_assoc, M.tensorObj_unit_right] :
                  M.tensorObj (dualObj X) (M.tensorObj
                      (M.tensorObj (M.tensorObj (dualObj A) A) M.tensorUnit) (dualObj A)) =
                    M.tensorObj (M.tensorObj (dualObj X) (dualObj A))
                      (M.tensorObj A (dualObj A))) ≫
                (M.tensorLeft (M.tensorObj (dualObj X) (dualObj A))).obj (ev A) ≫
                eqToHom (M.tensorObj_unit_right (M.tensorObj (dualObj X) (dualObj A)))))) ≫
          eqToHom h₃
  dualObj_dualObj (A : B) : dualObj (dualObj A) = A
  dual_ev (A : B) :
    P.dual (ev A) = coev (dualObj A) ≫
      eqToHom (congrArg (fun Z => M.tensorObj Z (dualObj A)) (dualObj_dualObj A))
  mate_cuspD (A : B) :
    ∃ (h₁ : _ = _) (h₂ : _ = _),
      conjugateEquiv (P.adj (dualSnake M dualObj coev ev A)) (P.adj (𝟙 (dualObj A)))
          (cuspD A).hom =
        eqToHom h₁ ≫ (cuspC (dualObj A)).hom ≫ eqToHom h₂
  twist_eq {A X : B} (f : A ⟶ X) :
    ∃ (θ : leftMate M dualObj coev ev dualObj_dualObj f ⟶ rightMate M dualObj coev ev f)
      (θ' : leftMate M dualObj coev ev dualObj_dualObj (P.dual f) ⟶
        rightMate M dualObj coev ev (P.dual f)) (h₁ : _ = _) (h₂ : _ = _),
      IsRightOverTwist M dualObj coev ev dualObj_dualObj P cuspC cuspD f θ ∧
      IsRightOverTwist M dualObj coev ev dualObj_dualObj P cuspC cuspD (P.dual f) θ' ∧
      θ = eqToHom h₁ ≫
        conjugateEquiv (P.adj (rightMate M dualObj coev ev (P.dual f)))
          (P.adj (leftMate M dualObj coev ev dualObj_dualObj (P.dual f))) θ' ≫ eqToHom h₂

end CategoryTheory.Bicategory.SemistrictMonoidal
