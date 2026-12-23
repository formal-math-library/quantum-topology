import Canon.HigherFusion.Ribbon.Proofs.SideGapPaths
import Canon.HigherFusion.Ribbon.Proofs.StepTurns

/-!
# The failures of twists to be multiplicative along steps

The turn over two gaps and the turns over each of them are framed paths followed by one transport
back, and this transport commutes with the product of the gaps.  So the failure of a twist to be
multiplicative only depends on the framed pictures, and where the calculus holds it is natural in
steps between sections that turn by twists.

## Main definitions

* `HigherFusion.productDefect`: the defect of three morphisms between two products.
* `HigherFusion.gapOfLevel`, `HigherFusion.gapOfStep`: one interval of gaps of a step of two.
* `HigherFusion.framedDefect`, `HigherFusion.endDefect`: the defect of the turns of a framed
  section on an end of a step, and of one on the step at that end.

## Main results

* `HigherFusion.framedDefect_twisted`: in a pushed twisted section the defect is the failure of
  the twist to be multiplicative.
* `HigherFusion.step_twist_defect`: these failures are natural in steps.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

namespace Conjugate

variable {C : Type*} [Category C]

/-- Conjugate morphisms are left conjugate on cancelling conjugate isomorphisms. -/
theorem of_comp_right {x y z x' y' z' : C} {f : x ⟶ y} (L : y ≅ z) {f' : x' ⟶ y'} {L' : y' ⟶ z'}
    (h : Conjugate (f ≫ L.hom) (f' ≫ L')) (hL : Conjugate L.hom L') : Conjugate f f' := by
  obtain ⟨p, q, h⟩ := h
  obtain ⟨p', q', hL⟩ := hL
  subst p p' q'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h hL
  subst hL
  exact of_eq ((cancel_mono L.hom).1 h)

/-- An isomorphism and its inverse cancel after named equalities of ends. -/
theorem comp_eqToHom_inv_hom {x y z z' : C} (g : x ⟶ y) (p : y = z) (L : z' ≅ z) :
    Conjugate ((g ≫ eqToHom p ≫ L.inv) ≫ L.hom) g := by
  subst p
  simp [refl]

end Conjugate

namespace GapTurning

variable {P : BoxCellᵒᵖ ⥤ Type} (T : GapTurning P)
  {M M' : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{0, 0}} (φ : PseudoSection P (indexed M))
  {e e' : BoxCell}

/-- In a pushed section it is the image. -/
theorem sidePath_postcomp (η : M ⟶ M') (u : e' ⟶ e) (he' : HasOneGap e')
    (k : Fin (e'.cell.dim + 1)) (x : P.obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 k))))) :
    Conjugate (T.sidePath ((PseudoSection.postcomp
        (Functor.whiskerLeft BoxCell.toIndex.op η)).obj φ) u he' k x)
      ((η.app (op (BoxCell.toIndex.obj e'))).toFunctor.map (T.sidePath φ u he' k x)) := by
  let F := (η.app (op (BoxCell.toIndex.obj e'))).toFunctor
  have hL : ∀ y, Conjugate (((PseudoSection.postcomp
      (Functor.whiskerLeft BoxCell.toIndex.op η)).obj φ).liftTo u (OrderHom.const (Fin 1) k) y).hom
      (F.map (φ.liftTo u (OrderHom.const (Fin 1) k) y).hom) := fun y =>
    Conjugate.eqToHom_comp (PseudoSection.map_obj_app_obj (Functor.whiskerLeft BoxCell.toIndex.op η)
      (restrictMap u (u.1.1.comp (OrderHom.const (Fin 1) k)) (OrderHom.const (Fin 1) k) OrderHom.id
        rfl).op _) (F.map (φ.liftTo u (OrderHom.const (Fin 1) k) y).hom)
  refine Conjugate.of_comp_right _ ?_ (hL (T.shift.app _ x))
  refine (T.sidePath_comp_liftTo _ u he' k x).trans ?_
  refine ((hL x).comp (T.path_postcomp η φ he' k _)).trans ?_
  refine ((Conjugate.of_eq (F.map_comp _ _).symm).trans ?_).trans
    (Conjugate.of_eq (F.map_comp _ _))
  exact Conjugate.map F (T.sidePath_comp_liftTo φ u he' k x).symm

end GapTurning

namespace PseudoSection

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{0, 0}} {X Y : FramedPictureCell}
  {e e' e'' : BoxCell}

/-- The images along two operators and along their composite. -/
theorem map_comp_obj (v : e'' ⟶ e') (u : e' ⟶ e) (a : (indexed M).obj (op e)) :
    ((indexed M).map (v ≫ u).op).toFunctor.obj a =
      ((indexed M).map v.op).toFunctor.obj (((indexed M).map u.op).toFunctor.obj a) :=
  congrArg (fun F => F.toFunctor.obj a) ((indexed M).map_comp u.op v.op)

/-- The comparison of sections fitted to a framed section on a larger cell. -/
abbrev fitted {σ : PseudoSection (framedSet Y) (indexed M)}
    {S : PseudoSection (framedSet X) (indexed M)} (g : Y ⟶ X) (w : e' ⟶ e)
    (j : Fin (e'.cell.dim + 1)) (β : σ ⟶ (precomp (framedMap g)).obj S)
    (x : (framedSet Y).obj (op (e'.param (OrderHom.const (Fin 1) j))))
    (y : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) (w.1.1 j)))))
    (h : (framedMap g).app _ x = (framedSet X).map (restrictMap w
      (OrderHom.const (Fin 1) (w.1.1 j)) (OrderHom.const (Fin 1) j) OrderHom.id rfl).op y) :
    σ.paramVal (OrderHom.const (Fin 1) j) x ⟶
      ((indexed M).map w.op).toFunctor.obj (S.paramVal (OrderHom.const (Fin 1) (w.1.1 j)) y) :=
  β.app (d := op (e'.param (OrderHom.const (Fin 1) j))) x ≫ eqToHom (S.paramVal_congr h) ≫
    (S.liftTo w (OrderHom.const (Fin 1) j) y).inv

/-- The pictures at shifted elements fit too. -/
theorem fitted_shift (g : Y ⟶ X) (w : e' ⟶ e) (j : Fin (e'.cell.dim + 1))
    {x : (framedSet Y).obj (op (e'.param (OrderHom.const (Fin 1) j)))}
    {y : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) (w.1.1 j))))}
    (h : (framedMap g).app _ x = (framedSet X).map (restrictMap w
      (OrderHom.const (Fin 1) (w.1.1 j)) (OrderHom.const (Fin 1) j) OrderHom.id rfl).op y) :
    (framedMap g).app _ ((turnShift Y).app _ x) = (framedSet X).map (restrictMap w
      (OrderHom.const (Fin 1) (w.1.1 j)) (OrderHom.const (Fin 1) j) OrderHom.id rfl).op
        ((turnShift X).app _ y) := by
  refine Eq.trans (ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _))) ?_
  exact (congrArg ((turnShift X).app _) h).trans (map_natTrans_app (turnShift X) _ y).symm

/-- **The path of a turn of a fitted section is that of the framed section on the larger cell.** -/
theorem sidePath_transfer {σ : PseudoSection (framedSet Y) (indexed M)}
    {S : PseudoSection (framedSet X) (indexed M)} (g : Y ⟶ X) (v : e'' ⟶ e') (w : e' ⟶ e)
    (he'' : HasOneGap e'') (k : Fin (e''.cell.dim + 1))
    (β : σ ⟶ (precomp (framedMap g)).obj S)
    (x : (framedSet Y).obj (op (e'.param (OrderHom.const (Fin 1) (v.1.1 k)))))
    (y : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) (w.1.1 (v.1.1 k))))))
    (h : (framedMap g).app _ x = (framedSet X).map (restrictMap w
      (OrderHom.const (Fin 1) (w.1.1 (v.1.1 k))) (OrderHom.const (Fin 1) (v.1.1 k))
        OrderHom.id rfl).op y) :
    Conjugate (((framedTurning Y).sidePath σ v he'' k x) ≫
        ((indexed M).map v.op).toFunctor.map
          (fitted g w (v.1.1 k) β ((turnShift Y).app _ x) ((turnShift X).app _ y)
            (fitted_shift g w (v.1.1 k) h)))
      (((indexed M).map v.op).toFunctor.map (fitted g w (v.1.1 k) β x y h) ≫
        eqToHom (map_comp_obj v w _).symm ≫
          ((framedTurning X).sidePath S (v ≫ w) he'' k y) ≫
            eqToHom (map_comp_obj v w _)) := by
  let F := ((indexed M).map v.op).toFunctor
  have hcomp : Conjugate (F.map (S.liftTo w (OrderHom.const (Fin 1) (v.1.1 k)) y).hom ≫
        ((framedTurning X).sidePath S v he'' k ((framedSet X).map (restrictMap w
          (OrderHom.const (Fin 1) (w.1.1 (v.1.1 k))) (OrderHom.const (Fin 1) (v.1.1 k))
            OrderHom.id rfl).op y)))
      ((eqToHom (map_comp_obj v w _).symm ≫
          ((framedTurning X).sidePath S (v ≫ w) he'' k y) ≫
            eqToHom (map_comp_obj v w _)) ≫
        F.map (S.liftTo w (OrderHom.const (Fin 1) (v.1.1 k)) ((turnShift X).app _ y)).hom) :=
    ((framedTurning X).sidePath_comp S v w he'' k y).symm.trans
      ((Conjugate.eqToHom_comp _ _).symm.trans (Conjugate.of_eq (((Category.assoc _ _ _).trans
        (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _))).symm)))
  refine Conjugate.of_comp_right (F.mapIso (S.liftTo w (OrderHom.const (Fin 1) (v.1.1 k))
    ((turnShift X).app _ y))) ?_ (Conjugate.refl _)
  refine (((Conjugate.of_eq (Category.assoc _ _ _)).trans ((Conjugate.refl _).comp
    ((Conjugate.of_eq (F.map_comp _ _).symm).trans
      (Conjugate.map F (Conjugate.comp_eqToHom_inv_hom _ _ _)))))).trans ?_
  refine (Conjugate.of_eq ((framedTurning Y).sidePath_naturality σ β v he'' k x)).trans ?_
  refine ((Conjugate.map F (Conjugate.comp_eqToHom_inv_hom _ (S.paramVal_congr h)
    (S.liftTo w (OrderHom.const (Fin 1) (v.1.1 k)) y)).symm).comp
      ((sidePath_precomp g v he'' k x).trans ?_)).trans
    ((Conjugate.of_eq (congrArg (· ≫ _) (F.map_comp _ _))).trans
      ((Conjugate.of_eq (Category.assoc _ _ _)).trans
        (((Conjugate.refl _).comp hcomp).trans
          (Conjugate.of_eq (Category.assoc _ _ _).symm))))
  rw [h]
  exact Conjugate.refl _

/-- An endomorphism at a pushed section that fitted comparisons carry to one at a framed section on
a larger cell is conjugate to it by any isomorphism of the values. -/
theorem conj_of_fitted {M₀ : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{0, 0}} (η : M₀ ⟶ M)
    (ψ : PseudoSection (pictureSet (FramedPictureCell.incl.obj Y)) (indexed M₀))
    {S : PseudoSection (framedSet X) (indexed M)} (g : Y ⟶ X) (w : e' ⟶ e)
    (j : Fin (e'.cell.dim + 1))
    (x : (framedSet Y).obj (op (e'.param (OrderHom.const (Fin 1) j))))
    (y : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) (w.1.1 j)))))
    (h : (framedMap g).app _ x = (framedSet X).map (restrictMap w
      (OrderHom.const (Fin 1) (w.1.1 j)) (OrderHom.const (Fin 1) j) OrderHom.id rfl).op y)
    (hx : (eval (K := indexed M) x).IsEquivalence) {D : Type*} [Category D]
    (V : (indexed M).obj (op e') ⥤ D) {a : (indexed M₀).obj (op e')}
    (v : a ≅ ψ.paramVal (M := M₀) (OrderHom.const (Fin 1) j) ((framedInclusion Y).app _ x))
    {z : (indexed M).obj (op e)} (f : S.paramVal (OrderHom.const (Fin 1) (w.1.1 j)) y ≅ z)
    (u : (η.app (op (BoxCell.toIndex.obj e'))).toFunctor.obj a ≅
      ((indexed M).map w.op).toFunctor.obj z)
    (d : V.obj ((η.app (op (BoxCell.toIndex.obj e'))).toFunctor.obj a) ⟶
      V.obj ((η.app (op (BoxCell.toIndex.obj e'))).toFunctor.obj a))
    {d' : V.obj (((framedShift Y).obj ((postcomp (Functor.whiskerLeft BoxCell.toIndex.op η)).obj
        ψ)).paramVal (OrderHom.const (Fin 1) j) x) ⟶
      V.obj (((framedShift Y).obj ((postcomp (Functor.whiskerLeft BoxCell.toIndex.op η)).obj
        ψ)).paramVal (OrderHom.const (Fin 1) j) x)}
    {d'' : V.obj (((indexed M).map w.op).toFunctor.obj
        (S.paramVal (OrderHom.const (Fin 1) (w.1.1 j)) y)) ⟶
      V.obj (((indexed M).map w.op).toFunctor.obj
        (S.paramVal (OrderHom.const (Fin 1) (w.1.1 j)) y))}
    (hd : d ≫ V.map ((η.app (op (BoxCell.toIndex.obj e'))).toFunctor.map v.hom) =
      V.map ((η.app (op (BoxCell.toIndex.obj e'))).toFunctor.map v.hom) ≫ d')
    (hd' : ∀ β, d' ≫ V.map (fitted g w j β x y h) = V.map (fitted g w j β x y h) ≫ d'') :
    V.map u.inv ≫ d ≫ V.map u.hom =
      (V.mapIso (((indexed M).map w.op).toFunctor.mapIso f)).inv ≫ d'' ≫
        (V.mapIso (((indexed M).map w.op).toFunctor.mapIso f)).hom := by
  let F := (η.app (op (BoxCell.toIndex.obj e'))).toFunctor
  let W := ((indexed M).map w.op).toFunctor
  obtain ⟨β, hβ⟩ := (eval (K := indexed M) x).map_surjective
    (X := (framedShift Y).obj ((postcomp (Functor.whiskerLeft BoxCell.toIndex.op η)).obj ψ))
    (Y := (precomp (framedMap g)).obj S)
    (((F.mapIso v).inv ≫ u.hom) ≫ (W.mapIso f).inv ≫
      (S.liftTo w (OrderHom.const (Fin 1) j) y).hom ≫ eqToHom (S.paramVal_congr h).symm)
  have hΓ : fitted g w j β x y h = ((F.mapIso v).inv ≫ u.hom) ≫ (W.mapIso f).inv :=
    comp_cancel_of_eq hβ
  have hu : V.map u.hom = V.map (F.mapIso v).hom ≫ V.map (fitted g w j β x y h) ≫
      V.map (W.mapIso f).hom := by
    rw [hΓ, ← V.map_comp, ← V.map_comp]
    exact congrArg V.map (by simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
      Category.comp_id])
  change (V.mapIso u).inv ≫ d ≫ V.map u.hom = _
  rw [Iso.inv_comp_eq, Functor.mapIso_hom, hu]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hd)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (hd' β)).trans (Category.assoc _ _ _)))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc (V.mapIso (W.mapIso f)) _).symm

end PseudoSection

section Algebra

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The defect of morphisms between the factors of two products and an isomorphism between the
products. -/
def productDefect {l r o l' r' o' : C} (μ : l ⊗ r ≅ o) (μ' : l' ⊗ r' ≅ o') (a : l ⟶ l')
    (b : r ⟶ r') (c : o ≅ o') : o ⟶ o :=
  μ.inv ≫ (a ⊗ₘ b) ≫ μ'.hom ≫ c.inv

/-- The defect is natural. -/
theorem productDefect_comm {l r o l' r' o' m s p m' s' p' : C} {μ : l ⊗ r ≅ o}
    {μ' : l' ⊗ r' ≅ o'} {ν : m ⊗ s ≅ p} {ν' : m' ⊗ s' ≅ p'} {a : l ⟶ l'} {b : r ⟶ r'}
    {c : o ≅ o'} {a₂ : m ⟶ m'} {b₂ : s ⟶ s'} {c₂ : p ≅ p'} {fl : l ⟶ m} {fr : r ⟶ s}
    {fo : o ⟶ p} {fl' : l' ⟶ m'} {fr' : r' ⟶ s'} {fo' : o' ⟶ p'} (ha : a ≫ fl' = fl ≫ a₂)
    (hb : b ≫ fr' = fr ≫ b₂) (hc : c.hom ≫ fo' = fo ≫ c₂.hom)
    (hμ : μ.hom ≫ fo = (fl ⊗ₘ fr) ≫ ν.hom) (hμ' : μ'.hom ≫ fo' = (fl' ⊗ₘ fr') ≫ ν'.hom) :
    productDefect μ μ' a b c ≫ fo = fo ≫ productDefect ν ν' a₂ b₂ c₂ := by
  have hc' : c.inv ≫ fo = fo' ≫ c₂.inv := by
    rw [Iso.inv_comp_eq, reassoc_of% hc, Iso.hom_inv_id, Category.comp_id]
  have hμi : μ.inv ≫ (fl ⊗ₘ fr) = fo ≫ ν.inv := by
    rw [Iso.inv_comp_eq, reassoc_of% hμ, Iso.hom_inv_id, Category.comp_id]
  simp only [productDefect, Category.assoc, hc']
  rw [reassoc_of% hμ', tensorHom_comp_tensorHom_assoc, ha, hb,
    ← tensorHom_comp_tensorHom_assoc, reassoc_of% hμi]

/-- **Where the morphisms return to the first product the defect is that of the endomorphisms.** -/
theorem productDefect_of_returns {l r o l' r' o' : C} {μ : l ⊗ r ≅ o} {μ' : l' ⊗ r' ≅ o'}
    {a : l ⟶ l'} {b : r ⟶ r'} {c : o ≅ o'} {Rl : l' ⟶ l} {Rr : r' ⟶ r} {Ro : o' ⟶ o}
    {tl : l ⟶ l} {tr : r ⟶ r} {tc : o ≅ o} (hl : tl = a ≫ Rl) (hr : tr = b ≫ Rr)
    (ho : tc.hom = c.hom ≫ Ro) (hR : μ'.hom ≫ Ro = (Rl ⊗ₘ Rr) ≫ μ.hom) :
    productDefect μ μ' a b c = productDefect μ μ tl tr tc := by
  have hc : c.inv = Ro ≫ tc.inv := by
    rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ho]
  rw [productDefect, productDefect, hc, reassoc_of% hR, hl, hr,
    ← tensorHom_comp_tensorHom_assoc]

/-- The defect of a natural automorphism is the inverse followed by the comparison. -/
theorem productDefect_natIso {l r o : C} (μ : l ⊗ r ≅ o) (θ : 𝟭 C ≅ 𝟭 C) :
    productDefect μ μ (θ.hom.app l) (θ.hom.app r) (θ.app o) =
      θ.inv.app o ≫ μ.inv ≫ (θ.hom.app l ⊗ₘ θ.hom.app r) ≫ μ.hom := by
  have h := θ.inv.naturality (μ.inv ≫ (θ.hom.app l ⊗ₘ θ.hom.app r) ≫ μ.hom)
  simp only [Functor.id_obj, Functor.id_map, Category.assoc] at h ⊢
  exact h

/-- A monoidal functor carries defects to defects. -/
theorem productDefect_map {D : Type*} [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {l r o : C} (m : l ⊗ r ≅ o) (μ : F.obj l ⊗ F.obj r ≅ F.obj o)
    (hμ : μ.hom = Functor.LaxMonoidal.μ F l r ≫ F.map m.hom) (a : l ⟶ l) (b : r ⟶ r)
    (c : o ≅ o) :
    productDefect μ μ (F.map a) (F.map b) (F.mapIso c) = F.map (productDefect m m a b c) := by
  simp [productDefect, Iso.inv_comp_eq, hμ, ← Functor.map_comp,
    Functor.LaxMonoidal.μ_natural_assoc]

omit [MonoidalCategory C] in
/-- An endomorphism that an isomorphism carries to one read as a natural automorphism is read as
it. -/
theorem map_eq_natIso_of_square {D : Type*} [Category D] {V V' : D ⥤ C} (hV : V' = V)
    (θ : 𝟭 C ≅ 𝟭 C) {x y : D} (L : x ≅ y) {G : x ⟶ x} {P : y ⟶ y}
    (h : G ≫ L.hom = L.hom ≫ P) (hP : V'.map P = θ.hom.app (V'.obj y)) :
    V.map G = θ.hom.app (V.obj x) := by
  subst hV
  have hn := θ.hom.naturality (V'.map L.hom)
  simp only [Functor.id_obj, Functor.id_map] at hn
  rw [← cancel_mono (V'.map L.hom), ← V'.map_comp, h, V'.map_comp, hP, hn]

omit [MonoidalCategory C] in
/-- Endomorphisms conjugate by two steps of a square. -/
theorem conj_comm_of_square {x y x' y' : C} (A : x ≅ x') (B : y ≅ y') {f : x ⟶ y} {f' : x' ⟶ y'}
    {D : x ⟶ x} {D' : y ⟶ y} (hf : f ≫ B.hom = A.hom ≫ f') (h : D ≫ f = f ≫ D') :
    (A.inv ≫ D ≫ A.hom) ≫ f' = f' ≫ B.inv ≫ D' ≫ B.hom := by
  have hf' : f' ≫ B.inv = A.inv ≫ f := by
    rw [Iso.comp_inv_eq, Category.assoc, hf, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hf', Category.assoc, Category.assoc, ← hf, reassoc_of% h]

end Algebra

section Boxes

/-- An operator between two cells on some of the intervals of one. -/
def subBoxFactor (J : BoxCell) {k k' : Fin 3 → ℕ}
    {g : ∀ i, Fin (k i + 1) →o Fin (J.cell.len i + 1)} (hg : ∀ i, Function.Injective (g i))
    {g' : ∀ i, Fin (k' i + 1) →o Fin (J.cell.len i + 1)} (hg' : ∀ i, Function.Injective (g' i))
    (w : ∀ i, Fin (k i + 1) →o Fin (k' i + 1)) (hw : ∀ i j, g' i (w i j) = g i j) :
    subBox J g hg ⟶ subBox J g' hg' :=
  ⟨(OrderHom.id, w), fun i j s => by
    change (J.cell.I i).a (g' i (w i j)) (ExtSimplex.map OrderHom.id s) ≤ (J.cell.I i).a (g i j) s ∧
      (J.cell.I i).b (g i j) s ≤ (J.cell.I i).b (g' i (w i j)) (ExtSimplex.map OrderHom.id s)
    have e : ExtSimplex.map (OrderHom.id : Fin (J.cell.dim + 1) →o _) s = s := ExtSimplex.map_id s
    rw [hw]
    exact ⟨(congrArg ((J.cell.I i).a (g i j)) e).le, (congrArg ((J.cell.I i).b (g i j)) e).ge⟩⟩

variable {a b : Fin 3}

/-- The indices of an interval of gaps of a step of two. -/
def gapIndices (h : a < b) :
    ∀ i : Fin 3, Fin ((![1, 1, 1] : Fin 3 → ℕ) i + 1) →o Fin ((![2, 1, 1] : Fin 3 → ℕ) i + 1) :=
  Fin.cons (pairHom h.le) (Fin.cons OrderHom.id (Fin.cons OrderHom.id finZeroElim))

/-- They are distinct. -/
theorem gapIndices_injective (h : a < b) (i : Fin 3) : Function.Injective (gapIndices h i) := by
  fin_cases i
  · intro x y hxy
    change ![a, b] x = ![a, b] y at hxy
    fin_cases x <;> fin_cases y <;>
      first | rfl | exact absurd hxy h.ne | exact absurd hxy h.ne'
  · exact fun _ _ h => h
  · exact fun _ _ h => h

/-- The step over an interval of gaps. -/
abbrev gapOfStep (h : a < b) : BoxCell :=
  subBox (stepBox 2) (gapIndices h) (gapIndices_injective h)

/-- An interval of gaps of an end. -/
abbrev gapOfLevel (t : Fin 2) (h : a < b) : BoxCell :=
  subBox (stepBox 2) (fun i => (gapIndices h i).comp (levelIndices 1 t i)) fun i =>
    (gapIndices_injective h i).comp (levelIndices_injective 1 t i)

/-- The interval of gaps inside its step. -/
abbrev gapToStep (t : Fin 2) (h : a < b) : gapOfLevel t h ⟶ gapOfStep h :=
  subBoxFactor (stepBox 2) _ _ (levelIndices 1 t) fun _ _ => rfl

/-- The indices of an interval of gaps of an end. -/
def gapLevelIndices (h : a < b) :
    ∀ i : Fin 3, Fin ((![1, 1, 0] : Fin 3 → ℕ) i + 1) →o Fin ((![2, 1, 0] : Fin 3 → ℕ) i + 1) :=
  Fin.cons (pairHom h.le) (Fin.cons OrderHom.id (Fin.cons OrderHom.id finZeroElim))

/-- The interval of gaps inside its end. -/
abbrev gapToLevel (t : Fin 2) (h : a < b) : gapOfLevel t h ⟶ levelBox 2 t :=
  subBoxFactor (stepBox 2) _ _ (gapLevelIndices h) fun i j => by fin_cases i <;> rfl

/-- Both ways into the step of two agree. -/
theorem gapToLevel_comp (t : Fin 2) (h : a < b) :
    gapToLevel t h ≫ stepLevelOperator 2 t =
      gapToStep t h ≫ subBoxOperator (stepBox 2) (gapIndices h) (gapIndices_injective h) :=
  Subtype.ext (Prod.ext rfl (funext fun i => OrderHom.ext _ _ (funext fun j => by
    fin_cases i <;> rfl)))

/-- The interval inside its step keeps the indices of the gap. -/
theorem gapToStep_idx (t : Fin 2) (h : a < b) (i : Fin 3) (hi : i ≠ 2) (j) :
    ((gapToStep t h).1.2 i j : ℕ) = j := by
  fin_cases i <;> first | rfl | exact absurd rfl hi

/-- An interval of gaps has one gap. -/
theorem hasOneGap_gapOfLevel (t : Fin 2) (h : a < b) : HasOneGap (gapOfLevel t h) := fun i hi => by
  fin_cases i <;> first | rfl | exact absurd rfl hi

/-- So does the step over it. -/
theorem hasOneGap_gapOfStep (h : a < b) : HasOneGap (gapOfStep h) := fun i _ => by
  fin_cases i <;> rfl

end Boxes

/-- Paths seen through equal operators are conjugate. -/
theorem GapTurning.sidePath_congr {P : BoxCellᵒᵖ ⥤ Type} (T : GapTurning P)
    {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{0, 0}} (φ : PseudoSection P (indexed M))
    {e e' : BoxCell} {u u' : e' ⟶ e} (hu : u = u') (he' : HasOneGap e')
    (k : Fin (e'.cell.dim + 1)) {x : P.obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 k))))}
    {x' : P.obj (op (e.param (OrderHom.const (Fin 1) (u'.1.1 k))))} (hx : x ≍ x') :
    Conjugate (T.sidePath φ u he' k x) (T.sidePath φ u' he' k x') := by
  subst hu
  cases hx
  exact Conjugate.refl _

variable {E E₀ E₁ : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]
  [SmallCategory E₀] [MonoidalCategory E₀] [BraidedCategory E₀]
  [SmallCategory E₁] [MonoidalCategory E₁] [BraidedCategory E₁]
  {a b : Fin 3}

/-- The object of a grid on an interval of gaps. -/
abbrev gapValue (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] (t : Fin 2)
    (h : a < b) : (cellGroupoids E).obj (op (gapOfLevel t h)) ⥤ E :=
  gridDiagram.value (k := BoxCell.toIndex.op.obj (op (gapOfLevel t h))) (0 : Fin 1)
    (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))

/-- The morphism over an interval of gaps of an end of one between its restrictions. -/
def gapImage (t : Fin 2) (h : a < b) {w w' : (cellGroupoids E).obj (op (levelBox 2 t))}
    (f : ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj w ⟶
      ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj w') :
    (levelValue E t h.le).obj w ⟶ (levelValue E t h.le).obj w' :=
  (gapValue E t h).map f

/-- The isomorphism over an interval of gaps of an end of one between its restrictions. -/
def gapImageIso (t : Fin 2) (h : a < b) {w w' : (cellGroupoids E).obj (op (levelBox 2 t))}
    (f : ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj w ≅
      ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj w') :
    (levelValue E t h.le).obj w ≅ (levelValue E t h.le).obj w' :=
  (gapValue E t h).mapIso f

/-- It is that of the morphism. -/
theorem gapImageIso_hom (t : Fin 2) (h : a < b) {w w' : (cellGroupoids E).obj (op (levelBox 2 t))}
    (f : ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj w ≅
      ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj w') :
    (gapImageIso t h f).hom = gapImage t h f.hom :=
  rfl

/-- It is functorial. -/
theorem gapImage_comp (t : Fin 2) (h : a < b)
    {w w' w'' : (cellGroupoids E).obj (op (levelBox 2 t))}
    (f : ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj w ⟶
      ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj w')
    (g : ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj w' ⟶
      ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj w'') :
    gapImage t h (f ≫ g) = gapImage t h f ≫ gapImage t h g :=
  (gapValue E t h).map_comp f g

/-- At the restriction of a morphism it is the morphism over the interval. -/
theorem gapImage_map (t : Fin 2) (h : a < b) {w w' : (cellGroupoids E).obj (op (levelBox 2 t))}
    (f : w ⟶ w') :
    gapImage t h (((cellGroupoids E).map (gapToLevel t h).op).toFunctor.map f) =
      (levelValue E t h.le).map f :=
  rfl

/-- It commutes with braided functors. -/
theorem gapImage_gridDiagramMap (F : E₀ ⥤ E) [F.Braided] (t : Fin 2) (h : a < b)
    {w w' : (cellGroupoids E₀).obj (op (levelBox 2 t))}
    (f : ((cellGroupoids E₀).map (gapToLevel t h).op).toFunctor.obj w ⟶
      ((cellGroupoids E₀).map (gapToLevel t h).op).toFunctor.obj w') :
    gapImage (w := ((gridDiagramMap F).app _).toFunctor.obj w)
        (w' := ((gridDiagramMap F).app _).toFunctor.obj w') t h
        (((gridDiagramMap F).app _).toFunctor.map f) = F.map (gapImage t h f) :=
  rfl

/-- A morphism over an interval of gaps of a step of one between its restrictions. -/
def stepImage (t : Fin 2) (h : a < b) {z z' : (cellGroupoids E).obj (op (stepBox 2))}
    (f : ((cellGroupoids E).map (gapToLevel t h ≫ stepLevelOperator 2 t).op).toFunctor.obj z ≅
      ((cellGroupoids E).map (gapToLevel t h ≫ stepLevelOperator 2 t).op).toFunctor.obj z') :
    (levelValue E t h.le).obj (((cellGroupoids E).map (stepLevelOperator 2 t).op).toFunctor.obj z) ≅
      (levelValue E t h.le).obj
        (((cellGroupoids E).map (stepLevelOperator 2 t).op).toFunctor.obj z') :=
  (gapValue E t h).mapIso f

/-- A square over an interval of gaps with a restriction of a step is one of the values. -/
theorem gapImage_square (t : Fin 2) (h : a < b) {w w' : (cellGroupoids E).obj (op (levelBox 2 t))}
    {z z' : (cellGroupoids E).obj (op (stepBox 2))}
    (γ : w ⟶ ((cellGroupoids E).map (stepLevelOperator 2 t).op).toFunctor.obj z)
    (γ' : w' ⟶ ((cellGroupoids E).map (stepLevelOperator 2 t).op).toFunctor.obj z')
    (k : ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj w ≅
      ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj w')
    (f : ((cellGroupoids E).map (gapToLevel t h ≫ stepLevelOperator 2 t).op).toFunctor.obj z ≅
      ((cellGroupoids E).map (gapToLevel t h ≫ stepLevelOperator 2 t).op).toFunctor.obj z')
    {p : ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj
        (((cellGroupoids E).map (stepLevelOperator 2 t).op).toFunctor.obj z) =
      ((cellGroupoids E).map (gapToLevel t h ≫ stepLevelOperator 2 t).op).toFunctor.obj z}
    {q : ((cellGroupoids E).map (gapToLevel t h ≫ stepLevelOperator 2 t).op).toFunctor.obj z' =
      ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj
        (((cellGroupoids E).map (stepLevelOperator 2 t).op).toFunctor.obj z')}
    (hsq : Conjugate (k.hom ≫ ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.map γ')
      (((cellGroupoids E).map (gapToLevel t h).op).toFunctor.map γ ≫
        eqToHom p ≫ f.hom ≫ eqToHom q)) :
    gapImage t h k.hom ≫ (levelValue E t h.le).map γ' =
      (levelValue E t h.le).map γ ≫ (stepImage t h f).hom :=
  ((congrArg (gapImage t h k.hom ≫ ·) (gapImage_map t h γ').symm).trans
    ((gapValue E t h).map_comp _ _).symm).trans
      ((Conjugate.eq (Conjugate.map (gapValue E t h) (hsq.trans ((Conjugate.refl _).comp
        ((Conjugate.eqToHom_comp _ _).trans (Conjugate.comp_eqToHom _ _)))))).trans
          ((gapValue E t h).map_comp _ _))

/-- Restrictions of one morphism over a step commute with the steps. -/
theorem stepImage_comp_stepHom (h : a < b) {z z' : (cellGroupoids E).obj (op (stepBox 2))}
    (m : ((cellGroupoids E).map
        (subBoxOperator (stepBox 2) (gapIndices h) (gapIndices_injective h)).op).toFunctor.obj z ⟶
      ((cellGroupoids E).map
        (subBoxOperator (stepBox 2) (gapIndices h) (gapIndices_injective h)).op).toFunctor.obj z')
    {f₀ : ((cellGroupoids E).map (gapToLevel 0 h ≫ stepLevelOperator 2 0).op).toFunctor.obj z ≅
      ((cellGroupoids E).map (gapToLevel 0 h ≫ stepLevelOperator 2 0).op).toFunctor.obj z'}
    {f₁ : ((cellGroupoids E).map (gapToLevel 1 h ≫ stepLevelOperator 2 1).op).toFunctor.obj z ≅
      ((cellGroupoids E).map (gapToLevel 1 h ≫ stepLevelOperator 2 1).op).toFunctor.obj z'}
    (h₀ : Conjugate f₀.hom (((cellGroupoids E).map (gapToStep 0 h).op).toFunctor.map m))
    (h₁ : Conjugate f₁.hom (((cellGroupoids E).map (gapToStep 1 h).op).toFunctor.map m)) :
    (stepImage 0 h f₀).hom ≫ stepHom z' h.le = stepHom z h.le ≫ (stepImage 1 h f₁).hom := by
  have e₀ : (stepImage 0 h f₀).hom = _ := Conjugate.eq (Conjugate.map (gapValue E 0 h) h₀)
  have e₁ : (stepImage 1 h f₁).hom = _ := Conjugate.eq (Conjugate.map (gapValue E 1 h) h₁)
  rw [e₀, e₁]
  exact (gridDiagram.step_naturality m (0 : Fin 1) _ _).symm

/-- The product of the two gaps of an end. -/
abbrev levelProduct {t : Fin 2} (w : (cellGroupoids E).obj (op (levelBox 2 t))) :
    (levelValue E t (show (0 : Fin 3) ≤ 1 by decide)).obj w ⊗
        (levelValue E t (show (1 : Fin 3) ≤ 2 by decide)).obj w ≅
      (levelValue E t (Fin.zero_le (2 : Fin 3))).obj w :=
  ((Grid.row (Fin.zero_le (1 : Fin 2))).obj (w.of.obj (0 : Fin 1))).mul
    (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)

/-- It is natural in morphisms of grids. -/
theorem levelProduct_naturality {t : Fin 2} {w w' : (cellGroupoids E).obj (op (levelBox 2 t))}
    (f : w ⟶ w') :
    (levelProduct w).hom ≫ (levelValue E t (Fin.zero_le (2 : Fin 3))).map f =
      ((levelValue E t (show (0 : Fin 3) ≤ 1 by decide)).map f ⊗ₘ
        (levelValue E t (show (1 : Fin 3) ≤ 2 by decide)).map f) ≫ (levelProduct w').hom :=
  ((Grid.row (Fin.zero_le (1 : Fin 2))).map (f.iso.hom.app (0 : Fin 1))).mul_app _ _

/-- The steps commute with it. -/
theorem levelProduct_stepHom (z : (cellGroupoids E).obj (op (stepBox 2))) :
    (levelProduct (((cellGroupoids E).map (stepLevelOperator 2 0).op).toFunctor.obj z)).hom ≫
        stepHom z (Fin.zero_le (2 : Fin 3)) =
      (stepHom z (show (0 : Fin 3) ≤ 1 by decide) ⊗ₘ stepHom z (show (1 : Fin 3) ≤ 2 by decide)) ≫
        (levelProduct (((cellGroupoids E).map (stepLevelOperator 2 1).op).toFunctor.obj z)).hom :=
  ((Grid.row (Fin.zero_le (1 : Fin 2))).map
    (z.of.map (homOfLE (Fin.castSucc_le_succ (0 : Fin 1))))).mul_app _ _

/-- The failure to be multiplicative is natural in morphisms of grids. -/
theorem levelDefect_naturality (θ : 𝟭 E ≅ 𝟭 E) {t : Fin 2}
    {w w' : (cellGroupoids E).obj (op (levelBox 2 t))} (f : w ⟶ w') :
    levelDefect θ w ≫ (levelValue E t (Fin.zero_le (2 : Fin 3))).map f =
      (levelValue E t (Fin.zero_le (2 : Fin 3))).map f ≫ levelDefect θ w' := by
  let V := levelValue E t (Fin.zero_le (2 : Fin 3))
  have hd : ∀ w, levelDefect θ w = productDefect (levelProduct w) (levelProduct w)
      (θ.hom.app _) (θ.hom.app _) (θ.app (V.obj w)) := fun w =>
    (productDefect_natIso _ θ).symm
  rw [hd, hd]
  exact productDefect_comm (θ.hom.naturality _).symm (θ.hom.naturality _).symm
    (θ.hom.naturality _).symm (levelProduct_naturality f) (levelProduct_naturality f)

section Paths

/-- The defect of a family of isomorphisms over the intervals of gaps of two grids of an end. -/
def gapsDefect {t : Fin 2} {w w' : (cellGroupoids E).obj (op (levelBox 2 t))}
    (k : ∀ {a b : Fin 3} (h : a < b),
      (levelValue E t h.le).obj w ≅ (levelValue E t h.le).obj w') :
    (levelValue E t (Fin.zero_le (2 : Fin 3))).obj w ⟶
      (levelValue E t (Fin.zero_le (2 : Fin 3))).obj w :=
  productDefect (levelProduct w) (levelProduct w') (k (show (0 : Fin 3) < 1 by decide)).hom
    (k (show (1 : Fin 3) < 2 by decide)).hom (k (show (0 : Fin 3) < 2 by decide))

/-- It is natural in morphisms of grids. -/
theorem gapsDefect_comm {t : Fin 2} {w w' v v' : (cellGroupoids E).obj (op (levelBox 2 t))}
    (k : ∀ {a b : Fin 3} (h : a < b),
      (levelValue E t h.le).obj w ≅ (levelValue E t h.le).obj w')
    (k₂ : ∀ {a b : Fin 3} (h : a < b),
      (levelValue E t h.le).obj v ≅ (levelValue E t h.le).obj v') (γ : w ⟶ v) (γ' : w' ⟶ v')
    (hk : ∀ {a b : Fin 3} (h : a < b), (k h).hom ≫ (levelValue E t h.le).map γ' =
      (levelValue E t h.le).map γ ≫ (k₂ h).hom) :
    gapsDefect (fun h => k h) ≫ (levelValue E t (Fin.zero_le (2 : Fin 3))).map γ =
      (levelValue E t (Fin.zero_le (2 : Fin 3))).map γ ≫ gapsDefect (fun h => k₂ h) :=
  productDefect_comm (hk _) (hk _) (hk _) (levelProduct_naturality γ) (levelProduct_naturality γ')

/-- Where the isomorphisms return by one morphism it is the defect of the returning
endomorphisms. -/
theorem gapsDefect_of_returns {t : Fin 2} {w w' : (cellGroupoids E).obj (op (levelBox 2 t))}
    (k : ∀ {a b : Fin 3} (h : a < b),
      (levelValue E t h.le).obj w ≅ (levelValue E t h.le).obj w') (R : w' ⟶ w)
    (T : ∀ {a b : Fin 3} (h : a < b),
      (levelValue E t h.le).obj w ⟶ (levelValue E t h.le).obj w)
    (hT : ∀ {a b : Fin 3} (h : a < b), T h = (k h).hom ≫ (levelValue E t h.le).map R)
    {tc : (levelValue E t (Fin.zero_le (2 : Fin 3))).obj w ≅
      (levelValue E t (Fin.zero_le (2 : Fin 3))).obj w}
    (ho : tc.hom = T (show (0 : Fin 3) < 2 by decide)) :
    gapsDefect (fun h => k h) = productDefect (levelProduct w) (levelProduct w)
      (T (show (0 : Fin 3) < 1 by decide)) (T (show (1 : Fin 3) < 2 by decide)) tc :=
  productDefect_of_returns (hT _) (hT _) (ho.trans (hT _)) (levelProduct_naturality R)

/-- It commutes with the steps. -/
theorem gapsDefect_comp_stepHom (z z' : (cellGroupoids E).obj (op (stepBox 2)))
    (k₀ : ∀ {a b : Fin 3} (h : a < b),
      (levelValue E 0 h.le).obj
        (((cellGroupoids E).map (stepLevelOperator 2 0).op).toFunctor.obj z) ≅
        (levelValue E 0 h.le).obj
          (((cellGroupoids E).map (stepLevelOperator 2 0).op).toFunctor.obj z'))
    (k₁ : ∀ {a b : Fin 3} (h : a < b),
      (levelValue E 1 h.le).obj
        (((cellGroupoids E).map (stepLevelOperator 2 1).op).toFunctor.obj z) ≅
        (levelValue E 1 h.le).obj
          (((cellGroupoids E).map (stepLevelOperator 2 1).op).toFunctor.obj z'))
    (hk : ∀ {a b : Fin 3} (h : a < b),
      (k₀ h).hom ≫ stepHom z' h.le = stepHom z h.le ≫ (k₁ h).hom) :
    gapsDefect (fun h => k₀ h) ≫ stepHom z (Fin.zero_le (2 : Fin 3)) =
      stepHom z (Fin.zero_le (2 : Fin 3)) ≫ gapsDefect (fun h => k₁ h) :=
  productDefect_comm (hk _) (hk _) (hk _) (levelProduct_stepHom z) (levelProduct_stepHom z')

/-- An element over the point of an end. -/
abbrev levelElement (t : Fin 2) (P : BoxCellᵒᵖ ⥤ Type) : Type :=
  P.obj (op ((levelBox 2 t).param (OrderHom.const (Fin 1) (0 : Fin 1))))

/-- The value of a section at an element over the point of an end. -/
abbrev levelPoint {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{0, 0}} {P : BoxCellᵒᵖ ⥤ Type}
    (σ : PseudoSection P (indexed M)) {t : Fin 2} (x : levelElement t P) :
    (indexed M).obj (op (levelBox 2 t)) :=
  σ.paramVal (e := levelBox 2 t) (OrderHom.const (Fin 1) (0 : Fin 1)) x

/-- The path of the turn of a framed section on an interval of gaps of an end. -/
abbrev levelGapPath {X : FramedPictureCell}
    (σ : PseudoSection (framedSet X) (indexed (gridDiagram E))) {t : Fin 2} (h : a < b)
    (x : levelElement t (framedSet X)) :
    ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj (levelPoint σ x) ≅
      ((cellGroupoids E).map (gapToLevel t h).op).toFunctor.obj
        (levelPoint σ ((turnShift X).app _ x)) :=
  @asIso _ _ _ _ ((framedTurning X).sidePath σ (e := levelBox 2 t) (gapToLevel t h)
    (hasOneGap_gapOfLevel t h) (0 : Fin 1) x) (IsGroupoid.all_isIso _)

/-- The defect of a framed section on an end, at an element. -/
def framedDefect {X : FramedPictureCell}
    (σ : PseudoSection (framedSet X) (indexed (gridDiagram E))) (t : Fin 2)
    (x : levelElement t (framedSet X)) :
    (levelValue E t (Fin.zero_le (2 : Fin 3))).obj (levelPoint σ x) ⟶
      (levelValue E t (Fin.zero_le (2 : Fin 3))).obj (levelPoint σ x) :=
  gapsDefect (w' := levelPoint σ ((turnShift X).app _ x))
    fun h => gapImageIso t h (levelGapPath σ h x)

/-- The values of an interval of gaps are those of a cell of one point. -/
theorem gapValue_eq_squareValue (t : Fin 2) (h : a < b) :
    (squareValue E : (cellGroupoids E).obj (op (gapOfLevel t h)) ⥤ E) = gapValue E t h :=
  rfl

/-- The path of the turn on an interval of gaps of a twisted section, as the value of a point. -/
theorem IsTwisted.map_path_gapOfLevel {X : PictureCell} {θ : 𝟭 E₀ ≅ 𝟭 E₀}
    {ψ : PseudoSection (pictureSet X) (cellGroupoids E₀)} (hψ : IsTwisted θ ψ) (t : Fin 2)
    (h : a < b)
    (y : (pictureSet X).obj (op ((gapOfLevel t h).param (OrderHom.const (Fin 1) (0 : Fin 1))))) :
    (squareValue E₀ : (cellGroupoids E₀).obj (op (gapOfLevel t h)) ⥤ E₀).map
        ((pictureTurning X).path (M := gridDiagram E₀) ψ (hasOneGap_gapOfLevel t h) (0 : Fin 1)
          y).hom =
      θ.hom.app ((squareValue E₀ : (cellGroupoids E₀).obj (op (gapOfLevel t h)) ⥤ E₀).obj
        (PseudoSection.paramVal (M := gridDiagram E₀) (e := gapOfLevel t h) ψ
          (OrderHom.const (Fin 1) (0 : Fin 1)) y)) :=
  hψ.turnsAt (I := fun i => ((stepBox 2).cell.I i).reindex
    ((gapIndices h i).comp (levelIndices 1 t i))) (0 : Fin 1) y

/-- The path of the turn of a twisted section on an interval of gaps is the twist. -/
theorem IsTwisted.map_gapPath {X : PictureCell} {θ : 𝟭 E₀ ≅ 𝟭 E₀}
    {ψ : PseudoSection (pictureSet X) (cellGroupoids E₀)} (hψ : IsTwisted θ ψ) (t : Fin 2)
    (h : a < b) (x : levelElement t (pictureSet X)) :
    gapImage t h ((pictureTurning X).sidePath (M := gridDiagram E₀) (e := levelBox 2 t) ψ
        (gapToLevel t h) (hasOneGap_gapOfLevel t h) (0 : Fin 1) x) =
      θ.hom.app ((levelValue E₀ t h.le).obj (levelPoint (M := gridDiagram E₀) ψ x)) :=
  map_eq_natIso_of_square (gapValue_eq_squareValue t h) θ
    (PseudoSection.liftTo (M := gridDiagram E₀) (e := levelBox 2 t) ψ (gapToLevel t h)
      (OrderHom.const (Fin 1) (0 : Fin 1)) x)
    (Conjugate.eq ((pictureTurning X).sidePath_comp_liftTo (M := gridDiagram E₀) (e := levelBox 2 t)
      ψ (gapToLevel t h) (hasOneGap_gapOfLevel t h) (0 : Fin 1) x))
    (hψ.map_path_gapOfLevel t h _)

/-- Where the turns return by one morphism the defect is that of the returning endomorphisms. -/
theorem framedDefect_eq_of_returns {X : FramedPictureCell}
    (σ : PseudoSection (framedSet X) (indexed (gridDiagram E))) (t : Fin 2)
    (x : levelElement t (framedSet X))
    (R : levelPoint σ ((turnShift X).app _ x) ⟶ levelPoint σ x)
    (T : ∀ {a b : Fin 3} (h : a < b), (levelValue E t h.le).obj (levelPoint σ x) ⟶
      (levelValue E t h.le).obj (levelPoint σ x))
    (hT : ∀ {a b : Fin 3} (h : a < b),
      T h = gapImage t h (levelGapPath σ h x).hom ≫ (levelValue E t h.le).map R)
    {tc : (levelValue E t (Fin.zero_le (2 : Fin 3))).obj (levelPoint σ x) ≅
      (levelValue E t (Fin.zero_le (2 : Fin 3))).obj (levelPoint σ x)}
    (ho : tc.hom = T (show (0 : Fin 3) < 2 by decide)) :
    framedDefect σ t x = productDefect (levelProduct _) (levelProduct _)
      (T (show (0 : Fin 3) < 1 by decide)) (T (show (1 : Fin 3) < 2 by decide)) tc := by
  exact gapsDefect_of_returns (fun h => gapImageIso t h (levelGapPath σ h x)) R T
    (fun h => (hT h).trans (congrArg (· ≫ (levelValue E t h.le).map R)
      (gapImageIso_hom t h (levelGapPath σ h x)).symm)) ho

/-- A section pushed along a braided functor. -/
abbrev pushedSection (F : E₀ ⥤ E) [F.Braided] {X : FramedPictureCell}
    (ψ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (cellGroupoids E₀)) :
    PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (indexed (gridDiagram E)) :=
  (PseudoSection.postcomp (Functor.whiskerLeft BoxCell.toIndex.op (gridDiagramMap F))).obj ψ

/-- The twist over an interval of gaps of an end, in the image. -/
def twistImage (F : E₀ ⥤ E) [F.Braided] (θ : 𝟭 E₀ ≅ 𝟭 E₀) {t : Fin 2}
    (w : (cellGroupoids E₀).obj (op (levelBox 2 t))) (h : a ≤ b) :
    (levelValue E t h).obj (((gridDiagramMap F).app _).toFunctor.obj w) ⟶
      (levelValue E t h).obj (((gridDiagramMap F).app _).toFunctor.obj w) :=
  F.map (θ.hom.app ((levelValue E₀ t h).obj w))

/-- The transport back at the point of an end, between the values of the framed restriction. -/
abbrev levelReturn {X : FramedPictureCell}
    (σ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (indexed (gridDiagram E)))
    {t : Fin 2} (x : levelElement t (framedSet X)) :
    levelPoint ((framedShift X).obj σ) ((turnShift X).app _ x) ⟶
      levelPoint ((framedShift X).obj σ) x :=
  σ.turnReturn (e := levelBox 2 t) (0 : Fin 1) x

/-- A pushed twisted section turns on an interval of gaps by the image of the twist, which is the
framed path followed by the transport back. -/
theorem IsTwisted.map_framed_gapPath (F : E₀ ⥤ E) [F.Braided] {θ : 𝟭 E₀ ≅ 𝟭 E₀}
    {X : FramedPictureCell}
    {ψ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (cellGroupoids E₀)}
    (hψ : IsTwisted θ ψ) (t : Fin 2) (h : a < b) (x : levelElement t (framedSet X)) :
    twistImage F θ (levelPoint (M := gridDiagram E₀) ψ ((framedInclusion X).app _ x)) h.le =
      gapImage t h (levelGapPath ((framedShift X).obj (pushedSection F ψ)) h x).hom ≫
        (levelValue E t h.le).map (levelReturn (pushedSection F ψ) x) := by
  let R := levelReturn (pushedSection F ψ) x
  let k := (levelGapPath ((framedShift X).obj (pushedSection F ψ)) h x).hom
  have h₁ := GapTurning.sidePath_postcomp (pictureTurning _) (M := gridDiagram E₀)
    (e := levelBox 2 t) ψ (gridDiagramMap F) (gapToLevel t h) (hasOneGap_gapOfLevel t h)
      (0 : Fin 1) ((framedInclusion X).app _ x)
  have h₂ := (pushedSection F ψ).sidePath_pictureTurning (e := levelBox 2 t) (gapToLevel t h)
    (hasOneGap_gapOfLevel t h) (0 : Fin 1) x
  refine (congrArg F.map (hψ.map_gapPath t h _)).symm.trans
    ((gapImage_gridDiagramMap F t h _).symm.trans ?_)
  refine (congrArg (gapImage t h) ((Conjugate.eq h₁).symm.trans h₂)).trans ?_
  exact (gapImage_comp t h k _).trans (congrArg (gapImage t h k ≫ ·) (gapImage_map t h R))

/-- A monoidal functor carries the products of an end to those of the image. -/
theorem levelProduct_gridDiagramMap (F : E₀ ⥤ E) [F.Braided] {t : Fin 2}
    (w : (cellGroupoids E₀).obj (op (levelBox 2 t))) :
    (levelProduct (((gridDiagramMap F).app _).toFunctor.obj w)).hom =
      Functor.LaxMonoidal.μ F _ _ ≫ F.map (levelProduct w).hom :=
  rfl

/-- The twist over the union of the gaps of an end, in the image. -/
def twistImageIso (F : E₀ ⥤ E) [F.Braided] (θ : 𝟭 E₀ ≅ 𝟭 E₀) {t : Fin 2}
    (w : (cellGroupoids E₀).obj (op (levelBox 2 t))) :
    (levelValue E t (Fin.zero_le (2 : Fin 3))).obj (((gridDiagramMap F).app _).toFunctor.obj w) ≅
      (levelValue E t (Fin.zero_le (2 : Fin 3))).obj
        (((gridDiagramMap F).app _).toFunctor.obj w) :=
  F.mapIso (θ.app ((levelValue E₀ t (Fin.zero_le (2 : Fin 3))).obj w))

/-- It is that of the twist. -/
theorem twistImageIso_hom (F : E₀ ⥤ E) [F.Braided] (θ : 𝟭 E₀ ≅ 𝟭 E₀) {t : Fin 2}
    (w : (cellGroupoids E₀).obj (op (levelBox 2 t))) :
    (twistImageIso F θ w).hom = twistImage F θ w (Fin.zero_le (2 : Fin 3)) :=
  rfl

/-- A braided functor carries the failure to be multiplicative to the defect of the images. -/
theorem map_levelDefect (F : E₀ ⥤ E) [F.Braided] (θ : 𝟭 E₀ ≅ 𝟭 E₀) {t : Fin 2}
    (w : (cellGroupoids E₀).obj (op (levelBox 2 t))) :
    productDefect (levelProduct (((gridDiagramMap F).app _).toFunctor.obj w))
        (levelProduct (((gridDiagramMap F).app _).toFunctor.obj w))
        (twistImage F θ w (show (0 : Fin 3) ≤ 1 by decide))
        (twistImage F θ w (show (1 : Fin 3) ≤ 2 by decide)) (twistImageIso F θ w) =
      F.map (levelDefect θ w) :=
  (productDefect_map F (levelProduct w) _ (levelProduct_gridDiagramMap F w) _ _ _).trans
    (congrArg F.map (productDefect_natIso _ θ))

/-- **In a pushed twisted section the defect is the failure of the twist to be multiplicative.** -/
theorem framedDefect_twisted (F : E₀ ⥤ E) [F.Braided] {θ : 𝟭 E₀ ≅ 𝟭 E₀} {X : FramedPictureCell}
    {ψ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (cellGroupoids E₀)}
    (hψ : IsTwisted θ ψ) (t : Fin 2) (x : levelElement t (framedSet X)) :
    framedDefect ((framedShift X).obj (pushedSection F ψ)) t x =
      F.map (levelDefect θ (levelPoint (M := gridDiagram E₀) ψ
        ((framedInclusion X).app _ x))) := by
  let w := levelPoint (M := gridDiagram E₀) ψ ((framedInclusion X).app _ x)
  refine (framedDefect_eq_of_returns ((framedShift X).obj (pushedSection F ψ)) t x
    (levelReturn (pushedSection F ψ) x)
    (fun {a b} h => twistImage F θ w h.le) (fun {a b} h => hψ.map_framed_gapPath F t h x)
      (tc := twistImageIso F θ w) (twistImageIso_hom F θ w)).trans ?_
  exact map_levelDefect F θ w

/-- The path of the turn of a framed section on a step over an interval of gaps of an end. -/
abbrev stepGapPath (S : PseudoSection (framedSet (BoxCell.toFramed.obj (stepBox 2)))
    (indexed (gridDiagram E))) (t : Fin 2) (h : a < b) :
    ((cellGroupoids E).map (gapToLevel t h ≫ stepLevelOperator 2 t).op).toFunctor.obj
        (S.paramVal (e := stepBox 2) (OrderHom.const (Fin 1) (0 : Fin 1))
          (cellPicture (stepBox 2))) ≅
      ((cellGroupoids E).map (gapToLevel t h ≫ stepLevelOperator 2 t).op).toFunctor.obj
        (S.paramVal (e := stepBox 2) (OrderHom.const (Fin 1) (0 : Fin 1))
          ((turnShift _).app _ (cellPicture (stepBox 2)))) :=
  @asIso _ _ _ _ ((framedTurning _).sidePath S (e := stepBox 2)
    (gapToLevel t h ≫ stepLevelOperator 2 t) (hasOneGap_gapOfLevel t h) (0 : Fin 1)
      (cellPicture (stepBox 2))) (IsGroupoid.all_isIso _)

/-- The defect of a framed section on a step at one of its ends. -/
def endDefect (S : PseudoSection (framedSet (BoxCell.toFramed.obj (stepBox 2)))
    (indexed (gridDiagram E))) (t : Fin 2) :
    (levelValue E t (Fin.zero_le (2 : Fin 3))).obj
        (((cellGroupoids E).map (stepLevelOperator 2 t).op).toFunctor.obj
          (S.paramVal (e := stepBox 2) (OrderHom.const (Fin 1) (0 : Fin 1))
            (cellPicture (stepBox 2)))) ⟶
      (levelValue E t (Fin.zero_le (2 : Fin 3))).obj
        (((cellGroupoids E).map (stepLevelOperator 2 t).op).toFunctor.obj
          (S.paramVal (e := stepBox 2) (OrderHom.const (Fin 1) (0 : Fin 1))
            (cellPicture (stepBox 2)))) :=
  gapsDefect fun h => stepImage t h (stepGapPath S t h)

/-- **A framed section fitted to one on a step has the defect of the end.** -/
theorem framedDefect_comp_fitted {X : FramedPictureCell}
    {σ : PseudoSection (framedSet X) (indexed (gridDiagram E))}
    {S : PseudoSection (framedSet (BoxCell.toFramed.obj (stepBox 2))) (indexed (gridDiagram E))}
    (g : X ⟶ BoxCell.toFramed.obj (stepBox 2)) (t : Fin 2)
    (β : σ ⟶ (PseudoSection.precomp (framedMap g)).obj S) (x : levelElement t (framedSet X))
    (h : (framedMap g).app _ x = (framedSet _).map (restrictMap (stepLevelOperator 2 t)
      (OrderHom.const (Fin 1) (0 : Fin 1)) (OrderHom.const (Fin 1) (0 : Fin 1))
        OrderHom.id rfl).op (cellPicture (stepBox 2))) :
    let Γ := (levelValue E t (Fin.zero_le (2 : Fin 3))).map
      (PseudoSection.fitted g (stepLevelOperator 2 t) (0 : Fin 1) β x (cellPicture (stepBox 2)) h)
    framedDefect σ t x ≫ Γ = Γ ≫ endDefect S t := by
  intro Γ
  let y := cellPicture (stepBox 2)
  let γ := PseudoSection.fitted g (stepLevelOperator 2 t) (0 : Fin 1) β x y h
  let γ' := PseudoSection.fitted g (stepLevelOperator 2 t) (0 : Fin 1) β ((turnShift X).app _ x)
    ((turnShift _).app _ y) (PseudoSection.fitted_shift g (stepLevelOperator 2 t) (0 : Fin 1) h)
  have hp : ∀ {a b : Fin 3} (hab : a < b),
      gapImage t hab (levelGapPath σ hab x).hom ≫ (levelValue E t hab.le).map γ' =
      (levelValue E t hab.le).map γ ≫ (stepImage t hab (stepGapPath S t hab)).hom :=
    fun {a b} hab => gapImage_square t hab γ γ' _ _
      (PseudoSection.sidePath_transfer g (gapToLevel t hab) (stepLevelOperator 2 t)
        (hasOneGap_gapOfLevel t hab) (0 : Fin 1) β x y h)
  exact gapsDefect_comm (fun h => gapImageIso t h (levelGapPath σ h x))
    (fun h => stepImage t h (stepGapPath S t h)) γ γ' hp

/-- The path on an interval of gaps of an end of a step restricts that of the step over it. -/
theorem conjugate_stepGapPath (S : PseudoSection (framedSet (BoxCell.toFramed.obj (stepBox 2)))
    (indexed (gridDiagram E))) (t : Fin 2) (h : a < b) :
    Conjugate (stepGapPath S t h).hom
      (((cellGroupoids E).map (gapToStep t h).op).toFunctor.map ((framedTurning _).sidePath S
        (e := stepBox 2) (subBoxOperator (stepBox 2) (gapIndices h) (gapIndices_injective h))
          (hasOneGap_gapOfStep h) (0 : Fin 1) (cellPicture (stepBox 2)))) := by
  refine ((framedTurning _).sidePath_congr S (gapToLevel_comp t h)
    (hasOneGap_gapOfLevel t h) (0 : Fin 1) (x' := cellPicture (stepBox 2)) HEq.rfl).trans ?_
  exact ((framedTurning _).map_sidePath S (gapToStep t h)
    (subBoxOperator (stepBox 2) (gapIndices h) (gapIndices_injective h)) (hasOneGap_gapOfLevel t h)
    (hasOneGap_gapOfStep h) (0 : Fin 1) (gapToStep_idx t h) (cellPicture (stepBox 2))).symm

/-- Their values commute with the steps. -/
theorem stepImage_stepGapPath_comp_stepHom
    (S : PseudoSection (framedSet (BoxCell.toFramed.obj (stepBox 2))) (indexed (gridDiagram E)))
    (h : a < b) :
    (stepImage 0 h (stepGapPath S 0 h)).hom ≫
        stepHom (S.paramVal (e := stepBox 2) (OrderHom.const (Fin 1) (0 : Fin 1))
          ((turnShift _).app _ (cellPicture (stepBox 2)))) h.le =
      stepHom (S.paramVal (e := stepBox 2) (OrderHom.const (Fin 1) (0 : Fin 1))
          (cellPicture (stepBox 2))) h.le ≫
        (stepImage 1 h (stepGapPath S 1 h)).hom :=
  stepImage_comp_stepHom h
    (z := S.paramVal (e := stepBox 2) (OrderHom.const (Fin 1) (0 : Fin 1))
      (cellPicture (stepBox 2)))
    (z' := S.paramVal (e := stepBox 2) (OrderHom.const (Fin 1) (0 : Fin 1))
      ((turnShift _).app _ (cellPicture (stepBox 2))))
    _ (conjugate_stepGapPath S 0 h) (conjugate_stepGapPath S 1 h)

/-- **The defects at the two ends commute with the step.** -/
theorem endDefect_comp_stepHom (S : PseudoSection (framedSet (BoxCell.toFramed.obj (stepBox 2)))
    (indexed (gridDiagram E))) :
    let f := stepHom (S.paramVal (e := stepBox 2) (OrderHom.const (Fin 1) (0 : Fin 1))
      (cellPicture (stepBox 2))) (Fin.zero_le (2 : Fin 3))
    endDefect S 0 ≫ f = f ≫ endDefect S 1 :=
  gapsDefect_comp_stepHom _ _
    (fun h => stepImage 0 h (stepGapPath S 0 h)) (fun h => stepImage 1 h (stepGapPath S 1 h))
    (fun h => stepImage_stepGapPath_comp_stepHom S h)

end Paths

variable (hc : ∀ J : BoxCell, HasCalculusAt (gridDelooping E) J)
  {F₀ : E₀ ⥤ E} [F₀.Braided] {F₁ : E₁ ⥤ E} [F₁.Braided] {θ₀ : 𝟭 E₀ ≅ 𝟭 E₀} {θ₁ : 𝟭 E₁ ≅ 𝟭 E₁}
include hc

/-- Twisted sections restricted to framed pictures fit a framed section on a step: their failure
to be multiplicative is the defect of the end. -/
theorem levelValue_conj_levelDefect {z : (cellGroupoids E).obj (op (stepBox 2))}
    {S : PseudoSection (framedSet (BoxCell.toFramed.obj (stepBox 2))) (indexed (gridDiagram E))}
    (w : S.paramVal (e := stepBox 2) (OrderHom.const (Fin 1) 0) (cellPicture (stepBox 2)) ≅ z)
    (t : Fin 2)
    {θ : 𝟭 E₀ ≅ 𝟭 E₀} (ψ : TwistedSection θ (BoxCell.toPicture.obj (levelBox 2 t)))
    (e : ((gridDiagramMap F₀).app _).toFunctor.obj ((TwistedSection.value θ (𝟙 _)).obj ψ) ≅
      ((cellGroupoids E).map (stepLevelOperator 2 t).op).toFunctor.obj z) :
    let V := levelValue E t (Fin.zero_le (2 : Fin 3))
    let A := V.mapIso (((cellGroupoids E).map (stepLevelOperator 2 t).op).toFunctor.mapIso w)
    V.map e.inv ≫ F₀.map (levelDefect θ ((TwistedSection.value θ (𝟙 _)).obj ψ)) ≫ V.map e.hom =
      A.inv ≫ endDefect S t ≫ A.hom := by
  intro V A
  let L := levelBox 2 t
  let X := BoxCell.toFramed.obj L
  let η := gridDiagramMap F₀
  let q : (framedSet X).obj (op L) := ULift.up (𝟙 (op X))
  let x := cellPicture L
  have hx : vertexOf ((framedInclusion X).app _ q) (0 : Fin 1) = (framedInclusion X).app _ x :=
    map_natTrans_app (framedInclusion X) _ q
  let v : (ψ.obj).val (M := gridDiagram E₀) ((framedInclusion X).app _ q) ≅
      levelPoint (M := gridDiagram E₀) ψ.obj ((framedInclusion X).app _ x) :=
    PseudoSection.vertexLift (M := gridDiagram E₀) ψ.obj ((framedInclusion X).app _ q) 0 ≪≫
      eqToIso (PseudoSection.paramVal_congr (M := gridDiagram E₀) ψ.obj hx)
  have := isEquivalence_eval_of_hasCalculusAt (hc L)
  have : (PseudoSection.eval (K := indexed (gridDiagram E)) x).IsEquivalence :=
    isEquivalence_eval_vertexOf (M := gridDiagram E) (P := framedSet X) q 0
  refine PseudoSection.conj_of_fitted η ψ.obj (BoxCell.toFramed.map (stepLevelOperator 2 t))
    (stepLevelOperator 2 t) (0 : Fin 1) x (cellPicture (stepBox 2))
    (framedMap_cellPicture (stepLevelOperator 2 t)) this V v w e _ ?_
    (fun β => framedDefect_comp_fitted _ t β x _)
  exact ((F₀.map_comp _ _).symm.trans
    ((congrArg F₀.map (levelDefect_naturality θ v.hom)).trans (F₀.map_comp _ _))).trans
      (congrArg (_ ≫ ·) (framedDefect_twisted F₀ ψ.property t x).symm)

/-- **The failures of twists to be multiplicative are natural in steps.**  The ends of a step are
the images of sections that turn by twists. -/
theorem step_twist_defect (z : (cellGroupoids E).obj (op (stepBox 2)))
    (ψ₀ : TwistedSection θ₀ (BoxCell.toPicture.obj (levelBox 2 0)))
    (ψ₁ : TwistedSection θ₁ (BoxCell.toPicture.obj (levelBox 2 1)))
    (e₀ : ((gridDiagramMap F₀).app _).toFunctor.obj ((TwistedSection.value θ₀ (𝟙 _)).obj ψ₀) ≅
      ((cellGroupoids E).map (stepLevelOperator 2 0).op).toFunctor.obj z)
    (e₁ : ((gridDiagramMap F₁).app _).toFunctor.obj ((TwistedSection.value θ₁ (𝟙 _)).obj ψ₁) ≅
      ((cellGroupoids E).map (stepLevelOperator 2 1).op).toFunctor.obj z) :
    let h : (0 : Fin 3) ≤ 2 := Fin.zero_le _
    ((levelValue E 0 h).map e₀.inv ≫
        F₀.map (levelDefect θ₀ ((TwistedSection.value θ₀ (𝟙 _)).obj ψ₀)) ≫
          (levelValue E 0 h).map e₀.hom) ≫ stepHom z h =
      stepHom z h ≫ (levelValue E 1 h).map e₁.inv ≫
        F₁.map (levelDefect θ₁ ((TwistedSection.value θ₁ (𝟙 _)).obj ψ₁)) ≫
          (levelValue E 1 h).map e₁.hom := by
  intro h
  have := isEquivalence_eval_of_hasCalculusAt (hc (stepBox 2))
  have := isEquivalence_eval_vertexOf (M := gridDiagram E)
    (P := framedSet (BoxCell.toFramed.obj (stepBox 2))) (e := stepBox 2) (ULift.up (𝟙 _)) 0
  let ev := PseudoSection.eval (K := indexed (gridDiagram E)) (cellPicture (stepBox 2))
  let S := ev.objPreimage z
  let w := ev.objObjPreimageIso z
  rw [levelValue_conj_levelDefect hc w 0 ψ₀ e₀, levelValue_conj_levelDefect hc w 1 ψ₁ e₁]
  exact conj_comm_of_square _ _ (gridDiagram.step_naturality w.hom (0 : Fin 1) h _)
    (endDefect_comp_stepHom S)

end HigherFusion

end
