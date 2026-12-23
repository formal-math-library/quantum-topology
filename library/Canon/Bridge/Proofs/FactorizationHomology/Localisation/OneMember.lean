/-
Isomorphisms of morphisms of families with one member and their natural isomorphisms.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.EdgeCocone
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Unary
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Restriction

/-!
# Cocones of families with one member

A morphism between families with one member is a functor between the members.

* `memb`, `membCell`, `membTri`: the functor of a morphism, the natural isomorphism of an
  isomorphism and that of an isomorphism to a composite.
* `membTri_cocycle`, `membTri_natural_iff`: the equations of cocones read on the members.
* `membLift`: natural isomorphisms lift to the morphisms.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

universe w

variable {k : Type w} [CommRing k] {X Y Z : PrOp.Fam.{w} k} {A B D : Pr.{w, w, w + 1} k}

/-- The functor between the members of a morphism of families with one member. -/
abbrev memb (eX : X = single A) (eY : Y = single B) (f : X ⟶ Y) : A.carrier ⥤ B.carrier :=
  (oneIncl eX ⋙ Hom.functor f) ⋙ oneEval eY

theorem memb_of_heq (eX : X = single A) (eY : Y = single B) {f : X ⟶ Y}
    {Φ : A.carrier ⥤ B.carrier} {hΦ : Φ.Additive ∧ Φ.Linear k ∧ PreservesColimitsOfSize.{w, w} Φ}
    (h : f ≍ Hom.ofFunctor Φ hΦ) : memb eX eY f = Φ := by
  subst eX eY
  obtain rfl := eq_of_heq h
  rfl

theorem exists_oneIncl_obj (eX : X = single A) (x : X.total) :
    ∃ y, x = (oneIncl eX).obj y := by
  subst eX
  exact ⟨x (0 : Fin 1),
    funext fun j => by obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _; rfl⟩

/-- The natural isomorphism of an isomorphism. -/
def membCell (eX : X = single A) (eY : Y = single B) {f g : X ⟶ Y} (c : f ⟶ g) :
    memb eX eY f ≅ memb eX eY g :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (oneIncl eX) c.1) (oneEval eY)

theorem membCell_app (eX : X = single A) (eY : Y = single B) {f g : X ⟶ Y} (c : f ⟶ g)
    (y : A.carrier) :
    (membCell eX eY c).hom.app y = (oneEval eY).map (cellApp c ((oneIncl eX).obj y)) :=
  rfl

theorem membCell_injective (eX : X = single A) (eY : Y = single B) {f g : X ⟶ Y} {c c' : f ⟶ g}
    (h : ∀ y, (membCell eX eY c).hom.app y = (membCell eX eY c').hom.app y) : c = c' := by
  refine cell_ext fun x => ?_
  obtain ⟨y, rfl⟩ := exists_oneIncl_obj eX x
  subst eX eY
  exact funext fun i => by obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _; exact h y

theorem index_congr_of_isUnaryHom (eY : Y = single B) {f g : X ⟶ Y} (hf : IsUnaryHom f)
    (hg : IsUnaryHom g) : f.1.1 = g.1.1 := by
  subst eY
  refine funext fun o => ?_
  cases o with
  | none => exact f.2.1.trans g.2.1.symm
  | some i =>
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
    obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 (hg i)
    exact hj.trans ((congrArg some (Subsingleton.elim (α := Fin 1) _ _)).trans hj'.symm)

/-- The isomorphism of morphisms of a natural isomorphism of their functors of members. -/
def membLift (eX : X = single A) (eY : Y = single B) {f g : X ⟶ Y} (hf : IsUnaryHom f)
    (hg : IsUnaryHom g) (θ : memb eX eY f ≅ memb eX eY g) : f ⟶ g := by
  subst eX eY
  exact
    ⟨eqToIso (congrArg (fun Φ => Φ ⋙ Hom.functor f) (eval_comp_pi' A)).symm ≪≫
        NatIso.ofComponents
          (fun x => Pi.isoMk (Fin.cases (θ.app (x (0 : Fin 1))) fun i => i.elim0))
          (fun {x x'} u => funext fun i => by
            obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
            exact θ.hom.naturality (u (0 : Fin 1))) ≪≫
        eqToIso (congrArg (fun Φ => Φ ⋙ Hom.functor g) (eval_comp_pi' A)),
      index_congr_of_isUnaryHom rfl hf hg⟩

theorem membCell_membLift (eX : X = single A) (eY : Y = single B) {f g : X ⟶ Y}
    (hf : IsUnaryHom f) (hg : IsUnaryHom g) (θ : memb eX eY f ≅ memb eX eY g) (y : A.carrier) :
    (membCell eX eY (membLift eX eY hf hg θ)).hom.app y = θ.hom.app y := by
  subst eX eY
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _))
  refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) rfl ?_)
  all_goals
    simp only [eqToIso.hom, eqToHom_app]
    exact eqToHom_apply _ _

theorem membTriComp_eq (eX : X = single A) (eY : Y = single B) (eZ : Z = single D) (f : X ⟶ Y)
    (g : Y ⟶ Z) : memb eX eZ (f ≫ g) = memb eX eY f ⋙ memb eY eZ g :=
  congrArg (fun Φ => ((oneIncl eX ⋙ Hom.functor f) ⋙ Φ) ⋙ Hom.functor g ⋙ oneEval eZ)
    (oneEval_comp_oneIncl eY).symm

/-- The natural isomorphism of an isomorphism to a composite. -/
def membTri (eX : X = single A) (eY : Y = single B) (eZ : Z = single D) {f : X ⟶ Y}
    {Φ : A.carrier ⥤ B.carrier} (he : memb eX eY f = Φ) {g : Y ⟶ Z} {h : X ⟶ Z}
    (a : h ⟶ f ≫ g) : memb eX eZ h ≅ Φ ⋙ memb eY eZ g :=
  membCell eX eZ a ≪≫
    eqToIso ((membTriComp_eq eX eY eZ f g).trans (congrArg (· ⋙ memb eY eZ g) he))

theorem membTri_app (eX : X = single A) (eY : Y = single B) (eZ : Z = single D) {f : X ⟶ Y}
    {Φ : A.carrier ⥤ B.carrier} (he : memb eX eY f = Φ) {g : Y ⟶ Z} {h : X ⟶ Z}
    (a : h ⟶ f ≫ g) (y : A.carrier) :
    (membTri eX eY eZ he a).hom.app y = (membCell eX eZ a).hom.app y ≫
      eqToHom (Functor.congr_obj
        ((membTriComp_eq eX eY eZ f g).trans (congrArg (· ⋙ memb eY eZ g) he)) y) := by
  refine congrArg₂ (· ≫ ·) rfl ?_
  rw [eqToIso.hom, eqToHom_app]

/-- The equation of a cocone at a triangle, read on the members. -/
theorem membTri_cocycle {W : PrOp.Fam.{w} k} {E : Pr.{w, w, w + 1} k} (eX : X = single A)
    (eY : Y = single B) (eZ : Z = single D) (eW : W = single E) {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (t : h ⟶ f ≫ g) {Φ : A.carrier ⥤ B.carrier} {Ψ : B.carrier ⥤ D.carrier}
    {Χ : A.carrier ⥤ D.carrier} (hΦ : IsCocontinuousLinear Φ) (hΨ : IsCocontinuousLinear Ψ)
    (hΧ : IsCocontinuousLinear Χ) (τ : Χ ≅ Φ ⋙ Ψ)
    (ht : (⟨X, Y, Z, f, g, h, t⟩ : Tri k) = ⟨single A, single B, single D, Hom.ofFunctor Φ hΦ,
      Hom.ofFunctor Ψ hΨ, Hom.ofFunctor Χ hΧ, compCell hΧ hΦ hΨ τ⟩)
    (hf : memb eX eY f = Φ) (hg : memb eY eZ g = Ψ) (hh : memb eX eZ h = Χ)
    {lX : X ⟶ W} {lY : Y ⟶ W} {lZ : Z ⟶ W} (c₀₁ : lX ⟶ f ≫ lY) (c₁₂ : lY ⟶ g ≫ lZ)
    (c₀₂ : lX ⟶ h ≫ lZ)
    (H : ∀ x, cellApp c₀₁ x ≫ cellApp c₁₂ ((Hom.functor f).obj x) =
      cellApp c₀₂ x ≫ (Hom.functor lZ).map (cellApp t x)) (y : A.carrier) :
    (membTri eX eY eW hf c₀₁).hom.app y ≫ (membTri eY eZ eW hg c₁₂).hom.app (Φ.obj y) =
      (membTri eX eZ eW hh c₀₂).hom.app y ≫ (memb eZ eW lZ).map (τ.hom.app y) := by
  subst eX eY eZ eW
  simp only [Tri.mk.injEq, heq_eq_eq, true_and] at ht
  obtain ⟨rfl, rfl, rfl, ht⟩ := ht
  obtain rfl := eq_of_heq ht
  refine (congrArg₂ (· ≫ ·) ((membTri_app _ _ _ _ c₀₁ y).trans (Category.comp_id _))
    ((membTri_app _ _ _ _ c₁₂ _).trans (Category.comp_id _))).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _)
    ((membTri_app _ _ _ _ c₀₂ y).trans (Category.comp_id _))).symm
  exact congrFun (H ((oneIncl rfl).obj y)) (0 : Fin 1)

/-- Components at equal families. -/
theorem cellApp_congr_apply {f g : single A ⟶ single B} (c : f ⟶ g) {x x' : (single A).total}
    (h : x = x') :
    cellApp c x (0 : Fin 1) ≫
        eqToHom (congrArg (fun z => (Hom.functor g).obj z (0 : Fin 1)) h) =
      eqToHom (congrArg (fun z => (Hom.functor f).obj z (0 : Fin 1)) h) ≫
        cellApp c x' (0 : Fin 1) := by
  subst h
  simp

/-- The equation of an isomorphism of cocones at an edge, read on the members. -/
theorem membTri_natural_iff (eX : X = single A) (eY : Y = single B) (eZ : Z = single D)
    {f : X ⟶ Y} {Φ : A.carrier ⥤ B.carrier} (hf : memb eX eY f = Φ) {lX lX' : X ⟶ Z}
    {lY lY' : Y ⟶ Z} (c : lX ⟶ f ≫ lY) (c' : lX' ⟶ f ≫ lY') (m₀ : lX ⟶ lX') (m₁ : lY ⟶ lY') :
    (∀ x, cellApp m₀ x ≫ cellApp c' x = cellApp c x ≫ cellApp m₁ ((Hom.functor f).obj x)) ↔
      ∀ y, (membCell eX eZ m₀).hom.app y ≫ (membTri eX eY eZ hf c').hom.app y =
        (membTri eX eY eZ hf c).hom.app y ≫ (membCell eY eZ m₁).hom.app (Φ.obj y) := by
  subst eX eY eZ hf
  have e : ∀ y, (Hom.functor f).obj ((oneIncl rfl).obj y) =
      (oneIncl rfl).obj ((memb rfl rfl f).obj y) := fun y =>
    (Functor.congr_obj (oneEval_comp_oneIncl (rfl : single B = single B)) _).symm
  have key : ∀ y, (membCell rfl rfl m₀).hom.app y ≫ (membTri rfl rfl rfl rfl c').hom.app y =
        (membTri rfl rfl rfl rfl c).hom.app y ≫
          (membCell rfl rfl m₁).hom.app ((memb rfl rfl f).obj y) ↔
      cellApp m₀ ((oneIncl rfl).obj y) (0 : Fin 1) ≫ cellApp c' ((oneIncl rfl).obj y) (0 : Fin 1) =
        cellApp c ((oneIncl rfl).obj y) (0 : Fin 1) ≫
          cellApp m₁ ((Hom.functor f).obj ((oneIncl rfl).obj y)) (0 : Fin 1) := fun y => by
    rw [membTri_app, membTri_app, Category.assoc]
    refine Iff.trans (Eq.congr (Category.assoc _ _ _).symm
      ((congrArg (_ ≫ ·) (cellApp_congr_apply m₁ (e y)).symm).trans
        (Category.assoc _ _ _).symm)) ?_
    exact cancel_mono _
  exact ⟨fun H y => (key y).2 (congrFun (H _) (0 : Fin 1)), fun H x => by
    obtain ⟨y, rfl⟩ := exists_oneIncl_obj (rfl : single A = single A) x
    exact funext fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      exact (key y).1 (H y)⟩

theorem membTri_whiskerRight (eX : X = single A) (eY : Y = single B) (eZ : Z = single D)
    {W : PrOp.Fam.{w} k} {E : Pr.{w, w, w + 1} k} (eW : W = single E) {f : X ⟶ Y}
    {Φ : A.carrier ⥤ B.carrier} (hf : memb eX eY f = Φ) {lX : X ⟶ Z} {lY : Y ⟶ Z}
    (c : lX ⟶ f ≫ lY) (g : Z ⟶ W) (y : A.carrier) :
    (membTri eX eY eW hf (g := lY ≫ g) (PrOp.Fam.whiskerRight c g)).hom.app y ≫
        (membTri eY eZ eW rfl (𝟙 (lY ≫ g))).hom.app (Φ.obj y) =
      (membTri eX eZ eW rfl (𝟙 (lX ≫ g))).hom.app y ≫
        (memb eZ eW g).map ((membTri eX eY eZ hf c).hom.app y) := by
  subst eX eY eZ eW hf
  rw [membTri_app, membTri_app, membTri_app]
  simp [membTri_app, membCell_app, cellApp_whiskerRight, eqToHom_map,
    DiskFunctor.map_of_comp_eq_id (oneEval_comp_oneIncl (rfl : single D = single D))]
  exact (Category.id_comp _).symm

/-- Composition with a morphism, read on the members. -/
def membComp (eX : X = single A) (eY : Y = single B) (eZ : Z = single D) (f : X ⟶ Y) (g : Y ⟶ Z) :
    memb eX eZ (f ≫ g) ≅ memb eX eY f ⋙ memb eY eZ g :=
  eqToIso (membTriComp_eq eX eY eZ f g)

theorem membCell_whiskerLeft (eX : X = single A) (eY : Y = single B) (eZ : Z = single D)
    (l : X ⟶ Y) {f g : Y ⟶ Z} (c : f ⟶ g) (y : A.carrier) :
    (membCell eX eZ (PrOp.Fam.whiskerLeft l c)).hom.app y ≫
        (membComp eX eY eZ l g).hom.app y =
      (membComp eX eY eZ l f).hom.app y ≫
        (membCell eY eZ c).hom.app ((memb eX eY l).obj y) := by
  subst eX eY eZ
  refine Eq.trans ?_ ((cellApp_congr_apply c
    (Functor.congr_obj (oneEval_comp_oneIncl (rfl : single B = single B)) _).symm).trans ?_)
  · simp [membCell_app, membComp, cellApp_whiskerLeft]
    rfl
  · simp [membCell_app, membComp]
    rfl

/-- The natural isomorphism of an isomorphism given by a triangle of functors. -/
theorem membTri_of_heq (eX : X = single A) (eY : Y = single B) (eZ : Z = single D) {f : X ⟶ Y}
    {Φ : A.carrier ⥤ B.carrier} (hf : memb eX eY f = Φ) {g : Y ⟶ Z} {h : X ⟶ Z} {a : h ⟶ f ≫ g}
    {Ψ : B.carrier ⥤ D.carrier} {Χ : A.carrier ⥤ D.carrier} {hΦ : IsCocontinuousLinear Φ}
    {hΨ : IsCocontinuousLinear Ψ} {hΧ : IsCocontinuousLinear Χ} {θ : Χ ≅ Φ ⋙ Ψ}
    (ef : f ≍ Hom.ofFunctor Φ hΦ) (eg : g ≍ Hom.ofFunctor Ψ hΨ) (eh : h ≍ Hom.ofFunctor Χ hΧ)
    (ea : a ≍ compCell hΧ hΦ hΨ θ) (y : A.carrier) :
    (membTri eX eY eZ hf a).hom.app y ≫
        eqToHom (congrArg (fun Λ => Λ.obj (Φ.obj y)) (memb_of_heq eY eZ eg)) =
      eqToHom (congrArg (fun Λ => Λ.obj y) (memb_of_heq eX eZ eh)) ≫ θ.hom.app y := by
  subst eX eY eZ
  obtain rfl := eq_of_heq ef
  obtain rfl := eq_of_heq eg
  obtain rfl := eq_of_heq eh
  obtain rfl := eq_of_heq ea
  exact ((Category.comp_id _).trans (Category.comp_id _)).trans (Category.id_comp _).symm

theorem membTri_id_app (eX : X = single A) (eY : Y = single B) (eZ : Z = single D) (f : X ⟶ Y)
    (g : Y ⟶ Z) (y : A.carrier) :
    (membTri eX eY eZ (rfl : memb eX eY f = memb eX eY f) (𝟙 (f ≫ g))).hom.app y =
      (membComp eX eY eZ f g).hom.app y := by
  rw [membTri_app, membCell_app, cellApp_id, CategoryTheory.Functor.map_id, membComp, eqToIso.hom,
    eqToHom_app]
  exact Category.id_comp _

end FactorizationHomology.Bridge

end
