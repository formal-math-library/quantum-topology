/-
Families of planes beside a disc.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachData
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.LiftedJoining

/-!
# Families of planes beside a disc

Let every family `y` of a round model of `X₀` give a morphism from one plane more to the object
beside a disc: the first plane to the disc, the others by `y`, so that attaching the disc gives
the joined family. Then a map out of the value at `y` extends beside a label, and attaching
identifies the action with the lifted joining.

## Main definitions

* `DiscElements.Beside`: the morphisms of the families.
* `DiscElements.Beside.extend`: a map out of a value, beside a label.
* `DiscElements.Beside.comparisonAt`: the action compared with the joined family.

## Main results

* `DiscElements.Beside.toSurface_comparisonAt_inv`, `comparisonAt_square`.
-/

universe vA uA v u w vM uM uY uS

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates F A} (O : PlaneMultiplication K)
  {X₀ : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {M : Type uM} [Category.{vM} M] {e : M ≌ F.obj X₀} {Φ : A ⥤ M ⥤ M}
  {Xd : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {R : RoundModel.{w, w + 1, uY} (configModel K.mem) X₀.1}

namespace DiscElements

/-- Morphisms of the families of a round model, with one plane more, to the object beside a
disc, which attaching carries to the joined families. -/
structure Beside (D : DiscElements K e Φ Xd)
    (R : RoundModel.{w, w + 1, uY} (configModel K.mem) X₀.1)
    (join : ∀ r, C(R.system.Y r, R.system.Y (r + 1))) where
  /-- The morphism of a family. -/
  beside : ∀ r, C(R.system.Y r, planes (r + 1) ⟶ Xd.1)
  beside_fst : ∀ {r : ℕ} (y : R.system.Y r),
    beside r y ≫ D.fstBase = pick Fin.succ ≫ R.map r y
  beside_snd : ∀ {r : ℕ} (y : R.system.Y r), beside r y ≫ D.sndBase = planeProj 0
  beside_attach : ∀ {r : ℕ} (y : R.system.Y r),
    beside r y ≫ D.attachBase = R.map (r + 1) (join r y)

namespace Beside

variable {D : DiscElements K e Φ Xd} {join : ∀ r, C(R.system.Y r, R.system.Y (r + 1))}
  (B : D.Beside R join) {r : ℕ} {m m' : M}

/-- A map out of a value, beside a label. -/
def extend (y : R.system.Y r) (a : A) (X : Fin r → A)
    (k : (O.surfaceValue e R).obj y X ⟶ m) : K.pt (r + 1) (Fin.cons a X) ⟶ D.pt m a :=
  (D.isPairing m a).pair (B.beside r y)
    (K.sel Fin.succ (Fin.succ_injective r) (Fin.cons a X) X (Fin.cons_succ (α := fun _ => A) a X) ≫
      O.toSurface k)
    (K.πTo (Fin.cons a X) (0 : Fin (r + 1)) (Fin.cons_zero (α := fun _ => A) a X)) (B.beside_fst y)
    ((B.beside_snd y).trans (K.πTo_base _ _ _).symm)

variable (y : R.system.Y r) (a : A) (X : Fin r → A) (k : (O.surfaceValue e R).obj y X ⟶ m)

theorem extend_base : Hom.base (B.extend O y a X k) = B.beside r y :=
  IsPairing.pair_base ..

@[reassoc]
theorem extend_fst : B.extend O y a X k ≫ D.fst m a =
    K.sel Fin.succ (Fin.succ_injective r) (Fin.cons a X) X (Fin.cons_succ (α := fun _ => A) a X) ≫
      O.toSurface k :=
  IsPairing.pair_fst ..

@[reassoc]
theorem extend_snd :
    B.extend O y a X k ≫ D.snd m a =
      K.πTo (Fin.cons a X) (0 : Fin (r + 1)) (Fin.cons_zero (α := fun _ => A) a X) :=
  IsPairing.pair_snd ..

/-- Extending is natural in the map. -/
theorem extend_comp (g : m ⟶ m') :
    B.extend O y a X (k ≫ g) = B.extend O y a X k ≫ D.liftMap g (𝟙 a) := by
  refine (D.isPairing m' a).hom_ext ?_ ?_
  · rw [extend_fst, Category.assoc, liftMap_fst, extend_fst_assoc, O.toSurface_comp]
  · rw [extend_snd, Category.assoc, liftMap_snd, extend_snd_assoc, CategoryTheory.Functor.map_id,
      lift_id, Category.comp_id]

theorem exists_comparison : ∃ g : (O.surfaceValue e R).obj (join r y) (Fin.cons a X) ⟶
      (Φ.obj a).obj ((O.surfaceValue e R).obj y X),
    O.toSurface g = B.extend O y a X (𝟙 _) ≫ D.attach _ a :=
  O.exists_toSurface _
    ((congrArg (· ≫ D.attachBase) (B.extend_base O y a X (𝟙 _))).trans (B.beside_attach y))

theorem isIso_of_toSurface {s : ℕ} {z : R.system.Y s} {Z : Fin s → A}
    (g : (O.surfaceValue e R).obj z Z ⟶ m) [IsIso (Hom.fibre (O.toSurface g))] : IsIso g := by
  have : IsIso (e.counitInv.app _ ≫ e.functor.map g) :=
    inferInstanceAs (IsIso (Hom.fibre (O.toSurface g)))
  have : IsIso (e.functor.map g) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (e.counitIso.app _).isIso_inv this
  exact isIso_of_reflects_iso g e.functor

theorem isIso_comparison : IsIso (B.exists_comparison O y a X).choose := by
  have : IsIso (Hom.fibre (O.toSurface (𝟙 ((O.surfaceValue e R).obj y X)))) := by
    change IsIso (e.counitInv.app _ ≫ e.functor.map (𝟙 _))
    exact IsIso.comp_isIso' (e.counitIso.app _).isIso_inv inferInstance
  have := isIso_fibre_comp'
    (K.sel Fin.succ (Fin.succ_injective r) (Fin.cons a X) X (Fin.cons_succ (α := fun _ => A) a X))
    (O.toSurface (𝟙 ((O.surfaceValue e R).obj y X)))
  have : IsIso (Hom.fibre (B.extend O y a X (𝟙 _))) := IsPairing.isIso_pair ..
  have := isIso_fibre_comp' (B.extend O y a X (𝟙 _)) (D.attach _ a)
  rw [← (B.exists_comparison O y a X).choose_spec] at this
  exact isIso_of_toSurface O _

/-- Acting at a family is the value at the joined family with the label in front. -/
def comparisonAt : (Φ.obj a).obj ((O.surfaceValue e R).obj y X) ≅
    (O.surfaceValue e R).obj (join r y) (Fin.cons a X) :=
  (@asIso _ _ _ _ (B.exists_comparison O y a X).choose (B.isIso_comparison O y a X)).symm

/-- The comparison, in elements: extend, then attach. -/
theorem toSurface_comparisonAt_inv :
    O.toSurface ((B.comparisonAt O y a X).inv ≫ (Φ.obj a).map k) =
      B.extend O y a X k ≫ D.attach m a := by
  rw [O.toSurface_comp, show (B.comparisonAt O y a X).inv = (B.exists_comparison O y a X).choose
    from rfl, (B.exists_comparison O y a X).choose_spec]
  conv_rhs => rw [← Category.id_comp k, extend_comp, Category.assoc, liftMap_attach,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]
  rw [Category.assoc]

/-- An equation of extensions gives one of comparisons. -/
theorem comparisonAt_square {s : ℕ} {z : R.system.Y s} {Z : Fin s → A}
    (g : (O.surfaceValue e R).obj y X ⟶ (O.surfaceValue e R).obj z Z)
    (G : (O.surfaceValue e R).obj (join r y) (Fin.cons a X) ⟶
      (O.surfaceValue e R).obj (join s z) (Fin.cons a Z))
    (Ĝ : K.pt (r + 1) (Fin.cons a X) ⟶ K.pt (s + 1) (Fin.cons a Z))
    (hG : ∀ {n : M} (h : (O.surfaceValue e R).obj (join s z) (Fin.cons a Z) ⟶ n),
      O.toSurface (G ≫ h) = Ĝ ≫ O.toSurface h)
    (hext : Ĝ ≫ B.extend O z a Z (𝟙 _) = B.extend O y a X g) :
    (Φ.obj a).map g ≫ (B.comparisonAt O z a Z).hom = (B.comparisonAt O y a X).hom ≫ G := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  refine O.toSurface_injective ?_
  rw [B.toSurface_comparisonAt_inv O y a X g, hG, ← hext, Category.assoc,
    ← B.toSurface_comparisonAt_inv O z a Z, CategoryTheory.Functor.map_id, Category.comp_id]

end Beside

end DiscElements

end FactorizationHomology.Bridge

end
