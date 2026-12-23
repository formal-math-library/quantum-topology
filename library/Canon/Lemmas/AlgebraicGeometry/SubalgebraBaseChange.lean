/-
Maps out of a base change to an algebra come from subalgebras of finite type.
-/
import Canon.Lemmas.AlgebraicGeometry.SubalgebraPoints
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Maps out of base changes to subalgebras

Let `Y` be quasi-compact and quasi-separated over the spectrum of a finitely generated subalgebra
`S₀` of `A`. Its base change to `A` is the limit of those to the larger finitely generated
subalgebras, so a map of it to a scheme locally of finite presentation comes from one of them,
and two maps out of `Y` that agree on it agree on one of them.

## Main results

* `AlgebraicGeometry.Scheme.exists_subalgebra_hom`
* `AlgebraicGeometry.Scheme.exists_subalgebra_hom_eq`
-/

universe u

open CategoryTheory Limits Opposite ReducedPoints

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k} {S₀ : FGSubalgebra A} {Y : Scheme.{u}}
  (π : Y ⟶ (subalgebraSpectra A).obj (op S₀))

/-- The base changes of `Y` to the subalgebras over `S₀`. -/
abbrev baseChangeDiagram : Over (op S₀) ⥤ Scheme.{u} :=
  Over.post (X := op S₀) (subalgebraSpectra A) ⋙ Over.pullback π ⋙ Over.forget Y

/-- The base change of `Y` to the algebra over those to the subalgebras. -/
abbrev baseChangeCone : Cone (baseChangeDiagram π) :=
  (Over.forget Y).mapCone ((Over.pullback π).mapCone
    ((Over.conePost (subalgebraSpectra A) (op S₀)).obj (subalgebraSpectraCone A)))

/-- It is their limit. -/
def isLimitBaseChangeCone : IsLimit (baseChangeCone π) :=
  have : IsConnected (Over (op S₀)) := isConnected_of_hasTerminal _
  have : PreservesLimitsOfShape (Over (op S₀)) (Over.pullback π) :=
    (Over.mapPullbackAdj π).rightAdjoint_preservesLimits.preservesLimitsOfShape
  isLimitOfPreserves (Over.forget Y) (isLimitOfPreserves (Over.pullback π)
    (Over.isLimitConePost (op S₀) (isLimitSubalgebraSpectraCone A)))

/-- The inclusion of `S₀` into a larger subalgebra, on spectra. -/
abbrev inclusionSpec {T : FGSubalgebra A} (h : S₀ ≤ T) :
    (subalgebraSpectra A).obj (op T) ⟶ (subalgebraSpectra A).obj (op S₀) :=
  (subalgebraSpectra A).map (homOfLE h).op

/-- The inclusion of a subalgebra into the algebra, on spectra. -/
abbrev valSpec (T : FGSubalgebra A) :
    (subalgebraSpectraCone A).pt ⟶ (subalgebraSpectra A).obj (op T) :=
  (subalgebraSpectraCone A).π.app (op T)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- The projection of a base change to a subalgebra is affine. -/
theorem isAffineHom_baseChangeDiagram_snd (X : Over (op S₀)) :
    IsAffineHom (pullback.snd ((subalgebraSpectra A).map X.hom) π) :=
  MorphismProperty.pullback_snd (P := (@IsAffineHom : MorphismProperty Scheme.{u})) _ _
    (inferInstance : IsAffineHom ((subalgebraSpectra A).map X.hom))

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
instance isAffineHom_baseChangeDiagram {X X' : Over (op S₀)} (h : X ⟶ X') :
    IsAffineHom ((baseChangeDiagram π).map h) := by
  have := isAffineHom_baseChangeDiagram_snd π X'
  have : IsAffineHom ((baseChangeDiagram π).map h ≫
      pullback.snd ((subalgebraSpectra A).map X'.hom) π) := by
    have e : (baseChangeDiagram π).map h ≫ pullback.snd ((subalgebraSpectra A).map X'.hom) π =
        pullback.snd ((subalgebraSpectra A).map X.hom) π :=
      Over.w ((Over.pullback π).map ((Over.post (subalgebraSpectra A)).map h))
    rw [e]
    exact isAffineHom_baseChangeDiagram_snd π X
  exact IsAffineHom.of_comp _ (pullback.snd ((subalgebraSpectra A).map X'.hom) π)

variable [CompactSpace Y] [QuasiSeparatedSpace Y]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
instance compactSpace_baseChangeDiagram (X : Over (op S₀)) :
    CompactSpace ((baseChangeDiagram π).obj X) :=
  have := isAffineHom_baseChangeDiagram_snd π X
  QuasiCompact.compactSpace_of_compactSpace (pullback.snd ((subalgebraSpectra A).map X.hom) π)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
instance quasiSeparatedSpace_baseChangeDiagram (X : Over (op S₀)) :
    QuasiSeparatedSpace ((baseChangeDiagram π).obj X) :=
  have := isAffineHom_baseChangeDiagram_snd π X
  quasiSeparatedSpace_of_quasiSeparated (pullback.snd ((subalgebraSpectra A).map X.hom) π)

variable {π} {Q B : Scheme.{u}} {f : Q ⟶ B} {g : Y ⟶ B} {YA : Scheme.{u}} {u : YA ⟶ Y}
  {v : YA ⟶ (subalgebraSpectraCone A).pt}

/-- **A map out of a base change to an algebra comes from a subalgebra of finite type.** -/
theorem exists_subalgebra_hom [LocallyOfFinitePresentation f]
    (h : IsPullback u v π (valSpec S₀)) (a : YA ⟶ Q) (ha : a ≫ f = u ≫ g) :
    ∃ (T : FGSubalgebra A) (hT : S₀ ≤ T), ∀ {YT : Scheme.{u}} {uT : YT ⟶ Y}
      {vT : YT ⟶ (subalgebraSpectra A).obj (op T)},
      IsPullback uT vT π (inclusionSpec hT) → ∃ b : YT ⟶ Q, b ≫ f = uT ≫ g ∧
        ∀ r : YA ⟶ YT, r ≫ uT = u → r ≫ vT = v ≫ valSpec T → r ≫ b = a := by
  let t : baseChangeDiagram π ⟶ (Functor.const (Over (op S₀))).obj B :=
    { app := fun X ↦ pullback.snd ((subalgebraSpectra A).map X.hom) π ≫ g
      naturality := fun X X' m ↦ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ g) (Over.w ((Over.pullback π).map
          ((Over.post (subalgebraSpectra A)).map m))))).trans (Category.comp_id _).symm }
  let e : (baseChangeCone π).pt ≅ YA := h.flip.isoPullback.symm
  obtain ⟨X, b, hb, hbf⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (baseChangeDiagram π) t f (baseChangeCone π) (isLimitBaseChangeCone π) (e.hom ≫ a) (by
      refine NatTrans.ext (funext fun X ↦ ?_)
      change _ ≫ pullback.snd _ π ≫ g = (e.hom ≫ a) ≫ f
      rw [Category.assoc, ha, ← Category.assoc e.hom]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g)
        ((pullback.lift_snd _ _ _).trans h.flip.isoPullback_inv_snd.symm)))
  have hX : (S₀ : FGSubalgebra A) ≤ X.left.unop := leOfHom X.hom.unop
  refine ⟨X.left.unop, hX, fun {YT uT vT} hYT ↦ ?_⟩
  refine ⟨hYT.flip.isoPullback.hom ≫ b, ?_, fun r hr₁ hr₂ ↦ ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (hYT.flip.isoPullback.hom ≫ ·) hbf).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) hYT.flip.isoPullback_hom_snd)
  · refine ((cancel_epi e.hom).1 ?_)
    refine Eq.trans ?_ hb
    have key : (e.hom ≫ r) ≫ hYT.flip.isoPullback.hom = (baseChangeCone π).π.app X := by
      refine pullback.hom_ext ?_ ?_
      · refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
        rw [Category.assoc, hYT.flip.isoPullback_hom_fst, Category.assoc, hr₂, ← Category.assoc]
        exact congrArg (· ≫ valSpec _) h.flip.isoPullback_inv_fst
      · refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
        rw [Category.assoc, hYT.flip.isoPullback_hom_snd, Category.assoc, hr₁]
        exact h.flip.isoPullback_inv_snd
    rw [← key]
    simp only [Category.assoc]
    rfl

omit [QuasiSeparatedSpace Y] in
/-- **Two maps that agree on the base change to an algebra agree on one to a subalgebra of finite
type.** -/
theorem exists_subalgebra_hom_eq [LocallyOfFiniteType f]
    (h : IsPullback u v π (valSpec S₀)) (a a' : Y ⟶ Q) (ha : a ≫ f = g) (ha' : a' ≫ f = g)
    (e : u ≫ a = u ≫ a') :
    ∃ (T : FGSubalgebra A) (hT : S₀ ≤ T), ∀ {YT : Scheme.{u}} {uT : YT ⟶ Y}
      {vT : YT ⟶ (subalgebraSpectra A).obj (op T)},
      IsPullback uT vT π (inclusionSpec hT) → uT ≫ a = uT ≫ a' := by
  let t : baseChangeDiagram π ⟶ (Functor.const (Over (op S₀))).obj B :=
    { app := fun X ↦ pullback.snd ((subalgebraSpectra A).map X.hom) π ≫ g
      naturality := fun X X' m ↦ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ g) (Over.w ((Over.pullback π).map
          ((Over.post (subalgebraSpectra A)).map m))))).trans (Category.comp_id _).symm }
  let i₀ : Over (op S₀) := Over.mk (𝟙 (op S₀))
  let q : (baseChangeDiagram π).obj i₀ ⟶ Y := pullback.snd ((subalgebraSpectra A).map i₀.hom) π
  obtain ⟨X, m, hm⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (baseChangeDiagram π) t f (baseChangeCone π) (isLimitBaseChangeCone π) (i := i₀)
    (q ≫ a) (q ≫ a') ((congrArg (q ≫ ·) ha).symm.trans (Category.assoc _ _ _).symm)
    ((congrArg (q ≫ ·) ha').symm.trans (Category.assoc _ _ _).symm) (by
      simp only [← Category.assoc]
      have hq : (baseChangeCone π).π.app i₀ ≫ q = h.flip.isoPullback.inv ≫ u :=
        (pullback.lift_snd _ _ _).trans h.flip.isoPullback_inv_snd.symm
      rw [hq]
      exact (Category.assoc _ _ _).trans
        ((congrArg (h.flip.isoPullback.inv ≫ ·) e).trans (Category.assoc _ _ _).symm))
  have hX : (S₀ : FGSubalgebra A) ≤ X.left.unop := leOfHom X.hom.unop
  refine ⟨X.left.unop, hX, fun {YT uT vT} hYT ↦ ?_⟩
  have hq : (baseChangeDiagram π).map m ≫ q = pullback.snd ((subalgebraSpectra A).map X.hom) π :=
    Over.w ((Over.pullback π).map ((Over.post (subalgebraSpectra A)).map m))
  rw [← hYT.flip.isoPullback_hom_snd, Category.assoc, Category.assoc]
  refine congrArg (hYT.flip.isoPullback.hom ≫ ·) ?_
  exact (congrArg (· ≫ a) hq).symm.trans ((Category.assoc _ _ _).trans (hm.trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a') hq))))

end AlgebraicGeometry.Scheme

end
