import Canon.AlgebraicTopology.Spectrum.Symmetric.Induction

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe u

namespace SSet.SymmetricSpectrum.Sanity

/-- The levels of `Z` cut down to level `0`: `Z₀`, then the point. -/
def truncLevel (Z : SymmetricSpectrum.{u}) : ℕ → SSet.{u}
  | 0 => Z.X 0
  | _ + 1 => 𝟙_ SSet.{u}

/-- The basepoints of `truncLevel Z`. -/
def truncBase (Z : SymmetricSpectrum.{u}) : ∀ n, 𝟙_ SSet.{u} ⟶ truncLevel Z n
  | 0 => Z.base 0
  | _ + 1 => 𝟙 _

/-- The symmetric-group actions on `truncLevel Z`. -/
def truncAct (Z : SymmetricSpectrum.{u}) : ∀ n, Equiv.Perm (Fin n) →* Aut (truncLevel Z n)
  | 0 => Z.act 0
  | _ + 1 => 1

/-- The spectrum `Z₀, ∗, ∗, …` (level `0` of `Z`, all higher levels the point). -/
def truncZero (Z : SymmetricSpectrum.{u}) : SymmetricSpectrum.{u} where
  X := truncLevel Z
  base := truncBase Z
  act := truncAct Z
  act_base n γ := by
    cases n with
    | zero => exact Z.act_base 0 γ
    | succ n => exact toUnit_unique _ _
  σ _ := toUnit _
  σ_base _ := toUnit_unique _ _
  σ_boundary _ := toUnit_unique _ _
  equivariant n p γ τ k x v := by
    cases p with
    | succ p => rfl
    | zero =>
      cases n with
      | succ n => rfl
      | zero =>
        have hb : (Equiv.Perm.blockSum 0 0 (γ, τ) : Equiv.Perm (Fin 0)) = γ :=
          Equiv.ext fun i => Fin.elim0 i
        show (Z.act 0 γ).hom.app k x = (Z.act 0 (Equiv.Perm.blockSum 0 0 (γ, τ))).hom.app k x
        rw [hb]

/-- The components of the truncation map `Z → truncZero Z`. -/
def truncApp (Z : SymmetricSpectrum.{u}) : ∀ n, Z.X n ⟶ truncLevel Z n
  | 0 => 𝟙 _
  | _ + 1 => toUnit _

/-- The truncation map `Z → truncZero Z`, the identity in level `0`. -/
def toTruncZero (Z : SymmetricSpectrum.{u}) : Z ⟶ truncZero Z where
  app := truncApp Z
  base n := by
    cases n with
    | zero => exact Category.comp_id _
    | succ n => exact toUnit_unique _ _
  act n γ := by
    cases n with
    | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
    | succ n => exact toUnit_unique _ _
  σ _ := toUnit_unique _ _

/-- The constant map `Z → truncZero Z` to the basepoints. -/
def zeroToTruncZero (Z : SymmetricSpectrum.{u}) : Z ⟶ truncZero Z where
  app n := toUnit _ ≫ (truncZero Z).base n
  base n := by rw [← Category.assoc, comp_toUnit, toUnit_unit, Category.id_comp]
  act n γ := by rw [← Category.assoc, comp_toUnit, Category.assoc, (truncZero Z).act_base]
  σ _ := toUnit_unique _ _

/-- `(⊳X)₀` is a point: the identity of level `0` of `⊳X` factors through the basepoint.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
theorem inductionFunctor_level_zero (X : SymmetricSpectrum.{u}) :
    𝟙 ((inductionFunctor.obj X).X 0) = toUnit _ ≫ (inductionFunctor.obj X).base 0 := by
  have hs : ∀ f g : X ⟶ (shift 1).obj (truncZero (inductionFunctor.obj X)), f = g := fun f g =>
    Hom.ext (funext fun n => by cases n <;> exact toUnit_unique _ _)
  let e := (inductionAdjunction : inductionFunctor.{u} ⊣ shift 1).homEquiv X
    (truncZero (inductionFunctor.obj X))
  have h : toTruncZero (inductionFunctor.obj X) = zeroToTruncZero _ :=
    e.injective (hs (e (toTruncZero _)) (e (zeroToTruncZero _)))
  exact congrArg (fun f : inductionFunctor.obj X ⟶ truncZero (inductionFunctor.obj X) => f.app 0) h

/-- A map out of `⊳X` is determined by its components in positive levels.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
theorem inductionFunctor_hom_ext {X Y : SymmetricSpectrum.{u}}
    (f g : inductionFunctor.obj X ⟶ Y) (h : ∀ n, f.app (n + 1) = g.app (n + 1)) : f = g :=
  Hom.ext (funext fun n => by
    cases n with
    | succ n => exact h n
    | zero =>
      rw [← Category.id_comp (f.app 0), ← Category.id_comp (g.app 0),
        inductionFunctor_level_zero, Category.assoc, Category.assoc, f.base, g.base])

/-- On the `n`-th summand `Fₙ Xₙ` of `PX`, the counit `ε` is the counit of `Fₙ ⊣ Evₙ`, i.e. the
map adjoint to the identity of `Xₙ`.
Catalogue: ht-con-the-free-spectrum-cotriple-p-and-its-adjunction-counit. -/
theorem freeCotriple_ε_summand [toSymmetricSequence.{u}.IsRightAdjoint]
    [HasCoproductsOfShape ℕ SymmetricSpectrum.{u}] (X : SymmetricSpectrum.{u}) (n : ℕ) :
    Limits.Sigma.ι (fun k => (free k).obj ((ev k).obj X)) n ≫ freeCotriple.ε.app X =
      (freeEvAdjunction n).counit.app X := by
  have e : freeCotriple.ε.app X = Limits.Sigma.desc (fun k =>
      ((freeEvAdjunction k).homEquiv ((ev k).obj X) X).symm (𝟙 _)) := rfl
  rw [e, Limits.Sigma.ι_desc, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- In every level `n`, `εₙ : (PX)ₙ → Xₙ` is a split surjection, split by the unit of `Fₙ ⊣ Evₙ`
followed by the inclusion of the `n`-th summand.
Catalogue: ht-con-the-free-spectrum-cotriple-p-and-its-adjunction-counit. -/
theorem freeCotriple_ε_level_isSplitEpi [toSymmetricSequence.{u}.IsRightAdjoint]
    [HasCoproductsOfShape ℕ SymmetricSpectrum.{u}] (X : SymmetricSpectrum.{u}) (n : ℕ) :
    IsSplitEpi ((ev n).map (freeCotriple.ε.app X)) :=
  let u := (freeEvAdjunction n).unit.app ((ev n).obj X)
  let i := Limits.Sigma.ι (fun k => (free k).obj ((ev k).obj X)) n
  IsSplitEpi.mk' ⟨u ≫ (ev n).map i, (Category.assoc _ _ _).trans <|
    (congrArg (u ≫ ·) ((ev n).map_comp i (freeCotriple.ε.app X)).symm).trans <|
      (congrArg (fun t => u ≫ (ev n).map t) (freeCotriple_ε_summand X n)).trans <|
        (freeEvAdjunction n).right_triangle_components X⟩

/-- The right `Σm`-action on `F_m K` is natural in `K`: for `g : K → L`,
`F_m(g) ∘ (− · σ) = (− · σ) ∘ F_m(g)`.
Catalogue: ht-con-right-m-action-on-the-free-coordinates-of-a-free-symmetric-s. -/
theorem freeRightAct_naturality [toSymmetricSequence.{u}.IsRightAdjoint] (m : ℕ)
    {K L : PointedSSet.{u}} (g : K ⟶ L) (σ : Equiv.Perm (Fin m)) :
    (free m).map g ≫ (freeRightAct m L (MulOpposite.op σ)).hom =
      (freeRightAct m K (MulOpposite.op σ)).hom ≫ (free m).map g := by
  have hR : ∀ J : PointedSSet.{u}, (freeEvAdjunction m).homEquiv _ _
      (freeRightAct m J (MulOpposite.op σ)).hom =
      (freeEvAdjunction m).unit.app J ≫ evAct _ m σ := fun _ => Equiv.apply_symm_apply _ _
  have hn : evAct _ m σ ≫ (ev m).map ((free m).map g) = (ev m).map ((free m).map g) ≫ evAct _ m σ :=
    Under.UnderMorphism.ext (((free m).map g).act m σ)
  apply ((freeEvAdjunction m).homEquiv K ((free m).obj L)).injective
  rw [Adjunction.homEquiv_naturality_left, hR, Adjunction.homEquiv_naturality_right, hR,
    Category.assoc, hn, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ evAct _ m σ) ((freeEvAdjunction m).unit.naturality g)

/-- The adjunction bijection `f ↦ f̂` is `Σm`-equivariant: `(σ · f)^ = f̂ ∘ (− · σ)`, with
`(σ · f)(k) = σ · f(k)`.
Catalogue: ht-con-right-m-action-on-the-free-coordinates-of-a-free-symmetric-s. -/
theorem freeRightAct_homEquiv_symm [toSymmetricSequence.{u}.IsRightAdjoint] (m : ℕ)
    (K : PointedSSet.{u}) {X : SymmetricSpectrum.{u}} (σ : Equiv.Perm (Fin m))
    (f : K ⟶ (ev m).obj X) :
    (freeRightAct m K (MulOpposite.op σ)).hom ≫ ((freeEvAdjunction m).homEquiv K X).symm f =
      ((freeEvAdjunction m).homEquiv K X).symm (f ≫ evAct X m σ) := by
  have hR : (freeEvAdjunction m).homEquiv _ _ (freeRightAct m K (MulOpposite.op σ)).hom =
      (freeEvAdjunction m).unit.app K ≫ evAct _ m σ := Equiv.apply_symm_apply _ _
  have hn : evAct _ m σ ≫ (ev m).map (((freeEvAdjunction m).homEquiv K X).symm f) =
      (ev m).map (((freeEvAdjunction m).homEquiv K X).symm f) ≫ evAct X m σ :=
    Under.UnderMorphism.ext ((((freeEvAdjunction m).homEquiv K X).symm f).act m σ)
  apply ((freeEvAdjunction m).homEquiv K X).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right, hR, Category.assoc, hn,
    ← Category.assoc, ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]

end SSet.SymmetricSpectrum.Sanity

namespace FinInjOmega.Sanity

/-- An `I`-set nonempty at `0 = ∅` is nonempty everywhere (`I` has the injections `∅ → n`).
Catalogue: ht-def-i-set. -/
theorem ISet.nonempty_of_nonempty_zero (F : ISet) (n : ℕ)
    (h : Nonempty (F.obj (inclusions.obj 0))) : Nonempty (F.obj (inclusions.obj n)) :=
  h.elim fun x => ⟨F.map (inclusions.map (homOfLE (Nat.zero_le n))) x⟩

/-- The representable `I`-set `I(1, −)` (injections out of `{1}`) is empty at `0` and nonempty
at `1`: an `I`-set may be empty at `0 = ∅`, unlike a functor to pointed sets or abelian groups.
Catalogue: ht-def-i-set. -/
theorem ISet.exists_isEmpty_zero :
    ∃ F : ISet, IsEmpty (F.obj (inclusions.obj 0)) ∧ Nonempty (F.obj (inclusions.obj 1)) :=
  ⟨coyoneda.obj (Opposite.op (inclusions.obj 1)),
    ⟨fun f : inclusions.obj 1 ⟶ inclusions.obj 0 => Fin.elim0 ((show Fin 1 ↪ Fin 0 from f.hom) 0)⟩,
    ⟨𝟙 (inclusions.obj 1)⟩⟩

end FinInjOmega.Sanity
