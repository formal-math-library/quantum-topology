import Canon.HigherCat.PointedMorita
import Canon.Lemmas.HigherCat.UpleSubspace

/-!
# The maps of the rows keep the algebras of a `Γ`-object of composite algebras

If the rows have a `Γ`-object of composite algebras, then the maps between their ambient spaces
in `⟨k⟩` and in the last indices send the algebras of every row with composite underlying
algebras to such algebras.  So these maps keep coCartesian edges on them.

## Main results

* `HigherCat.IsAlgRows.image_rowLevel_gamma_le`
* `HigherCat.IsAlgRows.image_rowLevel_row_le`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open SSet

namespace HigherCat.Bridge

variable {n m : ℕ}

/-- A component of an identification of multi-indices is an identification. -/
theorem eqToHom_pi_apply {p : ℕ} {a b : Fin p → SimplexCategory} (h : a = b) (i : Fin p) :
    (eqToHom h : a ⟶ b) i = eqToHom (congrFun h i) := by
  subst h
  rfl

/-- A map in the last indices comes from a map of multi-indices constant in the first ones. -/
theorem exists_hom_take_drop (u : Fin (n + 1) → SimplexCategory)
    {l l' : Fin m → SimplexCategory} (w : l ⟶ l') :
    ∃ (K K' : Fin (n + 1 + m) → SimplexCategory) (g : K ⟶ K')
      (hu : (takeFunctor (n + 1) m).obj K = u) (hu' : (takeFunctor (n + 1) m).obj K' = u)
      (hl : (dropFunctor (n + 1) m).obj K = l) (hl' : (dropFunctor (n + 1) m).obj K' = l'),
      (takeFunctor (n + 1) m).map g = eqToHom (hu.trans hu'.symm) ∧
        (dropFunctor (n + 1) m).map g = eqToHom hl ≫ w ≫ eqToHom hl'.symm := by
  let g : ∀ i : Fin (n + 1 + m), (Fin.append u l i ⟶ Fin.append u l' i) :=
    Fin.addCases (fun i => eqToHom ((Fin.append_left u l i).trans (Fin.append_left u l' i).symm))
      fun i => eqToHom (Fin.append_right u l i) ≫ w i ≫ eqToHom (Fin.append_right u l' i).symm
  refine ⟨Fin.append u l, Fin.append u l', g, funext fun i => Fin.append_left u l i,
    funext fun i => Fin.append_left u l' i, funext fun i => Fin.append_right u l i,
    funext fun i => Fin.append_right u l' i, funext fun i => ?_, funext fun i => ?_⟩
  · refine Eq.trans ?_ (eqToHom_pi_apply _ i).symm
    show g (Fin.castAdd m i) = _
    simp [g]
    rfl
  · refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (eqToHom_pi_apply _ i).symm
      (congrArg (w i ≫ ·) (eqToHom_pi_apply _ i).symm))
    show g (Fin.natAdd (n + 1) i) = _
    simp [g]
    rfl

/-- The constant maps. -/
noncomputable def constMaps (K X : SSet.{u}) : X ⟶ (ihom K).obj X :=
  MonoidalClosed.curry (snd K X)

/-- The evaluation of maps at a vertex. -/
noncomputable def evalAt {K : SSet.{u}} (v : K _⦋0⦌) (X : SSet.{u}) : (ihom K).obj X ⟶ X :=
  lift (SSet.const v) (𝟙 _) ≫ MonoidalClosed.uncurry (𝟙 _)

/-- Evaluation is natural. -/
theorem evalAt_naturality {K : SSet.{u}} (v : K _⦋0⦌) {X Y : SSet.{u}} (φ : X ⟶ Y) :
    (ihom K).map φ ≫ evalAt v Y = evalAt v X ≫ φ := by
  rw [evalAt, evalAt, Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.id_comp,
    MonoidalClosed.uncurry_eq ((ihom K).map φ), MonoidalClosed.uncurry_eq (𝟙 _),
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc (lift _ _)]
  exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- Evaluating constant maps gives back the value. -/
theorem constMaps_evalAt {K : SSet.{u}} (v : K _⦋0⦌) (X : SSet.{u}) :
    constMaps K X ≫ evalAt v X = 𝟙 X := by
  have e : constMaps K X ≫ lift (SSet.const v) (𝟙 _) =
      lift (SSet.const v) (𝟙 X) ≫ K ◁ constMaps K X :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [evalAt, ← Category.assoc, e, Category.assoc, ← MonoidalClosed.uncurry_natural_left,
    Category.comp_id, constMaps, MonoidalClosed.uncurry_curry]
  simp

variable {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u})

/-- The simplicial set containing the powers of a row. -/
abbrev rowBase (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (n : ℕ) (k : SegalGamma)
    (l : Fin m → SimplexCategory) : SSet.{u} :=
  (ihom (gammaUnder.{u}.obj (op k))).obj (𝒱.obj (op l)) ⊗ NDelta.{u} n

/-- The image among all chains of the chains of algebras of a row. -/
noncomputable abbrev rowLevel (n : ℕ) (k : SegalGamma) (u : Fin (n + 1) → SimplexCategory)
    (l : Fin m → SimplexCategory) :
    (((algAmbient n).obj (rowBase 𝒱 n k l)).obj (op u)).Subcomplex :=
  (rowAlgLevel π n k ((initFunctor n).obj u) l (u (Fin.last n))).image
    (((algAmbient n).map (deltaPower (π.app (op l)) n k).ι).app (op u))

variable {π}

/-- In the rows of a `Γ`-object of composite algebras the maps of `⟨k⟩` send chains of algebras to
chains of algebras. -/
theorem _root_.HigherCat.IsAlgRows.image_rowLevel_gamma_le
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hY : IsAlgRows π n Y) (u : Fin (n + 1) → SimplexCategory) (l : Fin m → SimplexCategory)
    {k k' : SegalGamma} (f : k ⟶ k') :
    (rowLevel π n k u l).image (((algAmbient n).map
      ((MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app (𝒱.obj (op l)) ▷ NDelta.{u} n)).app
        (op u)) ≤ rowLevel π n k' u l := by
  obtain ⟨K, -, -, hu, -, hl, -⟩ := exists_hom_take_drop u (𝟙 l)
  subst hu hl
  obtain ⟨ι, hι⟩ := hY
  rintro a _ ⟨x, hx, rfl⟩
  rw [rowLevel, ← (hι k K).2] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [rowLevel, ← (hι k' K).2]
  exact ⟨((Y.map f).app (op K)).app a y,
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (ι.naturality f) (op K)) a) y⟩

/-- In the rows of a `Γ`-object of composite algebras the maps of the levels send chains of
algebras to chains of algebras. -/
theorem _root_.HigherCat.IsAlgRows.image_rowLevel_level_le
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hY : IsAlgRows π n Y) {K K' : Fin (n + 1 + m) → SimplexCategory} (g : K ⟶ K')
    (k : SegalGamma) {u' : Fin (n + 1) → SimplexCategory}
    (hu : (takeFunctor (n + 1) m).obj K' = u')
    (v : (takeFunctor (n + 1) m).obj K ⟶ u')
    (hv : v = (takeFunctor (n + 1) m).map g ≫ eqToHom hu) :
    (rowLevel π n k u' ((dropFunctor (n + 1) m).obj K')).image (((algAmbient n).map
      ((ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map ((dropFunctor (n + 1) m).map g).op) ▷
        NDelta.{u} n)).app (op u') ≫
          ((algAmbient n).obj (rowBase 𝒱 n k ((dropFunctor (n + 1) m).obj K))).map v.op) ≤
        rowLevel π n k ((takeFunctor (n + 1) m).obj K) ((dropFunctor (n + 1) m).obj K) := by
  subst hu
  rw [eqToHom_refl, Category.comp_id] at hv
  subst hv
  obtain ⟨ι, hι⟩ := hY
  rintro a _ ⟨x, hx, rfl⟩
  rw [rowLevel, ← (hι k K').2] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [rowLevel, ← (hι k K).2]
  exact ⟨((Y.obj k).map g.op).app a y,
    ConcreteCategory.congr_hom (NatTrans.congr_app ((ι.app k).naturality g.op) a) y⟩

/-- In the rows of a `Γ`-object of composite algebras the maps of the rows send chains of algebras
to chains of algebras. -/
theorem _root_.HigherCat.IsAlgRows.image_rowLevel_row_le
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hY : IsAlgRows π n Y) (u : Fin (n + 1) → SimplexCategory) {l l' : Fin m → SimplexCategory}
    (w : l ⟶ l') (k : SegalGamma) :
    (rowLevel π n k u l').image (((algAmbient n).map
      ((ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map w.op) ▷ NDelta.{u} n)).app (op u)) ≤
        rowLevel π n k u l := by
  obtain ⟨K, K', g, hu, hu', hl, hl', hgu, hgl⟩ := exists_hom_take_drop u w
  subst hu hl hl'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hgl
  subst hgl
  have h := hY.image_rowLevel_level_le g k hu' (𝟙 _) (by rw [hgu]; simp)
  rwa [op_id, CategoryTheory.Functor.map_id, Category.comp_id] at h

end HigherCat.Bridge
