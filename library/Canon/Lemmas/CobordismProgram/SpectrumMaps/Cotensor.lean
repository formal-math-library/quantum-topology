import Canon.Lemmas.CobordismProgram.SpectrumMaps.Restriction
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Cotensors of spectra by simplicial sets

The spectrum of functions from a simplicial set `L` to a spectrum `F` has the function complexes
as levels, suspended point by point.  Families of coherent maps into it parametrised by `M` are
the families into `F` parametrised by `M ⊗ L`.

## Main definitions

* `CobordismProgram.Cotensor.obj L F`: the spectrum `F^L`.
* `CobordismProgram.Cotensor.familyEquiv`: families into it.
* `CobordismProgram.Cotensor.const L F`, `CobordismProgram.Cotensor.eval F v`: the constant
  functions and evaluation at a vertex.

## Main statements

* `CobordismProgram.Cotensor.isWeakEquivalence_eval`: evaluation, for contractible `L`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HigherCat

namespace CobordismProgram.Cotensor

open CoherentSpectrumMap

variable (L : SSet.{u}) (F : SSet.Spectrum.{u})

/-- Maps into internal homs are equal when their evaluations are. -/
theorem ihom_hom_ext {A X : SSet.{u}} {f g : A ⟶ (ihom L).obj X}
    (h : L ◁ f ≫ (ihom.ev L).app X = L ◁ g ≫ (ihom.ev L).app X) : f = g :=
  uncurry_injective (by rw [uncurry_eq, uncurry_eq, h])

/-- There is a function complex: an object with an evaluation through which every map with one
variable more factors uniquely. -/
theorem exists_funSpace (X : SSet.{u}) :
    ∃ (P : SSet.{u}) (ev : P ⊗ L ⟶ X),
      ∀ (A : SSet.{u}) (g : A ⊗ L ⟶ X), ∃! f : A ⟶ P, (f ▷ L) ≫ ev = g := by
  refine ⟨(ihom L).obj X, (β_ _ _).hom ≫ (ihom.ev L).app X, fun A g =>
    ⟨curry ((β_ L A).hom ≫ g), ?_, fun f hf => ?_⟩⟩
  · change (curry ((β_ L A).hom ≫ g) ▷ L) ≫ (β_ ((ihom L).obj X) L).hom ≫ (ihom.ev L).app X = g
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_eq, uncurry_curry,
      SymmetricCategory.symmetry_assoc]
  · refine ihom_hom_ext L ?_
    replace hf : (f ▷ L) ≫ (β_ ((ihom L).obj X) L).hom ≫ (ihom.ev L).app X = g := hf
    rw [BraidedCategory.braiding_naturality_left_assoc] at hf
    rw [← uncurry_eq (curry _), uncurry_curry, ← hf, SymmetricCategory.symmetry_assoc]

/-- The function complex of maps from `L` to `X`. -/
noncomputable def funSpace (X : SSet.{u}) : SSet.{u} :=
  (exists_funSpace L X).choose

/-- Evaluation of functions, the function first. -/
noncomputable def evalMap (X : SSet.{u}) : funSpace L X ⊗ L ⟶ X :=
  (exists_funSpace L X).choose_spec.choose

/-- The map into functions of a map with one variable more. -/
noncomputable def funMap {A X : SSet.{u}} (g : A ⊗ L ⟶ X) : A ⟶ funSpace L X :=
  ((exists_funSpace L X).choose_spec.choose_spec A g).choose

/-- Evaluation undoes the passage to functions. -/
theorem funMap_evalMap {A X : SSet.{u}} (g : A ⊗ L ⟶ X) :
    (funMap L g ▷ L) ≫ evalMap L X = g :=
  ((exists_funSpace L X).choose_spec.choose_spec A g).choose_spec.1

/-- The value of a function at a point of the parameters. -/
noncomputable abbrev value {X : SSet.{u}} {k : SimplexCategoryᵒᵖ} (y : (funSpace L X).obj k)
    (l : L.obj k) : X.obj k :=
  (evalMap L X).app k (y, l)

/-- The value of a map into functions. -/
theorem value_funMap {A X : SSet.{u}} (g : A ⊗ L ⟶ X) {k : SimplexCategoryᵒᵖ} (a : A.obj k)
    (l : L.obj k) : value L ((funMap L g).app k a) l = g.app k (a, l) :=
  congrArg (fun t => t.app k (a, l)) (funMap_evalMap L g)

/-- Maps into function complexes are equal when their evaluations are. -/
theorem hom_ext_evalMap {A X : SSet.{u}} {f g : A ⟶ funSpace L X}
    (h : (f ▷ L) ≫ evalMap L X = (g ▷ L) ≫ evalMap L X) : f = g :=
  ((exists_funSpace L X).choose_spec.choose_spec A _).unique h rfl

/-- Maps into function complexes are equal when their values are. -/
theorem hom_ext_value {A X : SSet.{u}} {f g : A ⟶ funSpace L X}
    (h : ∀ k (a : A.obj k) (l : L.obj k), value L (f.app k a) l = value L (g.app k a) l) :
    f = g := by
  refine hom_ext_evalMap L ?_
  ext k ⟨a, l⟩
  exact h k a l

/-- The function complex is the internal hom. -/
noncomputable def funIso (X : SSet.{u}) : funSpace L X ≅ (ihom L).obj X where
  hom := curry ((β_ _ _).hom ≫ evalMap L X)
  inv := funMap L ((β_ _ _).hom ≫ (ihom.ev L).app X)
  hom_inv_id := hom_ext_evalMap L (by
    rw [id_whiskerRight, Category.id_comp, comp_whiskerRight, Category.assoc, funMap_evalMap,
      BraidedCategory.braiding_naturality_left_assoc, ← uncurry_eq, uncurry_curry,
      SymmetricCategory.symmetry_assoc])
  inv_hom_id := ihom_hom_ext L (by
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, ← uncurry_eq (curry _), uncurry_curry,
      BraidedCategory.braiding_naturality_right_assoc]
    exact (congrArg (_ ≫ ·) (funMap_evalMap L _)).trans (SymmetricCategory.symmetry_assoc _ _ _))

/-- Function complexes into Kan complexes are Kan complexes. -/
theorem kanComplex_funSpace (X : SSet.{u}) [SSet.KanComplex X] :
    SSet.KanComplex (funSpace L X) :=
  have : IsIso (funIso L X).hom := ⟨_, (funIso L X).hom_inv_id, (funIso L X).inv_hom_id⟩
  kanComplex_of_isIso (funIso L X).hom

/-- The base point of a level: the constant function. -/
noncomputable def base (n : ℕ) : 𝟙_ SSet.{u} ⟶ funSpace L (F.X n) :=
  funMap L (toUnit _ ≫ F.base n)

/-- The suspension of functions, point by point. -/
noncomputable def σ (n : ℕ) : funSpace L (F.X n) ⊗ Δ[1] ⟶ funSpace L (F.X (n + 1)) :=
  funMap L (lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ evalMap L (F.X n))
    (fst _ _ ≫ snd _ _) ≫ F.σ n)

/-- The value of a suspended function. -/
theorem value_σ (n : ℕ) {k : SimplexCategoryᵒᵖ} (y : (funSpace L (F.X n)).obj k)
    (e : (Δ[1] : SSet.{u}).obj k) (l : L.obj k) :
    value L ((σ L F n).app k (y, e)) l = (F.σ n).app k (value L y l, e) :=
  value_funMap L (lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ evalMap L (F.X n))
    (fst _ _ ≫ snd _ _) ≫ F.σ n) (A := funSpace L (F.X n) ⊗ Δ[1]) (y, e) l

/-- The value of the base point. -/
theorem value_base (n : ℕ) (k : SimplexCategoryᵒᵖ) (l : L.obj k) :
    value L ((base L F n).app k PUnit.unit) l = baseAt F n k :=
  value_funMap L (toUnit _ ≫ F.base n) (A := 𝟙_ SSet.{u}) PUnit.unit l

/-- The **spectrum of functions** from `L` to `F`. -/
noncomputable def obj : SSet.Spectrum.{u} :=
  SSet.Spectrum.mk (fun n => funSpace L (F.X n)) (base L F) (σ L F)
  (fun n => hom_ext_value L fun k p l => by
    refine (value_σ L F n _ _ l).trans ?_
    exact ((congrArg (fun x => (F.σ n).app k (x, p.2)) (value_base L F n k l)).trans
      (σ_base_apply F n k p.2)).trans (value_base L F (n + 1) k l).symm)
  (fun n => hom_ext_value L fun k p l => by
    refine (value_σ L F n _ _ l).trans ?_
    exact (σ_boundary_apply F n k _ p.2.2).trans (value_base L F (n + 1) k l).symm)

variable {L F}

/-- The value of a based map at a point. -/
theorem value_baseAt (n : ℕ) (k : SimplexCategoryᵒᵖ) (l : L.obj k) :
    value L (baseAt (obj L F) n k) l = baseAt F n k :=
  value_base L F n k l

variable {E : SSet.Spectrum.{u}} {M : SSet.{u}}

/-- The family into `F` of a family into the functions. -/
noncomputable def toFamily (c : CoherentSpectrumMap E (obj L F) M) :
    CoherentSpectrumMap E F (M ⊗ L) :=
  ofApply (fun n => (α_ _ _ _).inv ≫ (c.app n ▷ L) ≫ evalMap L (F.X n))
    (fun n => lift (lift (lift (lift (fst _ _ ≫ fst _ _ ≫ fst _ _)
        (fst _ _ ≫ fst _ _ ≫ snd _ _ ≫ fst _ _)) (fst _ _ ≫ snd _ _)) (snd _ _))
      (fst _ _ ≫ fst _ _ ≫ snd _ _ ≫ snd _ _) ≫
        (c.homotopy n ▷ L) ≫ evalMap L (F.X (n + 1)))
    (fun n k κ => (congrArg (fun y => value L y κ.2) (app_base_apply c n k κ.1)).trans
      (value_baseAt n k κ.2))
    (fun n k x κ e => congrArg (fun y => value L y κ.2) (homotopy_zero_apply c n k x κ.1 e))
    (fun n k x κ e => (congrArg (fun y => value L y κ.2) (homotopy_one_apply c n k x κ.1 e)).trans
      (value_σ L F n _ e κ.2))
    (fun n k κ e h => (congrArg (fun y => value L y κ.2) (homotopy_base_apply c n k κ.1 e h)).trans
      (value_baseAt (n + 1) k κ.2))
    fun n k x κ _ h he => (congrArg (fun y => value L y κ.2)
      (homotopy_boundary_apply c n k x κ.1 he h)).trans (value_baseAt (n + 1) k κ.2)

/-- The family into the functions of a family into `F`. -/
noncomputable def ofFamily (c : CoherentSpectrumMap E F (M ⊗ L)) :
    CoherentSpectrumMap E (obj L F) M where
  app n := funMap L ((α_ _ _ _).hom ≫ c.app n)
  app_base n := hom_ext_value L fun k a l =>
    (value_funMap L _ _ l).trans ((app_base_apply c n k (a.2, l)).trans (value_baseAt n k l).symm)
  homotopy n := funMap L (lift (lift (lift (fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ fst _ _)
      (lift (fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ snd _ _) (snd _ _)))
      (fst _ _ ≫ fst _ _ ≫ snd _ _)) (fst _ _ ≫ snd _ _) ≫ c.homotopy n)
  homotopy_zero n := hom_ext_value L fun k a l => by
    obtain ⟨⟨x, μ⟩, e⟩ := a
    exact (value_funMap L _ _ l).trans ((homotopy_zero_apply c n k x (μ, l) e).trans
      (value_funMap L ((α_ (E.X (n + 1)) M L).hom ≫ c.app (n + 1))
        (((E.σ n).app k (x, e), μ) : (E.X (n + 1) ⊗ M : SSet.{u}).obj k) l).symm)
  homotopy_one n := hom_ext_value L fun k a l => by
    obtain ⟨⟨x, μ⟩, e⟩ := a
    exact (value_funMap L _ _ l).trans ((homotopy_one_apply c n k x (μ, l) e).trans
      ((congrArg (fun y => (F.σ n).app k (y, e))
        (value_funMap L ((α_ (E.X n) M L).hom ≫ c.app n)
          ((x, μ) : (E.X n ⊗ M : SSet.{u}).obj k) l).symm).trans
        (value_σ L F n _ e l).symm))
  homotopy_base n := hom_ext_value L fun k a l => by
    obtain ⟨⟨⟨_, μ⟩, e⟩, h⟩ := a
    exact (value_funMap L _ _ l).trans ((homotopy_base_apply c n k (μ, l) e h).trans
      (value_baseAt (n + 1) k l).symm)
  homotopy_boundary n := hom_ext_value L fun k a l => by
    obtain ⟨⟨⟨x, μ⟩, ⟨e, he⟩⟩, h⟩ := a
    exact (value_funMap L _ _ l).trans ((homotopy_boundary_apply c n k x (μ, l) he h).trans
      (value_baseAt (n + 1) k l).symm)

/-- **Families into the functions from `L` are the families with one parameter more.** -/
noncomputable def familyEquiv :
    CoherentSpectrumMap E (obj L F) M ≃ CoherentSpectrumMap E F (M ⊗ L) where
  toFun := toFamily
  invFun := ofFamily
  left_inv c := by
    refine CoherentSpectrumMap.ext (funext fun n => ?_) (funext fun n => ?_)
    · exact hom_ext_value L fun k a l => value_funMap L _ a l
    · exact hom_ext_value L fun k a l => value_funMap L _ a l
  right_inv c := ext_apply (fun n k x κ => value_funMap L _ _ κ.2)
    fun n k x κ e h => value_funMap L _ _ κ.2

/-- The equivalence commutes with restriction of the parameters. -/
theorem familyEquiv_precomp {M' : SSet.{u}} (g : M' ⟶ M)
    (c : CoherentSpectrumMap E (obj L F) M) :
    familyEquiv (c.precomp g) = (familyEquiv c).precomp (g ▷ L) :=
  ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- The equivalence commutes with restriction of the source. -/
theorem familyEquiv_source {E' : SSet.Spectrum.{u}} (g : E ⟶ E')
    (c : CoherentSpectrumMap E' (obj L F) M) :
    familyEquiv (source g c) = source g (familyEquiv c) :=
  ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

variable (L F)

/-- The constant functions. -/
noncomputable def const : F ⟶ obj L F :=
  SSet.Spectrum.Hom.mk (fun n => funMap L (fst (F.X n) L))
  (fun n => hom_ext_value L fun k _ l =>
    (value_funMap L _ _ l).trans (value_base L F n k l).symm)
  (fun n => hom_ext_value L fun k a l => by
    obtain ⟨x, e⟩ := a
    refine (value_funMap L _ _ l).trans ?_
    exact ((congrArg (fun y => (F.σ n).app k (y, e))
      (value_funMap L (fst (F.X n) L) x l)).symm).trans
      (value_σ L F n _ e l).symm)

variable {L} (v : 𝟙_ SSet.{u} ⟶ L)

/-- The value of the level functions at a vertex. -/
noncomputable def evalLevel (n : ℕ) : funSpace L (F.X n) ⟶ F.X n :=
  lift (𝟙 _) (toUnit _ ≫ v) ≫ evalMap L (F.X n)

/-- Evaluation of the functions at a vertex. -/
noncomputable def eval : obj L F ⟶ F :=
  SSet.Spectrum.Hom.mk (evalLevel F v)
  (fun n => by
    ext k
    exact value_base L F n k (v.app k PUnit.unit))
  (fun n => by
    ext k ⟨y, e⟩
    exact value_σ L F n y e (v.app k PUnit.unit))

/-- The value at a vertex of a constant function. -/
theorem const_eval : const L F ≫ eval F v = 𝟙 F := by
  refine SSet.Spectrum.Hom.ext (funext fun n => ?_)
  ext k x
  exact value_funMap L _ x (v.app k PUnit.unit)

/-- The family of a family followed by evaluation is its restriction to the vertex. -/
theorem postcomp_eval (c : CoherentSpectrumMap E (obj L F) M) :
    c.postcomp (eval F v) = (familyEquiv c).precomp (lift (𝟙 M) (toUnit M ≫ v)) :=
  ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

variable {F}

/-- **Evaluation is a level equivalence when the parameters are contractible.** -/
theorem isWeakEquivalence_eval (hF : ∀ n, SSet.KanComplex (F.X n))
    (hv : IsWeakEquivalence v) (n : ℕ) : IsWeakEquivalence ((eval F v).app n) := by
  have := hF n
  let e : (ihom (𝟙_ SSet.{u})).obj (F.X n) ⟶ F.X n :=
    (λ_ _).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app (F.X n)
  have he : IsIso e := by
    refine ⟨curry (λ_ _).hom, uncurry_injective ?_, ?_⟩
    · rw [uncurry_natural_left, uncurry_curry, leftUnitor_naturality, uncurry_eq]
      simp [e]
    · rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, ← uncurry_eq,
        uncurry_curry, Iso.inv_hom_id]
  have h₁ : (MonoidalClosed.pre v).app (F.X n) ≫ e =
      (λ_ _).inv ≫ (v ▷ _) ≫ (ihom.ev L).app (F.X n) := by
    rw [← uncurry_pre, uncurry_eq, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc]
  have h : (eval F v).app n =
      (funIso L (F.X n)).hom ≫ (MonoidalClosed.pre v).app (F.X n) ≫ e := by
    rw [h₁]
    ext k y
    exact (congrArg (fun t => t.app k (v.app k PUnit.unit, y))
      (uncurry_curry ((β_ L (funSpace L (F.X n))).hom ≫ evalMap L (F.X n)))).symm
  rw [h]
  have : IsIso (funIso L (F.X n)).hom :=
    ⟨_, (funIso L (F.X n)).hom_inv_id, (funIso L (F.X n)).inv_hom_id⟩
  exact (isWeakEquivalence_of_isIso (funIso L (F.X n)).hom).comp
    ((hv.pre_app _).comp (isWeakEquivalence_of_isIso e))

end CobordismProgram.Cotensor
