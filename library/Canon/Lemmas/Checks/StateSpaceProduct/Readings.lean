/-
Values of field theories at products of closed cells, read by labels.
-/
import Canon.HigherCat.ClosedCellsGamma
import Canon.HigherCat.ClosedCellsValue
import Canon.HigherCat.LoopComparison
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.LoopEquivalence
import Canon.Lemmas.Checks.StateSpaceProduct.Loops
import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.ArrowClasses
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.LoopToRelNatural

/-!
# Values of field theories at products of closed cells

A category `C` whose objects and morphisms label the objects and arrows of a Segal space is
equivalent to its homotopy category. If composition in the space matches an operation `m` on the
labels naturally, then reading the factors and the composite of a witness as labels turns
composition into `m`, as an isomorphism of functors.

A functor `V` that reads the homotopy category of a `Γ`-object at `⟨1⟩` in a category with an
operation is multiplicative when it sends a monoidal product to the product of the values,
naturally. If the endomorphisms of the unit of a symmetric monoidal higher category are labelled by
`C` with operation `m`, then reading them as labels is multiplicative. So is then the reading of the
closed cells of its resolution, and with them of the values of every field theory.

## Main statements

* `Checks.StateSpaceProduct.isEquivalence_labelFunctor`: a labelling is an equivalence.
* `Checks.StateSpaceProduct.nonempty_composite_iso_of_labels`: composition is the operation on the
  labels.
* `Checks.StateSpaceProduct.IsMultiplicative`: products go to products, naturally.
* `Checks.StateSpaceProduct.isMultiplicative_onClosedCells`: closed cells of the resolution.
* `Checks.StateSpaceProduct.IsMultiplicative.closedCellsValue`: values of field theories.
* `Checks.StateSpaceProduct.exists_isMultiplicative_of_labels`: reading labels is multiplicative.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

namespace Checks.StateSpaceProduct

noncomputable section

section Labels

variable {n : ℕ} {V W : NUpleSimplicialSpace.{u} (n + 1)} {C : Type*} [Category* C]

/-- The functor given by labels of objects and arrows that keep identities and composites. -/
def labelFunctor (lab : C → V.Obj)
    (arr : ∀ {g g' : C}, (g ⟶ g') → (V.homSpace (lab g) (lab g')).Obj)
    (hid : ∀ g, hoCat.homMk (arr (𝟙 g)) = 𝟙 (hoCat.mk (lab g)))
    (hcomp : ∀ {g g' g'' : C} (η : g ⟶ g') (θ : g' ⟶ g''),
      hoCat.homMk (arr (η ≫ θ)) = hoCat.homMk (arr η) ≫ hoCat.homMk (arr θ)) : C ⥤ hoCat V where
  obj g := hoCat.mk (lab g)
  map η := hoCat.homMk (arr η)
  map_id := hid
  map_comp := hcomp

/-- The images of the labels under a functor. -/
theorem labelFunctor_comp {D : Type*} [Category* D] {lab : C → V.Obj}
    {arr : ∀ {g g' : C}, (g ⟶ g') → (V.homSpace (lab g) (lab g')).Obj}
    {hid : ∀ g, hoCat.homMk (arr (𝟙 g)) = 𝟙 (hoCat.mk (lab g))}
    {hcomp : ∀ {g g' g'' : C} (η : g ⟶ g') (θ : g' ⟶ g''),
      hoCat.homMk (arr (η ≫ θ)) = hoCat.homMk (arr η) ≫ hoCat.homMk (arr θ)}
    (L : hoCat V ⥤ D) (h₁ : ∀ g, L.map (hoCat.homMk (arr (𝟙 g))) = 𝟙 (L.obj (hoCat.mk (lab g))))
    (h₂ : ∀ {g g' g'' : C} (η : g ⟶ g') (θ : g' ⟶ g''), L.map (hoCat.homMk (arr (η ≫ θ))) =
      L.map (hoCat.homMk (arr η)) ≫ L.map (hoCat.homMk (arr θ))) :
    labelFunctor lab arr hid hcomp ⋙ L =
      { obj g := L.obj (hoCat.mk (lab g))
        map η := L.map (hoCat.homMk (arr η))
        map_id := h₁
        map_comp := h₂ } :=
  rfl

/-- The functor of a labelling of a Segal space is an equivalence when the labels meet every class
of objects, and every class of arrows exactly once. -/
theorem isEquivalence_labelFunctor {V : NUpleSimplicialSpace.{u} 1} (hV : IsSegalSpace V.zeroSlice)
    {lab : C → V.Obj} {arr : ∀ {g g' : C}, (g ⟶ g') → (V.homSpace (lab g) (lab g')).Obj}
    {hid : ∀ g, hoCat.homMk (arr (𝟙 g)) = 𝟙 (hoCat.mk (lab g))}
    {hcomp : ∀ {g g' g'' : C} (η : g ⟶ g') (θ : g' ⟶ g''),
      hoCat.homMk (arr (η ≫ θ)) = hoCat.homMk (arr η) ≫ hoCat.homMk (arr θ)}
    (hess : ∀ w, ∃ g, IsEquivalentObj _ (lab g) w)
    (hfull : ∀ {g g' : C} (w), ∃ η : g ⟶ g', IsEquivalentObj _ (arr η) w)
    (hfaithful : ∀ {g g' : C} (η θ : g ⟶ g'), IsEquivalentObj _ (arr η) (arr θ) → η = θ) :
    (labelFunctor lab arr hid hcomp).IsEquivalence := by
  have hbij := fun g g' : C => BraidedDualizability.FFT.bijective_homMk_of_labels hV
    (fun η : g ⟶ g' => arr η) hfull hfaithful
  refine { faithful := ⟨fun h => (hbij _ _).1 h⟩, full := ⟨fun φ => (hbij _ _).2 φ⟩
           essSurj := ⟨fun y => ?_⟩ }
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 y
  exact (hess x).imp fun _ h => hoCat.nonempty_iso_of_isEquivalentObj h

open FurtherTheory.FusionLoops.FusionFieldTheory in
/-- If composition matches an operation `m` on labels naturally, then reading witnesses as labels
turns the composite into the value of `m` at the two factors. -/
theorem nonempty_composite_iso_of_labels {φ₁ φ₂ φ₃ : W ⟶ V}
    [((hoCat.map φ₁).prod' (hoCat.map φ₂)).IsEquivalence] {lab : C → V.Obj}
    {arr : ∀ {g g' : C}, (g ⟶ g') → (V.homSpace (lab g) (lab g')).Obj}
    {hid : ∀ g, hoCat.homMk (arr (𝟙 g)) = 𝟙 (hoCat.mk (lab g))}
    {hcomp : ∀ {g g' g'' : C} (η : g ⟶ g') (θ : g' ⟶ g''),
      hoCat.homMk (arr (η ≫ θ)) = hoCat.homMk (arr η) ≫ hoCat.homMk (arr θ)}
    [(labelFunctor lab arr hid hcomp).IsEquivalence] {m : C × C ⥤ C}
    (h : TCPresentation.IsNaturalComposite φ₁ φ₂ φ₃ (T := C × C) (S := fun p q => p ⟶ q)
      (fun p => lab p.1) (fun p => lab p.2) (fun p => lab (m.obj p)) (fun s => arr s.1)
      (fun s => arr s.2) fun s => arr (m.map s)) :
    Nonempty (hoCat.map φ₃ ⋙ (labelFunctor lab arr hid hcomp).inv ≅
      (hoCat.map φ₁ ⋙ (labelFunctor lab arr hid hcomp).inv).prod'
        (hoCat.map φ₂ ⋙ (labelFunctor lab arr hid hcomp).inv) ⋙ m) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, b, c, hu⟩ := exists_natIso_of_isNaturalCompositeAt ht
  let L := labelFunctor lab arr hid hcomp
  obtain ⟨T, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_functor_of_witnesses (f := hoCat.map φ₁)
    (s := hoCat.map φ₂) (c := hoCat.map φ₃) (F := CategoryTheory.Prod.fst C C ⋙ L)
    (S := CategoryTheory.Prod.snd C C ⋙ L) (G := m ⋙ L) (i := a) (j := b) (l := c)
    fun {p q} r => hu r
  have : (L.prod L).IsEquivalence := (L.asEquivalence.prod L.asEquivalence).isEquivalence_functor
  have : (T ⋙ (hoCat.map φ₁).prod' (hoCat.map φ₂)).IsEquivalence :=
    Functor.isEquivalence_of_iso ((prodFunctorToFunctorProd _ _ _).mapIso (e₁.prod e₂)).symm
      (F := L.prod L)
  have := Functor.isEquivalence_of_comp_right T ((hoCat.map φ₁).prod' (hoCat.map φ₂))
  obtain ⟨i⟩ := nonempty_iso_prod'_comp_congr m
    ⟨Functor.isoWhiskerRight e₁ L.inv ≪≫
      Functor.isoWhiskerLeft (CategoryTheory.Prod.fst C C) L.asEquivalence.unitIso.symm⟩
    ⟨Functor.isoWhiskerRight e₂ L.inv ≪≫
      Functor.isoWhiskerLeft (CategoryTheory.Prod.snd C C) L.asEquivalence.unitIso.symm⟩
  exact nonempty_iso_of_isEquivalence T ⟨Functor.isoWhiskerRight e₃ L.inv ≪≫
    Functor.isoWhiskerLeft m L.asEquivalence.unitIso.symm ≪≫ i.symm⟩

end Labels

section ClosedCells

variable {C : Type*} [Category* C]

/-- The functor `V` sends monoidal products to products for the operation `m`, naturally: its value
at the fold of an object over `⟨2⟩` is `m` of the values at the two parts. -/
def IsMultiplicative (E : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) (V : hoCat (E.obj (1 : ℕ)) ⥤ C)
    (m : C × C ⥤ C) : Prop :=
  Nonempty (hoCat.map (E.map SegalGamma.fold) ⋙ V ≅
    (hoCat.map (E.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
      (hoCat.map (E.map (SegalGamma.segalMorphism 2 1)) ⋙ V) ⋙ m)

variable {E E' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} {m : C × C ⥤ C}

/-- A map of `Γ`-objects acts on homotopy categories naturally. -/
theorem hoCat_map_comp_app (α : E ⟶ E') {l l' : SegalGamma} (g : l ⟶ l')
    (U : hoCat (E'.obj l') ⥤ C) :
    hoCat.map (E.map g) ⋙ hoCat.map (α.app l') ⋙ U =
      hoCat.map (α.app l) ⋙ hoCat.map (E'.map g) ⋙ U := by
  rw [← Functor.assoc, ← Functor.assoc, ← hoCat.map_comp, ← hoCat.map_comp, α.naturality]

/-- Reading the images under a map of `Γ`-objects by a multiplicative functor is multiplicative. -/
theorem IsMultiplicative.comp {U : hoCat (E'.obj (1 : ℕ)) ⥤ C} (h : IsMultiplicative E' U m)
    (α : E ⟶ E') : IsMultiplicative E (hoCat.map (α.app (1 : ℕ)) ⋙ U) m := by
  unfold IsMultiplicative
  rw [hoCat_map_comp_app, hoCat_map_comp_app, hoCat_map_comp_app]
  exact h.map fun i => Functor.isoWhiskerLeft _ i

/-- A functor is multiplicative when it is so on the images under a map of `Γ`-objects that is an
equivalence at `⟨2⟩`. -/
theorem IsMultiplicative.of_comp {U : hoCat (E'.obj (1 : ℕ)) ⥤ C} (α : E ⟶ E')
    [(hoCat.map (α.app (2 : ℕ))).IsEquivalence]
    (h : IsMultiplicative E (hoCat.map (α.app (1 : ℕ)) ⋙ U) m) : IsMultiplicative E' U m := by
  unfold IsMultiplicative at h
  rw [hoCat_map_comp_app, hoCat_map_comp_app, hoCat_map_comp_app] at h
  exact nonempty_iso_of_isEquivalence (hoCat.map (α.app (2 : ℕ))) h

/-- Isomorphic functors are multiplicative together. -/
theorem IsMultiplicative.of_iso {V V' : hoCat (E.obj (1 : ℕ)) ⥤ C} (h : IsMultiplicative E V m)
    (i : V ≅ V') : IsMultiplicative E V' m := by
  obtain ⟨j⟩ := h
  obtain ⟨l⟩ := nonempty_iso_prod'_comp_congr m
    ⟨Functor.isoWhiskerLeft (hoCat.map (E.map (SegalGamma.segalMorphism 2 0))) i⟩
    ⟨Functor.isoWhiskerLeft (hoCat.map (E.map (SegalGamma.segalMorphism 2 1))) i⟩
  exact ⟨(Functor.isoWhiskerLeft _ i).symm ≪≫ j ≪≫ l⟩

section Values

variable {k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)} (e : (A.obj (0 : ℕ)).Obj)

variable (A) in
/-- The loops at the images of `e` as closed cells, a map of `Γ`-objects. -/
def loopToCells : loopGamma k A e ⟶ closedCellsGamma k A where
  app l := loopToRel k (A.map (SegalGamma.unitHom l)) e
  naturality l l' f := (loopToRel_comp_relLoopingMap k _ _ (𝟙 _) (A.map f)
    (by rw [← A.map_comp, Category.id_comp]; exact congrArg A.map (SegalGamma.hom_zero_ext _ _))
    rfl (objMap_map_gammaBase A e f)).symm

variable (A) in
/-- The loops at the images of `e` as closed cells of the resolution. -/
def loopToResolution : loopGamma k A e ⟶ closedCellsGamma k (symmMonoidalFun.resolution A) :=
  loopToCells A e ≫ closedCellsGammaMap k (symmMonoidalFun.resolutionUnit A)

/-- At `⟨1⟩` this is the comparison of loops with the closed cells of the resolution. -/
theorem loopToResolution_app_one :
    (loopToResolution A e).app (1 : ℕ) = symmMonoidalFun.loopComparison k A e :=
  rfl

/-- For a symmetric monoidal target it gives equivalences of homotopy categories. -/
theorem isEquivalence_loopToResolution (hA : IsSymmetricMonoidal A) (l : SegalGamma) :
    (hoCat.map ((loopToResolution A e).app l)).IsEquivalence := by
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K) := fun m K =>
    (hA.1 m).1.kanComplex_obj ⟨0, by omega⟩ K.unop
  have kR := fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M
  exact BraidedDualizability.FFT.isEquivalence_hoCatMap ((loopToResolution A e).app l)
    (fun K => (isWeakEquivalence_loopToRel_app k _ e (kA _) (kA _)
        hA.isWeakEquivalence_toUnit_obj_zero K).comp
      (isWeakEquivalence_relLoopingMap_app k _ _
        ((symmMonoidalFun.resolutionUnit A).naturality _) (kA _) (kA _) (kR _) (kR _)
        (fun M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ M)
        (fun M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ M) K))
    (fun K => (IsNFoldSegal.iteratedLooping k (hA.1 l) _).1.kanComplex_obj 0 K.unop)
    (fun K => kanComplex_relLooping_obj k _ (kR _) (kR _) K)
    (BraidedDualizability.FFT.isSegalSpace_zeroSlice_of_isNFoldSegal
      (IsNFoldSegal.iteratedLooping k (hA.1 l) _))

/-- A functor on closed cells as one on the value at `⟨1⟩` of the functor that they form. -/
abbrev onClosedCells {d : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + d)}
    (V : hoCat (closedCells d (n := 1) A) ⥤ C) :
    hoCat ((closedCellsGamma d (n := 1) A).obj (1 : ℕ)) ⥤ C :=
  V

/-- Let `L` label the loops at the unit of a symmetric monoidal target by a category `C`, and `N`
the closed cells of its resolution in the same way. If reading the labels of loops is
multiplicative, then so is reading those of closed cells. -/
theorem isMultiplicative_resolution (hA : IsSymmetricMonoidal A)
    {X : NUpleSimplicialSpace.{u} 1} {H : X = (loopGamma k A e).obj (1 : ℕ)} {L : C ⥤ hoCat X}
    [L.IsEquivalence] {V : hoCat ((loopGamma k A e).obj (1 : ℕ)) ⥤ C} [V.IsEquivalence]
    (h : IsMultiplicative (loopGamma k A e) V m) (hV : Nonempty (hoCat.map (eqToHom H) ⋙ V ≅ L.inv))
    {N : C ⥤ hoCat ((closedCellsGamma k (symmMonoidalFun.resolution A)).obj (1 : ℕ))}
    [N.IsEquivalence] (hN : L ⋙ hoCat.map (eqToHom H ≫ (loopToResolution A e).app (1 : ℕ)) = N) :
    IsMultiplicative (closedCellsGamma k (symmMonoidalFun.resolution A)) N.inv m := by
  rw [hoCat.map_comp] at hN
  obtain ⟨i⟩ := nonempty_iso_comp_inv hV ⟨eqToIso hN⟩
  have := isEquivalence_loopToResolution e hA (2 : ℕ)
  exact IsMultiplicative.of_comp (loopToResolution A e) (h.of_iso i)

/-- The same for the labels of closed cells as a functor to their homotopy category. -/
theorem isMultiplicative_onClosedCells (hA : IsSymmetricMonoidal A)
    {X : NUpleSimplicialSpace.{u} 1}
    {H : X = iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))} {L : C ⥤ hoCat X}
    [L.IsEquivalence] {V : hoCat ((loopGamma k A e).obj (1 : ℕ)) ⥤ C} [V.IsEquivalence]
    (h : IsMultiplicative (loopGamma k A e) V m) (hV : Nonempty (hoCat.map (eqToHom H) ⋙ V ≅ L.inv))
    {N : C ⥤ hoCat (closedCells k (symmMonoidalFun.resolution A))} [iN : N.IsEquivalence]
    (hN : L ⋙ hoCat.map (eqToHom H ≫ symmMonoidalFun.loopComparison k A e) = N) :
    IsMultiplicative (closedCellsGamma k (symmMonoidalFun.resolution A)) (onClosedCells N.inv) m :=
  @isMultiplicative_resolution C _ m k A e hA X H L _ V _ h hV N iN hN

/-- If reading the closed cells of the resolution is multiplicative, then so is reading the values
of a field theory. -/
theorem IsMultiplicative.closedCellsValue
    {V : hoCat (closedCells k (symmMonoidalFun.resolution A)) ⥤ C}
    (h : IsMultiplicative (closedCellsGamma k (symmMonoidalFun.resolution A)) (onClosedCells V) m)
    {F : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)} (Z : (symmMonoidalFun F A).Obj) :
    IsMultiplicative (closedCellsGamma k F)
      (onClosedCells (hoCat.map (symmMonoidalFun.closedCellsValue k Z) ⋙ V)) m :=
  h.comp (closedCellsGammaMap k (symmMonoidalFun.strictify Z))

end Values

end ClosedCells

section LabelledLoops

variable {C : Type*} [Category* C]

/-- A reading of the endomorphisms of an object `f` of `X` that turns composition into an operation
is one of the endomorphisms of `f'` in `X'`, for an equal pair `(X', f')`. -/
theorem exists_reading_of_eq {n : ℕ} {X X' : NUpleSimplicialSpace.{u} (n + 2)} {f : X.Obj}
    {f' : X'.Obj} (h : (⟨X, f⟩ : Σ X : NUpleSimplicialSpace.{u} (n + 2), X.Obj) = ⟨X', f'⟩)
    (V : hoCat (X.homSpace f f) ⥤ C) [V.IsEquivalence] {m : C × C ⥤ C} {I : C}
    (hI : Nonempty (V.obj (hoCat.mk (X.idHom f)) ≅ I))
    (hV : Nonempty (hoCat.map (X.compComposite f f f) ⋙ V ≅
      (hoCat.map (X.compFirst f f f) ⋙ V).prod' (hoCat.map (X.compSecond f f f) ⋙ V) ⋙ m)) :
    ∃ V' : hoCat (X'.homSpace f' f') ⥤ C, V'.IsEquivalence ∧
      Nonempty (V'.obj (hoCat.mk (X'.idHom f')) ≅ I) ∧
      Nonempty (hoCat.map (X'.compComposite f' f' f') ⋙ V' ≅
        (hoCat.map (X'.compFirst f' f' f') ⋙ V').prod' (hoCat.map (X'.compSecond f' f' f') ⋙ V') ⋙
          m) ∧
      ∀ H : X.homSpace f f = X'.homSpace f' f', Nonempty (hoCat.map (eqToHom H) ⋙ V' ≅ V) := by
  cases h
  refine ⟨V, ‹_›, hI, hV, fun H => ?_⟩
  rw [eqToHom_refl, hoCat.map_id]
  exact ⟨Iso.refl V⟩

variable {M : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hM : IsSymmetricMonoidal M)
  (cM : ∀ l, IsCompleteNFoldSegal (M.obj l)) (b : ∀ l : SegalGamma, (M.obj l).Obj)
  (hb : ∀ {l l' : SegalGamma} (f : l ⟶ l'), objMap (M.map f) (b l) = b l')

include hM cM in
/-- Let `C` label the endomorphisms of an object `f` of `X`, with composition given by an operation
`m` with unit `I`. If `(X, f)` is the unit of a symmetric monoidal higher category, with
endomorphisms `E`, then reading labels there sends monoidal products to products. -/
theorem exists_isMultiplicative_of_labels {E : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (hE : endGamma M b hb = E) {X : NUpleSimplicialSpace.{u} 2} {f : X.Obj}
    (h : (⟨X, f⟩ : Σ X : NUpleSimplicialSpace.{u} 2, X.Obj) =
      ⟨M.obj (1 : ℕ), b (1 : ℕ)⟩)
    {lab : C → (X.homSpace f f).Obj}
    {arr : ∀ {g g' : C}, (g ⟶ g') → ((X.homSpace f f).homSpace (lab g) (lab g')).Obj}
    {hid : ∀ g, hoCat.homMk (arr (𝟙 g)) = 𝟙 (hoCat.mk (lab g))}
    {hcomp : ∀ {g g' g'' : C} (η : g ⟶ g') (θ : g' ⟶ g''),
      hoCat.homMk (arr (η ≫ θ)) = hoCat.homMk (arr η) ≫ hoCat.homMk (arr θ)}
    [(labelFunctor lab arr hid hcomp).IsEquivalence] {m : C × C ⥤ C} {I : C}
    (hr : Nonempty ((𝟭 C).prod' ((Functor.const C).obj I) ⋙ m ≅ 𝟭 C))
    (hl : Nonempty (((Functor.const C).obj I).prod' (𝟭 C) ⋙ m ≅ 𝟭 C))
    (hI : IsEquivalentObj _ (lab I) (X.idHom f))
    (hc : TCPresentation.IsNaturalComposite (X.compFirst f f f) (X.compSecond f f f)
      (X.compComposite f f f) (T := C × C) (S := fun p q => p ⟶ q) (fun p => lab p.1)
      (fun p => lab p.2) (fun p => lab (m.obj p)) (fun s => arr s.1) (fun s => arr s.2)
      fun s => arr (m.map s)) :
    ∃ V : hoCat (E.obj (1 : ℕ)) ⥤ C, V.IsEquivalence ∧ IsMultiplicative E V m ∧
      ∀ H : X.homSpace f f = E.obj (1 : ℕ),
        Nonempty (hoCat.map (eqToHom H) ⋙ V ≅ (labelFunctor lab arr hid hcomp).inv) := by
  subst hE
  have cX : IsCompleteNFoldSegal X := by
    rw [show X = M.obj (1 : ℕ) from congrArg Sigma.fst h]
    exact cM _
  have := FurtherTheory.FusionLoops.BraidedDualizability.Reading.isEquivalence_sidesFunctor cX f f f
  let L := labelFunctor lab arr hid hcomp
  have hI' : Nonempty (L.inv.obj (hoCat.mk (X.idHom f)) ≅ I) :=
    (hoCat.nonempty_iso_of_isEquivalentObj hI).map fun i =>
      L.inv.mapIso i.symm ≪≫ (L.asEquivalence.unitIso.app I).symm
  have hL := nonempty_composite_iso_of_labels hc
  obtain ⟨V, hV, hVI, hVc, hVe⟩ := exists_reading_of_eq h L.inv (m := m) hI' hL
  have key := nonempty_fold_iso hM (cM (2 : ℕ)) b hb hr hl hVI hVc
  dsimp +instances only [endGamma, IsMultiplicative]
  exact ⟨V, hV, key, hVe⟩

end LabelledLoops

end

end Checks.StateSpaceProduct
