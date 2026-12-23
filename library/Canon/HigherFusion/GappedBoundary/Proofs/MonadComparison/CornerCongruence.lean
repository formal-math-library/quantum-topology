import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellQuotient
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.HomotopyPaths

/-!
# Classes up to a corner

Let an endomorphism of the value of the first map be given at every step into the module, and
suppose that over a cell of two such steps, or of a step beside one that is not, an endomorphism
of the composable pair goes to the given one at one side, to an identity at the other and to the
given one at the composite. Then classes whose isomorphisms agree after the endomorphisms form a
congruence.

## Main definitions

* `HigherFusion.ClassChart.Transfers`: an endomorphism over a composite with given images.
* `HigherFusion.CornerFamily`, `HigherFusion.CornerFamily.IsNatural`: the endomorphisms.
* `HigherFusion.CornerFamily.Rel`: equality after them.
* `HigherFusion.StepFrame`: the objects and rows of a step, `HigherFusion.CornerFamily.ofSteps`:
  endomorphisms given at every framed step.

## Main results

* `HigherFusion.ClassChart.Transfers.comp_classIso_eq`
* `HigherFusion.CornerFamily.isStepCongruence_rel`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

section Chart

variable {D : Type} [SmallCategory D] {W R : D ⥤ SSet.{0}} {ρ : W ⟶ R} {S : D ⥤ Type}
  {μ μ' : S ⋙ discrete ⟶ W} {h : μ ≫ ρ = μ' ≫ ρ} {k k₀ k₁ k₂ : D} {w : S.obj k} {w' : S.obj k₀}
  {w₀ : S.obj k₀} {w₁ : S.obj k₁} {w₂ : S.obj k₂}

namespace ClassChart

/-- A map of spaces carries an endomorphism of the first object to another. -/
def Carries {C : ClassChart ρ μ μ' h w} {C' : ClassChart ρ μ μ' h w'} (f : C.space ⟶ C'.space)
    (η : hoCat.mk C.self ⟶ hoCat.mk C.self) (e : hoCat.mk C'.self ⟶ hoCat.mk C'.self) :
    Prop :=
  ∃ hf : objMap f C.self = C'.self,
    eqToHom (congrArg hoCat.mk hf).symm ≫ (hoCat.map f).map η =
      e ≫ eqToHom (congrArg hoCat.mk hf).symm

/-- An endomorphism before the isomorphism of a restricted class. -/
theorem comp_classIso_map {C : ClassChart ρ μ μ' h w} {C' : ClassChart ρ μ μ' h w'}
    {u : k ⟶ k₀} (hw : S.map u w = w') (f : C.space ⟶ C'.space)
    (hf : C.toFillers ≫ (fillers ρ μ).map u = f.app (op (zeroIndex 1)) ≫ C'.toFillers)
    (hV : IsCompleteNFoldSegal C.space) (hV' : IsCompleteNFoldSegal C'.space)
    (hK : SSet.KanComplex ((fillers ρ μ).obj k₀)) {η : hoCat.mk C.self ⟶ hoCat.mk C.self}
    {e : hoCat.mk C'.self ⟶ hoCat.mk C'.self} (he : Carries f η e)
    {c : (fillerClasses ρ μ μ' h).obj k} (hc : (fillerClassesπ ρ μ μ' h).app k c = w)
    (hc' : (fillerClassesπ ρ μ μ' h).app k₀ ((fillerClasses ρ μ μ' h).map u c) = w') :
    e ≫ (C'.classIso hV' _ hc').hom =
      eqToHom (congrArg hoCat.mk (objMap_self hw f hf).symm) ≫
        (hoCat.map f).map (η ≫ (C.classIso hV c hc).hom) ≫
          eqToHom (congrArg hoCat.mk (objMap_other hw f hf)) := by
  obtain ⟨hq, he⟩ := he
  have key : ∀ {P Q R S : hoCat C'.space} (a : P ⟶ Q) (i : Q ⟶ R) (b : R ⟶ S) (g : Q ⟶ Q)
      (e : P ⟶ P) (j : Q ⟶ R), a ≫ g = e ≫ a → j = g ≫ i → e ≫ a ≫ i ≫ b = a ≫ j ≫ b :=
    fun a i b g e j eq ej => by rw [ej, Category.assoc, ← Category.assoc e, ← eq, Category.assoc]
  rw [classIso_map hw f hf hV hV' hK hc hc']
  exact key _ _ _ _ _ _ he (Functor.map_comp _ _ _)

/-- An endomorphism over a composite transfers three endomorphisms: some chart over it maps to
the three, determined by the first two, and has an endomorphism that goes to them. -/
def Transfers (u₀ : k ⟶ k₀) (u₁ : k ⟶ k₁) (u₂ : k ⟶ k₂) (w : S.obj k)
    {C₀ : ClassChart ρ μ μ' h w₀} {C₁ : ClassChart ρ μ μ' h w₁} {C₂ : ClassChart ρ μ μ' h w₂}
    (e₀ : hoCat.mk C₀.self ⟶ hoCat.mk C₀.self) (e₁ : hoCat.mk C₁.self ⟶ hoCat.mk C₁.self)
    (e₂ : hoCat.mk C₂.self ⟶ hoCat.mk C₂.self) : Prop :=
  S.map u₀ w = w₀ ∧ S.map u₁ w = w₁ ∧ S.map u₂ w = w₂ ∧
    ∃ (C : ClassChart ρ μ μ' h w) (f₀ : C.space ⟶ C₀.space) (f₁ : C.space ⟶ C₁.space)
      (f₂ : C.space ⟶ C₂.space), IsCompleteNFoldSegal C.space ∧
      C.toFillers ≫ (fillers ρ μ).map u₀ = f₀.app (op (zeroIndex 1)) ≫ C₀.toFillers ∧
      C.toFillers ≫ (fillers ρ μ).map u₁ = f₁.app (op (zeroIndex 1)) ≫ C₁.toFillers ∧
      C.toFillers ≫ (fillers ρ μ).map u₂ = f₂.app (op (zeroIndex 1)) ≫ C₂.toFillers ∧
      ((hoCat.map f₀).prod' (hoCat.map f₁)).Faithful ∧
      ∃ η, Carries f₀ η e₀ ∧ Carries f₁ η e₁ ∧ Carries f₂ η e₂

/-- **Classes that agree after the endomorphisms at two sides agree after that at the
composite.** -/
theorem Transfers.comp_classIso_eq {u₀ : k ⟶ k₀} {u₁ : k ⟶ k₁} {u₂ : k ⟶ k₂}
    {C₀ : ClassChart ρ μ μ' h w₀} {C₁ : ClassChart ρ μ μ' h w₁} {C₂ : ClassChart ρ μ μ' h w₂}
    {e₀ : hoCat.mk C₀.self ⟶ hoCat.mk C₀.self} {e₁ : hoCat.mk C₁.self ⟶ hoCat.mk C₁.self}
    {e₂ : hoCat.mk C₂.self ⟶ hoCat.mk C₂.self} (T : Transfers u₀ u₁ u₂ w e₀ e₁ e₂)
    (hV₀ : IsCompleteNFoldSegal C₀.space) (hV₁ : IsCompleteNFoldSegal C₁.space)
    (hV₂ : IsCompleteNFoldSegal C₂.space) (hK : ∀ k, SSet.KanComplex ((fillers ρ μ).obj k))
    {c c' : (fillerClasses ρ μ μ' h).obj k} (hc : (fillerClassesπ ρ μ μ' h).app k c = w)
    (hc' : (fillerClassesπ ρ μ μ' h).app k c' = w) {d₀ d₀'} {d₁ d₁'} {d₂ d₂'}
    (eq₀ : e₀ ≫ (C₀.classIso hV₀ ((fillerClasses ρ μ μ' h).map u₀ c) d₀).hom =
      e₀ ≫ (C₀.classIso hV₀ ((fillerClasses ρ μ μ' h).map u₀ c') d₀').hom)
    (eq₁ : e₁ ≫ (C₁.classIso hV₁ ((fillerClasses ρ μ μ' h).map u₁ c) d₁).hom =
      e₁ ≫ (C₁.classIso hV₁ ((fillerClasses ρ μ μ' h).map u₁ c') d₁').hom) :
    e₂ ≫ (C₂.classIso hV₂ ((fillerClasses ρ μ μ' h).map u₂ c) d₂).hom =
      e₂ ≫ (C₂.classIso hV₂ ((fillerClasses ρ μ μ' h).map u₂ c') d₂').hom := by
  obtain ⟨hw₀, hw₁, hw₂, C, f₀, f₁, f₂, hV, h₀, h₁, h₂, hf, η, k₀', k₁', k₂'⟩ := T
  rw [comp_classIso_map hw₀ f₀ h₀ hV hV₀ (hK _) k₀' hc d₀,
    comp_classIso_map hw₀ f₀ h₀ hV hV₀ (hK _) k₀' hc' d₀'] at eq₀
  rw [comp_classIso_map hw₁ f₁ h₁ hV hV₁ (hK _) k₁' hc d₁,
    comp_classIso_map hw₁ f₁ h₁ hV hV₁ (hK _) k₁' hc' d₁'] at eq₁
  rw [comp_classIso_map hw₂ f₂ h₂ hV hV₂ (hK _) k₂' hc d₂,
    comp_classIso_map hw₂ f₂ h₂ hV hV₂ (hK _) k₂' hc' d₂']
  suffices eq : η ≫ (C.classIso hV c hc).hom = η ≫ (C.classIso hV c' hc').hom by rw [eq]
  have cancel : ∀ {V : Type} [SmallCategory V] {P Q R S : V} (p : P = Q) (q : R = S)
      {i i' : Q ⟶ R}, eqToHom p ≫ i ≫ eqToHom q = eqToHom p ≫ i' ≫ eqToHom q → i = i' :=
    fun p q _ _ eq => by subst p q; simpa using eq
  exact ((hoCat.map f₀).prod' (hoCat.map f₁)).map_injective
    (Prod.ext (cancel _ _ eq₀) (cancel _ _ eq₁))

end ClassChart

end Chart

section Corner

variable {W R : (MultiSimplex 2)ᵒᵖ ⥤ SSet.{0}} {ρ : W ⟶ R}
  {μ μ' : rightModuleCells₂ ⋙ discrete ⟶ W} {h : μ ≫ ρ = μ' ≫ ρ}

/-- Charts for the classes over a square, at most one at each, with an endomorphism of the value
of the first map in each. -/
structure CornerFamily (ρ : W ⟶ R) (μ μ' : rightModuleCells₂ ⋙ discrete ⟶ W)
    (h : μ ≫ ρ = μ' ≫ ρ) where
  /-- The indices of the charts. -/
  Frame : rightModuleCells₂.obj (op (biIndex 1 1)) → Type
  subsingleton_frame : ∀ w, Subsingleton (Frame w)
  /-- The chart of an index. -/
  chart : ∀ {w}, Frame w → ClassChart ρ μ μ' h w
  isComplete_chart : ∀ {w} (F : Frame w), IsCompleteNFoldSegal (chart F).space
  /-- The endomorphism. -/
  endo : ∀ {w} (F : Frame w), hoCat.mk (chart F).self ⟶ hoCat.mk (chart F).self

variable (Γ : CornerFamily ρ μ μ' h)

/-- Over the composites a corner transfers from either step into the module. -/
structure CornerFamily.IsNatural : Prop where
  /-- Along rows, from the first step. -/
  vcomp_left : ∀ v : rightModuleCells₂.obj (op (biIndex 1 2)),
    (gridOf v).obj 0 = 1 → (gridOf v).obj 1 = 2 →
      ∃ (w₀ w₁ w₂ : _) (F₀ : Γ.Frame w₀) (F₁ : Γ.Frame w₁) (F₂ : Γ.Frame w₂),
        ClassChart.Transfers (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 2)).op
          (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 0)).op
          (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 1)).op v
          (C₁ := Γ.chart F₁) (Γ.endo F₀) (𝟙 _) (Γ.endo F₂)
  /-- Along rows, from the second step. -/
  vcomp_right : ∀ v : rightModuleCells₂.obj (op (biIndex 1 2)),
    (gridOf v).obj 0 = 1 → (gridOf v).obj 1 = 2 →
      ∃ (w₀ w₁ w₂ : _) (F₀ : Γ.Frame w₀) (F₁ : Γ.Frame w₁) (F₂ : Γ.Frame w₂),
        ClassChart.Transfers (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 2)).op
          (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 0)).op
          (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 1)).op v
          (C₀ := Γ.chart F₀) (𝟙 _) (Γ.endo F₁) (Γ.endo F₂)
  /-- Along segments, after a step of the monad. -/
  hcomp_monad : ∀ v : rightModuleCells₂.obj (op (biIndex 2 1)),
    (gridOf v).obj 0 = 1 → (gridOf v).obj 1 = 1 → (gridOf v).obj 2 = 2 →
      ∃ (w₀ w₁ w₂ : _) (F₀ : Γ.Frame w₀) (F₁ : Γ.Frame w₁) (F₂ : Γ.Frame w₂),
        ClassChart.Transfers (biHom (K := biIndex 2 1) (SimplexCategory.δ 2) (𝟙 ⦋1⦌)).op
          (biHom (K := biIndex 2 1) (SimplexCategory.δ 0) (𝟙 ⦋1⦌)).op
          (biHom (K := biIndex 2 1) (SimplexCategory.δ 1) (𝟙 ⦋1⦌)).op v
          (C₀ := Γ.chart F₀) (𝟙 _) (Γ.endo F₁) (Γ.endo F₂)
  /-- Along segments, before an idle step. -/
  hcomp_idle : ∀ v : rightModuleCells₂.obj (op (biIndex 2 1)),
    (gridOf v).obj 0 = 1 → (gridOf v).obj 1 = 2 →
      ∃ (w₀ w₁ w₂ : _) (F₀ : Γ.Frame w₀) (F₁ : Γ.Frame w₁) (F₂ : Γ.Frame w₂),
        ClassChart.Transfers (biHom (K := biIndex 2 1) (SimplexCategory.δ 2) (𝟙 ⦋1⦌)).op
          (biHom (K := biIndex 2 1) (SimplexCategory.δ 0) (𝟙 ⦋1⦌)).op
          (biHom (K := biIndex 2 1) (SimplexCategory.δ 1) (𝟙 ⦋1⦌)).op v
          (C₁ := Γ.chart F₁) (Γ.endo F₀) (𝟙 _) (Γ.endo F₂)

/-- **Equality after the corner**: classes over a step into the module, compared after it. -/
def CornerFamily.Rel (c c' : (fillerClasses ρ μ μ' h).obj (op (biIndex 1 1))) : Prop :=
  c = c' ∨ (fillerClassesπ ρ μ μ' h).app _ c' = (fillerClassesπ ρ μ μ' h).app _ c ∧
    ((gridOf ((fillerClassesπ ρ μ μ' h).app _ c)).obj 0 = 1 ∧
      (gridOf ((fillerClassesπ ρ μ μ' h).app _ c)).obj 1 = 2) ∧
    ∀ w (F : Γ.Frame w) (hc : (fillerClassesπ ρ μ μ' h).app _ c = w)
      (hc' : (fillerClassesπ ρ μ μ' h).app _ c' = w),
      Γ.endo F ≫ ((Γ.chart F).classIso (Γ.isComplete_chart F) c hc).hom =
        Γ.endo F ≫ ((Γ.chart F).classIso (Γ.isComplete_chart F) c' hc').hom

namespace CornerFamily

variable {Γ}

/-- Agreement in a frame of the cell. -/
theorem Rel.comp_classIso_eq {c c' : (fillerClasses ρ μ μ' h).obj (op (biIndex 1 1))}
    (r : Γ.Rel c c') {w : rightModuleCells₂.obj (op (biIndex 1 1))} (F : Γ.Frame w)
    (hc : (fillerClassesπ ρ μ μ' h).app _ c = w) (hc' : (fillerClassesπ ρ μ μ' h).app _ c' = w) :
    Γ.endo F ≫ ((Γ.chart F).classIso (Γ.isComplete_chart F) c hc).hom =
      Γ.endo F ≫ ((Γ.chart F).classIso (Γ.isComplete_chart F) c' hc').hom := by
  rcases r with rfl | ⟨_, _, a⟩
  · rfl
  · exact a w F hc hc'

/-- Classes whose agreement in one frame is known are related. -/
theorem rel_of_comp_classIso_eq {c c' : (fillerClasses ρ μ μ' h).obj (op (biIndex 1 1))}
    {w : rightModuleCells₂.obj (op (biIndex 1 1))} (F : Γ.Frame w)
    (hc : (fillerClassesπ ρ μ μ' h).app _ c = w) (hc' : (fillerClassesπ ρ μ μ' h).app _ c' = w)
    (h₁ : (gridOf w).obj 0 = 1) (h₂ : (gridOf w).obj 1 = 2)
    (he : Γ.endo F ≫ ((Γ.chart F).classIso (Γ.isComplete_chart F) c hc).hom =
      Γ.endo F ≫ ((Γ.chart F).classIso (Γ.isComplete_chart F) c' hc').hom) :
    Γ.Rel c c' := by
  subst hc
  refine .inr ⟨hc', ⟨h₁, h₂⟩, fun w G g g' => ?_⟩
  subst g
  obtain rfl := (Γ.subsingleton_frame _).elim F G
  exact he

/-- Related classes lie over one cell. -/
theorem Rel.app_eq {c c' : (fillerClasses ρ μ μ' h).obj (op (biIndex 1 1))} (r : Γ.Rel c c') :
    (fillerClassesπ ρ μ μ' h).app _ c = (fillerClassesπ ρ μ μ' h).app _ c' := by
  rcases r with rfl | ⟨e', -, -⟩
  exacts [rfl, e'.symm]

/-- Equality after the corner is an equivalence relation. -/
theorem equivalence_rel : Equivalence Γ.Rel where
  refl c := .inl rfl
  symm {c c'} r := by
    rcases r with rfl | ⟨e', hs, a⟩
    · exact .inl rfl
    · exact .inr ⟨e'.symm, e'.symm ▸ hs, fun w F g g' => (a w F g' g).symm⟩
  trans {c c' c''} r r' := by
    rcases r with rfl | ⟨e', hs, a⟩
    · exact r'
    · refine .inr ⟨r'.app_eq.symm.trans e', hs, fun w F g g' => ?_⟩
      exact (a w F g (e'.trans g)).trans (r'.comp_classIso_eq F (e'.trans g) g')

/-- Related classes at two sides of a transfer give related classes at the composite. -/
theorem rel_of_transfers (hK : ∀ k, SSet.KanComplex ((fillers ρ μ).obj k))
    {k : (MultiSimplex 2)ᵒᵖ} {v : rightModuleCells₂.obj k} {u₀ u₁ u₂ : k ⟶ op (biIndex 1 1)}
    {w₀ w₁ w₂ : rightModuleCells₂.obj (op (biIndex 1 1))} {F₀ : Γ.Frame w₀}
    {F₁ : Γ.Frame w₁} {F₂ : Γ.Frame w₂}
    {e₀ : hoCat.mk (Γ.chart F₀).self ⟶ hoCat.mk (Γ.chart F₀).self}
    {e₁ : hoCat.mk (Γ.chart F₁).self ⟶ hoCat.mk (Γ.chart F₁).self}
    (T : ClassChart.Transfers u₀ u₁ u₂ v e₀ e₁ (Γ.endo F₂)) (h₁ : (gridOf w₂).obj 0 = 1)
    (h₂ : (gridOf w₂).obj 1 = 2) {c c' : (fillerClasses ρ μ μ' h).obj k}
    (hc : (fillerClassesπ ρ μ μ' h).app _ c = v) (hc' : (fillerClassesπ ρ μ μ' h).app _ c' = v)
    (eq₀ : ∀ d d', e₀ ≫ ((Γ.chart F₀).classIso (Γ.isComplete_chart F₀)
        ((fillerClasses ρ μ μ' h).map u₀ c) d).hom =
      e₀ ≫ ((Γ.chart F₀).classIso (Γ.isComplete_chart F₀)
        ((fillerClasses ρ μ μ' h).map u₀ c') d').hom)
    (eq₁ : ∀ d d', e₁ ≫ ((Γ.chart F₁).classIso (Γ.isComplete_chart F₁)
        ((fillerClasses ρ μ μ' h).map u₁ c) d).hom =
      e₁ ≫ ((Γ.chart F₁).classIso (Γ.isComplete_chart F₁)
        ((fillerClasses ρ μ μ' h).map u₁ c') d').hom) :
    Γ.Rel ((fillerClasses ρ μ μ' h).map u₂ c) ((fillerClasses ρ μ μ' h).map u₂ c') := by
  have app : ∀ (u : k ⟶ op (biIndex 1 1)) (w : rightModuleCells₂.obj (op (biIndex 1 1))),
      rightModuleCells₂.map u v = w → ∀ d : (fillerClasses ρ μ μ' h).obj k,
        (fillerClassesπ ρ μ μ' h).app _ d = v →
          (fillerClassesπ ρ μ μ' h).app _ ((fillerClasses ρ μ μ' h).map u d) = w :=
    fun u w hu d hd =>
    (ConcreteCategory.congr_hom ((fillerClassesπ ρ μ μ' h).naturality u) d).trans
      ((congrArg (rightModuleCells₂.map u) hd).trans hu)
  exact rel_of_comp_classIso_eq F₂ (app u₂ w₂ T.2.2.1 c hc) (app u₂ w₂ T.2.2.1 c' hc') h₁ h₂
    (T.comp_classIso_eq _ _ _ hK hc hc'
      (eq₀ (app u₀ w₀ T.1 c hc) (app u₀ w₀ T.1 c' hc'))
      (eq₁ (app u₁ w₁ T.2.1 c hc) (app u₁ w₁ T.2.1 c' hc')))

open CellElements in
/-- **Equality after a natural corner is a congruence.** -/
theorem isStepCongruence_rel (hK : ∀ k, SSet.KanComplex ((fillers ρ μ).obj k))
    (hp : IsProductOverSteps (fillerClassesπ ρ μ μ' h)) (he : Γ.IsNatural) :
    IsStepCongruence (fillerClassesπ ρ μ μ' h) Γ.Rel := by
  have fv : ∀ (d : (fillerClasses ρ μ μ' h).obj (op (biIndex 1 2))) (φ : ⦋1⦌ ⟶ ⦋2⦌) (r s : Fin 3)
      (hrs : r ≤ s), SimplexCategory.mkOfLe r s hrs = φ →
      face d 0 1 (Fin.zero_le _) r s hrs =
        (fillerClasses ρ μ μ' h).map (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) φ).op d := by
    rintro d _ r s hrs rfl
    exact congrArg (fun t => (fillerClasses ρ μ μ' h).map (Quiver.Hom.op t) d)
      (funext fun i => by fin_cases i <;> exact SimplexCategory.Hom.ext_one_left _ _)
  have fh : ∀ (d : (fillerClasses ρ μ μ' h).obj (op (biIndex 2 1))) (φ : ⦋1⦌ ⟶ ⦋2⦌) (i j : Fin 3)
      (hij : i ≤ j), SimplexCategory.mkOfLe i j hij = φ →
      face d i j hij 0 1 (Fin.zero_le _) =
        (fillerClasses ρ μ μ' h).map (biHom (K := biIndex 2 1) φ (𝟙 ⦋1⦌)).op d := by
    rintro d _ i j hij rfl
    exact congrArg (fun t => (fillerClasses ρ μ μ' h).map (Quiver.Hom.op t) d)
      (funext fun i => by fin_cases i <;> exact SimplexCategory.Hom.ext_one_left _ _)
  have d₂ : ∀ hh, SimplexCategory.mkOfLe (0 : Fin 3) 1 hh = SimplexCategory.δ 2 := fun _ =>
    SimplexCategory.Hom.ext_one_left _ _
  have d₀ : ∀ hh, SimplexCategory.mkOfLe (1 : Fin 3) 2 hh = SimplexCategory.δ 0 := fun _ =>
    SimplexCategory.Hom.ext_one_left _ _
  have d₁ : ∀ hh, SimplexCategory.mkOfLe (0 : Fin 3) 2 hh = SimplexCategory.δ 1 := fun _ =>
    SimplexCategory.Hom.ext_one_left _ _
  refine ⟨equivalence_rel, fun r => r.app_eq, fun r => r.imp id fun r => r.2.1, ?_, ?_, ?_,
    ?_⟩
  · intro x x' y n m q hx hy r
    have hx' : Shaped (fillerClassesπ ρ μ μ' h) x' 2 n m := by rw [Shaped, ← r.app_eq]; exact hx
    obtain ⟨c, rfl, rfl⟩ := exists_vcomp hp hx hy
    obtain ⟨c', rfl, hy'⟩ := exists_vcomp hp hx' hy
    have hcc : (fillerClassesπ ρ μ μ' h).app _ c' = (fillerClassesπ ρ μ μ' h).app _ c :=
      eq_of_stepAt_eq Nat.one_pos Nat.two_pos fun i s => by
        refine (ConcreteCategory.congr_hom ((fillerClassesπ ρ μ μ' h).naturality _) c').symm.trans
          (Eq.trans ?_ (ConcreteCategory.congr_hom ((fillerClassesπ ρ μ μ' h).naturality _) c))
        fin_cases i; fin_cases s
        exacts [r.app_eq.symm, congrArg ((fillerClassesπ ρ μ μ' h).app _) hy']
    rw [vcomp_face hp, ← hy', vcomp_face hp]
    obtain ⟨w₀, w₁, w₂, F₀, F₁, F₂, T⟩ := he.vcomp_left ((fillerClassesπ ρ μ μ' h).app _ c)
      ((face_obj_zero _ c 0 1 _ 0 1 _).symm.trans hx.obj_zero)
      ((face_obj_one _ c 0 1 _ 0 1 _).symm.trans hx.obj_one)
    rw [fv c _ _ _ _ (d₁ _), fv c' _ _ _ _ (d₁ _)]
    refine rel_of_transfers hK T ?_ ?_ rfl hcc (fun d d' => ?_) fun d d' => ?_
    · rw [← T.2.2.1]; exact (face_obj_zero _ c 0 1 _ 0 1 _).symm.trans hx.obj_zero
    · rw [← T.2.2.1]; exact (face_obj_one _ c 0 1 _ 0 1 _).symm.trans hx.obj_one
    · rw [fv c _ _ _ _ (d₂ _), fv c' _ _ _ _ (d₂ _)] at r
      exact r.comp_classIso_eq F₀ d d'
    · rw [fv c _ _ _ _ (d₀ _), fv c' _ _ _ _ (d₀ _)] at hy'
      simp only [hy']
  · intro x y y' n m q hx hy r
    have hy' : Shaped (fillerClassesπ ρ μ μ' h) y' 2 m q := by rw [Shaped, ← r.app_eq]; exact hy
    obtain ⟨c, rfl, rfl⟩ := exists_vcomp hp hx hy
    obtain ⟨c', hx', rfl⟩ := exists_vcomp hp hx hy'
    have hcc : (fillerClassesπ ρ μ μ' h).app _ c' = (fillerClassesπ ρ μ μ' h).app _ c :=
      eq_of_stepAt_eq Nat.one_pos Nat.two_pos fun i s => by
        refine (ConcreteCategory.congr_hom ((fillerClassesπ ρ μ μ' h).naturality _) c').symm.trans
          (Eq.trans ?_ (ConcreteCategory.congr_hom ((fillerClassesπ ρ μ μ' h).naturality _) c))
        fin_cases i; fin_cases s
        exacts [congrArg ((fillerClassesπ ρ μ μ' h).app _) hx', r.app_eq.symm]
    rw [vcomp_face hp, ← hx', vcomp_face hp]
    obtain ⟨w₀, w₁, w₂, F₀, F₁, F₂, T⟩ := he.vcomp_right ((fillerClassesπ ρ μ μ' h).app _ c)
      ((face_obj_zero _ c 0 1 _ 0 1 _).symm.trans hx.obj_zero)
      ((face_obj_one _ c 0 1 _ 0 1 _).symm.trans hx.obj_one)
    rw [fv c _ _ _ _ (d₁ _), fv c' _ _ _ _ (d₁ _)]
    refine rel_of_transfers hK T ?_ ?_ rfl hcc (fun d d' => ?_) fun d d' => ?_
    · rw [← T.2.2.1]; exact (face_obj_zero _ c 0 1 _ 0 1 _).symm.trans hx.obj_zero
    · rw [← T.2.2.1]; exact (face_obj_one _ c 0 1 _ 0 1 _).symm.trans hx.obj_one
    · rw [fv c _ _ _ _ (d₂ _), fv c' _ _ _ _ (d₂ _)] at hx'
      simp only [hx']
    · rw [fv c _ _ _ _ (d₀ _), fv c' _ _ _ _ (d₀ _)] at r
      exact r.comp_classIso_eq F₁ d d'
  · intro g x x' n m n' m' hg hx r
    have hx' : Shaped (fillerClassesπ ρ μ μ' h) x' 2 n' m' := by rw [Shaped, ← r.app_eq]; exact hx
    obtain ⟨c, rfl, rfl⟩ := exists_hcomp hp hg hx
    obtain ⟨c', hg', rfl⟩ := exists_hcomp hp hg hx'
    have hcc : (fillerClassesπ ρ μ μ' h).app _ c' = (fillerClassesπ ρ μ μ' h).app _ c :=
      eq_of_stepAt_eq Nat.two_pos Nat.one_pos fun i s => by
        refine (ConcreteCategory.congr_hom ((fillerClassesπ ρ μ μ' h).naturality _) c').symm.trans
          (Eq.trans ?_ (ConcreteCategory.congr_hom ((fillerClassesπ ρ μ μ' h).naturality _) c))
        fin_cases s; fin_cases i
        exacts [congrArg ((fillerClassesπ ρ μ μ' h).app _) hg', r.app_eq.symm]
    rw [hcomp_face hp, ← hg', hcomp_face hp]
    obtain ⟨w₀, w₁, w₂, F₀, F₁, F₂, T⟩ := he.hcomp_monad ((fillerClassesπ ρ μ μ' h).app _ c)
      ((face_obj_zero _ c 0 1 _ 0 1 _).symm.trans hg.obj_zero)
      ((face_obj_one _ c 0 1 _ 0 1 _).symm.trans hg.obj_one)
      ((face_obj_one _ c 1 2 _ 0 1 _).symm.trans hx.obj_one)
    rw [fh c _ _ _ _ (d₁ _), fh c' _ _ _ _ (d₁ _)]
    refine rel_of_transfers hK T ?_ ?_ rfl hcc (fun d d' => ?_) fun d d' => ?_
    · rw [← T.2.2.1]; exact (face_obj_zero _ c 0 1 _ 0 1 _).symm.trans hg.obj_zero
    · rw [← T.2.2.1]; exact (face_obj_one _ c 1 2 _ 0 1 _).symm.trans hx.obj_one
    · rw [fh c _ _ _ _ (d₂ _), fh c' _ _ _ _ (d₂ _)] at hg'
      simp only [hg']
    · rw [fh c _ _ _ _ (d₀ _), fh c' _ _ _ _ (d₀ _)] at r
      exact r.comp_classIso_eq F₁ d d'
  · intro x x' z n m hx hz r
    have hx' : Shaped (fillerClassesπ ρ μ μ' h) x' 2 n m := by rw [Shaped, ← r.app_eq]; exact hx
    have ex : ∀ x'' : (fillerClasses ρ μ μ' h).obj (op (biIndex 1 1)),
        Shaped (fillerClassesπ ρ μ μ' h) x'' 2 n m →
          ∃ c : (fillerClasses ρ μ μ' h).obj (op (biIndex 2 1)),
          face c 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) = x'' ∧
            face c 1 2 (by decide) 0 1 (Fin.zero_le _) = z := fun x'' hx'' => by
      obtain ⟨w, -, hw⟩ := exists_of_steps hp Nat.one_pos (a := 2) (fun i _ => ![x'', z] i)
        ![1, 2, (gridOf ((fillerClassesπ ρ μ μ' h).app _ z)).obj 1]
        (fun i => by
          fin_cases i
          exacts [CellElements.one_ne, hx''.obj_one ▸ gridOf_obj_ne_zero _ _,
            gridOf_obj_ne_zero _ _])
        (fun i _ => by fin_cases i; exacts [hx''.obj_zero, hz])
        (fun i _ => by fin_cases i; exacts [hx''.obj_one, rfl])
        (fun i r s h => by omega)
      exact ⟨w, hw 0 0, hw 1 0⟩
    obtain ⟨c, rfl, rfl⟩ := ex x hx
    obtain ⟨c', rfl, hz'⟩ := ex x' hx'
    have hcc : (fillerClassesπ ρ μ μ' h).app _ c' = (fillerClassesπ ρ μ μ' h).app _ c :=
      eq_of_stepAt_eq Nat.two_pos Nat.one_pos fun i s => by
        refine (ConcreteCategory.congr_hom ((fillerClassesπ ρ μ μ' h).naturality _) c').symm.trans
          (Eq.trans ?_ (ConcreteCategory.congr_hom ((fillerClassesπ ρ μ μ' h).naturality _) c))
        fin_cases s; fin_cases i
        exacts [r.app_eq.symm, congrArg ((fillerClassesπ ρ μ μ' h).app _) hz']
    rw [hcomp_face hp, ← hz', hcomp_face hp]
    have h₁ := (face_obj_one _ c 0 1 _ 0 1 _).symm.trans hx.obj_one
    obtain ⟨w₀, w₁, w₂, F₀, F₁, F₂, T⟩ := he.hcomp_idle ((fillerClassesπ ρ μ μ' h).app _ c)
      ((face_obj_zero _ c 0 1 _ 0 1 _).symm.trans hx.obj_zero) h₁
    rw [fh c _ _ _ _ (d₁ _), fh c' _ _ _ _ (d₁ _)]
    have top : (gridOf ((fillerClassesπ ρ μ μ' h).app _ c)).obj 2 = 2 := by
      refine le_antisymm (Fin.le_last _) ?_
      exact h₁.symm.le.trans ((gridOf ((fillerClassesπ ρ μ μ' h).app _ c)).obj_monotone
        (by decide : (1 : Fin 3) ≤ 2))
    refine rel_of_transfers hK T ?_ ?_ rfl hcc (fun d d' => ?_) fun d d' => ?_
    · rw [← T.2.2.1]; exact (face_obj_zero _ c 0 1 _ 0 1 _).symm.trans hx.obj_zero
    · rw [← T.2.2.1]; exact top
    · rw [fh c _ _ _ _ (d₂ _), fh c' _ _ _ _ (d₂ _)] at r
      exact r.comp_classIso_eq F₀ d d'
    · rw [fh c _ _ _ _ (d₀ _), fh c' _ _ _ _ (d₀ _)] at hz'
      simp only [hz']

end CornerFamily

end Corner

variable {X : NUpleSimplicialSpace.{0} 3}
  {μ μ' : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}

/-- The objects and rows of a step. -/
structure StepFrame (μ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
    (w : rightModuleCells₂.obj (op (biIndex 1 1))) where
  /-- The first object. -/
  fst : X.Obj
  /-- The second object. -/
  snd : X.Obj
  over : IsOver μ ![fst, snd] w
  /-- The first row. -/
  source : (arrowsSpan fst snd).space.Obj
  /-- The second row. -/
  target : (arrowsSpan fst snd).space.Obj
  isRow_source : IsRow μ (arrowsSpan fst snd) (rightModuleCells₂.map (biHom (K := biIndex 1 1)
    (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) source
  isRow_target : IsRow μ (arrowsSpan fst snd) (rightModuleCells₂.map (biHom (K := biIndex 1 1)
    (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) target

/-- The objects of a cell are unique. -/
theorem IsOver.objects_eq {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
    {μ : S ⋙ discrete ⟶ (truncation 2 1).obj X} {a b : ℕ} {o o' : Fin (a + 1) → X.Obj}
    {w : S.obj (op (biIndex a b))} (hw : IsOver μ o w) (hw' : IsOver μ o' w) : o = o' := by
  funext v
  have e := (hw v).trans (hw' v).symm
  let K : MultiSimplex 3 := (consFunctor 2).obj (⦋0⦌, (consFunctor 1).obj (⦋b⦌, zeroIndex 1))
  let back := (unnestedMap X 0 b ≫ X.map (fromZero K).op).app (op ⦋0⦌)
  have key : ∀ x : X.Obj,
      back ((nestedMap X 0 b).app (op ⦋0⦌) ((X.map (toZero K).op).app (op ⦋0⦌) x)) = x :=
    fun x => by
    refine (congrArg ((X.map (fromZero K).op).app (op ⦋0⦌)) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (nestedMap_unnestedMap X 0 b) (op ⦋0⦌)) _)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp
      (toZero K).op (fromZero K).op) (op ⦋0⦌)) x).symm.trans ?_
    rw [← op_comp, hom_zeroIndex_ext (fromZero K ≫ toZero K) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  exact (key _).symm.trans ((congrArg back e).trans (key _))

instance (w : rightModuleCells₂.obj (op (biIndex 1 1))) : Subsingleton (StepFrame μ w) :=
  ⟨fun ⟨x, y, hw, A, T, hA, hT⟩ ⟨x', y', hw', A', T', hA', hT'⟩ => by
    have e := hw.objects_eq hw'
    obtain rfl : x = x' := congrFun e (0 : Fin 2)
    obtain rfl : y = y' := congrFun e (1 : Fin 2)
    obtain rfl : A = A' := hA.unique hA'
    obtain rfl : T = T' := hT.unique hT'
    rfl⟩

variable (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)

/-- The chart of a framed step. -/
abbrev StepFrame.chart {w : rightModuleCells₂.obj (op (biIndex 1 1))} (F : StepFrame μ w) :
    ClassChart (rowsMap 1 (arrowFillers μ)) (arrowSelf μ) (arrowLift μ μ' h)
      (arrowSelf_comp_rowsMap μ μ' h) w :=
  pairsChart μ μ' h (arrowsSpan F.fst F.snd) w F.over F.source F.target F.isRow_source
    F.isRow_target

/-- The corner family of endomorphisms given at every framed step. -/
def CornerFamily.ofSteps (hV : ∀ x y : X.Obj, IsCompleteNFoldSegal (X.homSpace x y))
    (e : ∀ {w} (F : StepFrame μ w), hoCat.mk (F.chart h).self ⟶ hoCat.mk (F.chart h).self) :
    CornerFamily (rowsMap 1 (arrowFillers μ)) (arrowSelf μ) (arrowLift μ μ' h)
      (arrowSelf_comp_rowsMap μ μ' h) where
  Frame := StepFrame μ
  subsingleton_frame _ := inferInstance
  chart F := F.chart h
  isComplete_chart F := isCompleteNFoldSegal_homSpace (hV F.fst F.snd) _ _
  endo F := e F

end HigherFusion
