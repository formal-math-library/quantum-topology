/-
Products of strict double loops.
-/
import Canon.Lemmas.CircleCore.StrictGrids

/-!
# Products of strict double loops

If a braided category is the category of double loops, then its tensor product is the composition
of strict double loops, in both directions. Here the factors and the composite may be any double
loops that are equal to the faces of the strict grid.

## Main definitions and results

* `AdditionalLemmas.CircleCore.productAt`: a natural product of values, at a point with named faces.
* `AdditionalLemmas.CircleCore.IsAssociative`, `AdditionalLemmas.CircleCore.IsInterchange`: the laws of such
  products.
* `AdditionalLemmas.CircleCore.loopValue`: the value of a strict double loop.
* `AdditionalLemmas.CircleCore.alongProduct`, `AdditionalLemmas.CircleCore.acrossProduct`: the products along
  the first and the second direction, with `alongProduct_assoc`, `acrossProduct_assoc` and
  `product_interchange`.
-/

universe u v w

open CategoryTheory Simplicial MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion SimplexCategory

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]

section Named

variable {m : ℕ} {Q Q₂ Q₂' Q₃ : NUpleSimplicialSpace.{u} (m + 1)} {d₀ d₁ d₂ : Q₂ ⟶ Q}
  {d₀' d₁' d₂' : Q₂' ⟶ Q} {F : hoCat Q ⥤ B}

/-- A product of the values of two faces, at a point whose faces have names. -/
def productAt (τ : (hoCat.map d₀ ⋙ F).prod' (hoCat.map d₂ ⋙ F) ⋙ tensor B ≅ hoCat.map d₁ ⋙ F)
    (t : Q₂.Obj) {a b c : Q.Obj} (ha : objMap d₀ t = a) (hb : objMap d₂ t = b)
    (hc : objMap d₁ t = c) :
    F.obj (hoCat.mk a) ⊗ F.obj (hoCat.mk b) ≅ F.obj (hoCat.mk c) :=
  (eqToIso (congrArg (fun p => F.obj (hoCat.mk p)) ha.symm) ⊗ᵢ
    eqToIso (congrArg (fun p => F.obj (hoCat.mk p)) hb.symm)) ≪≫ τ.app (hoCat.mk t) ≪≫
      (eqToIso (congrArg (fun p => F.obj (hoCat.mk p)) hc.symm)).symm

/-- A product of values is associative at the points of `Q₃`: the two ways to compose three
factors agree. -/
def IsAssociative
    (τ : (hoCat.map d₀ ⋙ F).prod' (hoCat.map d₂ ⋙ F) ⋙ tensor B ≅ hoCat.map d₁ ⋙ F)
    (e : Fin 4 → (Q₃ ⟶ Q₂)) : Prop :=
  ∀ (T : Q₃.Obj) (t : Fin 4 → Q₂.Obj) (_ : ∀ i, objMap (e i) T = t i) {a b c ab bc abc : Q.Obj}
    (h₀ : objMap d₀ (t 0) = a) (h₀' : objMap d₂ (t 0) = b) (h₀'' : objMap d₁ (t 0) = ab)
    (h₁ : objMap d₀ (t 1) = a) (h₁' : objMap d₂ (t 1) = bc) (h₁'' : objMap d₁ (t 1) = abc)
    (h₂ : objMap d₀ (t 2) = ab) (h₂' : objMap d₂ (t 2) = c) (h₂'' : objMap d₁ (t 2) = abc)
    (h₃ : objMap d₀ (t 3) = b) (h₃' : objMap d₂ (t 3) = c) (h₃'' : objMap d₁ (t 3) = bc),
    (α_ _ _ _).hom ≫ (F.obj (hoCat.mk a) ◁ (productAt τ (t 3) h₃ h₃' h₃'').hom) ≫
        (productAt τ (t 1) h₁ h₁' h₁'').hom =
      ((productAt τ (t 0) h₀ h₀' h₀'').hom ▷ F.obj (hoCat.mk c)) ≫
        (productAt τ (t 2) h₂ h₂' h₂'').hom

/-- The interchange of two products at the points of `Q₃`: four factors may be composed first by
one product and then by the other, after exchange of the inner two. -/
def IsInterchange [BraidedCategory B]
    (τ : (hoCat.map d₀ ⋙ F).prod' (hoCat.map d₂ ⋙ F) ⋙ tensor B ≅ hoCat.map d₁ ⋙ F)
    (τ' : (hoCat.map d₀' ⋙ F).prod' (hoCat.map d₂' ⋙ F) ⋙ tensor B ≅ hoCat.map d₁' ⋙ F)
    (e : Fin 3 → (Q₃ ⟶ Q₂)) (e' : Fin 3 → (Q₃ ⟶ Q₂')) : Prop :=
  ∀ (T : Q₃.Obj) (t : Fin 3 → Q₂.Obj) (_ : ∀ i, objMap (e i) T = t i) (t' : Fin 3 → Q₂'.Obj)
    (_ : ∀ i, objMap (e' i) T = t' i) {a : Fin 3 → Fin 3 → Q.Obj}
    (h₀ : ∀ j, objMap d₀ (t j) = a 0 j) (h₁ : ∀ j, objMap d₁ (t j) = a 1 j)
    (h₂ : ∀ j, objMap d₂ (t j) = a 2 j) (h₀' : ∀ i, objMap d₀' (t' i) = a i 0)
    (h₁' : ∀ i, objMap d₁' (t' i) = a i 1) (h₂' : ∀ i, objMap d₂' (t' i) = a i 2),
    tensorμ _ _ _ _ ≫
        ((productAt τ (t 0) (h₀ 0) (h₂ 0) (h₁ 0)).hom ⊗ₘ
          (productAt τ (t 2) (h₀ 2) (h₂ 2) (h₁ 2)).hom) ≫
          (productAt τ' (t' 1) (h₀' 1) (h₂' 1) (h₁' 1)).hom =
      ((productAt τ' (t' 0) (h₀' 0) (h₂' 0) (h₁' 0)).hom ⊗ₘ
          (productAt τ' (t' 2) (h₀' 2) (h₂' 2) (h₁' 2)).hom) ≫
        (productAt τ (t 1) (h₀ 1) (h₂ 1) (h₁ 1)).hom

end Named

/-- An associativity law, read at equal objects. -/
theorem associativity_conj {a b c d e f a' b' c' d' e' f' : B} (pa : a = a')
    (pb : b = b') (pc : c = c') (pd : d = d') (pe : e = e') (pf : f = f') {M₀ : a' ⊗ b' ⟶ d'}
    {M₁ : a' ⊗ e' ⟶ f'} {M₂ : d' ⊗ c' ⟶ f'} {M₃ : b' ⊗ c' ⟶ e'}
    (h : (α_ a' b' c').hom ≫ (a' ◁ M₃) ≫ M₁ = (M₀ ▷ c') ≫ M₂) :
    (α_ a b c).hom ≫ (a ◁ ((eqToHom pb ⊗ₘ eqToHom pc) ≫ M₃ ≫ eqToHom pe.symm)) ≫
        (eqToHom pa ⊗ₘ eqToHom pe) ≫ M₁ ≫ eqToHom pf.symm =
      (((eqToHom pa ⊗ₘ eqToHom pb) ≫ M₀ ≫ eqToHom pd.symm) ▷ c) ≫
        (eqToHom pd ⊗ₘ eqToHom pc) ≫ M₂ ≫ eqToHom pf.symm := by
  subst pa pb pc pd pe pf
  simpa using h

/-- A map between tensor products, read at equal objects. -/
theorem conj_symm {a b d a' b' d' : B} (ha : a = a') (hb : b = b') (hd : d = d')
    (τ : a ⊗ b ≅ d) : (((eqToIso ha).symm ⊗ᵢ (eqToIso hb).symm) ≪≫ τ ≪≫ eqToIso hd).hom =
      ((eqToIso ha.symm ⊗ᵢ eqToIso hb.symm) ≪≫ τ ≪≫ (eqToIso hd.symm).symm).hom :=
  rfl

section Values

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj} {C : Type*} [Category* C]
  (G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ C)

/-- Structure maps of strict grids compose. -/
theorem strictGrids.map_comp_map {a a' a'' b b' b'' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b)
    (φ' : a'' ⟶ a') (ψ' : b'' ⟶ b') :
    strictGrids.map (x := x) φ ψ ≫ strictGrids.map φ' ψ' = strictGrids.map (φ' ≫ φ) (ψ' ≫ ψ) := by
  rw [← cancel_mono (strictGrids.ι a'' b''), Category.assoc, strictGrids.map_ι, strictGrids.map_ι,
    ← Category.assoc, strictGrids.map_ι]
  simp only [Category.assoc, op_comp, Functor.map_comp, curryMap_comp, NatTrans.comp_app,
    NatTrans.naturality_assoc]

/-- Structure maps of strict grids compose, at points. -/
theorem strictGrids.objMap_map_map {a a' a'' b b' b'' : SimplexCategory} {φ : a' ⟶ a} {ψ : b' ⟶ b}
    {φ' : a'' ⟶ a'} {ψ' : b'' ⟶ b'} {φ'' : a'' ⟶ a} {ψ'' : b'' ⟶ b} (h : φ' ≫ φ = φ'')
    (h' : ψ' ≫ ψ = ψ'') (T : (strictGrids x a b).Obj) :
    objMap (strictGrids.map φ' ψ') (objMap (strictGrids.map φ ψ) T) =
      objMap (strictGrids.map φ'' ψ'') T := by
  subst h h'
  exact congrArg (fun t => objMap t T) (strictGrids.map_comp_map φ ψ φ' ψ')

/-- A functor of double loops, at the cells of a strict grid. -/
theorem map_comp_toLoops {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ b) :
    hoCat.map (strictGrids.map f g) ⋙ hoCat.map toLoops ⋙ G =
      hoCat.map (toGrids a b) ⋙ cellFunctor X x G f g := by
  rw [cellFunctor, edgeFunctor, ← Functor.assoc, ← Functor.assoc, ← Functor.assoc,
    ← hoCat.map_comp, ← hoCat.map_comp, ← hoCat.map_comp, Category.assoc, toGrids_comp_cell]

/-- A functor of double loops, at the cells of a column of a strict grid. -/
theorem map_comp_toLoops' {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ b) :
    hoCat.map (strictGrids.map f g) ⋙ hoCat.map toLoops ⋙ G =
      hoCat.map (toGrids a b ≫ gridColumn X x f) ⋙
        edgeFunctor (X.homSpace x x) (X.idHom x) G g := by
  rw [map_comp_toLoops, cellFunctor, ← Functor.assoc, ← hoCat.map_comp]

end Values

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj} [BraidedCategory B]
  (c : LoopComparisons X x B)

/-- The value of a strict double loop. -/
abbrev loopValue : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B :=
  hoCat.map toLoops ⋙ c.realize

/-- The product of two strict double loops along the first direction. -/
def alongProduct : (hoCat.map (strictGrids.map (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ loopValue c).prod'
    (hoCat.map (strictGrids.map (δ (2 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ loopValue c) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (δ (1 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ loopValue c :=
  conjTensorIso (hoCat.map (toGrids ⦋2⦌ ⦋1⦌)) (map_comp_toLoops _ _ _) (map_comp_toLoops _ _ _)
    (map_comp_toLoops _ _ _) c.alongIso

/-- The product of two strict double loops along the second direction. -/
def acrossProduct : (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (0 : Fin 3))) ⋙ loopValue c).prod'
    (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (2 : Fin 3))) ⋙ loopValue c) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (1 : Fin 3))) ⋙ loopValue c :=
  conjTensorIso (hoCat.map (toGrids ⦋1⦌ ⦋2⦌ ≫ gridColumn X x (𝟙 ⦋1⦌))) (map_comp_toLoops' _ _ _)
    (map_comp_toLoops' _ _ _) (map_comp_toLoops' _ _ _) c.tensorIso

/-- The edges that two faces of a tetrahedron share. -/
theorem edges_of_faces : δ (0 : Fin 3) ≫ δ (1 : Fin 4) = δ (0 : Fin 3) ≫ δ (0 : Fin 4) ∧
    δ (2 : Fin 3) ≫ δ (1 : Fin 4) = δ (1 : Fin 3) ≫ δ (3 : Fin 4) ∧
    δ (1 : Fin 3) ≫ δ (1 : Fin 4) = δ (1 : Fin 3) ≫ δ (2 : Fin 4) ∧
    δ (0 : Fin 3) ≫ δ (2 : Fin 4) = δ (1 : Fin 3) ≫ δ (0 : Fin 4) ∧
    δ (2 : Fin 3) ≫ δ (2 : Fin 4) = δ (2 : Fin 3) ≫ δ (3 : Fin 4) ∧
    δ (0 : Fin 3) ≫ δ (3 : Fin 4) = δ (2 : Fin 3) ≫ δ (0 : Fin 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> rfl

/-- The product along the first direction in a longer row. -/
theorem productAt_alongProduct {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a}
    (hp : δ (0 : Fin 3) ≫ φ = p) (hq : δ (2 : Fin 3) ≫ φ = q) (hr : δ (1 : Fin 3) ≫ φ = r)
    (T : (strictGrids x a ⦋1⦌).Obj) {t : (strictGrids x ⦋2⦌ ⦋1⦌).Obj}
    (ht : objMap (strictGrids.map φ (𝟙 ⦋1⦌)) T = t) {u v w : (strictGrids x ⦋1⦌ ⦋1⦌).Obj}
    (hu : objMap (strictGrids.map (δ 0) (𝟙 ⦋1⦌)) t = u)
    (hv : objMap (strictGrids.map (δ 2) (𝟙 ⦋1⦌)) t = v)
    (hw : objMap (strictGrids.map (δ 1) (𝟙 ⦋1⦌)) t = w)
    (pu : (loopValue c).obj (hoCat.mk u) = (cellFunctor X x c.realize p (𝟙 ⦋1⦌)).obj
      ((hoCat.map (toGrids a ⦋1⦌)).obj (hoCat.mk T)))
    (pv : (loopValue c).obj (hoCat.mk v) = (cellFunctor X x c.realize q (𝟙 ⦋1⦌)).obj
      ((hoCat.map (toGrids a ⦋1⦌)).obj (hoCat.mk T)))
    (pw : (loopValue c).obj (hoCat.mk w) = (cellFunctor X x c.realize r (𝟙 ⦋1⦌)).obj
      ((hoCat.map (toGrids a ⦋1⦌)).obj (hoCat.mk T))) :
    (productAt (alongProduct c) t hu hv hw).hom = (eqToHom pu ⊗ₘ eqToHom pv) ≫
      (Supplements.alongIsoAt c.realize c.alongIso φ hp hq hr
        ((hoCat.map (toGrids a ⦋1⦌)).obj (hoCat.mk T))).hom ≫ eqToHom pw.symm := by
  refine conjTensorIso_conj_hom (hoCat.map (toGrids ⦋2⦌ ⦋1⦌)) (map_comp_toLoops _ _ _)
    (map_comp_toLoops _ _ _) (map_comp_toLoops _ _ _) c.alongIso (U := hoCat.mk t) ?_ _ _ _ _ _ _
    pu pv pw
  subst ht
  exact congrArg hoCat.mk (congrArg (fun t => objMap t T) (toGrids_comp_map φ (𝟙 ⦋1⦌)).symm)

/-- The value of a cell of a strict grid. -/
theorem loopValue_obj {a b : SimplexCategory} {T : (strictGrids x a b).Obj} {f : ⦋1⦌ ⟶ a}
    {g : ⦋1⦌ ⟶ b} {u : (strictGrids x ⦋1⦌ ⦋1⦌).Obj} (h : objMap (strictGrids.map f g) T = u) :
    (loopValue c).obj (hoCat.mk u) =
      (cellFunctor X x c.realize f g).obj ((hoCat.map (toGrids a b)).obj (hoCat.mk T)) := by
  subst h
  exact obj_eq_of_eq_comp (map_comp_toLoops c.realize f g) (hoCat.mk T)

/-- The product along the first direction is associative. -/
theorem alongProduct_assoc :
    IsAssociative (alongProduct c) fun i => strictGrids.map (x := x) (δ (i : Fin 4)) (𝟙 ⦋1⦌) := by
  intro T t ht u v w uv vw uvw h₀ h₀' h₀'' h₁ h₁' h₁'' h₂ h₂' h₂'' h₃ h₃' h₃''
  have key {i : Fin 4} {j : Fin 3} {q} (h : objMap (strictGrids.map (δ j) (𝟙 ⦋1⦌)) (t i) = q) {f}
      (hf : δ j ≫ δ i = f) : (loopValue c).obj (hoCat.mk q) =
        (cellFunctor X x c.realize f (𝟙 ⦋1⦌)).obj
          ((hoCat.map (toGrids ⦋3⦌ ⦋1⦌)).obj (hoCat.mk T)) := by
    refine loopValue_obj c ?_
    rw [← h, ← ht]
    exact (strictGrids.objMap_map_map hf (Category.comp_id _) T).symm
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := edges_of_faces
  rw [productAt_alongProduct c _ rfl rfl rfl T (ht 0) h₀ h₀' h₀'' (key h₀ rfl) (key h₀' rfl)
      (key h₀'' rfl),
    productAt_alongProduct c _ e₁ e₂ e₃ T (ht 1) h₁ h₁' h₁'' (key h₁ e₁) (key h₁' e₂) (key h₁'' e₃),
    productAt_alongProduct c _ e₄ e₅ rfl T (ht 2) h₂ h₂' h₂'' (key h₂ e₄) (key h₂' e₅)
      (key h₂'' rfl),
    productAt_alongProduct c _ e₆ rfl rfl T (ht 3) h₃ h₃' h₃'' (key h₃ e₆) (key h₃' rfl)
      (key h₃'' rfl)]
  exact associativity_conj (key h₀ rfl) (key h₀' rfl) (key h₂' e₅) (key h₂ e₄) (key h₃'' rfl)
    (key h₂'' rfl) (c.alongAssociator_eq ((hoCat.map (toGrids ⦋3⦌ ⦋1⦌)).obj (hoCat.mk T)))

/-- The product along the second direction in a column of a larger grid. -/
theorem productAt_acrossProduct {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (ψ : ⦋2⦌ ⟶ b)
    {p q r : ⦋1⦌ ⟶ b} (hp : δ (0 : Fin 3) ≫ ψ = p) (hq : δ (2 : Fin 3) ≫ ψ = q)
    (hr : δ (1 : Fin 3) ≫ ψ = r) (T : (strictGrids x a b).Obj) {t : (strictGrids x ⦋1⦌ ⦋2⦌).Obj}
    (ht : objMap (strictGrids.map f ψ) T = t) {u v w : (strictGrids x ⦋1⦌ ⦋1⦌).Obj}
    (hu : objMap (strictGrids.map (𝟙 ⦋1⦌) (δ 0)) t = u)
    (hv : objMap (strictGrids.map (𝟙 ⦋1⦌) (δ 2)) t = v)
    (hw : objMap (strictGrids.map (𝟙 ⦋1⦌) (δ 1)) t = w)
    (pu : (loopValue c).obj (hoCat.mk u) = (cellFunctor X x c.realize f p).obj
      ((hoCat.map (toGrids a b)).obj (hoCat.mk T)))
    (pv : (loopValue c).obj (hoCat.mk v) = (cellFunctor X x c.realize f q).obj
      ((hoCat.map (toGrids a b)).obj (hoCat.mk T)))
    (pw : (loopValue c).obj (hoCat.mk w) = (cellFunctor X x c.realize f r).obj
      ((hoCat.map (toGrids a b)).obj (hoCat.mk T))) :
    (productAt (acrossProduct c) t hu hv hw).hom = (eqToHom pu ⊗ₘ eqToHom pv) ≫
      (compositeIsoAt (X.homSpace x x) (X.idHom x) c.realize c.tensorIso ψ hp hq hr
        ((hoCat.map (gridColumn X x f)).obj ((hoCat.map (toGrids a b)).obj (hoCat.mk T)))).hom ≫
          eqToHom pw.symm := by
  refine conjTensorIso_conj_hom (hoCat.map (toGrids ⦋1⦌ ⦋2⦌ ≫ gridColumn X x (𝟙 ⦋1⦌)))
    (map_comp_toLoops' _ _ _) (map_comp_toLoops' _ _ _) (map_comp_toLoops' _ _ _) c.tensorIso
    (U := hoCat.mk t) ?_ _ _ _ _ _ _ pu pv pw
  subst ht
  have h : strictGrids.map f ψ ≫ toGrids ⦋1⦌ ⦋2⦌ ≫ gridColumn X x (𝟙 ⦋1⦌) =
      toGrids a b ≫ gridColumn X x f ≫ endChainsMap (X.idHom x) ψ := by
    rw [← Category.assoc, ← toGrids_comp_map, Category.assoc, gridMap_comp_gridColumn,
      Category.id_comp]
  exact congrArg hoCat.mk (congrArg (fun t => objMap t T) h)

/-- The product along the second direction is associative. -/
theorem acrossProduct_assoc :
    IsAssociative (acrossProduct c) fun i => strictGrids.map (x := x) (𝟙 ⦋1⦌) (δ (i : Fin 4)) := by
  intro T t ht u v w uv vw uvw h₀ h₀' h₀'' h₁ h₁' h₁'' h₂ h₂' h₂'' h₃ h₃' h₃''
  have key {i : Fin 4} {j : Fin 3} {q} (h : objMap (strictGrids.map (𝟙 ⦋1⦌) (δ j)) (t i) = q) {f}
      (hf : δ j ≫ δ i = f) : (loopValue c).obj (hoCat.mk q) =
        (cellFunctor X x c.realize (𝟙 ⦋1⦌) f).obj
          ((hoCat.map (toGrids ⦋1⦌ ⦋3⦌)).obj (hoCat.mk T)) := by
    refine loopValue_obj c ?_
    rw [← h, ← ht]
    exact (strictGrids.objMap_map_map (Category.comp_id _) hf T).symm
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := edges_of_faces
  rw [productAt_acrossProduct c _ _ rfl rfl rfl T (ht 0) h₀ h₀' h₀'' (key h₀ rfl) (key h₀' rfl)
      (key h₀'' rfl),
    productAt_acrossProduct c _ _ e₁ e₂ e₃ T (ht 1) h₁ h₁' h₁'' (key h₁ e₁) (key h₁' e₂)
      (key h₁'' e₃),
    productAt_acrossProduct c _ _ e₄ e₅ rfl T (ht 2) h₂ h₂' h₂'' (key h₂ e₄) (key h₂' e₅)
      (key h₂'' rfl),
    productAt_acrossProduct c _ _ e₆ rfl rfl T (ht 3) h₃ h₃' h₃'' (key h₃ e₆) (key h₃' rfl)
      (key h₃'' rfl)]
  exact associativity_conj (key h₀ rfl) (key h₀' rfl) (key h₂' e₅) (key h₂ e₄) (key h₃'' rfl)
    (key h₂'' rfl) (c.associator_eq ((hoCat.map (gridColumn X x (𝟙 ⦋1⦌))).obj
      ((hoCat.map (toGrids ⦋1⦌ ⦋3⦌)).obj (hoCat.mk T))))

/-- **The interchange of the two products is the braiding.** -/
theorem product_interchange :
    IsInterchange (alongProduct c) (acrossProduct c)
      (fun j => strictGrids.map (x := x) (𝟙 ⦋2⦌) (δ (j : Fin 3)))
      fun i => strictGrids.map (δ (i : Fin 3)) (𝟙 ⦋2⦌) := by
  intro T t ht t' ht' a h₀ h₁ h₂ h₀' h₁' h₂'
  let T' := (hoCat.map (toGrids ⦋2⦌ ⦋2⦌)).obj (hoCat.mk T)
  have hrow (j : Fin 3) : (hoCat.map (toGrids ⦋2⦌ ⦋1⦌)).obj (hoCat.mk (t j)) =
      (gridRow j).obj T' := by
    rw [← ht]
    exact congrArg hoCat.mk (congrArg (fun t => objMap t T) (toGrids_comp_map _ _).symm)
  have hcol (i : Fin 3) : (hoCat.map (toGrids ⦋1⦌ ⦋2⦌ ≫ gridColumn X x (𝟙 ⦋1⦌))).obj
      (hoCat.mk (t' i)) = (hoCat.map (gridColumn X x (δ i))).obj T' := by
    rw [← ht']
    have h : strictGrids.map (δ i) (𝟙 ⦋2⦌) ≫ toGrids ⦋1⦌ ⦋2⦌ ≫ gridColumn X x (𝟙 ⦋1⦌) =
        toGrids ⦋2⦌ ⦋2⦌ ≫ gridColumn X x (δ i) := by
      rw [← Category.assoc, ← toGrids_comp_map, Category.assoc, gridMap_comp_gridColumn,
        Category.id_comp, show endChainsMap (X.idHom x) (𝟙 ⦋2⦌) = 𝟙 _ from
          (endChains _ (X.idHom x)).map_id (Opposite.op ⦋2⦌), Category.comp_id]
    exact congrArg hoCat.mk (congrArg (fun t => objMap t T) h)
  have pa (i j : Fin 3) : (loopValue c).obj (hoCat.mk (a i j)) =
      (c.rowValue (δ i)).obj ((gridRow j).obj T') := by
    have h : objMap (strictGrids.map (δ i) (𝟙 ⦋1⦌)) (t j) = a i j := by
      fin_cases i
      exacts [h₀ j, h₁ j, h₂ j]
    exact (loopValue_obj c h).trans (congrArg (c.rowValue (δ i)).obj (hrow j))
  have along (j : Fin 3) : (productAt (alongProduct c) (t j) (h₀ j) (h₂ j) (h₁ j)).hom =
      (eqToHom (pa 0 j) ⊗ₘ eqToHom (pa 2 j)) ≫ (c.alongIso.app ((gridRow j).obj T')).hom ≫
        eqToHom (pa 1 j).symm := by
    refine (conjTensorIso_conj_hom (hoCat.map (toGrids ⦋2⦌ ⦋1⦌)) (map_comp_toLoops _ _ _)
      (map_comp_toLoops _ _ _) (map_comp_toLoops _ _ _) c.alongIso (hrow j) _ _ _ rfl rfl rfl
      (pa 0 j) (pa 2 j) (pa 1 j)).trans ?_
    simp
  have across (i : Fin 3) : (productAt (acrossProduct c) (t' i) (h₀' i) (h₂' i) (h₁' i)).hom =
      (eqToHom (pa i 0) ⊗ₘ eqToHom (pa i 2)) ≫ (c.rowIso (δ i) T').hom ≫
        eqToHom (pa i 1).symm := by
    have hv (j : Fin 3) : (c.rowValue (δ i)).obj ((gridRow j).obj T') =
        (edgeFunctor _ _ c.realize (δ j)).obj ((hoCat.map (gridColumn X x (δ i))).obj T') := by
      have h : gridMap X x (𝟙 ⦋2⦌) (δ j) ≫ gridColumn X x (δ i) ≫ chainEdge (X.idHom x) (𝟙 ⦋1⦌) =
          gridColumn X x (δ i) ≫ chainEdge (X.idHom x) (δ j) := by
        rw [← Category.assoc, gridMap_comp_gridColumn, Category.comp_id, Category.assoc,
          endChainsMap_comp_chainEdge, Category.id_comp]
      exact congrArg (fun p => c.realize.obj (hoCat.mk p)) (congrArg (fun t => objMap t T'.as) h)
    refine (conjTensorIso_conj_hom (hoCat.map (toGrids ⦋1⦌ ⦋2⦌ ≫ gridColumn X x (𝟙 ⦋1⦌)))
      (map_comp_toLoops' _ _ _) (map_comp_toLoops' _ _ _) (map_comp_toLoops' _ _ _) c.tensorIso
      (hcol i) _ _ _ (hv 0) (hv 2) (hv 1) (pa i 0) (pa i 2) (pa i 1)).trans ?_
    exact congrArg (fun m => (eqToHom (pa i 0) ⊗ₘ eqToHom (pa i 2)) ≫ m ≫ eqToHom (pa i 1).symm)
      (conj_symm (hv 0).symm (hv 2).symm (hv 1).symm (c.tensorIso.app _)).symm
  rw [along 0, along 1, along 2, across 0, across 1, across 2]
  exact (interchange_conj (pa 0 0) (pa 0 2) (pa 2 0) (pa 2 2) (pa 0 1) (pa 2 1) (pa 1 0) (pa 1 2)
    (pa 1 1) (c.interchange_eq T').symm).symm

end AdditionalLemmas.CircleCore
