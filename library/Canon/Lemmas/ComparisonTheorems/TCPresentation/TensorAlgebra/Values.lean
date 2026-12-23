import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.StringAlgebra

/-!
# Values of the algebra of strings

The algebra of strings of a bicategory has at a monotone map the composites of strings over the
intervals of this map, bracketed from the left, and at two composable monotone maps an
identification of composites of composites with composites, made of the associators and unitors of
the bicategory.

## Main results

* `HasRightExactComposition.cells_map_functor` and `HasRightExactComposition.cells_comp_heq`: the
  1-cells and 2-cells of the algebra of strings.
* `Chain.word_self`, `Chain.word_succ`, `Chain.word_step`: formal composites over intervals.
-/

universe w v u

open CategoryTheory Bicategory Simplicial SSet Opposite FreeBicategory

namespace ComparisonTheorems.TCPresentation

open InfinityCat Published2.DuskinNerve

/-! ### Formal composites over intervals -/

namespace Chain

variable {n m : ℕ}

/-- The formal composite of the arrows between two points, for equal points. -/
theorem word_heq {i j i' j' : Fin (n + 1)} (hi : i = i') (hj : j = j') (h : i ≤ j) (h' : i' ≤ j') :
    word h ≍ word h' := by
  subst hi hj
  rfl

/-- The formal composite of no arrow is an identity. -/
theorem word_self {i : Fin (n + 1)} (h : i ≤ i) :
    word h = FreeBicategory.Hom.id (show Chain n from i) :=
  congrArg ofPath ((subsingleton_path _ _).allEq (nonempty_path h).some .nil)

/-- The formal composite of at least two arrows is the composite of all but the last one, followed
by the last one. -/
theorem word_succ {i : Fin (n + 1)} {t : Fin n} (h : i < t.castSucc) (h' : i ≤ t.succ) :
    word h' = (word h.le).comp (.of (Step.mk t)) := by
  have key : ∀ {j : Chain n} (p : @Quiver.Path (Chain n) _ i j)
      (e : @Quiver.Hom (Chain n) _ j t.succ), i < j →
        ofPath (p.cons e) = (ofPath p).comp (.of e) := by
    intro j p e hij
    cases p with
    | nil => exact absurd hij (lt_irrefl _)
    | cons p f => rfl
  exact (congrArg ofPath ((subsingleton_path _ _).allEq (nonempty_path h').some
    ((nonempty_path h.le).some.cons (Step.mk t)))).trans (key _ _ h)

end Chain

namespace Str

variable {E : Type u} [Bicategory.{w, v} E] {n m p : ℕ} {a : Fin (n + 1) → E}
  (γ : Fin (m + 1) →o Fin (n + 1)) (δ : Fin (p + 1) →o Fin (m + 1))

/-- The identification of a composite of composites with a composite, for any way to write them. -/
theorem coarsenComp_heq (x : Str a) (r : Fin p) {i j : FreeBicategory (Chain m)}
    (hi : δ r.castSucc = i) (hj : δ r.succ = j) {v : i ⟶ j}
    (hv : Chain.word (δ.monotone (Fin.castSucc_lt_succ (i := r)).le) ≍ v)
    {w : (Chain.subst γ).obj i ⟶ (Chain.subst γ).obj j}
    (hw : Chain.word (γ.monotone (δ.monotone (Fin.castSucc_lt_succ (i := r)).le)) ≍ w)
    (η : liftHom (Chain.subst γ) v ⟶ w) :
    (coarsenComp a γ δ).hom.app x r ≍
      (substIso γ x v).hom ≫ (FreeBicategory.lift x.toPrefunctor).map₂ η := by
  subst hi hj
  obtain rfl := eq_of_heq hv
  obtain rfl := eq_of_heq hw
  rw [Chain.hom_eq η (Chain.substWordIso γ _).hom]
  exact heq_of_eq (coarsenComp_hom_app_apply a γ δ x r)

/-- The identification of a composite of two composites with a composite is made of the associators
and unitors of the bicategory. -/
theorem coarsenComp_two (γ : Fin 3 →o Fin (n + 1)) (δ : Fin 2 →o Fin 3) (h₀ : δ 0 = 0)
    (h₁ : δ 1 = 2) (x : Str a) {i j l : FreeBicategory (Chain n)} (hi : γ 0 = i) (hj : γ 1 = j)
    (hl : γ 2 = l) {u : i ⟶ j} {v : j ⟶ l} {w : i ⟶ l}
    (hu : Chain.word (γ.monotone (show (0 : Fin 3) ≤ 1 by decide)) ≍ u)
    (hv : Chain.word (γ.monotone (show (1 : Fin 3) ≤ 2 by decide)) ≍ v)
    (hw : Chain.word (γ.monotone (show (0 : Fin 3) ≤ 2 by decide)) ≍ w) (η : u ≫ v ⟶ w) :
    (coarsenComp a γ δ).hom.app x 0 ≍ (FreeBicategory.lift x.toPrefunctor).map₂ η := by
  subst hi hj hl
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hv
  obtain rfl := eq_of_heq hw
  refine (coarsenComp_heq γ δ x 0 (i := (0 : Fin 3)) (j := (2 : Fin 3)) h₀ h₁
    (v := .comp (.of (Chain.Step.mk (0 : Fin 2))) (.of (Chain.Step.mk (1 : Fin 2))))
    ((Chain.word_heq h₀ h₁ _ (show (0 : Fin 3) ≤ 2 by decide)).trans (heq_of_eq ?_))
    (Chain.word_heq (congrArg γ h₀) (congrArg γ h₁) _ _) η).trans (heq_of_eq ?_)
  · exact (Chain.word_succ (n := 2) (i := 0) (t := 1) (by decide) _).trans
      (congrArg (FreeBicategory.Hom.comp · _) (Chain.word_step 0))
  · have h : (substIso γ x (.comp (.of (Chain.Step.mk (0 : Fin 2)))
        (.of (Chain.Step.mk (1 : Fin 2))))).hom = 𝟙 _ :=
      (congrArg₂ (· ≫ ·) (id_whiskerRight _ _) (whiskerLeft_id _ _)).trans (Category.comp_id _)
    exact (congrArg (· ≫ _) h).trans (Category.id_comp _)

end Str

/-! ### Ordinals over `[N]` -/

section Ordinals

variable {N n m p : ℕ}

/-- The ordinal `[n]` with a monotone map to `[N]`. -/
def ordinalOver (φ : ⦋n⦌ ⟶ ⦋N⦌) : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋N⦌) :=
  Over.mk (Y := DeltaN.of fun _ => ⦋n⦌) fun _ => φ

/-- A monotone map from `[m]` to `[n]` as a map of ordinals over `[N]`. -/
def ordinalOverHom (φ : ⦋n⦌ ⟶ ⦋N⦌) (γ : ⦋m⦌ ⟶ ⦋n⦌) :
    ordinalOver.{u} (γ ≫ φ) ⟶ ordinalOver φ :=
  Over.homMk fun _ => γ

/-- The ordinal `[n]` with a monotone map to `[N]`, as a vertex. -/
def ordinalVertex (φ : ⦋n⦌ ⟶ ⦋N⦌) : (NDelta.over.{u} fun _ : Fin 1 => ⦋N⦌) _⦋0⦌ :=
  nerveEquiv.symm (op (ordinalOver φ))

/-- A monotone map from `[m]` to `[n]` over `[N]`, as an edge from `[n]` to `[m]`. -/
def ordinalEdge (φ : ⦋n⦌ ⟶ ⦋N⦌) (γ : ⦋m⦌ ⟶ ⦋n⦌) :
    Edge (ordinalVertex.{u} φ) (ordinalVertex (γ ≫ φ)) :=
  nerve.edgeMk (ordinalOverHom φ γ).op

/-- Two composable monotone maps over `[N]`, as a triangle. -/
def ordinalTriangle (φ : ⦋n⦌ ⟶ ⦋N⦌) (γ : ⦋m⦌ ⟶ ⦋n⦌) (δ : ⦋p⦌ ⟶ ⦋m⦌) :
    Edge.CompStruct (ordinalEdge.{u} φ γ) (ordinalEdge (γ ≫ φ) δ) (ordinalEdge φ (δ ≫ γ)) :=
  .mk (ComposableArrows.mk₂ (ordinalOverHom φ γ).op (ordinalOverHom (γ ≫ φ) δ).op)
    (nerve.δ₂_mk₂_eq _ _) (nerve.δ₀_mk₂_eq _ _) (nerve.δ₁_mk₂_eq _ _)

end Ordinals

namespace HasRightExactComposition

variable {k : Type w} [CommRing k] {E : Type u} [Bicategory.{w, w + 1} E]
  [∀ x y : E, Preadditive (x ⟶ y)] [∀ x y : E, Linear k (x ⟶ y)] {N : ℕ} {x : Fin (N + 1) → E}
  (hx : HasRightExactComposition k x) {n m p : ℕ}

/-- The 2-cells at equal maps of ordinals are equal. -/
theorem cellComp_heq {I : Fin 1 → SimplexCategory} {x : Fin ((I 0).len + 1) → E}
    (hx : HasRightExactComposition k x) {X Y Z : Over (DeltaN.of.{w + 2} I)} {f f' : Y ⟶ X}
    {g g' : Z ⟶ Y} {h h' : Z ⟶ X} (hf : f = f') (hg : g = g') (hh : h = h') (e : g ≫ f = h)
    (e' : g' ≫ f' = h') : hx.cellComp e ≍ hx.cellComp e' := by
  subst hf hg hh
  rfl

/-- The components of equal invertible 2-cells are equal. -/
theorem _root_.ComparisonTheorems.TCPresentation.RexOp.app_heq_of_iso_heq {X Y Z : RexOp.{w} k}
    {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {h h' : X ⟶ Z} (hf : f = f') (hg : g = g') (hh : h = h')
    {α : f ≫ g ≅ h} {β : f' ≫ g' ≅ h'} (H : α ≍ β) (c : X.total) (s : Fin Z.size) :
    α.hom.natTrans.app c s ≍ β.hom.natTrans.app c s := by
  subst hf hg hh H
  rfl

/-- The 1-cells of the algebra of strings, read off from it as a map to the Duskin nerve. -/
theorem homEquiv_symm_map_heq {K : SSet.{w + 2}} (X : Diagram K (RexOp.{w} k)) {x y : K _⦋0⦌}
    (e : Edge x y) : (Diagram.homEquiv.symm X.toHom).map e ≍ X.map e :=
  congr_arg_heq (fun X : Diagram K (RexOp.{w} k) => X.map e) (Diagram.homEquiv.symm_apply_apply X)

/-- The 2-cells of the algebra of strings, read off from it as a map to the Duskin nerve. -/
theorem homEquiv_symm_comp_heq {K : SSet.{w + 2}} (X : Diagram K (RexOp.{w} k)) {x y z : K _⦋0⦌}
    {e : Edge x y} {f : Edge y z} {g : Edge x z} (t : Edge.CompStruct e f g) :
    (Diagram.homEquiv.symm X.toHom).comp t ≍ X.comp t :=
  congr_arg_heq (fun X : Diagram K (RexOp.{w} k) => X.comp t) (Diagram.homEquiv.symm_apply_apply X)

/-- The 1-cells and 2-cells of the algebra of strings, read off from it as a map to the Duskin
nerve. -/
noncomputable abbrev cells : Diagram (NDelta.over.{w + 2} fun _ : Fin 1 => ⦋N⦌) (RexOp.{w} k) :=
  Diagram.homEquiv.symm (strings (I := fun _ => ⦋N⦌) hx).toHom

/-- The 1-cell that the algebra of strings has at a monotone map. -/
theorem cells_map (φ : ⦋n⦌ ⟶ ⦋N⦌) (γ : ⦋m⦌ ⟶ ⦋n⦌) :
    (cells hx).map (ordinalEdge φ γ) =
      cell (I := fun _ => ⦋N⦌) hx (ordinalOverHom.{w + 2} φ γ) :=
  (eq_of_heq (homEquiv_symm_map_heq _ _)).trans
    (congrArg (fun f => cell (I := fun _ => ⦋N⦌) hx (Quiver.Hom.unop f))
      (nerve.homEquiv_edgeMk (ordinalOverHom φ γ).op))

/-- The functor that the algebra of strings has at a monotone map from `[m]` to `[n]`: it sends a
string of `n` composable 1-cells to its `m` composites over the intervals. -/
theorem cells_map_functor (φ : ⦋n⦌ ⟶ ⦋N⦌) (γ : ⦋m⦌ ⟶ ⦋n⦌) :
    ((cells hx).map (ordinalEdge φ γ)).functor = Str.coarsen (x ∘ φ.toOrderHom) γ.toOrderHom :=
  congrArg RexOp.Hom.functor (cells_map hx φ γ)

/-- The natural transformation that the algebra of strings has at two composable monotone maps: it
identifies the composites of composites with the composites. -/
theorem cells_comp_heq (φ : ⦋n⦌ ⟶ ⦋N⦌) (γ : ⦋m⦌ ⟶ ⦋n⦌) (δ : ⦋p⦌ ⟶ ⦋m⦌)
    (c : Str (x ∘ φ.toOrderHom)) (s : Fin p) :
    ((cells hx).comp (ordinalTriangle φ γ δ)).hom.natTrans.app c s ≍
      (Str.coarsenComp (x ∘ φ.toOrderHom) γ.toOrderHom δ.toOrderHom).hom.app c s :=
  RexOp.app_heq_of_iso_heq (cells_map hx φ γ) (cells_map hx (γ ≫ φ) δ) (cells_map hx φ (δ ≫ γ))
    ((homEquiv_symm_comp_heq _ _).trans (cellComp_heq (I := fun _ => ⦋N⦌) hx
      (congrArg Quiver.Hom.unop (nerve.homEquiv_edgeMk (ordinalOverHom.{w + 2} φ γ).op))
      (congrArg Quiver.Hom.unop (nerve.homEquiv_edgeMk (ordinalOverHom.{w + 2} (γ ≫ φ) δ).op))
      (congrArg Quiver.Hom.unop (nerve.homEquiv_edgeMk (ordinalOverHom.{w + 2} φ (δ ≫ γ)).op))
      (congrArg Quiver.Hom.unop (nerve.homEquiv_comp (ordinalTriangle φ γ δ))) rfl)) c s

/-- The identification of a composite of two composites with a composite is made of the associators
and unitors of the bicategory. -/
theorem cells_comp_two (φ : ⦋n⦌ ⟶ ⦋N⦌) (γ : ⦋2⦌ ⟶ ⦋n⦌) (c : Str (x ∘ φ.toOrderHom))
    {i j l : FreeBicategory (Chain n)} (hi : γ.toOrderHom 0 = i) (hj : γ.toOrderHom 1 = j)
    (hl : γ.toOrderHom 2 = l) {u : i ⟶ j} {v : j ⟶ l} {w : i ⟶ l}
    (hu : Chain.word (γ.toOrderHom.monotone (show (0 : Fin 3) ≤ 1 by decide)) ≍ u)
    (hv : Chain.word (γ.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)) ≍ v)
    (hw : Chain.word (γ.toOrderHom.monotone (show (0 : Fin 3) ≤ 2 by decide)) ≍ w) (η : u ≫ v ⟶ w) :
    ((cells hx).comp (ordinalTriangle φ γ (SimplexCategory.δ 1))).hom.natTrans.app c (0 : Fin 1) ≍
      (FreeBicategory.lift c.toPrefunctor).map₂ η :=
  (hx.cells_comp_heq φ γ (SimplexCategory.δ 1) c 0).trans
    (Str.coarsenComp_two γ.toOrderHom (SimplexCategory.δ (1 : Fin 3)).toOrderHom rfl rfl c hi hj hl
      hu hv hw η)

/-- The functor at the map from `[1]` to the ends of `[2]` is the composition of 1-cells. -/
theorem cells_map_two (φ : ⦋2⦌ ⟶ ⦋N⦌) :
    ((cells hx).map (ordinalEdge φ (SimplexCategory.δ (1 : Fin 3)))).functor ⋙
        Pi.eval _ (0 : Fin 1) = Str.compose (x ∘ φ.toOrderHom)
        (.comp (.of (Chain.Step.mk (0 : Fin 2))) (.of (Chain.Step.mk (1 : Fin 2)))) :=
  (congrArg (· ⋙ Pi.eval _ (0 : Fin 1)) (cells_map_functor hx φ _)).trans
    (congrArg (Str.compose (x ∘ φ.toOrderHom))
      ((Chain.word_succ (n := 2) (i := 0) (t := 1) (by decide) _).trans
        (congrArg (FreeBicategory.Hom.comp · _) (Chain.word_step 0))))

/-- The composite of a 1-cell with the composite of two 1-cells is compared with the composite of
the three 1-cells by the inverse of the associator. -/
theorem cells_comp_associator (φ : ⦋3⦌ ⟶ ⦋N⦌) (c : Str (x ∘ φ.toOrderHom)) :
    ((cells hx).comp (ordinalTriangle φ (SimplexCategory.δ 2)
        (SimplexCategory.δ 1))).hom.natTrans.app c (0 : Fin 1) ≍
      (α_ (c (0 : Fin 3)) (c (1 : Fin 3)) (c (2 : Fin 3))).inv := by
  let o (i : Fin 4) : FreeBicategory (Chain 3) := i
  let u (i : Fin 3) : o i.castSucc ⟶ o i.succ := .of (Chain.Step.mk i)
  refine cells_comp_two hx φ _ c (i := o 0) (j := o 1) (l := o 3) rfl rfl rfl
    (u := u 0) (v := u 1 ≫ u 2) (w := (u 0 ≫ u 1) ≫ u 2) ?_ ?_ ?_ (α_ (u 0) (u 1) (u 2)).inv
  · exact heq_of_eq (Chain.word_step 0)
  · exact heq_of_eq ((Chain.word_succ (n := 3) (i := 1) (t := 2) (by decide) _).trans
      (congrArg (FreeBicategory.Hom.comp · _) (Chain.word_step 1)))
  · exact heq_of_eq ((Chain.word_succ (n := 3) (i := 0) (t := 2) (by decide) _).trans
      (congrArg (FreeBicategory.Hom.comp · _) ((Chain.word_succ (n := 3) (i := 0) (t := 1)
        (by decide) _).trans (congrArg (FreeBicategory.Hom.comp · _) (Chain.word_step 0)))))

/-- The composite of the composite of two 1-cells with a third one is the composite of the three
1-cells. -/
theorem cells_comp_id (φ : ⦋3⦌ ⟶ ⦋N⦌) (c : Str (x ∘ φ.toOrderHom)) :
    ((cells hx).comp (ordinalTriangle φ (SimplexCategory.δ 1)
        (SimplexCategory.δ 1))).hom.natTrans.app c (0 : Fin 1) ≍
      𝟙 ((c (0 : Fin 3) ≫ c (1 : Fin 3)) ≫ c (2 : Fin 3)) := by
  let o (i : Fin 4) : FreeBicategory (Chain 3) := i
  let u (i : Fin 3) : o i.castSucc ⟶ o i.succ := .of (Chain.Step.mk i)
  refine cells_comp_two hx φ _ c (i := o 0) (j := o 2) (l := o 3) rfl rfl rfl
    (u := u 0 ≫ u 1) (v := u 2) (w := (u 0 ≫ u 1) ≫ u 2) ?_ ?_ ?_ (𝟙 _)
  · exact heq_of_eq ((Chain.word_succ (n := 3) (i := 0) (t := 1) (by decide) _).trans
      (congrArg (FreeBicategory.Hom.comp · _) (Chain.word_step 0)))
  · exact heq_of_eq (Chain.word_step 2)
  · exact heq_of_eq ((Chain.word_succ (n := 3) (i := 0) (t := 2) (by decide) _).trans
      (congrArg (FreeBicategory.Hom.comp · _) ((Chain.word_succ (n := 3) (i := 0) (t := 1)
        (by decide) _).trans (congrArg (FreeBicategory.Hom.comp · _) (Chain.word_step 0)))))

/-- The composite of an identity and a 1-cell is compared with this 1-cell by the left unitor. -/
theorem cells_comp_leftUnitor (φ : ⦋1⦌ ⟶ ⦋N⦌) (c : Str (x ∘ φ.toOrderHom)) :
    ((cells hx).comp (ordinalTriangle φ (SimplexCategory.σ 0)
        (SimplexCategory.δ 1))).hom.natTrans.app c (0 : Fin 1) ≍ (λ_ (c (0 : Fin 1))).hom := by
  let o (i : Fin 2) : FreeBicategory (Chain 1) := i
  let u : o 0 ⟶ o 1 := .of (Chain.Step.mk 0)
  exact cells_comp_two hx φ _ c (i := o 0) (j := o 0) (l := o 1) rfl rfl rfl (u := 𝟙 _) (v := u)
    (w := u) (heq_of_eq (Chain.word_self _)) (heq_of_eq (Chain.word_step 0))
    (heq_of_eq (Chain.word_step 0)) (λ_ u).hom

/-- The composite of a 1-cell and an identity is compared with this 1-cell by the right unitor. -/
theorem cells_comp_rightUnitor (φ : ⦋1⦌ ⟶ ⦋N⦌) (c : Str (x ∘ φ.toOrderHom)) :
    ((cells hx).comp (ordinalTriangle φ (SimplexCategory.σ 1)
        (SimplexCategory.δ 1))).hom.natTrans.app c (0 : Fin 1) ≍ (ρ_ (c (0 : Fin 1))).hom := by
  let o (i : Fin 2) : FreeBicategory (Chain 1) := i
  let u : o 0 ⟶ o 1 := .of (Chain.Step.mk 0)
  exact cells_comp_two hx φ _ c (i := o 0) (j := o 1) (l := o 1) rfl rfl rfl (u := u) (v := 𝟙 _)
    (w := u) (heq_of_eq (Chain.word_step 0)) (heq_of_eq (Chain.word_self _))
    (heq_of_eq (Chain.word_step 0)) (ρ_ u).hom

end HasRightExactComposition

end ComparisonTheorems.TCPresentation
