/-
Cocones under the bar construction are balanced functors.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.RelativeTensor.PairCocones

/-!
# The balanced functor of a cocone under the bar construction

Let `B` be a collage on `[2]`.  The value of a cocone under the bar construction on pairs of cells,
with its balancing, is a balanced functor from the cells over the two steps of `[2]`.

* `ComparisonTheorems.TCPresentation.IsActiveCocone F`: the 1-cells of the cocone use all variables.
* `ComparisonTheorems.TCPresentation.balancedLeg`: the balanced functor.
-/

universe u v w

open CategoryTheory Simplicial SSet Canon Limits

namespace ComparisonTheorems.TCPresentation

open PrTensor (single single_comp_eval_self single_comp_eval_of_ne)

/-! ### Balanced functors without exactness -/

section PreBalanced

variable {k : Type w} [Field k] (B : Collage k (Fin 3)) (D : Type u) [Category.{v} D]

/-- A functor of two variables on the cells over the two steps of `[2]` with a natural isomorphism
for moving a cell from one variable to the other. -/
structure PreBalanced where
  /-- The functor of two variables. -/
  fn : B.Cell 0 1 (by decide) ⥤ B.Cell 1 2 (by decide) ⥤ D
  /-- The balancing. -/
  bal (m : B.Cell 0 1 (by decide)) (c : B.Cell 1 1 le_rfl) (n : B.Cell 1 2 (by decide)) :
    (fn.obj (B.mul _ _ m c)).obj n ≅ (fn.obj m).obj (B.mul _ _ c n)
  /-- The balancing is natural in the first variable. -/
  left {m m' : B.Cell 0 1 (by decide)} (f : m ⟶ m') (c : B.Cell 1 1 le_rfl)
    (n : B.Cell 1 2 (by decide)) :
    (fn.map (B.mulRight _ _ f c)).app n ≫ (bal m' c n).hom =
      (bal m c n).hom ≫ (fn.map f).app (B.mul _ _ c n)
  /-- The balancing is natural in the cell that is moved. -/
  middle (m : B.Cell 0 1 (by decide)) {c c' : B.Cell 1 1 le_rfl} (g : c ⟶ c')
    (n : B.Cell 1 2 (by decide)) :
    (fn.map (B.mulLeft _ _ m g)).app n ≫ (bal m c' n).hom =
      (bal m c n).hom ≫ (fn.obj m).map (B.mulRight _ _ g n)
  /-- The balancing is natural in the second variable. -/
  right (m : B.Cell 0 1 (by decide)) (c : B.Cell 1 1 le_rfl)
    {n n' : B.Cell 1 2 (by decide)} (f : n ⟶ n') :
    (fn.obj (B.mul _ _ m c)).map f ≫ (bal m c n').hom =
      (bal m c n).hom ≫ (fn.obj m).map (B.mulLeft _ _ c f)

variable {B D} (T : PreBalanced B D)

/-- The pentagon of a balancing, from the cells of a point over the chain `0, 1, 1, 1, 2`. -/
theorem PreBalanced.pentagon {m m' p : B.Cell 0 1 (by decide)} {c c' c'' : B.Cell 1 1 le_rfl}
    {n n' q : B.Cell 1 2 (by decide)} (f₁₂ : B.mul _ _ m c ⟶ m') (f₂₃ : B.mul _ _ m' c' ⟶ p)
    (f₁₃ : B.mul _ _ m c'' ⟶ p) (g : B.mul _ _ c c' ⟶ c'') (h₁₂ : B.mul _ _ c n' ≅ q)
    (h₂₃ : B.mul _ _ c' n ≅ n') (h₁₃ : B.mul _ _ c'' n ⟶ q)
    (hf : B.mulRight _ _ f₁₂ c' ≫ f₂₃ = (B.assoc _ _ _ m c c').hom ≫ B.mulLeft _ _ m g ≫ f₁₃)
    (hh : B.mulRight _ _ g n ≫ h₁₃ =
      (B.assoc _ _ _ c c' n).hom ≫ B.mulLeft _ _ c h₂₃.hom ≫ h₁₂.hom)
    {W : D} (C₁ : (T.fn.obj m).obj q ≅ W) (C₂ : (T.fn.obj m').obj n' ⟶ W)
    (C₃ : (T.fn.obj p).obj n ⟶ W)
    (b₁₂ : (T.bal m c n').hom ≫ (T.fn.obj m).map h₁₂.hom ≫ C₁.hom = (T.fn.map f₁₂).app n' ≫ C₂)
    (b₁₃ : (T.bal m c'' n).hom ≫ (T.fn.obj m).map h₁₃ ≫ C₁.hom = (T.fn.map f₁₃).app n ≫ C₃)
    (b₂₃ : (T.bal m' c' n).hom ≫ (T.fn.obj m').map h₂₃.hom ≫ C₂ = (T.fn.map f₂₃).app n ≫ C₃) :
    (T.bal m (B.mul _ _ c c') n).hom ≫ (T.fn.obj m).map (B.assoc _ _ _ c c' n).hom =
      (T.fn.map (B.assoc _ _ _ m c c').inv).app n ≫ (T.bal (B.mul _ _ m c) c' n).hom ≫
        (T.bal m c (B.mul _ _ c' n)).hom := by
  have : IsIso (B.mulLeft (le_refl _) (by decide) c h₂₃.hom) := by
    unfold Collage.mulLeft
    infer_instance
  rw [← cancel_mono ((T.fn.obj m).map (B.mulLeft _ _ c h₂₃.hom ≫ h₁₂.hom) ≫ C₁.hom)]
  trans (T.fn.map (B.mulLeft _ _ m g ≫ f₁₃)).app n ≫ C₃
  · rw [Category.assoc, ← Functor.map_comp_assoc, ← hh, Functor.map_comp_assoc,
      ← reassoc_of% T.middle, b₁₃, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  · have h : B.mulLeft _ _ m g ≫ f₁₃ =
        (B.assoc _ _ _ m c c').inv ≫ B.mulRight _ _ f₁₂ c' ≫ f₂₃ := by
      rw [hf, Iso.inv_hom_id_assoc]
    simp only [h, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [← reassoc_of% T.right, b₁₂, NatTrans.naturality_assoc, ← reassoc_of% T.left, b₂₃]

/-- The triangle of a balancing, from the cells of a point over the chain `0, 1, 1, 2` whose middle
cell is a unit. -/
theorem PreBalanced.triangle {m : B.Cell 0 1 (by decide)} {c : B.Cell 1 1 le_rfl}
    {n : B.Cell 1 2 (by decide)} (g : B.unit 1 ⟶ c) (f : B.mul _ _ m c ⟶ m)
    (h : B.mul _ _ c n ⟶ n) (hf : B.mulLeft _ _ m g ≫ f = (B.ru _ m).hom)
    (hh : B.mulRight _ _ g n ≫ h = (B.lu _ n).hom)
    (H : (T.bal m c n).hom ≫ (T.fn.obj m).map h = (T.fn.map f).app n) :
    (T.bal m (B.unit 1) n).hom ≫ (T.fn.obj m).map (B.lu _ n).hom =
      (T.fn.map (B.ru _ m).hom).app n := by
  rw [← hh, Functor.map_comp, ← reassoc_of% T.middle, H, ← hf, Functor.map_comp,
    NatTrans.comp_app]

end PreBalanced

/-! ### The balanced functor of a cocone -/

section Balanced

/-- A functor of two variables on a morphism in the first variable. -/
theorem uncurry_map_left {A B C : Type*} [Category A] [Category B] [Category C] (T : A ⥤ B ⥤ C)
    {a a' : A} (f : a ⟶ a') (b : B) :
    (Functor.uncurry.obj T).map (CategoryTheory.Prod.mkHom f (𝟙 b)) = (T.map f).app b := by
  simp

/-- A functor of two variables on a morphism in the second variable. -/
theorem uncurry_map_right {A B C : Type*} [Category A] [Category B] [Category C] (T : A ⥤ B ⥤ C)
    (a : A) {b b' : B} (g : b ⟶ b') :
    (Functor.uncurry.obj T).map (CategoryTheory.Prod.mkHom (𝟙 a) g) = (T.obj a).map g := by
  simp

variable {k : Type w} [Field k] {B : Collage k (Fin 3)}
  {X : Diagrams (chainShape.{w + 2} 2) (RexOp.{w} k)} (ρ : PointReading B X.as)
  {D : RexCat.{w, w, w + 1} k}
  (F : Diagrams.restrictObj barInclusion X ⟶ Diagrams.const barShape (RexOp.one D))

/-- The value of a cocone on pairs of cells, with its balancing. -/
noncomputable def preBalancedLeg : PreBalanced B D where
  fn := legFunctor ρ F
  bal m c n := (legBalancing ρ F).app (m, c, n)
  left {m m'} f c n := by
    refine Eq.trans ?_ (((legBalancing ρ F).hom.naturality
      (CategoryTheory.Prod.mkHom f (𝟙 (c, n)) : (m, c, n) ⟶ (m', c, n))).trans ?_)
    · exact congrArg (fun f => (pairLeg ρ F).map (CategoryTheory.Prod.mkHom f (𝟙 n)) ≫ _)
        (uncurry_map_left (B.comp _ _) f c).symm
    · exact congrArg (fun g => _ ≫ (pairLeg ρ F).map (CategoryTheory.Prod.mkHom f g))
        ((Functor.uncurry.obj (B.comp _ _)).map_id (c, n))
  middle m c c' g n := by
    refine Eq.trans ?_ (((legBalancing ρ F).hom.naturality
      (CategoryTheory.Prod.mkHom (𝟙 m) (CategoryTheory.Prod.mkHom g (𝟙 n)) :
        (m, c, n) ⟶ (m, c', n))).trans ?_)
    · exact congrArg (fun f => (pairLeg ρ F).map (CategoryTheory.Prod.mkHom f (𝟙 n)) ≫ _)
        (uncurry_map_right (B.comp _ _) m g).symm
    · exact congrArg (fun f => _ ≫ (pairLeg ρ F).map (CategoryTheory.Prod.mkHom (𝟙 m) f))
        (uncurry_map_left (B.comp _ _) g n)
  right m c n n' f := by
    refine Eq.trans ?_ (((legBalancing ρ F).hom.naturality
      (CategoryTheory.Prod.mkHom (𝟙 m) (CategoryTheory.Prod.mkHom (𝟙 c) f) :
        (m, c, n) ⟶ (m, c, n'))).trans ?_)
    · exact congrArg (fun g => (pairLeg ρ F).map (CategoryTheory.Prod.mkHom g f) ≫ _)
        ((Functor.uncurry.obj (B.comp _ _)).map_id (m, c)).symm
    · exact congrArg (fun g => _ ≫ (pairLeg ρ F).map (CategoryTheory.Prod.mkHom (𝟙 m) g))
        (uncurry_map_right (B.comp _ _) c f)

/-- The chain `0, 1, 1, 1, 2`. -/
def barTwo : Fin 5 →o Fin 3 :=
  ⟨![0, 1, 1, 1, 2], by decide⟩

/-- The chain `0, 1, 1, 1, 2` has no gaps. -/
theorem isBarChain_barTwo : IsBarChain barTwo :=
  ⟨rfl, rfl, by decide⟩

/-- Leaving out an inner position of the chain `0, 1, 1, 1, 2`. -/
def skip (i : Fin 3) : Fin 4 →o Fin 5 :=
  ⟨![![0, 2, 3, 4], ![0, 1, 3, 4], ![0, 1, 2, 4]] i, by revert i; decide⟩

/-- Leaving out an inner position gives the chain `0, 1, 1, 2`. -/
theorem barTwo_comp_skip (i : Fin 3) : barTwo.comp (skip i) = barOne := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

/-- The first of the two remaining cuts. -/
theorem barTwo_comp_skip_cutFst (i : Fin 3) :
    barTwo.comp ((skip i).comp cutFst) = OrderHom.id := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

/-- The second of the two remaining cuts. -/
theorem barTwo_comp_skip_cutSnd (i : Fin 3) :
    barTwo.comp ((skip i).comp cutSnd) = OrderHom.id := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 1000000 in
/-- The balancing of a cocone satisfies the pentagon identity on the cells of a point. -/
theorem preBalancedLeg_pentagon (e : CollagePoint (B.restrict barTwo)) :
    ((preBalancedLeg ρ F).bal (e.cell 0 1 (by decide)) (B.mul _ _ (e.cell 1 2 (by decide))
      (e.cell 2 3 (by decide))) (e.cell 3 4 (by decide))).hom ≫
        ((preBalancedLeg ρ F).fn.obj (e.cell 0 1 (by decide))).map
          (B.assoc _ _ _ (e.cell 1 2 (by decide)) (e.cell 2 3 (by decide))
            (e.cell 3 4 (by decide))).hom =
      ((preBalancedLeg ρ F).fn.map (B.assoc _ _ _ (e.cell 0 1 (by decide)) (e.cell 1 2 (by decide))
        (e.cell 2 3 (by decide))).inv).app (e.cell 3 4 (by decide)) ≫
        ((preBalancedLeg ρ F).bal (B.mul _ _ (e.cell 0 1 (by decide)) (e.cell 1 2 (by decide)))
          (e.cell 2 3 (by decide)) (e.cell 3 4 (by decide))).hom ≫
        ((preBalancedLeg ρ F).bal (e.cell 0 1 (by decide)) (e.cell 1 2 (by decide))
          (B.mul _ _ (e.cell 2 3 (by decide)) (e.cell 3 4 (by decide)))).hom := by
  have h₁ : (cut ρ F isBarChain_barTwo ((skip 1).comp cutFst) (barTwo_comp_skip_cutFst 1) rfl
      rfl).hom.app e = (cut ρ F isBarChain_barTwo ((skip 2).comp cutFst) (barTwo_comp_skip_cutFst 2)
        rfl rfl).hom.app e :=
    eq_of_heq (cut_heq ρ F isBarChain_barTwo (by ext j; fin_cases j <;> rfl) _ rfl rfl _ rfl rfl e)
  have h₂ : (cut ρ F isBarChain_barTwo ((skip 0).comp cutFst) (barTwo_comp_skip_cutFst 0) rfl
      rfl).hom.app e = (cut ρ F isBarChain_barTwo ((skip 2).comp cutSnd) (barTwo_comp_skip_cutSnd 2)
        rfl rfl).hom.app e :=
    eq_of_heq (cut_heq ρ F isBarChain_barTwo (by ext j; fin_cases j <;> rfl) _ rfl rfl _ rfl rfl e)
  have h₃ : (cut ρ F isBarChain_barTwo ((skip 0).comp cutSnd) (barTwo_comp_skip_cutSnd 0) rfl
      rfl).hom.app e = (cut ρ F isBarChain_barTwo ((skip 1).comp cutSnd) (barTwo_comp_skip_cutSnd 1)
        rfl rfl).hom.app e :=
    eq_of_heq (cut_heq ρ F isBarChain_barTwo (by ext j; fin_cases j <;> rfl) _ rfl rfl _ rfl rfl e)
  have b₁₂ := legBalancing_restrict ρ F isBarChain_barTwo (skip 2) (barTwo_comp_skip 2) rfl rfl
    (barTwo_comp_skip_cutFst 2) (barTwo_comp_skip_cutSnd 2) rfl rfl rfl rfl e
  have b₁₃ := legBalancing_restrict ρ F isBarChain_barTwo (skip 1) (barTwo_comp_skip 1) rfl rfl
    (barTwo_comp_skip_cutFst 1) (barTwo_comp_skip_cutSnd 1) rfl rfl rfl rfl e
  have b₂₃ := legBalancing_restrict ρ F isBarChain_barTwo (skip 0) (barTwo_comp_skip 0) rfl rfl
    (barTwo_comp_skip_cutFst 0) (barTwo_comp_skip_cutSnd 0) rfl rfl rfl rfl e
  rw [h₁] at b₁₃
  rw [h₂, h₃] at b₂₃
  exact (preBalancedLeg ρ F).pentagon
    (e.compIso (i := 0) (j := 1) (l := 2) (by decide) (by decide)).hom
    (e.compIso (i := 0) (j := 2) (l := 3) (by decide) (by decide)).hom
    (e.compIso (i := 0) (j := 1) (l := 3) (by decide) (by decide)).hom
    (e.compIso (i := 1) (j := 2) (l := 3) (by decide) (by decide)).hom
    (e.compIso (i := 1) (j := 2) (l := 4) (by decide) (by decide))
    (e.compIso (i := 2) (j := 3) (l := 4) (by decide) (by decide))
    (e.compIso (i := 1) (j := 3) (l := 4) (by decide) (by decide)).hom
    (e.compIso_assoc (i := 0) (j := 1) (l := 2) (p := 3) (by decide) (by decide) (by decide))
    (e.compIso_assoc (i := 1) (j := 2) (l := 3) (p := 4) (by decide) (by decide) (by decide))
    ((cut ρ F isBarChain_barTwo ((skip 2).comp cutFst) (barTwo_comp_skip_cutFst 2) rfl rfl).app e)
    _ _ b₁₂ b₁₃ b₂₃

/-- Cancellation of an isomorphism at the end of both sides of an equation. -/
theorem eq_of_comp_eq_comp {C : Type*} [Category C] {a b c d : C} {f : a ⟶ b} {g : b ⟶ c}
    (h : c ≅ d) {f' : a ⟶ c} (H : f ≫ g ≫ h.hom = f' ≫ h.hom) : f ≫ g = f' := by
  rw [← cancel_mono h.hom, Category.assoc, H]

/-- The balancing of a cocone satisfies the triangle identity on the cells of a point. -/
theorem preBalancedLeg_triangle (e : CollagePoint B) :
    ((preBalancedLeg ρ F).bal (e.cell 0 1 (by decide)) (B.unit 1) (e.cell 1 2 (by decide))).hom ≫
        ((preBalancedLeg ρ F).fn.obj (e.cell 0 1 (by decide))).map
          (B.lu _ (e.cell 1 2 (by decide))).hom =
      ((preBalancedLeg ρ F).fn.map (B.ru _ (e.cell 0 1 (by decide))).hom).app
        (e.cell 1 2 (by decide)) := by
  have h : (cut ρ F isBarChain_id (barOne.comp cutFst) barOne_comp_cutFst rfl
      rfl).hom.app e = (cut ρ F isBarChain_id (barOne.comp cutSnd) barOne_comp_cutSnd
        rfl rfl).hom.app e :=
    eq_of_heq (cut_heq ρ F isBarChain_id (by ext j; fin_cases j <;> rfl) _ rfl rfl _ rfl rfl e)
  have b := legBalancing_restrict ρ F isBarChain_id barOne rfl rfl rfl
    barOne_comp_cutFst barOne_comp_cutSnd rfl rfl rfl rfl e
  rw [h] at b
  exact (preBalancedLeg ρ F).triangle (e.unitIso 1).hom
    (e.compIso (i := 0) (j := 1) (l := 1) (by decide) (by decide)).hom
    (e.compIso (i := 1) (j := 1) (l := 2) (by decide) (by decide)).hom
    (e.compIso_ru _) (e.compIso_lu _) (eq_of_comp_eq_comp
      ((cut ρ F isBarChain_id (barOne.comp cutSnd) barOne_comp_cutSnd rfl rfl).app e) b)

end Balanced

/-! ### Exactness in each variable -/

section RightExact

/-- A functor to a product that is constant in all coordinates but one is built from this
coordinate. -/
theorem nonempty_iso_comp_single {I : Type} [DecidableEq I] {A : Type*} [Category A]
    {C : I → Type u} [∀ i, Category.{v} (C i)] (Q : A ⥤ ∀ i, C i) (i : I) (x : ∀ i, C i)
    (h : ∀ j, i ≠ j → Nonempty (Q ⋙ Pi.eval C j ≅ (Functor.const A).obj (x j))) :
    Nonempty (Q ≅ (Q ⋙ Pi.eval C i) ⋙ single x i) := by
  have key : ∀ j, Nonempty (Q ⋙ Pi.eval C j ≅ ((Q ⋙ Pi.eval C i) ⋙ single x i) ⋙ Pi.eval C j) :=
    fun j => by
      by_cases hj : i = j
      · subst hj
        rw [Functor.assoc, single_comp_eval_self]
        exact ⟨Iso.refl _⟩
      · obtain ⟨e⟩ := h j hj
        rw [Functor.assoc, single_comp_eval_of_ne _ hj]
        exact ⟨e ≪≫ Iso.refl _⟩
  exact ⟨NatIso.ofComponents (fun a => Pi.isoMk fun j => (key j).some.app a)
    fun f => funext fun j => (key j).some.hom.naturality f⟩

/-- The identity is right exact and linear. -/
theorem isRightExactLinear_id (k : Type*) [CommRing k] (A : Type*) [Category A] [Preadditive A]
    [Linear k A] : IsRightExactLinear k (𝟭 A) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

variable {k : Type w} [Field k] {B : Collage k (Fin 3)}
  {X : Diagrams (chainShape.{w + 2} 2) (RexOp.{w} k)} (ρ : PointReading B X.as)
  {D : RexCat.{w, w, w + 1} k}
  (F : Diagrams.restrictObj barInclusion X ⟶ Diagrams.const barShape (RexOp.one D))

/-- A 1-cell that uses all variables is right exact and linear in the cell over every step. -/
theorem isRightExactLinear_total {r : ℕ} {x : Fin (r + 1) →o Fin 3}
    (f : X.as.obj (chainVertex x) ⟶ RexOp.one D) (hf : ∀ i, f.index i = some (0 : Fin 1))
    {A : Type w} [Category.{w} A] [Preadditive A] [Linear k A] (Q : A ⥤ Spine (B.restrict x))
    (i : Fin r) (hQ : IsRightExactLinear k (Q ⋙ Pi.eval _ i)) (s : Spine (B.restrict x))
    (h : ∀ j, i ≠ j → Nonempty (Q ⋙ Pi.eval _ j ≅ (Functor.const A).obj (s j))) :
    IsRightExactLinear k
      (Q ⋙ (ρ.total x ⋙ f.functor) ⋙ Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0) := by
  let i' : Fin (X.as.obj (chainVertex x)).size := Fin.cast (ρ.size_eq (chainVertex x)).symm i
  obtain ⟨e⟩ := nonempty_iso_comp_single (Q ⋙ ρ.total x) i' ((ρ.total x).obj s) fun j hj => by
    obtain ⟨e⟩ := h (Fin.cast (ρ.size_eq (chainVertex x)) j) fun h' =>
      hj (Fin.ext (congrArg (fun l : Fin r => l.val) h'))
    exact ⟨Functor.isoWhiskerRight e (ρ.cell (chainVertex x) j) ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _) fun _ => (Category.comp_id _).trans
        (((ρ.cell (chainVertex x) j).map_id _).trans (Category.id_comp _).symm)⟩
  have h₁ := RexOp.Hom.rexFunctors_single_comp f (hf i') ((ρ.total x).obj s)
  have h₂ : IsRightExactLinear k ((Q ⋙ ρ.total x) ⋙ Pi.eval _ i') :=
    hQ.comp (ρ.isRightExactLinear_cell (chainVertex x) i')
  exact .of_iso (Functor.isoWhiskerRight e (f.functor ⋙
    Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0)).symm (h₂.comp ⟨h₁.1, h₁.2.1, h₁.2.2⟩)

/-- The 1-cell of a cocone at the beginning of the bar construction uses all variables. -/
def IsActiveCocone : Prop :=
  ∀ i : Fin (X.as.obj (chainVertex (OrderHom.id : Fin 3 →o Fin 3))).size,
    (Diagrams.leg F (barVertex isBarChain_id)).index i = some (0 : Fin 1)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- **The balanced functor of a cocone** under the bar construction. -/
noncomputable def balancedLeg (hF : IsActiveCocone F) :
    Canon.BalancedFunctor k (B.Cell 1 1 le_rfl) (B.Cell 0 1 (by decide)) (B.Cell 1 2 (by decide))
      D where
  toFunctor := legFunctor ρ F
  rightExactLinear_left m :=
    isRightExactLinear_total ρ (Diagrams.leg F (barVertex isBarChain_id)) hF
      (Prod.sectR m _ ⋙ pairSpine B) 1
      (isRightExactLinear_id k (B.Cell 1 2 (by decide)))
      ((pairSpine B).obj (m, ⊥_ (B.Cell 1 2 (by decide)))) fun j hj => match j, hj with
        | 0, _ => ⟨Iso.refl _⟩
        | 1, hj => absurd rfl hj
  rightExactLinear_right n :=
    isRightExactLinear_total ρ (Diagrams.leg F (barVertex isBarChain_id)) hF
      (Prod.sectL _ n ⋙ pairSpine B) 0
      (isRightExactLinear_id k (B.Cell 0 1 (by decide)))
      ((pairSpine B).obj (⊥_ (B.Cell 0 1 (by decide)), n)) fun j hj => match j, hj with
        | 0, hj => absurd rfl hj
        | 1, _ => ⟨Iso.refl _⟩
  balance := (preBalancedLeg ρ F).bal
  balance_naturality_left f c n := (preBalancedLeg ρ F).left f c n
  balance_naturality_middle m _ _ g n := (preBalancedLeg ρ F).middle m g n
  balance_naturality_right m c _ _ f := (preBalancedLeg ρ F).right m c f
  pentagon m c c' n := by
    obtain ⟨e, he⟩ := exists_spine_eq (B := B.restrict barTwo) fun i => match i with
      | 0 => m
      | 1 => c
      | 2 => c'
      | 3 => n
    obtain rfl : e.cell 0 1 (by decide) = m := congrFun he 0
    obtain rfl : e.cell 1 2 (by decide) = c := congrFun he 1
    obtain rfl : e.cell 2 3 (by decide) = c' := congrFun he 2
    obtain rfl : e.cell 3 4 (by decide) = n := congrFun he 3
    exact preBalancedLeg_pentagon ρ F e
  triangle m n := by
    obtain ⟨e, he⟩ := exists_spine_eq (B := B) fun i => match i with
      | 0 => m
      | 1 => n
    obtain rfl : e.cell 0 1 (by decide) = m := congrFun he 0
    obtain rfl : e.cell 1 2 (by decide) = n := congrFun he 1
    exact preBalancedLeg_triangle ρ F e

end RightExact

end ComparisonTheorems.TCPresentation
