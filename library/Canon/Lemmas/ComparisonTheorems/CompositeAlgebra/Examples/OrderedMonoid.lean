/-
Active morphisms and sums of words in an ordered monoid.
-/
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.Gluing
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.OrderedElements
import Canon.Lemmas.InfinityCat.CofinalAdjoint

/-!
# Words in an ordered monoid

An object of the monoidal infinity-category of an ordered monoid `M` is a finite word in `M`.  Its
value over the corolla is the product of its letters, and words are added by writing them one after
the other.

## Main results

* `ComparisonTheorems.CompositeAlgebra.hasActiveValues_orderedBarProj`: the product of the letters.
* `ComparisonTheorems.CompositeAlgebra.exists_append`: sums of diagrams of words.
* `ComparisonTheorems.CompositeAlgebra.wordProd_eq_mul`: the product of a sum.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.MonoidBar

namespace ComparisonTheorems.CompositeAlgebra

/-! ### Words written one after the other -/

section Append

variable {M : Type u} [Monoid M] {m k m' k' : ℕ}

/-- The first part of two words written one after the other. -/
theorem barMap_frontMap (x : Fin (m + k) → M) (i : Fin m) :
    barMap (frontMap m k) x i = x (Fin.castAdd k i) :=
  segProd_succ x i (by omega)

/-- The second part of two words written one after the other. -/
theorem barMap_backMap (x : Fin (m + k) → M) (i : Fin k) :
    barMap (backMap m k) x i = x (Fin.natAdd m i) :=
  segProd_succ x (m + i) (by omega)

/-- Glued maps act on the two parts of a word separately. -/
theorem barMap_glueMap {f : Fin (m' + 1) →o Fin (m + 1)} {g : Fin (k' + 1) →o Fin (k + 1)}
    (hf : f (Fin.last m') = Fin.last m) (hg : g 0 = 0) (w : Fin m → M) (v : Fin k → M) :
    barMap (glueMap f g) (Fin.append w v) = Fin.append (barMap f w) (barMap g v) := by
  have hw : barMap (frontMap m k) (Fin.append w v) = w :=
    funext fun i => (barMap_frontMap _ i).trans (Fin.append_left w v i)
  have hv : barMap (backMap m k) (Fin.append w v) = v :=
    funext fun i => (barMap_backMap _ i).trans (Fin.append_right w v i)
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have h : (glueMap f g).comp (frontMap m' k') = (frontMap m k).comp f :=
      OrderHom.ext _ _ (funext fun j => glueMap_front hg j)
    rw [Fin.append_left]
    refine (barMap_frontMap _ i).symm.trans ?_
    rw [← barMap_comp, h, barMap_comp, hw]
  · have h : (glueMap f g).comp (backMap m' k') = (backMap m k).comp g :=
      OrderHom.ext _ _ (funext fun j => glueMap_back hf j)
    rw [Fin.append_right]
    refine (barMap_backMap _ i).symm.trans ?_
    rw [← barMap_comp, h, barMap_comp, hv]

/-- Words written one after the other are compared letter by letter. -/
theorem append_le_append {M : Type*} [Preorder M] {w w' : Fin m → M} {v v' : Fin k → M}
    (hw : w ≤ w') (hv : v ≤ v') : Fin.append w v ≤ Fin.append w' v' := fun i => by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, Fin.append_left]
    exact hw i
  · rw [Fin.append_right, Fin.append_right]
    exact hv i

end Append

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- The product of the letters of a word. -/
def wordProd (x : (nerve (OrderedElements (orderedBarFunctor M))) _⦋0⦌) : M :=
  segProd (k := ((nerveEquiv x).base.unop.shape 0).len) (nerveEquiv x).val 0
    ((nerveEquiv x).base.unop.shape 0).len

variable (M) in
/-- The products of words determine the active morphisms to words of one letter. -/
theorem hasActiveValues_orderedBarProj :
    HasActiveValues (orderedBarProj M) wordProd :=
  (hasActiveValues_orderedProj (orderedBarFunctor M)).comp_orderIso (OrderIso.funUnique (Fin 1) M)

variable (M) in
/-- The morphisms of words over active morphisms. -/
def activeWord : MorphismProperty (OrderedElements (orderedBarFunctor M)) :=
  (active.{u} 1).inverseImage (OrderedElements.π _)

instance : (activeWord M).IsMultiplicative :=
  inferInstanceAs ((active.{u} 1).inverseImage (OrderedElements.π _)).IsMultiplicative

variable (M) in
/-- The lengths of words, for morphisms over active morphisms. -/
def activeWordBase : WideSubcategory (activeWord M) ⥤ WideSubcategory (active.{u} 1) where
  obj X := ⟨X.obj.base⟩
  map f := ⟨f.hom.1, f.property⟩

variable (M) in
/-- Writing two words one after the other, as a functor of pairs of morphisms over active
morphisms. -/
def appendWords : WideSubcategory (activeWord M) × WideSubcategory (activeWord M) ⥤
    OrderedElements (orderedBarFunctor M) :=
  OrderedElements.lift _ ((activeWordBase M).prod (activeWordBase M) ⋙ glue 1)
    (fun X => Fin.append (α := M) X.1.obj.val X.2.obj.val) fun f =>
      (barMap_glueMap (f.1.property 0).2 (f.2.property 0).1 _ _).le.trans
        (append_le_append f.1.hom.2 f.2.hom.2)

/-- A natural transformation between the lengths of words that carries the words of one functor
below those of the other. -/
def liftTransformation {n : ℕ} {F : (DeltaN.{u} n)ᵒᵖ ⥤ PartOrd.{u}} {J : Type*} [Category* J]
    {G G' : J ⥤ OrderedElements F} (α : G ⋙ OrderedElements.π F ⟶ G' ⋙ OrderedElements.π F)
    (h : ∀ j, F.map (α.app j) (G.obj j).val ≤ (G'.obj j).val) : G ⟶ G' where
  app j := ⟨α.app j, h j⟩
  naturality _ _ f := Subtype.ext (α.naturality f)

variable (M) in
/-- The first of two words written one after the other. -/
def appendWordsFront : appendWords M ⟶ CategoryTheory.Prod.fst _ _ ⋙ wideSubcategoryInclusion _ :=
  liftTransformation
    (Functor.whiskerLeft ((activeWordBase M).prod (activeWordBase M)) (glueFront 1))
    fun _ => le_of_eq (funext fun i => (barMap_frontMap (M := M) _ i).trans (Fin.append_left _ _ i))

variable (M) in
/-- The second of two words written one after the other. -/
def appendWordsBack : appendWords M ⟶ CategoryTheory.Prod.snd _ _ ⋙ wideSubcategoryInclusion _ :=
  liftTransformation (Functor.whiskerLeft ((activeWordBase M).prod (activeWordBase M)) (glueBack 1))
    fun _ => le_of_eq (funext fun i => (barMap_backMap (M := M) _ i).trans (Fin.append_right _ _ i))

variable {L : SSet.{u}}

section Wide

variable {E : Type u} [Category.{0} E] {W : MorphismProperty E} [W.IsMultiplicative]

omit [W.IsMultiplicative] in
/-- A diagram in a nerve with all its edges in `W` sends the vertices `i ≤ j` of a simplex to
objects joined by a morphism in `W`. -/
theorem map_mem_of_edges {f : L ⟶ nerve E} (hf : ∀ e : L _⦋1⦌, W (ComposableArrows.hom (f.app _ e)))
    {m : SimplexCategoryᵒᵖ} (y : L.obj m) {i j : Fin (m.unop.len + 1)} (h : i ⟶ j) :
    W ((f.app m y).map h) := by
  have := hf (L.map (SimplexCategory.mkOfLe i j (leOfHom h)).op y)
  rw [NatTrans.naturality_apply] at this
  exact this

/-- Functors to a wide subcategory are equal if they are equal as functors to the category. -/
theorem wideSubcategory_functor_ext {J : Type*} [Category* J] {F G : J ⥤ WideSubcategory W}
    (h : F ⋙ wideSubcategoryInclusion _ = G ⋙ wideSubcategoryInclusion _) : F = G := by
  refine CategoryTheory.Functor.ext (fun j => WideSubcategory.ext (Functor.congr_obj h j))
    fun j j' f => (wideSubcategoryInclusion W).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

/-- A diagram in a nerve with all its edges in `W` is one in the nerve of the wide subcategory. -/
theorem exists_toWideSubcategory {f : L ⟶ nerve E}
    (hf : ∀ e : L _⦋1⦌, W (ComposableArrows.hom (f.app _ e))) :
    ∃ g : L ⟶ nerve (WideSubcategory W), g ≫ nerveMap (wideSubcategoryInclusion W) = f :=
  ⟨{ app := fun m => ↾fun y =>
      { obj := fun i => ⟨(f.app m y).obj i⟩
        map := fun h => ⟨(f.app m y).map h, map_mem_of_edges hf y h⟩
        map_id := fun i => by ext; exact (f.app m y).map_id i
        map_comp := fun g h => by ext; exact (f.app m y).map_comp g h }
     naturality := fun _ _ θ => by
      refine ConcreteCategory.hom_ext _ _ fun y => wideSubcategory_functor_ext ?_
      exact NatTrans.naturality_apply f θ y }, rfl⟩

end Wide

/-- The component of the homotopy of a natural transformation along a diagram. -/
theorem component_whiskerRight_nerveHomotopy {J E : Type u} [Category.{0} J] [Category.{0} E]
    {G G' : J ⥤ E} (α : G ⟶ G') (f : L ⟶ nerve J) (l : L _⦋0⦌) :
    yonedaEquiv (CartesianMonoidalCategory.lift (const l) (𝟙 Δ[1]) ≫ f ▷ Δ[1] ≫ nerveHomotopy α) =
      ComposableArrows.mk₁ (α.app (nerveEquiv (f.app _ l))) := by
  rw [← component_nerveHomotopy, ← Category.assoc]
  congr 2
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
  rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, const_comp]
  congr 1
  exact (nerveEquiv.symm_apply_apply _).symm

/-- **Sums of words.** For two diagrams `F` and `G` of active morphisms of words the words of `F`
followed by those of `G` form a diagram of active morphisms.  It has natural morphisms to `F` and to
`G`, which are coCartesian and lie over the inclusions of the two parts of glued ordinals. -/
theorem exists_append (F G : L ⟶ (activeMorphisms (orderedBarProj M) : SSet.{u})) :
    ∃ (H : L ⟶ (activeMorphisms (orderedBarProj M) : SSet.{u}))
      (a b : L ⊗ Δ[1] ⟶ nerve (OrderedElements (orderedBarFunctor M))),
      ι₀ ≫ a = H ≫ (activeMorphisms (orderedBarProj M)).ι ∧
      ι₁ ≫ a = F ≫ (activeMorphisms (orderedBarProj M)).ι ∧
      ι₀ ≫ b = H ≫ (activeMorphisms (orderedBarProj M)).ι ∧
      ι₁ ≫ b = G ≫ (activeMorphisms (orderedBarProj M)).ι ∧
      ∀ l, IsCoCartesianEdge (orderedBarProj M)
          (yonedaEquiv (CartesianMonoidalCategory.lift (const l) (𝟙 Δ[1]) ≫ a)) ∧
        IsCoCartesianEdge (orderedBarProj M)
          (yonedaEquiv (CartesianMonoidalCategory.lift (const l) (𝟙 Δ[1]) ≫ b)) ∧
        ∃ X, (orderedBarProj M).app _
            (yonedaEquiv (CartesianMonoidalCategory.lift (const l) (𝟙 Δ[1]) ≫ a)) =
              ComposableArrows.mk₁ ((glueFront 1).app X) ∧
          (orderedBarProj M).app _
            (yonedaEquiv (CartesianMonoidalCategory.lift (const l) (𝟙 Δ[1]) ≫ b)) =
              ComposableArrows.mk₁ ((glueBack 1).app X) := by
  obtain ⟨f, hf⟩ := exists_toWideSubcategory (W := activeWord M)
    (f := F ≫ (activeMorphisms (orderedBarProj M)).ι)
    fun e => isActiveEdge_of_mem (p := orderedBarProj M) (F.app _ e)
  obtain ⟨g, hg⟩ := exists_toWideSubcategory (W := activeWord M)
    (f := G ≫ (activeMorphisms (orderedBarProj M)).ι)
    fun e => isActiveEdge_of_mem (p := orderedBarProj M) (G.app _ e)
  let k := CartesianMonoidalCategory.lift f g ≫ (nerveProdIso _ _).inv
  have hk : ∀ e, NDelta.IsActiveEdge ((orderedBarProj M).app _
      ((k ≫ nerveMap (appendWords M)).app _ e)) := fun e => active_glue_map _
  refine ⟨toActivePart _ hk, k ▷ Δ[1] ≫ nerveHomotopy (appendWordsFront M),
    k ▷ Δ[1] ≫ nerveHomotopy (appendWordsBack M), ?_, ?_, ?_, ?_, fun l => ?_⟩
  · rw [ι₀_comp_assoc, ι₀_nerveHomotopy, toActivePart_ι]
  · rw [ι₁_comp_assoc, ι₁_nerveHomotopy, ← hf]
    rfl
  · rw [ι₀_comp_assoc, ι₀_nerveHomotopy, toActivePart_ι]
  · rw [ι₁_comp_assoc, ι₁_nerveHomotopy, ← hg]
    rfl
  · have e₁ := component_whiskerRight_nerveHomotopy (appendWordsFront M) k l
    have e₂ := component_whiskerRight_nerveHomotopy (appendWordsBack M) k l
    refine ⟨(congrArg (IsCoCartesianEdge (orderedBarProj M)) e₁).mpr
      ((OrderedElements.isCoCartesianEdge_iff _ _).2 (funext fun i => ?_)),
      (congrArg (IsCoCartesianEdge (orderedBarProj M)) e₂).mpr
        ((OrderedElements.isCoCartesianEdge_iff _ _).2 (funext fun i => ?_)),
      _, (congrArg ((orderedBarProj M).app _) e₁).trans (nerveMap_app_mk₁ _ _),
      (congrArg ((orderedBarProj M).app _) e₂).trans (nerveMap_app_mk₁ _ _)⟩
    · exact (barMap_frontMap (M := M) _ i).trans (Fin.append_left _ _ i)
    · exact (barMap_backMap (M := M) _ i).trans (Fin.append_right _ _ i)

/-- The product of the end of a coCartesian edge is the product of the letters of its start between
the images of the least and the greatest element. -/
theorem wordProd_right {w x : OrderedElements (orderedBarFunctor M)} {f : w ⟶ x}
    (hf : IsCoCartesianEdge (orderedBarProj M) (ComposableArrows.mk₁ f)) :
    wordProd (nerveEquiv.symm x) = segProd (k := (w.base.unop.shape 0).len) w.val
      ((f.1.unop 0).toOrderHom 0) ((f.1.unop 0).toOrderHom (Fin.last _)) :=
  (congrArg (fun v => segProd (k := (x.base.unop.shape 0).len) v 0 (x.base.unop.shape 0).len)
    ((OrderedElements.isCoCartesianEdge_iff _ f).1 hf).symm).trans
      (segProd_barMap (f.1.unop 0).toOrderHom _ 0 _ (Nat.zero_le _) le_rfl)

variable {e e' : (nerve (OrderedElements (orderedBarFunctor M))) _⦋1⦌}

/-- A coCartesian edge over an active edge keeps the product. -/
theorem wordProd_eq_of_isActiveEdge (he : IsCoCartesianEdge (orderedBarProj M) e)
    (h : NDelta.IsActiveEdge ((orderedBarProj M).app _ e)) :
    wordProd ((nerve _).δ 1 e) = wordProd ((nerve _).δ 0 e) := by
  obtain ⟨w, x, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine Eq.trans ?_ (wordProd_right he).symm
  exact congrArg₂ (segProd (k := (w.base.unop.shape 0).len) w.val) (congrArg Fin.val (h 0).1).symm
    (congrArg Fin.val (h 0).2).symm

/-- **The product of a sum.** If two coCartesian edges with the same start lie over morphisms that
cut the interval of the start in two, then the product of the start is that of the two ends. -/
theorem wordProd_eq_mul (h : (nerve _).δ 1 e = (nerve _).δ 1 e')
    (he : IsCoCartesianEdge (orderedBarProj M) e) (he' : IsCoCartesianEdge (orderedBarProj M) e')
    (h₀ : ((ComposableArrows.hom ((orderedBarProj M).app _ e)).unop 0).toOrderHom 0 = 0)
    (h₁ : (((ComposableArrows.hom ((orderedBarProj M).app _ e)).unop 0).toOrderHom (Fin.last _) :
      ℕ) = ((ComposableArrows.hom ((orderedBarProj M).app _ e')).unop 0).toOrderHom 0)
    (h₂ : ((ComposableArrows.hom ((orderedBarProj M).app _ e')).unop 0).toOrderHom (Fin.last _) =
      Fin.last _) :
    wordProd ((nerve _).δ 1 e) = wordProd ((nerve _).δ 0 e) * wordProd ((nerve _).δ 0 e') := by
  obtain ⟨w, x, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨w', y, g, rfl⟩ := ComposableArrows.mk₁_surjective e'
  obtain rfl : w = w' := congrArg (fun s : ComposableArrows _ 0 => s.obj 0) h
  change ((f.1.unop 0).toOrderHom (Fin.last _) : ℕ) = (g.1.unop 0).toOrderHom 0 at h₁
  refine Eq.trans ?_ (congrArg₂ (· * ·) (wordProd_right he) (wordProd_right he')).symm
  dsimp only
  rw [h₁]
  refine Eq.trans ?_ (segProd_mul (k := (w.base.unop.shape 0).len) w.val ?_ ?_).symm
  · exact congrArg₂ (segProd (k := (w.base.unop.shape 0).len) w.val) (congrArg Fin.val h₀).symm
      (congrArg Fin.val h₂).symm
  · rw [← h₁]
    exact (f.1.unop 0).toOrderHom.monotone (Fin.zero_le _)
  · exact (g.1.unop 0).toOrderHom.monotone (Fin.zero_le _)

/-- An active pushforward of diagrams of words keeps the products. -/
theorem wordProd_eq_of_isActivePushforward
    {F F' : L ⟶ nerve (OrderedElements (orderedBarFunctor M))} {G : L ⊗ Δ[1] ⟶ nerve _}
    (hG : IsActivePushforward (orderedBarProj M) G) (h₀ : ι₀ ≫ G = F) (h₁ : ι₁ ≫ G = F')
    (l : L _⦋0⦌) : wordProd (F'.app _ l) = wordProd (F.app _ l) := by
  subst h₀ h₁
  rw [← δ_one_component, ← δ_zero_component]
  exact (wordProd_eq_of_isActiveEdge (hG l).1 (hG l).2).symm

/-- If a diagram `H` over the words has coCartesian morphisms to `F` and to `G` that cut its words
in two, then its products are those of `F` times those of `G`. -/
theorem wordProd_eq_mul_of_components {D : SSet.{u}} {r : D ⟶ NDelta.{u} 1}
    {t : D ⟶ nerve (OrderedElements (orderedBarFunctor M))} (ht : t ≫ orderedBarProj M = r)
    (hc : ∀ e, IsCoCartesianEdge r e → IsCoCartesianEdge (orderedBarProj M) (t.app _ e))
    {F G H : L ⟶ D} {a b : L ⊗ Δ[1] ⟶ D} (a₀ : ι₀ ≫ a = H) (a₁ : ι₁ ≫ a = F) (b₀ : ι₀ ≫ b = H)
    (b₁ : ι₁ ≫ b = G) {l : L _⦋0⦌} {e e' : D _⦋1⦌}
    (he : yonedaEquiv (CartesianMonoidalCategory.lift (const l) (𝟙 Δ[1]) ≫ a) = e)
    (he' : yonedaEquiv (CartesianMonoidalCategory.lift (const l) (𝟙 Δ[1]) ≫ b) = e')
    (ha : IsCoCartesianEdge r e) (hb : IsCoCartesianEdge r e')
    (h₀ : ((ComposableArrows.hom (r.app _ e)).unop 0).toOrderHom 0 = 0)
    (h₁ : (((ComposableArrows.hom (r.app _ e)).unop 0).toOrderHom (Fin.last _) : ℕ) =
      ((ComposableArrows.hom (r.app _ e')).unop 0).toOrderHom 0)
    (h₂ : ((ComposableArrows.hom (r.app _ e')).unop 0).toOrderHom (Fin.last _) = Fin.last _) :
    wordProd (t.app _ (H.app _ l)) =
      wordProd (t.app _ (F.app _ l)) * wordProd (t.app _ (G.app _ l)) := by
  have hH : D.δ 1 e = H.app _ l := by rw [← he, δ_one_component, a₀]
  have hH' : D.δ 1 e' = H.app _ l := by rw [← he', δ_one_component, b₀]
  have hF : D.δ 0 e = F.app _ l := by rw [← he, δ_zero_component, a₁]
  have hG : D.δ 0 e' = G.app _ l := by rw [← he', δ_zero_component, b₁]
  subst ht
  rw [← hF, ← hG, ← hH, δ_naturality_apply, δ_naturality_apply, δ_naturality_apply]
  refine wordProd_eq_mul ?_ (hc _ ha) (hc _ hb) h₀ h₁ h₂
  rw [← δ_naturality_apply, ← δ_naturality_apply, hH, hH']

end ComparisonTheorems.CompositeAlgebra
