import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Restrict
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Vertex

/-!
# Faces and projections of the cells of curves

The family of a curve on a restricted and pushed family, itself restricted along a map of the
indices and pushed along a map of finite pointed sets, is the family of the restricted curve on
the family, exactly.

## Main results

* `Canon.Planar.rideOver_restricts`, `Canon.Planar.rideFold_restricts`
* `Canon.Planar.curveSection_transport`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

variable {m : ℕ} {q p p' p'' : SegalGamma} {A B : SimplexCategory}

/-- The lines and their maps only depend on the maps to `[a]`. -/
theorem Curve.lineMap_congr (C : Curve p p' A) {l l' : SimplexCategory} {ξ ξ₁ : l ⟶ A}
    {ξ' ξ'₁ : l' ⟶ A} (e : ξ = ξ₁) (e' : ξ' = ξ'₁) (f : l' ⟶ l) (hf : f ≫ ξ = ξ') :
    C.lineMap f hf = eqToHom (by rw [e']) ≫
      C.lineMap f (show f ≫ ξ₁ = ξ'₁ by rw [← e, hf, e']) ≫ eqToHom (by rw [e]) := by
  subst e e'
  simp

/-- The map of cells of a map of finite pointed sets. -/
def levelPush {p p' : SegalGamma} (φ : p ⟶ p') (b : MultiSimplex m) :
    (levelIndex p m).obj (op b) ⟶ (levelIndex p' m).obj (op b) :=
  SegalGamma.smash.map (X := (p, (SegalGamma.ofSimplices m).obj (op b)))
    (Y := (p', (SegalGamma.ofSimplices m).obj (op b)))
    (φ, (SegalGamma.ofSimplices m).map (𝟙 (op b)))

/-- A map of finite pointed sets acts on the first coordinate of the cells. -/
theorem levelPush_eq_some_iff (φ : p ⟶ p') (b : MultiSimplex m) (c : Fin p.card)
    (c' : Fin p'.card) (j j' : MultiSimplex.Cell b) :
    (levelPush φ b).toFun (finProdFinEquiv (c, finPiFinEquiv j)) =
        some (finProdFinEquiv (c', finPiFinEquiv j')) ↔ φ.toFun c = some c' ∧ j' = j := by
  have key : ∀ z : Fin p.card × Fin (∏ i, (b i).len), z = (c, finPiFinEquiv j) →
      ((φ.toFun z.1).bind (fun e ↦ ((Option.some : Fin (∏ i, (b i).len) → _) z.2).map
        fun w ↦ finProdFinEquiv (e, w)) = some (finProdFinEquiv (c', finPiFinEquiv j')) ↔
          φ.toFun c = some c' ∧ j' = j) := by
    rintro _ rfl
    simp only [Option.map_some, Option.bind_eq_some_iff, Option.some.injEq,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    exact ⟨fun ⟨e, h₁, h₂, h₃⟩ ↦ ⟨h₂ ▸ h₁, h₃.symm⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨c', h₁, rfl, by rw [h₂]⟩⟩
  rw [levelPush, (SegalGamma.ofSimplices m).map_id]
  exact key _ (finProdFinEquiv.symm_apply_apply _)

/-- The identification of cells of equal multi-simplices keeps their coordinates. -/
theorem levelIndex_eqToHom_apply {b b' : MultiSimplex m} (e : b' = b) (c : Fin p.card)
    (j : MultiSimplex.Cell b') :
    ∃ j' : MultiSimplex.Cell b, (∀ i, (j' i : ℕ) = j i) ∧
      (eqToHom (congrArg (fun l ↦ (levelIndex p m).obj (op l)) e)).toFun
        (finProdFinEquiv (c, finPiFinEquiv j)) = some (finProdFinEquiv (c, finPiFinEquiv j')) := by
  subst e
  exact ⟨j, fun _ ↦ rfl, rfl⟩

section

variable {D : Curve q p'' B} {C : Curve p p' A} {g : B ⟶ A} {φ : q ⟶ p} {ψ : p' ⟶ p''}

/-- The lines of a restricted curve are those of the curve after composing. -/
theorem lineFunctor_restricts (R : Curve.Restricts D C g φ ψ) {K' K K₀ K₀' : SimplexCategory}
    {h : K' ⟶ K} {a : K ⟶ A} {a' : K' ⟶ B} (sq : a' ≫ g = h ≫ a) (g₀ : K₀ ⟶ K₀')
    (hg₀ : g₀.toOrderHom 0 = 0) :
    (D.lineFunctor a' : Over K' ⥤ Over K₀') = Over.map h ⋙ C.lineFunctor a ⋙ Over.map g₀ := by
  have hξ : ∀ z : Over K', (z.hom ≫ a') ≫ g = (z.hom ≫ h) ≫ a := fun z ↦ by
    simp only [Category.assoc, sq]
  have hobj : ∀ z : Over K', D.lineObj (z.hom ≫ a') = C.lineObj ((z.hom ≫ h) ≫ a) := fun z ↦
    (R.lineObj_eq _).trans (congrArg C.lineObj (hξ z))
  have hconst : ∀ L : SimplexCategory, SimplexCategory.const L K₀ 0 ≫ g₀ =
      SimplexCategory.const L K₀' 0 := fun L ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ hg₀))
  have hobj' : ∀ z : Over K', (D.lineFunctor a' : Over K' ⥤ Over K₀').obj z =
      (Over.map h ⋙ C.lineFunctor a ⋙ Over.map g₀).obj z := fun z ↦
    (congrArg (fun L ↦ Over.mk (SimplexCategory.const L K₀' 0)) (hobj z)).trans
      (congrArg Over.mk (hconst _)).symm
  refine CategoryTheory.Functor.ext hobj' fun z z' f ↦ ?_
  refine Over.OverMorphism.ext ?_
  have hl : ∀ {X Y : Over K₀'} (e : X = Y), (eqToHom e).left = eqToHom (congrArg Comma.left e) :=
    fun {X Y} e ↦ by subst e; rfl
  rw [Over.comp_left, Over.comp_left, hl, hl]
  refine (R.lineMap_eq f.left _).trans ?_
  rw [C.lineMap_congr (hξ z') (hξ z) f.left _]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rfl

variable {k' k k₀ k₀' : MultiSimplex m} {h : k' ⟶ k} {r : k ⟶ k₀} {g₀ : k₀ ⟶ k₀'} {y : Fin m}
  {a : k y ⟶ A} {a' : k' y ⟶ B}

/-- The functor of a restricted curve is that of the curve after composing. -/
theorem rideOver_restricts (R : Curve.Restricts D C g φ ψ) (sq : a' ≫ g = h y ≫ a)
    (hg₀ : (g₀ y).toOrderHom 0 = 0) :
    rideOver D (h ≫ r ≫ g₀) y a' =
      (Over.map h).op ⋙ rideOver C r y a ⋙ (Over.map g₀).op := by
  have e : rideFamily D (h ≫ r ≫ g₀) y a' =
      fun i ↦ Over.map (h i) ⋙ rideFamily C r y a i ⋙ Over.map (g₀ i) := by
    funext i
    rcases eq_or_ne i y with rfl | hi
    · rw [rideFamily_self, rideFamily_self]
      exact lineFunctor_restricts R sq (g₀ i) hg₀
    · rw [rideFamily_of_ne D (h ≫ r ≫ g₀) y a' hi, rideFamily_of_ne C r y a hi, ← Over.mapComp_eq,
        ← Over.mapComp_eq]
      rfl
  exact congrArg (fun Φ ↦ (piOver Φ).op) e

/-- The cells of a restricted curve fold as those of the curve, between `φ` and `ψ`. -/
theorem folds_restricts_iff (R : Curve.Restricts D C g φ ψ) (sq : a' ≫ g = h y ≫ a) (z : Over k')
    (c : Fin q.card)
    (j' : MultiSimplex.Cell ((piOver (rideFamily D (h ≫ r ≫ g₀) y a')).obj z).left)
    (j : MultiSimplex.Cell ((piOver (rideFamily C r y a)).obj ((Over.map h).obj z)).left)
    (hj : ∀ i, (j' i : ℕ) = j i) (d : Fin p''.card) (t : MultiSimplex.Cell z.left) :
    Folds D (h ≫ r ≫ g₀) y a' z c j' (d, t) ↔
      ∃ c', φ.toFun c = some c' ∧ ∃ d₀,
        Folds C r y a ((Over.map h).obj z) c' j (d₀, t) ∧ ψ.toFun d₀ = some d := by
  have hξ : (z.hom y ≫ a') ≫ g = ((Over.map h).obj z).hom y ≫ a := by
    rw [Category.assoc, sq, ← Category.assoc]
    rfl
  unfold Folds
  rw [R.afterValue_eq, hj y, hξ]
  constructor
  · rintro ⟨hy, hne⟩
    obtain ⟨c', hc', hy'⟩ := Option.bind_eq_some_iff.1 hy
    obtain ⟨⟨d₀, t₀⟩, h₀, h₁⟩ := Option.bind_eq_some_iff.1 hy'
    obtain ⟨e, he, h₂⟩ := Option.map_eq_some_iff.1 h₁
    have h₃ := Prod.ext_iff.1 h₂
    exact ⟨c', hc', d₀, ⟨h₀.trans (congrArg (fun w ↦ some (d₀, w)) h₃.2),
      fun i hi ↦ (hne i hi).trans (hj i)⟩, he.trans (congrArg some h₃.1)⟩
  · rintro ⟨c', hc', d₀, ⟨h₀, hne⟩, he⟩
    exact ⟨Option.bind_eq_some_iff.2 ⟨c', hc', Option.bind_eq_some_iff.2
      ⟨(d₀, t y), h₀, Option.map_eq_some_iff.2 ⟨d, he, rfl⟩⟩⟩,
      fun i hi ↦ (hne i hi).trans (hj i).symm⟩

/-- The fold of a restricted curve is that of the curve between `φ` and `ψ`. -/
theorem rideFold_restricts (R : Curve.Restricts D C g φ ψ) (sq : a' ≫ g = h y ≫ a) (z : Over k')
    (e : ((piOver (rideFamily C r y a)).obj ((Over.map h).obj z)).left =
      ((piOver (rideFamily D (h ≫ r ≫ g₀) y a')).obj z).left) :
    eqToHom (congrArg (fun l ↦ (levelIndex q m).obj (op l)) e) ≫
        rideFoldMap D (h ≫ r ≫ g₀) y a' z =
      levelPush φ ((piOver (rideFamily C r y a)).obj ((Over.map h).obj z)).left ≫
        rideFoldMap C r y a ((Over.map h).obj z) ≫ levelPush ψ z.left := by
  refine SegalGamma.Hom.ext (funext fun x ↦ Option.ext fun w ↦ ?_)
  obtain ⟨⟨c, x⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨j, rfl⟩ := finPiFinEquiv.surjective x
  obtain ⟨⟨d, w⟩, rfl⟩ := finProdFinEquiv.surjective w
  obtain ⟨t, rfl⟩ := finPiFinEquiv.surjective w
  obtain ⟨j', hj, hj'⟩ := levelIndex_eqToHom_apply (p := q) e c j
  refine Iff.trans (iff_of_eq (congrArg (· = _) ((congrArg (Option.bind · _) hj').trans
    (Option.bind_some _ _)))) ?_
  refine ((rideFoldMap_eq_some_iff D (h ≫ r ≫ g₀) y a' z c j' (d, t)).trans
    (folds_restricts_iff R sq z c j' j hj d t)).trans ?_
  refine Iff.trans ?_ Option.bind_eq_some_iff.symm
  constructor
  · rintro ⟨c', hc', d₀, h₀, h₁⟩
    exact ⟨_, (levelPush_eq_some_iff φ _ c c' j j).2 ⟨hc', rfl⟩, Option.bind_eq_some_iff.2
      ⟨_, (rideFoldMap_eq_some_iff C r y a _ c' j (d₀, t)).2 h₀,
        (levelPush_eq_some_iff ψ _ d₀ d t t).2 ⟨h₁, rfl⟩⟩⟩
  · rintro ⟨u, hu, hrest⟩
    obtain ⟨v, h₀, h₁⟩ := Option.bind_eq_some_iff.1 hrest
    obtain ⟨⟨c', x₁⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨j₁, rfl⟩ := finPiFinEquiv.surjective x₁
    obtain ⟨hc', rfl⟩ := (levelPush_eq_some_iff φ _ c c' j j₁).1 hu
    obtain ⟨⟨d₀, x₀⟩, rfl⟩ := finProdFinEquiv.surjective v
    obtain ⟨t₀, rfl⟩ := finPiFinEquiv.surjective x₀
    obtain ⟨h₂, rfl⟩ := (levelPush_eq_some_iff ψ _ d₀ d t₀ t).1 h₁
    exact ⟨c', hc', d₀, (rideFoldMap_eq_some_iff C r y a ((Over.map h).obj z) c' j₁ (d₀, t)).1 h₀, h₂⟩

end

variable {S : SymmetricMonoidalQuasicategory.{u}} {v₀ v v' v'' : MultiSimplex (m + 1)}

/-- Values of a section along equal functors. -/
theorem map_app_comp_congr {k : MultiSimplex m}
    {Φ Φ' : (Over k)ᵒᵖ ⥤ (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ} (e : Φ' = Φ)
    (s : NerveSection (moritaProjection v ⦋0⦌) ((S.gridDiagram m).obj p))
    {d : SimplexCategoryᵒᵖ} (σ : ComposableArrows (Over k)ᵒᵖ d.unop.len)
    (w : (SSet.stdSimplex.obj (v (Fin.last m)) ⊗ SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}).obj d)
    {X : SegalGamma} (ω : (levelIndex p m).obj (op (Φ'.obj σ.right).unop.left) ⟶ X) :
    (S.diagram.map ω).app d (s.app ((nerveMap Φ').app d σ, w)) =
      (S.diagram.map (eqToHom (congrArg (fun F : (Over k)ᵒᵖ ⥤
          (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ ↦
          (levelIndex p m).obj (op (F.obj σ.right).unop.left)) e.symm) ≫ ω)).app d
        (s.app ((nerveMap Φ).app d σ, w)) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

/-- A curve's family on a restricted and pushed family, restricted and pushed, is that of the
restricted curve on the family. -/
theorem curveSection_transport {C : Curve p p' A} (hC : C.IsValid) {D : Curve q p'' B}
    (hD : D.IsValid) {g : B ⟶ A} {φ : q ⟶ p} {ψ : p' ⟶ p''} (R : Curve.Restricts D C g φ ψ)
    (g₀ : v ⟶ v₀) (r : v' ⟶ v) (y : Fin m) (a : v' y.castSucc ⟶ A) (h : v'' ⟶ v')
    (a' : v'' y.castSucc ⟶ B) (sq : a' ≫ g = h y.castSucc ≫ a)
    (hg₀ : (g₀ y.castSucc).toOrderHom 0 = 0)
    (s : NerveSection (moritaProjection v₀ ⦋0⦌) ((S.gridDiagram m).obj q)) :
    (curveSection C hC r y a (s.transport ((S.gridDiagram m).map φ) g₀ (𝟙 _))).transport
        ((S.gridDiagram m).map ψ) h (𝟙 _) =
      curveSection D hD (h ≫ r ≫ g₀) y a' s := by
  refine NerveSection.ext (funext fun d ↦ funext fun ⟨σ, w, w₀⟩ ↦ ?_)
  symm
  let hk := (MultiSimplex.firstIndices m).map h
  let rk := (MultiSimplex.firstIndices m).map r
  let gk := (MultiSimplex.firstIndices m).map g₀
  let τ : ComposableArrows (Over ((MultiSimplex.firstIndices m).obj v''))ᵒᵖ d.unop.len := σ
  let z : Over ((MultiSimplex.firstIndices m).obj v'') := τ.right.unop
  have e := rideOver_restricts (h := hk) (r := rk) (g₀ := gk) (a := a) (a' := a') R sq hg₀
  have hz : ((piOver (rideFamily C rk y a)).obj ((Over.map hk).obj z)).left =
      ((piOver (rideFamily D (hk ≫ rk ≫ gk) y a')).obj z).left :=
    congrArg (fun F ↦ (F.obj (op z)).unop.left) e.symm
  let w' : (SSet.stdSimplex.obj (v₀ (Fin.last m)) ⊗ SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}).obj d :=
    ((SSet.stdSimplex.map ((h ≫ r ≫ g₀) (Fin.last m))).app d w, w₀)
  have hω : eqToHom (congrArg (fun l ↦ (levelIndex q m).obj (op l)) hz) ≫
      rideFoldMap D (hk ≫ rk ≫ gk) y a' z = _ :=
    rideFold_restricts (h := hk) (r := rk) (g₀ := gk) (a := a) (a' := a') R sq z hz
  refine (map_app_comp_congr e s τ w' (rideFoldMap D (hk ≫ rk ≫ gk) y a' z)).trans ?_
  refine (congrArg (fun f ↦ (S.diagram.map f).app d _) hω).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) d) _).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) d) _).trans ?_
  refine congrArg ((S.diagram.map _).app d) (congrArg ((S.diagram.map _).app d)
    (congrArg ((S.diagram.map _).app d) ?_))
  refine eq_of_heq (NerveSection.app_heq s (Prod.ext rfl (Prod.ext ?_ ?_)))
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_comp
      (h (Fin.last m)) (r (Fin.last m) ≫ g₀ (Fin.last m))) d) w).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_comp
        (r (Fin.last m)) (g₀ (Fin.last m))) d) _)
  · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (SSet.stdSimplex.map_id ⦋0⦌) d) _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
        (SSet.stdSimplex.map_id ⦋0⦌) d) w₀)).symm

end Canon.Planar
