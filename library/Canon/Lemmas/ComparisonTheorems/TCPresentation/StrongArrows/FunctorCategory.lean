/-
Strong arrows are functors from a walking string of cells.
-/
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows

/-!
# Strong arrows are functors from a walking string of cells

Let `π` be the rows of a symmetric monoidal `(∞, 2)`-category `C`, and `Θ(j, l)` the walking string
of `j` composable strings of `l` cells.  A family of strong arrows of shape `([j], l)` in `C`, with
parameters in an infinity-category `T`, is the same as a functor from `Θ(j, l) × T` to `C`: the
strong arrows have the universal property of the functors from `Θ(j, l)` to `C`.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.StrongArrows.cellRows K`: the walking string of cells, by its rows.
* `ComparisonTheorems.TCPresentation.StrongArrows.exists_strongArrows_universal`: the universal property.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat

namespace ComparisonTheorems.TCPresentation.StrongArrows

/-- The walking string of cells `Θ(K)`, by its rows: at the multi-index `l` the simplicial set of
its cells of the multi-indices `(a, l)`. -/
def cellRows {m : ℕ} (K : Fin (m + 1) → SimplexCategory) :
    (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  (Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor m).op ⋙
    (NUpleSimplicialSpace.cellSet (m + 1)).obj K ⋙ uliftFunctor.{u})).flip

section

variable {m : ℕ} {a j : SimplexCategory} {l l' : Fin m → SimplexCategory}

/-- The cell of `Θ(j, l)` that is given by two operators. -/
def cell (α : a ⟶ j) (β : l' ⟶ l) :
    ((cellRows.{u} ((consFunctor m).obj (j, l))).obj (op l')).obj (op a) :=
  ULift.up (Quot.mk _ ((consFunctor m).map (Prod.mkHom α β)))

/-- Every cell of `Θ(j, l)` is given by two operators. -/
theorem exists_cell_eq {b : SimplexCategoryᵒᵖ} {l' : (Fin m → SimplexCategory)ᵒᵖ}
    (x : ((cellRows.{u} ((consFunctor m).obj (j, l))).obj l').obj b) :
    ∃ (α : b.unop ⟶ j) (β : l'.unop ⟶ l), cell α β = x := by
  obtain ⟨⟨f⟩⟩ := x
  exact ⟨f 0, fun i => f i.succ, congrArg (fun g => ULift.up (Quot.mk _ g))
    (funext (Fin.cases rfl fun _ => rfl))⟩

/-- The operators in the first direction act by composition. -/
theorem cellRows_obj_map_cell {b : SimplexCategory} (φ : b ⟶ a) (α : a ⟶ j) (β : l' ⟶ l) :
    ((cellRows.{u} ((consFunctor m).obj (j, l))).obj (op l')).map φ.op (cell α β) =
      cell (φ ≫ α) β :=
  congrArg (fun g => ULift.up (Quot.mk _ g))
    (funext (Fin.cases rfl fun i => Category.id_comp (β i)))

/-- The operators in the later directions act by composition. -/
theorem cellRows_map_app_cell {l'' : Fin m → SimplexCategory} (ψ : l'' ⟶ l') (α : a ⟶ j)
    (β : l' ⟶ l) :
    ((cellRows.{u} ((consFunctor m).obj (j, l))).map ψ.op).app (op a) (cell α β) =
      cell α (ψ ≫ β) :=
  congrArg (fun g => ULift.up (Quot.mk _ g))
    (funext (Fin.cases (Category.id_comp α) fun _ => rfl))

/-- Over an object in the first direction the other directions are collapsed. -/
theorem cell_const (c : Fin (j.len + 1)) (β β' : l' ⟶ l) :
    cell.{u} (a.const j c) β = cell (a.const j c) β' :=
  congrArg ULift.up (Quot.sound ⟨0, fun i hi => by
    obtain rfl : i = 0 := Fin.le_zero_iff.1 hi
    rfl, c, rfl⟩)

end

variable {𝒱 : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {j : SimplexCategory}
  {l : Fin 1 → SimplexCategory} {T : SSet.{u}}

/-- A family of maps from a simplex to a row whose values at the vertices are degenerate gives a
family of maps from a walking string of cells. -/
theorem exists_cellRows_hom (F : stdSimplex.{u}.obj j ⊗ T ⟶ 𝒱.obj (op l))
    (a : (stdSimplex.{u}.obj j) _⦋0⦌ → (T ⟶ 𝒱.obj (op (zeroIndex 1))))
    (ha : ∀ v, lift (SSet.const v) (𝟙 T) ≫ F = a v ≫ 𝒱.map (toZero l).op) :
    ∃ E : cellRows.{u} ((consFunctor 1).obj (j, l)) ⊗ (Functor.const _).obj T ⟶ 𝒱,
      ∀ (b : SimplexCategory) (l' : Fin 1 → SimplexCategory) (α : b ⟶ j) (β : l' ⟶ l)
        (x : T.obj (op b)), (E.app (op l')).app (op b) (cell α β, x) =
          (𝒱.map β.op).app (op b) (F.app (op b) (stdSimplex.objEquiv.symm α, x)) := by
  -- over an object of the simplex the value is degenerate
  have hv (b : SimplexCategoryᵒᵖ) (c : Fin (j.len + 1)) (x : T.obj b) :
      F.app b (stdSimplex.objEquiv.symm (b.unop.const j c), x) = (𝒱.map (toZero l).op).app b
        ((a (stdSimplex.objEquiv.symm (⦋0⦌.const j c))).app b x) :=
    congrArg (fun φ => φ.app b x) (ha (stdSimplex.objEquiv.symm (⦋0⦌.const j c)))
  let tail {a : SimplexCategory} {l' : Fin 1 → SimplexCategory}
      (f : (consFunctor 1).obj (a, l') ⟶ (consFunctor 1).obj (j, l)) : l' ⟶ l := fun i => f i.succ
  let E₀ {b : SimplexCategoryᵒᵖ} {l' : (Fin 1 → SimplexCategory)ᵒᵖ}
      (f : (consFunctor 1).obj (b.unop, l'.unop) ⟶ (consFunctor 1).obj (j, l)) (x : T.obj b) :
      (𝒱.obj l').obj b :=
    (𝒱.map (tail f).op).app b (F.app b (stdSimplex.objEquiv.symm (f 0), x))
  have hE₀ {b : SimplexCategoryᵒᵖ} {l' : (Fin 1 → SimplexCategory)ᵒᵖ}
      {f g : (consFunctor 1).obj (b.unop, l'.unop) ⟶ (consFunctor 1).obj (j, l)}
      (h : NUpleSimplicialSpace.CellRel f g) (x : T.obj b) : E₀ f x = E₀ g x := by
    obtain ⟨i, hi, c, hc⟩ := h
    match i with
    | 0 =>
      have h₀ (f : (consFunctor 1).obj (b.unop, l'.unop) ⟶ (consFunctor 1).obj (j, l))
          (hf : f 0 = b.unop.const j c) : E₀ f x = (𝒱.map (toZero l'.unop).op).app b
            ((a (stdSimplex.objEquiv.symm (⦋0⦌.const j c))).app b x) := by
        rw [← hom_zeroIndex_ext (tail f ≫ toZero l) (toZero l'.unop), op_comp, Functor.map_comp]
        exact congrArg _ ((congrArg (fun t => F.app b (stdSimplex.objEquiv.symm t, x)) hf).trans
          (hv b c x))
      exact (h₀ f hc).trans (h₀ g ((hi 0 le_rfl).symm.trans hc)).symm
    | 1 =>
      obtain rfl : f = g := funext fun i => hi i (Fin.le_last i)
      rfl
  let E₁ {b : SimplexCategoryᵒᵖ} {l' : (Fin 1 → SimplexCategory)ᵒᵖ}
      (y : ((cellRows.{u} ((consFunctor 1).obj (j, l))).obj l').obj b) (x : T.obj b) :
      (𝒱.obj l').obj b := Quot.lift (fun f => E₀ f x) (fun _ _ h => hE₀ h x) y.down
  refine ⟨⟨fun l' => ⟨fun b => ↾fun z => E₁ z.1 z.2, fun b b' φ => ?_⟩, fun l' l'' ψ => ?_⟩,
    fun b l' α β x => rfl⟩
  · refine ConcreteCategory.hom_ext _ _ fun z => ?_
    obtain ⟨y, x⟩ := z
    obtain ⟨α, β, rfl⟩ := exists_cell_eq y
    let w : (stdSimplex.obj j ⊗ T).obj b := (stdSimplex.objEquiv.symm α, x)
    refine (congrArg (E₁ · (T.map φ x)) (cellRows_obj_map_cell.{u} φ.unop α β)).trans ?_
    exact (congrArg ((𝒱.map β.op).app b') (NatTrans.naturality_apply F φ w)).trans
      (NatTrans.naturality_apply (𝒱.map β.op) φ (F.app b w))
  · refine SSet.hom_ext fun b => ConcreteCategory.hom_ext _ _ fun z => ?_
    obtain ⟨y, x⟩ := z
    obtain ⟨α, β, rfl⟩ := exists_cell_eq y
    let w : (stdSimplex.obj j ⊗ T).obj b := (stdSimplex.objEquiv.symm α, x)
    refine (congrArg (E₁ · x) (cellRows_map_app_cell.{u} ψ.unop α β)).trans ?_
    exact congrArg (fun φ => φ.app b (F.app b w)) (𝒱.map_comp β.op ψ)

/-- The strong arrows of shape `(Δ[j], l)` have the universal property of the functors from the
walking string of cells `Θ(j, l)`. -/
theorem exists_strongArrows_universal (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u})
    (j : SimplexCategory) (l : Fin 1 → SimplexCategory) :
    ∃ ev : cellRows.{u} ((consFunctor 1).obj (j, l)) ⊗
        (Functor.const _).obj (strongArrows π (stdSimplex.obj j) l : SSet.{u}) ⟶ 𝒱,
      (∃ t, ev ≫ π = snd _ _ ≫ (Functor.const _).map t) ∧
      ∀ (T : SSet.{u}) (h : cellRows ((consFunctor 1).obj (j, l)) ⊗ (Functor.const _).obj T ⟶ 𝒱)
        (t : T ⟶ NFin.{u}), h ≫ π = snd _ _ ≫ (Functor.const _).map t →
          ∃! g : T ⟶ (strongArrows π (stdSimplex.obj j) l : SSet.{u}),
            _ ◁ (Functor.const _).map g ≫ ev = h := by
  let d := 𝒱.map (toZero l).op
  let p := π.app (op l)
  let o : zeroIndex 1 ⟶ l := fun _ => SimplexCategory.const _ _ 0
  have hd : Mono d := by
    have h : d ≫ 𝒱.map o.op = 𝟙 _ := by
      rw [← 𝒱.map_comp, ← op_comp, hom_zeroIndex_ext (o ≫ toZero l) (𝟙 _), op_id, 𝒱.map_id]
    have : Mono (d ≫ 𝒱.map o.op) := h ▸ inferInstance
    exact mono_of_mono _ (𝒱.map o.op)
  let v₀ : (stdSimplex.{u}.obj j) _⦋0⦌ := stdSimplex.objEquiv.symm (⦋0⦌.const j 0)
  obtain ⟨ev, hev⟩ := exists_cellRows_hom (strongMaps.family (𝟙 (strongArrows π _ l : SSet.{u})))
    (strongMaps.eval d p) fun v => (strongMaps.const_family (𝟙 _) v).trans (Category.id_comp _)
  have hval {T : SSet.{u}} (g : T ⟶ (strongArrows π (stdSimplex.obj j) l : SSet.{u}))
      {b : SimplexCategory} {l' : Fin 1 → SimplexCategory} (α : b ⟶ j) (β : l' ⟶ l)
      (x : T.obj (op b)) :
      ((_ ◁ (Functor.const _).map g ≫ ev).app (op l')).app (op b) (cell α β, x) =
        (𝒱.map β.op).app (op b) ((strongMaps.family g).app (op b)
          (stdSimplex.objEquiv.symm α, x)) := by
    refine (hev b l' α β (g.app _ x)).trans ?_
    have h := strongMaps.family_precomp g (𝟙 (strongArrows π (stdSimplex.obj j) l : SSet.{u}))
    rw [Category.comp_id] at h
    rw [h]
    rfl
  refine ⟨ev, ⟨strongMaps.proj d p v₀, ?_⟩, fun T h t ht => ?_⟩
  · refine NatTrans.ext (funext fun l' => SSet.hom_ext fun b => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨y, x⟩
    obtain ⟨α, β, rfl⟩ := exists_cell_eq y
    refine (congrArg ((π.app l').app b) (hev b.unop l'.unop α β x)).trans ?_
    refine (congrArg (fun φ : 𝒱.obj (op l) ⟶ NFin => φ.app b ((strongMaps.family (𝟙 _)).app b
      (stdSimplex.objEquiv.symm α, x))) ((π.naturality β.op).trans (Category.comp_id _))).trans ?_
    exact congrArg (fun φ => φ.app b (stdSimplex.objEquiv.symm α, x))
      (strongMaps.family_comp (𝟙 (strongArrows π (stdSimplex.obj j) l : SSet.{u})) v₀)
  · let ι : stdSimplex.{u}.obj j ⟶ (cellRows.{u} ((consFunctor 1).obj (j, l))).obj (op l) :=
      yonedaEquiv.symm (cell (𝟙 j) (𝟙 l))
    have hι {b : SimplexCategory} (α : b ⟶ j) :
        ι.app (op b) (stdSimplex.objEquiv.symm α) = cell α (𝟙 l) :=
      (cellRows_obj_map_cell.{u} α (𝟙 j) (𝟙 l)).trans (congrArg (cell · _) (Category.comp_id α))
    let F : stdSimplex.obj j ⊗ T ⟶ 𝒱.obj (op l) := ι ▷ T ≫ h.app (op l)
    have hF : F ≫ p = snd _ _ ≫ t := by
      refine (Category.assoc _ _ _).trans ((congrArg (fun φ => _ ≫ φ.app (op l)) ht).trans ?_)
      exact CartesianMonoidalCategory.whiskerRight_snd_assoc _ _ _
    -- the map `h` is determined by `F`
    have hh {b : SimplexCategory} {l' : Fin 1 → SimplexCategory} (α : b ⟶ j) (β : l' ⟶ l)
        (x : T.obj (op b)) : (h.app (op l')).app (op b) (cell α β, x) =
          (𝒱.map β.op).app (op b) (F.app (op b) (stdSimplex.objEquiv.symm α, x)) := by
      have e := congrArg (fun φ => φ.app (op b) (cell α (𝟙 l), x)) (h.naturality β.op)
      refine Eq.trans ?_ (e.trans ?_)
      · exact congrArg (fun y => (h.app (op l')).app (op b) (y, x))
          ((cellRows_map_app_cell.{u} β α (𝟙 l)).trans
            (congrArg (cell α) (Category.comp_id β))).symm
      · exact congrArg (fun y => (𝒱.map β.op).app (op b) ((h.app (op l)).app (op b) (y, x)))
          (hι α).symm
    have hF₁ {b : SimplexCategory} (α : b ⟶ j) (x : T.obj (op b)) :
        (h.app (op l)).app (op b) (cell α (𝟙 l), x) =
          F.app (op b) (stdSimplex.objEquiv.symm α, x) :=
      congrArg (fun y => (h.app (op l)).app (op b) (y, x)) (hι α).symm
    -- the values at the vertices are degenerate
    have ha (v : (stdSimplex.{u}.obj j) _⦋0⦌) : lift (SSet.const v) (𝟙 T) ≫ F =
        (lift (SSet.const v) (𝟙 T) ≫ F ≫ 𝒱.map o.op) ≫ d := by
      refine SSet.hom_ext fun b => ConcreteCategory.hom_ext _ _ fun x => ?_
      let c := (stdSimplex.objEquiv v).toOrderHom 0
      refine (hF₁ (b.unop.const j c) x).symm.trans ((congrArg (fun y => (h.app (op l)).app b (y, x))
        (cell_const c (𝟙 l) (toZero l ≫ o))).trans ((hh _ (toZero l ≫ o) x).trans ?_))
      rw [op_comp, Functor.map_comp]
      rfl
    obtain ⟨g, hg, -⟩ := strongMaps.exists_hom v₀ F t hF _ ha
    refine ⟨g, ?_, fun g' hg' => strongMaps.hom_ext ?_⟩
    · refine NatTrans.ext (funext fun l' => SSet.hom_ext fun b => ConcreteCategory.hom_ext _ _ ?_)
      rintro ⟨y, x⟩
      obtain ⟨α, β, rfl⟩ := exists_cell_eq y
      refine (hval g α β x).trans ?_
      rw [hg]
      exact (hh α β x).symm
    · refine SSet.hom_ext fun b => ConcreteCategory.hom_ext _ _ ?_
      rintro ⟨y, x⟩
      obtain ⟨α, rfl⟩ := stdSimplex.objEquiv.symm.surjective y
      have e := (hval g' α (𝟙 l) x).symm
      rw [hg', hF₁, op_id, 𝒱.map_id] at e
      rw [hg]
      exact e

end ComparisonTheorems.TCPresentation.StrongArrows
