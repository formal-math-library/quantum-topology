/-
Lifts of edges to the points over two labels of models.
-/
import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable
import Canon.Lemmas.InfinityCat.KanFibrewise
import Canon.Other.Proofs.Lemmas.HigherCategory.KanExtensionProperty
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal

/-!
# Lifts of edges to the points over two labels of models

In the model of a target every level over no labels is contractible, so every triangle of edges
there has a filling, and three edges over one label with one image over no labels lift to an edge
over two labels with a given end, having them as its two components and its fold.

## Main results

* `FusionFieldTheory.Boundary.retraction`: the three projections of two labels onto one.
* `FusionFieldTheory.Boundary.exists_two_simplex_of_extension`: fillings of triangles.
* `FusionFieldTheory.Boundary.fibration_map_gammaToZero`: restriction to no labels is a fibration.
* `FusionFieldTheory.Boundary.exists_two_simplex_noLabels`: fillings over no labels.
* `FusionFieldTheory.Boundary.exists_pair_edge`: lifts of three edges.
* `FusionFieldTheory.Boundary.exists_pair_paths`: paths over two labels that move the fold alone.
-/

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow.Local

noncomputable section

namespace FusionFieldTheory.Boundary

/-- Three edges with the ends of a triangle are the sides of a triangle in a simplicial set to
which maps extend along monomorphisms. -/
theorem exists_two_simplex_of_extension {K : SSet.{0}}
    (hK : ∀ {A B : SSet.{0}} (i : A ⟶ B) [Mono i] (f : A ⟶ K), ∃ g : B ⟶ K, i ≫ g = f)
    (e₀ e₁ e₂ : K _⦋1⦌) (h₀₁ : K.δ 0 e₀ = K.δ 0 e₁) (h₀₂ : K.δ 1 e₀ = K.δ 0 e₂)
    (h₁₂ : K.δ 1 e₁ = K.δ 1 e₂) :
    ∃ T : K _⦋2⦌, K.δ 0 T = e₀ ∧ K.δ 1 T = e₁ ∧ K.δ 2 T = e₂ := by
  classical
  let σ : Fin 3 → (⦋2⦌ ⟶ ⦋1⦌) :=
    ![SimplexCategory.σ 0, SimplexCategory.σ 0, SimplexCategory.σ 1]
  let e : Fin 3 → K _⦋1⦌ := ![e₀, e₁, e₂]
  let g : ∀ j : Fin 3, (Δ[2] : SSet.{0}) ⟶ K := fun j =>
    SSet.stdSimplex.map (σ j) ≫ SSet.yonedaEquiv.symm (e j)
  have hδ : ∀ j : Fin 3, SSet.stdSimplex.δ j ≫ g j = SSet.yonedaEquiv.symm (e j) := by
    intro j
    have hj : SimplexCategory.δ j ≫ σ j = 𝟙 ⦋1⦌ := by
      fin_cases j <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (by decide)))
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) ((SSet.stdSimplex.map_comp _ _).symm.trans
      ((congrArg SSet.stdSimplex.map hj).trans (SSet.stdSimplex.map_id _)))).trans
        (Category.id_comp _)
  have hend : ∀ (x : K _⦋1⦌) (i : Fin 2),
      (SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
        K.δ i.rev x := by
    intro x i
    refine Eq.trans ?_ (congrArg (fun f => K.map f x) (congrArg Quiver.Hom.op
      (?_ : SimplexCategory.const ⦋0⦌ ⦋1⦌ i = SimplexCategory.δ i.rev)))
    · exact SSet.yonedaEquiv_symm_app_objEquiv_symm x (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
    · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
      fin_cases i <;> fin_cases a <;> rfl
  have hvert : ∀ (j : Fin 3) (l : Fin 3) (hl : l ≠ j),
      (g j).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm l) =
        (![![K.δ 1 e₁, K.δ 1 e₁, K.δ 1 e₂], ![K.δ 1 e₀, K.δ 1 e₁, K.δ 0 e₂],
          ![K.δ 0 e₀, K.δ 0 e₁, K.δ 0 e₁]] : Fin 3 → Fin 3 → K _⦋0⦌) l j := by
    intro j l hl
    obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
    have hv : SSet.stdSimplex.obj₀Equiv.symm (j.succAbove l') =
        (SSet.stdSimplex.δ j).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm l' : (Δ[1] : SSet.{0}) _⦋0⦌) := by
      refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i => ?_)))
      rfl
    rw [hv, ← NatTrans.comp_app_apply, hδ, hend]
    fin_cases j <;> fin_cases l' <;> rfl
  have hagree : ∀ (j k l : Fin 3), l ≠ j → l ≠ k →
      (g j).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm l) =
        (g k).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm l) := by
    intro j k l hj hk
    rw [hvert j l hj, hvert k l hk]
    fin_cases l <;> fin_cases j <;> fin_cases k <;>
      first
        | rfl
        | exact absurd rfl hj
        | exact absurd rfl hk
        | exact h₁₂
        | exact h₁₂.symm
        | exact h₀₂
        | exact h₀₂.symm
        | exact h₀₁
        | exact h₀₁.symm
  have hbd : ∀ {m : SimplexCategoryᵒᵖ} (x : (Δ[2] : SSet.{0}).obj m) (j k : Fin 3),
      j ∉ Set.range (SSet.stdSimplex.asOrderHom x) → k ∉ Set.range (SSet.stdSimplex.asOrderHom x) →
      (g j).app m x = (g k).app m x := by
    intro m x j k hj hk
    rcases eq_or_ne j k with rfl | hjk
    · rfl
    obtain ⟨⟨d⟩⟩ := m
    let l : Fin 3 := SSet.stdSimplex.asOrderHom x 0
    have hl : ∀ i, SSet.stdSimplex.asOrderHom x i = l := fun i => by
      have key : ∀ a b j k : Fin 3, j ≠ k → a ≠ j → a ≠ k → b ≠ j → b ≠ k → a = b := by decide
      exact key _ _ j k hjk (fun h => hj ⟨i, h⟩) (fun h => hk ⟨i, h⟩) (fun h => hj ⟨0, h⟩)
        (fun h => hk ⟨0, h⟩)
    have hx : x = (Δ[2] : SSet.{0}).map (SimplexCategory.const (SimplexCategory.mk d) ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm l) := by
      refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i => ?_)))
      exact hl i
    rw [hx, NatTrans.naturality_apply, NatTrans.naturality_apply,
      hagree j k l (fun h => hj ⟨0, h⟩) (fun h => hk ⟨0, h⟩)]
  have hch : ∀ {m : SimplexCategoryᵒᵖ} (x : (∂Δ[2] : SSet.{0}).obj m),
      ∃ j : Fin 3, j ∉ Set.range (SSet.stdSimplex.asOrderHom x.1) :=
    fun x => not_forall.1 x.2
  let f : (∂Δ[2] : SSet.{0}) ⟶ K :=
    { app := fun m => ↾fun x => (g (hch x).choose).app m x.1
      naturality := fun m m' θ => by
        ext x
        refine Eq.trans ?_ (NatTrans.naturality_apply (g (hch x).choose) θ x.1)
        refine hbd _ _ _ (hch ((∂Δ[2] : SSet.{0}).map θ x)).choose_spec ?_
        rintro ⟨i, hi⟩
        exact (hch x).choose_spec ⟨_, hi⟩ }
  obtain ⟨G, hG⟩ := hK (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι f
  have key : ∀ j : Fin 3, K.δ j (SSet.yonedaEquiv G) = e j := by
    intro j
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    refine (congrArg SSet.yonedaEquiv (?_ : SSet.stdSimplex.δ j ≫ G = _)).trans
      (Equiv.apply_symm_apply SSet.yonedaEquiv (e j))
    rw [← hδ j, ← SSet.boundary.ι_ι j, Category.assoc, Category.assoc, hG]
    ext m y
    refine hbd _ _ _ (hch ((SSet.boundary.ι j).app m y)).choose_spec ?_
    rintro ⟨i, hi⟩
    exact Fin.succAbove_ne j _ hi
  exact ⟨SSet.yonedaEquiv G, key 0, key 1, key 2⟩

variable {N : ℕ} {K : Fin N → SimplexCategory} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}

/-- In the model restriction to no labels is a fibration. -/
theorem fibration_map_gammaToZero (hC : IsTarget C) (m : ℕ) :
    Fibration ((model C).map ((gammaToZero m, 𝟙 _) : Index.mk m K ⟶ Index.mk 0 K)) := by
  let a : Index.mk m K ⟶ Index.mk 0 K := (gammaToZero m, 𝟙 _)
  let s : Index.mk 0 K ⟶ Index.mk m K := (SegalGamma.unitHom (m : SegalGamma), 𝟙 _)
  have hs : s ≫ a = 𝟙 _ :=
    Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun β =>
      Subsingleton.elim (α := Fin 1) _ _))) (Category.id_comp _)
  have : IsSplitMono (corepMap a) := IsSplitMono.mk' ⟨corepMap s, by
    rw [corepMap_comp, hs]
    ext d n z
    exact Category.id_comp z⟩
  have := fibration_precomp_model (corepMap a) hC
  rw [show (model C).map a = (evalModel C _).inv ≫
      Canon.mapSpace.precomp (corepMap a) (model C) ≫ (evalModel C _).hom by
    rw [precomp_evalModel, Iso.inv_hom_id_assoc]]
  infer_instance

/-- **Fillings over no labels.** In the model three edges over no labels with the ends of a
triangle are the sides of one. -/
theorem exists_two_simplex_noLabels (hC : IsTarget C)
    (e₀ e₁ e₂ : ((model C).obj (Index.mk 0 K)) _⦋1⦌)
    (h₀₁ : ((model C).obj (Index.mk 0 K)).δ 0 e₀ = ((model C).obj (Index.mk 0 K)).δ 0 e₁)
    (h₀₂ : ((model C).obj (Index.mk 0 K)).δ 1 e₀ = ((model C).obj (Index.mk 0 K)).δ 0 e₂)
    (h₁₂ : ((model C).obj (Index.mk 0 K)).δ 1 e₁ = ((model C).obj (Index.mk 0 K)).δ 1 e₂) :
    ∃ T, ((model C).obj (Index.mk 0 K)).δ 0 T = e₀ ∧ ((model C).obj (Index.mk 0 K)).δ 1 T = e₁ ∧
      ((model C).obj (Index.mk 0 K)).δ 2 T = e₂ := by
  refine exists_two_simplex_of_extension (fun {A B} i _ f => ?_) e₀ e₁ e₂ h₀₁ h₀₂ h₁₂
  have := isIso_terminalFrom_mapSpace (X := (Sub.empty (corep (Index.mk 0 K))).toDiagram)
    (fun _ _ => ⟨fun x => x.2⟩) (model C)
  have := (isLocal_empty_corep K).rlp_precomp hC i (inferInstanceAs (Mono i))
  let bot : B ⟶ Canon.mapSpace (Sub.empty (corep (Index.mk 0 K))).toDiagram (model C) :=
    Limits.terminal.from B ≫ inv (Limits.terminal.from _)
  have sq : CommSq (f ≫ (evalModel C _).inv) i
      (Canon.mapSpace.precomp (Sub.empty (corep (Index.mk 0 K))).ι (model C)) bot :=
    ⟨(cancel_mono (Limits.terminal.from (Canon.mapSpace
      (Sub.empty (corep (Index.mk 0 K))).toDiagram (model C)))).1 (Limits.terminal.hom_ext _ _)⟩
  exact ⟨sq.lift ≫ (evalModel C _).hom, by
    rw [← Category.assoc, sq.fac_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

/-- The projections of two labels onto the first, the second and the folded first. -/
def retraction : Fin 3 → @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) :=
  ![SegalGamma.ofFun ![1, 0], SegalGamma.ofFun ![0, 2], SegalGamma.ofFun ![1, 1]]

/-- The retractions are idempotent. -/
theorem retraction_comp_self (i : Fin 3) : retraction i ≫ retraction i = retraction i := by
  fin_cases i <;> exact SegalGamma.hom_ext (by decide)

/-- A map fixed by two of the retractions factors through no labels. -/
theorem comp_eq_of_retraction_comp_eq {d : Index N} {z : Index.mk 2 K ⟶ d} {i j : Fin 3}
    (hij : i ≠ j) (hi : ((retraction i, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 2 K) ≫ z = z)
    (hj : ((retraction j, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 2 K) ≫ z = z) :
    ((gammaToZero 2 ≫ SegalGamma.unitHom ((2 : ℕ) : SegalGamma), 𝟙 _) :
      Index.mk 2 K ⟶ Index.mk 2 K) ≫ z = z := by
  have fixed : ∀ (a : Fin 3), ((retraction a, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 2 K) ≫ z = z →
      ∀ β : Fin 3, z.1.hom.toFun ((retraction a).hom.toFun β : Fin 3) = z.1.hom.toFun β :=
    fun a h β => congrArg (fun t : Index.mk 2 K ⟶ d => t.1.hom.toFun β) h
  refine Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun β => ?_)))
    (Category.id_comp z.2)
  have h1 := fixed i hi (1 : Fin 3)
  have h2 := fixed i hi (2 : Fin 3)
  have h3 := fixed j hj (1 : Fin 3)
  have h4 := fixed j hj (2 : Fin 3)
  have hr : z.1.hom.toFun (1 : Fin 3) = z.1.hom.toFun (0 : Fin 3) ∧
      z.1.hom.toFun (2 : Fin 3) = z.1.hom.toFun (0 : Fin 3) := by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, ⟨h3.symm, h2.symm⟩, ⟨h4.trans h2.symm, h2.symm⟩,
      ⟨h1.symm, h4.symm⟩, absurd rfl hij, ⟨h1.symm, h4.symm.trans h1.symm⟩,
      ⟨h2.trans h4.symm, h4.symm⟩, ⟨h3.symm, h2.symm.trans h3.symm⟩, absurd rfl hij]
  change z.1.hom.toFun (0 : Fin 3) = z.1.hom.toFun β
  obtain ⟨hr₁, hr₂⟩ := hr
  match (show Fin 3 from β) with
  | 0 => rfl
  | 1 => exact hr₁.symm
  | 2 => exact hr₂.symm

/-- **Lifts of three edges.** Three edges over one label with one image over no labels, each
ending at an image of a point over two labels, are the two components and the fold of an edge
over two labels with that end. -/
theorem exists_pair_edge (hC : IsTarget C) (i₀ : Fin 2) (w : ((model C).obj (Index.mk 2 K)) _⦋0⦌)
    (γ : Fin 3 → ((model C).obj (Index.mk 1 K)) _⦋1⦌)
    (p : Fin 3 → @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
    (s' : Fin 3 → @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ)) (hs : ∀ i, p i ≫ s' i = retraction i)
    (hp : ∀ i, s' i ≫ p i = 𝟙 _)
    (hbase : ∀ i, ((model C).map ((gammaToZero 1, 𝟙 _) : Index.mk 1 K ⟶ Index.mk 0 K)).app _ (γ i) =
      ((model C).map ((gammaToZero 1, 𝟙 _) : Index.mk 1 K ⟶ Index.mk 0 K)).app _ (γ 0))
    (hw : ∀ i, ((model C).obj (Index.mk 1 K)).δ i₀ (γ i) =
      ((model C).map ((p i, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 1 K)).app _ w) :
    ∃ Γ : ((model C).obj (Index.mk 2 K)) _⦋1⦌, ((model C).obj (Index.mk 2 K)).δ i₀ Γ = w ∧
      ∀ i, ((model C).map ((p i, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 1 K)).app _ Γ = γ i := by
  classical
  let e : Fin 3 → (Index.mk 2 K ⟶ Index.mk 2 K) := fun i => (retraction i, 𝟙 _)
  have hmap : ∀ {a b c : Index N} (f : a ⟶ b) (g : b ⟶ c) {l : SimplexCategoryᵒᵖ}
      (x : ((model C).obj a).obj l),
      ((model C).map (f ≫ g)).app l x = ((model C).map g).app l (((model C).map f).app l x) :=
    fun {a b c} f g {l} x => by
      rw [Functor.map_comp]
      rfl
  have hmap' : ∀ {a b c : Index N} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}, f ≫ g = h →
      ∀ {l : SimplexCategoryᵒᵖ} (x : ((model C).obj a).obj l),
        ((model C).map g).app l (((model C).map f).app l x) = ((model C).map h).app l x :=
    fun {a b c f g h} e l x => by rw [← e, hmap]
  let σ : Fin 3 → (Index.mk 1 K ⟶ Index.mk 2 K) := fun i => (s' i, 𝟙 _)
  let y : Fin 3 → ((model C).obj (Index.mk 2 K)) _⦋1⦌ := fun i =>
    ((model C).map (σ i)).app _ (γ i)
  let o : Index.mk 2 K ⟶ Index.mk 2 K :=
    (gammaToZero 2 ≫ SegalGamma.unitHom ((2 : ℕ) : SegalGamma), 𝟙 _)
  have ho : ∀ i, σ i ≫ o = ((gammaToZero 1, 𝟙 _) : Index.mk 1 K ⟶ Index.mk 0 K) ≫
      ((SegalGamma.unitHom ((2 : ℕ) : SegalGamma), 𝟙 _) : Index.mk 0 K ⟶ Index.mk 2 K) := fun i =>
    Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun _ => rfl)))
      (by simp [σ, o])
  have hagree : ∀ {d : Index N} (z : Index.mk 2 K ⟶ d) i j, e i ≫ z = z → e j ≫ z = z →
      ((model C).map z).app _ (y i) = ((model C).map z).app _ (y j) := by
    intro d z i j hi hj
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · have h := comp_eq_of_retraction_comp_eq hij hi hj
      rw [← h, hmap o z, hmap o z]
      refine congrArg _ ?_
      rw [hmap' (ho i), hmap' (ho j), hmap, hmap, hbase i, hbase j]
  let U : Sub (corep (Index.mk 2 K)) :=
    Sub.ofMem (fun {d _} z => ∃ i, e i ≫ (z : Index.mk 2 K ⟶ d) = z) (fun _ _ h => h)
      fun a _ z ⟨i, hi⟩ => ⟨i, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) hi)⟩
  let val : ∀ (d : Index N) (z : Index.mk 2 K ⟶ d), (∃ i, e i ≫ z = z) →
      ((model C).obj d) _⦋1⦌ := fun _ z h => ((model C).map z).app _ (y h.choose)
  let φ : (Canon.mapSpace U.toDiagram (model C)) _⦋1⦌ :=
    { app := fun d =>
        { app := fun n => ↾fun x => ((model C).obj d).map
            (SSet.stdSimplex.objEquiv x.2).op (val d x.1.1 x.1.2)
          naturality := fun n n' θ => by
            ext ⟨z, t⟩
            exact ((model C).obj d).map_comp_apply (SSet.stdSimplex.objEquiv t).op θ _ }
      naturality := fun d d' a => by
        refine SSet.hom_ext fun n => ?_
        ext ⟨z, t⟩
        refine Eq.trans ?_ (NatTrans.naturality_apply ((model C).map a)
          (SSet.stdSimplex.objEquiv t).op (val d z.1 z.2)).symm
        refine congrArg (((model C).obj d').map _) ?_
        refine Eq.trans ?_ (hmap z.1 a (y z.2.choose))
        exact hagree (z.1 ≫ a) _ _ ((U.mem_app a z.2).choose_spec)
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) z.2.choose_spec)) }
  let π := Canon.mapSpace.precomp U.ι (model C)
  have : Fibration π := fibration_precomp_model _ hC
  let g₀ := (evalModel C (Index.mk 2 K)).inv.app _ w
  have hφ : (Canon.mapSpace U.toDiagram (model C)).δ i₀ φ = π.app _ g₀ := by
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun n => ?_)
    ext ⟨z, t⟩
    let i := z.2.choose
    change ((model C).obj d).map _ (((model C).map z.1).app _ (y i)) =
      ((model C).map z.1).app n (((model C).obj (Index.mk 2 K)).map _ w)
    rw [← NatTrans.naturality_apply]
    conv_rhs => rw [← z.2.choose_spec, hmap (e i) z.1]
    refine congrArg _ ?_
    rw [NatTrans.naturality_apply]
    refine Eq.trans (((model C).obj _).map_comp_apply (SimplexCategory.δ i₀).op
      (SSet.stdSimplex.objEquiv t).op (y i)) (congrArg _ ?_)
    refine (NatTrans.naturality_apply ((model C).map (σ i))
      (SimplexCategory.δ i₀).op (γ i)).symm.trans ?_
    refine (congrArg _ (hw i)).trans (hmap' ?_ w)
    exact Prod.ext (hs i) (Category.id_comp _)
  obtain ⟨G, hG₀, hG⟩ := Canon.exists_lift_edge π g₀ i₀ φ hφ
  refine ⟨(evalModel C _).hom.app _ G, ?_, fun i => ?_⟩
  · exact (SSet.δ_naturality_apply (evalModel C _).hom i₀ G).symm.trans
      ((congrArg ((evalModel C _).hom.app (op ⦋0⦌)) hG₀).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (evalModel C _).inv_hom_id _) w))
  · have hei : e i ≫ e i = e i := Prod.ext (retraction_comp_self i) (Category.id_comp _)
    have key : ((model C).map (e i)).app _ ((evalModel C _).hom.app _ G) = y i := by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (precomp_evalModel (C := C) (e i)) _)
        G).symm.trans ?_
      change (G.app _).app _ (e i ≫ 𝟙 _, Canon.mapSpace.idSimplex (op ⦋1⦌)) = y i
      rw [Category.comp_id]
      refine Eq.trans (congrArg (fun q => (q.app _).app _
        ((⟨e i, ⟨i, hei⟩⟩ : (U.toDiagram.obj _).obj (op ⦋1⦌)),
          Canon.mapSpace.idSimplex (op ⦋1⦌))) hG :) ?_
      refine Eq.trans (congrArg (fun q => ((model C).obj _).map q (val _ (e i) ⟨i, hei⟩))
        (congrArg Quiver.Hom.op (SSet.stdSimplex.objEquiv.apply_symm_apply (𝟙 _)))) ?_
      refine (((model C).obj _).map_id_apply _ _).trans ?_
      refine (hagree (e i) _ i (Exists.choose_spec (⟨i, hei⟩ : ∃ j, e j ≫ e i = e i)) hei).trans ?_
      exact hmap' (Prod.ext ((congrArg (s' i ≫ ·) (hs i).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s' i) (hp i)).trans
          (Category.id_comp _)))) (Category.id_comp _)) (γ i)
    rw [← hmap' (show e i ≫ ((p i, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 1 K) = (p i, 𝟙 _) from
      Prod.ext ((congrArg (· ≫ p i) (hs i).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (p i ≫ ·) (hp i)).trans (Category.comp_id _)))) (Category.id_comp _)), key]
    refine (hmap' (h := 𝟙 _) (Prod.ext (hp i) (Category.id_comp _)) (γ i)).trans ?_
    rw [CategoryTheory.Functor.map_id]
    rfl

/-- The two components and the fold. -/
def pairLabels : Fin 3 → @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) :=
  ![SegalGamma.segalMorphism 2 0, SegalGamma.segalMorphism 2 1, gammaFold]

/-- **Paths that move the fold alone.** Two paths with one start, the first to the fold of a
point over two labels and the second to a point over one point over no labels with it, are the
folds of two paths with one start, the first to that point, whose components bound triangles
with the constant paths at its components. -/
theorem exists_pair_paths (hC : IsTarget C) (q : ((model C).obj (Index.mk 2 K)) _⦋0⦌)
    (P Q : ((model C).obj (Index.mk 1 K)) _⦋1⦌)
    (hP : ((model C).obj (Index.mk 1 K)).δ 0 P =
      ((model C).map ((pairLabels 2, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 1 K)).app _ q)
    (hPQ : ((model C).obj (Index.mk 1 K)).δ 1 Q = ((model C).obj (Index.mk 1 K)).δ 1 P)
    (hQ : ((model C).map ((gammaToZero 1, 𝟙 _) : Index.mk 1 K ⟶ Index.mk 0 K)).app _
        (((model C).obj (Index.mk 1 K)).δ 0 Q) =
      ((model C).map ((gammaToZero 2, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 0 K)).app _ q) :
    ∃ Γp Γq : ((model C).obj (Index.mk 2 K)) _⦋1⦌,
      ((model C).obj (Index.mk 2 K)).δ 0 Γp = q ∧
      ((model C).obj (Index.mk 2 K)).δ 1 Γq = ((model C).obj (Index.mk 2 K)).δ 1 Γp ∧
      ((model C).map ((pairLabels 2, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 1 K)).app _ Γp = P ∧
      ((model C).map ((pairLabels 2, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 1 K)).app _ Γq = Q ∧
      ∀ j : Fin 3, j ≠ 2 → ∃ R : ((model C).obj (Index.mk 1 K)) _⦋2⦌,
        ((model C).obj (Index.mk 1 K)).δ 2 R =
          ((model C).map ((pairLabels j, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 1 K)).app _ Γp ∧
        ((model C).obj (Index.mk 1 K)).δ 1 R =
          ((model C).map ((pairLabels j, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 1 K)).app _ Γq ∧
        ((model C).obj (Index.mk 1 K)).δ 0 R = ((model C).obj (Index.mk 1 K)).σ 0
          (((model C).map ((pairLabels j, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 1 K)).app _ q) := by
  let Z₀ : SSet.{0} := (model C).obj (Index.mk 0 K)
  let Z₁ : SSet.{0} := (model C).obj (Index.mk 1 K)
  let Z₂ : SSet.{0} := (model C).obj (Index.mk 2 K)
  let π : Fin 3 → (Z₂ ⟶ Z₁) := fun i =>
    (model C).map ((pairLabels i, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 1 K)
  let β : Z₁ ⟶ Z₀ := (model C).map ((gammaToZero 1, 𝟙 _) : Index.mk 1 K ⟶ Index.mk 0 K)
  let o : Z₀ _⦋0⦌ :=
    ((model C).map ((gammaToZero 2, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 0 K)).app _ q
  have ho : ∀ i, β.app _ ((π i).app _ q) = o := fun i => by
    have h : π i ≫ β = (model C).map
        ((gammaToZero 2, 𝟙 _) : Index.mk 2 K ⟶ Index.mk 0 K) := by
      rw [← Functor.map_comp]
      exact congrArg (model C).map (Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext
        (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))) (Category.id_comp _))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) q
  have hnat : ∀ (i : Fin 2) (e : Z₁ _⦋1⦌), Z₀.δ i (β.app _ e) = β.app _ (Z₁.δ i e) :=
    fun i e => (SSet.δ_naturality_apply β i e).symm
  have bP : Z₀.δ 0 (β.app _ P) = o :=
    (hnat 0 P).trans ((congrArg (β.app (op ⦋0⦌)) hP).trans (ho 2))
  obtain ⟨τ, hτ₀, hτ₁, hτ₂⟩ := exists_two_simplex_noLabels hC (Z₀.σ 0 o) (β.app _ Q) (β.app _ P)
    ((SSet.δ_comp_σ_self_apply (S := Z₀) 0 o).trans ((hnat 0 Q).trans hQ).symm)
    ((SSet.δ_comp_σ_succ_apply (S := Z₀) 0 o).trans bP.symm)
    ((hnat 1 Q).trans ((congrArg (β.app (op ⦋0⦌)) hPQ).trans (hnat 1 P).symm))
  have := fibration_map_gammaToZero (K := K) hC 1
  have lifts : ∀ j : Fin 3, ∃ R : Z₁ _⦋2⦌, Z₁.δ 0 R = Z₁.σ 0 ((π j).app _ q) ∧
      β.app _ R = τ := by
    intro j
    obtain ⟨L, hL, hLβ⟩ := Canon.exists_lift_edge β ((π j).app _ q) 0 (β.app _ P)
      (bP.trans (ho j).symm)
    obtain ⟨R, -, hR₀, hRτ⟩ := InfinityCat.exists_two_simplex_of_fibration_inner β L
      (Z₁.σ 0 ((π j).app _ q))
      (hL.trans (SSet.δ_comp_σ_succ_apply (S := Z₁) 0 _).symm) τ (hτ₂.trans hLβ.symm)
      (hτ₀.trans ((congrArg (Z₀.σ 0) (ho j).symm).trans
        (SSet.σ_naturality_apply β 0 ((π j).app _ q)).symm))
    exact ⟨R, hR₀, hRτ⟩
  choose R hR₀ hRτ using lifts
  have hface : ∀ j, Z₁.δ 0 (Z₁.δ 2 (R j)) = (π j).app _ q ∧
      Z₁.δ 1 (Z₁.δ 1 (R j)) = Z₁.δ 1 (Z₁.δ 2 (R j)) ∧
      β.app _ (Z₁.δ 2 (R j)) = β.app _ P ∧ β.app _ (Z₁.δ 1 (R j)) = β.app _ Q := fun j =>
    ⟨(SSet.δ_comp_δ_apply (S := Z₁) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) (R j)).trans
        ((congrArg (Z₁.δ 1) (hR₀ j)).trans (SSet.δ_comp_σ_succ_apply (S := Z₁) 0 _)),
      (SSet.δ_comp_δ_self_apply (S := Z₁) (i := (1 : Fin 2)) (R j)),
      (SSet.δ_naturality_apply β 2 (R j)).trans ((congrArg (Z₀.δ 2) (hRτ j)).trans hτ₂),
      (SSet.δ_naturality_apply β 1 (R j)).trans ((congrArg (Z₀.δ 1) (hRτ j)).trans hτ₁)⟩
  let γP : Fin 3 → Z₁ _⦋1⦌ := ![Z₁.δ 2 (R 0), Z₁.δ 2 (R 1), P]
  let γQ : Fin 3 → Z₁ _⦋1⦌ := ![Z₁.δ 1 (R 0), Z₁.δ 1 (R 1), Q]
  have hγ : ∀ i, Z₁.δ 0 (γP i) = (π i).app _ q ∧ Z₁.δ 1 (γQ i) = Z₁.δ 1 (γP i) ∧
      β.app _ (γP i) = β.app _ P ∧ β.app _ (γQ i) = β.app _ Q := by
    intro i
    fin_cases i
    exacts [hface 0, hface 1, ⟨hP, hPQ, rfl, rfl⟩]
  let put : Fin 3 → @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) :=
    ![SegalGamma.ofFun ![1], SegalGamma.ofFun ![2], SegalGamma.ofFun ![1]]
  have hret : ∀ i, pairLabels i ≫ put i = retraction i := fun i => by
    fin_cases i <;> exact SegalGamma.hom_ext (by decide)
  have hput : ∀ i, put i ≫ pairLabels i = 𝟙 _ := fun i => by
    fin_cases i <;> exact SegalGamma.hom_ext (by decide)
  obtain ⟨Γp, hΓp₀, hΓp⟩ := exists_pair_edge hC 0 q γP pairLabels put hret hput
    (fun i => (hγ i).2.2.1.trans (hγ 0).2.2.1.symm) fun i => (hγ i).1
  obtain ⟨Γq, hΓq₁, hΓq⟩ := exists_pair_edge hC 1 (Z₂.δ 1 Γp) γQ pairLabels put hret hput
    (fun i => (hγ i).2.2.2.trans (hγ 0).2.2.2.symm) fun i => (hγ i).2.1.trans
      ((SSet.δ_naturality_apply (π i) 1 Γp).trans (congrArg (Z₁.δ 1) (hΓp i))).symm
  refine ⟨Γp, Γq, hΓp₀, hΓq₁, hΓp 2, hΓq 2, fun j hj => ⟨R j, ?_, ?_, hR₀ j⟩⟩
  · refine Eq.trans ?_ (hΓp j).symm
    fin_cases j
    exacts [rfl, rfl, absurd rfl hj]
  · refine Eq.trans ?_ (hΓq j).symm
    fin_cases j
    exacts [rfl, rfl, absurd rfl hj]

end FusionFieldTheory.Boundary
