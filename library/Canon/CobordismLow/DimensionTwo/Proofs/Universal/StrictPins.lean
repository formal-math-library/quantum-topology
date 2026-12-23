import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ConfigurationPoint
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSet.BoundaryColimits

/-!
# Strict pins of columns

In an injectively fibrant complete diagram the spaces of objects at all levels of the second
direction are related by trivial fibrations, so a pin of part of a column extends strictly to a pin
of the column.

## Main results

* `CobordismLow.DimensionTwo.DualPart.rlp_map_column`
* `CobordismLow.DimensionTwo.DualPart.exists_pinned_column`
* `CobordismLow.DimensionTwo.DualPart.exists_pinned_grid`, `pinned_grid_ext`: a grid with pins of
  its columns.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

/-- A path lifts with given ends along a trivial fibration. -/
theorem exists_path_of_rlp {E P : SSet.{0}} {p : E ⟶ P}
    (hp : (MorphismProperty.monomorphisms SSet.{0}).rlp p) (e₀ e₁ : (Δ[0] : SSet.{0}) ⟶ E)
    (τ : (Δ[1] : SSet.{0}) ⟶ P) (h₀ : SSet.stdSimplex.δ (1 : Fin 2) ≫ τ = e₀ ≫ p)
    (h₁ : SSet.stdSimplex.δ (0 : Fin 2) ≫ τ = e₁ ≫ p) :
    ∃ γ : (Δ[1] : SSet.{0}) ⟶ E, SSet.stdSimplex.δ (1 : Fin 2) ≫ γ = e₀ ∧
      SSet.stdSimplex.δ (0 : Fin 2) ≫ γ = e₁ ∧ γ ≫ p = τ := by
  obtain ⟨φ, hφ⟩ := Canon.BoundaryColimit.exists_desc_one ![e₁, e₀]
  have := hp (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{0})).ι (inferInstanceAs (Mono _))
  have sq : CommSq φ (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{0})).ι p τ :=
    ⟨SSet.boundary.hom_ext fun j => by
      rw [← Category.assoc, hφ, ← Category.assoc, SSet.boundary.ι_ι]
      fin_cases j
      exacts [h₁.symm, h₀.symm]⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← SSet.boundary.ι_ι, Category.assoc, sq.fac_left, hφ]
    rfl
  · rw [← SSet.boundary.ι_ι, Category.assoc, sq.fac_left, hφ]
    rfl

variable {Z : Local.Diagram 2}

/-- Restriction of the spaces of objects along an injection is a trivial fibration, over
every label `m`. -/
theorem rlp_map_column (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) {m c b : ℕ} (θ : ⦋c⦌ ⟶ ⦋b⦌)
    (hθ : Function.Injective θ.toOrderHom) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((NUpleSimplicialSpace.cells 1 ((Functor.curry.obj Z).obj m) _⦋0⦌).map θ.op) := by
  let C := Functor.curry.obj Z
  let Y := NUpleSimplicialSpace.cells 1 (C.obj m)
  have hw : ∀ b' : ℕ, IsWeakEquivalence ((Y _⦋0⦌).map
      (SimplexCategory.const ⦋b'⦌ ⦋0⦌ 0).op) := fun b' => by
    let F := freezeFunctor (0 : Fin 2) (zeroIndex 2)
    have e₁ : cellIndex 0 b' = F.obj (cellIndex 0 b') := funext fun j => by fin_cases j <;> rfl
    have e₀ : F.obj (zeroIndex 2) = cellIndex 0 0 := funext fun j => by fin_cases j <;> rfl
    have h := ((hZ.2 m).1.2 (0 : Fin 2) (zeroIndex 2)).isWeakEquivalence_map rfl
      (toZero (cellIndex 0 b'))
    have hf : (cellIndexFunctor 1 2).map ((𝟙 ⦋0⦌, SimplexCategory.const ⦋b'⦌ ⦋0⦌ 0) :
        ((⦋0⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)) =
        eqToHom e₁ ≫ F.map (toZero (cellIndex 0 b')) ≫ eqToHom e₀ :=
      funext fun j => by fin_cases j <;> exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
    have h' : IsWeakEquivalence ((C.obj m).map ((cellIndexFunctor 1 2).map
        ((𝟙 ⦋0⦌, SimplexCategory.const ⦋b'⦌ ⦋0⦌ 0) :
          ((⦋0⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))).op) := by
      rw [hf, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
      exact ((isWeakEquivalence_of_isIso _).comp h).comp (isWeakEquivalence_of_isIso _)
    exact h'
  have hwθ : IsWeakEquivalence ((Y _⦋0⦌).map θ.op) := by
    refine IsWeakEquivalence.of_comp_left (hw b) ?_
    rw [← Functor.map_comp, ← op_comp]
    exact hw c
  let x : cellIndex 0 c ⟶ cellIndex 0 b := (cellIndexFunctor 1 2).map
    ((𝟙 ⦋0⦌, θ) : ((⦋0⦌, ⦋c⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋b⦌))
  let f : Local.Index.mk m (cellIndex 0 b) ⟶ Local.Index.mk m (cellIndex 0 c) :=
    Local.vertexIndex m x
  have hx : ∀ i, Mono (x i) := fun i => SimplexCategory.mono_iff_injective.2 (by
    fin_cases i
    · exact Function.injective_id
    · exact hθ)
  have : Epi f := ⟨fun {d} g g' e => Prod.ext ((Category.id_comp _).symm.trans
      ((congrArg Prod.fst e).trans (Category.id_comp _)))
    (Quiver.Hom.unop_inj (funext fun i => (hx i).right_cancellation _ _
      (congrFun (congrArg Quiver.Hom.unop (congrArg Prod.snd e)) i)))⟩
  have : Mono (Local.corepMap f) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (NatTrans.mono_iff_mono_app _).2 fun l => (mono_iff_injective _).2 fun g g' e =>
      (cancel_epi f).1 e
  have hfib : Fibration (Z.map f) := (fibration_iff _).2
    (((fibrations SSet).arrow_mk_iso_iff (Arrow.isoMk (mapSpace.evalCorep _ Z)
      (mapSpace.evalCorep _ Z) (mapSpace.precomp_corepMap f Z).symm)).1
      ((fibration_iff _).1 (Canon.mapSpace.fibration_precomp (Local.corepMap f) hF)))
  have : Fibration ((Y _⦋0⦌).map θ.op) := hfib
  have : SSet.KanComplex ((Y _⦋0⦌) _⦋b⦌) :=
    hF.kanComplex_obj (Local.Index.mk m (cellIndex 0 b))
  have : SSet.KanComplex ((Y _⦋0⦌) _⦋c⦌) :=
    hF.kanComplex_obj (Local.Index.mk m (cellIndex 0 c))
  exact ((Bridge.isWeakEquivalence_iff _).2 hwθ).rlp_of_fibration

/-- A pin of part of a column extends to a pin of the column. -/
theorem exists_pinned_column {Y : SimplicialObject (SimplicialObject SSet.{0})} {c b : ℕ}
    (θ : ⦋c⦌ ⟶ ⦋b⦌) (hθ : (MorphismProperty.monomorphisms SSet.{0}).rlp ((Y _⦋0⦌).map θ.op))
    (v : ((Y _⦋0⦌) _⦋b⦌) _⦋0⦌) (x : ((pinned Y _⦋0⦌) _⦋c⦌) _⦋0⦌)
    (hx : (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋c⦌)).app (op ⦋0⦌) x =
      ((Y _⦋0⦌).map θ.op).app (op ⦋0⦌) v) :
    ∃ y : ((pinned Y _⦋0⦌) _⦋b⦌) _⦋0⦌,
      (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) y = v ∧
        ((pinned Y _⦋0⦌).map θ.op).app (op ⦋0⦌) y = x := by
  let X : (Δ[0] : SSet.{0}) ⟶ ((pinned Y _⦋0⦌) _⦋c⦌) := SSet.const x
  let πb := vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌) _⦋b⦌) (0 : Fin 1)
  let πc := vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌) _⦋c⦌) (0 : Fin 1)
  let sb : ((Y _⦋0⦌) _⦋b⦌) ⟶ (vertexPower.obj (op ⦋0⦌)).obj ((Y _⦋0⦌) _⦋b⦌) :=
    vertexPower.lift _ fun _ => 𝟙 _
  have hπ : ∀ {T : SSet.{0}} {φ ψ : T ⟶ (vertexPower.obj (op ⦋0⦌)).obj ((Y _⦋0⦌) _⦋c⦌)},
      φ ≫ πc = ψ ≫ πc → φ = ψ := fun e => vertexPower.hom_ext fun w => by
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact e
  have hleg : ∀ n, ((vertexLeg Y).app (op ⦋0⦌)).app n ≫
      vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌).obj n) (0 : Fin 1) = 𝟙 _ := fun n => by
    change (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app n = 𝟙 _
    rw [SimplexCategory.const_eq_id, op_id, Y.map_id]
    rfl
  obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq (X ≫ pinsApp (op ⦋0⦌) (op ⦋c⦌))
  let m : (Δ[0] : SSet.{0}) ⟶
      (vertexPower.obj (op ⦋0⦌)).obj ((discreteSpace (levelPoint Y 0)).obj (op ⦋b⦌)) :=
    X ≫ marksApp (op ⦋0⦌) (op ⦋c⦌)
  have hmark : ((markLeg Y).app (op ⦋0⦌)).app (op ⦋b⦌) ≫ πb ≫ (Y _⦋0⦌).map θ.op =
      ((markLeg Y).app (op ⦋0⦌)).app (op ⦋c⦌) ≫ πc := by
    have := congrArg (fun k => (vertexPower.obj (op ⦋0⦌)).map k ≫ πc)
      ((pointsMap (Y _⦋0⦌)).naturality θ.op)
    simp only [Functor.map_comp, Category.assoc] at this
    exact this.symm
  have h₀ : SSet.stdSimplex.δ (1 : Fin 2) ≫ γ ≫ πc = SSet.const v ≫ (Y _⦋0⦌).map θ.op := by
    rw [SSet.stdSimplex.δ_one_eq_const, ← Category.assoc, ← pathSpace.ofHom_ev, hγ,
      Category.assoc, Category.assoc, pinsApp_ev_zero_assoc, hleg, Category.comp_id,
      SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const hx
  have h₁ : SSet.stdSimplex.δ (0 : Fin 2) ≫ γ ≫ πc =
      (m ≫ ((markLeg Y).app (op ⦋0⦌)).app (op ⦋b⦌) ≫ πb) ≫ (Y _⦋0⦌).map θ.op := by
    rw [SSet.stdSimplex.δ_zero_eq_const, ← Category.assoc, ← pathSpace.ofHom_ev, hγ,
      Category.assoc, Category.assoc, pinsApp_ev_one_assoc]
    simp only [m, Category.assoc, hmark]
  obtain ⟨δ, hδ₀, hδ₁, hδ⟩ := exists_path_of_rlp hθ _ _ _ h₀ h₁
  have hs : ∀ {T : SSet.{0}} (φ : T ⟶ (vertexPower.obj (op ⦋0⦌)).obj ((Y _⦋0⦌) _⦋b⦌)),
      (φ ≫ πb) ≫ sb = φ := fun φ => vertexPower.hom_ext fun w => by
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact rfl
  have e₀ : SSet.const v ≫ ((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋b⦌) =
      pathSpace.ofHom (δ ≫ sb) ≫ pathSpace.ev _ 0 := by
    rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_one_eq_const, reassoc_of% hδ₀,
      ← hs (SSet.const v ≫ _), Category.assoc (SSet.const v), hleg, Category.comp_id]
  have e₁ : m ≫ ((markLeg Y).app (op ⦋0⦌)).app (op ⦋b⦌) =
      pathSpace.ofHom (δ ≫ sb) ≫ pathSpace.ev _ 1 := by
    rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_zero_eq_const, ← Category.assoc _ δ, hδ₁,
      ← Category.assoc m, hs]
  let φ : (Δ[0] : SSet.{0}) ⟶ ((pinned Y _⦋0⦌) _⦋b⦌) :=
    hoPullback.mk (SSet.const v) m (pathSpace.ofHom (δ ≫ sb)) e₀ e₁
  obtain ⟨y, hy⟩ : ∃ y, φ = SSet.const y := ⟨_, eq_const_yonedaEquiv _⟩
  refine ⟨y, eq_of_const_eq ?_, eq_of_const_eq ?_⟩
  · rw [← SSet.const_comp, ← hy]
    exact hoPullback.mk_fst _ _ _ _ _
  · rw [← SSet.const_comp, ← hy]
    refine pinned_hom_ext_components ?_ ?_ ?_
    · rw [Category.assoc, ((pinnedι Y).app (op ⦋0⦌)).naturality θ.op, ← Category.assoc]
      refine (congrArg (· ≫ _) (hoPullback.mk_fst _ _ _ _ _)).trans ?_
      rw [SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const hx.symm
    · rw [Category.assoc]
      refine (congrArg (φ ≫ ·) (hoPullback.map_snd _ _ _
        (((vertexLeg Y).app (op ⦋0⦌)).naturality θ.op).symm
        (((markLeg Y).app (op ⦋0⦌)).naturality θ.op).symm)).trans ?_
      exact (hoPullback.mk_snd_assoc _ _ _ _ _ _).trans rfl
    · rw [Category.assoc]
      refine (congrArg (φ ≫ ·) (hoPullback.map_path _ _ _
        (((vertexLeg Y).app (op ⦋0⦌)).naturality θ.op).symm
        (((markLeg Y).app (op ⦋0⦌)).naturality θ.op).symm)).trans
        ((hoPullback.mk_path_assoc _ _ _ _ _ _).trans (Eq.trans ?_ hγ))
      rw [pathSpace.ofHom, pathSpace.ofHom, ← MonoidalClosed.curry_natural_right, Category.assoc,
        Category.assoc]
      refine congrArg MonoidalClosed.curry (congrArg (_ ≫ ·) (hπ ?_))
      rw [Category.assoc, Category.assoc, ← hδ]
      exact congrArg (δ ≫ ·) rfl

section Grid

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {a b : ℕ}

/-- Pins of the columns of a grid give a pinned grid. -/
theorem exists_pinned_grid (u : ((Y _⦋a⦌) _⦋b⦌) _⦋0⦌)
    (g : Fin (a + 1) → ((pinned Y _⦋0⦌) _⦋b⦌) _⦋0⦌)
    (h : ∀ v, (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) (g v) =
      (vertexApp Y (op ⦋a⦌) (op ⦋b⦌) v).app (op ⦋0⦌) u) :
    ∃ k : ((pinned Y _⦋a⦌) _⦋b⦌) _⦋0⦌,
      (((pinnedι Y).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) k = u ∧
        ∀ v, (vertexApp (pinned Y) (op ⦋a⦌) (op ⦋b⦌) v).app (op ⦋0⦌) k = g v := by
  obtain ⟨φ, hφ, hv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋a⦌) (b := op ⦋b⦌) (SSet.const u)
    (fun v => (SSet.const (g v) : Δ[0] ⟶ _)) fun v => by
      rw [SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const (h v)
  obtain ⟨k, rfl⟩ : ∃ k, φ = SSet.const k := ⟨_, eq_const_yonedaEquiv _⟩
  simp only [SSet.const_comp] at hφ hv
  exact ⟨k, eq_of_const_eq hφ, fun v => eq_of_const_eq (hv v)⟩

/-- A pinned grid is determined by its image and the pins of its columns. -/
theorem pinned_grid_ext {k k' : ((pinned Y _⦋a⦌) _⦋b⦌) _⦋0⦌}
    (h : (((pinnedι Y).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) k =
      (((pinnedι Y).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) k')
    (hv : ∀ v, (vertexApp (pinned Y) (op ⦋a⦌) (op ⦋b⦌) v).app (op ⦋0⦌) k =
      (vertexApp (pinned Y) (op ⦋a⦌) (op ⦋b⦌) v).app (op ⦋0⦌) k') : k = k' := by
  refine eq_of_const_eq (pinned_hom_ext (Y := Y) (T := Δ[0]) (a := op ⦋a⦌) (b := op ⦋b⦌) ?_
    fun v => ?_)
  · rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const h
  · rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const (hv v)

end Grid

end CobordismLow.DimensionTwo.DualPart
