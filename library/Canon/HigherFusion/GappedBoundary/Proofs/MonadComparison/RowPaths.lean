import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ArrowCells
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PathArrows
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.SourceTarget

/-!
# Paths of arrows with fixed objects

In an injectively fibrant space the two ends of the arrows form a Kan fibration, so the arrows
with given ends are the homotopy fibre: every path in a space of arrows between two arrows with
the given objects is homotopic to one along which the objects do not move.

## Main results

* `HigherFusion.exists_strictPath`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open HigherCat HigherCat.NUpleSimplicialSpace HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow.DualLink FusionFieldTheory
open Canon (IsInjectivelyFibrant)

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} (k : (Fin n → SimplexCategory)ᵒᵖ)
  (x y : X.Obj)

/-- The two ends of the arrows at a level. -/
abbrev endsAt :
    (X.curry.obj (op ⦋1⦌)).obj k ⟶ (X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌)).obj k :=
  (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k

/-- The pair of two objects at a level. -/
abbrev endsPoint : (Δ[0] : SSet.{0}) ⟶ (X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌)).obj k :=
  (lift (X.objPoint x) (X.objPoint y)).app k

/-- The ends form a Kan fibration. -/
theorem fibration_endsAt (hX : IsInjectivelyFibrant X) : Fibration (endsAt (X := X) k) := by
  have e₀ : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by decide
  have e₁ : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
  have h := Canon.MultiSimplicialSpace.fibration_source_target hX k.unop
  rw [Canon.MultiSimplicialSpace.sourceMap, Canon.MultiSimplicialSpace.targetMap, e₀, e₁] at h
  -- the two ways of prefixing an index agree
  let c (a : SimplexCategory) :
      (consFunctor n).obj (a, k.unop) ≅ (Canon.MultiSimplex.cons n).obj (a, k.unop) :=
    { hom := Fin.cases (𝟙 a) fun j => 𝟙 (k.unop j)
      inv := Fin.cases (𝟙 a) fun j => 𝟙 (k.unop j)
      hom_inv_id := funext (Fin.cases (Category.comp_id (𝟙 a))
        fun j => Category.comp_id (𝟙 (k.unop j)))
      inv_hom_id := funext (Fin.cases (Category.comp_id (𝟙 a))
        fun j => Category.comp_id (𝟙 (k.unop j))) }
  let i (a : SimplexCategory) : X.obj (op ((Canon.MultiSimplex.cons n).obj (a, k.unop))) ≅
      X.obj (op ((consFunctor n).obj (a, k.unop))) :=
    X.mapIso (c a).op
  rw [SSet.modelCategoryQuillen.fibration_iff] at h ⊢
  refine (J.rlp.arrow_mk_iso_iff (Arrow.isoMk (i ⦋1⦌) (i ⦋0⦌ ⊗ᵢ i ⦋0⦌) ?_)).1 h
  have key : ∀ v : Fin 2, (i ⦋1⦌).hom ≫ (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app k =
      ((Canon.MultiSimplicialSpace.slice X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app k ≫
        (i ⦋0⦌).hom := fun v =>
    (X.map_comp _ _).symm.trans ((congrArg (fun t => X.map (Quiver.Hom.op t))
      (funext (Fin.cases ((Category.comp_id (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).trans
        (Category.id_comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).symm) fun j =>
        (Category.comp_id (𝟙 (k.unop j))).trans
          (Category.id_comp (𝟙 (k.unop j))).symm))).trans (X.map_comp _ _))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (Category.assoc _ _ _).trans ((key 0).trans (by
      rw [Category.assoc]
      erw [tensorHom_fst, lift_fst_assoc]
      rfl))
  · exact (Category.assoc _ _ _).trans ((key 1).trans (by
      rw [Category.assoc]
      erw [tensorHom_snd, lift_snd_assoc]
      rfl))

variable {k x y}

/-- **A path of arrows is homotopic to one with fixed objects.** -/
theorem exists_strictPath (hX : IsInjectivelyFibrant X)
    {a a' : ((X.curry.obj (op ⦋1⦌)).obj k) _⦋0⦌}
    (ha : (SSet.const a : Δ[0] ⟶ (X.curry.obj (op ⦋1⦌)).obj k) ≫ endsAt k =
      𝟙 Δ[0] ≫ endsPoint k x y)
    (ha' : (SSet.const a' : Δ[0] ⟶ (X.curry.obj (op ⦋1⦌)).obj k) ≫ endsAt k =
      𝟙 Δ[0] ≫ endsPoint k x y)
    (c : SSet.π₀ (hoPullback
      (SSet.const (SSet.yonedaEquiv (hoPullback.lift ha)) : Δ[0] ⟶ (X.homSpace x y).obj k)
      (SSet.const (SSet.yonedaEquiv (hoPullback.lift ha')) : Δ[0] ⟶ (X.homSpace x y).obj k))) :
    ∃ (e : Δ[1] ⟶ (X.curry.obj (op ⦋1⦌)).obj k)
      (he : e ≫ endsAt k = SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ endsPoint k x y)
      (h₀ : intervalVertex 0 ≫ (hoPullback.lift he : Δ[1] ⟶ (X.homSpace x y).obj k) =
        SSet.const (SSet.yonedaEquiv (hoPullback.lift ha)))
      (h₁ : intervalVertex 1 ≫ (hoPullback.lift he : Δ[1] ⟶ (X.homSpace x y).obj k) =
        SSet.const (SSet.yonedaEquiv (hoPullback.lift ha'))),
      intervalVertex 0 ≫ e = SSet.const a ∧ intervalVertex 1 ≫ e = SSet.const a' ∧
        SSet.π₀.mk (pathVertex (hoPullback.lift he) h₀ h₁) = c := by
  have := fibration_endsAt (X := X) k hX
  let g := endsAt (X := X) k
  let F := Limits.pullback g (endsPoint k x y)
  have sq : IsPullback (Limits.pullback.fst g (endsPoint k x y)) (Limits.pullback.snd _ _) g
      (endsPoint k x y) := IsPullback.of_hasPullback _ _
  let φ : F ⟶ (X.homSpace x y).obj k := hoPullback.lift sq.w
  have hφ : IsWeakEquivalence φ := isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  let p : Δ[0] ⟶ F := sq.lift (SSet.const a) (𝟙 Δ[0]) ha
  let p' : Δ[0] ⟶ F := sq.lift (SSet.const a') (𝟙 Δ[0]) ha'
  have key : ∀ {b : ((X.curry.obj (op ⦋1⦌)).obj k) _⦋0⦌}
      (hb : SSet.const b ≫ g = 𝟙 Δ[0] ≫ endsPoint k x y),
      sq.lift (SSet.const b) (𝟙 Δ[0]) hb ≫ φ =
        SSet.const (SSet.yonedaEquiv (hoPullback.lift hb)) := fun hb => by
    refine (hoPullback.comp_lift _ _).trans ?_
    refine (hoPullback.lift_congr _ (sq.lift_fst _ _ hb) (sq.lift_snd _ _ hb)).trans ?_
    exact SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  have hp : SSet.const (SSet.yonedaEquiv p) = p :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  have hp' : SSet.const (SSet.yonedaEquiv p') = p' :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  have hK : ∀ j, SSet.KanComplex (X.obj j) := hX.kanComplex_obj
  have : SSet.KanComplex ((X.curry.obj (op ⦋1⦌)).obj k) := hK _
  have : SSet.KanComplex ((X.curry.obj (op ⦋0⦌)).obj k) := hK _
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor ((X.curry.obj (op ⦋0⦌)).obj k) ((X.curry.obj (op ⦋0⦌)).obj k)
  have : SSet.KanComplex ((X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌)).obj k) :=
    kanComplex_tensor ((X.curry.obj (op ⦋0⦌)).obj k) ((X.curry.obj (op ⦋0⦌)).obj k)
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{0})).obj k) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex ((X.homSpace x y).obj k) := kanComplex_hoPullback _ _
  have : Fibration (Limits.pullback.snd g (endsPoint k x y)) := fibration_of_isPullback sq
  have : SSet.KanComplex F := isFibrant_of_fibration (Limits.pullback.snd g (endsPoint k x y))
  have w₀ : (SSet.const (SSet.yonedaEquiv p) : Δ[0] ⟶ F) ≫ φ =
      𝟙 _ ≫ SSet.const (SSet.yonedaEquiv (hoPullback.lift ha)) :=
    ((congrArg (· ≫ φ) hp).trans (key ha)).trans (Category.id_comp _).symm
  have w₁ : (SSet.const (SSet.yonedaEquiv p') : Δ[0] ⟶ F) ≫ φ =
      𝟙 _ ≫ SSet.const (SSet.yonedaEquiv (hoPullback.lift ha')) :=
    ((congrArg (· ≫ φ) hp').trans (key ha')).trans (Category.id_comp _).symm
  have hM := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id (Δ[0] : SSet.{0})) (isWeakEquivalence_id (Δ[0] : SSet.{0})) hφ w₀ w₁
  obtain ⟨d, hd⟩ := hM.bijective_mapπ₀.2 c
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective d
  obtain ⟨Q, q₀, q₁, rfl⟩ := exists_pathVertex_eq v
  let e := Q ≫ Limits.pullback.fst g (endsPoint k x y)
  have he : e ≫ g = SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ endsPoint k x y := by
    rw [Category.assoc, sq.w, ← Category.assoc]
    exact congrArg (· ≫ endsPoint k x y) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hQ : Q ≫ φ = hoPullback.lift he :=
    (hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _ rfl
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  have g₀ : intervalVertex 0 ≫ Q ≫ φ = SSet.const (SSet.yonedaEquiv (hoPullback.lift ha)) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) q₀)).trans
      (w₀.trans (Category.id_comp _))
  have g₁ : intervalVertex 1 ≫ Q ≫ φ = SSet.const (SSet.yonedaEquiv (hoPullback.lift ha')) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) q₁)).trans
      (w₁.trans (Category.id_comp _))
  refine ⟨e, he, hQ ▸ g₀, hQ ▸ g₁, ?_, ?_, ?_⟩
  · rw [← Category.assoc, q₀, hp]
    exact sq.lift_fst _ _ ha
  · rw [← Category.assoc, q₁, hp']
    exact sq.lift_fst _ _ ha'
  · rw [← hd, SSet.mapπ₀_mk]
    refine congrArg SSet.π₀.mk (Eq.trans ?_ (map_pathVertex φ w₀ w₁ Q q₀ q₁ g₀ g₁).symm)
    have key : ∀ (A B : Δ[1] ⟶ (X.homSpace x y).obj k) (_ : A = B)
        (a₀ : intervalVertex 0 ≫ A = SSet.const (SSet.yonedaEquiv (hoPullback.lift ha)))
        (a₁ : intervalVertex 1 ≫ A = SSet.const (SSet.yonedaEquiv (hoPullback.lift ha')))
        (b₀ : intervalVertex 0 ≫ B = SSet.const (SSet.yonedaEquiv (hoPullback.lift ha)))
        (b₁ : intervalVertex 1 ≫ B = SSet.const (SSet.yonedaEquiv (hoPullback.lift ha'))),
        pathVertex A a₀ a₁ = pathVertex B b₀ b₁ := by
      rintro A _ rfl _ _ _ _
      rfl
    exact key _ _ hQ.symm _ _ _ _

end HigherFusion
