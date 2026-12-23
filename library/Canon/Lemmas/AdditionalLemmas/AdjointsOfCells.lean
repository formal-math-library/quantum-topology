import Canon.HigherCat.Adjoints
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.HoPullbackFibration
import Canon.Lemmas.HigherCat.AdjunctionReflection
import Canon.Lemmas.HigherCat.LevelPoints

/-!
# Adjoints in a completion

A completion has, up to paths, only the cells that come from the space which it completes. So it has
adjoints as soon as the cells of that space occur in 4-simplices that present adjunctions.

## Main results

* `AdditionalLemmas.exists_π₀_mk_eq_of_isCompletion`: the cells of a completion, up to paths.
* `AdditionalLemmas.hasAdjoints_of_isCompletion`: adjoints in a completion.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace

namespace AdditionalLemmas

/-- Up to paths, every point of a completion at a level with entries `0` and `1` comes from the
space which is completed. -/
theorem exists_π₀_mk_eq_of_isCompletion : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y},
    IsCompletion f → ∀ K : Fin n → SimplexCategory, (∀ a, (K a).len ≤ 1) →
      ∀ y : (Y.obj (op K)) _⦋0⦌, ∃ x : (X.obj (op K)) _⦋0⦌,
        SSet.π₀.mk ((f.app (op K)).app (op ⦋0⦌) x) = SSet.π₀.mk y
  | 0, X, Y, f, hf, K, _, y => by
    obtain rfl : K = zeroIndex 0 := Subsingleton.elim _ _
    obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ hf.2.2).2 (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := c.mk_surjective
    exact ⟨x, (SSet.mapπ₀_mk _ _).symm.trans hc⟩
  | n + 1, X, Y, f, hf, K, hK, y => by
    obtain ⟨a, k, rfl⟩ : ∃ a k, K = (consFunctor n).obj (a, k) :=
      ⟨K 0, fun i => K i.succ, funext (Fin.cases rfl fun _ => rfl)⟩
    have hk : ∀ i, (k i).len ≤ 1 := fun i => hK i.succ
    have hkan : ∀ M, SSet.KanComplex (Y.obj (op M)) := fun M => hf.2.1.2.1 M
    have : SSet.KanComplex ((Y.curry _⦋0⦌).obj (op k)) := hkan _
    have : SSet.KanComplex ((Y.curry _⦋0⦌ ⊗ Y.curry _⦋0⦌).obj (op k)) :=
      kanComplex_tensor ((Y.curry _⦋0⦌).obj (op k)) ((Y.curry _⦋0⦌).obj (op k))
    have h := FurtherTheory.FusionLoops.CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular
      (i := (0 : Fin (n + 1))) (hf.2.1.1.2 0) (toZero ((consFunctor n).obj (⦋0⦌, k)))
      (fun m hm => absurd hm (Fin.not_lt_zero m)) rfl rfl
    have ends : ∀ v : ((Y.curry _⦋0⦌).obj (op k)) _⦋0⦌, ∃ x : X.Obj,
        SSet.π₀.mk ((Y.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op).app (op ⦋0⦌)
          (objMap f x)) = SSet.π₀.mk v := fun v => by
      obtain ⟨c, hc⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk v)
      obtain ⟨w, rfl⟩ := c.mk_surjective
      obtain ⟨x, hx⟩ := hf.2.2.1 w
      have e := (FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal
        hf.2.1 _ _).1 hx
      exact ⟨x, (SSet.mapπ₀_mk _ _).symm.trans ((congrArg _ e).trans hc)⟩
    obtain ⟨m, rfl⟩ : ∃ m, a = ⦋m⦌ := ⟨a.len, a.mk_len.symm⟩
    obtain rfl | rfl : m = 0 ∨ m = 1 := by
      have := hK 0
      change m ≤ 1 at this
      omega
    · obtain ⟨x, hx⟩ := ends y
      exact ⟨(X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op).app (op ⦋0⦌) x,
        (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) x)
          (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, k))).op))).trans hx⟩
    · obtain ⟨x₀, e₀⟩ :=
        ends (((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op k)).app (op ⦋0⦌) y)
      obtain ⟨x₁, e₁⟩ :=
        ends (((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op k)).app (op ⦋0⦌) y)
      have point : ∀ w : Y.Obj,
          ((Y.objPoint w).app (op k)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) =
            (Y.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op).app (op ⦋0⦌) w := fun w =>
        (SSet.yonedaEquiv_comp _ _).symm.trans
          ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (SSet.yonedaEquiv_const _))
      obtain ⟨z, rfl⟩ := exists_hoPullback_point
        ((lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op k))
        ((lift (Y.objPoint (objMap f x₀)) (Y.objPoint (objMap f x₁))).app (op k))
        (a := y) (b := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
        (π₀_mk_prod_eq (A := (Y.curry _⦋0⦌).obj (op k)) (B := (Y.curry _⦋0⦌).obj (op k))
          (e₀.symm.trans (congrArg SSet.π₀.mk (point _).symm))
          (e₁.symm.trans (congrArg SSet.π₀.mk (point _).symm)))
      obtain ⟨x, hx⟩ := exists_π₀_mk_eq_of_isCompletion (f := homSpaceMap f x₀ x₁)
        ⟨hf.1.homSpace _ _, FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace
          hf.2.1 _ _, hf.2.2.2 _ _⟩ k hk z
      exact ⟨(hoPullback.fst _ _).app (op ⦋0⦌) x,
        (congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) x))
          (homSpaceMap_app_comp_fst f x₀ x₁ (op k))).symm.trans
          ((SSet.mapπ₀_mk (hoPullback.fst _ _) _).symm.trans
            ((congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) hx).trans (SSet.mapπ₀_mk _ _)))⟩

/-- Let `X` be a space with a levelwise weak equivalence to `P`. A completion of `P` has adjoints
when every `m`-morphism of `X`, for `m` below `n`, is in `P`, up to a path, the left adjoint of an
adjunction presented by a 4-simplex and the right adjoint of another one. -/
theorem hasAdjoints_of_isCompletion {n : ℕ} {X P B : NUpleSimplicialSpace.{u} n} {j : X ⟶ P}
    {i : P ⟶ B} (hj : ∀ K, IsWeakEquivalence (j.app K)) (hi : IsCompletion i)
    (h : ∀ m, 0 < m → m < n → ∀ f : (X.obj (op ((cellIndexFunctor m n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
      (∃ ω, AdmitsAdjoints.IsAdjunctionCell (P.cells m) ω ∧
        SSet.π₀.mk (edgeOf (P.cells m) ω 1 2) = SSet.π₀.mk ((j.app _).app (op ⦋0⦌) f)) ∧
      ∃ ω, AdmitsAdjoints.IsAdjunctionCell (P.cells m) ω ∧
        SSet.π₀.mk (edgeOf (P.cells m) ω 2 3) = SSet.π₀.mk ((j.app _).app (op ⦋0⦌) f)) :
    HasAdjoints B := by
  intro m hm hmn b
  obtain ⟨p, hp⟩ := exists_π₀_mk_eq_of_isCompletion hi
    ((cellIndexFunctor m n).obj (⦋1⦌, ⦋0⦌)) (fun a => by
      simp only [cellIndexFunctor, Functor.pi'_obj]
      split_ifs <;> simp) b
  obtain ⟨c, hc⟩ := (hj _).bijective_mapπ₀.2 (SSet.π₀.mk p)
  obtain ⟨f, rfl⟩ := c.mk_surjective
  let φ : P.cells m ⟶ B.cells m := Functor.curry.map
    (Functor.whiskerLeft _ (Functor.whiskerLeft (cellIndexFunctor m n).op i))
  have hB : ∀ K, SSet.KanComplex (B.obj (op K)) := hi.2.1.2.1
  have key : ∀ {ω} {a c : Fin 5}, SSet.π₀.mk (edgeOf (P.cells m) ω a c) =
      SSet.π₀.mk ((j.app _).app (op ⦋0⦌) f) →
      SSet.π₀.mk (edgeOf (B.cells m) (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) a c) =
        SSet.π₀.mk b := fun e =>
    (congrArg SSet.π₀.mk (edgeOf_map φ _ _ _)).trans ((SSet.mapπ₀_mk (i.app _) _).symm.trans
      ((congrArg (SSet.mapπ₀ (i.app _)) (e.trans ((SSet.mapπ₀_mk _ _).symm.trans hc))).trans
        ((SSet.mapπ₀_mk _ _).trans hp)))
  have pair : ∀ {ω}, AdmitsAdjoints.IsAdjunctionCell (P.cells m) ω →
      AdmitsAdjoints.IsAdjointPair (B.cells m)
        (edgeOf (B.cells m) (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 1 2)
        (edgeOf (B.cells m) (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 2 3) := fun hω =>
    ⟨_, UnitCounitCell.map φ hω, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩,
      ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩⟩
  obtain ⟨⟨ω, hω, e⟩, ⟨ω', hω', e'⟩⟩ := h m hm hmn f
  exact ⟨⟨_, isAdjointPair_of_π₀_eq (fun _ => hB _) rfl (key e') (pair hω')⟩,
    ⟨_, isAdjointPair_of_π₀_eq (fun _ => hB _) (key e) rfl (pair hω)⟩⟩

end AdditionalLemmas
