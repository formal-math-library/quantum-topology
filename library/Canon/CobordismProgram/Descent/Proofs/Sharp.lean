import Canon.CobordismProgram.Descent.Proofs.BaseChange
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.ContractibleDiagonal

/-!
# Sharp maps of simplicial sets

A map is sharp when its fibre over each vertex of each simplex of the base includes into the base
change to that simplex by a weak homotopy equivalence. Kan fibrations are sharp, and so are maps to
discrete bases and products with a simplex.

## Main definitions

* `CobordismProgram.Descent.IsSharp`: fibres include into base changes to simplices by weak
  homotopy equivalences.

## Main results

* `CobordismProgram.Descent.isSharp_of_fibration`: Kan fibrations are sharp.
* `CobordismProgram.Descent.IsSharp.toBase`: sharp maps are stable under base change.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex baseChange.map)

namespace CobordismProgram.Descent

open HigherCat

variable {X Y Z A A' B : SSet.{u}}

/-! ### Simplices contract onto their vertices -/

section Contraction

variable {n : ℕ}

/-- The homotopy between two maps of a simplex to itself given by comparable monotone maps. -/
def simplexHomotopy (f g : Fin (n + 1) →o Fin (n + 1)) (h : f ≤ g) :
    (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app l := ↾fun z ↦ SSet.stdSimplex.objMk
    { toFun := fun i ↦ if SSet.stdSimplex.asOrderHom z.2 i = 0
        then f (SSet.stdSimplex.asOrderHom z.1 i) else g (SSet.stdSimplex.asOrderHom z.1 i)
      monotone' := fun i j hij ↦ by
        have hz := (SSet.stdSimplex.asOrderHom z.2).monotone hij
        have hx := (SSet.stdSimplex.asOrderHom z.1).monotone hij
        dsimp only
        split_ifs with hi hj
        · exact f.monotone hx
        · exact (f.monotone hx).trans (h _)
        · exact absurd (le_antisymm ((by assumption : _ = (0 : Fin 2)) ▸ hz) (Fin.zero_le _)) hi
        · exact g.monotone hx }
  naturality _ _ _ := rfl

/-- The map of a simplex to itself given by a monotone map. -/
def simplexMap (f : Fin (n + 1) →o Fin (n + 1)) : (Δ[n] : SSet.{u}) ⟶ Δ[n] :=
  SSet.stdSimplex.map (SimplexCategory.Hom.mk f)

/-- Comparable monotone maps give maps of a simplex in one homotopy class. -/
theorem mk_simplexMap_eq {f g : Fin (n + 1) →o Fin (n + 1)} (h : f ≤ g) :
    HomotopyClass.mk (simplexMap.{u} f) = HomotopyClass.mk (simplexMap g) :=
  HomotopyClass.mk_eq_of_homotopy
    { h := simplexHomotopy f g h
      h₀ := by
        ext l x
        refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ ?_)
        refine OrderHom.ext _ _ (funext fun i ↦ ?_)
        exact if_pos (t := f (SSet.stdSimplex.asOrderHom x i))
          (e := g (SSet.stdSimplex.asOrderHom x i))
          (show SSet.stdSimplex.asOrderHom ((SSet.ι₀.app l x).2) i = 0 from rfl)
      h₁ := by
        ext l x
        refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ ?_)
        refine OrderHom.ext _ _ (funext fun i ↦ ?_)
        exact if_neg (t := f (SSet.stdSimplex.asOrderHom x i))
          (e := g (SSet.stdSimplex.asOrderHom x i))
          (show ¬ SSet.stdSimplex.asOrderHom ((SSet.ι₁.app l x).2) i = 0 from
            show ¬(1 : Fin 2) = 0 by decide)
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

/-- A simplex contracts onto each of its vertices. -/
theorem mk_id_eq_const (v : Δ[0] ⟶ (Δ[n] : SSet.{u})) :
    HomotopyClass.mk (𝟙 (Δ[n] : SSet.{u})) =
      HomotopyClass.mk (SSet.stdSimplex.isTerminalObj₀.from _ ≫ v) := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
  obtain ⟨w, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  let c := fun j : Fin (n + 1) ↦ OrderHom.const (Fin (n + 1)) j
  have e : SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫
      SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm w) = simplexMap (c w) := by
    ext l y
    rfl
  have e' : 𝟙 (Δ[n] : SSet.{u}) = simplexMap OrderHom.id := (SSet.stdSimplex.map_id _).symm
  rw [e, e', ← mk_simplexMap_eq (f := c 0) (g := c w) fun _ ↦ Fin.zero_le w]
  exact (mk_simplexMap_eq fun _ ↦ Fin.zero_le _).symm

/-- A vertex of a simplex is a homotopy equivalence. -/
theorem vertex_homotopyInverse (v : Δ[0] ⟶ (Δ[n] : SSet.{u})) :
    HomotopyClass.mk (v ≫ SSet.stdSimplex.isTerminalObj₀.from _) = HomotopyClass.mk (𝟙 _) ∧
      HomotopyClass.mk (SSet.stdSimplex.isTerminalObj₀.from _ ≫ v) = HomotopyClass.mk (𝟙 _) :=
  ⟨congrArg HomotopyClass.mk (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
    (mk_id_eq_const v).symm⟩

/-- A simplex is weakly contractible. -/
theorem isWeakEquivalence_stdSimplex_from :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) :=
  let v : Δ[0] ⟶ (Δ[n] : SSet.{u}) := SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 0)
  isWeakEquivalence_of_homotopyInverse _ v (vertex_homotopyInverse v).2
    (vertex_homotopyInverse v).1

end Contraction

/-! ### Changing the new base -/

/-- A map of new bases gives a map of base changes. -/
def reindex {a : A ⟶ B} {a' : A' ⟶ B} (c : A' ⟶ A) (h : c ≫ a = a') (q : X ⟶ B) :
    (baseChange.complex a' q : SSet.{u}) ⟶ baseChange.complex a q :=
  SSet.Subcomplex.lift ((baseChange.complex a' q).ι ≫ X ◁ c) (by
    rintro l - ⟨⟨⟨x, t⟩, hx⟩, rfl⟩
    subst h
    exact hx)

/-- A map of new bases gives a fibre product of base changes. -/
theorem isPullback_reindex {a : A ⟶ B} {a' : A' ⟶ B} (c : A' ⟶ A) (h : c ≫ a = a') (q : X ⟶ B) :
    IsPullback (reindex c h q) (toBase a' q) (toBase a q) c := by
  subst h
  exact IsPullback.of_right (isPullback (c ≫ a) q) rfl (isPullback a q)

/-- A map is sharp when the fibre over each vertex of each simplex of the base includes into the
base change to the simplex by a weak homotopy equivalence. -/
def IsSharp (q : X ⟶ B) : Prop :=
  ∀ ⦃n : ℕ⦄ (σ : Δ[n] ⟶ B) (v : Δ[0] ⟶ Δ[n]), IsWeakEquivalence (reindex v rfl q (a := σ))

/-- A Kan fibration is sharp. -/
theorem isSharp_of_fibration (q : X ⟶ B) [Fibration q] : IsSharp q := fun _ σ v ↦
  have := fibration_of_isPullback (isPullback σ q)
  isWeakEquivalence_of_isPullback_of_homotopyInverse _ (vertex_homotopyInverse v).1
    (vertex_homotopyInverse v).2 (isPullback_reindex v rfl q)

/-- Being sharp is invariant under bijective maps over the base. -/
theorem IsSharp.of_bijective {q : X ⟶ B} {q' : Y ⟶ B} (e : X ⟶ Y) (h : e ≫ q' = q)
    (he : ∀ l, Function.Bijective (e.app l)) (hq : IsSharp q) : IsSharp q' := by
  have key : ∀ ⦃A : SSet.{u}⦄ (a : A ⟶ B), IsWeakEquivalence (baseChange.map a e h) := fun A a ↦ by
    subst h
    refine isWeakEquivalence_of_bijective _ fun l ↦ ⟨map_injective a e rfl l (he l).1, ?_⟩
    rintro ⟨⟨y, t⟩, hy⟩
    obtain ⟨x, rfl⟩ := (he l).2 y
    exact ⟨⟨(x, t), hy⟩, rfl⟩
  intro n σ v
  refine (key (v ≫ σ)).of_comp_left ?_
  exact show IsWeakEquivalence (reindex v rfl q ≫ baseChange.map σ e h) from
    (hq σ v).comp (key σ)

/-- Sharp maps are stable under base change. -/
theorem IsSharp.toBase {q : X ⟶ B} (hq : IsSharp q) (a : A ⟶ B) :
    IsSharp (toBase a q) := fun n σ v ↦ by
  refine (isWeakEquivalence_of_bijective _ (compMap_bijective a σ q)).of_comp_right ?_
  rw [show reindex v rfl (Descent.toBase a q) ≫ compMap a σ q =
      compMap a (v ≫ σ) q ≫ reindex v (Category.assoc v σ a).symm q from rfl]
  refine (isWeakEquivalence_of_bijective _ (compMap_bijective a _ q)).comp ?_
  exact hq (σ ≫ a) v

/-- The inclusion of a vertex in a product with a simplex is a weak homotopy equivalence. -/
theorem isSharp_toPoint (q : X ⟶ Δ[0]) : IsSharp q := fun n σ v ↦ by
  let p : ∀ {W : SSet.{u}} (a : W ⟶ Δ[0]), X ⊗ W ⟶ (baseChange.complex a q : SSet.{u}) :=
    fun a ↦ SSet.Subcomplex.lift (𝟙 _) (by
      rintro l z -
      exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hp : ∀ {W : SSet.{u}} (a : W ⟶ Δ[0]), IsWeakEquivalence (p a) := fun a ↦
    isWeakEquivalence_of_bijective _ fun l ↦
      ⟨fun _ _ e ↦ congrArg Subtype.val e, fun z ↦ ⟨z.1, rfl⟩⟩
  refine (hp (v ≫ σ)).of_comp_left ?_
  rw [show p (v ≫ σ) ≫ reindex v rfl q = X ◁ v ≫ p σ from rfl]
  refine (IsWeakEquivalence.tensor_left X ?_).comp (hp σ)
  exact isWeakEquivalence_of_homotopyInverse v _ (vertex_homotopyInverse v).1
    (vertex_homotopyInverse v).2

/-- A map to a discrete simplicial set is sharp. -/
theorem isSharp_toDiscrete {S : Type u} (q : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) :
    IsSharp q := fun n σ v ↦ by
  let s : S := σ.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  let pt : (Δ[0] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S :=
    { app := fun _ ↦ ↾fun _ ↦ s }
  have hσ : σ = SSet.stdSimplex.isTerminalObj₀.from _ ≫ pt := by
    ext l x
    have hx : x = (Δ[n] : SSet.{u}).map (SSet.stdSimplex.objEquiv x).op
        (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) :=
      SSet.stdSimplex.objEquiv.injective (Category.comp_id _).symm
    exact (congrArg (σ.app l) hx).trans
      (NatTrans.naturality_apply σ (SSet.stdSimplex.objEquiv x).op _)
  clear_value pt
  clear s
  subst hσ
  have h := isSharp_toPoint (Descent.toBase pt q) (SSet.stdSimplex.isTerminalObj₀.from _) v
  generalize SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) = t at h ⊢
  have eq : ∀ {a' : Δ[0] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S} (e : v ≫ t ≫ pt = a'),
      IsWeakEquivalence (reindex v e q) → IsWeakEquivalence (reindex v rfl q (a := t ≫ pt)) := by
    rintro _ rfl he
    exact he
  refine eq (a' := (v ≫ t) ≫ pt) (Category.assoc v t pt).symm ?_
  refine (isWeakEquivalence_of_bijective (compMap pt (v ≫ t) q)
    (compMap_bijective pt (v ≫ t) q)).of_comp_left ?_
  rw [show compMap pt (v ≫ t) q ≫ reindex v (Category.assoc v t pt).symm q =
      reindex v rfl (Descent.toBase pt q) ≫ compMap pt t q from rfl]
  exact h.comp (isWeakEquivalence_of_bijective _ (compMap_bijective pt t q))

/-- The product of a fixed simplicial set with a map to a discrete one is sharp. -/
theorem isSharp_whiskerLeft {S : Type u} (K : SSet.{u})
    (q : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) : IsSharp (K ◁ q) := by
  let e : (baseChange.complex (snd K ((Functor.const SimplexCategoryᵒᵖ).obj S)) q : SSet.{u}) ⟶
      K ⊗ X := lift (Descent.toBase _ _ ≫ fst _ _) (toSource _ _)
  refine IsSharp.of_bijective e ?_ (fun l ↦ ⟨?_, fun z ↦ ⟨⟨(z.2, (z.1, q.app l z.2)), rfl⟩, rfl⟩⟩)
    ((isSharp_toDiscrete q).toBase (snd K _))
  · ext l z
    · rfl
    · exact z.2
  · rintro ⟨⟨x, k, s⟩, h⟩ ⟨⟨x', k', s'⟩, h'⟩ e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (k, x) = (k', x') from e)
    change q.app l x = s at h
    change q.app l x = s' at h'
    subst h h'
    rfl

end CobordismProgram.Descent
