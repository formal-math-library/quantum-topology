import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.LoopTracking

/-!
# The cells of loops and a change of base object

The maps of `Γ`-objects respect the cells of loops, and objects of loops that are followed by means
of their cells can be followed at every base object of the same component.

## Main results

* `HigherBord.IsTracked.changeBase`
-/

universe u v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open Canon (IsLevelwiseWeakEquivalence)

namespace HigherBord

variable {n : ℕ}

/-- The cell of a loop at an object over the empty pointed set. -/
noncomputable def loopCell (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + n))
    (b : (B.obj (0 : ℕ)).Obj) (ℓ : ((loopGamma n B b).obj (1 : ℕ)).Obj) :
    ((B.obj (1 : ℕ)).obj (op (loopIndex n fun _ : Fin 1 => ⦋0⦌))) _⦋0⦌ :=
  (iteratedLooping.toCell n (B.obj (1 : ℕ)) (gammaBase B b (1 : ℕ)) fun _ => ⦋0⦌).app (op ⦋0⦌) ℓ

/-- A map of `Γ`-objects sends the cell of a loop to the cell of its image. -/
theorem loopCell_loopGammaMap {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + n)} (Z : B ⟶ B')
    {b : (B.obj (0 : ℕ)).Obj} {b' : (B'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (1 + n) => ⦋0⦌)).app (op ⦋0⦌) b = b')
    (ℓ : ((loopGamma n B b).obj (1 : ℕ)).Obj) :
    loopCell B' b' (objMap ((loopGammaMap n Z h).app (1 : ℕ)) ℓ) =
      ((Z.app (1 : ℕ)).app _).app (op ⦋0⦌) (loopCell B b ℓ) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (iteratedLoopingMap_app_comp_toCell n
    (Z.app (1 : ℕ)) (objMap_app_gammaBase_of_eq Z h (1 : ℕ)) fun _ => ⦋0⦌) (op ⦋0⦌)) ℓ

/-- A map of `Γ`-objects that is a levelwise weak equivalence between Kan complexes induces one on
loops. -/
theorem isLevelwiseWeakEquivalence_loopGammaMap
    {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + n)} (Z : B ⟶ B')
    {b : (B.obj (0 : ℕ)).Obj} {b' : (B'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (1 + n) => ⦋0⦌)).app (op ⦋0⦌) b = b')
    (kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K))
    (kB' : ∀ m K, SSet.KanComplex ((B'.obj m).obj K))
    (hZ : ∀ m K, HigherCat.IsWeakEquivalence ((Z.app m).app K)) :
    IsLevelwiseWeakEquivalence ((loopGammaMap n Z h).app (1 : ℕ)) := fun K =>
  (isWeakEquivalence_iff _).2 (isWeakEquivalence_iteratedLoopingMap_app n (Z.app (1 : ℕ)) _ (kB _)
    (kB' _) (hZ _) K)

section Base

variable {E : Type v} {N : NUpleSimplicialSpace.{u} 1} {κ : E → N.Obj}

/-- Objects of loops that are tracked by the components of their cells are tracked at every base
object of the same component. -/
theorem IsTracked.changeBase (hN : Canon.IsInjectivelyFibrant N)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + n)}
    (kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((B.obj m).obj K)) {b b' : (B.obj (0 : ℕ)).Obj}
    (hb : SSet.π₀.mk b = SSet.π₀.mk b')
    {P : SSet.π₀ ((B.obj (1 : ℕ)).obj (op (loopIndex n fun _ : Fin 1 => ⦋0⦌))) → E → Prop}
    (h : IsTracked κ (T := (loopGamma n B b).obj (1 : ℕ))
      fun ℓ x => P (SSet.π₀.mk (loopCell B b ℓ)) x) :
    IsTracked κ (T := (loopGamma n B b').obj (1 : ℕ))
      fun ℓ x => P (SSet.π₀.mk (loopCell B b' ℓ)) x := by
  have := kB (0 : ℕ) (op (zeroIndex (1 + n)))
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge b b').2 (HigherCat.nonempty_edge_of_π₀_mk_eq _ hb)
  have hc : ∀ z : (B.obj (0 : ℕ)).Obj,
      (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
        z := fun z => by
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    change ((B.obj (0 : ℕ)).obj (op (zeroIndex (1 + n)))).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
    rw [hid]
    simp
  let γ : ((pathGamma B).obj (0 : ℕ)).Obj := c.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  have e₀ : (((pathGamma.ev B 0).app (0 : ℕ)).app (op fun _ : Fin (1 + n) => ⦋0⦌)).app (op ⦋0⦌)
      γ = b :=
    (congrArg (fun φ : Δ[0] ⟶ (B.obj (0 : ℕ)).obj (op (zeroIndex (1 + n))) =>
      φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h₀).trans (hc b)
  have e₁ : (((pathGamma.ev B 1).app (0 : ℕ)).app (op fun _ : Fin (1 + n) => ⦋0⦌)).app (op ⦋0⦌)
      γ = b' :=
    (congrArg (fun φ : Δ[0] ⟶ (B.obj (0 : ℕ)).obj (op (zeroIndex (1 + n))) =>
      φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h₁).trans (hc b')
  have kP : ∀ (m : SegalGamma) M, SSet.KanComplex (((pathGamma B).obj m).obj M) := fun m M => by
    have := kB m M
    exact kanComplex_pathSpace _
  have hev : ∀ i m K, HigherCat.IsWeakEquivalence (((pathGamma.ev B i).app m).app K) :=
    fun i m K => isWeakEquivalence_pathSpace_ev ((B.obj m).obj K) i
  -- the two ends of a path lie in one component
  have key : ∀ z : (((pathGamma B).obj (1 : ℕ)).obj (op (loopIndex n fun _ : Fin 1 => ⦋0⦌))) _⦋0⦌,
      SSet.π₀.mk ((((pathGamma.ev B 0).app (1 : ℕ)).app _).app (op ⦋0⦌) z) =
        SSet.π₀.mk ((((pathGamma.ev B 1).app (1 : ℕ)).app _).app (op ⦋0⦌) z) := fun z => by
    obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1
      ⟨SSet.const z, SSet.const_comp _ _, SSet.const_comp _ _⟩
    exact SSet.π₀.sound e
  refine (h.precomp (isLevelwiseWeakEquivalence_loopGammaMap (pathGamma.ev B 0) e₀ kP kB (hev 0))
    (R' := fun ℓ x => P (SSet.π₀.mk ((((pathGamma.ev B 1).app (1 : ℕ)).app _).app (op ⦋0⦌)
      (loopCell (pathGamma B) γ ℓ))) x) fun ℓ x hx => ?_).postcomp hN
    (isLevelwiseWeakEquivalence_loopGammaMap (pathGamma.ev B 1) e₁ kP kB (hev 1))
    fun ℓ x ℓ' hx hℓ => ?_
  · rw [loopCell_loopGammaMap, key] at hx
    exact hx
  · have := (π₀_mk_app_eq ((iteratedLooping.toCell n (B.obj (1 : ℕ))
      (gammaBase B b' (1 : ℕ)) fun _ => ⦋0⦌)) hℓ)
    change SSet.π₀.mk (loopCell B b' _) = SSet.π₀.mk (loopCell B b' ℓ') at this
    rw [← this, loopCell_loopGammaMap]
    exact hx

end Base

end HigherBord
