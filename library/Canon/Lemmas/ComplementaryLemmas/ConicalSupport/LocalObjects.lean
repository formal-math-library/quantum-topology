import Canon.AlgebraicGeometry.IndCoh.ConicalSupport
import Canon.Lemmas.ComplementaryLemmas.StableOrthogonal

/-!
# Conical supports from local objects

Let each point `p` of a space `P` have a class of objects of a stable infinity-category, closed
under shifts: the local objects at `p`.  If only the zero object has no nonzero map to any local
object, the smallest closed conical sets that contain the points whose local objects receive a
nonzero map give supports.

## Main definitions and results

* `ComplementaryLemmas.ConicalSupport.ofLocalObjects`: the supports.
* `ComplementaryLemmas.ConicalSupport.localSupport_le_iff`: the objects with support in a closed conical
  set are those without nonzero maps to the local objects outside it.
-/

universe w u w₁ w₂

open CategoryTheory Simplicial SSet SatakeTheory

noncomputable section

namespace ComplementaryLemmas.ConicalSupport

variable {C : SSet.{u}} {hC : IsStableCategory C} {k : Type w₁} {P : Type w₂} [Monoid k]
  [MulAction k P] [TopologicalSpace P] (N : P → ObjectProperty (StableHomotopy hC))

variable (k) in
/-- The smallest closed conical set that contains every point `p` such that `F` has a nonzero map to
a local object at `p`. -/
def localSupport (F : C _⦋0⦌) : SubMulAction k P :=
  ⨅ Λ : {Λ : SubMulAction k P // IsClosed (Λ : Set P) ∧
    ∀ p, p ∉ Λ → (N p).leftOrthogonal (hoObj F)}, Λ.1

theorem localSupport_le_iff (F : C _⦋0⦌) (Λ : SubMulAction k P) (hΛ : IsClosed (Λ : Set P)) :
    localSupport k N F ≤ Λ ↔ ∀ p, p ∉ Λ → (N p).leftOrthogonal (hoObj F) := by
  refine ⟨fun h p hp => ?_, fun h => iInf_le_of_le ⟨Λ, hΛ, h⟩ le_rfl⟩
  obtain ⟨Λ', h'⟩ := not_forall.1 (mt SubMulAction.mem_iInf.2 (mt (@h p) hp))
  exact Λ'.2.2 p h'

theorem localSupport_mono {F F' : C _⦋0⦌} (e : hoObj F ≅ hoObj F') :
    localSupport k N F ≤ localSupport k N F' :=
  le_iInf fun Λ => (localSupport_le_iff N F Λ.1 Λ.2.1).2 fun p hp =>
    (N p).leftOrthogonal.prop_of_iso e.symm (Λ.2.2 p hp)

/-- Supports from local objects: the support of an object `F` is the smallest closed conical set
that contains every point `p` such that `F` has a nonzero map to a local object at `p`.  The class
`N p` of local objects at `p` is closed under shifts, and only the zero object has no nonzero map to
any local object. -/
def ofLocalObjects [∀ p, (N p).IsStableUnderShift ℤ]
    (hN : ∀ F : C _⦋0⦌, (∀ p, (N p).leftOrthogonal (hoObj F)) → IsZeroVertex C F) :
    ConicalSupport.{w} C k P where
  supp := localSupport k N
  isClosed_supp F := by
    have : (localSupport k N F : Set P) = ⋂ Λ : {Λ : SubMulAction k P // IsClosed (Λ : Set P) ∧
        ∀ p, p ∉ Λ → (N p).leftOrthogonal (hoObj F)}, (Λ.1 : Set P) :=
      Set.ext fun p => SubMulAction.mem_iInf.trans Set.mem_iInter.symm
    exact this ▸ isClosed_iInter fun Λ => Λ.2.1
  supp_congr e := (localSupport_mono N e).antisymm (localSupport_mono N e.symm)
  supp_eq_bot_iff F := by
    rw [← le_bot_iff, localSupport_le_iff N F ⊥ isClosed_empty]
    exact ⟨fun h => hN F fun p => h p id, fun h _ _ _ _ _ =>
      ((FurtherTheory.isZeroVertex_iff_isZero hC).1 h).eq_of_src _ _⟩
  supp_fibre_le Λ hΛ _ _ _ _ _ _ _ _ _ τ₁ τ₂ hZ hp := by
    let M : ObjectProperty (StableHomotopy hC) := fun Y => ∃ p, p ∉ Λ ∧ N p Y
    have : M.IsStableUnderShift ℤ :=
      ⟨fun n => ⟨fun Y ⟨p, hp, hY⟩ => ⟨p, hp, (N p).le_shift n Y hY⟩⟩⟩
    have h : (fun F => localSupport k N F ≤ Λ) = fun F => M.leftOrthogonal (hoObj F) :=
      funext fun F => propext ((localSupport_le_iff N F Λ hΛ).trans
        ⟨fun h Y f ⟨p, hp, hY⟩ => h p hp f hY, fun h p hp Y f hY => h f ⟨p, hp, hY⟩⟩)
    exact (h ▸ isStableSubcategory_leftOrthogonal M : IsStableSubcategory C
      fun F => localSupport k N F ≤ Λ).fiber_mem τ₁ τ₂ hZ hp
  supp_coconeApex_le Λ hΛ K _ p c hc hv := (localSupport_le_iff N _ Λ hΛ).2 fun q hq =>
    leftOrthogonal_coconeApex (N q) hc fun v => (localSupport_le_iff N _ Λ hΛ).1 (hv v) q hq

end ComplementaryLemmas.ConicalSupport
