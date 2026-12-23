/-
A light disc pattern with odd rim whose translate by an involution is the same or apart.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.PatternPLDisc
import Canon.Bridge.Proofs.SmithConjecture.Core.Translates
import Canon.Diagram.MoveBound.Proofs.Tower.CompressingDisc.LeastDiscOff

/-!
# A disc pattern and its translate

An involution of the vertices that keeps a complex and the order inside each tetrahedron acts on
the disc patterns that are odd for a cocycle or for its translate.  A least placed one of them
off an invariant set of edges and its translate do not cross, so its surface and the translate
of this surface are equal or disjoint.

## Main results

* `LowDimensionalTopology.Tower.exists_same_or_apart`: the pattern.
-/

open Canon Canon.TetraComplex SmithConjecture.Engine SmithConjecture.Exchange
open Canon.TetraComplex.Pattern hiding IsLeast

namespace LowDimensionalTopology.Tower

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {σ : Equiv.Perm V}
  {w : V → V → ZMod 2} {Z : Set (Finset V)}

/-- The values of a cocycle and of its translate, exchanged by the translation. -/
def exchangeSides : (Fin 2 → Multiplicative (ZMod 2)) →* (Fin 2 → Multiplicative (ZMod 2)) where
  toFun f i := f (i + 1)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- **A disc pattern and its translate.**  From a connected acyclic pattern off an invariant set
of edges that is odd for a cocycle, a reduced one, no heavier, that is odd for the cocycle or its
translate and whose surface is equal to its translate or disjoint from it. -/
theorem exists_same_or_apart [Nonempty V] (hK : K.IsPseudoManifold) (hσ : IsSimplicial K σ)
    (hσ₂ : σ * σ = 1) (hw : ∀ F, K.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
      w a b + w b c = w a c)
    (hZ : ∀ e ∈ Z, e.image σ ∈ Z) {P₀ : K.Pattern} (hc : P₀.IsConnected) (ha : P₀.IsAcyclic)
    (hodd : (P₀.countOn (K.capEdges w) : ZMod 2) = 1) (hZ₀ : ∀ x ∈ P₀.pts, x.1 ∉ Z) :
    ∃ Q : K.Pattern, Q.IsReduced ∧ Q.IsConnected ∧ Q.IsAcyclic ∧
      (∃ F x, Q.IsIncidence F x ∧ (K.tetsAt F).card = 1) ∧ (∀ x ∈ Q.pts, x.1 ∉ Z) ∧
      Q.weight ≤ P₀.weight ∧
      ((Q.countOn (K.capEdges w) : ZMod 2) = 1 ∨
        (Q.countOn (K.capEdges fun a b => w (σ a) (σ b)) : ZMod 2) = 1) ∧
      (permCoord σ '' Q.discSpace = Q.discSpace ∨
        Disjoint (permCoord σ '' Q.discSpace) Q.discSpace) := by
  classical
  have hσ' : ∀ a, σ (σ a) = a := fun a => by rw [← Equiv.Perm.mul_apply, hσ₂, Equiv.Perm.one_apply]
  let W : Fin 2 → V → V → ZMod 2 := ![w, fun a b => w (σ a) (σ b)]
  have hW : IsBoundaryCocycle K (parityLabel W) := isBoundaryCocycle_parityLabel fun i => by
    fin_cases i
    · exact hw
    · exact fun F hF a ha b hb c hc => hw _ (hσ.isBoundaryTriangle_image hF) _
        (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) _
        (Finset.mem_image_of_mem _ hc)
  have hψ : ∀ i : Fin 2, ∃ ψ : (Fin 2 → Multiplicative (ZMod 2)) →* _,
      ∀ F, K.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F,
        ψ (parityLabel W ((σ ^ (i : ℕ)) a) ((σ ^ (i : ℕ)) b)) = parityLabel W a b := fun i => by
    fin_cases i
    · exact ⟨MonoidHom.id _, fun F _ a _ b _ => rfl⟩
    · refine ⟨exchangeSides, fun F _ a _ b _ => funext fun j => ?_⟩
      fin_cases j <;> simp [exchangeSides, parityLabel, W, hσ']
  have hZi : ∀ (i : Fin 2) (e : Finset V), e ∉ Z → e.image (σ ^ (i : ℕ)) ∉ Z := fun i e he h => by
    fin_cases i
    · exact he (by simpa using h)
    · refine he ?_
      have := hZ _ h
      simpa [Finset.image_image, Function.comp_def, hσ'] using this
  -- a least placed pattern and its translate
  obtain ⟨P, u, hl⟩ := exists_isLeastPlaced hK (C := IsDiscOff (parityLabel W) Z)
    ⟨P₀, ⟨hc, ha, isEssentialRim_of_countOn_eq_one hK hW (i := 0) hodd⟩, hZ₀⟩
    fun Q hQ hmin => ⟨hQ.isReduced_of_least hK hW hmin, hQ.isDisc.isConnected,
      hQ.isDisc.isAcyclic, hQ.isDisc.essential.exists_boundary_incidence⟩
  have hR : P.IsReduced := hl.mem.isReduced_of_least hK hW hl.weight_le
  have hdisc : ∀ i, IsDiscOff (parityLabel W) Z (translatePattern (m := 1) hσ P i) := fun i => by
    obtain ⟨ψ, hψi⟩ := hψ i
    refine ⟨(isPatternMap_mapPattern _ P).isDisc ψ hψi hl.mem.isDisc, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hZi i _ (hl.mem.fst_notMem y hy)
  have hred : ∀ i, (translatePattern (m := 1) hσ P i).IsReduced := fun i =>
    (isPatternMap_mapPattern _ P).isReduced hR
  have hlp : ∀ i, IsLeastPlaced (IsDiscOff (parityLabel W) Z) (translatePattern (m := 1) hσ P i)
      (translatePlaces σ u i) := fun i => hl.map _ (hdisc i)
  have hsep : IsSeparatedFamily (translatePattern (m := 1) hσ P) (translatePlaces σ u) :=
    isSeparatedFamily_of_same_or_apart hK hred (fun i => (hdisc i).isDisc.isConnected)
      (fun i => (hdisc i).isDisc.isAcyclic) (fun i => (hlp i).placing) fun i j =>
      (hlp i).same_or_disjoint (hasExchange_isDiscOff hK hW) (hlp j) (hred i).hasNoReturn
        (hdisc i).isDisc.isConnected (hdisc i).isDisc.isAcyclic (hred j).hasNoReturn
        (hdisc j).isDisc.isConnected
  obtain ⟨U, Q, hU, hQ, himg⟩ :=
    exists_translates_union hσ (by rw [pow_succ, pow_one, hσ₂]) hsep
  have hQdisc : ∀ i, IsDisc (parityLabel W) (Q i) := fun i => by
    obtain ⟨-, -, χ, hχ⟩ := hQ i
    obtain ⟨ψ, hψi⟩ := hψ i
    exact hχ.isDisc ψ hψi hl.mem.isDisc
  obtain ⟨hQ₀, hQp, χ, hχ⟩ := hQ 0
  obtain ⟨i, hi⟩ := exists_countOn_eq_one hK hW (hQdisc 0)
  refine ⟨Q 0, ?_, (hQdisc 0).isConnected, (hQdisc 0).isAcyclic,
    (hQdisc 0).essential.exists_boundary_incidence, fun x hx => ?_, ?_, ?_, ?_⟩
  · rw [eq_ofClosed hQ₀ hQp]
    exact hU.ofClosed
  · obtain ⟨y, hy, rfl⟩ := hχ.bijOn.surjOn hx
    rw [hχ.fst_eq y hy]
    exact hZi 0 _ (hl.mem.fst_notMem y hy)
  · have hcard : (Q 0).weight = P.weight := (Finset.card_bij (fun y _ => χ y)
      (fun y hy => hχ.bijOn.mapsTo hy) (fun y hy z hz e => hχ.bijOn.injOn hy hz e)
      fun x hx => (hχ.bijOn.surjOn hx).imp fun y hy => ⟨hy.1, hy.2⟩).symm
    exact hcard.trans_le (hl.weight_le _
      ⟨⟨hc, ha, isEssentialRim_of_countOn_eq_one hK hW (i := 0) hodd⟩, hZ₀⟩)
  · fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · have e := himg 1
    simp only [Fin.val_one, pow_one] at e
    rw [e]
    exact discSpace_eq_or_disjoint hU (hQ 1).1 (hQ 1).2.1 (hQdisc 1).isConnected hQ₀ hQp
      (hQdisc 0).isConnected

end LowDimensionalTopology.Tower
