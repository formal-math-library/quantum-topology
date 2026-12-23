/-
Invariance of Khovanov homology under the second Reidemeister move: proof.
-/
import Canon.Khovanov.ReidemeisterII.Statements
import Canon.Lemmas.Khovanov.DifferentialComponent
import Canon.Lemmas.Khovanov.ReidemeisterIIDiagram

/-!
# Proof of the invariance of Khovanov homology under the second Reidemeister move

The proof is Lee's: the chains of the diagram with the two new crossings split into the three
subcomplexes `X₁`, `X₂`, `X₃`, the last two are acyclic, and `X₁` is a copy of the complex of the
diagram before the move.
-/

namespace KhovanovB

open Diagram ReidemeisterII

universe u

/- The statement is elaborated where the supremum of submodules is found through
`ConditionallyCompletePartialOrderSup`; the same path is preferred here, so that the proved
theorem has the same type, term for term. -/
attribute [local instance 2000] ConditionallyCompletePartialOrderSup.toSupSet

/-- **Invariance of Khovanov homology under the second Reidemeister move**, proved.

Route: the four parts of the cube of `D'` according to the smoothings of `a` and `b` are
complementary projections `p`, and the differential has no component lowering a coordinate.  For
a planar diagram the bigon makes the arcs of its two sides a circle of every state with `a`
smoothed by `1` and `b` by `0`; merging this circle at `b` and splitting it off at `a` give the
identities `d' t + t d' = 1` on the part `11` and a left inverse `u` of `d'` on the part `00`
with kernel the image of `t` (`ReidemeisterII.structure_equations`, a computation in the cube of
circles with the unit and counit of the Frobenius algebra).  From these identities alone,
`X₁`, `X₂`, `X₃` are stable under `d'`, every chain is uniquely a sum of elements of the three,
and `u` and `t` contract `X₂` and `X₃` (`ReidemeisterII.exists_splitting`); all maps are
homogeneous, which gives the graded statements.  The chains of `D` are the part `01` by
`KhovanovB.resolveIncl`; on this part `d'` is the sum of minus the differential of `D` and of a
map `δ` into the part `11`, which is the component `κ` of `d'` at `a`
(`KhovanovB.differentialComponent_eq_of_differential_eq`).  So `z ↦ ι₀₁ z - t (κ (ι₀₁ z))`
anticommutes with the differentials and is a bijection onto `X₁`; it raises the height and the
degree by one, which the orientation compensates because the two crossings of a bigon have
opposite signs (`KhovanovB.card_sign_bigon`). -/
theorem homology_reidemeisterII_proved (R : Type u) [CommRing R] (D' : PD)
    (a b : Fin D'.numCrossings × ZMod 4) (hab : D'.edge (a.1, a.2 + 1) = b)
    (hba : D'.edge (b.1, b.2 + 1) = a) (hoa : D'.isOver a = true) (hob : D'.isOver b = false)
    (hb : (b.1 : ℕ) = 0) (ha : (a.1 : ℕ) = 1)
    (a' : Fin (D'.resolve b.1 true).numCrossings) (ha' : (a' : ℕ) = 0)
    (o' : D'.Orientation) (o : ((D'.resolve b.1 true).resolve a' false).Orientation)
    (ho : ∀ (k : Fin ((D'.resolve b.1 true).resolve a' false).numCrossings)
      (k' : Fin D'.numCrossings) (r : ZMod 4), (k' : ℕ) = k + 2 →
      o.out ((k, r) : Fin _ × ZMod 4) = o'.out ((k', r) : Fin _ × ZMod 4))
    (m : Bool × Bool)
    (hm : PD.IsOrientedReidemeisterMove (.inr (.inl m))
      ⟨(D'.resolve b.1 true).resolve a' false, o⟩ ⟨D', o'⟩)
    (ι₀₀ : (EnhancedState ((D'.resolve b.1 false).resolve a' false) → R) →ₗ[R]
      (EnhancedState D' → R))
    (h₀₀ : ι₀₀ = resolveIncl R D' b.1 false ∘ₗ resolveIncl R (D'.resolve b.1 false) a' false)
    (ι₀₁ : (EnhancedState ((D'.resolve b.1 true).resolve a' false) → R) →ₗ[R]
      (EnhancedState D' → R))
    (h₀₁ : ι₀₁ = resolveIncl R D' b.1 true ∘ₗ resolveIncl R (D'.resolve b.1 true) a' false)
    (ι₁₁ : (EnhancedState ((D'.resolve b.1 true).resolve a' true) → R) →ₗ[R]
      (EnhancedState D' → R))
    (h₁₁ : ι₁₁ = resolveIncl R D' b.1 true ∘ₗ resolveIncl R (D'.resolve b.1 true) a' true)
    (d' κ t : (EnhancedState D' → R) →ₗ[R] (EnhancedState D' → R))
    (hd' : d' = differential R D') (hκ : κ = differentialComponent R D' a.1)
    (ht : t = splitOff R D' b.1 a false) :
    ∃ X₁ X₂ X₃ : Submodule R (EnhancedState D' → R),
      X₁ = LinearMap.range (ι₀₁ - t ∘ₗ κ ∘ₗ ι₀₁) ∧
      X₂ = LinearMap.range ι₀₀ ⊔ (LinearMap.range ι₀₀).map d' ∧
      X₃ = LinearMap.range ι₁₁ ⊔ (LinearMap.range ι₁₁).map t ∧
      (∀ k : Fin 3, ![X₁, X₂, X₃] k ≤ (![X₁, X₂, X₃] k).comap d' ∧
        ![X₁, X₂, X₃] k = ⨆ p : ℤ × ℤ, ![X₁, X₂, X₃] k ⊓ bracketPiece R D' p.1 p.2) ∧
      DirectSum.IsInternal ![X₁, X₂, X₃] ∧
      (∀ i j : ℤ, ∀ x ∈ X₂ ⊓ bracketPiece R D' i j, d' x = 0 →
        ∃ y ∈ X₂ ⊓ bracketPiece R D' (i - 1) j, d' y = x) ∧
      (∀ i j : ℤ, ∀ x ∈ X₃ ⊓ bracketPiece R D' i j, d' x = 0 →
        ∃ y ∈ X₃ ⊓ bracketPiece R D' (i - 1) j, d' y = x) ∧
      ∀ i j : ℤ, ∃ e : homology R ((D'.resolve b.1 true).resolve a' false) o i j ≃ₗ[R]
          homology R D' o' i j,
        ∀ z : ↥(LinearMap.ker (differential R ((D'.resolve b.1 true).resolve a' false)) ⊓
            bracketPiece R ((D'.resolve b.1 true).resolve a' false) _ _),
          ∃ h, e (Submodule.Quotient.mk z) = Submodule.Quotient.mk
            ⟨(i.negOnePow : ℤ) • (ι₀₁ z.1 - t (κ (ι₀₁ z.1))), h⟩ := by
  -- the move is described by `a` and `b`; the hypothesis `hm` itself is not needed
  have _ := hm
  have hD' := D'.isPlanar
  subst h₀₀ h₀₁ h₁₁ hd' hκ ht
  have hab' : D'.edge (D'.rot a) = b := hab
  have hba' : D'.edge (D'.rot b) = a := hba
  have hne : a.1 ≠ b.1 := fun h => by
    have := congrArg Fin.val h
    omega
  obtain ⟨hp, hd, htm, hu⟩ :=
    structure_equations_differential (R := R) hD' hab' hba' hoa hob hb ha
  have hg := fun j => isGraded_bracketPiece (R := R) hD' hab' hba' hoa hob hb ha j
  have hskip : PD.skip b.1 a' = a.1 :=
    Fin.ext ((skip_val_of_eq_zero b.1 a' hb).trans (by omega))
  have hMS := isMergeSplit_of_isPlanar hD'
  obtain ⟨δ, X₁, X₂, X₃, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ :=
    exists_splitting hp hd htm hu (fun i j => bracketPiece R D' i j) iSup_bracketPiece hg
      (splitOff R D' b.1 a false) (fun y => splitOff_conj_part hab' hba' hoa hob hne y)
      (resolveIncl R D' b.1 false ∘ₗ resolveIncl R (D'.resolve b.1 false) a' false)
      (resolveIncl R D' b.1 true ∘ₗ resolveIncl R (D'.resolve b.1 true) a' false)
      (resolveIncl R D' b.1 true ∘ₗ resolveIncl R (D'.resolve b.1 true) a' true)
      (range_resolveIncl_comp a.1 hskip) (range_resolveIncl_comp a.1 hskip)
      (range_resolveIncl_comp a.1 hskip)
      ((resolveIncl_injective R).comp (resolveIncl_injective R))
      ((resolveIncl_injective R).comp (resolveIncl_injective R))
      (differential R ((D'.resolve b.1 true).resolve a' false))
      (fun z => part_differential_resolveIncl_comp hMS
        (fun k' => Fin.le_def.2 (by rw [hb]; exact Nat.zero_le _)) a'
        (fun k' => Fin.le_def.2 (by rw [ha']; exact Nat.zero_le _)) a.1 hskip z)
      (fun i j => bracketPiece R ((D'.resolve b.1 true).resolve a' false) i j)
      (fun i j z => by
        have := resolveIncl_comp_mem_bracketPiece_iff (R := R) (c := b.1) a' z (i - 1) j
        rwa [sub_add_cancel] at this)
  -- on the part `01` the component of the differential at `a` is `δ`
  have hκ : ∀ z, differentialComponent R D' a.1
      ((resolveIncl R D' b.1 true ∘ₗ resolveIncl R (D'.resolve b.1 true) a' false) z) =
        (resolveIncl R D' b.1 true ∘ₗ resolveIncl R (D'.resolve b.1 true) a' true) (δ z) := by
    intro z
    refine differentialComponent_eq_of_differential_eq R (fun S hS => ?_) (fun S hS => ?_)
      (fun S hS => ?_) (add_sub_cancel _ _).symm
    · exact hskip ▸ (mem_range_resolveIncl_comp.1 ⟨z, rfl⟩ S hS).2
    · exact hskip ▸ (mem_range_resolveIncl_comp.1 ⟨δ z, rfl⟩ S hS).2
    · exact hskip ▸ (mem_range_resolveIncl_comp.1 (c1 z) S hS).2
  have hX₁ : (resolveIncl R D' b.1 true ∘ₗ resolveIncl R (D'.resolve b.1 true) a' false) -
      splitOff R D' b.1 a false ∘ₗ differentialComponent R D' a.1 ∘ₗ
        (resolveIncl R D' b.1 true ∘ₗ resolveIncl R (D'.resolve b.1 true) a' false) =
      (resolveIncl R D' b.1 true ∘ₗ resolveIncl R (D'.resolve b.1 true) a' false) -
        splitOff R D' b.1 a false ∘ₗ
          (resolveIncl R D' b.1 true ∘ₗ resolveIncl R (D'.resolve b.1 true) a' true) ∘ₗ δ :=
    LinearMap.ext fun z => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply]
      exact congrArg _ (congrArg _ (hκ z))
  refine ⟨X₁, X₂, X₃, c2.trans (congrArg LinearMap.range hX₁.symm), c3, c4, c5, c6, c7, c8,
    fun i j => ?_⟩
  have hneg := card_sign_bigon hab' hba' hoa hob hb ha a' ha' o' o ho (-1) (Or.inr rfl)
  have hpos := card_sign_bigon hab' hba' hoa hob hb ha a' ha' o' o ho 1 (Or.inl rfl)
  have key : ∀ I J I' J' : ℤ, I = I' - 1 → J' = J + 1 →
      ∃ e : bracketHomology R ((D'.resolve b.1 true).resolve a' false) I J ≃ₗ[R]
          bracketHomology R D' I' J',
        ∀ z : ↥(LinearMap.ker (differential R ((D'.resolve b.1 true).resolve a' false)) ⊓
            bracketPiece R ((D'.resolve b.1 true).resolve a' false) I J),
          ∃ h, e (Submodule.Quotient.mk z) = Submodule.Quotient.mk
            ⟨(i.negOnePow : ℤ) •
              ((resolveIncl R D' b.1 true ∘ₗ resolveIncl R (D'.resolve b.1 true) a' false) z.1 -
                splitOff R D' b.1 a false
                  (differentialComponent R D' a.1
                    ((resolveIncl R D' b.1 true ∘ₗ
                      resolveIncl R (D'.resolve b.1 true) a' false) z.1))), h⟩ := by
    rintro I J I' J' rfl rfl
    obtain ⟨e, he⟩ := c9 (Units.map ((Int.castRingHom R : ℤ →+* R) : ℤ →* R) i.negOnePow) I' J
    refine ⟨e, fun z => ?_⟩
    obtain ⟨h, hz⟩ := he z
    revert h hz
    rw [← hκ z.1]
    intro h hz
    have hx : ∀ x : EnhancedState D' → R,
        ((Units.map ((Int.castRingHom R : ℤ →+* R) : ℤ →* R) i.negOnePow : Rˣ) : R) • x =
          (i.negOnePow : ℤ) • x := fun x => Int.cast_smul_eq_zsmul R _ x
    exact ⟨hx _ ▸ h, hz.trans (congrArg Submodule.Quotient.mk (Subtype.ext (hx _)))⟩
  exact key _ _ _ _ (by rw [hneg]; push_cast; ring) (by rw [hneg, hpos]; push_cast; ring)

end KhovanovB
