import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.HigherCat.AdjunctionNamed
import Canon.Lemmas.HigherCat.ZeroLineSquareAdjoint

/-!
# The zero endomorphism of the identity of the unit is no counit

In the 2-category of the unit and `Z` with both directions of 2-morphisms
(`HigherCat.zeroSquareGamma`) the identity of the unit has two endomorphisms, the identity and
zero.  A triangle identity makes the counit of the trivial adjunction nonzero.

## Main results

* `CobordismProgram.zeroTarget.nonzero_iff_of_isComposite`
* `CobordismProgram.zeroTarget.not_isCounitArrow`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram.zeroTarget

variable {i : ℕ}

/-- A 2-morphism between chains of `i` 1-morphisms is nonzero between the composites from `a`
to `b`. -/
def Nonzero (u : HoArrow (zeroSquareNerve _⦋i⦌)) (a b : Fin (i + 1)) : Prop :=
  ∃ c : (zeroSquareNerve _⦋i⦌ _⦋1⦌) _⦋0⦌,
    u = HoArrow.ofEdge c ∧ (zeroSquareNerve.square c).val a b 0 1 = true

/-- An edge gives a nonzero 2-morphism exactly when its entry is `true`. -/
theorem nonzero_ofEdge_iff (c : (zeroSquareNerve _⦋i⦌ _⦋1⦌) _⦋0⦌) (a b : Fin (i + 1)) :
    Nonzero (HoArrow.ofEdge c) a b ↔ (zeroSquareNerve.square c).val a b 0 1 = true := by
  refine ⟨?_, fun h => ⟨c, rfl, h⟩⟩
  rintro ⟨c', h, h'⟩
  rwa [HoArrow.ofEdge_injective_discrete (zeroSquareRow 1 i) h]

/-- A composite is nonzero exactly when both parts are. -/
theorem nonzero_iff_of_isComposite {u v w : HoArrow (zeroSquareNerve _⦋i⦌)}
    (h : HoArrow.IsComposite u v w) (a b : Fin (i + 1)) :
    Nonzero w a b ↔ Nonzero u a b ∧ Nonzero v a b := by
  rw [HoArrow.isComposite_iff_exists_triangle
    (hasConstantPaths_discrete ((zeroSquareRow 1 i).obj (op ⦋0⦌)))] at h
  obtain ⟨t, rfl, rfl, rfl⟩ := h
  rw [nonzero_ofEdge_iff, nonzero_ofEdge_iff, nonzero_ofEdge_iff]
  have k := (zeroSquareNerve.square t).and₂ a b 0 1 2 (by decide) (by decide)
  rw [← Bool.and_eq_true]
  exact Eq.to_iff (congrArg (· = true) k.symm)

/-- An identity is nonzero where its chain is. -/
theorem nonzero_id_iff (x : (zeroSquareNerve _⦋i⦌ _⦋0⦌) _⦋0⦌) (a b : Fin (i + 1)) :
    Nonzero (HoArrow.id x) a b ↔ (zeroSquareNerve.square x).val a b 0 0 = true := by
  rw [HoArrow.id_eq_ofEdge, nonzero_ofEdge_iff]
  rfl

/-- An invertible 2-morphism out of a nonzero composite is nonzero. -/
theorem nonzero_of_isIso {u : HoArrow (zeroSquareNerve _⦋i⦌)} (hu : u.IsIso) {a b : Fin (i + 1)}
    (h : (zeroSquareNerve.square u.src).val a b 0 0 = true) : Nonzero u a b := by
  obtain ⟨⟨v, hv⟩, -⟩ := hu
  exact ((nonzero_iff_of_isComposite hv a b).1 ((nonzero_id_iff _ a b).2 h)).1

/-- A face of a nonzero 2-morphism of chains of two 1-morphisms. -/
theorem nonzero_map_δ_iff (u : HoArrow (zeroSquareNerve _⦋2⦌)) (j : Fin 3) :
    Nonzero (u.map (zeroSquareNerve.δ j)) 0 1 ↔
      Nonzero u ((SimplexCategory.δ j).toOrderHom 0) ((SimplexCategory.δ j).toOrderHom 1) := by
  obtain ⟨c, rfl⟩ := HoArrow.exists_eq_ofEdge (X := zeroSquareNerve _⦋2⦌)
    (hasConstantPaths_discrete ((zeroSquareRow 1 2).obj (op ⦋0⦌))) u
  rw [HoArrow.map_ofEdge, nonzero_ofEdge_iff, nonzero_ofEdge_iff]
  rfl

/-- The first half of a nonzero composite of 2-morphisms side by side is nonzero. -/
theorem nonzero_left (u : HoArrow (zeroSquareNerve _⦋2⦌)) (h : Nonzero u 0 2) : Nonzero u 0 1 := by
  obtain ⟨c, rfl, hc⟩ := h
  refine ⟨c, rfl, ?_⟩
  have k := (zeroSquareNerve.square c).and₁ 0 1 2 0 1 (by decide) (by decide)
  rw [hc, Bool.and_eq_true] at k
  exact k.1

/-- **The zero endomorphism of the identity is no counit** for a pair of identities of the
unit. -/
theorem not_isCounitArrow {t : ((pairLevels (zeroSquareGamma.obj (1 : ℕ)) _⦋2⦌) _⦋0⦌) _⦋0⦌}
    (ht : ∀ a b, (zeroSquareNerve.square (i := 2) (j := 0) t).val a b 0 0 = true)
    (hY : IsCompleteNFoldSegal (zeroSquareGamma.obj (1 : ℕ)))
    {e : HoArrow (pairLevels (zeroSquareGamma.obj (1 : ℕ)) _⦋1⦌)} (he : ¬ Nonzero (i := 1) e 0 1) :
    ¬ IsCounitArrow (zeroSquareGamma.obj (1 : ℕ)) hY t e := by
  rintro ⟨-, a, ω, η, ε, W, v, h, hW, hWs, hWt, hv, hqv⟩
  let φ : twoObjects (zeroSquareGamma.obj (1 : ℕ)) a ⟶ zeroSquareNerve :=
    twoObjectsFst (zeroSquareGamma.obj (1 : ℕ)) a
  have h' : UnitCounitCellOf zeroSquareNerve (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω)
      (η.map (φ.app (op ⦋1⦌))) (ε.map (φ.app (op ⦋1⦌))) :=
    (show UnitCounitCellOf (twoObjects (zeroSquareGamma.obj (1 : ℕ)) a) ω η ε from h).map φ
  obtain ⟨T, T', η', ε', lη, εl, ηr, rε, -, -, -, -, -, -, hεs, hεt, -, -, -,
    ⟨D, -, -, hD2, -, hD1⟩, -, -, -, z, hz, hz'⟩ := h'
  let ω' := ((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω
  have hWs' : W.src = triangleOf zeroSquareNerve ω' 0 1 2 :=
    hWs.trans (triangleOf_map φ ω 0 1 2).symm
  have key : ∀ a b, (zeroSquareNerve.square (i := 2) (j := 0)
      (triangleOf zeroSquareNerve ω' 0 1 2)).val a b 0 0 = true := fun a b => by
    rw [← hWs']
    exact (zeroSquareNerve.val_eq_of_isIso (e := W) hW a b).trans
      ((congrArg (fun p => (zeroSquareNerve.square (i := 2) (j := 0) p).val a b 0 0) hWt).trans
        (ht a b))
  have hε : Nonzero (ε.map (φ.app (op ⦋1⦌))) 0 1 := by
    have hz0 : Nonzero z 0 1 := ((nonzero_iff_of_isComposite hz' 0 1).1
      ((nonzero_id_iff _ 0 1).2 (key 0 1))).1
    have hr : Nonzero rε 0 1 := ((nonzero_iff_of_isComposite hz 0 1).1 hz0).2
    rw [← hD2]
    refine (nonzero_map_δ_iff D 2).2 ?_
    exact nonzero_left D ((nonzero_map_δ_iff D 1).1 (hD1.symm ▸ hr))
  have hq' : Nonzero (i := 1) (W.map ((pairLevels (zeroSquareGamma.obj (1 : ℕ))).map
      (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl).op)) 0 1 := nonzero_of_isIso (hW.map _)
    ((congrArg (fun p => (zeroSquareNerve.square (i := 1) (j := 0) p).val 0 1 0 0)
      (hqv.endpoints.1.symm.trans hεt)).trans (key 2 2))
  exact he ((nonzero_iff_of_isComposite hv 0 1).1
    ((nonzero_iff_of_isComposite hqv 0 1).2 ⟨hε, hq'⟩)).2

end CobordismProgram.zeroTarget
