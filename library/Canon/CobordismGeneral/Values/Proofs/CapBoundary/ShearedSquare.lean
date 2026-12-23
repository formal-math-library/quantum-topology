import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedCorner

/-!
# The sheared cap on the square of the corner

On the square of the corner times the cube the intervals of the round cap are those of the cap,
so there a sheared cap is the sheared box.

## Main results

* `CobordismGeneral.Values.cutFaceGrid_square`: the intervals.
* `CobordismGeneral.Values.shearedFamily_square`: the sheared cap there.
-/

open CategoryTheory Simplicial Opposite Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index pairIndex cornerVertices vertexMap)
open CobordismGeneral.Generation (cubePairIndex cubeCorner cubeBox cubeIndex prefixIndex)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ} {a : SimplexCategory}

/-- A face map on one label keeps it. -/
theorem toFun_faceHom_refl {N : ℕ} {k q : Fin N → SimplexCategory}
    (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((k i).len + 1)) :
    (Bridge.toCanonGamma.map (Local.faceHom v (Function.Embedding.refl (Fin 1))).1).toFun =
      some := funext fun γ ↦ by
  obtain rfl : γ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  change finSuccEquiv 1 (Function.extend (fun i ↦ ((Function.Embedding.refl (Fin 1)) i).succ)
    Fin.succ (fun _ ↦ (0 : Fin 2)) (Fin.succ (0 : Fin 1))) = _
  exact (congrArg (finSuccEquiv 1) ((Fin.succ_injective 1).extend_apply Fin.succ
    (fun _ ↦ (0 : Fin 2)) (0 : Fin 1))).trans (finSuccEquiv_succ (0 : Fin 1))

/-- The square of the corner times the cube, as a map of indices. -/
abbrev squareHom (j : ℕ) : Index.mk 1 (cubePairIndex j) ⟶ Index.mk 1 (cubeIndex (j + 2)) :=
  Local.faceHom (q := cubeIndex (j + 2)) (cubeBox j cornerVertices)
    (Function.Embedding.refl (Fin 1))

/-- **On the square the intervals of the round cap are those of the cap.** -/
theorem cutFaceGrid_square (i : Fin (j + 2)) (x : Fin 2) (s : TopologicalSimplex a.len) :
    (cutFaceGrid (squareHom j) a i).lo x s = capLo i x ∧
      (cutFaceGrid (squareHom j) a i).hi x s = capLo i x + 1 := by
  change (cornerCutGrid j a.len i).lo (cubeBox j cornerVertices i x)
      (TopologicalSimplex.map (𝟙 a) s) = _ ∧
    (cornerCutGrid j a.len i).hi (cubeBox j cornerVertices i x)
      (TopologicalSimplex.map (𝟙 a) s) = _
  generalize TopologicalSimplex.map (𝟙 a) s = t
  by_cases hi : (i : ℕ) < j
  · obtain ⟨i', rfl⟩ : ∃ i' : Fin (j + 1), i = i'.castSucc :=
      ⟨⟨i, hi.trans (Nat.lt_succ_self j)⟩, rfl⟩
    obtain ⟨h₁, h₂⟩ := prefixGrid_side roundGrid j i'.castSucc hi
      (cubeBox j cornerVertices i'.castSucc x) (1 : unitInterval)
    rw [sideVertex_cubeBox cornerVertices j i'.castSucc hi x] at h₁ h₂
    change (if ((i'.castSucc : Fin (j + 2)) : ℕ) < j then _ else _) = _ ∧
      (if ((i'.castSucc : Fin (j + 2)) : ℕ) < j then _ else _) = _
    rw [if_pos hi, if_pos hi]
    simp only [ContinuousMap.const_apply, h₁, h₂, capLo, Fin.lastCases_castSucc]
    fin_cases x <;> norm_num [squeezeFactor]
  · obtain ⟨r, hr⟩ : ∃ r : Fin 2, (i : ℕ) = j + r := by
      rcases Nat.lt_or_ge (i : ℕ) (j + 1) with h | h
      · exact ⟨0, by simp; omega⟩
      · exact ⟨1, by have := i.isLt; simp; omega⟩
    obtain ⟨e₁, e₂⟩ := cubeSqueezeGrid_of_le (E := roundGrid) (c := ContinuousMap.id unitInterval)
      (show j ≤ (i : ℕ) by omega) (cubeBox j cornerVertices i x)
    obtain ⟨f₁, f₂⟩ :=
      Generation.prefixGrid_cubeBox_last (D := roundGrid) cornerVertices j i r hr x
    change (cubeSqueezeGrid _ _ j).lo _ _ (1 : unitInterval) = _ ∧
      (cubeSqueezeGrid _ _ j).hi _ _ (1 : unitInterval) = _
    rw [e₁, e₂, f₁, f₂]
    change roundLo ((1 : unitInterval) : ℝ) r (cornerVertices r x) = _ ∧
      roundHi ((1 : unitInterval) : ℝ) r (cornerVertices r x) = _
    rw [Set.Icc.coe_one]
    fin_cases r
    · obtain rfl : i = (Fin.last j).castSucc := Fin.ext (by simpa using hr)
      simp only [capLo, Fin.lastCases_castSucc]
      change roundLo 1 0 (cornerVertices 0 x) = _ ∧ roundHi 1 0 (cornerVertices 0 x) = _
      rw [show cornerVertices 0 x = (![1, 3] : Fin 2 → Fin 4) x by fin_cases x <;> rfl]
      fin_cases x <;> norm_num [roundLo, roundHi]
      exact ⟨rfl, rfl⟩
    · obtain rfl : i = Fin.last (j + 1) := Fin.ext (by simpa using hr)
      simp only [capLo, Fin.lastCases_last]
      change roundLo 1 1 (cornerVertices 1 x) = _ ∧ roundHi 1 1 (cornerVertices 1 x) = _
      rw [show cornerVertices 1 x = (![0, 1] : Fin 2 → Fin 3) x by fin_cases x <;> rfl]
      fin_cases x <;> norm_num [roundLo, roundHi]

variable {D : FieldType (j + 2)}

/-- **On the square a sheared cap is the sheared box.** -/
theorem shearedFamily_square (hz : Local.face (squareHom j) ∈ cubeCorner j)
    (τ : StructuredFamily (fieldStructure D) 1 (boxLen (j + 1)) a) (h : IsCapLike τ.family) :
    shearedFamily (squareHom j) hz τ h = shearBox τ h := by
  have e : τ.reindex (Bridge.toCanonGamma.map (squareHom j).1).toFun (fun _ ↦ OrderHom.id) (𝟙 a) =
      τ := by
    rw [show (Bridge.toCanonGamma.map (squareHom j).1).toFun = some from toFun_faceHom_refl _]
    exact StructuredFamily.reindex_id τ
  refine liftStructured_congr e (funext fun i ↦ IntervalFamily.ext ?_ ?_) rfl _ _
  · exact funext fun x ↦ funext fun s ↦
      (cutFaceGrid_square i x s).1.trans (h.lo_eq i x s).symm
  · exact funext fun x ↦ funext fun s ↦
      (cutFaceGrid_square i x s).2.trans (h.hi_eq i x s).symm

end CobordismGeneral.Values
