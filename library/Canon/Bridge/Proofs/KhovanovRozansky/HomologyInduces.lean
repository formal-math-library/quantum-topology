import Canon.Bridge.Proofs.KhovanovRozansky.HomologyTotal
import Canon.Bridge.Proofs.KhovanovRozansky.MarkedChainMaps

/-!
# The induced maps along a translated matching

A map that a chain map of translated marked cubes induces on the homology of the translated codes
is, between the isomorphisms of the homologies, induced up to sign by the transferred map.

## Main results

* `Canon.Bridge.KhovanovRozansky.isCycle_transferMap`: cycles go to cycles.
* `Canon.Bridge.KhovanovRozansky.induces_transferMap`: the transfer of induced maps.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open DirectSum
open _root_.KhovanovRozansky (DiscMatching Represents linkHomology)
open Canon.LinkHomology.KhovanovRozansky (DiagramMatching GradedMap resolutionParity complexCycles
  homologyFamily)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ}
  {m : _root_.KhovanovRozansky.LinkMarking X} {m' : _root_.KhovanovRozansky.LinkMarking Y}
  {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
  {h₁ h₂ h₃ h₄ h₅} {p : ZMod 2} {q : ℤ}
  {f : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain}

/-- The map of a chain map of translated cubes takes cycles to cycles, in each parity. -/
theorem isCycle_transferMap
    (hf : DiagramMatching.IsChainMap (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ n p q f)
    {ε : ZMod 2} {i j : ℤ} {v : m.Chain n} (h : m.IsCycle n ε i j v) :
    m'.IsCycle n (ε + p) i (j + q) (transferMap n h₁ h₂ f v) := by
  obtain ⟨hpart, h0, u, hu⟩ := (isCycle_iff n h₁ ε i j v).1 h
  obtain ⟨-, hhom, hD, K, -, -, hK⟩ := id hf
  refine (isCycle_iff n h₂ _ _ _ _).2 ?_
  erw [chainEquiv_transferMap]
  refine ⟨?_, ?_, ?_⟩
  · have := hhom ε i j hpart
    rwa [add_zero] at this
  · exact (LinearMap.congr_fun hD _).trans
      ((congrArg (fun w => (-1 : ℚ) ^ p.val • f w) h0).trans (by rw [map_zero, smul_zero]))
  · have e : (toLinkMarking Y.2 m').edgeDifferential n (f (chainEquiv m n h₁ v)) -
        f ((toLinkMarking X.2 m).edgeDifferential n (chainEquiv m n h₁ v)) =
      (toLinkMarking Y.2 m').totalDifferential n (K (chainEquiv m n h₁ v)) +
        (-1 : ℚ) ^ p.val • K ((toLinkMarking X.2 m).totalDifferential n (chainEquiv m n h₁ v)) :=
      LinearMap.congr_fun hK _
    rw [h0, map_zero, smul_zero, add_zero, ← hu,
      DiagramMatching.IsChainMap.apply_totalDifferential hf u] at e
    rw [sub_eq_iff_eq_add.1 e, ← map_add]
    exact ⟨_, rfl⟩

/-- A class represented in the parity that the circles do not have is zero. -/
theorem eq_zero_of_represents {ε : ZMod 2} (hε : ε ≠ resolutionParity (X.1.toLinkDiagram X.2))
    {i j : ℤ} {v : (_root_.KhovanovRozansky.minimalMarking X).Chain n}
    {z : linkHomology n X.1 X.2 i j} (hz : Represents n X ε i j v z) : z = 0 := by
  obtain ⟨k, L, hL⟩ := X.1.exists_isDiagramOf X.2
  have := subsingleton_homology_linkComplex n hL hε i j
  obtain ⟨hx, c, -, rfl⟩ := hz
  rw [Subsingleton.elim (((_root_.KhovanovRozansky.linkComplex n X.1 X.2 ε j).homologyπ i).hom c) 0,
    map_zero]

/-- A map induced by a chain map of translated cubes is, between the isomorphisms of homologies and
up to sign, induced by the transferred map. -/
theorem induces_transferMap
    (hf : DiagramMatching.IsChainMap (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ n p q f)
    (hp : resolutionParity (X.1.toLinkDiagram X.2) + p =
      resolutionParity (Y.1.toLinkDiagram Y.2))
    {φ : GradedMap n (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}
    (hφ : DiagramMatching.Induces
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ n q f φ) :
    (discMatching m m' σ τ α).Induces n p 0 q (transferMap n h₁ h₂ f)
      (((closingSign m : ℚ) * closingSign m') •
        ((totalEquiv n Y).toLinearMap ∘ₗ φ.total ∘ₗ (totalEquiv n X).symm.toLinearMap)) := by
  refine DiscMatching.induces_zero_iff.2
    ⟨(isInsideMap_transferMap hf).isChainMap, ?_⟩
  rintro ε i j v z ⟨ht, hd, he, hz⟩
  have hv : m.IsCycle n ε i j v := ⟨ht, hd, he⟩
  have hgv := isCycle_transferMap hf hv
  by_cases hε : ε = resolutionParity (X.1.toLinkDiagram X.2)
  swap
  · have hε' : ε + p ≠ resolutionParity (Y.1.toLinkDiagram Y.2) := fun h =>
      hε (add_right_cancel (h.trans hp.symm))
    obtain ⟨z', hz'⟩ := _root_.KhovanovRozansky.exists_represents (hgv.forget h₂)
    refine ⟨z', ?_, hz'⟩
    rw [eq_zero_of_represents hε hz, eq_zero_of_represents hε' hz', map_zero, map_zero, map_zero]
  subst hε
  rw [hp] at hgv ⊢
  refine ⟨_, ?_, exists_represents_forget h₂ hgv⟩
  have hs : ∀ μ : _root_.KhovanovRozansky.LinkMarking X,
      (closingSign μ : ℚ) * closingSign μ = 1 := fun μ => by
    rw [← Int.cast_mul, closingSign_mul_self, Int.cast_one]
  rw [hz.eq (exists_represents_forget h₁ hv)]
  set w : complexCycles n (X.1.toLinkDiagram X.2) i j :=
    ⟨_, translatedForget_mem_complexCycles n h₁ hv⟩
  set w' : complexCycles n (Y.1.toLinkDiagram Y.2) i (j + q) :=
    ⟨_, translatedForget_mem_complexCycles n h₂ hgv⟩
  have hover : (toLinkMarking X.2 m).IsCycleOver h₁ n i j (chainEquiv m n h₁ v) w := by
    obtain ⟨a, b, c⟩ := (isCycle_iff n h₁ _ i j v).1 hv
    exact ⟨a, rfl, b, c⟩
  have hval : φ i j (j + q) (Submodule.Quotient.mk w) = Submodule.Quotient.mk w' := by
    refine (hφ.apply_eq hf hp w hover).trans (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
    exact congrArg ((toLinkMarking Y.2 m').forget h₂)
      (chainEquiv_transferMap n h₁ h₂ (g := f) v).symm
  have hsymm : (totalEquiv n X).symm (lof ℚ (ℤ × ℤ)
      (fun a => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) (i, j)
        (homologyMap n X i j (Submodule.Quotient.mk w))) =
      lof ℚ (ℤ × ℤ) (homologyFamily n (X.1.toLinkDiagram X.2) ·) (i, j)
        (Submodule.Quotient.mk w) :=
    (LinearEquiv.symm_apply_eq _).2 (totalEquiv_lof n X i j _).symm
  simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hsymm]
  erw [GradedMap.total_lof φ i j (j + q) (by rw [hφ.1]) (Submodule.Quotient.mk w)]
  rw [hval]
  erw [totalEquiv_lof]
  rw [smul_smul, ← mul_assoc, hs, one_mul]

end Canon.Bridge.KhovanovRozansky
