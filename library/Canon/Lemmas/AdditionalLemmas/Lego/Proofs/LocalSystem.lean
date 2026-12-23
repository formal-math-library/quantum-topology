/-
The complex of moves of a surface from the complexes of moves of small surfaces.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.IsotopyLift
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Squares

/-!
# Walks inside pieces form a local system

## Main results

* `AdditionalLemmas.Lego.isLocalSystem_insideWalk`: the local system.
* `AdditionalLemmas.Lego.exists_chain_insideWalk`: markings of one class.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {g n : ℕ}

/-- **The local system.**  If the small complexes are simply connected, walks inside pieces behave
as the reduction asks. -/
theorem isLocalSystem_insideWalk (hsmall : ∀ {h b}, IsSmallType h b → IsSimplyConnectedType h b)
    (hS : IsOfType S g n 0) :
    IsLocalSystem (X := X) (relatorCells X) cls fun W M N => {p | InsideWalk W M N p} where
  nil_mem _ M := .nil M
  append_mem := .append
  mono _ _ h _ hp := hp.mono h
  nonempty hV h := exists_insideWalk hS hV h
  homotopic hW h _ hp _ hq := by
    obtain ⟨_, _, hs, hT⟩ := exists_isSmallType h.1 hW
    exact hp.homotopic (hsmall hs) hS hT h hq
  square hU hV hd h₁ h₁' h₂ h₂' := exists_square hS hU hV hd h₁ h₁' h₂ h₂'

/-- **Constant walks.**  An isotopy which moves only points of a place of moves leads from a
standard marking to its image by a constant walk inside this place. -/
theorem exists_insideWalk_nil (hS : IsOfType S g n 0) {V : Set S} (hV : Marking.IsMovePiece V)
    {M N : StandardMarking X} (hM : M.1.IsAdapted V) {f : S ≃ₜ S}
    (hf : Homeomorph.IsotopicThrough (Homeomorph.fixing Vᶜ) f 1) (hN : Marking.IsImage f M.1 N.1) :
    ∃ e : cls M = cls N, InsideWalk V M N (Walk.nil.copy rfl e) := by
  obtain ⟨Y, _, _, _, Z, π, hπ, -⟩ := exists_isInnerModel hS hM
  have := Z.t2Space
  obtain ⟨R, hR, hRM⟩ := hπ.exists_push_eq (agreeOutside_refl hM) M.2
  obtain ⟨R', hcls, hRN, hstd⟩ := exists_toClass_eq hπ hf (R := R) (N := N.1) (by rwa [hRM])
  have e' : cls ⟨R, hR⟩ = cls ⟨R', hstd hR⟩ := Subtype.ext hcls.symm
  have hM' : pushStd hπ M.2 ⟨R, hR⟩ = M := Subtype.ext hRM
  have hN' : pushStd hπ M.2 ⟨R', hstd hR⟩ = N := Subtype.ext hRN
  have e : cls M = cls N := by
    rw [← hM', ← hN']
    exact congrArg (pushClass hπ M.2) e'
  refine ⟨e, .of_runsThrough Subset.rfl hV hπ M.2 (Walk.nil.copy rfl e') hM' hN' ?_⟩
  rw [Walk.support_copy, Walk.support_nil, List.map_singleton,
    show pushClass hπ M.2 (cls ⟨R, hR⟩) = cls M from congrArg cls hM']
  exact (RunsThrough.nil _).copy rfl _

/-- **Markings of one class** are joined by constant walks inside places of moves. -/
theorem exists_chain_insideWalk (hS : IsOfType S g n 0) {A B : StandardMarking X}
    (h : cls A = cls B) :
    Relation.ReflTransGen (fun A B : StandardMarking X => ∃ (e : cls A = cls B) (V : Set S),
      Marking.IsMovePiece V ∧ Marking.AgreeOutside V A.1 B.1 ∧
        InsideWalk V A B (Walk.nil.copy rfl e)) A B := by
  obtain ⟨M, hM⟩ := A
  obtain ⟨N, hN⟩ := B
  have hchain := exists_chain_isDiscStep hS (congrArg Subtype.val h)
  clear h
  change Relation.ReflTransGen IsDiscStep M N at hchain
  suffices key : ∃ hN, Relation.ReflTransGen (fun A B : StandardMarking X =>
      ∃ (e : cls A = cls B) (V : Set S), Marking.IsMovePiece V ∧ Marking.AgreeOutside V A.1 B.1 ∧
        InsideWalk V A B (Walk.nil.copy rfl e)) ⟨M, hM⟩ ⟨N, hN⟩ from key.2
  clear hN
  induction hchain with
  | refl => exact ⟨hM, .refl⟩
  | @tail P N _ hPN ih =>
    obtain ⟨hP, ih⟩ := ih
    obtain ⟨V, hV, hag, f, hf, hf', hfN⟩ := hPN.exists_isMovePiece (isPieceCount X)
    have hN : N.IsStandard := eq_imageMarking ⟨f, mem_homeoGroup_of_isotopic hf'⟩ hfN ▸
      isStandard_imageMarking _ hP
    obtain ⟨e, he⟩ := exists_insideWalk_nil (M := ⟨P, hP⟩) (N := ⟨N, hN⟩) hS hV hag.1 hf hfN
    exact ⟨hN, ih.tail ⟨e, V, hV, hag, he⟩⟩

end AdditionalLemmas.Lego
