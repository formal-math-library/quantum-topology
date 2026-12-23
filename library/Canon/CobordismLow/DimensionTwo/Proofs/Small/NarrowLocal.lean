import Canon.CobordismLow.DimensionTwo.Proofs.Small.Local
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Narrow

/-!
# Narrow bordisms are local in a class with allowed neighbourhoods

Let each point of a thin member of a class have a neighbourhood which is allowed by a property of
parts.  By compactness the pieces of the member over small boxes are narrow, so the narrow
bordisms, when they lie in the class with all stages over them, include locally in it.

## Main results

* `CobordismLow.Tower.exists_size_containsPieces_of_allowed`: small boxes of one thin member.
* `CobordismLow.Tower.isLocal_narrowSub`: the locality.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismLow.Tower

open Opens (fieldBord)
open Stage (stageTower IsPiece)

variable {n m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory} {D : FieldType n}

/-- Inside the closed span of a trimmed family its pieces are those of the family. -/
theorem containsPieces_of_trim {Y : Local.Sub (fieldBord D)}
    {σ : StructuredFamily (fieldStructure D) m k a} (r : Scale a.len) {L H : Fin n → ℝ}
    (hL : ∀ j s, (trimGrid r σ.family.intervals j).lo 0 s ≤ L j)
    (hH : ∀ j s, H j ≤ (trimGrid r σ.family.intervals j).hi (Fin.last _) s)
    (h : ContainsPieces Y 0 (trim r σ) L H) : ContainsPieces Y 0 σ L H := by
  intro d' L' τ c hτ hin
  let τs : StructuredFamily (fieldStructure D) _ _ _ := τ
  have hmem : ∀ p ∈ τs.family.total, (p.1, c p.2) ∈ (trim r σ).family.total := fun p hp ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (hτ.mem_total p hp)
    have hb := τs.family.isBordismFamily_total.mem_box p hp
    refine mem_iUnion.2 ⟨β, mem_trim_part_iff.2 ⟨fun j ↦ ⟨?_, ?_⟩, hβ⟩⟩
    · exact ((hL j (c p.2)).trans (hin j (Nat.zero_le _) p.2).1).trans_lt (hb j).1
    · exact (hb j).2.trans_le ((hin j (Nat.zero_le _) p.2).2.trans (hH j (c p.2)))
  refine h τ c
    { mem_total := hmem
      eventually := fun p hp ↦ (hτ.eventually p hp).mono fun q hq hq' ↦
        hq ((isPiece_trim r σ).mem_total _ hq')
      value_eq := fun p hp ↦ (hτ.value_eq p hp).trans
        ((isPiece_trim r σ).value_eq _ (hmem p hp)).symm
      pullback := fun j hj ↦ absurd hj (Nat.not_lt_zero _)
      span := fun j s ↦ ⟨(hL j (c s)).trans (hin j (Nat.zero_le _) s).1,
        (hin j (Nat.zero_le _) s).2.trans (hH j (c s))⟩ } hin

variable {G : PartProperty D} (hG : IsPartProperty G)

/-- **Small boxes of a thin member.** When each point of a member at one parameter over its box
trimmed by one half has an allowed neighbourhood and its fibres over the times there are totally
disconnected, its pieces over small boxes there are narrow. -/
theorem exists_size_containsPieces_of_allowed {d : Local.Index n}
    (y : ((fieldBord D).obj d) _⦋0⦌) {lo hi : Fin n → ℝ}
    (hlo : lo = fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0 (stdSimplex.vertex 0))
    (hhi : hi = fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
        (stdSimplex.vertex 0))
    (hthin : Generic.IsThinOver (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0) lo hi)
    (hW : ∀ e ∈ Generic.memberOver (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0) lo hi,
        ∃ W : Set (Point n 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧
          G (y : StructuredFamily (fieldStructure D) _ _ _) W) :
    ∃ δ > 0, ∀ L H : Fin n → ℝ, (∀ i, H i - L i ≤ δ) → lo ≤ L → H ≤ hi →
      ContainsPieces (narrowSub hG) 0 (y : StructuredFamily (fieldStructure D) _ _ _) L H := by
  have hsub : Subsingleton (Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  subst hlo hhi
  let y' : StructuredFamily (fieldStructure D) _ _ ⦋0⦌ := y
  let s₀ : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  let T := Generic.memberOver y'.family s₀
    (fun j ↦ (trimGrid (halfScale 0) y'.family.intervals j).lo 0 s₀)
    (fun j ↦ (trimGrid (halfScale 0) y'.family.intervals j).hi (Fin.last _) s₀)
  have : CompactSpace ↥T := isCompact_iff_compactSpace.1 <|
    isCompact_memberOver y'.family s₀ (halfScale 0) fun _ ↦ show (1 / 2 : ℝ) < 1 by norm_num
  let σ : StructuredFamily (fieldStructure D) _ _ ⦋0⦌ := trim (halfScale 0) y'
  have hT : ∀ p : σ.family.total, p.1.1 ∈ T := fun ⟨⟨e, s⟩, hp⟩ ↦ by
    obtain rfl := Subsingleton.elim s s₀
    have hb := σ.family.isBordismFamily_total.mem_box _ hp
    exact ⟨(isPiece_trim _ y').mem_total _ hp, fun j ↦ (hb j).1.le, fun j ↦ (hb j).2.le⟩
  choose W hWo hmem hGW using hW
  obtain ⟨δ, hδ, h⟩ := exists_size_containsPieces_narrowSub hG (σ := σ) (X := ↥T)
    (t := fun e ↦ e.1.2) continuous_subtype_val.snd (fun v S hS hpre e he e' he' ↦
      Subtype.ext <| hthin.isTotallyDisconnected v (Subtype.val '' S)
        (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z.2, hS hz⟩)
        (hpre.image _ continuous_subtype_val.continuousOn) ⟨e, he, rfl⟩ ⟨e', he', rfl⟩)
    (fun p ↦ ⟨p.1.1, hT p⟩) ((continuous_subtype_val.fst).subtype_mk _) (fun _ ↦ rfl)
    (fun z ↦ {e | (((e : ↥T).1, s₀) : Point n 0) ∈ W z.1 z.2})
    (fun z ↦ (fun q : Point n 0 ↦ ((q.1, ContinuousMap.id _ q.2) : Point n 0)) ⁻¹' W z.1 z.2)
    (fun z ↦ (hWo z.1 z.2).preimage (continuous_subtype_val.prodMk continuous_const))
    (fun z ↦ hmem z.1 z.2)
    (fun z ↦ (hWo z.1 z.2).preimage (continuous_fst.prodMk continuous_snd))
    (fun z p hp ↦ by
      change (p.1.1, p.1.2) ∈ W z.1 z.2
      rw [Subsingleton.elim p.1.2 s₀]
      exact hp)
    fun z ↦ hG.piece (isPiece_trim _ y') _ (hGW z.1 z.2)
  refine ⟨δ, hδ, fun L H hLH hL hH ↦ containsPieces_of_trim (halfScale 0)
    (fun j s ↦ ?_) (fun j s ↦ ?_) (h L H hLH)⟩
  · rw [Subsingleton.elim s s₀]
    exact hL j
  · rw [Subsingleton.elim s s₀]
    exact hH j

/-- **Narrow bordisms are local.** The narrow bordisms include locally in a class with margins
which contains all stages over them, when each point of a thin member of the class has an allowed
neighbourhood. -/
theorem isLocal_narrowSub {Z : Local.Sub (fieldBord D)} (hZ : Stage.IsHereditary Z 0)
    (hZloc : IsLocalInParameter Z) (hZmargin : HasMargin Z)
    (hstages : stageTower (narrowSub hG) n ≤ Z) (hle : narrowSub hG ≤ Z)
    (hallowed : ∀ {d : Local.Index n} (y : ((fieldBord D).obj d) _⦋0⦌), Z.Mem y →
      ∀ e : Bordism.Ambient n,
        (e, stdSimplex.vertex 0) ∈
            (StructuredFamily.family (y : StructuredFamily (fieldStructure D) _ _ _)).total →
          ∃ W : Set (Point n 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧
            G (y : StructuredFamily (fieldStructure D) _ _ _) W) :
    Local.IsLocal (Local.Sub.homOfLE hle) :=
  isLocal_homOfLE_of_small (isHereditary_narrowSub hG) (isLocalInParameter_narrowSub hG)
    (hasWindowMargin_narrowSub hG) hZ hZloc hZmargin hstages hle fun y hy _ _ hlo hhi hthin ↦
      exists_size_containsPieces_of_allowed hG y hlo hhi hthin fun e he ↦ hallowed y hy e he.1

end CobordismLow.Tower
