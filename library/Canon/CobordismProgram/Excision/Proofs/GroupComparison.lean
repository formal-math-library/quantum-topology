import Canon.CobordismProgram.Excision.Proofs.Comparison
import Canon.CobordismProgram.Excision.Proofs.GroupLocal

/-!
# Comparison of an excisive family with one that glues up to group-local maps

Two diagrams carry families of subdiagrams indexed by the subsets of a CW complex, one excisive,
the other continuous and glued along two open sets up to group-local maps, and a map respects
them. If the map is group-local over the empty set and over the contractible sets with a section,
it is group-local over every finite subcomplex. If moreover the diagrams and their members over
the finite subcomplexes are grouplike special, it is a levelwise weak equivalence.

## Main results

* `CobordismProgram.Excision.isGroupLocal_restrictMap_cellUnion`
* `CobordismProgram.Excision.isWeakEquivalence_app_of_isExcisive`
-/

open CategoryTheory Simplicial Opposite Set Topology HigherCat CobordismLow
open Topology.RelCWComplex (cell)

namespace CobordismProgram.Excision

variable {N : ℕ} {G P X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace P]
  [TopologicalSpace X] [MulAction G P] [IsTopologicalGroup G] [T2Space X]
  [CWComplex (univ : Set X)] {π : P → X} {F F' : Local.Diagram N} {φ : F ⟶ F'}
  {a : Set X → Local.Sub F} {b : Set X → Local.Sub F'}

/-- The map is group-local over every finite subcomplex. -/
theorem isGroupLocal_restrictMap_cellUnion (h : IsPrincipalBundle G π)
    (ha : IsExcisive G π a) (hb : IsContinuousFamily G π b)
    (hcover : ∀ T U V : Set X, IsOpen U → IsOpen V → T ⊆ U ∪ V →
      ∀ hle : Local.Sub.union (b (U ∩ T)) (b (V ∩ T)) ≤ b T,
        IsGroupLocal (Local.Sub.homOfLE hle))
    (hφ : ∀ T, Local.Sub.MapsInto φ (a T) (b T))
    (hempty : IsGroupLocal (Local.Sub.restrictMap φ _ _ (hφ ∅)))
    (hbase : ∀ T : Set X, ContractibleSpace T →
      (∃ s : T → P, Continuous s ∧ ∀ x, π (s x) = x) →
        IsGroupLocal (Local.Sub.restrictMap φ _ _ (hφ T)))
    {S : Finset (Σ m, cell (univ : Set X) m)} (hS : IsClosedCells S) :
    IsGroupLocal (Local.Sub.restrictMap φ _ _ (hφ (cellUnion S))) := by
  refine cellUnion_induction (Q := fun T => IsGroupLocal (Local.Sub.restrictMap φ _ _ (hφ T)))
    h hempty hbase ?_ ?_ hS
  · intro T U V hU hV hT hTU hTV hTUV
    rw [inter_inter_distrib_left] at hTUV
    rw [inter_comm T U] at hTU hTUV
    rw [inter_comm T V] at hTV hTUV
    have hla : Local.Sub.union (a (U ∩ T)) (a (V ∩ T)) ≤ a T := fun _ _ z h =>
      h.elim (ha.mono inter_subset_right z) (ha.mono inter_subset_right z)
    have hlb : Local.Sub.union (b (U ∩ T)) (b (V ∩ T)) ≤ b T := fun _ _ z h =>
      h.elim (hb.mono inter_subset_right z) (hb.mono inter_subset_right z)
    have key : ∀ {x x' : Local.Sub F} {y y' : Local.Sub F'} (h : Local.Sub.MapsInto φ x y)
        (h' : Local.Sub.MapsInto φ x' y'), x = x' → y = y' →
        IsGroupLocal (Local.Sub.restrictMap φ x y h) →
        IsGroupLocal (Local.Sub.restrictMap φ x' y' h') := by
      rintro x x' y y' h h' rfl rfl hl
      exact hl
    have hu : IsGroupLocal (Local.Sub.restrictMap φ (Local.Sub.union (a (U ∩ T)) (a (V ∩ T)))
        (Local.Sub.union (b (U ∩ T)) (b (V ∩ T))) fun z h => h.imp (hφ _ z) (hφ _ z)) :=
      IsGroupLocal.pushout_map (Local.Sub.isPushout_union _ _) (Local.Sub.isPushout_union _ _)
        rfl rfl rfl rfl (key (x' := Local.Sub.inter (a (U ∩ T)) (a (V ∩ T)))
          (y' := Local.Sub.inter (b (U ∩ T)) (b (V ∩ T))) _
          (fun z h => ⟨hφ _ z h.1, hφ _ z h.2⟩) (ha.inter _ _) (hb.inter _ _) hTUV) hTU hTV
    exact IsGroupLocal.of_square (Local.Sub.homOfLE_restrictMap φ _ (hφ T) hla hlb).symm
      (isGroupLocal_of_isLocal (ha.cover T U V hU hV hT hla)) (hcover T U V hU hV hT hlb) hu
  · intro A V hAV L hLc hL hV h₀ h₁ hA hl
    have hd : DeformsInto G π A V := ⟨hAV, L, hLc, hL, hV, h₀, h₁, hA⟩
    exact IsGroupLocal.of_square
      (Local.Sub.homOfLE_restrictMap φ (hφ A) (hφ V) (ha.mono hAV) (hb.mono hAV)).symm
      (isGroupLocal_of_isLocal (ha.deform A V hd _)) (isGroupLocal_of_isLocal (hb.deform A V hd _))
      hl

/-- **Comparison with a family that glues up to group-local maps.** Between grouplike special
diagrams, whose members over the finite subcomplexes are grouplike special as well, a map that
respects the two families is a levelwise weak equivalence when it is group-local over the empty
set and over the contractible sets with a section. -/
theorem isWeakEquivalence_app_of_isExcisive (h : IsPrincipalBundle G π)
    (ha : IsExcisive G π a) (hb : IsContinuousFamily G π b)
    (hcover : ∀ T U V : Set X, IsOpen U → IsOpen V → T ⊆ U ∪ V →
      ∀ hle : Local.Sub.union (b (U ∩ T)) (b (V ∩ T)) ≤ b T,
        IsGroupLocal (Local.Sub.homOfLE hle))
    (hφ : ∀ T, Local.Sub.MapsInto φ (a T) (b T)) (hF : IsGrouplikeSpecial F)
    (hF' : IsGrouplikeSpecial F')
    (hGa : ∀ S : Finset (Σ m, cell (univ : Set X) m), IsClosedCells S →
      IsGrouplikeSpecial (a (cellUnion S)).toDiagram)
    (hGb : ∀ S : Finset (Σ m, cell (univ : Set X) m), IsClosedCells S →
      IsGrouplikeSpecial (b (cellUnion S)).toDiagram)
    (hempty : IsGroupLocal (Local.Sub.restrictMap φ _ _ (hφ ∅)))
    (hbase : ∀ T : Set X, ContractibleSpace T →
      (∃ s : T → P, Continuous s ∧ ∀ x, π (s x) = x) →
        IsGroupLocal (Local.Sub.restrictMap φ _ _ (hφ T)))
    (d : Local.Index N) : HigherCat.IsWeakEquivalence (φ.app d) :=
  hF.isWeakEquivalence_app hF' (isGroupLocal_of_isLocal
    (isLocal_of_cellUnion ha.toIsContinuousFamily hb hφ fun S hS => Local.isLocal_of_levelwise
      ((hGa S hS).isWeakEquivalence_app (hGb S hS)
        (isGroupLocal_restrictMap_cellUnion h ha hb hcover hφ hempty hbase hS)))) d

end CobordismProgram.Excision
