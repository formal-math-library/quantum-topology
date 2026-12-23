import Canon.CobordismProgram.Excision.Proofs.Comparison
import Canon.CobordismProgram.Excision.Proofs.GroupLocal

/-!
# Families along maps that are local on every member

A map of diagrams that respects two families of subdiagrams and is local on every member carries
deformation invariance, gluing up to group-local maps and exhaustion from the family on its source
to the one on its target.

## Main results

* `CobordismProgram.Excision.IsContinuousFamily.of_isLocal`
* `CobordismProgram.Excision.isGroupLocal_cover_of_isLocal`
-/

open CategoryTheory Simplicial Opposite Set Topology HigherCat CobordismLow
open Topology.RelCWComplex (cell)

namespace CobordismProgram.Excision

variable {N : ℕ} {X Y Z : Local.Diagram N}

/-- Group-local maps cancel on the right of a composite. -/
theorem IsGroupLocal.of_comp_right {α : X ⟶ Y} {β : Y ⟶ Z} (hβ : IsGroupLocal β)
    (h : IsGroupLocal (α ≫ β)) : IsGroupLocal α := fun C hC => by
  have h' := h C hC
  rw [coherentNat.precomp_comp] at h'
  exact IsWeakEquivalence.of_comp_left (hβ C hC) h'

variable {G P B : Type} [Group G] [TopologicalSpace P] [TopologicalSpace B] [MulAction G P]
  {π : P → B} {F F' : Local.Diagram N} {ψ : F ⟶ F'} {s : Set B → Local.Sub F}
  {t : Set B → Local.Sub F'} (hs : Monotone s) (ht : Monotone t)
  (hsi : ∀ S T, s (S ∩ T) = Local.Sub.inter (s S) (s T))
  (hti : ∀ S T, t (S ∩ T) = Local.Sub.inter (t S) (t T))
  (hψ : ∀ T, Local.Sub.MapsInto ψ (s T) (t T))
  (hloc : ∀ T, Local.IsLocal (Local.Sub.restrictMap ψ _ _ (hψ T)))

omit [TopologicalSpace B] in
include hsi hti hloc in
/-- The map is local on the union of two members. -/
theorem isLocal_restrictMap_union_members (S T : Set B) :
    Local.IsLocal (Local.Sub.restrictMap ψ (Local.Sub.union (s S) (s T))
      (Local.Sub.union (t S) (t T)) fun z h => h.imp (hψ S z) (hψ T z)) := by
  refine Local.Sub.isLocal_restrictMap_union ψ (hψ S) (hψ T) (hloc S) (hloc T) ?_
  have key : ∀ {x x' : Local.Sub F} {y y' : Local.Sub F'} (h : Local.Sub.MapsInto ψ x y)
      (h' : Local.Sub.MapsInto ψ x' y'), x = x' → y = y' →
      Local.IsLocal (Local.Sub.restrictMap ψ x y h) →
      Local.IsLocal (Local.Sub.restrictMap ψ x' y' h') := by
    rintro x x' y y' h h' rfl rfl hl
    exact hl
  exact key _ _ (hsi S T) (hti S T) (hloc (S ∩ T))

omit [TopologicalSpace B] in
include hs hsi hti hloc in
/-- Gluing up to group-local maps passes to the target family. -/
theorem isGroupLocal_cover_of_isLocal {T U V : Set B}
    (h : ∀ hle : Local.Sub.union (s (U ∩ T)) (s (V ∩ T)) ≤ s T,
      IsGroupLocal (Local.Sub.homOfLE hle))
    (hle : Local.Sub.union (t (U ∩ T)) (t (V ∩ T)) ≤ t T) :
    IsGroupLocal (Local.Sub.homOfLE hle) := by
  have hle' : Local.Sub.union (s (U ∩ T)) (s (V ∩ T)) ≤ s T := fun _ _ z h =>
    h.elim (hs inter_subset_right z) (hs inter_subset_right z)
  refine (isGroupLocal_of_isLocal
    (isLocal_restrictMap_union_members hsi hti hψ hloc (U ∩ T) (V ∩ T))).of_comp_left ?_
  have hu : Local.Sub.MapsInto ψ (Local.Sub.union (s (U ∩ T)) (s (V ∩ T)))
      (Local.Sub.union (t (U ∩ T)) (t (V ∩ T))) := fun z h => h.imp (hψ _ z) (hψ _ z)
  have e := Local.Sub.homOfLE_restrictMap ψ hu (hψ T) hle' hle
  exact (congrArg IsGroupLocal e).mp ((h hle').comp (isGroupLocal_of_isLocal (hloc T)))

variable [CWComplex (univ : Set B)]

include hs ht hsi hti hloc in
/-- The map is local on the union of the members over the finite subcomplexes. -/
theorem isLocal_restrictMap_iUnion_members :
    Local.IsLocal (Local.Sub.restrictMap ψ
      (Local.Sub.iUnion fun K : {S : Finset (Σ m, cell (univ : Set B) m) // IsClosedCells S} =>
        s (cellUnion K.1))
      (Local.Sub.iUnion fun K : {S : Finset (Σ m, cell (univ : Set B) m) // IsClosedCells S} =>
        t (cellUnion K.1)) fun z ⟨K, hK⟩ => ⟨K, hψ _ z hK⟩) := by
  classical
  let _ : SemilatticeInf {S : Finset (Σ m, cell (univ : Set B) m) // IsClosedCells S} :=
    Subtype.semilatticeInf fun {_ _} hS hT => hS.inter hT
  let W := fun S : {S : Finset (Σ m, cell (univ : Set B) m) // IsClosedCells S} => cellUnion S.1
  have hW : Monotone W := fun _ _ hST => cellUnion_mono hST
  have hinf : ∀ K K', W K ∩ W K' ⊆ W (K ⊓ K') := fun K K' =>
    (cellUnion_inter K.1 K'.1).symm.subset
  exact Local.Sub.isLocal_restrictMap_of_family (φ := ψ) (s := fun K => s (W K))
    (t := fun K => t (W K)) (fun _ _ hK => hs (hW hK)) (fun _ _ hK => ht (hW hK))
    (fun K K' => by rw [← hsi]; exact hs (hinf K K'))
    (fun K K' => by rw [← hti]; exact ht (hinf K K'))
    (fun K => hψ (W K)) (fun K => hloc (W K)) _ (fun K _ _ z hz => ⟨K, hz⟩)
    (fun K _ _ z hz => ⟨K, hz⟩) (fun _ hz => hz) fun _ hz => hz

include hloc in
/-- A continuous family passes forwards along a map that is local everywhere. -/
theorem IsContinuousFamily.of_isLocal (h : IsContinuousFamily G π s) (hψl : Local.IsLocal ψ)
    (ht : Monotone t) (hti : ∀ S T, t (S ∩ T) = Local.Sub.inter (t S) (t T)) :
    IsContinuousFamily G π t where
  mono := ht
  inter := hti
  deform A V hd hle := by
    refine (hloc A).of_comp_left ?_
    have e := Local.Sub.homOfLE_restrictMap ψ (hψ A) (hψ V) (h.mono hd.1) hle
    exact (congrArg Local.IsLocal e).mp ((h.deform A V hd (h.mono hd.1)).comp (hloc V))
  exhaust := (isLocal_restrictMap_iUnion_members h.mono ht h.inter hti hψ hloc).of_comp_left
    (h.exhaust.comp hψl)

end CobordismProgram.Excision
