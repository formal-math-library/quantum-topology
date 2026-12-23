import Canon.Jacobi.Stack
import Canon.Lemmas.Jacobi.ComposeLaws

/-!
# Composites of joinings of skeletons

Joining the pieces of pieces at once or in two steps gives the same, joining every piece to itself
changes nothing, and joining commutes with placing two skeletons side by side.

## Main results

* `Jacobi.TangleSpace.join_join`: two joinings one after the other.
* `Jacobi.TangleSpace.beside_join_join`: joinings side by side.
-/

noncomputable section

namespace Jacobi

variable {U T S U₁ U₂ T₁ T₂ : Type}

/-- The pieces of two cuttings side by side. -/
def sumPieces (c₁ : T₁ → List U₁) (c₂ : T₂ → List U₂) : T₁ ⊕ T₂ → List (U₁ ⊕ U₂) :=
  Sum.elim (fun s => (c₁ s).map Sum.inl) fun s => (c₂ s).map Sum.inr

/-- Two joinings side by side are a joining. -/
theorem isJoining_sumPieces {κ₁' : U₁ → SiteKind} {κ₂' : U₂ → SiteKind} {κ₁ : T₁ → SiteKind}
    {κ₂ : T₂ → SiteKind} {c₁ : T₁ → List U₁} {c₂ : T₂ → List U₂} (h₁ : IsJoining κ₁' κ₁ c₁)
    (h₂ : IsJoining κ₂' κ₂ c₂) :
    IsJoining (Sum.elim κ₁' κ₂') (Sum.elim κ₁ κ₂) (sumPieces c₁ c₂) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro (s | s)
    · exact (h₁.toIsCutting.nodup s).map Sum.inl_injective
    · exact (h₂.toIsCutting.nodup s).map Sum.inr_injective
  · rintro (s | s) (s' | s') h a ha ha'
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp ha'
      rw [Sum.inl_injective hxy] at hy
      exact h₁.toIsCutting.disjoint s s' (fun e => h (congrArg Sum.inl e)) hx hy
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, -, hy⟩ := List.mem_map.mp ha'
      exact Sum.inr_ne_inl hy
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, -, hy⟩ := List.mem_map.mp ha'
      exact Sum.inl_ne_inr hy
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp ha'
      rw [Sum.inr_injective hxy] at hy
      exact h₂.toIsCutting.disjoint s s' (fun e => h (congrArg Sum.inr e)) hx hy
  · rintro (u | u)
    · obtain ⟨s, hs⟩ := h₁.toIsCutting.cover u
      exact ⟨Sum.inl s, List.mem_map.mpr ⟨u, hs, rfl⟩⟩
    · obtain ⟨s, hs⟩ := h₂.toIsCutting.cover u
      exact ⟨Sum.inr s, List.mem_map.mpr ⟨u, hs, rfl⟩⟩
  · rintro (s | s)
    · rcases h₁.kind s with ⟨u, hu, hκ', hκ⟩ | ⟨hκ', hκ⟩
      · exact Or.inl ⟨Sum.inl u, by simp [sumPieces, hu], hκ', hκ⟩
      · refine Or.inr ⟨fun u hu => ?_, hκ⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
        exact hκ' x hx
    · rcases h₂.kind s with ⟨u, hu, hκ', hκ⟩ | ⟨hκ', hκ⟩
      · exact Or.inl ⟨Sum.inr u, by simp [sumPieces, hu], hκ', hκ⟩
      · refine Or.inr ⟨fun u hu => ?_, hκ⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
        exact hκ' x hx

/-- A bijection of components of the same kinds is a joining with one piece to every
component. -/
theorem isJoining_equiv {κT : T → SiteKind} {κ : S → SiteKind} (π : S ≃ T)
    (h : ∀ s, κT (π s) = κ s) (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) :
    IsJoining κT κ fun s => [π s] := by
  refine ⟨⟨fun s => List.nodup_singleton _, fun s s' hs => ?_,
    fun t => ⟨π.symm t, by simp⟩⟩, fun s => ?_⟩
  · simpa using Ne.symm hs
  · rcases hκ s with e | e
    · exact Or.inr ⟨fun t ht => by rw [List.mem_singleton.mp ht, h, e], Or.inl e⟩
    · exact Or.inl ⟨π s, rfl, (h s).trans e, e⟩

namespace TangleSpace

variable (k : Type*) [CommRing k]

/-- Joining the pieces of pieces at once or in two steps is the same. -/
theorem join_join {κU : U → SiteKind} {κT : T → SiteKind} {κ : S → SiteKind} {c : T → List U}
    {c' : S → List T} {c'' : S → List U} (hc : IsJoining κU κT c) (hc' : IsJoining κT κ c')
    (hc'' : IsJoining κU κ c'') (e : ∀ s, (c' s).flatMap c = c'' s) (x : TangleSpace k κU) :
    join k κT κ c' hc' (join k κU κT c hc x) = join k κU κ c'' hc'' x := by
  obtain rfl : (fun s => (c' s).flatMap c) = c'' := funext e
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    simp only [join_of]
    exact of_iso (TangleDiagram.Iso.of_same rfl (fun s => by simp [TangleDiagram.join,
      List.flatMap_assoc]) _ _ _ _ _ _ _ _)

/-- Joining every component to itself changes nothing. -/
theorem join_refl {κ : S → SiteKind} (hc : IsJoining κ κ fun s => [s]) (x : TangleSpace k κ) :
    join k κ κ (fun s => [s]) hc x = x := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    rw [join_of]
    exact of_iso (TangleDiagram.Iso.of_same rfl (fun s => by simp) _ _ _ _ _ _ _ _)

/-- Joinings side by side. -/
theorem beside_join_join {κ₁' : U₁ → SiteKind} {κ₂' : U₂ → SiteKind} {κ₁ : T₁ → SiteKind}
    {κ₂ : T₂ → SiteKind} {c₁ : T₁ → List U₁} {c₂ : T₂ → List U₂} (h₁ : IsJoining κ₁' κ₁ c₁)
    (h₂ : IsJoining κ₂' κ₂ c₂) (g₁ : ∀ s, κ₁ s ≠ SiteKind.circledAsterisk)
    (g₂ : ∀ s, κ₂ s ≠ SiteKind.circledAsterisk) (g₁' : ∀ s, κ₁' s ≠ SiteKind.circledAsterisk)
    (g₂' : ∀ s, κ₂' s ≠ SiteKind.circledAsterisk) (x : TangleSpace k κ₁')
    (y : TangleSpace k κ₂') :
    beside k κ₁ κ₂ g₁ g₂ (join k κ₁' κ₁ c₁ h₁ x) (join k κ₂' κ₂ c₂ h₂ y) =
      join k _ _ (sumPieces c₁ c₂) (isJoining_sumPieces h₁ h₂)
        (beside k κ₁' κ₂' g₁' g₂' x y) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, ha]
    | hof E =>
      simp only [join_of, beside_of_of]
      refine of_iso (TangleDiagram.Iso.of_same rfl (fun s => ?_) _ _ _ _ _ _ _ _)
      rcases s with s | s <;>
        simp [TangleDiagram.beside, TangleDiagram.stack, TangleDiagram.join, inlPieces, inrPieces,
          sumPieces, List.map_flatMap, List.flatMap_map]
      · exact (List.append_nil _).trans (List.flatMap_congr fun a _ => (List.append_nil _).symm)
      · exact List.flatMap_congr fun a _ => (List.nil_append _).symm

end TangleSpace

end Jacobi

end
