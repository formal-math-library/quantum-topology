/-
The Wirtinger group of a connected code in its Dehn group.
-/
import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Lemmas.Diagram.GroupPotential
import Canon.Lemmas.Knot.Menasco.DehnGroup
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Group

/-!
# The Wirtinger group of a connected code in its Dehn group

The generator of an edge-end goes to the meridian of its dart, or to the inverse when the arc
leaves there.  A group-valued potential of the Wirtinger generators on the regions gives a left
inverse, so the map is injective.

## Main results

* `Knot.DehnGroup.meridian_edge`: the loops round the two ends of an arc are inverse to each
  other;
* `Knot.DehnGroup.exists_injective_monoidHom`: the Wirtinger group embeds in the Dehn group, the
  generators going to meridians and their inverses.
-/

namespace Diagram.PD

variable {P : PD} {o : P.Orientation}

/-- The dart after the dart of a slot is the dart of the next slot. -/
theorem rot_slotDart (c : Fin P.numCrossings) (s : Fin 4) :
    P.rot (P.slotDart o (c, s)) = P.slotDart o (c, s + 1) := by
  refine Prod.ext rfl ?_
  show P.underInPos o c + (ZMod.finEquiv 4) s + 1 = P.underInPos o c + (ZMod.finEquiv 4) (s + 1)
  rw [map_add, map_one, add_assoc]

end Diagram.PD

namespace Knot

open Diagram

namespace DehnGroup

variable (D : PD) (d₀ : D.Dart)

/-- The loops round the two ends of an arc are inverse to each other. -/
theorem meridian_edge (d : D.Dart) : meridian D d₀ (D.edge d) = (meridian D d₀ d)⁻¹ := by
  have h1 : of D d₀ (D.rot d) = of D d₀ (D.edge d) := by
    rw [← of_nextCorner D d₀ (D.edge d),
      show D.nextCorner (D.edge d) = D.rot d from congrArg D.rot (D.edge_edge d)]
  have h2 : of D d₀ (D.rot (D.edge d)) = of D d₀ d := of_nextCorner D d₀ d
  simp only [meridian, mul_inv_rev, inv_inv, h1, h2]

/-- **The Wirtinger group of a connected code embeds in its Dehn group**: some injective
homomorphism carries the generator of an edge-end to the loop round the arc there, inverted where
the arc leaves the crossing. -/
theorem exists_injective_monoidHom (o : D.Orientation) (hc : D.IsConnected) :
    ∃ Φ : (D.toLinkDiagram o).WirtingerGroup →* DehnGroup D d₀, Function.Injective Φ ∧
      ∀ x, Φ ((D.toLinkDiagram o).arcGen x) = if o.out (D.slotDart o x) then
        (meridian D d₀ (D.slotDart o x))⁻¹ else meridian D d₀ (D.slotDart o x) := by
  let g : Fin D.numCrossings × Fin 4 → DehnGroup D d₀ := fun x =>
    if o.out (D.slotDart o x) then (meridian D d₀ (D.slotDart o x))⁻¹
    else meridian D d₀ (D.slotDart o x)
  -- the meridians at the four slots of a crossing
  have hover : ∀ c, meridian D d₀ (D.slotDart o (c, 1)) * meridian D d₀ (D.slotDart o (c, 3)) =
      1 := fun c => by
    have h := of_crossing D d₀ (d := D.slotDart o (c, 1)) (by rw [PD.isOver_slotDart]; rfl)
    rwa [PD.rot_slotDart, PD.rot_slotDart] at h
  have hg : (D.toLinkDiagram o).IsWirtingerLabelling g := by
    refine ⟨fun (x : Fin D.numCrossings × Fin 4) => ?_, fun (c : Fin D.numCrossings) => ?_,
      fun (c : Fin D.numCrossings) => ?_⟩
    · have he := PD.slotDart_toLinkDiagram_edge D o x
      show ite _ _ _ = ite _ _ _
      erw [he]
      rw [o.out_edge, meridian_edge]
      cases o.out (D.slotDart o x) <;> simp
    · have h := eq_inv_of_mul_eq_one_left (hover c)
      show g (c, 1) = g (c, 3)
      simp only [g, PD.out_slotDart]
      cases D.isPositiveAt o c <;> simp [h]
    · have h := hover c
      show g (c, 2) = if D.isPositiveAt o c then g (c, 1) * g (c, 0) * (g (c, 1))⁻¹
        else (g (c, 1))⁻¹ * g (c, 0) * g (c, 1)
      simp only [g, PD.out_slotDart]
      simp only [meridian, PD.rot_slotDart] at h ⊢
      simp only [show ((1 : Fin 4) + 1) = 2 from rfl, show ((3 : Fin 4) + 1) = 0 from rfl,
        show ((0 : Fin 4) + 1) = 1 from rfl, show ((2 : Fin 4) + 1) = 3 from rfl] at h ⊢
      set q₀ := of D d₀ (D.slotDart o (c, 0))
      set q₁ := of D d₀ (D.slotDart o (c, 1))
      set q₂ := of D d₀ (D.slotDart o (c, 2))
      set q₃ := of D d₀ (D.slotDart o (c, 3))
      have h3 : q₃ = q₂ * q₁⁻¹ * q₀ := by
        have : q₃ = (q₁ * q₂⁻¹)⁻¹ * ((q₁ * q₂⁻¹) * (q₃ * q₀⁻¹)) * q₀ := by group
        rw [this, h]
        group
      cases D.isPositiveAt o c <;> simp [h3, mul_assoc]
  let Φ := hg.hom fun _ => 1
  -- the potential that inverts it
  let M : D.Dart → (D.toLinkDiagram o).WirtingerGroup := fun d =>
    if o.out d then ((D.toLinkDiagram o).arcGen ((D.slotDart o).symm d))⁻¹
    else (D.toLinkDiagram o).arcGen ((D.slotDart o).symm d)
  have hMslot : ∀ x, M (D.slotDart o x) =
      if o.out (D.slotDart o x) then ((D.toLinkDiagram o).arcGen x)⁻¹
      else (D.toLinkDiagram o).arcGen x := fun x => by
    simp only [M, Equiv.symm_apply_apply]
  have hl := (D.toLinkDiagram o).isWirtingerLabelling_arcGen
  have hedge : ∀ d, M (D.edge d) = (M d)⁻¹ := fun d => by
    obtain ⟨x, rfl⟩ := (D.slotDart o).surjective d
    have he := PD.slotDart_toLinkDiagram_edge D o x
    rw [← he]
    erw [hMslot, hMslot, hl.edge x, he]
    rw [o.out_edge]
    cases o.out (D.slotDart o x) <;> simp
  have hcross : ∀ d, M d * M (D.rot d) * M (D.rot (D.rot d)) * M (D.rot (D.rot (D.rot d))) = 1 := by
    intro d
    obtain ⟨⟨c, s⟩, rfl⟩ := (D.slotDart o).surjective d
    have h0 : M (D.slotDart o (c, 0)) * M (D.slotDart o (c, 1)) * M (D.slotDart o (c, 2)) *
        M (D.slotDart o (c, 3)) = 1 := by
      have h1 := hl.upper c
      have h2 := hl.lower c
      change _ = if D.isPositiveAt o c then _ else _ at h2
      simp only [hMslot, PD.out_slotDart]
      have key : ∀ a₀ a₁ a₂ a₃ : (D.toLinkDiagram o).WirtingerGroup, a₁ = a₃ →
          (a₂ = a₁ * a₀ * a₁⁻¹ → a₀ * a₁⁻¹ * a₂⁻¹ * a₃ = 1) ∧
            (a₂ = a₁⁻¹ * a₀ * a₁ → a₀ * a₁ * a₂⁻¹ * a₃⁻¹ = 1) := by
        rintro a₀ a₁ a₂ a₃ rfl
        exact ⟨fun h => by rw [h]; group, fun h => by rw [h]; group⟩
      cases hp : D.isPositiveAt o c <;> rw [hp] at h2
      · exact (key _ _ _ _ h1).2 h2
      · exact (key _ _ _ _ h1).1 h2
    simp only [PD.rot_slotDart]
    have key : ∀ a b e f : (D.toLinkDiagram o).WirtingerGroup,
        a * b * e * f = 1 → b * e * f * a = 1 :=
      fun a b e f h => by
        rw [mul_assoc, mul_assoc] at h
        simpa [mul_assoc] using mul_eq_one_comm.1 h
    fin_cases s
    · exact h0
    · exact key _ _ _ _ h0
    · exact key _ _ _ _ (key _ _ _ _ h0)
    · exact key _ _ _ _ (key _ _ _ _ (key _ _ _ _ h0))
  obtain ⟨Y, hY0, hYnext, hY⟩ := PD.exists_groupPotential hc M hedge hcross d₀
  let Ψ : DehnGroup D d₀ →* (D.toLinkDiagram o).WirtingerGroup :=
    PresentedGroup.toGroup (f := Y) <| by
    rintro _ ((⟨d, rfl⟩ | rfl) | ⟨d, hd, rfl⟩)
    · simp [hYnext]
    · simpa using hY0
    · obtain ⟨⟨c, s⟩, rfl⟩ := (D.slotDart o).surjective d
      have hs : s = 1 ∨ s = 3 := by
        rw [Set.mem_ofPred_eq, PD.isOver_slotDart] at hd
        simpa using hd
      have hu : M (D.slotDart o (c, 1)) * M (D.slotDart o (c, 3)) = 1 ∧
          M (D.slotDart o (c, 3)) * M (D.slotDart o (c, 1)) = 1 := by
        have h1 := hl.upper c
        simp only [hMslot, PD.out_slotDart]
        have key : ∀ a b : (D.toLinkDiagram o).WirtingerGroup, a = b →
            (a * b⁻¹ = 1 ∧ b⁻¹ * a = 1) ∧ (a⁻¹ * b = 1 ∧ b * a⁻¹ = 1) := by
          rintro a b rfl
          simp
        cases D.isPositiveAt o c
        · exact (key _ _ h1).1
        · exact (key _ _ h1).2
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hY (D.slotDart o (c, s)), hY (D.rot (D.rot (D.slotDart o (c, s))))]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
      rcases hs with rfl | rfl <;> simp only [PD.rot_slotDart]
      · exact hu.1
      · exact hu.2
  have hΨm : ∀ d, Ψ (meridian D d₀ d) = M d := fun d => by
    simp only [meridian, of, Ψ, map_mul, map_inv, PresentedGroup.toGroup.of]
    rw [hY d, mul_inv_cancel_right]
  have hleft : Ψ.comp Φ = MonoidHom.id _ := by
    refine Canon.LinkDiagram.WirtingerGroup.hom_ext (fun x => ?_) fun k => ?_
    · show Ψ (hg.hom _ ((D.toLinkDiagram o).arcGen x)) = _
      erw [Canon.LinkDiagram.IsWirtingerLabelling.hom_arcGen]
      simp only [g, MonoidHom.id_apply]
      cases hout : o.out (D.slotDart o x) <;> simp [hΨm] <;> erw [hMslot x, hout] <;> simp
    · exact absurd k.isLt (by
        have := (hc.loops_eq_zero_and_reflTransGen d₀.1).1
        simp [PD.toLinkDiagram, this])
  refine ⟨Φ, fun a b h => ?_, fun x => Canon.LinkDiagram.IsWirtingerLabelling.hom_arcGen _ _ x⟩
  rw [← MonoidHom.id_apply _ a, ← MonoidHom.id_apply _ b, ← hleft]
  exact congrArg Ψ h

end DehnGroup

end Knot
