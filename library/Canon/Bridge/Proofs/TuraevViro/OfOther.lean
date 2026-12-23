/-
Triangulations by glued tetrahedra from those of the other part of the library.
-/
import Canon.Bridge.Proofs.TuraevViro.Gluing

/-!
# Glued tetrahedra from a gluing of the other part of the library

A face of a gluing is a pair of partner sides; listing one of them first gives the same space as
a space of glued tetrahedra.

## Main results

* `TuraevViro.GluedTetrahedra.exists_toOtherGluing_eq`: the triangulation, with that gluing.
* `TuraevViro.GluedTetrahedra.nonempty_of_homeomorph`: the triangulation.
-/

noncomputable section

namespace TuraevViro.GluedTetrahedra

open Canon (TetrahedralGluing)

/-- A space homeomorphic to that of a gluing of the other part of the library has a triangulation by glued
tetrahedra with that gluing. -/
theorem exists_toOtherGluing_eq (G : TetrahedralGluing) {M : Type*} [TopologicalSpace M]
    (e : G.GluedSpace ≃ₜ M) : ∃ T : GluedTetrahedra M, T.toOtherGluing = G := by
  classical
  let _ : Fintype G.Face := Fintype.ofFinite _
  have hout : ∀ f : G.Face, G.face f.out = f := fun f => Quot.out_eq f
  let sd : G.Face × Bool → G.Tetrahedron × Fin 4 := fun z =>
    if z.2 then G.partner z.1.out else z.1.out
  have hbij : Function.Bijective sd := by
    constructor
    · rintro ⟨f, a⟩ ⟨g, b⟩ h
      have hf : f = g := by
        have hface : ∀ z, G.face (sd z) = z.1 := fun ⟨f, a⟩ => by
          cases a
          · exact hout f
          · exact ((G.face_eq_iff _ _).2 (Or.inr rfl)).symm.trans (hout f)
        simpa [hface] using congrArg G.face h
      subst hf
      cases a <;> cases b
      · rfl
      · exact absurd h.symm (G.partner_ne _)
      · exact absurd h (G.partner_ne _)
      · rfl
    · intro p
      rcases (G.face_eq_iff _ _).1 (hout (G.face p)).symm with h | h
      · exact ⟨(G.face p, false), h⟩
      · exact ⟨(G.face p, true), by show G.partner _ = p; rw [h, G.partner_partner]⟩
  let T : GluedTetrahedra (GluedSpace (Equiv.ofBijective sd hbij)
      (fun f => G.vertexMap f.out) G.IsIdealCorner) :=
    { Tet := G.Tetrahedron
      Face := G.Face
      side := Equiv.ofBijective sd hbij
      perm := fun f => G.vertexMap f.out
      perm_apex := fun f => G.vertexMap_opposite f.out
      ideal := G.IsIdealCorner
      ideal_perm := fun f b hb => (G.isIdealCorner_glue f.out b hb).symm
      homeo := Homeomorph.refl _ }
  have hp : T.toOtherGluing.partner = G.partner := funext fun p => by
    obtain ⟨⟨f, b⟩, rfl⟩ := T.side.surjective p
    rw [T.toOtherGluing_partner_side]
    cases b
    · rfl
    · exact (G.partner_partner _).symm
  have hv : T.toOtherGluing.vertexMap = G.vertexMap := funext fun p => by
    obtain ⟨⟨f, b⟩, rfl⟩ := T.side.surjective p
    rw [T.toOtherGluing_vertexMap_side]
    cases b
    · rfl
    · exact (G.vertexMap_partner f.out).symm
  have key : ∀ G₁ G₂ : TetrahedralGluing, G₁.Tetrahedron = G₂.Tetrahedron →
      HEq G₁.partner G₂.partner → HEq G₁.vertexMap G₂.vertexMap →
      HEq G₁.IsIdealCorner G₂.IsIdealCorner → G₁ = G₂ := by
    intro G₁ G₂ h1 h2 h3 h4
    obtain ⟨_, _, _, _, _, _, _, _⟩ := G₁
    obtain ⟨_, _, _, _, _, _, _, _⟩ := G₂
    cases h1
    cases h2
    cases h3
    cases h4
    congr
    exact Subsingleton.elim _ _
  have hG : T.toOtherGluing = G :=
    key _ _ rfl (heq_of_eq hp) (heq_of_eq hv) HEq.rfl
  have e' : T.toOtherGluing.GluedSpace ≃ₜ M := by rw [hG]; exact e
  refine ⟨{ T with homeo := T.otherSpaceHomeomorph.trans e' }, Eq.trans (b := T.toOtherGluing) ?_ hG⟩
  unfold toOtherGluing sideMap
  congr 1
  funext p
  rcases T.side.symm p with ⟨f, _ | _⟩ <;> rfl

/-- A space homeomorphic to that of a gluing of the other part of the library has a triangulation by glued
tetrahedra. -/
theorem nonempty_of_homeomorph (G : TetrahedralGluing) {M : Type*} [TopologicalSpace M]
    (e : G.GluedSpace ≃ₜ M) : Nonempty (GluedTetrahedra M) :=
  (exists_toOtherGluing_eq G e).nonempty

end TuraevViro.GluedTetrahedra
