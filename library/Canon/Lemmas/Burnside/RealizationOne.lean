/-
The homotopy colimit over `2^1_+` of the extension of a diagram on the cube `2^1`.
-/
import Canon.Burnside.Realization
import Canon.Lemmas.HomotopyCoherent.HocolimPoint
import Canon.Lemmas.HomotopyCoherent.HocolimSuspension

/-!
# The realisation of a diagram on the cube of dimension one

The cube `2^1` has the two vertices `1` and `0` and one morphism `1 ⟶ 0` besides the
identities, and the category `2^1_+` has one more morphism, from `1` to the further object
`∗`. The homotopy colimit of the extension of a diagram on `2^1` is the reduced mapping cone
of the map of the diagram. Two cases are proved here. If the space at the vertex `0` is a
point, the homotopy colimit is the reduced suspension of the space at the vertex `1`. If the
space at the vertex `1` is a point, it is the space at the vertex `0`.

## Main results

* `Burnside.CubePlus.exists_homeomorph_hocolim_extend_one_suspension`: the homotopy colimit
  is the reduced suspension of the space at `1`, if the space at `0` is a point.
* `Burnside.CubePlus.exists_homeomorph_hocolim_extend_one_zero`: the homotopy colimit is the
  space at `0`, if the space at `1` is a point.
-/

universe w

open CategoryTheory HomotopyCoherentDiagram

namespace Burnside

namespace CubePlus

/-- A vertex of the cube of dimension one is `1` or `0`. -/
theorem eq_or_eq_of_cube_one (v : Cube 1) : v = ⟨fun _ => true⟩ ∨ v = ⟨fun _ => false⟩ := by
  obtain ⟨v⟩ := v
  have h : ∀ b : Bool, v 0 = b → (⟨v⟩ : Cube 1) = ⟨fun _ => b⟩ := fun b hb =>
    congrArg Cube.mk (funext fun i => by rw [Subsingleton.elim i 0, hb])
  cases hv : v 0
  · exact Or.inr (h false hv)
  · exact Or.inl (h true hv)

/-- The two vertices of the cube of dimension one are different. -/
theorem cube_one_ne : (⟨fun _ => true⟩ : Cube 1) ≠ ⟨fun _ => false⟩ := fun h =>
  Bool.noConfusion (congrFun (congrArg Cube.vertex h) 0)

/-- Every morphism of `2^1_+` with source the vertex `0` is an identity. -/
theorem exists_eq_eqToHom_of_zero {y : CubePlus 1}
    (f : vertex (⟨fun _ => false⟩ : Cube 1) ⟶ y) :
    ∃ h : vertex (⟨fun _ => false⟩ : Cube 1) = y, f = eqToHom h := by
  cases y with
  | vertex w =>
    rcases eq_or_eq_of_cube_one w with rfl | rfl
    · obtain ⟨g⟩ := f.down.down
      exact absurd (g.down.down 0) (by decide)
    · exact ⟨rfl, rfl⟩
  | star => exact absurd rfl f.down.down

/-- Every morphism of `2^1_+` with source `∗` is an identity. -/
theorem exists_eq_eqToHom_of_star {n : ℕ} {y : CubePlus n} (f : (star : CubePlus n) ⟶ y) :
    ∃ h : (star : CubePlus n) = y, f = eqToHom h := by
  cases y with
  | vertex w => exact f.down.down.elim
  | star => exact ⟨rfl, rfl⟩

variable {X : Cube 1 → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}
  (G : HomotopyCoherentDiagram X base)

/-- For `n = 1`, if the space of a homotopy coherent diagram on the cube `2^1` at the vertex
`0` is a point, the homotopy colimit of its extension to `2^1_+` is the reduced suspension of
the space at the vertex `1`, by a homeomorphism that preserves the base points: the vertex `1`
has a morphism to the vertex `0` and a morphism to `∗`, and the spaces there are points. -/
theorem exists_homeomorph_hocolim_extend_one_suspension [Subsingleton (X ⟨fun _ => false⟩)] :
    ∃ e : (Hocolim (extend G)).right ≃ₜ (PointedTopCat.suspension.obj
        (PointedTopCat.of (X ⟨fun _ => true⟩) (base ⟨fun _ => true⟩))).right,
      e (Hocolim (extend G)).pt = (PointedTopCat.suspension.obj
        (PointedTopCat.of (X ⟨fun _ => true⟩) (base ⟨fun _ => true⟩))).pt := by
  let f₀ : vertex (⟨fun _ => true⟩ : Cube 1) ⟶ vertex ⟨fun _ => false⟩ :=
    ⟨⟨⟨⟨⟨fun _ => Bool.false_le _⟩⟩⟩⟩⟩
  let f₁ : vertex (⟨fun _ => true⟩ : Cube 1) ⟶ star := ⟨⟨cube_one_ne⟩⟩
  have ha₀ : ∀ {y : CubePlus 1} (f : vertex (⟨fun _ => true⟩ : Cube 1) ⟶ y),
      (∃ h : vertex (⟨fun _ => true⟩ : Cube 1) = y, f = eqToHom h) ∨
        (∃ h : vertex (⟨fun _ => false⟩ : Cube 1) = y, f = f₀ ≫ eqToHom h) ∨
          ∃ h : (star : CubePlus 1) = y, f = f₁ ≫ eqToHom h := by
    intro y f
    cases y with
    | vertex w =>
      rcases eq_or_eq_of_cube_one w with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | star => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hX : ∀ c : CubePlus 1, c ≠ vertex ⟨fun _ => true⟩ → Subsingleton (Space X c) := by
    intro c hc
    cases c with
    | vertex w =>
      rcases eq_or_eq_of_cube_one w with rfl | rfl
      · exact absurd rfl hc
      · exact inferInstanceAs (Subsingleton (X ⟨fun _ => false⟩))
    | star => exact inferInstanceAs (Subsingleton PUnit)
  obtain ⟨e, he, -⟩ := Hocolim.exists_homeomorph_suspension (extend G) f₀ f₁ ha₀
    exists_eq_eqToHom_of_zero exists_eq_eqToHom_of_star
    (fun h => cube_one_ne (Option.some.inj h)) (Option.some_ne_none _) (Option.some_ne_none _) hX
  exact ⟨e, he⟩

/-- For `n = 1`, if the space of a homotopy coherent diagram on the cube `2^1` at the vertex
`1` is a point, the homotopy colimit of its extension to `2^1_+` is the space at the vertex
`0`: the inclusion of that space is a homeomorphism onto the homotopy colimit, and it
preserves the base points. -/
theorem exists_homeomorph_hocolim_extend_one_zero [Subsingleton (X ⟨fun _ => true⟩)] :
    ∃ e : X ⟨fun _ => false⟩ ≃ₜ (Hocolim (extend G)).right,
      e (base ⟨fun _ => false⟩) = (Hocolim (extend G)).pt := by
  have hX : ∀ c : CubePlus 1, c ≠ vertex ⟨fun _ => false⟩ → Subsingleton (Space X c) := by
    intro c hc
    cases c with
    | vertex w =>
      rcases eq_or_eq_of_cube_one w with rfl | rfl
      · exact inferInstanceAs (Subsingleton (X ⟨fun _ => true⟩))
      · exact absurd rfl hc
    | star => exact inferInstanceAs (Subsingleton PUnit)
  obtain ⟨e, he, -⟩ := Hocolim.exists_homeomorph_of_forall_eqToHom (extend G)
    exists_eq_eqToHom_of_zero hX
  exact ⟨e, he⟩

end CubePlus

end Burnside
