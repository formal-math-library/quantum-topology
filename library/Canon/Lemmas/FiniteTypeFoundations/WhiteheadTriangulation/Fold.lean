/-
Two copies of the triangulation of the Whitehead link folded onto the compactified complement.
-/
import Canon.Lemmas.Triangulation.OrderedGluingLocalClass
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Orientation

/-!
# The fold of two copies of the triangulation of the Whitehead link

Two copies of the four tetrahedra of the Whitehead link are mapped to the compactified complement
by the map of the triangulation on each. The signs of a copy in an orientation are those of the
triangulation or their opposites, and the local class of the fold is the sum of those of the copies.

## Main definitions and results

* `FiniteTypeFoundations.Whitehead.twoCopies`, `foldMap`: the two copies and their fold.
* `FiniteTypeFoundations.Whitehead.sign_twoCopies`: the signs of an orientation.
* `FiniteTypeFoundations.Whitehead.localClass_foldMap`: the local class of the fold.
-/

noncomputable section

open SingularSubdivision Finsupp

namespace FiniteTypeFoundations.Whitehead

/-- The tetrahedron of the octahedron under one of the eight. -/
def lowerTet (t : Fin 8) : Fin 4 :=
  ⟨t.val % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The tetrahedron over one of the octahedron in the copy of one of the eight. -/
def upperTet (t : Fin 8) (u : Fin 4) : Fin 8 :=
  ⟨t.val / 4 * 4 + u.val, by omega⟩

/-- Two copies of the gluing of the octahedron. -/
abbrev twoCopies : OrderedGluing where
  numTet := 8
  partner a := (upperTet a.1 (octPartner (lowerTet a.1, a.2)).1, (octPartner (lowerTet a.1, a.2)).2)
  partner_partner := by decide
  partner_ne := by decide
  orientable := ⟨fun t => ![1, -1, -1, 1] (lowerTet t), by decide⟩

/-- A tetrahedron over one of the octahedron lies over it. -/
theorem lowerTet_upperTet : ∀ t u, lowerTet (upperTet t u) = u := by
  decide

/-- The fold of the two copies onto the compactification. -/
def foldMap : C(twoCopies.Space, Hyperbolic.CuspCompactification Hyperbolic.Whitehead.group) :=
  ⟨Quot.lift (fun a => octData.homeo (octGluing.toSpace (lowerTet a.1) a.2)) fun a b h => by
      obtain ⟨i, hi, hb, hj⟩ := h
      refine congrArg octData.homeo (Quot.sound ⟨i, hi, ?_, hj⟩)
      show lowerTet b.1 = _
      rw [hb]
      exact lowerTet_upperTet _ _,
    continuous_quot_lift _ (continuous_prod_of_discrete_left.2 fun t =>
      octData.homeo.continuous.comp
        (continuous_quot_mk.comp (Continuous.prodMk_right (lowerTet t))))⟩

/-- **On each copy the signs of an orientation are those of the triangulation or their
opposites.** -/
theorem sign_twoCopies {ε : Fin 8 → ℤ} (h : twoCopies.IsOrientation ε) (t : Fin 4) :
    ε (Fin.castAdd 4 t) = ε 0 * octData.sign t ∧ ε (Fin.natAdd 4 t) = ε 4 * octData.sign t := by
  have e : ∀ (a : Fin 8) (i : Fin 4), _ := fun a i => h.2 (a, i)
  have e00 := e 0 0
  have e01 := e 0 1
  have e03 := e 0 3
  have e40 := e 4 0
  have e41 := e 4 1
  have e43 := e 4 3
  simp [lowerTet, upperTet, octPartner] at e00 e01 e03 e40 e41 e43
  rw [sign_octData]
  fin_cases t <;> simp [octSign] <;> refine ⟨?_, ?_⟩ <;> omega

/-- **The local class of the fold is that of the sums of the signs over each tetrahedron.** -/
theorem localClass_foldMap (ε : Fin 8 → ℤ)
    (y : Hyperbolic.CuspCompactification Hyperbolic.Whitehead.group) :
    twoCopies.localClass ε foldMap y =
      relativeClass ({y}ᶜ : Set _) (∑ t : Fin 4,
        single ((⟨octData.homeo, octData.homeo.continuous⟩ :
          C(octData.gluing.Space, _)).comp (octData.gluing.simplexMap t))
          (ε (Fin.castAdd 4 t) + ε (Fin.natAdd 4 t))) := by
  rw [twoCopies.localClass_eq_relativeClass ε foldMap y
    (fun t => (⟨octData.homeo, octData.homeo.continuous⟩ :
      C(octData.gluing.Space, _)).comp (octData.gluing.simplexMap (lowerTet t))) fun _ _ => rfl]
  refine congrArg _ ?_
  show (∑ t : Fin (4 + 4), _) = _
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e₁ : lowerTet (Fin.castAdd 4 t) = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
  have e₂ : lowerTet (Fin.natAdd 4 t) = t := Fin.ext (by simp [lowerTet, Nat.mod_eq_of_lt t.isLt])
  rw [e₁, e₂, ← single_add]

end FiniteTypeFoundations.Whitehead

end
