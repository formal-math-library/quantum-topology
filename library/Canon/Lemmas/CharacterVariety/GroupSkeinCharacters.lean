/-
The skein algebra of a group modulo nilpotent elements and the characters of the group.
-/
import Canon.CharacterVariety.Character
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.CharacterVariety.GroupSkein
import Canon.Lemmas.CharacterVariety.Helling
import Canon.Lemmas.CharacterVariety.TraceCoordinatePoints

/-!
# The skein algebra of a group and the regular functions on its characters

For a finitely generated group `G`, the homomorphisms of algebras from the skein algebra of `G`
over `ℂ` to `ℂ` are the maps `[g] ↦ tr ρ(g)` of the representations `ρ` of `G` in `SL₂(ℂ)`.
Since the skein algebra is finitely generated, its nilpotent elements are therefore the elements
that vanish at every representation, and the quotient by the nilradical is the ring of regular
functions on the set of characters.

## Main results

* `CharacterVariety.GroupSkeinAlgebra.isNilpotent_iff_forall_traceHom_eq_zero`: an element of the
  skein algebra is nilpotent if and only if it vanishes at every representation in `SL₂(ℂ)`.
* `CharacterVariety.exists_algEquiv_groupSkeinAlgebra_quotient_nilradical`: the skein algebra
  modulo its nilradical is the ring of regular functions on the set of characters.
-/

namespace CharacterVariety

open Matrix

variable {G : Type*} [Group G]

namespace GroupSkeinAlgebra

/-- **The nilpotent elements of the skein algebra of a finitely generated group** are the
elements that vanish at every representation in `SL₂(ℂ)`, that is, that are sent to zero by
the homomorphism `[g] ↦ tr ρ(g)` of every representation `ρ`. -/
theorem isNilpotent_iff_forall_traceHom_eq_zero [Group.FG G] (x : GroupSkeinAlgebra ℂ G) :
    IsNilpotent x ↔
      ∀ ρ : G →* SpecialLinearGroup (Fin 2) ℂ, traceHom (R := ℂ) ρ x = 0 := by
  constructor
  · intro hx ρ
    exact (hx.map (traceHom (R := ℂ) ρ)).eq_zero
  · intro h
    have : Algebra.FiniteType ℂ (GroupSkeinAlgebra ℂ G) := GroupSkeinAlgebra.finiteType
    refine Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ) fun f => ?_
    obtain ⟨ρ, hρ⟩ := exists_rep_of_traceIdentity (fun g => f (of ℂ g))
      (by show f (of ℂ 1) = 2; rw [of_one, map_ofNat])
      (fun g k => by
        show f (of ℂ (g * k)) + f (of ℂ (g * k⁻¹)) = f (of ℂ g) * f (of ℂ k)
        rw [← map_add, ← of_mul_of, map_mul])
    have hf : f = traceHom (R := ℂ) ρ :=
      algHom_ext fun g => by rw [traceHom_of]; exact (hρ g).symm
    rw [hf]
    exact h ρ

end GroupSkeinAlgebra

/-- **The coordinate ring of the set of characters is the skein algebra of the group modulo
nilpotent elements** (Przytycki–Sikora).  For a finitely generated group `G`, the quotient of
the skein algebra of `G` over `ℂ` by its nilradical is isomorphic to the ring of regular
functions on the set of characters, the class of `[g]` going to the trace function of `g`. -/
theorem exists_algEquiv_groupSkeinAlgebra_quotient_nilradical [Group.FG G] :
    ∃ e : (GroupSkeinAlgebra ℂ G ⧸ nilradical (GroupSkeinAlgebra ℂ G)) ≃ₐ[ℂ]
        characterCoordinateRing G,
      ∀ g : G, (e (Ideal.Quotient.mk _ (GroupSkeinAlgebra.of ℂ g)) : characterSet G → ℂ) =
        traceFunction g := by
  let φ : GroupSkeinAlgebra ℂ G →ₐ[ℂ] (characterSet G → ℂ) :=
    GroupSkeinAlgebra.lift traceFunction traceFunction_one_eq_two (fun g h => mul_comm _ _)
      traceFunction_mul_eq
  have hφ : ∀ g : G, φ (GroupSkeinAlgebra.of ℂ g) = traceFunction g :=
    fun g => GroupSkeinAlgebra.lift_of _ _ _ _ g
  have hrange : φ.range = characterCoordinateRing G := by
    rw [← Algebra.map_top, ← GroupSkeinAlgebra.adjoin_range_of, AlgHom.map_adjoin,
      ← Set.range_comp, characterCoordinateRing]
    congr 2
    funext g
    exact hφ g
  have heval : ∀ (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) (x : GroupSkeinAlgebra ℂ G),
      φ x (characterMapB ρ) = GroupSkeinAlgebra.traceHom (R := ℂ) ρ x := by
    intro ρ x
    have h : (Pi.evalAlgHom ℂ (fun _ : characterSet G => ℂ) (characterMapB ρ)).comp φ =
        GroupSkeinAlgebra.traceHom (R := ℂ) ρ :=
      GroupSkeinAlgebra.algHom_ext fun g => by
        rw [AlgHom.comp_apply, hφ, GroupSkeinAlgebra.traceHom_of]
        rfl
    exact DFunLike.congr_fun h x
  have hker : RingHom.ker (φ.rangeRestrict : GroupSkeinAlgebra ℂ G →+* φ.range) =
      nilradical (GroupSkeinAlgebra ℂ G) := by
    ext x
    rw [RingHom.mem_ker, mem_nilradical,
      GroupSkeinAlgebra.isNilpotent_iff_forall_traceHom_eq_zero]
    constructor
    · intro hx ρ
      rw [← heval]
      have h0 : φ x = 0 := congrArg Subtype.val hx
      rw [h0]
      rfl
    · intro hx
      apply Subtype.ext
      funext χ
      obtain ⟨ρ, hρ⟩ := χ.2
      have hχ : χ = characterMapB ρ := Subtype.ext hρ.symm
      show φ x χ = 0
      rw [hχ, heval]
      exact hx ρ
  refine ⟨((Ideal.quotientEquivAlgOfEq ℂ hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective φ.rangeRestrict_surjective)).trans
    (Subalgebra.equivOfEq _ _ hrange), fun g => ?_⟩
  exact hφ g

end CharacterVariety
