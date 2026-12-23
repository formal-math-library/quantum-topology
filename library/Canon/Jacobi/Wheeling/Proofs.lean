import Canon.Jacobi.Wheeling.Statements
import Canon.Lemmas.Jacobi.Wheeling.WheelSites
import Canon.Lemmas.Jacobi.Wheeling.ModuleSites
import Canon.Lemmas.Jacobi.Wheeling.ModuleStrand
import Canon.Lemmas.Jacobi.Wheeling.ModuleContract

/-!
# The Wheeling theorem: proof

The map `χ ∘ ∂_Ω` from the algebra of open Jacobi diagrams to the algebra of Jacobi diagrams on a
circle is a linear bijection that carries the disjoint union to the connected sum. The proof is
diagrammatic and uses no knot theory: the product formula on a strand is the image, in the space
of Jacobi diagrams on a strand and two plain colours, of a solution of the Kashiwara–Vergne
equations whose Duflo function has the modified Bernoulli numbers as coefficients
(`Jacobi.wheeling_of_isWheelMap`), and the strand is then closed into a circle.
-/

namespace Jacobi

/-- **The Wheeling theorem**, proved. Over a field `k` of characteristic zero the composite
`χ ∘ ∂_Ω` of the wheeling map of the algebra of open Jacobi diagrams with the symmetrization map
to the algebra of Jacobi diagrams on an oriented circle is a linear bijection that carries the
disjoint union of any two elements to the connected sum of their images.

Route: the sources prove the product formula with the Kontsevich integral; Chmutov, Duzhin and
Mostovoy follow Bar-Natan, Le and Thurston, whose §4 runs as follows. For the integral `H` of the
open Hopf link, a bead `x` on a wire `z`, the isotopy of the connected sum of two Hopf links with
the Hopf link whose bead is doubled gives `H(z; x) # H(z; y) = Δ H(z; x)`, by the formulas for
connected sums and for disconnected cables; gluing open diagrams into the legs of the bead
(Lemmas 4.1 and 4.3) makes the map of `H` multiplicative (Lemma 4.4); its part of mapping degree
zero is `χ ∘ ∂_Ω'` for a series of wheels `Ω'` with unknown coefficients (Lemmas 4.2 and 4.5);
and `Ω' = Ω` by a computation in `sl₂` (§4.5). Departure: the Kontsevich integral, the two
formulas for it and the computation in `sl₂` are not used, and no knot enters. The identity of
the Hopf link is proved directly, modulo link relators, for the kernel `Ω_x exp(X)` that the
sources find as the part of mapping degree zero of `H`; the proof is the diagrammatic form of
the argument by which a solution of the Kashiwara–Vergne equations makes the Duflo map
multiplicative, after Kashiwara and Vergne and after Alekseev and Torossian. The gluing lemmas
of the sources are kept. (1) Bijectivity, `Jacobi.symmetrizationAt_comp_wheelingMap_bijective`,
as in the sources: the wheeling map is
invertible (`Jacobi.wheelingMap_bijective`) and the symmetrization map is onto and one-to-one
(`Jacobi.symmetrizationAt_surjective`, `Jacobi.symmetrizationAt_injective_of_circle`). (2) The
product formula for diagrams on a strand `z`,
`Jacobi.symmetrizationAt_wheelingMap_union_of_isWheelMap`, is read off from kernels in the space
of diagrams on `z` and two plain colours `x`, `y`: gluing an open diagram `a` into the legs of
colour `x` of the kernel `Ω_x exp(X)`, `X` the strut from `z` to `x`, and keeping the terms
without legs of colour `x` gives `χ (∂_Ω a)`
(`Jacobi.TangleSpace.sum_legFree_diffOp_component_kernel`, which is Lemma 4.5 for `Ω`, by the
adjunction `Jacobi.legFree_diffOp_union` of Lemma 4.2); gluing `a` and `b` into the doubled
kernel is gluing their disjoint union into the kernel
(`Jacobi.TangleSpace.legFree_diffOp_diffOp_doublingSeries_kernel`, Lemma 4.1); this gluing kills
the link relators at `x` and at `y` (`Jacobi.TangleSpace.legFree_legFree_diffOp_diffOp_eq_zero`,
Lemma 4.3); and so the formula follows
(`Jacobi.TangleSpace.symmetrizationAt_wheelingMap_union_of_kernel`) from the identity of kernels
`Ω_x exp(X) Ω_y exp(Y) = Δ (Ω_x exp(X))` modulo link relators, where `Δ` doubles the colour `x`
into `x` and `y`: `Jacobi.TangleSpace.component_kernel_mul_kernel_sub_mem`. (3) This identity is
the image of a solution of the Kashiwara–Vergne equations whose Duflo function has the modified
Bernoulli numbers as its even coefficients (`KV.exists_solution_modifiedBernoulli`: a solution
exists by the theorem of Alekseev and Torossian, `KV.exists_isSolution_tau`; the map `χ ∘ ∂` of
its Duflo function is multiplicative on the invariants of every finite-dimensional Lie
superalgebra, `LieSuper.Duflo.dufloMapOf_mul`; and for `gl(1|1)` this fixes the coefficients,
`LieSuper.Duflo.coeff_eq_modifiedBernoulli_of_mul`, in place of the computation in `sl₂`): Lie
series are evaluated on the two struts, the tangential derivation of the solution acts by
grafting combs, which produces link relators (`Jacobi.TangleSpace.graft_comb_struts`), and its
divergence is carried by a map of wheels (`KV.expOp_add_mulLeft_kernel_modifiedBernoulli`).
(4) The map of wheels is `Jacobi.TangleSpace.whPoly`, which sends a word in `x` and `y` to the
signed wheel whose legs are coloured by the letters of the word: it has the properties asked for
in (3) (`Jacobi.TangleSpace.isWheelMap_whPoly_of_nodup`) because grafting a comb into a wheel
acts on the word of the wheel by the tangential derivation of the comb
(`Jacobi.TangleSpace.graftAt_a_wheel`) and merging the root of a comb into its own legs gives the
wheels of its divergence (`Jacobi.TangleSpace.fuseSum_a_of_realizes`); both are consequences of
the Jacobi and antisymmetry relations for wheels closed from paths with teeth
(`Jacobi.TangleSpace.recolourAll_fuseSum_foldr_app`). (5) Closing the strand into a circle
carries the product of diagrams on the strand to the connected sum
(`Jacobi.TangleSpace.closeIntervalAt_stack`), so that the formula on the strand gives the
formula on the circle (`Jacobi.symmetrizationAt_eq_connSum_of_eq_stack`). The steps are
assembled in `Jacobi.wheeling_of_isWheelMap`, here applied to six sites: the strand, the two
colours of the variables and three more plain colours for the calculus of wheels
(`Jacobi.wheelKinds`). -/
theorem wheeling_theorem_proved (k : Type*) [Field k] [CharZero k] :
    Function.Bijective
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) ∘ₗ
          wheelingMap k () (Or.inl rfl)) ∧
      ∀ x y : OpenSpace k,
        symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
            (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (wheelingMap k () (Or.inl rfl)
              (TangleSpace.union k _ () (Or.inl rfl) x y))
          = TangleSpace.connSum k _ () (Or.inr rfl)
              (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
                (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
                (wheelingMap k () (Or.inl rfl) x))
              (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
                (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
                (wheelingMap k () (Or.inl rfl) y)) := by
  have : Fact (∀ s, wheelKinds s = SiteKind.interval ∨ wheelKinds s = SiteKind.asterisk) :=
    ⟨wheelKinds_eq_interval_or_asterisk⟩
  exact wheeling_of_isWheelMap wheelKinds_variable injective_wheelVariable wheelKinds_zero
    (TangleSpace.isWheelMap_whPoly_of_nodup (e := 3) (ρ := 4) (t := 5) wheelKinds_variable
      wheelKinds_three wheelKinds_four wheelKinds_five nodup_wheelColours)

open TangleSpace in
/-- **The Wheeling theorem for the diagrams of links with two components**, proved. Over a field `k`
of characteristic zero the map `Φ_x = χ_x ∘ (∂_Ω)_x`, from the open diagrams with legs of the
colours `x = 0` and `y = 1` subject to the link relations to the diagrams with the legs of colour
`x` on a circle, is a linear bijection that carries the disjoint union with an open diagram `b` at
the colour `x` to the connected sum with `Φ b` along the circle.

Route: the source leaves the proof to the reader, as essentially that of the Wheeling theorem, which
it deduces from the Kontsevich integral of the Hopf link, the formula for its cable and a
computation in `sl₂`. Departure: none of the three is used and no knot enters; the proof continues
the diagrammatic proof of the Wheeling theorem above. (1) Bijectivity is
`Jacobi.symmetrizationAt_comp_wheelingMap_bijective`. (2) The product formula on the circle, with
link relations at both colours, follows from the formula for `x` plain and placed on a strand, `y`
still with link relations (`Jacobi.symmetrizationAt_wheelingMap_union_of_interval`): imposing link
relations commutes with the disjoint union and the wheeling map, and closing the strand carries the
connected sum to the connected sum. (3) The formula on the strand follows from the same formula for
plain colours `x`, `y` up to link relators at `y`
(`Jacobi.symmetrizationAt_wheelingMap_union_of_sub_mem_linkRelators`): the two sides are compared in
the space of diagrams on the six sites `Jacobi.wheelKinds`, whose link relators restrict to link
relators (`Jacobi.TangleSpace.restrictSites_mem_linkRelators`) and vanish when the link relations
are imposed. (4) On the six sites, in which the two colours are read with `x` at a plain colour and
with `x` on the strand (`Jacobi.wheelColourInv`, `Jacobi.wheelStrandInv`), the difference of the two
sides is a combination of link relators
(`Jacobi.TangleSpace.symmetrizationAt_wheelingMap_union_sub_mem_linkRelators`, which is
`Jacobi.TangleSpace.symmetrizationAt_wheelingMap_union_sub_mem_of_contraction` for the contraction
`Jacobi.TangleSpace.contract`): the map `χ ∘ ∂_Ω` at a colour is the contraction of that colour with
a second colour of the kernel `Ω exp` on the strand, because contracting struts places legs on the
strand in all orders (`Jacobi.TangleSpace.contract_struts_mul_embedSites`) and contracting is
adjoint to the diagrammatic differential operators (`Jacobi.TangleSpace.contract_colourHom_mul`,
`Jacobi.TangleSpace.contract_colourHom_mul_right`); the contraction is linear over the diagrams
without legs of the two colours (`Jacobi.TangleSpace.contract_mul_of_legFree_eq_left`); the identity
of kernels of the Wheeling theorem holds up to link relators
(`Jacobi.TangleSpace.component_kernel_mul_kernel_sub_mem`, with the map of wheels
`Jacobi.TangleSpace.isWheelMap_whPoly_of_nodup`); and the contraction carries these link relators,
times a diagram with legs of the colours `x` and `y`, to link relators at `y`
(`Jacobi.TangleSpace.contract_legFree_legFree_mul_embedSites_mem`), by the Kirchhoff law on that
diagram. -/
theorem wheeling_theorem_module_proved (k : Type*) [Field k] [CharZero k] :
    Function.Bijective
        (symmetrizationAt k (0 : Fin 2) ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
          ![SiteKind.circle, SiteKind.circledAsterisk] (Or.inr ⟨Or.inr rfl, rfl⟩)
          (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩) ∘ₗ
          wheelingMap k (0 : Fin 2) (Or.inr rfl)) ∧
      ∀ (b : OpenSpace k)
        (u : TangleSpace k ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]),
        symmetrizationAt k (0 : Fin 2) ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
            ![SiteKind.circle, SiteKind.circledAsterisk] (Or.inr ⟨Or.inr rfl, rfl⟩)
            (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
            (wheelingMap k (0 : Fin 2) (Or.inr rfl)
              (TangleSpace.union k _ (0 : Fin 2) (Or.inr rfl) b u))
          = TangleSpace.connSum k _ (0 : Fin 2) (Or.inr rfl)
              (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
                (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
                (wheelingMap k () (Or.inl rfl) b))
              (symmetrizationAt k (0 : Fin 2)
                ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
                ![SiteKind.circle, SiteKind.circledAsterisk] (Or.inr ⟨Or.inr rfl, rfl⟩)
                (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
                (wheelingMap k (0 : Fin 2) (Or.inr rfl) u)) := by
  have : Fact (∀ t : Fin 2, ![SiteKind.interval, SiteKind.asterisk] t = SiteKind.interval ∨
      ![SiteKind.interval, SiteKind.asterisk] t = SiteKind.asterisk) :=
    ⟨interval_asterisk_eq_interval_or_asterisk⟩
  exact
    ⟨symmetrizationAt_comp_wheelingMap_bijective ⟨Or.inr rfl, rfl⟩ _
        (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩),
      symmetrizationAt_wheelingMap_union_of_interval
        (κ₀ := ![SiteKind.asterisk, SiteKind.circledAsterisk])
        (κ₁ := ![SiteKind.interval, SiteKind.circledAsterisk])
        (κ := ![SiteKind.circledAsterisk, SiteKind.circledAsterisk])
        (κ' := ![SiteKind.circle, SiteKind.circledAsterisk]) rfl rfl ⟨Or.inr rfl, rfl⟩
        (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
        (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
        (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
        (Fin.forall_fin_two.mpr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl rfl⟩)
        (fun b => symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (wheelingMap k () (Or.inl rfl) b))
        (symmetrizationAt_wheelingMap_union_of_sub_mem_linkRelators
          (κ₀ := ![SiteKind.asterisk, SiteKind.asterisk])
          (κ₁ := ![SiteKind.interval, SiteKind.asterisk])
          (κ₀' := ![SiteKind.asterisk, SiteKind.circledAsterisk])
          (κ₁' := ![SiteKind.interval, SiteKind.circledAsterisk]) (a := 0) (p := 1)
          isPartialInv_wheelStrandInv wheelKinds_strandReading rfl rfl
          (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩) rfl rfl
          (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
          (Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩)
          (Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩)
          rfl rfl wheelKinds_zero
          (symmetrizationAt_wheelingMap_union_sub_mem_linkRelators k wheelKinds
            ![SiteKind.asterisk, SiteKind.asterisk] ![SiteKind.interval, SiteKind.asterisk]
            isPartialInv_wheelColourInv isPartialInv_wheelStrandInv wheelKinds_colourReading
            wheelKinds_strandReading (x := 1) (y := 2) (a := 0) (q := 1) wheelKinds_one
            wheelKinds_two wheelKinds_four rfl rfl interval_asterisk_eq_asterisk_asterisk
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) strandReading_eq_colourReading rfl rfl
            (by decide)
            (fun d => component_kernel_mul_kernel_sub_mem wheelKinds_variable
              injective_wheelVariable wheelKinds_zero
              (isWheelMap_whPoly_of_nodup (e := 3) (ρ := 4) (t := 5) wheelKinds_variable
                wheelKinds_three wheelKinds_four wheelKinds_five nodup_wheelColours) d)))⟩

end Jacobi
