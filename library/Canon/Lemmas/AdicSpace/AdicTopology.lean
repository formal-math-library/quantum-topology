import Canon.Topology.Algebra.HuberRing

/-!
# Adic rings with a finitely generated ideal of definition are Huber rings

A commutative ring `A` with the `I`-adic topology of a finitely generated ideal `I` is a Huber
ring: `A` is a ring of definition of itself. Every element of `A` is power-bounded, so `A` is a
ring of integral elements of `A` and `(A, A)` is a Huber pair.
-/

universe u

namespace Ideal

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The `I`-adic topology is a ring topology. -/
theorem isTopologicalRing_adicTopology : @IsTopologicalRing A I.adicTopology _ :=
  (Ideal.nonarchimedean I).toIsTopologicalRing

/-- The subring `⊤` of an `I`-adic ring `A` is adic, for the ideal of `⊤` that corresponds to
`I`. -/
theorem isAdic_top_adicTopology :
    @IsAdic (⊤ : Subring A) _ (@instTopologicalSpaceSubtype _ _ I.adicTopology)
      (I.map ((Subring.topEquiv.symm : A ≃+* (⊤ : Subring A)) : A →+* (⊤ : Subring A))) := by
  let _ := I.adicTopology
  have := isTopologicalRing_adicTopology I
  have hpow : ∀ n, (((I.map ((Subring.topEquiv.symm : A ≃+* (⊤ : Subring A)) :
      A →+* (⊤ : Subring A))) ^ n : Ideal (⊤ : Subring A)) : Set (⊤ : Subring A)) =
        Subtype.val ⁻¹' ((I ^ n : Ideal A) : Set A) := by
    intro n
    rw [← Ideal.map_pow, Ideal.map_comap_of_equiv]
    rfl
  refine isAdic_iff.2 ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [hpow]
    exact continuous_subtype_val.isOpen_preimage _ (I.openAddSubgroup n).isOpen'
  · rw [nhds_induced, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨n, -, hn⟩ := I.hasBasis_nhds_zero_adic.mem_iff.1 ht
    exact ⟨n, by rw [hpow]; exact fun x hx => hts (hn hx)⟩

/-- Every element of an `I`-adic ring is power-bounded: `Iⁿ` is stable under multiplication by
the powers of any element. -/
theorem isPowerBounded_adicTopology (x : A) : @IsPowerBounded A _ I.adicTopology x := by
  intro U hU
  obtain ⟨n, -, hn⟩ := I.hasBasis_nhds_zero_adic.mem_iff.1 hU
  exact ⟨_, I.hasBasis_nhds_zero_adic.mem_of_mem trivial, fun v hv s _ =>
    hn (Ideal.mul_mem_right _ _ hv)⟩

/-- An `I`-adic ring with `I` finitely generated is a ring of definition of itself. -/
theorem isRingOfDefinition_top_adicTopology (hI : I.FG) :
    @Subring.IsRingOfDefinition A _ I.adicTopology ⊤ := by
  let _ := I.adicTopology
  refine ⟨?_, I.map ((Subring.topEquiv.symm : A ≃+* (⊤ : Subring A)) : A →+* (⊤ : Subring A)),
    Ideal.FG.map hI _, ?_⟩
  · rw [Subring.coe_top]; exact isOpen_univ
  · exact isAdic_top_adicTopology I

/-- An `I`-adic ring with `I` finitely generated is a Huber ring. -/
theorem isHuberRing_adicTopology (hI : I.FG) : @IsHuberRing A _ I.adicTopology := by
  let _ := I.adicTopology
  have := isTopologicalRing_adicTopology I
  exact ⟨⟨⊤, isRingOfDefinition_top_adicTopology I hI⟩⟩

/-- An `I`-adic ring `A` is a ring of integral elements of itself: it is open, integrally closed
in `A`, and consists of power-bounded elements. -/
theorem isRingOfIntegralElements_top_adicTopology :
    @Subring.IsRingOfIntegralElements A _ I.adicTopology ⊤ :=
  ⟨by rw [Subring.coe_top]; exact @isOpen_univ _ I.adicTopology,
    isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} _ => ⟨⟨x, trivial⟩, rfl⟩⟩,
    fun x _ => isPowerBounded_adicTopology I x⟩

end Ideal
