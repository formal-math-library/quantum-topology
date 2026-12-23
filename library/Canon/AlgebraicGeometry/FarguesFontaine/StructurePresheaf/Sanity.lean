import Canon.AlgebraicGeometry.FarguesFontaine.StructurePresheaf
import Mathlib.NumberTheory.Padics.PadicIntegers

universe u

open CategoryTheory Opposite TopologicalSpace Topology

namespace FarguesFontaine.StructurePresheafSanity

open FarguesFontaine

section General

variable (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O] (ϖ : O)

/-- The points of `Y_(0,∞)` are continuous for the `(p, [ϖ])`-adic topology of `W(O)`
(`(idealOfDefinition p ϖ).adicTopology`), the topology over which `huberPair` is built. -/
example (x : Y p ϖ) : @ValuativeRel.IsContinuous _ _ (idealOfDefinition p ϖ).adicTopology x.1 :=
  x.2.1

/-- `A⁺ = A`: the Huber pair is `(W(O), W(O))`. -/
example : @HuberPair.plus _ _ (idealOfDefinition p ϖ).adicTopology (huberPair p ϖ) = ⊤ := rfl

/-- At every point of `Spa(W(O), W(O))`, `|[ϖ]| < 1`: `[ϖ]` is topologically nilpotent for the
`(p, [ϖ])`-adic topology of `huberPair` (for the `p`-adic topology it need not be).
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
theorem spa_not_one_vle_teichmuller
    (x : @Spa (WittVector p O) _ (idealOfDefinition p ϖ).adicTopology (huberPair p ϖ)) :
    ¬ x.1.vle 1 (WittVector.teichmuller p ϖ) := by
  let _ : ValuativeRel (WittVector p O) := x.1
  let _ : TopologicalSpace (WittVector p O) := (idealOfDefinition p ϖ).adicTopology
  have hU : {a : WittVector p O | ¬ x.1.vle 1 a} ∈ 𝓝 (0 : WittVector p O) :=
    (x.2.1 1).mem_nhds x.1.not_vle_one_zero
  obtain ⟨n, -, hn⟩ := (idealOfDefinition p ϖ).hasBasis_nhds_zero_adic.mem_iff.1 hU
  have hϖ : WittVector.teichmuller p ϖ ∈ idealOfDefinition p ϖ :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  intro h
  have h' := ValuativeRel.pow_vle_pow h n
  rw [one_pow] at h'
  exact hn (Ideal.pow_mem_pow hϖ n) h'

/-- At every point of `Spa(W(O), W(O))`, `|a| ≤ 1` for all `a`. -/
example (x : @Spa (WittVector p O) _ (idealOfDefinition p ϖ).adicTopology (huberPair p ϖ))
    (a : WittVector p O) : x.1.vle a 1 :=
  x.2.2 a trivial

/-- Every point of `Y_(0,∞)` lands in `{|p[ϖ]| ≠ 0}` of `Spa(W(O), W(O))`. -/
example (x : Y p ϖ) : ¬ (Y.toSpa p ϖ x).1.vle
    ((p : WittVector p O) * WittVector.teichmuller p ϖ) 0 := x.2.2.2

/-- A point of `Spa(W(O), W(O))` with `|p[ϖ]| ≠ 0` comes from `Y_(0,∞)`. -/
example (x : @Spa (WittVector p O) _ (idealOfDefinition p ϖ).adicTopology (huberPair p ϖ))
    (hx : ¬ x.1.vle ((p : WittVector p O) * WittVector.teichmuller p ϖ) 0) :
    x ∈ Set.range (Y.toSpa p ϖ) := by
  rw [Y.range_toSpa]; exact ⟨fun t ht => absurd ht (Finset.notMem_empty t), hx⟩

/-- The presentation `({p[ϖ], p², [ϖ]²}, p[ϖ])`: its `T` generates `(p, [ϖ])²`, an open ideal, so
`U(T/s) = {|p| = |[ϖ]|, |p[ϖ]| ≠ 0}` is a rational subset in Huber's sense.

See more: caraiani-scholze-generic-part, Proposition 3.2.1, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
noncomputable def circlePresentation :
    @Spa.RationalPresentation (WittVector p O) _ (idealOfDefinition p ϖ).adicTopology :=
  let _ := (idealOfDefinition p ϖ).adicTopology
  let _ := Classical.decEq (WittVector p O)
  let t := WittVector.teichmuller p ϖ
  let q : WittVector p O := p
  { T := {q * t, q ^ 2, t ^ 2}
    s := q * t
    isOpen_span := by
      have hle : idealOfDefinition p ϖ ^ 2 ≤ Ideal.span (({q * t, q ^ 2, t ^ 2} : Finset _) :
          Set (WittVector p O)) := by
        rw [idealOfDefinition, pow_two, Ideal.span_mul_span']
        refine Ideal.span_le.2 ?_
        rintro _ ⟨a, ha, b, hb, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        simp only [Finset.coe_insert, Finset.coe_singleton]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Ideal.subset_span (by simp [q, pow_two])
        · exact Ideal.subset_span (by simp [q, t])
        · exact Ideal.subset_span (by simp [q, t, mul_comm])
        · exact Ideal.subset_span (by simp [t, pow_two])
      have h0 : ((idealOfDefinition p ϖ ^ 2 : Ideal (WittVector p O)) : Set (WittVector p O)) ∈
          𝓝 (0 : WittVector p O) :=
        (idealOfDefinition p ϖ).hasBasis_nhds_zero_adic.mem_of_mem trivial
      exact AddSubgroup.isOpen_of_mem_nhds
        (Ideal.span (({q * t, q ^ 2, t ^ 2} : Finset _) : Set (WittVector p O))).toAddSubgroup
        (Filter.mem_of_superset h0 hle) }

/-- The rational subset `U({p[ϖ], p², [ϖ]²} / p[ϖ])` lies in the image of `Y_(0,∞)`, so it is
one of the rational subsets that `O_Y(Y_(0,∞))` is built from.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
theorem circle_subset_range :
    let _ := (idealOfDefinition p ϖ).adicTopology
    Spa.rationalOpen (huberPair p ϖ) (circlePresentation p ϖ).T (circlePresentation p ϖ).s ⊆
      Set.range (Y.toSpa p ϖ) := by
  intro _
  rintro x ⟨-, hx⟩
  rw [Y.range_toSpa]
  exact ⟨fun t ht => absurd ht (Finset.notMem_empty t), hx⟩

/-- Every `a ∈ W(O)` gives a section of `O_Y` over every open `U`: its component on each
rational subset `U(T/s)` in the image of `U` is the image of `a` in `A⟨T/s⟩`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
theorem exists_const_section (U : Opens (Y p ϖ)) (a : WittVector p O) :
    let _ := (idealOfDefinition p ϖ).adicTopology
    ∃ f : Spa.structureSections (huberPair p ϖ) (Y.toSpa p ϖ '' U),
      ∀ q, f.1 q = q.1.toCompletedRing a := by
  intro _
  refine ⟨⟨fun q => q.1.toCompletedRing a, ?_⟩, fun q => rfl⟩
  intro q q' _ φ _ hc
  exact congrArg (fun g => g a) hc

/-- `O_Y(U)` is `O_{Spa}` on the image of `U`, so the section above is a section of `O_Y`. -/
example (U : Opens (Y p ϖ)) :
    (((Y.structurePresheaf p ϖ).obj (op U) : TopCommRingCat) : Type u) =
      @Spa.structureSections (WittVector p O) _ (idealOfDefinition p ϖ).adicTopology
        (huberPair p ϖ) (Y.toSpa p ϖ '' U) := rfl

/-- The section of `a` over `Y_(0,∞)` has component `a` on the genuine rational subset
`U({p[ϖ], p², [ϖ]²} / p[ϖ])`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
theorem const_section_circle (a : WittVector p O) :
    let _ := (idealOfDefinition p ϖ).adicTopology
    ∃ f : (Y.structurePresheaf p ϖ).obj (op ⊤),
      (show Spa.structureSections (huberPair p ϖ) (Y.toSpa p ϖ '' (⊤ : Opens (Y p ϖ))) from f).1
        ⟨circlePresentation p ϖ, fun x hx => by
          obtain ⟨y, rfl⟩ := circle_subset_range p ϖ hx
          exact ⟨y, trivial, rfl⟩⟩ = (circlePresentation p ϖ).toCompletedRing a := by
  intro _
  obtain ⟨f, hf⟩ := exists_const_section p ϖ ⊤ a
  exact ⟨f, hf _⟩

end General

section Concrete

/-- The ring map `W(ℤ₂) → ℚ₂`, `x ↦ x₀`: the zeroth ghost component, then `ℤ₂ ⊆ ℚ₂`.

See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
noncomputable def ghostZero : WittVector 2 ℤ_[2] →+* ℚ_[2] :=
  PadicInt.Coe.ringHom.comp (WittVector.ghostComponent 0)

/-- `ghostZero` on the Teichmüller representative of `2`.

See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
theorem ghostZero_teichmuller : ghostZero (WittVector.teichmuller 2 2) = 2 := by
  show ((WittVector.ghostComponent 0 (WittVector.teichmuller 2 (2 : ℤ_[2])) : ℤ_[2]) : ℚ_[2]) = 2
  rw [WittVector.ghostComponent_teichmuller, pow_zero, pow_one]
  norm_cast

/-- `ghostZero` on `2`.

See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
theorem ghostZero_two : ghostZero (2 : ℕ) = 2 := by
  rw [map_natCast]
  norm_cast

/-- A point of `Y_(0,∞)` for `O = ℤ₂`, `ϖ = 2`: `a ↦ |a₀|₂` on `W(ℤ₂)` (in the declared wider
regime: `ℤ₂` is not the ring of integers of a field of characteristic `p`).
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
noncomputable def twoPoint : Y 2 (2 : ℤ_[2]) :=
  Y.ofRingHom 2 ghostZero (fun a => PadicInt.norm_le_one _)
    Padic.norm_p_lt_one
    (by
      rw [ghostZero_teichmuller]
      exact_mod_cast (Padic.norm_p_lt_one (p := 2)))
    (by
      rw [map_mul, ghostZero_two, ghostZero_teichmuller]
      norm_num)

/-- `Y_(0,∞)` is not empty at `O = ℤ₂`, `ϖ = 2`. -/
example : Nonempty (Y 2 (2 : ℤ_[2])) := ⟨twoPoint⟩

/-- At the image of `twoPoint` in `Spa`, `|a| ≤ |b|` iff `‖a₀‖₂ ≤ ‖b₀‖₂`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
theorem toSpa_twoPoint_vle (a b : WittVector 2 ℤ_[2]) :
    (Y.toSpa 2 (2 : ℤ_[2]) twoPoint).1.vle a b ↔ ‖ghostZero a‖ ≤ ‖ghostZero b‖ := by
  show NormedField.valuation (ghostZero a) ≤ NormedField.valuation (ghostZero b) ↔ _
  simp only [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm]

/-- At the image of `twoPoint`: `|[2]| = |2|`, and `|2| < 1`. -/
example : (Y.toSpa 2 (2 : ℤ_[2]) twoPoint).1.vle (WittVector.teichmuller 2 2) (2 : ℕ) ∧
    (Y.toSpa 2 (2 : ℤ_[2]) twoPoint).1.vle (2 : ℕ) (WittVector.teichmuller 2 2) ∧
    ¬ (Y.toSpa 2 (2 : ℤ_[2]) twoPoint).1.vle 1 (2 : ℕ) := by
  simp only [toSpa_twoPoint_vle, ghostZero_teichmuller, ghostZero_two, map_one]
  refine ⟨le_rfl, le_rfl, ?_⟩
  rw [not_le, norm_one]
  exact_mod_cast (Padic.norm_p_lt_one (p := 2))

/-- The image of `twoPoint` lies in the rational subset `U({p[ϖ], p², [ϖ]²} / p[ϖ])`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
theorem twoPoint_mem_circle :
    let _ := (idealOfDefinition 2 (2 : ℤ_[2])).adicTopology
    Y.toSpa 2 (2 : ℤ_[2]) twoPoint ∈ Spa.rationalOpen (huberPair 2 (2 : ℤ_[2]))
      (circlePresentation 2 (2 : ℤ_[2])).T (circlePresentation 2 (2 : ℤ_[2])).s := by
  intro _
  have e : ghostZero ((2 : ℕ) * WittVector.teichmuller 2 (2 : ℤ_[2])) = 4 := by
    rw [map_mul, ghostZero_two, ghostZero_teichmuller]; norm_num
  have hs : (circlePresentation 2 (2 : ℤ_[2])).s =
      (2 : ℕ) * WittVector.teichmuller 2 (2 : ℤ_[2]) := rfl
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [circlePresentation, Finset.mem_insert, Finset.mem_singleton] at ht
    rw [toSpa_twoPoint_vle, hs]
    rcases ht with rfl | rfl | rfl
    · exact le_rfl
    · rw [e, map_pow, ghostZero_two]; norm_num
    · rw [e, map_pow, ghostZero_teichmuller]; norm_num
  · show ¬ (Y.toSpa 2 (2 : ℤ_[2]) twoPoint).1.vle
      ((2 : ℕ) * WittVector.teichmuller 2 (2 : ℤ_[2])) 0
    rw [toSpa_twoPoint_vle, e, map_zero]
    norm_num

/-- For `O = ℤ₂`, `ϖ = 2`, the ideal generated by `∅` is not open: `{|p[ϖ]| ≠ 0}` has no
rational presentation with `T = ∅`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
theorem not_isOpen_span_empty :
    ¬ @IsOpen _ (idealOfDefinition 2 (2 : ℤ_[2])).adicTopology
      ((Ideal.span (∅ : Set (WittVector 2 ℤ_[2])) : Ideal _) : Set (WittVector 2 ℤ_[2])) := by
  let _ := (idealOfDefinition 2 (2 : ℤ_[2])).adicTopology
  intro h
  obtain ⟨n, -, hn⟩ := (idealOfDefinition 2 (2 : ℤ_[2])).hasBasis_nhds_zero_adic.mem_iff.1
    (h.mem_nhds (Ideal.zero_mem _))
  have hmem := hn (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _) :
    ((2 : ℕ) : WittVector 2 ℤ_[2]) ∈ idealOfDefinition 2 (2 : ℤ_[2])) n)
  rw [SetLike.mem_coe, Ideal.span_empty, Ideal.mem_bot] at hmem
  have h2 := congrArg ghostZero hmem
  rw [map_pow, ghostZero_two, map_zero] at h2
  exact two_ne_zero (pow_eq_zero_iff'.1 h2).1

/-- Hence every rational presentation of `W(ℤ₂)` (`(2, [2])`-adic topology) has `T ≠ ∅`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
theorem rationalPresentation_T_ne_empty :
    let _ := (idealOfDefinition 2 (2 : ℤ_[2])).adicTopology
    ∀ q : Spa.RationalPresentation (WittVector 2 ℤ_[2]), q.T ≠ ∅ := by
  intro _ q hT
  have h := q.isOpen_span
  rw [hT, Finset.coe_empty] at h
  exact not_isOpen_span_empty h

/-- Over `O = ℤ₂`, `ϖ = 2`: the section of `[2]` over `Y_(0,∞)` has component `[2]` on the
rational subset `U({2[2], 4, [2]²} / 2[2])`, which is not empty (it holds `twoPoint`). -/
example :
    let _ := (idealOfDefinition 2 (2 : ℤ_[2])).adicTopology
    (∃ f : (Y.structurePresheaf 2 (2 : ℤ_[2])).obj (op ⊤),
      (show Spa.structureSections (huberPair 2 (2 : ℤ_[2]))
          (Y.toSpa 2 (2 : ℤ_[2]) '' (⊤ : Opens (Y 2 (2 : ℤ_[2])))) from f).1
        ⟨circlePresentation 2 (2 : ℤ_[2]), fun x hx => by
          obtain ⟨y, rfl⟩ := circle_subset_range 2 (2 : ℤ_[2]) hx
          exact ⟨y, trivial, rfl⟩⟩ =
        (circlePresentation 2 (2 : ℤ_[2])).toCompletedRing (WittVector.teichmuller 2 2)) ∧
    Y.toSpa 2 (2 : ℤ_[2]) twoPoint ∈ Spa.rationalOpen (huberPair 2 (2 : ℤ_[2]))
      (circlePresentation 2 (2 : ℤ_[2])).T (circlePresentation 2 (2 : ℤ_[2])).s :=
  ⟨const_section_circle 2 (2 : ℤ_[2]) _, twoPoint_mem_circle⟩

end Concrete

end FarguesFontaine.StructurePresheafSanity
