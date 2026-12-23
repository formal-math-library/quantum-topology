import Canon.CharacterVariety.VarietyRestriction
import Canon.CharacterVariety.SchemeRestriction
import Canon.CharacterVariety.ReducedVariety.Sanity
import Canon.CharacterVariety.PeripheralIdeal.Sanity
import Canon.CharacterVariety.CharRing.Sanity
import Canon.Lemmas.AlgebraicGeometry.SpecOverPoints
import Canon.Lemmas.CharacterVariety.CharRingRestriction
import Canon.Lemmas.CharacterVariety.CharRingTraces
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.CharacterVariety.SL2
import Canon.Lemmas.RingTheory.QuotientNilradicalHom

/-!
# Tests for the restriction morphism of character varieties

The restriction morphism sends the point of the character variety of `G` defined by a
representation `ρ` to the point of the character variety of `P` defined by `ρ ∘ i`, and for a
finitely generated group `G` it is the only morphism over `ℂ` that does so.  It is the
morphism that the restriction map of character schemes induces on the reduced subschemes, and
the only one compatible with it.  Its homomorphism of coordinate rings carries the class of the
trace of `γ` to the class of the trace of `i γ`.  The restriction morphism of the identity is
the identity, and that of a composite is the composite in the opposite order; an inner
automorphism of `G` does not change it.  For the unknot, whose group is infinite cyclic with
trivial longitude, the trace of the longitude is `2` on the image of the restriction morphism
to the character variety of the torus, and the restriction morphism is not an isomorphism; the
same holds for every peripheral pair of the great circle of the 3-sphere.  For every peripheral
pair of the trefoil knot the trace of the longitude is not `2` on the image, and the
restriction morphism is not an isomorphism either: the function `((tr μ⁶ℓ)² - 4) (tr ℓ - 2)`,
which is not zero on the character variety of the torus, vanishes on the image.
-/

namespace CharacterVariety.CharacterVarietyRestrictionSanity

open AlgebraicGeometry CategoryTheory Matrix
open peripheralIdeal (restrictionHom)

/-! ### The homomorphism of coordinate rings -/

/-- The homomorphism of coordinate rings of the restriction morphism carries the class of an
element of the character ring of `P` to the class of its image in the character ring of `G`. -/
theorem algHomOfHom_reducedCharacterVariety_map_mk {P G : Type} [Group P] [Group G]
    (i : P →* G) (t : CharRing ℂ P) :
    SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G ⧸ nilradical (CharRing ℂ G))
        (B := CharRing ℂ P ⧸ nilradical (CharRing ℂ P)) (reducedCharacterVariety.map i)
        (Ideal.Quotient.mk _ t) = Ideal.Quotient.mk _ (restrictionHom i t) := by
  rw [reducedCharacterVariety.map, SpecOver.algHomOfHom_homOfAlgHom]
  rfl

/-- The homomorphism of coordinate rings of the restriction morphism carries the class of the
trace of `γ` to the class of the trace of `i γ`. -/
theorem algHomOfHom_reducedCharacterVariety_map_tr {P G : Type} [Group P] [Group G]
    (i : P →* G) (γ : P) :
    SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G ⧸ nilradical (CharRing ℂ G))
        (B := CharRing ℂ P ⧸ nilradical (CharRing ℂ P)) (reducedCharacterVariety.map i)
        (Ideal.Quotient.mk _ (CharRing.tr ℂ P γ)) =
      Ideal.Quotient.mk _ (CharRing.tr ℂ G (i γ)) := by
  rw [algHomOfHom_reducedCharacterVariety_map_mk, PeripheralIdealSanity.restrictionHom_tr]

/-- A morphism over `ℂ` between the character varieties whose homomorphism of coordinate rings
carries the class of the trace of `γ` to the class of the trace of `i γ`, for every `γ`, is the
restriction morphism. -/
theorem eq_reducedCharacterVariety_map_of_tr {P G : Type} [Group P] [Group G] (i : P →* G)
    (g : reducedCharacterVariety G ⟶ reducedCharacterVariety P)
    (h : ∀ γ : P, SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G ⧸ nilradical (CharRing ℂ G))
        (B := CharRing ℂ P ⧸ nilradical (CharRing ℂ P)) g
        (Ideal.Quotient.mk _ (CharRing.tr ℂ P γ)) =
      Ideal.Quotient.mk _ (CharRing.tr ℂ G (i γ))) :
    g = reducedCharacterVariety.map i := by
  have hcomp : (SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G ⧸ nilradical (CharRing ℂ G))
      (B := CharRing ℂ P ⧸ nilradical (CharRing ℂ P)) g).comp
        (Ideal.Quotient.mkₐ ℂ (nilradical (CharRing ℂ P))) =
      (Ideal.Quotient.mkₐ ℂ (nilradical (CharRing ℂ G))).comp (restrictionHom i) := by
    refine AlgHom.ext_of_adjoin_eq_top (CharRing.adjoin_range_tr ℂ P) ?_
    rintro _ ⟨γ, rfl⟩
    rw [AlgHom.comp_apply, AlgHom.comp_apply, PeripheralIdealSanity.restrictionHom_tr]
    exact h γ
  have hq : SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G ⧸ nilradical (CharRing ℂ G))
      (B := CharRing ℂ P ⧸ nilradical (CharRing ℂ P)) g =
      Ideal.quotientMapₐ (nilradical (CharRing ℂ G)) (restrictionHom i) fun _ hx =>
        (mem_nilradical.1 hx).map (restrictionHom i) := by
    apply Ideal.Quotient.algHom_ext
    refine AlgHom.ext fun t => ?_
    exact congrArg (fun φ : CharRing ℂ P →ₐ[ℂ] CharRing ℂ G ⧸ nilradical (CharRing ℂ G) => φ t)
      hcomp
  rw [reducedCharacterVariety.map, ← hq]
  exact (SpecOver.homOfAlgHom_algHomOfHom _).symm

/-! ### Functoriality -/

/-- The restriction morphism of the identity is the identity. -/
theorem reducedCharacterVariety_map_id (G : Type) [Group G] :
    reducedCharacterVariety.map (MonoidHom.id G) = 𝟙 (reducedCharacterVariety G) := by
  rw [reducedCharacterVariety.map]
  refine Eq.trans (congrArg SpecOver.homOfAlgHom ?_) SpecOver.homOfAlgHom_id
  apply Ideal.Quotient.algHom_ext
  refine AlgHom.ext fun t => ?_
  show Ideal.Quotient.mk _ (restrictionHom (MonoidHom.id G) t) = Ideal.Quotient.mk _ t
  rw [PeripheralIdealSanity.restrictionHom_id]
  rfl

/-- The restriction morphism of a composite is the composite of the restriction morphisms, in
the opposite order. -/
theorem reducedCharacterVariety_map_comp {P G H : Type} [Group P] [Group G] [Group H]
    (j : G →* H) (i : P →* G) :
    reducedCharacterVariety.map (j.comp i) =
      reducedCharacterVariety.map j ≫ reducedCharacterVariety.map i := by
  rw [reducedCharacterVariety.map]
  refine Eq.trans (congrArg SpecOver.homOfAlgHom ?_) (SpecOver.homOfAlgHom_comp _ _)
  apply Ideal.Quotient.algHom_ext
  refine AlgHom.ext fun t => ?_
  show Ideal.Quotient.mk _ (restrictionHom (j.comp i) t) =
    Ideal.Quotient.mk _ (restrictionHom j (restrictionHom i t))
  rw [PeripheralIdealSanity.restrictionHom_comp]
  rfl

/-- An isomorphism of groups gives an isomorphism of character varieties. -/
theorem isIso_reducedCharacterVariety_map_of_mulEquiv {P G : Type} [Group P] [Group G]
    (e : P ≃* G) : IsIso (reducedCharacterVariety.map e.toMonoidHom) := by
  refine ⟨reducedCharacterVariety.map e.symm.toMonoidHom, ?_, ?_⟩
  · rw [← reducedCharacterVariety_map_comp]
    have h : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id G :=
      MonoidHom.ext fun x => e.apply_symm_apply x
    rw [h, reducedCharacterVariety_map_id]
  · rw [← reducedCharacterVariety_map_comp]
    have h : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id P :=
      MonoidHom.ext fun x => e.symm_apply_apply x
    rw [h, reducedCharacterVariety_map_id]

/-- The restriction morphism does not change when the homomorphism is followed by an inner
automorphism of `G`, as when the path joining the base points is changed. -/
theorem reducedCharacterVariety_map_conj_comp {P G : Type} [Group P] [Group G] (i : P →* G)
    (g : G) :
    reducedCharacterVariety.map ((MulAut.conj g).toMonoidHom.comp i) =
      reducedCharacterVariety.map i := by
  refine (eq_reducedCharacterVariety_map_of_tr i _ fun γ => ?_)
  rw [algHomOfHom_reducedCharacterVariety_map_tr]
  exact congrArg _ (CharRing.Sanity.tr_conj ℂ (i γ) g)

/-! ### The restriction morphism and the restriction map of character schemes -/

/-- The restriction morphism of character varieties is induced by the restriction map of
character schemes: it commutes with the inclusions of the character varieties in the character
schemes. -/
theorem reducedCharacterVariety_map_comp_toCharacterScheme {P G : Type} [Group P] [Group G]
    (i : P →* G) :
    reducedCharacterVariety.map i ≫ ReducedCharacterVarietySanity.toCharacterScheme P =
      ReducedCharacterVarietySanity.toCharacterScheme G ≫ characterScheme.map i := by
  show SpecOver.homOfAlgHom _ ≫ SpecOver.homOfAlgHom _ =
    SpecOver.homOfAlgHom _ ≫ SpecOver.homOfAlgHom _
  rw [← SpecOver.homOfAlgHom_comp, ← SpecOver.homOfAlgHom_comp]
  exact congrArg SpecOver.homOfAlgHom (AlgHom.ext fun t => rfl)

/-- The restriction morphism is the only morphism over `ℂ` between the character varieties
that is compatible with the restriction map of character schemes. -/
theorem eq_reducedCharacterVariety_map_of_comp_toCharacterScheme {P G : Type} [Group P]
    [Group G] (i : P →* G) (g : reducedCharacterVariety G ⟶ reducedCharacterVariety P)
    (h : g ≫ ReducedCharacterVarietySanity.toCharacterScheme P =
      ReducedCharacterVarietySanity.toCharacterScheme G ≫ characterScheme.map i) :
    g = reducedCharacterVariety.map i := by
  have hred : _root_.IsReduced (CharRing ℂ G ⧸ nilradical (CharRing ℂ G)) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  exact (ReducedCharacterVarietySanity.existsUnique_comp_toCharacterScheme P
    (CharRing ℂ G ⧸ nilradical (CharRing ℂ G))
    (ReducedCharacterVarietySanity.toCharacterScheme G ≫ characterScheme.map i)).unique h
    (reducedCharacterVariety_map_comp_toCharacterScheme i)

/-! ### The points over `ℂ` -/

/-- The restriction morphism on the points: the point of the character variety of `G` defined
by a representation `ρ` goes to the point defined by its restriction `ρ ∘ i`. -/
theorem pointOfRep_comp_reducedCharacterVariety_map {P G : Type} [Group P] [Group G]
    (i : P →* G) (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) :
    ReducedCharacterVarietySanity.pointOfRep ρ ≫ reducedCharacterVariety.map i =
      ReducedCharacterVarietySanity.pointOfRep (ρ.comp i) := by
  show SpecOver.sectionEquiv.symm
      ((Ideal.quotientNilradicalAlgHomEquiv ℂ (CharRing ℂ G) ℂ).symm _) ≫
        SpecOver.homOfAlgHom _ =
    SpecOver.sectionEquiv.symm ((Ideal.quotientNilradicalAlgHomEquiv ℂ (CharRing ℂ P) ℂ).symm _)
  rw [SpecOver.sectionEquiv_symm_comp_homOfAlgHom]
  congr 1
  apply Ideal.Quotient.algHom_ext
  refine AlgHom.ext fun t => ?_
  exact PeripheralIdealSanity.liftHom_restrictionHom i ρ t

/-- For a finitely generated group `G`, the restriction morphism is the only morphism over `ℂ`
from the character variety of `G` to that of `P` that sends the point of every representation
`ρ` to the point of `ρ ∘ i`. -/
theorem eq_reducedCharacterVariety_map_of_pointOfRep {P G : Type} [Group P] [Group G]
    [Group.FG G] (i : P →* G) (g : reducedCharacterVariety G ⟶ reducedCharacterVariety P)
    (h : ∀ ρ : G →* SpecialLinearGroup (Fin 2) ℂ,
      ReducedCharacterVarietySanity.pointOfRep ρ ≫ g =
        ReducedCharacterVarietySanity.pointOfRep (ρ.comp i)) :
    g = reducedCharacterVariety.map i := by
  refine eq_reducedCharacterVariety_map_of_tr i g fun γ => ?_
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective
    (SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G ⧸ nilradical (CharRing ℂ G))
      (B := CharRing ℂ P ⧸ nilradical (CharRing ℂ P)) g
      (Ideal.Quotient.mk _ (CharRing.tr ℂ P γ)))
  rw [← hs, Ideal.Quotient.eq, ← ker_charRingToInvariantRing, RingHom.mem_ker]
  apply Subtype.ext
  funext ρ
  show RepRing.liftHom ρ ((s - CharRing.tr ℂ G (i γ) : CharRing ℂ G) : RepRing ℂ G) = 0
  have h2 : SpecOver.sectionEquiv.symm
      ((Ideal.quotientNilradicalAlgHomEquiv ℂ (CharRing ℂ G) ℂ).symm
        ((RepRing.liftHom ρ).comp (CharRing ℂ G).val)) ≫
        SpecOver.homOfAlgHom (SpecOver.algHomOfHom (k := ℂ)
          (A := CharRing ℂ G ⧸ nilradical (CharRing ℂ G))
          (B := CharRing ℂ P ⧸ nilradical (CharRing ℂ P)) g) =
      SpecOver.sectionEquiv.symm
        ((Ideal.quotientNilradicalAlgHomEquiv ℂ (CharRing ℂ P) ℂ).symm
          ((RepRing.liftHom (ρ.comp i)).comp (CharRing ℂ P).val)) := by
    have hg : SpecOver.homOfAlgHom (SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ G ⧸ nilradical (CharRing ℂ G))
        (B := CharRing ℂ P ⧸ nilradical (CharRing ℂ P)) g) = g :=
      SpecOver.homOfAlgHom_algHomOfHom g
    exact (congrArg (fun f : reducedCharacterVariety G ⟶ reducedCharacterVariety P =>
      ReducedCharacterVarietySanity.pointOfRep ρ ≫ f) hg).trans (h ρ)
  rw [SpecOver.sectionEquiv_symm_comp_homOfAlgHom] at h2
  have h3 := congrArg (fun χ : (CharRing ℂ P ⧸ nilradical (CharRing ℂ P)) →ₐ[ℂ] ℂ =>
    χ (Ideal.Quotient.mk _ (CharRing.tr ℂ P γ))) (SpecOver.sectionEquiv.symm.injective h2)
  simp only [AlgHom.comp_apply] at h3
  rw [← hs] at h3
  have h4 : RepRing.liftHom ρ (s : RepRing ℂ G) =
      RepRing.liftHom (ρ.comp i) (CharRing.tr ℂ P γ : RepRing ℂ P) := h3
  rw [Subalgebra.coe_sub, map_sub, h4, sub_eq_zero, CharRing.Sanity.liftHom_tr,
    CharRing.Sanity.liftHom_tr]
  rfl

/-! ### The unknot -/

/-- The unknot: its group is infinite cyclic and the longitude is trivial in it, so the
homomorphism from the group `ℤ × ℤ` of the boundary torus, with the meridian as first generator
and the longitude as second, is the first projection.  On the image of the restriction
morphism the trace of the longitude is `2`. -/
theorem algHomOfHom_reducedCharacterVariety_map_fst_tr_longitude :
    SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ (Multiplicative ℤ) ⧸ nilradical (CharRing ℂ (Multiplicative ℤ)))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ) ⧸
          nilradical (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)))
        (reducedCharacterVariety.map (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)))
        (Ideal.Quotient.mk _ (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
          (1, Multiplicative.ofAdd 1))) = 2 := by
  rw [algHomOfHom_reducedCharacterVariety_map_tr]
  show Ideal.Quotient.mk _ (CharRing.tr ℂ (Multiplicative ℤ) 1) = 2
  rw [CharRing.tr_one]
  rfl

/-- The trace of the longitude minus `2` is not nilpotent in the character ring of the torus:
its value at the representation sending the meridian to the identity and the longitude to
`diag(2, 1/2)` is `1/2`. -/
theorem not_isNilpotent_tr_longitude_sub_two :
    ¬ IsNilpotent
      (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) - 2) := by
  intro h
  have h2 := (h.map ((RepRing.liftHom ((zpowersHom (SpecialLinearGroup (Fin 2) ℂ)
      (sl2Diag (2 : ℂ) 2⁻¹ (by norm_num))).comp
        (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ)))).comp
      (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)).val)).eq_zero
  simp only [map_sub, map_ofNat, AlgHom.comp_apply, Subalgebra.coe_val] at h2
  rw [CharRing.Sanity.liftHom_tr] at h2
  simp only [MonoidHom.comp_apply, MonoidHom.coe_snd, zpowersHom_apply, toAdd_ofAdd, zpow_one,
    trace_sl2Diag] at h2
  norm_num at h2

/-- For the unknot the restriction morphism to the character variety of the torus is not an
isomorphism. -/
theorem not_isIso_reducedCharacterVariety_map_fst :
    ¬ IsIso (reducedCharacterVariety.map
      (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))) := by
  intro h
  have hb := SpecOver.bijective_of_isIso_homOfAlgHom _ h
  have h0 : Ideal.Quotient.mk (nilradical (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)))
      (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) - 2) =
      0 := by
    apply hb.1
    rw [map_zero]
    show Ideal.Quotient.mk _ (restrictionHom (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
      (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) - 2)) = 0
    rw [(RingHom.mem_ker).1 PeripheralIdealSanity.tr_longitude_sub_two_mem_fst, map_zero]
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] at h0
  exact not_isNilpotent_tr_longitude_sub_two h0

/-! ### Two knots of the 3-sphere -/

/-- If the image of `γ` is trivial, the trace of `γ` is `2` on the image of the restriction
morphism. -/
theorem algHomOfHom_reducedCharacterVariety_map_tr_of_eq_one {P G : Type} [Group P] [Group G]
    (i : P →* G) {γ : P} (hγ : i γ = 1) :
    SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G ⧸ nilradical (CharRing ℂ G))
        (B := CharRing ℂ P ⧸ nilradical (CharRing ℂ P)) (reducedCharacterVariety.map i)
        (Ideal.Quotient.mk _ (CharRing.tr ℂ P γ)) = 2 := by
  rw [algHomOfHom_reducedCharacterVariety_map_tr, hγ, CharRing.tr_one]
  rfl

/-- If some representation `ρ` of `G` has `tr ρ(i γ) ≠ 2`, then the trace of `γ` is not `2` on
the image of the restriction morphism. -/
theorem algHomOfHom_reducedCharacterVariety_map_tr_ne_two {P G : Type} [Group P] [Group G]
    (i : P →* G) {γ : P} (ρ : G →* SpecialLinearGroup (Fin 2) ℂ)
    (hρ : (ρ (i γ)).1.trace ≠ 2) :
    SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G ⧸ nilradical (CharRing ℂ G))
        (B := CharRing ℂ P ⧸ nilradical (CharRing ℂ P)) (reducedCharacterVariety.map i)
        (Ideal.Quotient.mk _ (CharRing.tr ℂ P γ)) ≠ 2 := by
  rw [algHomOfHom_reducedCharacterVariety_map_tr]
  intro h0
  have h1 : Ideal.Quotient.mk (nilradical (CharRing ℂ G)) (CharRing.tr ℂ G (i γ) - 2) = 0 := by
    rw [map_sub, h0]
    exact sub_self _
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] at h1
  have h2 := (h1.map ((RepRing.liftHom ρ).comp (CharRing ℂ G).val)).eq_zero
  simp only [map_sub, map_ofNat, AlgHom.comp_apply, Subalgebra.coe_val] at h2
  rw [CharRing.Sanity.liftHom_tr, sub_eq_zero] at h2
  exact hρ h2

/-- The restriction morphism is not an isomorphism when the ideal `peripheralIdeal i` contains
an element that is not nilpotent, a function on the character variety of `P` that is not zero
and vanishes on the image. -/
theorem not_isIso_reducedCharacterVariety_map_of_mem_peripheralIdeal {P G : Type} [Group P]
    [Group G] (i : P →* G) {t : CharRing ℂ P} (ht : t ∈ peripheralIdeal i)
    (hn : ¬ IsNilpotent t) : ¬ IsIso (reducedCharacterVariety.map i) := by
  intro hiso
  have hb := SpecOver.bijective_of_isIso_homOfAlgHom _ hiso
  have h0 : Ideal.Quotient.mk (nilradical (CharRing ℂ P)) t = 0 := by
    apply hb.1
    rw [map_zero]
    show Ideal.Quotient.mk _ (restrictionHom i t) = 0
    rw [(RingHom.mem_ker).1 ht, map_zero]
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] at h0
  exact hn h0

/-- The unknot as a knot of the 3-sphere: for every peripheral pair `(μ, ℓ)` of the great
circle, the trace of the longitude is `2` on the image of the restriction morphism along the
homomorphism from the group `ℤ × ℤ` of the boundary torus sending the two generators to `μ`
and `ℓ`. -/
theorem algHomOfHom_reducedCharacterVariety_map_tr_longitude_greatCircle
    {x₀ : Knot.SphereTube.greatCircle.complement}
    {μ ℓ : FundamentalGroup Knot.SphereTube.greatCircle.complement x₀}
    (h : Knot.IsPeripheralPair Knot.SphereTube.greatCircle μ ℓ) :
    SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ (FundamentalGroup Knot.SphereTube.greatCircle.complement x₀) ⧸
          nilradical (CharRing ℂ (FundamentalGroup Knot.SphereTube.greatCircle.complement x₀)))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ) ⧸
          nilradical (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)))
        (reducedCharacterVariety.map
          ((zpowersHom (FundamentalGroup Knot.SphereTube.greatCircle.complement x₀)
            μ).noncommCoprod
            (zpowersHom (FundamentalGroup Knot.SphereTube.greatCircle.complement x₀) ℓ)
            fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n)))
        (Ideal.Quotient.mk _ (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
          (1, Multiplicative.ofAdd 1))) = 2 := by
  have e : μ ^ (0 : ℤ) * ℓ ^ (1 : ℤ) = 1 := by
    rw [((Knot.SphereTube.isPeripheralPair_greatCircle_iff μ ℓ).1 h).2, zpow_zero,
      _root_.one_zpow, one_mul]
  exact algHomOfHom_reducedCharacterVariety_map_tr_of_eq_one _ e

section Trefoil

open Knot Knot.TorusKnotTube

set_option maxHeartbeats 800000 in
-- the coordinate rings of the statement are quotients of character rings of the knot group
/-- The trefoil knot `T(2, 3)`, against the unknot: for every peripheral pair `(μ, ℓ)`, the
trace of the longitude is not `2` on the image of the restriction morphism along the
homomorphism from the group `ℤ × ℤ` of the boundary torus sending the two generators to `μ`
and `ℓ`. -/
theorem algHomOfHom_reducedCharacterVariety_map_tr_longitude_ne_two_trefoil
    {x₀ : (torusKnot 2 3 rfl).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 rfl).complement x₀}
    (h : IsPeripheralPair (torusKnot 2 3 rfl) μ ℓ) :
    SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ (FundamentalGroup (torusKnot 2 3 rfl).complement x₀) ⧸
          nilradical (CharRing ℂ (FundamentalGroup (torusKnot 2 3 rfl).complement x₀)))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ) ⧸
          nilradical (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)))
        (reducedCharacterVariety.map
          ((zpowersHom (FundamentalGroup (torusKnot 2 3 rfl).complement x₀)
            μ).noncommCoprod
            (zpowersHom (FundamentalGroup (torusKnot 2 3 rfl).complement x₀) ℓ)
            fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n)))
        (Ideal.Quotient.mk _ (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
          (1, Multiplicative.ofAdd 1))) ≠ 2 := by
  obtain ⟨x, y, hxy, huniv, hμ, hℓ⟩ := exists_braid_presentation_of_isPeripheralPair_trefoil h
  obtain ⟨X, Y, hXY, htr⟩ := exists_braid_pair_trace
  obtain ⟨ρ, ⟨hρx, hρy⟩, -⟩ := huniv (SpecialLinearGroup (Fin 2) ℂ) X Y hXY
  have e : μ ^ (0 : ℤ) * ℓ ^ (1 : ℤ) = x ^ (-3 : ℤ) * y * x * y⁻¹ * x * y := by
    rw [zpow_one, zpow_zero, one_mul, hℓ]
  have e' : ρ (μ ^ (0 : ℤ) * ℓ ^ (1 : ℤ)) = X ^ (-3 : ℤ) * Y * X * Y⁻¹ * X * Y := by
    rw [e, map_mul, map_mul, map_mul, map_mul, map_mul, map_zpow, map_inv, hρx, hρy]
  have hne : (ρ (μ ^ (0 : ℤ) * ℓ ^ (1 : ℤ))).1.trace ≠ 2 := by
    rw [e', htr]
    norm_num
  refine algHomOfHom_reducedCharacterVariety_map_tr_ne_two _ ρ ?_
  exact hne

/-- The function `((tr μ⁶ℓ)² - 4) (tr ℓ - 2)` is not nilpotent in the character ring of the
torus: its value at the representation sending the meridian to the identity and the longitude
to `diag(2, 1/2)` is `9/8`. -/
theorem not_isNilpotent_tr_sq_sub_four_mul_tr_longitude_sub_two :
    ¬ IsNilpotent
      ((CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
          (Multiplicative.ofAdd 6, Multiplicative.ofAdd 1) ^ 2 - 4) *
        (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) - 2)) := by
  intro h
  have h2 := (h.map ((RepRing.liftHom ((zpowersHom (SpecialLinearGroup (Fin 2) ℂ)
      (sl2Diag (2 : ℂ) 2⁻¹ (by norm_num))).comp
        (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ)))).comp
      (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)).val)).eq_zero
  simp only [map_sub, map_mul, map_pow, map_ofNat, AlgHom.comp_apply, Subalgebra.coe_val] at h2
  rw [CharRing.Sanity.liftHom_tr, CharRing.Sanity.liftHom_tr] at h2
  simp only [MonoidHom.comp_apply, MonoidHom.coe_snd, zpowersHom_apply, toAdd_ofAdd, zpow_one,
    trace_sl2Diag] at h2
  norm_num at h2

/-- The trefoil knot `T(2, 3)`: for every peripheral pair `(μ, ℓ)`, the restriction morphism to
the character variety of the torus, along the injective homomorphism sending the two generators
of `ℤ × ℤ` to `μ` and `ℓ`, is not an isomorphism: the function `((tr μ⁶ℓ)² - 4) (tr ℓ - 2)`
vanishes on its image. -/
theorem not_isIso_reducedCharacterVariety_map_of_isPeripheralPair_trefoil
    {x₀ : (torusKnot 2 3 (by decide)).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀}
    (h : IsPeripheralPair (torusKnot 2 3 (by decide)) μ ℓ) :
    ¬ IsIso (reducedCharacterVariety.map
      ((zpowersHom (FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀) μ).noncommCoprod
        (zpowersHom (FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀) ℓ)
        fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n))) :=
  not_isIso_reducedCharacterVariety_map_of_mem_peripheralIdeal _
    (PeripheralIdealSanity.tr_sq_sub_four_mul_tr_longitude_sub_two_mem_of_isPeripheralPair_trefoil
      h)
    not_isNilpotent_tr_sq_sub_four_mul_tr_longitude_sub_two

/-- The trefoil knot has a peripheral pair at every base point of its complement
(`Knot.exists_isPeripheralPair`), so the statements above are not empty: for some peripheral
pair the restriction morphism of character varieties is not an isomorphism. -/
theorem exists_isPeripheralPair_not_isIso_reducedCharacterVariety_map_trefoil
    (x₀ : (torusKnot 2 3 (by decide)).complement) :
    ∃ (μ ℓ : FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀)
      (h : IsPeripheralPair (torusKnot 2 3 (by decide)) μ ℓ),
      ¬ IsIso (reducedCharacterVariety.map
        ((zpowersHom (FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀)
          μ).noncommCoprod
          (zpowersHom (FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀) ℓ)
          fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n))) := by
  obtain ⟨μ, ℓ, h⟩ := Knot.exists_isPeripheralPair (torusKnot 2 3 (by decide)) x₀
  exact ⟨μ, ℓ, h, not_isIso_reducedCharacterVariety_map_of_isPeripheralPair_trefoil h⟩

end Trefoil

end CharacterVariety.CharacterVarietyRestrictionSanity
