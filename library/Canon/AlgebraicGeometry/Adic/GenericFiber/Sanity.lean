import Canon.AlgebraicGeometry.Adic.GenericFiber
import Canon.AlgebraicGeometry.Adic.ValuedRingedSpace.Sanity
import Mathlib.NumberTheory.Padics.PadicIntegers

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace ValuedRingedSpace

variable (X : ValuedRingedSpace.{u})

/-- On `X|_U` the valuation at `x` compares germs of sections exactly as `X` does at `x`.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem restrict_vle_germ_iff (U : Opens X.carrier) (x : U) (V : Opens (X.restrict U).carrier)
    (hx : x ∈ V) (a b : (X.restrict U).presheaf.obj (op V)) :
    ((X.restrict U).valuation x).vle
        (TopCat.Presheaf.germ ((X.restrict U).presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
          V x hx a)
        (TopCat.Presheaf.germ ((X.restrict U).presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
          V x hx b) ↔
      (X.valuation x.1).vle
        (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
          (U.isOpenEmbedding.functor.obj V) x.1 ⟨x, hx, rfl⟩ a)
        (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
          (U.isOpenEmbedding.functor.obj V) x.1 ⟨x, hx, rfl⟩ b) := by
  have e := PresheafedSpace.restrictStalkIso_hom_eq_germ_apply (C := CommRingCat)
    ((Functor.mapPresheaf (forget₂ TopCommRingCat CommRingCat)).obj X.toPresheafedSpace)
    U.isOpenEmbedding V x hx
  exact Iff.of_eq (congrArg₂ (X.valuation x.1).vle (e a) (e b))

/-- The restriction of `X` to the empty open is the empty space.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem isEmpty_restrict_bot : IsEmpty (X.restrict ⊥).carrier := by
  refine ⟨fun y => ?_⟩
  obtain ⟨z, hz⟩ := y
  simp only [Opens.mem_bot] at hz

/-- The inclusion `X|_U → X` is an open embedding on the underlying spaces.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem isOpenEmbedding_ofRestrict_base (U : Opens X.carrier) :
    Topology.IsOpenEmbedding (X.ofRestrict U).hom.base :=
  U.isOpenEmbedding

/-- The inclusion `X|_U → X` has image `U`.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem range_ofRestrict_base (U : Opens X.carrier) :
    Set.range (X.ofRestrict U).hom.base = (U : Set X.carrier) :=
  Opens.set_range_inclusion' U

/-- Where `n` is invertible, `|n| ≠ 0`.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem not_vle_zero_of_mem_unitLocus (n : ℕ) {y : X.carrier} (hy : y ∈ X.unitLocus n) :
    ¬ (X.valuation y).vle ((n : ℕ) : TopCat.Presheaf.stalk (C := CommRingCat)
      (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) y) 0 := by
  let _ := X.valuation y
  obtain ⟨u, hu⟩ := hy
  intro h
  have h2 := ValuativeRel.mul_vle_mul_left h (↑u⁻¹ : TopCat.Presheaf.stalk (C := CommRingCat)
    (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) y)
  rw [← hu, Units.mul_inv, zero_mul] at h2
  exact ValuativeRel.not_vle_one_zero h2

/-- If `n = 0` in the global sections of `X`, the locus where `n` is invertible is empty.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem unitLocus_eq_bot (n : ℕ)
    (hn : ((n : ℕ) : (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat).obj (op ⊤)) = 0) :
    X.unitLocus n = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  exfalso
  have h0 := congrArg (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
    ⊤ y trivial) hn
  rw [map_natCast, map_zero] at h0
  exact X.not_vle_zero_of_mem_unitLocus n hy (by let _ := X.valuation y; rw [h0])

/-- Every open on which `n` is invertible lies in the locus where `n` is invertible.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem le_unitLocus (n : ℕ) (V : Opens X.carrier)
    (hV : IsUnit ((n : ℕ) : (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat).obj (op V))) :
    V ≤ X.unitLocus n := by
  intro y hy
  have h := hV.map (TopCat.Presheaf.germ
    (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) V y hy).hom
  rwa [map_natCast] at h

end ValuedRingedSpace

section Witnesses

open ValuedPoint

/-- `ℤ₂` as a topological ring. -/
abbrev integers₂ : TopCommRingCat.{0} := TopCommRingCat.of ℤ_[2]

/-- `Spa(ℚ₂, ℤ₂)` as an object of `(V)`: the point with `𝒪 = ℚ₂` and the `2`-adic valuation. -/
def spaRationals₂ : ValuedRingedSpace.{0} :=
  ValuedRingedSpace.valuedPoint rationals₂ valuation₂ valuation₂_isContinuous

/-- The valued point `(pt, ℤ₂, |·|₂)` of `(V)`. -/
def integersPoint₂ : ValuedRingedSpace.{0} :=
  ValuedRingedSpace.valuedPoint integers₂
    (valuation₂.comap (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2]))
    (isContinuous_comap _ valuation₂_isContinuous
      (⟨PadicInt.Coe.ringHom, continuous_subtype_val⟩ : integers₂ ⟶ rationals₂))

/-- On `Spa(ℚ₂, ℤ₂)` (a point with `𝒪 = ℚ₂`), `2` is invertible everywhere: the generic-fibre
locus of `2` is the whole space.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem unitLocus_spaRationals₂_two : spaRationals₂.unitLocus 2 = ⊤ := by
  refine top_le_iff.mp (spaRationals₂.le_unitLocus 2 ⊤ ?_)
  refine ⟨⟨2, fun _ => 2⁻¹, ?_, ?_⟩, rfl⟩ <;> funext x
  · exact mul_inv_cancel₀ (two_ne_zero : (2 : ℚ_[2]) ≠ 0)
  · exact inv_mul_cancel₀ (two_ne_zero : (2 : ℚ_[2]) ≠ 0)

/-- On the valued point `(pt, ℤ₂, |·|₂)`, `2` is not invertible in the stalk `ℤ₂`: the locus of
`2` is empty, in particular not the whole space.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem unitLocus_integersPoint₂_two : integersPoint₂.unitLocus 2 = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  have h := (show IsUnit ((2 : ℕ) : TopCat.Presheaf.stalk (C := CommRingCat)
    (fnPresheaf integers₂ pt ⋙ forget₂ TopCommRingCat CommRingCat) y) from hy).map
      (stalkEval integers₂ pt y).hom
  rw [map_natCast] at h
  exact (PadicInt.prime_p (p := 2)).not_isUnit (by exact_mod_cast h)

end Witnesses

variable (p : ℕ) [Fact p.Prime] (F : FormalScheme.AdicSpaceFunctor.{u})
  (X : ObjectProperty.FullSubcategory FormalScheme.IsLocallyNoetherian.{u})
  (σ : ℤ_[p] →+* X.obj.presheaf.obj (op ⊤)) (hσ : Continuous σ)

/-- At a point of the adic generic fibre `|p| ≠ 0`: the point lies over `η`, not over the special
point `s` of `(Spf ℤ_p)^ad`.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem FormalScheme.not_vle_zero_of_mem_adicGenericFiberOpens {y : (F.functor.obj X).carrier}
    (hy : y ∈ FormalScheme.adicGenericFiberOpens p F X σ hσ) :
    ¬ ((F.functor.obj X).valuation y).vle ((p : ℕ) : TopCat.Presheaf.stalk (C := CommRingCat)
      ((F.functor.obj X).presheaf ⋙ forget₂ TopCommRingCat CommRingCat) y) 0 :=
  (F.functor.obj X).not_vle_zero_of_mem_unitLocus p hy

/-- If `p = 0` on `X` (e.g. `X` over `Spf 𝔽_p`), the adic generic fibre is empty.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem FormalScheme.adicGenericFiberOpens_eq_bot
    (hp : ((p : ℕ) : X.obj.presheaf.obj (op ⊤)) = 0) :
    FormalScheme.adicGenericFiberOpens p F X σ hσ = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  exfalso
  let _ := (F.functor.obj X).valuation y
  let ψ := (TopCat.Presheaf.germ ((F.functor.obj X).presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
    ((Opens.map (F.toFormal X).base).obj ⊤) y trivial).hom.comp ((F.toFormal X).c.app (op ⊤)).1
  have h0 := congrArg ψ hp
  rw [map_natCast, map_zero] at h0
  exact FormalScheme.not_vle_zero_of_mem_adicGenericFiberOpens p F X σ hσ hy
    (by rw [h0])

/-- Every open of `X^ad` on which `p` is invertible lies in the adic generic fibre.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem FormalScheme.le_adicGenericFiberOpens (V : Opens (F.functor.obj X).carrier)
    (hV : IsUnit ((p : ℕ) :
      ((F.functor.obj X).presheaf ⋙ forget₂ TopCommRingCat CommRingCat).obj (op V))) :
    V ≤ FormalScheme.adicGenericFiberOpens p F X σ hσ :=
  (F.functor.obj X).le_unitLocus p V hV

/-- In the stalk valuations of the space `X_η^ad` itself, `|p| ≠ 0` at every point.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem FormalScheme.not_vle_zero_adicGenericFiber
    (y : FormalScheme.adicGenericFiberOpens p F X σ hσ) :
    ¬ ((FormalScheme.adicGenericFiber p F X σ hσ).valuation y).vle
      ((p : ℕ) : TopCat.Presheaf.stalk (C := CommRingCat)
        ((FormalScheme.adicGenericFiber p F X σ hσ).presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) y) 0 := by
  intro h
  let φ := (PresheafedSpace.restrictStalkIso (C := CommRingCat)
    ((Functor.mapPresheaf (forget₂ TopCommRingCat CommRingCat)).obj
      (F.functor.obj X).toPresheafedSpace)
    (FormalScheme.adicGenericFiberOpens p F X σ hσ).isOpenEmbedding y).hom.hom
  have h' : ((F.functor.obj X).valuation y.1).vle (φ (p : ℕ)) (φ 0) := h
  rw [map_natCast, map_zero] at h'
  exact FormalScheme.not_vle_zero_of_mem_adicGenericFiberOpens p F X σ hσ y.2 h'

/-- If `p = 0` on `X`, the space `X_η^ad` has no points.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem FormalScheme.isEmpty_adicGenericFiber
    (hp : ((p : ℕ) : X.obj.presheaf.obj (op ⊤)) = 0) :
    IsEmpty (FormalScheme.adicGenericFiber p F X σ hσ).carrier := by
  refine ⟨fun y => ?_⟩
  obtain ⟨z, hz⟩ := y
  have h2 := (FormalScheme.adicGenericFiberOpens_eq_bot p F X σ hσ hp).le hz
  simp only [Opens.mem_bot] at h2

/-- The inclusion `X_η^ad → X^ad` is an open embedding with image `X_η^ad`.
Catalogue: nt-con-adic-generic-fiber-2. -/
theorem FormalScheme.isOpenEmbedding_adicGenericFiberι :
    Topology.IsOpenEmbedding (FormalScheme.adicGenericFiberι p F X σ hσ).hom.base ∧
      Set.range (FormalScheme.adicGenericFiberι p F X σ hσ).hom.base =
        (FormalScheme.adicGenericFiberOpens p F X σ hσ : Set (F.functor.obj X).carrier) :=
  ⟨ValuedRingedSpace.isOpenEmbedding_ofRestrict_base _ _,
    ValuedRingedSpace.range_ofRestrict_base _ _⟩

end AlgebraicGeometry
