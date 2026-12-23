/-
Bounding 3-manifolds fibred in segments over the bounding surface of the source.
-/
import Mathlib.Topology.TietzeExtension
import Canon.Bordism.SignatureGluing
import Canon.Lemmas.BordismPresentation.Signature.Bicat.CollarHomotopy
import Canon.Lemmas.BordismPresentation.Signature.Model.BoundingGluing
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Union

/-!
# Segmented bounding 3-manifolds

A 1-morphism is segmented over a homeomorphism `Φ` of the bounding surfaces of its ends when its
bounding 3-manifold is covered by segments which run from a point `p` to `Φ p`.  Products are
segmented, and so are composites and disjoint unions of segmented 1-morphisms.  The parameter of
a segment takes values in an interval, so it extends from the boundary: a map of the surfaces of
two segmented 1-morphisms which carries segments to segments extends over the bounding
3-manifolds.

## Main definitions

* `BordismPresentation.Signature.IsSegmented f Φ σ`: `σ` gives the segment through each point of
  the surface.

## Main results

* `isSegmented_of_isProductOver`, `IsSegmented.glue`, `IsSegmented.sum`.
* `IsSegmented.extendsOverBounding`.
-/

open scoped Manifold ContDiff
open Set Function Topology

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

variable {A B C A' B' : Obj}

/-- The bounding 3-manifold of `f` consists of segments from the points `p` of the bounding
surface of `A` to the points `Φ p`, and the point `x` of the surface is on the segment of
`σ x`. -/
def IsSegmented (f : CSig.Hom A B) (Φ : A.bounding.carrier ≃ₜ B.bounding.carrier)
    (σ : f.bordism.carrier → A.bounding.carrier) : Prop :=
  ∃ (ρ : f.bounding.carrier → A.bounding.carrier) (τ : f.bounding.carrier → Icc (0 : ℝ) 1)
    (ι : Icc (0 : ℝ) 1 × A.bounding.carrier → f.bounding.carrier),
    Continuous ρ ∧ Continuous τ ∧ Continuous ι ∧ (∀ w, ι (τ w, ρ w) = w) ∧
    (∀ p, τ (f.boundaryIncl (f.inclIn p)) = 0 ∧ ρ (f.boundaryIncl (f.inclIn p)) = p) ∧
    (∀ q, τ (f.boundaryIncl (f.inclOut q)) = 1 ∧
      ρ (f.boundaryIncl (f.inclOut q)) = Φ.symm q) ∧
    ∀ x, ρ (f.boundaryIncl (f.inclBordism x)) = σ x

/-- A product is segmented. -/
theorem isSegmented_of_isProductOver {f : CSig.Hom A B}
    (Φ : A.bounding.carrier ≃ₜ B.bounding.carrier) (hf : f.IsProductOver Φ) :
    ∃ (φ : A.manifold.carrier → B.manifold.carrier)
      (c : (Icc (0 : ℝ) 1 × A.manifold.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯
        f.bordism.carrier),
      IsProduct f.bordism φ c ∧
        IsSegmented f Φ fun x => A.bounding.outEnd (c.symm x).2 := by
  obtain ⟨φ, c, e, hc, -, e0, e1, eS⟩ := hf
  refine ⟨φ, c, hc, fun w => (e.symm w).2, fun w => (e.symm w).1, e,
    continuous_snd.comp e.symm.continuous, continuous_fst.comp e.symm.continuous, e.continuous,
    e.apply_symm_apply, fun p => ?_, fun q => ?_, fun x => ?_⟩
  · constructor <;> simp [← e0]
  · obtain ⟨p, rfl⟩ := Φ.surjective q
    constructor <;> simp [← e1]
  · have h := eS (c.symm x).1 (c.symm x).2
    rw [Prod.mk.eta, c.apply_symm_apply] at h
    simp [← h]

/-- A map of surfaces which carries segments to segments extends to a map of the bounding
3-manifolds which is the identity on the bounding surfaces of the ends. -/
theorem IsSegmented.exists_map {f g : CSig.Hom A B}
    {Φ : A.bounding.carrier ≃ₜ B.bounding.carrier} {σ : f.bordism.carrier → A.bounding.carrier}
    {σ' : g.bordism.carrier → A.bounding.carrier} (hf : IsSegmented f Φ σ)
    (hg : IsSegmented g Φ σ') (p : CollarDiffeo f.bordism g.bordism)
    (hp : ∀ x, σ' (p x) = σ x) :
    ∃ F : f.bounding.carrier → g.bounding.carrier, Continuous F ∧
      (∀ q, F (f.boundaryIncl (f.inclIn q)) = g.boundaryIncl (g.inclIn q)) ∧
      (∀ x, F (f.boundaryIncl (f.inclBordism x)) = g.boundaryIncl (g.inclBordism (p x))) ∧
      ∀ q, F (f.boundaryIncl (f.inclOut q)) = g.boundaryIncl (g.inclOut q) := by
  obtain ⟨ρ, _, _, hρ, -, -, -, hρI, hρO, hρS⟩ := hf
  obtain ⟨ρ', τ', ι', -, hτ', hι', hid, hI, hO, hS⟩ := hg
  have hbg := g.continuous_incl
  have hbf := f.continuous_incl
  have hpc : Continuous p := p.toDiffeomorph.continuous
  obtain ⟨γ, hγ, γI, γS, γO⟩ := f.exists_map_prod (T := Unit)
    (φI := fun _ => (0 : Icc (0 : ℝ) 1))
    (φS := fun z => τ' (g.boundaryIncl (g.inclBordism (p z.2))))
    (φO := fun _ => (1 : Icc (0 : ℝ) 1))
    continuous_const (hτ'.comp (hbg.2.comp (hbg.1.1.comp (hpc.comp continuous_snd))))
    continuous_const
    (fun _ y => by
      obtain ⟨ε, hε, h⟩ := p.inCollar
      show (0 : Icc (0 : ℝ) 1) = _
      rw [show p (f.bordism.inEnd y) = g.bordism.inEnd y from
        h _ (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε y), ← g.inclIn_outEnd]
      exact (hI _).1.symm)
    (fun _ y => by
      obtain ⟨ε, hε, h⟩ := p.outCollar
      show _ = (1 : Icc (0 : ℝ) 1)
      rw [show p (f.bordism.outEnd y) = g.bordism.outEnd y from
        h _ (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε y), ← g.inclOut_outEnd]
      exact (hO _).1)
  have hinj : Injective f.boundaryIncl := fun a b h =>
    (Prod.ext_iff.1 (f.bounding.injective_targetCollar h)).2
  obtain ⟨T, hT⟩ := ContinuousMap.exists_extension (hbf.2.isClosedEmbedding hinj)
    ⟨fun z => γ ((), z), hγ.comp (continuous_const.prodMk continuous_id)⟩
  have hT' : ∀ z, T (f.boundaryIncl z) = γ ((), z) := fun z => DFunLike.congr_fun hT z
  refine ⟨fun w => ι' (T w, ρ w), hι'.comp (T.continuous.prodMk hρ), fun q => ?_, fun x => ?_,
    fun q => ?_⟩
  · show ι' (_, _) = _
    rw [hT', γI, (hρI q).2]
    simpa [(hI q).1, (hI q).2] using hid (g.boundaryIncl (g.inclIn q))
  · show ι' (_, _) = _
    rw [hT', γS, hρS, ← hp, ← hS]
    exact hid _
  · show ι' (_, _) = _
    rw [hT', γO, (hρO q).2]
    simpa [(hO q).1, (hO q).2] using hid (g.boundaryIncl (g.inclOut q))

/-- **A diffeomorphism of the surfaces of segmented 1-morphisms which carries segments to
segments extends over the bounding 3-manifolds.** -/
theorem IsSegmented.extendsOverBounding {f g : CSig.Hom A B}
    {Φ : A.bounding.carrier ≃ₜ B.bounding.carrier} {σ : f.bordism.carrier → A.bounding.carrier}
    {σ' : g.bordism.carrier → A.bounding.carrier} (hf : IsSegmented f Φ σ)
    (hg : IsSegmented g Φ σ') (p : CollarDiffeo f.bordism g.bordism)
    (hp : ∀ x, σ' (p x) = σ x) : ExtendsOverBounding (f := f) (g := g) p := by
  obtain ⟨F, hF, hFI, hFS, hFO⟩ := hg.exists_map hf p.symm fun x => by
    rw [← hp, show p (p.symm x) = x from p.toDiffeomorph.apply_symm_apply x]
  refine ⟨hf.exists_map hg p hp, F, hF, hFI, fun x => ?_, hFO⟩
  rw [hFS, show p.symm (p x) = x from p.toDiffeomorph.symm_apply_apply x]

/-- A composite of segmented 1-morphisms is segmented. -/
theorem IsSegmented.glue {f : CSig.Hom A B} {g : CSig.Hom B C} {h : CSig.Hom A C}
    {Φ : A.bounding.carrier ≃ₜ B.bounding.carrier} {Ψ : B.bounding.carrier ≃ₜ C.bounding.carrier}
    {σ₁ : f.bordism.carrier → A.bounding.carrier} {σ₂ : g.bordism.carrier → B.bounding.carrier}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hh : f.IsGluing g h a₁ a₂ k₁ k₂) (hf : IsSegmented f Φ σ₁) (hg : IsSegmented g Ψ σ₂)
    {σ : h.bordism.carrier → A.bounding.carrier} (hσ₁ : ∀ x, σ (a₁ x) = σ₁ x)
    (hσ₂ : ∀ x, σ (a₂ x) = Φ.symm (σ₂ x)) : IsSegmented h (Φ.trans Ψ) σ := by
  obtain ⟨ρ₁, τ₁, ι₁, hρ₁, hτ₁, hι₁, id₁, I₁, O₁, S₁⟩ := hf
  obtain ⟨ρ₂, τ₂, ι₂, hρ₂, hτ₂, hι₂, id₂, I₂, O₂, S₂⟩ := hg
  have hh' := hh
  obtain ⟨hG, ⟨⟨hk₁, hk₂⟩, -, ⟨hcov, heq⟩, -⟩, dI, dS₁, dS₂, dO⟩ := hh'
  obtain ⟨ρ, hρ, ρ₁', ρ₂'⟩ := exists_boundingMap_of_isGluing hh
    (u := ρ₁) (v := fun w => Φ.symm (ρ₂ w)) hρ₁ (Φ.symm.continuous.comp hρ₂) fun q => by
      show _ = Φ.symm _
      rw [(O₁ q).2, (I₂ q).2]
  have half : ∀ {W : Type} [TopologicalSpace W] {τ : W → Icc (0 : ℝ) 1} (a : ℝ),
      Continuous τ → Continuous fun w => projIcc 0 1 zero_le_one ((a + (τ w : ℝ)) / 2) :=
    fun a hτ => continuous_projIcc.comp
      ((continuous_const.add (continuous_subtype_val.comp hτ)).div_const 2)
  obtain ⟨τ, hτ, τ₁', τ₂'⟩ := exists_boundingMap_of_isGluing hh (half 0 hτ₁) (half 1 hτ₂)
    fun q => by simp [(O₁ q).1, (I₂ q).1]
  let ι : Icc (0 : ℝ) 1 × A.bounding.carrier → h.bounding.carrier := fun z =>
    if (z.1 : ℝ) ≤ 1 / 2 then k₁ (ι₁ (projIcc 0 1 zero_le_one (2 * (z.1 : ℝ)), z.2))
      else k₂ (ι₂ (projIcc 0 1 zero_le_one (2 * (z.1 : ℝ) - 1), Φ z.2))
  have meet : ∀ p, k₁ (ι₁ (1, p)) = k₂ (ι₂ (0, Φ p)) := fun p => by
    have e₁ : ι₁ (1, p) = f.boundaryIncl (f.inclOut (Φ p)) := by
      simpa [(O₁ (Φ p)).1, (O₁ (Φ p)).2] using id₁ (f.boundaryIncl (f.inclOut (Φ p)))
    have e₂ : ι₂ (0, Φ p) = g.boundaryIncl (g.inclIn (Φ p)) := by
      simpa [(I₂ (Φ p)).1, (I₂ (Φ p)).2] using id₂ (g.boundaryIncl (g.inclIn (Φ p)))
    rw [e₁, e₂]
    exact (heq _ _).2 ⟨Φ p, rfl, rfl⟩
  have hι : Continuous ι := by
    refine continuous_if_le (continuous_subtype_val.comp continuous_fst) continuous_const
      (Continuous.continuousOn (hk₁.comp (hι₁.comp ((continuous_projIcc.comp (by fun_prop)).prodMk
        continuous_snd))))
      (Continuous.continuousOn (hk₂.comp (hι₂.comp ((continuous_projIcc.comp (by fun_prop)).prodMk
        (Φ.continuous.comp continuous_snd))))) fun z hz => ?_
    rw [show (z.1 : ℝ) = 1 / 2 from hz]
    norm_num
    exact meet z.2
  refine ⟨ρ, τ, ι, hρ, hτ, hι, fun w => ?_, fun p => ?_, fun q => ?_, fun x => ?_⟩
  · rcases hcov.ge (mem_univ w) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have h0 := (τ₁ a).2.1
      have h1 := (τ₁ a).2.2
      have e : ((projIcc 0 1 zero_le_one ((0 + (τ₁ a : ℝ)) / 2) : Icc (0 : ℝ) 1) : ℝ) =
          (τ₁ a : ℝ) / 2 := by
        rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
        show (0 + (τ₁ a : ℝ)) / 2 = _
        ring
      simp only [ι, τ₁', ρ₁', e, if_pos (show (τ₁ a : ℝ) / 2 ≤ 1 / 2 by linarith),
        show 2 * ((τ₁ a : ℝ) / 2) = τ₁ a by ring, projIcc_val, id₁]
    · have h0 := (τ₂ b).2.1
      have h1 := (τ₂ b).2.2
      have e : ((projIcc 0 1 zero_le_one ((1 + (τ₂ b : ℝ)) / 2) : Icc (0 : ℝ) 1) : ℝ) =
          (1 + (τ₂ b : ℝ)) / 2 := by
        rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
      simp only [ι, τ₂', ρ₂', e, Φ.apply_symm_apply]
      by_cases hb : (1 + (τ₂ b : ℝ)) / 2 ≤ 1 / 2
      · have hz : τ₂ b = 0 := Subtype.ext (show (τ₂ b : ℝ) = 0 by linarith)
        rw [if_pos hb, show (2 : ℝ) * ((1 + (τ₂ b : ℝ)) / 2) = 1 by rw [hz]; norm_num,
          projIcc_right]
        refine (meet _).trans ?_
        rw [Φ.apply_symm_apply, ← hz, id₂]
      · rw [if_neg hb, show (2 : ℝ) * ((1 + (τ₂ b : ℝ)) / 2) - 1 = τ₂ b by ring, projIcc_val,
          id₂]
  · rw [dI, τ₁', ρ₁']
    simp [(I₁ p).1, (I₁ p).2]
  · rw [dO, τ₂', ρ₂']
    simp [(O₂ q).1, (O₂ q).2]
    rfl
  · rcases hG.range_union.ge (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [dS₁, ρ₁', S₁, hσ₁]
    · rw [dS₂, ρ₂', S₂, hσ₂]

/-- A disjoint union of segmented 1-morphisms is segmented. -/
theorem IsSegmented.sum {f : CSig.Hom A B} {g : CSig.Hom A' B'}
    {Φ : A.bounding.carrier ≃ₜ B.bounding.carrier}
    {Ψ : A'.bounding.carrier ≃ₜ B'.bounding.carrier}
    {σ₁ : f.bordism.carrier → A.bounding.carrier} {σ₂ : g.bordism.carrier → A'.bounding.carrier}
    (hf : IsSegmented f Φ σ₁) (hg : IsSegmented g Ψ σ₂) :
    IsSegmented (f.sum g) (Φ.sumCongr Ψ) (Sum.map σ₁ σ₂) := by
  obtain ⟨ρ₁, τ₁, ι₁, hρ₁, hτ₁, hι₁, id₁, I₁, O₁, S₁⟩ := hf
  obtain ⟨ρ₂, τ₂, ι₂, hρ₂, hτ₂, hι₂, id₂, I₂, O₂, S₂⟩ := hg
  refine ⟨Sum.map ρ₁ ρ₂, Sum.elim τ₁ τ₂,
    fun z => Sum.map ι₁ ι₂ (Homeomorph.prodSumDistrib z), hρ₁.sumMap hρ₂, hτ₁.sumElim hτ₂,
    (hι₁.sumMap hι₂).comp Homeomorph.prodSumDistrib.continuous, ?_, ?_, ?_, ?_⟩
  · rintro (w | w)
    · exact congrArg Sum.inl (id₁ w)
    · exact congrArg Sum.inr (id₂ w)
  · rintro (p | p)
    · exact ⟨(I₁ p).1, congrArg Sum.inl (I₁ p).2⟩
    · exact ⟨(I₂ p).1, congrArg Sum.inr (I₂ p).2⟩
  · rintro (q | q)
    · exact ⟨(O₁ q).1, congrArg Sum.inl (O₁ q).2⟩
    · exact ⟨(O₂ q).1, congrArg Sum.inr (O₂ q).2⟩
  · rintro (x | x)
    · exact congrArg Sum.inl (S₁ x)
    · exact congrArg Sum.inr (S₂ x)

end BordismPresentation.Signature

end
