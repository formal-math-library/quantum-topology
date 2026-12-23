/-
The disjoint union of marked surfaces and of their morphisms.
-/
import Canon.Bordism.MarkedMorphism
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.IntegralLagrangianSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Sum

/-!
# The disjoint union of marked surfaces and of their morphisms

Two marked surfaces have a disjoint union: the disjoint union of the two surfaces, with the
marked points and the tangent rays of both, and with the direct sum of the two Lagrangian
subgroups.  Two morphisms `(f₁, s₁)` and `(f₂, s₂)` of marked surfaces have the disjoint union
`(f₁ ⊔ f₂, s₁ + s₂)` between the disjoint unions: the class of the diffeomorphisms which act as
a diffeomorphism of `f₁` on the first surface and as a diffeomorphism of `f₂` on the second,
with the sum of the two integers.  With it the modular functors of Walker and of Andersen and
Ueno are multiplicative: the space of a disjoint union is the tensor product of the spaces of
the two pieces.

## Main definitions

* `BordismB.MarkedSurface.Morphism.sum f₁ f₂`: the disjoint union `(f₁ ⊔ f₂, s₁ + s₂)` of two
  morphisms of marked surfaces, between the disjoint unions of the marked surfaces.
* `BordismB.MarkedSurface.union S T`: the disjoint union of the marked surfaces `S` and `T`.
* `BordismB.MarkedSurface.Morphism.MarkedDiffeo.sum f g`: the disjoint union of two
  diffeomorphisms of marked surfaces.
-/

open AlgebraicTopology
open scoped Manifold ContDiff

namespace BordismB

/-- The disjoint union `Σ₁ ⊔ Σ₂` of two marked surfaces `(Σ₁, P₁, V₁, L₁)` and
`(Σ₂, P₂, V₂, L₂)`: the disjoint union of the surfaces `Σ₁` and `Σ₂`, the first surface first,
with the marked points of both, at a marked point of `Σ₁` the tangent ray it has in `Σ₁` and at
a marked point of `Σ₂` the tangent ray it has in `Σ₂`, and the direct sum `L₁ ⊕ L₂` of the two
Lagrangian subgroups.

The tangent space of the disjoint union at a point of `Σ₁` is the tangent space of `Σ₁` at that
point, the differential of the inclusion being the identity, and likewise for `Σ₂`.  The
subgroup `L₁ ⊕ L₂` of `H₁(Σ₁; ℤ) ⊕ H₁(Σ₂; ℤ) = H₁(Σ₁ ⊔ Σ₂; ℤ)` is given, as the subgroups of
marked surfaces are, by its Poincaré dual subgroup: the classes of `H¹(Σ₁ ⊔ Σ₂; ℤ)` whose
restrictions to `Σ₁` and to `Σ₂` lie in the subgroups of the two marked surfaces. -/
noncomputable def MarkedSurface.union (S T : MarkedSurface) : MarkedSurface where
  surface := S.surface.sum T.surface
  points := S.points.disjSum T.points
  ray := fun p =>
    match p with
    | ⟨Sum.inl a, h⟩ => S.ray ⟨a, Finset.inl_mem_disjSum.1 h⟩
    | ⟨Sum.inr b, h⟩ => T.ray ⟨b, Finset.inr_mem_disjSum.1 h⟩
  lagrangian :=
    S.lagrangian.comap (singularCohomologyB.map ℤ ℤ 1
        (⟨Sum.inl, continuous_inl⟩ : C(S.surface.carrier, (S.surface.sum T.surface).carrier))) ⊓
      T.lagrangian.comap (singularCohomologyB.map ℤ ℤ 1
        (⟨Sum.inr, continuous_inr⟩ : C(T.surface.carrier, (S.surface.sum T.surface).carrier)))
  isIntegralLagrangian := S.isIntegralLagrangian.sum T.isIntegralLagrangian

namespace MarkedSurface

variable {S₁ S₂ S₁' S₂' : MarkedSurface}

/-- The disjoint union of two diffeomorphisms of marked surfaces is a diffeomorphism of marked
surfaces between the disjoint unions: it preserves the orientations, and it carries the marked
points and the rays of each of the two surfaces as the two diffeomorphisms do, the differential
of the disjoint union at a point of one surface being that of the diffeomorphism of this
surface. -/
theorem Morphism.IsMarkedDiffeo.sum
    {f : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₁'.surface.carrier}
    {g : S₂.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂'.surface.carrier}
    (hf : Morphism.IsMarkedDiffeo S₁ S₁' f) (hg : Morphism.IsMarkedDiffeo S₂ S₂' g) :
    Morphism.IsMarkedDiffeo (S₁.union S₂) (S₁'.union S₂')
      (ClosedOrientedManifold.sumCongr f g) := by
  refine ⟨ClosedOrientedManifold.preserves_sumCongr hf.1 hg.1, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨a | b, h, rfl⟩
      · exact Finset.inl_mem_disjSum.2
          ((Set.ext_iff.1 hf.2.1 (f a)).1 ⟨a, Finset.inl_mem_disjSum.1 h, rfl⟩)
      · exact Finset.inr_mem_disjSum.2
          ((Set.ext_iff.1 hg.2.1 (g b)).1 ⟨b, Finset.inr_mem_disjSum.1 h, rfl⟩)
    · rcases x with a | b
      · intro h
        obtain ⟨y, hy, rfl⟩ := (Set.ext_iff.1 hf.2.1 a).2 (Finset.inl_mem_disjSum.1 h)
        exact ⟨Sum.inl y, Finset.inl_mem_disjSum.2 hy, rfl⟩
      · intro h
        obtain ⟨y, hy, rfl⟩ := (Set.ext_iff.1 hg.2.1 b).2 (Finset.inr_mem_disjSum.1 h)
        exact ⟨Sum.inr y, Finset.inr_mem_disjSum.2 hy, rfl⟩
  · rintro ⟨a | b, h⟩ hp
    · refine (hf.2.2 ⟨a, Finset.inl_mem_disjSum.1 h⟩ (Finset.inl_mem_disjSum.1 hp)).trans ?_
      change _ = Module.Ray.map _ (S₁.ray ⟨a, Finset.inl_mem_disjSum.1 h⟩)
      generalize S₁.ray ⟨a, Finset.inl_mem_disjSum.1 h⟩ = V
      induction V using Module.Ray.ind with
      | h v hv =>
        simp only [Module.Ray.map_apply]
        congr 1
        change mfderiv (𝓡 2) (𝓡 2) f a v = mfderiv (𝓡 2) (𝓡 2) (Sum.map f g) (Sum.inl a) v
        rw [← Manifold.mfderiv_comp_inl]
        have e : mfderiv (𝓡 2) (𝓡 2) (Sum.map f g ∘ Sum.inl) a = mfderiv (𝓡 2) (𝓡 2) f a :=
          Manifold.mfderiv_inl_comp f a
        rw [e]
        rfl
    · refine (hg.2.2 ⟨b, Finset.inr_mem_disjSum.1 h⟩ (Finset.inr_mem_disjSum.1 hp)).trans ?_
      change _ = Module.Ray.map _ (S₂.ray ⟨b, Finset.inr_mem_disjSum.1 h⟩)
      generalize S₂.ray ⟨b, Finset.inr_mem_disjSum.1 h⟩ = V
      induction V using Module.Ray.ind with
      | h v hv =>
        simp only [Module.Ray.map_apply]
        congr 1
        change mfderiv (𝓡 2) (𝓡 2) g b v = mfderiv (𝓡 2) (𝓡 2) (Sum.map f g) (Sum.inr b) v
        rw [← Manifold.mfderiv_comp_inr]
        have e : mfderiv (𝓡 2) (𝓡 2) (Sum.map f g ∘ Sum.inr) b = mfderiv (𝓡 2) (𝓡 2) g b :=
          Manifold.mfderiv_inr_comp g b
        rw [e]
        rfl

/-- The disjoint union `f ⊔ g` of two diffeomorphisms of marked surfaces `f : S₁ → S₁'` and
`g : S₂ → S₂'`: the diffeomorphism of marked surfaces from `S₁ ⊔ S₂` to `S₁' ⊔ S₂'` which is
`f` on the first surface and `g` on the second. -/
noncomputable def Morphism.MarkedDiffeo.sum (f : Morphism.MarkedDiffeo S₁ S₁')
    (g : Morphism.MarkedDiffeo S₂ S₂') : Morphism.MarkedDiffeo (S₁.union S₂) (S₁'.union S₂') :=
  ⟨ClosedOrientedManifold.sumCongr f.1 g.1, f.2.sum g.2⟩

/-- The disjoint unions of two pairs of isotopic diffeomorphisms of marked surfaces are isotopic:
the disjoint union, stage by stage, of the two isotopies is an isotopy. -/
theorem Morphism.Isotopic.sum {f f' : Morphism.MarkedDiffeo S₁ S₁'}
    {g g' : Morphism.MarkedDiffeo S₂ S₂'} (hf : Morphism.Isotopic f f')
    (hg : Morphism.Isotopic g g') : Morphism.Isotopic (f.sum g) (f'.sum g') := by
  obtain ⟨F, hF, rfl, rfl⟩ := hf
  obtain ⟨G, hG, rfl, rfl⟩ := hg
  refine ⟨fun t => (F t).sum (G t), ?_, rfl, rfl⟩
  have h := (hF.sumMap hG).comp
    (Diffeomorph.prodSumDistrib (𝓡 2) 𝓘(ℝ, ℝ) S₁.surface.carrier S₂.surface.carrier ℝ
      ∞).contMDiff
  have he : ∀ p : ℝ × (S₁.surface.carrier ⊕ S₂.surface.carrier),
      ((F p.1).sum (G p.1)).1 p.2 =
      Sum.map (fun p : ℝ × S₁.surface.carrier => (F p.1).1 p.2)
        (fun p : ℝ × S₂.surface.carrier => (G p.1).1 p.2)
        (Diffeomorph.prodSumDistrib (𝓡 2) 𝓘(ℝ, ℝ) S₁.surface.carrier S₂.surface.carrier ℝ ∞
          p) := by
    rintro ⟨t, x | x⟩ <;> rfl
  exact h.congr he

/-- The **disjoint union** `(f₁, s₁) ⊔ (f₂, s₂) = (f₁ ⊔ f₂, s₁ + s₂)` of two morphisms of marked
surfaces `(f₁, s₁) : Σ₁ → Σ₁'` and `(f₂, s₂) : Σ₂ → Σ₂'`, a morphism from `Σ₁ ⊔ Σ₂` to
`Σ₁' ⊔ Σ₂'`.  Here the disjoint union `Σ₁ ⊔ Σ₂ = (Σ₁ ⊔ Σ₂, P₁ ⊔ P₂, V₁ ⊔ V₂, L₁ ⊕ L₂)` of two
marked surfaces is the disjoint union of the two surfaces with the marked points and the tangent
rays of both and the direct sum of the two Lagrangian subgroups.  The class `f₁ ⊔ f₂` is the
isotopy class of the diffeomorphisms which act as a diffeomorphism of the class `f₁` on `Σ₁` and
as a diffeomorphism of the class `f₂` on `Σ₂`, and the integer is the sum `s₁ + s₂`.

See more: andersen-ueno-rt-from-cft p.5
See more: andersen-ueno-rt-from-cft p.5
Convention: `Σ₁ ⊔ Σ₂` is the sum type of the two surfaces with the points and rays of both; `L₁ ⊕ L₂` is given in `H¹`, as for marked surfaces, by the classes whose restrictions to `Σ₁` and to `Σ₂` lie in `L₁` and `L₂`; `f₁ ⊔ f₂` is the class of the maps acting as a map of `f₁` on `Σ₁` and of `f₂` on `Σ₂`. -/
noncomputable def Morphism.sum (f₁ : Morphism S₁ S₁') (f₂ : Morphism S₂ S₂') :
    Morphism (S₁.union S₂) (S₁'.union S₂') where
  isotopyClass := Quot.liftOn₂ f₁.isotopyClass f₂.isotopyClass
    (fun f g => Quot.mk _ (f.sum g))
    (fun f _ _ h => Quot.sound
      (Morphism.Isotopic.sum ⟨fun _ => f, f.1.contMDiff.comp contMDiff_snd, rfl, rfl⟩ h))
    (fun _ _ g h => Quot.sound
      (Morphism.Isotopic.sum h ⟨fun _ => g, g.1.contMDiff.comp contMDiff_snd, rfl, rfl⟩))
  weight := f₁.weight + f₂.weight

end MarkedSurface

end BordismB
