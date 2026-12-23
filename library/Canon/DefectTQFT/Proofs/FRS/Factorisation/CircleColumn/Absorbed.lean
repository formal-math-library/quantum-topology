/-
The filling on the surgery from an absorbed gluing.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Assembly
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.DiscSides

/-!
# Absorbed gluings on the surgery along the circle

When the cylinder of a gluing cobordism is absorbed by the collar of the filling `M` of a cut
sheet, the glued filling is a quotient of `M` whose graph is the image of that of `M` and one
coupon across each glued disc.  It is a filling on the surgery along the circle.

## Main results

* `DefectTQFT.FRS.CircleColumn.exists_surgeryFilling_of_absorbed`.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CircleColumn

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {Y : CircleCut X f r i j i' j' φ φ'} {D : Double X}
  {D' : Double Y.sheet}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {eX : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {S : RT.TubeSurgery W τ}
  {M : DecoratedCobordism DecoratedSurface.empty D'.surface}
  {eY : M.toBordismB.carrier → Y.sheet.carrier × ℝ}
  {θ : 𝟭 C ≅ 𝟭 C} {e₁ : i ≅ i'ᘁ} {e₂ : j ≅ j'ᘁ}
  {P : ArcPairs D'.surface} {glue : D'.surface.surface.carrier → D.surface.surface.carrier}

/-- **An absorbed gluing becomes a filling on the surgery along the circle.** -/
theorem exists_surgeryFilling_of_absorbed (hf : IsCircleCollar X f r)
    (he : D.IsConnectingManifold W eX) (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p)
    (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
    (he' : D'.IsConnectingManifold M.toBordismB eY) (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue)
    {d : ℝ} (hd : 0 < d)
    (hrest : ∀ σ ∈ Icc 0 d, ∀ y z, (D.incl z).1 ∉ f '' equator →
      (D'.incl y).1 = Y.rest (D.incl z).1 → (D'.incl y).2 = (D.incl z).2 →
        (eX (W.outCollar (Manifold.halfLineMk σ, z))).1 ∉ f '' equator ∧
          eY (M.toBordismB.outCollar (Manifold.halfLineMk σ, y)) =
            (Y.rest (eX (W.outCollar (Manifold.halfLineMk σ, z))).1,
              (eX (W.outCollar (Manifold.halfLineMk σ, z))).2))
    (hv : ∀ σ ∈ Icc 0 d, ∀ y, (∃ b, ∃ p ∈ hemisphere b, (D'.incl y).1 = Y.cap b p) →
      eY (M.toBordismB.outCollar (Manifold.halfLineMk σ, y)) =
        ((D'.incl y).1, (1 - σ) * (D'.incl y).2))
    (hbulk : ∀ b, X.bulkPt b ∉ f '' equatorialAnnulus (r / 4))
    (hglue : ∀ z, ∃ y ∉ P.openCaps, glue y = z)
    (G : DecoratedCobordism DecoratedSurface.empty D.surface)
    {Q : M.toBordismB.carrier → G.toBordismB.carrier} (hQc : Continuous Q) (hQs : Surjective Q)
    (hQfib : ∀ a a', Q a = Q a' ↔ a = a' ∨ ∃ y y', a = M.toBordismB.outEnd y ∧
      a' = M.toBordismB.outEnd y' ∧ P.Identified y y')
    (hQout : ∀ y ∉ P.openCaps, Q (M.toBordismB.outEnd y) = G.toBordismB.outEnd (glue y))
    (hQmarks : ∀ p ∈ D.surface.marks, ∃ ρ > (0 : ℝ), ∀ᶠ z in 𝓝 p.pt, ∃ y, y ∉ P.closedCaps ∧
      glue y = z ∧ ∀ t, 0 ≤ t → t < ρ →
        Q (M.toBordismB.outCollar (Manifold.halfLineMk t, y)) =
          G.toBordismB.outCollar (Manifold.halfLineMk t, z))
    (hQloc : ∀ a ∈ M.graph.support, a ∉ (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Q a)
    {s δ : ℝ} (hs0 : 0 ≤ s) (hsd : s < d) (hs1 : s < 1) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hQsigned : ∀ n, ∀ σ ∈ Icc (-s) s, ∀ w ∈ discSegment δ,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞
        (fun z => Q (M.toBordismB.outCollar (Manifold.halfLineMk |z.1|,
          P.capCoord n (decide (0 ≤ z.1)) z.2))) (σ, w))
    (hQsupp : G.graph.support ⊆ Q '' M.graph.support ∪ ⋃ n,
      (fun a : ℝ × EuclideanSpace ℝ (Fin 2) => Q (M.toBordismB.outCollar
        (Manifold.halfLineMk |a.1|, P.capCoord n (decide (0 ≤ a.1)) a.2))) ''
          (Icc (-s) s ×ˢ discSegment δ)) :
    ∃ (E : G.toBordismB.carrier ≃ₜ S.manifold.carrier)
      (Γ : CobordismGraph (S := DecoratedSurface.empty) (S' := D.surface) S.manifold),
      (∀ a, E (Q a) = foldGlue Y D D' eX S eY a) ∧
      G.IsDiffeomorphic ⟨S.manifold, Γ, G.weight⟩ ∧ Γ.figure = G.graph.figure.map E := by
  have hin : ∀ n, ∀ σ ∈ Icc (-s) s, ∀ w ∈ discSegment δ, ∀ x,
      Q (M.toBordismB.outCollar (Manifold.halfLineMk |σ|, P.capCoord n (decide (0 ≤ σ)) w)) = x →
      ∃ (n : Fin P.num) (a : ℝ × EuclideanSpace ℝ (Fin 2)),
        |a.1| < d ∧ |a.1| < 1 ∧ a.2 0 ^ 2 + a.2 1 ^ 2 < 3 / 4 ∧
          Q (M.toBordismB.outCollar (Manifold.halfLineMk |a.1|,
            P.capCoord n (decide (0 ≤ a.1)) a.2)) = x ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞
            (fun z => Q (M.toBordismB.outCollar (Manifold.halfLineMk |z.1|,
              P.capCoord n (decide (0 ≤ z.1)) z.2))) a := by
    intro n σ hσ w hw x hx
    obtain ⟨h1, h0⟩ := mem_discSegment_iff.1 hw
    refine ⟨n, (σ, w), (abs_le.2 hσ).trans_lt hsd, (abs_le.2 hσ).trans_lt hs1, ?_, hx,
      hQsigned n σ hσ w hw⟩
    show w 0 ^ 2 + w 1 ^ 2 < 3 / 4
    rw [h1]
    nlinarith [h0.1, h0.2, hδ.1, hδ.2]
  refine exists_surgeryFilling hf he hτ hh he' hH hd hrest hv hbulk hglue G hQc hQs hQfib hQout
    hQmarks fun x hx hxb => ?_
  rcases hQsupp hx with ⟨a, ha, rfl⟩ | hx
  swap
  · obtain ⟨n, ⟨σ, w⟩, ⟨hσ, hw⟩, rfl⟩ := mem_iUnion.1 hx
    exact Or.inr (hin n σ hσ w hw _ rfl)
  by_cases hab : a ∈ (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier
  swap
  · exact Or.inl ⟨a, (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hab, rfl,
      hQloc a ha hab⟩
  rw [M.toBordismB.boundary_eq] at hab
  obtain ⟨⟨t, y⟩, -, -⟩ | ⟨⟨t, y⟩, ht, rfl⟩ := hab
  · exact isEmptyElim y
  obtain rfl : t = Manifold.halfLineMk 0 :=
    Manifold.halfLine_ext (ht.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
  obtain ⟨m, hm, rfl⟩ := (M.graph.outEnd_mem_support_iff y).1 ha
  have ho : m.pt ∈ P.openCaps := by
    by_contra ho
    refine hxb ?_
    rw [show Q (M.toBordismB.outCollar (Manifold.halfLineMk 0, m.pt)) = _ from hQout _ ho]
    exact BordismB.outEnd_mem_boundary _ _
  simp only [ArcPairs.openCaps, mem_iUnion] at ho
  obtain ⟨n, b, p, ⟨hp, -⟩, hpm⟩ := ho
  obtain rfl := P.mark_unique n b p hp m hm hpm.symm
  have hpole : ∀ c, pole c ∈ hemisphere c := fun c => by
    cases c <;> exact ⟨show (0 : ℝ) ^ 2 + 0 ^ 2 + _ ^ 2 = 1 by simp [pole],
      show (0 : ℝ) ≤ _ by simp [pole]⟩
  refine Or.inr (hin n 0 ⟨by linarith, hs0⟩ 0 (mem_discSegment_iff.2
    ⟨rfl, ⟨by simp; linarith [hδ.1], by simp; linarith [hδ.1]⟩⟩) _ ?_)
  simp only [abs_zero, le_refl, decide_true, P.capCoord_zero, ← hpm]
  cases b
  · exact (hQfib _ _).2 (Or.inr ⟨_, _, rfl, rfl, n, pole true, hpole true,
      Or.inl ⟨rfl, by simp [flipZ, pole]⟩⟩)
  · rfl

end DefectTQFT.FRS.CircleColumn

end
