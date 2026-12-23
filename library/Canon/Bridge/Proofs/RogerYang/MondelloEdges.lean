/-
Mondello's bracket for every smooth triangulation, from two edges of an edge model.
-/
import Canon.Bridge.Proofs.RogerYang.SmoothModel
import Canon.Lemmas.QuantumTrace.Components.Smooth
import Canon.Lemmas.Skein.RogerYang.Poisson.MondelloClause
import Canon.Lemmas.Skein.RogerYang.Poisson.MondelloReindex
import Canon.Lemmas.Skein.RogerYang.Poisson.TwoEdges

/-!
# Mondello's bracket for smooth triangulations

A smooth ideal triangulation has an edge model with the same sides and lambda lengths.  There the
commutator of two edges is known, so the bracket of commutators in a reduction of the skein
module has Mondello's bracket as its classical value.

Route: `Skein.RogerYang.Poisson.exists_isEdgeModel`,
`Skein.RogerYang.Poisson.IsEdgeModel.exists_stack_sub_stack` and
`Skein.RogerYang.Poisson.mondelloBracket_eq_of_edgeModel`.

## Main statement

* `Skein.RogerYang.Poisson.mondelloBracket_eq_of_isSmooth`
-/

open scoped Manifold ContDiff
open Set Teichmuller

noncomputable section

namespace Skein.RogerYang.Poisson

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar} {g n : ℕ}
  {U : TopologicalSpace.Opens Sbar} {k : Type*} [CommRing k] [Algebra ℂ k]
  {s : (AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))ˣ}
  {u : ↥(range (Subtype.val : U → Sbar))ᶜ →
    (AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))ˣ}
  {C : Type*} [AddCommGroup C]
  [Module (AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) C]
  {π : SkeinModule o (AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) s u
    →ₗ[AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)] C}
  {mulC br : C →ₗ[AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)]
    C →ₗ[AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)] C}
  {one : C} {Φ : C →+ DecoratedSpace (Subtype.val : U → Sbar) → ℂ}
  {F E : Type} [Fintype F] [Fintype E] [DecidableEq E]

/-- **Mondello's bracket of a smooth triangulation is the classical value of the bracket of
commutators.**  Here `br` is read off commutators of stacking divided by `t`, `r` is the quotient
of `s - s⁻¹` by `t`, and `Φ` reads single arcs as determinants. -/
theorem mondelloBracket_eq_of_isSmooth
    (hS : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (ε : k →ₐ[ℂ] ℂ) {c₀ : k}
    (hs : s.val = AddMonoidAlgebra.single 0 c₀) (hc₀ : ε c₀ = 1)
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) {t : k}
    (hdecomp : ∀ z : k, ∃ d, z = algebraMap ℂ k (ε z) + t * d)
    (hspan : Submodule.span (AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))
      (SkeinModule.mk o _ s u '' {L | ∃ (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ),
          L.IsCrossingless c a ∧ IsEssentialParam L c a}) = ⊤)
    (hπ : Function.Surjective π)
    (htC : ∀ a : C, (AddMonoidAlgebra.single 0 t :
      AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) • a = 0)
    (mul : SkeinModule o (AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) s u
      →ₗ[AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)]
      SkeinModule o (AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) s u
      →ₗ[AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)]
      SkeinModule o (AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) s u)
    (hmulL : ∀ α β : Link (range (Subtype.val : U → Sbar))ᶜ,
      mul (SkeinModule.mk o _ s u α) (SkeinModule.mk o _ s u β) =
        SkeinModule.mk o _ s u (α.stack β))
    (hbr : ∀ x y z, mul x y - mul y x = (AddMonoidAlgebra.single 0 t :
      AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) • z →
        br (π x) (π y) = π z)
    {r : k} (hr : (s.val : AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) -
      (s⁻¹).val = AddMonoidAlgebra.single 0 t * AddMonoidAlgebra.single 0 r)
    (hcomm : ∀ a b, mulC a b = mulC b a) (hunit : ∀ a, mulC one a = a) (hself : ∀ a, br a a = 0)
    (hleib : ∀ a b d, br a (mulC b d) = mulC (br a b) d + mulC b (br a d))
    (hinj : Function.Injective Φ)
    (hz : ∀ (z : ℂ) (a : C) x, Φ (algebraMap ℂ
      (AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) z • a) x = z * Φ a x)
    (hv : ∀ (v : ↥(range (Subtype.val : U → Sbar))ᶜ) (a : C) x,
      Φ ((u v).val • a) x = ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x)
    (hmul : ∀ a b, Φ (mulC a b) = Φ a * Φ b) (hone : Φ one = 1)
    (hsm : ∀ a, DecoratedSpace.IsSmooth (Φ a))
    (hval : ∀ (L : Link (range (Subtype.val : U → Sbar))ᶜ) (p q : ℕ)
      (c : Fin p → ℝ × ℝ → Sbar × ℝ) (w : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c w →
        ∀ x, Φ (π (SkeinModule.mk o _ s u L)) x = classicalValue x c w)
    (harc : ∀ x : DecoratedSpace (Subtype.val : U → Sbar),
      HasArcDeterminants x fun L => Φ (π (SkeinModule.mk o _ s u L)) x)
    {oU : Manifold.Orientation (𝓡 2) U} (hoU : oU.Preserves o (Subtype.val : U → Sbar))
    (T : Surface.IdealTriangulation U F E) (hT : T.IsSmooth (𝓡 2) oU) {c : ℂ}
    (hc : c * ε r * 16 = 1)
    {a b : C} {Ga Gb : (E → ℝ) → ℂ}
    (hGa : ∀ x, Φ a x = Ga fun i => Real.exp (DecoratedSpace.signedLength x (T.edgeSet i) / 2))
    (hGb : ∀ x, Φ b x = Gb fun i => Real.exp (DecoratedSpace.signedLength x (T.edgeSet i) / 2))
    (x : DecoratedSpace (Subtype.val : U → Sbar)) :
    mondelloBracket T (fun i => Real.exp (DecoratedSpace.signedLength x (T.edgeSet i) / 2)) Ga Gb =
      c * Φ (br a b) x := by
  let R := AddMonoidAlgebra k (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)
  -- the faces are numbered
  set φ := (Fintype.equivFin F).symm
  set T₀ := T.reindexBoth φ (Equiv.refl E)
  have hside₀ : ∀ f l, T₀.side f l = T.side (φ f) l := fun _ _ => rfl
  have hedge₀ : ∀ e, T₀.edgeSet e = T.edgeSet e := fun e =>
    T.reindexBoth_edgeSet φ (Equiv.refl E) e
  obtain ⟨T', χ, ξ, hmodel, hside, hlen⟩ :=
    exists_isEdgeModel hS oU hoU (T₁ := T₀) (hT.reindexBoth φ (Equiv.refl E))
  simp only [← hedge₀] at hGa hGb ⊢
  rw [← mondelloBracket_reindex hside₀]
  -- the values of the skein module at a point
  obtain ⟨χc, hχc, hχv⟩ := exists_ringHom_horocycle (Subtype.val : U → Sbar) (ε : k →+* ℂ)
  let Φ₀ := Φ.comp π.toAddMonoidHom
  have hscal : ∀ (z : k) a y, Φ₀ ((AddMonoidAlgebra.single 0 z : R) • a) y = ε z * Φ₀ a y :=
    fun z a y => by
      obtain ⟨d, hd⟩ := hdecomp z
      have e : (AddMonoidAlgebra.single 0 z : R) =
          algebraMap ℂ R (ε z) + AddMonoidAlgebra.single 0 t * AddMonoidAlgebra.single 0 d := by
        conv_lhs => rw [hd]
        simp [R]
      change Φ (π ((AddMonoidAlgebra.single 0 z : R) • a)) y = ε z * Φ (π a) y
      rw [e, add_smul, mul_smul, map_add, map_smul, map_smul, htC, add_zero, hz]
  have hlin := map_smul_of_smul (ε := fun z => ε z) hχc hχv Φ₀ hscal fun v a y => by
    change Φ (π (AddMonoidAlgebra.single (Finsupp.single v 1) 1 • a)) y = _
    rw [map_smul, ← hu, hv]
    rfl
  refine mondelloBracket_eq_of_edgeModel hS ε hu hdecomp hspan hπ htC hcomm hunit hself hleib hinj
    hz hv hmul hone hsm hval hmodel hside hlen (fun p q hne L L' hL hL' y => ?_) hGa hGb x
  obtain ⟨z, hz₁, hz₂⟩ := hmodel.exists_stack_sub_stack R s u hS hne hL hL'
  have hbr' : br (π (SkeinModule.mk o _ s u L)) (π (SkeinModule.mk o _ s u L')) =
      π ((AddMonoidAlgebra.single 0 r : R) • z) := by
    refine hbr _ _ _ ?_
    rw [hmulL, hmulL, hz₁, hr, mul_smul]
  have hΨ := hz₂ y ((Pi.evalRingHom (fun _ => ℂ) y).comp χc)
    ((Pi.evalAddMonoidHom (fun _ => ℂ) y).comp Φ₀)
    { map_smul := fun w a => congrFun (hlin w a) y
      map_s := by simp [hs, hχc, hc₀]
      map_u := fun v => by simp [hu, hχv]
      map_crossingless := fun L p q c w h => hval L p q c w h y
      arcs := harc y }
  rw [hbr']
  change _ = c * Φ₀ ((AddMonoidAlgebra.single 0 r : R) • z) y
  rw [hscal, show Φ₀ z y = _ from hΨ]
  linear_combination (-(mondelloBracket T'
    (fun i => Real.exp (DecoratedSpace.signedLength y (T'.edgeSet i) / 2))
    (fun w => (w (T'.side p.1 p.2) : ℂ)) (fun w => (w (T'.side q.1 q.2) : ℂ)))) * hc

end Skein.RogerYang.Poisson

end
