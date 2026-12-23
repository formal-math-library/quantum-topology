import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.DerivedGeometry.ClassicalStack
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# The points of a prestack in groupoids form a left fibration

The map from the nerve of the category of points to the nerve of algebras has the right lifting
property against left horns: inner horns lift for any functor, and outer horns because every map
of points is cocartesian.
-/

universe u

open CategoryTheory Simplicial Opposite Finset

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (P : ClassicalPrestack k)

/-- A morphism out of the source of a morphism of points factors through it uniquely over a given
factorisation of its map of algebras. -/
theorem existsUnique_factor {a b : P.obj} (φ : a ⟶ b) ⦃c : P.obj⦄ (g : a ⟶ c)
    (w : P.p.obj b ⟶ P.p.obj c) (h : P.p.map φ ≫ w = P.p.map g) :
    ∃! χ : b ⟶ c, P.p.map χ = w ∧ φ ≫ χ = g := by
  have := P.isStronglyCocartesian φ
  have : P.p.IsHomLift (P.p.map φ ≫ w) g := h ▸ IsHomLift.map P.p g
  refine ⟨Functor.IsStronglyCocartesian.map P.p (P.p.map φ) φ (g := w) rfl g,
    ⟨(IsHomLift.eq_of_isHomLift P.p w _).symm, Functor.IsStronglyCocartesian.fac ..⟩, ?_⟩
  rintro χ ⟨hχ, hc⟩
  have : P.p.IsHomLift w χ := hχ ▸ IsHomLift.map P.p χ
  exact Functor.IsStronglyCocartesian.map_uniq P.p (P.p.map φ) φ rfl g χ hc

/-- The points of a prestack in groupoids over algebras form a left fibration over the nerve of
algebras. -/
theorem leftFibrations_pointsProjection : SSet.leftFibrations P.pointsProjection := by
  intro A B ι hι
  obtain @⟨n, i, hi⟩ := hι
  refine ⟨fun {σ₀ τ} sq => ?_⟩
  by_cases h0 : i = 0
  · subst h0
    cases n with
    | zero =>
      let a : ComposableArrows P.obj 0 := σ₀.app _ InfinityCat.hornZeroVertex
      obtain ⟨R, S, f, hf⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv τ)
      have hR : P.p.obj (a.obj 0) = R := by
        have := congrArg (fun φ => (φ.app (op ⦋0⦌) InfinityCat.hornZeroVertex :
          ComposableArrows (CommAlgCat.{u} k) 0).obj 0) sq.w
        refine this.trans ?_
        rw [SSet.yonedaEquiv.eq_symm_apply.2 hf]
        rfl
      obtain ⟨b, φ, hφ⟩ := P.exists_lift (a.obj 0) (eqToHom hR ≫ f)
      obtain ⟨hb, hfac⟩ : ∃ hb : P.p.obj b = S,
          P.p.map φ = eqToHom hR ≫ f ≫ eqToHom hb.symm :=
        ⟨IsHomLift.codomain_eq P.p (eqToHom hR ≫ f) φ,
          (IsHomLift.fac' P.p (eqToHom hR ≫ f) φ).trans (by simp)⟩
      refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm (ComposableArrows.mk₁ φ), ?_, ?_⟩
      · exact InfinityCat.horn_one_zero_hom_ext (ComposableArrows.ext₀ rfl)
      · apply SSet.yonedaEquiv.injective
        rw [hf]
        exact ComposableArrows.ext₁ hR hb hfac
    | succ n =>
      have H : ({0, 0, 1} : Finset (Fin (n + 3))).card ≤ n + 2 := by
        refine (Finset.card_le_two (a := (0 : Fin (n + 3))) (b := 1)).trans' ?_ |>.trans (by omega)
        simp
      obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective
        (σ₀.app _ (SSet.horn.edge (n + 2) 0 0 1 (Fin.zero_le _) H))
      obtain ⟨σ, hσ, hσ'⟩ := InfinityCat.exists_lift_horn_zero_of_isCoCartesian P.p f
        (existsUnique_factor P f) n σ₀ τ sq.w H hf
      exact CommSq.HasLift.mk' ⟨σ, hσ, hσ'⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero fun hn => by
      subst hn
      have := Fin.lt_def.1 hi
      simp only [Fin.val_last] at this
      exact h0 (Fin.ext (by simp only [Fin.val_zero]; omega))
    have := (InfinityCat.innerFibration_nerveMap P.p).mem _
      (SSet.innerHornInclusions.intro i (Fin.pos_of_ne_zero h0) hi)
    exact this.sq_hasLift sq

end DerivedGeometry.ClassicalPrestack
