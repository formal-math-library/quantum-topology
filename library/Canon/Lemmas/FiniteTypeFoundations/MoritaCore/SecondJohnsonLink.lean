import Canon.FiniteTypeFoundations.MoritaCore
import Canon.HomologyCylinder.Surface

/-!
# The second Johnson homomorphism and the Johnson homomorphisms of automorphisms

`FiniteTypeFoundations.IsSecondJohnsonHomomorphism` is a homomorphism on the Johnson kernel.  A
diffeomorphism of this kernel induces an automorphism of `π ⧸ Γ₄ π`, and such an automorphism has a
Johnson homomorphism of its own, `Surface.OneBoundary.IsJohnsonHom`.  The two agree.

## Main result

* `FiniteTypeFoundations.isSecondJohnsonHomomorphism_iff_isJohnsonHom`
-/

open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- **The second Johnson homomorphism is that of the automorphisms of `π ⧸ Γ₄ π`**, on a surface
with one boundary circle: its value at a mapping class is the Johnson homomorphism of the
automorphism which a diffeomorphism of the class induces. -/
theorem isSecondJohnsonHomomorphism_iff_isJohnsonHom {g : ℕ} (T : Surface.OneBoundary g)
    [ChartedSpace H T.carrier] [IsManifold I ∞ T.carrier] {o : Manifold.Orientation I T.carrier}
    {hx₀ : T.basepoint ∈ I.boundary T.carrier}
    {τ : Surface.johnsonFiltration o T.basepoint hx₀ 2 →* ((singularHomologyB ℤ 1).obj
      (TopCat.of T.carrier) → Group.lowerCentralPiece (FundamentalGroup T.carrier T.basepoint) 2)} :
    IsSecondJohnsonHomomorphism o T.basepoint hx₀ τ ↔
      ∀ (φ : Surface.johnsonFiltration o T.basepoint hx₀ 2)
        (f : Surface.diffeoGroup o (∅ : Set T.carrier)),
        (QuotientGroup.mk f : Surface.Mod o (∅ : Set T.carrier)) = φ →
          ∃ (σ : MulAut (FundamentalGroup T.carrier T.basepoint ⧸
                (⊤ : Subgroup (FundamentalGroup T.carrier T.basepoint)).lowerCentralSeries 3))
            (t : (singularHomologyB ℤ 1).obj (TopCat.of T.carrier) →+
              Additive (Group.lowerCentralPiece (FundamentalGroup T.carrier T.basepoint) 2)),
            (∀ x, σ (QuotientGroup.mk x) = QuotientGroup.mk (FundamentalGroup.mapOfEq
              ((f : T.carrier ≃ₜ T.carrier) : C(T.carrier, T.carrier))
              (f.2.1.2 T.basepoint hx₀) x)) ∧
            T.IsJohnsonHom 2 σ t ∧ ∀ a, τ φ a = (t a).toMul := by
  refine forall_congr' fun φ => forall_congr' fun f => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨hadd, hval⟩
    let act (k : Surface.diffeoGroup o (∅ : Set T.carrier)) :=
      FundamentalGroup.mapOfEq ((k : T.carrier ≃ₜ T.carrier) : C(T.carrier, T.carrier))
        (k.2.1.2 T.basepoint hx₀)
    have hact : ∀ k k' : Surface.diffeoGroup o (∅ : Set T.carrier), k * k' = 1 →
        ∀ x, act k (act k' x) = x := fun k k' h x => by
      have h1 : ((k : T.carrier ≃ₜ T.carrier) : C(T.carrier, T.carrier)).comp
          ((k' : T.carrier ≃ₜ T.carrier) : C(T.carrier, T.carrier)) = ContinuousMap.id _ :=
        ContinuousMap.ext fun y => DFunLike.congr_fun (congrArg Subtype.val h) y
      have h2 := DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp _ _ (k'.2.1.2 T.basepoint hx₀)
        (k.2.1.2 T.basepoint hx₀) (congrArg (fun c => c T.basepoint) h1)) x
      simp only [h1] at h2
      exact h2.trans ((FundamentalGroup.mapOfEq_rfl_apply _ x).trans
        (FundamentalGroup.map_id_apply T.basepoint x))
    let bar (k : Surface.diffeoGroup o (∅ : Set T.carrier)) :=
      QuotientGroup.map _ _ (act k) (Group.lowerCentralSeries_le_comap (act k) 3)
    let σ : MulAut (FundamentalGroup T.carrier T.basepoint ⧸
        (⊤ : Subgroup (FundamentalGroup T.carrier T.basepoint)).lowerCentralSeries 3) :=
      MonoidHom.toMulEquiv (bar f) (bar f⁻¹)
        (by ext x; exact congrArg QuotientGroup.mk (hact _ _ (inv_mul_cancel f) x))
        (by ext x; exact congrArg QuotientGroup.mk (hact _ _ (mul_inv_cancel f) x))
    refine ⟨σ, AddMonoidHom.mk' (fun a => Additive.ofMul (τ φ a)) hadd, fun x => rfl, fun x => ?_,
      fun a => rfl⟩
    refine Eq.trans ?_ (congrArg (· * QuotientGroup.mk x) (hval x).symm)
    exact congrArg QuotientGroup.mk (inv_mul_cancel_right (act f x) x).symm
  · rintro ⟨σ, t, hσ, ht, h⟩
    refine ⟨fun a b => (h (a + b)).trans ((congrArg Additive.toMul (map_add t a b)).trans
      (congrArg₂ (· * ·) (h a).symm (h b).symm)), fun x => (congrArg Subtype.val (h _)).trans ?_⟩
    exact eq_mul_inv_of_mul_eq ((ht x).symm.trans (hσ x))

end FiniteTypeFoundations

end
