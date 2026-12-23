import Canon.CobordismProgram.Retract.Proofs.Minus.Levelwise
import Canon.Lemmas.Bordism.Higher.FramedPoint

/-!
# Following the framings with an automorphism

A linear automorphism of `ℝ^(n+1)` follows all framings, which is an automorphism of the diagram
of framed bordisms.  It moves the point with its standard frame to the point with the frame of
the automorphism.

## Main definitions

* `CobordismProgram.Retract.turnMap n g`: the automorphism of the framed bordisms.

## Main results

* `CobordismProgram.Retract.isIso_turnMap`
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow CobordismLow.Local

noncomputable section

namespace CobordismProgram.Retract

variable {n d l : ℕ} (g : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))

/-- A linear automorphism on the fibres of the trivial bundle. -/
def turnTotal (q : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) :=
  TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) q.2.proj (g q.2.snd)

/-- It is a family of fibrewise isomorphisms. -/
theorem isFibrewiseIso_turnTotal : IsFibrewiseIso (turnTotal (l := l) g) := by
  refine ⟨?_, fun _ x => x, fun _ _ => g, continuous_snd, fun _ => rfl⟩
  refine (Bundle.Trivial.isInducing_toProd PUnit (EuclideanSpace ℝ (Fin n))).continuous_iff.2
    (Continuous.prodMk ?_ ?_)
  · exact (continuous_const (y := PUnit.unit)).congr fun _ => rfl
  · exact g.toLinearMap.continuous_of_finiteDimensional.comp ((continuous_snd.comp
      (Bundle.Trivial.isInducing_toProd PUnit (EuclideanSpace ℝ (Fin n))).continuous).comp
        continuous_snd)

/-- The framed bordisms with the framings followed by the automorphism. -/
def turnGamma (d : ℕ) : PBordFrGamma n d ⟶ PBordFrGamma n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p =>
            StableStrTuple.postcomp (turnTotal g) (isFibrewiseIso_turnTotal g) p
          naturality := fun L L' f => by
            ext p : 3
            exact (StableStrTuple.postcomp_spatial (isFibrewiseIso_turnTotal g)
              f.unop.toOrderHom p).symm }
      naturality := fun K K' u => by
        ext L p : 4
        exact (StableStrTuple.postcomp_reindex (isFibrewiseIso_turnTotal g)
          (fun i => (u.unop i).toOrderHom) p).symm }
  naturality m m' f := by
    ext K L p : 6
    exact (StableStrTuple.postcomp_gamma (isFibrewiseIso_turnTotal g) f.hom.toFun p).symm

/-- Following with the automorphism and then with its inverse changes nothing. -/
theorem turnGamma_symm (d : ℕ) : turnGamma g d ≫ turnGamma g.symm d = 𝟙 _ := by
  ext m K L p : 8
  refine (StableStrTuple.postcomp_postcomp (isFibrewiseIso_turnTotal g)
    (isFibrewiseIso_turnTotal g.symm) p).trans ?_
  refine Eq.trans ?_ (StableStrTuple.postcomp_snd p)
  exact StableStrTuple.postcomp_congr (funext fun q => by simp [turnTotal]) _ _ p

/-- **Following with an automorphism is an automorphism** of the framed bordisms. -/
theorem isIso_turnGamma (d : ℕ) : IsIso (turnGamma g d) :=
  ⟨turnGamma g.symm d, turnGamma_symm g d, by simpa using turnGamma_symm g.symm d⟩

/-- The automorphism of the diagram. -/
abbrev turnMap {n : ℕ}
    (g : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    frDiagram n ⟶ frDiagram n :=
  Functor.uncurry.map (turnGamma g (n + 1))

/-- It is an isomorphism. -/
theorem isIso_turnMap {n : ℕ}
    (g : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    IsIso (turnMap g) :=
  have := isIso_turnGamma g (n + 1)
  Functor.map_isIso _ _

/-- The turned point is the cube whose frame is the automorphism. -/
theorem mem_turn_point_graph (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ
      (Fin n))) n 0) :
    z ∈ (StableStrTuple.postcomp (turnTotal g) (isFibrewiseIso_turnTotal g)
        (PBordFrGamma.point n)).1.2 0 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit, g (WithLp.toLp 2 z.1.2.2)⟩ := by
  constructor
  · rintro ⟨z', hz', rfl⟩
    rw [PBordFrGamma.mem_point_graph] at hz'
    obtain ⟨a, b, c, e⟩ := hz'
    refine ⟨a, b, c, ?_⟩
    show turnTotal g (_, z'.2) = _
    rw [e]
    rfl
  · rintro ⟨a, b, c, e⟩
    refine ⟨(z.1, ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩),
      (PBordFrGamma.mem_point_graph n _).2 ⟨a, b, c, rfl⟩, Prod.ext rfl ?_⟩
    rw [e]
    rfl

end CobordismProgram.Retract
