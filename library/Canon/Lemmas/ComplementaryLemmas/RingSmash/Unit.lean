import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.KProduct
import Canon.Lemmas.ComplementaryLemmas.RingSmash.Pairing
import Canon.Lemmas.AlgebraicTopology.Spectrum.OrthogonalHom

/-!
# The sphere is a unit for the smash product

The bimorphisms from `(E, S)` are the maps of spectra from `E`, for the sphere `S`.

## Main results

* `ComplementaryLemmas.existsUnique_unit`
-/

open CategoryTheory FurtherTheory KTop OrthogonalSpectrum FurtherNotions Topology

noncomputable section

namespace ComplementaryLemmas

variable {E : OrthogonalRing} {Z : OrthogonalSpectrum.{0}}

/-- The block sum of `A` with the empty matrix is `A`. -/
theorem eq_reindex_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin 0) (Fin 0) ℝ) :
    A = Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_zero n)))
      (finSumFinEquiv.trans (finCongr (Nat.add_zero n))) (Matrix.fromBlocks A 0 0 B) := by
  have h (i : Fin n) : (finSumFinEquiv.trans (finCongr (Nat.add_zero n))).symm i = .inl i :=
    (Equiv.symm_apply_eq _).2 (Fin.ext rfl)
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, h, h]
  rfl

/-- The map `E → Z`, `x ↦ b(x, 1)`, of a bimorphism `b : (E, S) → Z`. -/
def bimorphismEval (hE : HasConvenientLevels E.toMatrixGroupSpectrum)
    (b : Bimorphism E.toMatrixGroupSpectrum sphereOrthogonalRing.toMatrixGroupSpectrum Z) :
    E.toMatrixGroupSpectrum ⟶ Z where
  f n x := b.map n 0 n rfl x sphereOrthogonalRing.ι
  continuous_f n := by
    have := (KTop.isGeneratedBy_iff (E.X n)).2 (hE n).1
    exact (IsGeneratedBy.continuous_iff KTest.{0} _).2 fun K g =>
      b.continuous_map n 0 n rfl ⟨fun z => (g z, sphereOrthogonalRing.ι),
        g.continuous.prodMk continuous_const⟩
  f_base n := (b.map_base n 0 n rfl (E.base n) sphereOrthogonalRing.ι).1
  f_act n A x := by
    have := b.map_equivariant n 0 n rfl A 1 A (eq_reindex_zero _ _) x sphereOrthogonalRing.ι
    rwa [sphereOrthogonalRing.act_one] at this
  f_σ n m k h x v := by
    have := b.map_σ_left n 0 m k n k h rfl rfl h 1 (fun a c d => by
      rw [OneMemClass.coe_one, Matrix.one_mulVec]
      funext i
      have := i.2
      simp only [Function.comp_apply, append_eq_dite, Fin.val_cast]
      split_ifs <;> rfl) x sphereOrthogonalRing.ι v
    rwa [Z.act_one] at this

/-- **The sphere is a unit**: for every bimorphism `b : (E, S) → Z` there is exactly one map of
spectra `φ : E → Z` with `φ(x · v) = b(x, v)`. -/
theorem existsUnique_unit (hE : HasConvenientLevels E.toMatrixGroupSpectrum)
    (b : Bimorphism E.toMatrixGroupSpectrum sphereOrthogonalRing.toMatrixGroupSpectrum Z) :
    ∃! φ : E.toMatrixGroupSpectrum ⟶ Z, ∀ n m k h x v,
      φ.f k (E.μ n m k h x ((ringSpectrumUnit E).f m v)) = b.map n m k h x v := by
  refine ⟨bimorphismEval hE b, fun n m k h x v => ?_, fun ψ hψ =>
    OrthogonalSpectrum.hom_ext (funext fun n => funext fun x => ?_)⟩
  · refine (congrArg ((bimorphismEval hE b).f k) (E.σ_eq_μ n m k h x v).symm).trans ?_
    refine ((bimorphismEval hE b).f_σ n m k h x v).trans ?_
    refine Eq.trans
      (b.map_σ_right n 0 m m n k (Nat.zero_add m) h rfl h x sphereOrthogonalRing.ι v).symm ?_
    exact congrArg (b.map n m k h x) (SphereRing.sphereSmash_zero v)
  · refine Eq.trans ?_ (hψ n 0 n rfl x sphereOrthogonalRing.ι)
    rw [(ringSpectrumUnit E).f_ι, (E.μ_unit n x).2]

/-- The levels of the sphere are compactly generated and weak Hausdorff. -/
theorem hasConvenientLevels_sphere :
    HasConvenientLevels sphereOrthogonalRing.toMatrixGroupSpectrum := fun n => by
  have h1 : CompactSpace (sphereOrthogonalRing.X n) :=
    inferInstanceAs (CompactSpace (OnePoint (Fin n → ℝ)))
  have h2 : T2Space (sphereOrthogonalRing.X n) := inferInstanceAs (T2Space (OnePoint (Fin n → ℝ)))
  exact ⟨inferInstance, ⟨fun _ g => (isCompact_range g.continuous).isClosed⟩⟩

end ComplementaryLemmas
