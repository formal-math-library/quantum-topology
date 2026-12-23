/-
Signs of intersections in the symplectisation.
-/
import Canon.EmbeddedContact.Index
import Canon.Lemmas.FurtherTheory.IntersectionNumber
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# Signs of intersections in the symplectisation

The form `ds ∧ α ∧ dα` orients the symplectisation of a contact manifold as the product of the line
with the manifold, so that the signs it gives to intersections of curves are those of oriented
surfaces in an oriented four-manifold.

## Main definitions

* `EmbeddedContact.productOrientation`: the orientation of the symplectisation.

## Main results

* `EmbeddedContact.exists_volume_eq`: `ds ∧ α ∧ dα` is a positive multiple of the determinant.
* `EmbeddedContact.intersectionSign_eq`: the two signs agree.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The basis of `ℝ × F` whose first vector is the unit of the line and whose other vectors are
those of the basis `b` of `F`. -/
def lineBasis {F : Type*} [AddCommGroup F] [Module ℝ F] (b : Basis (Fin 3) ℝ F) :
    Basis (Fin 4) ℝ (ℝ × F) :=
  ((Basis.singleton (Fin 1) ℝ).prod b).reindex finSumFinEquiv

/-- Expansion of the determinant in such a basis along the line. -/
theorem lineBasis_det {F : Type*} [AddCommGroup F] [Module ℝ F] (b : Basis (Fin 3) ℝ F)
    (w : Fin 4 → ℝ × F) :
    (lineBasis b).det w =
      ∑ i : Fin 4, (-1) ^ (i : ℕ) * (w i).1 * b.det fun j => (w (i.succAbove j)).2 := by
  have h0 : ∀ j, (lineBasis b).toMatrix w 0 j = (w j).1 := fun j => by
    rw [Basis.toMatrix_apply, lineBasis, Basis.repr_reindex_apply,
      show finSumFinEquiv.symm (0 : Fin (1 + 3)) = Sum.inl 0 from rfl]
    simp
  have hs : ∀ i j, (lineBasis b).toMatrix w (Fin.succ i) j = b.repr (w j).2 i := fun i j => by
    rw [Basis.toMatrix_apply, lineBasis, Basis.repr_reindex_apply]
    refine (congrArg (((Basis.singleton (Fin 1) ℝ).prod b).repr (w j))
      ((Equiv.symm_apply_eq _).2 (Fin.ext ?_) : _ = Sum.inr i)).trans ?_
    · exact Nat.add_comm i.1 1
    · simp
  rw [Basis.det_apply, Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h0, Basis.det_apply]
  congr 2
  ext k j
  exact hs k _

/-- The orientation of the line by its unit. -/
def lineOrientation : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation

/-- The orientation of the symplectisation. -/
def productOrientation (o : Manifold.Orientation (𝓡 3) M) :
    Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × M) :=
  lineOrientation.prod o

/-- For a contact form `ds ∧ α ∧ dα` is at each point a positive multiple of the determinant in a
positive basis. -/
theorem exists_volume_eq (hα : Manifold3.IsContactForm o α) (p : ℝ × M) :
    ∃ (c : ℝ) (b : Basis (Fin 4) ℝ (ℝ × EuclideanSpace ℝ (Fin 3))), 0 < c ∧
      (b.reindex (finCongr (by simp))).orientation =
        (show _root_.Orientation ℝ (ℝ × EuclideanSpace ℝ (Fin 3))
          (Fin (finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)))) from (productOrientation o).toFun p) ∧
      ∀ w, volume α p.2 w = c * b.det w := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨finCongr hfin.symm 0⟩
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (finBasis ℝ _).adjustToOrientation (o.toFun p.2)
  let b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := b₀.reindex (finCongr hfin)
  let Ω : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ :=
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) p.2
  refine ⟨Ω b, lineBasis b, ?_, ?_, fun w => ?_⟩
  · have h := hα.2 p.2 b₀ (Basis.orientation_adjustToOrientation _ (o.toFun p.2))
    refine lt_of_lt_of_eq h (congrArg Ω (funext fun i => ?_))
    simp only [b, Basis.reindex_apply]
    rfl
  · have h := _root_.Orientation.prod_reindex_orientation (finrank_self ℝ) hfin
      (Basis.singleton (Fin 1) ℝ) b (by simp)
    refine Eq.trans ?_ (h.symm.trans (congrArg (_root_.Orientation.prod _) ?_))
    · rfl
    · rw [← Basis.orientation_adjustToOrientation (finBasis ℝ (EuclideanSpace ℝ (Fin 3)))
        (o.toFun p.2)]
      congr 1
      ext i
      simp [b, b₀]
  · rw [lineBasis_det, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg (fun f => f fun j => (w (i.succAbove j)).2)
      (Ω.toAlternatingMap.eq_smul_basis_det b)
    simp only [AlternatingMap.smul_apply, ContinuousAlternatingMap.coe_toAlternatingMap,
      smul_eq_mul] at h
    rw [show Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α)
      p.2 (fun j => (w (i.succAbove j)).2) = _ from h]
    ring

section Surfaces

variable {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D']
  [ChartedSpace ℂ D'] {f : D → ℝ × M} {g : D' → ℝ × M} {z : D} {w : D'}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The two components of the differential of a map to the symplectisation. -/
theorem pairDeriv_eq_mfderiv
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z) (h : ℂ) :
    pairDeriv f z h = (show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z) h :=
  (DFunLike.congr_fun (hf.fst.hasMFDerivAt.prodMk hf.snd.hasMFDerivAt).mfderiv h).symm

/-- Two families of two vectors in a row, indexed by numbers which are equal to two. -/
theorem append_eq {V : Type*} {m n : ℕ} (hm : m = 2) (hn : n = 2) (a : Fin m → V) (b : Fin n → V) :
    (fun k : Fin 4 => Fin.append a b (k.cast (by omega))) =
      ![a (finCongr hm.symm 0), a (finCongr hm.symm 1), b (finCongr hn.symm 0),
        b (finCongr hn.symm 1)] := by
  subst hm hn
  funext k
  fin_cases k <;> rfl

/-- The sign of an intersection in the symplectisation is that of the intersection of two oriented
surfaces in an oriented four-manifold. -/
theorem intersectionSign_eq [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω D']
    (hα : Manifold3.IsContactForm o α) {oD : Manifold.Orientation 𝓘(ℝ, ℂ) D}
    {oD' : Manifold.Orientation 𝓘(ℝ, ℂ) D'}
    (hD : oD.toFun z =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hD' : oD'.toFun w =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g w) (h : f z = g w) :
    intersectionSign α f g z w =
      Manifold.intersectionSign oD oD' (productOrientation o) f g z w := by
  obtain ⟨c, b, hc, hb, hvol⟩ := exists_volume_eq hα (f z)
  have hdim : finrank ℝ ℂ + finrank ℝ ℂ = finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) := by simp
  rw [FurtherTheory.intersectionSign_eq_sign_det oD oD' (productOrientation o) hdim h hD.symm
    hD'.symm hb, intersectionSign, hvol, sign_mul, sign_pos hc, one_mul, ← Basis.det_apply,
    Basis.det_reindex]
  set B := Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)
  have hB : ∀ k : Fin 2, B (finCongr Complex.finrank_real_complex.symm k) = ![1, Complex.I] k :=
    fun k => by rw [Basis.reindex_apply, Equiv.symm_apply_apply, Complex.coe_basisOneI]
  have happ := append_eq Complex.finrank_real_complex Complex.finrank_real_complex
    (fun i => pairDeriv f z (B i)) fun i => pairDeriv g w (B i)
  rw [hB, hB] at happ
  refine congrArg (fun v => ((SignType.sign (b.det v) : SignType) : ℤ)) (happ.symm.trans ?_)
  rw [funext fun i => pairDeriv_eq_mfderiv hf (B i), funext fun i => pairDeriv_eq_mfderiv hg (B i)]
  rfl

end Surfaces

end EmbeddedContact
