import Canon.AlgebraicTopology.Spectrum.ContinuousFunctor
import Canon.AlgebraicTopology.Spectrum.Diagram.Basic
import Canon.AlgebraicTopology.Spectrum.Orthogonal.CoordinateFree
import Canon.AlgebraicTopology.Spectrum.Symmetric.NonSymmetric
import Canon.AlgebraicTopology.Spectrum.Symmetric.Replacement
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum

open CategoryTheory OnePoint
open scoped Matrix

universe u

noncomputable section

namespace OrthogonalEmbeddingSpace

/-- `ℝⁿ⁺ⁿ' = ℝⁿ ⊕ ℝⁿ'` (L² sum), the first `n` coordinates and then the last `n'`.
See more: Schwede, Symmetric spectra, Exercise E.I.47(i), opening definition.
See more: Schwede, Symmetric spectra, Exercise E.I.48(i), opening definition.
Catalogue: ht-con-monoidal-sum-on-the-parametrizing-category-of-symmetric-spec,
ht-con-monoidal-sum-on-the-parametrizing-category-o-of-orthogonal-s. -/
def finAddSplit (n n' : ℕ) : EuclideanSpace ℝ (Fin (n + n')) ≃ₗᵢ[ℝ]
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n')) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ => ℝ)

/-- The block sum `φ ⊕ φ' : ℝⁿ⁺ⁿ' → ℝᵐ⁺ᵐ'`, `(u, u') ↦ (φ u, φ' u')`.
See more: Schwede, Symmetric spectra, Exercise E.I.47(i), opening definition.
See more: Schwede, Symmetric spectra, Exercise E.I.48(i), opening definition.
Catalogue: ht-con-monoidal-sum-on-the-parametrizing-category-of-symmetric-spec,
ht-con-monoidal-sum-on-the-parametrizing-category-o-of-orthogonal-s. -/
def blockSum {n m n' m' : ℕ} (φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (φ' : EuclideanSpace ℝ (Fin n') →L[ℝ] EuclideanSpace ℝ (Fin m')) :
    EuclideanSpace ℝ (Fin (n + n')) →L[ℝ] EuclideanSpace ℝ (Fin (m + m')) :=
  (finAddSplit m m').symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
      ((φ.prodMap φ').comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n'))).toContinuousLinearMap.comp
          (finAddSplit n n').toContinuousLinearEquiv.toContinuousLinearMap)))

/-- The sum of points of `O(ℝⁿ, ℝᵐ)` and `O(ℝⁿ', ℝᵐ')`: `(φ, v) + (φ', v') = (φ ⊕ φ', (v, v'))`,
`∞` absorbing in either slot.
See more: Schwede, Symmetric spectra, Exercise E.I.47(i), opening definition.
See more: Schwede, Symmetric spectra, Exercise E.I.48(i), opening definition.
Catalogue: ht-con-monoidal-sum-on-the-parametrizing-category-of-symmetric-spec,
ht-con-monoidal-sum-on-the-parametrizing-category-o-of-orthogonal-s. -/
def sum {n m n' m' : ℕ} :
    OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) →
    OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n')) (EuclideanSpace ℝ (Fin m')) →
    OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin (n + n'))) (EuclideanSpace ℝ (Fin (m + m')))
  | OnePoint.some p, OnePoint.some q => OnePoint.some ⟨(blockSum p.1.1 q.1.1,
      (finAddSplit m m').symm (WithLp.toLp 2 (p.1.2, q.1.2))), fun x => by
        change ‖(finAddSplit m m').symm (WithLp.toLp 2 (p.1.1 (WithLp.ofLp (finAddSplit n n' x)).1,
          q.1.1 (WithLp.ofLp (finAddSplit n n' x)).2))‖ = ‖x‖
        rw [LinearIsometryEquiv.norm_map, ← (finAddSplit n n').norm_map x,
          WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
        simp only [WithLp.fst, WithLp.snd, p.2.1, q.2.1], fun x => by
        change inner ℝ ((finAddSplit m m').symm (WithLp.toLp 2
          (p.1.1 (WithLp.ofLp (finAddSplit n n' x)).1, q.1.1 (WithLp.ofLp (finAddSplit n n' x)).2)))
          ((finAddSplit m m').symm (WithLp.toLp 2 (p.1.2, q.1.2))) = 0
        rw [LinearIsometryEquiv.inner_map_map, WithLp.prod_inner_apply]
        simp only [p.2.2, q.2.2, add_zero]⟩
  | _, _ => ∞

end OrthogonalEmbeddingSpace

namespace IndexingKind

/-- The sum `k(n, m) ∧ k(n', m') → k(n + n', m + m')` on hom-points of `Σ` (`k = perm`, coordinate
embeddings are closed under `⊕`) or `O` (`k = orth`); `N` is excluded.
See more: Schwede, Symmetric spectra, Exercise E.I.47(i), opening definition.
See more: Schwede, Symmetric spectra, Exercise E.I.48(i), opening definition.
Catalogue: ht-con-monoidal-sum-on-the-parametrizing-category-of-symmetric-spec,
ht-con-monoidal-sum-on-the-parametrizing-category-o-of-orthogonal-s. -/
def sumHom (k : IndexingKind) (hk : k ≠ nat) {n m n' m' : ℕ} (f : k.homSet n m)
    (g : k.homSet n' m') : k.homSet (n + n') (m + m') :=
  ⟨OrthogonalEmbeddingSpace.sum f.1 g.1, by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    cases k
    case nat => exact absurd rfl hk
    case orth => exact Set.mem_univ _
    case perm =>
      intro r hr
      induction f using OnePoint.rec with
      | infty => exact absurd hr (OnePoint.infty_ne_coe r)
      | coe p => induction g using OnePoint.rec with
        | infty => exact absurd hr (OnePoint.infty_ne_coe r)
        | coe q =>
          obtain rfl := OnePoint.coe_injective hr
          obtain ⟨e, -, he⟩ := hf p rfl
          obtain ⟨e', -, he'⟩ := hg q rfl
          refine ⟨Fin.addCases (fun i => Fin.castAdd m' (e i)) fun j => Fin.natAdd m (e' j),
            trivial, fun v a => ?_⟩
          change (OrthogonalEmbeddingSpace.finAddSplit m m').symm _ _ = _
          refine Fin.addCases (fun i => ?_) (fun j => ?_) a
          · simp only [OrthogonalEmbeddingSpace.finAddSplit, LinearIsometryEquiv.symm_trans,
              LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm,
              LinearIsometryEquiv.toContinuousLinearEquiv_trans, ContinuousLinearEquiv.comp_coe,
              ContinuousLinearMap.toLinearMap_comp,
              ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
              ContinuousLinearEquiv.toLinearEquiv_symm, ContinuousLinearMap.coe_prodMap,
              ContinuousLinearEquiv.trans_toLinearEquiv, LinearMap.coe_comp, LinearEquiv.coe_coe,
              ContinuousLinearEquiv.coe_symm_toLinearEquiv, Function.comp_apply,
              LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
              LinearIsometryEquiv.coe_toContinuousLinearEquiv,
              WithLp.prodContinuousLinearEquiv_apply, PiLp.sumPiLpEquivProdLpPiLp_apply_ofLp,
              LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
              finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, LinearMap.prodMap_apply,
              ContinuousLinearMap.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
              LinearIsometryEquiv.trans_apply, Fin.addCases_left,
              finSumFinEquiv_symm_apply_castAdd, PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp,
              WithLp.toLp_fst, he]
          · simp only [OrthogonalEmbeddingSpace.finAddSplit, LinearIsometryEquiv.symm_trans,
              LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_symm,
              LinearIsometryEquiv.toContinuousLinearEquiv_trans, ContinuousLinearEquiv.comp_coe,
              ContinuousLinearMap.toLinearMap_comp,
              ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
              ContinuousLinearEquiv.toLinearEquiv_symm, ContinuousLinearMap.coe_prodMap,
              ContinuousLinearEquiv.trans_toLinearEquiv, LinearMap.coe_comp, LinearEquiv.coe_coe,
              ContinuousLinearEquiv.coe_symm_toLinearEquiv, Function.comp_apply,
              LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
              LinearIsometryEquiv.coe_toContinuousLinearEquiv,
              WithLp.prodContinuousLinearEquiv_apply, PiLp.sumPiLpEquivProdLpPiLp_apply_ofLp,
              LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
              finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, LinearMap.prodMap_apply,
              ContinuousLinearMap.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
              LinearIsometryEquiv.trans_apply, Fin.addCases_right,
              finSumFinEquiv_symm_apply_natAdd, PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp,
              WithLp.toLp_snd, he']⟩

/-- The monoidal sum `+ : D × D → D` of `D = Σ` (`k = perm`) or `D = O` (`k = orth`): `n + n'` on
objects, `(φ, v) + (φ', v') = (φ ⊕ φ', (v, v'))` on hom-points with `∞` absorbing; it preserves
identities and composition.
See more: Schwede, Symmetric spectra, Exercise E.I.47(i), opening definition.
See more: Schwede, Symmetric spectra, Exercise E.I.48(i), opening definition.
Catalogue: ht-con-monoidal-sum-on-the-parametrizing-category-of-symmetric-spec,
ht-con-monoidal-sum-on-the-parametrizing-category-o-of-orthogonal-s. -/
def sum (k : IndexingKind) (hk : k ≠ nat) :
    IndexingCategory k × IndexingCategory k ⥤ IndexingCategory k where
  obj p := ⟨p.1.as + p.2.as⟩
  map f := k.sumHom hk f.1 f.2
  map_id p := by
    have key (n n' : ℕ) : OrthogonalEmbeddingSpace.sum
        (OrthogonalEmbeddingSpace.id (EuclideanSpace ℝ (Fin n)))
        (OrthogonalEmbeddingSpace.id (EuclideanSpace ℝ (Fin n'))) =
          OrthogonalEmbeddingSpace.id (EuclideanSpace ℝ (Fin (n + n'))) := by
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))
      · refine ContinuousLinearMap.ext fun x => ?_
        change (OrthogonalEmbeddingSpace.finAddSplit n n').symm _ = x
        simp only [ContinuousLinearEquiv.comp_coe, ContinuousLinearMap.toLinearMap_comp,
          ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
          ContinuousLinearEquiv.toLinearEquiv_symm, ContinuousLinearMap.coe_prodMap,
          ContinuousLinearMap.coe_id, LinearMap.prodMap_id,
          ContinuousLinearEquiv.trans_toLinearEquiv, LinearMap.id_comp, LinearEquiv.comp_coe,
          LinearEquiv.coe_coe, LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, WithLp.prodContinuousLinearEquiv_apply,
          ContinuousLinearEquiv.coe_symm_toLinearEquiv, WithLp.prodContinuousLinearEquiv_symm_apply,
          WithLp.toLp_ofLp, LinearIsometryEquiv.symm_apply_apply]
      · change (OrthogonalEmbeddingSpace.finAddSplit n n').symm (WithLp.toLp 2 (0, 0)) = 0
        simp only [EmbeddingLike.map_eq_zero_iff, WithLp.toLp_eq_zero, Prod.mk_eq_zero, and_self]
    exact Subtype.ext (key _ _)
  map_comp f g := by
    have key {l m n l' m' n' : ℕ}
        (f : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m)))
        (g : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
        (f' : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin l')) (EuclideanSpace ℝ (Fin m')))
        (g' : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin m')) (EuclideanSpace ℝ (Fin n'))) :
        OrthogonalEmbeddingSpace.sum (f.comp g) (f'.comp g') =
          (OrthogonalEmbeddingSpace.sum f f').comp (OrthogonalEmbeddingSpace.sum g g') := by
      induction f using OnePoint.rec <;> induction g using OnePoint.rec <;>
        induction f' using OnePoint.rec <;> induction g' using OnePoint.rec
      case coe.coe.coe.coe a b a' b' =>
        have hb : ∀ {i j i' j' : ℕ} (φ : EuclideanSpace ℝ (Fin i) →L[ℝ] EuclideanSpace ℝ (Fin j))
            (φ' : EuclideanSpace ℝ (Fin i') →L[ℝ] EuclideanSpace ℝ (Fin j')) y,
            OrthogonalEmbeddingSpace.blockSum φ φ' y =
              (OrthogonalEmbeddingSpace.finAddSplit j j').symm (WithLp.toLp 2
                (φ (WithLp.ofLp (OrthogonalEmbeddingSpace.finAddSplit i i' y)).1,
                  φ' (WithLp.ofLp (OrthogonalEmbeddingSpace.finAddSplit i i' y)).2)) :=
          fun _ _ _ => rfl
        refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))
        · refine ContinuousLinearMap.ext fun x => ?_
          change OrthogonalEmbeddingSpace.blockSum (b.1.1.comp a.1.1) (b'.1.1.comp a'.1.1) x =
            OrthogonalEmbeddingSpace.blockSum b.1.1 b'.1.1
              (OrthogonalEmbeddingSpace.blockSum a.1.1 a'.1.1 x)
          simp only [hb, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
          rfl
        · change (OrthogonalEmbeddingSpace.finAddSplit n n').symm
              (WithLp.toLp 2 (b.1.1 a.1.2 + b.1.2, b'.1.1 a'.1.2 + b'.1.2)) =
            OrthogonalEmbeddingSpace.blockSum b.1.1 b'.1.1
                ((OrthogonalEmbeddingSpace.finAddSplit m m').symm
                  (WithLp.toLp 2 (a.1.2, a'.1.2))) +
              (OrthogonalEmbeddingSpace.finAddSplit n n').symm (WithLp.toLp 2 (b.1.2, b'.1.2))
          simp only [hb, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp, ← map_add,
            ← WithLp.toLp_add, Prod.mk_add_mk]
      all_goals rfl
    exact Subtype.ext (key f.1.1 g.1.1 f.2.1 g.2.1)

end IndexingKind

/-- The monoidal sum `+ : Σ × Σ → Σ` on the category parametrizing symmetric spectra.
See more: Schwede, Symmetric spectra, Exercise E.I.47(i), opening definition.
Catalogue: ht-con-monoidal-sum-on-the-parametrizing-category-of-symmetric-spec. -/
abbrev IndexingCategory.permSum :
    IndexingCategory .perm × IndexingCategory .perm ⥤ IndexingCategory .perm :=
  IndexingKind.sum .perm nofun

/-- The monoidal sum `+ : O × O → O` on the category parametrizing orthogonal spectra.
See more: Schwede, Symmetric spectra, Exercise E.I.48(i), opening definition.
Catalogue: ht-con-monoidal-sum-on-the-parametrizing-category-o-of-orthogonal-s. -/
abbrev IndexingCategory.orthSum :
    IndexingCategory .orth × IndexingCategory .orth ⥤ IndexingCategory .orth :=
  IndexingKind.sum .orth nofun

end
