import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.RankNullity

noncomputable section

namespace GSphereIndexCatWidening

open CategoryTheory OnePoint CoordinateFree

/-- `ℝ^∞`: the span of the standard basis vectors `eₙ` of `ℓ²(ℕ)`. -/
abbrev realInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

/-- The standard basis vectors of `ℓ²(ℕ)` are orthonormal. -/
theorem orthonormal_single : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- `ℝ^∞` has countably infinite dimension. -/
theorem isUniverse_realInfty : IsUniverse realInfty :=
  ⟨(rank_span orthonormal_single.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_single.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

/-- In a universe, every finite-dimensional inner-product space embeds isometrically orthogonally
to any finite-dimensional subspace. -/
theorem exists_isometry_orthogonal {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [IsUniverse U] (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (W : Submodule ℝ U) [FiniteDimensional ℝ W] :
    ∃ f : V →ₗᵢ[ℝ] U, ∀ v, f v ∈ Wᗮ := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  have hr := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [hc.sup_eq_top, hc.inf_eq_bot, rank_top, rank_bot, add_zero,
    IsUniverse.rank_eq_aleph0 (U := U)] at hr
  have hperp : (Module.finrank ℝ V : Cardinal) ≤ Module.rank ℝ Wᗮ := by
    by_contra h
    exact (Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ W)
      ((not_le.1 h).trans Cardinal.natCast_lt_aleph0)).ne hr.symm
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hperp
  have hS : Module.finrank ℝ (Submodule.span ℝ (s : Set Wᗮ)) = Module.finrank ℝ V := by
    rw [finrank_span_finset_eq_card hli, hs]
  let e : V ≃ₗᵢ[ℝ] Submodule.span ℝ (s : Set Wᗮ) := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ (s : Set Wᗮ))).reindex (finCongr hS)).repr.symm
  exact ⟨Wᗮ.subtypeₗᵢ.comp ((Submodule.span ℝ (s : Set Wᗮ)).subtypeₗᵢ.comp e.toLinearIsometry),
    fun v => ((e v : Submodule.span ℝ (s : Set Wᗮ)) : Wᗮ).2⟩

/-- `ℝ^∞` with the trivial action of the infinite cyclic group, a `G`-universe. -/
def trivialUniverse : GUniverse (Multiplicative ℤ) realInfty where
  act := 1
  continuous_act _ := continuous_const
  isUniverse := isUniverse_realInfty
  exists_invariant_le W hW := ⟨W, hW, fun _ _ hv => hv, le_rfl⟩
  exists_fixed := ⟨⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩,
    fun h => orthonormal_single.ne_zero 0 (congrArg Subtype.val h), fun _ => rfl⟩
  exists_copy V W hV hW _ :=
    let ⟨f, hf⟩ := @exists_isometry_orthogonal _ _ _ isUniverse_realInfty V _ _ hV W hW
    ⟨f, fun _ v v' h => show f v' = f v from congrArg f (Subtype.ext h), hf⟩

/-- The first basis vector `e₀` of `ℝ^∞`. -/
def e₀ : realInfty := ⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩

/-- The object `0` of `K_G`. -/
def zeroObj : GSphereIndexCat trivialUniverse := ⟨GPrespectrum.zeroIndex trivialUniverse⟩

/-- The object `L = ℝ e₀` of `K_G` (invariant: the action is trivial). -/
def lineObj : GSphereIndexCat trivialUniverse :=
  ⟨⟨ℝ ∙ e₀, inferInstance, fun _ _ hv => hv⟩⟩

/-- The arrow `∞ : 0 → L` of `K_G`, the basepoint of `K_G(0, L) = S^L`. -/
def infArrow : zeroObj ⟶ lineObj := (⟨∞, Or.inr rfl⟩ : GSphereIndexCat.Hom zeroObj lineObj)

/-- The arrow `0 : 0 → L` of `K_G`, the point `0 ∈ L ⊂ S^L` (here `0 ⊆ L`). -/
def zeroArrow : zeroObj ⟶ lineObj :=
  (⟨(0 : ↥(lineObj.obj.1 ⊓ zeroObj.obj.1ᗮ)), Or.inl bot_le⟩ : GSphereIndexCat.Hom zeroObj lineObj)

/-- In `K_G` over `Multiplicative ℤ` the hom-space `K_G(0, L)` has two distinct points. -/
theorem zeroArrow_ne_infArrow : zeroArrow ≠ infArrow := fun h =>
  OnePoint.coe_ne_infty _ (congrArg Subtype.val h)

/-- The generator of `Multiplicative ℤ` acts on `K_G(0, L)`, fixing `0` (the action of `U` is
trivial). -/
theorem smul_zeroArrow : Multiplicative.ofAdd (1 : ℤ) • zeroArrow = zeroArrow := by
  apply Subtype.ext
  change OnePoint.map _ (OnePoint.some _) = OnePoint.some _
  rfl

/-- The infinite cyclic group is not compact, so it is not a compact Lie group: the source's
standing assumption fails of it. -/
theorem not_compactSpace : ¬ CompactSpace (Multiplicative ℤ) := by
  intro h
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  exact not_finite (Multiplicative ℤ)

end GSphereIndexCatWidening
