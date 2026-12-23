import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.ThomSpace
import Canon.Lemmas.ComplementaryLemmas.OrthogonalAction.Basic

/-!
# The linear isometries act on the prespectrum underlying an orthogonal spectrum

For an orthogonal `G`-spectrum `X` and a universe `U`, every linear isometry `f : U → U` with
`f(V) ⊆ W` and every vector `w` of `W` orthogonal to `f(V)` give a map `X(V) → X(W)`. It depends
only on `w` and the restriction of `f` to `V`. These maps make the underlying `G`-prespectrum an
`𝕃`-prespectrum.

## Main definitions

* `ComplementaryLemmas.isometryMap`: the map `X(V) → X(W)` of a pair `(f, w)`.
* `ComplementaryLemmas.underlyingGLPrespectrum`: the functor from orthogonal `G`-spectra to
  `𝕃`-prespectra.

## Main results

* `ComplementaryLemmas.level_isometryMap_orthonormalBasis`: in coordinates, the map of `(f, w)` is a
  structure map followed by an orthogonal matrix.
-/

open CategoryTheory CoordinateFree CoordinateFreeOrthogonalSpectrum OnePoint Topology
open ComplementaryLemmas.OrthogonalAction
open scoped InnerProductSpace Matrix

noncomputable section

namespace ComplementaryLemmas

section Coordinates

variable {E F H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Submodule ℝ E} {W : Submodule ℝ F} {Z : Submodule ℝ H} {n k l : ℕ}
  (b : OrthonormalBasis (Fin n) ℝ V) (d : OrthonormalBasis (Fin k) ℝ W)
  (e : OrthonormalBasis (Fin l) ℝ Z)

namespace ThomPoint

/-- The linear isometry `V → W` of a pair. -/
def restrict (p : ThomPoint V W) : V →ₗᵢ[ℝ] W where
  toLinearMap := p.isometry.toLinearIsometry.toLinearMap.restrict p.map_mem
  norm_map' v := p.isometry.toLinearIsometry.norm_map v

/-- The pair in coordinates: a pair of an isometric embedding `ℝⁿ → ℝᵏ` and a vector orthogonal to
its image. -/
def coords (p : ThomPoint V W) :
    OrthogonalComplementBundle (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)) :=
  ⟨((d.repr.toLinearIsometry.comp
      (p.restrict.comp b.repr.symm.toLinearIsometry)).toContinuousLinearMap,
      d.repr ⟨p.vector, p.vector_mem⟩), fun y => LinearIsometry.norm_map _ y,
    fun y => (d.repr.inner_map_map _ _).trans (p.inner_eq_zero _ (b.repr.symm y).2)⟩

theorem coords_comp (q : ThomPoint W Z) (p : ThomPoint V W) :
    OrthogonalEmbeddingSpace.comp (OnePoint.some (p.coords b d)) (OnePoint.some (q.coords d e)) =
      OnePoint.some ((q.comp p).coords b e) := by
  refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun y => ?_) ?_))
  · change e.repr (q.restrict (d.repr.symm (d.repr (p.restrict (b.repr.symm y))))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  · change e.repr (q.restrict (d.repr.symm (d.repr _))) + e.repr _ = _
    rw [LinearIsometryEquiv.symm_apply_apply, ← map_add]
    rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem coe_repr_symm (u : EuclideanSpace ℝ (Fin k)) :
    (d.repr.symm u : F) = ∑ i, u i • (d i : F) := by
  rw [← d.sum_repr_symm, Submodule.coe_sum]
  rfl

/-- The pair in coordinates is an orthogonal matrix `C` after the standard embedding with a vector,
if `C` is so for the bases `b` and `d` and a family `c` that spans the vector of the pair. -/
theorem comp_eq_coords (p : ThomPoint V W) {m : ℕ} (h : n + m = k) {c : Fin m → F}
    (hc : ∑ j, ⟪c j, p.vector⟫_ℝ • c j = p.vector) {C : Matrix.orthogonalGroup (Fin k) ℝ}
    (hC : ∀ y z, ∑ i, ((C : Matrix (Fin k) (Fin k) ℝ) *ᵥ (Fin.append y z ∘ Fin.cast h.symm)) i •
      (d i : F) = ∑ i, y i • p.isometry (b i) + ∑ j, z j • c j) :
    (structurePt h (OnePoint.some fun j => ⟪c j, p.vector⟫_ℝ)).comp (matrixPt C) =
      OnePoint.some (p.coords b d) := by
  refine (comp_eq_coe_iff h C _ _).2 ⟨fun y => d.repr.symm.injective (Subtype.ext ?_),
    d.repr.symm.injective (Subtype.ext ?_)⟩
  · refine (coe_repr_symm d _).trans ((hC (WithLp.ofLp y) 0).trans ?_)
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    change _ = ((d.repr.symm (d.repr (p.restrict (b.repr.symm y))) : W) : F)
    rw [LinearIsometryEquiv.symm_apply_apply]
    change _ = p.isometry.toLinearIsometry (b.repr.symm y : E)
    rw [coe_repr_symm, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
  · refine (coe_repr_symm d _).trans ((hC 0 fun j => ⟪c j, p.vector⟫_ℝ).trans ?_)
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, hc]
    change _ = ((d.repr.symm (d.repr ⟨p.vector, p.vector_mem⟩) : W) : F)
    rw [LinearIsometryEquiv.symm_apply_apply]

/-- If the matrices `A` and `B` are the action of `g` in the bases `b` and `d`, then they conjugate
the coordinates of a pair to those of its conjugate. -/
theorem coords_conj {G : Type} [Group G] (α : G →* (E ≃ₗᵢ[ℝ] E)) (β : G →* (F ≃ₗᵢ[ℝ] F))
    (hV : ∀ g, ∀ v ∈ V, α g v ∈ V) (hW : ∀ g, ∀ w ∈ W, β g w ∈ W) (g : G) (p : ThomPoint V W)
    {A : Matrix.orthogonalGroup (Fin n) ℝ} {B : Matrix.orthogonalGroup (Fin k) ℝ}
    (hA : ∀ y, ∑ i, ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) i • (b i : E) =
      α g (∑ i, y i • (b i : E)))
    (hB : ∀ y, ∑ i, ((B : Matrix (Fin k) (Fin k) ℝ) *ᵥ y) i • (d i : F) =
      β g (∑ i, y i • (d i : F))) :
    (matrixPt A).comp (OnePoint.some ((p.conj α β hV hW g).coords b d)) =
      OrthogonalEmbeddingSpace.comp (OnePoint.some (p.coords b d)) (matrixPt B) := by
  have hA' (y) : (b.repr.symm (orthogonalIsometry n A y) : E) = α g (b.repr.symm y) := by
    rw [coe_repr_symm, coe_repr_symm]
    exact hA (WithLp.ofLp y)
  have hB' (w : W) : orthogonalIsometry k B (d.repr w) = d.repr ⟨β g w, hW g _ w.2⟩ := by
    refine d.repr.symm.injective (Subtype.ext ?_)
    rw [LinearIsometryEquiv.symm_apply_apply, coe_repr_symm]
    refine (hB (WithLp.ofLp (d.repr w))).trans ?_
    rw [← coe_repr_symm, LinearIsometryEquiv.symm_apply_apply]
  refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun y => ?_) ?_))
  · change d.repr ((p.conj α β hV hW g).restrict (b.repr.symm (orthogonalIsometry n A y))) =
      orthogonalIsometry k B (d.repr (p.restrict (b.repr.symm y)))
    rw [hB']
    refine congrArg d.repr (Subtype.ext ?_)
    change β g (p.isometry.toLinearIsometry (α g⁻¹ (b.repr.symm (orthogonalIsometry n A y)))) = _
    rw [hA', map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]
    rfl
  · refine (congrArg (· + _) (map_zero ((p.conj α β hV hW g).coords b d).1.1)).trans
      ((zero_add _).trans ((hB' ⟨p.vector, p.vector_mem⟩).symm.trans (add_zero _).symm))

theorem continuous_coords [FiniteDimensional ℝ V] :
    Continuous fun p : ThomPoint V W => p.coords b d := by
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_clm_apply.2 fun y => ?_) ?_) _
  · exact d.repr.continuous.comp (Continuous.subtype_mk
      (continuous_apply_subspace.comp (continuous_isometry.prodMk continuous_const)) _)
  · exact d.repr.continuous.comp (continuous_vector.subtype_mk _)

/-- On the pairs with isometry in a compact set, the coordinates extend to a continuous map of
one-point compactifications. -/
theorem continuous_map_coords [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {K : Set (LinearIsometrySpace E F)} (hK : IsCompact K) :
    Continuous (OnePoint.map fun p : {p : ThomPoint V W // p.isometry ∈ K} => p.1.coords b d) := by
  have hc := (continuous_coords b d (V := V) (W := W)).comp
    (continuous_subtype_val (p := fun p : ThomPoint V W => p.isometry ∈ K))
  refine OnePoint.continuous_map hc ?_
  have := BoxProduct.locallyCompactSpace_orthogonalComplementBundle (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin k))
  rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
  refine (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun s hs => ?_
  obtain ⟨r, hr⟩ :=
    (hs.image (continuous_snd.comp continuous_subtype_val)).isBounded.subset_closedBall 0
  refine ⟨{p | ‖p.1.vector‖ ≤ r}, ?_, fun p hp hs => hp ?_⟩
  · rw [Subtype.isCompact_iff]
    have he : Subtype.val '' {z : {p : ThomPoint V W // p.isometry ∈ K} | ‖z.1.vector‖ ≤ r} =
        {p : ThomPoint V W | p.isometry ∈ K ∧ ‖p.vector‖ ≤ r} :=
      Set.ext fun p => ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩, fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩⟩
    exact he ▸ isCompact_part hK r
  · have := hr ⟨_, hs, rfl⟩
    rw [mem_closedBall_zero_iff] at this
    exact (d.repr.norm_map _).symm.trans_le this

end ThomPoint

/-- For `V ⊆ W` there is an orthogonal matrix that takes the standard basis to a basis of `V` with a
basis of its complement in `W`. -/
theorem exists_matrix_of_le {V W : Submodule ℝ E} (h : V ≤ W) (b : OrthonormalBasis (Fin n) ℝ V)
    (d : OrthonormalBasis (Fin k) ℝ W) {m : ℕ} (hm : n + m = k)
    (c : OrthonormalBasis (Fin m) ℝ ↥(W ⊓ Vᗮ)) : ∃ C : Matrix.orthogonalGroup (Fin k) ℝ,
      ∀ y z, ∑ i, ((C : Matrix (Fin k) (Fin k) ℝ) *ᵥ (Fin.append y z ∘ Fin.cast hm.symm)) i •
        (d i : E) = ∑ i, y i • (b i : E) + ∑ j, z j • (c j : E) := by
  subst hm
  let g : Fin (n + m) → W :=
    Fin.append (fun i => ⟨b i, h (b i).2⟩) (fun j => ⟨c j, (c j).2.1⟩)
  have hb (i j : Fin n) : ⟪(b i : E), (b j : E)⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.1 b.orthonormal i j
  have hc (i j : Fin m) : ⟪(c i : E), (c j : E)⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.1 c.orthonormal i j
  have hbc (i : Fin n) (j : Fin m) : ⟪(b i : E), (c j : E)⟫_ℝ = 0 := (c j).2.2 _ (b i).2
  have hne (i : Fin n) (j : Fin m) : Fin.castAdd m i ≠ Fin.natAdd n j := fun h =>
    (i.2.trans_le (Nat.le_add_right n j)).ne (congrArg Fin.val h)
  have hne' (i : Fin n) (j : Fin m) := (hne i j).symm
  have hg : Orthonormal ℝ g := by
    refine orthonormal_iff_ite.2 fun i j => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [g, hb, hc, hbc, hne, hne', real_inner_comm]
  have := Module.Finite.of_basis d.toBasis
  obtain ⟨e, he⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (Module.finrank_eq_card_basis d.toBasis) (v := g) (s := Set.univ)
    (hg.comp _ Subtype.val_injective)
  refine ⟨(orthogonalIsometry _).symm (e.repr.symm.trans d.repr), fun y z => ?_⟩
  refine (ThomPoint.coe_repr_symm d (orthogonalIsometry _ ((orthogonalIsometry _).symm
    (e.repr.symm.trans d.repr)) (WithLp.toLp 2 (Fin.append y z)))).symm.trans ?_
  rw [MulEquiv.apply_symm_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, ThomPoint.coe_repr_symm]
  simp [Fin.sum_univ_add, he, g]

end Coordinates

variable {G : Type} [Group G] [TopologicalSpace G] {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} (F : OrthogonalGSpectrum.PrespectrumForget 𝒰)
  (X : OrthogonalGSpectrum.{0} G)

/-- The map `X_V → X_W` of a pair `(f, w)`, for the prespectrum underlying an orthogonal spectrum:
in coordinates, the action of the pair of an isometric embedding and a vector. -/
def isometryMap {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1) (x : (F.functor.obj X).space V) :
    (F.functor.obj X).space W :=
  (F.level X W).symm
    (embeddingAct X.obj.V (F.level X V x) (OnePoint.some (p.coords (F.b V) (F.b W))))

theorem level_isometryMap {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1)
    (x : (F.functor.obj X).space V) : F.level X W (isometryMap F X p x) =
      embeddingAct X.obj.V (F.level X V x) (OnePoint.some (p.coords (F.b V) (F.b W))) :=
  (F.level X W).apply_symm_apply _

/-- The map of a pair `(f, w)` is the structure map at `w` followed by an orthogonal matrix `C`, for
a family `c` of vectors in which `w` is expanded and which completes `f(V)`. -/
theorem level_isometryMap_eq {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1) {m : ℕ}
    (hm : Module.finrank ℝ V.1 + m = Module.finrank ℝ W.1) {c : Fin m → U}
    (hc : ∑ j, ⟪c j, p.vector⟫_ℝ • c j = p.vector)
    {C : Matrix.orthogonalGroup (Fin (Module.finrank ℝ W.1)) ℝ}
    (hC : ∀ y z, ∑ i, ((C : Matrix (Fin _) (Fin _) ℝ) *ᵥ (Fin.append y z ∘ Fin.cast hm.symm)) i •
      (F.b W i : U) = ∑ i, y i • p.isometry (F.b V i) + ∑ j, z j • c j)
    (x : (F.functor.obj X).space V) : F.level X W (isometryMap F X p x) =
      X.obj.V.act _ C (X.obj.V.σ _ m _ hm (F.level X V x)
        (OnePoint.some fun j => ⟪c j, p.vector⟫_ℝ)) := by
  rw [level_isometryMap, ← ThomPoint.comp_eq_coords _ _ p hm hc hC, embeddingAct_comp]

/-- The map of a pair `(f, w)` in an orthonormal basis `c` of the complement of `f(V)` in `W`. -/
theorem level_isometryMap_orthonormalBasis {V W : 𝒰.indexingSet} (p : ThomPoint V.1 W.1) {m : ℕ}
    (hm : Module.finrank ℝ V.1 + m = Module.finrank ℝ W.1)
    (c : OrthonormalBasis (Fin m) ℝ
      ↥(W.1 ⊓ (V.1.map p.isometry.toLinearIsometry.toLinearMap)ᗮ))
    {C : Matrix.orthogonalGroup (Fin (Module.finrank ℝ W.1)) ℝ}
    (hC : ∀ y z, ∑ i, ((C : Matrix (Fin _) (Fin _) ℝ) *ᵥ (Fin.append y z ∘ Fin.cast hm.symm)) i •
      (F.b W i : U) = ∑ i, y i • p.isometry (F.b V i) + ∑ j, z j • (c j : U))
    (x : (F.functor.obj X).space V) : F.level X W (isometryMap F X p x) =
      X.obj.V.act _ C (X.obj.V.σ _ m _ hm (F.level X V x)
        (OnePoint.some fun j => ⟪(c j : U), p.vector⟫_ℝ)) := by
  refine level_isometryMap_eq F X p hm ?_ hC x
  refine (Submodule.coe_sum _ _ _).symm.trans (congrArg Subtype.val (c.sum_repr' ⟨p.vector,
    p.vector_mem, ?_⟩))
  rintro _ ⟨v, hv, rfl⟩
  exact p.inner_eq_zero v hv

/-- The prespectrum underlying an orthogonal `G`-spectrum, with the action of the linear isometries.
See more: Mandell–May, Lemma I.7.7. -/
def orthogonalGLPrespectrum : GLPrespectrum 𝒰 where
  toGPrespectrum := F.functor.obj X
  isom := isometryMap F X
  isom_base {V W} p := by
    refine (F.level X W).injective ?_
    rw [level_isometryMap, F.level_base, F.level_base, embeddingAct_base]
  isom_translation {V W} h a x := by
    refine (F.level X W).injective ?_
    have := V.2.1
    have := W.2.1
    have hm := Submodule.finrank_add_inf_finrank_orthogonal h
    rw [inf_comm] at hm
    let c := stdOrthonormalBasis ℝ ↥(W.1 ⊓ V.1ᗮ)
    obtain ⟨C, hC⟩ := exists_matrix_of_le h (F.b V) (F.b W) hm c
    have hc : ∑ j, ⟪(c j : U), (a : U)⟫_ℝ • (c j : U) = a :=
      (Submodule.coe_sum _ _ _).symm.trans (congrArg Subtype.val (c.sum_repr' a))
    rw [F.level_structureMap X V W h _ hm c C hC]
    exact level_isometryMap_eq F X (.translation h a) hm hc hC x
  isom_comp {V W Z} q p x := by
    refine (F.level X Z).injective ?_
    rw [level_isometryMap, level_isometryMap, level_isometryMap, embeddingAct_embeddingAct,
      ThomPoint.coords_comp]
  isom_conj {V W} g p x := by
    refine (F.level X W).injective ?_
    rw [level_isometryMap, F.level_act, F.level_act, level_isometryMap]
    simp only [OrthogonalGSpectrum.diagonalAct]
    rw [map_embeddingAct, ← embeddingAct_matrixPt, ← embeddingAct_matrixPt,
      embeddingAct_embeddingAct, embeddingAct_embeddingAct,
      ThomPoint.coords_conj _ _ _ _ _ _ g p (F.ρ_spec V g) (F.ρ_spec W g)]
  continuous_isom V W K hK := by
    have := V.2.1
    have := W.2.1
    refine ((F.level X W).symm.continuous.comp ((continuous_embeddingAct X.obj.V _ _).comp
      (((F.level X V).continuous.comp continuous_snd).prodMk ((ThomPoint.continuous_map_coords
        (F.b V) (F.b W) hK).comp continuous_fst)))).congr fun q => ?_
    obtain ⟨p, x⟩ := q
    induction p using OnePoint.rec with
    | infty => exact (F.level X W).symm_apply_eq.2 (F.level_base X W).symm
    | coe p => rfl

variable {X} in
/-- The maps of the pairs are natural in the orthogonal spectrum. -/
theorem map_isometryMap {Y : OrthogonalGSpectrum.{0} G} (φ : X ⟶ Y) {V W : 𝒰.indexingSet}
    (p : ThomPoint V.1 W.1) (x : (F.functor.obj X).space V) :
    (F.functor.map φ).toHom.map W (isometryMap F X p x) =
      isometryMap F Y p ((F.functor.map φ).toHom.map V x) := by
  refine (F.level Y W).injective ?_
  rw [F.level_map, level_isometryMap, level_isometryMap, F.level_map, map_embeddingAct]

/-- The underlying `𝕃`-prespectrum of an orthogonal `G`-spectrum, as a functor.
See more: Mandell–May, Lemma I.7.7. -/
def underlyingGLPrespectrum : OrthogonalGSpectrum.{0} G ⥤ GLPrespectrum 𝒰 where
  obj X := orthogonalGLPrespectrum F X
  map φ := ⟨(F.functor.map φ).toHom, map_isometryMap F φ⟩
  map_id X := GLPrespectrum.Hom.ext (congrArg (fun f => f.toHom) (F.functor.map_id X))
  map_comp φ ψ := GLPrespectrum.Hom.ext (congrArg (fun f => f.toHom) (F.functor.map_comp φ ψ))

end ComplementaryLemmas
