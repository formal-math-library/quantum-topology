import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Composition
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Unital

/-!
# The indexing spaces `e(V ⊕ A)`

Fix an equivariant isometric isomorphism `e : U ⊕ U ≅ U` and an indexing space `A`. We consider the
spaces `e(V ⊕ A)`.
-/

open CategoryTheory CoordinateFree OnePoint Topology
open FoundationalLemmas.Hopkins (summand)
open WithLp (toLp)
open scoped InnerProductSpace

noncomputable section

namespace ComplementaryLemmas

namespace ThomPoint

variable {E F H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Submodule ℝ E} {W : Submodule ℝ F} {Z : Submodule ℝ H}

/-- The affine map `x ↦ f x + w` of a pair `(f, w)`. -/
def affine (p : ThomPoint V W) (x : E) : F := p.isometry x + p.vector

theorem affine_zero (p : ThomPoint V W) : p.affine 0 = p.vector :=
  (congrArg (· + p.vector) (map_zero p.isometry.toLinearIsometry)).trans (zero_add _)

/-- A pair is determined by its affine map. -/
theorem ext_affine {p q : ThomPoint V W} (h : ∀ x, p.affine x = q.affine x) : p = q := by
  have h₀ : p.vector = q.vector := p.affine_zero.symm.trans ((h 0).trans q.affine_zero)
  refine ThomPoint.ext (fun x => ?_) h₀
  have := h x
  rw [affine, affine, h₀] at this
  exact add_right_cancel this

theorem affine_comp (q : ThomPoint W Z) (p : ThomPoint V W) (x : E) :
    (q.comp p).affine x = q.affine (p.affine x) := by
  refine (add_assoc _ _ q.vector).symm.trans (congrArg (· + q.vector) ?_)
  exact (map_add q.isometry.toLinearIsometry _ _).symm

theorem affine_id (V : Submodule ℝ E) (x : E) : (ThomPoint.id V).affine x = x := add_zero x

theorem affine_conj {G : Type} [Group G] {α : G →* (E ≃ₗᵢ[ℝ] E)} {β : G →* (F ≃ₗᵢ[ℝ] F)}
    {hV : ∀ g, ∀ v ∈ V, α g v ∈ V} {hW : ∀ g, ∀ w ∈ W, β g w ∈ W} (g : G) (p : ThomPoint V W)
    (x : E) : (p.conj α β hV hW g).affine x = β g (p.affine (α g⁻¹ x)) :=
  (map_add (β g) _ _).symm

end ThomPoint

section Continuity

variable {E E' F F' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {V : Submodule ℝ E} {V' : Submodule ℝ E'}
  {W : Submodule ℝ F} {W' : Submodule ℝ F'} [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

attribute [local instance] FoundationalLemmas.LinearIsometries.t2Space_linearIsometrySpace

/-- Continuity on Thom spaces passes along a map of pairs that is continuous on compact sets of
linear isometries and applies a linear isometry to the vectors. -/
theorem IsThomContinuous.comp_map {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y] {y₀ : Y}
    {κ : ThomPoint V' W' → T → Y} (hκ : IsThomContinuous y₀ κ) (Φ : ThomPoint V W → ThomPoint V' W')
    {φ : LinearIsometrySpace E F → LinearIsometrySpace E' F'}
    (hφ : ∀ K, IsCompact K → ContinuousOn φ K) (hΦ : ∀ p, (Φ p).isometry = φ p.isometry)
    {ψ : F →ₗᵢ[ℝ] F'} (hψ : ∀ p, (Φ p).vector = ψ p.vector) :
    IsThomContinuous y₀ fun p t => κ (Φ p) t := by
  intro K hK
  let Φ' (z : {p : ThomPoint V W // p.isometry ∈ K}) :
      {p : ThomPoint V' W' // p.isometry ∈ φ '' K} := ⟨Φ z.1, _, z.2, (hΦ z.1).symm⟩
  have hc : Continuous Φ' := by
    refine Continuous.subtype_mk (ThomPoint.isEmbedding_pair.continuous_iff.2 ?_) _
    refine (((hφ K hK).comp_continuous (ThomPoint.continuous_isometry.comp continuous_subtype_val)
      fun z => z.2).prodMk (ψ.continuous.comp (ThomPoint.continuous_vector.comp
        continuous_subtype_val))).congr fun z => Prod.ext (hΦ z.1).symm (hψ z.1).symm
  have hprop (s : Set {p : ThomPoint V' W' // p.isometry ∈ φ '' K}) (hs : IsCompact s) :
      IsCompact (Φ' ⁻¹' s) := by
    obtain ⟨r, hr⟩ := (hs.image (ThomPoint.continuous_vector.comp
      continuous_subtype_val)).isBounded.subset_closedBall 0
    have hb : IsCompact {z : {p : ThomPoint V W // p.isometry ∈ K} | ‖z.1.vector‖ ≤ r} := by
      refine Subtype.isCompact_iff.2 ?_
      have he : Subtype.val '' {z : {p : ThomPoint V W // p.isometry ∈ K} | ‖z.1.vector‖ ≤ r} =
          {p : ThomPoint V W | p.isometry ∈ K ∧ ‖p.vector‖ ≤ r} :=
        Set.ext fun p => ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩, fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩⟩
      exact he ▸ ThomPoint.isCompact_part hK r
    refine hb.of_isClosed_subset (hs.isClosed.preimage hc) fun z hz => ?_
    have := mem_closedBall_zero_iff.1 (hr (Set.mem_image_of_mem _ hz))
    exact ((ψ.norm_map _).symm.trans (congrArg norm (hψ z.1).symm)).le.trans this
  have hmap : Continuous (OnePoint.map Φ') := by
    refine OnePoint.continuous_map hc ?_
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun s hs =>
      ⟨_, hprop s hs, fun z hz => hz⟩
  refine ((hκ _ (hK.image_of_continuousOn (hφ K hK))).comp ((hmap.comp continuous_fst).prodMk
    continuous_snd)).congr fun q => ?_
  obtain ⟨q, t⟩ := q
  induction q using OnePoint.rec <;> rfl

end Continuity

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

namespace Folding

variable (e : Folding 𝒰)

/-- The indexing space `e(V₁ ⊕ V₂)`. -/
def sumLevel (V₁ V₂ : 𝒰.indexingSet) : 𝒰.indexingSet :=
  ⟨(sumSubspace V₁.1 V₂.1).map e.equiv.toLinearEquiv.toLinearMap,
    have := finiteDimensional_sumSubspace V₁.1 V₂.1
    inferInstance, by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨toLp 2 fun i => 𝒰.act g (x i), ⟨V₁.2.2 g _ hx.1, V₂.2.2 g _ hx.2⟩, e.equivariant g x⟩⟩

/-- The isomorphism `e : V₁ ⊕ V₂ ≅ e(V₁ ⊕ V₂)` as a pair. -/
def sumFold (V₁ V₂ : 𝒰.indexingSet) : ThomPoint (sumSubspace V₁.1 V₂.1) (e.sumLevel V₁ V₂).1 where
  isometry := ⟨e.equiv.toLinearIsometry⟩
  vector := 0
  map_mem x hx := ⟨x, hx, rfl⟩
  vector_mem := zero_mem _
  inner_eq_zero _ _ := inner_zero_right _

/-- The inverse of the isomorphism `e : V₁ ⊕ V₂ ≅ e(V₁ ⊕ V₂)` as a pair. -/
def sumUnfold (V₁ V₂ : 𝒰.indexingSet) : ThomPoint (e.sumLevel V₁ V₂).1 (sumSubspace V₁.1 V₂.1) where
  isometry := ⟨e.equiv.symm.toLinearIsometry⟩
  vector := 0
  map_mem := by
    rintro _ ⟨x, hx, rfl⟩
    exact (e.equiv.symm_apply_apply x).symm ▸ hx
  vector_mem := zero_mem _
  inner_eq_zero _ _ := inner_zero_right _

variable {V₁ V₂ W₁ W₂ Z₁ Z₂ : 𝒰.indexingSet}

theorem affine_sumFold (x : PiLp 2 fun _ : Fin 2 => U) : (e.sumFold V₁ V₂).affine x = e.equiv x :=
  add_zero _

theorem affine_sumUnfold (x : U) : (e.sumUnfold V₁ V₂).affine x = e.equiv.symm x :=
  add_zero _

theorem sumUnfold_comp_sumFold : (e.sumUnfold V₁ V₂).comp (e.sumFold V₁ V₂) = .id _ :=
  ThomPoint.ext_affine fun x => by
    rw [ThomPoint.affine_comp, affine_sumFold, affine_sumUnfold, e.equiv.symm_apply_apply,
      ThomPoint.affine_id]

theorem mem_sumLevel {x : U} :
    x ∈ (e.sumLevel V₁ V₂).1 ↔ e.equiv.symm x ∈ sumSubspace V₁.1 V₂.1 := by
  refine ⟨?_, fun h => ⟨_, h, e.equiv.apply_symm_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact (e.equiv.symm_apply_apply y).symm ▸ hy

theorem sumLevel_mono (V₂ : 𝒰.indexingSet) (h : V₁.1 ≤ W₁.1) :
    (e.sumLevel V₁ V₂).1 ≤ (e.sumLevel W₁ V₂).1 :=
  Submodule.map_mono fun _ hx => ⟨h hx.1, hx.2⟩

theorem inner_equiv (a b : U) (x : U) : ⟪e.equiv (toLp 2 ![a, b]), x⟫_ℝ =
    ⟪a, e.equiv.symm x 0⟫_ℝ + ⟪b, e.equiv.symm x 1⟫_ℝ :=
  (e.equiv.inner_map_eq_flip _ x).trans ((PiLp.inner_apply _ _).trans (Fin.sum_univ_two _))

/-- The map `a ↦ e(a, 0)` from the complement of `V` in `W` to that of `e(V ⊕ V₂)` in
`e(W ⊕ V₂)`. -/
def complement (V W V₂ : 𝒰.indexingSet) :
    ↥(W.1 ⊓ V.1ᗮ) ≃ₜ ↥((e.sumLevel W V₂).1 ⊓ (e.sumLevel V V₂).1ᗮ) where
  toFun a := ⟨e.equiv (toLp 2 ![(a : U), 0]), ⟨_, ⟨a.2.1, zero_mem _⟩, rfl⟩, by
    rintro _ ⟨x, hx, rfl⟩
    refine (e.equiv.inner_map_map x _).trans ?_
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    exact (congrArg₂ (· + ·) (a.2.2 _ hx.1) (inner_zero_right (x 1))).trans (add_zero 0)⟩
  invFun b := ⟨e.equiv.symm b 0, (e.mem_sumLevel.1 b.2.1).1, fun v hv => by
    have := b.2.2 (e.equiv (toLp 2 ![v, 0])) ⟨_, ⟨hv, zero_mem _⟩, rfl⟩
    rwa [e.inner_equiv, inner_zero_left, add_zero] at this⟩
  left_inv a := Subtype.ext (congrArg (fun x => x 0) (e.equiv.symm_apply_apply _))
  right_inv b := Subtype.ext (by
    have := b.2.2 (e.equiv (toLp 2 ![0, e.equiv.symm b 1]))
      ⟨toLp 2 ![0, e.equiv.symm b 1], ⟨zero_mem _, (e.mem_sumLevel.1 b.2.1).2⟩, rfl⟩
    rw [e.inner_equiv, inner_zero_left, zero_add, inner_self_eq_zero] at this
    refine (congrArg e.equiv ?_).trans (e.equiv.apply_symm_apply b)
    refine Eq.trans ?_ (toLp_self (e.equiv.symm b))
    rw [this])
  continuous_toFun := (e.equiv.continuous.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by
      fin_cases i
      · exact continuous_subtype_val
      · exact continuous_const))).subtype_mk _
  continuous_invFun := ((PiLp.continuous_apply 2 _ 0).comp
    (e.equiv.symm.continuous.comp continuous_subtype_val)).subtype_mk _

theorem symm_equivariant (g : G) (x : U) :
    e.equiv.symm (𝒰.act g x) = toLp 2 fun i => 𝒰.act g (e.equiv.symm x i) :=
  e.equiv.symm_apply_eq.2 ((congrArg (𝒰.act g) (e.equiv.apply_symm_apply x).symm).trans
    (e.equivariant g _).symm)

end Folding

/-- Precomposition with a based homeomorphism is a homeomorphism of spaces of based maps. -/
theorem isHomeomorph_basedMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (φ : X ≃ₜ Y) {x : X} {y : Y} (h : φ x = y) (z : Z) :
    IsHomeomorph fun f : ContinuousMap.BasedMap y z =>
      (⟨f.1.comp φ, (congrArg f.1 h).trans f.2⟩ : ContinuousMap.BasedMap x z) := by
  refine isHomeomorph_iff_exists_inverse.2 ⟨?_, fun f => ⟨f.1.comp φ.symm,
    (congrArg f.1 (φ.symm_apply_eq.2 h.symm)).trans f.2⟩, fun f => ?_, fun f => ?_, ?_⟩
  · exact ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val).subtype_mk _
  · exact Subtype.ext (ContinuousMap.ext fun a => congrArg f.1 (φ.apply_symm_apply a))
  · exact Subtype.ext (ContinuousMap.ext fun a => congrArg f.1 (φ.symm_apply_apply a))
  · exact ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val).subtype_mk _

end ComplementaryLemmas
