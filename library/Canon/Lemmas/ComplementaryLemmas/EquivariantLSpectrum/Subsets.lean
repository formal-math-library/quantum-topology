import Canon.AlgebraicTopology.Spectrum.Equivariant.LSpectrum

/-!
# The 𝕃-spectrum of subsets of orthogonal complements

For a `G`-universe `U` let `C_V` be the set of all subsets of the orthogonal complement of `V`, with
the indiscrete topology. A map from the sphere of `W - V` to `C_W` is the same as a subset of the
complement of `V`, so these spaces form a spectrum. A linear isometry acts on it by taking images.

## Main definitions

* `ComplementaryLemmas.subsetGL`: the `𝕃`-spectrum of subsets.
-/

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace ComplementaryLemmas

section Subset

variable {E F H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The subsets of the orthogonal complement of `V`. -/
def ComplementSubset (V : Submodule ℝ E) : Type := {s : Set E // s ⊆ Vᗮ}

/-- The indiscrete topology. -/
instance (V : Submodule ℝ E) : TopologicalSpace (ComplementSubset V) := ⊤

namespace ComplementSubset

variable {V : Submodule ℝ E} {W : Submodule ℝ F} {Z : Submodule ℝ H}

/-- The set of the `z` in the complement of `W` with `a + z ∈ s`. -/
def shift (W : Submodule ℝ E) (s : ComplementSubset V) (a : E) : ComplementSubset W :=
  ⟨{z | z ∈ Wᗮ ∧ a + z ∈ s.1}, fun _ hz => hz.1⟩

/-- The set of the `z` in the complement of `W` with `w + z ∈ f(s)`. -/
def image (p : ThomPoint V W) (s : ComplementSubset V) : ComplementSubset W :=
  ⟨{z | z ∈ Wᗮ ∧ ∃ x ∈ s.1, p.isometry x = p.vector + z}, fun _ hz => hz.1⟩

theorem image_comp (q : ThomPoint W Z) (p : ThomPoint V W) (s : ComplementSubset V) :
    image (q.comp p) s = image q (image p s) := by
  refine Subtype.ext (Set.ext fun z => and_congr_right fun hz => ⟨?_, ?_⟩)
  · rintro ⟨x, hx, h⟩
    replace h : q.isometry (p.isometry x) = q.isometry p.vector + q.vector + z := h
    have h' : q.isometry (p.isometry x - p.vector) = q.vector + z :=
      (map_sub q.isometry.toLinearIsometry _ _).trans (by
        change q.isometry (p.isometry x) - q.isometry p.vector = _
        rw [h]
        abel)
    refine ⟨p.isometry x - p.vector, ⟨fun w hw => ?_, x, hx, (add_sub_cancel _ _).symm⟩, h'⟩
    refine (q.isometry.toLinearIsometry.inner_map_map _ _).symm.trans ?_
    change inner ℝ (q.isometry w) (q.isometry (p.isometry x - p.vector)) = 0
    rw [h', inner_add_right, q.inner_eq_zero w hw, zero_add]
    exact hz _ (q.map_mem w hw)
  · rintro ⟨u, ⟨-, x, hx, h⟩, h'⟩
    refine ⟨x, hx, ?_⟩
    change q.isometry (p.isometry x) = q.isometry p.vector + q.vector + z
    rw [h, add_assoc, ← h']
    exact map_add q.isometry.toLinearIsometry _ _

end ComplementSubset

end Subset

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

theorem act_mem_orthogonal_iff (W : 𝒰.indexingSet) (g : G) (z : U) :
    𝒰.act g z ∈ W.1ᗮ ↔ z ∈ W.1ᗮ := by
  have h (g : G) (z : U) (hz : z ∈ W.1ᗮ) : 𝒰.act g z ∈ W.1ᗮ := fun w hw => by
    have h := hz _ (W.2.2 g⁻¹ w hw)
    rw [← (𝒰.act g).inner_map_map, map_inv] at h
    exact (congrArg (fun w => inner ℝ w (𝒰.act g z)) ((𝒰.act g).apply_symm_apply w)).symm.trans h
  refine ⟨fun hz => ?_, h g z⟩
  have := h g⁻¹ _ hz
  rwa [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply] at this

variable (𝒰) in
/-- The `𝕃`-prespectrum of the subsets of the orthogonal complements. -/
def subsetPrespectrum : GLPrespectrum 𝒰 where
  space V := ComplementSubset V.1
  base V := ⟨∅, Set.empty_subset _⟩
  structureMap V W h := ⟨fun p => p.2.elim ⟨∅, Set.empty_subset _⟩ fun a => p.1.shift W.1 a,
    continuous_top⟩
  structureMap_base V W h a := by
    induction a using OnePoint.rec with
    | infty => rfl
    | coe a => exact Subtype.ext (Set.eq_empty_of_forall_notMem fun z hz => hz.2)
  structureMap_infty V W h s := rfl
  structureMap_self V s := Subtype.ext (Set.ext fun z =>
    ⟨fun hz => (zero_add z).subst (motive := (· ∈ s.1)) hz.2,
      fun hz => ⟨s.2 hz, (zero_add z).symm.subst (motive := (· ∈ s.1)) hz⟩⟩)
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ s a b := Subtype.ext (Set.ext fun z =>
    and_congr_right fun hz =>
      ⟨fun h => (add_assoc _ _ _).symm.subst (motive := (· ∈ s.1)) h.2,
        fun h => ⟨add_mem b.2.2 (Submodule.orthogonal_le h₂₃ hz),
          (add_assoc _ _ _).subst (motive := (· ∈ s.1)) h⟩⟩)
  act V g s := ⟨{z | 𝒰.act g⁻¹ z ∈ s.1}, fun z hz v hv => by
    have := s.2 hz (𝒰.act g⁻¹ v) (V.2.2 g⁻¹ v hv)
    rwa [LinearIsometryEquiv.inner_map_map] at this⟩
  continuous_act V := continuous_top
  act_one V s := Subtype.ext (Set.ext fun z => by
    change 𝒰.act 1⁻¹ z ∈ s.1 ↔ z ∈ s.1
    rw [inv_one, map_one]
    rfl)
  act_mul V g h s := Subtype.ext (Set.ext fun z => by
    change 𝒰.act (g * h)⁻¹ z ∈ s.1 ↔ 𝒰.act h⁻¹ (𝒰.act g⁻¹ z) ∈ s.1
    rw [mul_inv_rev, map_mul]
    rfl)
  act_base V g := rfl
  structureMap_act V W h g s a b hb := Subtype.ext (Set.ext fun z => by
    change z ∈ W.1ᗮ ∧ 𝒰.act g⁻¹ (b + z) ∈ s.1 ↔ 𝒰.act g⁻¹ z ∈ W.1ᗮ ∧ a + 𝒰.act g⁻¹ z ∈ s.1
    rw [act_mem_orthogonal_iff, map_add, hb, map_inv, LinearIsometryEquiv.coe_inv,
      LinearIsometryEquiv.symm_apply_apply])
  isom p s := s.image p
  isom_base p := Subtype.ext (Set.eq_empty_of_forall_notMem fun z ⟨_, _, hx, _⟩ => hx)
  isom_translation h a s := Subtype.ext (Set.ext fun z => and_congr_right fun hz =>
    ⟨fun ⟨x, hx, e⟩ => (show x = a + z from e) ▸ hx, fun h => ⟨_, h, rfl⟩⟩)
  isom_comp q p s := ComplementSubset.image_comp q p s
  isom_conj {V W} g p s := Subtype.ext (Set.ext fun z => by
    change (z ∈ W.1ᗮ ∧ ∃ x, 𝒰.act g⁻¹ x ∈ s.1 ∧
      𝒰.act g (p.isometry (𝒰.act g⁻¹ x)) = 𝒰.act g p.vector + z) ↔
        𝒰.act g⁻¹ z ∈ W.1ᗮ ∧ ∃ x ∈ s.1, p.isometry x = p.vector + 𝒰.act g⁻¹ z
    rw [act_mem_orthogonal_iff, map_inv]
    refine and_congr_right fun _ => ⟨fun ⟨x, hx, h⟩ => ⟨_, hx, ?_⟩, fun ⟨x, hx, h⟩ =>
      ⟨𝒰.act g x, ?_⟩⟩
    · refine (𝒰.act g).injective (h.trans ?_)
      rw [map_add, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
    · rw [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply, h, map_add,
        LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
      exact ⟨hx, rfl⟩)
  continuous_isom V W K hK := continuous_top

variable (𝒰) in
/-- The `𝕃`-spectrum of the subsets of the orthogonal complements. -/
def subsetGL : GLSpectrum 𝒰 where
  obj := subsetPrespectrum 𝒰
  property V W h := by
    have : FiniteDimensional ℝ W.1 := W.2.1
    let e : ComplementSubset V.1 ≃
        ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) ((subsetPrespectrum 𝒰).base W) :=
      { toFun := (subsetPrespectrum 𝒰).adjointStructureMap V W h
        invFun φ := ⟨{x | ∃ (a : ↥(W.1 ⊓ V.1ᗮ)) (z : U),
            z ∈ (show ComplementSubset W.1 from φ.1 (.some a)).1 ∧ a + z = x}, by
          rintro _ ⟨a, z, hz, rfl⟩
          exact add_mem a.2.2 (Submodule.orthogonal_le h
            ((show ComplementSubset W.1 from φ.1 (.some a)).2 hz))⟩
        left_inv s := Subtype.ext (Set.ext fun x => by
          refine ⟨?_, fun hx => ?_⟩
          · rintro ⟨a, z, hz, rfl⟩
            exact hz.2
          · obtain ⟨y, hy, z, hz, rfl⟩ := W.1.exists_add_mem_mem_orthogonal x
            refine ⟨⟨y, hy, ?_⟩, z, ⟨hz, hx⟩, rfl⟩
            have := sub_mem (s.2 hx) (Submodule.orthogonal_le h hz)
            rwa [add_sub_cancel_right] at this)
        right_inv φ := Subtype.ext (ContinuousMap.ext fun a => by
          induction a using OnePoint.rec with
          | infty => exact φ.2.symm
          | coe a =>
            refine Subtype.ext (Set.ext fun z => ⟨?_, fun hz =>
              ⟨(show ComplementSubset W.1 from φ.1 (.some a)).2 hz, a, z, hz, rfl⟩⟩)
            rintro ⟨hz, b, y, hy, e⟩
            have hy' := (show ComplementSubset W.1 from φ.1 (.some b)).2 hy
            have hab : (b : U) - a ∈ W.1 ⊓ W.1ᗮ := ⟨sub_mem b.2.1 a.2.1, by
              rw [sub_eq_sub_iff_add_eq_add.2 (e.trans (add_comm _ _))]
              exact sub_mem hz hy'⟩
            rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hab
            obtain rfl : b = a := Subtype.ext hab
            exact add_left_cancel e ▸ hy) }
    exact (Homeomorph.mk e
      (((subsetPrespectrum 𝒰).structureMap V W h).curry.continuous.subtype_mk _)
        continuous_top).isHomeomorph

end ComplementaryLemmas
