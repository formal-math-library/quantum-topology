import Canon.Lemmas.ComplementaryLemmas.LoopDatum.WeightLattice

/-!
# Images of semisimple Lie algebras

Let `j` be an injective homomorphism from a Lie algebra `g` with nondegenerate Killing form to a Lie
algebra `L`, and `H` a splitting Cartan subalgebra of `g`. The image of `j` is reductive and the
image of `H` is a Cartan subalgebra of it; the weight lattice of `H` gives a lattice of linear forms
on the image of `H` with the corresponding properties.
-/

open LieAlgebra LieModule Module

namespace ComplementaryLemmas.LoopDatum

variable {k g L : Type*} [Field k] [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g] [IsKilling k g] [LieRing L] [LieAlgebra k L] {j : g →ₗ⁅k⁆ L}
  (hj : Function.Injective j)

include hj in
/-- The image of a Lie algebra with nondegenerate Killing form is reductive. -/
theorem radical_range_le : radical k j.range ≤ center k j.range := by
  have := (LieEquiv.ofInjective j hj).isKilling
  have : FiniteDimensional k j.range :=
    Module.Finite.equiv (LieEquiv.ofInjective j hj).toLinearEquiv
  rw [HasTrivialRadical.radical_eq_bot]
  exact bot_le

variable (H : LieSubalgebra k g) [H.IsCartanSubalgebra]

/-- The image of a Cartan subalgebra is abelian. -/
theorem isLieAbelian_map : IsLieAbelian (H.map j) where
  trivial := by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    have h : ⁅a, b⁆ = 0 := congrArg Subtype.val (trivial_lie_zero H H ⟨a, ha⟩ ⟨b, hb⟩)
    exact Subtype.ext ((j.map_lie a b).symm.trans (by rw [h, map_zero]; rfl))

include hj in
/-- The image of a Cartan subalgebra is a Cartan subalgebra of the image. -/
theorem isCartanSubalgebra_ofLe (h : H.map j ≤ j.range) :
    (LieSubalgebra.ofLe h).IsCartanSubalgebra where
  nilpotent := by
    have : IsLieAbelian (LieSubalgebra.ofLe h) := by
      have := isLieAbelian_map (j := j) H
      exact (lie_abelian_iff_equiv_lie_abelian (LieSubalgebra.equivOfLe h)).1 this
    infer_instance
  self_normalizing := by
    have hmem (b : g) : j b ∈ H.map j ↔ b ∈ H :=
      ⟨fun ⟨c, hc, hcb⟩ => hj hcb ▸ hc, fun hb => ⟨b, hb, rfl⟩⟩
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    obtain ⟨a, ha⟩ := x.2
    rw [LieSubalgebra.mem_normalizer_iff] at hx
    have h1 : a ∈ H.normalizer := (LieSubalgebra.mem_normalizer_iff _ _).2 fun b hb => by
      have h2 := hx ⟨j b, b, rfl⟩ ((LieSubalgebra.mem_ofLe _ _).2 ⟨b, hb, rfl⟩)
      rw [LieSubalgebra.mem_ofLe, LieSubalgebra.coe_bracket, ← ha] at h2
      exact (hmem _).1 (by rw [j.map_lie]; exact h2)
    rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at h1
    exact (LieSubalgebra.mem_ofLe _ _).2 ⟨a, h1, ha⟩

/-- A subalgebra and its image under an injective homomorphism. -/
noncomputable def imageEquiv : H ≃ₗ[k] H.map j :=
  Submodule.equivMapOfInjective j.toLinearMap hj H.toSubmodule

/-- The weight lattice on the image of the Cartan subalgebra. -/
noncomputable def imageWeights : Submodule ℤ (Dual k (H.map j)) :=
  (weightLattice H).comap ((imageEquiv hj H).toLinearMap.dualMap.restrictScalars ℤ)

variable [CharZero k] [IsTriangularizable k H g]

/-- The weight lattice on the image is spanned by a basis. -/
theorem exists_basis_imageWeights : ∃ s : Set (Dual k (H.map j)), LinearIndepOn k id s ∧
    Submodule.span k s = ⊤ ∧ Submodule.span ℤ s = imageWeights hj H := by
  obtain ⟨s, hs, hk, hz⟩ := exists_basis_weightLattice H
  let e : Dual k H ≃ₗ[k] Dual k (H.map j) := (imageEquiv hj H).symm.dualMap
  refine ⟨e '' s, hs.id_imageₛ (f := e.toLinearMap) e.injective.injOn, ?_, ?_⟩
  · rw [← LinearEquiv.coe_toLinearMap, Submodule.span_image, hk, Submodule.map_top,
      LinearEquiv.range]
  · refine (Submodule.span_image (e.toLinearMap.restrictScalars ℤ)).trans ?_
    rw [hz]
    ext l
    refine ⟨?_, fun hl => ⟨(imageEquiv hj H).dualMap l, hl, ?_⟩⟩
    · rintro ⟨l, hl, rfl⟩
      have h1 : (imageEquiv hj H).dualMap (e l) = l := by
        ext x
        simp [e]
      exact Submodule.mem_comap.2 (h1.symm ▸ hl)
    · ext x
      simp [e]

/-- The forms of the weight lattice are integral on the Cartan element of every `sl₂`-triple of
eigenvectors in the image. -/
theorem exists_int_of_mem_imageWeights {h e f : L} (hh : h ∈ H.map j) (t : IsSl2Triple h e f)
    (he : e ∈ j.range) (hf : f ∈ j.range) (he' : ∀ x ∈ H.map j, ∃ c : k, ⁅x, e⁆ = c • e)
    (hf' : ∀ x ∈ H.map j, ∃ c : k, ⁅x, f⁆ = c • f) :
    ∀ μ ∈ imageWeights hj H, ∃ n : ℤ, μ ⟨h, hh⟩ = n := by
  obtain ⟨h, hH, rfl⟩ := id hh
  obtain ⟨e, rfl⟩ := he
  obtain ⟨f, rfl⟩ := hf
  intro μ hμ
  have t' : IsSl2Triple h e f :=
    { h_ne_zero := fun h0 => t.h_ne_zero (by rw [h0]; exact map_zero j)
      lie_e_f := hj (by simpa using t.lie_e_f)
      lie_h_e_nsmul := hj (by simpa using t.lie_h_e_nsmul)
      lie_h_f_nsmul := hj (by simpa using t.lie_h_f_nsmul) }
  have hc {y : g} (hy : ∀ x ∈ H.map j, ∃ c : k, ⁅x, j y⁆ = c • j y) (x : H) :
      ∃ c : k, ⁅(x : g), y⁆ = c • y := by
    obtain ⟨c, hc⟩ := hy (j x) ⟨x, x.2, rfl⟩
    exact ⟨c, hj (by rw [j.map_lie, hc, map_smul])⟩
  exact exists_int_of_isSl2Triple (h := ⟨h, hH⟩) t' (hc he') (hc hf') hμ

/-- The image of `g` under a linear map to `L` equivariant for `H` is spanned by eigenvectors whose
weights lie in the weight lattice. -/
theorem range_le_iSup_eigenspace (φ : g →ₗ[k] L) (hφ : ∀ h ∈ H, ∀ x, ⁅j h, φ x⁆ = φ ⁅h, x⁆) :
    LinearMap.range φ ≤
      ⨆ μ ∈ imageWeights hj H, ⨅ x : H.map j, (ad k L x).eigenspace (μ x) := by
  rw [LinearMap.range_eq_map, ← iSup_eigenspace_weightLattice H, Submodule.map_iSup]
  refine iSup_le fun μ => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hμ => ?_
  refine le_iSup₂_of_le ((imageEquiv hj H).symm.dualMap μ) ?_ ?_
  · change (imageEquiv hj H).dualMap ((imageEquiv hj H).symm.dualMap μ) ∈ weightLattice H
    convert hμ
    ext x
    simp
  · rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_iInf]
    rintro ⟨_, h, hh, rfl⟩
    have h1 := (Submodule.mem_iInf _).1 hx ⟨h, hh⟩
    have h2 : (imageEquiv hj H).symm ⟨j h, h, hh, rfl⟩ = ⟨h, hh⟩ :=
      (imageEquiv hj H).symm_apply_eq.2 rfl
    rw [End.mem_eigenspace_iff] at h1 ⊢
    refine (hφ h hh x).trans ((congrArg φ h1).trans ?_)
    rw [map_smul]
    exact congrArg (· • φ x) (congrArg μ h2.symm)

end ComplementaryLemmas.LoopDatum
