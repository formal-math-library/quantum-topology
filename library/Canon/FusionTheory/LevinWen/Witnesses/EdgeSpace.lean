/-
The Hilbert space of the Levin–Wen model of a theory without fusion multiplicities as the space
of the labellings of the edges, and the model of the group of order two under this isomorphism.
-/
import Canon.FusionTheory.LevinWen.Witnesses.Bridge
import Canon.Lemmas.Quantum.GroundSpace

/-!
# The space of the labellings of the edges

For a fusion theory without fusion multiplicities the vertices of the Levin–Wen model are blank,
and the configurations are the labellings of the edges, read along an orientation
(`edgeConfigEquiv`). So the Hilbert space of the model is the tensor product of the spaces `ℂ^M`
of the edges (`edgeEquiv`).

For the theory `zmodTwo` this isomorphism carries the vertex projectors, the operators `B_p^s`,
the plaquette operators and the Hamiltonian of the Levin–Wen model of `ℤ/2`-graded vector spaces
of `Canon.LevinWen.ZModTwo`, which is written with qubits on the edges, to those of the model of
`Canon.FusionTheory.LevinWen`, on every trivalent map with a branching. The proofs go through
the full-register form of the model.
-/

namespace FusionTheory

namespace EdgeSpace

open CombinatorialMapB hiding star

universe u

section Labellings

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M)
  (Γ : CombinatorialMapB D V E F) (dir : E → D) (hdir : ∀ e, Γ.edge (dir e) = e)
  (hT : ∀ a b c, Subsingleton (T.V a b c))

/-- In a theory without fusion multiplicities the configurations are the labellings of the
edges: a labelling corresponds to the configuration with its labels along the orientation. -/
def edgeConfigEquiv : (E → M) ≃ ((x : E ⊕ V) → T.SiteBasis Γ x) where
  toFun := T.edgeConfig Γ dir hdir
  invFun c e := T.dartLabel Γ c (dir e)
  left_inv l := funext fun e => FullRegister.dartLabel_edgeConfig_dir T Γ dir hdir l e
  right_inv c := FullRegister.edgeConfig_dartLabel T Γ dir hdir hT c

/-- In a theory without fusion multiplicities the Hilbert space of the model is the space of the
source, the tensor product of the spaces `ℂ^M` of the edges, with the labellings of the edges as
an orthonormal basis: the isometric isomorphism that takes the basis vector of a labelling to
the basis vector of its configuration. -/
noncomputable def edgeEquiv :
    EuclideanSpace ℂ (E → M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (edgeConfigEquiv T Γ dir hdir hT)

/-- The isomorphism `edgeEquiv` takes the basis vector of a labelling to the basis vector of its
configuration. -/
theorem edgeEquiv_single (l : E → M) :
    edgeEquiv T Γ dir hdir hT (EuclideanSpace.single l 1) =
      EuclideanSpace.single (T.edgeConfig Γ dir hdir l) (1 : ℂ) :=
  LinearIsometryEquiv.piLpCongrLeft_single _ _ _

/-- The component of the image of a vector at the configuration of a labelling is its component
at the labelling. -/
theorem edgeEquiv_apply (ψ : EuclideanSpace ℂ (E → M)) (l : E → M) :
    (edgeEquiv T Γ dir hdir hT ψ).ofLp (T.edgeConfig Γ dir hdir l) = ψ.ofLp l := by
  change ψ.ofLp ((edgeConfigEquiv T Γ dir hdir hT).symm
    (edgeConfigEquiv T Γ dir hdir hT l)) = ψ.ofLp l
  rw [Equiv.symm_apply_apply]

/-- An operator of the model, of a theory without fusion multiplicities, corresponds to an
operator on the space of the labellings of the edges as soon as their matrix entries agree. -/
theorem apply_edgeEquiv_of_entries
    (A : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x))
    (L : EuclideanSpace ℂ (E → M) →L[ℂ] EuclideanSpace ℂ (E → M))
    (h : ∀ l' l, (A (EuclideanSpace.single (T.edgeConfig Γ dir hdir l) 1)).ofLp
      (T.edgeConfig Γ dir hdir l') = (L (EuclideanSpace.single l 1)).ofLp l')
    (ψ : EuclideanSpace ℂ (E → M)) :
    A (edgeEquiv T Γ dir hdir hT ψ) = edgeEquiv T Γ dir hdir hT (L ψ) := by
  have key : A.toLinearMap ∘ₗ (edgeEquiv T Γ dir hdir hT).toLinearEquiv.toLinearMap =
      (edgeEquiv T Γ dir hdir hT).toLinearEquiv.toLinearMap ∘ₗ L.toLinearMap := by
    apply (EuclideanSpace.basisFun (E → M) ℂ).toBasis.ext
    intro l
    ext c'
    obtain ⟨l', rfl⟩ := (edgeConfigEquiv T Γ dir hdir hT).surjective c'
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      ContinuousLinearMap.coe_coe]
    rw [edgeEquiv_single]
    exact (h l' l).trans (edgeEquiv_apply T Γ dir hdir hT _ l').symm
  exact LinearMap.congr_fun key ψ

end Labellings

section GroundSpace

/-- Hamiltonians on `ℂ^ι₁` and `ℂ^ι₂` that correspond under an isometric isomorphism have
corresponding ground spaces. -/
theorem groundSpace_eq_map {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (U : EuclideanSpace ℂ ι₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι₂)
    (H₁ : EuclideanSpace ℂ ι₁ →L[ℂ] EuclideanSpace ℂ ι₁)
    (H₂ : EuclideanSpace ℂ ι₂ →L[ℂ] EuclideanSpace ℂ ι₂) (h : ∀ ψ, H₂ (U ψ) = U (H₁ ψ)) :
    Quantum.groundSpace H₂ = (Quantum.groundSpace H₁).map U.toLinearEquiv.toLinearMap := by
  have hmem : ∀ (μ : ℂ) (ψ : EuclideanSpace ℂ ι₁),
      U ψ ∈ Module.End.eigenspace (H₂ : EuclideanSpace ℂ ι₂ →ₗ[ℂ] EuclideanSpace ℂ ι₂) μ ↔
      ψ ∈ Module.End.eigenspace (H₁ : EuclideanSpace ℂ ι₁ →ₗ[ℂ] EuclideanSpace ℂ ι₁) μ := by
    intro μ ψ
    rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
    change H₂ (U ψ) = μ • U ψ ↔ H₁ ψ = μ • ψ
    rw [h, ← map_smul, U.injective.eq_iff]
  have hev : ∀ μ : ℂ,
      Module.End.HasEigenvalue (H₂ : EuclideanSpace ℂ ι₂ →ₗ[ℂ] EuclideanSpace ℂ ι₂) μ ↔
      Module.End.HasEigenvalue (H₁ : EuclideanSpace ℂ ι₁ →ₗ[ℂ] EuclideanSpace ℂ ι₁) μ := by
    intro μ
    rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff,
      Submodule.ne_bot_iff]
    constructor
    · rintro ⟨x, hx, hx0⟩
      obtain ⟨ψ, rfl⟩ := U.surjective x
      exact ⟨ψ, (hmem μ ψ).1 hx, fun h0 => hx0 (by rw [h0, map_zero])⟩
    · rintro ⟨ψ, hψ, hψ0⟩
      exact ⟨U ψ, (hmem μ ψ).2 hψ, fun h0 => hψ0 (U.injective (h0.trans (map_zero U).symm))⟩
  have hE : Quantum.groundEnergy H₂ = Quantum.groundEnergy H₁ := by
    unfold Quantum.groundEnergy
    simp only [hev]
  have hsa : IsSelfAdjoint H₂ ↔ IsSelfAdjoint H₁ :=
    Quantum.isSelfAdjoint_iff_of_intertwine U H₁ H₂ fun ψ => (h ψ).symm
  by_cases h1 : IsSelfAdjoint H₁
  · ext x
    obtain ⟨ψ, rfl⟩ := U.surjective x
    rw [Quantum.groundSpace_eq_eigenspace (hsa.mpr h1), Quantum.groundSpace_eq_eigenspace h1, hE,
      hmem, Submodule.mem_map]
    constructor
    · intro hψ
      exact ⟨ψ, hψ, rfl⟩
    · rintro ⟨ψ', hψ', h'⟩
      rwa [← U.injective h']
  · rw [Quantum.groundSpace_of_not_isSelfAdjoint h1,
      Quantum.groundSpace_of_not_isSelfAdjoint (mt hsa.mp h1), Submodule.map_bot]

end GroundSpace

section ZModTwo

variable {D : Type} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {dir : E → D}

/-- The theory `zmodTwo` has no fusion multiplicities. -/
theorem subsingleton_V_zmodTwo (a b c : ZMod 2) : Subsingleton (zmodTwo.V a b c) :=
  inferInstanceAs (Subsingleton (PLift (a + b = c)))

/-- On a trivalent map with a branching, the vertex projection of the Levin–Wen model of the
fusion theory `zmodTwo` is, under the isomorphism `edgeEquiv` of the Hilbert spaces, the vertex
projector of the Levin–Wen model of `ℤ/2`-graded vector spaces of `Canon.LevinWen.ZModTwo`. -/
theorem vertexProj_zmodTwo_edgeEquiv (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (v : V)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    zmodTwo.vertexProj Γ ⟨dir, hdir⟩ v (edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo ψ) =
      edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo
          (LevinWen.ZModTwo.vertexProj Γ v ψ) := by
  obtain ⟨ρ, hρ⟩ := FullRegister.exists_roots Γ dir hΓ hdir
  exact apply_edgeEquiv_of_entries zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo _ _
    (FullRegister.apply_edgeConfig_zmodTwo Γ dir hΓ hdir hρ
      (FullRegister.isCompression_fullVertexProj zmodTwo Γ dir _ hΓ hdir hρ
        FullRegister.card_zmodTwoChoice v)
      (FullRegister.fullVertexProj_zmodTwo_edgeEmbedding Γ dir hΓ hdir v)) ψ

/-- On a trivalent map with a branching, the operators `B_p^s` of the Levin–Wen model of the
fusion theory `zmodTwo` are, under the isomorphism `edgeEquiv` of the Hilbert spaces, the
operators `B_p^s` of the Levin–Wen model of `ℤ/2`-graded vector spaces of
`Canon.LevinWen.ZModTwo`, which are given by the source's formula with the F-symbols of
`ℤ/2`. -/
theorem loopOp_zmodTwo_edgeEquiv [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (p : F) (s : ZMod 2) (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    zmodTwo.loopOp Γ dir p s (edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo ψ) =
      edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo (LevinWen.ZModTwo.loopOp Γ p s ψ) := by
  obtain ⟨ρ, hρ⟩ := FullRegister.exists_roots Γ dir hΓ hdir
  exact apply_edgeEquiv_of_entries zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo _ _
    (FullRegister.apply_edgeConfig_zmodTwo Γ dir hΓ hdir hρ
      (FullRegister.isCompression_fullLoopOp zmodTwo Γ dir _ hΓ hdir hρ
        FullRegister.card_zmodTwoChoice p s)
      (FullRegister.fullLoopOp_zmodTwo_edgeEmbedding Γ dir hΓ hdir p s)) ψ

/-- On a trivalent map with a branching, the plaquette operator of the Levin–Wen model of the
fusion theory `zmodTwo` is, under the isomorphism `edgeEquiv` of the Hilbert spaces, the
plaquette operator of the Levin–Wen model of `ℤ/2`-graded vector spaces of
`Canon.LevinWen.ZModTwo`. -/
theorem plaquetteOp_zmodTwo_edgeEquiv [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (p : F) (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p (edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo ψ) =
      edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo
          (LevinWen.ZModTwo.plaquetteOp Γ p ψ) := by
  obtain ⟨ρ, hρ⟩ := FullRegister.exists_roots Γ dir hΓ hdir
  exact apply_edgeEquiv_of_entries zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo _ _
    (FullRegister.apply_edgeConfig_zmodTwo Γ dir hΓ hdir hρ
      (FullRegister.isCompression_fullPlaquetteOp zmodTwo Γ dir _ hΓ hdir hρ
        FullRegister.card_zmodTwoChoice p)
      (FullRegister.fullPlaquetteOp_zmodTwo_edgeEmbedding Γ dir hΓ hdir p)) ψ

/-- On a trivalent map with a branching, the Levin–Wen Hamiltonian of the fusion theory
`zmodTwo` is, under the isomorphism `edgeEquiv` of the Hilbert spaces, the Hamiltonian of the
Levin–Wen model of `ℤ/2`-graded vector spaces of `Canon.LevinWen.ZModTwo`. -/
theorem levinWenHamiltonian_zmodTwo_edgeEquiv [Fintype F] [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    zmodTwo.levinWenHamiltonian Γ ⟨dir, hdir⟩
        (edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo ψ) =
      edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo (LevinWen.ZModTwo.hamiltonian Γ ψ) := by
  obtain ⟨ρ, hρ⟩ := FullRegister.exists_roots Γ dir hΓ hdir
  exact apply_edgeEquiv_of_entries zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo _ _
    (FullRegister.apply_edgeConfig_zmodTwo Γ dir hΓ hdir hρ
      (FullRegister.isCompression_fullHamiltonian zmodTwo Γ dir _ hΓ hdir hρ
        FullRegister.card_zmodTwoChoice)
      (FullRegister.fullHamiltonian_zmodTwo_edgeEmbedding Γ dir hΓ hdir)) ψ

/-- For the theory `zmodTwo` on a trivalent map with a branching the plaquette operators are
idempotent. -/
theorem plaquetteOp_zmodTwo_mul_self [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (p : F) :
    zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p * zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p =
        zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p := by
  ext1 ψ'
  obtain ⟨ψ, rfl⟩ := (edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo).surjective ψ'
  rw [_root_.mul_apply_eq_comp]
  simp only [plaquetteOp_zmodTwo_edgeEquiv hΓ hdir]
  congr 1
  apply FullRegister.edgeEmbedding_injective (V := V) Γ dir
  rw [← FullRegister.fullPlaquetteOp_zmodTwo_edgeEmbedding Γ dir hΓ hdir,
    ← FullRegister.fullPlaquetteOp_zmodTwo_edgeEmbedding Γ dir hΓ hdir]
  exact congrArg (fun A => A (FullRegister.edgeEmbedding Γ dir ψ))
    (FullRegister.fullPlaquetteOp_zmodTwo_mul_self Γ dir hΓ hdir p)

/-- For the theory `zmodTwo` on a trivalent map with a branching the plaquette operators of any
two faces commute. -/
theorem plaquetteOp_zmodTwo_comm [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (p q : F) :
    zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p * zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ q =
      zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ q * zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p := by
  ext1 ψ'
  obtain ⟨ψ, rfl⟩ := (edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo).surjective ψ'
  rw [_root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
  simp only [plaquetteOp_zmodTwo_edgeEquiv hΓ hdir]
  congr 1
  apply FullRegister.edgeEmbedding_injective (V := V) Γ dir
  rw [← FullRegister.fullPlaquetteOp_zmodTwo_edgeEmbedding Γ dir hΓ hdir,
    ← FullRegister.fullPlaquetteOp_zmodTwo_edgeEmbedding Γ dir hΓ hdir,
    ← FullRegister.fullPlaquetteOp_zmodTwo_edgeEmbedding Γ dir hΓ hdir,
    ← FullRegister.fullPlaquetteOp_zmodTwo_edgeEmbedding Γ dir hΓ hdir]
  exact congrArg (fun A => A (FullRegister.edgeEmbedding Γ dir ψ))
    (FullRegister.fullPlaquetteOp_zmodTwo_comm Γ dir hΓ hdir p q)

/-- For the theory `zmodTwo` on a trivalent map with a branching the plaquette operators are
self-adjoint: with `plaquetteOp_zmodTwo_mul_self` they are orthogonal projections. -/
theorem star_plaquetteOp_zmodTwo [DecidableEq F] (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (p : F) : star (zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p) = zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p := by
  obtain ⟨ρ, hρ⟩ := FullRegister.exists_isRootChoice hΓ hdir
  exact (FullRegister.isCompression_plaquetteOp zmodTwo hρ p).star_eq
    (FullRegister.star_fullPlaquetteOp_zmodTwo Γ dir hΓ hdir p)

/-- The ground space of the Levin–Wen Hamiltonian of the fusion theory `zmodTwo` on a trivalent
map with a branching is the image, under the isomorphism `edgeEquiv` of the Hilbert spaces, of
the ground space of the Levin–Wen model of `ℤ/2`-graded vector spaces of
`Canon.LevinWen.ZModTwo`. -/
theorem groundSpace_levinWenHamiltonian_zmodTwo [Fintype F] [DecidableEq F]
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) :
    Quantum.groundSpace (zmodTwo.levinWenHamiltonian Γ ⟨dir, hdir⟩) =
      (Quantum.groundSpace (LevinWen.ZModTwo.hamiltonian Γ)).map
        (edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo).toLinearEquiv.toLinearMap :=
  groundSpace_eq_map _ _ _ (levinWenHamiltonian_zmodTwo_edgeEquiv hΓ hdir)

/-- The ground space of the Levin–Wen Hamiltonian of the fusion theory `zmodTwo` on a trivalent
map with a branching is the space of the vectors fixed by all the vertex projections and all
the plaquette operators. -/
theorem coe_groundSpace_levinWenHamiltonian_zmodTwo [Fintype F] [DecidableEq F]
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) :
    (Quantum.groundSpace (zmodTwo.levinWenHamiltonian Γ ⟨dir, hdir⟩) :
        Set (EuclideanSpace ℂ ((y : E ⊕ V) → zmodTwo.SiteBasis Γ y))) =
      {ψ | (∀ v, zmodTwo.vertexProj Γ ⟨dir, hdir⟩ v ψ = ψ) ∧
          ∀ p, zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p ψ = ψ} := by
  rw [groundSpace_levinWenHamiltonian_zmodTwo hΓ hdir, Submodule.map_coe,
    LevinWen.coe_groundSpace_hamiltonian]
  ext ψ'
  obtain ⟨ψ, rfl⟩ := (edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo).surjective ψ'
  have hinj := (edgeEquiv zmodTwo Γ dir hdir.1 subsingleton_V_zmodTwo).injective
  simp only [Set.mem_image, Set.mem_ofPred_eq, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, hinj.eq_iff, exists_eq_right,
    vertexProj_zmodTwo_edgeEquiv hΓ hdir, plaquetteOp_zmodTwo_edgeEquiv hΓ hdir]

/-- The ground space of the Levin–Wen Hamiltonian of the fusion theory `zmodTwo` on a trivalent
cell decomposition, with a branching, of a closed oriented surface of genus `g` has dimension
`4 ^ g`: the degeneracy of the toric code. -/
theorem finrank_groundSpace_levinWenHamiltonian_zmodTwo [Fintype F] [DecidableEq F]
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (g : ℕ) (hg : Γ.HasGenus g) :
    Module.finrank ℂ (Quantum.groundSpace (zmodTwo.levinWenHamiltonian Γ ⟨dir, hdir⟩)) = 4 ^ g := by
  rw [groundSpace_levinWenHamiltonian_zmodTwo hΓ hdir,
    ← LevinWen.finrank_groundSpace_hamiltonian Γ g hg]
  exact LinearEquiv.finrank_map_eq _ _

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The labels of the theory `zmodTwo` are their own duals, so the configuration of a labelling
of the edges does not depend on the orientation along which it is read. -/
theorem edgeConfig_zmodTwo_eq (hdir : ∀ e, Γ.edge (dir e) = e) (dir' : E → D)
    (hdir' : ∀ e, Γ.edge (dir' e) = e) (l : E → ZMod 2) :
    zmodTwo.edgeConfig (V := V) Γ dir hdir l = zmodTwo.edgeConfig Γ dir' hdir' l := by
  funext x
  rcases x with e | v
  · apply Subtype.ext
    funext d
    change (if d.1 = dir e then l e else l e) = if d.1 = dir' e then l e else l e
    rw [ite_self, ite_self]
  · rfl

/-- The isomorphism `edgeEquiv` of the theory `zmodTwo` does not depend on the orientation. -/
theorem edgeEquiv_zmodTwo_eq (hdir : ∀ e, Γ.edge (dir e) = e) (dir' : E → D)
    (hdir' : ∀ e, Γ.edge (dir' e) = e) :
    edgeEquiv (V := V) zmodTwo Γ dir hdir subsingleton_V_zmodTwo =
      edgeEquiv zmodTwo Γ dir' hdir' subsingleton_V_zmodTwo := by
  have h : edgeConfigEquiv (V := V) zmodTwo Γ dir hdir subsingleton_V_zmodTwo =
      edgeConfigEquiv zmodTwo Γ dir' hdir' subsingleton_V_zmodTwo :=
    Equiv.ext fun l => edgeConfig_zmodTwo_eq hdir dir' hdir' l
  unfold edgeEquiv
  rw [h]

/-- The choice of the branching is harmless for the theory `zmodTwo`: on a trivalent map the
vertex projections of any two branchings are equal. -/
theorem vertexProj_zmodTwo_eq (hΓ : Γ.IsTrivalent) (b b' : {dir : E → D // Γ.IsBranching dir})
    (v : V) : zmodTwo.vertexProj Γ b v = zmodTwo.vertexProj Γ b' v := by
  ext1 ψ'
  obtain ⟨ψ, rfl⟩ := (edgeEquiv zmodTwo Γ b.1 b.2.1 subsingleton_V_zmodTwo).surjective ψ'
  rw [vertexProj_zmodTwo_edgeEquiv hΓ b.2, edgeEquiv_zmodTwo_eq b.2.1 b'.1 b'.2.1,
    vertexProj_zmodTwo_edgeEquiv hΓ b'.2]

/-- The choice of the branching is harmless for the theory `zmodTwo`: on a trivalent map the
operators `B_p^s` of any two branchings are equal. -/
theorem loopOp_zmodTwo_eq [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (b b' : {dir : E → D // Γ.IsBranching dir}) (p : F) (s : ZMod 2) :
    zmodTwo.loopOp Γ b.1 p s = zmodTwo.loopOp Γ b'.1 p s := by
  ext1 ψ'
  obtain ⟨ψ, rfl⟩ := (edgeEquiv zmodTwo Γ b.1 b.2.1 subsingleton_V_zmodTwo).surjective ψ'
  rw [loopOp_zmodTwo_edgeEquiv hΓ b.2, edgeEquiv_zmodTwo_eq b.2.1 b'.1 b'.2.1,
    loopOp_zmodTwo_edgeEquiv hΓ b'.2]

/-- The choice of the branching is harmless for the theory `zmodTwo`: on a trivalent map the
plaquette operators of any two branchings are equal. -/
theorem plaquetteOp_zmodTwo_eq [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (b b' : {dir : E → D // Γ.IsBranching dir}) (p : F) :
    zmodTwo.plaquetteOp Γ b p = zmodTwo.plaquetteOp Γ b' p := by
  ext1 ψ'
  obtain ⟨ψ, rfl⟩ := (edgeEquiv zmodTwo Γ b.1 b.2.1 subsingleton_V_zmodTwo).surjective ψ'
  rw [plaquetteOp_zmodTwo_edgeEquiv hΓ b.2, edgeEquiv_zmodTwo_eq b.2.1 b'.1 b'.2.1,
    plaquetteOp_zmodTwo_edgeEquiv hΓ b'.2]

/-- The choice of the branching is harmless for the theory `zmodTwo`: on a trivalent map the
Hamiltonians of any two branchings are equal. -/
theorem levinWenHamiltonian_zmodTwo_eq [Fintype F] [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (b b' : {dir : E → D // Γ.IsBranching dir}) :
    zmodTwo.levinWenHamiltonian Γ b = zmodTwo.levinWenHamiltonian Γ b' := by
  ext1 ψ'
  obtain ⟨ψ, rfl⟩ := (edgeEquiv zmodTwo Γ b.1 b.2.1 subsingleton_V_zmodTwo).surjective ψ'
  rw [levinWenHamiltonian_zmodTwo_edgeEquiv hΓ b.2, edgeEquiv_zmodTwo_eq b.2.1 b'.1 b'.2.1,
    levinWenHamiltonian_zmodTwo_edgeEquiv hΓ b'.2]

end ZModTwo

end EdgeSpace

end FusionTheory
