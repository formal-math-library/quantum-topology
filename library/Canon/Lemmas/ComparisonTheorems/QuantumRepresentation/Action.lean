/-
The mapping class group acts on the vector spaces of the theory by mapping cylinders, up to scalars.
-/
import Canon.Lemmas.FurtherNotions.MappingCylinder.CylinderGluing
import Canon.Lemmas.StatementNotions.WRT.RibbonRepresentation
import Canon.WRT.QuantumRepresentation.MappingCylinder

/-!
# Mapping classes act by mapping cylinders, up to scalars

The operator of a mapping cylinder on the vector space `V_p(S)` is determined by the vectors of
3-manifolds with framed links.  Where the values of `θ_p` are unique, the mapping cylinder of every
orientation-preserving diffeomorphism has an operator, which is an automorphism and depends on the
isotopy class alone.  The operators of two mapping cylinders compose to that of the composite up to
a power of `κ`, so the mapping class group acts on `V_p(S)` up to scalars.

## Main results

* `ComparisonTheorems.QuantumRepresentation.exists_monoidHom_isBordismOperator`: the action exists.
* `ComparisonTheorems.QuantumRepresentation.monoidHom_eq_of_isBordismOperator`: it is unique.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ClosedOrientedManifold Set Skein WRT FurtherNotions

noncomputable section

namespace ComparisonTheorems.QuantumRepresentation

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface}

/-- Two linear maps on `V_p(S)` which agree on the vectors of 3-manifolds with framed links are
equal. -/
theorem stateSpace_hom_ext {W : Type*} [AddCommGroup W] [Module ℂ W]
    {U U' : StateSpace p A S →ₗ[ℂ] W}
    (h : ∀ {E : ExtendedSurface} [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
      (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
      U (StateSpace.mk p A M L) = U' (StateSpace.mk p A M L)) : U = U' :=
  Submodule.linearMap_qext _
    (Finsupp.lhom_ext' fun ⟨⟨_, _⟩, M, L⟩ => LinearMap.ext_ring (h M L))

/-- The operator of a mapping cylinder on `V_p(S)` is unique. -/
theorem isBordismOperator_mappingCylinder_unique
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {hf : S.surface.orientation.Preserves S.surface.orientation f}
    {U U' : StateSpace p A S →ₗ[ℂ] StateSpace p A S}
    (h : IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f hf) U)
    (h' : IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f hf) U') :
    U = U' := by
  refine stateSpace_hom_ext fun M L => ?_
  obtain ⟨X, K, j₁, j₂, hg, hK⟩ := MappingCylinder.exists_isGluing_mappingCylinder M L f hf
  exact (h M X L K j₁ j₂ hg hK).trans (h' M X L K j₁ j₂ hg hK).symm

/-- A member of the group of diffeomorphisms of the surface, as an oriented diffeomorphism. -/
def orientedDiffeo (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    OrientedDiffeo S.surface S.surface :=
  ⟨⟨(f : S.surface.carrier ≃ₜ S.surface.carrier).toEquiv, Surface.contMDiff_of_mem_diffeoGroup f.2,
    Surface.contMDiff_symm_of_mem_diffeoGroup f.2⟩, f.2.1.1.2.2⟩

/-- **There is one action by mapping cylinders at most.**  Two homomorphisms which send every
diffeomorphism to the class of an operator of its mapping cylinder are equal. -/
theorem monoidHom_eq_of_isBordismOperator
    {ρ ρ' : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) ⧸
        Subgroup.center (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S)}
    (h : ∀ (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
      (f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
      (hf' : S.surface.orientation.Preserves S.surface.orientation f'),
      (∀ x, f' x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) →
        ∃ T : StateSpace p A S ≃ₗ[ℂ] StateSpace p A S, ρ (QuotientGroup.mk f) = QuotientGroup.mk T ∧
          IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f' hf')
            T.toLinearMap)
    (h' : ∀ (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
      (f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
      (hf' : S.surface.orientation.Preserves S.surface.orientation f'),
      (∀ x, f' x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) →
        ∃ T : StateSpace p A S ≃ₗ[ℂ] StateSpace p A S,
          ρ' (QuotientGroup.mk f) = QuotientGroup.mk T ∧
          IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f' hf')
            T.toLinearMap) : ρ = ρ' := by
  refine MonoidHom.ext fun φ => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨T, hT, hU⟩ := h f (orientedDiffeo f).1 (orientedDiffeo f).2 fun _ => rfl
  obtain ⟨T', hT', hU'⟩ := h' f (orientedDiffeo f).1 (orientedDiffeo f).2 fun _ => rfl
  rw [LinearEquiv.toLinearMap_injective (isBordismOperator_mappingCylinder_unique hU hU')] at hT
  exact hT.trans hT'.symm

/-- A change of the weight of a mapping cylinder by `n` multiplies its operator by `κ ^ n`. -/
theorem quantumRepresentation_apply_eq_smul (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0)
    {ρ : S.extendedMappingClassGroup →* (PointStateSpace p A (BandedPoints.empty S) ≃ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S))}
    (h : PointStateSpace.IsQuantumRepresentation p A S ρ)
    (f : OrientedDiffeo S.surface S.surface) (n : ℤ)
    (x : PointStateSpace p A (BandedPoints.empty S)) :
    ρ (IsotopyClass.mk f, n) x = kappa p A ^ n • ρ (IsotopyClass.mk f, 0) x := by
  refine LinearMap.congr_fun (f := (ρ (IsotopyClass.mk f, n)).toLinearMap)
    (g := kappa p A ^ n • (ρ (IsotopyClass.mk f, 0)).toLinearMap)
    (PointStateSpace.hom_ext fun F => ?_) x
  have hP := HasUniqueValues.isCarried_empty f.1
  rw [LinearMap.smul_apply, StatementNotions.apply_mk_of_isCarried hP (h f n),
    StatementNotions.apply_mk_of_isCarried hP (h f 0), ← hu.mk_weight_add hκ]
  congr 1
  simp only [PointFilling.mapped, PointFilling.relabelOut]
  congr 3
  ring

/-- Automorphisms which differ by a scalar have one class modulo the centre. -/
theorem mk_eq_mk_of_forall_smul {V : Type*} [AddCommGroup V] [Module ℂ V] {T T' : V ≃ₗ[ℂ] V}
    (c : ℂ) (h : ∀ x, T' x = c • T x) :
    (QuotientGroup.mk T : (V ≃ₗ[ℂ] V) ⧸ Subgroup.center (V ≃ₗ[ℂ] V)) = QuotientGroup.mk T' := by
  refine QuotientGroup.eq.2 (Subgroup.mem_center_iff.2 fun U => LinearEquiv.ext fun x => ?_)
  show U (T.symm (T' x)) = T.symm (T' (U x))
  simp [h]

/-- **The mapping class group acts on `V_p(S)` by mapping cylinders, up to scalars.**  This holds
for every closed oriented surface, connected or not, where the values of `θ_p` are unique. -/
theorem exists_monoidHom_isBordismOperator (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0)
    (S : ExtendedSurface) :
    ∃ ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
        (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) ⧸
          Subgroup.center (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S),
      ∀ (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
        (f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
        (hf' : S.surface.orientation.Preserves S.surface.orientation f'),
        (∀ x, f' x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) →
          ∃ T : StateSpace p A S ≃ₗ[ℂ] StateSpace p A S,
            ρ (QuotientGroup.mk f) = QuotientGroup.mk T ∧
            IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f' hf')
              T.toLinearMap := by
  obtain ⟨ρ, hρ⟩ := hu.exists_isQuantumRepresentation S
  obtain ⟨Ψ, hΨ⟩ := PointStateSpace.exists_linearEquiv_stateSpace S p A
  let T : S.extendedMappingClassGroup → (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) := fun φ =>
    (Ψ.trans (ρ φ)).trans Ψ.symm
  have hT : ∀ φ ψ, T (φ * ψ) = T φ * T ψ := fun φ ψ => LinearEquiv.ext fun x => by
    simp [T]
  have hTn : ∀ f n, (QuotientGroup.mk (T (IsotopyClass.mk f, 0)) :
      (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) ⧸
        Subgroup.center (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S)) =
      QuotientGroup.mk (T (IsotopyClass.mk f, n)) := fun f n =>
    mk_eq_mk_of_forall_smul (kappa p A ^ n) fun x => by
      simp [T, quantumRepresentation_apply_eq_smul hu hκ hρ f n]
  let R : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier) →*
      (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) ⧸
        Subgroup.center (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) :=
    MonoidHom.mk' (fun f => QuotientGroup.mk (T (IsotopyClass.mk (orientedDiffeo f), 0)))
      fun f g => (hTn (orientedDiffeo (f * g)) _).trans (congrArg QuotientGroup.mk
        (hT (IsotopyClass.mk (orientedDiffeo f), 0) (IsotopyClass.mk (orientedDiffeo g), 0)))
  have hR : ∀ f ∈ Surface.smoothIsotopicToOne S.surface.orientation (∅ : Set S.surface.carrier),
      R f = 1 := by
    rintro f ⟨F, hF, hs, h0, h1⟩
    have h : (orientedDiffeo f).Isotopic (orientedDiffeo (S := S) 1) :=
      ⟨fun t => orientedDiffeo ⟨F t, hF t⟩, hs, OrientedDiffeo.ext fun x => congrArg (· x) h0,
        OrientedDiffeo.ext fun x => congrArg (· x) h1⟩
    exact (congrArg (fun c : IsotopyClass S.surface S.surface => (QuotientGroup.mk (T (c, 0)) :
      (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) ⧸ Subgroup.center _)) (Quot.sound h)).trans
        R.map_one
  refine ⟨QuotientGroup.lift _ R hR, fun f f' hf' hff' =>
    ⟨T (IsotopyClass.mk ⟨f', hf'⟩, 0), ?_, ?_⟩⟩
  · exact congrArg (fun d => (QuotientGroup.mk (T (IsotopyClass.mk d, 0)) :
      (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) ⧸ Subgroup.center _))
      (OrientedDiffeo.ext fun x => (hff' x).symm)
  · intro E hE M X L K j₁ (j₂ : (BordismB.cylinder S.surface).carrier → _) hg hK
    have h := (hρ ⟨f', hf'⟩ 0).2
      ⟨⟨E, hE⟩, M, L, (PointStateSpace.isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩⟩ X K
      ((PointStateSpace.isTangle_empty_outCollar_iff X K).2 ⟨K, rfl⟩) j₁ j₂ hg
      (by rw [BandedPoints.slidStrands_empty, image_empty, union_empty, hK])
    rw [← hΨ, ← hΨ] at h
    exact Ψ.symm_apply_eq.2 h

end ComparisonTheorems.QuantumRepresentation
