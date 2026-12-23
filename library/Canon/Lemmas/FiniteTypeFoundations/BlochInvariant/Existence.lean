/-
Admissible data exist on an oriented hyperbolic manifold with coordinates of its cusps.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Compactification
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.VertexMap
import Canon.Lemmas.ExtendedBloch.AdmissibleVertexMap
import Canon.Lemmas.Hyperbolic.CuspidalLifts
import Canon.Lemmas.Hyperbolic.GluingCusps
import Mathlib.Analysis.Convex.Topology

/-!
# Existence of admissible data

The orbits of the tetrahedra of the sites of a structure triangulate its cusp compactification:
the sites are the null vectors of the cusp horoballs, or the orbit of a point if there are no
cusps. An equivariant map that gives different values to the vertices of each of the finitely many
chosen tetrahedra completes the admissible data.

## Main results

* `Hyperbolic.CompleteStructure.exists_admissibleData_lift_eq_realise`
* `Hyperbolic.CompleteStructure.exists_isModelOf`
* `Hyperbolic.CompleteStructure.exists_admissibleData`
-/

noncomputable section

open Set
open SingularSubdivision (Splx)
open scoped MatrixGroups OnePoint

namespace Hyperbolic.CompleteStructure

open SiteCells SiteCells.Sites

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- **A system of sites over the half-space gives admissible data**, whose lifted tetrahedra are
realisations of tetrahedra of the sites. -/
theorem exists_admissibleData_lift_eq_realise (hΓ : S.IsOriented)
    [T2Space (CuspCompactification S.Γ)] {ι : Type*} [MulAction S.Γ ι] {T : Sites ι}
    {ρ : T.Action S.Γ} (hM : ρ.IsModelOf) :
    ∃ (C : T.Centres) (D : AdmissibleData S.Γ), ∀ t, ∃ U : T.Tetrahedron, ∀ x,
      (∀ i, x ≠ stdSimplex.vertex i) → CuspidalHalfSpace.ofPoint (D.idealization.lift t x) =
        hM.toCuspidal (ρ.realise C U x) := by
  classical
  obtain ⟨C, hC⟩ := ρ.nonempty_equivariant_centres
  set K := ρ.gluing C hC (hM.det_rep_pos hΓ)
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  have : CompactSpace K.Space := inferInstanceAs (CompactSpace (Quot K.GlueStep))
  let homeo : K.Space ≃ₜ CuspCompactification S.Γ :=
    (hM.continuous_gluedMap hC hΓ).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ (hM.gluedMap_bijective hC hΓ))
  let P := CuspChains.ProjectiveLift.ofHom S.Γ.subtype fun γ => hΓ γ.2
  have hP : ∀ γ : S.Γ, moebius (P.toFun γ) = γ.1 :=
    CuspChains.ProjectiveLift.moebius_ofHom _ _
  let rep := ρ.gluingRep C hC (hM.det_rep_pos hΓ)
  let V : Fin K.numTet → Fin 4 → ρ.ballSystem.Hat := fun t i =>
    ρ.realise C (rep t) (stdSimplex.vertex i)
  obtain ⟨ψ, hψ, hψc, hψF⟩ := ρ.ballSystem.exists_admissible_map P
    (fun g x => Action.Point.eq_one_of_smul_eq g x)
    (fun γ h => Subtype.ext ((hP γ).symm.trans ((moebius_eq_one_iff _).2 h)))
    (fun a => (hM.idealCusp a).1) (fun γ a => hM.idealCusp_smul (hP γ) a)
    (Subtype.val_injective.comp hM.idealCusp_injective)
    (F := (fun x : Fin K.numTet × Fin 4 × Fin 4 => (V x.1 x.2.1, V x.1 x.2.2)) ''
      {x | x.2.1 ≠ x.2.2}) ((Set.toFinite _).image _) (by
      rintro _ ⟨⟨t, i, j⟩, hij, rfl⟩ he
      have h := (Action.weight_eq_of_realise_eq he i).1
      simp [stdSimplex.vertex, show j ≠ i from Ne.symm hij] at h)
  let vm : UpperHalfSpace → OnePoint ℂ := fun p =>
    ψ (ρ.ballSystem.incl ⟨ofPoint p, ofPoint_mem_future p, quad_ofPoint p⟩)
  have hvm : ∀ A : SL(2, ℂ), moebius A ∈ S.Γ → ∀ p,
      vm (moebius A p) = moebiusAtInfinity A (vm p) := fun A hA p => by
    rw [← moebiusAtInfinity_eq_of_moebius_eq (hP ⟨moebius A, hA⟩)]
    refine Eq.trans (congrArg ψ ?_) (hψ ⟨moebius A, hA⟩ _)
    exact congrArg Sum.inl (Action.Point.vec_injective (hM.rep_ofPoint ⟨moebius A, hA⟩ p).symm)
  have hideal : ∀ z, CuspidalHalfSpace.idealPoint vm (hM.toCuspidal z) = ψ z := by
    rintro (x | a)
    · exact congrArg ψ (congrArg Sum.inl (Action.Point.vec_injective
        (Action.IsModelOf.ofPoint_rayPoint_vec x)))
    · exact (hψc a).symm
  have hlift : ∀ t x, CuspCompactification.mk (hM.liftSimplex hC hΓ t x) =
      homeo (K.toSpace t x) := fun t x => rfl
  have hp (t : Fin K.numTet) (x : stdSimplex ℝ (Fin 4)) (hx : ∀ i, x ≠ stdSimplex.vertex i) :
      hM.liftSimplex hC hΓ t x ∈ range CuspidalHalfSpace.ofPoint := by
    obtain ⟨c, d, hcd, hc, hd⟩ := stdSimplex.exists_ne_zero_pair hx
    exact S.mem_range_ofPoint_lift hΓ homeo _ hlift hcd hc hd
  refine ⟨C, ⟨K, homeo, .ofVertexMap hΓ (hM.liftSimplex hC hΓ) hlift hp (fun _ => vm)
    (fun A hA _ => hvm A hA) fun t i j hij => ?_⟩,
    fun t => ⟨rep t, fun x hx => CuspidalHalfSpace.ofPoint_toPoint (hp t x hx)⟩⟩
  by_contra hne
  exact hψF _ ⟨(t, i, j), hne, rfl⟩ ((hideal _).symm.trans (hij.trans (hideal _)))

/-- **A system of sites over the half-space exists.** -/
theorem exists_isModelOf (hΓ : S.IsOriented) {k : ℕ} {m l : Fin k → S.Γ}
    {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) :
    ∃ (ι : Type) (_ : MulAction S.Γ ι) (T : Sites ι) (ρ : T.Action S.Γ), ρ.IsModelOf := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨K, hK, hcov⟩ := h.exists_cover
    have hcov' : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K := fun p => (hcov p).imp fun γ hγ =>
      ⟨hγ.1, hγ.2.resolve_right fun hi => (mem_iUnion.1 hi).choose.elim0⟩
    set p₀ := UpperHalfSpace.mk 0 1 one_pos
    refine ⟨_, _, _, pointSiteAction (hΓ := hΓ) p₀ hK hcov',
      ⟨fun γ p => S.linearAction_ofPoint hΓ γ p,
        fun v => absurd v.2 (quad_site_pointSites_ne_zero p₀ hK hcov' v.1), fun p => ?_⟩⟩
    refine iff_of_false (fun hp => ?_)
      fun ⟨v, _⟩ => absurd v.2 (quad_site_pointSites_ne_zero p₀ hK hcov' v.1)
    exact not_isParabolicFixedPoint_of_cocompact hK hcov' p hp
  · refine ⟨_, _, _, cuspSiteAction (hΓ := hΓ) hk h,
      ⟨fun γ p => S.linearAction_ofPoint hΓ γ p, fun v => ?_, fun p => ⟨fun hp => ?_, ?_⟩⟩⟩
    · obtain ⟨γ, i, hv⟩ := v.1.exists_of_eq
      refine ⟨(MonoidHom.mem_range.1 (hΓ γ.2)).choose * g i, ?_⟩
      rw [← hv]
      show congruence _ (congruence (g i) _) = _
      rw [horoballVector, map_mul, Module.End.mul_apply]
    · obtain ⟨v, hv⟩ := exists_cuspPoint_eq (hΓ := hΓ) h hp
      exact ⟨⟨v, quad_site_cuspSites h hk v⟩, hv⟩
    · rintro ⟨v, rfl⟩
      exact isParabolicFixedPoint_cuspPoint h v.1

/-- **Admissible data exist.** -/
theorem exists_admissibleData (hΓ : S.IsOriented) {k : ℕ} {m l : Fin k → S.Γ}
    {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) :
    Nonempty (AdmissibleData S.Γ) := by
  have := h.t2Space_cuspCompactification hΓ
  obtain ⟨ι, _, T, ρ, hM⟩ := exists_isModelOf hΓ h
  exact ⟨(exists_admissibleData_lift_eq_realise hΓ hM).choose_spec.choose⟩

end Hyperbolic.CompleteStructure

end
