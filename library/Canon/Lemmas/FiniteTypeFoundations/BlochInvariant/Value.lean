/-
The class of admissible data as a value on the fundamental chain.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.SignCoherence
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.VertexMap
import Canon.Lemmas.ExtendedBloch.VertexValues
import Canon.Lemmas.Hyperbolic.GluingCusps

/-!
# The class of admissible data as a value

The lifted tetrahedra of admissible data are cells of the space completed by the parabolic fixed
points, glued by the group along paired triangles. The class of the data is the value of one linear
map on the signed chain of the lifts, and it lies in the Bloch group.

## Main definitions and results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.chain`
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_value`
-/

noncomputable section

open Set Matrix Topology CuspChains Finsupp SingularSubdivision DecoratedSimplex
open scoped MatrixGroups OnePoint

namespace Hyperbolic

namespace CompleteStructure.IsCuspCoordinates

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- A simplex of the enlarged space as a simplex of the completed space. -/
def hatSimplex (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (L : C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ)) :
    letI := cuspAction hΓ
    C(Splx 3, (h.ballSystem hΓ).Hat) :=
  letI := cuspAction hΓ
  ⟨fun x => (h.hatHomeomorph hΓ).symm (L x),
    (h.hatHomeomorph hΓ).symm.continuous.comp L.continuous⟩

/-- A lift of a closed tetrahedron of an idealization as a simplex of the completed space. -/
def hatLift (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) {K : OrderedGluing}
    {φ : K.Space → CuspCompactification S.Γ} (hφ : Continuous φ) (D : IdealizationData S.Γ K φ)
    (t : Fin K.numTet) :
    letI := cuspAction hΓ
    C(Splx 3, (h.ballSystem hΓ).Hat) :=
  h.hatSimplex hΓ (h.closedLift hΓ hφ D t)

/-- The signed chain of the lifts. -/
def chain (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (D : AdmissibleData S.Γ) :
    letI := cuspAction hΓ
    SChain (h.ballSystem hΓ).Hat 3 :=
  letI := cuspAction hΓ
  ∑ t, Finsupp.single (h.hatLift hΓ D.homeo.continuous D.idealization t) (D.sign t)

/-- **Equivariant vectors over the parabolic fixed points.** -/
theorem exists_vectors (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    ∃ v : S.Cusp → SignedVec, (∀ (γ : S.Γ) p, v (γ • p) = (lift hΓ).toFun γ • v p) ∧
      ∀ p, (v p).point = p.1 := by
  let _ := cuspAction hΓ
  obtain ⟨v, hv, hvp⟩ := (lift hΓ).exists_cusp_vectors (h.coord hΓ) (fun γ p => by
    show moebiusAtInfinity ((lift hΓ).toFun γ * h.coord hΓ p) ∞ =
      moebiusAtInfinity (h.coord hΓ (γ • p)) ∞
    rw [moebiusAtInfinity_mul, h.coord_infty, h.coord_infty]
    rfl) fun γ p hp => by
    obtain ⟨hA, hAp⟩ := (h.exists_coord hΓ p).choose_spec
    rw [coord]
    set A := (h.exists_coord hΓ p).choose.1
    set i := (h.exists_coord hΓ p).choose.2
    obtain ⟨-, hmem⟩ := h.eq_of_centre_eq (i := i) (j := i) (A := A⁻¹ * (lift hΓ).toFun γ * A) (by
      rw [map_mul, map_mul, map_inv]
      exact S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.inv_mem hA) (moebius_lift_mem hΓ γ)) hA) (by
      rw [mul_assoc, moebiusAtInfinity_mul, hAp, moebiusAtInfinity_mul,
        show moebiusAtInfinity ((lift hΓ).toFun γ) p.1 = p.1 from congrArg Subtype.val hp, ← hAp,
        moebiusAtInfinity_mul A (g i), moebiusAtInfinity_inv_apply])
    obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hmem
    refine ⟨w, fun q => ?_⟩
    have e : (A⁻¹ * (lift hΓ).toFun γ * A) • g i • q = g i • UpperHalfSpace.shift w q := hw q
    show (lift hΓ).toFun γ • (A * g i) • q = (A * g i) • UpperHalfSpace.shift w q
    rw [mul_smul, mul_smul] at e
    rw [mul_smul, mul_smul, ← e, smul_inv_smul]
  exact ⟨v, hv, fun p => (hvp p).trans (h.coord_infty hΓ p)⟩

/-- Paired triangles of the lifts of an idealization differ by an element of the group, which also
carries the points at infinity of their corners to each other. -/
theorem exists_smul_face_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {K : OrderedGluing} {φ : K.Space → CuspCompactification S.Γ} (hφ : Continuous φ)
    (D : IdealizationData S.Γ K φ) (f : Fin K.numTet × Fin 4) :
    letI := cuspAction hΓ
    ∃ γ : S.Γ, γ • (h.hatLift hΓ hφ D f.1).comp (SingularSubdivision.face 2 f.2) =
        (h.hatLift hΓ hφ D (K.partner f).1).comp (SingularSubdivision.face 2 (K.partner f).2) ∧
      ∀ n, moebiusAtInfinity ((lift hΓ).toFun γ) (D.point f.1 (f.2.succAbove n)) =
        D.point (K.partner f).1 ((K.partner f).2.succAbove n) := by
  let _ := cuspAction hΓ
  obtain ⟨A, hA, hAeq, hAp⟩ := D.exists_translate_eq (h.closedLift_eq hΓ hφ D) f
  have hm := SiteCells.moebiusAtInfinity_eq_of_moebius_eq (moebius_lift hΓ ⟨moebius A, hA⟩)
  refine ⟨⟨moebius A, hA⟩, ContinuousMap.ext fun u => ?_, fun n => (hm _).trans (hAp n)⟩
  refine Eq.trans ?_ (congrArg (h.hatHomeomorph hΓ).symm (hAeq u))
  show (⟨moebius A, hA⟩ : S.Γ) •
      (h.hatHomeomorph hΓ).symm (h.closedLift hΓ hφ D f.1 (stdSimplex.map f.2.succAbove u)) =
    (h.hatHomeomorph hΓ).symm (CuspidalHalfSpace.translate A hA
      (h.closedLift hΓ hφ D f.1 (stdSimplex.map f.2.succAbove u)))
  rcases h.closedLift hΓ hφ D f.1 (stdSimplex.map f.2.succAbove u) with x | p
  · rfl
  · exact congrArg Sum.inr (Subtype.ext (hm p.1))

/-- **The class is a value on the chain of the lifts.** One linear map, killing the chains in the
ends and the boundaries, gives the class of every admissible datum, and this class lies in the Bloch
group. -/
theorem exists_value (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    ∃ W : SChain X 3 →ₗ[ℤ] PreBloch.Group,
      (∀ e : SChain X 3, (∀ τ ∈ e.support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
        W e = 0) ∧
      (∀ c : SChain X 4, W (sbdry X 3 c) = 0) ∧
      ∀ D : AdmissibleData S.Γ,
        D.idealization.blochClass = W ((h.ballSystem hΓ).project (projMap S) 3
            ((h.ballSystem hΓ).toRelative 3 (h.chain hΓ D))) ∧
          D.idealization.blochClass ∈ PreBloch.blochGroup ∧
          mapDomain (Quotient.mk'' : C(Splx 2, (h.ballSystem hΓ).Hat) →
              MulAction.orbitRel.Quotient S.Γ C(Splx 2, (h.ballSystem hΓ).Hat))
            (sbdry (h.ballSystem hΓ).Hat 2 (h.chain hΓ D)) = 0 := by
  let _ := cuspAction hΓ
  obtain ⟨v, hv, hvp⟩ := h.exists_vectors hΓ
  obtain ⟨W, hWe, hWb, hW⟩ := (h.ballSystem hΓ).exists_bloch_value (projMap S)
    (fun γ x hx => Subtype.ext (S.free γ.1 γ.2 x hx)) S.proj_isCoveringMap S.proj_surj
    (fun x y => S.proj_eq_iff_exists_apply_eq.trans
      ⟨fun ⟨γ, hγ, e⟩ => ⟨⟨γ⁻¹, S.Γ.inv_mem hγ⟩, e ▸ γ.symm_apply_apply y⟩,
        fun ⟨γ, e⟩ => ⟨γ.1⁻¹, S.Γ.inv_mem γ.2, e ▸ γ.1.symm_apply_apply x⟩⟩)
    (lift hΓ) v hv
  refine ⟨W, hWe, hWb, fun D => ?_⟩
  have hφ := D.homeo.continuous
  obtain ⟨ψ, hψ, hψp⟩ := D.idealization.exists_vertexMap hΓ (h.closedLift_eq hΓ hφ D.idealization)
    (h.point_eq_of_closedLift_eq hΓ hφ D.idealization)
  let Ψ : (h.ballSystem hΓ).Hat → OnePoint ℂ := fun x =>
    CuspidalHalfSpace.idealPoint (ψ (D.homeo.symm (CuspCompactification.mk (h.hatHomeomorph hΓ x))))
      (h.hatHomeomorph hΓ x)
  have hsh (t) : (fun a => Ψ (h.hatLift hΓ hφ D.idealization t (stdSimplex.vertex a))) =
      D.idealization.point t := funext fun a => by
    refine Eq.trans ?_ (hψp t a)
    show CuspidalHalfSpace.idealPoint (ψ (D.homeo.symm (CuspCompactification.mk
      (h.hatHomeomorph hΓ ((h.hatHomeomorph hΓ).symm _))))) (h.hatHomeomorph hΓ
        ((h.hatHomeomorph hΓ).symm _)) = _
    rw [Homeomorph.apply_symm_apply, h.mk_closedLift, Homeomorph.symm_apply_apply]
  have hd : ∀ t, Function.Injective fun a =>
      Ψ (h.hatLift hΓ hφ D.idealization t (stdSimplex.vertex a)) :=
    fun t => hsh t ▸ D.idealization.distinct t
  have hshape : ∀ (v v' : Fin 4 → OnePoint ℂ) (hv : Function.Injective v)
      (hv' : Function.Injective v'), v = v' → PreBloch.shape v hv = PreBloch.shape v' hv' := by
    rintro v v' hv hv' rfl
    rfl
  have e : D.idealization.blochClass =
      ∑ t, D.sign t • PreBloch.Group.symbol (PreBloch.shape _ (hd t)) := by
    refine Eq.trans (b := ∑ t, D.sign t • PreBloch.Group.symbol (D.idealization.shape t)) rfl ?_
    exact Finset.sum_congr rfl fun t _ => congrArg (fun z => D.sign t • PreBloch.Group.symbol z)
      (hshape _ _ _ _ (hsh t).symm)
  rw [e]
  exact hW (Fin D.gluing.numTet) (h.hatLift hΓ hφ D.idealization) D.sign D.gluing.partner Ψ
    (fun t u ⟨c, d, hcd, hc, hd⟩ => ⟨_, congrArg (h.hatHomeomorph hΓ).symm
      (h.closedLift_eq hΓ hφ D.idealization t u (stdSimplex.ne_vertex_of_ne_zero hcd hc hd)).symm⟩)
    D.gluing.partner_partner D.sign_partner
    (fun f => (h.exists_smul_face_eq hΓ hφ D.idealization f).imp fun _ => And.left)
    (fun γ x => by
      rcases x with x | p
      · show ψ (D.homeo.symm (CuspCompactification.mk (CuspidalHalfSpace.ofPoint (γ • x))))
          (γ • x) = _
        have e : CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) x) =
            CuspCompactification.mk (CuspidalHalfSpace.ofPoint (γ • x)) :=
          Quot.sound (show ∃ δ ∈ S.Γ, δ x = γ • x from ⟨γ.1, γ.2, rfl⟩)
        rw [← e, ← moebius_lift_apply hΓ, hψ _ (moebius_lift_mem hΓ γ)]
        rfl
      · rfl)
    (fun p => (hvp p).symm)
    hd

end CompleteStructure.IsCuspCoordinates

end Hyperbolic

end
