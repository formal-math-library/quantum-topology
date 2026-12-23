/-
The Bloch group value of tetrahedra with given points at their vertices.
-/
import Canon.Lemmas.ExtendedBloch.CuspVectors
import Canon.Lemmas.ExtendedBloch.DecoratedCycle

/-!
# Values of tetrahedra with points at their vertices

Tetrahedra in a completed space whose sides are paired up to the action, with an equivariant map
of the completed space to the Riemann sphere that sends each ideal point to the point of its
vector and the vertices of each tetrahedron to four different points, have as signed sum of
symbols of their shapes a value of one linear map of the projected relative chain, and this sum
lies in the Bloch group.

## Main results

* `DecoratedSimplex.sum_nu_eq_zero`: paired decorated tetrahedra have a sum in the Bloch group.
* `CuspChains.BallSystem.exists_bloch_value`.
-/

noncomputable section

open Finsupp SingularSubdivision Set DecoratedSimplex Matrix
open scoped MatrixGroups

namespace DecoratedSimplex

/-- **The signed sum of the symbols of paired decorated tetrahedra is killed by `ν`.** -/
theorem sum_nu_eq_zero {ι : Type*} [Fintype ι] (D : ι → Simplex 4) (ε : ι → ℤ)
    (pair : ι × Fin 4 → ι × Fin 4) (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (hglue : ∀ f, ∃ A : SL(2, ℂ), A • (D f.1).face f.2 = (D (pair f).1).face (pair f).2) :
    PreBloch.nu (∑ j, ε j • symbolOrZero (D j).shape) = 0 := by
  have key : ∀ j, PreBloch.nu (symbolOrZero (D j).shape) = (-2 : ℤ) •
      ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • triangleWedge expWedge ((D j).face i) := fun j => by
    rw [← wedge_w0_w1 expWedge expWedge_self, ← Simplex.flatFst_flatP, ← Simplex.flatSnd_flatQ,
      nu_symbolOrZero (D j).shape_ne_zero (D j).shape_ne_one]
  simp only [map_sum, map_zsmul, key, smul_comm _ (-2 : ℤ), ← Finset.smul_sum]
  refine smul_eq_zero_of_right _ ?_
  simp only [Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type' (f := fun j (i : Fin 4) =>
    (ε j * (-1) ^ (i : ℕ)) • triangleWedge expWedge ((D j).face i))]
  refine Finset.sum_involution (fun f _ => pair f) (fun f _ => ?_) (fun f _ hne he => hne ?_)
    (fun _ _ => Finset.mem_univ _) fun f _ => hpair f
  · obtain ⟨A, hA⟩ := hglue f
    rw [hsign f, ← hA, triangleWedge_smul, neg_smul, add_neg_cancel]
  · have := hsign f
    rw [he] at this
    rw [show ε f.1 * (-1) ^ (f.2 : ℕ) = 0 by omega, zero_smul]

end DecoratedSimplex

namespace CuspChains.BallSystem

variable {G H P M : Type*} [Group G] [TopologicalSpace H] [MulAction G H] [MulAction G P]
  [ContinuousConstSMul G H] [TopologicalSpace M] (S : BallSystem G H P) (π : C(H, M))

/-- **The Bloch group value of tetrahedra with points at their vertices** depends only on the
relative class. -/
theorem exists_bloch_value (hfree : ∀ (g : G) (x : H), g • x = x → g = 1)
    (hπ : IsCoveringMap π) (hsurj : Function.Surjective π)
    (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) (ρ : ProjectiveLift G)
    (v : P → SignedVec) (hv : ∀ (g : G) p, v (g • p) = ρ.toFun g • v p) :
    ∃ W : SChain M 3 →ₗ[ℤ] PreBloch.Group,
      (∀ e : SChain M 3, (∀ τ ∈ e.support, range τ ⊆ S.ends π) → W e = 0) ∧
      (∀ b : SChain M 4, W (sbdry M 3 b) = 0) ∧
      ∀ (ι : Type) [Fintype ι] (σ : ι → C(Splx 3, S.Hat)) (ε : ι → ℤ)
        (pair : ι × Fin 4 → ι × Fin 4) (ψ : S.Hat → OnePoint ℂ),
        (∀ j (t : Splx 3), (∃ a b, a ≠ b ∧ t a ≠ 0 ∧ t b ≠ 0) → σ j t ∈ range S.incl) →
        Function.Involutive pair →
        (∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ))) →
        (∀ f, ∃ g : G, g • (σ f.1).comp (SingularSubdivision.face 2 f.2) =
            (σ (pair f).1).comp (SingularSubdivision.face 2 (pair f).2)) →
        (∀ (g : G) x, ψ (g • x) = SpecialLinearGroup.toGL (ρ.toFun g) • ψ x) →
        (∀ p, ψ (S.ideal p) = (v p).point) →
        ∀ hd : ∀ j, Function.Injective fun a => ψ (σ j (stdSimplex.vertex a)),
          (∑ j, ε j • PreBloch.Group.symbol (PreBloch.shape _ (hd j))) =
              W (S.project π 3 (S.toRelative 3 (∑ j, single (σ j) (ε j)))) ∧
            (∑ j, ε j • PreBloch.Group.symbol (PreBloch.shape _ (hd j))) ∈ PreBloch.blochGroup ∧
            mapDomain (Quotient.mk'' : C(Splx 2, S.Hat) →
              MulAction.orbitRel.Quotient G C(Splx 2, S.Hat))
                (sbdry S.Hat 2 (∑ j, single (σ j) (ε j))) = 0 := by
  obtain ⟨W, hWe, hWb, hW⟩ := S.exists_cycle_value π hfree hπ hsurj hfib ρ v hv
    (fun z _ _ => symbolOrZero z) symbolOrZero_fiveTerm
  refine ⟨W, hWe, hWb, fun ι _ σ ε pair ψ hint hpair hsign hglue hψ hψv hd => ?_⟩
  let _ : MulAction G SignedVec := ρ.compAction neg_one_smul_signedVec
  obtain ⟨u, hu, hux⟩ := EquivariantChain.exists_equivariant_section (G := G)
    (fun (x : S.Hat) (y : SignedVec) => y.point = ψ x ∧ ∀ p, x = S.ideal p → y = v p)
    (fun g x y hy => ⟨by
      show (ρ.toFun g • y).point = _
      rw [SignedVec.point_smul, hy.1, hψ], fun p hp => by
      rw [hy.2 (g⁻¹ • p) ((eq_inv_smul_iff.2 hp).trans rfl)]
      exact (hv g (g⁻¹ • p)).symm.trans (congrArg v (smul_inv_smul g p))⟩)
    (fun x => by
      rcases x with y | p
      · exact ⟨.mk (PreBloch.coord (ψ (S.incl y))) (coord_ne_zero _),
          ⟨(SignedVec.point_mk _ _).trans (pointOf_coord _),
            fun q hq => (Sum.inl_ne_inr hq).elim⟩,
          fun g hg => by rw [hfree g y (Sum.inl_injective hg), one_smul]⟩
      · exact ⟨v p, ⟨(hψv p).symm, fun q hq => congrArg v (Sum.inr_injective hq)⟩,
          fun g hg => (hv g p).symm.trans (congrArg v (Sum.inr_injective hg))⟩)
  have hne : ∀ j a b, a ≠ b →
      areaSq (u (σ j (stdSimplex.vertex a))) (u (σ j (stdSimplex.vertex b))) ≠ 0 :=
    fun j a b hab => SignedVec.areaSq_ne_zero (by
      rw [(hux _).1, (hux _).1]
      exact (hd j).ne hab)
  let D : ι → DecoratedSimplex.Simplex 4 := fun j => DecoratedSimplex.Simplex.ofVertices (fun a => u (σ j (stdSimplex.vertex a))) (hne j)
  have hpt : ∀ j a, pointOf ((D j).vertex a).rep = ψ (σ j (stdSimplex.vertex a)) :=
    fun j a => (hux _).1
  have hsym : ∀ j, symbolOrZero (D j).shape =
      PreBloch.Group.symbol (PreBloch.shape _ (hd j)) := fun j => by
    rw [(D j).shape_eq_crossRatio, hpt, hpt, hpt, hpt]
    exact symbolOrZero_shape _ (hd j)
  have hface : ∀ (f : ι × Fin 4) (g : G), g • (σ f.1).comp (SingularSubdivision.face 2 f.2) =
      (σ (pair f).1).comp (SingularSubdivision.face 2 (pair f).2) →
      ρ.toFun g • (D f.1).face f.2 = (D (pair f).1).face (pair f).2 := fun f g hg => by
    have hv' : ∀ k : Fin 3, ρ.toFun g • (D f.1).vertex (f.2.succAbove k) =
        (D (pair f).1).vertex ((pair f).2.succAbove k) := fun k => by
      have h := DFunLike.congr_fun hg (stdSimplex.vertex k)
      simp only [ContinuousMap.smul_apply, ContinuousMap.comp_apply, SingularSubdivision.face,
        ContinuousMap.coe_mk, stdSimplex.map_vertex] at h
      exact ((hu g _).symm.trans (congrArg u h) :)
    refine DecoratedSimplex.Simplex.ext (funext hv') fun k k' hk => ?_
    have e : areaSq ((D (pair f).1).vertex ((pair f).2.succAbove k))
        ((D (pair f).1).vertex ((pair f).2.succAbove k')) =
        areaSq ((D f.1).vertex (f.2.succAbove k)) ((D f.1).vertex (f.2.succAbove k')) := by
      rw [← hv', ← hv', areaSq_smul]
    simp only [D, DecoratedSimplex.Simplex.ofVertices] at e
    simp only [DecoratedSimplex.Simplex.smul_len, DecoratedSimplex.Simplex.face_len, D, DecoratedSimplex.Simplex.ofVertices,
      if_neg (fun h => hk (Fin.succAbove_right_injective h)), e]
  obtain ⟨hval, hcyc⟩ := hW ι σ D ε pair
    (fun j => ⟨hint j, fun a p hp => (hux _).2 p hp⟩) hpair hsign
    (fun f => (hglue f).imp fun g hg => ⟨hg, hface f g hg⟩)
  simp only [hsym] at hval
  refine ⟨hval, ?_, hcyc⟩
  have := sum_nu_eq_zero D ε pair hpair hsign fun f =>
    (hglue f).elim fun g hg => ⟨ρ.toFun g, hface f g hg⟩
  simpa only [hsym, PreBloch.blochGroup, AddMonoidHom.mem_ker] using this

end CuspChains.BallSystem

end
