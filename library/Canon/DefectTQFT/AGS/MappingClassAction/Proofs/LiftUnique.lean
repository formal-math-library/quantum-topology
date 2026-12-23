import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ClosedModel

/-!
# A lift determines the mapping class

In positive genus two orientation-preserving diffeomorphisms with a common lift differ by one
acting on the fundamental group as an inner automorphism, so by the theorem of Dehn, Nielsen and
Baer they have the same mapping class.

## Main results

* `DefectTQFT.AGS.mk_eq_of_isLift`
-/

open Set Function Topology FactorizationHomology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath Concat)

noncomputable section

namespace DefectTQFT.AGS

/-- Homeomorphisms that induce the same map up to a change of base point differ by one acting as
an inner automorphism. -/
theorem exists_path_equivOfPath_eq_self {S : Type*} [TopologicalSpace S] (f f' : S ≃ₜ S) {x : S}
    (γ : Path (f x) x) (γ' : Path (f' x) x)
    (h : ∀ a : Concat S x,
      Concat.basepointChange γ (Concat.map (f : C(S, S)) rfl a) =
        Concat.basepointChange γ' (Concat.map (f' : C(S, S)) rfl a)) :
    ∃ q : Path ((f'⁻¹ * f) x) x, ∀ a : FundamentalGroup S x,
      fundamentalGroupMulEquivOfPath q
        (FundamentalGroup.map ((f'⁻¹ * f : S ≃ₜ S) : C(S, S)) x a) = a := by
  refine ⟨((γ.trans γ'.symm).map f'.symm.continuous).cast rfl (f'.symm_apply_apply x).symm,
    fun a => ?_⟩
  induction a using Path.Homotopic.Quotient.ind with | mk l => ?_
  have h1 := h (Concat.mk l)
  rw [map_concat_mk, map_concat_mk] at h1
  have h2 : (γ.symm.trans ((l.map f.continuous).trans γ)).Homotopic
      (γ'.symm.trans ((l.map f'.continuous).trans γ')) :=
    Path.Homotopic.Quotient.eq.1 (MulOpposite.op_injective h1)
  have h3 : ((γ.trans γ'.symm).symm.trans ((l.map f.continuous).trans
      (γ.trans γ'.symm))).Homotopic (l.map f'.continuous) := by
    refine Path.Homotopic.Quotient.eq.1 ?_
    have e := Path.Homotopic.Quotient.eq.2 h2
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm, Path.symm_symm] at e ⊢
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc _ (Path.Homotopic.Quotient.mk γ)
        (Path.Homotopic.Quotient.mk γ').symm,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk γ).symm, e]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  revert h3
  generalize γ.trans γ'.symm = s
  intro h3
  have h4 := (h3.map ⟨f'.symm, f'.symm.continuous⟩).pathCast (f'.symm_apply_apply x).symm
    (f'.symm_apply_apply x).symm
  refine Path.Homotopic.Quotient.eq.2 ?_
  convert h4 using 1
  · refine Path.ext (funext fun t => ?_)
    simp only [Path.cast_coe, Path.trans_apply, Path.symm_apply, Path.map_coe, Function.comp_apply]
    split_ifs <;> rfl
  · exact Path.ext (funext fun t => (f'.symm_apply_apply _).symm)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g : ℕ}

/-- **A lift determines the mapping class.** -/
theorem mk_eq_of_isLift (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) {f f' : Surface.diffeoGroup o (∅ : Set S)}
    {ρ : MulAut (FreeGroup (Fin (2 * g)))} (h : IsLiftAlong g e.toMap (f : S ≃ₜ S) ρ)
    (h' : IsLiftAlong g e.toMap (f' : S ≃ₜ S) ρ) :
    (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f' := by
  obtain ⟨-, γ, hγ⟩ := h
  obtain ⟨-, γ', hγ'⟩ := h'
  obtain ⟨q, hq⟩ := exists_path_equivOfPath_eq_self (f : S ≃ₜ S) f' γ γ' fun a => by
    obtain ⟨z, rfl⟩ := surjective_map_graphClassHom hg hS e a
    exact (hγ z).symm.trans (hγ' z)
  have hiso := hS.isotopicThrough_one_of_conj hg ((f' : S ≃ₜ S)⁻¹ * f) q 1
    fun a => by rw [hq, map_one]; rfl
  refine (inv_mul_eq_one.1 ?_).symm
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  apply ((⟨o, hS⟩ : Surface.ClosedOriented S g).bijective_toHomeoMod hg).injective
  rw [map_one]
  exact Surface.HomeoMod.mk_eq_mk_iff (g := 1) |>.2
    (Surface.isotopicThrough_homeoGroup_of_top hiso)

end DefectTQFT.AGS
