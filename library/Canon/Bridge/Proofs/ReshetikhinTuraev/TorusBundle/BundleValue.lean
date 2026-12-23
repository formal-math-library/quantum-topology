import Canon.Bridge.Proofs.Manifold3.TorusBundle.Braid
import Canon.Bridge.Proofs.Manifold3.TorusBundle.Tubes
import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundle.Invariant
import Canon.Lemmas.TorusBundle.Conjugation
import Canon.Lemmas.TorusBundle.HyperbolicPsi
import Canon.Lemmas.TorusBundle.Monodromy
import Canon.Lemmas.TorusBundle.Reflection
import Canon.Lemmas.TorusBundle.Word
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.ClosureOn
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Manifold

/-!
# The invariants of torus bundles with congruence-conjugate monodromies

A torus bundle is presented by a necklace of rings, at a monodromy which is a fixed automorphism
or antiautomorphism of the modular group applied to its own, up to conjugation.  So its invariant
depends on Rademacher's invariant and on the conjugacy classes of the reductions of the monodromy
alone.

## Main results

* `Canon.TorusNecklace.exists_isNecklaceModel_isPresentedBy`: the presentation.
* `Manifold3.exists_isInvariant_torusBundle_eq`: the equality of the invariants.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Set
open scoped Manifold ContDiff MatrixGroups

universe v u

namespace Canon.TorusNecklace

/-- **Necklaces present torus bundles:** the bundle of the inverse of `S W S⁻¹`, `W` the word of
the necklace with the opposite framings, is presented by the necklace. -/
theorem exists_isNecklaceModel_isPresentedBy {m : ℕ} [NeZero m] (a : Fin (2 * m) → ℤ)
    (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsTorusBundle
      (ModularGroup.S * necklaceWord (fun i => -a i) * ModularGroup.S⁻¹)⁻¹ M.orientation) :
    ∃ (L : SpatialFramedLink) (ε δ : ℤ) (e : Fin (2 * m + 1) ≃ Fin L.numComponents),
      L.IsNecklaceModel a ε δ e ∧ ε * ε = 1 ∧ δ * δ = 1 ∧ M.toOther.IsPresentedBy L := by
  have hm : 0 < 2 * m := by have := NeZero.ne m; omega
  set b : ℤ → ℤ := fun k => -a ⟨(k % (2 * m : ℤ)).toNat, by
    have h0 := Int.emod_nonneg k (show (2 * m : ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos k (show (0 : ℤ) < 2 * m by omega)
    omega⟩ with hb
  set e : ℤ → ℤ := fun k => if Even k then -b k else b k with he
  have hbv : ∀ i : Fin (2 * m), b ((i : ℕ) : ℤ) = -a i := fun i => by
    have hi := i.isLt
    simp only [hb]
    congr 2
    rw [Fin.ext_iff]
    show (((i : ℕ) : ℤ) % (2 * m : ℤ)).toNat = i
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have hper : Function.Periodic e (2 * m : ℤ) := fun k => by
    simp only [he, hb, Int.add_emod_right, Int.even_add, even_two_mul, iff_true]
  obtain ⟨η, hη, hpres⟩ := exists_forall_isPresentedBy m hper (n := b) fun k => by
    simp only [he]; split <;> simp
  obtain ⟨r, c, hr, hr', hc, hc', htubes⟩ := exists_isNecklaceTubes m b η hη
  obtain ⟨ε, δ, hε, hδ, F, f, hF, hbij, hrange⟩ := exists_isClosureOn_necklacePiece m
  let f' : Fin (2 * m + 1) ≃ Fin F.numComponents := Equiv.ofBijective f hbij
  obtain ⟨v, hv, hnum⟩ := SpatialFramedLink.exists_framingNumber_eq_apply F.toLink
    fun i => necklaceFraming a (f'.symm i)
  have hnum' : ∀ p, (⟨F.toLink, v, hv⟩ : SpatialFramedLink).framingNumber (f p) =
      necklaceFraming a p := fun p => by
    rw [hnum, show f p = f' p from rfl, Equiv.symm_apply_apply]
  let π : Option (Fin (2 * m)) ≃ Fin F.numComponents := (finSuccEquiv (2 * m)).symm.trans f'
  have hπ : ∀ x, π x = f ((finSuccEquiv (2 * m)).symm x) := fun x => rfl
  obtain ⟨L', τ, π', hiso, htub⟩ := htubes ⟨F.toLink, v, hv⟩ π
    (fun x => by rw [hπ]; exact (hrange _).trans (by simp only [Equiv.apply_symm_apply]))
    (by rw [hπ, hnum', finSuccEquiv_symm_none, necklaceFraming, Fin.cons_zero])
    (fun k => by rw [hπ, hnum', finSuccEquiv_symm_some, necklaceFraming, Fin.cons_succ,
      hbv, neg_neg])
  refine ⟨⟨F.toLink, v, hv⟩, ε, δ, f', ⟨⟨F.framing, F.isFraming, hF⟩, hnum'⟩, hε, hδ, ?_⟩
  obtain ⟨q, hq⟩ := hM
  refine (hpres r c hr hr' hc hc' L' τ π' htub M.toOther q ?_).of_isIsotopicUnoriented hiso.symm
  rw [monodromy_eq_conj_necklaceWord m (b := b) fun k => rfl,
    show (fun i : Fin (2 * m) => b ((i : ℕ) : ℤ)) = fun i => -a i from funext hbv]
  rw [Manifold3.IsTorusBundleMap, inv_inv] at hq
  exact hq

end Canon.TorusNecklace

namespace Manifold3

open ReshetikhinTuraev Matrix.SpecialLinearGroup
open Canon (reflect necklaceWord)

/-- **Congruence-conjugate hyperbolic monodromies with equal `Ψ` give bundles with equal
invariants.** -/
theorem exists_isInvariant_torusBundle_eq {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hmod : TensorCat.IsModular ℂ θ) {D : ℂ}
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ)
    {A B : SL(2, ℤ)} (hA : 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)|)
    (hB : 2 < |Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ)|)
    (hΨ : rademacherPsi A = rademacherPsi B)
    (hAB : ∀ n : ℕ, 2 ≤ n → IsConj (map (Int.castRingHom (ZMod n)) A)
      (map (Int.castRingHom (ZMod n)) B))
    {MA MB : BordismB.ClosedOrientedManifold 3} (hMA : IsTorusBundle A MA.orientation)
    (hMB : IsTorusBundle B MB.orientation) :
    ∃ τ : ℂ, ∀ z : ℂ, (IsInvariant ℂ θ D MA.carrier MA.orientation z ↔ z = τ) ∧
      (IsInvariant ℂ θ D MB.carrier MB.orientation z ↔ z = τ) := by
  obtain ⟨F, hF, heq⟩ := exists_monodromyInvariant hmod hD
  have trace_inv : ∀ X : SL(2, ℤ), Matrix.trace ((X⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.trace (X : Matrix (Fin 2) (Fin 2) ℤ) := fun X => by
    simp [coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]
  -- the number of a bundle
  have key : ∀ X : SL(2, ℤ), 2 < |Matrix.trace (X : Matrix (Fin 2) (Fin 2) ℤ)| →
      ∀ M : BordismB.ClosedOrientedManifold 3, IsTorusBundle X M.orientation →
      ∃ P, ∀ z, IsInvariant ℂ θ D M.carrier M.orientation z ↔
        z = F (P * reflect X⁻¹ * P⁻¹) := by
    intro X hX M hM
    have hY : 2 < |Matrix.trace (reflect X⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)| := by
      rwa [Canon.trace_reflect, trace_inv]
    obtain ⟨m, a, t, ha, haX⟩ := Canon.exists_necklaceWord_eq_conj _
      (_root_.TorusBundle.rademacherPsi_spec hY).1
    refine ⟨ModularGroup.T ^ t, fun z => ?_⟩
    obtain ⟨L, ε, δ, e, hL, hε, hδ, hpres⟩ :=
      Canon.TorusNecklace.exists_isNecklaceModel_isPresentedBy (m := m + 1) a M (by
        have h := hM.conj (ModularGroup.S * reflect (ModularGroup.T ^ t))
        have hrr : ∀ Z : SL(2, ℤ), reflect (reflect Z) = Z := fun Z => by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Canon.coe_reflect]
        rw [← Canon.reflect_necklaceWord, haX]
        simp only [map_mul, map_inv, hrr]
        convert h using 2
        group)
    rw [← haX]
    exact hF M L m a ε δ e hL hε hδ ha (by rw [haX, _root_.TorusBundle.trace_conj_SL]; exact hY)
      hpres z
  obtain ⟨P, hP⟩ := key A hA MA hMA
  obtain ⟨Q, hQ⟩ := key B hB MB hMB
  have hY : ∀ X : SL(2, ℤ), 2 < |Matrix.trace (X : Matrix (Fin 2) (Fin 2) ℤ)| → ∀ P,
      rademacherPsi (P * reflect X⁻¹ * P⁻¹) = rademacherPsi X := fun X hX P => by
    rw [(_root_.TorusBundle.rademacherPsi_spec (A := reflect X⁻¹) (by
      rwa [Canon.trace_reflect, trace_inv])).2.2.2,
      Canon.rademacherPsi_reflect, _root_.TorusBundle.rademacherPsi_inv, neg_neg]
  have hPQ : F (P * reflect A⁻¹ * P⁻¹) = F (Q * reflect B⁻¹ * Q⁻¹) := by
    refine heq _ _ (by rw [hY A hA, hY B hB, hΨ]) fun n hn => ?_
    have hc : ∀ P X : SL(2, ℤ), IsConj (map (Int.castRingHom (ZMod n)) X)
        (map (Int.castRingHom (ZMod n)) (P * X * P⁻¹)) := fun P X =>
      MonoidHom.map_isConj _ (isConj_iff.2 ⟨P, rfl⟩)
    refine ((hc P _).symm.trans ?_).trans (hc Q _)
    obtain ⟨R, hR⟩ := isConj_iff.1 (hAB n hn)
    refine isConj_iff.2 ⟨reflect R, ?_⟩
    simp only [Canon.map_reflect, map_inv, ← hR]
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]
  exact ⟨_, fun z => ⟨hP z, hPQ ▸ hQ z⟩⟩

end Manifold3

end
