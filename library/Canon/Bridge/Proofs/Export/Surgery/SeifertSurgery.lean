/-
Seifert manifolds as surgeries on the standard links of Seifert type.
-/
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Bridge.Proofs.Export.Surgery.SeifertBraid
import Canon.Bridge.Proofs.Export.Surgery.SeifertFillingOfFibration
import Canon.Bridge.Proofs.Export.Surgery.SeifertFillingPresentation
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Manifold3.SeifertFibred.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph

/-!
# Seifert manifolds as surgeries

## Main results

* `Export.exists_closedBraidFrom_of_isSeifertModel`: the model link as a closed braid with its
  strands numbered by the slots.
* `Export.exists_seifertSurgery`: a fibration with orientable base and `b = 0` is a surgery on
  the closure of the braid of its type, with continued fractions as framings.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

universe u

namespace Export

/-- The components of the model link are the strands of the closed braid of its type. -/
theorem exists_closedBraidFrom_of_isSeifertModel {F : Canon.SpatialFramedLink}
    {cs : List (List ℤ)} {g : ℕ}
    {e : Fin (Canon.seifertStrands cs g) ≃ Fin F.numComponents} (h : F.IsSeifertModel cs g e) :
    ∃ (w : List (Fin (1 + cs.flatten.length + 2 * g - 1) × Bool))
      (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (1 + cs.flatten.length + 2 * g)),
      Braid.BraidGroup.mk _ (FreeGroup.mk w) = seifertSurgeryBraid cs g ∧
      Braid.IsClosedBraidFrom w id L₀ ∧
      (Knot.IntFramedLink.ofPeriodOne F e).toSphere.toLink.IsotopicB L₀.toSphere ∧
      (Knot.IntFramedLink.ofPeriodOne F e).toSphere.framing = seifertSurgeryFraming cs g 0 := by
  obtain ⟨⟨φ, hφ, hF⟩, hfr⟩ := h
  obtain ⟨x, hw⟩ := Braid.BraidGroup.mk_surjective _ (seifertSurgeryBraid cs g)
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  rw [← groupEquiv_seifertSurgeryBraid, ← hw, Braid.groupEquiv_mk] at hF
  have hsame : ∀ p q, e p = e q ↔ (Braid.strandPerm w).SameCycle p q := fun p q => by
    rw [hF.apply_eq_iff, ← Braid.track_perm_eq_strandPerm]
    exact Equiv.Perm.sameCycle_inv.symm
  obtain ⟨e', ⟨f, L₀, hf, hiso, hef, -⟩, he'⟩ :=
    Braid.exists_isFramedClosure_of_isLabelledClosure hF
      (L := ⟨(Knot.IntFramedLink.ofPeriodOne F e).toSphere.toLink,
        fun c => (⟨F.toLink, φ, hφ⟩ : Canon.SpatialFramedLink).framingNumber (e c)⟩)
      e (Knot.Link.IsotopicB.refl _) fun _ => rfl
  obtain rfl : f = id := funext fun c => e.injective ((hsame _ _).2 (Quotient.exact
    ((hef c).symm.trans ((congrArg e' (e.symm_apply_apply c)).symm.trans (he' c)))))
  exact ⟨w, L₀, hw, hf, hiso, funext fun p => hfr p⟩

/-- **Seifert manifolds are surgeries on standard links.** -/
theorem exists_seifertSurgery {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (S : Manifold3.SeifertFibration M) {g n : ℕ}
    {p : Fin n → ℕ} {q : Fin n → ℤ}
    (h : S.HasInvariants o ⟨0, true, g, Finset.univ.val.map fun i => (p i, q i)⟩) :
    ∃ (cs : List (List ℤ)) (hlen : cs.length = n),
      (∀ i : Fin n,
        let P := ((cs.get (Fin.cast hlen.symm i)).map fun a : ℤ => !![a, -1; 1, 0]).prod
        (P 0 0 = p i ∧ P 1 0 = q i) ∨ (P 0 0 = -(p i : ℤ) ∧ P 1 0 = -q i)) ∧
      (∀ c ∈ cs, (∀ x ∈ c.tail, (2 : ℤ) ≤ x) ∧
        ∀ t, t <:+ c → (t.map fun a : ℤ => !![a, -1; 1, 0]).prod 0 0 ≠ 0) ∧
      ∃ (w : List (Fin (1 + cs.flatten.length + 2 * g - 1) × Bool))
        (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (1 + cs.flatten.length + 2 * g))
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (1 + cs.flatten.length + 2 * g)),
        Braid.BraidGroup.mk _ (FreeGroup.mk w) = seifertSurgeryBraid cs g ∧
        Braid.IsClosedBraidFrom w id L₀ ∧ L.toLink.IsotopicB L₀.toSphere ∧
        L.framing = seifertSurgeryFraming cs g 0 ∧ Kirby.IsSurgery L M o := by
  classical
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  obtain ⟨oN, hoN, -⟩ := Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph
    (n := ∞) (by simp) o Φ.symm.isLocalDiffeomorph Φ.symm.surjective fun x y hxy =>
      ⟨id, Φ.symm.injective hxy, Filter.Eventually.of_forall fun _ => rfl,
        mdifferentiableAt_id, o.preservesAt_id x⟩
  let T : Canon.ClosedOrientedManifold 3 := ⟨N.carrier, oN.toOther⟩
  let k : M ≃ₜ T.carrier := Φ.symm.toHomeomorph
  have : ConnectedSpace T.carrier := k.surjective.connectedSpace k.continuous
  have hS : (S.map k).HasInvariants (Manifold.Orientation.ofOther T.orientation)
      ⟨0, true, g, Finset.univ.val.map fun i => (p i, q i)⟩ :=
    h.of_homeomorph k (fun x y => by
      show S.fibres x y ↔ S.fibres (k.symm (k x)) (k.symm (k y))
      simp) (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
        (fun x _ => Φ.symm.mdifferentiable (by simp) x) fun x _ => hoN x)
  obtain ⟨D, hg, hn, hpq⟩ := exists_seifertFillingData hS rfl rfl rfl
  dsimp only at hg
  subst hg hn
  obtain ⟨cs, hlen, F, e, hF, ⟨N', hN', k', hk'⟩, hcol, hchain⟩ :=
    D.exists_seifertModel_isPresentedBy
  refine ⟨cs, hlen, fun i => by simpa [(hpq i).1, (hpq i).2, Canon.chainMatrix] using hcol i,
    hchain, ?_⟩
  obtain ⟨w, L₀, hw, hL₀, hiso, hfr⟩ := exists_closedBraidFrom_of_isSeifertModel hF
  have : ConnectedSpace N'.carrier := k'.symm.surjective.connectedSpace k'.symm.continuous
  obtain ⟨Ψ, hΨ⟩ := Canon.exists_diffeomorph_of_homeomorph _ _ k' hk'
  exact ⟨w, L₀, (Knot.IntFramedLink.ofPeriodOne F e).toSphere, hw, hL₀, hiso, hfr,
    ((hN'.isSurgery_ofPeriodOne e).of_diffeomorphic
      ⟨Ψ, (Manifold.Orientation.preserves_ofOther_iff N'.orientation T.orientation Ψ).2 hΨ⟩
        ).of_diffeomorphic ⟨Φ, hoN.diffeomorph_symm⟩⟩

end Export

end
