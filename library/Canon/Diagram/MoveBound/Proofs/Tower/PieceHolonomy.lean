/-
The group of a structure as the fundamental group of a piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.EndLattice
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry

/-!
# The holonomy of a piece

The lifts of loops identify the fundamental group of a hyperbolic manifold with its group, and a
map with a homotopy inverse carries a presentation of the fundamental group of a piece to one of
the group.  A loop moved along a path has the element of the lift that starts at the end of the
lifted path.

## Main results

* `LowDimensionalTopology.Tower.exists_holonomyEquiv`
* `LowDimensionalTopology.Tower.exists_presentation_of_piece`
-/

noncomputable section

open Set Topology Hyperbolic Hyperbolic.CompleteStructure
open scoped unitInterval

namespace LowDimensionalTopology.Tower

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {x y : X}

/-- Another point over the base point conjugates the element. -/
theorem LiftsTo.apply {ℓ : Path x x} {q : UpperHalfSpace} {g δ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : LiftsTo S ℓ q g) (hδ : δ ∈ S.Γ) : LiftsTo S ℓ (δ q) (δ * g * δ⁻¹) := by
  obtain ⟨G, hG⟩ := h
  refine ⟨(G.map δ.continuous).cast rfl ?_, fun s => (S.proj_apply_of_mem hδ _).trans (hG s)⟩
  show δ (g (δ.symm (δ q))) = δ (g q)
  rw [IsometryEquiv.symm_apply_apply]

/-- A loop moved along a path keeps the element, read at the end of the lifted path. -/
theorem LiftsTo.along {p : Path x y} {ℓ : Path y y} {q q' : UpperHalfSpace}
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (h : LiftsTo S ℓ q' g) (hg : g ∈ S.Γ) (V : Path q q')
    (hV : ∀ s, S.proj (V s) = p s) : LiftsTo S ((p.trans ℓ).trans p.symm) q g := by
  obtain ⟨G, hG⟩ := h
  refine ⟨(V.trans G).trans (V.symm.map g.continuous), fun s => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hV _
    · exact hG _
  · exact (S.proj_apply_of_mem hg _).trans (hV _)

/-- The element of a moved loop is that of the loop at the end of the lifted path. -/
theorem LiftsTo.of_along {p : Path x y} {ℓ : Path y y} {q q' : UpperHalfSpace}
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (h : LiftsTo S ((p.trans ℓ).trans p.symm) q g)
    (hg : g ∈ S.Γ) (V : Path q q') (hV : ∀ s, S.proj (V s) = p s) : LiftsTo S ℓ q' g := by
  obtain ⟨g', hg', h'⟩ := exists_liftsTo (S := S) ℓ (q := q')
    (by simpa using hV 1)
  rwa [h.eq (h'.along hg' V hV) hg hg']

/-- **The fundamental group is the group of the structure.** -/
theorem exists_holonomyEquiv {q : UpperHalfSpace} (hq : S.proj q = x) :
    ∃ Φ : FundamentalGroup X x ≃* S.Γ, ∀ ℓ : Path x x,
      LiftsTo S ℓ q ((Φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)))⁻¹).1 := by
  have key : ∀ z : FundamentalGroup X x, ∃ g : S.Γ, ∀ ℓ : Path x x,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) = z → LiftsTo S ℓ q g⁻¹.1 := by
    intro z
    induction z using Quotient.inductionOn with
    | _ ℓ₀ =>
      obtain ⟨g, hg, h⟩ := exists_liftsTo ℓ₀ hq
      refine ⟨(⟨g, hg⟩ : S.Γ)⁻¹, fun ℓ hℓ => ?_⟩
      rw [inv_inv]
      exact h.congr hg (Quotient.exact hℓ).symm
  choose f hf using key
  have huniq : ∀ (ℓ : Path x x) (g : S.Γ), LiftsTo S ℓ q g.1 →
      f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) = g⁻¹ := fun ℓ g h =>
    inv_eq_iff_eq_inv.1 (Subtype.ext ((hf _ ℓ rfl).eq h (Subtype.coe_prop _) g.2))
  let Φ : FundamentalGroup X x →* S.Γ := MonoidHom.mk' f fun z w => by
    induction z using Quotient.inductionOn with
    | _ ℓ =>
      induction w using Quotient.inductionOn with
      | _ ℓ' =>
        refine (huniq (ℓ'.trans ℓ) (_ * _) ((hf _ ℓ' rfl).trans (hf _ ℓ rfl)
          (Subtype.coe_prop _))).trans ?_
        rw [_root_.mul_inv_rev, inv_inv, inv_inv]
        rfl
  refine ⟨MulEquiv.ofBijective Φ ⟨(injective_iff_map_eq_one Φ).2 fun z hz => ?_, fun g => ?_⟩,
    fun ℓ => hf _ ℓ rfl⟩
  · induction z using Quotient.inductionOn with
    | _ ℓ =>
      obtain ⟨G, hG⟩ := hf _ ℓ rfl
      have h0 : f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) = 1 := hz
      have h1 : ((f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)))⁻¹).1 q = q := by
        rw [h0, inv_one]
        rfl
      have hnull : (G.cast rfl h1.symm).Homotopic (Path.refl q) :=
        SimplyConnectedSpace.paths_homotopic _ _
      have hmap := hnull.map (⟨S.proj, S.proj_continuous⟩ : C(UpperHalfSpace, X))
      have e1 : ((G.cast rfl h1.symm).map S.proj_continuous).cast hq.symm hq.symm = ℓ :=
        Path.ext (funext hG)
      refine Quotient.sound ?_
      show ℓ.Homotopic (Path.refl x)
      rw [← e1, show Path.refl x = ((Path.refl q).map S.proj_continuous).cast hq.symm hq.symm from
        Path.ext (funext fun _ => hq.symm)]
      obtain ⟨H⟩ := hmap
      exact ⟨H.cast rfl rfl⟩
  · obtain ⟨G⟩ := PathConnectedSpace.joined q (g⁻¹.1 q)
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((G.map S.proj_continuous).cast hq.symm
        ((S.proj_apply_of_mem g⁻¹.2 q).trans hq).symm)), ?_⟩
    exact (huniq _ g⁻¹ ⟨G, fun _ => rfl⟩).trans (inv_inv g)

/-- **A presentation of a piece presents the group.**  The element of a word is read at the end of
any lifted tree path. -/
theorem exists_presentation_of_piece {Y : Type*} [TopologicalSpace Y] (j : C(Y, X)) (i : C(X, Y))
    (hji : (j.comp i).Homotopic (ContinuousMap.id X))
    (hij : (i.comp j).Homotopic (ContinuousMap.id Y)) {a : Y} {q : UpperHalfSpace}
    (hq : S.proj q = j a) {N : ℕ} (φ : FreeGroup (Fin N) →* FundamentalGroup Y a)
    (hφ : Function.Surjective φ) :
    ∃ ψ : FreeGroup (Fin N) →* otherGroup S.Γ, Function.Surjective ψ ∧ ψ.ker = φ.ker ∧
      ∀ (w : FreeGroup (Fin N)) (v : Y) (p : Path a v) (ℓ : Path v v),
        φ w = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm)) →
        ∀ (qv : UpperHalfSpace) (V : Path q qv), (∀ s, S.proj (V s) = j (p s)) →
        ∃ g : S.Γ, LiftsTo S (ℓ.map j.continuous) qv g.1 ∧
          otherGroupEquiv S.Γ g = ψ w⁻¹ := by
  let e : ContinuousMap.HomotopyEquiv Y X := ⟨j, i, hij, hji⟩
  let J := FundamentalGroup.mulEquivOfHomotopyEquiv e a
  obtain ⟨Φ, hΦ⟩ := exists_holonomyEquiv hq
  let T : FundamentalGroup Y a ≃* otherGroup S.Γ :=
    (J.trans Φ).trans (otherGroupEquiv S.Γ)
  refine ⟨T.toMonoidHom.comp φ, T.surjective.comp hφ, ?_, fun w v p ℓ hw qv V hV => ?_⟩
  · ext z
    simp [MonoidHom.mem_ker]
  set g : S.Γ := (Φ (J (φ w)))⁻¹ with hg
  refine ⟨g, ?_, ?_⟩
  · have h := hΦ ((((p.trans ℓ).trans p.symm)).map j.continuous)
    have hJ : J (φ w) = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((((p.trans ℓ).trans p.symm)).map j.continuous)) := by
      rw [hw]
      rfl
    rw [← hJ, Path.map_trans, Path.map_trans, ← Path.map_symm] at h
    exact LiftsTo.of_along (p := p.map j.continuous) h g.2 V hV
  · show otherGroupEquiv S.Γ g = T (φ w⁻¹)
    rw [hg, map_inv φ, map_inv T, map_inv]
    rfl

end LowDimensionalTopology.Tower

end
