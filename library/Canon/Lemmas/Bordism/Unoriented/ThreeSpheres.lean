/-
Two isomorphisms of three spheres whose mapping cylinders do not commute.
-/
import Canon.Bordism.Unoriented.Forget
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Unoriented.TwoClassCalculus

/-!
# Three spheres

An equivalence between the mapping cylinders of two isomorphisms `p` and `q` joins every point `x`
to `q⁻¹ (p x)` by a path in the bordism, so the classes of mapping cylinders see how an
isomorphism permutes the pieces of a bordism.  The exchange of the first two and the exchange of
the last two of three spheres therefore give two classes which do not commute.

## Main results

* `Unoriented.BordismB.apply_symm_apply_eq_of_ofDiffeo_eq`: a locally constant function takes the
  same value at `x` and at `q⁻¹ (p x)` when `p` and `q` have the same class.
* `Unoriented.BordismB.exists_ofDiffeo_trans_ne`: two classes of mapping cylinders of
  automorphisms of three spheres which do not commute.
-/

open scoped Manifold ContDiff

namespace Unoriented

noncomputable section

namespace BordismB

open TwoBordism

variable {m : ℕ} {M N : ClosedManifold m} {S T : BordismB M N}

/-- If two isomorphisms have the same class of mapping cylinders, a continuous map to a discrete
space takes the same value at a point `x` and at the point which the second sends to the image of
`x` under the first. -/
theorem apply_symm_apply_eq_of_ofDiffeo_eq {p q : CollarDiffeo S T}
    (h : Class.ofDiffeo p = Class.ofDiffeo q) {c : S.carrier → Bool} (hc : Continuous c)
    (x : S.carrier) : c (q.symm (p x)) = c x := by
  obtain ⟨ψ, ε, hε, hs, ht, -, -⟩ := Class.mk_eq_mk_iff.1 h
  let z : EuclideanHalfSpace 1 := Manifold.halfLineMk 0
  have hz : z.1 0 < ε := by simpa [z, Manifold.halfLineMk] using hε
  have hbot : ∀ y, _root_.BordismB.cylinderInCollar S.carrier (z, y) = (⊥, y) := fun y =>
    Prod.ext (Subtype.ext ((_root_.BordismB.cylinderInCollar_fst_eq_zero_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  have htop : ∀ y, _root_.BordismB.cylinderOutCollar S.carrier (z, y) = (⊤, y) := fun y =>
    Prod.ext (Subtype.ext ((_root_.BordismB.cylinderOutCollar_fst_eq_one_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  let side : Set.Icc (0 : ℝ) 1 × S.carrier → Bool := fun w => c w.2
  have hside : Continuous side := hc.comp continuous_snd
  let γ : Set.Icc (0 : ℝ) 1 → Bool := fun u => side (ψ (u, x))
  have hγ : Continuous γ :=
    hside.comp (ψ.continuous.comp (Continuous.prodMk_left x))
  have h₀ : γ ⊥ = c x := by
    have e : ψ (_root_.BordismB.cylinderInCollar S.carrier (z, x)) =
        _root_.BordismB.cylinderInCollar S.carrier (z, x) := hs (z, x) hz
    rw [hbot] at e
    exact congrArg side e
  have h₁ : γ ⊤ = c (q.symm (p x)) := by
    have e : ψ (_root_.BordismB.cylinderOutCollar S.carrier (z, p.symm (p x))) =
        _root_.BordismB.cylinderOutCollar S.carrier (z, q.symm (p x)) := ht (z, p x) hz
    rw [htop, htop, CollarDiffeo.symm_apply_apply] at e
    exact congrArg side e
  rw [← h₀, ← h₁]
  exact (PreconnectedSpace.constant inferInstance hγ).symm

/-- Three spheres, a bordism between manifolds without points, have two automorphisms the
mapping cylinders of whose two composites have different classes. -/
theorem exists_ofDiffeo_trans_ne (m : ℕ) :
    ∃ (M N : ClosedManifold m) (S : BordismB M N) (p q : CollarDiffeo S S),
      Class.ofDiffeo (p.trans q) ≠ Class.ofDiffeo (q.trans p) := by
  let A := (_root_.BordismB.sphere m).forget
  obtain ⟨x⟩ : Nonempty A.carrier := _root_.BordismB.nonempty_sphere_carrier m
  have hE : IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty m).forget.carrier :=
    inferInstanceAs (IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty m).carrier)
  have hE₃ : IsEmpty (((_root_.BordismB.ClosedOrientedManifold.empty m).forget.sum
      (_root_.BordismB.ClosedOrientedManifold.empty m).forget).sum
      (_root_.BordismB.ClosedOrientedManifold.empty m).forget).carrier :=
    ⟨fun y => by rcases y with (y | y) | y <;> exact hE.false y⟩
  let I := 𝓡∂ (m + 1)
  let first := Diffeomorph.sumCongr (Diffeomorph.sumComm I A.carrier ∞ A.carrier)
    (Diffeomorph.refl I A.carrier ∞)
  let last := (Diffeomorph.sumAssoc I A.carrier ∞ A.carrier A.carrier).trans
    ((Diffeomorph.sumCongr (Diffeomorph.refl I A.carrier ∞)
      (Diffeomorph.sumComm I A.carrier ∞ A.carrier)).trans
      (Diffeomorph.sumAssoc I A.carrier ∞ A.carrier A.carrier).symm)
  let p : CollarDiffeo ((A.sum A).sum A) ((A.sum A).sum A) :=
    ⟨first, ⟨1, one_pos, fun y _ => hE₃.elim y.2⟩, ⟨1, one_pos, fun y _ => hE₃.elim y.2⟩⟩
  let q : CollarDiffeo ((A.sum A).sum A) ((A.sum A).sum A) :=
    ⟨last, ⟨1, one_pos, fun y _ => hE₃.elim y.2⟩, ⟨1, one_pos, fun y _ => hE₃.elim y.2⟩⟩
  refine ⟨_, _, (A.sum A).sum A, p, q, fun h => ?_⟩
  let c : (A.carrier ⊕ A.carrier) ⊕ A.carrier → Bool := Sum.elim Sum.isLeft fun _ => true
  have hc : Continuous c :=
    continuous_sum_dom.2 ⟨continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩,
      continuous_const⟩
  have hkey := apply_symm_apply_eq_of_ofDiffeo_eq h hc (Sum.inl (Sum.inr x))
  revert hkey
  exact Bool.noConfusion

end BordismB

end

end Unoriented
