/-
A bordism between unoriented bordisms with the collar of its source run at another speed.
-/
import Canon.Bordism.Unoriented.TwoBordism
import Canon.Lemmas.Manifold.HalfLineShrink

/-!
# Another collar of the source

Let `W` be a bordism between bordisms `S` and `T` without ends, so that `W` has two faces and no
corners, and let `φ` be a smooth increasing function of the real line with `φ 0 = 0`.  Running
the collar of the source of `W` through `φ`, `(t, p) ↦ W.sourceCollar (φ t, p)`, gives another
bordism from `S` to `T` on the same manifold, with the same faces and the same identifications
of the faces with `S` and `T`; only the collar of the source has changed, and unless `φ` is the
identity near `0` the identity of `W` does not respect the two collars.

## Main definitions

* `Unoriented.BordismB.TwoBordism.reparamSource W φ hφ hd h0`: the bordism `W` with the collar
  of its source run through `φ`.
* `Unoriented.BordismB.TwoBordism.doubleSource W`: the bordism `W` with the collar of its source
  run at double speed.
-/

namespace Unoriented

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m} {S T : BordismB M N}

/-- The bordism `W` between bordisms without ends, with the collar of its source run through
a smooth increasing function `φ` of the real line with `φ 0 = 0`: the new collar of the source
sends `(t, p)` to `W.sourceCollar (φ t, p)`; the manifold and the collar of the target are
those of `W`. -/
def reparamSource [IsEmpty M.carrier] [IsEmpty N.carrier] (W : TwoBordism S T) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t) (h0 : φ 0 = 0) : TwoBordism S T where
  carrier := W.carrier
  sourceCollar := fun p => W.sourceCollar (halfLineMap φ p.1, p.2)
  targetCollar := W.targetCollar
  inCollar := W.inCollar
  outCollar := W.outCollar
  isLocalDiffeomorph_sourceCollar := fun p =>
    IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier
      (isLocalDiffeomorph_prodMap_halfLineMap (J := 𝓡∂ (m + 1)) (N := S.carrier) hφ hd h0 p)
      (W.isLocalDiffeomorph_sourceCollar _)
  injective_sourceCollar := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (W.injective_sourceCollar h)
    exact Prod.ext
      (injective_halfLineMap (strictMono_of_deriv_pos hd) h0 h1) h2
  isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_targetCollar
  injective_targetCollar := W.injective_targetCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  injective_inCollar := W.injective_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  injective_outCollar := W.injective_outCollar
  disjoint_range_sourceCollar_targetCollar :=
    W.disjoint_range_sourceCollar_targetCollar.mono_left (by
      rintro _ ⟨p, rfl⟩
      exact ⟨_, rfl⟩)
  disjoint_range_inCollar_outCollar := W.disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
  exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
  exists_targetCollar_inCollar := W.exists_targetCollar_inCollar
  exists_targetCollar_outCollar := W.exists_targetCollar_outCollar
  boundary_eq := by
    have h : (fun p : EuclideanHalfSpace 1 × S.carrier =>
        W.sourceCollar (halfLineMap φ p.1, p.2)) '' {p | p.1.1 0 = 0} =
        W.sourceCollar '' {p | p.1.1 0 = 0} := by
      have key : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 = 0 →
          halfLineMap φ p.1 = p.1 := by
        intro p hp
        have hp' : halfLineCoord p.1 = 0 := hp
        change halfLineMk (φ (halfLineCoord p.1)) = p.1
        rw [hp', h0, ← hp', halfLineMk_coord]
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, congrArg W.sourceCollar (Prod.ext (key p hp).symm rfl)⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, congrArg W.sourceCollar (Prod.ext (key p hp) rfl)⟩
    rw [h]
    exact W.boundary_eq

/-- The collar of the source of `W.reparamSource φ` is the collar of the source of `W` run
through `φ`. -/
theorem reparamSource_sourceCollar [IsEmpty M.carrier] [IsEmpty N.carrier] (W : TwoBordism S T)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t) (h0 : φ 0 = 0)
    (p : EuclideanHalfSpace 1 × S.carrier) :
    (W.reparamSource φ hφ hd h0).sourceCollar p = W.sourceCollar (halfLineMap φ p.1, p.2) :=
  rfl

/-- The bordism `W` between bordisms without ends, with the collar of its source run at double
speed: the new collar of the source sends `(t, p)` to `W.sourceCollar (2 t, p)`. -/
def doubleSource [IsEmpty M.carrier] [IsEmpty N.carrier] (W : TwoBordism S T) : TwoBordism S T :=
  W.reparamSource (fun t => 2 * t) (contDiff_const.mul contDiff_id)
    (fun t => by rw [deriv_const_mul_field, deriv_id'']; norm_num) (mul_zero 2)

/-- The collar of the source of `W.doubleSource` at the time `t` is the collar of the source of
`W` at the time `2 t`. -/
theorem doubleSource_sourceCollar [IsEmpty M.carrier] [IsEmpty N.carrier] (W : TwoBordism S T)
    {t : ℝ} (ht : 0 ≤ t) (p : S.carrier) :
    W.doubleSource.sourceCollar (halfLineMk t, p) = W.sourceCollar (halfLineMk (2 * t), p) :=
  congrArg (fun s => W.sourceCollar (s, p)) (halfLineMap_mk _ ht)

end TwoBordism

end BordismB

end

end Unoriented
