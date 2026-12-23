import Canon.AlgebraicTopology.StableHomotopy.Equivariant
import Canon.Topology.MilnorJoin

/-!
# Homotopy orbits and homotopy fixed points of naive equivariant spectra

For a topological group `G` and a naive `G`-spectrum `X = {X_n, s_n}`, the two spectra of
Freed–Hopkins §6.2.1 that are formed level by level from the universal free `G`-space `EG`:

* the homotopy orbit spectrum `X_{hG}`, with `n`-th space `(X_n)_{hG} = EG₊ ∧_G X_n`;
* the pre-homotopy-fixed-point spectrum `X^{h'G}`, with `n`-th space `(X_n)^{hG}`, the space of
  equivariant maps `EG → X_n`.

The homotopy fixed point functor of the source is the second construction applied to an
`Ω`-spectrum replacement; that replacement is not made here.

## Main definitions

* `GSpectrum.HomotopyOrbitRel X n`: the relation on `EG × X_n` whose quotient is `EG₊ ∧_G X_n`.
* `GSpectrum.homotopyOrbits X`: the spectrum `X_{hG}`.
* `GSpectrum.preHomotopyFixedPoints X`: the spectrum `X^{h'G}`.
-/

universe u

open scoped unitInterval

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G] (X : GSpectrum.{u} G)

/-- The relation on `EG × X_n` whose quotient is the homotopy orbit space `EG₊ ∧_G X_n`: a pair
`(e, x)` is related to its translates `(g • e, g • x)` under the diagonal action of `G`, and all
the pairs `(e, base)` are related to each other. -/
def HomotopyOrbitRel (n : ℕ) (p q : MilnorJoin G × X.space n) : Prop :=
  (∃ g : G, g • p.1 = q.1 ∧ X.act n g p.2 = q.2) ∨ (p.2 = X.base n ∧ q.2 = X.base n)

/-- The homotopy orbit spectrum `X_{hG}` of a naive `G`-spectrum `X = {X_n, s_n}`. Its `n`-th
space is the homotopy orbit space `(X_n)_{hG} = EG₊ ∧_G X_n`: the quotient of `EG × X_n` that
identifies `(g • e, g • x)` with `(e, x)` for `g` in `G` and collapses `EG × {base}` to the base
point. Its structure maps `(t, [e, x]) ↦ [e, s_n (t, x)]` are induced by those of `X`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.45
See more: freed-hopkins-reflection-positivity-invertible-phases p.45
Convention: `EG` is Milnor's infinite join `MilnorJoin G`, a contractible space on which `G` acts freely from the left; `G` is any group with a topology, where the source takes a compact Lie group. -/
noncomputable def homotopyOrbits : SequentialSpectrum.{u} where
  space n := Quot (X.HomotopyOrbitRel n)
  base n := Quot.mk _ (MilnorJoin.vertex 1, X.base n)
  structMap n := ⟨fun p => Quot.map
      (fun q : MilnorJoin G × X.space n => (q.1, X.structMap n (p.1, q.2)))
      (fun q _ h => h.imp
        (fun ⟨g, he, hx⟩ => ⟨g, he, (X.act_structMap n g p.1 q.2).trans
          (congrArg (fun x => X.structMap n (p.1, x)) hx)⟩)
        (fun ⟨hq, hq'⟩ => ⟨(congrArg (fun x => X.structMap n (p.1, x)) hq).trans
          (X.structMap_base n p.1), (congrArg (fun x => X.structMap n (p.1, x)) hq').trans
          (X.structMap_base n p.1)⟩)) p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp
      ((continuous_fst.comp continuous_snd).prodMk ((X.structMap n).continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))⟩
  structMap_zero n := Quot.ind fun q => Quot.sound (Or.inr ⟨X.structMap_zero n q.2, rfl⟩)
  structMap_one n := Quot.ind fun q => Quot.sound (Or.inr ⟨X.structMap_one n q.2, rfl⟩)
  structMap_base n t := Quot.sound (Or.inr ⟨X.structMap_base n t, rfl⟩)

/-- The pre-homotopy-fixed-point spectrum `X^{h'G}` of a naive `G`-spectrum `X = {X_n, s_n}`. Its
`n`-th space is the homotopy fixed point space `(X_n)^{hG}` of the `G`-equivariant continuous maps
`EG → X_n`, which are the base point preserving equivariant maps out of `EG₊`, the space `EG`
with a disjoint fixed base point; it has the compact-open topology and is based at the constant
map to the base point. Its structure maps `(t, f) ↦ (e ↦ s_n (t, f e))` are induced by those of
`X`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.45
See more: freed-hopkins-reflection-positivity-invertible-phases p.45
Convention: a base point preserving map out of `EG₊` is recorded by its restriction to `EG`, Milnor's infinite join `MilnorJoin G`; mapping spaces have the compact-open topology; `G` is any group with a topology, where the source takes a compact Lie group. -/
noncomputable def preHomotopyFixedPoints : SequentialSpectrum.{u} where
  space n := {f : C(MilnorJoin G, X.space n) //
    ∀ (g : G) (e : MilnorJoin G), f (g • e) = X.act n g (f e)}
  base n := ⟨ContinuousMap.const _ (X.base n), fun g _ => (X.act_base n g).symm⟩
  structMap n := ⟨fun p => ⟨(X.structMap n).comp ((ContinuousMap.const _ p.1).prodMk p.2.1),
      fun g e => (congrArg (fun x => X.structMap n (p.1, x)) (p.2.2 g e)).trans
        (X.act_structMap n g p.1 (p.2.1 e)).symm⟩,
    Continuous.subtype_mk ((ContinuousMap.continuous_postcomp (X.structMap n)).comp
      (ContinuousMap.continuous_prodMk_const.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))) _⟩
  structMap_zero n f := Subtype.ext (ContinuousMap.ext fun e => X.structMap_zero n (f.1 e))
  structMap_one n f := Subtype.ext (ContinuousMap.ext fun e => X.structMap_one n (f.1 e))
  structMap_base n t := Subtype.ext (ContinuousMap.ext fun _ => X.structMap_base n t)

end GSpectrum
