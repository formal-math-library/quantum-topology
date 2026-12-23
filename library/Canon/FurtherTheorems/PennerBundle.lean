/-
The principal bundle of an ideal triangulation and the maps between such bundles.
-/
import Canon.Teichmuller.Decorated
import Canon.Teichmuller.PtolemyComposite
import Canon.Topology.PrincipalBundle
import Mathlib.Algebra.Order.Positive.Field

/-!
# The principal bundle of an ideal triangulation

The positive functions on an ideal triangulation `τ` of a punctured surface form the space
`ℝ_{>0}^τ`.  The positive functions on the set `V` of the punctures act on it, and the orbits are
the fibres of a principal bundle.  Flips and mapping classes give maps between these spaces.

## Main definitions

* `FurtherTheorems.PennerBundle.Connects ι c q₀ q₁`: the ideal arc `c` connects two punctures.
* `FurtherTheorems.PennerBundle.fibreAction ι τ`: the action of `ℝ_{>0}^V` on `ℝ_{>0}^τ`.
* `FurtherTheorems.PennerBundle.IsPrincipalBundleMorphism G π π' f`: morphisms of principal bundles.
* `FurtherTheorems.PennerBundle.IsPtolemyMap P`: the map from `ℝ_{>0}^τ` to `ℝ_{>0}^σ` of a flip.
* `FurtherTheorems.PennerBundle.IsMappingClassMap ι m x r`: the map given by the mapping class of `m`,
  on `ℝ_{>0}^τ` for `x = τ` and on the decorated Teichmüller space for `x = ⋆`.
* `FurtherTheorems.PennerBundle.IsPuncturePermutation ι m π`: the permutation that `m` induces.
-/

open Topology Filter Teichmuller

noncomputable section

namespace FurtherTheorems.PennerBundle

universe u

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] (ι : S → Sbar)

/-- The ideal arc `c` **connects the punctures** `q₀` and `q₁`: it is the class of an embedded
line whose two ends run to `q₀` and to `q₁`.

See more: kashaev-quantization-teichmuller p.4
Convention: the line may be read in either direction, and both ends may run to one puncture; as in the source the arc need not be essential. -/
def Connects (c : IsotopyClass S) (q₀ q₁ : Puncture ι) : Prop :=
  ∃ a : C(ℝ, S), IsEmbedding a ∧ IsotopyClass.mk (Set.range a) = c ∧
    Tendsto (fun t => ι (a t)) atBot (𝓝 q₀.1) ∧ Tendsto (fun t => ι (a t)) atTop (𝓝 q₁.1)

open Classical in
/-- The number `f c₀ * f c₁` for the punctures `c₀` and `c₁` that `c` connects, and `1` for a class
that connects none. -/
def endValue (f : Puncture ι → {r : ℝ // 0 < r}) (c : IsotopyClass S) : {r : ℝ // 0 < r} :=
  if h : ∃ q : Puncture ι × Puncture ι, Connects ι c q.1 q.2 then f h.choose.1 * f h.choose.2
  else 1

/-- **The action of `ℝ_{>0}^V` on `ℝ_{>0}^τ`**: a positive function `f` on the set `V` of the
punctures multiplies the number of an ideal arc `c` by `f c₀ * f c₁`, where `c₀` and `c₁` are the
punctures that `c` connects.

See more: kashaev-quantization-teichmuller p.4
Convention: defined for every set `τ` of classes; the number of a class that connects no punctures stays as it is, which concerns no ideal triangulation. -/
@[reducible]
def fibreAction (τ : Set (IsotopyClass S)) :
    MulAction (Puncture ι → {r : ℝ // 0 < r}) (τ → {r : ℝ // 0 < r}) where
  smul f x c := endValue ι f c * x c
  one_smul x := funext fun c => by
    change endValue ι 1 c * x c = x c
    unfold endValue
    split_ifs <;> simp
  mul_smul f g x := funext fun c => by
    change endValue ι (f * g) c * x c = endValue ι f c * (endValue ι g c * x c)
    unfold endValue
    split_ifs
    · rw [Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm, mul_assoc]
    · simp

/-- The map `f : P → P'` is a **morphism of principal bundles** from `π : P → X` to
`π' : P' → X'`: these are principal bundles with the structure group `G`, and `f` is continuous
and commutes with the actions of `G`.  The structure group may be any topological group.

See more: standard textbooks
Convention: both bundles have one structure group; the map of the bases that `f` covers is determined by `f`. -/
def IsPrincipalBundleMorphism (G : Type*) [Group G] [TopologicalSpace G] {P X P' X' : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace P'] [TopologicalSpace X']
    [MulAction G P] [MulAction G P'] (π : P → X) (π' : P' → X') (f : P → P') : Prop :=
  IsPrincipalBundle G π ∧ IsPrincipalBundle G π' ∧ Continuous f ∧
    ∀ (g : G) (p : P), f (g • p) = g • f p

/-- The map `P : ℝ_{>0}^τ → ℝ_{>0}^σ` is the **Ptolemy map** of the flip from `τ` to `σ`: the
Ptolemy moves from numbers on `τ` to numbers on `σ` are those that carry `x` to `P x`.

See more: kashaev-quantization-teichmuller p.4
Convention: that the new number does not depend on how the quadrilateral is read is part of this; there is no such map unless a flip leads from `τ` to `σ`. -/
def IsPtolemyMap {τ σ : Set (IsotopyClass S)}
    (P : (τ → {r : ℝ // 0 < r}) → σ → {r : ℝ // 0 < r}) : Prop :=
  ∀ x y, IsotopyClass.IsPtolemyMove ⟨τ, x⟩ ⟨σ, y⟩ ↔ y = P x

/-- The space on which the mapping classes act at `x`: the decorated Teichmüller space at the point
`⋆`, which is `none`, and `ℝ_{>0}^τ` at a triangulation `τ`. -/
abbrev TotalSpace {S Sbar : Type u} [TopologicalSpace S] [TopologicalSpace Sbar] (ι : S → Sbar) :
    Option (Set (IsotopyClass S)) → Type u
  | none => DecoratedSpace ι
  | some τ => τ → {r : ℝ // 0 < r}

/-- The map `r` is the **map `r_m(x)` of the mapping class** of `m`.  At the point `x = ⋆`, which is
`none`, it is the action of `m` on the decorated Teichmüller space.  At a triangulation `x = τ` it
is a map of `ℝ_{>0}^τ`: the function `f` on `τ` is carried to the function `f ∘ m⁻¹` on the
triangulation `m τ`, and the Ptolemy maps along flips from `m τ` to `τ` send this one to `r f`,
whichever flips are taken.

See more: kashaev-quantization-teichmuller p.4
Convention: defined for every set `τ` of classes; that flips lead from `m τ` to `τ`, all to one result, is a theorem for ideal triangulations, and where it fails no `r` qualifies. -/
def IsMappingClassMap {S Sbar : Type u} [TopologicalSpace S] [TopologicalSpace Sbar] (ι : S → Sbar)
    (m : S ≃ₜ S) : (x : Option (Set (IsotopyClass S))) → (TotalSpace ι x → TotalSpace ι x) → Prop
  | none, r => r = DecoratedSpace.map m
  | some τ, r => ∀ f y, IsotopyClass.IsPtolemyComposite
      ⟨IsotopyClass.map m.symm ⁻¹' τ, fun c => f ⟨IsotopyClass.map m.symm c, c.2⟩⟩ ⟨τ, y⟩ ↔ y = r f

/-- The permutation `π` of the punctures is **induced by the homeomorphism** `m` of the surface:
`m` tends to `π q` at every puncture `q`.

See more: standard textbooks
Convention: the punctures are the points missed by the inclusion `ι` in the closed surface; there `m` extends by `π`. -/
def IsPuncturePermutation (m : S ≃ₜ S) (π : Equiv.Perm (Puncture ι)) : Prop :=
  ∀ q, Tendsto (fun s => ι (m s)) (comap ι (𝓝 q.1)) (𝓝 (π q).1)

end FurtherTheorems.PennerBundle
