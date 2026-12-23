import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Orientation

/-!
# Cobordisms between closed oriented manifolds

The oriented bordism category `Cob(n + 1)` has closed oriented smooth `n`-manifolds as objects.
Its morphisms are represented by compact oriented `(n + 1)`-manifolds whose boundary is identified
with the disjoint union of the orientation-reversed source and the target. Two representatives
give the same morphism if they are related by an orientation-preserving diffeomorphism compatible
with these identifications.

The file provides the underlying data. Objects and morphisms share one notion of orientation,
`TangentOrientation`, which makes sense with or without boundary. For
`ClosedOrientedManifold.Cobordism` there are the dual, the equivalence relation `Diffeomorphic`,
the predicate `IsGluing` recognising composites, and the predicates `IsPuncturedSpheres` and
`IsElementary` describing particular shapes. The existence of composites and identities is
treated in other files.
-/

open Set Topology
open CategoryTheory Module Manifold
open scoped Manifold ContDiff

noncomputable section

universe u

local notation "𝓑" k:max => ModelWithCorners.prod (𝓡 k) (𝓡∂ 1)

/-- A basis has orientation `-τ` if and only if its orientation differs from `τ`. -/
private theorem orientation_eq_neg_iff_ne {d : ℕ} {F : Type*}
    [AddCommGroup F] [Module ℝ F] (β : Basis (Fin d) ℝ F)
    (τ : Orientation ℝ F (Fin d)) : β.orientation = -τ ↔ β.orientation ≠ τ := by
  constructor
  · intro h h'
    rw [h'] at h
    exact Module.Ray.ne_neg_self τ h
  · intro h
    rcases β.orientation_eq_or_eq_neg τ with h' | h'
    · exact absurd h'.symm h
    · calc β.orientation = - -β.orientation := (neg_neg β.orientation).symm
        _ = -τ := by rw [h']

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H]

/-- A continuously varying orientation of the tangent spaces of `M`, the one at `x` being
`toFun x`. Continuity means that every point has a neighbourhood on which `m` continuous
vector fields form a basis at each point, always of the same sign; the Boolean `s`
records that sign, with `true` for positive. As the bases have `m` elements, a nonempty `M`
is necessarily of dimension `m`. -/
structure TangentOrientation (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (m : ℕ) where
  toFun (x : M) : Orientation ℝ (TangentSpace I x) (Fin m)
  exists_frame (x : M) : ∃ O ∈ 𝓝 x, ∃ w : Fin m → M → TangentBundle I M,
    (∀ i, ContinuousOn (w i) O) ∧ ∃ s : Bool, ∀ y ∈ O, ∃ β : Basis (Fin m) ℝ (TangentSpace I y),
      (∀ i, (w i y).proj = y ∧ β i = (w i y).2) ∧ (β.orientation = toFun y ↔ s)

namespace TangentOrientation

variable {I : ModelWithCorners ℝ E H} {M Z : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I 1 Z]
  {m : ℕ}

/-- The reversed orientation, which makes `M*` out of `M`: every tangent space gets the opposite
of the orientation it had. -/
def neg (θ : TangentOrientation I M m) : TangentOrientation I M m where
  toFun x := -θ.toFun x
  exists_frame x := by
    rcases θ.exists_frame x with ⟨O, hO, w, cont, s, frame⟩
    refine ⟨O, hO, w, cont, !s, ?_⟩
    intro y hy
    rcases frame y hy with ⟨β, hβ, sgn⟩
    refine ⟨β, hβ, ?_⟩
    calc β.orientation = -θ.toFun y
          ↔ β.orientation ≠ θ.toFun y := orientation_eq_neg_iff_ne β _
      _ ↔ ¬s = true := not_congr sgn
      _ ↔ (!s) = true := by cases s <;> simp

/-- The map `g` preserves orientation from `θ` to `θ'`: whenever `mfderiv g` carries a frame at
`x` to a frame at `g x`, the first is positive for `θ` exactly when the second is positive for
`θ'`. If all differentials of `g` are injective, in particular if `g` is a diffeomorphism, this
is what one ordinarily means by preserving orientation.

Convention: preserving orientation is defined for maps with invertible differentials; outside this domain the default is that a point with singular differential imposes no condition. -/
def IsPreservedBy (θ : TangentOrientation I M m) (θ' : TangentOrientation I Z m)
    (g : M → Z) : Prop :=
  ∀ (x : M) (β : Basis (Fin m) ℝ (TangentSpace I x))
    (β' : Basis (Fin m) ℝ (TangentSpace I (g x))),
    (∀ i, β' i = mfderiv I I g x (β i)) →
      (β.orientation = θ.toFun x ↔ β'.orientation = θ'.toFun (g x))

/-- Let `g` map a `d`-manifold to the boundary of an oriented `(d + 1)`-manifold. This predicate
says that the pointwise orientations `τ` are the boundary orientations in Kock's sense: `γ` is a
positive frame precisely when appending an outward vector to its image yields a positive frame.
Outward vectors at a boundary point are recognised in the chart by a negative component in the
direction of `[0, ∞)`. -/
def IsBoundaryOrientation {d : ℕ} {V Y : Type*}
    [TopologicalSpace V]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) V]
    [IsManifold (𝓑 d) 1 V]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    (θ : TangentOrientation (𝓑 d) V (d + 1)) (g : Y → V)
    (τ : ∀ s : Y, Orientation ℝ (TangentSpace (𝓡 d) s) (Fin d)) : Prop :=
  ∀ (s : Y) (β : Basis (Fin (d + 1)) ℝ (TangentSpace (𝓑 d) (g s)))
    (γ : Basis (Fin d) ℝ (TangentSpace (𝓡 d) s)),
    (∀ i, β i.castSucc = mfderiv (𝓡 d) (𝓑 d) g s (γ i)) →
      WithLp.ofLp (Prod.snd (β (Fin.last d))) 0 < 0 →
        (β.orientation = θ.toFun (g s) ↔ γ.orientation = τ s)

end TangentOrientation

/-- Objects of the oriented bordism category: compact Hausdorff smooth manifolds with a tangent
orientation. The model is `ℝⁿ`, so there is no boundary. They may be disconnected or empty. -/
structure ClosedOrientedManifold
    (n : ℕ) where
  (carrier : Type u) [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) carrier]
  [isManifold : IsManifold (𝓡 n) ∞ carrier] [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier] (orientation : TangentOrientation (𝓡 n) carrier n)

attribute [instance] ClosedOrientedManifold.topologicalSpace
  ClosedOrientedManifold.chartedSpace ClosedOrientedManifold.isManifold
  ClosedOrientedManifold.compactSpace ClosedOrientedManifold.t2Space

namespace ClosedOrientedManifold

variable {n : ℕ}

instance : CoeSort (ClosedOrientedManifold.{u} n) (Type u) where
  coe := carrier

/-- A representative of a morphism `S → T`, no diffeomorphisms being divided out yet. The
underlying space `W` is a compact Hausdorff oriented smooth manifold with boundary, with model
`ℝⁿ × [0, ∞)`. Two smooth embeddings, `inclIn` of `S` and `inclOut` of `T`, have disjoint images
that together make up the boundary, and they identify it with `S* ⊔ T` as an oriented manifold:
the boundary orientation is opposite to that of `S` and agrees with that of `T`.

See more: standard textbooks
See more: kock-frobenius-algebras-2d-tqft-notes p.7

Convention: as in Kock 1.1.2-1.1.3, the ends are embedded onto the boundary of W, which is oriented with the outward vector last: a frame of an end is positive when, followed by a vector pointing out of W, it is positive on W. This is (-1)^n times the outward-vector-first orientation.
-/
structure Cobordism (S T : ClosedOrientedManifold.{u} n) where
  (W : Type u) [topologicalSpace : TopologicalSpace W]
  [chartedSpace :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
  [isManifold : IsManifold (𝓑 n) ∞ W] [compactSpace : CompactSpace W] [t2Space : T2Space W]
  (orientation : TangentOrientation (𝓑 n) W (n + 1))
  (inclIn : S → W) (inclOut : T → W)
  isSmoothEmbedding_inclIn :
    IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ inclIn
  isSmoothEmbedding_inclOut :
    IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ inclOut
  disjoint_range :
    Disjoint (range inclIn) (range inclOut)
  range_union :
    range inclIn ∪ range inclOut = (𝓑 n).boundary W
  isBoundaryOrientation_in :
    orientation.IsBoundaryOrientation inclIn fun s => -S.orientation.toFun s
  isBoundaryOrientation_out :
    orientation.IsBoundaryOrientation inclOut T.orientation.toFun

attribute [instance] Cobordism.topologicalSpace Cobordism.chartedSpace
  Cobordism.isManifold Cobordism.compactSpace Cobordism.t2Space

namespace Cobordism

variable {Y₀ Y₁ : ClosedOrientedManifold.{u} n} {Y₂ : ClosedOrientedManifold.{u} n}

/-- The cobordism read backwards, written `M*` by Sawin. Reversing the orientation of `C` makes
its boundary `Y₁* ⊔ Y₀`, and so `C` leads from `Y₁` to `Y₀`. -/
def dual (C : Cobordism Y₀ Y₁) : Cobordism Y₁ Y₀ where
  W := C.W
  orientation := C.orientation.neg
  inclIn := C.inclOut
  inclOut := C.inclIn
  isSmoothEmbedding_inclIn := C.isSmoothEmbedding_inclOut
  isSmoothEmbedding_inclOut := C.isSmoothEmbedding_inclIn
  disjoint_range := C.disjoint_range.symm
  range_union := by
    rw [union_comm]
    exact C.range_union
  isBoundaryOrientation_in y β γ hγ outward :=
    calc β.orientation = -C.orientation.toFun (C.inclOut y)
          ↔ β.orientation ≠ C.orientation.toFun (C.inclOut y) := orientation_eq_neg_iff_ne β _
      _ ↔ γ.orientation ≠ Y₁.orientation.toFun y :=
          not_congr (C.isBoundaryOrientation_out y β γ hγ outward)
      _ ↔ γ.orientation = -Y₁.orientation.toFun y := (orientation_eq_neg_iff_ne γ _).symm
  isBoundaryOrientation_out y β γ hγ outward :=
    calc β.orientation = -C.orientation.toFun (C.inclIn y)
          ↔ β.orientation ≠ C.orientation.toFun (C.inclIn y) := orientation_eq_neg_iff_ne β _
      _ ↔ ¬γ.orientation = -Y₀.orientation.toFun y :=
          not_congr (C.isBoundaryOrientation_in y β γ hγ outward)
      _ ↔ ¬γ.orientation ≠ Y₀.orientation.toFun y := not_congr (orientation_eq_neg_iff_ne γ _)
      _ ↔ γ.orientation = Y₀.orientation.toFun y := not_not

/-- Two cobordisms represent the same morphism: there is an orientation-preserving diffeomorphism
between them under which the incoming and the outgoing embeddings correspond. -/
def Diffeomorphic (C C' : Cobordism Y₀ Y₁) : Prop :=
  ∃ Ψ : Diffeomorph (𝓑 n) (𝓑 n) C.W C'.W ∞, C.orientation.IsPreservedBy C'.orientation ⇑Ψ ∧
    Ψ ∘ C.inclIn = C'.inclIn ∧ Ψ ∘ C.inclOut = C'.inclOut

/-- `W` arises by gluing `A : Y₀ → Y₁` to `B : Y₁ → Y₂` along `Y₁`. That is, there are smooth
closed embeddings of `A` and `B` into `W` with injective differentials which preserve
orientation and jointly cover `W`. Their images meet exactly in the common copy of `Y₁`, where
the two embeddings agree, and the remaining ends of `A` and `B` become those of `W`. -/
def IsGluing (A : Cobordism Y₀ Y₁) (B : Cobordism Y₁ Y₂) (W : Cobordism Y₀ Y₂) : Prop :=
  ∃ (f : A.W → W.W) (g : B.W → W.W),
    ContMDiff (𝓑 n) (𝓑 n) ∞ f ∧ IsClosedEmbedding f ∧
      (∀ x, Function.Injective (mfderiv (𝓑 n) (𝓑 n) f x)) ∧
    ContMDiff (𝓑 n) (𝓑 n) ∞ g ∧ IsClosedEmbedding g ∧
      (∀ x, Function.Injective (mfderiv (𝓑 n) (𝓑 n) g x)) ∧
    A.orientation.IsPreservedBy W.orientation f ∧
    B.orientation.IsPreservedBy W.orientation g ∧ range f ∪ range g = univ ∧
    range f ∩ range g = range (f ∘ A.inclOut) ∧ f ∘ A.inclOut = g ∘ B.inclIn ∧
    f ∘ A.inclIn = W.inclIn ∧ g ∘ B.inclOut = W.inclOut

/-- `C` embeds in `ℝⁿ⁺²` as a row of `p` unit spheres with holes, the `i`-th one centred at
`3 i e₀`. Every hole is the part of a sphere inside an open ball centred at a point `q l` of that
sphere; all these balls have the same radius `ρ < 1 / 2`, and their closures are pairwise disjoint.
There are `a` holes, lying on the spheres `σ s`, whose rims form the incoming end, and `b` holes,
lying on the spheres `τ t`, whose rims form the outgoing end. For `p = 1` this is the punctured
sphere of the source, see `IsElementary`; larger `p` describes disjoint unions of them. -/
def IsPuncturedSpheres (C : Cobordism Y₀ Y₁) {p a b : ℕ}
    (σ : Fin a → Fin p) (τ : Fin b → Fin p) : Prop :=
  ∃ (g : C.W → EuclideanSpace ℝ (Fin (n + 2)))
    (q : Fin a ⊕ Fin b → EuclideanSpace ℝ (Fin (n + 2))) (ρ : ℝ),
    IsSmoothEmbedding (𝓑 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) ∞ g ∧ 0 < ρ ∧ ρ < 1 / 2 ∧
    (∀ l, ‖q l - EuclideanSpace.single 0 (3 * ((Sum.elim σ τ l : Fin p) : ℕ) : ℝ)‖ = 1) ∧
    (∀ l l', l ≠ l' → 2 * ρ < ‖q l - q l'‖) ∧
    range g = {x | (∃ i : Fin p, ‖x - EuclideanSpace.single 0 (3 * (i : ℕ) : ℝ)‖ = 1) ∧
      ∀ l, ρ ≤ ‖x - q l‖} ∧
    range (g ∘ C.inclIn) = {x | ∃ s, ‖x - q (.inl s)‖ = ρ ∧
      ‖x - EuclideanSpace.single 0 (3 * (σ s : ℕ) : ℝ)‖ = 1} ∧
    range (g ∘ C.inclOut) = {x | ∃ t, ‖x - q (.inr t)‖ = ρ ∧
      ‖x - EuclideanSpace.single 0 (3 * (τ t : ℕ) : ℝ)‖ = 1}

/-- Sawin's piece `M_s^t`: one `(n + 1)`-sphere with `s` incoming and `t` outgoing holes, which is
homeomorphic to a ball from which `s + t - 1` balls have been removed. Sawin only uses the pairs
`(2, 1)`, `(0, 1)`, `(1, 0)`, `(2, 0)` and `(0, 2)` for `(s, t)`, whereas the definition puts no
restriction on them. The sixth family on his list, consisting of cylinders over an arbitrary
connected `Σ` with a ball taken out, does not consist of punctured spheres and is not covered here;
`BordismB.IsCylinderMinusBall` deals with it. -/
def IsElementary (s t : ℕ) (C : Cobordism Y₀ Y₁) : Prop :=
  C.IsPuncturedSpheres (fun _ : Fin s => (0 : Fin 1)) (fun _ : Fin t => (0 : Fin 1))

/-- The relation `Diffeomorphic` on cobordisms from `Y₀` to `Y₁` is an equivalence relation, since
the diffeomorphisms it allows include the identities and are stable under inversion and
composition. -/
theorem diffeomorphic_equivalence : Equivalence (@Diffeomorphic n Y₀ Y₁) where
  refl C := by
    refine ⟨Diffeomorph.refl _ _ _, ?_, rfl, rfl⟩
    intro p β β' frame
    -- both frames agree, as the identity has identity differential
    obtain rfl : β' = β := Basis.eq_of_apply_eq fun i =>
      (frame i).trans (congrArg (fun D => D (β i)) (mfderiv_id (I := 𝓑 n) (x := p)))
    rfl
  symm {C C'} rel := by
    rcases rel with ⟨Ψ, hΨ, hin, hout⟩
    refine ⟨Ψ.symm, ?_, ?_, ?_⟩
    · intro p β β' frame
      -- differentiate `Ψ ∘ Ψ⁻¹ = id` to see that `Ψ` takes `β'` to `β`
      have cancel : ⇑Ψ ∘ ⇑Ψ.symm = id := funext Ψ.apply_symm_apply
      have chain := mfderiv_comp (I := 𝓑 n) (I' := 𝓑 n) (I'' := 𝓑 n) p
        (Ψ.mdifferentiable (by simp) _) (Ψ.symm.mdifferentiable (by simp) p)
      rw [cancel, mfderiv_id] at chain
      have sgn := hΨ (Ψ.symm p) β' β fun i =>
        ((congrArg (fun D => D (β i)) chain).trans
          (congrArg (mfderiv (𝓑 n) (𝓑 n) Ψ (Ψ.symm p)) (frame i).symm))
      rw [Ψ.apply_symm_apply] at sgn
      exact sgn.symm
    · rw [← hin]
      exact funext fun y => Ψ.symm_apply_apply (C.inclIn y)
    · rw [← hout]
      exact funext fun y => Ψ.symm_apply_apply (C.inclOut y)
  trans {C C' C''} rel rel' := by
    rcases rel with ⟨Ψ, hΨ, hin, hout⟩
    rcases rel' with ⟨Θ, hΘ, hin', hout'⟩
    refine ⟨Ψ.trans Θ, ?_, ?_, ?_⟩
    · intro p β β'' frame
      -- `Ψ` carries `β` to a frame `β'`, which `Θ` carries on to `β''`
      let β' := β.map (Ψ.mfderivToContinuousLinearEquiv (by simp) p).toLinearEquiv
      have sgn := hΨ p β β' fun _ => rfl
      have sgn' := hΘ (Ψ p) β' β'' fun i => by
        refine (frame i).trans ?_
        exact congrArg (fun D => D (β i))
          (mfderiv_comp (I := 𝓑 n) (I' := 𝓑 n) (I'' := 𝓑 n) p
            (Θ.mdifferentiable (by simp) (Ψ p)) (Ψ.mdifferentiable (by simp) p))
      exact sgn.trans sgn'
    · exact (congrArg (fun j => ⇑Θ ∘ j) hin).trans hin'
    · exact (congrArg (fun j => ⇑Θ ∘ j) hout).trans hout'

end Cobordism

variable (S T : ClosedOrientedManifold.{u} n)

/-- The morphisms `S → T` of the bordism category: cobordisms from `S` to `T`, where those related
by `Diffeomorphic` are identified. -/
def CobordismClass := Quot (@Cobordism.Diffeomorphic n S T)

variable {S T}

/-- The morphism `S → T` represented by the cobordism `C`. -/
def Cobordism.toClass (C : Cobordism S T) : CobordismClass S T :=
  Quot.mk _ C

/-- The dual of a morphism, obtained by applying `Cobordism.dual` to a representative. This is well
defined because a diffeomorphism that preserves orientations still does so once both of them have
been reversed. -/
def CobordismClass.dual (c : CobordismClass S T) : CobordismClass T S :=
  Quot.lift (fun C : Cobordism S T => C.dual.toClass) (by
    rintro C C' ⟨Ψ, hΨ, hin, hout⟩
    refine Quot.sound ⟨Ψ, ?_, hout, hin⟩
    intro p β β' frame
    have flip := not_congr (hΨ p β β' frame)
    exact (orientation_eq_neg_iff_ne β _).trans
      (flip.trans (orientation_eq_neg_iff_ne β' _).symm)) c

end ClosedOrientedManifold
