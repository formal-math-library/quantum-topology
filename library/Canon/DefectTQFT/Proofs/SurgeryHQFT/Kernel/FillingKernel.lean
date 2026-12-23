/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.Mark
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Kernel.Isotopy
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Kernel.UnionCollar

/-!
# The kernel of a system of filling values

An X-homeomorphism acts between two marks by transporting the first one and then crossing a
collared cylinder; a weighted X-cobordism acts by its collared map.  These maps are a kernel of a
theory on extended X-surfaces.

## Main definitions

* `DefectTQFT.SurgeryHQFT.FillingSystem.act`: an X-homeomorphism between two marks.
* `DefectTQFT.SurgeryHQFT.FillingSystem.toExtendedKernel`: the kernel.
-/

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology HQFT HQFT.StateSum

universe v w

noncomputable section

namespace DefectTQFT.SurgeryHQFT

namespace FillingSystem

variable {X : Type v} [TopologicalSpace X] {x : X} {K : Type w} [Field K]
  (Z : FillingSystem.{v, w} X x K) {M N L : ExtendedXSurface X x}

open Classical in
/-- The map of an X-homeomorphism between two marks: the transport followed by the collared map of
a cylinder, and zero if it is not admissible. -/
def act (f : M.toXManifold.XHomeomorph N.toXManifold) (m : Mark x M.toXManifold)
    (m' : Mark x N.toXManifold) : Z.Space M m →ₗ[K] Z.Space N m' :=
  if h : Z.free ∨ RespectsLagrangian M N f then
    Z.collar N (m.push f) m' ∘ₗ (Z.transport (Mark.pushIso f m) h).toLinearMap
  else 0

/-- An admissible X-homeomorphism acts by the transport and a collared cylinder. -/
theorem act_apply {f : M.toXManifold.XHomeomorph N.toXManifold}
    (h : Z.free ∨ RespectsLagrangian M N f) (m : Mark x M.toXManifold)
    (m' : Mark x N.toXManifold) (y : Z.Space M m) :
    Z.act f m m' y = Z.collar N (m.push f) m' (Z.transport (Mark.pushIso f m) h y) := by
  rw [act, dif_pos h]
  rfl

/-- Cylinders are followed by X-homeomorphisms. -/
theorem collar_transport {f : M.toXManifold.XHomeomorph N.toXManifold}
    (h : Z.free ∨ RespectsLagrangian M N f) {a b : Mark x M.toXManifold}
    {a' b' : Mark x N.toXManifold} (i : Mark.Iso f a a') (j : Mark.Iso f b b')
    (y : Z.Space M a) :
    Z.collar N a' b' (Z.transport i h y) = Z.transport j h (Z.collar M a b y) :=
  DFunLike.congr_fun (Z.collared_map (W := weightedCylinder M) (W' := weightedCylinder N)
    (XManifold.cylinderMap f) h h (Or.inr rfl) i j) y

/-- Cylinders compose. -/
theorem collar_collar (a b c : Mark x M.toXManifold) (y : Z.Space M a) :
    Z.collar M b c (Z.collar M a b y) = Z.collar M a c y :=
  DFunLike.congr_fun (Z.collar_comp_collar M a b c) y

/-- Transports commute with the idempotents. -/
theorem transport_idem_apply {f : M.toXManifold.XHomeomorph N.toXManifold}
    (h : Z.free ∨ RespectsLagrangian M N f) {m : Mark x M.toXManifold}
    {m' : Mark x N.toXManifold} (i : Mark.Iso f m m') (y : Z.Space M m) :
    Z.transport i h (Z.idem M m y) = Z.idem N m' (Z.transport i h y) :=
  DFunLike.congr_fun (Z.transport_idem i h) y

/-- An admissible X-homeomorphism may be computed through any image of the first mark. -/
theorem act_apply_of_iso {f : M.toXManifold.XHomeomorph N.toXManifold}
    (h : Z.free ∨ RespectsLagrangian M N f) {m : Mark x M.toXManifold}
    {m₁ : Mark x N.toXManifold} (i : Mark.Iso f m m₁) (m' : Mark x N.toXManifold)
    (y : Z.Space M m) :
    Z.act f m m' y = Z.collar N m₁ m' (Z.transport i h y) := by
  rw [Z.act_apply h, ← Z.collar_collar (m.push f) m₁ m',
    Z.collar_transport h (Mark.pushIso f m) i, Z.collar_self M m, Z.transport_idem_apply,
    ← Z.collar_self N m₁, Z.collar_collar]

/-- Between isomorphic marks an X-homeomorphism acts by the transport of the idempotent. -/
theorem act_iso {f : M.toXManifold.XHomeomorph N.toXManifold}
    (h : Z.free ∨ RespectsLagrangian M N f) {m : Mark x M.toXManifold}
    {m' : Mark x N.toXManifold} (i : Mark.Iso f m m') (y : Z.Space M m) :
    Z.act f m m' y = Z.transport i h (Z.idem M m y) := by
  rw [Z.act_apply_of_iso h i, Z.collar_self N m']
  exact (Z.transport_idem_apply h i y).symm

/-- The identity acts between a mark and itself by the idempotent. -/
theorem act_refl (m : Mark x M.toXManifold) :
    Z.act (XManifold.XHomeomorph.refl M.toXManifold) m m = Z.idem M m :=
  LinearMap.ext fun y => by
    rw [Z.act_iso (Z.admissible_refl M) (Mark.Iso.refl m), Z.transport_refl,
      LinearEquiv.refl_apply]

/-- Composites act by composites. -/
theorem act_comp (f : M.toXManifold.XHomeomorph N.toXManifold)
    (g : N.toXManifold.XHomeomorph L.toXManifold) (h : M.toXManifold.XHomeomorph L.toXManifold)
    (hh : ∀ a, h.toDiffeomorph a = g.toDiffeomorph (f.toDiffeomorph a))
    (hf : Z.free ∨ RespectsLagrangian M N f) (hg : Z.free ∨ RespectsLagrangian N L g)
    (m : Mark x M.toXManifold) (m' : Mark x N.toXManifold) (m'' : Mark x L.toXManifold) :
    Z.act h m m'' = Z.act g m' m'' ∘ₗ Z.act f m m' := by
  refine LinearMap.ext fun y => ?_
  let l : Mark.Iso h m ((m.push f).push g) :=
    ((Mark.pushIso f m).trans (Mark.pushIso g (m.push f))).ofEq fun a => hh a
  rw [LinearMap.comp_apply, Z.act_apply hg, Z.act_apply hf,
    ← Z.collar_transport hg (Mark.pushIso g (m.push f)) (Mark.pushIso g m'),
    Z.transport_transport hh _ _ l hf hg (Z.admissible_trans hf hg hh), Z.collar_collar,
    Z.act_apply_of_iso (Z.admissible_trans hf hg hh) l]

/-- Isotopic X-homeomorphisms act alike. -/
theorem act_isotopic (f g : M.toXManifold.XHomeomorph N.toXManifold) (hfg : f.Isotopic g)
    (hf : Z.free ∨ RespectsLagrangian M N f) (hg : Z.free ∨ RespectsLagrangian M N g)
    (m : Mark x M.toXManifold) (m' : Mark x N.toXManifold) : Z.act f m m' = Z.act g m m' := by
  refine LinearMap.ext fun y => ?_
  have h := DFunLike.congr_fun (Z.collar_comp_transport_of_isotopic f g hfg hf hg m) y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [Z.act_apply hf, Z.act_apply hg, ← Z.collar_collar (m.push f) (m.push g), h,
    Z.transport_idem_apply, ← Z.collar_self N (m.push g), Z.collar_collar]

/-- Collared maps that follow the transports follow the actions. -/
theorem collared_act {W W' : WeightedXCobordism X x}
    {e₀ : W.base₀.toXManifold.XHomeomorph W'.base₀.toXManifold}
    {e₁ : W.base₁.toXManifold.XHomeomorph W'.base₁.toXManifold}
    (h₀ : Z.free ∨ RespectsLagrangian W.base₀ W'.base₀ e₀)
    (h₁ : Z.free ∨ RespectsLagrangian W.base₁ W'.base₁ e₁)
    {a : Mark x W.base₀.toXManifold} {b : Mark x W.base₁.toXManifold}
    (H : Z.collared W' (a.push e₀) (b.push e₁) ∘ₗ
        (Z.transport (Mark.pushIso e₀ a) h₀).toLinearMap =
      (Z.transport (Mark.pushIso e₁ b) h₁).toLinearMap ∘ₗ Z.collared W a b)
    (a' : Mark x W'.base₀.toXManifold) (b' : Mark x W'.base₁.toXManifold) :
    Z.collared W' a' b' ∘ₗ Z.act e₀ a a' = Z.act e₁ b b' ∘ₗ Z.collared W a b := by
  refine LinearMap.ext fun y => ?_
  have hH := DFunLike.congr_fun H y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hH ⊢
  rw [Z.act_apply h₀, Z.act_apply h₁, ← hH, ← LinearMap.comp_apply (Z.collared W' a' b'),
    Z.collared_comp_collar, ← LinearMap.comp_apply (Z.collar _ _ b'), Z.collar_comp_collared]

/-- Collared maps follow homotopies of the map relative to the boundary. -/
theorem collared_homotopy (W : WeightedXCobordism X x) (g : C(W.toXCobordism.W, X))
    (g₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x)
    (g₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x)
    (hg : W.toXCobordism.charMap.HomotopicRel g ((𝓡∂ 3).boundary W.toXCobordism.W))
    (e₀ : W.base₀.toXManifold.XHomeomorph (withCharMap W g g₀ g₁).base₀.toXManifold)
    (e₁ : W.base₁.toXManifold.XHomeomorph (withCharMap W g g₀ g₁).base₁.toXManifold)
    (he₀ : ∀ m, e₀.toDiffeomorph m = m) (he₁ : ∀ m, e₁.toDiffeomorph m = m)
    (a : Mark x W.base₀.toXManifold) (b : Mark x W.base₁.toXManifold)
    (a' : Mark x (withCharMap W g g₀ g₁).base₀.toXManifold)
    (b' : Mark x (withCharMap W g g₀ g₁).base₁.toXManifold) :
    Z.collared (withCharMap W g g₀ g₁) a' b' ∘ₗ Z.act e₀ a a' =
      Z.act e₁ b b' ∘ₗ Z.collared W a b := by
  have h₀ : Z.free ∨ RespectsLagrangian W.base₀ (withCharMap W g g₀ g₁).base₀ e₀ :=
    Or.inr ((congrArg (fun φ : C(_, _) => Submodule.map (singularCohomologyB.map ℝ ℝ 1 φ)
      W.lagrangian₀) (ContinuousMap.ext he₀)).trans (respectsLagrangian_refl W.base₀))
  have h₁ : Z.free ∨ RespectsLagrangian W.base₁ (withCharMap W g g₀ g₁).base₁ e₁ :=
    Or.inr ((congrArg (fun φ : C(_, _) => Submodule.map (singularCohomologyB.map ℝ ℝ 1 φ)
      W.lagrangian₁) (ContinuousMap.ext he₁)).trans (respectsLagrangian_refl W.base₁))
  refine Z.collared_act h₀ h₁ ?_ a' b'
  obtain ⟨F⟩ := Z.nonempty_filling W a b
  obtain ⟨F', hF'⟩ := Z.value_holonomy W g g₀ g₁ (SameHolonomy.of_homotopicRel hg.symm) e₀ e₁
    he₀ he₁ h₀ h₁ (Mark.pushIso e₀ a) (Mark.pushIso e₁ b) F
  rw [Z.collared_eq F, Z.collared_eq F']
  exact hF'

/-- An X-homeomorphism of unions acts by the tensor product of its parts. -/
theorem act_union {M' N' L' : ExtendedXSurface X x}
    (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : Z.free ∨ IsDirectSum M N L D)
    (D' : M'.toXManifold.DisjointUnion N'.toXManifold L'.toXManifold)
    (hD' : Z.free ∨ IsDirectSum M' N' L' D') (f : M.toXManifold.XHomeomorph M'.toXManifold)
    (g : N.toXManifold.XHomeomorph N'.toXManifold) (h : L.toXManifold.XHomeomorph L'.toXManifold)
    (hi : ∀ a, h.toDiffeomorph (D.i a) = D'.i (f.toDiffeomorph a))
    (hj : ∀ b, h.toDiffeomorph (D.j b) = D'.j (g.toDiffeomorph b))
    (hf : Z.free ∨ RespectsLagrangian M M' f) (hg : Z.free ∨ RespectsLagrangian N N' g)
    (hh : Z.free ∨ RespectsLagrangian L L' h) (a : Mark x M.toXManifold)
    (b : Mark x N.toXManifold) (a' : Mark x M'.toXManifold) (b' : Mark x N'.toXManifold) :
    (Z.unionEquiv D' hD' a' b').toLinearMap ∘ₗ Z.act h (a.union D b) (a'.union D' b') =
      TensorProduct.map (Z.act f a a') (Z.act g b b') ∘ₗ
        (Z.unionEquiv D hD a b).toLinearMap := by
  refine LinearMap.ext fun y => ?_
  let l := Mark.Iso.union h hi hj (Mark.pushIso f a) (Mark.pushIso g b)
  have hf' : Z.act f a a' = Z.collar M' (a.push f) a' ∘ₗ
      (Z.transport (Mark.pushIso f a) hf).toLinearMap := LinearMap.ext (Z.act_apply hf a a')
  have hg' : Z.act g b b' = Z.collar N' (b.push g) b' ∘ₗ
      (Z.transport (Mark.pushIso g b) hg).toLinearMap := LinearMap.ext (Z.act_apply hg b b')
  rw [LinearMap.comp_apply, Z.act_apply_of_iso hh l, ← LinearMap.comp_apply, Z.collar_union D' hD',
    LinearMap.comp_apply, hf', hg', TensorProduct.map_comp]
  exact congrArg (TensorProduct.map (Z.collar M' (a.push f) a') (Z.collar N' (b.push g) b'))
    (DFunLike.congr_fun (Z.transport_union D hD D' hD' h hi hj (Mark.pushIso f a)
      (Mark.pushIso g b) hf hg hh) y)

/-- On empty surfaces every X-homeomorphism acts by the identity of the line. -/
theorem act_empty (hM : IsEmpty M.toXManifold.M) (hN : IsEmpty N.toXManifold.M)
    (f : M.toXManifold.XHomeomorph N.toXManifold) (m : Mark x M.toXManifold)
    (m' : Mark x N.toXManifold) (y : Z.Space M m) :
    Z.unit hN m' (Z.act f m m' y) = Z.unit hM m y := by
  have := hN
  let i : Mark.Iso f m m' :=
    ((Mark.pushIso f m).trans (Mark.isoOfIsEmpty (m.push f) m')).ofEq fun _ => rfl
  rw [Z.act_iso (Or.inr (respectsLagrangian_of_isEmpty hM f)) i, Z.unit_transport hM hN,
    Z.idem_empty hM, LinearMap.id_apply]

/-- Collared maps of composites, on arbitrary marks. -/
theorem collared_gluing {W₀ W₁ W : WeightedXCobordism X x}
    (f : W₀.base₁.toXManifold.XHomeomorph W₁.base₀.toXManifold)
    (G : HQFT.XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f)
    (h₀ : Z.free ∨ RespectsLagrangian W₀.base₀ W.base₀ G.base₀)
    (h₁ : Z.free ∨ RespectsLagrangian W₁.base₁ W.base₁ G.base₁)
    (hg : Z.free ∨ ∃ hf : RespectsLagrangian W₀.base₁ W₁.base₀ f,
      WeightedXCobordism.IsGluing W₀ W₁ W ⟨f, hf⟩ G)
    (a : Mark x W₀.base₀.toXManifold) (b : Mark x W₀.base₁.toXManifold)
    (c : Mark x W₁.base₀.toXManifold) (d : Mark x W₁.base₁.toXManifold)
    (a' : Mark x W.base₀.toXManifold) (d' : Mark x W.base₁.toXManifold) :
    Z.collared W a' d' ∘ₗ Z.act (M := W₀.base₀) (N := W.base₀) G.base₀ a a' =
      Z.act (M := W₁.base₁) (N := W.base₁) G.base₁ d d' ∘ₗ
        (Z.collared W₁ c d ∘ₗ (Z.act f b c ∘ₗ Z.collared W₀ a b)) := by
  have hf : Z.free ∨ RespectsLagrangian W₀.base₁ W₁.base₀ f := hg.imp_right Exists.fst
  let E₀ : W₀.base₀.toXManifold.XHomeomorph W.base₀.toXManifold := G.base₀
  let E₁ : W₁.base₁.toXManifold.XHomeomorph W.base₁.toXManifold := G.base₁
  refine LinearMap.ext fun y => ?_
  have hG := DFunLike.congr_fun (Z.collared_glue G h₀ h₁ hf hg (Mark.pushIso E₀ a)
    (Mark.pushIso f b) (Mark.pushIso E₁ d)) y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hG ⊢
  rw [Z.act_apply (f := E₀) h₀, Z.act_apply (f := E₁) h₁, Z.act_apply hf,
    ← LinearMap.comp_apply (Z.collared W a' d'), Z.collared_comp_collar,
    ← LinearMap.comp_apply (Z.collared W₁ c d), Z.collared_comp_collar, ← hG,
    ← LinearMap.comp_apply (Z.collar _ _ d'), Z.collar_comp_collared]

/-- A cylinder of weight zero acts as its identifications do. -/
theorem act_cylinder {W : WeightedXCobordism X x} (C : M.toXManifold.Cylinder W.toXCobordism)
    (h₀ : Z.free ∨ RespectsLagrangian M W.base₀ C.base₀)
    (h₁ : Z.free ∨ RespectsLagrangian M W.base₁ C.base₁) (hw : Z.free ∨ W.weight = 0)
    (m : Mark x M.toXManifold) (a : Mark x W.base₀.toXManifold)
    (b : Mark x W.base₁.toXManifold) :
    Z.collared W a b ∘ₗ Z.act (N := W.base₀) C.base₀ m a = Z.act (N := W.base₁) C.base₁ m b := by
  let E₀ : M.toXManifold.XHomeomorph W.base₀.toXManifold := C.base₀
  let E₁ : M.toXManifold.XHomeomorph W.base₁.toXManifold := C.base₁
  refine LinearMap.ext fun y => ?_
  have hC : Z.collared W (m.push E₀) (m.push E₁) (Z.transport (Mark.pushIso E₀ m) h₀ y) =
      Z.transport (Mark.pushIso E₁ m) h₁ (Z.idem M m y) :=
    DFunLike.congr_fun (Z.collared_of_cylinder C h₀ h₁ hw m) y
  rw [LinearMap.comp_apply, Z.act_apply (f := E₀) h₀, Z.act_apply (f := E₁) h₁,
    ← LinearMap.comp_apply (Z.collared W a b), Z.collared_comp_collar,
    ← Z.collar_comp_collared W _ (m.push E₁) b, LinearMap.comp_apply, hC,
    Z.transport_idem_apply, ← Z.collar_self W.base₁ (m.push E₁), Z.collar_collar]

/-- The kernel of a system of filling values. -/
def toExtendedKernel : ExtendedKernel.{v, w, v} X x K where
  free := Z.free
  Mark M := Mark x M.toXManifold
  nonempty M := nonempty_mark M.toXManifold
  Space {M} m := Z.Space M m
  group {M} m := Z.group M m
  module {M} m := Z.module M m
  finite {M} m := Z.finite M m
  act f m m' := Z.act f m m'
  act_comp f g h hh hf hg := Z.act_comp f g h hh hf hg
  act_isotopic f g hfg hf hg := Z.act_isotopic f g hfg hf hg
  union D _ a b := a.union D b
  unionEquiv D hD a b := Z.unionEquiv D hD a b
  act_union := fun D hD D' hD' f g h hi hj hf hg hh a b a' b' =>
    Z.act_union D hD D' hD' f g h hi hj hf hg hh a b a' b'
  act_swap {M N L} D hD D' hD' hi hj a b y := by
    rw [Z.act_iso (Z.admissible_refl L) (Mark.unionSwap D D' a b hi hj),
      Z.transport_unionSwap D hD D' hD' hi hj a b, Z.act_refl]
  act_assoc {M N P MN NP L} D₁ hD₁ D₂ hD₂ E₁ hE₁ E₂ hE₂ h₁ h₂ h₃ a b c y := by
    rw [Z.act_iso (Z.admissible_refl L) (Mark.unionAssoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ a b c),
      Z.transport_unionAssoc D₁ hD₁ D₂ hD₂ E₁ hE₁ E₂ hE₂ h₁ h₂ h₃ a b c, Z.act_refl]
  unit h m := Z.unit h m
  act_empty := fun hM hN f m m' y => Z.act_empty hM hN f m m' y
  act_union_empty {M N L} D hD hN e he h a b y := by
    have := hN
    rw [Z.act_iso h (Mark.unionEmpty D e he a b), Z.transport_unionEmpty D hD e he h a b,
      Z.act_refl]
  mat W a b := Z.collared W a b
  mat_natural {W W'} F h₀ h₁ hw a b a' b' :=
    Z.collared_act (W := W) (W' := W') h₀ h₁
      (Z.collared_map F h₀ h₁ hw (Mark.pushIso F.base₀ a) (Mark.pushIso F.base₁ b)) a' b'
  mat_union := fun D h₀ h₁ hw a₁ b₁ a₂ b₂ => Z.collared_union D h₀ h₁ hw a₁ b₁ a₂ b₂
  mat_gluing := fun f G h₀ h₁ hg a b c d a' d' =>
    Z.collared_gluing f G h₀ h₁ hg a b c d a' d'
  mat_cylinder := fun C h₀ h₁ hw m a b => Z.act_cylinder C h₀ h₁ hw m a b
  mat_homotopy := fun W g g₀ g₁ hg e₀ e₁ he₀ he₁ a b a' b' =>
    Z.collared_homotopy W g g₀ g₁ hg e₀ e₁ he₀ he₁ a b a' b'

end FillingSystem

end DefectTQFT.SurgeryHQFT

end
