/-
The box of a tangle in the three-sphere.
-/
import Canon.Lemmas.Tangle.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.PlanarDiffeomorphism
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Tangle.StringLinkClosure

/-!
# The box of a tangle in the three-sphere

The coordinates of tangles are read in space in their order and then in the three-sphere, so the
outside of a box is the outside of a ball.  A diffeomorphism of space with compact support extends
to the sphere and preserves its orientation.

## Main definitions and results

* `FiniteTypeFoundations.RelativeKirby.spaceEquiv`, `boxSphere`, `boxExterior`, `readBox`
* `FiniteTypeFoundations.RelativeKirby.exists_sphereDiffeomorph_of_support`
-/

open Set Filter Topology
open Canon (SphereThree toSphereThree ofSphereThree IsOrientationPreserving ManifoldOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The coordinates of tangles as a linear identification with space. -/
def spaceEquiv : (ℝ × ℝ × ℝ) ≃L[ℝ] E :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := TangleB.toSpace
      invFun := fun v => (v 0, v 1, v 2)
      map_add' := fun x y => by ext j; fin_cases j <;> simp [TangleB.toSpace]
      map_smul' := fun r x => by ext j; fin_cases j <;> simp [TangleB.toSpace]
      left_inv := fun x => by simp [TangleB.toSpace]
      right_inv := fun v => by ext j; fin_cases j <;> simp [TangleB.toSpace] }

/-- The coordinates are read in their order. -/
theorem spaceEquiv_apply (p : ℝ × ℝ × ℝ) : spaceEquiv p = TangleB.toSpace p := rfl

/-- A point of the coordinates of tangles seen in the sphere. -/
def boxSphere (p : ℝ × ℝ × ℝ) : SphereThree := toSphereThree (spaceEquiv p)

/-- What the sphere keeps outside the open box. -/
def boxExterior (w h : ℝ) : Set SphereThree := (boxSphere '' TangleB.openBox w h)ᶜ

/-- Space read in the box through a diffeomorphism of the sphere. -/
def readBox (A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (x : E) : ℝ × ℝ × ℝ :=
  spaceEquiv.symm (ofSphereThree (A.symm (toSphereThree x)))

/-- The coordinates are smoothly and openly embedded in the sphere. -/
theorem boxSphere_spec (p : ℝ × ℝ × ℝ) :
    Function.Injective boxSphere ∧ IsOpenMap boxSphere ∧ Continuous boxSphere ∧
      boxSphere p ≠ SphereThree.northPole :=
  ⟨Canon.toSphereThree_injective.comp spaceEquiv.injective,
    Canon.isOpenEmbedding_toSphereThree.isOpenMap.comp spaceEquiv.toHomeomorph.isOpenMap,
    Canon.continuous_toSphereThree.comp spaceEquiv.continuous,
    Canon.toSphereThree_ne_northPole _⟩

/-- The exterior of the box is compact and holds the point at infinity. -/
theorem isCompact_boxExterior (w h : ℝ) :
    IsCompact (boxExterior w h) ∧ SphereThree.northPole ∈ boxExterior w h := by
  refine ⟨(((boxSphere_spec 0).2.1 _ ?_).isClosed_compl).isCompact, fun ⟨p, _, hp⟩ =>
    (boxSphere_spec p).2.2.2 hp⟩
  rw [← TangleB.interior_closedBox]
  exact isOpen_interior

/-- Reading is the inverse of the parametrisation carried by the diffeomorphism. -/
theorem readBox_of_eq {A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {x : E} {p : ℝ × ℝ × ℝ}
    (h : A (boxSphere p) = toSphereThree x) : readBox A x = p := by
  rw [readBox, ← h, Diffeomorph.symm_apply_apply, boxSphere, Canon.ofSphereThree_toSphereThree,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Away from the image of the point at infinity reading is smooth and inverse to the
parametrisation carried by the diffeomorphism. -/
theorem readBox_spec {A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {x : E}
    (hx : A SphereThree.northPole ≠ toSphereThree x) :
    A (boxSphere (readBox A x)) = toSphereThree x ∧ ContDiffAt ℝ ∞ (readBox A) x := by
  have hne : A.symm (toSphereThree x) ≠ SphereThree.northPole := fun e =>
    hx (by rw [← e, Diffeomorph.apply_symm_apply])
  refine ⟨by rw [readBox, boxSphere, ContinuousLinearEquiv.apply_symm_apply,
    Canon.toSphereThree_ofSphereThree hne, Diffeomorph.apply_symm_apply], ?_⟩
  have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ofSphereThree ∘ A.symm ∘ toSphereThree) x :=
    (Canon.isLocalDiffeomorphAt_ofSphereThree hne).1.contMDiffAt.comp x
      (A.symm.contMDiff.comp Canon.contMDiff_toSphereThree).contMDiffAt
  exact spaceEquiv.symm.contDiff.contDiffAt.comp x (contMDiffAt_iff_contDiffAt.1 h)

/-- A diffeomorphism of space with compact support extends to the sphere and preserves its
orientation. -/
theorem exists_sphereDiffeomorph_of_support (h : E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E) {K : Set E} (hK : IsCompact K)
    (hfix : ∀ x ∉ K, h x = x) :
    ∃ H : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) H ∧
      (∀ x, H (toSphereThree x) = toSphereThree (h x)) ∧
      ∀ᶠ q in 𝓝 SphereThree.northPole, H q = q := by
  classical
  have hfix' : ∀ x ∉ K, h.symm x = x := fun x hx =>
    (congrArg h.symm (hfix x hx)).symm.trans (h.symm_apply_apply x)
  let ext (f : E → E) (q : SphereThree) : SphereThree :=
    if q = SphereThree.northPole then q else toSphereThree (f (ofSphereThree q))
  have hto : ∀ (f : E → E) x, ext f (toSphereThree x) = toSphereThree (f x) := fun f x => by
    simp [ext, Canon.toSphereThree_ne_northPole, Canon.ofSphereThree_toSphereThree]
  have hnear : ∀ f : E → E, (∀ x ∉ K, f x = x) →
      ∀ᶠ q in 𝓝 SphereThree.northPole, ext f q = q := fun f hf => by
    filter_upwards [(hK.image Canon.continuous_toSphereThree).isClosed.isOpen_compl.mem_nhds
      fun ⟨x, _, hx⟩ => Canon.toSphereThree_ne_northPole x hx] with q hq
    by_cases hqN : q = SphereThree.northPole
    · simp [ext, hqN]
    · rw [← Canon.toSphereThree_ofSphereThree hqN, hto,
        hf _ fun hm => hq ⟨_, hm, Canon.toSphereThree_ofSphereThree hqN⟩]
  have hinv : ∀ f g : E → E, (∀ x, g (f x) = x) → ∀ q, ext g (ext f q) = q := fun f g e q => by
    by_cases hqN : q = SphereThree.northPole
    · simp [ext, hqN]
    · rw [← Canon.toSphereThree_ofSphereThree hqN, hto, hto, e]
  have hsm : ∀ f : E → E, ContDiff ℝ ∞ f → (∀ x ∉ K, f x = x) →
      ContMDiff (𝓡 3) (𝓡 3) ∞ (ext f) := fun f hf hff q => by
    by_cases hqN : q = SphereThree.northPole
    · exact contMDiffAt_id.congr_of_eventuallyEq (hqN ▸ hnear f hff)
    · refine ((Canon.contMDiff_toSphereThree.comp hf.contMDiff).contMDiffAt.comp q
        (Canon.isLocalDiffeomorphAt_ofSphereThree hqN).1.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hqN] with z hz
      exact if_neg hz
  let H : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree :=
    { toFun := ext h, invFun := ext h.symm
      left_inv := hinv _ _ h.symm_apply_apply
      right_inv := hinv _ _ h.apply_symm_apply
      contMDiff_toFun := hsm _ h.contDiff hfix
      contMDiff_invFun := hsm _ h.symm.contDiff hfix' }
  refine ⟨H, fun q => ?_, hto h, hnear h hfix⟩
  have : PreconnectedSpace SphereThree := Subtype.preconnectedSpace
    (isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) (0 : EuclideanSpace ℝ (Fin 4))
      zero_le_one).isConnected.isPreconnected
  exact ((Canon.preservesOrientationAt_id SphereThree.northPole).congr (f' := H)
      (hnear h hfix)).of_isPreconnected (s := univ) isPreconnected_univ
    (fun p _ => (H.contMDiff.of_le (by simp)).contMDiffAt)
    (fun p _ => Canon.bijective_differential (H.isLocalDiffeomorph p) (by simp)) (mem_univ _)
    (mem_univ q)

end FiniteTypeFoundations.RelativeKirby

end
