/-
The laws of the composition of extended morphisms of extended surfaces.
-/
import Canon.Bordism.ExtendedMorphism
import Canon.Lemmas.Bordism.Oriented.Double.DiffeoCat
import Canon.Lemmas.LinearAlgebra.WallTripleIndexCocycle
import Canon.Lemmas.LinearAlgebra.WallTripleIndexRepeated
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite

/-!
# The laws of the composition of extended morphisms

An extended morphism of extended surfaces is an isotopy class of orientation-preserving
diffeomorphisms together with an integer, and `BordismB.ExtendedMorphism.comp` composes the classes
and adds the integers up to Wall's triple index of three Lagrangian subspaces of the first
cohomology of the last surface.  This file shows that the extended morphisms, with this composition,
are the morphisms of a groupoid: the composition is associative, the class of the identity with the
integer `0` is a unit on both sides, and the inverse class with the opposite integer is an inverse
on both sides.

The unit and the inverses need no correction, because Wall's triple index `σ(A, B, C)` vanishes
as soon as two of the three subspaces agree.  For three composable morphisms `f`, `g`, `h` the
two composites have the integers

`σ(B, C, D) + σ(A, B, D)` and `σ(A, B, C) + σ(A, C, D)`

more than the sum of the three integers, where `A = (h g f)_* L₁`, `B = (h g)_* L₂`,
`C = h_* L₃` and `D = L₄` are four Lagrangian subspaces of the first cohomology of the last
surface; here `σ(A, B, C)` is the triple index of the third surface, carried to the last one
by `h`.  The two agree by the cocycle identity of the triple index, which holds for Lagrangian
subspaces of a real vector space of finite dimension with an alternating form.

## Main definitions

* `BordismB.ClosedOrientedManifold.IsotopyClass.id M`, `IsotopyClass.inv c`: the class of the
  identity `OrientedDiffeo.refl M` and the inverse of an isotopy class, the class of the inverses
  `OrientedDiffeo.symm f` of its diffeomorphisms.
* `FurtherNotions.MarkedExtendedSurface.MarkedClass.id Y`, `MarkedClass.inv c`: the same for the
  classes of marked diffeomorphisms.
* `BordismB.ExtendedMorphism.id Y`: the identity `(id, 0)` of an extended surface;
  `BordismB.ExtendedMorphism.inv f`: the inverse `(f⁻¹, -n)` of an extended morphism `(f, n)`.

## Main results

* `BordismB.ClosedOrientedManifold.IsotopyClass.assoc`, `id_comp`, `comp_id`, `inv_comp`,
  `comp_inv`: the isotopy classes are the morphisms of a groupoid; the same for `MarkedClass`.
* `BordismB.ExtendedSurface.wallIndex_cocycle`, `wallIndex_eq_wallIndex_push`: the cocycle
  identity of Wall's triple index of an extended surface, and its invariance.
* `BordismB.ExtendedMorphism.assoc`, `id_comp`, `comp_id`, `inv_comp`, `comp_inv`: the laws of
  the composition of extended morphisms.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace BordismB

namespace ClosedOrientedManifold

variable {n : ℕ} {M N P Q : ClosedOrientedManifold n}

/-! ### Inverses of isotopic diffeomorphisms -/

/-- The inverses of two isotopic diffeomorphisms are isotopic.  If `F` is an isotopy from `f`
to `g`, the diffeomorphisms `f⁻¹ ∘ F (1 - t) ∘ g⁻¹` form an isotopy from `f⁻¹` to `g⁻¹`. -/
theorem OrientedDiffeo.Isotopic.inv {f g : OrientedDiffeo M N} (h : f.Isotopic g) :
    f.symm.Isotopic g.symm := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × N.carrier => 1 - p.1) :=
    ((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst
  refine ⟨fun t => (F 1).symm.trans ((F (1 - t)).trans (F 0).symm),
    (F 0).1.symm.contMDiff.comp (hF.comp (h₁.prodMk ((F 1).1.symm.contMDiff.comp contMDiff_snd))),
    OrientedDiffeo.ext fun y => ?_, OrientedDiffeo.ext fun y => ?_⟩
  · change (F 0).1.symm ((F (1 - 0)).1 ((F 1).1.symm y)) = (F 0).1.symm y
    rw [sub_zero, (F 1).1.apply_symm_apply]
  · change (F 0).1.symm ((F (1 - 1)).1 ((F 1).1.symm y)) = (F 1).1.symm y
    rw [sub_self, (F 0).1.symm_apply_apply]

/-- The pull-back of first cohomology classes along an oriented diffeomorphism is bijective:
the pull-back along the inverse diffeomorphism is its inverse. -/
theorem OrientedDiffeo.map_bijective (f : OrientedDiffeo M N) :
    Function.Bijective (singularCohomologyB.map ℝ ℝ 1
      (⟨f.toFun, f.1.continuous⟩ : C(M.carrier, N.carrier))) := by
  have h₁ : (⟨f.toFun, f.1.continuous⟩ : C(M.carrier, N.carrier)).comp
      (⟨f.1.symm, f.1.symm.continuous⟩ : C(N.carrier, M.carrier)) = ContinuousMap.id N.carrier :=
    ContinuousMap.ext f.1.apply_symm_apply
  have h₂ : (⟨f.1.symm, f.1.symm.continuous⟩ : C(N.carrier, M.carrier)).comp
      (⟨f.toFun, f.1.continuous⟩ : C(M.carrier, N.carrier)) = ContinuousMap.id M.carrier :=
    ContinuousMap.ext f.1.symm_apply_apply
  refine ⟨Function.LeftInverse.injective
    (g := singularCohomologyB.map ℝ ℝ 1 ⟨f.1.symm, f.1.symm.continuous⟩) fun c => ?_, fun c =>
    ⟨singularCohomologyB.map ℝ ℝ 1 ⟨f.1.symm, f.1.symm.continuous⟩ c, ?_⟩⟩
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h₁, singularCohomologyB.map_id,
      LinearMap.id_apply]
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h₂, singularCohomologyB.map_id,
      LinearMap.id_apply]

/-! ### The groupoid of isotopy classes -/

namespace IsotopyClass

/-- The isotopy class of the identity of a closed oriented manifold. -/
protected def id (M : ClosedOrientedManifold n) : IsotopyClass M M :=
  IsotopyClass.mk (OrientedDiffeo.refl M)

/-- The inverse of an isotopy class of oriented diffeomorphisms: the class of the inverse of a
diffeomorphism of the class. -/
protected def inv (c : IsotopyClass M N) : IsotopyClass N M :=
  Quot.map OrientedDiffeo.symm (fun _ _ h => h.inv) c

/-- The inverse of the class of an oriented diffeomorphism is the class of its inverse. -/
theorem inv_mk (f : OrientedDiffeo M N) : (IsotopyClass.mk f).inv = IsotopyClass.mk f.symm :=
  rfl

/-- The composition of isotopy classes is associative. -/
theorem assoc (e : IsotopyClass P Q) (d : IsotopyClass N P) (c : IsotopyClass M N) :
    (e.comp d).comp c = e.comp (d.comp c) := by
  induction e using Quot.ind with | mk h => ?_
  induction d using Quot.ind with | mk g => ?_
  induction c using Quot.ind with | mk f => ?_
  exact congrArg IsotopyClass.mk (OrientedDiffeo.ext fun _ => rfl)

/-- The class of the identity is a left unit for the composition of isotopy classes. -/
theorem id_comp (c : IsotopyClass M N) : (IsotopyClass.id N).comp c = c := by
  induction c using Quot.ind with | mk f => ?_
  exact congrArg IsotopyClass.mk (OrientedDiffeo.ext fun _ => rfl)

/-- The class of the identity is a right unit for the composition of isotopy classes. -/
theorem comp_id (c : IsotopyClass M N) : c.comp (IsotopyClass.id M) = c := by
  induction c using Quot.ind with | mk f => ?_
  exact congrArg IsotopyClass.mk (OrientedDiffeo.ext fun _ => rfl)

/-- The inverse class composed with a class is the class of the identity of the source. -/
theorem inv_comp (c : IsotopyClass M N) : c.inv.comp c = IsotopyClass.id M := by
  induction c using Quot.ind with | mk f => ?_
  exact congrArg IsotopyClass.mk (OrientedDiffeo.ext fun x => f.1.symm_apply_apply x)

/-- A class composed with its inverse class is the class of the identity of the target. -/
theorem comp_inv (c : IsotopyClass M N) : c.comp c.inv = IsotopyClass.id N := by
  induction c using Quot.ind with | mk f => ?_
  exact congrArg IsotopyClass.mk (OrientedDiffeo.ext fun x => f.1.apply_symm_apply x)

/-- A composite class carries a subspace of the first cohomology as the two classes do one
after the other: `(d ∘ c)_* L = d_* (c_* L)`. -/
theorem comp_push (d : IsotopyClass N P) (c : IsotopyClass M N)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    (d.comp c).push L = d.push (c.push L) := by
  induction d using Quot.ind with | mk g => ?_
  induction c using Quot.ind with | mk f => ?_
  change L.comap (singularCohomologyB.map ℝ ℝ 1
    ((⟨g.toFun, g.1.continuous⟩ : C(N.carrier, P.carrier)).comp
      (⟨f.toFun, f.1.continuous⟩ : C(M.carrier, N.carrier)))) = _
  rw [singularCohomologyB.map_comp, Submodule.comap_comp]
  rfl

/-- The class of the identity carries every subspace of the first cohomology to itself. -/
theorem id_push (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    (IsotopyClass.id M).push L = L := by
  change L.comap (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id M.carrier)) = L
  rw [singularCohomologyB.map_id, Submodule.comap_id]

end IsotopyClass

end ClosedOrientedManifold

open ClosedOrientedManifold

/-! ### Wall's triple index of an extended surface -/

namespace ExtendedSurface

/-- Wall's triple index of an extended surface depends only on the three subspaces. -/
theorem wallIndex_congr (Y : ExtendedSurface)
    {A A' B B' C C' : Submodule ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1)}
    (eA : A = A') (eB : B = B') (eC : C = C')
    (hA : ∀ a ∈ A, ∀ b ∈ A, Y.intersectionForm a b = 0)
    (hB : ∀ a ∈ B, ∀ b ∈ B, Y.intersectionForm a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, Y.intersectionForm a b = 0)
    (hA' : ∀ a ∈ A', ∀ b ∈ A', Y.intersectionForm a b = 0)
    (hB' : ∀ a ∈ B', ∀ b ∈ B', Y.intersectionForm a b = 0)
    (hC' : ∀ a ∈ C', ∀ b ∈ C', Y.intersectionForm a b = 0) :
    Y.wallIndex A B C hA hB hC = Y.wallIndex A' B' C' hA' hB' hC' := by
  subst eA eB eC
  rfl

/-- Wall's triple index of an extended surface vanishes when the first two subspaces agree. -/
theorem wallIndex_self_left (Y : ExtendedSurface)
    {A C : Submodule ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, Y.intersectionForm a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, Y.intersectionForm a b = 0) : Y.wallIndex A A C hA hA hC = 0 :=
  LinearMap.BilinForm.wallTripleIndex_self_left _ _

/-- Wall's triple index of an extended surface vanishes when the last two subspaces agree. -/
theorem wallIndex_self_right (Y : ExtendedSurface)
    {A B : Submodule ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, Y.intersectionForm a b = 0)
    (hB : ∀ a ∈ B, ∀ b ∈ B, Y.intersectionForm a b = 0) : Y.wallIndex A B B hA hB hB = 0 :=
  LinearMap.BilinForm.wallTripleIndex_self_right _ _

/-- Wall's triple index of an extended surface vanishes when the first and the last subspace
agree. -/
theorem wallIndex_self_outer (Y : ExtendedSurface)
    {A B : Submodule ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, Y.intersectionForm a b = 0)
    (hB : ∀ a ∈ B, ∀ b ∈ B, Y.intersectionForm a b = 0) : Y.wallIndex A B A hA hB hA = 0 :=
  LinearMap.BilinForm.wallTripleIndex_self_outer _ _

/-- The Lagrangian subspace of an extended surface is a Lagrangian subspace for its
intersection form. -/
theorem isLagrangianB_intersectionForm (Y : ExtendedSurface) :
    Y.intersectionForm.IsLagrangianB Y.lagrangian := by
  obtain ⟨β, hβ, hL⟩ := Y.isLagrangian
  rwa [Y.isIntersectionForm_intersectionForm.eq hβ]

/-- The subspace onto which an isotopy class carries the Lagrangian subspace of an extended
surface `Y` is a Lagrangian subspace for the intersection form of the target `Y'`: the
pull-back along a diffeomorphism of the class is a linear isomorphism which preserves the
intersection forms. -/
theorem isLagrangianB_intersectionForm_push (Y' : ExtendedSurface) {Y : ExtendedSurface}
    (c : IsotopyClass Y.surface Y'.surface) :
    Y'.intersectionForm.IsLagrangianB (c.push Y.lagrangian) := by
  refine ⟨Y'.intersectionForm_push_apply_eq_zero c, ?_⟩
  induction c using Quot.ind with | mk f => ?_
  intro L' hL' hiso a ha
  refine Y.isLagrangianB_intersectionForm.2
    (L'.map (singularCohomologyB.map ℝ ℝ 1 ⟨f.toFun, f.1.continuous⟩)) (fun x hx => ?_) ?_
    ⟨a, ha, rfl⟩
  · obtain ⟨y, rfl⟩ := (OrientedDiffeo.map_bijective f).2 x
    exact ⟨y, hL' hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (Y.isIntersectionForm_intersectionForm.apply_map_map
      Y'.isIntersectionForm_intersectionForm f.1 f.2 x y).trans (hiso x hx y hy)

/-- **The cocycle identity of Wall's triple index of an extended surface**: for four Lagrangian
subspaces `A`, `B`, `C`, `D` of the first cohomology,
`σ(B, C, D) - σ(A, C, D) + σ(A, B, D) - σ(A, B, C) = 0`.  The first cohomology of a closed
surface has finite dimension and its intersection form is alternating. -/
theorem wallIndex_cocycle (Y : ExtendedSurface)
    {A B C D : Submodule ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1)}
    (LA : Y.intersectionForm.IsLagrangianB A) (LB : Y.intersectionForm.IsLagrangianB B)
    (LC : Y.intersectionForm.IsLagrangianB C) (LD : Y.intersectionForm.IsLagrangianB D) :
    Y.wallIndex B C D LB.1 LC.1 LD.1 - Y.wallIndex A C D LA.1 LC.1 LD.1 +
      Y.wallIndex A B D LA.1 LB.1 LD.1 - Y.wallIndex A B C LA.1 LB.1 LC.1 = 0 :=
  have : FiniteDimensional ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) Y.surface.carrier
  LinearMap.BilinForm.wallTripleIndex_cocycle Y.isIntersectionForm_intersectionForm.isAlt
    LA LB LC LD _ _ _ _

/-- **Wall's triple index is carried by isotopy classes**: the triple index of three subspaces
of the first cohomology of an extended surface `Y` is the triple index, on the extended surface
`Y'`, of the three subspaces onto which a class of orientation-preserving diffeomorphisms from
`Y` to `Y'` carries them. -/
theorem wallIndex_eq_wallIndex_push (Y' : ExtendedSurface) {Y : ExtendedSurface}
    (c : IsotopyClass Y.surface Y'.surface)
    {A B C : Submodule ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, Y.intersectionForm a b = 0)
    (hB : ∀ a ∈ B, ∀ b ∈ B, Y.intersectionForm a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, Y.intersectionForm a b = 0)
    (hA' : ∀ a ∈ c.push A, ∀ b ∈ c.push A, Y'.intersectionForm a b = 0)
    (hB' : ∀ a ∈ c.push B, ∀ b ∈ c.push B, Y'.intersectionForm a b = 0)
    (hC' : ∀ a ∈ c.push C, ∀ b ∈ c.push C, Y'.intersectionForm a b = 0) :
    Y.wallIndex A B C hA hB hC = Y'.wallIndex (c.push A) (c.push B) (c.push C) hA' hB' hC' := by
  induction c using Quot.ind with | mk f => ?_
  exact (LinearMap.BilinForm.wallTripleIndex_comap _ (OrientedDiffeo.map_bijective f)
    (Y.isIntersectionForm_intersectionForm.apply_map_map
      Y'.isIntersectionForm_intersectionForm f.1 f.2) hA hB hC hA' hB' hC').symm

end ExtendedSurface

end BordismB

/-! ### The groupoid of isotopy classes of surfaces with marked points -/

namespace FurtherNotions.MarkedExtendedSurface

open BordismB BordismB.ClosedOrientedManifold

variable {Y₁ Y₂ Y₃ Y₄ : MarkedExtendedSurface}

/-- The identity is marked. -/
theorem isMarkedDiffeo_refl (Y : MarkedExtendedSurface) :
    IsMarkedDiffeo Y Y (OrientedDiffeo.refl Y.surface).1 := by
  refine isMarkedDiffeo_iff.2
    ⟨(OrientedDiffeo.refl Y.surface).2, fun _ h => h, fun p => ⟨p.2, rfl, ?_⟩⟩
  change Y.ray p = _
  induction Y.ray p using Module.Ray.ind with | h v hv => ?_
  rw [Module.Ray.map_apply]
  congr 1
  change v = mfderiv (𝓡 2) (𝓡 2) id (p : Y.surface.carrier) v
  rw [mfderiv_id]
  rfl

/-- The inverse of a marked diffeomorphism is marked. -/
theorem IsMarkedDiffeo.symm {f : Y₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y₂.surface.carrier}
    (h : IsMarkedDiffeo Y₁ Y₂ f) : IsMarkedDiffeo Y₂ Y₁ f.symm := by
  rw [isMarkedDiffeo_iff] at h ⊢
  refine ⟨h.1.diffeomorph_symm, fun p hp => (h.2.2 ⟨p, hp⟩).1, fun ⟨q, hq⟩ => ⟨h.2.1 q hq, ?_⟩⟩
  obtain ⟨x, rfl⟩ : ∃ x, f x = q := ⟨f.symm q, f.apply_symm_apply q⟩
  have key : ∀ (y : Y₁.surface.carrier) (hy : y ∈ Y₁.points), y = x → ∃ hx : x ∈ Y₁.points,
      Y₁.colour ⟨y, hy⟩ = Y₁.colour ⟨x, hx⟩ ∧
        (Y₁.ray ⟨y, hy⟩ : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) = Y₁.ray ⟨x, hx⟩ := by
    rintro y hy rfl
    exact ⟨hy, rfl, rfl⟩
  obtain ⟨hx, hc', hr'⟩ := key _ (h.2.1 _ hq) (f.symm_apply_apply x)
  obtain ⟨hp, hc, hr⟩ := h.2.2 ⟨x, hx⟩
  refine ⟨hc'.trans hc.symm, hr'.trans ?_⟩
  rw [hr]
  induction Y₁.ray ⟨x, hx⟩ using Module.Ray.ind with | h v hv => ?_
  simp only [Module.Ray.map_apply]
  congr 1
  have h₁ := mfderiv_comp_apply (x := x) (f.symm.mdifferentiable (by simp) (f x))
    (f.mdifferentiable (by simp) x) v
  rw [show (f.symm : Y₂.surface.carrier → Y₁.surface.carrier) ∘ f = id from
    funext fun x => f.symm_apply_apply x, mfderiv_id] at h₁
  exact h₁

/-- The identity, as a marked diffeomorphism. -/
def MarkedDiffeo.refl (Y : MarkedExtendedSurface) : MarkedDiffeo Y Y :=
  ⟨_, isMarkedDiffeo_refl Y⟩

/-- The inverse of a marked diffeomorphism. -/
def MarkedDiffeo.symm (f : MarkedDiffeo Y₁ Y₂) : MarkedDiffeo Y₂ Y₁ :=
  ⟨f.1.symm, f.2.symm⟩

/-- Marked diffeomorphisms with the same values are equal. -/
theorem MarkedDiffeo.ext {f g : MarkedDiffeo Y₁ Y₂} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (Diffeomorph.ext h)

/-- The inverses of two isotopic diffeomorphisms are isotopic. -/
theorem MarkedDiffeo.Isotopic.inv {f g : MarkedDiffeo Y₁ Y₂} (h : f.Isotopic g) :
    f.symm.Isotopic g.symm := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Y₂.surface.carrier => 1 - p.1) :=
    ((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst
  refine ⟨fun t => (F 1).symm.trans ((F (1 - t)).trans (F 0).symm),
    (F 0).1.symm.contMDiff.comp
      (hF.comp (h₁.prodMk ((F 1).1.symm.contMDiff.comp contMDiff_snd))),
    MarkedDiffeo.ext fun y => ?_, MarkedDiffeo.ext fun y => ?_⟩
  · change (F 0).1.symm ((F (1 - 0)).1 ((F 1).1.symm y)) = (F 0).1.symm y
    rw [sub_zero, (F 1).1.apply_symm_apply]
  · change (F 0).1.symm ((F (1 - 1)).1 ((F 1).1.symm y)) = (F 1).1.symm y
    rw [sub_self, (F 0).1.symm_apply_apply]

namespace MarkedClass

/-- The isotopy class of the identity of a surface with marked points. -/
protected def id (Y : MarkedExtendedSurface) : MarkedClass Y Y :=
  mk (MarkedDiffeo.refl Y)

/-- The inverse of an isotopy class: the class of the inverse of a diffeomorphism of the class. -/
protected def inv (c : MarkedClass Y₁ Y₂) : MarkedClass Y₂ Y₁ :=
  Quot.map MarkedDiffeo.symm (fun _ _ h => h.inv) c

/-- The composition of isotopy classes is associative. -/
theorem assoc (e : MarkedClass Y₃ Y₄) (d : MarkedClass Y₂ Y₃) (c : MarkedClass Y₁ Y₂) :
    (e.comp d).comp c = e.comp (d.comp c) := by
  induction e using Quot.ind with | mk h => ?_
  induction d using Quot.ind with | mk g => ?_
  induction c using Quot.ind with | mk f => ?_
  exact congrArg mk (MarkedDiffeo.ext fun _ => rfl)

/-- The class of the identity is a left unit for the composition of isotopy classes. -/
theorem id_comp (c : MarkedClass Y₁ Y₂) : (MarkedClass.id Y₂).comp c = c := by
  induction c using Quot.ind with | mk f => ?_
  exact congrArg mk (MarkedDiffeo.ext fun _ => rfl)

/-- The class of the identity is a right unit for the composition of isotopy classes. -/
theorem comp_id (c : MarkedClass Y₁ Y₂) : c.comp (MarkedClass.id Y₁) = c := by
  induction c using Quot.ind with | mk f => ?_
  exact congrArg mk (MarkedDiffeo.ext fun _ => rfl)

/-- The inverse class composed with a class is the class of the identity of the source. -/
theorem inv_comp (c : MarkedClass Y₁ Y₂) : c.inv.comp c = MarkedClass.id Y₁ := by
  induction c using Quot.ind with | mk f => ?_
  exact congrArg mk (MarkedDiffeo.ext fun x => f.1.symm_apply_apply x)

/-- A class composed with its inverse class is the class of the identity of the target. -/
theorem comp_inv (c : MarkedClass Y₁ Y₂) : c.comp c.inv = MarkedClass.id Y₂ := by
  induction c using Quot.ind with | mk f => ?_
  exact congrArg mk (MarkedDiffeo.ext fun x => f.1.apply_symm_apply x)

/-- A composite class carries a subspace of the first cohomology as the two classes do one after the
other: `(d ∘ c)_* L = d_* (c_* L)`. -/
theorem comp_push (d : MarkedClass Y₂ Y₃) (c : MarkedClass Y₁ Y₂)
    (L : Submodule ℝ (singularCohomologyB ℝ Y₁.surface.carrier ℝ 1)) :
    (d.comp c).push L = d.push (c.push L) := by
  induction d using Quot.ind with | mk g => ?_
  induction c using Quot.ind with | mk f => ?_
  exact IsotopyClass.comp_push (IsotopyClass.mk g.forget) (IsotopyClass.mk f.forget) L

/-- The class of the identity carries every subspace of the first cohomology to itself. -/
theorem id_push {Y : MarkedExtendedSurface}
    (L : Submodule ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1)) :
    (MarkedClass.id Y).push L = L :=
  IsotopyClass.id_push L

/-- The subspace onto which an isotopy class carries the Lagrangian subspace of `Y₁` is a Lagrangian
subspace for the intersection form of `Y₂`. -/
theorem isLagrangianB_push (c : MarkedClass Y₁ Y₂) :
    Y₂.intersectionForm.IsLagrangianB (c.push Y₁.lagrangian) := by
  induction c using Quot.ind with
  | mk f => exact Y₂.isLagrangianB_intersectionForm_push (IsotopyClass.mk f.forget)

/-- Wall's triple index is carried by isotopy classes, as for `IsotopyClass`. -/
theorem wallIndex_eq_wallIndex_push (c : MarkedClass Y₁ Y₂)
    {A B C : Submodule ℝ (singularCohomologyB ℝ Y₁.surface.carrier ℝ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, Y₁.intersectionForm a b = 0)
    (hB : ∀ a ∈ B, ∀ b ∈ B, Y₁.intersectionForm a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, Y₁.intersectionForm a b = 0)
    (hA' : ∀ a ∈ c.push A, ∀ b ∈ c.push A, Y₂.intersectionForm a b = 0)
    (hB' : ∀ a ∈ c.push B, ∀ b ∈ c.push B, Y₂.intersectionForm a b = 0)
    (hC' : ∀ a ∈ c.push C, ∀ b ∈ c.push C, Y₂.intersectionForm a b = 0) :
    Y₁.wallIndex A B C hA hB hC = Y₂.wallIndex (c.push A) (c.push B) (c.push C) hA' hB' hC' := by
  induction c using Quot.ind with
  | mk f => exact Y₂.wallIndex_eq_wallIndex_push (IsotopyClass.mk f.forget) hA hB hC hA' hB' hC'

end MarkedClass

end FurtherNotions.MarkedExtendedSurface

/-! ### The laws of the composition -/

namespace BordismB.ExtendedMorphism

open FurtherNotions FurtherNotions.MarkedExtendedSurface

variable {Y₁ Y₂ Y₃ Y₄ : ExtendedSurface}

/-- The integer of a composite `(f₂, n₂) ∘ (f₁, n₁)` is `n₂ + n₁` when the second class carries
the Lagrangian subspace of the middle surface onto that of the last. -/
theorem snd_comp_of_push_eq (g : ExtendedMorphism Y₂ Y₃) (f : ExtendedMorphism Y₁ Y₂)
    (h : g.1.push Y₂.lagrangian = Y₃.lagrangian) : (g.comp f).2 = g.2 + f.2 := by
  change g.2 + f.2 + _ = _
  rw [Y₃.wallIndex_congr rfl h rfl _ _ _ (g.1.comp f.1).intersectionForm_push_apply_eq_zero
    Y₃.intersectionForm_apply_eq_zero Y₃.intersectionForm_apply_eq_zero,
    Y₃.wallIndex_self_right, add_zero]

/-- The integer of a composite `(f₂, n₂) ∘ (f₁, n₁)` is `n₂ + n₁` when the first class carries
the Lagrangian subspace of the first surface onto that of the middle one. -/
theorem snd_comp_of_push_eq_right (g : ExtendedMorphism Y₂ Y₃) (f : ExtendedMorphism Y₁ Y₂)
    (h : f.1.push Y₁.lagrangian = Y₂.lagrangian) : (g.comp f).2 = g.2 + f.2 := by
  have e : (g.1.comp f.1).push Y₁.lagrangian = g.1.push Y₂.lagrangian := by
    rw [MarkedClass.comp_push, h]
  change g.2 + f.2 + _ = _
  rw [Y₃.wallIndex_congr e rfl rfl _ _ _ g.1.intersectionForm_push_apply_eq_zero
    g.1.intersectionForm_push_apply_eq_zero Y₃.intersectionForm_apply_eq_zero,
    Y₃.wallIndex_self_left, add_zero]

/-- The integer of a composite `(f₂, n₂) ∘ (f₁, n₁)` is `n₂ + n₁` when the composite class
carries the Lagrangian subspace of the first surface onto that of the last. -/
theorem snd_comp_of_push_comp_eq (g : ExtendedMorphism Y₂ Y₃) (f : ExtendedMorphism Y₁ Y₂)
    (h : (g.1.comp f.1).push Y₁.lagrangian = Y₃.lagrangian) : (g.comp f).2 = g.2 + f.2 := by
  change g.2 + f.2 + _ = _
  rw [Y₃.wallIndex_congr h rfl rfl _ _ _ Y₃.intersectionForm_apply_eq_zero
    g.1.intersectionForm_push_apply_eq_zero Y₃.intersectionForm_apply_eq_zero,
    Y₃.wallIndex_self_outer, add_zero]

/-- The *identity* `(id, 0)` of an extended surface: the isotopy class of the identity of its
surface with the integer `0`. -/
protected def id (Y : MarkedExtendedSurface) : ExtendedMorphism Y Y :=
  (MarkedClass.id Y, 0)

/-- The *inverse* `(f⁻¹, -n)` of an extended morphism `(f, n)`: the inverse isotopy class with
the opposite integer. -/
protected def inv {Y₁ Y₂ : MarkedExtendedSurface} (f : ExtendedMorphism Y₁ Y₂) :
    ExtendedMorphism Y₂ Y₁ :=
  (f.1.inv, -f.2)

/-- The identity is a left unit: `(id, 0) ∘ (f, n) = (f, n)`. -/
theorem id_comp (f : ExtendedMorphism Y₁ Y₂) : (ExtendedMorphism.id Y₂).comp f = f :=
  Prod.ext (MarkedClass.id_comp f.1)
    ((snd_comp_of_push_eq (ExtendedMorphism.id Y₂) f (MarkedClass.id_push _)).trans
      (zero_add _))

/-- The identity is a right unit: `(f, n) ∘ (id, 0) = (f, n)`. -/
theorem comp_id (f : ExtendedMorphism Y₁ Y₂) : f.comp (ExtendedMorphism.id Y₁) = f :=
  Prod.ext (MarkedClass.comp_id f.1)
    ((snd_comp_of_push_eq_right f (ExtendedMorphism.id Y₁) (MarkedClass.id_push _)).trans
      (add_zero _))

/-- The inverse is a left inverse: `(f⁻¹, -n) ∘ (f, n) = (id, 0)`. -/
theorem inv_comp (f : ExtendedMorphism Y₁ Y₂) : f.inv.comp f = ExtendedMorphism.id Y₁ := by
  refine Prod.ext (MarkedClass.inv_comp f.1)
    ((snd_comp_of_push_comp_eq f.inv f ?_).trans (neg_add_cancel _))
  change (f.1.inv.comp f.1).push Y₁.lagrangian = Y₁.lagrangian
  rw [MarkedClass.inv_comp, MarkedClass.id_push]

/-- The inverse is a right inverse: `(f, n) ∘ (f⁻¹, -n) = (id, 0)`. -/
theorem comp_inv (f : ExtendedMorphism Y₁ Y₂) : f.comp f.inv = ExtendedMorphism.id Y₂ := by
  refine Prod.ext (MarkedClass.comp_inv f.1)
    ((snd_comp_of_push_comp_eq f f.inv ?_).trans (add_neg_cancel _))
  change (f.1.comp f.1.inv).push Y₂.lagrangian = Y₂.lagrangian
  rw [MarkedClass.comp_inv, MarkedClass.id_push]

/-- **The composition of extended morphisms is associative.**  The classes compose
associatively, and the integers of the two composites of `(f₁, n₁)`, `(f₂, n₂)` and `(f₃, n₃)`
differ by the alternating sum of Wall's triple indices of the four Lagrangian subspaces
`(f₃ f₂ f₁)_* L₁`, `(f₃ f₂)_* L₂`, `(f₃)_* L₃` and `L₄` of the last surface, which vanishes by
the cocycle identity. -/
theorem assoc (h : ExtendedMorphism Y₃ Y₄) (g : ExtendedMorphism Y₂ Y₃)
    (f : ExtendedMorphism Y₁ Y₂) : (h.comp g).comp f = h.comp (g.comp f) := by
  refine Prod.ext (MarkedClass.assoc h.1 g.1 f.1) ?_
  obtain ⟨ch, nh⟩ := h
  obtain ⟨cg, ng⟩ := g
  obtain ⟨cf, nf⟩ := f
  have LA := ((ch.comp cg).comp cf).isLagrangianB_push
  have LB := (ch.comp cg).isLagrangianB_push
  have LC := ch.isLagrangianB_push
  have LD := Y₄.isLagrangianB_intersectionForm
  have eA : (ch.comp (cg.comp cf)).push Y₁.lagrangian =
      ((ch.comp cg).comp cf).push Y₁.lagrangian := by
    rw [MarkedClass.assoc]
  have eA' : ch.push ((cg.comp cf).push Y₁.lagrangian) =
      ((ch.comp cg).comp cf).push Y₁.lagrangian := by
    rw [← MarkedClass.comp_push, MarkedClass.assoc]
  have eB' : ch.push (cg.push Y₂.lagrangian) = (ch.comp cg).push Y₂.lagrangian :=
    (MarkedClass.comp_push ch cg Y₂.lagrangian).symm
  have h₃ : Y₃.wallIndex ((cg.comp cf).push Y₁.lagrangian) (cg.push Y₂.lagrangian) Y₃.lagrangian
      (cg.comp cf).intersectionForm_push_apply_eq_zero
      cg.intersectionForm_push_apply_eq_zero Y₃.intersectionForm_apply_eq_zero =
      Y₄.wallIndex _ _ _ LA.1 LB.1 LC.1 :=
    (ch.wallIndex_eq_wallIndex_push _ _ _ (eA' ▸ LA.1) (eB' ▸ LB.1) LC.1).trans
      (Y₄.wallIndex_congr eA' eB' rfl _ _ _ _ _ _)
  have h₄ : Y₄.wallIndex ((ch.comp (cg.comp cf)).push Y₁.lagrangian) (ch.push Y₃.lagrangian)
      Y₄.lagrangian (ch.comp (cg.comp cf)).intersectionForm_push_apply_eq_zero
      ch.intersectionForm_push_apply_eq_zero Y₄.intersectionForm_apply_eq_zero =
      Y₄.wallIndex _ _ _ LA.1 LC.1 LD.1 :=
    Y₄.wallIndex_congr eA rfl rfl _ _ _ _ _ _
  have hc := Y₄.wallIndex_cocycle LA LB LC LD
  change nh + ng + Y₄.wallIndex _ _ _ LB.1 LC.1 LD.1 + nf + Y₄.wallIndex _ _ _ LA.1 LB.1 LD.1 =
    nh + (ng + nf + Y₃.wallIndex _ _ _ (cg.comp cf).intersectionForm_push_apply_eq_zero
      cg.intersectionForm_push_apply_eq_zero Y₃.intersectionForm_apply_eq_zero) +
      Y₄.wallIndex _ _ _ (ch.comp (cg.comp cf)).intersectionForm_push_apply_eq_zero
        ch.intersectionForm_push_apply_eq_zero Y₄.intersectionForm_apply_eq_zero
  rw [h₃, h₄]
  omega

end BordismB.ExtendedMorphism
