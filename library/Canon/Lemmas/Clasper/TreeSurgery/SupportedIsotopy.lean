/-
Compactly supported ambient isotopies of a manifold and their transport along embeddings.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.ImplantFamily
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Separation.Hausdorff

/-!
# Compactly supported isotopies

A supported isotopy of a manifold with boundary is a family of diffeomorphisms, smooth in the
parameter and the point together with its family of inverses, which starts at the identity and is
stationary outside a compact set of interior points.  Such families compose, reverse and can be
reparametrised, and a supported isotopy of a manifold `N` whose support lies in an open set `O`
is carried to `M` by any map `j : N → M` that is injective with bijective differential on `O`.

## Main definitions and results

* `Clasper.SupportedIsotopy I M`: the structure.
* `Clasper.SupportedIsotopy.trans`, `symm`, `reparam`, `refl`: the operations.
* `Clasper.SupportedIsotopy.exists_push`: transport along an embedding of an open set.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth family of diffeomorphisms of `M`, recorded with its inverses, which begins at the
identity and fixes every point outside a compact set of interior points. -/
structure SupportedIsotopy (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The maps of the family. -/
  toFun : ℝ → M → M
  /-- The inverse maps. -/
  invFun : ℝ → M → M
  /-- The compact set outside of which the family is stationary. -/
  support : Set M
  left_inv : ∀ t x, invFun t (toFun t x) = x
  right_inv : ∀ t x, toFun t (invFun t x) = x
  contMDiff_toFun : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => toFun p.1 p.2
  contMDiff_invFun : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => invFun p.1 p.2
  map_zero : ∀ x, toFun 0 x = x
  isCompact_support : IsCompact support
  support_subset_interior : support ⊆ I.interior M
  fixed : ∀ t x, x ∉ support → toFun t x = x

namespace SupportedIsotopy

variable (ψ : SupportedIsotopy I M)

/-- The inverse maps fix the points outside the support as well. -/
theorem inv_fixed (t : ℝ) {x : M} (hx : x ∉ ψ.support) : ψ.invFun t x = x := by
  conv_lhs => rw [← ψ.fixed t x hx]
  exact ψ.left_inv t x

/-- The inverse of the first map of the family is the identity. -/
theorem invFun_zero (x : M) : ψ.invFun 0 x = x := by
  conv_lhs => rw [← ψ.map_zero x]
  exact ψ.left_inv 0 x

/-- Each map of a supported isotopy carries the support into itself. -/
theorem mapsTo_support (t : ℝ) : MapsTo (ψ.toFun t) ψ.support ψ.support := by
  intro x hx
  by_contra h
  exact h (by rwa [← ψ.inv_fixed t h, ψ.left_inv] )

/-- Each inverse map of a supported isotopy carries the support into itself. -/
theorem mapsTo_support_inv (t : ℝ) : MapsTo (ψ.invFun t) ψ.support ψ.support := by
  intro x hx
  by_contra h
  exact h (by rwa [← ψ.fixed t _ h, ψ.right_inv])

/-- A point on the boundary is never moved. -/
theorem fixed_of_mem_boundary (t : ℝ) {x : M} (hx : x ∈ I.boundary M) : ψ.toFun t x = x :=
  ψ.fixed t x fun h =>
    (ModelWithCorners.disjoint_interior_boundary (I := I) (M := M)).le_bot
      ⟨ψ.support_subset_interior h, hx⟩

/-- Each map of a supported isotopy is smooth. -/
theorem contMDiff (t : ℝ) : ContMDiff I I ∞ (ψ.toFun t) :=
  ψ.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id)

/-- Each inverse map of a supported isotopy is smooth. -/
theorem contMDiff_inv (t : ℝ) : ContMDiff I I ∞ (ψ.invFun t) :=
  ψ.contMDiff_invFun.comp (contMDiff_const.prodMk contMDiff_id)

/-- The diffeomorphism at time `t` of a supported isotopy. -/
def diffeo (t : ℝ) : M ≃ₘ⟮I, I⟯ M where
  toFun := ψ.toFun t
  invFun := ψ.invFun t
  left_inv := ψ.left_inv t
  right_inv := ψ.right_inv t
  contMDiff_toFun := ψ.contMDiff t
  contMDiff_invFun := ψ.contMDiff_inv t

/-- The diffeomorphism at time `t` acts as the member of the family. -/
@[simp] theorem diffeo_apply (t : ℝ) (x : M) : ψ.diffeo t x = ψ.toFun t x := rfl

/-- At time zero the diffeomorphism is the identity. -/
theorem diffeo_zero : ψ.diffeo 0 = Diffeomorph.refl I M ∞ :=
  Diffeomorph.ext fun x => ψ.map_zero x

/-- The stationary isotopy, with empty support. -/
protected def refl : SupportedIsotopy I M where
  toFun _ x := x
  invFun _ x := x
  support := ∅
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  contMDiff_toFun := contMDiff_snd
  contMDiff_invFun := contMDiff_snd
  map_zero _ := rfl
  isCompact_support := isCompact_empty
  support_subset_interior := empty_subset _
  fixed _ _ _ := rfl

/-- The isotopy which performs at each time `ψ` followed by `φ`. -/
protected def trans (φ : SupportedIsotopy I M) : SupportedIsotopy I M where
  toFun t x := φ.toFun t (ψ.toFun t x)
  invFun t x := ψ.invFun t (φ.invFun t x)
  support := ψ.support ∪ φ.support
  left_inv t x := by rw [φ.left_inv, ψ.left_inv]
  right_inv t x := by rw [ψ.right_inv, φ.right_inv]
  contMDiff_toFun := φ.contMDiff_toFun.comp (contMDiff_fst.prodMk ψ.contMDiff_toFun)
  contMDiff_invFun := ψ.contMDiff_invFun.comp (contMDiff_fst.prodMk φ.contMDiff_invFun)
  map_zero x := by rw [ψ.map_zero, φ.map_zero]
  isCompact_support := ψ.isCompact_support.union φ.isCompact_support
  support_subset_interior := union_subset ψ.support_subset_interior φ.support_subset_interior
  fixed t x hx := by
    rw [mem_union, not_or] at hx
    rw [ψ.fixed t x hx.1, φ.fixed t x hx.2]

/-- The maps of a composite isotopy are the composites of the maps. -/
@[simp] theorem trans_toFun (φ : SupportedIsotopy I M) (t : ℝ) (x : M) :
    (ψ.trans φ).toFun t x = φ.toFun t (ψ.toFun t x) := rfl

/-- The support of a composite isotopy is the union of the supports. -/
@[simp] theorem trans_support (φ : SupportedIsotopy I M) :
    (ψ.trans φ).support = ψ.support ∪ φ.support := rfl

/-- The family of the inverse maps. -/
protected def symm : SupportedIsotopy I M where
  toFun := ψ.invFun
  invFun := ψ.toFun
  support := ψ.support
  left_inv := ψ.right_inv
  right_inv := ψ.left_inv
  contMDiff_toFun := ψ.contMDiff_invFun
  contMDiff_invFun := ψ.contMDiff_toFun
  map_zero := ψ.invFun_zero
  isCompact_support := ψ.isCompact_support
  support_subset_interior := ψ.support_subset_interior
  fixed t _ hx := ψ.inv_fixed t hx

/-- The maps of the reversed isotopy are the inverse maps. -/
@[simp] theorem symm_toFun (t : ℝ) (x : M) : ψ.symm.toFun t x = ψ.invFun t x := rfl

/-- Reversing an isotopy does not change its support. -/
@[simp] theorem symm_support : ψ.symm.support = ψ.support := rfl

/-- An isotopy read in a new time which agrees with the old one at zero. -/
def reparam {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (h0 : s 0 = 0) : SupportedIsotopy I M where
  toFun t := ψ.toFun (s t)
  invFun t := ψ.invFun (s t)
  support := ψ.support
  left_inv t := ψ.left_inv (s t)
  right_inv t := ψ.right_inv (s t)
  contMDiff_toFun :=
    ψ.contMDiff_toFun.comp ((hs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  contMDiff_invFun :=
    ψ.contMDiff_invFun.comp ((hs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  map_zero x := by rw [h0]; exact ψ.map_zero x
  isCompact_support := ψ.isCompact_support
  support_subset_interior := ψ.support_subset_interior
  fixed t := ψ.fixed (s t)

/-- An isotopy read in a new time has the maps of the old times. -/
@[simp] theorem reparam_toFun {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (h0 : s 0 = 0) (t : ℝ) (x : M) :
    (ψ.reparam hs h0).toFun t x = ψ.toFun (s t) x := rfl

/-- A new time does not change the support. -/
@[simp] theorem reparam_support {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (h0 : s 0 = 0) :
    (ψ.reparam hs h0).support = ψ.support := rfl

section Push

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [CompleteSpace E] [CompleteSpace E'] [IsManifold I ∞ M] [IsManifold J ∞ N]

omit ψ in
/-- A map which is smooth with bijective differential at each point of an open set of interior
points is a local diffeomorphism at each of these points. -/
theorem isLocalDiffeomorphAt_of_forall_mem {j : N → M} {O : Set N} (hO : IsOpen O)
    (hOi : O ⊆ J.interior N) (hj : ContMDiffOn J I ∞ j O)
    (hbij : ∀ x ∈ O, Bijective (mfderiv J I j x)) {x : N} (hx : x ∈ O) :
    IsLocalDiffeomorphAt J I ∞ j x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (hOi hx)
    (Filter.mem_of_superset (hO.mem_nhds hx) fun _ hy => hj.contMDiffAt (hO.mem_nhds hy))
    (hbij x hx)

omit ψ in
/-- The image of an open set of interior points under a smooth map with bijective differentials
is an open set of interior points. -/
theorem isOpen_image_of_bijective_mfderiv {j : N → M} {O : Set N} (hO : IsOpen O)
    (hOi : O ⊆ J.interior N) (hj : ContMDiffOn J I ∞ j O)
    (hbij : ∀ x ∈ O, Bijective (mfderiv J I j x)) :
    IsOpen (j '' O) ∧ j '' O ⊆ I.interior M := by
  refine ⟨Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt hO fun x hx =>
    isLocalDiffeomorphAt_of_forall_mem hO hOi hj hbij hx, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ((hj.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
    ).isInteriorPoint_of_surjective_mfderiv (hbij x hx).2 (hOi hx)

omit ψ in
/-- The inverse on its domain of an injective smooth map with bijective differentials is smooth
at every point of the image. -/
theorem contMDiffAt_invFunOn [Nonempty N] {j : N → M} {O : Set N} (hO : IsOpen O)
    (hOi : O ⊆ J.interior N) (hj : ContMDiffOn J I ∞ j O) (hinj : InjOn j O)
    (hbij : ∀ x ∈ O, Bijective (mfderiv J I j x)) {x : N} (hx : x ∈ O) :
    ContMDiffAt I J ∞ (invFunOn j O) (j x) :=
  (Manifold.isLocalDiffeomorphAt_invFunOn hO hinj hx
    (isLocalDiffeomorphAt_of_forall_mem hO hOi hj hbij hx)).contMDiffAt

omit ψ in
/-- **Transport of supported isotopies.**  If `j` is smooth, injective and of bijective
differential on an open set `O` of interior points of `N` and the isotopy `φ` of `N` is supported
in `O`, then some isotopy of `M` supported in the image of that support reads as `φ` through
`j`. -/
theorem exists_push [T2Space M] (φ : SupportedIsotopy J N) {j : N → M} {O : Set N}
    (hO : IsOpen O) (hOi : O ⊆ J.interior N) (hj : ContMDiffOn J I ∞ j O) (hinj : InjOn j O)
    (hbij : ∀ x ∈ O, Bijective (mfderiv J I j x)) (hsupp : φ.support ⊆ O) :
    ∃ ψ : SupportedIsotopy I M, ψ.support = j '' φ.support ∧
      (∀ t, ∀ x ∈ O, ψ.toFun t (j x) = j (φ.toFun t x)) ∧
      ∀ t, ∀ x ∈ O, ψ.invFun t (j x) = j (φ.invFun t x) := by
  classical
  rcases isEmpty_or_nonempty N with hN | hN
  · refine ⟨SupportedIsotopy.refl, ?_, fun t x => isEmptyElim x, fun t x => isEmptyElim x⟩
    rw [Set.eq_empty_of_isEmpty φ.support, image_empty]
    rfl
  obtain ⟨hjO, hjOi⟩ := isOpen_image_of_bijective_mfderiv hO hOi hj hbij
  have hclosed : IsClosed (j '' φ.support) :=
    (φ.isCompact_support.image_of_continuousOn (hj.continuousOn.mono hsupp)).isClosed
  let lift : (ℝ → N → N) → ℝ → M → M := fun g t y =>
    if y ∈ j '' O then j (g t (invFunOn j O y)) else y
  have happ : ∀ (g : ℝ → N → N) t, ∀ x ∈ O, lift g t (j x) = j (g t x) := by
    intro g t x hx
    simp only [lift, if_pos (mem_image_of_mem j hx), hinj.leftInvOn_invFunOn hx]
  have hfix : ∀ g : ℝ → N → N, (∀ t, ∀ x ∉ φ.support, g t x = x) → ∀ t,
      ∀ y ∉ j '' φ.support, lift g t y = y := by
    intro g hg t y hy
    by_cases h : y ∈ j '' O
    · obtain ⟨x, hx, rfl⟩ := h
      rw [happ g t x hx, hg t x fun hx' => hy (mem_image_of_mem j hx')]
    · simp only [lift, if_neg h]
  have hsmooth : ∀ g : ℝ → N → N, ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × N => g p.1 p.2) →
      (∀ t, ∀ x ∉ φ.support, g t x = x) → (∀ t, MapsTo (g t) O O) →
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => lift g p.1 p.2) := by
    rintro g hg hgfix hgO ⟨t, y⟩
    by_cases hy : y ∈ j '' O
    · obtain ⟨x, hx, rfl⟩ := hy
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) J ∞
          (fun p : ℝ × M => g p.1 (invFunOn j O p.2)) (t, j x) := by
        have hp : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) ∞
            (fun p : ℝ × M => (p.1, invFunOn j O p.2)) (t, j x) :=
          contMDiffAt_fst.prodMk
            ((contMDiffAt_invFunOn hO hOi hj hinj hbij hx).comp (t, j x) contMDiffAt_snd)
        exact (hg (t, invFunOn j O (j x))).comp (t, j x) hp
      have h2 : g t (invFunOn j O (j x)) ∈ O := by
        rw [hinj.leftInvOn_invFunOn hx]; exact hgO t hx
      refine ((hj.contMDiffAt (hO.mem_nhds h2)).comp (t, j x) h1).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod hjO).mem_nhds
        (show (t, j x) ∈ (univ : Set ℝ) ×ˢ (j '' O) from ⟨mem_univ _, mem_image_of_mem j hx⟩)]
        with p hp
      simp only [lift, if_pos hp.2, comp_apply]
    · have hy' : y ∉ j '' φ.support := fun h => hy (image_mono hsupp h)
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod hclosed.isOpen_compl).mem_nhds
        (show (t, y) ∈ (univ : Set ℝ) ×ˢ (j '' φ.support)ᶜ from ⟨mem_univ _, hy'⟩)] with p hp
      exact hfix g hgfix p.1 p.2 hp.2
  have hmaps : ∀ t, MapsTo (φ.toFun t) O O := fun t x hx => by
    by_cases h : x ∈ φ.support
    · exact hsupp (φ.mapsTo_support t h)
    · rwa [φ.fixed t x h]
  have hmaps' : ∀ t, MapsTo (φ.invFun t) O O := fun t x hx => by
    by_cases h : x ∈ φ.support
    · exact hsupp (φ.mapsTo_support_inv t h)
    · rwa [φ.inv_fixed t h]
  have hinv : ∀ (g g' : ℝ → N → N), (∀ t x, g' t (g t x) = x) → (∀ t, MapsTo (g t) O O) →
      ∀ t y, lift g' t (lift g t y) = y := by
    intro g g' hgg hgO t y
    by_cases hy : y ∈ j '' O
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [happ g t x hx, happ g' t _ (hgO t hx), hgg]
    · simp only [lift, if_neg hy]
  refine ⟨{
    toFun := lift φ.toFun
    invFun := lift φ.invFun
    support := j '' φ.support
    left_inv := hinv _ _ φ.left_inv hmaps
    right_inv := hinv _ _ φ.right_inv hmaps'
    contMDiff_toFun := hsmooth _ φ.contMDiff_toFun φ.fixed hmaps
    contMDiff_invFun := hsmooth _ φ.contMDiff_invFun (fun t x hx => φ.inv_fixed t hx) hmaps'
    map_zero := fun y => by
      by_cases hy : y ∈ j '' O
      · obtain ⟨x, hx, rfl⟩ := hy
        rw [happ φ.toFun 0 x hx, φ.map_zero]
      · simp only [lift, if_neg hy]
    isCompact_support := φ.isCompact_support.image_of_continuousOn (hj.continuousOn.mono hsupp)
    support_subset_interior := (image_mono hsupp).trans hjOi
    fixed := hfix _ φ.fixed }, rfl, fun t x hx => happ _ t x hx, fun t x hx => happ _ t x hx⟩

end Push

end SupportedIsotopy

end Clasper
