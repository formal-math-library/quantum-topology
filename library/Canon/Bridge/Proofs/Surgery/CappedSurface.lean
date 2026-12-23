/-
Capped-off Seifert surfaces in the two parts of the library.
-/
import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Surface.OrientableType
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.TypeCompact
import Canon.Manifold3.CappedSurface
import Canon.Other.Proofs.Lemmas.Manifold.CappedSurface.Collapse
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Manifold.CappedSurface

/-!
# Capping off Seifert surfaces in the two parts of the library

A Seifert surface of a knot of the 3-sphere, read as a subset, is a surface of type `(g, 1)` of
the other part of the library whose manifold boundary is the knot.  Capped off in the surgery along the
parallel of a tube, it is capped off in that library's sense for the solid torus of the tube, so
its cap is a closed surface of the same genus.

## Main results

* `Knot.IsSeifertSurface.isSurfaceOfType`, `Knot.IsSeifertSurface.image_manifoldBoundary`
* `Manifold3.IsCappedOff.isCappedOffSurface`, `Manifold3.IsCappedOff.isSurfaceOfType`
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The knot lies in its Seifert surface. -/
theorem IsSeifertSurface.carrier_subset_self (hF : IsSeifertSurface K F) : K.carrier ⊆ F := by
  intro p hp
  obtain ⟨φ, -, hpφ, hflat, hedge⟩ := hF.2.2 p hp
  have h1 := (TopManifold.mem_iff_of_image_source_inter_eq φ hedge hpφ).1 hp
  exact (TopManifold.mem_iff_of_image_source_inter_eq φ hflat hpφ).2 ⟨h1.1, h1.2.ge⟩

/-- The manifold boundary of a Seifert surface in the other part of the library is the knot. -/
theorem IsSeifertSurface.mem_manifoldBoundary_iff (hF : IsSeifertSurface K F) (x : F) :
    x ∈ Canon.manifoldBoundary 2 F ↔ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ K.carrier :=
  ⟨fun hx => by_contra fun hK => hx (hF.2.1 _ ⟨x.2, hK⟩).isPlanarAt,
    fun hK hx => (hF.2.2 _ hK).not_isPlanarAt hK hx⟩

/-- The image of the manifold boundary of a Seifert surface is the knot. -/
theorem IsSeifertSurface.image_manifoldBoundary (hF : IsSeifertSurface K F) :
    Subtype.val '' Canon.manifoldBoundary 2 F = K.carrier := by
  ext p
  exact ⟨fun ⟨x, hx, h⟩ => h ▸ (hF.mem_manifoldBoundary_iff x).1 hx,
    fun hp => ⟨⟨p, hF.carrier_subset_self hp⟩, (hF.mem_manifoldBoundary_iff _).2 hp, rfl⟩⟩

/-- A Seifert surface of genus `g` is a surface of type `(g, 1)` in the other part of the library. -/
theorem IsSeifertSurface.isSurfaceOfType (hF : IsSeifertSurface K F) {g : ℕ}
    (hg : Surface.IsOfType F g 1 0) : Canon.IsSurfaceOfType g 1 F where
  orientable := hg.isOrientableManifold_other
  compactSpace := hg.compactSpace
  connectedSpace := hg.connectedSpace
  boundaryComponents := by
    have hc : IsConnected (Canon.manifoldBoundary 2 F) := by
      have h : IsConnected K.carrier :=
        Tube.range_eq_carrier (K := K) ▸ isConnected_range (K.contMDiff 0).continuous
      have e : Canon.manifoldBoundary 2 F = Subtype.val ⁻¹' K.carrier :=
        Set.ext hF.mem_manifoldBoundary_iff
      rw [e]
      refine ⟨?_, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
      · obtain ⟨p, hp⟩ := h.nonempty
        exact ⟨⟨p, hF.carrier_subset_self hp⟩, hp⟩
      · rw [image_preimage_eq_inter_range, Subtype.range_coe,
          inter_eq_left.2 hF.carrier_subset_self]
        exact h.isPreconnected
    have := isConnected_iff_connectedSpace.1 hc
    have : Nonempty (ConnectedComponents (Canon.manifoldBoundary 2 F)) :=
      ⟨ConnectedComponents.mk (Classical.arbitrary _)⟩
    have : Subsingleton (ConnectedComponents (Canon.manifoldBoundary 2 F)) :=
      ⟨fun a b => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
        exact ConnectedComponents.coe_eq_coe'.2
          ((PreconnectedSpace.connectedComponent_eq_univ y).symm ▸ mem_univ x)⟩
    exact ⟨Equiv.ofBijective (fun _ => 0)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun i => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩⟩
  firstHomology x := hg.nonempty_addEquiv_abelianization (m := 0) x

namespace Tube

/-- The range of the solid torus of a tube is the closed tube. -/
theorem range_solidTorus (T : Tube K) : range T.solidTorus = T.closedTube := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨z, w⟩, rfl⟩
    exact mem_iUnion.2 ⟨0, (Complex.arg (z : ℂ), (w : ℂ)), ⟨mem_univ _, w.2⟩, rfl⟩
  · intro x hx
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨(Circle.exp t, ⟨w, hw⟩), T.circleTube_exp 0 t w⟩

end Tube

end Knot

namespace Manifold3

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A Seifert surface capped off in the surgery along the parallel of a tube is capped off in the
other part of the library, for the solid torus of the tube. -/
theorem IsCappedOff.isCappedOffSurface {N : Type*} [TopologicalSpace N] {S : Set N}
    (h : IsCappedOff T F S) : Canon.IsCappedOffSurface T.solidTorus F S := by
  obtain ⟨hF, hA, j, g, ⟨c, hc, hj, hgc, -, hcov, hint, hbd, hmer⟩, rfl⟩ := h
  obtain ⟨g₀, hg₀⟩ := hF.1
  refine ⟨⟨g₀, hF.isSurfaceOfType hg₀, hF.image_manifoldBoundary.trans
    T.tubeCore_solidTorus.symm⟩, T.isTube_solidTorus.isTubeFamily, ?_⟩
  have hτ := T.isTube_solidTorus
  let φ : Canon.knotExterior T.solidTorus ≃ₜ T.exterior :=
    Homeomorph.setCongr T.knotExterior_solidTorus
  let e : Unit → Canon.Torus → Canon.knotExterior T.solidTorus :=
    hτ.isTubeFamily.boundaryTorus
  have he : ∀ i, IsEmbedding (e i) := fun i =>
    IsEmbedding.of_comp (g := Subtype.val) (hτ.isEmbedding.continuous.comp
      Canon.SolidTorus.continuous_boundaryMap |>.subtype_mk _) continuous_subtype_val
      (hτ.isEmbedding.comp (Canon.SolidTorus.continuous_boundaryMap.isClosedEmbedding
        Canon.SolidTorus.boundaryMap_injective).isEmbedding)
  have himg : ∀ i, φ '' range (e i) = Subtype.val ⁻¹' T.boundaryTorus 0 := fun i => by
    ext y
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨(Complex.arg (p.1 : ℂ), (p.2 : ℂ)), ⟨mem_univ _, p.2.2⟩, rfl⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hy⟩
      exact ⟨e i (Circle.exp t, ⟨w, hw⟩), ⟨_, rfl⟩,
        Subtype.ext ((T.circleTube_exp 0 t w).trans hy)⟩
  have hcurve : ∀ u, c 0 u = φ (e () (Canon.torusCurve 0 1 u)) := fun u => by
    refine Subtype.ext ((hc 0 u).trans ?_)
    show tubeCurve T 0 0 1 u =
      T.solidTorus (Canon.SolidTorus.boundaryMap (Canon.torusCurve 0 1 u))
    simp [tubeCurve, Canon.torusCurve, Knot.Tube.solidTorus_boundaryMap]
  have hglue : IsDehnFillingGluing (fun x => j (φ x)) (fun _ : Unit => g)
      (fun i => range (e i))
      (fun i u => e i (Canon.torusCurve 0 1 u)) := by
    refine ⟨hj.comp φ.isClosedEmbedding, fun _ => hgc 0,
      fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun i => ?_, fun i => ?_,
      fun i u => (hmer 0 u).trans (congrArg j (hcurve u))⟩
    · rw [show (fun x => j (φ x)) = j ∘ φ from rfl, φ.surjective.range_comp]
      simpa only [iUnion_const] using hcov
    · rw [show (fun x => j (φ x)) = j ∘ φ from rfl, φ.surjective.range_comp, image_comp, himg i]
      exact hint 0
    · rw [show (fun x => j (φ x)) = j ∘ φ from rfl, image_comp, himg i]
      exact hbd 0
  refine ⟨fun x => j (φ x), fun _ => g ∘ Homeomorph.prodComm Circle Canon.ClosedDisc,
    hglue.isDehnFillingBy he (fun _ => rfl) (fun _ _ => rfl)
      fun _ => Canon.Slope.ofCoprime_isRepresentedBy (Rat.isCoprime_num_den 0) rfl, ?_, ?_, ?_⟩
  · rw [T.range_solidTorus, hA]
    ext x
    constructor
    · rintro ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩
      exact ⟨(Circle.exp t, ⟨r, by simp [abs_of_nonneg hr.1, hr.2]⟩), ⟨r, hr, rfl⟩,
        T.circleTube_exp 0 t r⟩
    · rintro ⟨⟨z, w⟩, ⟨r, hr, hw⟩, rfl⟩
      refine ⟨(Complex.arg (z : ℂ), r), ⟨mem_univ _, hr⟩, ?_⟩
      show T 0 (Complex.arg (z : ℂ), (r : ℂ)) = T 0 (Complex.arg (z : ℂ), (w : ℂ))
      rw [hw]
  · ext y
    constructor
    · rintro ⟨_, ⟨⟨a, u⟩, ha, rfl⟩, rfl⟩
      obtain rfl : a = 1 := ha
      refine ⟨e () (Canon.torusCurve 0 1 u), ⟨_, ⟨Canon.torusCurve 0 1 u, ?_, rfl⟩, rfl⟩,
        ((hmer 0 u).trans (congrArg j (hcurve u))).symm⟩
      simp [Canon.SolidTorus.longitude, Canon.torusCurve]
    · rintro ⟨x, ⟨_, ⟨⟨a, b⟩, hb, rfl⟩, hx⟩, rfl⟩
      obtain rfl : b = 1 := hb
      refine ⟨_, ⟨(1, a), rfl, rfl⟩, (hmer 0 a).trans (congrArg j ((hcurve a).trans ?_))⟩
      refine congrArg φ (Subtype.ext (Eq.trans ?_ hx))
      simp [e, Canon.IsTubeFamily.boundaryTorus, Canon.torusCurve]
  · refine congrArg₂ (· ∪ ·) ?_ ?_
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨φ.symm x, hx, congrArg j (φ.apply_symm_apply x)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨φ x, hx, rfl⟩
    · rw [image_comp]
      refine congrArg (g '' ·) ?_
      ext ⟨w, z⟩
      exact ⟨fun h => ⟨(z, w), h, rfl⟩, fun ⟨_, h, he⟩ => he ▸ h⟩

/-- The cap of a Seifert surface of genus `g` is a closed surface of type `(g, 0)` in the other
part of the library. -/
theorem IsCappedOff.isSurfaceOfType {N : Type} [TopologicalSpace N] {S : Set N}
    (h : IsCappedOff T F S) {g : ℕ} (hg : Surface.IsOfType F g 1 0) :
    Canon.IsSurfaceOfType g 0 S :=
  h.isCappedOffSurface.isSurfaceOfType (h.1.isSurfaceOfType hg)

end Manifold3
