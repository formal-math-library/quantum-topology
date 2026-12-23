/-
An essential disc that a covering map embeds covers an essential disc.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.NotInjective
import Canon.Other.Proofs.Lemmas.Manifold.Bicollar
import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Boundary
import Canon.Other.Proofs.Manifold.NormalSurface
import Mathlib.Topology.Homotopy.Lifting

/-!
# Discs that a covering map embeds

A covering map that is one to one on a compact disc is one to one near it, so the image of a
properly embedded disc is properly embedded.  A null homotopy of the rim below lifts to one
above, so the image of a spanning disc is a spanning disc.

## Main results

* `LowDimensionalTopology.Tower.isSpanningDisc_image`: the disc below.
-/

open Set Function Topology
open Canon

namespace LowDimensionalTopology.Tower

variable {M' M : Type*} [TopologicalSpace M'] [TopologicalSpace M] {p : M' → M}

/-- A loop whose image below is null in the boundary is null in the boundary. -/
theorem nullhomotopic_of_comp_covering (hp : IsCoveringMap p)
    {c : C(Circle, manifoldBoundary 3 M')} {c₀ : C(Circle, manifoldBoundary 3 M)}
    (hc : ∀ z, (c₀ z : M) = p (c z)) (h : c₀.Nullhomotopic) : c.Nullhomotopic := by
  obtain ⟨y, ⟨F⟩⟩ := h
  let H : C(unitInterval × Circle, M) := ⟨fun q => (F q).1, by fun_prop⟩
  let f : C(Circle, M') := ⟨fun z => (c z).1, by fun_prop⟩
  have H0 : ∀ a, H (0, a) = p (f a) := fun a => by
    show (F (0, a)).1 = _
    rw [F.apply_zero]
    exact hc a
  let L := hp.liftHomotopy H f H0
  have hL : ∀ q, p (L q) = (F q).1 := fun q => congrFun (hp.liftHomotopy_lifts H f H0) q
  have hb : ∀ q, L q ∈ manifoldBoundary 3 M' := fun q => by
    rw [NormalSurfaces.Haken.manifoldBoundary_eq_preimage (n := 3) hp, mem_preimage, hL]
    exact (F q).2
  have hconst : ∀ a b, L (1, a) = L (1, b) := fun a b =>
    hp.const_of_comp (g := fun a => L (1, a)) (L.continuous.comp (by fun_prop))
      (fun a b => by rw [hL, hL, F.apply_one, F.apply_one]; rfl) a b
  refine ⟨⟨L (1, 1), hb _⟩, ⟨⟨⟨fun q => ⟨L q, hb q⟩, L.continuous.subtype_mk _⟩,
    fun a => Subtype.ext (hp.liftHomotopy_zero H f H0 a), fun a => Subtype.ext (hconst a 1)⟩⟩⟩

/-- **The image of a spanning disc that a covering map embeds is a spanning disc.** -/
theorem isSpanningDisc_image (hp : IsCoveringMap p)
    (hM : IsTopologicalManifoldWithBoundary 3 M) [CompactSpace M] {D : Set M'}
    (hD : IsSpanningDisc D) (hinj : InjOn p D) : IsSpanningDisc (p '' D) := by
  obtain ⟨⟨hM', hc⟩, hS, ⟨φ⟩, c, hce, hcr, hcn⟩ := hD
  have : T2Space M := hM.t2Space
  have hDc : IsCompact D := hS.isClosed.isCompact
  obtain ⟨W, hW, hDW, hWinj⟩ := hinj.exists_isOpen_superset hDc
    (fun x _ => hp.continuous.continuousAt) fun x _ =>
      let ⟨e, hx, he⟩ := hp.isLocalHomeomorph x
      ⟨e.source, e.open_source.mem_nhds hx, he ▸ e.injOn⟩
  have hloc : IsOpenEmbedding fun x : W => p x :=
    .of_continuous_injective_isOpenMap (hp.continuous.comp continuous_subtype_val)
      (fun a b h => Subtype.ext (hWinj a.2 b.2 h)) (hp.isLocalHomeomorph.isOpenMap.comp
        hW.isOpenMap_subtype_val)
  have himg : (fun x : W => p x) '' (Subtype.val ⁻¹' D) = p '' D := by
    ext y
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e⟩, fun ⟨x, hx, e⟩ => ⟨⟨x, hDW hx⟩, hx, e⟩⟩
  have hbi : IsLocallyBicollared (p '' D) :=
    himg ▸ (hS.isLocallyBicollared.preimage hW.isOpenEmbedding_subtypeVal).image hloc
  have hcomp : CompactSpace D := isCompact_iff_compactSpace.1 hDc
  let ψ : D ≃ₜ p '' D := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn p D hinj)
    ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
  have hsurf : IsTopologicalManifoldWithBoundary 2 (p '' D) := hS.isSurface.of_homeomorph ψ
  refine ⟨⟨hM, inferInstance⟩, ⟨(hDc.image hp.continuous).isClosed, hsurf,
    hbi.image_manifoldBoundary_eq hsurf, hbi⟩, ⟨ψ.symm.trans φ⟩, ?_⟩
  have hb : ∀ x, x ∈ manifoldBoundary 3 M' ↔ p x ∈ manifoldBoundary 3 M := fun x => by
    rw [NormalSurfaces.Haken.manifoldBoundary_eq_preimage (n := 3) hp, mem_preimage]
  have hcD : ∀ z, (c z : M') ∈ D := fun z => hcr.subset (mem_range_self z)
  let c₀ : C(Circle, manifoldBoundary 3 M) :=
    ⟨fun z => ⟨p (c z), (hb _).1 (c z).2⟩, (hp.continuous.comp (by fun_prop)).subtype_mk _⟩
  have : T2Space (manifoldBoundary 3 M) := inferInstance
  refine ⟨c₀, (c₀.continuous.isClosedEmbedding fun a b h => hce.injective (Subtype.ext
    (hinj (hcD a) (hcD b) (congrArg Subtype.val h)))).isEmbedding, ?_, fun hn => hcn
      (nullhomotopic_of_comp_covering hp (fun z => rfl) hn)⟩
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact mem_image_of_mem p (hcD z)
  · rintro ⟨x, hx, hxy⟩
    have hxb : x ∈ manifoldBoundary 3 M' := (hb x).2 (hxy ▸ y.2)
    obtain ⟨z, hz⟩ := hcr.superset (show (⟨x, hxb⟩ : manifoldBoundary 3 M') ∈ Subtype.val ⁻¹' D
      from hx)
    exact ⟨z, Subtype.ext ((congrArg (fun q => p q.1) hz).trans hxy)⟩

end LowDimensionalTopology.Tower
