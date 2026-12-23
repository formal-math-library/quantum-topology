/-
The cylinder over a connected surface cut along the standard surface of higher genus.
-/
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Bridge.Proofs.BHMV.DomainLinks
import Canon.Bridge.Proofs.GilmerMasbaum.DimensionBound
import Canon.Bridge.Proofs.GilmerMasbaum.NestedCut
import Canon.Bridge.Proofs.GilmerMasbaum.SqueezedHandlebody
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar

/-!
# The model cut

A connected surface `S` of genus `g` lies as a collar of the standard handlebody of genus `g` in
space.  The standard handlebody of genus `g + n`, squeezed into this collar, cuts the cylinder
over `S` along the standard surface of genus `g + n`, whose space is at most as large as the
number of coloured paths of length `g + n`.

## Main definitions

* `GilmerMasbaum.cutSurface k`: the reversed standard surface of genus `k` with a Lagrangian.

## Main results

* `GilmerMasbaum.exists_depths`: depths for which a squeezed handlebody lies between two cores.
* `GilmerMasbaum.exists_isGluing_cutModel`: the cut of the extended cylinder.
* `GilmerMasbaum.finrank_bhmvSpace_cutSurface_le`: the dimension bound.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace GilmerMasbaum

open BordismB (ExtendedSurface ExtendedBordismB)
open Canon (standardHandlebodyUnion openUnitInterval IsBoundaryCollar standardHandlebodyOrientation)

/-- The reversed standard surface of genus `k` has a Lagrangian subspace. -/
theorem exists_lagrangian_cutSurface (k : ℕ) :
    ∃ l, Canon.IsLagrangian (Canon.StandardCollar.surface k).reverse.cupForm l := by
  have := Canon.ClosedOrientedManifold.finiteDimensional_realFirstCohomology
    (Canon.StandardCollar.surface k).reverse
  exact Canon.exists_isLagrangian (Canon.StandardCollar.surface k).reverse.cupForm_isAlt

/-- The reversed standard surface of genus `k` as an extended surface, with some Lagrangian. -/
def cutSurface (k : ℕ) : ExtendedSurface :=
  ExtendedSurface.ofOther
    ⟨(Canon.StandardCollar.surface k).reverse, (exists_lagrangian_cutSurface k).choose,
      (exists_lagrangian_cutSurface k).choose_spec⟩

instance (k : ℕ) : Nonempty (cutSurface k).surface.carrier :=
  inferInstanceAs (Nonempty (Canon.HandlebodyProfile.Surface k))

instance (k : ℕ) : ConnectedSpace (cutSurface k).surface.carrier :=
  inferInstanceAs (ConnectedSpace (Canon.RegularFunction.ZeroSet _))

/-- The collar of the standard handlebody as a collar with the cut surface as reversed
boundary. -/
theorem isBoundaryCollar_cutSurface (k : ℕ) :
    IsBoundaryCollar (F := (cutSurface k).surface.toOther.reverse.carrier)
      (Canon.Skein.thickeningOrientation (cutSurface k).surface.toOther.reverse.orientation)
      (standardHandlebodyOrientation [k]) (Canon.StandardCollar.collar k) := by
  have e : (cutSurface k).surface.toOther.reverse.orientation =
      Canon.StandardCollar.orientation k := neg_neg _
  rw [e]
  exact Canon.StandardCollar.isBoundaryCollar k

/-- The space of the cut surface has dimension at most the number of coloured paths. -/
theorem finrank_bhmvSpace_cutSurface_le {m : ℕ} (hm : 1 ≤ m) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)))
    {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, Canon.LinkedBordism.IsThetaValue (2 * m + 1) a W (θ W)) (k : ℕ) :
    Module.Finite ℂ (Canon.bhmvSpace θ (cutSurface k).toOther) ∧
      Module.finrank ℂ (Canon.bhmvSpace θ (cutSurface k).toOther) ≤
        Fintype.card (Canon.BHMVPlanar.ColouredPath (2 * m - 1) m k) := by
  have : ConnectedSpace (cutSurface k).toOther.surface.carrier :=
    inferInstanceAs (ConnectedSpace (cutSurface k).surface.carrier)
  exact Canon.bhmvSpace.finrank_le_of_collar hm ha hθ (isBoundaryCollar_cutSurface k)

variable {g : ℕ} {S : BordismB.ClosedOrientedManifold 2}
  {c : S.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
  (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation S.toOther.reverse.orientation)
    (standardHandlebodyOrientation [g]) c)

/-- A deeper core lies in a shallower open core. -/
theorem collarCore_subset_openCore {a b : ℝ} (h : a < b) : collarCore c b ⊆ openCore c a :=
  image_mono (compl_subset_compl.2 (image_mono (prod_mono_right
    (Ici_subset_Ioi.2 (Canon.StandardPair.height_lt_iff.2 h)))))

/-- A core lies in the handlebody. -/
theorem collarCore_subset (a : ℝ) :
    collarCore c a ⊆ (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3))) := by
  rintro _ ⟨z, -, rfl⟩
  exact z.2

include hc in
/-- A compact part of the handlebody lies in some open core. -/
theorem exists_subset_openCore {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hKg : K ⊆ (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ a : ℝ, ∀ b ≤ a, K ⊆ openCore c b := by
  obtain ⟨t, ht⟩ := hc.exists_disjoint (Subtype.val ⁻¹' K) (by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset (by simpa using hKg)]
    exact hK)
  obtain ⟨s, rfl⟩ := exists_height_eq t
  refine ⟨s - 1, fun b hb v hv => collarCore_subset_openCore (b := s) (by linarith) ?_⟩
  exact ⟨⟨v, hKg hv⟩, fun h => disjoint_left.1 ht hv h, rfl⟩

variable {k : ℕ} {L : BordismB.ClosedOrientedManifold 2}
  {c' : L.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [k]}
  (hc' : IsBoundaryCollar (Canon.Skein.thickeningOrientation L.toOther.reverse.orientation)
    (standardHandlebodyOrientation [k]) c')

include hc hc' in
/-- **Depths for the cut.**  If `ψ` carries the open handlebody of genus `k` into that of genus
`g` and onto a set containing the core at depth `u₁`, then there are depths `w` and `u₀ < u₁` at
which the image lies between the cores, with a given compact part of the handlebody deeper than
`w`. -/
theorem exists_depths (u₁ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hout : ∀ v ∈ standardHandlebodyUnion [k], ψ v ∈ standardHandlebodyUnion [g])
    (hin : collarCore c u₁ ⊆
      ψ '' (standardHandlebodyUnion [k] : Set (EuclideanSpace ℝ (Fin 3))))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hKk : K ⊆ (standardHandlebodyUnion [k] : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ u₀ w : ℝ, u₀ < u₁ ∧ K ⊆ openCore c' w ∧ collarCore c u₁ ⊆ ψ '' openCore c' w ∧
      ψ '' collarCore c' w ⊆ openCore c u₀ := by
  obtain ⟨a, ha⟩ := exists_subset_openCore hc'
    (K := K ∪ ψ.symm '' collarCore c u₁) (hK.union ((isCompact_collarCore hc u₁).image
      ψ.symm.continuous)) (union_subset hKk (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨v, hv, rfl⟩ := hin hx
        rwa [ψ.symm_apply_apply]))
  obtain ⟨b, hb⟩ := exists_subset_openCore hc (K := ψ '' collarCore c' a)
    ((isCompact_collarCore hc' a).image ψ.continuous) (by
      rintro _ ⟨v, hv, rfl⟩
      exact hout v (collarCore_subset a hv))
  exact ⟨min b (u₁ - 1), a, (min_le_right _ _).trans_lt (by linarith),
    subset_union_left.trans (ha a le_rfl), fun x hx => ⟨ψ.symm x,
      ha a le_rfl (Or.inr (mem_image_of_mem _ hx)), ψ.apply_symm_apply x⟩,
    hb _ (min_le_left _ _)⟩

/-- **The model cut.**  The cylinder over the extended surface is a gluing, with the weights
`0` and the Maslov index, along the cut surface: the first part is the part of the band outside
the image of the core at depth `w`, the second part the part inside. -/
theorem exists_isGluing_cutModel {S : ExtendedSurface} [Nonempty S.surface.carrier]
    {c : S.surface.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation S.surface.toOther.reverse.orientation)
      (standardHandlebodyOrientation [g]) c)
    (k : ℕ) {u₀ u₁ : ℝ} (hu : u₀ < u₁) (w : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hψ : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) ψ)
    (hinner : collarCore c u₁ ⊆
      ψ '' openCore (S := (cutSurface k).surface) (Canon.StandardCollar.collar k) w)
    (houter : ψ '' collarCore (S := (cutSurface k).surface) (Canon.StandardCollar.collar k) w ⊆
      openCore c u₀) :
    ∃ (D : ExtendedBordismB S (cutSurface k)) (C : ExtendedBordismB (cutSurface k) S)
      (j₁ : D.toBordismB.carrier → (BordismB.cylinder S.surface).carrier)
      (j₂ : C.toBordismB.carrier → (BordismB.cylinder S.surface).carrier),
      ExtendedBordismB.IsGluing D C
        (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) j₁ j₂ ∧
      D.weight = 0 ∧
      ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ ∧ ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₂ ∧
      range j₁ = {z | cylinderLine c u₀ u₁ z ∉
        ψ '' openCore (S := (cutSurface k).surface) (Canon.StandardCollar.collar k) w} ∧
      range j₂ = {z | cylinderLine c u₀ u₁ z ∈
        ψ '' collarCore (S := (cutSurface k).surface) (Canon.StandardCollar.collar k) w} ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (cutSurface k).surface.carrier, p.1.1 0 < ε →
        cylinderLine c u₀ u₁ (j₁ (D.toBordismB.outCollar p)) =
          ψ (lineCollar (S := (cutSurface k).surface) (Canon.StandardCollar.collar k)
            (w - p.1.1 0, p.2))) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (cutSurface k).surface.carrier, p.1.1 0 < ε →
        cylinderLine c u₀ u₁ (j₂ (C.toBordismB.inCollar p)) =
          ψ (lineCollar (S := (cutSurface k).surface) (Canon.StandardCollar.collar k)
            (w + p.1.1 0, p.2)) := by
  obtain ⟨W₁, W₂, j₁, j₂, hgl, h₁, h₂, hr₁, hr₂, ho, hi⟩ :=
    exists_isGluing_nestedCut hc (isBoundaryCollar_cutSurface k) hu w ψ hψ hinner houter
  obtain ⟨β, hβ, -⟩ := (cutSurface k).isLagrangian
  refine ⟨⟨W₁, 0⟩, ⟨W₂, β.maslovIndexB (W₁.pushLagrangian S.lagrangian) (cutSurface k).lagrangian
    (W₂.pullLagrangian S.lagrangian)⟩, j₁, j₂, ⟨hgl, β, hβ, ?_⟩, rfl, h₁, h₂, hr₁, hr₂, ho, hi⟩
  show (0 : ℤ) = 0 + _ - _
  rw [zero_add, sub_self]

end GilmerMasbaum

end
