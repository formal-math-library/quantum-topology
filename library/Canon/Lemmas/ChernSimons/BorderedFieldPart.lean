/-
Maps of bordered fields: bundle maps over diffeomorphisms, and inclusions of parts.
-/
import Canon.Lemmas.ChernSimons.BorderedMaps
import Canon.Lemmas.ChernSimons.FieldPart
import Canon.Lemmas.Links2.StatedSkein.OpenEmbedding
import Canon.Lemmas.Manifold.CornerInverse
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Maps of bordered fields and parts of disjoint unions

In the literature a morphism of connections with a section over the boundary is a bundle map over an
orientation-preserving diffeomorphism that pulls back the connection and the section.  These are the
maps of bordered fields that are onto.  Every other map of bordered fields is the inclusion of a
part of a disjoint union.

## Main definitions and results

* `ChernSimons.BorderedField.existsUnique_hom_iff`: the maps that are onto.
* `ChernSimons.BorderedField.part`: the part of a field over an open and closed part of the surface.
* `ChernSimons.BorderedField.Hom.exists_isUnion`: every map of bordered fields is the inclusion of a
  part of a disjoint union.
-/

open Bundle MulOpposite Set Function TopologicalSpace Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.BorderedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {W' W : BorderedField I G}

/-- A map of bordered fields is determined by its map of bundles. -/
theorem Hom.injective_mapOf : Injective (Hom.map : Hom W' W → _) := by
  rintro ⟨b, hb, hi, ho, m, hm, hp, hr⟩ ⟨c, hc, hi', ho', n, hn, hq, hs⟩ (rfl : m = n)
  obtain rfl : b = c := W'.bundle.surjective_proj.injective_comp_right
    (funext fun q => (hp q).symm.trans (hq q))
  rfl

/-- **Maps of bordered fields onto a surface are the morphisms of the source.** A map `ψ : Q' → Q`
of the bundles belongs to a map of bordered fields over a map onto `Y`, and then to one only,
exactly if it is a bundle map (smooth and equivariant) that covers an orientation-preserving
diffeomorphism `f : Y' → Y`, pulls the connection `η` back to `η'`, and satisfies `r' = ψ⁻¹ r` over
the boundary. -/
theorem existsUnique_hom_iff (ψ : W'.bundle.E → W.bundle.E) :
    (∃! h : Hom W' W, Surjective h.base ∧ h.map = ψ) ↔
      ContMDiff W'.IQ W.IQ ∞ ψ ∧ (∀ (g : G) q, ψ (op g • q) = op g • ψ q) ∧
      (∃ f : W'.carrier ≃ₘ⟮W'.IY, W.IY⟯ W.carrier, W'.orientation.Preserves W.orientation f ∧
        (∀ q, W.bundle.proj (ψ q) = f (W'.bundle.proj q)) ∧
        ∀ x y, W.incl y = f (W'.incl x) → ψ (W'.boundarySection x) = W.boundarySection y) ∧
      ∀ q v, W'.connection q v = W.connection (ψ q) (mfderiv W'.IQ W.IQ ψ q v) := by
  constructor
  · rintro ⟨h, ⟨hs, rfl⟩, -⟩
    obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_eq_of_isClosedMap h.contMDiff_base
      ⟨h.injective_base, hs⟩ h.contMDiff_base.continuous.isClosedMap
      fun x => (h.preserves x).bijective_mfderiv
    refine ⟨h.mem_connectionMaps.1, h.mem_connectionMaps.2.1, ⟨e, he ▸ h.preserves,
      he ▸ h.proj_map, fun x y hxy => ?_⟩, fun q v => ?_⟩
    · obtain ⟨z, hz, hz'⟩ := h.map_boundarySection x
      rw [← hz', W.injective_incl (hxy.trans ((congrFun he _).trans hz.symm))]
    · rw [← h.mem_connectionMaps.2.2 q]
      rfl
  · rintro ⟨hψ, hg, ⟨f, hf, hp, hr⟩, hc⟩
    refine ⟨⟨f, f.contMDiff, f.injective, hf, ψ,
      ⟨hψ, hg, fun q => ContinuousLinearMap.ext fun v => (hc q v).symm⟩, hp, fun x => ?_⟩,
      ⟨f.surjective, rfl⟩, fun _ hl => Hom.injective_mapOf hl.2⟩
    obtain ⟨y, hy⟩ : f (W'.incl x) ∈ range W.incl := by
      rw [W.range_incl, ← mem_preimage,
        f.isLocalDiffeomorph.preimage_boundary (by simp), ← W'.range_incl]
      exact mem_range_self x
    exact ⟨y, hy, (hr x y hy).symm⟩

variable (W) (U : Clopens W.carrier)

/-- The boundary of an open and closed part of the surface. -/
abbrev boundaryPart : Clopens W.circles.carrier :=
  ⟨W.incl ⁻¹' U, U.isClopen.preimage W.contMDiff_incl.continuous⟩

variable {W} {U} in
/-- The boundary section takes its values in the part of the bundle over `U` on the boundary of
`U`. -/
theorem boundarySection_mem_over (x : (W.boundaryPart U).toOpens) :
    W.boundarySection x ∈ W.bundle.over U.toOpens := by
  show W.bundle.proj (W.boundarySection x) ∈ U
  rw [W.proj_boundarySection]
  exact x.2

/-- The part of a bordered field over an open and closed part of the surface. -/
@[reducible] def part : BorderedField I G :=
  haveI := compactSpace_clopens U
  haveI := compactSpace_clopens (W.boundaryPart U)
  { EY := W.EY
    HY := W.HY
    IY := W.IY
    carrier := U.toOpens
    finrank_eq := W.finrank_eq
    orientation := W.orientation.restrictOpens U.toOpens
    circles := ⟨(W.boundaryPart U).toOpens,
      W.circles.orientation.restrictOpens (W.boundaryPart U).toOpens⟩
    incl := fun x => ⟨W.incl x, x.2⟩
    contMDiff_incl := (ContMDiff.subtypeVal_comp_iff U.toOpens _).1
      (W.contMDiff_incl.comp contMDiff_subtype_val)
    isBoundary := W.isBoundary.comapOpens U.toOpens
    EQ := W.EQ
    HQ := W.HQ
    IQ := W.IQ
    bundle := W.bundle.restrict U.toOpens
    isSmooth := W.isSmooth.restrict U.toOpens
    connection := fun p : W.bundle.over U.toOpens =>
      W.connection p ∘L mfderiv W.IQ W.IQ (Subtype.val : W.bundle.over U.toOpens → W.bundle.E) p
    isConnection := W.isConnection.restrict U.toOpens
    boundarySection := fun x => ⟨W.boundarySection x, boundarySection_mem_over x⟩
    contMDiff_boundarySection := (ContMDiff.subtypeVal_comp_iff (W.bundle.over U.toOpens) _).1
      (W.contMDiff_boundarySection.comp contMDiff_subtype_val)
    proj_boundarySection := fun x => Subtype.ext (W.proj_boundarySection x) }

/-- The inclusion of a part of a bordered field. -/
def partHom : Hom (W.part U) W where
  base := Subtype.val
  contMDiff_base := contMDiff_subtype_val (I := W.IY) (U := U.toOpens)
  injective_base := Subtype.val_injective
  preserves := W.orientation.restrictOpens_preserves U.toOpens
  map := Subtype.val
  mem_connectionMaps := ⟨contMDiff_subtype_val (I := W.IQ) (U := W.bundle.over U.toOpens),
    fun _ _ => rfl, fun _ => rfl⟩
  proj_map _ := rfl
  map_boundarySection x := ⟨x, rfl, rfl⟩

variable {W}

/-- The map of surfaces of a map of bordered fields is open. -/
theorem Hom.isOpenMap (h : Hom W' W) : IsOpenMap h.base :=
  Brouwer.isOpenMap_of_injective_of_boundary (I := W'.IY) (I' := W.IY)
    (W'.finrank_eq.trans W.finrank_eq.symm) h.contMDiff_base.continuous h.injective_base
    fun _ hx => by
      obtain ⟨x, rfl⟩ := W'.range_incl.ge hx
      obtain ⟨y, hy, -⟩ := h.map_boundarySection x
      exact W.range_incl.le ⟨y, hy⟩

/-- **Every map of bordered fields is the inclusion of a part of a disjoint union**: its source and
some other bordered field together make up the field that it goes to. -/
theorem Hom.exists_isUnion (h : Hom W' W) :
    ∃ (W'' : BorderedField I G) (k : Hom W'' W), IsUnion h k := by
  let U : Clopens W.carrier := ⟨(range h.base)ᶜ, IsClopen.compl
    ⟨(isCompact_range h.contMDiff_base.continuous).isClosed, h.isOpenMap.isOpen_range⟩⟩
  refine ⟨W.part U, W.partHom U, isUnion_of_isCompl _ _ ?_⟩
  rw [show range (W.partHom U).base = (range h.base)ᶜ from Subtype.range_val]
  exact isCompl_compl

end ChernSimons.BorderedField
