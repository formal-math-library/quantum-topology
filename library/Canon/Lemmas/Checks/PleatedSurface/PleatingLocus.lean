/-
Pleated surfaces through the lifted triangulation and the action of the fundamental group.
-/
import Canon.Lemmas.Checks.PleatedSurface.FreeDeckGroup
import Canon.Lemmas.Hyperbolic.DeckHolonomy
import Canon.Lemmas.Hyperbolic.ProjectiveLift

/-!
# Pleated surfaces through the lifted triangulation

Let `p : X → S` be a universal covering of a punctured surface with an ideal triangulation `T`.
The notion `Hyperbolic.IsPleatedSurface` is stated with connected components of preimages, with
pairs of points of one fibre, and with a homomorphism to `SL₂(ℂ)`.  Here it is compared with the
definition in terms of the lifted triangulation, of the action of the fundamental group on the
universal covering, and of a homomorphism to `PSL₂(ℂ)`, the group of the orientation-preserving
isometries of hyperbolic space.

## Main definitions

* `Checks.PleatedSurface.deckAction`: the fundamental group acts on the universal covering by deck
  transformations.
* `Checks.PleatedSurface.IsPleatedAlong`: the condition on the edges and the faces of the lifted
  triangulation.

## Main results

* `Checks.PleatedSurface.isPleatedSurface_iff`: the two forms agree for a homomorphism to `SL₂(ℂ)`.
* `Checks.PleatedSurface.isFreeGroup_fundamentalGroup`, `fg_fundamentalGroup`: the fundamental group
  is free of finite rank, so that all homomorphisms to `PSL₂(ℂ)` lift to `SL₂(ℂ)`.
* `Checks.PleatedSurface.exists_isPleatedSurface_iff`: the two forms agree for a homomorphism to
  `PSL₂(ℂ)`.
-/

open Set Topology Surface Teichmuller Hyperbolic Matrix

namespace Checks.PleatedSurface

universe u

variable {S : Type u} {X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- If the loop that follows `α` and returns along `β` is trivial in the fundamental group, then
`α` and `β` are homotopic. -/
theorem mk_eq_of_fromPath_eq_one {s v w : S} (α : Path s v) (β : Path s w) (h : v = w)
    (hab : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (α.trans (β.symm.cast h rfl))) = 1) :
    Path.Homotopic.Quotient.mk β = (Path.Homotopic.Quotient.mk α).cast rfl h.symm := by
  subst h
  have h1 : (Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.mk β).symm =
      Path.Homotopic.Quotient.refl s := by
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    exact hab
  calc Path.Homotopic.Quotient.mk β
      = ((Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.mk β).symm).trans
          (Path.Homotopic.Quotient.mk β) := by rw [h1, Path.Homotopic.Quotient.refl_trans]
    _ = Path.Homotopic.Quotient.mk α := by
        rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]

/-- The deck transformations of a universal covering are the elements of the fundamental group, by
their classes. -/
theorem bijective_deckLoopHom [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {p : C(X, S)}
    (hp : IsCoveringMap p) (x₀' : X) : Function.Bijective (deckLoopHom p x₀') := by
  constructor
  · refine (injective_iff_map_eq_one _).2 fun D hD => hp.deck_eq_of_apply_eq (e := x₀') ?_
    have h := hp.monodromy_eq_of_map_eq (γ := Path.Homotopic.Quotient.refl (p x₀'))
      (ex := ⟨x₀', rfl⟩) (ey := ⟨D.1 x₀', map_deck p D x₀'⟩)
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀' (D.1 x₀')))
      (mk_eq_of_fromPath_eq_one _ _ (map_deck p D x₀').symm hD)
    rw [hp.monodromy_refl] at h
    exact (congrArg Subtype.val h).symm
  · intro γ
    obtain ⟨y, b, h, hb⟩ := Pleated.exists_path_fromPath_eq p hp (Path.refl x₀') γ
    obtain ⟨D, rfl, -⟩ := hp.existsUnique_deck h
    exact ⟨D, (deckClass_eq_deckLoopHom p D (Path.refl x₀') b).symm.trans hb⟩

variable [SimplyConnectedSpace X] (T : IdealTriangulation S F E) {p : C(X, S)}
  (hp : IsCoveringMap p)

/-- The action of the fundamental group of a triangulated surface on its universal covering: an
isomorphism onto the group of the deck transformations. -/
noncomputable def deckAction (x₀' : X) :
    FundamentalGroup S (p x₀') ≃* deckTransformations (p : X → S) :=
  have := locallyPathConnectedSpace T
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  (MulEquiv.ofBijective (deckLoopHom p x₀') (bijective_deckLoopHom hp x₀')).symm

/-- An element of the fundamental group is the class of its deck transformation. -/
theorem deckLoopHom_deckAction (x₀' : X) (γ : FundamentalGroup S (p x₀')) :
    deckLoopHom p x₀' (deckAction T hp x₀' γ) = γ :=
  (deckAction T hp x₀').symm_apply_apply γ

/-- The map `f` sends every edge of the lifted triangulation homeomorphically to a complete
geodesic and every face homeomorphically to an ideal triangle.  The faces of the lifted
triangulation are the images of the lifts `J` of the faces, and its edges are the images of their
sides. -/
def IsPleatedAlong (p : X → S) (f : X → UpperHalfSpace) : Prop :=
  ∀ (φ : F) (J : idealTriangle → X), IsFaceLift T p φ J →
    (∀ k : Fin 3, IsEmbedding ((J '' {y | (y : Fin 3 → ℝ) (k + 2) = 0}).domRestrict f) ∧
      IsGeodesicLine (f '' (J '' {y | (y : Fin 3 → ℝ) (k + 2) = 0}))) ∧
    IsEmbedding ((range J).domRestrict f) ∧ IsIdealTriangle (f '' range J)

/-- **Pleated surfaces for a homomorphism to `SL₂(ℂ)`.**  The pair `(f, ρ)` is a pleated surface
with pleating locus `T` exactly when `f` sends the edges and the faces of the lifted triangulation
homeomorphically to complete geodesics and to ideal triangles and `f (γ x) = ρ(γ) f(x)` for every
element `γ` of the fundamental group and every point `x` of the universal covering. -/
theorem isPleatedSurface_iff (hs : Function.Surjective p) (x₀' : X)
    (ρ : FundamentalGroup S (p x₀') →* SpecialLinearGroup (Fin 2) ℂ) (f : X → UpperHalfSpace) :
    IsPleatedSurface T p x₀' ρ f ↔
      IsPleatedAlong T p f ∧ ∀ γ x, f ((deckAction T hp x₀' γ).1 x) = ρ γ • f x := by
  have := locallyPathConnectedSpace T
  have := hp.isLocalHomeomorph.locallyPathConnectedSpace
  constructor
  · intro h
    refine ⟨fun φ J hJ => ⟨fun k => ?_, ?_⟩, fun γ x => ?_⟩
    · obtain ⟨y, hy⟩ := (isConnected_side k).nonempty
      rw [← connectedComponentIn_edge T hp hJ hy]
      refine h.2.2.2.1 _ _ ?_
      rw [mem_preimage, hJ.2]
      exact T.faceMap_mem_edgeSet hy
    · have hb : ∀ i, 0 < ((⟨_, Pleated.barycentre_mem_idealTriangle⟩ : idealTriangle) :
        Fin 3 → ℝ) i := fun i => by norm_num
      rw [← closure_connectedComponentIn_face T hp hJ hb]
      refine h.2.2.2.2.1 _ fun hmem => ?_
      rw [mem_preimage, hJ.2] at hmem
      obtain ⟨e, he⟩ := mem_iUnion.1 hmem
      exact T.faceMap_notMem_edgeSet_of_pos hb e he
    · rw [apply_deck_of_isPleatedSurface h, deckLoopHom_deckAction]
  · rintro ⟨h, heq⟩
    refine isPleatedSurface_of_apply_deck hp hs ?_ ?_
      (fun x y hxy => (hp.existsUnique_deck hxy).exists) fun D x => ?_
    · rintro _ x ⟨φ, k, y, rfl, hy, hyx⟩
      obtain ⟨J, hJ, rfl⟩ := exists_isFaceLift T hp φ y hyx.symm
      rw [connectedComponentIn_edge T hp hJ hy]
      exact (h φ J hJ).1 k
    · intro x hx
      obtain ⟨φ, y, hyx⟩ := T.exists_faceMap_eq (p x)
      obtain ⟨J, hJ, rfl⟩ := exists_isFaceLift T hp φ y hyx.symm
      rw [closure_connectedComponentIn_face T hp hJ fun i =>
        (idealTriangle_nonneg y.2 i).lt_of_ne fun h0 => hx ?_]
      · exact (h φ J hJ).2
      · obtain ⟨k, hk⟩ := exists_side_of_eq_zero h0.symm
        exact mem_iUnion.2 ⟨_, hyx ▸ T.faceMap_mem_edgeSet hk⟩
    · obtain ⟨γ, rfl⟩ := (deckAction T hp x₀').surjective D
      rw [heq, deckLoopHom_deckAction]

include T hp in
/-- **The fundamental group of a punctured surface with an ideal triangulation is free.** -/
theorem isFreeGroup_fundamentalGroup (hs : Function.Surjective p) (x₀' : X) :
    IsFreeGroup (FundamentalGroup S (p x₀')) :=
  have := isFreeGroup_deckTransformations T hp hs
  IsFreeGroup.ofMulEquiv (deckAction T hp x₀').symm

include T hp in
/-- The fundamental group of a punctured surface with an ideal triangulation is finitely
generated. -/
theorem fg_fundamentalGroup (hs : Function.Surjective p) (x₀' : X) :
    Group.FG (FundamentalGroup S (p x₀')) :=
  have := fg_deckTransformations T hp hs
  Group.fg_of_surjective (f := (deckAction T hp x₀').symm.toMonoidHom)
    (deckAction T hp x₀').symm.surjective

/-- **Pleated surfaces for a homomorphism to `PSL₂(ℂ)`.**  Let `r` be a homomorphism from the
fundamental group to `PSL₂(ℂ)`, where the class of a matrix `A` acts on hyperbolic space as `A`.
The map `f` is a pleated surface for a homomorphism to `SL₂(ℂ)` above `r` exactly when it sends the
edges and the faces of the lifted triangulation homeomorphically to complete geodesics and to ideal
triangles and `f (γ x) = r(γ) f(x)` for every element `γ` of the fundamental group and every point
`x` of the universal covering. -/
theorem exists_isPleatedSurface_iff (hs : Function.Surjective p) (x₀' : X)
    (r : FundamentalGroup S (p x₀') →* ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (f : X → UpperHalfSpace) :
    (∃ ρ : FundamentalGroup S (p x₀') →* SpecialLinearGroup (Fin 2) ℂ,
        (∀ γ, (ρ γ : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r γ) ∧
          IsPleatedSurface T p x₀' ρ f) ↔
      IsPleatedAlong T p f ∧ ∀ (γ) (x) (A : SpecialLinearGroup (Fin 2) ℂ),
        (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r γ →
          f ((deckAction T hp x₀' γ).1 x) = A • f x := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    rw [isPleatedSurface_iff T hp hs] at h
    exact ⟨h.1, fun γ x A hA =>
      (h.2 γ x).trans (Pleated.smul_eq_smul_of_coe_eq ((hρ γ).trans hA.symm) _)⟩
  · rintro ⟨h, heq⟩
    obtain ⟨σ, hσ⟩ := exists_lift_hom T hp hs
      (q := QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ)))
      (QuotientGroup.mk'_surjective _) (r.comp (deckAction T hp x₀').symm.toMonoidHom)
    have hσ' (γ : FundamentalGroup S (p x₀')) :
        (σ (deckAction T hp x₀' γ) : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r γ :=
      (hσ _).trans (congrArg r ((deckAction T hp x₀').symm_apply_apply γ))
    exact ⟨σ.comp (deckAction T hp x₀').toMonoidHom, hσ',
      (isPleatedSurface_iff T hp hs x₀' _ f).2 ⟨h, fun γ x => heq γ x _ (hσ' γ)⟩⟩

end Checks.PleatedSurface
