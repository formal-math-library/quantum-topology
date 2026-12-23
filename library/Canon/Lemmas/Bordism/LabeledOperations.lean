/-
Operations on labelled marked surfaces used by the axioms of a modular functor.
-/
import Canon.Bordism.LabeledMarkedSurface
import Canon.Bordism.MarkedGlueing
import Canon.Bordism.MarkedSurfaceUnion
import Canon.Bordism.MarkedSurfaceReverse
import Canon.Bordism.GlueAlong
import Canon.Lemmas.Bordism.LabeledUnion
import Canon.Lemmas.Bordism.MarkedDiffeo
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Bordism.MarkedSphere
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Bordism.Empty
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Core

/-!
# Operations on labelled marked surfaces

The axioms of a modular functor speak of the disjoint union and of the orientation reversal of
labelled marked surfaces, of the labellings `(μ, μ̂, λ)` of a marked surface which is glued at two
of its marked points, and of the glueing of morphisms.  This file holds these operations, beside
the disjoint union itself, which is `BordismB.MarkedSurface.Labeled.sum`.

## Main definitions

* `BordismB.MarkedSurface.Labeled.sumAssoc X Y Z`: the morphism which moves the brackets of a
  disjoint union of three labelled marked surfaces.
* `BordismB.MarkedSurface.Labeled.reverse X`: the orientation reversal, with the dual labels;
  `BordismB.MarkedSurface.Labeled.reverseReverse X`: the morphism from `X` to its double reversal.
* `BordismB.MarkedSurface.Glueing.label G l μ`: the labelling `(μ, μ̂, λ)` of the surface which
  is glued; `BordismB.MarkedSurface.Glueing.label_left`, `label_right`, `label_collapse`: its
  values.
* `BordismB.MarkedSurface.Glueing.IsGluedMorphism G G₂ f f'`: the morphism `f'` of the glued
  surfaces is glued from the morphism `f`.
-/

open CategoryTheory
open ModularFunctor (LabelSet)
open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H M'']

/-- The differential of the map `(M ⊕ M') ⊕ M'' → M ⊕ (M' ⊕ M'')` which moves the brackets, at a
point of `M`, is the identity. -/
theorem mfderiv_sumAssoc_inl_inl (a : M) (v : E) :
    mfderiv I I (Equiv.sumAssoc M M' M'') (Sum.inl (Sum.inl a)) v = v := by
  have e : mfderiv I I (Equiv.sumAssoc M M' M'') (Sum.inl (Sum.inl a)) = mfderiv I I id a := by
    rw [← mfderiv_comp_inl, ← mfderiv_comp_inl]
    exact mfderiv_inl_comp id a
  rw [e, mfderiv_id]
  rfl

/-- The differential of the map `(M ⊕ M') ⊕ M'' → M ⊕ (M' ⊕ M'')` which moves the brackets, at a
point of `M'`, is the identity. -/
theorem mfderiv_sumAssoc_inl_inr (b : M') (v : E) :
    mfderiv I I (Equiv.sumAssoc M M' M'') (Sum.inl (Sum.inr b)) v = v := by
  have e : mfderiv I I (Equiv.sumAssoc M M' M'') (Sum.inl (Sum.inr b)) = mfderiv I I id b := by
    rw [← mfderiv_comp_inl, ← mfderiv_comp_inr]
    exact (mfderiv_inr_comp (Sum.inl ∘ id) b).trans (mfderiv_inl_comp id b)
  rw [e, mfderiv_id]
  rfl

/-- The differential of the map `(M ⊕ M') ⊕ M'' → M ⊕ (M' ⊕ M'')` which moves the brackets, at a
point of `M''`, is the identity. -/
theorem mfderiv_sumAssoc_inr (c : M'') (v : E) :
    mfderiv I I (Equiv.sumAssoc M M' M'') (Sum.inr c) v = v := by
  have e : mfderiv I I (Equiv.sumAssoc M M' M'') (Sum.inr c) = mfderiv I I id c := by
    rw [← mfderiv_comp_inr]
    exact (mfderiv_inr_comp (Sum.inr ∘ id) c).trans (mfderiv_inr_comp id c)
  rw [e, mfderiv_id]
  rfl

end Manifold

namespace BordismB

namespace MarkedSurface

/-- A diffeomorphism of surfaces whose differential at a point is the identity of the plane
carries each ray at that point to itself. -/
theorem Morphism.ray_map_eq_of_mfderiv_eq {S₁ S₂ : MarkedSurface}
    (f : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier) (x : S₁.surface.carrier)
    (h : ∀ v : EuclideanSpace ℝ (Fin 2), mfderiv (𝓡 2) (𝓡 2) f x v = v)
    (r : Module.Ray ℝ (TangentSpace (𝓡 2) x)) :
    Module.Ray.map (f.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero x).toLinearEquiv r =
      r := by
  induction r using Module.Ray.ind with
  | h v hv =>
    rw [Module.Ray.map_apply]
    congr 1
    exact h v

/-- The inverse `(f⁻¹, -s)` of a morphism of marked surfaces which preserves two labellings
preserves them. -/
theorem Morphism.preservesLabels_inv {Λ : Type*} {S₁ S₂ : MarkedSurface} {f : Morphism S₁ S₂}
    {l₁ : S₁.points → Λ} {l₂ : S₂.points → Λ} (hf : f.PreservesLabels l₁ l₂) :
    f.inv.PreservesLabels l₂ l₁ := by
  obtain ⟨c, s⟩ := f
  induction c using Quot.ind with | mk φ => ?_
  refine Morphism.preservesLabels_of_mk ⟨φ.1.symm, φ.2.symm⟩ (Morphism.invClass_mk φ).symm
    fun q => ?_
  exact (hf φ rfl ⟨φ.1.symm q, (φ.2.symm.apply_mem_points_iff q).2 q.2⟩).symm.trans
    (congrArg l₂ (Subtype.ext (φ.1.apply_symm_apply q)))

/-- The map `(Σ₁ ⊔ Σ₂) ⊔ Σ₃ → Σ₁ ⊔ (Σ₂ ⊔ Σ₃)` which moves the brackets is a diffeomorphism of
marked surfaces. -/
theorem isMarkedDiffeo_sumAssoc (S T U : MarkedSurface) :
    Morphism.IsMarkedDiffeo ((S.union T).union U) (S.union (T.union U))
      (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface) := by
  refine ⟨ClosedOrientedManifold.preserves_sumAssoc _ _ _, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨((a | b) | c), h, rfl⟩
      · exact Finset.mem_coe.2 (Finset.inl_mem_disjSum.2
          (Finset.inl_mem_disjSum.1 (Finset.inl_mem_disjSum.1 (Finset.mem_coe.1 h))))
      · exact Finset.mem_coe.2 (Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2
          (Finset.inr_mem_disjSum.1 (Finset.inl_mem_disjSum.1 (Finset.mem_coe.1 h)))))
      · exact Finset.mem_coe.2 (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2
          (Finset.inr_mem_disjSum.1 (Finset.mem_coe.1 h))))
    · rcases x with a | b | c
      · exact fun h => ⟨Sum.inl (Sum.inl a), Finset.mem_coe.2 (Finset.inl_mem_disjSum.2
          (Finset.inl_mem_disjSum.2 (Finset.inl_mem_disjSum.1 (Finset.mem_coe.1 h)))), rfl⟩
      · exact fun h => ⟨Sum.inl (Sum.inr b), Finset.mem_coe.2 (Finset.inl_mem_disjSum.2
          (Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.1
            (Finset.inr_mem_disjSum.1 (Finset.mem_coe.1 h))))), rfl⟩
      · exact fun h => ⟨Sum.inr c, Finset.mem_coe.2 (Finset.inr_mem_disjSum.2
          (Finset.inr_mem_disjSum.1 (Finset.inr_mem_disjSum.1 (Finset.mem_coe.1 h)))), rfl⟩
  · rintro ⟨((a | b) | c), h⟩ hp
    · exact (Morphism.ray_map_eq_of_mfderiv_eq (S₁ := (S.union T).union U)
        (S₂ := S.union (T.union U)) _ _
        (fun v => Manifold.mfderiv_sumAssoc_inl_inl a v) _).symm
    · exact (Morphism.ray_map_eq_of_mfderiv_eq (S₁ := (S.union T).union U)
        (S₂ := S.union (T.union U)) _ _
        (fun v => Manifold.mfderiv_sumAssoc_inl_inr b v) _).symm
    · exact (Morphism.ray_map_eq_of_mfderiv_eq (S₁ := (S.union T).union U)
        (S₂ := S.union (T.union U)) _ _
        (fun v => Manifold.mfderiv_sumAssoc_inr c v) _).symm

/-- The identity is a diffeomorphism of marked surfaces from a marked surface to its double
orientation reversal. -/
theorem isMarkedDiffeo_refl_reverse_reverse (S : MarkedSurface) :
    Morphism.IsMarkedDiffeo S S.opposite.opposite (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) := by
  refine ⟨S.surface.preserves_refl_reverse_reverse, Set.image_id _, fun p hp => ?_⟩
  refine (Morphism.ray_map_eq_of_mfderiv_eq (S₁ := S) (S₂ := S.opposite.opposite) _ _
    (fun v => ?_) _).symm
  change mfderiv (𝓡 2) (𝓡 2) id (p : S.surface.carrier) v = v
  rw [mfderiv_id]
  rfl

/-- The identity is a diffeomorphism of marked surfaces from the disjoint union of the
orientation reversals of two marked surfaces to the orientation reversal of their disjoint
union. -/
theorem isMarkedDiffeo_refl_reverse_sum (S T : MarkedSurface) :
    Morphism.IsMarkedDiffeo (S.opposite.union T.opposite) (S.union T).opposite
      (Diffeomorph.refl (𝓡 2) (S.surface.carrier ⊕ T.surface.carrier) ∞) := by
  have key : ∀ (x : S.surface.carrier ⊕ T.surface.carrier) (v : EuclideanSpace ℝ (Fin 2)),
      mfderiv (𝓡 2) (𝓡 2) (Diffeomorph.refl (𝓡 2) (S.surface.carrier ⊕ T.surface.carrier) ∞) x
        v = v := fun x v => by
    change mfderiv (𝓡 2) (𝓡 2) id x v = v
    rw [mfderiv_id]
    rfl
  refine ⟨S.surface.preserves_refl_reverse_sum T.surface, Set.image_id _, ?_⟩
  rintro ⟨(a | b), h⟩ hp
  · exact (Morphism.ray_map_eq_of_mfderiv_eq (S₁ := S.opposite.union T.opposite)
      (S₂ := (S.union T).opposite) _ _ (key _) _).symm
  · exact (Morphism.ray_map_eq_of_mfderiv_eq (S₁ := S.opposite.union T.opposite)
      (S₂ := (S.union T).opposite) _ _ (key _) _).symm

/-- The **empty marked surface**: the empty surface, with no marked point and the zero
Lagrangian subgroup. -/
def empty : MarkedSurface where
  surface := ClosedOrientedManifold.empty 2
  points := ∅
  ray := fun p => absurd p.2 (Finset.notMem_empty _)
  lagrangian := ⊥
  isIntegralLagrangian :=
    haveI : Subsingleton (singularCohomologyB ℤ (ClosedOrientedManifold.empty 2).carrier ℤ 1) :=
      subsingleton_singularCohomology_of_subsingleton ℤ _ ℤ one_ne_zero
    (ClosedOrientedManifold.empty 2).isIntegralLagrangian_of_subsingleton
      (z := 0) ⟨finrank_euclideanSpace_fin, by rw [map_zero]; exact Submodule.zero_mem _,
        fun x => isEmptyElim x⟩ ⊥

/-- The marked point `p` of `S`, as a marked point of the orientation reversal of `S`. -/
def reversePoint (S : MarkedSurface) (p : S.points) : S.opposite.points :=
  p

/-- The marked point of the disjoint union `S ⊔ T` which is the marked point `p` of `S`. -/
def sumInl (S T : MarkedSurface) (p : S.points) : (S.union T).points :=
  ⟨Sum.inl p.1, Finset.inl_mem_disjSum.2 p.2⟩

/-- The marked point of the disjoint union `S ⊔ T` which is the marked point `p` of `T`. -/
def sumInr (S T : MarkedSurface) (p : T.points) : (S.union T).points :=
  ⟨Sum.inr p.1, Finset.inr_mem_disjSum.2 p.2⟩

namespace Glueing

variable {Λ : Type} [LabelSet Λ] {S S' T T' : MarkedSurface} {p q : S.points}
  {p₂ q₂ : T.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}

/-- Each marked point `x` of `S` other than the two points `p` and `q` of the glueing lies
under exactly one marked point of the glued surface. -/
theorem existsUnique_collapse_eq (G : S.Glueing p q c S') (x : S.points) (hp : x ≠ p)
    (hq : x ≠ q) : ∃! y : S'.points, G.collapse y = x := by
  have hx : (x : S.surface.carrier) ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ :
      Set S.surface.carrier) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => hp (Subtype.ext h), fun h => hq (Subtype.ext h)⟩
  obtain ⟨y, hy, hyx⟩ := G.bijOn_collapse.surjOn hx
  refine ⟨⟨y, (G.mem_points_iff y).2 ⟨hy, hyx ▸ x.2⟩⟩, hyx, fun z hz => Subtype.ext ?_⟩
  exact G.bijOn_collapse.injOn ((G.mem_points_iff z).1 z.2).1 hy (hz.trans hyx.symm)

open Classical in
/-- The labelling `(μ, μ̂, λ)` of `S` for glueing data `G` of `S` at `(p, q)` onto `S'`, a
labelling `λ` of `S'` and a label `μ`: the label `μ` at `p`, its dual `μ̂` at `q`, and at each
other marked point `x` of `S` the label which `λ` gives to the one marked point `y` of `S'`
which the collapse sends to `x`. -/
def label (G : S.Glueing p q c S') (l : S'.points → Λ) (μ : Λ) (x : S.points) : Λ :=
  if hp : x = p then μ else if hq : x = q then LabelSet.dual μ else
    l (Finset.choose (fun y : S'.points => G.collapse y = x) Finset.univ
      (by simpa using G.existsUnique_collapse_eq x hp hq))

/-- The labelling `(μ, μ̂, λ)` gives the label `μ` to the first point of the glueing. -/
theorem label_left (G : S.Glueing p q c S') (l : S'.points → Λ) (μ : Λ) : G.label l μ p = μ :=
  dif_pos rfl

/-- The labelling `(μ, μ̂, λ)` gives the dual label `μ̂` to the second point of the glueing. -/
theorem label_right (G : S.Glueing p q c S') (l : S'.points → Λ) (μ : Λ) :
    G.label l μ q = LabelSet.dual μ := by
  rw [label, dif_neg (Ne.symm G.isGlueingMap.1), dif_pos rfl]

open Classical in
/-- The labelling `(μ, μ̂, λ)` gives to the marked point under a marked point `y` of the glued
surface the label of `y`. -/
theorem label_collapse (G : S.Glueing p q c S') (l : S'.points → Λ) (μ : Λ) (y : S'.points)
    (x : S.points) (hx : G.collapse y = x) : G.label l μ x = l y := by
  have hy := ((G.mem_points_iff y).1 y.2).1
  have hmem := G.bijOn_collapse.mapsTo hy
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
  have hp : x ≠ p := fun h => hmem.1 (hx.trans (congrArg Subtype.val h))
  have hq : x ≠ q := fun h => hmem.2 (hx.trans (congrArg Subtype.val h))
  rw [label, dif_neg hp, dif_neg hq]
  exact congrArg l ((G.existsUnique_collapse_eq x hp hq).unique
    (Finset.choose_property (fun y : S'.points => G.collapse y = x) Finset.univ _) hx)

/-- The morphism `f'` between the glued surfaces is **glued from** the morphism `f` of marked
surfaces, for glueing data `G` of `S` at `(p, q)` and `G₂` of `T` at `(p₂, q₂)`: the two
morphisms have the same integer, and they are the classes of diffeomorphisms `h` of `S` onto `T`
and `h'` of the glued surfaces such that `h` sends `p` to `p₂` and `q` to `q₂` and, off the
seam, `h'` lies over `h` through the two collapses. -/
def IsGluedMorphism (G : S.Glueing p q c S') (G₂ : T.Glueing p₂ q₂ c₂ T') (f : Morphism S T)
    (f' : Morphism S' T') : Prop :=
  f'.weight = f.weight ∧ ∃ (h : Morphism.MarkedDiffeo S T) (h' : Morphism.MarkedDiffeo S' T'),
    Quot.mk _ h = f.isotopyClass ∧ Quot.mk _ h' = f'.isotopyClass ∧
      h.1 p = p₂ ∧ h.1 q = q₂ ∧
        ∀ y ∉ Set.range G.seam, G₂.collapse (h'.1 y) = h.1 (G.collapse y)

/-- The identity of the glued surface is glued from the identity. -/
theorem isGluedMorphism_id (G : S.Glueing p q c S') :
    G.IsGluedMorphism G (Morphism.id S) (Morphism.id S') :=
  ⟨rfl, ⟨_, Morphism.isMarkedDiffeo_refl S⟩, ⟨_, Morphism.isMarkedDiffeo_refl S'⟩, rfl, rfl, rfl,
    rfl, fun _ _ => rfl⟩

end Glueing

namespace Labeled

variable {Λ : Type}

/-- The morphism of labelled marked surfaces `(X ⊔ Y) ⊔ Z → X ⊔ (Y ⊔ Z)` which moves the
brackets: the isotopy class of the map which is the identity on each of the three surfaces,
with the integer `0`. -/
def sumAssoc (X Y Z : Labeled Λ) : (X.sum Y).sum Z ⟶ X.sum (Y.sum Z) :=
  ⟨⟨Quot.mk _ ⟨ClosedOrientedManifold.sumAssoc X.1.surface Y.1.surface Z.1.surface,
    isMarkedDiffeo_sumAssoc X.1 Y.1 Z.1⟩, 0⟩,
    Morphism.preservesLabels_of_mk _ rfl (by
      rintro ⟨((a | b) | c), h⟩ <;> rfl)⟩

variable [LabelSet Λ]

/-- The orientation reversal `(−Σ, λ̂)` of a labelled marked surface `(Σ, λ)`: the orientation
reversal of the marked surface, each marked point with the dual of its label. -/
def reverse (X : Labeled Λ) : Labeled Λ :=
  mk X.1.opposite fun p => LabelSet.dual (X.label p)

/-- The morphism of labelled marked surfaces from `(Σ, λ)` to its double orientation reversal:
the isotopy class of the identity map, with the integer `0`. -/
def reverseReverse (X : Labeled Λ) : X ⟶ X.reverse.reverse :=
  ⟨⟨Quot.mk _ ⟨Diffeomorph.refl (𝓡 2) X.1.surface.carrier ∞,
    isMarkedDiffeo_refl_reverse_reverse X.1⟩, 0⟩,
    Morphism.preservesLabels_of_mk _ rfl fun x => LabelSet.dual_dual (X.label x)⟩

/-- The morphism of labelled marked surfaces from the disjoint union of the orientation
reversals of `X` and `Y` to the orientation reversal of their disjoint union: the isotopy class
of the identity map, with the integer `0`. -/
def reverseSum (X Y : Labeled Λ) : X.reverse.sum Y.reverse ⟶ (X.sum Y).reverse :=
  ⟨⟨Quot.mk _ ⟨Diffeomorph.refl (𝓡 2) (X.1.surface.carrier ⊕ Y.1.surface.carrier) ∞,
    isMarkedDiffeo_refl_reverse_sum X.1 Y.1⟩, 0⟩,
    Morphism.preservesLabels_of_mk _ rfl (by
      rintro ⟨(a | b), h⟩ <;> rfl)⟩

end Labeled

end MarkedSurface

end BordismB
