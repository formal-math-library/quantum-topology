/-
Compact oriented surfaces with a collar of the boundary as bordisms; the complexity of a
two-dimensional bordism.
-/
import Canon.Lemmas.Bordism.SurfaceBoundaryCollar
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Surface.ChiMinus

/-!
# Compact oriented surfaces as bordisms

A compact oriented smooth manifold with boundary, together with a collar of its boundary, is a
bordism from the empty manifold to the base of the collar.  In dimension two the classification
of the two-dimensional bordisms (`BordismB.isTyped`) then shows that the surface is a finite
union of surfaces of finite type, so that it has a complexity `χ₋`.

A compact oriented smooth surface has such a collar: its boundary, with the restricted charts
and the orientation induced by the surface (outward normal first), is a closed oriented
1-manifold, and `Manifold.exists_collar_boundary` gives the collar.  So every compact oriented
smooth surface with boundary is a bordism and has a complexity.

## Main results

* `BordismB.hasChiMinus`: a two-dimensional bordism has a complexity, the sum over its
  components `c` of the contributions of the types `(genus W c, endCount W c)`.
* `BordismB.exists_homeomorph_of_collar`: a compact oriented manifold with a collar of its
  boundary is the carrier of a bordism from the empty manifold to the base of the collar.
* `BordismB.exists_hasChiMinus_of_collar`: a compact oriented smooth surface with a collar of
  its boundary has a complexity.
* `BordismB.exists_bordism_of_compact`: a compact oriented smooth surface is the carrier of a
  bordism from the empty 1-manifold to its boundary.
* `BordismB.exists_hasChiMinus_of_compact`: a compact oriented smooth surface has a complexity.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- **The complexity of a two-dimensional bordism.**  A two-dimensional oriented bordism is a
finite union of compact orientable surfaces of finite type, its components; its complexity `χ₋`
is the sum of the contributions of their types. -/
theorem hasChiMinus {M N : ClosedOrientedManifold 1} (W : BordismB M N) :
    Surface.HasChiMinus W.carrier
      (∑ c, Surface.chiMinusOfType (genus W c) (endCount W c)) := by
  refine Surface.hasChiMinus_of_fintype (fun c => ConnectedComponents.mk ⁻¹' {c}) _ _
    (fun c => ?_) (fun c c' h => ?_) ?_ (isTyped W)
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent
  · exact Set.disjoint_left.2 fun x hx hx' => h (hx.symm.trans hx')
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨ConnectedComponents.mk x, rfl⟩

section Collar

variable {m : ℕ} {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) F] [IsManifold (𝓡∂ (m + 1)) ∞ F]

/-- **A compact oriented manifold with a collar is a bordism.**  Let `F` be a compact oriented
smooth manifold with boundary and `c` a collar of its boundary: an injective local diffeomorphism
of `[0, ∞) × M` into `F`, for a closed oriented manifold `M`, which reverses the orientations and
whose bottom `{0} × M` is the boundary of `F`.  Then `F` is the carrier of a bordism from the
empty manifold to `M`. -/
theorem exists_homeomorph_of_collar (o : Manifold.Orientation (𝓡∂ (m + 1)) F)
    (M : ClosedOrientedManifold m) (c : EuclideanHalfSpace 1 × M.carrier → F)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hinj : Function.Injective c)
    (hrev : (halfLine.prod M.orientation).Reverses o c)
    (hbd : (𝓡∂ (m + 1)).boundary F = c '' {p | p.1.1 0 = 0}) :
    ∃ W : BordismB (ClosedOrientedManifold.empty m) M, Nonempty (W.carrier ≃ₜ F) :=
  ⟨{  carrier := F
      orientation := o
      inCollar := fun p => isEmptyElim p.2
      outCollar := c
      isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
      injective_inCollar := fun p => isEmptyElim p.2
      preserves_inCollar := fun p => isEmptyElim p.2
      isLocalDiffeomorph_outCollar := hc
      injective_outCollar := hinj
      reverses_outCollar := hrev
      disjoint_range := by
        rw [Set.range_eq_empty
          (fun p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.empty m).carrier =>
            (isEmptyElim p.2 : F))]
        exact Set.empty_disjoint _
      boundary_eq := hbd.trans ((Set.empty_union _).symm.trans
        (congrArg (fun s => s ∪ _) (Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _)).symm)) },
    ⟨Homeomorph.refl F⟩⟩

end Collar

/-- **A compact oriented surface with a collar has a complexity.**  A compact oriented smooth
surface with boundary which has a collar of its boundary is a finite union of surfaces of finite
type, so it has a complexity `χ₋`. -/
theorem exists_hasChiMinus_of_collar {F : Type} [TopologicalSpace F] [T2Space F]
    [CompactSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation (𝓡∂ 2) F) (M : ClosedOrientedManifold 1)
    (c : EuclideanHalfSpace 1 × M.carrier → F)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Function.Injective c)
    (hrev : (halfLine.prod M.orientation).Reverses o c)
    (hbd : (𝓡∂ 2).boundary F = c '' {p | p.1.1 0 = 0}) :
    ∃ k : ℕ, Surface.HasChiMinus F k := by
  obtain ⟨W, ⟨e⟩⟩ := exists_homeomorph_of_collar o M c hc hinj hrev hbd
  exact ⟨_, (hasChiMinus W).of_homeomorph e⟩

section Compact

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- **A compact oriented surface is a bordism.**  A compact oriented smooth surface with boundary
is the carrier of a bordism from the empty 1-manifold to its boundary, a closed oriented
1-manifold: the out-collar is the smooth collar of the boundary. -/
theorem exists_bordism_of_compact (o : Manifold.Orientation (𝓡∂ 2) F) :
    ∃ (M : ClosedOrientedManifold 1) (W : BordismB (ClosedOrientedManifold.empty 1) M),
      Nonempty (W.carrier ≃ₜ F) := by
  obtain ⟨M, c, hc, hinj, hrev, hbd⟩ := exists_collar_of_compact o
  exact ⟨M, exists_homeomorph_of_collar o M c hc hinj hrev hbd⟩

/-- **A compact oriented surface has a complexity.**  A compact oriented smooth surface with
boundary is a finite union of surfaces of finite type, so it has a complexity `χ₋`. -/
theorem exists_hasChiMinus_of_compact (o : Manifold.Orientation (𝓡∂ 2) F) :
    ∃ k : ℕ, Surface.HasChiMinus F k := by
  obtain ⟨M, c, hc, hinj, hrev, hbd⟩ := exists_collar_of_compact o
  exact exists_hasChiMinus_of_collar o M c hc hinj hrev hbd

end Compact

end BordismB
