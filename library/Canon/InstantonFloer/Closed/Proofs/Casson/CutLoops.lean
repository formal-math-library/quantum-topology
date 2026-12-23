/-
The generating loops of the pieces of a cut along a slab.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarSides
import Canon.InstantonFloer.Closed.Proofs.Casson.SlabMatch

/-!
# Generating loops of the cut pieces

The free generators of the two sides and the generators of the surface have loops whose images
generate the groups of what is below a height, of what is above one and of a slab: the loops on
which the periods of the cut complex are read.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_lowerLoops`,
  `FarTopology.InstantonClosed.Casson.CollarLayers.exists_upperLoops`,
  `FarTopology.InstantonClosed.Casson.CollarLayers.exists_slabGenerators`: the loops.
-/

open Set Function InstantonFloer.Closed
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FarTopology.InstantonClosed.Casson

/-- Loops of generators have images generating the target of a map onto on the groups. -/
theorem exists_generatingLoops {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (hf : Surjective (FundamentalGroup.map f x)) {κ : Type*}
    (γ : κ → FundamentalGroup X x) (hγ : Subgroup.closure (range γ) = ⊤) :
    ∃ p : κ → Path x x,
      (∀ i, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i)) = γ i) ∧
      Subgroup.closure (range fun i => FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((p i).map f.continuous))) = ⊤ := by
  choose p hp using fun i => (Path.Homotopic.Quotient.mk_surjective (γ i) :
    ∃ p : Path x x, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = γ i)
  refine ⟨p, hp, ?_⟩
  have hr : (fun i => FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((p i).map f.continuous))) = FundamentalGroup.map f x ∘ γ :=
    funext fun i => by rw [comp_apply, ← hp i]; rfl
  rw [hr, range_comp, ← MonoidHom.map_closure, hγ, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top]
  exact hf

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ}

namespace CollarLayers

variable (C : CollarLayers o g)

omit [T2Space M] in
/-- Images of free generators under an isomorphism generate. -/
theorem closure_range_of_mulEquiv {G : Type*} [Group G] (φ : FreeGroup (Fin g) ≃* G) :
    Subgroup.closure (range fun i => φ (FreeGroup.of i)) = ⊤ := by
  rw [show (fun i => φ (FreeGroup.of i)) = φ.toMonoidHom ∘ FreeGroup.of from rfl, range_comp,
    ← MonoidHom.map_closure, FreeGroup.closure_range_of, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top]
  exact φ.surjective

/-- **Loops of the first side** generate what is below a positive height. -/
theorem exists_lowerLoops (a : ℝ) :
    ∃ p : Fin g → Path (Set.inclusion inter_subset_left (C.inclusion C.base) : C.U)
        (Set.inclusion inter_subset_left (C.inclusion C.base)),
      (∀ i, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i)) =
        C.freeLeft (FreeGroup.of i)) ∧
      Subgroup.closure (range fun i => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((p i).map (continuous_inclusion (subset_union_left : C.U ⊆ C.below a))))) = ⊤ :=
  exists_generatingLoops _ _ (C.surjective_map_below (a := a) _) _
    (closure_range_of_mulEquiv C.freeLeft)

/-- **Loops of the second side**, pushed up to the height `b`, generate what is above `a`. -/
theorem exists_upperLoops {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ (r : C(↥C.V, ↥(C.above a))) (p : Fin g →
        Path (Set.inclusion inter_subset_right (C.inclusion C.base) : C.V)
          (Set.inclusion inter_subset_right (C.inclusion C.base))),
      (∀ q, (r (C.rightInclusion q) : M) = C.collar (q, b)) ∧
      (∀ i, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i)) =
        C.freeRight (FreeGroup.of i)) ∧
      Subgroup.closure (range fun i => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((p i).map r.continuous))) = ⊤ := by
  have : PathConnectedSpace ↥C.V :=
    isPathConnected_iff_pathConnectedSpace.1 C.splitting.symm.isPathConnected_left
  obtain ⟨r, hr, ⟨F⟩⟩ := C.exists_raise ha hab
  obtain ⟨p, hp, hgen⟩ := exists_generatingLoops r _
    (surjective_map_of_rightHomotopyInverse F _) _
    (closure_range_of_mulEquiv C.freeRight)
  exact ⟨r, p, hr, hp, hgen⟩

omit [T2Space M] in
/-- **Loops of the generators of the surface** at a level generate a slab about it. -/
theorem exists_slabGenerators {l m r : ℝ} (hlm : l < m) (hmr : m < r) :
    ∃ (ι : C(C.surface, ↥(C.heights (Ioo l r)))) (p : Fin g × Fin 2 → Path C.base C.base),
      (∀ q, (ι q : M) = C.collar (q, m)) ∧
      (∀ j, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p j)) = C.generators j) ∧
      Subgroup.closure (range fun j => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((p j).map ι.continuous))) = ⊤ := by
  obtain ⟨ι, hι, hsurj⟩ := C.exists_slabLoops hlm hmr
  obtain ⟨p, hp, hgen⟩ := exists_generatingLoops ι C.base hsurj C.generators (by
    rw [eq_top_iff]
    rintro z -
    obtain ⟨w, rfl⟩ := C.isStandard_generators.surjective z
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact one_mem _
    | of j =>
      rw [FreeGroup.lift_apply_of]
      obtain ⟨i, k⟩ := j
      fin_cases k <;> exact Subgroup.subset_closure ⟨_, rfl⟩
    | inv_of j hj => rw [map_inv]; exact inv_mem hj
    | mul u v hu hv => rw [map_mul]; exact mul_mem hu hv)
  exact ⟨ι, p, hι, hp, hgen⟩

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
