/-
The intersection pairing of a closed oriented surface counts the crossings of closed curves.
-/
import Canon.Lemmas.Bordism.CrossingClass
import Canon.Lemmas.Bordism.HomologyLagrangian
import Canon.Lemmas.SingularHomology.LoopHomologyClass

/-!
# The intersection pairing counts crossings

The intersection pairing of a closed oriented surface is defined by Poincaré duality and the cup
product.  Here it is shown to be the signed number of crossings: two smooth closed curves which
cross each other transversally have as their intersection number the sum, over the crossings, of
`1` where the velocities of the two curves form a positive basis and `-1` where they form a negative
one.  Every pair of homology classes is a combination of such pairs of curves, so that this
determines the pairing.

Hence the Lagrangian subgroups of the marked surfaces of Andersen and Ueno can be described by
curves alone.

## Main results

* `BordismB.ClosedOrientedManifold.IsIntersectionPairing.apply_loopHomologyClass`: the intersection
  number of two closed curves is their signed number of crossings.
* `BordismB.ClosedOrientedManifold.isIntersectionPairing_iff`: the intersection pairing is the
  bilinear form which counts crossings.
* `BordismB.MarkedSurface.existsUnique_markedSurface_iff_crossings`: the marked surfaces are the
  closed oriented surfaces with marked points, tangent rays and a subgroup of the first homology
  which is maximal among those on which the number of crossings vanishes, component by component.
-/

open AlgebraicTopology Goldman FurtherTheorems Set SingularHomology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.ClosedOrientedManifold

variable {S : ClosedOrientedManifold 2} {φ : LinearMap.BilinForm ℤ (integralH1 S.carrier)}

/-- Let `U` be an open and closed part of the surface.  The intersection number of a class which
comes from `U` with one which comes from the complement of `U` is zero. -/
theorem IsIntersectionPairing.apply_eq_zero_of_disjoint (hφ : S.IsIntersectionPairing φ)
    {U : Opens S.carrier} (hU : IsClosed (U : Set S.carrier)) (x : integralH1 U)
    (y : integralH1 ↥(U : Set S.carrier)ᶜ) :
    φ (integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S.carrier)) x)
      (integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U : Set S.carrier)ᶜ, S.carrier))
        y) = 0 := by
  obtain ⟨β, hβ⟩ := FarTopology.ConformalBlocks.CurveGlueing.exists_isCupPairing_one ℤ S
  obtain ⟨b, rfl⟩ := (S.restrictOpens U hU).bijective_poincareDualMap_one.2 x
  obtain ⟨a, rfl, ha⟩ := exists_map_eq_and_map_compl_eq_zero hU b
  obtain ⟨c, hc⟩ := S.bijective_poincareDualMap_one.2 (integralH1.map _ y)
  rw [hφ.apply_of_isPoincareDual hβ (isPoincareDual_of_restrictOpens hU ha
      (isPoincareDual_poincareDualMap _)) (isPoincareDual_iff_poincareDualMap_eq.2 hc),
    hβ.apply_eq_kronecker_of_isPoincareDual a (isPoincareDual_iff_poincareDualMap_eq.2 hc)]
  refine (singularCohomologyB.kronecker_map _ _ _ _).symm.trans ?_
  rw [ha, map_zero, LinearMap.zero_apply]

/-- On a connected surface, the intersection number of two closed curves which cross transversally,
the second one immersed, is the signed number of their crossings. -/
theorem IsIntersectionPairing.apply_loopHomologyClass_of_connected [PathConnectedSpace S.carrier]
    (hφ : S.IsIntersectionPairing φ) {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S.carrier⟯}
    (hβ : ∀ t, circleVelocity β t ≠ 0)
    (h : ∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t]) :
    φ (loopHomologyClass (.mk (loopFrom α 1))) (loopHomologyClass (.mk (loopFrom β 1))) =
      ∑ᶠ st : {st : Circle × Circle // α st.1 = β st.2},
        intersectionSign S.orientation α β st.1.1 st.1.2 := by
  obtain ⟨κ, hκ⟩ := FarTopology.ConformalBlocks.CurveGlueing.exists_isCupPairing_one ℤ S
  obtain ⟨u, hu, hcount⟩ := exists_crossingClass_of_connected hκ hβ h
  have hd : ∀ γ : C^∞⟮𝓡 1, Circle; 𝓡 2, S.carrier⟯, ∃ c : singularCohomologyB ℤ S.carrier ℤ 1,
      S.IsPoincareDual (q := 1) (p := 1) c (loopHomologyClass (.mk (loopFrom γ 1))) := fun γ => by
    obtain ⟨c, hc⟩ := S.bijective_poincareDualMap_one.2 (loopHomologyClass (.mk (loopFrom γ 1)))
    exact ⟨c, isPoincareDual_iff_poincareDualMap_eq.2 hc⟩
  obtain ⟨a, ha⟩ := hd α
  obtain ⟨b, hb⟩ := hd β
  rw [hφ.apply_of_isPoincareDual hκ ha hb, hκ.apply_eq_kronecker_of_isPoincareDual a hb,
    kronecker_loopHomologyClass, ← hu, hκ.apply_eq_kronecker_of_isPoincareDual u ha,
    kronecker_loopHomologyClass, hcount]

/-- The intersection number of two closed curves in a connected component `U` of a surface, which
cross transversally there, the second one immersed, is the signed number of their crossings. -/
theorem IsIntersectionPairing.apply_loopHomologyClass_comp (hφ : S.IsIntersectionPairing φ)
    {U : Opens S.carrier} [PathConnectedSpace U] (hU : IsClosed (U : Set S.carrier))
    (ι : C^∞⟮𝓡 2, U; 𝓡 2, S.carrier⟯) (hι : ∀ x, ι x = x) {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, U⟯}
    (hβ : ∀ t, circleVelocity (ι.comp β) t ≠ 0)
    (h : ∀ s t, ι.comp α s = ι.comp β t →
      LinearIndependent ℝ ![circleVelocity (ι.comp α) s, circleVelocity (ι.comp β) t]) :
    φ (loopHomologyClass (.mk (loopFrom (ι.comp α) 1)))
        (loopHomologyClass (.mk (loopFrom (ι.comp β) 1))) =
      ∑ᶠ st : {st : Circle × Circle // ι.comp α st.1 = ι.comp β st.2},
        intersectionSign S.orientation (ι.comp α) (ι.comp β) st.1.1 st.1.2 := by
  have : IsManifold (𝓡 2) 1 S.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : PathConnectedSpace (S.restrictOpens U hU).carrier := ‹PathConnectedSpace U›
  have hinj : ∀ s t, ι.comp α s = ι.comp β t ↔ α s = β t := fun s t => by
    rw [ContMDiffMap.comp_apply, ContMDiffMap.comp_apply, hι, hι, Subtype.ext_iff]
  have key := IsIntersectionPairing.apply_loopHomologyClass_of_connected (S := S.restrictOpens U hU)
    (hφ.restrictOpens hU) (α := α) (β := β) (fun t ht => hβ t (by
      rw [circleVelocity_comp]
      exact (congrArg _ ht).trans (map_zero _))) fun s t hst => by
        have hst' : α s = β t := hst
        have hli := h s t ((hinj s t).2 hst')
        rw [circleVelocity_comp, circleVelocity_comp, hst'] at hli
        refine LinearIndependent.of_comp (show EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡 2) (𝓡 2) ι (β t)).toLinearMap ?_
        convert hli using 1
        ext i : 1
        fin_cases i <;> rfl
  have hmap : ∀ γ : C^∞⟮𝓡 1, Circle; 𝓡 2, U⟯,
      integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, S.carrier))
        (loopHomologyClass (.mk (loopFrom γ 1))) =
      loopHomologyClass (.mk (loopFrom (ι.comp γ) 1)) := fun γ =>
    map_loopHomologyClass _ _ _ fun t => (hι _).symm
  rw [← hmap α, ← hmap β]
  refine key.trans (Eq.trans (finsum_congr fun st => ?_) (finsum_comp_equiv
    (Equiv.subtypeEquivRight (p := fun st : Circle × Circle => α st.1 = β st.2)
      (q := fun st => ι.comp α st.1 = ι.comp β st.2) fun st => (hinj st.1 st.2).symm)))
  exact (intersectionSign_comp (S.orientation.restrictOpens U) S.orientation ι α β st.2 (by
    rw [show ι = ⟨Subtype.val, contMDiff_subtype_val⟩ from ContMDiffMap.ext hι]
    exact S.orientation.restrictOpens_preserves U _)).symm

/-- **The intersection pairing counts crossings.**  Let `α` and `β` be smooth closed curves on a
closed oriented surface which cross each other transversally, `β` being immersed.  The intersection
number of their homology classes is the sum, over the crossings, of the signs `±1` of the bases
given by the velocities of `α` and `β`. -/
theorem IsIntersectionPairing.apply_loopHomologyClass (hφ : S.IsIntersectionPairing φ)
    {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S.carrier⟯} (hβ : ∀ t, circleVelocity β t ≠ 0)
    (h : ∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t]) :
    φ (loopHomologyClass (.mk (loopFrom α 1))) (loopHomologyClass (.mk (loopFrom β 1))) =
      ∑ᶠ st : {st : Circle × Circle // α st.1 = β st.2},
        intersectionSign S.orientation α β st.1.1 st.1.2 := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  let U : Opens S.carrier := ⟨connectedComponent (α 1), isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set S.carrier) := isClosed_connectedComponent
  have : PathConnectedSpace U := by
    refine (isPathConnected_iff_pathConnectedSpace (F := (U : Set S.carrier))).1 ?_
    show IsPathConnected (connectedComponent (α 1))
    rw [← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent
  have hmem : ∀ (γ : C^∞⟮𝓡 1, Circle; 𝓡 2, S.carrier⟯) (s t : Circle), γ s ∈ U → γ t ∈ U := by
    intro γ s t hs
    show γ t ∈ connectedComponent (α 1)
    rw [connectedComponent_eq (show γ s ∈ connectedComponent (α 1) from hs)]
    exact (isPreconnected_range γ.contMDiff.continuous).subset_connectedComponent
      (mem_range_self s) (mem_range_self t)
  let ι : C^∞⟮𝓡 2, U; 𝓡 2, S.carrier⟯ := ⟨Subtype.val, contMDiff_subtype_val⟩
  have hlift : ∀ γ : C^∞⟮𝓡 1, Circle; 𝓡 2, S.carrier⟯, γ 1 ∈ U → ∃ γ', ι.comp γ' = γ := fun γ hγ =>
    ⟨⟨fun z => ⟨γ z, hmem γ 1 z hγ⟩, (ContMDiff.subtypeVal_comp_iff _ _).1 γ.contMDiff⟩,
      ContMDiffMap.ext fun z => rfl⟩
  obtain ⟨α', hα'⟩ := hlift α mem_connectedComponent
  by_cases hβU : β 1 ∈ U
  · obtain ⟨β', hβ'⟩ := hlift β hβU
    have key := hφ.apply_loopHomologyClass_comp hU ι (fun _ => rfl) (α := α') (β := β')
    rw [hα', hβ'] at key
    exact key hβ h
  · have hβ' : ∀ t, β t ∈ (U : Set S.carrier)ᶜ := fun t ht => hβU (hmem β t 1 ht)
    have hempty : IsEmpty {st : Circle × Circle // α st.1 = β st.2} := ⟨fun st => hβ' st.1.2 (by
      rw [← st.2]
      exact hmem α 1 _ mem_connectedComponent)⟩
    let δ : Path (⟨β 1, hβ' 1⟩ : ↥(U : Set S.carrier)ᶜ) ⟨β 1, hβ' 1⟩ :=
      ⟨⟨fun t => ⟨loopFrom β 1 t, hβ' _⟩, (loopFrom β 1).continuous.subtype_mk _⟩,
        Subtype.ext (loopFrom β 1).source, Subtype.ext (loopFrom β 1).target⟩
    rw [finsum_of_isEmpty, ← map_loopHomologyClass ⟨Subtype.val, continuous_subtype_val⟩ δ
      (loopFrom β 1) fun _ => rfl, ← map_loopHomologyClass ⟨Subtype.val, continuous_subtype_val⟩
      (loopFrom α' 1) (loopFrom α 1) fun t => DFunLike.congr_fun hα' _]
    exact hφ.apply_eq_zero_of_disjoint hU _ _

/-- **The intersection pairing is the signed number of crossings**: a bilinear form on the first
homology of a closed oriented surface is the intersection pairing of the surface if and only if its
value on the classes of any two immersed closed curves which cross transversally is the sum of the
signs of the crossings. -/
theorem isIntersectionPairing_iff : S.IsIntersectionPairing φ ↔
    ∀ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S.carrier⟯, (∀ t, circleVelocity α t ≠ 0) →
      (∀ t, circleVelocity β t ≠ 0) →
      (∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t]) →
      φ (loopHomologyClass (.mk (loopFrom α 1))) (loopHomologyClass (.mk (loopFrom β 1))) =
        ∑ᶠ st : {st : Circle × Circle // α st.1 = β st.2},
          intersectionSign S.orientation α β st.1.1 st.1.2 := by
  refine ⟨fun hφ α β _ hβ h => hφ.apply_loopHomologyClass hβ h, fun h => ?_⟩
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨ψ, hψ, -⟩ := S.existsUnique_isIntersectionPairing
  have key : ∀ p q : Σ x : S.carrier, Path.Homotopic.Quotient x x,
      φ (loopHomologyClass p.2) (loopHomologyClass q.2) =
        ψ (loopHomologyClass p.2) (loopHomologyClass q.2) := by
    rintro ⟨x, p⟩ ⟨y, q⟩
    obtain ⟨α, β, hαβ, hα, hβ⟩ := exists_isGenericPair S.orientation (freeClassOf p) (freeClassOf q)
    rw [← loopHomologyClass_eq_of_freeClassOf_eq ((freeClassOf_loopFrom α 1).trans hα),
      ← loopHomologyClass_eq_of_freeClassOf_eq ((freeClassOf_loopFrom β 1).trans hβ),
      h α β hαβ.1 hαβ.2.1 hαβ.areTransverse,
      hψ.apply_loopHomologyClass hαβ.2.1 hαβ.areTransverse]
  have hspan := span_loopHomologyClass_eq_top S.carrier
  rwa [show φ = ψ from LinearMap.ext_on_range hspan fun p =>
    LinearMap.ext_on_range hspan fun q => key p q]

end BordismB.ClosedOrientedManifold

namespace BordismB

/-- **The marked surfaces of Andersen and Ueno, in terms of curves.**  Let `S` be a closed oriented
surface with marked points `P` and tangent rays `V`, and `Λ` a subgroup of its first homology.  Let
`φ` be the bilinear form on the first homology whose value on the classes of two immersed closed
curves which cross transversally is their signed number of crossings.  There is exactly one marked
surface `(S, P, V, L)` such that `Λ` consists of the Poincaré duals of the classes of `L` if and
only if `Λ` is the direct sum of subgroups `L c` of the first homology groups of the connected
components `c` of `S`, each of which is maximal among the subgroups on which `φ` vanishes. -/
theorem MarkedSurface.existsUnique_markedSurface_iff_crossings (S : ClosedOrientedManifold 2)
    (P : Finset S.carrier) (V : ∀ p : P, Module.RaySpace (TangentSpace (𝓡 2) (p : S.carrier)))
    (Λ : Submodule ℤ (integralH1 S.carrier)) :
    (∃! M : MarkedSurface, ∃ L h, M = ⟨S, P, V, L, h⟩ ∧
        ∀ y, y ∈ Λ ↔ ∃ a ∈ L, @ClosedOrientedManifold.IsPoincareDual 1 1 S a y) ↔
      ∃ φ : LinearMap.BilinForm ℤ (integralH1 S.carrier),
        (∀ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S.carrier⟯, (∀ t, circleVelocity α t ≠ 0) →
          (∀ t, circleVelocity β t ≠ 0) →
          (∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t]) →
          φ (loopHomologyClass (.mk (loopFrom α 1))) (loopHomologyClass (.mk (loopFrom β 1))) =
            ∑ᶠ st : {st : Circle × Circle // α st.1 = β st.2},
              intersectionSign S.orientation α β st.1.1 st.1.2) ∧
          ∃ L : ∀ c, Submodule ℤ (integralH1 (S.component c).carrier),
            (∀ c, Maximal (fun K => ∀ x ∈ K, ∀ y ∈ K,
              φ (S.componentMap c x) (S.componentMap c y) = 0) (L c)) ∧
            Λ = ⨆ c, (L c).map (S.componentMap c) := by
  obtain ⟨φ, hφ, huniq⟩ := S.existsUnique_isIntersectionPairing
  rw [MarkedSurface.existsUnique_markedSurface_iff]
  have key : ∀ c (L : Submodule ℤ (integralH1 (S.component c).carrier)),
      (∃ ω', (S.component c).IsIntersectionPairing ω' ∧
        Maximal (fun K => ∀ x ∈ K, ∀ y ∈ K, ω' x y = 0) L) ↔
      Maximal (fun K => ∀ x ∈ K, ∀ y ∈ K, φ (S.componentMap c x) (S.componentMap c y) = 0) L := by
    intro c L
    have hc : (S.component c).IsIntersectionPairing
        (φ.comp (S.componentMap c) (S.componentMap c)) :=
      hφ.restrictOpens (S.isClopen_preimage_connectedComponents c).isClosed
    refine ⟨fun ⟨ω', hω', h⟩ => ?_, fun h => ⟨_, hc, h⟩⟩
    obtain rfl := (S.component c).existsUnique_isIntersectionPairing.unique hω' hc
    exact h
  simp_rw [key]
  refine ⟨fun h => ⟨φ, ClosedOrientedManifold.isIntersectionPairing_iff.1 hφ, h⟩, ?_⟩
  rintro ⟨ψ, hψ, h⟩
  obtain rfl := huniq ψ (ClosedOrientedManifold.isIntersectionPairing_iff.2 hψ)
  exact h

end BordismB
