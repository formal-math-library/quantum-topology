/-
Lemmas only: the axes of the signed knot complex of a winding frame.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.LensClasses
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SignedKnotHooks
import Canon.Lemmas.FloerApplications.LensSpace.Integral.RegionReduction
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.KnotRigid
import Canon.Lemmas.FloerAnalysis.MINUS.RigidGrading
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.ColumnRowRank
import Canon.Lemmas.FloerAnalysis.SURG.WindingData
import Canon.Lemmas.HeegaardFloer.SphereRationalHomology

/-!
# The axes of the knot complex of a frame

On the diagram `(lower, core)` of a winding frame of a knot in the three-sphere the column
`i = 0` of the signed knot complex is the signed hat complex at the basepoint `w` and the row
`j = 0` the one at `z`.  Both are those of a diagram of the three-sphere, the lens space `L(1, q)`,
so at generic paths both axes have one-dimensional homology modulo every prime and the generators
are odd in number.

## Main results

* `FarFloer.LensSpace.holdsForGenericPath_hatGroup_sphere`: the three-sphere.
* `FarFloer.LensSpace.holdsForGenericPath_regionDim_axes`: the axes.
-/

open Set Function Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.BP FarFloer.Signs
open scoped Manifold ContDiff

open Metric (sphere)

noncomputable section

namespace FarFloer.LensSpace

/-- The space `L(1, 0)` is the three-sphere. -/
private theorem nonempty_homeomorph_lensSpace_one :
    Nonempty (Manifold3.LensSpace 1 0 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨g⟩ := Manifold3.ComplexSphere.nonempty_homeomorph_real_sphere
  have h : IsHomeomorph (Manifold3.LensSpace.mk 1 0) :=
    isHomeomorph_iff_isQuotientMap_injective.2 ⟨isQuotientMap_quotient_mk', fun x y hxy => by
      obtain ⟨k, h₀, h₁⟩ := (Quotient.eq (r := Manifold3.lensSetoid 1 0)).1 hxy
      refine Manifold3.ComplexSphere.ext ?_ ?_ <;> simp_all⟩
  exact ⟨h.homeomorph.symm.trans g⟩

/-- **The three-sphere**: at generic paths the signed hat complex of every system squares to zero
and has homology free of rank one. -/
theorem holdsForGenericPath_hatGroup_sphere (hends : HasSignedEnds)
    (hhat : Based.HasHatSignedEnds) {D : PointedDiagram} (hk : D.k = 1)
    (hD : D.IsDiagramOf (Manifold.sphereOrientation 3)) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J =>
      ∀ or : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)),
        (∀ v, blockedDifferential ∅ or J (blockedDifferential ∅ or J v) = 0) ∧
          Nonempty ((LinearMap.ker (blockedDifferential ∅ or J) ⧸
            (LinearMap.range (blockedDifferential ∅ or J)).submoduleOf
              (LinearMap.ker (blockedDifferential ∅ or J))) ≃+ (Fin 1 → ℤ)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_lensSpace_one
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have hM := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have h₁ := hasBlockedSquareZero (isRigid_empty_of_isRationalHomologySphere hM hD hk) A
  have h₂ := holdsForGenericPath_hatGroup_lensSpace hends hhat isCoprime_one_left e hM hk hD A
  have hand : ∀ {P Q}, A.HoldsForGenericPath P → A.HoldsForGenericPath Q →
      A.HoldsForGenericPath fun J => P J ∧ Q J := fun {P Q} hP hQ => by
    obtain ⟨t, ht, hd, h⟩ := A.holdsForGenericPath_forall (ι := Bool) (P := fun i => cond i P Q)
      (Bool.forall_bool.2 ⟨hQ, hP⟩)
    exact ⟨t, ht, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩
  obtain ⟨t, ht, hd, h⟩ := hand h₁ h₂
  refine ⟨t, ht, hd, fun J hJ or => ?_⟩
  refine ⟨fun v => LinearMap.congr_fun ((h J hJ).1 or) v, ?_⟩
  obtain ⟨f⟩ := (h J hJ).2 or
  obtain ⟨g⟩ := nonempty_lineGroup_addEquiv or J.1 (z := ∅) (L := fun _ => 0)
    (fun _ _ _ _ _ _ _ => by simp) 0
  have htop : supported ℤ ℤ {x : D.Generator | (fun _ => (0 : ℤ)) x = 0} = ⊤ := by
    simp [supported_univ]
  refine ⟨(Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq (LinearMap.ker
    (blockedDifferential ∅ or J.1)) (LinearMap.ker (blockedDifferential ∅ or J.1) ⊓
      supported ℤ ℤ {x : D.Generator | (fun _ => (0 : ℤ)) x = 0}) (by rw [htop, inf_top_eq]))
    ?_).toAddEquiv.trans (g.trans f)⟩
  ext v
  simp [Submodule.submoduleOf]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The axes.**  At generic paths of the knot's pair, for every system, every level of `z` moved
by a constant and every prime, both axes have one-dimensional homology, and the generators are
odd in number. -/
theorem holdsForGenericPath_regionDim_axes (hends : HasSignedEnds)
    (hhat : Based.HasHatSignedEnds)
    (hK : ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf (Manifold.sphereOrientation 3)
      (fun _ => F.zPoint) K)
    (Δ : MultiAnalyticData (F.tripleW a b)) (hz : F.zPoint ∈ Δ.marked) :
    (Δ.pairData 0 2 (by decide)).HoldsForGenericPath fun J =>
      ∀ (o : CoherentOrientation
          {P : (F.tripleW a b).PathOn | (Δ.pairData 0 2 (by decide)).IsPath P}
          (torus (range ∘ F.lower)) (torus (range ∘ F.core)))
        (A : ((F.tripleW a b).pair 0 2 (by decide)).Generator → ℤ),
        ((F.tripleW a b).pair 0 2 (by decide)).IsLevel {F.zPoint} A →
        ∀ (c : ℤ) (l : ℕ) [Fact l.Prime],
          regionDim (signedKnotDifferential (D := (F.tripleW a b).pair 0 2 (by decide)) o J
              (ZMod l)) (fun x => A x - c) {p : ℤ × ℤ | p.1 = 0} = 1 ∧
            regionDim (signedKnotDifferential (D := (F.tripleW a b).pair 0 2 (by decide)) o J
              (ZMod l)) (fun x => A x - c) {p : ℤ × ℤ | p.2 = 0} = 1 ∧
            Odd (Nat.card ((F.tripleW a b).pair 0 2 (by decide)).Generator) := by
  classical
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have : Finite ((F.tripleW a b).pair 0 2 h02).Generator := PointedDiagram.finite_generator _
  have : Subsingleton (Fin ((F.tripleW a b).pair 0 2 h02).k) :=
    inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨H₁, H₂, ι, hc, -⟩ := id hK
  have hW : ((F.tripleW a b).pair 0 2 h02).IsDiagramOf (Manifold.sphereOrientation 3) :=
    ⟨H₁, H₂, ι, hc⟩
  have hZ : ((F.tripleZ a b).pair 0 2 h02).IsDiagramOf (Manifold.sphereOrientation 3) :=
    isDiagramOf_secondPointed hK
  obtain ⟨M, hM⟩ := ((F.tripleW a b).pair 0 2 h02).exists_grading_of_periodic_null
    ⟨0, one_pos⟩ fun f hf p hp =>
      hW.eq_zero_of_forall_isNull rfl Diag.isNull_sphere_three (φ := f) hf p hp
  have h₁ := holdsForGenericPath_hatGroup_sphere hends hhat rfl hW (Δ.pairData 0 2 h02)
  have h₂ := holdsForGenericPath_hatGroup_sphere hends hhat rfl hZ
    ((F.zData Δ hz).pairData 0 2 h02)
  have hand : ∀ {P Q : (F.tripleW a b).PathOn → Prop},
      (Δ.pairData 0 2 h02).HoldsForGenericPath P →
      (Δ.pairData 0 2 h02).HoldsForGenericPath Q →
      (Δ.pairData 0 2 h02).HoldsForGenericPath fun J => P J ∧ Q J := fun {P Q} hP hQ => by
    obtain ⟨t, ht, hd, h⟩ := (Δ.pairData 0 2 h02).holdsForGenericPath_forall (ι := Bool)
      (P := fun i => cond i P Q) (Bool.forall_bool.2 ⟨hQ, hP⟩)
    exact ⟨t, ht, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩
  obtain ⟨t, ht, hd, h⟩ := hand h₁ h₂
  refine ⟨t, ht, hd, fun J hJ o A hA c l _ => ?_⟩
  obtain ⟨hsqW, ⟨eW⟩⟩ := (h J hJ).1 o
  obtain ⟨hsqZ, ⟨eZ⟩⟩ := (h J hJ).2 o
  have hzoff : F.zPoint ∉ ⋃ k, range (F.lower k) ∪ range (F.core k) := fun h => by
    obtain ⟨k, hk | hk⟩ := mem_iUnion.1 h
    · exact F.notMem_lower (t := 1 / 4) (by norm_num) (mem_iUnion.2 ⟨k, hk⟩)
    · exact F.notMem_core (t := 1 / 4) (by norm_num) (by norm_num) (mem_iUnion.2 ⟨k, hk⟩)
  refine regionDim_axes_eq_one (Equiv.refl _) (fun x y => ?_) (fun x y => ?_) hsqW hsqZ eW eZ
  · rw [signedKnotDifferential_single_apply (D := (F.tripleW a b).pair 0 2 h02) o J.1
      ⟨0, one_pos⟩ hM]
    exact congrArg Int.cast (signedKnotEntry_column
      (D := (F.tripleW a b).pair 0 2 h02) o J.1 0)
  · rw [signedKnotDifferential_single_apply (D := (F.tripleW a b).pair 0 2 h02) o J.1
      ⟨0, one_pos⟩ hM]
    refine congrArg Int.cast ?_
    simp only [Equiv.refl_apply, neg_sub]
    refine (signedKnotEntry_row (D := (F.tripleW a b).pair 0 2 h02) o J.1 hzoff
      ⟨0, one_pos⟩ hA c).trans ?_
    refine (congrArg (o.signedCount J.1 x y) (funext fun φ => propext ?_)).trans
      (blockedDifferential_single_apply (D := (F.tripleZ a b).pair 0 2 h02) o J.1 x y).symm
    exact and_congr Iff.rfl (and_iff_left fun _ h => absurd h (Finset.notMem_empty _)).symm

end FarFloer.LensSpace

end
