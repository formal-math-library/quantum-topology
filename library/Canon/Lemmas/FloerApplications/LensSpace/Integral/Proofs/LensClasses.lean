/-
The signed complex of a diagram of a lens space modulo a prime.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.FieldRank
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.ClassComplex
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.LensGroups
import Canon.Lemmas.FloerApplications.LensSpace.Integral.StaircaseClasses
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SquareZero

/-!
# The signed hat complex of a lens space modulo a prime

At generic paths the signed differential of every system of a diagram of `L(p, q)` with one
basepoint has square zero and, modulo a prime `l`, a homology of dimension `p`.  So when a label
with `p` values is kept by Whitney classes and has classes of odd size, each class has homology of
dimension one.

## Main results

* `FarFloer.LensSpace.holdsForGenericPath_natCard_lensSpace`: the complex modulo a prime.
* `FarFloer.LensSpace.holdsForGenericPath_class_lensSpace`: the classes.
-/

open Set Module Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.BP FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensSpace

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ} [NeZero p] {q : ℤ}
  {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram}

/-- **The signed complex of a lens space modulo a prime** has square zero and homology of
dimension `p`. -/
theorem holdsForGenericPath_natCard_lensSpace
    (hends : HasSignedEnds) (hhat : Based.HasHatSignedEnds)
    (hq : IsCoprime (p : ℤ) q) (e : Manifold3.LensSpace p q ≃ₜ M)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) (hk : D.k = 1) (hD : D.IsDiagramOf o)
    (A : AnalyticData D) (l : ℕ) [Fact l.Prime] :
    A.HoldsForGenericPath fun J =>
      ∀ or : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)),
        reduceMod (blockedDifferential ∅ or J) l ∘ₗ reduceMod (blockedDifferential ∅ or J) l = 0 ∧
          Nat.card D.Generator = p + 2 * finrank (ZMod l)
            (LinearMap.range (reduceMod (blockedDifferential ∅ or J) l)) := by
  have : Finite D.Generator := D.finite_generator
  have h₁ := hasBlockedSquareZero (isRigid_empty_of_isRationalHomologySphere hM hD hk) A
  have h₂ := holdsForGenericPath_hatGroup_lensSpace hends hhat hq e hM hk hD A
  have hand : ∀ {P Q}, A.HoldsForGenericPath P → A.HoldsForGenericPath Q →
      A.HoldsForGenericPath fun J => P J ∧ Q J := fun {P Q} hP hQ => by
    obtain ⟨t, ht, hd, h⟩ := A.holdsForGenericPath_forall (ι := Bool) (P := fun i => cond i P Q)
      (Bool.forall_bool.2 ⟨hQ, hP⟩)
    exact ⟨t, ht, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩
  obtain ⟨t, ht, hd, h⟩ := hand h₁ h₂
  refine ⟨t, ht, hd, fun J hJ or => ?_⟩
  have hsq : ∀ v, blockedDifferential ∅ or J.1 (blockedDifferential ∅ or J.1 v) = 0 := fun v =>
    LinearMap.congr_fun ((h J hJ).1 or) v
  refine ⟨reduceMod_comp_self l hsq, ?_⟩
  obtain ⟨f⟩ := (h J hJ).2 or
  obtain ⟨g⟩ := nonempty_lineGroup_addEquiv or J.1 (z := ∅) (L := fun _ => 0)
    (fun _ _ _ _ _ _ _ => by simp) 0
  have htop : supported ℤ ℤ {x : D.Generator | (fun _ => (0 : ℤ)) x = 0} = ⊤ := by
    simp [supported_univ]
  refine natCard_eq_add_two_mul_finrank_of_addEquiv l hsq
    ((Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq (LinearMap.ker (blockedDifferential ∅ or J.1))
      (LinearMap.ker (blockedDifferential ∅ or J.1) ⊓
        supported ℤ ℤ {x : D.Generator | (fun _ => (0 : ℤ)) x = 0}) (by rw [htop, inf_top_eq]))
      ?_).toAddEquiv.trans (g.trans f))
  ext v
  simp [Submodule.submoduleOf]

/-- **Each class of odd size has homology of dimension one.** -/
theorem holdsForGenericPath_class_lensSpace
    (hends : HasSignedEnds) (hhat : Based.HasHatSignedEnds)
    (hq : IsCoprime (p : ℤ) q) (e : Manifold3.LensSpace p q ≃ₜ M)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) (hk : D.k = 1) (hD : D.IsDiagramOf o)
    (A : AnalyticData D) (l : ℕ) [Fact l.Prime] {L : Type} [Fintype L] (hL : Fintype.card L = p)
    (lab : D.Generator → L)
    (hlab : ∀ x y : D.Generator, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y) → lab y = lab x)
    (hodd : ∀ i, Odd (Nat.card (lab ⁻¹' {i} : Set D.Generator))) :
    A.HoldsForGenericPath fun J =>
      ∀ (or : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper))) (i : L),
        Nat.card (lab ⁻¹' {i} : Set D.Generator) =
          2 * blockRank (reduceMod (blockedDifferential ∅ or J) l) (lab ⁻¹' {i}) + 1 := by
  have : Finite D.Generator := D.finite_generator
  obtain ⟨t, ht, hd, h⟩ :=
    holdsForGenericPath_natCard_lensSpace hends hhat hq e hM hk hD A l
  refine ⟨t, ht, hd, fun J hJ or => ?_⟩
  obtain ⟨hsq, hcard⟩ := h J hJ or
  refine natCard_class_eq_two_mul_blockRank_add_one hsq (fun x y hxy => ?_) hodd (by omega)
  rw [reduceMod_single_apply] at hxy
  have hne : blockedDifferential ∅ or J.1 (single x 1) y ≠ 0 := fun h0 => hxy (by simp [h0])
  exact eq_of_blockedDifferential_ne_zero or lab hlab hne

end FarFloer.LensSpace

end
