/-
A map of a translate that keeps labels does not drop the ranks of the classes.
-/
import Canon.Lemmas.FloerAnalysis.CONT.ClassRanks
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Lemmas.FloerAnalysis.SURG.ClassSplitting
import Canon.Lemmas.FloerAnalysis.SURG.EndClassQuadruple

/-!
# The classes of a small translate

A chain map that keeps labels and is injective on the homology is injective on the homology of
each label.  In a model of a short step the map with the top generator is injective, so if the
triangles through it keep the labels, no class of the first pair has more homology than the same
class of the second; when the total ranks agree, all classes have equal ranks.

## Main results

* `FloerAnalysis.Surgery.finrank_classHomology_le_of_injective`: the algebra.
* `FloerAnalysis.Surgery.exists_finrank_classes_le_of_model`: the classes in a model.
* `FloerAnalysis.Surgery.finrank_classHomology_eq_of_le`: equality from equal totals.
-/

noncomputable section

open Set HeegaardFloer Finsupp Module Function
open scoped Manifold TensorProduct Topology

namespace FloerAnalysis.Surgery

section Algebra

variable {X Y L : Type*} {labX : X → L} {labY : Y → L}
  {δX : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)} {δY : (Y →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)}

/-- A map that keeps labels commutes with the inclusions of one label. -/
theorem comp_lmapDomain_val {f : (X →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)}
    (hf : ∀ x y, f (single x 1) y ≠ 0 → labY y = labX x) (l : L) :
    (lmapDomain (ZMod 2) (ZMod 2) Subtype.val :
        ({y : Y // labY y ∈ ({l} : Set L)} →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)) ∘ₗ
        levelComponent labX labY {l} f =
      f ∘ₗ (lmapDomain (ZMod 2) (ZMod 2) Subtype.val :
        ({x : X // labX x ∈ ({l} : Set L)} →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)) := by
  refine Counts.ext_entries fun x y => ?_
  simp only [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single]
  by_cases hy : labY y ∈ ({l} : Set L)
  · rw [mapDomain_apply Subtype.val_injective _ ⟨y, hy⟩, levelComponent_single]
  · rw [mapDomain_of_notMem_range]
    · by_contra h
      exact hy ((hf _ _ (Ne.symm h)).trans x.2)
    · rintro ⟨z, rfl⟩
      exact hy z.2

/-- A map that keeps labels commutes with the restrictions to one label. -/
theorem lcomapDomain_val_comp {f : (X →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)}
    (hf : ∀ x y, f (single x 1) y ≠ 0 → labY y = labX x) (l : L) :
    (lcomapDomain Subtype.val Subtype.val_injective :
        (Y →₀ ZMod 2) →ₗ[ZMod 2] ({y : Y // labY y ∈ ({l} : Set L)} →₀ ZMod 2)) ∘ₗ f =
      levelComponent labX labY {l} f ∘ₗ (lcomapDomain Subtype.val Subtype.val_injective :
        (X →₀ ZMod 2) →ₗ[ZMod 2] ({x : X // labX x ∈ ({l} : Set L)} →₀ ZMod 2)) := by
  classical
  refine Counts.ext_entries fun x y => ?_
  simp only [LinearMap.comp_apply, lcomapDomain, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hx : labX x ∈ ({l} : Set L)
  · have : comapDomain Subtype.val (single x (1 : ZMod 2)) Subtype.val_injective.injOn =
        single (⟨x, hx⟩ : {x : X // labX x ∈ ({l} : Set L)}) 1 :=
      ext fun z => by simp [single_apply, Subtype.ext_iff, eq_comm]
    rw [this, levelComponent_single, comapDomain_apply]
  · have : comapDomain Subtype.val (single x (1 : ZMod 2)) Subtype.val_injective.injOn =
        (0 : {x : X // labX x ∈ ({l} : Set L)} →₀ ZMod 2) :=
      ext fun z => by
        rw [comapDomain_apply, single_apply, if_neg]
        · rfl
        · rintro rfl
          exact hx z.2
    rw [this, map_zero, comapDomain_apply, Finsupp.zero_apply]
    by_contra h
    exact hx ((hf _ _ h).symm.trans y.2)

/-- Injectivity on homology depends only on the maps. -/
theorem injective_homologyMap_congr {f f' : (X →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)}
    {δX' : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)} {δY' : (Y →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)}
    {hf : f ∘ₗ δX = δY ∘ₗ f} {hf' : f' ∘ₗ δX' = δY' ∘ₗ f'} (ef : f' = f) (ex : δX' = δX)
    (ey : δY' = δY) (h : Injective (homologyMap f' hf')) : Injective (homologyMap f hf) := by
  subst ef ex ey
  exact h

/-- The inclusion of the class of one label is injective on homology. -/
theorem injective_homologyMap_lmapDomain_val (hX : ∀ x y, δX (single x 1) y ≠ 0 → labX y = labX x)
    (l : L) : Injective (homologyMap _ (comp_lmapDomain_val hX l)) := by
  refine LeftInverse.injective (g := homologyMap _ (lcomapDomain_val_comp hX l)) fun c => ?_
  obtain ⟨v, rfl⟩ := homologyMk_surjective _ c
  rw [homologyMap_homologyMk, homologyMap_homologyMk]
  congr 1
  exact Subtype.ext (comapDomain_mapDomain _ Subtype.val_injective _)

/-- **Injectivity passes to the classes.**  A chain map that keeps labels and is injective on
homology gives no label of the source more homology than the same label of the target. -/
theorem finrank_classHomology_le_of_injective [Finite Y]
    (hX : ∀ x y, δX (single x 1) y ≠ 0 → labX y = labX x)
    (hY : ∀ x y, δY (single x 1) y ≠ 0 → labY y = labY x)
    {f : (X →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)} (hf : f ∘ₗ δX = δY ∘ₗ f)
    (flab : ∀ x y, f (single x 1) y ≠ 0 → labY y = labX x)
    (hinj : Injective (homologyMap f hf)) (l : L) :
    finrank (ZMod 2) (differentialHomology (levelComponent labX labX {l} δX)) ≤
      finrank (ZMod 2) (differentialHomology (levelComponent labY labY {l} δY)) := by
  have hcomm := levelComponent_comm hX hY hf l
  have h := hinj.comp (injective_homologyMap_lmapDomain_val hX l)
  rw [← LinearMap.coe_comp, ← homologyMap_comp] at h
  have hg : Injective (homologyMap _ hcomm) := by
    refine Injective.of_comp (f := homologyMap _ (comp_lmapDomain_val hY l)) ?_
    rw [← LinearMap.coe_comp, ← homologyMap_comp]
    convert h using 3
    exact comp_lmapDomain_val flab l
  have := finite_differentialHomology (levelComponent labY labY {l} δY)
  exact LinearMap.finrank_le_finrank_of_injective hg

/-- **Equal totals make the classes equal.** -/
theorem finrank_classHomology_eq_of_le [Finite X] [Finite Y] [Finite L]
    (hX : ∀ x y, δX (single x 1) y ≠ 0 → labX y = labX x)
    (hY : ∀ x y, δY (single x 1) y ≠ 0 → labY y = labY x)
    (htot : finrank (ZMod 2) (differentialHomology δX) = finrank (ZMod 2) (differentialHomology δY))
    (hle : ∀ l, finrank (ZMod 2) (differentialHomology (levelComponent labX labX {l} δX)) ≤
      finrank (ZMod 2) (differentialHomology (levelComponent labY labY {l} δY))) (l : L) :
    finrank (ZMod 2) (differentialHomology (levelComponent labX labX {l} δX)) =
      finrank (ZMod 2) (differentialHomology (levelComponent labY labY {l} δY)) := by
  have := Fintype.ofFinite L
  rw [finrank_differentialHomology_eq_sum_classes hX,
    finrank_differentialHomology_eq_sum_classes hY] at htot
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 htot l (Finset.mem_univ l)

end Algebra

open HS (slot tri)

variable {Q : MultiDiagram 4} {Δ : MultiAnalyticData Q}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d))}
  {θ : Q.Generator 1 2} {θ' : Q.Generator 2 3} {θ'' : Q.Generator 1 3}
  {u : Finset Q.Surface}

/-- **The classes in a model.**  In any two generic sets there are paths of the first two pairs
along which no class of the first has more homology than the same class of the second. -/
theorem exists_finrank_classes_le_of_model (M : HS.QuadrupleModel Δ u O θ θ' θ'')
    (hsq : ∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath fun J =>
      (Q.pair i j h.ne).hatDifferential J ∘ₗ (Q.pair i j h.ne).hatDifferential J = 0)
    (htri : ∀ z : Finset Q.Surface, (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (Q.curve i c)) →
      (∀ φ, Q.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts Q z J K)
    (hlevels : (∀ φ, Q.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
      ∃ A, Q.IsLevelSystem u A)
    {L : Type} {lab₁ : Q.Generator 0 1 → L} {lab₂ : Q.Generator 0 2 → L}
    (h₁ : ∀ (x y : Q.Generator 0 1) (φ : WhitneyClass (torus (range ∘ Q.curve 0))
      (torus (range ∘ Q.curve 1)) x.1 y.1),
      IsWFree (range ∘ Q.curve 0) (range ∘ Q.curve 1) Q.w φ → lab₁ y = lab₁ x)
    (h₂ : ∀ (x y : Q.Generator 0 2) (φ : WhitneyClass (torus (range ∘ Q.curve 0))
      (torus (range ∘ Q.curve 2)) x.1 y.1),
      IsWFree (range ∘ Q.curve 0) (range ∘ Q.curve 2) Q.w φ → lab₂ y = lab₂ x)
    (hθlab : ∀ (x : Q.Generator 0 1) (y : Q.Generator 0 2)
      (ψ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
        (torus (range ∘ Q.curve 2)) x.1 θ.1 y.1), IsWFreeTriangle Q.w ψ → lab₂ y = lab₁ x)
    (P₁ P₂ : (ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop)
    (hP₁ : (Δ.pairData 0 1 (by decide)).HoldsForGenericPath P₁)
    (hP₂ : (Δ.pairData 0 2 (by decide)).HoldsForGenericPath P₂) :
    ∃ J J', P₁ J ∧ P₂ J' ∧ ∀ l,
      finrank (ZMod 2) (differentialHomology (levelComponent lab₁ lab₁ {l}
        ((Q.pair 0 1 (by decide)).hatDifferential J))) ≤
      finrank (ZMod 2) (differentialHomology (levelComponent lab₂ lab₂ {l}
        ((Q.pair 0 2 (by decide)).hatDifferential J'))) := by
  obtain ⟨J, K, hJ₁, hJ₂, hfacts, -⟩ := HS.exists_quadrupleFacts_and M hsq htri hlevels
    (R := fun _ _ => True)
    ((htri ∅ (by simp) (by simp)).imp fun S hS => ⟨hS.1, fun J hJ =>
      (hS.2 J hJ).imp fun F hF => ⟨hF.1, fun _ _ _ _ => trivial⟩⟩) P₁ P₂ hP₁ hP₂
  have : Finite (Q.Generator 0 2) := (Q.pair 0 2 (by decide)).finite_generator
  refine ⟨J 0 1, J 0 2, hJ₁, hJ₂, fun l => ?_⟩
  have h := hfacts.plain.injective
  refine finrank_classHomology_le_of_injective
    (fun x y h => PointedDiagram.label_eq_of_hatDifferential_ne_zero
      (D := Q.pair 0 1 (by decide)) h₁ h)
    (fun x y h => PointedDiagram.label_eq_of_hatDifferential_ne_zero
      (D := Q.pair 0 2 (by decide)) h₂ h)
    hfacts.plain.comm₁ (fun x y h => ?_) ?_ l
  · obtain ⟨u, ψ, hψ, -, -⟩ := exists_mem_rigidTriangles_of_slot_ne_zero (by decide) h
    exact hθlab x y ψ hψ
  · have e : ∀ {G G' : Type} (g : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)),
        HS.sameLevel (fun _ => (0 : ℚ)) (fun _ => (0 : ℚ)) g = g := fun g =>
      HS.projEntries_eq_self fun _ _ _ => rfl
    refine injective_homologyMap_congr ?_ ?_ ?_ h <;> simp only [sub_zero, e]

end FloerAnalysis.Surgery

end
