/-
The classes of two pairs of a quadruple whose product of tops is one at the top.
-/
import Canon.Lemmas.FloerAnalysis.CONT.ClassRanks
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso
import Canon.Lemmas.FloerAnalysis.SURG.EndClassAlgebra

/-!
# A quadruple moves the classes injectively

In a quadruple let `θ`, `θ'` be cycles of the pairs `(1, 2)`, `(2, 3)` and let their product have
coefficient one at `θ''`; nothing is asked of its other coefficients.  The composite of the maps
with `θ` and with `θ'` is then homotopic to the map with that product.  When the latter is one at
the translates `e x` and its other entries lie on non-negative domains without cycle, while no
such domain runs through another generator to `e x`, the first map is injective on the homology
of every value of labels that are kept by discs and by the triangles through `θ`.

## Main results

* `FloerAnalysis.Surgery.exists_finrank_classHomology_le`: the inequality, at some paths in any
  two generic sets of the first two pairs.
-/

noncomputable section

open Set HeegaardFloer Finsupp Module
open scoped Manifold TensorProduct Topology

namespace FloerAnalysis.Surgery

open HS (slot tri)

variable {Q : MultiDiagram 4}

/-- An entry of the triangle map with a generator in the middle comes from a rigid triangle. -/
theorem exists_mem_rigidTriangles_of_slot_ne_zero {i j l : Fin 4} (hil : i ≠ l)
    {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    {x : Q.Generator i j} {v : Q.Generator j l} {y : Q.Generator i l}
    (h : slot (tri Q K i j l) v (single x 1) y ≠ 0) :
    ∃ u, u ∈ rigidTriangles (range ∘ Q.curve i) (range ∘ Q.curve j) (range ∘ Q.curve l) Q.w
      (K i j l) x.1 v.1 y.1 := by
  have : Finite ↥(torus (range ∘ Q.curve i) ∩ torus (range ∘ Q.curve l)) :=
    (Q.pair i l hil).finite_generator
  rw [HS.slot_apply, tri, triangleMap_single_tmul_single_apply] at h
  exact Set.nonempty_of_ncard_ne_zero fun h0 => h (by rw [h0, Nat.cast_zero])

/-- `y` is reached from `x` by a non-negative triangle domain through some generator that ends at
the translate of `y` and avoids the basepoints. -/
def TriangleStep (e : Q.Generator 0 1 ≃ Q.Generator 0 3) (x y : Q.Generator 0 1) : Prop :=
  x ≠ y ∧ ∃ z f, HS.IsTriangleDomain (Q.curve 0) (Q.curve 1) (Q.curve 3) x.1 z (e y).1 f ∧
    (∀ p ∈ range Q.w, f p = 0) ∧
    ∀ p ∈ (univ \ (Manifold3.circleSet (Q.curve 0) ∪ Manifold3.circleSet (Q.curve 1))) \
      Manifold3.circleSet (Q.curve 3), 0 ≤ f p

variable (Δ : MultiAnalyticData Q)

/-- **The quadruple moves the classes injectively.**  The inequality holds at some paths in any
two given generic sets of paths of the first two pairs. -/
theorem exists_finrank_classHomology_le {L : Type} {lab₁ : Q.Generator 0 1 → L}
    {lab₂ : Q.Generator 0 2 → L} {lab₃ : Q.Generator 0 3 → L}
    (h₁ : ∀ (x y : Q.Generator 0 1) (φ : WhitneyClass (torus (range ∘ Q.curve 0))
      (torus (range ∘ Q.curve 1)) x.1 y.1),
      IsWFree (range ∘ Q.curve 0) (range ∘ Q.curve 1) Q.w φ → lab₁ y = lab₁ x)
    (h₂ : ∀ (x y : Q.Generator 0 2) (φ : WhitneyClass (torus (range ∘ Q.curve 0))
      (torus (range ∘ Q.curve 2)) x.1 y.1),
      IsWFree (range ∘ Q.curve 0) (range ∘ Q.curve 2) Q.w φ → lab₂ y = lab₂ x)
    (h₃ : ∀ (x y : Q.Generator 0 3) (φ : WhitneyClass (torus (range ∘ Q.curve 0))
      (torus (range ∘ Q.curve 3)) x.1 y.1),
      IsWFree (range ∘ Q.curve 0) (range ∘ Q.curve 3) Q.w φ → lab₃ y = lab₃ x)
    {θ : Q.Generator 1 2} {θ' : Q.Generator 2 3} {θ'' : Q.Generator 1 3}
    (hθlab : ∀ (x : Q.Generator 0 1) (y : Q.Generator 0 2)
      (ψ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
        (torus (range ∘ Q.curve 2)) x.1 θ.1 y.1), IsWFreeTriangle Q.w ψ → lab₂ y = lab₁ x)
    {e : Q.Generator 0 1 ≃ Q.Generator 0 3} (he : ∀ x, lab₃ (e x) = lab₁ x)
    (acyclic : ∀ x, ¬ Relation.TransGen (TriangleStep e) x x)
    (hdiag : ∀ (x : Q.Generator 0 1) (v : Q.Generator 1 3) (f : Q.Surface → ℤ), v ≠ θ'' →
      HS.IsTriangleDomain (Q.curve 0) (Q.curve 1) (Q.curve 3) x.1 v.1 (e x).1 f →
      (∀ p ∈ range Q.w, f p = 0) →
      ¬ ∀ p ∈ (univ \ (Manifold3.circleSet (Q.curve 0) ∪ Manifold3.circleSet (Q.curve 1))) \
        Manifold3.circleSet (Q.curve 3), 0 ≤ f p)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d)))
    (cycle₁₂ : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      (Q.pair 1 2 (by decide)).hatDifferential J (single θ 1) = 0)
    (cycle₂₃ : (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J =>
      (Q.pair 2 3 (by decide)).hatDifferential J (single θ' 1) = 0)
    (htop : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
      (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
      ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 1) (range ∘ Q.curve 2)
          (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
        ∃ K, P K ∧ triangleMap (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3) Q.w K
          (single θ 1 ⊗ₜ single θ' 1) θ'' = 1)
    (hone : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
      (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
      ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1)
          (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
        ∃ K, P K ∧ ∀ x, triangleMap (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
          Q.w K (single x 1 ⊗ₜ single θ'' 1) (e x) = 1)
    (htri : Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts Q ∅ J K)
    (P₁ P₂ : (ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop)
    (hP₁ : (Δ.pairData 0 1 (by decide)).HoldsForGenericPath P₁)
    (hP₂ : (Δ.pairData 0 2 (by decide)).HoldsForGenericPath P₂) :
    ∃ J J', P₁ J ∧ P₂ J' ∧ ∀ l,
      finrank (ZMod 2) (differentialHomology (levelComponent lab₁ lab₁ {l}
        ((Q.pair 0 1 (by decide)).hatDifferential J))) ≤
      finrank (ZMod 2) (differentialHomology (levelComponent lab₂ lab₂ {l}
        ((Q.pair 0 2 (by decide)).hatDifferential J'))) := by
  classical
  obtain ⟨S, hS, hT⟩ := htri
  let C : Fin 3 → ∀ i j : Fin 4, i < j → (ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop :=
    ![fun i j _ J => S i j J,
      fun i j _ J => (i = 0 → j = 1 → P₁ J) ∧ (i = 0 → j = 2 → P₂ J),
      fun i j _ J => (∀ (_ : i = 1) (_ : j = 2),
          (Q.pair 1 2 (by decide)).hatDifferential J (single θ 1) = 0) ∧
        ∀ (_ : i = 2) (_ : j = 3),
          (Q.pair 2 3 (by decide)).hatDifferential J (single θ' 1) = 0]
  have hC : ∀ a i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (C a i j h) := by
    intro a i j h
    fin_cases a
    · exact hS i j h
    · show (Δ.pairData i j h.ne).HoldsForGenericPath fun J => _ ∧ _
      by_cases e₁ : i = 0 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := e₁
        obtain ⟨G, hG, hd, hP⟩ := hP₁
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ _ => hP J hJ, fun _ e => absurd e (by decide)⟩⟩
      by_cases e₂ : i = 0 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e₂
        obtain ⟨G, hG, hd, hP⟩ := hP₂
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ e => absurd e (by decide), fun _ _ => hP J hJ⟩⟩
      exact HS.holdsForGenericPath_of_forall _ fun J =>
        ⟨fun a b => absurd ⟨a, b⟩ e₁, fun a b => absurd ⟨a, b⟩ e₂⟩
    · show (Δ.pairData i j h.ne).HoldsForGenericPath fun J => _ ∧ _
      by_cases e₁ : i = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e₁
        obtain ⟨G, hG, hd, hP⟩ := cycle₁₂
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ _ => hP J hJ, fun e => absurd e (by decide)⟩⟩
      by_cases e₂ : i = 2 ∧ j = 3
      · obtain ⟨rfl, rfl⟩ := e₂
        obtain ⟨G, hG, hd, hP⟩ := cycle₂₃
        exact ⟨G, hG, hd, fun J hJ => ⟨fun e => absurd e (by decide), fun _ _ => hP J hJ⟩⟩
      exact HS.holdsForGenericPath_of_forall _ fun J =>
        ⟨fun a b => absurd ⟨a, b⟩ e₁, fun a b => absurd ⟨a, b⟩ e₂⟩
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ hO C hC
  have hJO : ∀ i j, i < j → J i j ∈ O := fun i j h => (hJ i j h).1
  have hJp : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j) := fun i j h => (hJ i j h).2.1
  obtain ⟨F, hF, hQ⟩ := hT J fun i j h => (hJ i j h).2.2 0
  obtain ⟨K₀, hK₀⟩ := HS.exists_families Δ hJp (fun _ : Unit => F) fun _ i j l a b => hF i j l a b
  obtain ⟨K₁, hK₁, hK₁top⟩ := htop _ (hJO 1 2 (by decide)) _ (hJO 2 3 (by decide)) _
    (hJO 1 3 (by decide)) (hJp 1 2 (by decide)) (hJp 2 3 (by decide)) (hJp 1 3 (by decide)) _
    (hF 1 2 3 (by decide) (by decide))
  obtain ⟨K₂, ⟨hK₂, T, hfam⟩, hK₂one⟩ := hone _ (hJO 0 1 (by decide)) _ (hJO 1 3 (by decide)) _
    (hJO 0 3 (by decide)) (hJp 0 1 (by decide)) (hJp 1 3 (by decide)) (hJp 0 3 (by decide))
    (fun K => F 0 1 3 K ∧ ∃ T, IsTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1)
      (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 3) (J 0 3) T K)
    fun T hT' => ⟨(hF 0 1 3 (by decide) (by decide) T hT').1,
      (hF 0 1 3 (by decide) (by decide) T hT').2.imp fun G hG =>
        ⟨hG.1, hG.2.1, fun K hK => ⟨hG.2.2 K hK, T, K.2⟩⟩⟩
  set K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x :=
    fun i j l => if i = 1 ∧ j = 2 ∧ l = 3 then K₁
      else if i = 0 ∧ j = 1 ∧ l = 3 then K₂ else K₀ i j l with hKdef
  have hK : ∀ i j l, i < j → j < l → F i j l (K i j l) := by
    intro i j l hij hjl
    simp only [hKdef]
    split_ifs with e₁ e₂
    · obtain ⟨rfl, rfl, rfl⟩ := e₁; exact hK₁
    · obtain ⟨rfl, rfl, rfl⟩ := e₂; exact hK₂
    · exact hK₀ () i j l hij hjl
  obtain ⟨hchain, H, -, hH⟩ := hQ K K hK hK _ (HS.isLevelSystem_zero Q)
  have hc₁ := (hchain 0 1 2 (by decide) (by decide)).1
  have hc₂ := (hchain 0 2 3 (by decide) (by decide)).1
  have hc₃ := (hchain 0 1 3 (by decide) (by decide)).1
  have hc₄ := (hchain 1 2 3 (by decide) (by decide)).1
  have hθ := ((hJ 1 2 (by decide)).2.2 2).1 rfl rfl
  have hθ' := ((hJ 2 3 (by decide)).2.2 2).2 rfl rfl
  have ftop : tri Q K 1 2 3 (single θ 1 ⊗ₜ single θ' 1) θ'' = 1 := by
    simpa [hKdef, tri] using hK₁top
  have fone : ∀ x, slot (tri Q K 0 1 3) θ'' (single x 1) (e x) = 1 := fun x => by
    simpa [hKdef, tri, HS.slot_apply] using hK₂one x
  have ffam : IsTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 3) (J 0 3) T (K 0 1 3) := by
    simpa [hKdef] using hfam
  set d₁ := (Q.pair 0 1 (by decide)).hatDifferential (J 0 1)
  set d₃ := (Q.pair 0 3 (by decide)).hatDifferential (J 0 3)
  -- the product of the tops is a cycle
  set w := tri Q K 1 2 3 (single θ 1 ⊗ₜ single θ' 1) with hw
  have hcyc : (Q.pair 1 3 (by decide)).hatDifferential (J 1 3) w = 0 := by
    have h := LinearMap.congr_fun hc₄ (single θ 1 ⊗ₜ single θ' 1)
    simp only [LinearMap.comp_apply, tensorDifferential, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hθ, hθ', TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, map_zero] at h
    exact h
  -- the map with the product
  let φ : (Q.Generator 0 1 →₀ ZMod 2) →ₗ[ZMod 2] (Q.Generator 0 3 →₀ ZMod 2) :=
    tri Q K 0 1 3 ∘ₗ (TensorProduct.mk (ZMod 2) (Q.Generator 0 1 →₀ ZMod 2)
      (Q.Generator 1 3 →₀ ZMod 2)).flip w
  have hφ : φ ∘ₗ d₁ = d₃ ∘ₗ φ := by
    refine LinearMap.ext fun v => ?_
    have h := LinearMap.congr_fun hc₃ (v ⊗ₜ w)
    simp only [LinearMap.comp_apply, tensorDifferential, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hcyc, TensorProduct.tmul_zero,
      add_zero] at h
    exact h.symm
  let k : (Q.Generator 0 1 →₀ ZMod 2) →ₗ[ZMod 2] (Q.Generator 0 3 →₀ ZMod 2) :=
    H ∘ₗ (TensorProduct.mk (ZMod 2) ((Q.Generator 0 1 →₀ ZMod 2) ⊗[ZMod 2]
      (Q.Generator 1 2 →₀ ZMod 2)) (Q.Generator 2 3 →₀ ZMod 2)).flip (single θ' 1) ∘ₗ
        (TensorProduct.mk (ZMod 2) (Q.Generator 0 1 →₀ ZMod 2)
          (Q.Generator 1 2 →₀ ZMod 2)).flip (single θ 1)
  have hhom : d₃ ∘ₗ k + k ∘ₗ d₁ = slot (tri Q K 0 2 3) θ' ∘ₗ slot (tri Q K 0 1 2) θ - φ := by
    refine LinearMap.ext fun v => ?_
    have h := LinearMap.congr_fun hH ((v ⊗ₜ single θ 1) ⊗ₜ single θ' 1)
    simp only [tensorDifferential, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, hθ, hθ', TensorProduct.tmul_zero, add_zero] at h
    exact h.symm
  -- the entries of the map
  have hentry : ∀ x y, φ (single x 1) (e y) =
      ∑ v ∈ w.support, w v * slot (tri Q K 0 1 3) v (single x 1) (e y) := fun x y =>
    Counts.apply_eq_sum_support (tri Q K 0 1 3 ∘ₗ TensorProduct.mk (ZMod 2) _ _ (single x 1)) w _
  have hstep : ∀ (x : Q.Generator 0 1) (v : Q.Generator 1 3) (y : Q.Generator 0 1),
      slot (tri Q K 0 1 3) v (single x 1) (e y) ≠ 0 →
      ∃ f, HS.IsTriangleDomain (Q.curve 0) (Q.curve 1) (Q.curve 3) x.1 v.1 (e y).1 f ∧
        (∀ p ∈ range Q.w, f p = 0) ∧
        ∀ p ∈ (univ \ (Manifold3.circleSet (Q.curve 0) ∪ Manifold3.circleSet (Q.curve 1))) \
          Manifold3.circleSet (Q.curve 3), 0 ≤ f p := fun x v y h => by
    obtain ⟨u, ψ, hψ, -, hu⟩ := exists_mem_rigidTriangles_of_slot_ne_zero (by decide) h
    obtain ⟨f, hf, hfw, hnn, -⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ ffam hψ hu
    exact ⟨f, hf, hfw, hnn⟩
  have flab : ∀ x y, slot (tri Q K 0 1 2) θ (single x 1) y ≠ 0 → lab₂ y = lab₁ x := fun x y h => by
    obtain ⟨u, ψ, hψ, -, -⟩ := exists_mem_rigidTriangles_of_slot_ne_zero (by decide) h
    exact hθlab x y ψ hψ
  refine ⟨J 0 1, J 0 2, ((hJ 0 1 (by decide)).2.2 1).1 rfl rfl,
    ((hJ 0 2 (by decide)).2.2 1).2 rfl rfl, fun l => ?_⟩
  have : Finite (Q.Generator 0 1) := (Q.pair 0 1 (by decide)).finite_generator
  have : Finite (Q.Generator 0 2) := (Q.pair 0 2 (by decide)).finite_generator
  refine finrank_classHomology_le_of_triangle
    (fun x y h => PointedDiagram.label_eq_of_hatDifferential_ne_zero
      (D := Q.pair 0 1 (by decide)) h₁ h)
    (fun x y h => PointedDiagram.label_eq_of_hatDifferential_ne_zero
      (D := Q.pair 0 2 (by decide)) h₂ h)
    (fun x y h => PointedDiagram.label_eq_of_hatDifferential_ne_zero
      (D := Q.pair 0 3 (by decide)) h₃ h)
    (k := k) (φ := φ) (R := TriangleStep e)
    (HS.slot_comm hc₁ hθ) (HS.slot_comm hc₂ hθ') hφ flab hhom e he acyclic
    (fun x => ?_) (fun x y hxy h => ?_) l
  · rw [hentry, Finset.sum_eq_single_of_mem θ''
      (mem_support_iff.2 (by rw [ftop]; exact one_ne_zero)) fun v _ hv => ?_, ftop, fone, one_mul]
    by_contra hne
    obtain ⟨f, hf, hfw, hnn⟩ := hstep x v x (right_ne_zero_of_mul hne)
    exact hdiag x v f hv hf hfw hnn
  · rw [hentry] at h
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨f, hf, hfw, hnn⟩ := hstep x v y (right_ne_zero_of_mul hv)
    exact ⟨hxy, v.1, f, hf, hfw, hnn⟩

end FloerAnalysis.Surgery

end
