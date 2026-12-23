/-
Choices of structures on a quadruple that have the facts of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.HS.GenericChoice
import Canon.Lemmas.FloerAnalysis.HS.SlideReduction
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice.Basic

/-!
# Structures with the facts of a quadruple

When the top generators of the three translate pairs are cycles for generic paths, and for paths
near the complex structure some families in any generic sets give the product of the top
generators and a bijective small map, the theorem on triangles and associativity gives in any
two generic sets of paths of the first two pairs some that have the facts of a handleslide.

## Main results

* `FloerAnalysis.HS.TriangleFacts`: what is used of the theorem on triangles.
* `FloerAnalysis.HS.QuadrupleModel`: what is used of the model.
* `FloerAnalysis.HS.exists_quadrupleFacts_and`, `exists_quadrupleFacts`: the choice, with a
  further generic property or without.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct Topology
open HeegaardFloer Set

namespace FloerAnalysis.HS

variable {Q : MultiDiagram 4}

/-- For compatible levels of the points `z` the triangle maps are filtered chain maps and
associative up to filtered homotopy. -/
def TriangleFacts (Q : MultiDiagram 4) (z : Finset Q.Surface)
    (J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x)
    (K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) : Prop :=
  ∀ A, Q.IsLevelSystem z A →
    (∀ i j l (hij : i < j) (hjl : j < l),
      IsFilteredChainMap ((Finsupp.basisSingleOne (R := ZMod 2)).tensorProduct
          (Finsupp.basisSingleOne (R := ZMod 2))) (tensorLevel (A i j) (A j l)) (A i l)
        (tensorDifferential ((Q.pair i j hij.ne).hatDifferential (J i j))
          ((Q.pair j l hjl.ne).hatDifferential (J j l)))
        ((Q.pair i l (hij.trans hjl).ne).hatDifferential (J i l)) (tri Q K i j l)) ∧
    AreFilteredHomotopic (((Finsupp.basisSingleOne (R := ZMod 2)).tensorProduct
        (Finsupp.basisSingleOne (R := ZMod 2))).tensorProduct
          (Finsupp.basisSingleOne (R := ZMod 2)))
      (tensorLevel (tensorLevel (A 0 1) (A 1 2)) (A 2 3)) (A 0 3)
      (tensorDifferential (tensorDifferential ((Q.pair 0 1 (by decide)).hatDifferential (J 0 1))
          ((Q.pair 1 2 (by decide)).hatDifferential (J 1 2)))
        ((Q.pair 2 3 (by decide)).hatDifferential (J 2 3)))
      ((Q.pair 0 3 (by decide)).hatDifferential (J 0 3))
      (tri Q K 0 2 3 ∘ₗ (tri Q K 0 1 2).rTensor _)
      ((tri Q K 0 1 3 ∘ₗ (tri Q K 1 2 3).lTensor _) ∘ₗ
        (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap)

/-- The model of a slide or of a short step, for the points `u` and the top generators `θ`, `θ'`,
`θ''` of the three translate pairs; `O` is a set of paths about the complex structure. -/
structure QuadrupleModel (Δ : MultiAnalyticData Q) (u : Finset Q.Surface)
    (O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d)))
    (θ : Q.Generator 1 2) (θ' : Q.Generator 2 3) (θ'' : Q.Generator 1 3) : Prop where
  /-- The paths of `O` are near the complex structure. -/
  nhds : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d))
  /-- The points are off all the circles. -/
  notMem : ∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (Q.curve i c)
  /-- Points that filter the first pair filter the quadruple. -/
  vanishes : (Q.pair 0 1 (by decide)).VanishesOnPeriodic u →
    ∀ φ, Q.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0
  /-- The first top generator is a cycle. -/
  cycle₁₂ : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
    (Q.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0
  /-- The second top generator is a cycle. -/
  cycle₂₃ : (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J =>
    (Q.pair 2 3 (by decide)).hatDifferential J (Finsupp.single θ' 1) = 0
  /-- The third top generator is a cycle. -/
  cycle₁₃ : (Δ.pairData 1 3 (by decide)).HoldsForGenericPath fun J =>
    (Q.pair 1 3 (by decide)).hatDifferential J (Finsupp.single θ'' 1) = 0
  /-- The triangle with the three top generators. -/
  product : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
    (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
    ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3)
        Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
      ∃ K, P K ∧ triangleMap (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3) Q.w K
        (Finsupp.single θ 1 ⊗ₜ Finsupp.single θ' 1) = Finsupp.single θ'' 1
  /-- The levels of the three top generators. -/
  level : ∀ z ⊆ u, ∀ A, Q.IsLevelSystem z A → A 1 3 θ'' = A 1 2 θ + A 2 3 θ'
  /-- The small map. -/
  small : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
    (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
    ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
        Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
      ∃ K, P K ∧ ∀ z ⊆ u, ∀ A, Q.IsLevelSystem z A →
        Function.Bijective (sameLevel (A 0 1) (fun v => A 0 3 v - A 1 3 θ'')
          (slot (triangleMap (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3) Q.w K)
            θ''))
  /-- Classes of discs pass along the triangles with the first top generator. -/
  pass : ∀ K, ∀ z ⊆ u, ∀ A, Q.IsLevelSystem z A →
    ∀ x x' y y', TopJoined Q K θ x x' → TopJoined Q K θ y y' →
      PassesClasses (Q.pair 0 1 (by decide)) (Q.pair 0 2 (by decide)) rfl z z (A 0 1) (A 0 2)
          x y x' y' ∧
        PassesClasses (Q.pair 0 2 (by decide)) (Q.pair 0 1 (by decide)) rfl z z (A 0 2) (A 0 1)
          x' y' x y

/-- The multiplicities of a triangle that joins two generators are integers that give the
difference of compatible levels. -/
theorem exists_int_of_topJoined {u : Finset Q.Surface}
    (hu : ∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (Q.curve i c)) {A : ∀ i j, Q.Generator i j → ℚ}
    (hA : Q.IsLevelSystem u A)
    {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    {θ : Q.Generator 1 2} {x : Q.Generator 0 1} {x' : Q.Generator 0 2}
    (h : TopJoined Q K θ x x') : ∃ m : ℤ, (m : ℚ) = A 0 1 x + A 1 2 θ - A 0 2 x' := by
  classical
  obtain ⟨-, ψ, hψ, -, -⟩ := h
  have hm : ∀ p ∈ u, ∃ n, IsTriangleMultiplicity p ψ n := fun p hp => by
    have hp' : ∀ i k, p ∉ range (Q.curve i k) := fun i k hk =>
      hu p hp (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, hk⟩⟩)
    exact exists_isTriangleMultiplicity (hp' 0) (hp' 1) (hp' 2) ψ
  choose! m hm using hm
  refine ⟨∑ p ∈ u, m p, ?_⟩
  rw [hA.2 0 1 2 (by decide) (by decide) x θ x' ψ hψ m hm]
  push_cast
  rfl

/-- Without points zero levels are compatible. -/
theorem isLevelSystem_zero (Q : MultiDiagram 4) :
    Q.IsLevelSystem ∅ fun _ _ _ => 0 :=
  ⟨fun i j _ x y φ _ m _ => by simp, fun i j l _ _ x y v ψ _ m _ => by simp⟩

/-- **Structures with the facts of a quadruple** and any further property that holds for generic
paths and families, in any two generic sets of paths of the first two pairs. -/
theorem exists_quadrupleFacts_and {Δ : MultiAnalyticData Q} {u : Finset Q.Surface}
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d))}
    {θ : Q.Generator 1 2} {θ' : Q.Generator 2 3} {θ'' : Q.Generator 1 3}
    (M : QuadrupleModel Δ u O θ θ' θ'')
    (hsq : ∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath fun J =>
      (Q.pair i j h.ne).hatDifferential J ∘ₗ (Q.pair i j h.ne).hatDifferential J = 0)
    (htri : ∀ z : Finset Q.Surface, (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (Q.curve i c)) →
      (∀ φ, Q.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => TriangleFacts Q z J K)
    (hlevels : (∀ φ, Q.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
      ∃ A, Q.IsLevelSystem u A)
    {R : (Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
        TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) →
      (Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
        TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop}
    (hR : Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ => R J K)
    (P₁ P₂ : (ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop)
    (h₁ : (Δ.pairData 0 1 (by decide)).HoldsForGenericPath P₁)
    (h₂ : (Δ.pairData 0 2 (by decide)).HoldsForGenericPath P₂) :
    ∃ J K, P₁ (J 0 1) ∧ P₂ (J 0 2) ∧ QuadrupleFacts Q u J K θ ∧ R J K := by
  classical
  -- the filtering points that are used
  set z : Finset Q.Surface :=
    if (Q.pair 0 1 (by decide)).VanishesOnPeriodic u then u else ∅ with hz
  have hzu : z ⊆ u := by
    rw [hz]; split_ifs <;> simp
  have hzv : ∀ φ, Q.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0 := by
    rw [hz]
    split_ifs with hv
    · exact M.vanishes hv
    · simp
  obtain ⟨S₀, hS₀, hT₀⟩ := htri ∅ (by simp) (by simp)
  obtain ⟨S, hS, hT⟩ := htri z (fun p hp => M.notMem p (hzu hp)) hzv
  obtain ⟨S₁, hS₁, hT₁⟩ := hR
  -- the paths
  let C : Fin 6 → ∀ i j : Fin 4, i < j → (ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop :=
    ![fun i j _ J => S₀ i j J, fun i j _ J => S i j J,
      fun i j h J => (Q.pair i j h.ne).hatDifferential J ∘ₗ (Q.pair i j h.ne).hatDifferential J = 0,
      fun i j _ J => (i = 0 → j = 1 → P₁ J) ∧ (i = 0 → j = 2 → P₂ J),
      fun i j h J => (∀ (hi : i = 1) (hj : j = 2),
          (Q.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0) ∧
        (∀ (hi : i = 2) (hj : j = 3),
          (Q.pair 2 3 (by decide)).hatDifferential J (Finsupp.single θ' 1) = 0) ∧
        ∀ (hi : i = 1) (hj : j = 3),
          (Q.pair 1 3 (by decide)).hatDifferential J (Finsupp.single θ'' 1) = 0,
      fun i j _ J => S₁ i j J]
  have hC : ∀ a i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (C a i j h) := by
    intro a i j h
    fin_cases a
    · exact hS₀ i j h
    · exact hS i j h
    · exact hsq i j h
    · show (Δ.pairData i j h.ne).HoldsForGenericPath fun J => _ ∧ _
      by_cases e₁ : i = 0 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := e₁
        obtain ⟨G, hG, hd, hP⟩ := h₁
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ _ => hP J hJ, fun _ e => absurd e (by decide)⟩⟩
      by_cases e₂ : i = 0 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e₂
        obtain ⟨G, hG, hd, hP⟩ := h₂
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ e => absurd e (by decide), fun _ _ => hP J hJ⟩⟩
      exact holdsForGenericPath_of_forall _ fun J =>
        ⟨fun a b => absurd ⟨a, b⟩ e₁, fun a b => absurd ⟨a, b⟩ e₂⟩
    · show (Δ.pairData i j h.ne).HoldsForGenericPath fun J => _ ∧ _ ∧ _
      by_cases e₁ : i = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e₁
        obtain ⟨G, hG, hd, hP⟩ := M.cycle₁₂
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ _ => hP J hJ, fun e => absurd e (by decide),
          fun _ e => absurd e (by decide)⟩⟩
      by_cases e₂ : i = 2 ∧ j = 3
      · obtain ⟨rfl, rfl⟩ := e₂
        obtain ⟨G, hG, hd, hP⟩ := M.cycle₂₃
        exact ⟨G, hG, hd, fun J hJ => ⟨fun e => absurd e (by decide), fun _ _ => hP J hJ,
          fun e => absurd e (by decide)⟩⟩
      by_cases e₃ : i = 1 ∧ j = 3
      · obtain ⟨rfl, rfl⟩ := e₃
        obtain ⟨G, hG, hd, hP⟩ := M.cycle₁₃
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ e => absurd e (by decide),
          fun e => absurd e (by decide), fun _ _ => hP J hJ⟩⟩
      exact holdsForGenericPath_of_forall _ fun J => ⟨fun a b => absurd ⟨a, b⟩ e₁,
        fun a b => absurd ⟨a, b⟩ e₂, fun a b => absurd ⟨a, b⟩ e₃⟩
    · exact hS₁ i j h
  obtain ⟨J, hJ⟩ := exists_paths Δ M.nhds C hC
  have hJO : ∀ i j, i < j → J i j ∈ O := fun i j h => (hJ i j h).1
  have hJp : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j) := fun i j h => (hJ i j h).2.1
  obtain ⟨F₀, hF₀, hQ₀⟩ := hT₀ J fun i j h => (hJ i j h).2.2 0
  obtain ⟨F, hF, hQ⟩ := hT J fun i j h => (hJ i j h).2.2 1
  obtain ⟨F₁, hF₁, hQ₁⟩ := hT₁ J fun i j h => (hJ i j h).2.2 5
  -- the families
  have hF' : ∀ (a : Fin 3) i j l, i < j → j < l →
      HoldsForGenericTriangleFamily (range ∘ Q.curve i) (range ∘ Q.curve j) (range ∘ Q.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) (![F₀ i j l, F i j l, F₁ i j l] a) := by
    intro a i j l hij hjl
    fin_cases a
    · exact hF₀ i j l hij hjl
    · exact hF i j l hij hjl
    · exact hF₁ i j l hij hjl
  obtain ⟨K₀, hK₀⟩ := exists_families Δ hJp (fun a i j l => ![F₀ i j l, F i j l, F₁ i j l] a) hF'
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨K₁, hK₁, hprod⟩ := M.product _ (hJO 1 2 (by decide)) _ (hJO 2 3 (by decide)) _
    (hJO 1 3 (by decide)) (hJp 1 2 (by decide)) (hJp 2 3 (by decide)) (hJp 1 3 (by decide)) _
    (holdsForGenericTriangleFamily_forall (hJ₀ 1 2).1 (hJ₀ 2 3).1 (hJp 1 2 (by decide))
      (hJp 2 3 (by decide)) (hJp 1 3 (by decide)) fun a => hF' a 1 2 3 (by decide) (by decide))
  obtain ⟨K₂, hK₂, hsmall⟩ := M.small _ (hJO 0 1 (by decide)) _ (hJO 1 3 (by decide)) _
    (hJO 0 3 (by decide)) (hJp 0 1 (by decide)) (hJp 1 3 (by decide)) (hJp 0 3 (by decide)) _
    (holdsForGenericTriangleFamily_forall (hJ₀ 0 1).1 (hJ₀ 1 3).1 (hJp 0 1 (by decide))
      (hJp 1 3 (by decide)) (hJp 0 3 (by decide)) fun a => hF' a 0 1 3 (by decide) (by decide))
  set K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x :=
    fun i j l => if i = 1 ∧ j = 2 ∧ l = 3 then K₁
      else if i = 0 ∧ j = 1 ∧ l = 3 then K₂ else K₀ i j l with hKdef
  have hK : ∀ a i j l, i < j → j < l → ![F₀ i j l, F i j l, F₁ i j l] a (K i j l) := by
    intro a i j l hij hjl
    simp only [hKdef]
    split_ifs with e₁ e₂
    · obtain ⟨rfl, rfl, rfl⟩ := e₁; exact hK₁ a
    · obtain ⟨rfl, rfl, rfl⟩ := e₂; exact hK₂ a
    · exact hK₀ a i j l hij hjl
  have f₀ := hQ₀ K K (fun i j l a b => hK 0 i j l a b) fun i j l a b => hK 0 i j l a b
  have f := hQ K K (fun i j l a b => hK 1 i j l a b) fun i j l a b => hK 1 i j l a b
  have maps : ∀ z' ⊆ u, (∀ φ, Q.IsMultiPeriodicDomain φ → ∑ p ∈ z', φ p = 0) →
      TriangleFacts Q z' J K → ∀ A, Q.IsLevelSystem z' A →
      QuadrupleMaps ((Q.pair 0 1 (by decide)).hatDifferential (J 0 1))
        ((Q.pair 0 2 (by decide)).hatDifferential (J 0 2))
        ((Q.pair 0 3 (by decide)).hatDifferential (J 0 3)) (A 0 1) (A 0 2) (A 0 3) (A 1 2)
        (A 1 3) (A 2 3) (tri Q K 0 1 2) θ := by
    intro z' hz' hv' hfacts A hA
    obtain ⟨hchain, hassoc⟩ := hfacts A hA
    refine quadrupleMaps_of_triangles hchain hassoc (fun j h => level_le_of_levelSystem Δ h hA
      (hJp 0 j h) (MultiDiagram.vanishesOnPeriodic_pair hv' h.ne))
      (((hJ 1 2 (by decide)).2.2 4).1 rfl rfl) (((hJ 2 3 (by decide)).2.2 4).2.1 rfl rfl)
      (((hJ 1 3 (by decide)).2.2 4).2.2 rfl rfl) ?_ (M.level z' hz' A hA) ?_
    · simpa [hKdef, tri] using hprod
    · simpa [hKdef, tri] using hsmall z' hz' A hA
  refine ⟨J, K, ((hJ 0 1 (by decide)).2.2 3).1 rfl rfl, ((hJ 0 2 (by decide)).2.2 3).2 rfl rfl,
    { sq₁ := (hJ 0 1 (by decide)).2.2 2
      sq₂ := (hJ 0 2 (by decide)).2.2 2
      plain := maps ∅ (Finset.empty_subset u) (fun φ _ => Finset.sum_empty) f₀ _
        (isLevelSystem_zero Q)
      pass := M.pass K ∅ (Finset.empty_subset u) _ (isLevelSystem_zero Q)
      filtered := fun hv => ?_ },
    hQ₁ K K (fun i j l a b => hK 2 i j l a b) fun i j l a b => hK 2 i j l a b⟩
  have e : z = u := by rw [hz, if_pos hv]
  rw [e] at f hzv
  obtain ⟨A, hA⟩ := hlevels hzv
  exact ⟨A, hA, maps u (Finset.Subset.refl u) hzv f A hA,
    fun x x' h => exists_int_of_topJoined M.notMem hA h, M.pass K u (Finset.Subset.refl u) A hA⟩

/-- **Structures with the facts of a quadruple** in any two generic sets of paths of the first
two pairs. -/
theorem exists_quadrupleFacts {Δ : MultiAnalyticData Q} {u : Finset Q.Surface}
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d))}
    {θ : Q.Generator 1 2} {θ' : Q.Generator 2 3} {θ'' : Q.Generator 1 3}
    (M : QuadrupleModel Δ u O θ θ' θ'')
    (hsq : ∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath fun J =>
      (Q.pair i j h.ne).hatDifferential J ∘ₗ (Q.pair i j h.ne).hatDifferential J = 0)
    (htri : ∀ z : Finset Q.Surface, (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (Q.curve i c)) →
      (∀ φ, Q.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => TriangleFacts Q z J K)
    (hlevels : (∀ φ, Q.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
      ∃ A, Q.IsLevelSystem u A)
    (P₁ P₂ : (ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop)
    (h₁ : (Δ.pairData 0 1 (by decide)).HoldsForGenericPath P₁)
    (h₂ : (Δ.pairData 0 2 (by decide)).HoldsForGenericPath P₂) :
    ∃ J K θ, P₁ (J 0 1) ∧ P₂ (J 0 2) ∧ QuadrupleFacts Q u J K θ := by
  obtain ⟨J, K, hJ₁, hJ₂, hf, -⟩ := exists_quadrupleFacts_and M hsq htri hlevels
    (htri ∅ (by simp) (by simp)) P₁ P₂ h₁ h₂
  exact ⟨J, K, θ, hJ₁, hJ₂, hf⟩

end FloerAnalysis.HS
