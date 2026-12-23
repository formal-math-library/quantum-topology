/-
The exact triangle of a quadruple that models the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Lemmas.FloerAnalysis.SURG.TriangleAssembly
import Canon.Lemmas.FloerAnalysis.SURG.TriangleLevels

/-!
# The exact triangle of a model quadruple

In a model of the surgery triangle the generators of the pair `(0, 2)` are copies of those of
`(0, 1)` and `(0, 3)` in the same windows, the tops are cycles with product zero, and next to the
complex structure some families in every generic set lead each generator to its copy an odd
number of times.  With levels that are compatible with weighted far points every other entry
lowers the level, so generic paths give an exact triangle of the three homologies.

## Main definitions

* `FloerAnalysis.Surgery.TriangleModel`: the model.

## Main results

* `FloerAnalysis.Surgery.exists_paths_exact_triangle`: the exact triangle.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff TensorProduct Topology

noncomputable section

namespace FloerAnalysis.Surgery

variable {M : MultiDiagram 4} {e : ℕ}

/-- A *model of the surgery triangle*: far data for the first family and an auxiliary picture `c`
that the other families miss, weighted points `z` among the far ones, the matching of generators
`g` within the windows, and the tops `θ`, `θ'` with their counts for paths in `O`. -/
structure TriangleModel (Δ : MultiAnalyticData M) (c : Fin e → Circle → M.Surface)
    (Q K : Set M.Surface) (circ : M.Surface → Fin M.d) (lo hi : M.Surface → ℝ)
    (ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ)
    (q : M.Surface → ZMod 4 → M.Surface) (z : Finset M.Surface)
    (O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)))
    (θ : M.Generator 1 2) (θ' : M.Generator 2 3)
    (g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2) : Prop where
  /-- The far data. -/
  isFarData : HS.IsFarData (M.curve 0) c Q K circ lo hi ch q
  /-- The other families miss the compact set. -/
  miss : ∀ i, i ≠ 0 → Disjoint (circleSet (M.curve i)) K
  /-- The points are far ones. -/
  subset : ↑z ⊆ Q
  /-- Every far region has one of them. -/
  meets : ∀ x ∈ univ \ (circleSet (M.curve 0) ∪ circleSet c), ∃ p ∈ z,
    p ∈ connectedComponentIn (univ \ (circleSet (M.curve 0) ∪ circleSet c)) x
  /-- They are off all the circles. -/
  notMem : ∀ p ∈ z, p ∉ ⋃ i, ⋃ k, range (M.curve i k)
  /-- They filter the quadruple. -/
  vanishes : ∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0
  /-- Copies lie in the same windows. -/
  windows : ∀ x (s t : Fin M.d → ℝ),
    SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s k))) =
      Sum.elim Subtype.val Subtype.val x →
    SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (t k))) = (g x).1 →
      SameWindows (circleSet (M.curve 0) ∩ circleSet c) circ lo hi s t
  /-- The windows tell the generators of the middle pair apart. -/
  separates : ∀ (v v' : M.Generator 0 2) (s t : Fin M.d → ℝ),
    SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s k))) = v.1 →
    SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (t k))) = v'.1 →
      SameWindows (circleSet (M.curve 0) ∩ circleSet c) circ lo hi s t → v = v'
  /-- The paths of `O` are near the complex structure. -/
  nhds : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d))
  /-- The first top is a cycle. -/
  cycle₁₂ : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
    (M.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0
  /-- The second top is a cycle. -/
  cycle₂₃ : (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J =>
    (M.pair 2 3 (by decide)).hatDifferential J (Finsupp.single θ' 1) = 0
  /-- The product of the tops vanishes. -/
  product : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
    (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
    ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve 1) (range ∘ M.curve 2) (range ∘ M.curve 3)
        Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
      ∃ L, P L ∧ triangleMap (range ∘ M.curve 1) (range ∘ M.curve 2) (range ∘ M.curve 3) M.w L
        (Finsupp.single θ 1 ⊗ₜ Finsupp.single θ' 1) = 0
  /-- The first map leads to the copies. -/
  diag₁ : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
    (Δ.pairData 1 2 (by decide)).IsPath J₂ → (Δ.pairData 0 2 (by decide)).IsPath J₃ →
    ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2)
        Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
      ∃ L, P L ∧ ∀ x, triangleMap (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2) M.w L
        (Finsupp.single x 1 ⊗ₜ Finsupp.single θ 1) (g (Sum.inl x)) = 1
  /-- The second map leads back from the copies. -/
  diag₂ : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 2 (by decide)).IsPath J₁ →
    (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
    ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve 0) (range ∘ M.curve 2) (range ∘ M.curve 3)
        Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
      ∃ L, P L ∧ ∀ y, triangleMap (range ∘ M.curve 0) (range ∘ M.curve 2) (range ∘ M.curve 3) M.w L
        (Finsupp.single (g (Sum.inr y)) 1 ⊗ₜ Finsupp.single θ' 1) y = 1
  /-- The levels along the small triangles of the first map. -/
  level₁ : ∀ A, M.IsLevelSystem z A → ∀ x, A 0 2 (g (Sum.inl x)) = A 0 1 x + A 1 2 θ
  /-- The levels along the small triangles of the second map. -/
  level₂ : ∀ A, M.IsLevelSystem z A → ∀ y, A 0 2 (g (Sum.inr y)) = A 0 3 y - A 2 3 θ'

variable {Δ : MultiAnalyticData M} {c : Fin e → Circle → M.Surface} {Q K : Set M.Surface}
  {circ : M.Surface → Fin M.d} {lo hi : M.Surface → ℝ}
  {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
  {q : M.Surface → ZMod 4 → M.Surface} {z : Finset M.Surface}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
  {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
  {g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2}

/-- Angles on the first family read every generator of the first family. -/
theorem exists_reading {j : Fin 4} (v : M.Generator 0 j) :
    ∃ s : Fin M.d → ℝ,
      SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s k))) = v.1 := by
  obtain ⟨v, ⟨p, hp, rfl⟩, -⟩ := v
  choose u hu using fun k => hp k
  choose s hs using fun k => Circle.exp_surjective (u k)
  exact ⟨s, congrArg _ (funext fun k => by simp only [hs, hu])⟩

/-- Two readings of one tuple lie in the same windows. -/
theorem sameWindows_of_readings {P : Set M.Surface} {x : SymmetricProductSpace M.Surface M.d}
    {s t : Fin M.d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (t k))) = x) :
    SameWindows P circ lo hi s t :=
  sameWindows_of_exp_eq (HS.exp_eq_of_mk_eq (M.isCurveFamily_curve 0) (hs.trans ht.symm))

/-- Two copies in the same windows are equal. -/
theorem TriangleModel.eq_of_sameWindows (H : TriangleModel Δ c Q K circ lo hi ch q z O θ θ' g)
    {x y : M.Generator 0 1 ⊕ M.Generator 0 3} {s t : Fin M.d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s k))) =
      Sum.elim Subtype.val Subtype.val x)
    (ht : SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (t k))) = (g y).1)
    (h : SameWindows (circleSet (M.curve 0) ∩ circleSet c) circ lo hi s t) : x = y := by
  obtain ⟨s', hs'⟩ := exists_reading (g x)
  refine g.injective (H.separates _ _ s' t hs' ht fun p hp => ?_)
  rw [← h p hp, H.windows x s s' hs hs' p hp]

/-- **The exact triangle of a model.**  With square-zero differentials and the theorem on
triangles for generic paths, any generic sets of paths of the pairs contain paths with families
over the triangles, having any further property `E` that holds generically, such that the maps
of the two tops lie in an exact triangle of the homologies of `(0, 1)`, `(0, 2)` and `(0, 3)`. -/
theorem exists_paths_exact_triangle (H : TriangleModel Δ c Q K circ lo hi ch q z O θ θ' g)
    (hsq : ∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath fun J =>
      (M.pair i j h.ne).hatDifferential J ∘ₗ (M.pair i j h.ne).hatDifferential J = 0)
    {E : (Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) →
      (Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) → Prop}
    (htri : Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun L _ => HS.TriangleFacts M z J L ∧ E J L)
    (hlevels : ∃ A, M.IsLevelSystem z A)
    (R : ∀ i j : Fin 4, i < j → (ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) → Prop)
    (hR : ∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (R i j h)) :
    ∃ (J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x)
      (L : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x),
      (∀ i j (h : i < j),
        (Δ.pairData i j h.ne).IsPath (J i j) ∧ R i j h (J i j) ∧ J i j ∈ O) ∧ E J L ∧
      ∃ (h₁ : HS.slot (quadTriangle M L 0 1 2) θ ∘ₗ
              (M.pair 0 1 (by decide)).hatDifferential (J 0 1) =
            (M.pair 0 2 (by decide)).hatDifferential (J 0 2) ∘ₗ
              HS.slot (quadTriangle M L 0 1 2) θ)
        (h₂ : HS.slot (quadTriangle M L 0 2 3) θ' ∘ₗ
              (M.pair 0 2 (by decide)).hatDifferential (J 0 2) =
            (M.pair 0 3 (by decide)).hatDifferential (J 0 3) ∘ₗ
              HS.slot (quadTriangle M L 0 2 3) θ')
        (f'' : differentialHomology ((M.pair 0 3 (by decide)).hatDifferential (J 0 3)) →ₗ[ZMod 2]
            differentialHomology ((M.pair 0 1 (by decide)).hatDifferential (J 0 1))),
        Function.Exact (homologyMap _ h₁) (homologyMap _ h₂) ∧
          Function.Exact (homologyMap _ h₂) f'' ∧ Function.Exact f'' (homologyMap _ h₁) := by
  classical
  obtain ⟨A, hA⟩ := hlevels
  obtain ⟨S, hS, hT⟩ := htri
  -- the paths
  let C : Fin 4 → ∀ i j : Fin 4, i < j → (ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) → Prop :=
    ![fun i j _ J => S i j J,
      fun i j h J => (M.pair i j h.ne).hatDifferential J ∘ₗ (M.pair i j h.ne).hatDifferential J = 0,
      R,
      fun i j h J => (∀ (hi : i = 1) (hj : j = 2),
          (M.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0) ∧
        ∀ (hi : i = 2) (hj : j = 3),
          (M.pair 2 3 (by decide)).hatDifferential J (Finsupp.single θ' 1) = 0]
  have hC : ∀ a i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (C a i j h) := by
    intro a i j h
    fin_cases a
    · exact hS i j h
    · exact hsq i j h
    · exact hR i j h
    · show (Δ.pairData i j h.ne).HoldsForGenericPath fun J => _ ∧ _
      by_cases e₁ : i = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e₁
        obtain ⟨G, hG, hd, hP⟩ := H.cycle₁₂
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ _ => hP J hJ, fun e => absurd e (by decide)⟩⟩
      by_cases e₂ : i = 2 ∧ j = 3
      · obtain ⟨rfl, rfl⟩ := e₂
        obtain ⟨G, hG, hd, hP⟩ := H.cycle₂₃
        exact ⟨G, hG, hd, fun J hJ => ⟨fun e => absurd e (by decide), fun _ _ => hP J hJ⟩⟩
      exact HS.holdsForGenericPath_of_forall _ fun J =>
        ⟨fun a b => absurd ⟨a, b⟩ e₁, fun a b => absurd ⟨a, b⟩ e₂⟩
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ H.nhds C hC
  have hJO : ∀ i j, i < j → J i j ∈ O := fun i j h => (hJ i j h).1
  have hJp : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j) := fun i j h => (hJ i j h).2.1
  obtain ⟨F, hF, hQ⟩ := hT J fun i j h => (hJ i j h).2.2 0
  -- the families
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  have hfam : ∀ i j l (hij : i < j) (hjl : j < l),
      HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l)
        fun L => F i j l L ∧ ∃ T, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
          (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T L :=
    fun i j l hij hjl T hT' => ⟨(hF i j l hij hjl T hT').1, (hF i j l hij hjl T hT').2.imp
      fun G hG => ⟨hG.1, hG.2.1, fun L hL => ⟨hG.2.2 L hL, T, L.2⟩⟩⟩
  obtain ⟨L₀, hL₀⟩ := HS.exists_families Δ hJp (ι := Unit)
    (fun _ i j l L => F i j l L ∧ ∃ T, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T L)
    fun _ => hfam
  obtain ⟨L₁, hL₁, hdiag₁⟩ := H.diag₁ _ (hJO 0 1 (by decide)) _ (hJO 1 2 (by decide)) _
    (hJO 0 2 (by decide)) (hJp 0 1 (by decide)) (hJp 1 2 (by decide)) (hJp 0 2 (by decide)) _
    (hfam 0 1 2 (by decide) (by decide))
  obtain ⟨L₂, hL₂, hdiag₂⟩ := H.diag₂ _ (hJO 0 2 (by decide)) _ (hJO 2 3 (by decide)) _
    (hJO 0 3 (by decide)) (hJp 0 2 (by decide)) (hJp 2 3 (by decide)) (hJp 0 3 (by decide)) _
    (hfam 0 2 3 (by decide) (by decide))
  obtain ⟨L₃, hL₃, hprod⟩ := H.product _ (hJO 1 2 (by decide)) _ (hJO 2 3 (by decide)) _
    (hJO 1 3 (by decide)) (hJp 1 2 (by decide)) (hJp 2 3 (by decide)) (hJp 1 3 (by decide)) _
    (hfam 1 2 3 (by decide) (by decide))
  set L : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x :=
    fun i j l => if i = 0 ∧ j = 1 ∧ l = 2 then L₁ else if i = 0 ∧ j = 2 ∧ l = 3 then L₂
      else if i = 1 ∧ j = 2 ∧ l = 3 then L₃ else L₀ i j l with hLdef
  have hL : ∀ i j l, i < j → j < l → F i j l (L i j l) ∧ ∃ T, IsTriangleFamily (range ∘ M.curve i)
      (range ∘ M.curve j) (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l)
        (J i l) T (L i j l) := by
    intro i j l hij hjl
    simp only [hLdef]
    split_ifs with e₁ e₂ e₃
    · obtain ⟨rfl, rfl, rfl⟩ := e₁; exact hL₁
    · obtain ⟨rfl, rfl, rfl⟩ := e₂; exact hL₂
    · obtain ⟨rfl, rfl, rfl⟩ := e₃; exact hL₃
    · exact hL₀ () i j l hij hjl
  obtain ⟨hfacts, hE⟩ := hQ L L (fun i j l a b => (hL i j l a b).1)
    (fun i j l a b => (hL i j l a b).1)
  obtain ⟨hchain, hassoc⟩ := hfacts A hA
  have hz : ∀ p ∈ z, ∀ i, p ∉ circleSet (M.curve i) := fun p hp i h =>
    H.notMem p hp (mem_iUnion.2 ⟨i, h⟩)
  obtain ⟨T₁, hT₁⟩ := (hL 0 1 2 (by decide) (by decide)).2
  obtain ⟨T₂, hT₂⟩ := (hL 0 2 3 (by decide) (by decide)).2
  refine ⟨J, L, fun i j h => ⟨hJp i j h, (hJ i j h).2.2 2, hJO i j h⟩, hE, _, _,
    exists_exact_triangle_of_quadruple (A := A) (K := L) g
      ((hJ 0 1 (by decide)).2.2 1) ((hJ 0 2 (by decide)).2.2 1) hchain hassoc
      (((hJ 1 2 (by decide)).2.2 3).1 rfl rfl) (((hJ 2 3 (by decide)).2.2 3).2 rfl rfl) ?_
      (H.level₁ A hA) (H.level₂ A hA) (fun x => ?_) (fun x x' hne hx => ?_) (fun y => ?_)
      (fun y y' hne hy => ?_) fun y x hx => ?_⟩
  · simpa [hLdef, quadTriangle] using hprod
  · simpa [hLdef, quadTriangle] using hdiag₁ x
  · refine (level_lt_or_windows_of_triangle Δ H.isFarData H.subset H.meets hz (by decide)
      (by decide) (H.miss 1 (by decide)) (H.miss 2 (by decide)) hA hT₁ hx).resolve_right ?_
    rintro ⟨s, s', hs, hs', hw⟩
    exact hne (Sum.inl_injective
      (H.eq_of_sameWindows (x := Sum.inl x) (y := Sum.inl x') hs hs' hw)).symm
  · simpa [hLdef, quadTriangle] using hdiag₂ y
  · refine (level_lt_or_windows_of_triangle Δ H.isFarData H.subset H.meets hz (by decide)
      (by decide) (H.miss 2 (by decide)) (H.miss 3 (by decide)) hA hT₂ hy).resolve_right ?_
    rintro ⟨s, s', hs, hs', hw⟩
    exact hne (Sum.inr_injective
      (H.eq_of_sameWindows (x := Sum.inr y') (y := Sum.inr y) hs' hs fun p hp => (hw p hp).symm))
  · refine (level_lt_or_windows_of_disc Δ H.isFarData H.subset H.meets hz (by decide)
      (H.miss 2 (by decide)) hA (hJp 0 2 (by decide)) hx).resolve_right ?_
    rintro ⟨s, s', hs, hs', hw⟩
    obtain ⟨s₁, hs₁⟩ := exists_reading x
    refine Sum.inl_ne_inr (H.eq_of_sameWindows (x := Sum.inl x) (y := Sum.inr y) hs₁ hs
      fun p hp => ?_)
    rw [H.windows (Sum.inl x) s₁ s' hs₁ hs' p hp, hw p hp]

end FloerAnalysis.Surgery
