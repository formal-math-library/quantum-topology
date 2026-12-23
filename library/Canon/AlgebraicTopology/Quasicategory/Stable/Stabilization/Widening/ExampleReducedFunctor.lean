import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization

universe u

namespace SSet

namespace ReducedFunctorWidening

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory

variable {X : SSet.{u}}

/-- Two maps into a product of terminal simplicial sets agree. -/
theorem hom_ext_tensor_of_isTerminal {A B W : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B)
    (a b : W ⟶ A ⊗ B) : a = b :=
  CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A pullback of terminal simplicial sets over a product of terminal ones is terminal. -/
noncomputable def isTerminalPullback {P Q A B : SSet.{u}} (f : P ⟶ A ⊗ B) (g : Q ⟶ A ⊗ B)
    (hP : IsTerminal P) (hQ : IsTerminal Q) (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom
    (fun W => pullback.lift (hP.from W) (hQ.from W) (hom_ext_tensor_of_isTerminal hA hB _ _))
    (fun _ _ => pullback.hom_ext (hP.hom_ext _ _) (hQ.hom_ext _ _))

/-- Exponentials of a terminal simplicial set are terminal. -/
noncomputable def isTerminalIhom (hX : IsTerminal X) (K : SSet.{u}) :
    IsTerminal ((ihom K).obj X) :=
  hX.isTerminalObj (ihom K) X

/-- The path spaces of a terminal simplicial set are terminal. -/
noncomputable def isTerminalHomSpace (hX : IsTerminal X) (a b : X _⦋0⦌) :
    IsTerminal (homSpace X a b) :=
  isTerminalPullback _ _ (isTerminalIhom hX _) stdSimplex.isTerminalObj₀ hX hX

/-- A map to the point from a terminal simplicial set is a trivial fibration. -/
theorem trivialFibrations_toUnit_of_isTerminal (hX : IsTerminal X) :
    trivialFibrations (toUnit X) :=
  have := isIso_of_isTerminal hX isTerminalTensorUnit (toUnit X)
  MorphismProperty.rlp_of_isIso _ _

/-- Every vertex of a terminal simplicial set is final. -/
theorem isHomTerminal_of_isTerminal (hX : IsTerminal X) (v : X _⦋0⦌) : IsHomTerminal X v :=
  fun w => trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hX w v)

/-- A contractible simplicial set has a vertex. -/
theorem nonempty_of_trivialFibrations {H : SSet.{u}} (h : trivialFibrations (toUnit H)) :
    Nonempty (H _⦋0⦌) := by
  have sq : CommSq (Subcomplex.isInitialBot.to H)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit _) (toUnit _) := ⟨Subsingleton.elim _ _⟩
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  exact ⟨yonedaEquiv sq.lift⟩

/-- A vertex of `homSpace X a b` gives an edge `a → b` of `X`: evaluate along `Δ¹`. -/
theorem exists_edge_of_homSpace {a b : X _⦋0⦌} (h : (homSpace X a b) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b := by
  unfold homSpace at h
  let x := yonedaEquiv.symm h
  have hm : const (yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hE (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const v ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) =
        x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
      exact hm
  have hw := x ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app X), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
      yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
      yonedaEquiv_const]

/-- `Δ[1]` has no edge from `1` to `0`. -/
theorem not_edge_one_zero (e : (Δ[1] : SSet.{u}) _⦋1⦌)
    (h1 : (Δ[1] : SSet.{u}).δ 1 e = stdSimplex.obj₀Equiv.symm 1)
    (h0 : (Δ[1] : SSet.{u}).δ 0 e = stdSimplex.obj₀Equiv.symm 0) : False := by
  have a : e 0 = 1 := by
    exact congrArg stdSimplex.obj₀Equiv h1
  have b : e 1 = 0 := by
    exact congrArg stdSimplex.obj₀Equiv h0
  have h := stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)
  simp only [a, b] at h
  exact absurd h (by decide)

/-- The vertex `0` of `Δ[1]` is not final: there is no edge `1 → 0`. -/
theorem not_isHomTerminal_zero :
    ¬ IsHomTerminal (Δ[1] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0) := fun h => by
  obtain ⟨x⟩ := nonempty_of_trivialFibrations (h (stdSimplex.obj₀Equiv.symm 1))
  obtain ⟨e, h1, h0⟩ := exists_edge_of_homSpace x
  exact not_edge_one_zero e h1 h0

/-- The vertex `i` of `Δ[1]`, as a map `Δ[0] ⟶ Δ[1]`. -/
noncomputable abbrev vertexMap (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i)

/-- The map `0 : Δ[0] ⟶ Δ[1]` sends every vertex to a vertex that is not final. -/
theorem not_isHomTerminal_vertexMap_zero (y : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ¬ IsHomTerminal (Δ[1] : SSet.{u}) ((vertexMap.{u} 0).app _ y) := by
  have h₁ := (stdSimplex.obj₀Equiv y).isLt
  have h₂ := (stdSimplex.obj₀Equiv (yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).isLt
  obtain rfl : y = yonedaEquiv (𝟙 _) := stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
  simp only [vertexMap, yonedaEquiv_symm_app_id]
  exact not_isHomTerminal_zero

/-- A vertex of the full subcomplex on `S` is a vertex satisfying `S`. -/
theorem mem_fullSubcomplex_zero (S : X _⦋0⦌ → Prop) (v : X _⦋0⦌) :
    v ∈ (X.fullSubcomplex S).obj (Opposite.op ⦋0⦌) ↔ S v := by
  show (∀ f : ⦋0⦌ ⟶ ⦋0⦌, S (X.map f.op v)) ↔ S v
  refine ⟨fun h => by simpa using h (𝟙 _), fun h f => ?_⟩
  rw [Subsingleton.elim f (𝟙 _)]
  simpa using h

/-- Every map from a product of simplicial sets to the point `Δ[0]` is reduced. -/
theorem isReducedInEachVariable_to_point {ι : Type u} (C : ι → SSet.{u})
    (F : ∏ᶜ C ⟶ (Δ[0] : SSet.{u})) : IsReducedInEachVariable C F :=
  fun _ _ => isHomTerminal_of_isTerminal stdSimplex.isTerminalObj₀ _

/-- Every vertex of `Fun(∏ᵢ Cᵢ, Δ[0])` lies in `Fun_*(∏ᵢ Cᵢ, Δ[0])`. -/
theorem mem_funReduced_point {ι : Type u} (C : ι → SSet.{u})
    (v : ((ihom (∏ᶜ C)).obj (Δ[0] : SSet.{u})) _⦋0⦌) :
    v ∈ (funReduced C (Δ[0] : SSet.{u})).obj (Opposite.op ⦋0⦌) := by
  rw [funReduced, mem_fullSubcomplex_zero]
  exact isReducedInEachVariable_to_point C _

/-- For a nonempty family of points, the map `∏ᵢ Δ[0] ⟶ Δ[1]` constant at `0` is not reduced:
every variable is final and `0` is not final in `Δ[1]`. -/
theorem not_isReducedInEachVariable_const_zero {ι : Type u} (i : ι) :
    ¬ IsReducedInEachVariable (fun _ : ι => (Δ[0] : SSet.{u}))
      (Pi.π (fun _ : ι => (Δ[0] : SSet.{u})) i ≫ vertexMap.{u} 0) :=
  fun h => not_isHomTerminal_vertexMap_zero _
    (h (yonedaEquiv (Pi.lift fun _ => 𝟙 _))
      ⟨i, isHomTerminal_of_isTerminal stdSimplex.isTerminalObj₀ _⟩)

/-- The index type `ULift ℕ` of countably many variables is not finite. -/
theorem not_finite_ulift_nat : ¬ Finite (ULift.{u} ℕ) :=
  not_finite_iff_infinite.mpr inferInstance

/-- The witness of the width: the index type `ULift ℕ` of the family of points `Cₙ = Δ[0]` is
not finite (Lurie's standing assumption, finitely many variables `C₁, …, Cₘ`, fails), and yet
the predicate is evaluated on it: the map constant at `0` into `Δ[1]` is not reduced.
See more: Lurie, Higher Algebra, Definition 6.1.3.7.
Catalogue: qt-def-reduced-functor. -/
theorem widening_reducedFunctor :
    ¬ Finite (ULift.{u} ℕ) ∧
      ¬ IsReducedInEachVariable (fun _ : ULift.{u} ℕ => (Δ[0] : SSet.{u}))
        (Pi.π (fun _ : ULift.{u} ℕ => (Δ[0] : SSet.{u})) (ULift.up 0) ≫ vertexMap.{u} 0) :=
  ⟨not_finite_ulift_nat, not_isReducedInEachVariable_const_zero (ι := ULift.{u} ℕ) (ULift.up 0)⟩

/-- The witness of the width, on the side of the instances: over the same infinite family of
points, every map to `Δ[0]` is reduced and every vertex of `Fun(∏ₙ Cₙ, Δ[0])` lies in
`funReduced`. -/
theorem widening_funReduced :
    ¬ Finite (ULift.{u} ℕ) ∧
      ∀ v : ((ihom (∏ᶜ fun _ : ULift.{u} ℕ => (Δ[0] : SSet.{u}))).obj (Δ[0] : SSet.{u})) _⦋0⦌,
        v ∈ (funReduced (fun _ : ULift.{u} ℕ => (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u})).obj
          (Opposite.op ⦋0⦌) :=
  ⟨not_finite_ulift_nat, mem_funReduced_point (fun _ : ULift.{u} ℕ => (Δ[0] : SSet.{u}))⟩

/-- The printed case: `m + 1` variables, an index type that is finite, where the same map is
not reduced. -/
theorem printed_reducedFunctor (m : ℕ) :
    Finite (ULift.{u} (Fin (m + 1))) ∧
      ¬ IsReducedInEachVariable (fun _ : ULift.{u} (Fin (m + 1)) => (Δ[0] : SSet.{u}))
        (Pi.π (fun _ : ULift.{u} (Fin (m + 1)) => (Δ[0] : SSet.{u})) (ULift.up 0) ≫
          vertexMap.{u} 0) :=
  ⟨Finite.of_equiv _ Equiv.ulift.symm,
    not_isReducedInEachVariable_const_zero (ι := ULift.{u} (Fin (m + 1))) (ULift.up 0)⟩

end ReducedFunctorWidening

end SSet
