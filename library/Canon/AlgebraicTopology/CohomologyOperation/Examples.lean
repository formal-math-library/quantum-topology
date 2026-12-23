import Canon.AlgebraicTopology.CohomologyOperation.Basic
import Canon.AlgebraicTopology.SingularHomology.Cohomology


open CategoryTheory Opposite Simplicial

namespace AlgebraicTopology

variable {A C : Type} [AddCommGroup A] [AddCommGroup C]

variable (A) in
noncomputable def singularCohomologyFunctor (n : ℕ) : TopCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj X := AddCommGrpCat.of (relativeSingularCohomology ℤ A X.unop {∅} n)
  map f := AddCommGrpCat.ofHom
    (relativeSingularCohomologyMap ℤ A f.unop (Set.mapsTo_empty _ ∅) n).toAddMonoidHom
  map_id X := by
    have key : relativeSingularCohomologyMap ℤ A (𝟙 X.unop) (Set.mapsTo_empty _ ∅) n =
        LinearMap.id := by
      ext ⟨c, hc⟩
      rfl
    ext x
    exact LinearMap.congr_fun key x
  map_comp f g := by
    have key : relativeSingularCohomologyMap ℤ A (g.unop ≫ f.unop) (Set.mapsTo_empty _ ∅) n =
        relativeSingularCohomologyMap ℤ A g.unop (Set.mapsTo_empty _ ∅) n ∘ₗ
          relativeSingularCohomologyMap ℤ A f.unop (Set.mapsTo_empty _ ∅) n := by
      ext ⟨c, hc⟩
      rfl
    ext x
    exact LinearMap.congr_fun key x

variable (A) in
noncomputable def singularCohomologyGraded (k : ℤ) : TopCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  Int.casesOn (motive := fun _ => TopCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{0}) k
    (fun n => singularCohomologyFunctor A n) fun _ => (Functor.const _).obj (AddCommGrpCat.of PUnit)

noncomputable def relativeSingularCohomologyCoeffMap (h : A →+ C) (X : TopCat.{0})
    (𝒜 : Set (Set X)) (n : ℕ) :
    relativeSingularCohomology ℤ A X 𝒜 n →ₗ[ℤ] relativeSingularCohomology ℤ C X 𝒜 n := by
  let φ := fun k => h.toIntLinearMap.compLeft ((TopCat.toSSet.obj X) _⦋k⦌)
  have hδ : ∀ k c, singularCochainCoboundary ℤ C X k (φ k c) =
      φ (k + 1) (singularCochainCoboundary ℤ A X k c) := fun k c => by
    simp only [φ, singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum]
    rfl
  have hP : ∀ k c, c ∈ relativeSingularCochains ℤ A X 𝒜 k →
      φ k c ∈ relativeSingularCochains ℤ C X 𝒜 k := fun k c hc => by
    simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.proj_apply] at hc ⊢
    intro σ hσ
    show h (c σ) = 0
    rw [hc σ hσ, map_zero]
  refine Submodule.mapQ _ _ ((φ n).restrict (p := relativeSingularCocycles ℤ A X 𝒜 n)
    (q := relativeSingularCocycles ℤ C X 𝒜 n) fun c hc => ⟨hP n c hc.1, ?_⟩) ?_
  · exact LinearMap.mem_ker.2 (by rw [hδ, LinearMap.mem_ker.1 hc.2, map_zero])
  · rintro ⟨x, hx⟩ hB
    cases n with
    | zero =>
      have hx0 : x = 0 := (Submodule.mem_bot ℤ).1 (show x ∈ (⊥ : Submodule ℤ _) from hB)
      show φ 0 x ∈ (⊥ : Submodule ℤ _)
      rw [hx0, map_zero]
      exact Submodule.zero_mem _
    | succ m =>
      obtain ⟨c, hc, rfl⟩ := hB
      exact ⟨φ m c, hP m c hc, hδ m c⟩

noncomputable def CohomologyOperation.changeOfCoefficients (h : A →+ C) (n : ℕ) :
    CohomologyOperation (singularCohomologyGraded A) (singularCohomologyGraded C) n 0 where
  app X := TypeCat.ofHom (relativeSingularCohomologyCoeffMap h X.unop {∅} n)
  naturality X Y f := by
    have key : relativeSingularCohomologyCoeffMap h Y.unop {∅} n ∘ₗ
        relativeSingularCohomologyMap ℤ A f.unop (Set.mapsTo_empty _ ∅) n =
        relativeSingularCohomologyMap ℤ C f.unop (Set.mapsTo_empty _ ∅) n ∘ₗ
          relativeSingularCohomologyCoeffMap h X.unop {∅} n := by
      ext ⟨c, hc⟩
      rfl
    ext x
    exact LinearMap.congr_fun key x

structure CupSquareOperation (S : Type) [Ring S] (n : ℕ) where
  toOperation : CohomologyOperation (singularCohomologyGraded S) (singularCohomologyGraded S) n n
  app_mk (X : TopCat.{0}) (z : relativeSingularCocycles ℤ S X {∅} n) :
    ∃ y : relativeSingularCocycles ℤ S X {∅} (n + n),
      (y : (TopCat.toSSet.obj X) _⦋n + n⦌ → S) = singularCupProduct X z.1 z.1 ∧
      toOperation.app (op X) (Submodule.Quotient.mk z) =
        (Submodule.Quotient.mk y : relativeSingularCohomology ℤ S X {∅} (n + n))

end AlgebraicTopology
