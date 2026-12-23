import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Completion
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Segal
import Canon.Lemmas.HigherCat.AlgDeltaUnique
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance

/-!
# Morita `Γ`-objects of rows are symmetric monoidal complete

The spaces of a `Γ`-object of composite algebras in symmetric monoidal rows are cores of
quasicategories of chains in the algebras of the rows, so they are Kan complexes; and those at
`⟨j⟩` are the products of those at `⟨1⟩` up to weak equivalence.  Hence a Morita `Γ`-object of
symmetric monoidal rows is a symmetric monoidal complete fold Segal space.

## Main results

* `HigherCat.Bridge.kanComplex_of_isAlgRows`
* `HigherCat.Bridge.isWeakEquivalence_segal_of_isAlgRows`
* `HigherCat.Bridge.isSymmetricMonoidalComplete_of_isMoritaRows`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- The chains of algebras of a row among all maps into the ambient simplicial set. -/
noncomputable abbrev levelIncl (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (u : Fin (n + 1) → SimplexCategory) (l : Fin m → SimplexCategory) :
    (core ((ihom (SSet.stdSimplex.{u}.obj (u (Fin.last n)))).obj
        (rowAlg π n k ((initFunctor n).obj u) l : SSet.{u})) : SSet.{u}) ⟶
      ((algAmbient n).obj (rowBase 𝒱 n k l)).obj (op u) :=
  ((core _).ι ≫ (ihom _).map (rowAlg π n k ((initFunctor n).obj u) l).ι) ≫
    ((algAmbient n).map (deltaPower (π.app (op l)) n k).ι).app (op u)

variable (π) in
/-- The chains of algebras of a row inject among all maps. -/
theorem mono_levelIncl (k : SegalGamma) (u : Fin (n + 1) → SimplexCategory)
    (l : Fin m → SimplexCategory) : Mono (levelIncl π n k u l) := by
  have hψ : Mono (((algAmbient n).map (deltaPower (π.app (op l)) n k).ι).app (op u)) :=
    inferInstanceAs (Mono ((ihom (SSet.stdSimplex.{u}.obj (u (Fin.last n)))).map
      ((ihom (NDelta.over.{u} ((initFunctor n).obj u))).map (deltaPower (π.app (op l)) n k).ι)))
  have hρ : Mono ((core ((ihom (SSet.stdSimplex.{u}.obj (u (Fin.last n)))).obj
      (rowAlg π n k ((initFunctor n).obj u) l : SSet.{u}))).ι ≫
        (ihom _).map (rowAlg π n k ((initFunctor n).obj u) l).ι) := mono_comp _ _
  exact @mono_comp _ _ _ _ _ _ hρ _ hψ

/-- Commutative squares give commutative squares of maps out of a fixed simplicial set. -/
theorem ihom_map_comp_of_comm {O A A' B B' C C' : SSet.{u}}
    (φ : A ⟶ A') {ι : A ⟶ (ihom O).obj B} {ι' : A' ⟶ (ihom O).obj B'} {ψ : B ⟶ B'}
    (j : B ⟶ C) (j' : B' ⟶ C') (χ : C ⟶ C') (w : φ ≫ ι' = ι ≫ (ihom O).map ψ)
    (w' : ψ ≫ j' = j ≫ χ) :
    φ ≫ ι' ≫ (ihom O).map j' = (ι ≫ (ihom O).map j) ≫ (ihom O).map χ := by
  rw [← Category.assoc, w, Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, w',
    CategoryTheory.Functor.map_comp]

/-- A commutative square gives one on the cores of maps out of a fixed simplicial set. -/
theorem coreMap_ihom_comp_of_comm (K : SSet.{u}) {A A' R R' : SSet.{u}} {φ : A ⟶ A'}
    {ι : A ⟶ R} {ι' : A' ⟶ R'} {χ : R ⟶ R'} (w : φ ≫ ι' = ι ≫ χ) :
    InfinityCat.coreMap ((ihom K).map φ) ≫ (core _).ι ≫ (ihom K).map ι' =
      ((core _).ι ≫ (ihom K).map ι) ≫ (ihom K).map χ := by
  rw [InfinityCat.coreMap_ι_assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, w,
    CategoryTheory.Functor.map_comp]

/-- Factorizations through monomorphisms commute with compatible maps. -/
theorem comm_of_mono_comm {C : Type*} [Category C] {A A' B B' R R' : C} {a : A ⟶ A'} {θ : A ⟶ B}
    {θ' : A' ⟶ B'} {c : B ⟶ B'} {ρ : B ⟶ R} {ρ' : B' ⟶ R'} {ι : A ⟶ R} {ι' : A' ⟶ R'}
    {χ : R ⟶ R'} (hρ : Mono ρ') (hθ : θ ≫ ρ = ι) (hθ' : θ' ≫ ρ' = ι') (w : a ≫ ι' = ι ≫ χ)
    (w' : c ≫ ρ' = ρ ≫ χ) : a ≫ θ' = θ ≫ c := by
  rw [← cancel_mono ρ', Category.assoc, Category.assoc, hθ', w, w', ← hθ, Category.assoc]

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}

/-- A `Γ`-object of composite algebras in the rows is levelwise the core of the maps out of a
simplex into the algebras of a row, naturally in `Γ`. -/
theorem exists_levelIso (hY : IsAlgRows π n Y) (K : Fin (n + 1 + m) → SimplexCategory) :
    ∃ θ : ∀ k, (Y.obj k).obj (op K) ≅
        (core ((ihom (SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))).obj
          (rowAlg π n k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
            ((dropFunctor (n + 1) m).obj K) : SSet.{u})) : SSet.{u}),
      ∀ {k k' : SegalGamma} (f : k ⟶ k'), (Y.map f).app (op K) ≫ (θ k').hom =
        (θ k).hom ≫ InfinityCat.coreMap ((ihom _).map (rowAlgMap hY _ _ f)) := by
  have ⟨ι, hι⟩ := hY
  choose θ hθ using fun k => @InfinityCat.exists_iso_comp_eq_of_range_eq _ _ _
    ((ι.app k).app (op K))
    (levelIncl π n k ((takeFunctor (n + 1) m).obj K) ((dropFunctor (n + 1) m).obj K)) (hι k K).1
    (mono_levelIncl π k _ _) ((hι k K).2.trans (Subcomplex.range_comp _ _).symm)
  refine ⟨θ, fun {k k'} f => ?_⟩
  exact comm_of_mono_comm (mono_levelIncl π k' _ _) (hθ k) (hθ k')
    (congrArg (fun t => t.app (op K)) (ι.naturality f))
    (coreMap_ihom_comp_of_comm _
      (ihom_map_comp_of_comm (rowAlgMap hY ((dropFunctor (n + 1) m).obj K) _ f) _ _ _
        (Subcomplex.lift_ι _ _) (deltaPowerMap_ι (π.app (op ((dropFunctor (n + 1) m).obj K))) n f)))

/-- The levels of a `Γ`-object of composite algebras in symmetric monoidal rows are Kan
complexes. -/
theorem kanComplex_of_isAlgRows (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hY : IsAlgRows π n Y) (k : SegalGamma) (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((Y.obj k).obj K) := by
  obtain ⟨K, rfl⟩ : ∃ K', op K' = K := ⟨K.unop, rfl⟩
  obtain ⟨θ, -⟩ := exists_levelIso hY K
  have := quasicategory_rowAlg hπ k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
    ((dropFunctor (n + 1) m).obj K)
  have := InfinityCat.kanComplex_core ((ihom (SSet.stdSimplex.{u}.obj
    ((takeFunctor (n + 1) m).obj K (Fin.last n)))).obj
      (rowAlg π n k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
        ((dropFunctor (n + 1) m).obj K) : SSet.{u}))
  exact Canon.kanComplex_of_iso (θ k).symm

/-- The Segal maps in `Γ` of the composite algebras in symmetric monoidal rows, the one at
`(0, …, 0)` with good relative tensor products, are weak equivalences. -/
theorem isWeakEquivalence_segal_of_isAlgRows (hn : 1 ≤ n)
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r)
    (hY : IsAlgRows π n Y) (j : ℕ) (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun β : Fin j =>
      (Y.map (SegalGamma.segalMorphism j β)).app K) := by
  obtain ⟨K, rfl⟩ : ∃ K', op K' = K := ⟨K.unop, rfl⟩
  obtain ⟨θ, hθ⟩ := exists_levelIso hY K
  generalize (dropFunctor (n + 1) m).obj K = l at θ hθ
  generalize (initFunctor n).obj ((takeFunctor (n + 1) m).obj K) = I at θ hθ
  generalize SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)) = Δj at θ hθ
  have := fun k => quasicategory_rowAlg hπ k I l
  have hW := isWeakEquivalence_piLift_coreMap_ihom _
    (isCategoricalEquivalence_lift_rowAlgMap hπ hY hn hgood I l j) Δj
  have e : (Pi.lift fun β : Fin j => (Y.map (SegalGamma.segalMorphism j β)).app (op K)) =
      (θ (j : ℕ)).hom ≫ (Pi.lift fun β : Fin j => InfinityCat.coreMap
        ((ihom Δj).map (rowAlgMap hY l I (SegalGamma.segalMorphism j β)))) ≫
          Limits.Pi.map fun _ : Fin j => (θ (1 : ℕ)).inv := Pi.hom_ext _ _ fun β => by
    rw [Pi.lift_π, Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc,
      ← Category.assoc, Iso.eq_comp_inv]
    exact hθ _
  rw [e]
  exact (isWeakEquivalence_iff _).1 ((Canon.IsWeakEquivalence.of_isIso _).comp
    (((isWeakEquivalence_iff _).2 hW).comp (Canon.IsWeakEquivalence.of_isIso _)))

/-- A Morita `Γ`-object of symmetric monoidal rows is a symmetric monoidal complete fold Segal
space. -/
theorem isSymmetricMonoidalComplete_of_isMoritaRows (hn : 1 ≤ n)
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (hB : IsMoritaRows π n B) :
    IsSymmetricMonoidalComplete B := by
  obtain ⟨hgood, Y, i, hY, hi⟩ := hB
  have hcast : ∀ {N M : ℕ} (_ : N + 1 = M) {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u} M}
      (i : Y ⋙ underlyingSegal M ⟶ B), (∀ k, IsCompletion (i.app k)) →
      (∀ k K, SSet.KanComplex ((Y.obj k).obj K)) →
      (∀ (j : ℕ) K, IsWeakEquivalence
        (Pi.lift fun β : Fin j => (Y.map (SegalGamma.segalMorphism j β)).app K)) →
        IsSymmetricMonoidalComplete B := by
    intro N M e Y B i hi kY hW
    subst e
    exact isSymmetricMonoidalComplete_of_isCompletion_underlyingSegal i hi kY hW
  exact hcast (N := n + m) (by omega) i hi (kanComplex_of_isAlgRows hπ hY)
    (isWeakEquivalence_segal_of_isAlgRows hn hπ hgood hY)

end HigherCat.Bridge
