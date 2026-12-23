import Canon.Bridge.Proofs.HigherCat.Completion.Universal
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Lemmas.HigherCat.NUplePi
import Canon.Lemmas.HigherCat.UnderlyingSegalProduct
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Completed underlying Segal spaces of diagrams with product conditions

A diagram of n-uple Segal spaces has, naturally in the index, completions of the underlying
n-fold Segal spaces of its values. A finite product condition on the diagram, one family of maps
inducing levelwise weak homotopy equivalences onto a power, passes to the completions: the
underlying Segal space preserves finite products, and so does completion up to levelwise weak
homotopy equivalence.

## Main results

* `HigherCat.Bridge.preservesFiniteProducts_underlyingSegal`
* `HigherCat.Bridge.exists_completion_underlyingSegal`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} {X Y : MultiSimplicialSpace.{u} n}

/-- Powers of a stably local map by a finite type are stably local. -/
theorem IsStablyLocal.piMap_of_finite {g : X ⟶ Y} (hg : IsStablyLocal g) (ι : Type) [Finite ι] :
    IsStablyLocal (Limits.Pi.map fun _ : ι ↦ g) := by
  let e := Finite.equivFin ι
  let φ : ∀ P : MultiSimplicialSpace.{u} n,
      (∏ᶜ fun _ : ι ↦ P) ≅ ∏ᶜ fun _ : Fin (Nat.card ι) ↦ P := fun P ↦
    { hom := Pi.lift fun a ↦ Pi.π (fun _ : ι ↦ P) (e.symm a)
      inv := Pi.lift fun b ↦ Pi.π (fun _ : Fin (Nat.card ι) ↦ P) (e b)
      hom_inv_id := Pi.hom_ext _ _ fun b ↦ by simp
      inv_hom_id := Pi.hom_ext _ _ fun a ↦ by simp }
  have h : (Limits.Pi.map fun _ : ι ↦ g) =
      (φ X).hom ≫ (Limits.Pi.map fun _ : Fin (Nat.card ι) ↦ g) ≫ (φ Y).inv :=
    Pi.hom_ext _ _ fun b ↦ by simp [φ]
  rw [h]
  exact (isStablyLocal_of_iso (φ X)).comp ((hg.piMap _).comp (isStablyLocal_of_iso (φ Y).symm))

end Canon.MultiSimplicialSpace

namespace HigherCat.Bridge

open NUpleSimplicialSpace

/-- The underlying n-fold Segal space preserves finite products. -/
theorem preservesFiniteProducts_underlyingSegal (n : ℕ) :
    PreservesFiniteProducts (underlyingSegal.{u} n) := by
  have :=
    CartesianMonoidalCategory.preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison
    (underlyingSegal.{u} n)
  have hT : ∀ k, Nonempty (IsTerminal
      (((underlyingSegal.{u} n).obj (⊤_ NUpleSimplicialSpace.{u} n)).obj k)) :=
    nonempty_isTerminal_underlyingSegal_obj_obj n _ fun k =>
      ⟨terminalIsTerminal.isTerminalObj ((evaluation _ _).obj k) _⟩
  let T : IsTerminal ((underlyingSegal.{u} n).obj (⊤_ NUpleSimplicialSpace.{u} n)) :=
    IsTerminal.ofUniqueHom
      (fun W => { app := fun k => (hT k).some.from _
                  naturality := fun _ l _ => (hT l).some.hom_ext _ _ })
      fun W m => NatTrans.ext (funext fun k => (hT k).some.hom_ext _ _)
  have : PreservesLimit (Functor.empty.{0} (NUpleSimplicialSpace.{u} n)) (underlyingSegal n) :=
    preservesTerminal_of_iso _ (T.uniqueUpToIso terminalIsTerminal)
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (underlyingSegal.{u} n)
  exact .of_preserves_binary_and_terminal _

/-- A product condition at every level of a diagram, in the two equivalent forms. -/
theorem forall_isWeakEquivalence_pi_lift_iff {n : ℕ} {J : Type*} [Category J] {ι : Type}
    (Z : J ⥤ NUpleSimplicialSpace.{u} n) {j₀ j₁ : J} (g : ι → (j₀ ⟶ j₁)) :
    (∀ k, IsWeakEquivalence (Pi.lift fun c : ι => (Z.map (g c)).app k)) ↔
      ∀ k, IsWeakEquivalence ((Pi.lift fun c : ι => Z.map (g c)).app k) :=
  forall_congr' fun k => (isWeakEquivalence_pi_lift_app_iff _ _ k).symm

/-- A diagram of (n + 1)-fold Segal spaces has natural completions of its values, and these
satisfy every finite product condition that the diagram does. -/
theorem exists_completion_of_isNFoldSegal {n : ℕ} {J : Type*} [Category J]
    (Z : J ⥤ NUpleSimplicialSpace.{u} (n + 1)) (hZ : ∀ j, IsNFoldSegal (Z.obj j)) :
    ∃ (B : J ⥤ NUpleSimplicialSpace.{u} (n + 1)) (i : Z ⟶ B),
      (∀ j, IsCompletion (i.app j)) ∧
        ∀ (j₀ j₁ : J) (ι : Type) [Finite ι] (g : ι → (j₀ ⟶ j₁)),
          (∀ k, IsWeakEquivalence (Pi.lift fun c : ι => (Z.map (g c)).app k)) →
            ∀ k, IsWeakEquivalence (Pi.lift fun c : ι => (B.map (g c)).app k) := by
  obtain ⟨L, η, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{u} (n + 1)
  have hc : ∀ j, Canon.MultiSimplicialSpace.IsCompletion (η.app (Z.obj j)) := fun j =>
    Canon.MultiSimplicialSpace.isCompletion_of_completionCells
      (canon_isNFoldSegalSpace (hZ j) fun k => (hZ j).1.kanComplex_obj 0 k.unop) (hL _).1 (hL _).2
  refine ⟨Z ⋙ L, Functor.whiskerLeft Z η,
    fun j => ⟨hZ j, isCompleteNFoldSegal_of_canon (hc j).isComplete,
      isDwyerKanEquivalence_of_universal (hc j)⟩, fun j₀ j₁ ι _ g hg => ?_⟩
  rw [forall_isWeakEquivalence_pi_lift_iff] at hg ⊢
  have hs : Canon.IsLevelwiseWeakEquivalence (Pi.lift fun c : ι => Z.map (g c)) := fun k =>
    (isWeakEquivalence_iff _).2 (hg k)
  let s : L.obj (Z.obj j₀) ⟶ ∏ᶜ fun _ : ι => L.obj (Z.obj j₁) :=
    Pi.lift fun c : ι => L.map (Z.map (g c))
  have sq : η.app (Z.obj j₀) ≫ s = (Pi.lift fun c : ι => Z.map (g c)) ≫
      Limits.Pi.map fun _ : ι => η.app (Z.obj j₁) := Pi.hom_ext _ _ fun c => by
    simp only [s, Category.assoc, Pi.lift_π, Limits.Pi.map_π, Pi.lift_π_assoc]
    exact (η.naturality _).symm
  have hlocal : ∀ W : NUpleSimplicialSpace.{u} (n + 1),
      Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace W → Canon.IsInjectivelyFibrant W →
        Canon.IsWeakEquivalence (Canon.mapSpace.precomp s W) := fun W hW hW' => by
    refine (Canon.IsWeakEquivalence.comp_iff_left ((hc j₀).universal _ hW hW')).1 ?_
    rw [← Canon.mapSpace.precomp_comp, sq, Canon.mapSpace.precomp_comp]
    exact (((hc j₁).isStablyLocal.piMap_of_finite ι).isWeakEquivalence_precomp hW hW').comp
      (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hs hW')
  exact fun k => (isWeakEquivalence_iff _).1
    (Canon.MultiSimplicialSpace.isLevelwiseWeakEquivalence_pi_of_local (hc j₀).isComplete
      (fun _ => (hc j₁).isComplete) s hlocal k)

/-- A finite product condition on a diagram of Kan complexes passes to the underlying fold Segal
spaces. -/
theorem isWeakEquivalence_pi_lift_underlyingSegal {n : ℕ} {J : Type*} [Category J]
    (Y : J ⥤ NUpleSimplicialSpace.{u} (n + 1)) (kY : ∀ j k, SSet.KanComplex ((Y.obj j).obj k))
    {j₀ j₁ : J} {ι : Type} [Finite ι] (g : ι → (j₀ ⟶ j₁))
    (hg : ∀ k, IsWeakEquivalence (Pi.lift fun c : ι => (Y.map (g c)).app k))
    (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      (Pi.lift fun c : ι => ((Y ⋙ underlyingSegal (n + 1)).map (g c)).app k) := by
  let U := underlyingSegal.{u} (n + 1)
  revert k
  rw [forall_isWeakEquivalence_pi_lift_iff]
  rw [forall_isWeakEquivalence_pi_lift_iff] at hg
  let P : NUpleSimplicialSpace.{u} (n + 1) := ∏ᶜ fun _ : ι => Y.obj j₁
  have kP : ∀ k, SSet.KanComplex (P.obj k) := kanComplex_pi_obj _ fun _ => kY j₁
  have := preservesFiniteProducts_underlyingSegal.{u} (n + 1)
  have e : (Pi.lift fun c : ι => U.map (Y.map (g c))) =
      U.map (Pi.lift fun c : ι => Y.map (g c)) ≫ piComparison U fun _ : ι => Y.obj j₁ :=
    Pi.hom_ext _ _ fun c => by
      rw [Category.assoc, piComparison_comp_π, ← Functor.map_comp, Pi.lift_π, Pi.lift_π]
  intro k
  show IsWeakEquivalence ((Pi.lift fun c : ι => U.map (Y.map (g c))).app k)
  rw [e]
  exact (isWeakEquivalence_underlyingSegal_map_app _ _ _ _ (kY j₀) kP hg k).comp
    ((isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isIso _))

/-- A diagram of (n + 1)-uple Segal spaces has natural completions of the underlying fold Segal
spaces of its values, and these satisfy every finite product condition that the diagram does. -/
theorem exists_completion_underlyingSegal {n : ℕ} {J : Type*} [Category J]
    (Y : J ⥤ NUpleSimplicialSpace.{u} (n + 1)) (hY : ∀ j, IsNUpleSegal (Y.obj j)) :
    ∃ (B : J ⥤ NUpleSimplicialSpace.{u} (n + 1)) (i : Y ⋙ underlyingSegal (n + 1) ⟶ B),
      (∀ j, IsCompletion (i.app j)) ∧
        ∀ (j₀ j₁ : J) (ι : Type) [Finite ι] (g : ι → (j₀ ⟶ j₁)),
          (∀ k, IsWeakEquivalence (Pi.lift fun c : ι => (Y.map (g c)).app k)) →
            ∀ k, IsWeakEquivalence (Pi.lift fun c : ι => (B.map (g c)).app k) := by
  have kY : ∀ j k, SSet.KanComplex ((Y.obj j).obj k) := fun j k => (hY j).kanComplex_obj 0 k.unop
  obtain ⟨B, i, hi, hp⟩ := exists_completion_of_isNFoldSegal (Y ⋙ underlyingSegal (n + 1))
    fun j => isNFoldSegal_underlyingSegal _ _ (kY j) (hY j)
  exact ⟨B, i, hi, fun j₀ j₁ ι _ g hg =>
    hp j₀ j₁ ι g (isWeakEquivalence_pi_lift_underlyingSegal Y kY g hg)⟩

end HigherCat.Bridge
