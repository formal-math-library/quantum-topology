/-
Ends of coCartesian homotopies that agree on a simplicial subset.
-/
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique

/-!
# Ends of coCartesian homotopies, relative to a monomorphism

Over a coCartesian fibration two homotopies with coCartesian components over one homotopy of the
base and with one start have naturally equivalent ends; if the two agree on a simplicial subset,
the equivalence between the ends can be taken constant there.

## Main results

* `FieldTheoryResults.DefectTriple.exists_invertible_between_ends_of_mono`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FieldTheoryResults.DefectTriple

variable {X S K A : SSet.{u}} {p : X ⟶ S}

/-- Homotopies with coCartesian components over one homotopy of the base, with one start, that
agree on `A` have ends joined by an invertible homotopy over the constant one that is constant
on `A`. -/
theorem exists_invertible_between_ends_of_mono [Quasicategory S] (hp : IsCoCartesianFibration p)
    (i : A ⟶ K) [Mono i] (h h' : K ⊗ Δ[1] ⟶ X) (hhp : h' ≫ p = h ≫ p)
    (h₀ : ι₀ ≫ h' = ι₀ ≫ h) (hA : i ▷ Δ[1] ≫ h' = i ▷ Δ[1] ≫ h)
    (hh : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)))
    (hh' : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h'))) :
    ∃ c : K ⊗ Δ[1] ⟶ X, ι₀ ≫ c = ι₁ ≫ h ∧ ι₁ ≫ c = ι₁ ≫ h' ∧
      c ≫ p = fst _ _ ≫ ι₁ ≫ h ≫ p ∧ i ▷ Δ[1] ≫ c = fst _ _ ≫ i ≫ ι₁ ≫ h ∧
      IsInvertibleTransformation c := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  let w : Fin 2 → (K ⊗ Δ[1] ⟶ X) := ![h, h']
  have hw : ∀ ε, w ε ≫ p = h ≫ p ∧ ι₀ ≫ w ε = ι₀ ≫ h ∧ i ▷ Δ[1] ≫ w ε = i ▷ Δ[1] ≫ h ∧ ∀ k,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ w ε)) := fun ε => by
    fin_cases ε
    exacts [⟨rfl, rfl, rfl, hh⟩, ⟨hhp, h₀, hA, hh'⟩]
  let cyl : ((Δ[1] : SSet.{u}) ⊗ A) ⊗ Δ[1] ⟶ X := snd _ A ▷ Δ[1] ≫ i ▷ Δ[1] ≫ h
  obtain ⟨φ, hφ, hφc⟩ := endsUnion.exists_desc i
    (fun ε => MonoidalClosed.curry ((β_ _ _).hom ≫ w ε))
    (MonoidalClosed.curry ((β_ _ _).hom ≫ cyl)) (fun ε => by
      rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
        BraidedCategory.braiding_naturality_right_assoc,
        BraidedCategory.braiding_naturality_right_assoc, (hw ε).2.2.1]
      simp only [cyl, ← comp_whiskerRight_assoc]
      rfl)
  let g : (endsUnion i : SSet.{u}) ⊗ Δ[1] ⟶ X := (β_ _ _).hom ≫ MonoidalClosed.uncurry φ
  have hg : ∀ ε, endsUnion.ofEnd i ε ▷ Δ[1] ≫ g = w ε := fun ε => by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      hφ, MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
      Category.id_comp]
  have hgc : endsUnion.ofCylinder i ▷ Δ[1] ≫ g = cyl := by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      hφc, MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
      Category.id_comp]
  obtain ⟨L, hLp, hLi, hL₀, hLe⟩ := hp.exists_coCartesian_homotopy_of_mono (endsUnion i).ι
    (snd Δ[1] K ≫ ι₀ ≫ h) (snd Δ[1] K ▷ Δ[1] ≫ h ≫ p) g
    (by
      ext d x
      rfl)
    (by
      ext d ⟨z, t⟩
      rcases endsUnion.cases _ z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact congrArg (fun o : K ⊗ Δ[1] ⟶ S => o.app d (c, t))
          ((congrArg (· ≫ p) (hg 0)).trans (hw 0).1)
      · exact congrArg (fun o : K ⊗ Δ[1] ⟶ S => o.app d (c, t))
          ((congrArg (· ≫ p) (hg 1)).trans (hw 1).1)
      · exact congrArg (p.app d) (ConcreteCategory.congr_hom (NatTrans.congr_app hgc d)
          ((c, t) : (((Δ[1] : SSet.{u}) ⊗ A) ⊗ Δ[1] : SSet.{u}).obj d)))
    (endsUnion.hom_ext _ (fun ε => by
      rw [← ι₀_comp_assoc, hg, (hw ε).2.1]
      ext d x
      rfl) (by
      rw [← ι₀_comp_assoc, hgc]
      ext d x
      rfl))
    (fun k => by
      obtain ⟨ε, c, rfl⟩ | ⟨c, rfl⟩ := endsUnion.vertex_cases (k := k)
      · rw [← const_comp (X := (Δ[1] : SSet.{u})), ← lift_whiskerRight_assoc, hg]
        exact (hw ε).2.2.2 c
      · rw [← const_comp (X := (Δ[1] : SSet.{u})), ← lift_whiskerRight_assoc, hgc]
        simp only [cyl, lift_whiskerRight_assoc, const_comp]
        exact hh (i.app _ c.2))
  have hend : ∀ ε, endIncl ε K ▷ Δ[1] ≫ L = w ε := fun ε => by
    rw [← endsUnion.ofEnd_ι i ε, comp_whiskerRight_assoc, hLi, hg]
  have hcyl : ((Δ[1] : SSet.{u}) ◁ i) ▷ Δ[1] ≫ L = cyl := by
    rw [← endsUnion.ofCylinder_ι i, comp_whiskerRight_assoc, hLi, hgc]
  have hcp : ((β_ K Δ[1]).hom ≫ ι₁ ≫ L) ≫ p = fst _ _ ≫ ι₁ ≫ h ≫ p := by
    rw [Category.assoc, Category.assoc, hLp]
    ext d x
    rfl
  refine ⟨(β_ K Δ[1]).hom ≫ ι₁ ≫ L, ?_, ?_, hcp, ?_, fun k => ?_⟩
  · rw [← Category.assoc ι₀, show ι₀ ≫ (β_ K Δ[1]).hom = endIncl 0 K from rfl, ← ι₁_comp_assoc,
      hend]
    rfl
  · rw [← Category.assoc ι₁, show ι₁ ≫ (β_ K Δ[1]).hom = endIncl 1 K from rfl, ← ι₁_comp_assoc,
      hend]
    rfl
  · rw [BraidedCategory.braiding_naturality_left_assoc, ← ι₁_comp_assoc, hcyl]
    ext d x
    rfl
  · let e : (Δ[1] ⊗ K : SSet.{u}) _⦋1⦌ :=
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ (β_ K Δ[1]).hom)
    have hsnd : (snd Δ[1] K).app _ e = K.σ 0 k :=
      congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op k) (Subsingleton.elim _ _)
    have key : IsCoCartesianEdge p ((ι₁ ≫ L).app _ e) := by
      refine isCoCartesianEdge_app_end hp.1 L e ?_ hLe
      rw [hL₀]
      refine cast (congrArg (IsCoCartesianEdge p) ?_)
        (isCoCartesianEdge_σ (p := p) hp.1 ((ι₀ ≫ h).app _ k))
      exact ((σ_naturality_apply (ι₀ ≫ h) 0 k).symm.trans
        (congrArg ((ι₀ ≫ h).app _) hsnd.symm))
    have hdeg : p.app _ ((ι₁ ≫ L).app _ e) = S.σ 0 ((ι₁ ≫ h ≫ p).app _ k) := by
      refine Eq.trans ?_ (component_fst_comp (ι₁ ≫ h ≫ p) k)
      rw [← hcp]
      rfl
    obtain ⟨I⟩ := key.invStruct_of_degenerate hdeg
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end FieldTheoryResults.DefectTriple
