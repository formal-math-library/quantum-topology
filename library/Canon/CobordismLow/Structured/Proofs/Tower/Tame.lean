import Canon.CobordismLow.Structured.Proofs.Opens.Fields
import Canon.CobordismLow.Structured.Proofs.Tower.Grid
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam

/-!
# The tame bordisms model all bordisms

A family is tame when it is a family trimmed by a scale below one, so that it continues beyond
every face of its box.  The tame families form a subdiagram of the continuous bordisms with
fields, and halving all intervals is a homotopy inverse of its inclusion, natural in the indices.

## Main definitions

* `CobordismLow.Tower.tameSub D`: the tame ones.

## Main results

* `CobordismLow.Tower.isWeakEquivalence_ι_of_tame`: subdiagrams closed under trimming that
  contain the tame families.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat MonoidalCategory
open CartesianMonoidalCategory (fst snd)

noncomputable section

namespace CobordismLow.Tower

variable {n : ℕ}

open Opens (fieldBord)

variable {D : FieldType n} {m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- A family is tame when it is a family trimmed by a scale below one. -/
def IsTame (x : StructuredFamily (fieldStructure D) m k a) : Prop :=
  ∃ (y : StructuredFamily (fieldStructure D) m k a) (r : Scale a.len),
    (∀ s, r.1 s < 1) ∧ x = trim r y

/-- Reindexing keeps families tame. -/
theorem IsTame.reindex {x : StructuredFamily (fieldStructure D) m k b} (h : IsTame x)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    IsTame (x.reindex φ g f) := by
  obtain ⟨y, r, hr, rfl⟩ := h
  exact ⟨y.reindex φ g f, r.comp (TopologicalSimplex.map f), fun s => hr _,
    trim_reindex r y φ g f⟩

/-- The tame families as a subdiagram. -/
def tameSub (D : FieldType n) : Local.Sub (fieldBord D) :=
  Local.Sub.ofMem (fun {_ _} x => IsTame x) (fun _ _ h => h.reindex _ _ _)
    fun {_ _} _ {_} _ h => (h.reindex _ _ _).reindex _ _ _

/-- The scale `1 - t / 2` of a simplex of the interval. -/
def edgeScale {L : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj L) : Scale L.unop.len :=
  ⟨⟨fun s => 1 - (edgeParam t s : ℝ) / 2,
    continuous_const.sub
      ((continuous_subtype_val.comp (edgeParam t).continuous).div_const 2)⟩, fun s =>
    ⟨by
      show (0 : ℝ) < 1 - (edgeParam t s : ℝ) / 2
      linarith [(edgeParam t s).2.2], by
      show 1 - (edgeParam t s : ℝ) / 2 ≤ 1
      linarith [(edgeParam t s).2.1]⟩⟩

/-- The homotopy of trimming all intervals to half their width. -/
def trimHomotopy (d : Local.Index n) :
    (fieldBord D).obj d ⊗ Δ[1] ⟶ (fieldBord D).obj d where
  app L := ↾fun z => Tower.trim (edgeScale z.2) z.1
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z => by
    refine Eq.trans ?_ (trim_reindex (edgeScale z.2) z.1 some (fun _ => OrderHom.id) f.unop).symm
    refine congrArg (fun r : Scale L'.unop.len => Tower.trim r _) (Subtype.ext ?_)
    ext s
    exact congrArg (fun t => 1 - ((t s : unitInterval) : ℝ) / 2) (edgeParam_map f z.2)

/-- The homotopy starts at the identity. -/
theorem ι₀_trimHomotopy (d : Local.Index n) :
    SSet.ι₀ ≫ trimHomotopy (D := D) d = 𝟙 _ := SSet.hom_ext fun L =>
  ConcreteCategory.hom_ext _ _ fun x => by
    refine Eq.trans (congrArg (fun r : Scale L.unop.len => Tower.trim r x) (Subtype.ext ?_))
      (trim_one x)
    ext s
    show 1 - (edgeParam ((SSet.ι₀ : (fieldBord D).obj d ⟶ _).app L x).2 s : ℝ) / 2 = 1
    rw [edgeParam_ι₀]
    simp

/-- The homotopy ends in the tame families. -/
theorem ι₁_trimHomotopy_mem (d : Local.Index n) (L : SimplexCategoryᵒᵖ)
    (x : ((fieldBord D).obj d).obj L) :
    (tameSub D).Mem ((SSet.ι₁ ≫ trimHomotopy d).app L x) := by
  refine ⟨x, edgeScale ((SSet.ι₁ : (fieldBord D).obj d ⟶ _).app L x).2, fun s => ?_, rfl⟩
  show 1 - (edgeParam ((SSet.ι₁ : (fieldBord D).obj d ⟶ _).app L x).2 s : ℝ) / 2 < 1
  rw [edgeParam_ι₁]
  norm_num

/-- A subdiagram that contains the tame families and is closed under trimming includes by a weak
equivalence in all families, at every index. -/
theorem isWeakEquivalence_ι_of_tame {V : Local.Sub (fieldBord D)}
    (htame : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} {x : ((fieldBord D).obj d).obj L},
      (tameSub D).Mem x → V.Mem x)
    (htrim : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (r : Scale L.unop.len)
      {x : ((fieldBord D).obj d).obj L}, V.Mem x → V.Mem (Tower.trim r x))
    (d : Local.Index n) : HigherCat.IsWeakEquivalence (V.ι.app d) := by
  let S := V.set d
  let r : (fieldBord D).obj d ⟶ (S : SSet.{0}) :=
    Subfunctor.lift (SSet.ι₁ ≫ trimHomotopy d) (by
      rintro L - ⟨x, rfl⟩
      exact htame (ι₁_trimHomotopy_mem d L x))
  let H : (S : SSet.{0}) ⊗ Δ[1] ⟶ (S : SSet.{0}) :=
    Subfunctor.lift (S.ι ▷ _ ≫ trimHomotopy d) (by
      rintro L - ⟨z, rfl⟩
      exact htrim _ z.1.2)
  have hr : r ≫ S.ι = SSet.ι₁ ≫ trimHomotopy d := Subfunctor.lift_ι _ _
  have hH : H ≫ S.ι = S.ι ▷ _ ≫ trimHomotopy d := Subfunctor.lift_ι _ _
  refine isWeakEquivalence_of_homotopyInverse (S.ι : (S : SSet.{0}) ⟶ _) r ?_ ?_
  · refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _) (g := S.ι ≫ r)
      { h := H
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
    · rw [← cancel_mono S.ι, Category.assoc, hH, SSet.ι₀_comp_assoc, ι₀_trimHomotopy]
      simp
    · rw [← cancel_mono S.ι, Category.assoc, hH, SSet.ι₁_comp_assoc]
      exact ((Category.assoc _ _ _).trans (congrArg (S.ι ≫ ·) hr)).symm
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  · refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _) (g := r ≫ S.ι)
      { h := trimHomotopy d
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
    · exact ι₀_trimHomotopy d
    · exact hr.symm
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

end CobordismLow.Tower
