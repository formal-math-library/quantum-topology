import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.SectionFamilies
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.HornLifts
import Canon.Lemmas.FurtherNotions.ModuleUnit.SectionEquivalences

/-!
# Gluing of families of sections

Families of sections over a horn and over two disjoint parts glue, and a map of three variables with
sections as values is that of a family of chains of sections.

## Main results

* `ComparisonTheorems.TCPresentation.exists_glue_sides`
* `ComparisonTheorems.TCPresentation.exists_familyMap_eq`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (fst snd lift)
open Supplements.AlgFamilies
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace ComparisonTheorems.TCPresentation

section Glue

variable {O Q V : SSet.{u}} {N : ℕ} {j : Fin (N + 2)}
  {g : (O ⊗ Q) ⊗ (Λ[N + 1, j] : SSet.{u}) ⟶ V} {S : Fin 2 → ((O ⊗ Q) ⊗ (Δ[N + 1] : SSet.{u}) ⟶ V)}
  {C : O.Subcomplex} {R : Fin 2 → O.Subcomplex}

/-- A part together with two others. -/
abbrev withSides (C : O.Subcomplex) (R : Fin 2 → O.Subcomplex) : O.Subcomplex :=
  C ⊔ ⨆ ε, R ε

/-- The simplices of a part together with two others. -/
theorem mem_withSides {d : SimplexCategoryᵒᵖ} {a : O.obj d} :
    a ∈ (withSides C R).obj d ↔ a ∈ C.obj d ∨ ∃ ε, a ∈ (R ε).obj d :=
  or_congr Iff.rfl ((Set.ext_iff.1 (Subfunctor.iSup_obj _ _) a).trans Set.mem_iUnion)

/-- Let a family over a horn be constant over a part `C`, and be given on the simplex over two
disjoint parts `R 0` and `R 1`, by families that are constant over `C`.  Then there is a family over
the simplex and the union of the three parts with the given values. -/
theorem exists_glue_sides
    (hR : ∀ {ε ε' d} {a : O.obj d}, a ∈ (R ε).obj d → a ∈ (R ε').obj d → ε = ε')
    (hgC : ∀ {d a} (b), a ∈ C.obj d → ∀ l l', g.app d ((a, b), l) = g.app d ((a, b), l'))
    (hSC : ∀ ε {d a} (b), a ∈ C.obj d → ∀ l l', (S ε).app d ((a, b), l) = (S ε).app d ((a, b), l'))
    (hgS : ∀ ε {d a} (b), a ∈ (R ε).obj d →
      ∀ l : (Λ[N + 1, j] : SSet.{u}).obj d, g.app d ((a, b), l) = (S ε).app d ((a, b), l.1)) :
    ∃ f : ((withSides C R : SSet.{u}) ⊗ Q) ⊗ (Δ[N + 1] : SSet.{u}) ⟶ V,
      (∀ ε d a b l h, a ∈ (R ε).obj d → f.app d ((⟨a, h⟩, b), l) = (S ε).app d ((a, b), l)) ∧
        ∀ d a b l l' h, a ∈ C.obj d → f.app d ((⟨a, h⟩, b), l) = g.app d ((a, b), l') := by
  obtain ⟨l₀⟩ := nonempty_horn.{u} j
  let P (d) (p : (((withSides C R : SSet.{u}) ⊗ Q) ⊗ (Δ[N + 1] : SSet.{u})).obj d) (y : V.obj d) :
      Prop := (∃ ε, p.1.1.1 ∈ (R ε).obj d ∧ (S ε).app d ((p.1.1.1, p.1.2), p.2) = y) ∨
        p.1.1.1 ∈ C.obj d ∧ ∃ l, g.app d ((p.1.1.1, p.1.2), l) = y
  have hu {d p y y'} (h : P d p y) (h' : P d p y') : y = y' := by
    rcases h with ⟨ε, hε, rfl⟩ | ⟨hC, l, rfl⟩ <;> rcases h' with ⟨ε', hε', rfl⟩ | ⟨hC', l', rfl⟩
    · rw [hR hε hε']
    · exact (hSC ε _ hC' _ _).trans (hgS ε _ hε l').symm
    · exact (hgS ε' _ hε' l).trans (hSC ε' _ hC _ _)
    · exact hgC _ hC _ _
  obtain ⟨f, hf⟩ := exists_hom_of_rel P (by
    rintro d d' θ p _ (⟨ε, hε, rfl⟩ | ⟨hC, l, rfl⟩)
    · exact Or.inl ⟨ε, (R ε).map θ hε, app_map_pair (S ε) θ (p.1.1.1, p.1.2) p.2⟩
    · exact Or.inr ⟨C.map θ hC, _, app_map_pair g θ (p.1.1.1, p.1.2) l⟩) (by
    rintro d ⟨⟨⟨a, h⟩, b⟩, l⟩
    rcases mem_withSides.1 h with hC | ⟨ε, hε⟩
    · exact ⟨_, Or.inr ⟨hC, (SSet.const l₀ : Δ[N + 1] ⟶ _).app d l, rfl⟩⟩
    · exact ⟨_, Or.inl ⟨ε, hε, rfl⟩⟩) hu
  exact ⟨f, fun ε d a b l h hε => hu (hf _ _) (Or.inl ⟨ε, hε, rfl⟩),
    fun d a b l l' h hC => hu (hf _ _) (Or.inr ⟨hC, l', rfl⟩)⟩

end Glue

variable {D V Q L B : SSet.{u}} {q : V ⟶ B} {v : D ⟶ B} {P : Set (((ihom D).obj V) _⦋0⦌)}

/-- A map of three variables is that of a family of chains of sections if it lies over the base, has
sections of the right kind as values at the vertices, and edges in the direction of the family that
are equivalences. -/
theorem exists_familyMap_eq [InnerFibration q] [Quasicategory V] [Quasicategory B]
    {H : (D ⊗ Q) ⊗ L ⟶ V} (hq : H ≫ q = fst _ _ ≫ fst _ _ ≫ v)
    (hP : ∀ (b : Q _⦋0⦌) (x : L _⦋0⦌), homVertexEquiv D V
      (lift (inclAt D b) (SSet.const x) ≫ H) ∈ P)
    (hE : ∀ (z : (D ⊗ Q) _⦋0⦌) (e : L _⦋1⦌),
      IsEquivalenceEdge_o (Edge.mk' (H.app _ ((D ⊗ Q).σ 0 z, e)))) :
    ∃ F : L ⟶ (core ((ihom Q).obj (fullSections q v P : SSet.{u})) : SSet.{u}),
      familyMap F = H := by
  have := SectionKan.quasicategory_fullSections q v P
  let H' : Q ⊗ L ⟶ (ihom D).obj V := MonoidalClosed.curry ((α_ D Q L).inv ≫ H)
  have hH' : Subcomplex.range H' ≤ fullSections q v P := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun z => ?_)
    · rw [← MonoidalClosed.curry_natural_right, Category.assoc, hq, ← Monadicity.curry_fst_eq_const]
      rfl
    · refine (congrArg (· ∈ P) ?_).mp (hP z.1 z.2)
      refine (Equiv.eq_symm_apply _).1 ?_
      rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
        ← Category.assoc]
      exact congrArg (· ≫ H) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  let r : Q ⊗ L ⟶ (fullSections q v P : SSet.{u}) := Subcomplex.lift H' hH'
  have hr : Subcomplex.range (MonoidalClosed.curry r) ≤ core _ := by
    refine (range_le_core_ihom r fun b e => (isInvertibleEdge_iff_isEquivalenceEdge _).1
      (isInvertibleEdge_sections_inf_fullSubcomplex _ ((isInvertibleEdge_iff_edge _).2
        (isInvertibleEdge_of_components _ fun d => ?_)))).trans (core_eq_core _).ge
    refine (congrArg (SSet.IsInvertibleEdge _) ?_).mp ((isInvertibleEdge_iff_edge _).1
      ((isInvertibleEdge_iff_isEquivalenceEdge _).2 (hE (d, b) e)))
    refine Eq.trans ?_ (congrArg (fun t : Q ⊗ L ⟶ V => t.app _ (Q.σ 0 b, e))
      (comp_evalAt H' d)).symm
    rw [MonoidalClosed.uncurry_curry]
    exact congrArg (fun g => H.app _ ((D.map (Quiver.Hom.op g) d, Q.σ 0 b), e))
      (Subsingleton.elim (SimplexCategory.σ 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
  refine ⟨Subcomplex.lift _ hr, ?_⟩
  rw [familyMap, Subcomplex.lift_ι_assoc, ← MonoidalClosed.curry_natural_right, Subcomplex.lift_ι,
    totalMap, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc]

end ComparisonTheorems.TCPresentation
