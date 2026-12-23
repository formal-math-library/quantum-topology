/-
The universal property of the disoriented cobordism category.
-/
import Canon.ClarkMorrisonWalker.Category

/-!
# The universal property of the disoriented cobordism category

The disoriented cobordism category is generated over `R` by the disoriented cobordisms, and its
relations are the local ones, put into any ball.

## Main result

* `ClarkMorrisonWalker.DisCob.existsUnique_linearFunctor_iff`
-/

open CategoryTheory

namespace ClarkMorrisonWalker.DisCob

variable {R : Type} [CommRing R] {ω : Rˣ} {D : Type 1} [Category.{1} D] [Preadditive D] [Linear R D]

/-- Linear functors on formal combinations are equal if they agree on the cobordisms. -/
theorem free_ext {C : Type 1} [Category.{1} C] {L L' : Free R C ⥤ D} [L.Additive] [L'.Additive]
    [L.Linear R] [L'.Linear R] (h : Free.embedding R C ⋙ L = Free.embedding R C ⋙ L') : L = L' := by
  refine CategoryTheory.Functor.ext (fun X => Functor.congr_obj h X) fun X Y f => ?_
  induction f using Finsupp.induction_linear with
  | zero => exact (L.map_zero _ _).trans (by
      rw [show L'.map (0 : X ⟶ Y) = 0 from L'.map_zero _ _, Limits.zero_comp, Limits.comp_zero])
  | add f g hf hg =>
    refine (L.map_add (f := f) (g := g)).trans ?_
    rw [hf, hg, ← Preadditive.comp_add, ← Preadditive.add_comp]
    exact congrArg (fun z => _ ≫ z ≫ _) (L'.map_add (f := f) (g := g)).symm
  | single f r =>
    have e (M : Free R C ⥤ D) [M.Additive] [M.Linear R] :
        M.map (Finsupp.single f r : X ⟶ Y) = r • (Free.embedding R C ⋙ M).map f :=
      (congrArg M.map (Finsupp.smul_single_one f r).symm).trans (M.map_smul r _)
    refine (e L).trans ((congrArg (r • ·) (Functor.congr_hom h f)).trans ?_)
    refine ((congrArg (_ ≫ ·) (Linear.smul_comp _ _ _ r _ _)).trans
      (Linear.comp_smul _ _ _ _ r _)).symm.trans (congrArg (fun z => _ ≫ z ≫ _) (e L').symm)

/-- **The disoriented cobordism category is given by generators and relations.**  A functor `F` from
the category of disoriented cobordisms to an `R`-linear category extends to a linear functor on
`DisCob R ω`, and then in exactly one way, if and only if it sends all local relations, put into any
ball, to zero. -/
theorem existsUnique_linearFunctor_iff (F : DisorientedSmoothing ⥤ D) :
    (∃! G : DisCob R ω ⥤ D, G.Additive ∧ G.Linear R ∧
      Free.embedding R DisorientedSmoothing ⋙ classFunctor R ω ⋙ G = F) ↔
    ∀ r ∈ localRelations R ω, ∀ T : DisorientedSmoothing,
      (r.2.sum fun P a => a • F.map (DisorientedCobordism.mk (P.insertPicture T))) = 0 := by
  have hL (r : LocalCombination R) (T : DisorientedSmoothing) :
      (Free.lift R F).map (glueRelation T r) =
        r.2.sum fun P a => a • F.map (DisorientedCobordism.mk (P.insertPicture T)) :=
    Finsupp.sum_mapDomain_index (h := fun f a => a • F.map f) (fun _ => zero_smul _ _)
      fun _ _ _ => add_smul _ _ _
  have hF₁ : Free.embedding R DisorientedSmoothing ⋙ Free.lift R F = F :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => (Free.lift_map_single R F f 1).trans <|
      (one_smul _ _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  constructor
  · rintro ⟨G, ⟨hG, hG', h⟩, -⟩ r hr T
    have : (classFunctor R ω ⋙ G).Linear R := ⟨fun f a => G.map_smul a ((classFunctor R ω).map f)⟩
    have hf : Free.lift R F = classFunctor R ω ⋙ G := free_ext (hF₁.trans h.symm)
    have hz : (classFunctor R ω).map (glueRelation T r) = 0 := by
      refine (CategoryTheory.Quotient.sound _ (f₂ := 0) ?_).trans ((classFunctor R ω).map_zero _ _)
      show glueRelation T r - 0 ∈ _
      rw [sub_zero]
      exact Submodule.subset_span ⟨r, hr, T, 𝟙 _, 𝟙 _, by simp⟩
    rw [← hL, Functor.congr_hom hf, Functor.comp_map, hz, G.map_zero, Limits.zero_comp,
      Limits.comp_zero]
    rfl
  · intro h
    have hF : ∀ X Y (f g : X ⟶ Y), relationRel ω f g →
        (Free.lift R F).map f = (Free.lift R F).map g := fun X Y f g hfg => by
      refine sub_eq_zero.1 ((Functor.map_sub _).symm.trans ?_)
      unfold relationRel at hfg
      generalize f - g = z at hfg
      induction hfg using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨r, hr, T, a, b, rfl⟩ := hz
        have e : (Free.lift R F).map (glueRelation T r) = 0 := (hL r T).trans (h r hr T)
        rw [Functor.map_comp, Functor.map_comp, e, Limits.zero_comp, Limits.comp_zero]
      | zero => exact Functor.map_zero _ _ _
      | add a b _ _ ha hb => rw [Functor.map_add, ha, hb, add_zero]
      | smul c a _ ha => rw [Functor.map_smul, ha, smul_zero]
    let G : DisCob R ω ⥤ D := CategoryTheory.Quotient.lift _ (Free.lift R F) hF
    have hG : classFunctor R ω ⋙ G = Free.lift R F := CategoryTheory.Quotient.lift_spec _ _ hF
    refine ⟨G, ⟨⟨?_⟩, ⟨?_⟩, ?_⟩, ?_⟩
    · rintro X Y ⟨f⟩ ⟨g⟩
      exact (Free.lift R F).map_add
    · rintro X Y ⟨f⟩ a
      exact (Free.lift R F).map_smul a f
    · exact (congrArg (Free.embedding R DisorientedSmoothing ⋙ ·) hG).trans hF₁
    · rintro G' ⟨_, _, h'⟩
      have : (classFunctor R ω ⋙ G').Linear R :=
        ⟨fun f a => G'.map_smul a ((classFunctor R ω).map f)⟩
      exact CategoryTheory.Quotient.lift_unique' _ _ _
        ((free_ext (h'.trans hF₁.symm)).trans hG.symm)

end ClarkMorrisonWalker.DisCob
