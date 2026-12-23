/-
The restriction of a functor that forgets the embedding to the morphisms of degree zero.
-/
import Canon.Khovanov.Mutation.EmbeddedGraded
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.GradedFunctor
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RecordedCurve

/-!
# Forgetting the embedding in degree zero

A functor which forgets the embedding and keeps the degree has a restriction to the morphisms of
degree zero.  When the functor is full and faithful, its restriction is an equivalence.

## Main results

* `ComparisonTheorems.WehrliEmbedded.KeepsDegree.exists_isRestriction`
-/

open Set Function CategoryTheory BarNatan BarNatan.CylinderCobordism KhovanovB.Wehrli

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {P : Set ℂ} {F : EmbeddedCobEll P ⥤ CobEll k}

/-- The functor `F` takes a decorated cobordism to a dotted cobordism of the same degree. -/
def KeepsDegree (F : EmbeddedCobEll P ⥤ CobEll k) : Prop :=
  ∀ (O O' : EmbeddedCobEll P) (S : DecoratedCobordism P O.curve O'.curve),
    ∃ C : DottedCobordism (smoothing (F.obj O)) (smoothing (F.obj O')),
      (C.deg : ℚ) = S.eulerMeasure - 2 * S.dots.ncard ∧
        F.map (EmbeddedCobEll.homMk S) = CobEll.homMk C

/-- A functor that keeps the degree takes morphisms of degree zero to morphisms of degree zero. -/
theorem KeepsDegree.map_mem [F.Additive] [F.Linear (ZMod 2)] (h : KeepsDegree F)
    {X Y : EmbeddedShiftedEll.Obj P} {f : X.1 ⟶ Y.1} (hf : f ∈ EmbeddedShiftedEll.Hom X Y) :
    F.map f ∈ CobEll.homogeneous (smoothing (F.obj X.1)) (smoothing (F.obj Y.1)) (X.2 - Y.2) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    obtain ⟨C, hC, e⟩ := h _ _ S
    refine Submodule.subset_span ⟨C, ?_, e⟩
    have : (C.deg : ℚ) = ((X.2 - Y.2 : ℤ) : ℚ) := by
      rw [hC]
      unfold DecoratedCobordism.degree at hS
      push_cast
      linarith
    exact_mod_cast this
  | zero => rw [F.map_zero]; exact zero_mem _
  | add f g _ _ hf hg => rw [F.map_add]; exact add_mem hf hg
  | smul c f _ hf => rw [F.map_smul]; exact Submodule.smul_mem _ c hf

/-- Every morphism is a sum of morphisms of the various degrees, if some functor to the abstract
category keeps the degree. -/
theorem KeepsDegree.iSup_hom (h : KeepsDegree F) (X Y : EmbeddedShiftedEll.Obj P) :
    ⨆ m : ℤ, EmbeddedShiftedEll.Hom (P := P) (X.1, m) Y =
      (⊤ : Submodule (ZMod 2) (X.1 ⟶ Y.1)) := by
  refine top_unique fun f _ => ?_
  refine Submodule.span_le.2 ?_ (EmbeddedCobEll.mem_span_homMk f)
  rintro _ ⟨S, rfl⟩
  obtain ⟨C, hC, -⟩ := h _ _ S
  refine Submodule.mem_iSup_of_mem (C.deg + Y.2) (Submodule.subset_span ⟨S, ?_, rfl⟩)
  unfold DecoratedCobordism.degree
  push_cast
  rw [hC]
  ring

/-- The restriction of a functor that keeps the degree to the morphisms of degree zero. -/
def KeepsDegree.restrict [F.Additive] [F.Linear (ZMod 2)] (h : KeepsDegree F) :
    EmbeddedShiftedEll P ⥤ ShiftedEll k where
  obj X := (smoothing (F.obj X.1), X.2)
  map f := ⟨F.map f.1, h.map_mem f.2⟩
  map_id X := Subtype.ext (F.map_id X.1)
  map_comp f g := Subtype.ext (F.map_comp f.1 g.1)

variable [F.Additive] [F.Linear (ZMod 2)]

/-- The restriction is a restriction. -/
theorem KeepsDegree.isRestriction (h : KeepsDegree F) : IsRestriction F h.restrict :=
  ⟨rfl, fun _ => rfl⟩

instance KeepsDegree.restrict_additive (h : KeepsDegree F) : h.restrict.Additive where
  map_add := Subtype.ext F.map_add

instance KeepsDegree.restrict_faithful [F.Faithful] (h : KeepsDegree F) : h.restrict.Faithful where
  map_injective e := Subtype.ext (F.map_injective (congrArg Subtype.val e))

instance KeepsDegree.restrict_full [F.Full] (h : KeepsDegree F) : h.restrict.Full where
  map_surjective {X Y} := by
    rintro ⟨g, hg⟩
    have key := map_eq_of_iSupIndep (h.iSup_hom X Y)
      ((StatementNotions.WehrliGrading.iSupIndep_homogeneous (smoothing (F.obj X.1))
        (smoothing (F.obj Y.1))).comp (sub_left_injective (b := Y.2)))
      (f := F.mapLinearMap (ZMod 2)) F.map_surjective
      (fun m f hf => h.map_mem (X := (X.1, m)) (Y := Y) hf) X.2
    obtain ⟨f, hf, e⟩ := key.ge hg
    exact ⟨⟨f, hf⟩, Subtype.ext e⟩

/-- **The restriction is essentially surjective**: every smoothing is recorded by a curve. -/
theorem KeepsDegree.essSurj_restrict {p : Fin k → ℂ} {F : EmbeddedCobEll (range p) ⥤ CobEll k}
    [F.Additive] [F.Linear (ZMod 2)] (h : KeepsDegree F) (hF : ForgetsEmbedding p F)
    (hp : ∀ i, ‖p i‖ = 1) (hinj : Injective p)
    (hside : ∀ i j l, i < j → j < l → 0 < side (p i) (p j) (p l)) : h.restrict.EssSurj where
  mem_essImage Y := by
    obtain ⟨T, hT, hTX⟩ := exists_isSmoothing_nonempty_iso hp hinj hside Y.smoothing
    obtain ⟨-, γ, hγ, -⟩ := hF
    obtain ⟨a⟩ := hTX _ _ (hγ (.of T hT))
    exact ⟨(EmbeddedCobEll.of T hT, Y.shift), ⟨shiftedIso a Y.shift⟩⟩

/-- **Forgetting the embedding in degree zero.**  A linear functor that forgets the embedding, keeps
the degree and is full and faithful has a restriction to the morphisms of degree zero, which is an
equivalence. -/
theorem KeepsDegree.exists_isRestriction {p : Fin k → ℂ} {F : EmbeddedCobEll (range p) ⥤ CobEll k}
    [F.Additive] [F.Linear (ZMod 2)] [F.Full] [F.Faithful] (h : KeepsDegree F)
    (hF : ForgetsEmbedding p F) (hp : ∀ i, ‖p i‖ = 1) (hinj : Injective p)
    (hside : ∀ i j l, i < j → j < l → 0 < side (p i) (p j) (p l)) :
    ∃ G : EmbeddedShiftedEll (range p) ⥤ ShiftedEll k,
      IsRestriction F G ∧ G.Additive ∧ G.IsEquivalence := by
  have := h.essSurj_restrict hF hp hinj hside
  exact ⟨h.restrict, h.isRestriction, inferInstance, { }⟩

end ComparisonTheorems.WehrliEmbedded
