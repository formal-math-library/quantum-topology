import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.CollageFamilies
import Canon.Lemmas.InfinityCat.KanExtension.LeftExists
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Free.TerminalLeg

/-!
# Free families on the collage exist

A map on the part of the collage at time `0` and at the ends of the interval extends to a free map
on the collage: a left Kan extension, whose value at an object with both ends comes from its hull by
a coCartesian edge.  If the given map sends the inert maps to coCartesian edges, so does the
extension.

## Main results

* `Checks.MoritaMapping.exists_isFree`
* `Checks.MoritaMapping.IsFree.isCoCartesianEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat InfinityCat.SectionKan

noncomputable section

namespace Checks.MoritaMapping

open OverInterval (toHull)

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)}

/-- The map from the hull is the leg of the cone of the gap part at the hull. -/
theorem nerveMap_cone_belowHull (x : (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ) :
    (nerveMap (KanExtension.cone Collage.IsGap.{u} (ComposableArrows.mk₀ _))).app _
      (nerve.edgeMk (Join.edge (belowHull x) (0 : Fin 1))).edge =
        (nerve.edgeMk (fromHullArrow.{u} x)).edge := by
  refine ComposableArrows.ext₁ rfl rfl (Stage.hom_ext ?_)
  exact (Category.comp_id (toHull x.unop).op).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An object of the collage that does not lie at time `0` lies at time `1`. -/
theorem exists_eq_of_time_ne_zero {q : Collage.{u}} (hq : q.time ≠ 0) :
    ∃ x, q = ⟨x, 1, fun h => absurd h (show (1 : Fin 2) ≠ 0 by decide)⟩ :=
  ⟨q.obj, Stage.ext rfl (by
    have key : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
    exact key _ hq)⟩

/-- **Free maps exist**: every map on the gap part extends to a free map on the collage. -/
theorem exists_isFree (hp : IsCoCartesianFibration p) (J : (NDelta.{u} m) _⦋0⦌)
    (D : nerve Collage.IsGap.{u}.FullSubcategory ⟶ C)
    (hD : D ≫ p = nerveMap Collage.IsGap.ι ≫ lift collageProj (SSet.const J) ≫
      intervalBase.{u} m) :
    ∃ F : nerve Collage.{u} ⟶ C, nerveMap Collage.IsGap.ι ≫ F = D ∧
      F ≫ p = lift collageProj (SSet.const J) ≫ intervalBase.{u} m ∧ IsFree p F := by
  have := hp.1
  have : Quasicategory (NDelta.{u} (m + 1)) := inferInstanceAs (Quasicategory (nerve _))
  let v := lift collageProj (SSet.const J) ≫ intervalBase.{u} m
  obtain ⟨F, hF, hFp, hFc⟩ := KanExtension.exists_leftKanExtension (Y := Collage.IsGap.{u}) (q := p)
    (D := D) (v := v) hD fun q hq => by
      obtain ⟨x, rfl⟩ := exists_eq_of_time_ne_zero fun h => hq (Or.inl h)
      obtain ⟨e, he₀, he, hco⟩ := hp.2 (D.app _ (nerveEquiv.symm (belowHull x).left))
        (v.app _ (nerve.edgeMk (fromHullArrow.{u} x)).edge)
        ((δ_naturality_apply v 1 _).symm.trans
          ((congrArg (v.app _) ((nerve.edgeMk (fromHullArrow.{u} x)).src_eq.trans
            (ComposableArrows.ext₀ rfl))).trans
              (congrArg (fun φ : nerve Collage.IsGap.{u}.FullSubcategory ⟶ _ =>
                φ.app (op ⦋0⦌) (nerveEquiv.symm (belowHull x).left)) hD).symm))
      obtain ⟨F', h₁, h₂, h₃, -⟩ := NerveCone.exists_isColimitOver_of_isTerminal (p := p)
        (isTerminalBelowHull fun h => hq (Or.inr h))
        (nerveMap (CostructuredArrow.proj Collage.IsGap.ι _) ≫ D)
        (nerveMap (KanExtension.cone Collage.IsGap.{u} (ComposableArrows.mk₀ _)) ≫ v)
        (congrArg (nerveMap (CostructuredArrow.proj Collage.IsGap.ι _) ≫ ·) hD) e
        (he₀.trans rfl) (he.trans (congrArg (v.app _) (nerveMap_cone_belowHull x).symm)) hco
      exact ⟨F', h₁, h₂, h₃⟩
  refine ⟨F, hF, hFp, fun x hx => ?_⟩
  have h := FieldTheoryResults.DefectTriple.isCoCartesianEdge_leg (isTerminalBelowHull hx)
    (hFc _ fun h => h.elim (show (1 : Fin 2) ≠ 0 by decide) hx)
  exact (congrArg (fun e => IsCoCartesianEdge p (F.app _ e)) (nerveMap_cone_belowHull x)).mp h

/-- **Free maps keep inert maps**, if they do so on the gap part. -/
theorem IsFree.isCoCartesianEdge (hp : IsCoCartesianFibration p)
    {F : nerve Collage.{u} ⟶ C} (hfree : IsFree p F)
    (hgap : ∀ e : (nerve Collage.IsGap.{u}.FullSubcategory) _⦋1⦌,
      (nerveMap Collage.IsGap.ι ≫ collageProj).app _ e ∈ inertEdges.{u} →
        IsCoCartesianEdge p ((nerveMap Collage.IsGap.ι ≫ F).app _ e)) :
    ∀ e ∈ collageEdges.{u}, IsCoCartesianEdge p (F.app _ e) := by
  have : Quasicategory (NDelta.{u} (m + 1)) := inferInstanceAs (Quasicategory (nerve _))
  have triangle {a b c : Collage.{u}} (f : a ⟶ b) (g : b ⟶ c) :
      Nonempty (Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk (f ≫ g))) :=
    (nerve.nonempty_compStruct_iff _ _ _).2 rfl
  have second {a b c : Collage.{u}} {f : a ⟶ b} {g : b ⟶ c}
      (hf : IsCoCartesianEdge p (F.app _ (nerve.edgeMk f).edge))
      (h : IsCoCartesianEdge p (F.app _ (nerve.edgeMk (f ≫ g)).edge)) :
      IsCoCartesianEdge p (F.app _ (nerve.edgeMk g).edge) := by
    obtain ⟨t⟩ := triangle f g
    exact (congrArg (IsCoCartesianEdge p) (t.map F).d₀).mp
      (IsCoCartesianEdge.second_of_triangle hp.1 (t.map F).simplex
        ((congrArg (IsCoCartesianEdge p) (t.map F).d₂).mpr hf)
        ((congrArg (IsCoCartesianEdge p) (t.map F).d₁).mpr h))
  have long {a b c : Collage.{u}} {f : a ⟶ b} {g : b ⟶ c}
      (hf : IsCoCartesianEdge p (F.app _ (nerve.edgeMk f).edge))
      (h : IsCoCartesianEdge p (F.app _ (nerve.edgeMk g).edge)) :
      IsCoCartesianEdge p (F.app _ (nerve.edgeMk (f ≫ g)).edge) := by
    obtain ⟨t⟩ := triangle f g
    exact (congrArg (IsCoCartesianEdge p) (t.map F).d₁).mp
      (IsCoCartesianEdge.long_of_triangle hp.1 (t.map F).simplex
        ((congrArg (IsCoCartesianEdge p) (t.map F).d₂).mpr hf)
        ((congrArg (IsCoCartesianEdge p) (t.map F).d₀).mpr h))
  have gap {a b : Collage.{u}} (ha : a.IsGap) (hb : b.IsGap) (f : a ⟶ b)
      (hf : DeltaN.IsInert f.1.unop.left) :
      IsCoCartesianEdge p (F.app _ (nerve.edgeMk f).edge) := by
    let f' : (⟨a, ha⟩ : Collage.IsGap.{u}.FullSubcategory) ⟶ ⟨b, hb⟩ := ObjectProperty.homMk f
    have h := hgap (nerve.edgeMk f').edge hf
    exact (congrArg (fun e => IsCoCartesianEdge p (F.app _ e))
      (nerveMap_app_mk₁ Collage.IsGap.{u}.ι f')).mp h
  intro e ⟨he, h⟩
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hf : DeltaN.IsInert f.1.unop.left := he
  by_cases hb : IsEnd b.obj
  · by_cases ha : a.IsGap
    · exact gap ha (Or.inr hb) f hf
    · obtain ⟨x, rfl⟩ := exists_eq_of_time_ne_zero fun h => ha (Or.inl h)
      exact second (hfree x fun h => ha (Or.inr h)) (gap (Or.inl rfl) (Or.inr hb)
        (fromHullArrow x ≫ f) (isInert_toHull_comp hb f.1 hf))
  · have ht : a.time = b.time := h.resolve_right hb
    by_cases h₀ : b.time = 0
    · exact gap (Or.inl (ht.trans h₀)) (Or.inl h₀) f hf
    · obtain ⟨x, rfl⟩ := exists_eq_of_time_ne_zero fun h => h₀ (ht.symm.trans h)
      obtain ⟨y, rfl⟩ := exists_eq_of_time_ne_zero h₀
      obtain ⟨g, ⟨hg, hgf⟩, -⟩ :=
        existsUnique_hull (not_isEnd_hull x.unop) ((toHull x.unop).op ≫ f.1)
      have hx : ¬ IsEnd x := fun h => hb (h.of_hom f.1)
      refine second (hfree x hx) ?_
      let g' : (belowHull x).left.obj ⟶ (belowHull y).left.obj := ⟨g, le_rfl, fun _ => hg⟩
      rw [show fromHullArrow x ≫ f = g' ≫ fromHullArrow y from Stage.hom_ext hgf.symm]
      exact long (gap (Or.inl rfl) (Or.inl rfl) _ (isInert_hull hb f.1 hf g hg hgf)) (hfree y hb)

end Checks.MoritaMapping

end
