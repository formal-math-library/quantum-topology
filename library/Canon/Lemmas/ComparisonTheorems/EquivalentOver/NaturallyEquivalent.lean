import Canon.Lemmas.ComparisonTheorems.EquivalentOver.LeftHorn
import Canon.Lemmas.FurtherTheory.InfinityCat.MapsOverBase

/-!
# Natural equivalence over any base

For an inner fibration `q : D ⟶ S` of simplicial sets and a map `p : C ⟶ S` the maps over `S` from
`C` to `D` form an infinity-category.  A morphism of it is an equivalence exactly when its value at
every vertex of `C` is an equivalence of the fibre there; neither `D` nor `S` has to be an
infinity-category.  So two maps over `S` are naturally equivalent over `S` exactly when they are
equivalent as objects of the infinity-category of maps over `S`.

## Main results

* `ComparisonTheorems.EquivalentOver.isInvertibleEdge_mapOver_iff`: the pointwise criterion.
* `ComparisonTheorems.EquivalentOver.areNaturallyEquivalentOver_iff_exists_edge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace ComparisonTheorems.EquivalentOver

variable {C D S : SSet.{u}} {p : C ⟶ S} {q : D ⟶ S}

/-- The value at a vertex of `C` of the maps over the base, in the fibre there. -/
def valueAt (p : C ⟶ S) (q : D ⟶ S) (k : C _⦋0⦌) :
    mapOver p q ⟶ (fibre q (p.app _ k) : SSet.{u}) :=
  Subcomplex.lift (lift (SSet.const k) (𝟙 _) ≫ mapOver.ev p q) (range_le_fibre _ _ _ (by
    rw [Category.assoc, mapOver.ev_comp, lift_fst_assoc, const_comp]))

/-- The value at a vertex is the restriction to it. -/
theorem valueAt_app (k : C _⦋0⦌) {n : ℕ} (e : (mapOver p q) _⦋n⦌) :
    ((valueAt p q k).app _ e).1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[n]) ≫ e.1) := by
  have h : lift (SSet.const k) (SSet.yonedaEquiv.symm e) =
      SSet.yonedaEquiv.symm e ≫ lift (SSet.const k) (𝟙 (mapOver p q)) := by
    rw [comp_lift, comp_const, Category.comp_id]
  rw [← mapOver.whiskerLeft_yonedaEquiv_symm_ev p q e, lift_whiskerLeft_assoc, Category.id_comp, h,
    Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- Two edges of the maps over the base with the same source are transformations with the same
source. -/
theorem ι₀_comp_edge {x y z : (mapOver p q) _⦋0⦌} (e : Edge x y) (f : Edge x z) :
    ι₀ ≫ e.edge.1 = ι₀ ≫ f.edge.1 := by
  have h : C ◁ stdSimplex.δ 1 ≫ e.edge.1 = C ◁ stdSimplex.δ 1 ≫ f.edge.1 :=
    (congrArg Subtype.val e.src_eq).trans (congrArg Subtype.val f.src_eq).symm
  rw [FurtherTheory.whiskerLeft_δ_one, Category.assoc, Category.assoc] at h
  have : Epi (fst C Δ[0]) :=
    epi_of_epi_fac (lift_fst (𝟙 C) (SSet.stdSimplex.isTerminalObj₀.from C))
  exact (cancel_epi _).1 h

/-- A transformation over the base whose values are invertible has a left inverse, whose values are
again invertible. -/
theorem exists_leftInverse [InnerFibration q] {x y : (mapOver p q) _⦋0⦌} (e : Edge x y)
    (he : ∀ k, (fibre q (p.app _ k) : SSet.{u}).IsInvertibleEdge ((valueAt p q k).app _ e.edge)) :
    ∃ g : Edge y x, Nonempty (Edge.CompStruct e g (Edge.id x)) ∧
      ∀ k, (fibre q (p.app _ k) : SSet.{u}).IsInvertibleEdge ((valueAt p q k).app _ g.edge) := by
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := exists_prism_of_invertible q p e.edge.1 (Edge.id x).edge.1
    (ι₀_comp_edge _ _) e.edge.2 (Edge.id x).edge.2 fun k => ⟨_, valueAt_app k e.edge, he k⟩
  let s : (mapOver p q) _⦋2⦌ := ⟨σ, hσ⟩
  have h₂ : (mapOver p q).δ 2 s = e.edge := Subtype.ext hσ₂
  have h₁ : (mapOver p q).δ 1 s = (Edge.id x).edge := Subtype.ext hσ₁
  let g : Edge y x := Edge.mk ((mapOver p q).δ 0 s)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) s).symm.trans
      ((congrArg ((mapOver p q).δ 0) h₂).trans e.tgt_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) s).trans
      ((congrArg ((mapOver p q).δ 0) h₁).trans (Edge.id x).tgt_eq))
  let c : Edge.CompStruct e g (Edge.id x) := Edge.CompStruct.mk s h₂ rfl h₁
  refine ⟨g, ⟨c⟩, fun k => ?_⟩
  have := quasicategory_fibre q (p.app _ k)
  have hc := Truncated.HomotopyCategory.homMk_comp_homMk (c.map (valueAt p q k)).toTruncated
  have h₁ := (SSet.isInvertibleEdge_iff_isIso_homMk (e.map (valueAt p q k))).1 (he k)
  have h₂ :
      IsIso (Truncated.HomotopyCategory.homMk ((Edge.id x).map (valueAt p q k)).toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1
      (LocalizationExistence.isInvertibleEdge_app (valueAt p q k)
        ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩)
  rw [← hc] at h₂
  exact (SSet.isInvertibleEdge_iff_isIso_homMk (g.map (valueAt p q k))).2
    (IsIso.of_isIso_comp_left (Truncated.HomotopyCategory.homMk (e.map _).toTruncated) _)

/-- **The pointwise criterion.**  For an inner fibration `q : D ⟶ S`, with no condition on `S`, an
edge of the infinity-category of maps over `S` is invertible exactly when its value at every vertex
is invertible in the fibre there. -/
theorem isInvertibleEdge_mapOver_iff [InnerFibration q] {x y : (mapOver p q) _⦋0⦌} (e : Edge x y) :
    (mapOver p q).IsInvertibleEdge e.edge ↔
      ∀ k, (fibre q (p.app _ k) : SSet.{u}).IsInvertibleEdge ((valueAt p q k).app _ e.edge) := by
  refine ⟨fun h k => LocalizationExistence.isInvertibleEdge_app _ h, fun h => ?_⟩
  have := FurtherTheory.quasicategory_mapOver p q
  obtain ⟨g, ⟨c⟩, hg⟩ := exists_leftInverse e h
  obtain ⟨l, ⟨d⟩, -⟩ := exists_leftInverse g hg
  have hc := (Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  have hd := (Truncated.HomotopyCategory.homMk_comp_homMk d.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  have he : Truncated.HomotopyCategory.homMk l.toTruncated =
      Truncated.HomotopyCategory.homMk e.toTruncated := by
    rw [← Category.comp_id (Truncated.HomotopyCategory.homMk e.toTruncated), ← hd, reassoc_of% hc]
  exact (SSet.isInvertibleEdge_iff_isIso_homMk e).2 ⟨_, hc, he ▸ hd⟩

/-- Two maps over the base of an inner fibration are naturally equivalent over the base exactly
when they are joined by an invertible edge of the infinity-category of maps over the base. -/
theorem areNaturallyEquivalentOver_iff_exists_edge [InnerFibration q] {F G : C ⟶ D}
    (hF : F ≫ q = p) (hG : G ≫ q = p) :
    AreNaturallyEquivalentOver q F G ↔
      ∃ e : Edge (vertexOfMap F hF) (vertexOfMap G hG), IsInvertibleEdge e := by
  have := FurtherTheory.quasicategory_mapOver p q
  obtain rfl := hF
  refine ⟨fun ⟨_, h, h₀, h₁, hq, hh⟩ => ?_, fun ⟨e, he⟩ => ?_⟩
  · let e : Edge (vertexOfMap F rfl) (vertexOfMap G hG) := Edge.mk ⟨h, hq⟩
      (Subtype.ext (by
        change (C ◁ stdSimplex.δ 1) ≫ h = fst _ _ ≫ F
        rw [FurtherTheory.whiskerLeft_δ_one, Category.assoc, h₀]))
      (Subtype.ext (by
        change (C ◁ stdSimplex.δ 0) ≫ h = fst _ _ ≫ G
        rw [FurtherTheory.whiskerLeft_δ_zero, Category.assoc, h₁]))
    refine ⟨e, (isInvertibleEdge_iff_edge e).2 ((isInvertibleEdge_mapOver_iff e).2 fun k => ?_)⟩
    obtain ⟨f, hf, hi⟩ := hh k
    have := quasicategory_fibre q ((F ≫ q).app _ k)
    rw [show (valueAt (F ≫ q) q k).app _ e.edge = f from
      Subtype.ext ((valueAt_app k e.edge).trans hf.symm)]
    exact (isInvertibleEdge_iff_edge (Edge.mk' f)).1 hi
  · refine ⟨inferInstance, e.edge.1, (FurtherTheory.ι_comp_edge e).1,
      (FurtherTheory.ι_comp_edge e).2, e.edge.2, fun k => ⟨_, valueAt_app k e.edge, ?_⟩⟩
    have := quasicategory_fibre q ((F ≫ q).app _ k)
    exact (isInvertibleEdge_iff_edge _).2
      ((isInvertibleEdge_mapOver_iff e).1 ((isInvertibleEdge_iff_edge e).1 he) k)

end ComparisonTheorems.EquivalentOver
