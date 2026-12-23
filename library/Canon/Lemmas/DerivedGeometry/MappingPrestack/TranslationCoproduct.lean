import Canon.Lemmas.DerivedGeometry.MappingPrestack.BaseChangedDiagram
import Canon.Lemmas.InfinityCat.ArrowTriangles
import Canon.Lemmas.InfinityCat.PrRLimits.InitialHom

/-!
# Initial triples are coproducts in the homotopy category

A triple over the identity that is initial over its point of `S` is a coproduct of `s` and that
point in the homotopy category: morphisms out of its end are the pairs of morphisms out of `s` and
out of the point.  An edge of triples gives the two squares with the arrows of its ends.

## Main results

* `InfinityCat.LeftLocalization.pointTriples.leftHom`, `pointTriples.rightHom`: the two legs.
* `InfinityCat.LeftLocalization.pointTriples.existsUnique_desc`: the universal property.
* `InfinityCat.LeftLocalization.pointTriples.leftHom_comp`, `pointTriples.rightHom_comp`: the
  squares.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.LeftLocalization.pointTriples

open mappingFibration

variable {S : SSet.{u}} (s : S _⦋0⦌)

/-- The point of a triple over the identity. -/
abbrev point : pointTriples s (Over.mk (𝟙 S)) ⟶ S :=
  base s (Over.mk (𝟙 S))

/-- The arrow out of `s` of a triple. -/
abbrev leftArrow : (pointTriples s (Over.mk (𝟙 S))) ⟶ ((ihom (Δ[1] : SSet.{u})).obj S) :=
  pullback.fst (sliceEnd s) ((outgoingArrows S).obj (Over.mk (𝟙 S))).hom ≫ pullback.snd _ _

/-- The arrow out of the point of a triple. -/
abbrev rightArrow : (pointTriples s (Over.mk (𝟙 S))) ⟶ ((ihom (Δ[1] : SSet.{u})).obj S) :=
  pullback.snd (sliceEnd s) ((outgoingArrows S).obj (Over.mk (𝟙 S))).hom ≫
    pullback.snd (𝟙 S) (arrowSource S)

/-- The first arrow starts at `s`. -/
theorem leftArrow_source : leftArrow s ≫ arrowSource S = SSet.const s := by
  rw [leftArrow, Category.assoc, ← pullback.condition, SSet.comp_const, SSet.comp_const]

/-- The first arrow ends at the end. -/
theorem leftArrow_target : leftArrow s ≫ arrowTarget S = hom s (Over.mk (𝟙 S)) := by
  rw [leftArrow, Category.assoc]
  exact pullback.condition

/-- The second arrow starts at the point. -/
theorem rightArrow_source : rightArrow s ≫ arrowSource S = point s := by
  rw [rightArrow, Category.assoc, ← pullback.condition, Category.comp_id]
  rfl

/-- The second arrow ends at the end. -/
theorem rightArrow_target : rightArrow s ≫ arrowTarget S = hom s (Over.mk (𝟙 S)) :=
  Category.assoc _ _ _

/-- Maps into the triples agree when both arrows and the points do. -/
theorem hom_ext {Z : SSet.{u}} {f g : Z ⟶ (pointTriples s (Over.mk (𝟙 S)))} (hl : f ≫ leftArrow s = g ≫ leftArrow s)
    (hr : f ≫ rightArrow s = g ≫ rightArrow s) : f = g := by
  have hb : f ≫ point s = g ≫ point s := by
    rw [← rightArrow_source, ← Category.assoc, hr, Category.assoc]
  simp only [leftArrow, rightArrow, ← Category.assoc] at hl hr hb
  exact pullback.hom_ext (pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) hl)
    (pullback.hom_ext hb hr)

/-- Vertices of the triples agree when both arrows do. -/
theorem vertex_ext {v w : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌} (hl : (leftArrow s).app _ v = (leftArrow s).app _ w)
    (hr : (rightArrow s).app _ v = (rightArrow s).app _ w) : v = w := by
  refine SSet.yonedaEquiv.symm.injective (hom_ext s ?_ ?_) <;>
    refine SSet.yonedaEquiv.injective ?_ <;>
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The start of the first arrow of a vertex. -/
theorem leftArrow_source_app (v : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌) :
    (SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app _ ((leftArrow s).app _ v) = s :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (leftArrow_source s) _) v).trans
    (SSet.const_app_vertex s v)

/-- The end of the first arrow of a vertex. -/
theorem leftArrow_target_app (v : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌) :
    (SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app _ ((leftArrow s).app _ v) =
      (hom s (Over.mk (𝟙 S))).app _ v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (leftArrow_target s) _) v

/-- The start of the second arrow of a vertex. -/
theorem rightArrow_source_app (v : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌) :
    (SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app _ ((rightArrow s).app _ v) =
      (point s).app _ v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (rightArrow_source s) _) v

/-- The end of the second arrow of a vertex. -/
theorem rightArrow_target_app (v : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌) :
    (SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app _ ((rightArrow s).app _ v) =
      (hom s (Over.mk (𝟙 S))).app _ v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (rightArrow_target s) _) v

/-- The start of the second arrow of an edge. -/
theorem rightArrow_source_edge (e : (pointTriples s (Over.mk (𝟙 S))) _⦋1⦌) :
    (SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app _
        ((rightArrow s).app _ e) = (point s).app _ e :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (rightArrow_source s) _) e

/-- The end of the second arrow of an edge. -/
theorem rightArrow_target_edge (e : (pointTriples s (Over.mk (𝟙 S))) _⦋1⦌) :
    (SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app _
        ((rightArrow s).app _ e) = (hom s (Over.mk (𝟙 S))).app _ e :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (rightArrow_target s) _) e

/-- The leg of a triple out of `s`. -/
abbrev leftHom (v : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌) :
    HomotopyCategory.mk (V := (SSet.truncation 2).obj S) s ⟶
      HomotopyCategory.mk ((hom s (Over.mk (𝟙 S))).app _ v) :=
  homOfArrow ((leftArrow s).app _ v) (leftArrow_source_app s v) (leftArrow_target_app s v)

/-- The leg of a triple out of its point. -/
abbrev rightHom (v : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌) :
    HomotopyCategory.mk (V := (SSet.truncation 2).obj S) ((point s).app _ v) ⟶
      HomotopyCategory.mk ((hom s (Over.mk (𝟙 S))).app _ v) :=
  homOfArrow ((rightArrow s).app _ v) (rightArrow_source_app s v) (rightArrow_target_app s v)

variable [SSet.Quasicategory S]

/-- An edge of triples composes with the legs out of `s`. -/
theorem leftHom_comp {v w : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌} (E : SSet.Edge v w) :
    leftHom s v ≫ HomotopyCategory.homMk (E.map (hom s (Over.mk (𝟙 S)))).toTruncated =
      leftHom s w := by
  refine (homOfArrow_comp_homMk (E.map (leftArrow s)) (leftArrow_source_app s v)
    (leftArrow_target_app s v) (leftArrow_source_app s w)
    (leftArrow_target_app s w) (SSet.Edge.id s) (E.map (hom s (Over.mk (𝟙 S)))) ?_ ?_).trans ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (leftArrow_source s) _) E.edge).trans
      (SSet.const_app_edge s E.edge)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (leftArrow_target s) _) E.edge
  · exact (congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)

/-- An edge of triples makes a square with the legs out of the points. -/
theorem rightHom_comp {v w : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌} (E : SSet.Edge v w) :
    rightHom s v ≫ HomotopyCategory.homMk (E.map (hom s (Over.mk (𝟙 S)))).toTruncated =
      HomotopyCategory.homMk (E.map (point s)).toTruncated ≫ rightHom s w :=
  homOfArrow_comp_homMk (E.map (rightArrow s)) (rightArrow_source_app s v)
    (rightArrow_target_app s v) (rightArrow_source_app s w) (rightArrow_target_app s w)
    (E.map (point s)) (E.map (hom s (Over.mk (𝟙 S))))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (rightArrow_source s) _) E.edge)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (rightArrow_target s) _) E.edge)

omit [SSet.Quasicategory S] in
/-- Every pair of arrows with a common end is a triple. -/
theorem exists_vertex {y : S _⦋0⦌} (α β : (((ihom (Δ[1] : SSet.{u})).obj S) : SSet.{u}) _⦋0⦌)
    (hα : (SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app _ α = s)
    (hα' : (SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app _ α = y)
    (hβ' : (SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app _ β = y) :
    ∃ v : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌, (leftArrow s).app _ v = α ∧ (rightArrow s).app _ v = β := by
  let w : (Δ[0] : SSet.{u}) ⟶ slice s := pullback.lift (𝟙 _) (SSet.const α) (by
    rw [SSet.comp_const, SSet.const_comp]
    exact congrArg SSet.const hα.symm)
  let r : (Δ[0] : SSet.{u}) ⟶ ((outgoingArrows S).obj (Over.mk (𝟙 S))).left :=
    pullback.lift (SSet.const β ≫ arrowSource S) (SSet.const β) (Category.comp_id _)
  let m : (Δ[0] : SSet.{u}) ⟶ (pointTriples s (Over.mk (𝟙 S))) := pullback.lift w r (by
    refine Eq.trans (b := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ S)) ?_ ?_
    · exact (pullback.lift_snd_assoc _ _ _ _).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const hα'))
    · exact ((pullback.lift_snd_assoc _ _ _ _).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const hβ'))).symm)
  refine ⟨SSet.yonedaEquiv m, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp]
    refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv_const α)
    exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  · rw [← SSet.yonedaEquiv_comp]
    refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv_const β)
    exact (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)

/-- Two triples over one point whose legs agree along an edge of their ends are the ends of an
edge of triples over that edge. -/
theorem exists_edge_over_point {v w : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌}
    (hb : (point s).app _ w = (point s).app _ v)
    (h : SSet.Edge ((hom s (Over.mk (𝟙 S))).app _ v) ((hom s (Over.mk (𝟙 S))).app _ w))
    (hl : leftHom s v ≫ HomotopyCategory.homMk h.toTruncated = leftHom s w)
    (hr : rightHom s v ≫ HomotopyCategory.homMk h.toTruncated =
      homOfArrow ((rightArrow s).app _ w) ((rightArrow_source_app s w).trans hb)
        (rightArrow_target_app s w)) :
    ∃ E : SSet.Edge v w,
      (point s).app _ E.edge = S.σ 0 ((point s).app _ v) ∧
      (hom s (Over.mk (𝟙 S))).app _ E.edge = h.edge := by
  obtain ⟨L, hL₀, hL₁⟩ := exists_arrows_edge _ _ _ _ h hl
  obtain ⟨R, hR₀, hR₁⟩ := exists_arrows_edge _ _ _ _ h hr
  let l : (Δ[1] : SSet.{u}) ⟶ slice s := pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
    (SSet.yonedaEquiv.symm L.edge) (SSet.yonedaEquiv.injective (by
      rw [SSet.comp_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (InfinityCat.const_app_edge s (SSet.yonedaEquiv (𝟙 _))).trans hL₀.symm))
  let r : (Δ[1] : SSet.{u}) ⟶ ((outgoingArrows S).obj (Over.mk (𝟙 S))).left :=
    pullback.lift (SSet.yonedaEquiv.symm R.edge ≫ arrowSource S) (SSet.yonedaEquiv.symm R.edge)
      (Category.comp_id _)
  let m : (Δ[1] : SSet.{u}) ⟶ (pointTriples s (Over.mk (𝟙 S))) := pullback.lift l r (by
    refine ((pullback.lift_snd_assoc _ _ _ _).trans (Eq.trans ?_
      (pullback.lift_snd_assoc _ _ _ _).symm))
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact hL₁.trans hR₁.symm)
  have hml : m ≫ leftArrow s = SSet.yonedaEquiv.symm L.edge :=
    (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  have hmr : m ≫ rightArrow s = SSet.yonedaEquiv.symm R.edge :=
    (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  have hl' : (leftArrow s).app _ (SSet.yonedaEquiv m) = L.edge := by
    rw [← SSet.yonedaEquiv_comp, hml, Equiv.apply_symm_apply]
  have hr' : (rightArrow s).app _ (SSet.yonedaEquiv m) = R.edge := by
    rw [← SSet.yonedaEquiv_comp, hmr, Equiv.apply_symm_apply]
  refine ⟨SSet.Edge.mk (SSet.yonedaEquiv m) ?_ ?_, ?_, ?_⟩
  · refine vertex_ext s ?_ ?_ <;> rw [SSet.δ_naturality_apply]
    exacts [(congrArg _ hl').trans L.src_eq, (congrArg _ hr').trans R.src_eq]
  · refine vertex_ext s ?_ ?_ <;> rw [SSet.δ_naturality_apply]
    exacts [(congrArg _ hl').trans L.tgt_eq, (congrArg _ hr').trans R.tgt_eq]
  · exact (rightArrow_source_edge s (SSet.yonedaEquiv m)).symm.trans
      ((congrArg ((SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app _) hr').trans
        hR₀)
  · exact (rightArrow_target_edge s (SSet.yonedaEquiv m)).symm.trans
      ((congrArg ((SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app _) hr').trans
        hR₁)

/-- **Initial triples are coproducts in the homotopy category.** -/
theorem existsUnique_desc {v : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌} (hv : IsInitialOver (point s) v)
    {y : S _⦋0⦌} (f : HomotopyCategory.mk (V := (SSet.truncation 2).obj S) s ⟶
      HomotopyCategory.mk y)
    (g : HomotopyCategory.mk (V := (SSet.truncation 2).obj S)
      ((point s).app _ v) ⟶ HomotopyCategory.mk y) :
    ∃! u : HomotopyCategory.mk (V := (SSet.truncation 2).obj S) ((hom s (Over.mk (𝟙 S))).app _ v) ⟶ HomotopyCategory.mk y,
      leftHom s v ≫ u = f ∧ rightHom s v ≫ u = g := by
  obtain ⟨f₁, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨g₁, rfl⟩ := TwoCells.exists_homMk_eq g
  obtain ⟨α, hα, hα', hαe⟩ := exists_arrow_eq f₁
  obtain ⟨β, hβ, hβ', hβe⟩ := exists_arrow_eq g₁
  obtain ⟨w, hwα, hwβ⟩ := exists_vertex s α β hα hα' hβ'
  subst hwα hwβ
  obtain rfl : (hom s (Over.mk (𝟙 S))).app _ w = y := (leftArrow_target_app s w).symm.trans hα'
  have hb : (point s).app _ w = (point s).app _ v :=
    (rightArrow_source_app s w).symm.trans hβ
  have hwl : leftHom s w = HomotopyCategory.homMk f₁.toTruncated :=
    homOfArrow_eq_homMk _ _ _ f₁ hαe
  have hwr : homOfArrow ((rightArrow s).app _ w) hβ (rightArrow_target_app s w) =
      HomotopyCategory.homMk g₁.toTruncated :=
    homOfArrow_eq_homMk _ _ _ g₁ hβe
  obtain ⟨E, hE⟩ := hv.exists_edge_lift ((SSet.Edge.id _).ofEq rfl hb.symm)
  refine ⟨HomotopyCategory.homMk (E.map (hom s (Over.mk (𝟙 S)))).toTruncated, ⟨?_, ?_⟩, ?_⟩
  · exact (leftHom_comp s E).trans hwl
  · refine (homOfArrow_comp_homMk (E.map (rightArrow s)) (rightArrow_source_app s v)
      (rightArrow_target_app s v) hβ (rightArrow_target_app s w) (SSet.Edge.id _)
      (E.map (hom s (Over.mk (𝟙 S))))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (rightArrow_source s) _) E.edge).trans hE)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (rightArrow_target s) _) E.edge)).trans ?_
    exact (congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans ((Category.id_comp _).trans hwr)
  · rintro u ⟨hu₁, hu₂⟩
    obtain ⟨h, rfl⟩ := TwoCells.exists_homMk_eq u
    obtain ⟨E', hE'₀, hE'₁⟩ := exists_edge_over_point s hb h (hu₁.trans hwl.symm)
      (hu₂.trans hwr.symm)
    obtain ⟨t⟩ : Nonempty (SSet.Edge.CompStruct E' (SSet.Edge.id w) E) := by
      refine hv.nonempty_compStruct E' (SSet.Edge.id w) E (SSet.Edge.CompStruct.ofEq
        (SSet.Edge.CompStruct.idCompId ((point s).app _ v)) ?_ ?_ ?_)
      · exact hE'₀.symm
      · exact ((SSet.σ_naturality_apply (point s) 0 w).trans
          (congrArg (S.σ 0) hb)).symm
      · exact hE.symm
    have ht := HomotopyCategory.homMk_comp_homMk
      (t.map (hom s (Over.mk (𝟙 S)))).toTruncated
    rw [SSet.Edge.map_id] at ht
    refine Eq.trans ?_ ht
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).symm
    exact (congrArg (fun d => HomotopyCategory.homMk d) (SSet.Truncated.Edge.ext hE'₁.symm)).trans
      (Category.comp_id _).symm

end InfinityCat.LeftLocalization.pointTriples
