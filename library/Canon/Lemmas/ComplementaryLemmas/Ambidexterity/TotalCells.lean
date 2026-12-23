import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Comparison
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.FiberAdjunctionExists
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.MateTransport

/-!
# Transports as 2-cells of the pullback of a fibration

Let `q : C ⟶ X` be an inner fibration and `s : B ⟶ X` a map from a quasicategory.  The fibres of
`q` over the images of the vertices of `B` are included in the quasicategory `C ×_X B`, and the
transports along the images of the edges of `B` are 2-cells between these inclusions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComplementaryLemmas

open InfinityCat.TwoCells

variable {C X B : SSet.{u}} (q : C ⟶ X) [InnerFibration q] (s : B ⟶ X)

attribute [local instance] homCategoryQCat

/-- The pullback of an inner fibration to a quasicategory is a quasicategory. -/
theorem quasicategory_pullback [hB : Quasicategory B] : Quasicategory (pullback q s) := by
  have h₁ : innerFibrations (pullback.snd q s) :=
    MorphismProperty.pullback_snd _ _ (mem_innerFibrations q)
  exact (quasicategory_iff_of_isTerminal (pullback.snd q s ≫ stdSimplex.isTerminalObj₀.from _)
    stdSimplex.isTerminalObj₀).2 ⟨innerFibrations.comp_mem _ _ h₁
      ((quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 hB).mem⟩

/-- Whiskering the 2-cell of a homotopy to a composite, with the associator removed. -/
theorem whiskerRight_twoCell_comp_associator {A D E E' : SSet.QCat.{u}} {P : A ⟶ E} {L : A ⟶ D}
    {T : D ⟶ E} (M : E ⟶ E') {a : A.obj ⊗ Δ[1] ⟶ E.obj} (c₀ : ι₀ ≫ a = P.hom)
    (c₁ : ι₁ ≫ a = (L ≫ T).hom) (a₀ : ι₀ ≫ a ≫ M.hom = (P ≫ M).hom)
    (a₁ : ι₁ ≫ a ≫ M.hom = (L ≫ T ≫ M).hom) :
    Bicategory.whiskerRight (twoCell a c₀ c₁) M ≫ (Bicategory.associator L T M).hom =
      twoCell (a ≫ M.hom) a₀ a₁ := by
  exact (congrArg₂ (· ≫ ·) (twoCell_whiskerRight _ c₀ c₁ M a₀ a₁)
    (congrArg Iso.hom (Bicategory.Strict.associator_eqToIso L T M))).trans
    (twoCell_comp_eqToHom _ _ _ (Category.assoc L T M) _)

/-- Whiskering the 2-cell of a homotopy from a composite, with the associator removed. -/
theorem associator_comp_whiskerRight_twoCell {A D E E' : SSet.QCat.{u}} {P : A ⟶ E} {L : A ⟶ D}
    {T : D ⟶ E} (M : E ⟶ E') {a : A.obj ⊗ Δ[1] ⟶ E.obj} (c₀ : ι₀ ≫ a = (L ≫ T).hom)
    (c₁ : ι₁ ≫ a = P.hom) (a₀ : ι₀ ≫ a ≫ M.hom = (L ≫ T ≫ M).hom)
    (a₁ : ι₁ ≫ a ≫ M.hom = (P ≫ M).hom) :
    (Bicategory.associator L T M).inv ≫ Bicategory.whiskerRight (twoCell a c₀ c₁) M =
      twoCell (a ≫ M.hom) a₀ a₁ := by
  exact (congrArg₂ (· ≫ ·) (congrArg Iso.inv (Bicategory.Strict.associator_eqToIso L T M))
    (twoCell_whiskerRight _ c₀ c₁ M a₀ a₁)).trans
    (eqToHom_comp_twoCell _ _ _ (Category.assoc L T M).symm _)

variable {q} in
/-- The adjunction of the functors along an edge transposes the one transport to the other, after
any functor from the part of the fibration over the edge. -/
theorem homEquiv₁_twoCell {x y : X _⦋0⦌} {f : SSet.Edge x y} (F : FiberAdjunction q f)
    {E : SSet.QCat.{u}} (M : overEdgeQCat q f ⟶ E) {S : fiberQCat q x ⟶ E}
    {T : fiberQCat q y ⟶ E} (hS : srcIncl q f ≫ M = S) (hT : tgtIncl q f ≫ M = T)
    {a : fiber q x ⊗ Δ[1] ⟶ E.obj} {b : fiber q y ⊗ Δ[1] ⟶ E.obj}
    (ha : overEdgeLift q f F.pushHomotopy F.pushHomotopy_over ≫ M.hom = a)
    (hb : overEdgeLift q f F.pullHomotopy F.pullHomotopy_over ≫ M.hom = b) (a₀ : ι₀ ≫ a = S.hom)
    (a₁ : ι₁ ≫ a = (F.push ≫ T).hom) (b₀ : ι₀ ≫ b = (F.pull ≫ S).hom) (b₁ : ι₁ ≫ b = T.hom) :
    F.adj.homEquiv₁ (twoCell (f := S) (g := F.push ≫ T) a a₀ a₁) =
      twoCell (f := F.pull ≫ S) (g := T) b b₀ b₁ := by
  subst hS hT ha hb
  have c₀ : ι₀ ≫ overEdgeLift q f F.pushHomotopy F.pushHomotopy_over = (srcIncl q f).hom :=
    (overEdgeLift_zero q f _ _ (𝟙 _) (F.pushHomotopy_zero.trans (Category.id_comp _).symm)).trans
      (Category.id_comp _)
  have c₁ : ι₁ ≫ overEdgeLift q f F.pushHomotopy F.pushHomotopy_over =
    (F.push ≫ tgtIncl q f).hom := overEdgeLift_one q f _ _ F.push.hom F.pushHomotopy_one
  have d₀ : ι₀ ≫ overEdgeLift q f F.pullHomotopy F.pullHomotopy_over =
    (F.pull ≫ srcIncl q f).hom := overEdgeLift_zero q f _ _ F.pull.hom F.pullHomotopy_zero
  have d₁ : ι₁ ≫ overEdgeLift q f F.pullHomotopy F.pullHomotopy_over = (tgtIncl q f).hom :=
    (overEdgeLift_one q f _ _ (𝟙 _) (F.pullHomotopy_one.trans (Category.id_comp _).symm)).trans
      (Category.id_comp _)
  have h₀ := (unit_transport_iff F.adj.unit c₀ c₁ d₀ d₁).1 F.unit_transport
  have h := homEquiv₁_eq_of_unit F.adj h₀
  have h' := homEquiv₁_whiskerRight F.adj
    (twoCell (f := srcIncl q f) (g := F.push ≫ tgtIncl q f) _ c₀ c₁) M
  rw [h] at h'
  have e₁ := whiskerRight_twoCell_comp_associator (P := srcIncl q f) (L := F.push)
    (T := tgtIncl q f) M c₀ c₁ a₀ a₁
  have e₂ := associator_comp_whiskerRight_twoCell (P := tgtIncl q f) (L := F.pull)
    (T := srcIncl q f) M d₀ d₁ b₀ b₁
  exact (congrArg F.adj.homEquiv₁ e₁).symm.trans (h'.trans e₂)

variable [Quasicategory B]

/-- The pullback of an inner fibration to a quasicategory. -/
noncomputable abbrev totalQCat : SSet.QCat.{u} := ⟨pullback q s, quasicategory_pullback q s⟩

variable {q} {x y : X _⦋0⦌} {v v' : B _⦋0⦌}

/-- The inclusion of the fibre over the image of a vertex. -/
noncomputable def fiberIncl (hv : s.app _ v = x) : fiberQCat q x ⟶ totalQCat q s :=
  ObjectProperty.homMk (pullback.lift (pullback.fst _ _) (SSet.const v) (by
    rw [pullback.condition, comp_const, const_comp, hv]))

variable {s} (hv : s.app _ v = x) (hv' : s.app _ v' = y)

/-- The inclusion of a fibre, in `C`. -/
theorem fiberIncl_fst :
    (fiberIncl s hv).hom ≫ pullback.fst q s = (pullback.fst _ _ : fiber q x ⟶ C) :=
  pullback.lift_fst _ _ _

/-- The inclusion of a fibre is constant in `B`. -/
theorem fiberIncl_snd :
    (fiberIncl (q := q) s hv).hom ≫ pullback.snd q s = SSet.const v :=
  pullback.lift_snd _ _ _

variable {K : SSet.{u}} {e : SSet.Edge v v'} {a : K ⊗ Δ[1] ⟶ C}
  (ha : a ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (s.app _ e.edge))

/-- The start of a lifted homotopy. -/
theorem ι₀_liftHomotopy {g : K ⟶ fiber q x} (h : ι₀ ≫ a = g ≫ pullback.fst _ _) :
    ι₀ ≫ liftHomotopy q s e.edge a ha = g ≫ (fiberIncl s hv).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, liftHomotopy, pullback.lift_fst, h, Category.assoc, fiberIncl_fst]
  · rw [Category.assoc, liftHomotopy, pullback.lift_snd, ι₀_snd_edge, Category.assoc,
      fiberIncl_snd, comp_const]

/-- The end of a lifted homotopy. -/
theorem ι₁_liftHomotopy {g : K ⟶ fiber q y} (h : ι₁ ≫ a = g ≫ pullback.fst _ _) :
    ι₁ ≫ liftHomotopy q s e.edge a ha = g ≫ (fiberIncl s hv').hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, liftHomotopy, pullback.lift_fst, h, Category.assoc, fiberIncl_fst]
  · rw [Category.assoc, liftHomotopy, pullback.lift_snd, ι₁_snd_edge, Category.assoc,
      fiberIncl_snd, comp_const]

section Transport

variable {f : SSet.Edge x y} (F : FiberAdjunction q f) (he : s.app _ e.edge = f.edge)

/-- The coCartesian transport as a 2-cell. -/
noncomputable def pushCell : fiberIncl s hv ⟶ F.push ≫ fiberIncl s hv' :=
  twoCell (liftHomotopy q s e.edge F.pushHomotopy (by rw [he]; exact F.pushHomotopy_over))
    ((ι₀_liftHomotopy hv _ (g := 𝟙 _)
      (F.pushHomotopy_zero.trans (Category.id_comp _).symm)).trans (Category.id_comp _))
    (ι₁_liftHomotopy hv' _ F.pushHomotopy_one)

/-- The Cartesian transport as a 2-cell. -/
noncomputable def pullCell : F.pull ≫ fiberIncl s hv ⟶ fiberIncl s hv' :=
  twoCell (liftHomotopy q s e.edge F.pullHomotopy (by rw [he]; exact F.pullHomotopy_over))
    (ι₀_liftHomotopy hv _ F.pullHomotopy_zero)
    ((ι₁_liftHomotopy hv' _ (g := 𝟙 _)
      (F.pullHomotopy_one.trans (Category.id_comp _).symm)).trans (Category.id_comp _))

/-- The adjunction of the functors along an edge transposes the one transport to the other. -/
theorem homEquiv₁_pushCell :
    F.adj.homEquiv₁ (pushCell hv hv' F he) = pullCell hv hv' F he := by
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : overEdge q f ⟶ pullback q s,
      m ≫ pullback.fst q s = pullback.fst _ _ ∧
        m ≫ pullback.snd q s = pullback.snd _ _ ≫ SSet.yonedaEquiv.symm e.edge :=
    ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (by
      rw [pullback.condition, Category.assoc]
      exact congrArg (_ ≫ ·) ((congrArg SSet.yonedaEquiv.symm he.symm).trans
        (yonedaEquiv_symm_comp _ _).symm)), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hm {K : SSet.{u}} (g : K ⊗ Δ[1] ⟶ C) (hg : g ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge) :
      overEdgeLift q f g hg ≫ m = liftHomotopy q s e.edge g (by rw [he]; exact hg) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm₁, overEdgeLift, liftHomotopy, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, hm₂, overEdgeLift, liftHomotopy, pullback.lift_snd,
        pullback.lift_snd_assoc]
  have hS : overEdgeSrc q f ≫ m = (fiberIncl s hv).hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm₁, fiberIncl_fst, overEdgeSrc, pullback.lift_fst]
    · rw [Category.assoc, hm₂, fiberIncl_snd, overEdgeSrc, pullback.lift_snd_assoc,
        ← ι₀_snd_edge (K := fiber q x) e, ← Category.assoc, ι₀_snd]
  have hT : overEdgeTgt q f ≫ m = (fiberIncl s hv').hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm₁, fiberIncl_fst, overEdgeTgt, pullback.lift_fst]
    · rw [Category.assoc, hm₂, fiberIncl_snd, overEdgeTgt, pullback.lift_snd_assoc,
        ← ι₁_snd_edge (K := fiber q y) e, ← Category.assoc, ι₁_snd]
  let M : overEdgeQCat q f ⟶ totalQCat q s := ObjectProperty.homMk m
  exact homEquiv₁_twoCell F M (ObjectProperty.hom_ext _ hS)
    (ObjectProperty.hom_ext _ hT) (hm _ _) (hm _ _) _ _ _ _

end Transport

/-- A composite of homotopies over a 2-simplex gives one of 2-cells. -/
theorem IsCompositeOver.twoCell_comp {A E : SSet.QCat.{u}} {P Q R : A ⟶ E} {S : SSet.{u}}
    {p : E.obj ⟶ S} {t : S _⦋2⦌} {a b c : A.obj ⊗ Δ[1] ⟶ E.obj} (h : IsCompositeOver p t a b c)
    (a₀ : ι₀ ≫ a = P.hom) (a₁ : ι₁ ≫ a = Q.hom) (b₀ : ι₀ ≫ b = Q.hom) (b₁ : ι₁ ≫ b = R.hom)
    (c₀ : ι₀ ≫ c = P.hom) (c₁ : ι₁ ≫ c = R.hom) :
    twoCell a a₀ a₁ ≫ twoCell b b₀ b₁ = twoCell c c₀ c₁ := by
  obtain ⟨σ, -, h₂, h₀, h₁⟩ := h
  exact (twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, h₂, h₀, h₁⟩

omit [InnerFibration q] [Quasicategory B] in
/-- Lifting a homotopy commutes with whiskering. -/
theorem whiskerRight_liftHomotopy {K' : SSet.{u}} (k : K' ⟶ K)
    (ha' : (k ▷ Δ[1] ≫ a) ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (s.app _ e.edge)) :
    k ▷ Δ[1] ≫ liftHomotopy q s e.edge a ha = liftHomotopy q s e.edge (k ▷ Δ[1] ≫ a) ha' := by
  apply pullback.hom_ext
  · rw [Category.assoc, liftHomotopy, liftHomotopy, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, liftHomotopy, liftHomotopy, pullback.lift_snd, pullback.lift_snd,
      whiskerRight_snd_assoc]

section Comparison

variable {z : X _⦋0⦌} {f : SSet.Edge x y} {g : SSet.Edge y z} {h : SSet.Edge x z}
  {τ : SSet.Edge.CompStruct f g h} (F : FiberAdjunction q f) (G : FiberAdjunction q g)
  (H : FiberAdjunction q h) {v'' : B _⦋0⦌} {e₁ : SSet.Edge v v'} {e₂ : SSet.Edge v' v''}
  {e₃ : SSet.Edge v v''} (t : SSet.Edge.CompStruct e₁ e₂ e₃) (ht : s.app _ t.simplex = τ.simplex)
  (he₁ : s.app _ e₁.edge = f.edge) (he₂ : s.app _ e₂.edge = g.edge)
  (he₃ : s.app _ e₃.edge = h.edge) (hv'' : s.app _ v'' = z)

include t ht in
/-- The comparison of a 2-simplex joins the Cartesian transports. -/
theorem IsPullbackComparison.comp_pullCell {φ : H.pull ⟶ G.pull ≫ F.pull}
    (hφ : IsPullbackComparison τ F G H φ) :
    Bicategory.whiskerRight φ (fiberIncl s hv) ≫
      (Bicategory.associator G.pull F.pull (fiberIncl s hv)).hom ≫
      Bicategory.whiskerLeft G.pull (pullCell hv hv' F he₁) ≫ pullCell hv' hv'' G he₂ =
    pullCell hv hv'' H he₃ := by
  obtain ⟨w, c, hw, hc, hH⟩ := hφ
  obtain ⟨w₀, w₁, rfl⟩ := (isHomotopyClass_iff φ w).1 hw
  have hcq : c ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (s.app _ e₃.edge) := by
    rw [he₃, ← show X.δ 1 τ.simplex = h.edge from τ.d₁]
    exact hc.comp_eq.2.2
  have c₀ : ι₀ ≫ c = (G.pull.hom ≫ F.pull.hom) ≫ pullback.fst _ _ := by
    rw [hc.ι₀_comp, ι₀_comp_assoc, ι₀_pullHomotopy, Category.assoc]
  have c₁ : ι₁ ≫ c = 𝟙 _ ≫ pullback.fst _ _ := by
    rw [hc.ι₁_comp, ι₁_pullHomotopy, Category.id_comp]
  have c₀' : ι₀ ≫ liftHomotopy q s e₃.edge c hcq = (G.pull ≫ F.pull ≫ fiberIncl s hv).hom :=
    (ι₀_liftHomotopy hv hcq c₀).trans (Category.assoc _ _ _)
  have c₁' : ι₁ ≫ liftHomotopy q s e₃.edge c hcq = (fiberIncl s hv'').hom :=
    (ι₁_liftHomotopy hv'' hcq c₁).trans (Category.id_comp _)
  let ψ : G.pull ≫ F.pull ≫ fiberIncl s hv ⟶ fiberIncl s hv'' :=
    twoCell (f := G.pull ≫ F.pull ≫ fiberIncl s hv) (g := fiberIncl s hv'') _ c₀' c₁'
  have ha : (G.pull.hom ▷ Δ[1] ≫ F.pullHomotopy) ≫ q =
      snd _ _ ≫ SSet.yonedaEquiv.symm (s.app _ e₁.edge) := by
    rw [Category.assoc, F.pullHomotopy_over, whiskerRight_snd_assoc, he₁]
  have key₁ : Bicategory.whiskerLeft G.pull (pullCell hv hv' F he₁) ≫ pullCell hv' hv'' G he₂ =
      ψ := by
    have a₀ : ι₀ ≫ G.pull.hom ▷ Δ[1] ≫ liftHomotopy q s e₁.edge F.pullHomotopy
        (by rw [he₁]; exact F.pullHomotopy_over) = (G.pull ≫ F.pull ≫ fiberIncl s hv).hom := by
      rw [ι₀_comp_assoc, ι₀_liftHomotopy hv _ (ι₀_pullHomotopy F)]
      rfl
    have a₁ : ι₁ ≫ G.pull.hom ▷ Δ[1] ≫ liftHomotopy q s e₁.edge F.pullHomotopy
        (by rw [he₁]; exact F.pullHomotopy_over) = (G.pull ≫ fiberIncl s hv').hom := by
      rw [ι₁_comp_assoc, ι₁_liftHomotopy hv' _ (g := 𝟙 _)
        ((ι₁_pullHomotopy F).trans (Category.id_comp _).symm), Category.id_comp]
      rfl
    have e₀ : Bicategory.whiskerLeft G.pull (pullCell hv hv' F he₁) = twoCell _ a₀ a₁ :=
      whiskerLeft_twoCell _ _ _ G.pull a₀ a₁
    rw [e₀]
    have hl := IsCompositeOver.liftTo s t.simplex (by rw [ht]; exact hc) t.d₂ t.d₀ t.d₁ ha
      (by rw [he₂]; exact G.pullHomotopy_over) hcq
    rw [← whiskerRight_liftHomotopy (by rw [he₁]; exact F.pullHomotopy_over)] at hl
    exact hl.twoCell_comp _ _ _ _ _ _
  have key₂ : Bicategory.whiskerRight (twoCell w w₀ w₁) (fiberIncl s hv) ≫
      (Bicategory.associator G.pull F.pull (fiberIncl s hv)).hom ≫ ψ = pullCell hv hv'' H he₃ := by
    have a₀ : ι₀ ≫ w ≫ (fiberIncl s hv).hom = (H.pull ≫ fiberIncl s hv).hom := by
      rw [← Category.assoc, w₀]; rfl
    have a₁ : ι₁ ≫ w ≫ (fiberIncl s hv).hom = (G.pull ≫ F.pull ≫ fiberIncl s hv).hom := by
      rw [← Category.assoc, w₁]; rfl
    have e₀ := whiskerRight_twoCell_comp_associator (P := H.pull) (L := G.pull) (T := F.pull)
      (fiberIncl s hv) w₀ w₁ a₀ a₁
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ) e₀).trans ?_)
    have hd : s.app _ (B.σ 0 e₃.edge) = X.σ 0 h.edge := by
      rw [← he₃]; exact σ_naturality_apply s 0 _
    have hw' : (w ≫ pullback.fst _ _) ≫ q =
        snd _ _ ≫ SSet.yonedaEquiv.symm (s.app _ (B.σ 0 v)) := by
      rw [σ_naturality_apply, hv, yonedaEquiv_symm_σ_zero, Category.assoc, pullback.condition,
        comp_const, comp_const, comp_const]
    have hl := IsCompositeOver.liftTo s (B.σ 0 e₃.edge) (by rw [hd]; exact hH)
      ((δ_two_σ_zero e₃.edge).trans (congrArg (B.σ 0) e₃.src_eq)) (δ_zero_σ_zero e₃.edge)
      (δ_one_σ_zero e₃.edge) hw' hcq (by rw [he₃]; exact H.pullHomotopy_over)
    have hi : liftHomotopy q s (B.σ 0 v) (w ≫ pullback.fst _ _) hw' = w ≫ (fiberIncl s hv).hom := by
      apply pullback.hom_ext
      · rw [liftHomotopy, pullback.lift_fst, Category.assoc, fiberIncl_fst]
      · rw [liftHomotopy, pullback.lift_snd, Category.assoc, fiberIncl_snd,
          yonedaEquiv_symm_σ_zero, comp_const, comp_const]
    rw [hi] at hl
    exact hl.twoCell_comp _ _ _ _ _ _
  rw [key₁]
  exact key₂

end Comparison

end ComplementaryLemmas
