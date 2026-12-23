import Canon.InfinityCat.AdjointableFamily
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.Descent.TransportComposite
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Compatible transformations exist

For a coCartesian fibration over the nerve of a category, the two composites of transports around a
commutative square are joined by an invertible transformation that is compatible with the
coCartesian transformations.

## Main results

* `ComplementaryLemmas.exists_isCompatibleTransformation`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComplementaryLemmas

/-- Two homotopies with coCartesian components over one homotopy of the base, with one start, are
two sides of a prism whose third side is an invertible homotopy over a constant one. -/
theorem exists_prism_between_ends {X S K : SSet.{u}} {p : X ⟶ S} [Quasicategory S]
    (hp : IsCoCartesianFibration p) {h h' : K ⊗ Δ[1] ⟶ X} (hhp : h' ≫ p = h ≫ p)
    (h₀ : ι₀ ≫ h' = ι₀ ≫ h)
    (hh : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)))
    (hh' : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h'))) :
    ∃ (c : K ⊗ Δ[1] ⟶ X) (σ : K ⊗ Δ[2] ⟶ X), (K ◁ stdSimplex.δ 2) ≫ σ = h ∧
      (K ◁ stdSimplex.δ 0) ≫ σ = c ∧ (K ◁ stdSimplex.δ 1) ≫ σ = h' ∧ ι₀ ≫ c = ι₁ ≫ h ∧
      ι₁ ≫ c = ι₁ ≫ h' ∧ c ≫ p = fst _ _ ≫ ι₁ ≫ h ≫ p ∧ IsInvertibleTransformation c := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨c, L, ⟨hL₀, hL, hL', hcL⟩, c₀, c₁, cp, hc⟩ :=
    hp.exists_homotopy_between_ends h h' hhp h₀ hh hh'
  have e := MapEdge.cls_square ((β_ K Δ[1]).hom ▷ Δ[1] ≫ L) (fst _ _ ≫ ι₀ ≫ h) h' h c
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) h₀ rfl rfl rfl c₀ c₁ ?_ ?_ ?_ ?_
  · obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff h c h' rfl rfl c₀ c₁ _ _).1
      (e.symm.trans ((congrArg (· ≫ _) (MapEdge.cls_fst _ _ _)).trans (Category.id_comp _)))
    exact ⟨c, σ, h₂, h₀, h₁, c₀, c₁, cp, hc⟩
  · rw [ι₀_comp_assoc, hL₀, ← Category.assoc, braiding_hom_snd]
  · rw [← comp_whiskerRight_assoc, ← hL']
    exact congrArg (· ▷ Δ[1] ≫ L) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · rw [← comp_whiskerRight_assoc, ← hL]
    exact congrArg (· ▷ Δ[1] ≫ L) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · rw [ι₁_comp_assoc, hcL]

/-- A homotopy in a fibre is invertible when it is invertible in the total space. -/
theorem isInvertibleTransformation_of_comp_fibre_ι {X S K : SSet.{u}} {p : X ⟶ S}
    [InnerFibration p] {s : S _⦋0⦌} {m : K ⊗ Δ[1] ⟶ (fibre p s : SSet.{u})}
    (h : IsInvertibleTransformation (m ≫ (fibre p s).ι)) : IsInvertibleTransformation m := by
  intro k
  obtain ⟨c, hc, hi⟩ := exists_invertible_fibre_edge (q := p) (s := s) (h k) (by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]
    exact congrArg (fun a => S.map (Quiver.Hom.op a) s) (Subsingleton.elim _ _))
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' c) (Subtype.ext
    (hc.trans (SSet.yonedaEquiv_comp (lift (SSet.const k) (𝟙 Δ[1]) ≫ m) (fibre p s).ι))) hi

attribute [local instance] TwoCells.homCategoryQCat

variable {P : Type u} [Category.{v} P] {X : SSet.{max u v}} {p : X ⟶ nerve P} [InnerFibration p]

/-- Two coCartesian transformations over one morphism, from the inclusion of a fibre, differ by an
invertible transformation of their ends. -/
theorem exists_twoCell_comparison (hp : IsCoCartesianFibration p) {a b : P} {f : a ⟶ b}
    {F W : fibreQCat p a ⟶ fibreQCat p b} {h h' : (fibreQCat p a).obj ⊗ Δ[1] ⟶ (totalQCat p).obj}
    (hh : IsCoCartesianTransformation p (nerve.edgeMk f).edge h)
    (hh' : IsCoCartesianTransformation p (nerve.edgeMk f).edge h')
    (h₀ : ι₀ ≫ h = (fibreInclusion p a).hom) (h₁ : ι₁ ≫ h = (F ≫ fibreInclusion p b).hom)
    (h₀' : ι₀ ≫ h' = (fibreInclusion p a).hom) (h₁' : ι₁ ≫ h' = (W ≫ fibreInclusion p b).hom) :
    ∃ α : F ≅ W, TwoCells.twoCell h h₀ h₁ ≫ Bicategory.whiskerRight α.hom (fibreInclusion p b) =
      TwoCells.twoCell h' h₀' h₁' := by
  obtain ⟨c, σ, h₂, hσ₀, hσ₁, c₀, c₁, cp, hc⟩ := exists_prism_between_ends hp
    (hh'.1.trans hh.1.symm) (h₀'.trans h₀.symm) hh.2 hh'.2
  have hcp : c ≫ p = SSet.const (nerveEquiv.symm b) := by
    refine cp.trans ((congrArg (fst _ _ ≫ ι₁ ≫ ·) hh.1).trans ?_)
    rw [ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq]
    exact comp_const _ _
  let m : (fibreQCat p a).obj ⊗ Δ[1] ⟶ (fibreQCat p b).obj :=
    Subcomplex.lift c (range_le_fibre p _ _ hcp)
  have hm : m ≫ (fibreInclusion p b).hom = c := Subcomplex.lift_ι _ _
  have hmono : Mono (fibreInclusion p b).hom :=
    inferInstanceAs (Mono (fibre p (nerveEquiv.symm b)).ι)
  have m₀ : ι₀ ≫ m = F.hom := (cancel_mono (fibreInclusion p b).hom).1
    ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hm).trans (c₀.trans h₁)))
  have m₁ : ι₁ ≫ m = W.hom := (cancel_mono (fibreInclusion p b).hom).1
    ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hm).trans (c₁.trans h₁')))
  have : IsIso (TwoCells.twoCell m m₀ m₁) := TwoCells.isIso_twoCell m m₀ m₁
    (isInvertibleTransformation_of_comp_fibre_ι (hm ▸ hc))
  refine ⟨asIso (TwoCells.twoCell m m₀ m₁), ?_⟩
  refine (congrArg (TwoCells.twoCell h h₀ h₁ ≫ ·) (TwoCells.twoCell_whiskerRight m m₀ m₁
    (fibreInclusion p b) ((congrArg (ι₀ ≫ ·) hm).trans (c₀.trans h₁))
    ((congrArg (ι₁ ≫ ·) hm).trans (c₁.trans h₁')))).trans ?_
  exact (TwoCells.twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, h₂, hσ₀.trans hm.symm, hσ₁⟩

omit [InnerFibration p] in
/-- A coCartesian transformation restricts along a map. -/
theorem isCoCartesianTransformation_whiskerRight {K K' : SSet.{max u v}} (φ : K ⟶ K')
    {e : (nerve P) _⦋1⦌} {h : K' ⊗ Δ[1] ⟶ X} (hh : IsCoCartesianTransformation p e h) :
    IsCoCartesianTransformation p e ((φ ▷ Δ[1]) ≫ h) :=
  ⟨by rw [Category.assoc, hh.1, whiskerRight_snd_assoc], fun x => by
    rw [lift_whiskerRight_assoc, const_comp]
    exact hh.2 _⟩

omit [InnerFibration p] in
/-- Composable coCartesian transformations are two sides of a prism whose third side is one over the
composite morphism. -/
theorem exists_prism_isCoCartesian (hp : InnerFibration p) {K : SSet.{max u v}} {a b c : P}
    {f : a ⟶ b}
    {g : b ⟶ c} {h k : K ⊗ Δ[1] ⟶ X} (hh : IsCoCartesianTransformation p (nerve.edgeMk f).edge h)
    (hk : IsCoCartesianTransformation p (nerve.edgeMk g).edge k) (hhk : ι₁ ≫ h = ι₀ ≫ k) :
    ∃ σ : K ⊗ Δ[2] ⟶ X, (K ◁ stdSimplex.δ 2) ≫ σ = h ∧ (K ◁ stdSimplex.δ 0) ≫ σ = k ∧
      ι₀ ≫ (K ◁ stdSimplex.δ 1) ≫ σ = ι₀ ≫ h ∧ ι₁ ≫ (K ◁ stdSimplex.δ 1) ≫ σ = ι₁ ≫ k ∧
      IsCoCartesianTransformation p (nerve.edgeMk (f ≫ g)).edge ((K ◁ stdSimplex.δ 1) ≫ σ) := by
  let π₂ : Δ[2] ⟶ nerve P :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₂ f g : (nerve P) _⦋2⦌)
  have hπ : stdSimplex.δ 2 ≫ π₂ = SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ∧
      stdSimplex.δ 0 ≫ π₂ = SSet.yonedaEquiv.symm (nerve.edgeMk g).edge ∧
      stdSimplex.δ 1 ≫ π₂ = SSet.yonedaEquiv.symm (nerve.edgeMk (f ≫ g)).edge :=
    ⟨(stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve P) _ _).trans
        (congrArg SSet.yonedaEquiv.symm (nerve.δ₂_mk₂_eq f g)),
      (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve P) _ _).trans
        (congrArg SSet.yonedaEquiv.symm (nerve.δ₀_mk₂_eq f g)),
      (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve P) _ _).trans
        (congrArg SSet.yonedaEquiv.symm (nerve.δ₁_mk₂_eq f g))⟩
  obtain ⟨σ, hσ₂, hσ₀, hσp⟩ := exists_prism_over (q := p) h k hhk (snd _ _ ≫ π₂)
    (by rw [whiskerLeft_snd_assoc, hπ.1, hh.1]) (by rw [whiskerLeft_snd_assoc, hπ.2.1, hk.1])
  have e₀ : (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ K ◁ stdSimplex.δ (1 : Fin 3) = ι₀ ≫ K ◁ stdSimplex.δ 2 :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      ext d x
      exact SSet.stdSimplex.ext _ _ fun _ => rfl)
  have e₁ : (ι₁ : K ⟶ K ⊗ Δ[1]) ≫ K ◁ stdSimplex.δ (1 : Fin 3) = ι₁ ≫ K ◁ stdSimplex.δ 0 :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      ext d x
      exact SSet.stdSimplex.ext _ _ fun _ => rfl)
  refine ⟨σ, hσ₂, hσ₀, by rw [reassoc_of% e₀, hσ₂], by rw [reassoc_of% e₁, hσ₀], ?_, fun x => ?_⟩
  · rw [Category.assoc, hσp, whiskerLeft_snd_assoc, hπ.2.2]
  · let T : X _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3,
        X.δ i T = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) :=
      fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ x i), stdSimplex.yonedaEquiv_δ_comp]
    rw [← face]
    refine IsCoCartesianEdge.long_of_triangle hp T ?_ ?_
    · rw [face, hσ₂]
      exact hh.2 x
    · rw [face, hσ₀]
      exact hk.2 x

/-- The composite of the transformations of two transports is the class of a coCartesian
transformation over the composite morphism. -/
theorem exists_twoCell_composite (hp : IsCoCartesianFibration p) {a b c : P} {f : a ⟶ b}
    {g : b ⟶ c} (t : Transport p f) (s : Transport p g) :
    ∃ (h : (fibreQCat p a).obj ⊗ Δ[1] ⟶ (totalQCat p).obj)
      (h₀ : ι₀ ≫ h = (fibreInclusion p a).hom)
      (h₁ : ι₁ ≫ h = ((t.functor ≫ s.functor) ≫ fibreInclusion p c).hom),
      IsCoCartesianTransformation p (nerve.edgeMk (f ≫ g)).edge h ∧
        t.cell ≫ Bicategory.whiskerLeft t.functor s.cell ≫ (Bicategory.associator _ _ _).inv =
          TwoCells.twoCell h h₀ h₁ := by
  have hF : ι₁ ≫ t.homotopy = ι₀ ≫ (t.functor.hom ▷ Δ[1]) ≫ s.homotopy :=
    t.ι₁_homotopy.trans ((congrArg (t.functor.hom ≫ ·) s.ι₀_homotopy).symm.trans
      (ι₀_comp_assoc _ _).symm)
  have hs₁ : ι₁ ≫ (t.functor.hom ▷ Δ[1]) ≫ s.homotopy =
      (t.functor ≫ s.functor ≫ fibreInclusion p c).hom :=
    (ι₁_comp_assoc _ _).trans (congrArg (t.functor.hom ≫ ·) s.ι₁_homotopy)
  obtain ⟨σ, h₂, h₀, e₀, e₁, hσ⟩ := exists_prism_isCoCartesian hp.1 t.isCoCartesian
    (isCoCartesianTransformation_whiskerRight t.functor.hom s.isCoCartesian) hF
  refine ⟨_, e₀.trans t.ι₀_homotopy, e₁.trans hs₁, hσ, ?_⟩
  refine (congrArg (fun z => t.cell ≫ z ≫ (Bicategory.associator _ _ _).inv)
    (TwoCells.whiskerLeft_twoCell s.homotopy s.ι₀_homotopy s.ι₁_homotopy t.functor
      (hF.symm.trans t.ι₁_homotopy) hs₁)).trans ?_
  refine (congrArg (t.cell ≫ ·) ((congrArg (_ ≫ ·) (congrArg Iso.inv
    (Bicategory.Strict.associator_eqToIso t.functor s.functor (fibreInclusion p c)))).trans
      (TwoCells.twoCell_comp_eqToHom _ _ _ (Category.assoc _ _ _).symm hs₁))).trans ?_
  exact (TwoCells.twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, h₂, h₀, rfl⟩

/-- **Compatible transformations exist** for commutative squares. -/
theorem exists_isCompatibleTransformation (hp : IsCoCartesianFibration p) {i j k l : P}
    {top : i ⟶ j} {left : i ⟶ k} {right : j ⟶ l} {bottom : k ⟶ l}
    (w : top ≫ right = left ≫ bottom) (G : Transport p top) (U : Transport p left)
    (V : Transport p right) (G' : Transport p bottom) :
    ∃ α : G.functor ≫ V.functor ≅ U.functor ≫ G'.functor,
      IsCompatibleTransformation G U V G' α := by
  obtain ⟨h, h₀, h₁, hh, e⟩ := exists_twoCell_composite hp G V
  obtain ⟨h', h₀', h₁', hh', e'⟩ := exists_twoCell_composite hp U G'
  obtain ⟨α, hα⟩ := exists_twoCell_comparison hp (w ▸ hh) hh' h₀ h₁ h₀' h₁'
  refine ⟨α, Eq.trans ?_ (hα.trans e'.symm)⟩
  refine Eq.trans ?_ (congrArg (· ≫ Bicategory.whiskerRight α.hom (fibreInclusion p l)) e)
  exact (congrArg (G.cell ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

end ComplementaryLemmas
