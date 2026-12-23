/-
Right adjoints among selected cells of a part.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.LabelPurity
import Canon.FusionFieldTheory.Proofs.Boundary.PureAdjoints
import Canon.FusionFieldTheory.Proofs.Extension.LabelCells
import Canon.FusionFieldTheory.Proofs.Extension.LabelComposites
import Canon.FusionFieldTheory.Proofs.Extension.ModelArrows
import Canon.FusionFieldTheory.Proofs.Extension.ModelTransfer
import Canon.FusionFieldTheory.Proofs.Powers.CirclePart

/-!
# The class of the upper side

Let the cells `Kd` and `Kb` of the fibrant model of a part be the images of arrows `d` and `b`
between 1-morphisms, moved by isomorphisms of the ends. If `Kd ≫ Kb` is an identity and both are
pure for the relation of having two different arrows, then `d` and `b` are pure and compose to an
identity; so by `FusionFieldTheory.Boundary.homMk_eq_of_pure_part` every right adjoint of `d` has
the class of `b`.

## Main results

* `FusionFieldTheory.Extension.exists_labelFunctor_faithful`: faithful functors of labels.
* `FusionFieldTheory.Extension.isPure_and_comp_eq_id_of_cells`: **pure sides.**
* `FusionFieldTheory.Extension.pure_of_unit_counit`: **sides over a unit and a counit.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open FusionFieldTheory.Dualizable (arr HasEdgesIn EdgeClasses separableEdges)
open TensorCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)
  {x y : (D.obj oneLabel).Obj}

include hD in
/-- **Labels are faithful on classes of 2-morphisms.** -/
theorem exists_labelFunctor_faithful
    {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {a b : LabelBicat hC oneLabel}
    (ha : a.mark = labelMark x) (hb : b.mark = labelMark y) :
    ∃ Ψ : hoCat ((D.obj oneLabel).homSpace x y) ⥤ (a ⟶ b), Ψ.Full ∧ Ψ.Faithful ∧
      (∀ u, (Ψ.obj (hoCat.mk u)).edge = labelEdge D u) ∧
      ∀ {u v} (P : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj),
        cellArrowOf hC (Ψ.map (hoCat.homMk P)) = labelArrow D (appendObj ⦋0⦌ _ P) := by
  obtain ⟨Ψ, hfull, he, hm⟩ := exists_labelFunctor hD ha hb
  refine ⟨Ψ, hfull, ⟨fun {p q φ φ'} e => ?_⟩, he, hm⟩
  obtain ⟨u, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨v, rfl⟩ := hoCat.mk_bijective.2 q
  have hH := isCompleteNFoldSegal_homSpace (hD.2 oneLabel) x y
  obtain ⟨P, rfl⟩ := exists_homMk_eq hH φ
  obtain ⟨Q, rfl⟩ := exists_homMk_eq hH φ'
  have h := congrArg (cellArrowOf hC) e
  rw [hm, hm, labelArrow_eq_iff D hD, π₀_mk_appendObj_eq_iff] at h
  exact hoCat.homMk_eq_of_isEquivalentObj
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hH u v) P Q).2 h)

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {Fc : Set (EdgeClasses A)} (hFc : Fc ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn Fc m K z)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D)))}

include P hD hFc hι in
/-- **Pure sides.** Let two pinned cells be the images of `d` and `b` moved by
one pair of isomorphisms of the ends, compose to an identity and be pure: any two cells with two
different arrows from either have two between them. Then `d` and `b` are pure and compose to an
identity. -/
theorem isPure_and_comp_eq_id_of_cells {o : (D.obj oneLabel).Obj}
    {u v : ((D.obj oneLabel).homSpace o o).Obj}
    {d : (((D.obj oneLabel).homSpace o o).homSpace u v).Obj}
    {b : (((D.obj oneLabel).homSpace o o).homSpace v u).Obj}
    {a : LabelBicat hM oneLabel}
    (ha : a.mark = mapPoint (Bridge.cellsMap 1 ((toModel (D ⋙ truncation 2 1)).app oneLabel))
      (labelMark o))
    {F G : a ⟶ a} {U' V' : HoPoint ((isMarked_label hM oneLabel).isPinned.segal 1)}
    (iu : F.point ≅ U') (iv : G.point ≅ V') (x' : U' ⟶ V') (y' : V' ⟶ U')
    (hx : HoPoint.arrow x' = (labelArrow D (appendObj ⦋0⦌ _ d)).map
      ((pinnedMap (Bridge.cellsMap 1 ((toModel (D ⋙ truncation 2 1)).app oneLabel))).app (op ⦋1⦌)))
    (hy : HoPoint.arrow y' = (labelArrow D (appendObj ⦋0⦌ _ b)).map
      ((pinnedMap (Bridge.cellsMap 1 ((toModel (D ⋙ truncation 2 1)).app oneLabel))).app (op ⦋1⦌)))
    {Kd : F ⟶ G} {Kb : G ⟶ F} (hKd : (Kd : F.point ⟶ G.point) = iu.hom ≫ x' ≫ iv.inv)
    (hKb : (Kb : G.point ⟶ F.point) = iv.hom ≫ y' ≫ iu.inv) (hone : Kd ≫ Kb = 𝟙 F)
    (hd : ∀ p q : F ⟶ G,
      HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D)) Kd p →
      HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D)) Kd q →
      HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D)) p q)
    (hb : ∀ p q : G ⟶ F,
      HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D)) Kb p →
      HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D)) Kb q →
      HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D)) p q) :
    Boundary.IsPure (hoCat.mk d) ∧ Boundary.IsPure (hoCat.mk b) ∧
      hoCat.homMk d ≫ hoCat.homMk b = 𝟙 _ := by
  have hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1) :=
    (fixLast_zero D) ▸ isSymmetricMonoidalComplete_fixLast hD ⦋0⦌
  have hA : IsSymmetricMonoidalComplete (arrows D) := isSymmetricMonoidalComplete_fixLast hD ⦋1⦌
  let a₁ : LabelBicat hC oneLabel := ⟨labelMark o⟩
  have ha' : (targetMap hC hM (modelUnit (D ⋙ truncation 2 1)) oneLabel).obj a₁ = a :=
    congrArg MarkedBicat.mk ha.symm
  obtain ⟨L, -, hLf, he, hm⟩ := exists_labelFunctor_faithful hD (a := a₁) (b := a₁) rfl rfl
  obtain ⟨-, hTf⟩ := full_faithful_targetHom
    (isWeakEquivalence_modelUnit (D ⋙ truncation 2 1)) ha' ha'
  let Ψ := L ⋙ targetHom (modelUnit (D ⋙ truncation 2 1)) ha' ha'
  have : Ψ.Faithful := inferInstance
  have hΨ : ∀ {s t} (q : (((D.obj oneLabel).homSpace o o).homSpace s t).Obj),
      cellArrowOf hM (Ψ.map (hoCat.homMk q)) = (labelArrow D (appendObj ⦋0⦌ _ q)).map
        ((pinnedMap (Bridge.cellsMap 1
          ((toModel (D ⋙ truncation 2 1)).app oneLabel))).app (op ⦋1⦌)) := fun q =>
    (cellArrowOf_targetHom _ ha' ha' _).trans (congrArg (fun t => HoArrow.map _ t) (hm q))
  obtain rfl : U' = (Ψ.obj (hoCat.mk u)).point :=
    congrArg HoPoint.mk ((congrArg HoArrow.src (hx.trans (hΨ d).symm)) : _)
  obtain rfl : V' = (Ψ.obj (hoCat.mk v)).point :=
    congrArg HoPoint.mk ((congrArg HoArrow.tgt (hx.trans (hΨ d).symm)) : _)
  obtain rfl : x' = Ψ.map (hoCat.homMk d) := HoPoint.arrow_injective (hx.trans (hΨ d).symm)
  obtain rfl : y' = Ψ.map (hoCat.homMk b) := HoPoint.arrow_injective (hy.trans (hΨ b).symm)
  let i : F ≅ Ψ.obj (hoCat.mk u) := isoOfCell iu
  let j : G ≅ Ψ.obj (hoCat.mk v) := isoOfCell iv
  replace hKd : Kd = i.hom ≫ Ψ.map (hoCat.homMk d) ≫ j.inv := hKd
  replace hKb : Kb = j.hom ≫ Ψ.map (hoCat.homMk b) ≫ i.inv := hKb
  have hrel : ∀ {s t : ((D.obj oneLabel).homSpace o o).Obj}
      (p q : (((D.obj oneLabel).homSpace o o).homSpace s t).Obj),
      HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D))
        (Ψ.map (hoCat.homMk p)) (Ψ.map (hoCat.homMk q)) ↔
      Nontrivial (hoCat.mk p ⟶ hoCat.mk q) := fun {s t} p q => by
    obtain ⟨C, E, M, N, -, -, -, -, ⟨e⟩, -⟩ := exists_twoHom_label P hD hFc hι s t
    have := isEquivalence_threeFunctor P M N
    obtain ⟨z, hz⟩ := Powers.exists_forall_conj_eq_of_equivalence e.functor
      (fun p q => exists_forall_conj_eq (threeFunctor P M N) p q) (hoCat.mk p) (hoCat.mk q)
    exact (hasTwoCells_modelUnit_iff (hA := hA) (identityArrow_arrowSource D)
      (identityArrow_arrowTarget D) ha' ha' _ _).trans
        (hasTwoCells_iff_nontrivial hD _ _ (he s) (he t) (hm p) (hm q) z hz)
  -- purity of the classes
  have pure : ∀ {s t : ((D.obj oneLabel).homSpace o o).Obj} {F₀ G₀ : a ⟶ a}
      (l : F₀ ≅ Ψ.obj (hoCat.mk s)) (r : G₀ ≅ Ψ.obj (hoCat.mk t)) (K : F₀ ⟶ G₀)
      (c : (((D.obj oneLabel).homSpace o o).homSpace s t).Obj),
      K = l.hom ≫ Ψ.map (hoCat.homMk c) ≫ r.inv →
      (∀ p q : F₀ ⟶ G₀,
        HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
          (modelHom_comp_eq_id (identityArrow_arrowTarget D)) K p →
        HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
          (modelHom_comp_eq_id (identityArrow_arrowTarget D)) K q →
        HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
          (modelHom_comp_eq_id (identityArrow_arrowTarget D)) p q) →
      Boundary.IsPure (hoCat.mk c) := by
    intro s t F₀ G₀ l r K c hK hpure X Y hX hY
    obtain ⟨p, rfl⟩ := hoCat.mk_bijective.2 X
    obtain ⟨q, rfl⟩ := hoCat.mk_bijective.2 Y
    have key : ∀ p q : (((D.obj oneLabel).homSpace o o).homSpace s t).Obj,
        HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
          (modelHom_comp_eq_id (identityArrow_arrowTarget D))
          (l.hom ≫ Ψ.map (hoCat.homMk p) ≫ r.inv) (l.hom ≫ Ψ.map (hoCat.homMk q) ≫ r.inv) ↔
        Nontrivial (hoCat.mk p ⟶ hoCat.mk q) := fun p q =>
      (hasTwoCells_conj_iff (hA := hMA) _ _ l.symm r.symm _ _).trans (hrel p q)
    exact (key p q).1 (hpure _ _ (hK ▸ (key c p).2 hX) (hK ▸ (key c q).2 hY))
  refine ⟨pure i j Kd d hKd hd, pure j i Kb b hKb hb, Ψ.map_injective ?_⟩
  have h : i.hom ≫ (Ψ.map (hoCat.homMk d) ≫ Ψ.map (hoCat.homMk b)) ≫ i.inv = 𝟙 F := by
    rw [← hone, hKd, hKb]
    simp
  rw [Ψ.map_comp, Ψ.map_id, ← cancel_epi i.hom, ← cancel_mono i.inv]
  simpa using h

/-- Two cells of one pair of isomorphic ends are pure together. -/
theorem hasTwoCells_trans_conj {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hC : IsSymmetricMonoidalComplete C} {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR}
    {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C) (ht : i ≫ t = 𝟙 C) {a b : LabelBicat hC oneLabel}
    {f g f' g' : a ⟶ b} (j : f ≅ f') (k : g ≅ g') {n : f ⟶ g}
    (hn : ∀ p q : f ⟶ g, HasTwoCells hA hs ht n p → HasTwoCells hA hs ht n q →
      HasTwoCells hA hs ht p q) (p q : f' ⟶ g')
    (hp : HasTwoCells hA hs ht (j.inv ≫ n ≫ k.hom) p)
    (hq : HasTwoCells hA hs ht (j.inv ≫ n ≫ k.hom) q) : HasTwoCells hA hs ht p q := by
  have e : ∀ w : f' ⟶ g', j.inv ≫ (j.hom ≫ w ≫ k.inv) ≫ k.hom = w := fun w => by simp
  rw [← e p, hasTwoCells_conj_iff hs ht] at hp
  rw [← e q, hasTwoCells_conj_iff hs ht] at hq
  rw [← e p, ← e q, hasTwoCells_conj_iff hs ht]
  exact hn _ _ hp hq

variable {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {hNA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows A)))}
  (R : Dualizable.TCReading k (LabelBicat hN oneLabel)) {B E : FinTensorCat.{0, 0, 1} k}
  {M : FinBimodCat k B E}
  (hR : ∀ s t : M ⟶ M, HasTwoCells hNA (modelHom_comp_eq_id (identityArrow_arrowSource A))
    (modelHom_comp_eq_id (identityArrow_arrowTarget A)) (R.two s) (R.two t) ↔ Nontrivial (s ⟶ t))

omit [CharZero k] in
include hι hR in
/-- **Sides over a unit and a counit.** Let the two sides be, up to isomorphisms of the ends, a
unit of `f₁ ⊣ f₂` and a counit of `f₂ ⊣ f₁`, and let `f₁` be read by a bimodule category whose
identity has only split non-zero transformations out. Then both are pure. -/
theorem pure_of_unit_counit {a a' : LabelBicat hM oneLabel} {F G : a ⟶ a} {Kd : F ⟶ G}
    {Kb : G ⟶ F} {f₁ : a ⟶ a'} {f₂ : a' ⟶ a} (adjU : f₁ ⊣ f₂) (adj₁ : f₂ ⊣ f₁)
    (qd : 𝟙 a ≅ F) (pd : f₁ ≫ f₂ ≅ G) (hd : Kd = qd.inv ≫ adjU.unit ≫ pd.hom)
    (pb : f₁ ≫ f₂ ≅ G) (qb : 𝟙 a ≅ F) (hb : Kb = pb.inv ≫ adj₁.counit ≫ qb.hom)
    (e₀ : Bicategory.Equivalence ((targetMap hM hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a) (R.pt B))
    (e₁ : Bicategory.Equivalence ((targetMap hM hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a') (R.pt E))
    (i : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₁ ≅
      (e₀.hom ≫ R.one M) ≫ e₁.inv)
    (hl : ∀ {Y : M ⟶ M} (τ : 𝟙 M ⟶ Y), τ ≠ 0 → IsSplitMono τ) :
    (∀ p q : F ⟶ G,
      HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D)) Kd p →
      HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D)) Kd q →
      HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D)) p q) ∧
    ∀ p q : G ⟶ F,
      HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D)) Kb p →
      HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D)) Kb q →
      HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D)) p q := by
  have hk := hasTwoCells_trans_of_label hι (hM := hM) (hMA := hMA) R hR e₀ e₁ i i
    (k₁ := 𝟙 f₁) hl (by simp [R.two_id])
  refine ⟨hd ▸ hasTwoCells_trans_conj _ _ qd pd ?_, hb ▸ hasTwoCells_trans_conj _ _ pb qb ?_⟩
  · intro p q
    have h := hasTwoCells_trans_unit _ _ (Iso.refl (f₁ ≫ f₂)) (𝟙 f₁) hk adjU p q
    simp only [Bicategory.id_whiskerRight, Iso.refl_inv, Category.comp_id] at h
    exact h
  · intro p q
    have h := hasTwoCells_trans_counit _ _ (Iso.refl (f₁ ≫ f₂)) (𝟙 f₁) hk adj₁ p q
    simp only [Bicategory.id_whiskerRight, Iso.refl_hom, Category.id_comp] at h
    exact h

end FusionFieldTheory.Extension
