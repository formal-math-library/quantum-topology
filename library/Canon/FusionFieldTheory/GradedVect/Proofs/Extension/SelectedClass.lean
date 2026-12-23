/-
The class of the upper side from squares at the pin of the selected boundary.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedSelection
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedUnique
import Canon.FusionFieldTheory.Proofs.Extension.SquareRepins

/-!
# The class of the upper side

The pinned sides of an oriented boundary in a part have idle columns at a pin with the mark of an
object, while their values in the frame of the selected boundary are read at the constant pin.
Squares over one image with idle columns at two pins are conjugate. So if the squares at the
second pin are a unit and a counit whose composite is the comparison of their ends, and the point
is read at vector spaces, then that comparison is the identity, so the two sides are pure and
compose to an identity. By `FusionFieldTheory.Boundary.homMk_eq_of_pure_part` every right adjoint
of the lower side then has the class of the upper one.

## Main results

* `FusionFieldTheory.Extension.isPure_and_comp_eq_id_of_repinned_sides`: **pure inverse sides.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open FusionFieldTheory.Dualizable (HasEdgesIn EdgeClasses separableEdges)
open SimplexCategory (const)
open TensorCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D) {Fc : Set (EdgeClasses A)}
  (hFc : Fc ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn Fc m K z)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {hNA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows A)))}
  (R : Dualizable.TCReading k (LabelBicat hN oneLabel)) {E : FinTensorCat.{0, 0, 1} k}
  {M : FinBimodCat k (FinTensorCat.vect k) E}
  (hR : ∀ s t : M ⟶ M, HasTwoCells hNA (modelHom_comp_eq_id (identityArrow_arrowSource A))
    (modelHom_comp_eq_id (identityArrow_arrowTarget A)) (R.two s) (R.two t) ↔ Nontrivial (s ⟶ t))

include P hD hFc hι hR in
/-- **Pure inverse sides.** Let the squares `kl`, `kb` of `d` and `b` have idle columns at
a pin with the mark of `o`, and the squares `kl'`, `kb'` over their images idle columns at another
pin, where they are, up to isomorphisms of the ends, a unit of `f₁ ⊣ f₂` and a counit of `f₂ ⊣ f₁`
and compose to the comparison of their ends, `f₁` starting at the point of vector spaces. Then
`d` and `b` are pure and compose to an identity. -/
theorem isPure_and_comp_eq_id_of_repinned_sides {o : (D.obj oneLabel).Obj}
    {u v : ((D.obj oneLabel).homSpace o o).Obj}
    {d : (((D.obj oneLabel).homSpace o o).homSpace u v).Obj}
    {b : (((D.obj oneLabel).homSpace o o).homSpace v u).Obj}
    {p₀ q : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0}
    (hpq : imageAt (pinnedι _) p₀ = imageAt (pinnedι _) q)
    (hm₀ : markOf (pinnedMark _) p₀ = mapPoint (Bridge.cellsMap 1
      ((toModel (D ⋙ truncation 2 1)).app oneLabel)) (labelMark o))
    {kl kb kl' kb' : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hl' : imageAt (pinnedι _) kl = imageAt (pinnedι _) kl')
    (hb' : imageAt (pinnedι _) kb = imageAt (pinnedι _) kb')
    (hcl : ∀ j, columnAt j kl = degenerateColumn 1 p₀)
    (hcb : ∀ j, columnAt j kb = degenerateColumn 1 p₀)
    (hcl' : ∀ j, columnAt j kl' = degenerateColumn 1 q)
    (hcb' : ∀ j, columnAt j kb' = degenerateColumn 1 q)
    {U V U' V' : HoPoint ((isMarked_label hM oneLabel).isPinned.segal 1)}
    (iu : U ≅ U') (iv : V ≅ V') (x : U' ⟶ V') (y : V' ⟶ U')
    (hx : HoPoint.arrow x = (labelArrow D (appendObj ⦋0⦌ _ d)).map
      ((pinnedMap (Bridge.cellsMap 1 ((toModel (D ⋙ truncation 2 1)).app oneLabel))).app (op ⦋1⦌)))
    (hy : HoPoint.arrow y = (labelArrow D (appendObj ⦋0⦌ _ b)).map
      ((pinnedMap (Bridge.cellsMap 1 ((toModel (D ⋙ truncation 2 1)).app oneLabel))).app (op ⦋1⦌)))
    (hkl : HoPoint.arrow (iu.hom ≫ x ≫ iv.inv) = HoArrow.ofEdge kl)
    (hkb : HoPoint.arrow (iv.hom ≫ y ≫ iu.inv) = HoArrow.ofEdge kb)
    {a a' : LabelBicat hM oneLabel} (ha : markOf (pinnedMark _) q = a.mark) {F G : a ⟶ a}
    (hs : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) kl' = F.edge)
    (ht : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) kl' = G.edge)
    (hs' : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) kb' = G.edge)
    (ht' : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) kb' = F.edge)
    {Kd : F ⟶ G} {Kb : G ⟶ F}
    (hKd : Kd = (HoPoint.edgeHom (p := F.point) (q := G.point) kl' hs ht : F ⟶ G))
    (hKb : Kb = (HoPoint.edgeHom (p := G.point) (q := F.point) kb' hs' ht' : G ⟶ F))
    {f₁ : a ⟶ a'} {f₂ : a' ⟶ a} (adjU : f₁ ⊣ f₂) (adj₁ : f₂ ⊣ f₁)
    (qd : 𝟙 a ≅ F) (pd : f₁ ≫ f₂ ≅ G) (hd : Kd = qd.inv ≫ adjU.unit ≫ pd.hom)
    (pb : f₁ ≫ f₂ ≅ G) (qb : 𝟙 a ≅ F) (hb : Kb = pb.inv ≫ adj₁.counit ≫ qb.hom)
    (hone : Kd ≫ Kb = qd.inv ≫ qb.hom)
    (e₀ : Bicategory.Equivalence ((targetMap hM hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a)
        (R.pt (FinTensorCat.vect k)))
    (e₁ : Bicategory.Equivalence ((targetMap hM hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a') (R.pt E))
    (i : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₁ ≅
      (e₀.hom ≫ R.one M) ≫ e₁.inv)
    (hl : ∀ {Y : M ⟶ M} (τ : 𝟙 M ⟶ Y), τ ≠ 0 → IsSplitMono τ) :
    Boundary.IsPure (hoCat.mk d) ∧ Boundary.IsPure (hoCat.mk b) ∧
      hoCat.homMk d ≫ hoCat.homMk b = 𝟙 _ := by
  have hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D))) :=
    CobordismLow.Local.isSymmetricMonoidalComplete_curry_model
      (isSymmetricMonoidalComplete_fixLast hD ⦋1⦌)
  let a₀ : LabelBicat hM oneLabel := ⟨markOf (pinnedMark _) p₀⟩
  have ends : ∀ {K : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌} {r}
      (_ : ∀ j, columnAt j K = degenerateColumn 1 r) (j v : Fin 2),
      levelMap (const ⦋0⦌ ⦋1⦌ v) (rowAt (const ⦋0⦌ ⦋1⦌ j) K) = r := fun {K r} h j v ↦
    (columnAt_rowAt _ v K).trans ((congrArg (rowAt _) (h v)).trans
      ((rowAt_degenerateColumn _ _).trans (degenerateColumn_zero _)))
  have row : ∀ (j : Fin 2), ∃ R₀ : a₀ ⟶ a₀, rowAt (const ⦋0⦌ ⦋1⦌ j) kl = R₀.edge := fun j ↦
    ⟨⟨rowAt (const ⦋0⦌ ⦋1⦌ j) kl,
      congrArg (markOf _) ((congrArg (levelMap · _) (by decide)).trans (ends hcl j 0)),
      congrArg (markOf _) ((congrArg (levelMap · _) (by decide)).trans (ends hcl j 1))⟩, rfl⟩
  obtain ⟨F₀, hF₀⟩ := row 0
  obtain ⟨G₀, hG₀⟩ := row 1
  have img : ∀ {K K' : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌}
      (_ : imageAt (pinnedι _) K = imageAt (pinnedι _) K') (j : Fin 2) {r r'}
      (_ : rowAt (const ⦋0⦌ ⦋1⦌ j) K = r) (_ : rowAt (const ⦋0⦌ ⦋1⦌ j) K' = r'),
      mapPoint (pinnedι _) r = mapPoint (pinnedι _) r' := fun h j r r' e e' ↦
    e ▸ e' ▸ ((rowAt_imageAt _ _ _).symm.trans
      ((congrArg (rowAt _) h).trans (rowAt_imageAt _ _ _)))
  have hG₁ : rowAt (const ⦋0⦌ ⦋1⦌ 0) kb = G₀.edge :=
    pinned_gridFamily_ext ((img hb' 0 rfl hs').trans (img hl' 1 hG₀ ht).symm)
      fun v ↦ (ends hcb 0 v).trans (hG₀ ▸ ends hcl 1 v).symm
  have hF₁ : rowAt (const ⦋0⦌ ⦋1⦌ 1) kb = F₀.edge :=
    pinned_gridFamily_ext ((img hb' 1 rfl ht').trans (img hl' 0 hF₀ hs).symm)
      fun v ↦ (ends hcb 1 v).trans (hF₀ ▸ ends hcl 0 v).symm
  have srcU : U = F₀.point :=
    congrArg HoPoint.mk ((congrArg HoArrow.src hkl : _).trans hF₀)
  have tgtV : V = G₀.point :=
    congrArg HoPoint.mk ((congrArg HoArrow.tgt hkl : _).trans hG₀)
  subst srcU tgtV
  let K₀ : F₀ ⟶ G₀ := HoPoint.edgeHom (p := F₀.point) (q := G₀.point) kl hF₀ hG₀
  let K₁ : G₀ ⟶ F₀ := HoPoint.edgeHom (p := G₀.point) (q := F₀.point) kb hG₁ hF₁
  have hK₀ : (K₀ : F₀.point ⟶ G₀.point) = iu.hom ≫ x ≫ iv.inv :=
    HoPoint.arrow_injective ((HoPoint.arrow_edgeHom _ _ _).trans hkl.symm)
  have hK₁ : (K₁ : G₀.point ⟶ F₀.point) = iv.hom ≫ y ≫ iu.inv :=
    HoPoint.arrow_injective ((HoPoint.arrow_edgeHom _ _ _).trans hkb.symm)
  obtain ⟨E', J, hE, hJ⟩ := exists_conj_of_repinnedSquares
    (hrows := isSegalSpace_cells_row hM (1 : ℕ)) (hcols := isSegalSpace_cells_column hM (1 : ℕ))
    (a := a₀) (a' := a) hpq rfl ha
  have hF : rowAt (const ⦋0⦌ ⦋1⦌ 0) kl' = F.edge := hs
  have hG : rowAt (const ⦋0⦌ ⦋1⦌ 1) kl' = G.edge := ht
  have hFF := And.intro (img hl' 0 hF₀ hF) fun v ↦
    And.intro (hF₀ ▸ ends hcl 0 v) (hF ▸ ends hcl' 0 v)
  have hGG := And.intro (img hl' 1 hG₀ hG) fun v ↦
    And.intro (hG₀ ▸ ends hcl 1 v) (hG ▸ ends hcl' 1 v)
  obtain ⟨pd', pb'⟩ := pure_of_unit_counit (hMA := hMA) hι R hR adjU adj₁ qd pd hd pb qb hb
    e₀ e₁ i hl
  have c₀ := hJ hl' hcl hcl' hF₀ hG₀ hs ht hFF hGG
  have c₁ := hJ hb' hcb hcb' hG₁ hF₁ hs' ht' hGG hFF
  rw [← hKd] at c₀
  rw [← hKb] at c₁
  obtain ⟨hone₀, hd₀⟩ := comp_eq_id_and_pure_of_conj (hA := hMA)
    (modelHom_comp_eq_id (identityArrow_arrowSource D))
    (modelHom_comp_eq_id (identityArrow_arrowTarget D)) hE (J F₀ F hFF) (J G₀ G hGG)
    (Kd := K₀) (Kb := K₁) c₀ c₁
  obtain ⟨-, hb₀⟩ := comp_eq_id_and_pure_of_conj (hA := hMA)
    (modelHom_comp_eq_id (identityArrow_arrowSource D))
    (modelHom_comp_eq_id (identityArrow_arrowTarget D)) hE (J G₀ G hGG) (J F₀ F hFF)
    (Kd := K₁) (Kb := K₀) c₁ c₀
  have : IsIso (qb.hom ≫ qd.inv) := inferInstance
  have hq : qd.inv ≫ qb.hom = 𝟙 F := by
    rw [← cancel_epi qd.hom, Iso.hom_inv_id_assoc, Category.comp_id,
      ← cancel_mono qd.inv, qd.hom_inv_id, eq_id_of_isIso_conjugate hι e₀ (qb.hom ≫ qd.inv)]
  replace hone : Kd ≫ Kb = 𝟙 F := hone.trans hq
  exact isPure_and_comp_eq_id_of_cells hD P hFc hι (hMA := hMA) (a := a₀) hm₀
    iu iv x y hx hy hK₀ hK₁ (hone₀ hone) (hd₀ pd') (hb₀ pb')

end FusionFieldTheory.Extension
