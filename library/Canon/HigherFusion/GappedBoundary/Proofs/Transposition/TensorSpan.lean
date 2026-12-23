/-
The tensor product of a symmetric monoidal space as a composition of spaces.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.Homotopy
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.SegalPair
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Witness
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Whiskering

/-!
# The tensor product as a composition

In a symmetric monoidal complete 3-fold Segal space the pairs over `⟨2⟩` compose by the fold,
associatively through the triples over `⟨3⟩` and with the images of `⟨0⟩` as units. On homotopy
categories this composition is the tensor product of the fold calculus.

* `HigherFusion.tensorSpan`, `HigherFusion.tensorAssoc`: composition and associativity.
* `HigherFusion.pointHom`: the comparison of the tensor product of two ends with the third.
* `HigherFusion.homMk_tensorSpan_comp`, `HigherFusion.pointHom_assoc`: composites of arrows and
  associativity in terms of the tensor product.
* `HigherFusion.tensorLeftUnit`, `HigherFusion.tensorRightUnit`: the degenerate pairs.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)

/-- The tensor product as a composition of spaces. -/
@[simps apex first second third]
def tensorSpan : CompSpan (C.obj (1 : ℕ)) (C.obj (1 : ℕ)) (C.obj (1 : ℕ)) :=
  ⟨C.obj (2 : ℕ), C.map (SegalGamma.segalMorphism 2 0), C.map (SegalGamma.segalMorphism 2 1),
    C.map gammaFold, isPairSpan_segal hC⟩

variable (C) in
/-- Two composites of morphisms of `Γ` with the same values give equal composites of maps. -/
theorem gammaMap_eq {a b b' c : ℕ} {f : @Quiver.Hom SegalGamma _ a b}
    {g : @Quiver.Hom SegalGamma _ b c} {f' : @Quiver.Hom SegalGamma _ a b'}
    {g' : @Quiver.Hom SegalGamma _ b' c}
    (h : ∀ j, (f ≫ g).hom.toFun j = (f' ≫ g').hom.toFun j) :
    C.map f ≫ C.map g = C.map f' ≫ C.map g' :=
  (C.map_comp f g).symm.trans ((congrArg C.map (SegalGamma.hom_ext h)).trans (C.map_comp f' g'))

/-- Two elements of `⟨3⟩` as the first and the second. -/
abbrev tripleEdge (g : Fin 3 → Fin 3) : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun g

include hC in
/-- An element and the pair of the two others form a pair span. -/
theorem isPairSpan_tensorTriple : IsPairSpan
    (C.map (tripleEdge ![1, 2, 0]) ≫ C.map (SegalGamma.segalMorphism 2 0))
    (C.map (tripleEdge ![0, 1, 2])) := by
  have h := isPairSpan_segal hC
  refine ⟨(hC.2 (3 : ℕ)).1, hC.2 (1 : ℕ), hC.2 (2 : ℕ), fun K => ?_⟩
  let A := (C.obj (1 : ℕ)).obj K
  let e : (∏ᶜ fun _ : Fin 3 => A) ⟶ A ⊗ (A ⊗ A) :=
    lift (Limits.Pi.π _ 0) (lift (Limits.Pi.π _ 1) (Limits.Pi.π _ 2))
  have : IsIso e :=
    ⟨Limits.Pi.lift fun i => ![fst A _, snd A _ ≫ fst A A, snd A _ ≫ snd A A] i,
      Limits.Pi.hom_ext _ _ fun i => by fin_cases i <;> simp [e],
      by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp [e]
        · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [e]⟩
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_tensorHom (isWeakEquivalence_id A) (h.weak K)) ?_
  have h₃ := (hC.1.2 3 K).comp (isWeakEquivalence_of_isIso e)
  refine (congrArg IsWeakEquivalence ?_).mp h₃
  have e₀ : tripleEdge ![1, 2, 0] ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 3 0 :=
    SegalGamma.hom_ext (by decide)
  have e₁ : tripleEdge ![0, 1, 2] ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 3 1 :=
    SegalGamma.hom_ext (by decide)
  have e₂ : tripleEdge ![0, 1, 2] ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 3 2 :=
    SegalGamma.hom_ext (by decide)
  rw [← C.map_comp, e₀]
  change _ = lift ((C.map (SegalGamma.segalMorphism 3 0)).app K)
      ((C.map (tripleEdge ![0, 1, 2])).app K) ≫
    (𝟙 A ⊗ₘ lift ((C.map (SegalGamma.segalMorphism 2 0)).app K)
      ((C.map (SegalGamma.segalMorphism 2 1)).app K))
  let S := Limits.Pi.lift fun β : Fin 3 => (C.map (SegalGamma.segalMorphism 3 β)).app K
  have hS : ∀ i, S ≫ Limits.Pi.π (fun _ : Fin 3 => A) i =
      (C.map (SegalGamma.segalMorphism 3 i)).app K := fun i => Limits.Pi.lift_π _ i
  simp only [e, lift_map, comp_lift]
  refine congrArg₂ lift ((hS 0).trans (Category.comp_id _).symm) (congrArg₂ lift ?_ ?_)
  · rw [hS, ← e₁, C.map_comp]
    rfl
  · rw [hS, ← e₂, C.map_comp]
    rfl

/-- Associativity of the tensor product, by the triples. -/
def tensorAssoc : CompSpan.Assoc (tensorSpan hC) (tensorSpan hC) (tensorSpan hC)
    (tensorSpan hC) where
  apex := C.obj (3 : ℕ)
  face₃ := C.map (tripleEdge ![1, 2, 0])
  face₂ := C.map (tripleEdge ![1, 2, 2])
  face₁ := C.map (tripleEdge ![1, 1, 2])
  face₀ := C.map (tripleEdge ![0, 1, 2])
  isPairSpan := isPairSpan_tensorTriple hC
  first_eq := gammaMap_eq C (by decide)
  right_eq := gammaMap_eq C (by decide)
  second_eq := gammaMap_eq C (by decide)
  left_eq := gammaMap_eq C (by decide)
  last_eq := gammaMap_eq C (by decide)
  total_eq := gammaMap_eq C (by decide)

/-- The monoidal structure of the fold calculus on the homotopy category. -/
abbrev tensorCategory : MonoidalCategory (hoCat (C.obj (1 : ℕ))) :=
  (FusionFieldTheory.segalDiagram_hoDiagram hC).monoidalCategory

variable {a a' b b' d d' : (C.obj (1 : ℕ)).Obj}

/-- The comparison of the tensor product of the first two images of a pair with the third. -/
def pointHom (τ : (tensorSpan hC).Point a b d) :
    letI := tensorCategory hC
    MonoidalCategoryStruct.tensorObj (hoCat.mk a) (hoCat.mk b) ⟶ hoCat.mk d :=
  (FusionFieldTheory.segalDiagram_hoDiagram hC).fold SegalDiagram.split₂
      (W := hoCat.mk τ.pt) (eqToHom (congrArg hoCat.mk τ.fst_eq.symm))
      (eqToHom (congrArg hoCat.mk τ.snd_eq.symm)) ≫
    eqToHom (congrArg hoCat.mk τ.third_eq)

omit hC in
/-- The comparison at equal ends is invertible. -/
theorem isIso_fold_eqToHom {P : SegalGamma ⥤ Cat} (hP : SegalDiagram P) {m : ℕ}
    {f g h : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit f g h) {W : gammaLevel P m}
    {x y z : gammaLevel P 1} (hx : x = (gammaPr P f).obj W) (hy : y = (gammaPr P g).obj W)
    (hz : (gammaPr P h).obj W = z) :
    IsIso (hP.fold s (eqToHom hx) (eqToHom hy) ≫ eqToHom hz) := by
  subst hx hy hz
  infer_instance

instance (τ : (tensorSpan hC).Point a b d) : IsIso (pointHom hC τ) :=
  isIso_fold_eqToHom (FusionFieldTheory.segalDiagram_hoDiagram hC) _ _ _ _

omit hC in
/-- The comparison along a morphism of pairs, at ends equal to the images. -/
theorem fold_conj {P : SegalGamma ⥤ Cat} (hP : SegalDiagram P) {m : ℕ}
    {f g h : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit f g h) {W W' : gammaLevel P m}
    (φ : W ⟶ W') {x x' y y' z z' : gammaLevel P 1} (hx : x = (gammaPr P f).obj W)
    (hx' : x' = (gammaPr P f).obj W') (hy : y = (gammaPr P g).obj W)
    (hy' : y' = (gammaPr P g).obj W') (hz : (gammaPr P h).obj W = z)
    (hz' : (gammaPr P h).obj W' = z') :
    (hP.fold s (eqToHom hx) (eqToHom hy) ≫ eqToHom hz) ≫
        eqToHom hz.symm ≫ (gammaPr P h).map φ ≫ eqToHom hz' =
      hP.tensorFunctor.map (Prod.mkHom (eqToHom hx ≫ (gammaPr P f).map φ ≫ eqToHom hx'.symm)
          (eqToHom hy ≫ (gammaPr P g).map φ ≫ eqToHom hy'.symm)) ≫
        hP.fold s (eqToHom hx') (eqToHom hy') ≫ eqToHom hz' := by
  subst hx hx' hy hy' hz hz'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [hP.map_comp_fold, Category.comp_id, Category.comp_id, hP.fold_comp_map, Category.id_comp,
    Category.id_comp]

omit hC in
/-- The class of an image of an arrow between equal ends. -/
theorem homMk_homSpaceMapOfEq {X Y : NUpleSimplicialSpace.{0} 3} (f : X ⟶ Y) {x y : X.Obj}
    {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y') (u : (X.homSpace x y).Obj) :
    hoCat.homMk (objMap (homSpaceMapOfEq f hx hy) u) =
      eqToHom (congrArg hoCat.mk hx.symm) ≫ (hoCat.map f).map (hoCat.homMk u) ≫
        eqToHom (congrArg hoCat.mk hy) := by
  subst hx hy
  rw [homSpaceMapOfEq_rfl]
  exact ((Category.id_comp _).trans ((Category.comp_id _).trans (hoCat.map_map_homMk f u))).symm

/-- The class of the third image of an arrow of pairs is the tensor product of the classes of
the other two. -/
theorem homMk_tensorSpan_third (τ : (tensorSpan hC).Point a b d)
    (τ' : (tensorSpan hC).Point a' b' d') (u : ((C.obj (2 : ℕ)).homSpace τ.pt τ'.pt).Obj) :
    letI := tensorCategory hC
    pointHom hC τ ≫ hoCat.homMk
        (objMap (homSpaceMapOfEq (tensorSpan hC).third τ.third_eq τ'.third_eq) u) =
      (hoCat.homMk (objMap (homSpaceMapOfEq (tensorSpan hC).first τ.fst_eq τ'.fst_eq) u) ⊗ₘ
          hoCat.homMk (objMap (homSpaceMapOfEq (tensorSpan hC).second τ.snd_eq τ'.snd_eq) u)) ≫
        pointHom hC τ' := by
  let hP := FusionFieldTheory.segalDiagram_hoDiagram hC
  refine (congrArg (pointHom hC τ ≫ ·) (homMk_homSpaceMapOfEq _ _ _ u)).trans ?_
  refine Eq.trans ?_ (congrArg₂
    (fun (α : hoCat.mk a ⟶ hoCat.mk a') (β : hoCat.mk b ⟶ hoCat.mk b') =>
      hP.tensorFunctor.map (Prod.mkHom α β) ≫ pointHom hC τ')
    (homMk_homSpaceMapOfEq _ _ _ u).symm (homMk_homSpaceMapOfEq _ _ _ u).symm)
  exact fold_conj hP SegalDiagram.split₂ (hoCat.homMk u) _ _ _ _ _ _

/-- The class of a composite of arrows is the tensor product of their classes. -/
theorem homMk_tensorSpan_comp (τ : (tensorSpan hC).Point a b d)
    (τ' : (tensorSpan hC).Point a' b' d') (k : hoCat ((C.obj (1 : ℕ)).homSpace a a'))
    (l : hoCat ((C.obj (1 : ℕ)).homSpace b b')) :
    letI := tensorCategory hC
    pointHom hC τ ≫ hoCat.homMk (((tensorSpan hC).comp τ τ').obj (k, l)).as =
      (hoCat.homMk k.as ⊗ₘ hoCat.homMk l.as) ≫ pointHom hC τ' := by
  obtain ⟨u, hu, hu', hu''⟩ := exists_witness_arrowComp (tensorSpan hC).isPairSpan τ τ' k l
  rw [← hu, ← hu', ← hu'']
  exact homMk_tensorSpan_third hC τ τ' u

omit hC in
/-- The comparison at an image is the comparison at the object. -/
theorem fold_eqToHom_comp {P : SegalGamma ⥤ Cat} (hP : SegalDiagram P) {k m : ℕ}
    {f g h : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit f g h)
    (j : @Quiver.Hom SegalGamma _ k m) {f' g' h' : @Quiver.Hom SegalGamma _ k (1 : ℕ)}
    (t : GammaSplit f' g' h') (ef : j ≫ f = f') (eg : j ≫ g = g') (eh : j ≫ h = h')
    {W : gammaLevel P k} {V : gammaLevel P m} (eV : (gammaPr P j).obj W = V)
    {x y z : gammaLevel P 1} (hx : x = (gammaPr P f).obj V) (hy : y = (gammaPr P g).obj V)
    (hz : (gammaPr P h).obj V = z) (hx' : x = (gammaPr P f').obj W)
    (hy' : y = (gammaPr P g').obj W) (hz' : (gammaPr P h').obj W = z) :
    hP.fold s (eqToHom hx) (eqToHom hy) ≫ eqToHom hz =
      hP.fold t (eqToHom hx') (eqToHom hy') ≫ eqToHom hz' := by
  subst eV hz'
  have e := hP.fold_comp s j ef eg eh t (eqToHom hx') (eqToHom hy')
  simp only [SegalDiagram.cmp, Iso.app_hom, eqToIso.hom, eqToHom_app, eqToHom_trans] at e
  rw [← e, Category.assoc, eqToHom_trans]

omit hC in
/-- Associativity at equal ends. -/
theorem fold_eqToHom_assoc {P : SegalGamma ⥤ Cat} (hP : SegalDiagram P) {W : gammaLevel P 3}
    {x y z w v r : gammaLevel P 1}
    (hx : x = (gammaPr P (SegalGamma.segalMorphism 3 0)).obj W)
    (hy : y = (gammaPr P (SegalGamma.segalMorphism 3 1)).obj W)
    (hz : z = (gammaPr P (SegalGamma.segalMorphism 3 2)).obj W)
    (hw : (gammaPr P (SegalGamma.ofFun ![1, 1, 0])).obj W = w)
    (hv : (gammaPr P (SegalGamma.ofFun ![0, 1, 1])).obj W = v)
    (hr : (gammaPr P (SegalGamma.ofFun ![1, 1, 1])).obj W = r) :
    hP.tensorFunctor.map (Prod.mkHom
        (hP.fold SegalDiagram.split₁₂ (eqToHom hx) (eqToHom hy) ≫ eqToHom hw) (𝟙 z)) ≫
        hP.fold SegalDiagram.split₁₂₃ (eqToHom hw.symm) (eqToHom hz) ≫ eqToHom hr =
      (hP.assocIso x y z).hom ≫ hP.tensorFunctor.map (Prod.mkHom (𝟙 x)
          (hP.fold SegalDiagram.split₂₃ (eqToHom hy) (eqToHom hz) ≫ eqToHom hv)) ≫
        hP.fold SegalDiagram.split₁₂₃' (eqToHom hx) (eqToHom hv.symm) ≫ eqToHom hr := by
  subst hx hy hz hw hv hr
  simp only [eqToHom_refl, Category.comp_id]
  rw [hP.map_comp_fold, hP.map_comp_fold]
  simp only [Category.comp_id]
  rw [hP.assocIso_fold]

/-- Associativity in terms of the comparisons. -/
theorem pointHom_assoc (t : (tensorAssoc hC).apex.Obj) {ab e be : (C.obj (1 : ℕ)).Obj}
    (τ₃ : (tensorSpan hC).Point a b ab) (τ₂ : (tensorSpan hC).Point a be d)
    (τ₁ : (tensorSpan hC).Point ab e d) (τ₀ : (tensorSpan hC).Point b e be)
    (k₃ : objMap (tensorAssoc hC).face₃ t = τ₃.pt) (k₂ : objMap (tensorAssoc hC).face₂ t = τ₂.pt)
    (k₁ : objMap (tensorAssoc hC).face₁ t = τ₁.pt)
    (k₀ : objMap (tensorAssoc hC).face₀ t = τ₀.pt) :
    letI := tensorCategory hC
    pointHom hC τ₃ ▷ hoCat.mk e ≫ pointHom hC τ₁ =
      (α_ (hoCat.mk a) (hoCat.mk b) (hoCat.mk e)).hom ≫
        hoCat.mk a ◁ pointHom hC τ₀ ≫ pointHom hC τ₂ := by
  let hP := FusionFieldTheory.segalDiagram_hoDiagram hC
  let W : gammaLevel (hoDiagram C) 3 := hoCat.mk t
  have face : ∀ (i : Fin 3 → Fin 3) {o : (C.obj (2 : ℕ)).Obj},
      objMap (C.map (tripleEdge i)) t = o → ∀ {f : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ)}
      (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)), tripleEdge i ≫ g = f →
      ∀ {x : (C.obj (1 : ℕ)).Obj}, objMap (C.map g) o = x →
      (gammaPr (hoDiagram C) f).obj W = (hoCat.mk x : hoCat (C.obj (1 : ℕ))) := by
    rintro i _ rfl _ g rfl _ rfl
    exact congrArg hoCat.mk (congrArg (fun φ => objMap φ t) (C.map_comp _ _))
  have ha := (face _ k₃ _ (SegalGamma.hom_ext (by decide) :
    _ = SegalGamma.segalMorphism 3 0) τ₃.fst_eq).symm
  have hb := (face _ k₃ _ (SegalGamma.hom_ext (by decide) :
    _ = SegalGamma.segalMorphism 3 1) τ₃.snd_eq).symm
  have he := (face _ k₁ _ (SegalGamma.hom_ext (by decide) :
    _ = SegalGamma.segalMorphism 3 2) τ₁.snd_eq).symm
  have hw := face _ k₃ gammaFold (SegalGamma.hom_ext (by decide) :
    _ = SegalGamma.ofFun ![1, 1, 0]) τ₃.third_eq
  have hv := face _ k₀ gammaFold (SegalGamma.hom_ext (by decide) :
    _ = SegalGamma.ofFun ![0, 1, 1]) τ₀.third_eq
  have hr := face _ k₁ gammaFold (SegalGamma.hom_ext (by decide) :
    _ = SegalGamma.ofFun ![1, 1, 1]) τ₁.third_eq
  have e₃ : pointHom hC τ₃ =
      hP.fold SegalDiagram.split₁₂ (eqToHom ha) (eqToHom hb) ≫ eqToHom hw :=
    fold_eqToHom_comp hP _ (tripleEdge ![1, 2, 0]) _ (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) (congrArg hoCat.mk k₃)
      _ _ _ _ _ _
  have e₁ : pointHom hC τ₁ =
      hP.fold SegalDiagram.split₁₂₃ (eqToHom hw.symm) (eqToHom he) ≫ eqToHom hr :=
    fold_eqToHom_comp hP _ (tripleEdge ![1, 1, 2]) _ (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) (congrArg hoCat.mk k₁)
      _ _ _ _ _ _
  have e₀ : pointHom hC τ₀ =
      hP.fold SegalDiagram.split₂₃ (eqToHom hb) (eqToHom he) ≫ eqToHom hv :=
    fold_eqToHom_comp hP _ (tripleEdge ![0, 1, 2]) _ (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) (congrArg hoCat.mk k₀)
      _ _ _ _ _ _
  have e₂ : pointHom hC τ₂ =
      hP.fold SegalDiagram.split₁₂₃' (eqToHom ha) (eqToHom hv.symm) ≫ eqToHom hr :=
    fold_eqToHom_comp hP _ (tripleEdge ![1, 2, 2]) _ (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) (congrArg hoCat.mk k₂)
      _ _ _ _ _ _
  rw [e₃, e₁, e₀, e₂]
  exact fold_eqToHom_assoc hP ha hb he hw hv hr

/-! ### The exchange -/

/-- A pair in the opposite order, by the exchange of the two elements of `⟨2⟩`. -/
def exchangePoint (τ : (tensorSpan hC).Point a b d) : (tensorSpan hC).Point b a d where
  pt := objMap (C.map (SegalGamma.ofFun ![2, 1])) τ.pt
  fst_eq := (congrArg (fun φ => objMap φ τ.pt)
    ((C.map_comp (SegalGamma.ofFun ![2, 1]) (SegalGamma.segalMorphism 2 0)).symm.trans
      (congrArg C.map (SegalGamma.hom_ext (by decide) : _ = SegalGamma.segalMorphism 2 1)))).trans
    τ.snd_eq
  snd_eq := (congrArg (fun φ => objMap φ τ.pt)
    ((C.map_comp (SegalGamma.ofFun ![2, 1]) (SegalGamma.segalMorphism 2 1)).symm.trans
      (congrArg C.map (SegalGamma.hom_ext (by decide) : _ = SegalGamma.segalMorphism 2 0)))).trans
    τ.fst_eq
  third_eq := (congrArg (fun φ => objMap φ τ.pt)
    ((C.map_comp (SegalGamma.ofFun ![2, 1]) gammaFold).symm.trans
      (congrArg C.map (SegalGamma.hom_ext (by decide) : _ = gammaFold)))).trans τ.third_eq

/-- Composites at exchanged pairs have the classes of the composites in the opposite order. -/
theorem homMk_comp_exchangePoint (τ : (tensorSpan hC).Point a b d)
    (τ' : (tensorSpan hC).Point a' b' d') (k : hoCat ((C.obj (1 : ℕ)).homSpace a a'))
    (l : hoCat ((C.obj (1 : ℕ)).homSpace b b')) :
    hoCat.homMk (((tensorSpan hC).comp (exchangePoint hC τ) (exchangePoint hC τ')).obj
        (l, k)).as =
      hoCat.homMk (((tensorSpan hC).comp τ τ').obj (k, l)).as := by
  let _ := tensorCategory hC
  obtain ⟨u, hu, hu', hu''⟩ := exists_witness_arrowComp (tensorSpan hC).isPairSpan τ τ' k l
  let v := objMap (homSpaceMapOfEq (C.map (SegalGamma.ofFun ![2, 1]))
    (rfl : _ = (exchangePoint hC τ).pt) (rfl : _ = (exchangePoint hC τ').pt)) u
  have image : ∀ {g h : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)},
      SegalGamma.ofFun ![2, 1] ≫ g = h → ∀ {x y : (C.obj (1 : ℕ)).Obj}
      (hx : objMap (C.map g) (exchangePoint hC τ).pt = x)
      (hy : objMap (C.map g) (exchangePoint hC τ').pt = y) (hx' : objMap (C.map h) τ.pt = x)
      (hy' : objMap (C.map h) τ'.pt = y),
      objMap (homSpaceMapOfEq (C.map g) hx hy) v =
        objMap (homSpaceMapOfEq (C.map h) hx' hy') u := by
    rintro g _ rfl x y hx hy hx' hy'
    have e : ∀ (F : C.obj (2 : ℕ) ⟶ C.obj (1 : ℕ)) (he : F =
        C.map (SegalGamma.ofFun ![2, 1]) ≫ C.map g) (h₁ : objMap F τ.pt = x)
        (h₂ : objMap F τ'.pt = y), objMap (homSpaceMapOfEq (C.map g) hx hy) v =
          objMap (homSpaceMapOfEq F h₁ h₂) u := by
      rintro F rfl h₁ h₂
      exact (congrArg (fun φ => objMap φ u) (homSpaceMapOfEq_comp
        (C.map (SegalGamma.ofFun ![2, 1])) (C.map g) rfl rfl hx hy h₁ h₂)).symm
    exact e _ (C.map_comp _ _) hx' hy'
  have h := homMk_tensorSpan_third hC (exchangePoint hC τ) (exchangePoint hC τ') v
  have h₀ := (congrArg hoCat.homMk (image (h := SegalGamma.segalMorphism 2 1)
      (g := SegalGamma.segalMorphism 2 0) (SegalGamma.hom_ext (by decide))
      (exchangePoint hC τ).fst_eq (exchangePoint hC τ').fst_eq τ.snd_eq τ'.snd_eq)).trans hu'
  have h₁ := (congrArg hoCat.homMk (image (h := SegalGamma.segalMorphism 2 0)
      (g := SegalGamma.segalMorphism 2 1) (SegalGamma.hom_ext (by decide))
      (exchangePoint hC τ).snd_eq (exchangePoint hC τ').snd_eq τ.fst_eq τ'.fst_eq)).trans hu
  have h₂ := (congrArg hoCat.homMk (image (h := gammaFold) (g := gammaFold)
      (SegalGamma.hom_ext (by decide))
      (exchangePoint hC τ).third_eq (exchangePoint hC τ').third_eq τ.third_eq τ'.third_eq)).trans
    (congrArg hoCat.homMk hu'')
  rw [← cancel_epi (pointHom hC (exchangePoint hC τ))]
  exact (homMk_tensorSpan_comp hC (exchangePoint hC τ) (exchangePoint hC τ') l k).trans
    ((congrArg₂ (fun x y => (x ⊗ₘ y) ≫ pointHom hC (exchangePoint hC τ')) h₀ h₁).symm.trans
      (h.symm.trans (congrArg (pointHom hC (exchangePoint hC τ) ≫ ·) h₂)))

/-! ### Units -/

/-- The unit of the object over `⟨0⟩` under an object. -/
abbrev unitUnder (c : (C.obj (1 : ℕ)).Obj) : (C.obj (1 : ℕ)).Obj :=
  objMap (C.map (gammaToZero 1 ≫ gammaFromZero)) c

/-- The pair of a unit and an object. -/
def tensorLeftUnit (c : (C.obj (1 : ℕ)).Obj) : (tensorSpan hC).Point (unitUnder c) c c where
  pt := objMap (C.map (SegalGamma.ofFun ![2])) c
  fst_eq := congrArg (fun φ => objMap φ c)
    ((C.map_comp (SegalGamma.ofFun ![2]) (SegalGamma.segalMorphism 2 0)).symm.trans
      (congrArg C.map (SegalGamma.hom_ext (by decide))))
  snd_eq := congrArg (fun φ => objMap φ c)
    ((C.map_comp (SegalGamma.ofFun ![2]) (SegalGamma.segalMorphism 2 1)).symm.trans
      ((congrArg C.map (SegalGamma.hom_ext (by decide) : _ =
        @CategoryStruct.id SegalGamma _ (1 : ℕ))).trans (C.map_id _)))
  third_eq := congrArg (fun φ => objMap φ c)
    ((C.map_comp (SegalGamma.ofFun ![2]) gammaFold).symm.trans
      ((congrArg C.map (SegalGamma.hom_ext (by decide) : _ =
        @CategoryStruct.id SegalGamma _ (1 : ℕ))).trans (C.map_id _)))

/-- The pair of an object and a unit. -/
def tensorRightUnit (c : (C.obj (1 : ℕ)).Obj) : (tensorSpan hC).Point c (unitUnder c) c where
  pt := objMap (C.map (SegalGamma.ofFun ![1])) c
  fst_eq := congrArg (fun φ => objMap φ c)
    ((C.map_comp (SegalGamma.ofFun ![1]) (SegalGamma.segalMorphism 2 0)).symm.trans
      ((congrArg C.map (SegalGamma.hom_ext (by decide) : _ =
        @CategoryStruct.id SegalGamma _ (1 : ℕ))).trans (C.map_id _)))
  snd_eq := congrArg (fun φ => objMap φ c)
    ((C.map_comp (SegalGamma.ofFun ![1]) (SegalGamma.segalMorphism 2 1)).symm.trans
      (congrArg C.map (SegalGamma.hom_ext (by decide))))
  third_eq := congrArg (fun φ => objMap φ c)
    ((C.map_comp (SegalGamma.ofFun ![1]) gammaFold).symm.trans
      ((congrArg C.map (SegalGamma.hom_ext (by decide) : _ =
        @CategoryStruct.id SegalGamma _ (1 : ℕ))).trans (C.map_id _)))

/-- The units over objects are units of the monoidal structure. -/
def unitUnderIso (c : (C.obj (1 : ℕ)).Obj) :
    letI := tensorCategory hC
    hoCat.mk (unitUnder c) ≅ 𝟙_ (hoCat (C.obj (1 : ℕ))) :=
  ((FusionFieldTheory.segalDiagram_hoDiagram hC).baseIso (m := 1) (hoCat.mk c)).symm

/-- Whiskering the pairs with units by some invertible arrow is the identity. -/
theorem exists_whiskerFst_tensorLeftUnit (c c' : (C.obj (1 : ℕ)).Obj) :
    ∃ e : hoCat ((C.obj (1 : ℕ)).homSpace (unitUnder c) (unitUnder c')),
      IsIso (hoCat.homMk e.as) ∧ Nonempty ((tensorSpan hC).whiskerFst
        (tensorLeftUnit hC c) (tensorLeftUnit hC c') e ≅ 𝟭 _) := by
  have hw : ∀ K, IsWeakEquivalence ((toPoint (C.obj (0 : ℕ))).app K) := fun K => by
    have h := (hC.1.isWeakEquivalence_toUnit_obj_zero K).comp
      (isWeakEquivalence_of_isIso ((Limits.IsTerminal.uniqueUpToIso
        CartesianMonoidalCategory.isTerminalTensorUnit SSet.stdSimplex.isTerminalObj₀).hom))
    exact (congrArg IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mp h
  obtain ⟨k, hk, hi⟩ := exists_arrowComp_unit (n := 1) (tensorSpan hC).isPairSpan
    (C.map (SegalGamma.ofFun ![2])) (C.map (gammaToZero 1)) (C.map gammaFromZero)
    (hC.2 (0 : ℕ)).1 hw
    ((C.map_comp _ _).symm.trans ((congrArg C.map (SegalGamma.hom_ext (by decide))).trans
      (C.map_comp _ _)))
    ((C.map_comp _ _).symm.trans
      ((congrArg C.map (SegalGamma.hom_ext (by decide) : _ =
        @CategoryStruct.id SegalGamma _ (1 : ℕ))).trans (C.map_id _)))
    ((C.map_comp _ _).symm.trans
      ((congrArg C.map (SegalGamma.hom_ext (by decide) : _ =
        @CategoryStruct.id SegalGamma _ (1 : ℕ))).trans (C.map_id _)))
    (tensorLeftUnit hC c) (tensorLeftUnit hC c') rfl rfl
  exact ⟨hoCat.mk k, hk, hi⟩

end HigherFusion

end
