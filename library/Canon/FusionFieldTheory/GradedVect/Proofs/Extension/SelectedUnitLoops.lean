/-
Two different arrows at a selected unit, from those between values and the loops.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowTranspose
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ConstantSelection
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.LabelPurity
import Canon.FusionFieldTheory.Proofs.Adjoints.ReflectConjugate
import Canon.FusionFieldTheory.Proofs.Boundary.UnitAdjoint
import Canon.FusionFieldTheory.Proofs.Extension.PartAdjointArrows
import Canon.FusionFieldTheory.Proofs.Extension.RelationTranspose
import Canon.FusionFieldTheory.Proofs.Powers.CirclePart
import Canon.Lemmas.FusionFieldTheory.Labels.VectObjects

/-!
# The loops at a selected unit

In a part on semisimple labels every cell between endomorphisms of an object of the model has a
transpose, and two different arrows pass from the identity to the cell followed by another exactly
when they pass from the transpose, also in constant families over the circle. Read in the
presentation, the transpose of the unit at a selected endomorphism `j` is a closed label `l` with a
non-zero morphism to `j`, as the unit has non-zero value at `j`. So a morphism from `j` fixed by a
loop gives one from `l`, and what the loop selects is selected by the unit.

## Main results

* `FusionFieldTheory.Extension.exists_transpose`: **transposes in a part and in its loops.**
* `FusionFieldTheory.Extension.hasTwoCells_id_comp_of_loops`: **the selected unit.**
-/

open CategoryTheory Simplicial Opposite Module HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace TensorCat CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open FusionFieldTheory.Dualizable (TCReading HasEdgesIn EdgeClasses separableEdges)
open FusionFieldTheory.Powers
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D)
  {Fc : Set (EdgeClasses A)} (hFc : Fc ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn Fc m K z)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D)))}
  {hMK : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
  {hMAK : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom circle))}

section Generic

universe v v' u'

variable {Y Y' : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y)
  (hY' : IsCompleteNFoldSegal Y') (κ : Y ⟶ Y') {H₀ : Type u'} [Category.{v} H₀] {H : Type u'}
  [Category.{v'} H] {Ψ₀ : hoCat Y ⥤ H₀} (Ψ : hoCat Y' ⥤ H) [Ψ.Full] {T : H₀ ⥤ H}
  (e : Ψ₀ ⋙ T ≅ hoCat.map κ ⋙ Ψ) (rel : ∀ {f g : H}, (f ⟶ g) → (f ⟶ g) → Prop)
  (hiso : ∀ {f g f' g' : H} (i : f ≅ f') (j : g ≅ g') (p q : f ⟶ g),
    rel (i.inv ≫ p ≫ j.hom) (i.inv ≫ q ≫ j.hom) ↔ rel p q)
  {x y : Y.Obj}
  (hrel : ∀ p q : (Y'.homSpace (objMap κ x) (objMap κ x)).Obj,
    rel (Ψ.map (hoCat.homMk p)) (Ψ.map (hoCat.homMk q)) ↔
      Nontrivial (hoCat.mk p ⟶ hoCat.mk q))
  (hrel' : ∀ p q : (Y'.homSpace (objMap κ y) (objMap κ x)).Obj,
    rel (Ψ.map (hoCat.homMk p)) (Ψ.map (hoCat.homMk q)) ↔
      Nontrivial (hoCat.mk p ⟶ hoCat.mk q))
  {F G : H₀} (i : Ψ₀.obj (hoCat.mk x) ≅ F) (j : Ψ₀.obj (hoCat.mk y) ≅ G)
  {d : (Y.homSpace x y).Obj} {d' : (Y.homSpace y x).Obj}

include hY hY' e hiso hrel hrel' in
/-- Transposition along adjoint arrows, read along the image of the arrows. -/
theorem relation_map_id_comp_iff
    (adj : Bicategory.Adjunction (Dualizable.arr (n := 0) hY d) (Dualizable.arr (n := 0) hY d'))
    (v : T.obj G ⟶ T.obj F) :
    rel (𝟙 (T.obj F)) (T.map (i.inv ≫ Ψ₀.map (hoCat.homMk d) ≫ j.hom) ≫ v) ↔
      rel (T.map (j.inv ≫ Ψ₀.map (hoCat.homMk d') ≫ i.hom)) v := by
  obtain ⟨adjK⟩ := Dualizable.nonempty_adjunction_arr_objMap (n := 0) hY adj κ hY'
  let i' : Ψ.obj (hoCat.mk (objMap κ x)) ≅ T.obj F := (e.app (hoCat.mk x)).symm ≪≫ T.mapIso i
  let j' : Ψ.obj (hoCat.mk (objMap κ y)) ≅ T.obj G := (e.app (hoCat.mk y)).symm ≪≫ T.mapIso j
  have hd : ∀ {a b : Y.Obj} (t : (Y.homSpace a b).Obj),
      T.map (Ψ₀.map (hoCat.homMk t)) = e.hom.app (hoCat.mk a) ≫
        Ψ.map (hoCat.homMk (objMap (homSpaceMapOfEq κ rfl rfl) t)) ≫
          e.inv.app (hoCat.mk b) := fun t => by
    exact (NatIso.naturality_2 e (hoCat.homMk t)).symm.trans
      (congrArg (fun q => e.hom.app (hoCat.mk _) ≫ Ψ.map q ≫ e.inv.app (hoCat.mk _))
        (hoCat.map_map_homMk κ t))
  have h := relation_id_comp_iff hY' Ψ rel hiso hrel hrel' i' j' adjK v
  have key : ∀ {a b : Y.Obj} {F₁ G₁ : H₀} (i : Ψ₀.obj (hoCat.mk a) ≅ F₁)
      (j : Ψ₀.obj (hoCat.mk b) ≅ G₁) (t : (Y.homSpace a b).Obj),
      T.map (i.inv ≫ Ψ₀.map (hoCat.homMk t) ≫ j.hom) =
        ((e.app (hoCat.mk a)).symm ≪≫ T.mapIso i).inv ≫
          Ψ.map (hoCat.homMk (objMap (homSpaceMapOfEq κ rfl rfl) t)) ≫
            ((e.app (hoCat.mk b)).symm ≪≫ T.mapIso j).hom := fun i j t => by
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Iso.app_hom,
      Iso.app_inv, Functor.mapIso_inv, Functor.mapIso_hom, Category.assoc, Functor.map_comp]
    exact congrArg (T.map i.inv ≫ ·) ((congrArg (· ≫ T.map j.hom) (hd t)).trans
      ((Category.assoc _ _ _).trans (congrArg (e.hom.app _ ≫ ·) (Category.assoc _ _ _))))
  rw [key i j d, key j i d']
  exact h

end Generic

section Transpose

include P hD hFc hι in
/-- Right adjoint arrows of a part at the loops of an object. -/
theorem exists_adjunction_arr_loops {x : (D.obj oneLabel).Obj} {X : NUpleSimplicialSpace.{0} 2}
    (hXD : (D.obj oneLabel).homSpace x x = X) (hX : IsCompleteNFoldSegal X) {u v : X.Obj}
    (d : (X.homSpace u v).Obj) :
    ∃ e : (X.homSpace v u).Obj, Nonempty (Bicategory.Adjunction (Dualizable.arr (n := 0) hX d)
      (Dualizable.arr (n := 0) hX e)) :=
  exists_adjunction_arr_part P hD hFc hι hXD hX d

variable {a : LabelBicat hM oneLabel}

include P hD hFc hι in
/-- **Transposes.** Every cell between endomorphisms of an object of the model of a part has a
transpose: two different arrows pass from the identity to the cell followed by another exactly
when they pass from the transpose, at the base and between constant families over the circle. -/
theorem exists_transpose {f g : a ⟶ a} (w : f ⟶ g) :
    ∃ n : g ⟶ f,
      (∀ m : g ⟶ f,
        HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
            (modelHom_comp_eq_id (identityArrow_arrowTarget D)) (𝟙 f) (w ≫ m) ↔
          HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
            (modelHom_comp_eq_id (identityArrow_arrowTarget D)) n m) ∧
      ∀ v : (targetMap hM hMK (constantModel circle _) oneLabel).map g ⟶
          (targetMap hM hMK (constantModel circle _) oneLabel).map f,
        HasTwoCells hMAK (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
            (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) (𝟙 _)
            ((targetMap hM hMK (constantModel circle _) oneLabel).map₂ w ≫ v) ↔
          HasTwoCells hMAK (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
            (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
            ((targetMap hM hMK (constantModel circle _) oneLabel).map₂ n) v := by
  let S := targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel
  obtain ⟨x, Ψ₀, Ψ, h₀, h₀s, h₁, ⟨e⟩, hrel₀, hrelK⟩ :=
    exists_constantSelection circle hD (hM := hM) (hMA := hMA) (hMK := hMK) (hMAK := hMAK) a
  let κ := homSpaceMap ((constantFamilies circle D).app oneLabel) x x
  have hX : IsCompleteNFoldSegal ((D.obj oneLabel).homSpace x x) :=
    isCompleteNFoldSegal_homSpace (hD.2 oneLabel) x x
  have hX' := isCompleteNFoldSegal_homSpace
    ((isSymmetricMonoidalComplete_powerTarget circle hD).2 oneLabel)
    (objMap ((constantFamilies circle D).app oneLabel) x)
    (objMap ((constantFamilies circle D).app oneLabel) x)
  obtain ⟨x₀, ⟨i⟩⟩ : ∃ x₀, Nonempty (Ψ₀.obj (hoCat.mk x₀) ≅ f) := by
    obtain ⟨x₀, hx₀⟩ := hoCat.mk_bijective.2 (Ψ₀.objPreimage f)
    exact ⟨x₀, ⟨eqToIso (congrArg Ψ₀.obj hx₀) ≪≫ Ψ₀.objObjPreimageIso f⟩⟩
  obtain ⟨y₀, ⟨j⟩⟩ : ∃ y₀, Nonempty (Ψ₀.obj (hoCat.mk y₀) ≅ g) := by
    obtain ⟨y₀, hy₀⟩ := hoCat.mk_bijective.2 (Ψ₀.objPreimage g)
    exact ⟨y₀, ⟨eqToIso (congrArg Ψ₀.obj hy₀) ≪≫ Ψ₀.objObjPreimageIso g⟩⟩
  obtain ⟨d, rfl⟩ := exists_map_homMk_eq hX Ψ₀ i j w
  refine (exists_adjunction_arr_loops P hD hFc hι (x := x) rfl hX d).elim fun d' hd' =>
    hd'.elim fun adj => ?_
  refine ⟨j.inv ≫ Ψ₀.map (hoCat.homMk d') ≫ i.hom, fun m => ?_, fun v => ?_⟩
  · have hz : ∀ {u₀ v₀ : ((D.obj oneLabel).homSpace x x).Obj}
        (p q : hoCat (((D.obj oneLabel).homSpace x x).homSpace u₀ v₀)),
        ∃ z : p ⟶ q, ∀ (i : p ≅ p) (j : q ≅ q), i.hom ≫ z ≫ j.hom = z := fun {u₀ v₀} => by
      obtain ⟨C, E, M, N, -, -, -, -, ⟨eq⟩, -⟩ := exists_twoHom_label P hD hFc hι u₀ v₀
      have := isEquivalence_threeFunctor P M N
      exact exists_forall_conj_eq_of_equivalence eq.functor
        (fun p q => exists_forall_conj_eq (threeFunctor P M N) p q)
    exact relation_id_comp_iff hX Ψ₀
      (fun {f g} p q => HasTwoCells hMA (modelHom_comp_eq_id (identityArrow_arrowSource D))
        (modelHom_comp_eq_id (identityArrow_arrowTarget D)) p q)
      (hasTwoCells_conj_iff _ _) (fun p q => hrel₀ p q (hz _ _)) (fun p q => hrel₀ p q (hz _ _))
      i j adj m
  · have hz : ∀ {u₀ v₀ : ((D.obj oneLabel).homSpace x x).Obj}
        (p q : hoCat (((((powerTarget circle).obj D).obj oneLabel).homSpace
          (objMap ((constantFamilies circle D).app oneLabel) x)
          (objMap ((constantFamilies circle D).app oneLabel) x)).homSpace
          (objMap κ u₀) (objMap κ v₀))),
        ∃ z : p ⟶ q, ∀ (i : p ≅ p) (j : q ≅ q), i.hom ≫ z ≫ j.hom = z :=
      fun {u₀ v₀} p q => (fixed_and_symm_powerTarget_part P hD hFc hι x x u₀ v₀ p q).1
    exact relation_map_id_comp_iff hX hX' κ Ψ e
      (fun {f g} p q => HasTwoCells hMAK
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) p q)
      (hasTwoCells_conj_iff _ _) (fun p q => hrelK p q (hz _ _)) (fun p q => hrelK p q (hz _ _))
      i j adj v

end Transpose

section Closed

variable {C' AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC' : IsSymmetricMonoidalComplete C'}
  {hAR : IsSymmetricMonoidalComplete AR} {i : C' ⟶ AR} {s t : AR ⟶ C'} (hs : i ≫ s = 𝟙 C')
  (ht : i ≫ t = 𝟙 C') {o p q : LabelBicat hC' oneLabel} (e : Bicategory.Equivalence o p)
  {c : p ⟶ q} {d : q ⟶ p}

/-- An invertible cell after changes nothing. -/
theorem hasTwoCells_comp_right_iff {f g g' : o ⟶ q} (j : g ≅ g') (x y : f ⟶ g) :
    HasTwoCells hAR hs ht (x ≫ j.hom) (y ≫ j.hom) ↔ HasTwoCells hAR hs ht x y := by
  simpa using hasTwoCells_conj_iff hs ht (Iso.refl f) j x y

/-- Closed cells moved along an equivalence have two different arrows exactly when the cells
have. -/
theorem hasTwoCells_conjugate_iff {m : p ⟶ p} (x y : m ⟶ 𝟙 p) :
    HasTwoCells hAR hs ht (e.hom ◁ (x ▷ e.inv ≫ (λ_ e.inv).hom) ≫ e.unit.inv)
        (e.hom ◁ (y ▷ e.inv ≫ (λ_ e.inv).hom) ≫ e.unit.inv) ↔
      HasTwoCells hAR hs ht x y :=
  (hasTwoCells_comp_right_iff hs ht e.unit.symm _ _).trans
    ((hasTwoCells_whiskerLeft_iff hs ht ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩ _ _).trans
      ((hasTwoCells_comp_right_iff hs ht (λ_ e.inv) _ _).trans
        (hasTwoCells_whiskerRight_iff hs ht ⟨e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩ _ _)))

/-- Every cell to the identity of a moved object is moved along the equivalence from a cell closed
by the counit. -/
theorem exists_conjugate_counit (adj : d ⊣ c) (z : e.hom ≫ (c ≫ d) ≫ e.inv ⟶ 𝟙 o) :
    ∃ k : c ⟶ c, e.hom ◁ ((k ▷ d ≫ adj.counit) ▷ e.inv ≫ (λ_ e.inv).hom) ≫ e.unit.inv = z := by
  obtain ⟨y, hy⟩ := ((Bicategory.precompEquivalenceOfIso e.unit e.counit o).fullyFaithfulFunctor
    |>.map_bijective ((c ≫ d) ≫ e.inv) e.inv).2 (z ≫ e.unit.hom)
  obtain ⟨x, hx⟩ := ((Bicategory.postcompEquivalenceOfIso e.counit.symm e.unit.symm p
    ).fullyFaithfulFunctor.map_bijective (c ≫ d) (𝟙 p)).2 (y ≫ (λ_ e.inv).inv)
  change e.hom ◁ y = _ at hy
  change x ▷ e.inv = _ at hx
  refine ⟨adj.homEquiv₂ x ≫ (λ_ c).hom, ?_⟩
  have hk : (adj.homEquiv₂ x ≫ (λ_ c).hom) ▷ d ≫ adj.counit = x := adj.homEquiv₂.injective (by
    rw [Boundary.homEquiv₂_whiskerRight_comp, show adj.homEquiv₂ adj.counit = (λ_ c).inv by
      simpa [Bicategory.Adjunction.homEquiv₂_apply, Bicategory.rightZigzag, bicategoricalComp]
        using congrArg ((ρ_ c).inv ≫ ·) adj.right_triangle]
    simp)
  rw [hk, show x ▷ e.inv ≫ (λ_ e.inv).hom = y from (Iso.comp_inv_eq (λ_ e.inv)).1 hx.symm ▸ rfl]
  exact ((congrArg (· ≫ e.unit.inv) hy).trans ((Category.assoc _ _ _).trans
    ((congrArg (z ≫ ·) e.unit.hom_inv_id).trans (Category.comp_id z))))

omit [CharZero k]

variable {R : TCReading k (LabelBicat hC' oneLabel)} {E : FinTensorCat.{0, 0, 1} k}
  {M : FinBimodCat k (FinTensorCat.vect k) E} {N : FinBimodCat k E (FinTensorCat.vect k)}
  (e' : Bicategory.Equivalence o (R.pt (FinTensorCat.vect k)))
  (adj' : R.one N ⊣ R.one M) {o' o'' : o ⟶ o}
  (K : o' ≅ e'.hom ≫ (R.one M ≫ R.one N) ≫ e'.inv) (J : o'' ≅ 𝟙 o)

/-- Every cell between conjugates is that of a closed label. -/
theorem exists_label_conjugate (z : o' ⟶ o'') :
    ∃ l : M ⟶ M, z = K.hom ≫ e'.hom ◁ ((R.two l ▷ R.one N ≫ adj'.counit) ▷ e'.inv ≫
      (λ_ e'.inv).hom) ≫ e'.unit.inv ≫ J.inv := by
  obtain ⟨m, hm⟩ := exists_conjugate_counit e' adj' (K.inv ≫ z ≫ J.hom)
  obtain ⟨l, rfl⟩ := R.exists_two m
  refine ⟨l, ?_⟩
  have h := congrArg (fun t => K.hom ≫ t ≫ J.inv) hm
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] at h
  exact h.symm

variable (hR : ∀ {C D : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C D} (x y : M ⟶ N),
  HasTwoCells hAR hs ht (R.two x) (R.two y) ↔ Nontrivial (x ⟶ y))

include hR in
/-- Two different arrows between cells of closed labels are two different transformations. -/
theorem hasTwoCells_label_conjugate_iff (l l' : M ⟶ M) :
    HasTwoCells hAR hs ht
        (K.hom ≫ e'.hom ◁ ((R.two l ▷ R.one N ≫ adj'.counit) ▷ e'.inv ≫ (λ_ e'.inv).hom) ≫
          e'.unit.inv ≫ J.inv)
        (K.hom ≫ e'.hom ◁ ((R.two l' ▷ R.one N ≫ adj'.counit) ▷ e'.inv ≫ (λ_ e'.inv).hom) ≫
          e'.unit.inv ≫ J.inv) ↔
      Nontrivial (l ⟶ l') := by
  rw [hasTwoCells_comp_iff hs ht K, ← Category.assoc _ e'.unit.inv, ← Category.assoc _ e'.unit.inv,
    ← Iso.symm_hom J, hasTwoCells_comp_right_iff hs ht, hasTwoCells_conjugate_iff hs ht e']
  have h := Boundary.hasTwoCells_counit_iff (hA := hAR) hs ht adj' (Iso.refl _) (R.two l)
    (R.two l') adj'.counit
  simp only [Iso.refl_hom, Category.id_comp, show adj'.homEquiv₂ adj'.counit = (λ_ _).inv by
      simpa [Bicategory.Adjunction.homEquiv₂_apply, Bicategory.rightZigzag, bicategoricalComp]
        using congrArg ((ρ_ (R.one M)).inv ≫ ·) adj'.right_triangle,
    Iso.inv_hom_id, Category.comp_id] at h
  exact h.trans (hR l l')

include hR in
/-- The conjugate of a unit with non-zero value has two different arrows from the identity. -/
theorem hasTwoCells_unit_conjugate {adjc : R.one M ⊣ R.one N} {U : o'' ⟶ o'}
    (hU : U ≫ K.hom = J.hom ≫ e'.unit.hom ≫
      e'.hom ◁ ((λ_ e'.inv).inv ≫ adjc.unit ▷ e'.inv))
    {j : M ⟶ M}
    {f₀ : FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)}
    (hf₀ : adjc.unit ≫ R.two j ▷ R.one N ≫ adj'.counit =
      (R.unit (FinTensorCat.vect k)).inv ≫ R.two f₀ ≫ (R.unit (FinTensorCat.vect k)).hom)
    (hne : finrank k ((show FGModuleCat.{0} k from
      f₀.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) :
    HasTwoCells hAR hs ht (𝟙 o'') (U ≫ K.hom ≫
      e'.hom ◁ ((R.two j ▷ R.one N ≫ adj'.counit) ▷ e'.inv ≫ (λ_ e'.inv).hom) ≫ e'.unit.inv ≫
        J.inv) := by
  let W := J ≪≫ e'.unit ≪≫ Bicategory.whiskerLeftIso e'.hom (λ_ e'.inv).symm
  have key : ∀ z : 𝟙 (R.pt (FinTensorCat.vect k)) ⟶ 𝟙 _,
      (J.hom ≫ e'.unit.hom ≫ e'.hom ◁ ((λ_ e'.inv).inv ≫ z ▷ e'.inv ≫ (λ_ e'.inv).hom) ≫
        e'.unit.inv ≫ J.inv) =
      W.hom ≫ e'.hom ◁ (z ▷ e'.inv) ≫ W.inv := fun z => by simp [W]
  have h₁ : (𝟙 o'' : o'' ⟶ o'') = W.hom ≫ e'.hom ◁ (𝟙 (𝟙 _) ▷ e'.inv) ≫ W.inv := by simp
  have h₂ : U ≫ K.hom ≫ e'.hom ◁ ((R.two j ▷ R.one N ≫ adj'.counit) ▷ e'.inv ≫
      (λ_ e'.inv).hom) ≫ e'.unit.inv ≫ J.inv =
        W.hom ≫ e'.hom ◁ ((adjc.unit ≫ R.two j ▷ R.one N ≫ adj'.counit) ▷ e'.inv) ≫ W.inv := by
    rw [← key, reassoc_of% hU]
    simp
  rw [h₁, h₂, ← Iso.symm_hom W, hasTwoCells_comp_iff hs ht W, hasTwoCells_comp_right_iff hs ht,
    hasTwoCells_whiskerLeft_iff hs ht ⟨e'.inv, ⟨e'.unit⟩, ⟨e'.counit⟩⟩,
    hasTwoCells_whiskerRight_iff hs ht ⟨e'.hom, ⟨e'.counit.symm⟩, ⟨e'.unit.symm⟩⟩, hf₀]
  have h := hasTwoCells_conj_iff (hA := hAR) hs ht (R.unit (FinTensorCat.vect k))
    (R.unit (FinTensorCat.vect k)) (R.two (𝟙 _)) (R.two f₀)
  rw [hR] at h
  rw [R.two_id, Category.id_comp, Iso.inv_hom_id] at h
  refine h.2 ?_
  have := isEquivalence_evalUnit_vect (k := k) (FinBimodCat.regular (FinTensorCat.vect k))
  refine ((Functor.FullyFaithful.ofFullyFaithful
    (evalUnit (FinBimodCat.regular (FinTensorCat.vect k)))).homEquiv).nontrivial_congr.2 ?_
  obtain ⟨z, hz⟩ := Boundary.exists_ne_zero_from_unit _ hne
  exact ⟨⟨z, 0, hz⟩⟩

end Closed

section Unit

variable {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {hNA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows A)))}
  {R : TCReading k (LabelBicat hN oneLabel)}
  (hR : ∀ {C E : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C E} (x y : M ⟶ N),
    HasTwoCells hNA (modelHom_comp_eq_id (identityArrow_arrowSource A))
      (modelHom_comp_eq_id (identityArrow_arrowTarget A)) (R.two x) (R.two y) ↔ Nontrivial (x ⟶ y))
  {E : FinTensorCat.{0, 0, 1} k} {c : FinBimodCat k (FinTensorCat.vect k) E}
  {ev : FinBimodCat k E (FinTensorCat.vect k)} {a b : LabelBicat hM oneLabel} {f₁ : a ⟶ b}
  {f₂ : b ⟶ a}

include P hD hFc hι hR in
/-- **The selected unit.** Let `w` be the unit of the short edges, over the conjugate of a unit of
`c ⊣ ev` whose value at `j` is not zero, and let a non-zero morphism fixed by `θ` from a closed
label select `v` from the constant family of its cell. Then a split morphism from `j` fixed by `θ`
makes the unit select `v`: two different arrows pass from the identity to `w` followed by `v`. -/
theorem hasTwoCells_id_comp_of_loops
    (e₀ : Bicategory.Equivalence ((targetMap hM hN (modelMap (Functor.whiskerRight ι
        (truncation 2 1))) oneLabel).obj a) (R.pt (FinTensorCat.vect k)))
    (e₁ : Bicategory.Equivalence ((targetMap hM hN (modelMap (Functor.whiskerRight ι
        (truncation 2 1))) oneLabel).obj b) (R.pt E))
    (j₁ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₁ ≅
        (e₀.hom ≫ R.one c) ≫ e₁.inv)
    (j₂ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₂ ≅
        e₁.hom ≫ R.one ev ≫ e₀.inv)
    {adjc : R.one c ⊣ R.one ev} (adj' : R.one ev ⊣ R.one c) {adjU : f₁ ⊣ f₂}
    (hU : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂
        adjU.unit ≫ (conjugateMapCompIso (targetMap hM hN (modelMap (Functor.whiskerRight ι
        (truncation 2 1))) oneLabel) e₀ e₁ j₁ j₂).hom =
      ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).mapId a).hom
          ≫ e₀.unit.hom ≫
        e₀.hom ◁ ((λ_ e₀.inv).inv ≫ adjc.unit ▷ e₀.inv))
    {u j : c ⟶ c} {θ : u ⟶ u} (σ : j ⟶ u) [IsSplitMono σ] (hfix : σ ≫ θ = σ)
    {f₀ : FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)}
    (hf₀ : adjc.unit ≫ R.two j ▷ R.one ev ≫ adj'.counit =
      (R.unit (FinTensorCat.vect k)).inv ≫ R.two f₀ ≫ (R.unit (FinTensorCat.vect k)).hom)
    (hne : finrank k ((show FGModuleCat.{0} k from
      f₀.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0)
    {f g : a ⟶ a} (β : g ≅ f₁ ≫ f₂) (φ : f ≅ 𝟙 a) {w : f ⟶ g}
    (hw : w ≫ β.hom = φ.hom ≫ adjU.unit)
    {v : (targetMap hM hMK (constantModel circle _) oneLabel).map g ⟶
      (targetMap hM hMK (constantModel circle _) oneLabel).map f}
    (hloops : ∀ (l : c ⟶ c) (n₀ : f₁ ≫ f₂ ⟶ 𝟙 a),
      (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ n₀ =
          (conjugateMapCompIso (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1)))
          oneLabel) e₀ e₁ j₁ j₂).hom ≫
        e₀.hom ◁ ((R.two l ▷ R.one ev ≫ adj'.counit) ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫
          e₀.unit.inv ≫ ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1)))
              oneLabel).mapId a).inv →
      (∃ τ : l ⟶ u, τ ≠ 0 ∧ τ ≫ θ = τ) →
        HasTwoCells hMAK (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
          (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
          ((targetMap hM hMK (constantModel circle _) oneLabel).map₂ (β.hom ≫ n₀ ≫ φ.inv)) v) :
    HasTwoCells hMAK (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
      (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) (𝟙 _)
      ((targetMap hM hMK (constantModel circle _) oneLabel).map₂ w ≫ v) := by
  have hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D))) :=
    CobordismLow.Local.isSymmetricMonoidalComplete_curry_model
      (isSymmetricMonoidalComplete_fixLast hD ⦋1⦌)
  have hs := modelHom_comp_eq_id (identityArrow_arrowSource D)
  have ht := modelHom_comp_eq_id (identityArrow_arrowTarget D)
  have hsA := modelHom_comp_eq_id (identityArrow_arrowSource A)
  have htA := modelHom_comp_eq_id (identityArrow_arrowTarget A)
  have hΦ : ∀ {x y : a ⟶ a} (p q : x ⟶ y),
      HasTwoCells hNA hsA htA ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1)))
          oneLabel).map₂ p) ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1)))
          oneLabel).map₂ q) ↔ HasTwoCells hMA hs ht p q :=
    fun p q => hasTwoCells_modelPart_iff hι p q
  obtain ⟨n, hn, hnK⟩ := exists_transpose P hD hFc hι (hM := hM) (hMA := hMA) (hMK := hMK)
    (hMAK := hMAK) w
  obtain ⟨l, hl⟩ := exists_label_conjugate e₀ adj' (conjugateMapCompIso (targetMap hM hN (modelMap
      (Functor.whiskerRight ι (truncation 2 1))) oneLabel) e₀ e₁ j₁ j₂)
    ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).mapId a)
        ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ (β.inv
        ≫ n ≫ φ.hom))
  have : ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).mapFunctor
      a a).Full :=
    (full_faithful_modelMap (fun m K => (hι m _).1) (Dualizable.containsArrows_part hι) a a).1
  obtain ⟨m, hm⟩ : ∃ m : f₁ ≫ f₂ ⟶ 𝟙 a, (targetMap hM hN (modelMap (Functor.whiskerRight ι
      (truncation 2 1))) oneLabel).map₂ m =
      (conjugateMapCompIso (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1)))
          oneLabel) e₀ e₁ j₁ j₂).hom ≫
        e₀.hom ◁ ((R.two j ▷ R.one ev ≫ adj'.counit) ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫
          e₀.unit.inv ≫ ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1)))
              oneLabel).mapId a).inv :=
    ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).mapFunctor a
        a).map_surjective _
  have h0 : HasTwoCells hMA hs ht (𝟙 f) (w ≫ β.hom ≫ m ≫ φ.inv) := by
    have e : φ.hom ≫ (adjU.unit ≫ m) ≫ φ.inv = w ≫ β.hom ≫ m ≫ φ.inv := by
      rw [reassoc_of% hw, Category.assoc]
    have h := hasTwoCells_conj_iff (hA := hMA) hs ht φ.symm φ.symm (𝟙 (𝟙 a)) (adjU.unit ≫ m)
    simp only [Iso.symm_hom, Iso.symm_inv, Category.id_comp, Iso.hom_inv_id, e] at h
    refine h.2 ((hΦ _ _).1 ?_)
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_comp, hm]
    exact hasTwoCells_unit_conjugate hsA htA e₀ adj' _ _ hR hU hf₀ hne
  have h1 : HasTwoCells hMA hs ht (β.inv ≫ n ≫ φ.hom) m := by
    have h := hasTwoCells_conj_iff (hA := hMA) hs ht β φ n (β.hom ≫ m ≫ φ.inv)
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h
    exact h.2 ((hn _).1 h0)
  have h2 := (hΦ _ _).2 h1
  rw [hl, hm] at h2
  have : Nontrivial (l ⟶ j) :=
    (hasTwoCells_label_conjugate_iff hsA htA e₀ adj' _ _ hR l j).1 h2
  obtain ⟨τ, hτ⟩ := exists_ne (0 : l ⟶ j)
  have hK := hloops l _ hl ⟨τ ≫ σ, fun h => hτ (by
    simpa using congrArg (· ≫ retraction σ) h), by rw [Category.assoc, hfix]⟩
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at hK
  exact (hnK v).2 hK

end Unit

section Square

variable {C' AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC' : IsSymmetricMonoidalComplete C'}
  {hAR : IsSymmetricMonoidalComplete AR} {i : C' ⟶ AR} {s t : AR ⟶ C'} (hs : i ≫ s = 𝟙 C')
  (ht : i ≫ t = 𝟙 C') {e a : LabelBicat hC' oneLabel}

/-- **Beside a boundary.** At an invertible boundary `Q` two different arrows pass from the idle
value to a cell followed by the value beside `Q` of a cell `v` exactly when they pass from the
identity to the cell followed by `v`. -/
theorem hasTwoCells_whiskered_id_comp_iff {Q : e ⟶ a}
    (hQ : CobordismLow.DimensionTwo.DualPart.IsInvertible Q) {f g : a ⟶ a} (I : f ≅ 𝟙 a)
    (x : f ⟶ g) (v : g ⟶ f) {V : Q ≫ g ⟶ Q} (hV : Q ◁ (v ≫ I.hom) ≫ (ρ_ Q).hom = V) :
    HasTwoCells hAR hs ht (Q ◁ I.hom ≫ (ρ_ Q).hom) (Q ◁ x ≫ V) ↔
      HasTwoCells hAR hs ht (𝟙 f) (x ≫ v) := by
  rw [← hV, ← Bicategory.whiskerLeft_comp_assoc, hasTwoCells_comp_right_iff hs ht,
    hasTwoCells_whiskerLeft_iff hs ht hQ, ← Category.assoc]
  exact (Iff.of_eq (by rw [Category.id_comp])).trans
    (hasTwoCells_comp_right_iff hs ht I (𝟙 f) (x ≫ v))

/-- The arrow of the image of a pinned square over a cell is the image of the cell. -/
theorem edgeHom_imageAt_eq_map₂ {Z Z' : CobordismLow.Local.Diagram 2}
    {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
    {hZ' : IsSymmetricMonoidalComplete (Functor.curry.obj Z')} (ψ : Z ⟶ Z')
    {a b : LabelBicat hZ oneLabel} {f g : a ⟶ b} (w : f ⟶ g)
    {k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : cellArrowOf hZ w = HoArrow.ofEdge k)
    (hf : edgeSource (pinned (diagramCells Z') _⦋1⦌)
      (imageAt (pinnedMap (diagramCellsMap ψ)) k) =
        ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map f).edge)
    (hg : edgeTarget (pinned (diagramCells Z') _⦋1⦌)
      (imageAt (pinnedMap (diagramCellsMap ψ)) k) =
        ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map g).edge) :
    (HoPoint.edgeHom (p := ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map f).point)
      (q := ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map g).point)
      (imageAt (pinnedMap (diagramCellsMap ψ)) k) hf hg :
        (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map f ⟶
          (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map g) =
      (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map₂ w :=
  HoPoint.arrow_injective ((HoPoint.arrow_edgeHom _ _ _).trans
    (((HoArrow.map_ofEdge ((pinnedMap (diagramCellsMap ψ)).app (op ⦋1⦌)) k).symm.trans
      (congrArg (HoArrow.map _) hk.symm)).trans
        (cellArrowOf_targetHom (hC := hZ) (hC' := hZ') (Functor.curry.map ψ) rfl rfl w).symm))

end Square

end FusionFieldTheory.Extension
