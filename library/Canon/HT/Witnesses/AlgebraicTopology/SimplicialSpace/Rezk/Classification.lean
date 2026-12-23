import Canon.AlgebraicTopology.SimplicialSpace.Rezk.Classification
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra MorphismProperty SSet.modelCategoryQuillen

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.SimplicialSpace.Rezk.Classification

/-- Simplicial spaces (bisimplicial sets). -/
abbrev SSpace := SimplicialObject SSet.{0}

/-- The external product `A ⊠ K`, `(A ⊠ K)_p = A_p × K`. -/
def box : SSet.{0} ⥤ SSet.{0} ⥤ SSpace :=
  SSet.discreteSpace ⋙ curriedTensor SSpace ⋙
    (Functor.whiskeringLeft _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)

/-- The indices `(n, k, i)` of the maps
`∂Δ[n] ⊠ Δ[k+1] ∪ Δ[n] ⊠ Λ[k+1, i] ⟶ Δ[n] ⊠ Δ[k+1]`. -/
abbrev Idx := Σ (_ : ℕ) (k : ℕ), Fin (k + 2)

/-- The pushout-product square of `∂Δ[n] ⟶ Δ[n]` and `Λ[k+1, i] ⟶ Δ[k+1]` for `⊠`. -/
def boxSq (t : Idx) : box.PushoutObjObj (∂Δ[t.1].ι) (Λ[t.2.1 + 1, t.2.2].ι) :=
  Functor.PushoutObjObj.ofHasPushout _ _ _

/-- The generating Reedy trivial cofibrations of simplicial spaces. -/
def reedyJ : MorphismProperty SSpace := ofHoms (fun t : Idx ↦ (boxSq t).ι)

/-- Every simplicial space is `κ`-presentable for some regular `κ`. -/
theorem exists_presentable (X : SSpace) :
    ∃ (κ : Cardinal.{0}) (_ : Fact κ.IsRegular), IsCardinalPresentable X κ :=
  (inferInstance : IsPresentable.{0} X).exists_cardinal

/-- A regular cardinal for which every source of `reedyJ` is presentable. -/
def kappa : Cardinal.{0} :=
  Order.succ (max Cardinal.aleph0
    (⨆ t : Idx, (exists_presentable (boxSq t).pt).choose))

theorem kappa_isRegular : kappa.IsRegular :=
  Cardinal.isRegular_succ (le_max_left _ _)

instance : Fact kappa.IsRegular := ⟨kappa_isRegular⟩

theorem isCardinalPresentable_boxSq (t : Idx) : IsCardinalPresentable (boxSq t).pt kappa := by
  obtain ⟨h₁, h₂⟩ := (exists_presentable (boxSq t).pt).choose_spec
  have hle : (exists_presentable (boxSq t).pt).choose ≤ kappa :=
    ((le_ciSup (Cardinal.bddAbove_of_small (s := Set.range _)) t).trans
      (le_max_right _ _)).trans (Order.le_succ _)
  exact isCardinalPresentable_of_le _ hle

instance : HasSmallObjectArgument.{0} reedyJ := by
  have : Nonempty kappa.ord.ToType := by simpa using kappa_isRegular.ne_zero
  have := WellFoundedLT.toOrderBot kappa.ord.ToType
  exact ⟨kappa, inferInstance, inferInstance,
    { isSmall := by rw [reedyJ]; infer_instance
      preservesColimit := fun {A _ _ _} _ hi _ _ ↦ by
        obtain ⟨t⟩ := hi
        have := isCardinalPresentable_boxSq t
        have := preservesColimitsOfShape_of_isCardinalPresentable (boxSq t).pt kappa
          kappa.ord.ToType
        infer_instance }⟩

/-- `X ↦ (X ⟶ ⊤)`. -/
def toTerminalArrow : SSpace ⥤ Arrow SSpace where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _) (by simp)

/-- The functorial factorization given by the small object argument for `reedyJ`. -/
def factData : FunctorialFactorizationData reedyJ.rlp.llp reedyJ.rlp :=
  functorialFactorizationData _ _

/-- Each evaluation of a generating map `reedyJ` is an anodyne extension (a pushout
product of a monomorphism of discrete simplicial sets with a horn inclusion). -/
theorem anodyne_boxSq_app (t : Idx) (m : SimplexCategoryᵒᵖ) :
    SSet.anodyneExtensions ((boxSq t).ι.app m) := by
  let sq' : (curriedTensor SSet.{0}).PushoutObjObj
      ((Functor.const SimplexCategoryᵒᵖ).map (∂Δ[t.1].ι.app m)) Λ[t.2.1 + 1, t.2.2].ι :=
    { pt := (boxSq t).pt.obj m
      inl := (boxSq t).inl.app m
      inr := (boxSq t).inr.app m
      isPushout := (boxSq t).isPushout.map ((evaluation _ _).obj m)
      ι := (boxSq t).ι.app m
      inl_ι := NatTrans.congr_app (boxSq t).inl_ι m
      inr_ι := NatTrans.congr_app (boxSq t).inr_ι m }
  have : Mono ((Functor.const SimplexCategoryᵒᵖ).map (∂Δ[t.1].ι.app m)) := by
    rw [NatTrans.mono_iff_mono_app]
    intro
    exact inferInstanceAs (Mono (∂Δ[t.1].ι.app m))
  exact SSet.anodyneExtensions_pushoutObjObjι sq' (SSet.anodyneExtensions.horn_ι _)

/-- Maps with the left lifting property against `reedyJ.rlp` are levelwise anodyne. -/
theorem anodyne_app_of_llp {X Y : SSpace} (g : X ⟶ Y) (hg : reedyJ.rlp.llp g)
    (m : SimplexCategoryᵒᵖ) : SSet.anodyneExtensions (g.app m) := by
  intro E B p hp
  have adj := evaluationAdjunctionLeft SSet.{0} m
  rw [show g.app m = ((evaluation _ _).obj m).map g from rfl, adj.hasLiftingProperty_iff]
  apply hg
  rintro _ _ _ ⟨t⟩
  rw [← adj.hasLiftingProperty_iff]
  exact anodyne_boxSq_app t m p hp

section Anodyne

open SSet

/-- The value at vertex `0` of a simplex of `Δ[1]`. -/
def vert₀ {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj m) : Fin 2 :=
  (stdSimplex.objEquiv t).toOrderHom 0

/-- A simplex of `∂Δ[1]` is a degenerate vertex. -/
theorem boundary_eq_const {q : SimplexCategoryᵒᵖ} (t : (∂Δ[1] : SSet.{0}).obj q) :
    t.1 = (Δ[1] : SSet.{0}).map (q.unop.const _ 0).op (stdSimplex.obj₀Equiv.symm (vert₀ t.1)) := by
  induction q using Opposite.rec with | op q =>
  obtain ⟨d⟩ := q
  obtain ⟨t, ht⟩ := t
  rw [mem_boundary_iff_notMem_range] at ht
  obtain ⟨j, hj⟩ := ht
  refine SSet.stdSimplex.ext _ _ fun k => ?_
  change t k = t 0
  have h1 : t k ≠ j := fun h => hj ⟨k, h⟩
  have h2 : t 0 ≠ j := fun h => hj ⟨0, h⟩
  revert h1 h2
  generalize t k = a
  generalize t 0 = b
  fin_cases a <;> fin_cases b <;> fin_cases j <;> simp

/-- The vertex `ε` of `∂Δ[1]`. -/
def bdVert (ε : Fin 2) : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm ε, by
    rw [mem_boundary_iff_notMem_range]
    refine ⟨1 - ε, ?_⟩
    rintro ⟨k, hk⟩
    revert hk
    fin_cases ε <;> fin_cases k <;> decide⟩

/-- `lift (𝟙 A) (const (bdVert ε))` followed by the inclusion is the end `ε`. -/
theorem ι_bdVert (ε : Fin 2) {A : SSet.{0}} :
    lift (𝟙 A) (SSet.const (bdVert ε)) ≫ A ◁ ∂Δ[1].ι =
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{0}.symm ε)) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp; rfl

/-- The map `A ⊗ ∂Δ[1] ⟶ K` which is `f` at the end `0` and `g` at the end `1`. -/
def mix2 {A K : SSet.{0}} (f g : A ⟶ K) : A ⊗ (∂Δ[1] : SSet.{0}) ⟶ K where
  app m := ↾fun x => if vert₀ x.2.1 = 0 then f.app m x.1 else g.app m x.1
  naturality m m' θ := by
    ext ⟨x, t⟩
    change (if vert₀ ((Δ[1] : SSet.{0}).map θ t.1) = 0 then _ else _) =
      K.map θ (if _ then _ else _)
    have hv : vert₀ ((Δ[1] : SSet.{0}).map θ t.1) = vert₀ t.1 := by
      rw [boundary_eq_const t, ← Functor.map_comp_apply]
      rfl
    rw [hv]
    split_ifs
    · exact NatTrans.naturality_apply f θ x
    · exact NatTrans.naturality_apply g θ x

/-- The two ends of `mix2 f g` are `f` and `g`. -/
theorem ι_bdVert_mix2 (ε : Fin 2) {A K : SSet.{0}} (f g : A ⟶ K) :
    lift (𝟙 A) (SSet.const (bdVert ε)) ≫ mix2 f g = if ε = 0 then f else g := by
  fin_cases ε <;> ext m x <;> rfl

/-- Maps out of `A ⊗ ∂Δ[1]` are determined by their two ends. -/
theorem bd_ext {A K : SSet.{0}} {φ ψ : A ⊗ (∂Δ[1] : SSet.{0}) ⟶ K}
    (h : ∀ ε : Fin 2, lift (𝟙 A) (SSet.const (bdVert ε)) ≫ φ =
      lift (𝟙 A) (SSet.const (bdVert ε)) ≫ ψ) : φ = ψ := by
  ext q ⟨x, t⟩
  have ht : t = (SSet.const (bdVert (vert₀ t.1)) : A ⟶ _).app q x :=
    Subtype.ext (boundary_eq_const t)
  have key := ConcreteCategory.congr_hom (NatTrans.congr_app (h (vert₀ t.1)) q) x
  change φ.app q (x, (SSet.const (bdVert (vert₀ t.1)) : A ⟶ _).app q x) =
    ψ.app q (x, (SSet.const (bdVert (vert₀ t.1)) : A ⟶ _).app q x) at key
  rw [← ht] at key
  exact key

/-- A homotopy from a map `Z ⊗ Δ[1] ⟶ Y` and its two ends. -/
def homotopyMk {Z Y : SSet.{0}} {f g : Z ⟶ Y} (h : Z ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) : SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by ext m ⟨⟨x, hx⟩, _⟩; exact hx.elim

/-- An anodyne extension `i` extends homotopies `i ≫ h ∼ i ≫ h'` into a Kan complex. -/
theorem homotopy_of_anodyne {A B K : SSet.{0}} [KanComplex K] {i : A ⟶ B}
    (hi : anodyneExtensions i) {h h' : B ⟶ K} (H : SSet.Homotopy (i ≫ h) (i ≫ h')) :
    Nonempty (SSet.Homotopy h h') := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{0}) i ∂Δ[1].ι
  have hw : i ▷ _ ≫ mix2 h h' = A ◁ ∂Δ[1].ι ≫ H.h := by
    apply bd_ext
    intro ε
    have e1 : lift (𝟙 A) (SSet.const (bdVert ε)) ≫ i ▷ _ =
        i ≫ lift (𝟙 B) (SSet.const (bdVert ε)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [reassoc_of% e1, ι_bdVert_mix2, ← Category.assoc, ι_bdVert]
    fin_cases ε
    · exact H.h₀.symm
    · exact H.h₁.symm
  have hA : anodyneExtensions sq.ι := anodyneExtensions_pushoutObjObjι' sq hi
  have := hA (terminal.from K) (by rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  have sq' : CommSq (sq.isPushout.desc _ _ hw) sq.ι (terminal.from K) (terminal.from _) :=
    ⟨by subsingleton⟩
  refine ⟨homotopyMk sq'.lift ?_ ?_⟩
  · change lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq'.lift = h
    rw [← ι_bdVert 0, Category.assoc,
      show B ◁ ∂Δ[1].ι = sq.inl ≫ sq.ι from sq.inl_ι.symm, Category.assoc, sq'.fac_left,
      sq.isPushout.inl_desc, ι_bdVert_mix2]
    rfl
  · change lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq'.lift = h'
    rw [← ι_bdVert 1, Category.assoc,
      show B ◁ ∂Δ[1].ι = sq.inl ≫ sq.ι from sq.inl_ι.symm, Category.assoc, sq'.fac_left,
      sq.isPushout.inl_desc, ι_bdVert_mix2]
    rfl

/-- An anodyne extension is a weak equivalence. -/
theorem isWeakEquivalence_of_anodyne {A B : SSet.{0}} {i : A ⟶ B}
    (hi : anodyneExtensions i) : SSet.IsWeakEquivalence i := by
  intro K _
  have hext : ∀ g : A ⟶ K, ∃ h : B ⟶ K, i ≫ h = g := fun g => by
    have := hi (terminal.from K) (by rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
    have sq : CommSq g i (terminal.from K) (terminal.from B) := ⟨by subsingleton⟩
    exact ⟨sq.lift, sq.fac_left⟩
  refine ⟨fun g => ?_, fun h h' hh => ?_⟩
  · obtain ⟨h, rfl⟩ := hext g
    exact ⟨h, Relation.EqvGen.refl _⟩
  · suffices H : ∀ a a', Relation.EqvGen (fun a b : A ⟶ K ↦ Nonempty (SSet.Homotopy a b)) a a' →
        ∀ h h' : B ⟶ K, i ≫ h = a → i ≫ h' = a' →
          Relation.EqvGen (fun a b : B ⟶ K ↦ Nonempty (SSet.Homotopy a b)) h h' from
      H _ _ hh h h' rfl rfl
    intro a a' r
    induction r with
    | rel a b r =>
      intro h h' ha hb
      subst ha hb
      exact .rel _ _ (homotopy_of_anodyne hi r.some)
    | refl a =>
      intro h h' ha hb
      refine .rel _ _ (homotopy_of_anodyne hi (homotopyMk (fst _ _ ≫ i ≫ h) ?_ ?_))
      · simp
      · rw [hb, ← ha]; simp
    | symm a b _ ih =>
      intro h h' ha hb
      exact (ih h' h hb ha).symm
    | trans a b c _ _ ih₁ ih₂ =>
      intro h h' ha hc
      obtain ⟨m, hm⟩ := hext b
      exact .trans _ _ _ (ih₁ h m ha hm) (ih₂ m h' hm hc)

end Anodyne

section Weighted

variable {A A' K K' : SSet.{0}} {X : SSpace}

/-- The map `A ⊠ K ⟶ X` adjoint to `ψ : K ⟶ {A, X}`. -/
def toBox (ψ : K ⟶ A.weightedLimObjObj X) : (box.obj A).obj K ⟶ X where
  app p :=
    { app q := ↾fun x => (ψ ≫ A.weightedLimObjObjπ X x.1).app q x.2
      naturality q q' θ := by
        ext x
        exact NatTrans.naturality_apply (ψ ≫ A.weightedLimObjObjπ X x.1) θ x.2 }
  naturality p p' θ := by
    ext q x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ψ ≫= Functor.weightedLimObjObj_w A X (show A.obj p from x.1) θ) q) x.2).symm

/-- The component `K ⟶ X_p` at `a ∈ A_p` of the map adjoint to `φ : A ⊠ K ⟶ X`. -/
def boxComp (φ : (box.obj A).obj K ⟶ X) {p : SimplexCategoryᵒᵖ} (a : A.obj p) : K ⟶ X.obj p where
  app q := ↾fun k => (φ.app p).app q (show (((box.obj A).obj K).obj p).obj q from (a, k))
  naturality q q' θ := by
    ext k
    exact NatTrans.naturality_apply (φ.app p) θ
      (show (((box.obj A).obj K).obj p).obj q from (a, k))

theorem boxComp_w (φ : (box.obj A).obj K ⟶ X) {p p' : SimplexCategoryᵒᵖ} (a : A.obj p)
    (θ : p ⟶ p') : boxComp φ a ≫ X.map θ = boxComp φ (A.map θ a) := by
  ext q k
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality θ) q)
    (show (((box.obj A).obj K).obj p).obj q from (a, k))).symm

/-- The map `K ⟶ {A, X}` adjoint to `φ : A ⊠ K ⟶ X`. -/
def fromBox (φ : (box.obj A).obj K ⟶ X) : K ⟶ A.weightedLimObjObj X :=
  (A.isLimitWeightedLimCone X).lift (fun _ a => boxComp φ a) (fun _ _ a θ => boxComp_w φ a θ)

theorem fromBox_π (φ : (box.obj A).obj K ⟶ X) {p : SimplexCategoryᵒᵖ} (a : A.obj p) :
    fromBox φ ≫ A.weightedLimObjObjπ X a = boxComp φ a :=
  Functor.isLimitWeightedLimCone_fac _ _ _ _ _

theorem fromBox_toBox (ψ : K ⟶ A.weightedLimObjObj X) : fromBox (toBox ψ) = ψ := by
  apply Functor.weightedLimObjObj.hom_ext
  intro p a
  rw [fromBox_π]
  rfl

theorem whisker_toBox (f : K' ⟶ K) (ψ : K ⟶ A.weightedLimObjObj X) :
    (box.obj A).map f ≫ toBox ψ = toBox (f ≫ ψ) := rfl

theorem map_toBox (i : A' ⟶ A) (ψ : K ⟶ A.weightedLimObjObj X) :
    (box.map i).app K ≫ toBox ψ = toBox (ψ ≫ Functor.weightedLimFlipObjMap i X) := by
  ext p q x
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (ψ ≫= Functor.weightedLimObjObjMap_π i X (show A'.obj p from x.1)) q) x.2).symm

theorem fromBox_whisker (f : K' ⟶ K) (φ : (box.obj A).obj K ⟶ X) :
    fromBox ((box.obj A).map f ≫ φ) = f ≫ fromBox φ := by
  apply Functor.weightedLimObjObj.hom_ext
  intro p a
  rw [fromBox_π, Category.assoc, fromBox_π]
  rfl

theorem fromBox_map (i : A' ⟶ A) (φ : (box.obj A).obj K ⟶ X) :
    fromBox ((box.map i).app K ≫ φ) = fromBox φ ≫ Functor.weightedLimFlipObjMap i X := by
  apply Functor.weightedLimObjObj.hom_ext
  intro p a
  rw [fromBox_π, Category.assoc, Functor.weightedLimObjObjMap_π, fromBox_π]
  rfl

end Weighted

/-- A simplicial space with the right lifting property against `reedyJ` is Reedy
fibrant. -/
theorem isReedyFibrantSpace_of_rlp (X : SSpace) (q : X ⟶ ⊤_ SSpace) (hX : reedyJ.rlp q) :
    X.IsReedyFibrantSpace := by
  intro _ _ _ hb
  obtain ⟨n⟩ := hb
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro _ _ _ hj
  simp only [J, iSup_iff] at hj
  obtain ⟨k, ⟨i⟩⟩ := hj
  constructor
  intro u v sq
  let t : Idx := ⟨n, k, i⟩
  have hw : (box.map ∂Δ[n].ι).app Λ[k + 1, i] ≫ toBox u =
      (box.obj ∂Δ[n]).map Λ[k + 1, i].ι ≫ toBox v := by
    rw [map_toBox, whisker_toBox, sq.w]
  have := hX (boxSq t).ι ⟨t⟩
  have sq₂ : CommSq ((boxSq t).isPushout.desc (toBox u) (toBox v) hw) (boxSq t).ι q
      (terminal.from _) := ⟨by subsingleton⟩
  refine ⟨⟨{ l := fromBox sq₂.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← fromBox_whisker, ← (boxSq t).inl_ι, Category.assoc, sq₂.fac_left,
      IsPushout.inl_desc, fromBox_toBox]
  · rw [← fromBox_map, ← (boxSq t).inr_ι, Category.assoc, sq₂.fac_left,
      IsPushout.inr_desc, fromBox_toBox]

/-- A functorial Reedy fibrant replacement of simplicial spaces, by the small object argument for
the generating Reedy trivial cofibrations `∂Δ[n] ⊠ Δ[k+1] ∪ Δ[n] ⊠ Λ[k+1, i] ⟶ Δ[n] ⊠ Δ[k+1]`:
`X ⟶ R X` is a transfinite composite of pushouts of these maps, hence levelwise anodyne, hence a
levelwise weak equivalence, and `R X ⟶ *` lifts against them, hence every
`{Δ[n], R X} ⟶ {∂Δ[n], R X}` is a Kan fibration.
See more: Rezk, A model for the homotopy theory of homotopy theory, §8, unnumbered (the
replacement `N^f(M)`; the Reedy model structure of §2.4). -/
def reedyFibrantReplacement :
    CategoryTheory.SimplicialObject.FunctorialReedyFibrantReplacement.{0} where
  functor := toTerminalArrow ⋙ factData.Z
  ι :=
    { app X := factData.i.app (toTerminalArrow.obj X)
      naturality _ _ f := factData.i.naturality (toTerminalArrow.map f) }
  reedyWeakEquivalence _ n :=
    isWeakEquivalence_of_anodyne (anodyne_app_of_llp _ (factData.hi _) n)
  reedyFibrant X :=
    isReedyFibrantSpace_of_rlp _ (factData.p.app (toTerminalArrow.obj X)) (factData.hp _)

end HT.Witnesses.AlgebraicTopology.SimplicialSpace.Rezk.Classification
