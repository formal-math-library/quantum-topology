import Canon.Other.Proofs.HigherCategory.Quasicategory.Sifted
import Canon.Bridge.Proofs.TensorCat.TC.Universe.Fibration.Trivial
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Right fibrations and right anodyne maps

An inclusion into which the ambient simplicial set deforms, moving towards it and keeping it, is
right anodyne, so restriction of sections of right fibrations along it is a trivial fibration.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Limits Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

/-- The right fibrations, as a class of maps. -/
def rightFibrations_o : MorphismProperty SSet.{u} := fun _ _ q ↦ IsRightFibration_o q

/-- A map is right anodyne if it lifts on the left against the right fibrations. -/
def rightAnodyne : MorphismProperty SSet.{u} := rightFibrations_o.llp
deriving MorphismProperty.IsMultiplicative, MorphismProperty.RespectsIso,
  MorphismProperty.IsStableUnderCobaseChange, MorphismProperty.IsStableUnderTransfiniteComposition,
  MorphismProperty.IsStableUnderCoproducts, MorphismProperty.IsStableUnderRetracts

lemma rightAnodyne_horn {n : ℕ} {i : Fin (n + 2)} (hi : i ≠ 0) :
    rightAnodyne.{u} Λ[n + 1, i].ι :=
  fun _ _ _ hq ↦ hq n i (Fin.pos_iff_ne_zero.2 hi)

/-- A regular pairing which never uses an initial horn gives a right anodyne inclusion. -/
lemma Subcomplex.Pairing.rightAnodyne {X : SSet.{u}} {A : X.Subcomplex} (P : A.Pairing)
    [P.IsRegular]
    (hP : ∀ (x : P.II) {d : ℕ} (hd : x.1.dim = d), (P.isUniquelyCodimOneFace x).index hd ≠ 0) :
    SSet.rightAnodyne A.ι :=
  MorphismProperty.transfiniteCompositionsOfShape_le _ _ _
    ⟨P.rankFunction.relativeCellComplex.toTransfiniteCompositionOfShape, fun j hj ↦ by
      refine (?_ : (_ : MorphismProperty _) ≤ _ ) _
        (P.rankFunction.relativeCellComplex.attachCells j hj).pushouts_coproducts
      simp only [MorphismProperty.pushouts_le_iff, MorphismProperty.coproducts_le_iff]
      rintro _ _ _ ⟨c⟩
      exact rightAnodyne_horn (hP c.s rfl)⟩

lemma Subcomplex.Pairing.ofIso_index_ne_zero {X Y : SSet.{u}} {A : X.Subcomplex}
    {B : Y.Subcomplex} (P : A.Pairing) [P.IsProper] (e : Y ≅ X) (hA : A.preimage e.hom = B)
    (h : ∀ (x : P.II) {d : ℕ} (hd : x.1.dim = d), (P.isUniquelyCodimOneFace x).index hd ≠ 0)
    (x : (P.ofIso e hA).II) {d : ℕ} (hd : x.1.dim = d) :
    ((P.ofIso e hA).isUniquelyCodimOneFace x).index hd ≠ 0 := by
  obtain ⟨b, hb⟩ := x
  obtain ⟨a, rfl⟩ := (Subcomplex.N.orderIsoOfIso e hA).symm.surjective b
  simp only [ofIso_II, Set.mem_preimage, OrderIso.apply_symm_apply] at hb
  simpa only [P.ofIso_index e hA ⟨a, hb⟩ hd] using h ⟨a, hb⟩ hd

lemma Subcomplex.Pairing.op_index {X : SSet.{u}} {A : X.Subcomplex} (P : A.Pairing) [P.IsProper]
    (x : P.op.II) {d : ℕ} (hd : x.1.dim = d) :
    (P.op.isUniquelyCodimOneFace x).index hd =
      ((P.isUniquelyCodimOneFace ⟨_, x.2⟩).index hd).rev := by
  obtain ⟨⟨y, hy⟩, rfl⟩ : ∃ y : P.II, x = ⟨Subcomplex.N.opEquiv.symm y.1, y.2⟩ :=
    ⟨⟨_, x.2⟩, rfl⟩
  symm
  rw [← (P.op.isUniquelyCodimOneFace _).δ_eq_iff hd]
  subst hd
  simpa [S.cast] using! (P.isUniquelyCodimOneFace ⟨y, hy⟩).δ_index rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma Subcomplex.PairingCore.index_ne_last {X : SSet.{u}} {A : X.Subcomplex} (h : A.PairingCore)
    [h.IsProper] (hs : ∀ s, h.index s ≠ Fin.last _) (x : h.pairing.II) {d : ℕ}
    (hd : x.1.dim = d) : (h.pairing.isUniquelyCodimOneFace x).index hd ≠ Fin.last _ := by
  obtain ⟨s, rfl⟩ := h.equivII.surjective x
  subst hd
  simpa using hs s

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency.types false in
lemma prodStdSimplex.rightAnodyne_unionProd (n : ℕ) :
    SSet.rightAnodyne (Subcomplex.unionProd.{u} Λ[1, Fin.last 1] ∂Δ[n]).ι := by
  let P := (pairingCore.{u} (0 : Fin 1) n).pairing
  let e : Δ[1] ⊗ Δ[n] ≅ (Δ[1] ⊗ Δ[n] : SSet.{u}).op :=
    ((stdSimplex.opIso _).symm ⊗ᵢ (stdSimplex.opIso _).symm) ≪≫
        Functor.Monoidal.μIso opFunctor _ _
  have hA : (Subcomplex.unionProd.{u} Λ[1, (0 : Fin 1).castSucc] ∂Δ[n]).op.preimage e.hom =
      Subcomplex.unionProd Λ[1, Fin.last 1] ∂Δ[n] := by
    dsimp [e]
    rw [Subcomplex.preimage_comp, Subcomplex.preimage_op_unionProd,
      Subcomplex.preimage_unionProd, op_boundary, op_horn, Fin.rev_zero]
    rfl
  refine (P.op.ofIso e hA).rightAnodyne (Subcomplex.Pairing.ofIso_index_ne_zero P.op e hA ?_)
  have key : ∀ (y : P.II) {d : ℕ} (hy : y.1.dim = d),
      (P.isUniquelyCodimOneFace y).index hy ≠ Fin.last _ := by
    exact (pairingCore.{u} (0 : Fin 1) n).index_ne_last fun s ↦ Fin.castSucc_ne_last s.index
  rintro ⟨b, hb⟩ d hd
  rw [Subcomplex.Pairing.op_index]
  intro h
  have h' := congrArg Fin.rev h
  rw [Fin.rev_rev, Fin.rev_zero] at h'
  exact key _ _ h'

/-- The product of the endpoint `1` of the interval with any inclusion is right anodyne. -/
lemma rightAnodyne_unionProd_endpoint {Y : SSet.{u}} (A : Y.Subcomplex) :
    rightAnodyne (A.unionProd (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex)).ι := by
  have key : rightAnodyne ((Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd A).ι := by
    intro E B p hp
    let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom
      (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex).ι p
    have := internalHomAdjunction₂.hasLiftingProperty_iff
      (Subcomplex.unionProd.pushoutObjObj (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex) A) sq₁₃
    rw [Subcomplex.unionProd.pushoutObjObj_ι] at this
    refine this.2 ?_
    suffices (MorphismProperty.monomorphisms _).rlp sq₁₃.π from this _ inferInstance
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (internalHomAdjunction₂.hasLiftingProperty_iff
      (Subcomplex.unionProd.pushoutObjObj (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex) ∂Δ[n])
      sq₁₃).1 (prodStdSimplex.rightAnodyne_unionProd n _ hp)
  refine (rightAnodyne.arrow_mk_iso_iff ?_).1 key
  exact Arrow.isoMk (Subcomplex.unionProd.symmIso _ _) (β_ _ _) rfl

/-- An inclusion is right anodyne if a deformation of the identity pushes the ambient simplicial set
into it at time `1` and preserves it at all times. -/
lemma rightAnodyne_of_deformation {D : SSet.{u}} (C : D.Subcomplex) (H : D ⊗ Δ[1] ⟶ D)
    (h₀ : ι₀ ≫ H = 𝟙 D) (h : C.unionProd Λ[1, Fin.last 1] ≤ C.preimage H) :
    rightAnodyne C.ι := by
  refine MorphismProperty.of_retract (P := rightAnodyne) ?_ (rightAnodyne_unionProd_endpoint C)
  exact
    { i := Arrow.homMk (u := Subfunctor.lift (C.ι ≫ ι₀) (by
          rintro m - ⟨x, rfl⟩
          exact Or.inr ⟨x.2, trivial⟩)) (v := ι₀) rfl
      r := Arrow.homMk (u := Subfunctor.lift ((C.unionProd Λ[1, Fin.last 1]).ι ≫ H) (by
          rintro m - ⟨x, rfl⟩
          exact h _ x.2)) (v := H) rfl
      retract := by
        ext : 1
        · apply (cancel_mono C.ι).1
          exact (Category.assoc _ _ _).trans ((C.ι ≫= h₀).trans (Category.comp_id _))
        · exact h₀ }

section Sections

variable {S S' T X W : SSet.{u}}

lemma curry_fst_comp (p : S ⟶ T) : curry (fst S W ≫ p) = const (homVertex_o p) := by
  have h : yonedaEquiv.symm (homVertex_o p) = const (homVertex_o p) :=
    yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (by simp [yonedaEquiv_const]))
  rw [← CartesianMonoidalCategory.whiskerLeft_fst_assoc S (stdSimplex.isTerminalObj₀.from W) p,
    curry_natural_left, ← comp_const (stdSimplex.isTerminalObj₀.from W) (homVertex_o p), ← h,
    homVertex_o, Equiv.symm_apply_apply]

lemma sectionSpace_o.uncurry_ι_comp {p : S ⟶ T} {q : X ⟶ T} (φ : W ⟶ sectionSpace_o p q) :
    uncurry (φ ≫ (sectionSpace_o p q).ι) ≫ q = fst S W ≫ p := by
  apply curry_injective
  rw [curry_natural_right, curry_uncurry, curry_fst_comp]
  ext m x
  exact (φ.app m x).2

/-- The map into the simplicial set of sections given by a map over the base. -/
noncomputable def sectionSpace_o.liftHom {p : S ⟶ T} {q : X ⟶ T} (ψ : S ⊗ W ⟶ X)
    (h : ψ ≫ q = fst S W ≫ p) : W ⟶ sectionSpace_o p q :=
  Subfunctor.lift (curry ψ) (by
    rintro m - ⟨x, rfl⟩
    change (curry ψ ≫ (ihom S).map q).app m x = _
    rw [← curry_natural_right, h, curry_fst_comp]
    rfl)

lemma sectionSpace_o.uncurry_restrict (i : S' ⟶ S) {p : S ⟶ T} {q : X ⟶ T}
    (φ : W ⟶ sectionSpace_o p q) :
    uncurry ((φ ≫ sectionSpace_o.restrict i p q) ≫ (sectionSpace_o (i ≫ p) q).ι) =
      i ▷ W ≫ uncurry (φ ≫ (sectionSpace_o p q).ι) := by
  rw [← uncurry_pre_app, Category.assoc, Category.assoc]
  rfl

/-- Restriction of sections of a right fibration along a monomorphism is a trivial fibration if
the products of its image with the boundaries of the simplices are right anodyne. -/
theorem rlp_restrict_of_unionProd {p : S ⟶ T} {q : X ⟶ T} (hq : IsRightFibration_o q)
    (i : S' ⟶ S) [Mono i] (hC : ∀ n, rightAnodyne
      ((Subcomplex.range i).unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)).ι) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (sectionSpace_o.restrict i p q) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  let C : (S ⊗ Δ[n] : SSet.{u}).Subcomplex := (Subcomplex.range i).unionProd ∂Δ[n]
  have hC : rightAnodyne C.ι := hC n
  constructor
  intro f g sq
  have : IsIso (Subfunctor.toRange i) := by infer_instance
  let e := Subfunctor.toRange i
  have he : e ≫ (Subcomplex.range i).ι = i := Subfunctor.toRange_ι i
  have he' : inv e ≫ i = (Subcomplex.range i).ι := by rw [IsIso.inv_comp_eq, he]
  let k₁ := uncurry (f ≫ (sectionSpace_o p q).ι)
  let k₂ := inv e ▷ (Δ[n] : SSet.{u}) ≫ uncurry (g ≫ (sectionSpace_o (i ≫ p) q).ι)
  have w : (Subcomplex.range i).ι ▷ (∂Δ[n] : SSet.{u}) ≫ k₁ =
      (Subcomplex.range i : SSet.{u}) ◁ ∂Δ[n].ι ≫ k₂ := by
    rw [← he', comp_whiskerRight, Category.assoc, ← sectionSpace_o.uncurry_restrict, sq.w,
      Category.assoc, uncurry_natural_left]
    simp only [k₂, whisker_exchange_assoc]
  let c := (Subcomplex.unionProd.isPushout (Subcomplex.range i) ∂Δ[n]).desc k₁ k₂ w
  have sq' : CommSq c C.ι q (fst S Δ[n] ≫ p) := by
    refine ⟨(Subcomplex.unionProd.isPushout (Subcomplex.range i) ∂Δ[n]).hom_ext ?_ ?_⟩
    · rw [IsPushout.inl_desc_assoc, sectionSpace_o.uncurry_ι_comp, reassoc_of%
        Subcomplex.unionProd.ι₁_ι, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [IsPushout.inr_desc_assoc, Category.assoc, sectionSpace_o.uncurry_ι_comp, reassoc_of%
        Subcomplex.unionProd.ι₂_ι, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, ← he', Category.assoc]
  have := hC q hq
  refine ⟨⟨⟨sectionSpace_o.liftHom sq'.lift sq'.fac_right, ?_, ?_⟩⟩⟩
  · apply (cancel_mono (sectionSpace_o p q).ι).1
    apply uncurry_injective
    rw [Category.assoc, uncurry_natural_left]
    change _ ◁ _ ≫ uncurry (curry sq'.lift) = k₁
    rw [uncurry_curry, ← Subcomplex.unionProd.ι₁_ι_assoc, sq'.fac_left, IsPushout.inl_desc]
  · apply (cancel_mono (sectionSpace_o (i ≫ p) q).ι).1
    apply uncurry_injective
    rw [sectionSpace_o.uncurry_restrict]
    change _ ▷ _ ≫ uncurry (curry sq'.lift) = _
    rw [uncurry_curry]
    have hw : i ▷ (Δ[n] : SSet.{u}) = e ▷ _ ≫ (Subcomplex.range i).ι ▷ _ := by
      rw [← comp_whiskerRight, he]
    rw [hw, Category.assoc,
      ← Subcomplex.unionProd.ι₂_ι_assoc, sq'.fac_left, IsPushout.inr_desc,
      ← comp_whiskerRight_assoc,
      IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- If `S` deforms into the image of a monomorphism, moving towards it and keeping it, restriction
of sections of a right fibration along that monomorphism is a trivial fibration. -/
theorem rlp_restrict_of_deformation {p : S ⟶ T} {q : X ⟶ T} (hq : IsRightFibration_o q)
    (i : S' ⟶ S) [Mono i] (h : S ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ h = 𝟙 S)
    (h₁ : (Subcomplex.range i).unionProd Λ[1, Fin.last 1] ≤ (Subcomplex.range i).preimage h) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (sectionSpace_o.restrict i p q) :=
  rlp_restrict_of_unionProd hq i fun n ↦ by
    refine rightAnodyne_of_deformation _ (lift (fst S Δ[n] ▷ Δ[1] ≫ h) (fst _ _ ≫ snd _ _))
      ?_ ?_
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ι₀_comp_assoc, h₀]
        simp
      · simp
    · rintro m ⟨⟨x, b⟩, e⟩ hz
      rcases hz with ⟨-, he⟩ | ⟨⟨-, hb⟩ | ⟨hx, -⟩, -⟩
      · exact Or.inr ⟨h₁ m (show ((x, e) : (S ⊗ Δ[1] : SSet.{u}).obj m) ∈ _ from
          Or.inl ⟨trivial, he⟩), trivial⟩
      · exact Or.inl ⟨trivial, hb⟩
      · exact Or.inr ⟨h₁ m (show ((x, e) : (S ⊗ Δ[1] : SSet.{u}).obj m) ∈ _ from
          Or.inr ⟨hx, trivial⟩), trivial⟩

/-- A deformation into the image of a monomorphism makes it cofinal. -/
theorem isCofinal_of_deformation (i : S' ⟶ S) [Mono i] (h : S ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ h = 𝟙 S)
    (h₁ : (Subcomplex.range i).unionProd Λ[1, Fin.last 1] ≤ (Subcomplex.range i).preimage h) :
    IsCofinal i :=
  fun _ _ hq ↦ .of_rlp (rlp_restrict_of_deformation hq i h h₀ h₁)

/-- A subcomplex containing every simplex whose last vertex it contains gives a right fibration. -/
theorem isRightFibration_ι {Y : SSet.{u}} (A : Y.Subcomplex)
    (hA : ∀ (n : ℕ) (x : Y _⦋n⦌),
      Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x ∈ A.obj _ → x ∈ A.obj _) :
    IsRightFibration_o A.ι := by
  intro n i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  let v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm (Fin.last _), by
      rw [mem_horn_iff]
      intro h
      have h0 := Set.eq_univ_iff_forall.1 h 0
      simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at h0
      rcases h0 with ⟨k, hk⟩ | hk
      · exact absurd hk (Fin.last_pos).ne'
      · exact absurd hk hi.ne⟩
  have hx : yonedaEquiv g ∈ A.obj _ := by
    refine hA _ _ ?_
    rw [show yonedaEquiv g = g.app _ (stdSimplex.objEquiv.symm (𝟙 _)) from rfl,
      ← NatTrans.naturality_apply]
    have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) v
    have hv : ((Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op)
        (stdSimplex.objEquiv.symm (𝟙 _)) = v.1 :=
      stdSimplex.objEquiv.injective (by ext; rfl)
    rw [hv]
    exact this ▸ (f.app _ v).2
  have fac : (yonedaEquiv (X := (A : SSet.{u})) (n := ⦋n + 1⦌)).symm ⟨_, hx⟩ ≫ A.ι = g :=
    (yonedaEquiv_symm_comp _ _).trans (Equiv.symm_apply_apply _ g)
  exact ⟨⟨(yonedaEquiv (X := (A : SSet.{u})) (n := ⦋n + 1⦌)).symm ⟨_, hx⟩,
    (cancel_mono A.ι).1 (by rw [Category.assoc, fac, sq.w]), fac⟩⟩

end Sections

end SSet
