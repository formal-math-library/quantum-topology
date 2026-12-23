import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Descent to a union of two sieves from a square

Let `Q₁` and `Q₂` be sets of vertices of `L` over `B` closed under edges, and let a diagram
`σ : K ⟶ L` with two edges of common end start, edge by edge, at vertices from which `L`, the two
full simplicial subsets and their intersection grow by left anodyne maps.  If restriction to the
two edges turns maps out of `K` into a left fibration `W` into the pullback of the maps out of the
edges, then maps out of `L` into `W` descend to the union of the two subsets.

## Main results

* `InfinityCat.LeftLocalization.isPullback_precomp_union`: maps out of a union.
* `InfinityCat.LeftLocalization.restricts_union_of_square`: descent to the union.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.LeftLocalization

/-- The start of the interval is left anodyne. -/
theorem leftAnodyne_δ_one : SSet.leftAnodyne (SSet.stdSimplex.{u}.δ (1 : Fin 2)) := by
  intro E T q hq
  refine ⟨fun {top bot} sq ↦ ?_⟩
  let Λ : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 0]
  let t := SSet.stdSimplex.isTerminalObj₀.{u}.from (Λ : SSet.{u})
  have hι : Λ.ι = t ≫ SSet.stdSimplex.δ (1 : Fin 2) := by
    ext d ⟨z, hz⟩
    refine SSet.stdSimplex.ext _ _ fun a ↦ ?_
    have hz0 : SSet.stdSimplex.asOrderHom z a = 0 := by
      by_contra hne
      refine hz (Set.eq_univ_of_forall fun j ↦ ?_)
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl ⟨a, Fin.eq_one_of_ne_zero _ hne⟩
    exact hz0.trans (by
      generalize SSet.stdSimplex.asOrderHom (t.app d ⟨z, hz⟩) a = j
      revert j
      decide : (0 : Fin 2) = (1 : Fin 2).succAbove (SSet.stdSimplex.asOrderHom (t.app d ⟨z, hz⟩) a))
  have hr : SSet.Subcomplex.range (SSet.stdSimplex.δ (1 : Fin 2)) ≤ Λ := by
    rintro d _ ⟨z, rfl⟩
    simp only [Λ, SSet.horn, Set.mem_ofPred_eq]
    intro e
    rcases (e ▸ Set.mem_univ (1 : Fin 2) : (1 : Fin 2) ∈ _ ∪ {(0 : Fin 2)}) with ⟨i, hi⟩ | hi
    · exact (by decide : ∀ j : Fin 1, (1 : Fin 2).succAbove j ≠ 1) _ hi
    · exact (by decide : (1 : Fin 2) ≠ 0) hi
  have : HasLiftingProperty Λ.ι q := hq _ ⟨0, by decide⟩
  have sq' : CommSq (t ≫ top) Λ.ι q bot :=
    ⟨by rw [Category.assoc, sq.w, ← Category.assoc, ← hι]⟩
  refine ⟨⟨⟨sq'.lift, ?_, sq'.fac_right⟩⟩⟩
  calc SSet.stdSimplex.δ 1 ≫ sq'.lift
      = SSet.Subcomplex.lift _ hr ≫ t ≫ top := by
        conv_lhs => rw [← SSet.Subcomplex.lift_ι _ hr, Category.assoc, sq'.fac_left]
    _ = top := by
        rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ t) (𝟙 _),
          Category.id_comp]

variable {B L X : SSet.{u}} (p : L ⟶ B) {q : X ⟶ B}

/-- Inclusions of simplicial subsets lie over `B`. -/
theorem homOfLE_comp {A A' : L.Subcomplex} (h : A ≤ A') :
    SSet.Subcomplex.homOfLE h ≫ A'.ι ≫ p = A.ι ≫ p :=
  rfl

variable (q) in
/-- Restriction of maps over `B` from a simplicial subset to a smaller one. -/
abbrev sieveRes {A A' : L.Subcomplex} (h : A ≤ A') :
    mapOver (A'.ι ≫ p) q ⟶ mapOver (A.ι ≫ p) q :=
  mapOver.precomp (SSet.Subcomplex.homOfLE h) (homOfLE_comp p h) q

/-- Restrictions along equal maps are equal. -/
theorem precomp_congr {A A' : SSet.{u}} {g : A' ⟶ B} {f : A ⟶ B} {i i' : A ⟶ A'} (h : i = i')
    (hi : i ≫ g = f) (hi' : i' ≫ g = f) : mapOver.precomp i hi q = mapOver.precomp i' hi' q := by
  subst h
  rfl

/-- Maps out of a union of simplicial subsets are pairs of maps out of the two that agree on the
intersection. -/
theorem isPullback_precomp_union {A₁ A₂ A₃ A₄ : L.Subcomplex}
    (sq : SSet.Subcomplex.BicartSq A₁ A₂ A₃ A₄) :
    IsPullback (sieveRes p q sq.le₂₄) (sieveRes p q sq.le₃₄) (sieveRes p q sq.le₁₂)
      (sieveRes p q sq.le₁₃) := by
  refine IsPullback.mk' ?_ (fun Z a b h₁ h₂ ↦ ?_) fun Z a b w ↦ ?_
  · dsimp only [sieveRes]
    rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
    rfl
  · apply mapOver.hom_ext
    have e₁ := congrArg (fun f ↦ ((A₂ : SSet.{u}) ◁ f) ≫ mapOver.ev _ q) h₁
    have e₂ := congrArg (fun f ↦ ((A₃ : SSet.{u}) ◁ f) ≫ mapOver.ev _ q) h₂
    simp only [sieveRes, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc] at e₁ e₂
    exact ((SSet.Subcomplex.BicartSq.isPushout sq).map (tensorRight Z)).hom_ext e₁ e₂
  · have e := congrArg (fun f ↦ ((A₁ : SSet.{u}) ◁ f) ≫ mapOver.ev _ q) w
    simp only [sieveRes, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc] at e
    have po := (SSet.Subcomplex.BicartSq.isPushout sq).map (tensorRight Z)
    let d : (A₄ : SSet.{u}) ⊗ Z ⟶ X :=
      po.desc (((A₂ : SSet.{u}) ◁ a) ≫ mapOver.ev _ q) (((A₃ : SSet.{u}) ◁ b) ≫ mapOver.ev _ q) e
    have hd₂ : (SSet.Subcomplex.homOfLE sq.le₂₄ ▷ Z) ≫ d =
        ((A₂ : SSet.{u}) ◁ a) ≫ mapOver.ev _ q := po.inl_desc _ _ _
    have hd₃ : (SSet.Subcomplex.homOfLE sq.le₃₄ ▷ Z) ≫ d =
        ((A₃ : SSet.{u}) ◁ b) ≫ mapOver.ev _ q := po.inr_desc _ _ _
    have hd : d ≫ q = fst _ _ ≫ A₄.ι ≫ p := by
      refine po.hom_ext ?_ ?_
      · change (SSet.Subcomplex.homOfLE sq.le₂₄ ▷ Z) ≫ d ≫ q =
          (SSet.Subcomplex.homOfLE sq.le₂₄ ▷ Z) ≫ _
        rw [reassoc_of% hd₂, mapOver.ev_comp, whiskerLeft_fst_assoc, whiskerRight_fst_assoc]
        rfl
      · change (SSet.Subcomplex.homOfLE sq.le₃₄ ▷ Z) ≫ d ≫ q =
          (SSet.Subcomplex.homOfLE sq.le₃₄ ▷ Z) ≫ _
        rw [reassoc_of% hd₃, mapOver.ev_comp, whiskerLeft_fst_assoc, whiskerRight_fst_assoc]
        rfl
    refine ⟨mapOver.curry _ q d hd, ?_, ?_⟩ <;> apply mapOver.hom_ext <;>
      simp only [sieveRes, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev]
    · exact hd₂
    · exact hd₃

/-- Restriction of maps into a left fibration along a left anodyne map is a weak equivalence. -/
theorem isWeakEquivalence_precomp_leftAnodyne {W : Over B} (hW : SSet.leftFibrations W.hom)
    {A A' : SSet.{u}} (j : A ⟶ A') (hj : SSet.leftAnodyne j) {g : A' ⟶ B} {f : A ⟶ B}
    (e : j ≫ g = f) : HigherCat.IsWeakEquivalence (mapOver.precomp j e W.hom) :=
  CobordismLow.isWeakEquivalence_of_rlp fun _ _ ↦
    (restricts_of_leftAnodyne (Over.homMk j e : Over.mk f ⟶ Over.mk g) hj hW) _
      (MorphismProperty.monomorphisms.infer_property _)

/-- If a composite with a left anodyne map is left anodyne, restriction along the second map is a
weak equivalence on maps into a left fibration. -/
theorem isWeakEquivalence_precomp_of_comp_leftAnodyne {W : Over B}
    (hW : SSet.leftFibrations W.hom) {A A' A'' : SSet.{u}} (i : A ⟶ A') (j : A' ⟶ A'')
    (hi : SSet.leftAnodyne i) (hij : SSet.leftAnodyne (i ≫ j)) (g : A'' ⟶ B) {f : A' ⟶ B}
    (e : j ≫ g = f) : HigherCat.IsWeakEquivalence (mapOver.precomp j e W.hom) := by
  subst e
  refine HigherCat.IsWeakEquivalence.of_comp_right (g := mapOver.precomp i rfl W.hom)
    (isWeakEquivalence_precomp_leftAnodyne hW i hi rfl) ?_
  rw [SSet.ArrowRetraction.precomp_comp]
  exact isWeakEquivalence_precomp_leftAnodyne hW _ hij _

/-- The union of two sets of vertices closed under edges spans the union of the two full
simplicial subsets. -/
theorem bicartSq_fullSubcomplex {P₁ P₂ : Set (L _⦋0⦌)}
    (h₁ : ∀ {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ P₁ → b ∈ P₁)
    (h₂ : ∀ {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ P₂ → b ∈ P₂) :
    SSet.Subcomplex.BicartSq (fullSubcomplex L (P₁ ∩ P₂)) (fullSubcomplex L P₁)
      (fullSubcomplex L P₂) (fullSubcomplex L (P₁ ∪ P₂)) where
  sup_eq := by
    refine le_antisymm (sup_le (fun _ _ hz v ↦ Or.inl (hz v)) fun _ _ hz v ↦ Or.inr (hz v))
      fun d z hz ↦ ?_
    let v₀ : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop 0
    have edge : ∀ v : ⦋0⦌ ⟶ d.unop, SSet.Edge (L.map v₀.op z) (L.map v.op z) := fun v ↦
      SSet.Edge.mk (L.map (SimplexCategory.mkHom ⟨![0, v.toOrderHom 0],
          Fin.monotone_iff_le_succ.2 fun i ↦ by fin_cases i; exact Fin.zero_le _⟩).op z)
        (by
          refine ((Functor.map_comp_apply L _ _ z).symm).trans ?_
          refine congrArg (fun f : ⦋0⦌ ⟶ d.unop ↦ L.map f.op z) ?_
          ext i
          fin_cases i
          rfl)
        (by
          refine ((Functor.map_comp_apply L _ _ z).symm).trans ?_
          refine congrArg (fun f : ⦋0⦌ ⟶ d.unop ↦ L.map f.op z) ?_
          ext i
          fin_cases i
          rfl)
    rcases hz v₀ with h | h
    · exact Or.inl fun v ↦ h₁ (edge v) h
    · exact Or.inr fun v ↦ h₂ (edge v) h
  inf_eq := le_antisymm (fun _ _ hz v ↦ ⟨hz.1 v, hz.2 v⟩)
    fun _ _ hz ↦ ⟨fun v ↦ (hz v).1, fun v ↦ (hz v).2⟩

/-- **Descent to a union from a square.** Restriction from `L` to the union of two sieves is a
trivial fibration on maps into a left fibration when the square formed by a diagram with two edges
of common end, initial in the three pieces, goes to a pullback. -/
theorem restricts_union_of_square {W : Over B} (hW : SSet.leftFibrations W.hom)
    {P₁ P₂ : Set (L _⦋0⦌)} (h₁ : ∀ {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ P₁ → b ∈ P₁)
    (h₂ : ∀ {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ P₂ → b ∈ P₂) {K : SSet.{u}} (σ : K ⟶ L)
    (k₀ : (Δ[0] : SSet.{u}) ⟶ K) (hk : SSet.leftAnodyne k₀) (hL : SSet.leftAnodyne (k₀ ≫ σ))
    (i₁ i₂ : (Δ[1] : SSet.{u}) ⟶ K)
    (hi : SSet.stdSimplex.δ (0 : Fin 2) ≫ i₁ = SSet.stdSimplex.δ (0 : Fin 2) ≫ i₂)
    (t₁ : (Δ[1] : SSet.{u}) ⟶ (fullSubcomplex L P₁ : SSet.{u}))
    (ht₁ : t₁ ≫ (fullSubcomplex L P₁).ι = i₁ ≫ σ)
    (ha₁ : SSet.leftAnodyne (SSet.stdSimplex.δ (1 : Fin 2) ≫ t₁))
    (t₂ : (Δ[1] : SSet.{u}) ⟶ (fullSubcomplex L P₂ : SSet.{u}))
    (ht₂ : t₂ ≫ (fullSubcomplex L P₂).ι = i₂ ≫ σ)
    (ha₂ : SSet.leftAnodyne (SSet.stdSimplex.δ (1 : Fin 2) ≫ t₂))
    (t₀ : (Δ[0] : SSet.{u}) ⟶ (fullSubcomplex L (P₁ ∩ P₂) : SSet.{u}))
    (ht₀ : t₀ ≫ (fullSubcomplex L (P₁ ∩ P₂)).ι = SSet.stdSimplex.δ (0 : Fin 2) ≫ i₁ ≫ σ)
    (ha₀ : SSet.leftAnodyne t₀)
    (hsq : HigherCat.IsWeakEquivalence
      (pullback.lift (mapOver.precomp i₁ rfl W.hom) (mapOver.precomp i₂ rfl W.hom)
        (by rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]; congr 1) :
        mapOver (σ ≫ p) W.hom ⟶ pullback
          (mapOver.precomp (SSet.stdSimplex.δ (0 : Fin 2))
            (rfl : SSet.stdSimplex.δ (0 : Fin 2) ≫ i₁ ≫ σ ≫ p = _) W.hom)
          (mapOver.precomp (SSet.stdSimplex.δ (0 : Fin 2))
            (by rw [reassoc_of% hi] :
              SSet.stdSimplex.δ (0 : Fin 2) ≫ i₂ ≫ σ ≫ p =
                SSet.stdSimplex.δ (0 : Fin 2) ≫ i₁ ≫ σ ≫ p) W.hom))) :
    Restricts (subι p (fullSubcomplex L (P₁ ∪ P₂))) W := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) ↦ hW.kanComplex_mapOver g
  have : Fibration (restr (subι p (fullSubcomplex L (P₁ ∪ P₂))) W) :=
    hW.fibration_precomp (fullSubcomplex L (P₁ ∪ P₂)).ι rfl
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
    (p := restr (subι p (fullSubcomplex L (P₁ ∪ P₂))) W) ?_
  let sq := bicartSq_fullSubcomplex h₁ h₂
  have : Fibration (sieveRes p W.hom sq.le₁₂) := hW.fibration_precomp _ rfl
  have : Fibration (mapOver.precomp (SSet.stdSimplex.δ (0 : Fin 2))
      (rfl : SSet.stdSimplex.δ (0 : Fin 2) ≫ i₁ ≫ σ ≫ p = _) W.hom) := hW.fibration_precomp _ rfl
  let α := mapOver.precomp t₁ (show t₁ ≫ (fullSubcomplex L P₁).ι ≫ p = i₁ ≫ σ ≫ p by
    rw [reassoc_of% ht₁]) W.hom
  let β := mapOver.precomp t₂ (show t₂ ≫ (fullSubcomplex L P₂).ι ≫ p = i₂ ≫ σ ≫ p by
    rw [reassoc_of% ht₂]) W.hom
  let γ := mapOver.precomp t₀ (show t₀ ≫ (fullSubcomplex L (P₁ ∩ P₂)).ι ≫ p =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ i₁ ≫ σ ≫ p by rw [reassoc_of% ht₀]) W.hom
  have hα : HigherCat.IsWeakEquivalence α :=
    isWeakEquivalence_precomp_of_comp_leftAnodyne hW _ _ leftAnodyne_δ_one ha₁ _ _
  have hβ : HigherCat.IsWeakEquivalence β :=
    isWeakEquivalence_precomp_of_comp_leftAnodyne hW _ _ leftAnodyne_δ_one ha₂ _ _
  have hγ : HigherCat.IsWeakEquivalence γ :=
    isWeakEquivalence_precomp_leftAnodyne hW t₀ ha₀ _
  have hU := isPullback_precomp_union p (q := W.hom) sq
  let φ : mapOver ((fullSubcomplex L (P₁ ∪ P₂)).ι ≫ p) W.hom ⟶ _ :=
    (IsPullback.of_hasPullback
      (mapOver.precomp (SSet.stdSimplex.δ (0 : Fin 2))
        (rfl : SSet.stdSimplex.δ (0 : Fin 2) ≫ i₁ ≫ σ ≫ p = _) W.hom)
      (mapOver.precomp (SSet.stdSimplex.δ (0 : Fin 2))
        (by rw [reassoc_of% hi] :
          SSet.stdSimplex.δ (0 : Fin 2) ≫ i₂ ≫ σ ≫ p =
            SSet.stdSimplex.δ (0 : Fin 2) ≫ i₁ ≫ σ ≫ p) W.hom)).lift
      (sieveRes p W.hom sq.le₂₄ ≫ α) (sieveRes p W.hom sq.le₃₄ ≫ β) (by
        simp only [sieveRes, α, β]
        rw [Category.assoc, Category.assoc, SSet.ArrowRetraction.precomp_comp,
          SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp,
          SSet.ArrowRetraction.precomp_comp]
        apply precomp_congr
        rw [← cancel_mono (fullSubcomplex L (P₁ ∪ P₂)).ι]
        simp only [Category.assoc, SSet.Subcomplex.homOfLE_ι]
        rw [ht₁, ht₂, reassoc_of% hi])
  have hφ : HigherCat.IsWeakEquivalence φ := by
    refine Export.isWeakEquivalence_of_isPullback_cospan hα hβ hγ ?_ ?_ hU
      (IsPullback.of_hasPullback _ _) (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)
    · simp only [sieveRes, α, γ, SSet.ArrowRetraction.precomp_comp]
      apply precomp_congr
      rw [← cancel_mono (fullSubcomplex L P₁).ι]
      simp only [Category.assoc, SSet.Subcomplex.homOfLE_ι]
      rw [ht₀, ht₁]
    · simp only [sieveRes, β, γ, SSet.ArrowRetraction.precomp_comp]
      apply precomp_congr
      rw [← cancel_mono (fullSubcomplex L P₂).ι]
      simp only [Category.assoc, SSet.Subcomplex.homOfLE_ι]
      rw [ht₀, ht₂, reassoc_of% hi]
  refine HigherCat.IsWeakEquivalence.of_comp_right (g := φ) hφ ?_
  have e : restr (subι p (fullSubcomplex L (P₁ ∪ P₂))) W ≫ φ =
      mapOver.precomp σ rfl W.hom ≫ pullback.lift (mapOver.precomp i₁ rfl W.hom)
        (mapOver.precomp i₂ rfl W.hom)
        (by rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]; congr 1) := by
    refine pullback.hom_ext ?_ ?_
    · simp only [sieveRes, φ, α, Category.assoc, IsPullback.lift_fst, pullback.lift_fst,
        SSet.ArrowRetraction.precomp_comp]
      apply precomp_congr
      exact ht₁
    · simp only [sieveRes, φ, β, Category.assoc, IsPullback.lift_snd, pullback.lift_snd,
        SSet.ArrowRetraction.precomp_comp]
      apply precomp_congr
      exact ht₂
  rw [e]
  exact (isWeakEquivalence_precomp_of_comp_leftAnodyne hW k₀ σ hk hL _ rfl).comp hsq

end InfinityCat.LeftLocalization
