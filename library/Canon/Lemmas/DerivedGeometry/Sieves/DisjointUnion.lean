import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnionDescent
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres

/-!
# Descent to finitely many sieves with negligible overlaps

Let finitely many sets of vertices of `L` over `B`, closed under edges, have strongly initial
members and overlap only in vertices over which a left fibration has contractible fibres.  Then
maps into it out of their union restrict by a trivial fibration to the points given by the initial
members.

## Main results

* `InfinityCat.LeftLocalization.rlp_sieveRes_points`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.LeftLocalization

variable {B L : SSet.{u}} {W : Over B} (p : L ⟶ B)

/-- Over vertices with contractible fibres all restrictions are trivial fibrations. -/
theorem rlp_sieveRes_of_fibres (hW : SSet.leftFibrations W.hom) (Z : Set (L _⦋0⦌))
    (hZ : ∀ z ∈ Z, ∀ (n : ℕ) (u : (∂Δ[n] : SSet.{u}) ⟶ W.left),
      u ≫ W.hom = SSet.const (p.app _ z) →
        ∃ w : Δ[n] ⟶ W.left, ∂Δ[n].ι ≫ w = u ∧ w ≫ W.hom = SSet.const (p.app _ z))
    {X Y : L.Subcomplex} (h : X ≤ Y) (hY : Y ≤ fullSubcomplex L Z) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (sieveRes p W.hom h) := by
  let b := Y.ι ≫ p
  let q := pullback.snd W.hom b
  have hq : SSet.leftFibrations q :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback W.hom b) hW
  have hfib : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
    refine SSet.leftFibrations.rlp_monomorphisms_of_fibres hq fun t n u hu => ?_
    have ht : t.1 ∈ Z := (vertex_mem_fullSubcomplex_iff _).1 (hY _ t.2)
    obtain ⟨w, hw, hwq⟩ := hZ t.1 ht n (u ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hu, SSet.const_comp]; rfl)
    refine ⟨pullback.lift w (SSet.const t) (by rw [hwq, SSet.const_comp]; rfl),
      pullback.hom_ext ?_ ?_, pullback.lift_snd _ _ _⟩
    · rw [Category.assoc, pullback.lift_fst, hw]
    · rw [Category.assoc, pullback.lift_snd, hu, SSet.comp_const]
  refine restricts_of_boundary (j := (Over.homMk (SSet.Subcomplex.homOfLE h) (homOfLE_comp p h) :
      Over.mk (X.ι ≫ p) ⟶ Over.mk b)) (V := W) fun n =>
    hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
  change (Y : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u}) ⟶ W.left at u
  change (X : SSet.{u}) ⊗ Δ[n] ⟶ W.left at v
  -- extend the partial lift of the pushout of the two domains
  have : Mono (SSet.Subcomplex.homOfLE h) := inferInstance
  let A : (Y : SSet.{u}).Subcomplex := X.preimage Y.ι
  let e : (A : SSet.{u}) ⟶ (X : SSet.{u}) :=
    SSet.Subcomplex.lift (A.ι ≫ Y.ι) (by rintro m _ ⟨z, rfl⟩; exact z.2)
  let U : ((Y : SSet.{u}) ⊗ Δ[n]).Subcomplex := A.unionProd ∂Δ[n]
  have he : e ≫ SSet.Subcomplex.homOfLE h = A.ι := by ext m z; rfl
  let a : (U : SSet.{u}) ⟶ W.left :=
    (SSet.Subcomplex.unionProd.isPushout A ∂Δ[n]).desc u (e ▷ _ ≫ v) (by
      have h₁ := congrArg ((e ▷ (∂Δ[n] : SSet.{u})) ≫ ·) huv
      change e ▷ _ ≫ SSet.Subcomplex.homOfLE h ▷ _ ≫ u = e ▷ _ ≫ (X : SSet.{u}) ◁ _ ≫ v at h₁
      rw [← comp_whiskerRight_assoc, he, ← whisker_exchange_assoc] at h₁
      exact h₁)
  have ha : a ≫ W.hom = (U.ι ≫ fst _ _) ≫ b := by
    refine (SSet.Subcomplex.unionProd.isPushout A ∂Δ[n]).hom_ext ?_ ?_
    · rw [IsPushout.inl_desc_assoc, Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι_assoc,
        whiskerLeft_fst_assoc, hu]
      rfl
    · rw [IsPushout.inr_desc_assoc]
      simp only [Category.assoc]
      rw [SSet.Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_fst_assoc, hv]
      ext m z
      rfl
  have sq : CommSq (pullback.lift a (U.ι ≫ fst _ _) ha) U.ι q (fst _ _) :=
    ⟨pullback.lift_snd _ _ _⟩
  have := hfib _ (MorphismProperty.monomorphisms.infer_property U.ι)
  have hl : U.ι ≫ sq.lift ≫ pullback.fst _ _ = a := by rw [sq.fac_left_assoc, pullback.lift_fst]
  refine ⟨sq.lift ≫ pullback.fst _ _, ?_, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, sq.fac_right_assoc]
    rfl
  · have hu' : SSet.Subcomplex.unionProd.ι₁ A ∂Δ[n] ≫ a = u := IsPushout.inl_desc _ _ _ _
    exact (SSet.Subcomplex.unionProd.ι₁_ι_assoc A _ _).symm.trans
      ((congrArg (SSet.Subcomplex.unionProd.ι₁ A ∂Δ[n] ≫ ·) hl).trans hu')
  · let j : (X : SSet.{u}) ⟶ (A : SSet.{u}) :=
      SSet.Subcomplex.lift (SSet.Subcomplex.homOfLE h) (by rintro m _ ⟨z, rfl⟩; exact z.2)
    have hj : j ≫ e = 𝟙 _ := by ext m z; rfl
    have hv' : SSet.Subcomplex.unionProd.ι₂ A ∂Δ[n] ≫ a = e ▷ _ ≫ v :=
      IsPushout.inr_desc _ _ _ _
    have hl' := (congrArg (SSet.Subcomplex.unionProd.ι₂ A ∂Δ[n] ≫ ·) hl).trans hv'
    rw [SSet.Subcomplex.unionProd.ι₂_ι_assoc] at hl'
    have h₂ := congrArg ((j ▷ Δ[n]) ≫ ·) hl'
    change j ▷ _ ≫ A.ι ▷ _ ≫ sq.lift ≫ pullback.fst _ _ = j ▷ _ ≫ e ▷ _ ≫ v at h₂
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hj, id_whiskerRight,
      Category.id_comp] at h₂
    exact h₂

/-- Restrictions along a union are base changes of those along the overlap. -/
theorem rlp_sieveRes_sup {A₁ A₂ A₃ A₄ : L.Subcomplex}
    (sq : SSet.Subcomplex.BicartSq A₁ A₂ A₃ A₄)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (sieveRes p W.hom sq.le₁₂)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (sieveRes p W.hom sq.le₃₄) :=
  MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
    (isPullback_precomp_union p sq) h

/-- Trivial restrictions compose. -/
theorem rlp_sieveRes_trans {A₁ A₂ A₃ : L.Subcomplex} (h : A₁ ≤ A₂) (h' : A₂ ≤ A₃)
    (H : (MorphismProperty.monomorphisms SSet.{u}).rlp (sieveRes p W.hom h))
    (H' : (MorphismProperty.monomorphisms SSet.{u}).rlp (sieveRes p W.hom h')) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (sieveRes p W.hom (h.trans h')) := by
  have : sieveRes p W.hom (h.trans h') = sieveRes p W.hom h' ≫ sieveRes p W.hom h := by
    rw [sieveRes, sieveRes, sieveRes, SSet.ArrowRetraction.precomp_comp]
    rfl
  rw [this]
  exact MorphismProperty.comp_mem _ _ _ H' H

/-- **Descent to finitely many sieves with negligible overlaps.** -/
theorem rlp_sieveRes_points (hW : SSet.leftFibrations W.hom) {ι : Type*} [Finite ι]
    (v : ι → L _⦋0⦌) (P : ι → Set (L _⦋0⦌)) (Z : Set (L _⦋0⦌))
    (hPZ : ∀ i j, i ≠ j → P i ∩ P j ⊆ Z) (hv : ∀ i, v i ∈ P i)
    (hinit : ∀ i, IsStronglyInitial (X := (fullSubcomplex L (P i) : SSet.{u}))
      ⟨v i, (vertex_mem_fullSubcomplex_iff _).2 (hv i)⟩)
    (hZ : ∀ z ∈ Z, ∀ (n : ℕ) (u : (∂Δ[n] : SSet.{u}) ⟶ W.left),
      u ≫ W.hom = SSet.const (p.app _ z) →
        ∃ w : Δ[n] ⟶ W.left, ∂Δ[n].ι ≫ w = u ∧ w ≫ W.hom = SSet.const (p.app _ z))
    (h : (⨆ i, SSet.Subcomplex.range (SSet.const (v i) : (Δ[0] : SSet.{u}) ⟶ L)) ≤
      ⨆ i, fullSubcomplex L (P i)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (sieveRes p W.hom h) := by
  classical
  have := Fintype.ofFinite ι
  let R : ι → L.Subcomplex := fun i => fullSubcomplex L (P i)
  let N : L.Subcomplex := fullSubcomplex L Z
  let pt : ι → L.Subcomplex := fun i =>
    SSet.Subcomplex.range (SSet.const (v i) : (Δ[0] : SSet.{u}) ⟶ L)
  have hpt : ∀ i, pt i ≤ R i := fun i => range_le_fullSubcomplex _ fun _ =>
    (congrArg (· ∈ P i) (SSet.const_app_vertex (v i) _)).mpr (hv i)
  have hRR : ∀ i j, i ≠ j → R i ⊓ R j ≤ N := fun i j hij _ _ hz w =>
    hPZ i j hij ⟨hz.1 w, hz.2 w⟩
  let K : L.Subcomplex := ⨆ i, pt i
  let K' : L.Subcomplex := K ⊔ N ⊓ ⨆ i, R i
  have hK : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (sieveRes p W.hom (le_sup_left : K ≤ K')) := by
    let sq : SSet.Subcomplex.BicartSq ((N ⊓ ⨆ i, R i) ⊓ K) (N ⊓ ⨆ i, R i) K K' :=
      ⟨sup_comm _ _, rfl⟩
    exact rlp_sieveRes_sup p sq (rlp_sieveRes_of_fibres p hW Z hZ _ inf_le_left)
  have hstep : ∀ s : Finset ι, (MorphismProperty.monomorphisms SSet.{u}).rlp
      (sieveRes p W.hom (le_sup_left : K' ≤ K' ⊔ ⨆ i ∈ s, R i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : K' ⊔ (⨆ i ∈ (∅ : Finset ι), R i) = K' := by simp
      suffices ∀ (T : L.Subcomplex) (hT : K' ≤ T), T = K' →
          (MorphismProperty.monomorphisms SSet.{u}).rlp (sieveRes p W.hom hT) from this _ _ e
      rintro T hT rfl
      have : sieveRes p W.hom hT = 𝟙 _ := SSet.precomp_id (Over.mk (K'.ι ≫ p)) W
      rw [this]
      exact MorphismProperty.id_mem _ _
    | insert j s hj ih =>
      let U := K' ⊔ ⨆ i ∈ s, R i
      have hU : K' ⊔ (⨆ i ∈ insert j s, R i) = R j ⊔ U := by
        rw [Finset.iSup_insert, ← sup_assoc, sup_comm K' (R j), sup_assoc]
      have hA : R j ⊓ U = pt j ⊔ N ⊓ R j := by
        refine le_antisymm ?_ (sup_le (le_inf (hpt j)
          (le_sup_of_le_left (le_sup_of_le_left (le_iSup pt j))))
          (le_inf inf_le_right (le_sup_of_le_left (le_sup_of_le_right
            (inf_le_inf le_rfl (le_iSup R j))))))
        rintro m z ⟨hzj, hz⟩
        simp only [U, K', K, Subfunctor.max_obj, Subfunctor.min_obj, Subfunctor.iSup_obj,
          Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion] at hz ⊢
        rcases hz with (⟨i, hi⟩ | hz) | ⟨i, hi, hz⟩
        · by_cases hij : i = j
          · exact Or.inl (hij ▸ hi)
          · exact Or.inr ⟨hRR j i (Ne.symm hij) _ ⟨hzj, hpt i _ hi⟩, hzj⟩
        · exact Or.inr ⟨hz.1, hzj⟩
        · exact Or.inr ⟨hRR j i (fun e => hj (e ▸ hi)) _ ⟨hzj, hz⟩, hzj⟩
      have hj' : (MorphismProperty.monomorphisms SSet.{u}).rlp
          (sieveRes p W.hom (inf_le_left : R j ⊓ U ≤ R j)) := by
        suffices ∀ (T : L.Subcomplex) (hT : T ≤ R j), T = pt j ⊔ N ⊓ R j →
            (MorphismProperty.monomorphisms SSet.{u}).rlp (sieveRes p W.hom hT) from this _ _ hA
        rintro _ hT rfl
        let sq : SSet.Subcomplex.BicartSq (N ⊓ R j ⊓ pt j) (N ⊓ R j) (pt j) (pt j ⊔ N ⊓ R j) :=
          ⟨sup_comm _ _, rfl⟩
        have hN : (MorphismProperty.monomorphisms SSet.{u}).rlp
            (sieveRes p W.hom (le_sup_left : pt j ≤ pt j ⊔ N ⊓ R j)) :=
          rlp_sieveRes_sup p sq (rlp_sieveRes_of_fibres p hW Z hZ _ inf_le_left)
        have := fun {A : SSet.{u}} (g : A ⟶ B) => hW.kanComplex_mapOver g
        have : Fibration (sieveRes p W.hom hT) := hW.fibration_precomp _ rfl
        refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (p := sieveRes p W.hom hT) ?_
        refine HigherCat.IsWeakEquivalence.of_comp_right (g := sieveRes p W.hom le_sup_left)
          (CobordismLow.isWeakEquivalence_of_rlp fun _ _ =>
            hN _ (MorphismProperty.monomorphisms.infer_property _)) ?_
        rw [sieveRes, sieveRes, SSet.ArrowRetraction.precomp_comp]
        let c : (Δ[0] : SSet.{u}) ⟶ (pt j : SSet.{u}) :=
          SSet.Subcomplex.toRange (SSet.const (v j))
        have := mono_of_point (SSet.const (v j) : (Δ[0] : SSet.{u}) ⟶ L)
        have hc : IsIso c := inferInstance
        have hla : SSet.leftAnodyne (c ≫ SSet.Subcomplex.homOfLE (hpt j)) := by
          have e : c ≫ SSet.Subcomplex.homOfLE (hpt j) = SSet.yonedaEquiv.symm
              (⟨v j, (vertex_mem_fullSubcomplex_iff _).2 (hv j)⟩ : (R j : SSet.{u}) _⦋0⦌) := by
            refine (cancel_mono (R j).ι).1 ?_
            refine Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm
            exact (Category.assoc _ _ _).trans (SSet.yonedaEquiv_symm_zero _).symm
          exact e ▸ (hinit j).leftAnodyne
        exact isWeakEquivalence_precomp_of_comp_leftAnodyne hW c _
          (fun _ _ q hq => HasLiftingProperty.of_left_iso c q) hla _ _
      let sq : SSet.Subcomplex.BicartSq (R j ⊓ U) (R j) U (R j ⊔ U) := ⟨rfl, rfl⟩
      have h' := rlp_sieveRes_trans p _ _ ih (rlp_sieveRes_sup p sq hj')
      suffices ∀ (T : L.Subcomplex) (hT : K' ≤ T), T = R j ⊔ U →
          (MorphismProperty.monomorphisms SSet.{u}).rlp (sieveRes p W.hom hT) from this _ _ hU
      rintro _ hT rfl
      exact h'
  have e : K' ⊔ (⨆ i ∈ (Finset.univ : Finset ι), R i) = ⨆ i, R i := by
    simp only [Finset.mem_univ, iSup_pos]
    exact sup_eq_right.2 (sup_le h inf_le_right)
  have h₁ := rlp_sieveRes_trans p _ _ hK (hstep Finset.univ)
  suffices ∀ (T : L.Subcomplex) (hT : K ≤ T), T = K' ⊔ (⨆ i ∈ (Finset.univ : Finset ι), R i) →
      (MorphismProperty.monomorphisms SSet.{u}).rlp (sieveRes p W.hom hT) from this _ h e.symm
  rintro _ hT rfl
  exact h₁

end InfinityCat.LeftLocalization
