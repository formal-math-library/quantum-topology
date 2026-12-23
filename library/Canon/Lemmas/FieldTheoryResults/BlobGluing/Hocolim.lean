/-
Homotopy colimits of diagrams of subcomplexes.
-/
import Canon.ChainFactorization.HomotopyColimit
import Canon.Lemmas.FieldTheoryResults.BlobGluing.ExactRows
import Canon.Lemmas.FieldTheoryResults.BlobGluing.ListChains

/-!
# Homotopy colimits of diagrams of subcomplexes

A cocone on a diagram of complexes of modules over a preorder gives a map out of the homotopy
colimit, zero on the sequences with more than one term.  It is a quasi-isomorphism if its legs
are injective and, in each degree, the target splits into parts each of which has a cone point:
a monotone map below the identity and below a point `s` such that the part lies over `s` and
stays over the moved points.  This is the step from a common refinement of decompositions to the
comparison of the tensor product with the complex of diagrams split along some decomposition.

## Main results

* `FieldTheoryResults.BlobGluing.hocolimDesc`: the map of a cocone.
* `FieldTheoryResults.BlobGluing.quasiIso_hocolimDesc`: the criterion.
-/

open CategoryTheory Limits HomologicalComplex₂ ChainFactorization

universe w v u

noncomputable section

namespace FieldTheoryResults.BlobGluing

section Desc

variable {P : Type} [Preorder P] {C : Type u} [Category.{v} C] [Preadditive C]
  [∀ J : Type, HasColimitsOfShape (Discrete J) C] {F : P ⥤ ChainComplex C ℕ}

/-- The bicomplex of the homotopy colimit: internal degree, then length. -/
abbrev sequenceBicomplex (F : P ⥤ ChainComplex C ℕ) :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  HomologicalComplex₂.flip ((AlgebraicTopology.alternatingFaceMapComplex _).obj (sequenceObject F))

/-- A cocone on the sequences with one term. -/
def pointDesc (c : Cocone F) :
    (sequenceObject F).obj (Opposite.op (SimplexCategory.mk 0)) ⟶ c.pt :=
  Sigma.desc fun τ : Fin ((SimplexCategory.mk 0).len + 1) →o P => c.ι.app (τ 0)

/-- Both faces of a sequence with two terms have the same image. -/
theorem δ_pointDesc (c : Cocone F) (i : Fin 2) :
    (sequenceObject F).δ i ≫ pointDesc c =
      Sigma.desc fun σ : Fin ((SimplexCategory.mk 1).len + 1) →o P => c.ι.app (σ 0) := by
  refine Sigma.hom_ext _ _ fun σ => ?_
  erw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
  exact c.w (homOfLE _)

/-- The two faces cancel under a cocone. -/
theorem objD_pointDesc (c : Cocone F) (q : ℕ) :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (sequenceObject F) 0).f q ≫
      (pointDesc c).f q = 0 := by
  rw [← HomologicalComplex.comp_f]
  have h : AlgebraicTopology.AlternatingFaceMapComplex.objD (sequenceObject F) 0 ≫
      pointDesc c = 0 := by
    show (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (sequenceObject F).δ i) ≫ pointDesc c = 0
    rw [Preadditive.sum_comp, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, Preadditive.neg_comp,
      δ_pointDesc, neg_smul]
    exact add_neg_cancel (G := (sequenceObject F).obj (Opposite.op (SimplexCategory.mk 1)) ⟶ c.pt) _
  rw [h]
  rfl

/-- Sequences with two terms go to zero. -/
theorem d_pointDesc (c : Cocone F) (q : ℕ) :
    ((sequenceBicomplex F).X q).d 1 0 ≫ (pointDesc c).f q = 0 := by
  refine Eq.trans ?_ (objD_pointDesc c q)
  show (((AlgebraicTopology.alternatingFaceMapComplex _).obj (sequenceObject F)).d 1 0).f q ≫
    _ = _
  simp

/-- The component of the map of a cocone at internal degree `q` and length `m`. -/
def hocolimDescComponent (c : Cocone F) : ∀ q m n : ℕ, q + m = n →
    (((sequenceBicomplex F).X q).X m ⟶ c.pt.X n)
  | q, 0, n, h => (pointDesc c).f q ≫ eqToHom (congrArg c.pt.X (by omega))
  | _, _ + 1, _, _ => 0

/-- **The map of a cocone** out of the homotopy colimit, zero on longer sequences. -/
def hocolimDesc (c : Cocone F) : hocolim F ⟶ c.pt where
  f n := (sequenceBicomplex F).totalDesc (c₁₂ := ComplexShape.down ℕ)
    fun q m h => hocolimDescComponent c q m n h
  comm' := by
    rintro n k rfl
    refine HomologicalComplex₂.total.hom_ext _ fun q m h => ?_
    show (sequenceBicomplex F).ιTotal _ q m _ h ≫
        (sequenceBicomplex F).totalDesc (fun q m h => hocolimDescComponent c q m _ h) ≫
          c.pt.d (k + 1) k =
      (sequenceBicomplex F).ιTotal _ q m _ h ≫ ((sequenceBicomplex F).D₁ _ (k + 1) k +
        (sequenceBicomplex F).D₂ _ (k + 1) k) ≫
          (sequenceBicomplex F).totalDesc (fun q m h => hocolimDescComponent c q m _ h)
    simp only [ι_totalDesc_assoc, Preadditive.add_comp, Preadditive.comp_add, ι_D₁_assoc,
      ι_D₂_assoc]
    change q + m = k + 1 at h
    match m, h with
    | 0, h =>
      obtain rfl : q = k + 1 := by simpa using h
      rw [(sequenceBicomplex F).d₂_eq_zero _ _ _ _ (by simp),
        d₁_eq (i₁' := k) (h := by simp) (h' := by simp)]
      simp only [Category.assoc, ι_totalDesc, hocolimDescComponent,
        eqToHom_refl, zero_comp, add_zero, ComplexShape.ε₁_def, one_smul]
      erw [Category.comp_id, Category.comp_id]
      exact ((pointDesc c).comm (k + 1) k)
    | 1, h =>
      obtain rfl : q = k := by simpa using h
      rw [d₂_eq (i₂' := 0) (h := by simp) (h' := by simp)]
      cases q with
      | zero =>
        rw [(sequenceBicomplex F).d₁_eq_zero _ _ _ _ (by simp)]
        simp only [Category.assoc, Linear.units_smul_comp, ι_totalDesc, hocolimDescComponent,
          eqToHom_refl, zero_comp, zero_add]
        erw [Category.comp_id, d_pointDesc, smul_zero]
      | succ q =>
        rw [d₁_eq (i₁' := q) (h := by simp) (h' := by simp)]
        simp only [Category.assoc, Linear.units_smul_comp, ι_totalDesc, hocolimDescComponent,
          eqToHom_refl, zero_comp, comp_zero, smul_zero, zero_add]
        erw [Category.comp_id, d_pointDesc, smul_zero]
    | m + 2, h =>
      rw [d₂_eq (i₂' := m + 1) (h := by simp) (h' := by simp; omega)]
      cases q with
      | zero =>
        rw [(sequenceBicomplex F).d₁_eq_zero _ _ _ _ (by simp)]
        simp only [Category.assoc, Linear.units_smul_comp, ι_totalDesc, hocolimDescComponent,
          zero_comp, comp_zero, add_zero, smul_zero]
      | succ q =>
        rw [d₁_eq (i₁' := q) (h := by simp) (h' := by simp; omega)]
        simp only [Category.assoc, Linear.units_smul_comp, ι_totalDesc, hocolimDescComponent,
          zero_comp, comp_zero, add_zero, smul_zero]

/-- The map of a cocone on longer sequences is zero. -/
theorem ιTotal_hocolimDesc (c : Cocone F) (q m n : ℕ) (h : q + (m + 1) = n) :
    (sequenceBicomplex F).ιTotal (ComplexShape.down ℕ) q (m + 1) n h ≫ (hocolimDesc c).f n = 0 :=
  (sequenceBicomplex F).ι_totalDesc (c₁₂ := ComplexShape.down ℕ)
    (fun q m h => hocolimDescComponent c q m n h) q (m + 1) h

/-- The map of a cocone on sequences with one term. -/
theorem ιTotal_zero_hocolimDesc (c : Cocone F) (q : ℕ) :
    (sequenceBicomplex F).ιTotal (ComplexShape.down ℕ) q 0 q rfl ≫ (hocolimDesc c).f q =
      (pointDesc c).f q :=
  ((sequenceBicomplex F).ι_totalDesc (c₁₂ := ComplexShape.down ℕ)
    (fun q' m h => hocolimDescComponent c q' m q h) q 0 rfl).trans (Category.comp_id _)

end Desc

section Modules

variable {P : Type} [Preorder P] {K : Type w} [CommRing K]
  {F : P ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (c : Cocone F) (q : ℕ)

open ListChains

/-- The sequences of `m + 1` terms in internal degree `q`. -/
abbrev sequenceTerm (F : P ⥤ ChainComplex (ModuleCat.{w} K) ℕ) (m q : ℕ) : ModuleCat.{w} K :=
  (∐ fun σ : Fin (m + 1) →o P => F.obj (σ 0)).X q

/-- The inclusion of one sequence in degree `q`. -/
abbrev sequenceIncl (F : P ⥤ ChainComplex (ModuleCat.{w} K) ℕ) {m : ℕ} (σ : Fin (m + 1) →o P)
    (q : ℕ) : (F.obj (σ 0)).X q ⟶ sequenceTerm F m q :=
  (Sigma.ι (fun τ : Fin (m + 1) →o P => F.obj (τ 0)) σ).f q

/-- In each degree the sum over sequences is a coproduct. -/
def isColimitSequenceTerm (m : ℕ) :
    IsColimit (Cofan.mk (sequenceTerm F m q) fun σ => sequenceIncl F σ q) :=
  isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval _ _ q) _ _ (coproductIsCoproduct _)

/-- Maps on the sums over sequences agree if they agree on each sequence. -/
theorem sequenceTerm_hom_ext {m : ℕ} {A : ModuleCat.{w} K} {f g : sequenceTerm F m q ⟶ A}
    (h : ∀ σ, sequenceIncl F σ q ≫ f = sequenceIncl F σ q ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (isColimitSequenceTerm q m) _ _ h

/-- Every element of the sum over sequences is a finite sum of elements of sequences. -/
theorem exists_sum_sequenceIncl {m : ℕ} (z : sequenceTerm F m q) :
    ∃ (E : Finset (Fin (m + 1) →o P)) (y : ∀ σ, (F.obj (σ 0)).X q),
      z = ∑ σ ∈ E, sequenceIncl F σ q (y σ) := by
  classical
  let S : Submodule K (sequenceTerm F m q) := ⨆ σ, LinearMap.range (sequenceIncl F σ q).hom
  have hS : ModuleCat.ofHom S.mkQ = 0 := sequenceTerm_hom_ext q fun σ =>
    ModuleCat.hom_ext (LinearMap.ext fun y => (Submodule.Quotient.mk_eq_zero S).2
      (Submodule.mem_iSup_of_mem σ ⟨y, rfl⟩))
  have hz : z ∈ S := (Submodule.Quotient.mk_eq_zero S).1 congr($hS z)
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hz
  choose y hy using hf
  exact ⟨f.support, y, hsum.symm.trans (Finset.sum_congr rfl fun σ _ => (hy σ).symm)⟩

/-- The list of a sequence. -/
abbrev sequenceList {m : ℕ} (σ : Fin (m + 1) →o P) : List P := List.ofFn σ

/-- The sums over sequences as chains on lists with coefficients in the target. -/
def toListChains (m : ℕ) : sequenceTerm F m q ⟶ ModuleCat.of K (List P →₀ c.pt.X q) :=
  Cofan.IsColimit.desc (isColimitSequenceTerm q m) fun σ =>
    (c.ι.app (σ 0)).f q ≫ ModuleCat.ofHom (Finsupp.lsingle (sequenceList σ))

theorem toListChains_incl {m : ℕ} (σ : Fin (m + 1) →o P) (y : (F.obj (σ 0)).X q) :
    toListChains c q m (sequenceIncl F σ q y) =
      Finsupp.single (sequenceList σ) ((c.ι.app (σ 0)).f q y) :=
  have h : sequenceIncl F σ q ≫ toListChains c q m =
      (c.ι.app (σ 0)).f q ≫ ModuleCat.ofHom (Finsupp.lsingle (sequenceList σ)) :=
    Cofan.IsColimit.fac (isColimitSequenceTerm q m) _ σ
  congr($h y)

/-- The coefficients over a point: the image of its leg. -/
abbrev legRange (x : P) : Submodule K (c.pt.X q) := LinearMap.range ((c.ι.app x).f q).hom

/-- The chains of the sums over sequences are admissible. -/
theorem toListChains_mem {m : ℕ} (z : sequenceTerm F m q) :
    toListChains c q m z ∈ admissible (legRange c q) (m + 1) := by
  obtain ⟨E, y, rfl⟩ := exists_sum_sequenceIncl q z
  rw [map_sum]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [toListChains_incl]
  refine single_mem_admissible _ ?_
  have hp : (sequenceList σ).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.2 fun i j h => σ.monotone h.le
  rw [sequenceList, List.ofFn_succ] at hp ⊢
  exact allowed_cons _ (List.length_ofFn) hp ⟨y σ, rfl⟩

/-- Every admissible chain comes from a sum over sequences. -/
theorem exists_toListChains_eq {m : ℕ} {w : List P →₀ c.pt.X q}
    (hw : w ∈ admissible (legRange c q) (m + 1)) : ∃ z, toListChains c q m z = w := by
  classical
  have hl : ∀ l, ∃ z, toListChains c q m z = Finsupp.single l (w l) := fun l => by
    have hal := (mem_admissible _).1 hw l
    unfold allowed at hal
    split_ifs at hal with h
    · match l, h, hal with
      | a :: l', ⟨hlen, hp⟩, hal =>
        obtain ⟨y, hy⟩ := hal
        let σ : Fin (m + 1) →o P :=
          ⟨fun i => (a :: l').get (i.cast hlen.symm), fun i j hij =>
            (eq_or_lt_of_le hij).elim (fun e => e ▸ le_rfl) fun h =>
              List.pairwise_iff_get.1 hp _ _ h⟩
        have hσ : sequenceList σ = a :: l' := by
          show List.ofFn (fun i : Fin (m + 1) => (a :: l').get (i.cast hlen.symm)) = _
          rw [← List.ofFn_congr hlen, List.ofFn_get]
        exact ⟨sequenceIncl F σ q y, (toListChains_incl c q σ y).trans
          ((congrArg (fun l => Finsupp.single l _) hσ).trans (congrArg _ hy))⟩
    · exact ⟨0, by rw [map_zero, (Submodule.mem_bot K).1 hal, Finsupp.single_zero]⟩
  choose z hz using hl
  exact ⟨∑ l ∈ w.support, z l, by simp only [map_sum, hz]; exact w.sum_single⟩

/-- The chains determine the sum over sequences if the legs are injective. -/
theorem toListChains_injective (hinj : ∀ x, Function.Injective ((c.ι.app x).f q)) {m : ℕ} :
    Function.Injective (toListChains c q m) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨E, y, rfl⟩ := exists_sum_sequenceIncl q z
  refine Finset.sum_eq_zero fun σ hσ => ?_
  suffices h : y σ = 0 by rw [h, map_zero]
  refine hinj (σ 0) ?_
  have hne : ∀ τ ∈ E, τ ≠ σ →
      Finsupp.single (sequenceList τ) ((c.ι.app (τ 0)).f q (y τ)) (sequenceList σ) = 0 :=
    fun τ _ h => Finsupp.single_eq_of_ne fun e => h (OrderHom.ext _ _ (List.ofFn_injective e.symm))
  have h := DFunLike.congr_fun hz (sequenceList σ)
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single σ (fun τ hτ hτσ =>
    (congrArg (fun w => w (sequenceList σ)) (toListChains_incl c q τ (y τ))).trans (hne τ hτ hτσ))
    (fun h => absurd hσ h)] at h
  refine Eq.trans ?_ (map_zero _).symm
  refine (Eq.trans ?_ h)
  refine (Finsupp.single_eq_same (a := sequenceList σ)).symm.trans ?_
  exact (congrArg (fun w => w (sequenceList σ)) (toListChains_incl c q σ (y σ))).symm

omit [Preorder P] in
/-- The alternating sum over positions is the differential of a list. -/
theorem diffOne_ofFn {A : Type*} [AddCommGroup A] [Module K A] :
    ∀ {m : ℕ} (f : Fin (m + 1) → P) (b : A),
    diffOne (R := K) (List.ofFn f) b = ∑ i : Fin (m + 1), (-1 : K) ^ (i : ℕ) •
      Finsupp.single (List.ofFn (f ∘ i.succAbove)) b
  | 0, f, b => by simp [diffOne]
  | m + 1, f, b => by
    rw [List.ofFn_succ, diffOne, LinearMap.sub_apply, LinearMap.comp_apply,
      Finsupp.lsingle_apply, diffOne_ofFn (fun i => f i.succ) b, map_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [
      Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, consPoint_single, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    refine congrArg (fun l => -((-1 : K) ^ (i : ℕ) • Finsupp.single l b)) ?_
    rw [List.ofFn_succ (f := f ∘ i.succ.succAbove)]
    simp [Function.comp_def, Fin.succ_succAbove_succ]

/-- The faces go to deleting a point. -/
theorem toListChains_d {m : ℕ} (z : sequenceTerm F (m + 1) q) :
    toListChains c q m
        (((sequenceBicomplex F).X q).d (m + 1) m z) =
      listDiff (R := K) (toListChains c q (m + 1) z) := by
  have e : ((AlgebraicTopology.AlternatingFaceMapComplex.objD (sequenceObject F) m).f q ≫
      toListChains c q m) = toListChains c q (m + 1) ≫ ModuleCat.ofHom listDiff := by
    refine sequenceTerm_hom_ext q fun σ => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    have hface : ∀ i : Fin (m + 2), toListChains c q m
        (((sequenceObject F).δ i).f q (sequenceIncl F σ q y)) =
          Finsupp.single (List.ofFn (σ ∘ i.succAbove)) ((c.ι.app (σ 0)).f q y) := fun i => by
      have h1 : sequenceIncl F σ q ≫ ((sequenceObject F).δ i).f q =
          (F.map (homOfLE (σ.monotone (Fin.zero_le
              ((SimplexCategory.δ i).toOrderHom 0))))).f q ≫
            sequenceIncl F (σ.comp (SimplexCategory.δ i).toOrderHom) q := by
        exact (HomologicalComplex.comp_f _ _ q).symm.trans
          ((congrArg (fun f => HomologicalComplex.Hom.f f q) (Sigma.ι_desc _ _)).trans
            (HomologicalComplex.comp_f _ _ q))
      refine (congr(toListChains c q m ($h1 y))).trans ?_
      refine (toListChains_incl c q _ _).trans ?_
      refine congrArg (Finsupp.single _) ?_
      exact congr(($(c.w (homOfLE (σ.monotone (Fin.zero_le
        ((SimplexCategory.δ i).toOrderHom 0)))))).f q y)
    show toListChains c q m ((AlgebraicTopology.AlternatingFaceMapComplex.objD
        (sequenceObject F) m).f q (sequenceIncl F σ q y)) =
      listDiff (R := K) (toListChains c q (m + 1) (sequenceIncl F σ q y))
    rw [toListChains_incl, listDiff_single]
    refine Eq.trans ?_ (diffOne_ofFn σ _).symm
    let φ : ((sequenceObject F).obj (Opposite.op (SimplexCategory.mk (m + 1))) ⟶
        (sequenceObject F).obj (Opposite.op (SimplexCategory.mk m))) →+
          (List P →₀ c.pt.X q) :=
      AddMonoidHom.mk' (fun f => toListChains c q m (f.f q (sequenceIncl F σ q y)))
        fun f g => (congrArg (toListChains c q m) rfl).trans
          (map_add (toListChains c q m).hom _ _)
    show φ (AlgebraicTopology.AlternatingFaceMapComplex.objD (sequenceObject F) m) = _
    rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    show (-1 : ℤ) ^ (i : ℕ) • toListChains c q m
      (((sequenceObject F).δ i).f q (sequenceIncl F σ q y)) = _
    erw [hface i]
    rw [← Int.cast_smul_eq_zsmul K]
    simp
  refine Eq.trans ?_ congr($e z)
  refine congrArg (toListChains c q m) ?_
  show (((AlgebraicTopology.alternatingFaceMapComplex _).obj (sequenceObject F)).d (m + 1) m).f q
    z = _
  simp
  rfl

/-- The cocone on sequences with one term, read on chains. -/
theorem listDiff_toListChains_zero (z : sequenceTerm F 0 q) :
    listDiff (R := K) (toListChains c q 0 z) = Finsupp.single [] ((pointDesc c).f q z) := by
  obtain ⟨E, y, rfl⟩ := exists_sum_sequenceIncl q z
  rw [map_sum, map_sum]
  refine Eq.trans ?_ (map_sum ((Finsupp.singleAddHom ([] : List P)).comp
    ((pointDesc c).f q).hom.toAddMonoidHom) _ E).symm
  refine Finset.sum_congr rfl fun σ _ => ?_
  show _ = Finsupp.single [] ((pointDesc c).f q (sequenceIncl F σ q (y σ)))
  rw [toListChains_incl, listDiff_single]
  have h : sequenceIncl F σ q ≫ (pointDesc c).f q = (c.ι.app (σ 0)).f q := by
    exact (HomologicalComplex.comp_f _ _ q).symm.trans
      (congrArg (fun f => HomologicalComplex.Hom.f f q) (Sigma.ι_desc _ _))
  rw [show (pointDesc c).f q (sequenceIncl F σ q (y σ)) = _ from congr($h (y σ))]
  simp [diffOne, sequenceList, consPoint]

/-- **Subcomplexes with cone points.** The map of a cocone out of the homotopy colimit is a
quasi-isomorphism if the legs are injective and, in each degree, the target splits into parts
that have cone points: for a part `e` a monotone `g e` below the identity and below `s e`, the
part lying over `s e` and, if in the image at `x`, over `g e x`. -/
theorem quasiIso_hocolimDesc (hinj : ∀ x q, Function.Injective ((c.ι.app x).f q))
    (hcone : ∀ q, ∃ (I : Type w) (π : I → (c.pt.X q →ₗ[K] c.pt.X q)) (s : I → P)
      (g : I → P → P), (∀ b, ∃ E : Finset I, (∀ e ∉ E, π e b = 0) ∧ ∑ e ∈ E, π e b = b) ∧
        (∀ e, Monotone (g e)) ∧ (∀ e x, g e x ≤ x) ∧ (∀ e x, g e x ≤ s e) ∧
        (∀ e b, π e b ∈ legRange c q (s e)) ∧
        ∀ e x b, b ∈ legRange c q x → π e b ∈ legRange c q (g e x)) :
    QuasiIso (hocolimDesc c) := by
  have contractible : ∀ q n (z : List P →₀ c.pt.X q), z ∈ admissible (legRange c q) n →
      listDiff (R := K) z = 0 →
        ∃ w ∈ admissible (legRange c q) (n + 1), listDiff (R := K) w = z := fun q n z hz hd => by
    obtain ⟨I, π, s, g, hsum, hg, hgid, hgs, htop, hV⟩ := hcone q
    exact exists_listDiff_eq (legRange c q) π hsum s g hg hgid hgs htop hV hz hd
  have haug : ∀ q, rowAugmentation (hocolimDesc c) q = (pointDesc c).f q :=
    fun q => ιTotal_zero_hocolimDesc c q
  refine quasiIso_of_exact_rows (hocolimDesc c) (ιTotal_hocolimDesc c) (fun q m z hz => ?_)
    (fun q z hz => ?_) fun q b => ?_
  · obtain ⟨w, hw, hwz⟩ := contractible q (m + 2) (toListChains c q (m + 1) z)
      (toListChains_mem c q z)
      ((toListChains_d c q z).symm.trans
        ((congrArg (toListChains c q m) hz).trans (map_zero _)))
    obtain ⟨v, rfl⟩ := exists_toListChains_eq c q hw
    exact ⟨v, toListChains_injective c q (fun x => hinj x q) ((toListChains_d c q v).trans hwz)⟩
  · rw [haug] at hz
    obtain ⟨w, hw, hwz⟩ := contractible q 1 (toListChains c q 0 z) (toListChains_mem c q z)
      ((listDiff_toListChains_zero c q z).trans
        ((congrArg (Finsupp.single []) hz).trans (Finsupp.single_zero _)))
    obtain ⟨v, rfl⟩ := exists_toListChains_eq c q hw
    exact ⟨v, toListChains_injective c q (fun x => hinj x q) ((toListChains_d c q v).trans hwz)⟩
  · have hb : Finsupp.single [] b ∈ admissible (legRange c q) 0 := by
      refine single_mem_admissible _ ?_
      simp [allowed]
    obtain ⟨w, hw, hwb⟩ := contractible q 0 _ hb (by simp [diffOne])
    obtain ⟨v, rfl⟩ := exists_toListChains_eq c q hw
    exact ⟨v, (congr($(haug q) v)).trans
      (Finsupp.single_injective [] ((listDiff_toListChains_zero c q v).symm.trans hwb))⟩

end Modules

end FieldTheoryResults.BlobGluing

end
