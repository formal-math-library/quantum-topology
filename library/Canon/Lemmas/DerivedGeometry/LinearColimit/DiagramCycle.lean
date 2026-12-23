import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramComplex
import Canon.Lemmas.DerivedGeometry.LinearColimit.FormTimes
import Canon.Lemmas.DerivedGeometry.LinearColimit.WhitneyForms

/-!
# The cycles of the elements of a diagram of modules

An element over an `n`-simplex gives a cycle of degree zero of the forms on `Δⁿ` with coefficients
in the normalised complex: the sum over the faces of the Whitney form of the face times the part of
the element on that face, with the sign `(-1) ^ (l(l-1)/2)` in dimension `l`. This commutes with
the simplicial operators.

* `DerivedGeometry.diagramCycle p W d`: the map, with `DerivedGeometry.diagramCycle_mem`,
  `DerivedGeometry.d_diagramCycle` and `DerivedGeometry.restrictModule_diagramCycle`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject

noncomputable section

namespace DerivedGeometry

open DGModule

variable {𝔄 : Type} [Category.{u} 𝔄] {K : SSet.{u}} (p : K ⟶ nerve 𝔄) {k : Type u} [Field k]
  (W : 𝔄 ⥤ ModuleCat.{u} k)

/-- The `l`-dimensional faces of the `n`-simplex. -/
abbrev SimplexFace (n l : ℕ) : Type :=
  Fin (l + 1) ↪o Fin (n + 1)

/-- The operator restricting to a face. -/
abbrev faceOperator {n l : ℕ} (I : SimplexFace n l) : (op ⦋n⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋l⦌ :=
  (SimplexCategory.mkHom I.toOrderHom).op

theorem isEmpty_simplexFace {n l : ℕ} (h : n < l) : IsEmpty (SimplexFace n l) :=
  ⟨fun I => by
    have h' := Fintype.card_le_of_injective I I.injective
    simp only [Fintype.card_fin] at h'
    omega⟩

/-- The element of the complex at a face of an element. -/
def faceElement {d : SimplexCategoryᵒᵖ} {l : ℕ} (g : d ⟶ op ⦋l⦌) :
    (DiagramBasis p W d →₀ k) →+ (diagramComplex p W).toDGModule.carrier :=
  (diagramComplexIncl p W l).comp (diagramProj p W l ∘ₗ diagramModuleMap p W g).toAddMonoidHom

theorem faceElement_comp {d e : SimplexCategoryᵒᵖ} {l : ℕ} (θ : d ⟶ e) (g : e ⟶ op ⦋l⦌)
    (a : DiagramBasis p W d →₀ k) :
    faceElement p W g (diagramModuleMap p W θ a) = faceElement p W (θ ≫ g) a :=
  congrArg (fun b => diagramComplexIncl p W l (diagramProj p W l b))
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((diagramModuleChains p W).map_comp θ g)) a).symm

/-- An operator that is not injective gives zero. -/
theorem faceElement_eq_zero {d : SimplexCategoryᵒᵖ} {l : ℕ} {g : d ⟶ op ⦋l⦌}
    (hg : ¬ Function.Injective g.unop.toOrderHom) (a : DiagramBasis p W d →₀ k) :
    faceElement p W g a = 0 := by
  cases l with
  | zero => exact absurd (fun x y _ => (Fin.fin_one_eq_zero x).trans (Fin.fin_one_eq_zero y).symm) hg
  | succ l =>
    obtain ⟨i, θ, e⟩ := SimplexCategory.eq_σ_comp_of_not_injective g.unop hg
    have hθ : g = θ.op ≫ (SimplexCategory.σ i).op := Quiver.Hom.unop_inj e
    rw [hθ, ← faceElement_comp]
    exact (congrArg (diagramComplexIncl p W (l + 1)) (diagramProj_σ p W i _)).trans (map_zero _)

theorem d_faceElement {d : SimplexCategoryᵒᵖ} {l : ℕ} (g : d ⟶ op ⦋l + 1⦌)
    (a : DiagramBasis p W d →₀ k) :
    (diagramComplex p W).toDGModule.d (faceElement p W g a) =
      ∑ j : Fin (l + 2), (-1 : ℤ) ^ (j : ℕ) •
        faceElement p W (g ≫ (SimplexCategory.δ j).op) a := by
  refine (d_diagramComplexIncl p W _).trans ?_
  rw [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, diagramCellD_proj, diagramD_apply,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul]
  exact congrArg _ (faceElement_comp p W g (SimplexCategory.δ j).op a)

theorem d_faceElement_zero {d : SimplexCategoryᵒᵖ} (g : d ⟶ op ⦋0⦌)
    (a : DiagramBasis p W d →₀ k) :
    (diagramComplex p W).toDGModule.d (faceElement p W g a) = 0 :=
  d_diagramComplexIncl_zero p W _

theorem faceElement_mem {d : SimplexCategoryᵒᵖ} {l : ℕ} (g : d ⟶ op ⦋l⦌)
    (a : DiagramBasis p W d →₀ k) :
    faceElement p W g a ∈ (diagramComplex p W).toDGModule.deg l :=
  diagramComplexIncl_mem p W l _

/-- The sign of the dimension `l`. -/
def chainSign (l : ℕ) : ℤ :=
  (-1) ^ l.choose 2

theorem chainSign_succ (l : ℕ) : chainSign (l + 1) = (-1) ^ l * chainSign l := by
  rw [chainSign, chainSign, Nat.choose_succ_succ', Nat.choose_one_right, pow_add]

/-- The part of the cycle of an element on the faces of dimension `l`. -/
def cyclePart (d : SimplexCategoryᵒᵖ) (l : ℕ) :
    (DiagramBasis p W d →₀ k) →+ (levelModule (diagramComplex p W) d).carrier :=
  chainSign l • ∑ I : SimplexFace d.unop.len l,
    (formTimes (diagramComplex p W) (PolynomialForm.whitneyForm k I)).comp
      (faceElement p W (faceOperator I : d ⟶ op ⦋l⦌))

/-- The cycle of an element over a simplex. -/
def diagramCycle (d : SimplexCategoryᵒᵖ) :
    (DiagramBasis p W d →₀ k) →+ (levelModule (diagramComplex p W) d).carrier :=
  ∑ l ∈ Finset.range (d.unop.len + 1), cyclePart p W d l

theorem cyclePart_apply (d : SimplexCategoryᵒᵖ) (l : ℕ) (a : DiagramBasis p W d →₀ k) :
    cyclePart p W d l a = chainSign l • ∑ I : SimplexFace d.unop.len l,
      formTimes (diagramComplex p W) (PolynomialForm.whitneyForm k I)
        (faceElement p W (faceOperator I : d ⟶ op ⦋l⦌) a) := by
  simp [cyclePart]

theorem diagramCycle_eq_sum {d : SimplexCategoryᵒᵖ} {N : ℕ} (hN : d.unop.len < N)
    (a : DiagramBasis p W d →₀ k) :
    diagramCycle p W d a = ∑ l ∈ Finset.range N, cyclePart p W d l a := by
  rw [diagramCycle, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_subset (Finset.range_subset_range.2 hN) fun l _ hl => ?_
  rw [Finset.mem_range, not_lt] at hl
  have := isEmpty_simplexFace (Nat.lt_of_succ_le hl)
  rw [cyclePart_apply, Finset.univ_eq_empty, Finset.sum_empty, smul_zero]

theorem diagramCycle_mem (d : SimplexCategoryᵒᵖ) (a : DiagramBasis p W d →₀ k) :
    diagramCycle p W d a ∈ (levelModule (diagramComplex p W) d).deg 0 := by
  rw [diagramCycle_eq_sum p W (Nat.lt_succ_self _)]
  refine AddSubgroup.sum_mem _ fun l _ => ?_
  rw [cyclePart_apply]
  refine AddSubgroup.zsmul_mem _ (AddSubgroup.sum_mem _ fun I _ => ?_) _
  simpa using formTimes_mem (diagramComplex p W) (PolynomialForm.whitneyForm_mem (k := k) ⇑I)
    (faceElement_mem p W (faceOperator I) a)

/-- The face spanned by a face and a vertex off it. -/
theorem sum_insert_vertex {n l : ℕ} {M : Type*} [AddCommGroup M]
    (T : (Fin (n + 1)) → SimplexFace n l → M) (hT : ∀ v I, (∃ i, I i = v) → T v I = 0) :
    ∑ I : SimplexFace n l, ∑ v, T v I =
      ∑ J : SimplexFace n (l + 1), ∑ j : Fin (l + 2),
        T (J j) ((Fin.succAboveOrderEmb j).trans J) := by
  classical
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', eq_comm]
  refine Finset.sum_of_injOn (fun x => ((Fin.succAboveOrderEmb x.2).trans x.1, x.1 x.2)) ?_ ?_ ?_
    fun _ _ => rfl
  · rintro ⟨J, j⟩ _ ⟨J', j'⟩ _ h
    simp only [Prod.mk.injEq] at h
    have hr : Set.range J = Set.range J' := by
      have key : ∀ (J : SimplexFace n (l + 1)) (j : Fin (l + 2)),
          Set.range J = insert (J j) (Set.range ((Fin.succAboveOrderEmb j).trans J)) := by
        intro J j
        ext v
        constructor
        · rintro ⟨i, rfl⟩
          cases i using Fin.succAboveCases j with
          | x => exact Set.mem_insert _ _
          | p i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
        · rintro (rfl | ⟨i, rfl⟩)
          · exact ⟨j, rfl⟩
          · exact ⟨_, rfl⟩
      rw [key J j, key J' j', h.1, h.2]
    obtain rfl : J = J' := OrderEmbedding.range_inj.1 hr
    exact Prod.ext rfl (J.injective h.2)
  · exact fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  · rintro ⟨I, v⟩ _ hx
    refine hT v I ?_
    by_contra hv
    apply hx
    let s : Finset (Fin (n + 1)) := insert v (Finset.univ.map I.toEmbedding)
    have hs : s.card = l + 2 := by
      rw [Finset.card_insert_of_notMem (by simpa using hv), Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
    let J : SimplexFace n (l + 1) := s.orderEmbOfFin hs
    obtain ⟨j, hj⟩ : v ∈ Set.range J := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_self _ _
    refine ⟨(J, j), Finset.mem_univ _, Prod.ext (OrderEmbedding.range_inj.1 ?_) hj⟩
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      have hw : J (j.succAbove i) ∈ s := Finset.orderEmbOfFin_mem _ _ _
      rcases Finset.mem_insert.1 hw with h | h
      · exact absurd (J.injective (h.trans hj.symm)) (Fin.succAbove_ne j i)
      · simpa using h
    · rintro ⟨i, rfl⟩
      obtain ⟨x, hx⟩ : I i ∈ Set.range J := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.mem_univ _))
      obtain ⟨y, rfl⟩ : ∃ y, j.succAbove y = x := Fin.exists_succAbove_eq (by
        rintro rfl
        exact hv ⟨i, hx.symm.trans hj⟩)
      exact ⟨y, hx⟩

/-- The cycle of an element is closed. -/
theorem d_diagramCycle (d : SimplexCategoryᵒᵖ) (a : DiagramBasis p W d →₀ k) :
    (levelModule (diagramComplex p W) d).d (diagramCycle p W d a) = 0 := by
  obtain ⟨⟨n⟩⟩ := d
  let d : SimplexCategoryᵒᵖ := op ⦋n⦌
  let A (l : ℕ) : (levelModule (diagramComplex p W) d).carrier :=
    ∑ I : SimplexFace n l, formTimes (diagramComplex p W) (d := d) (PolynomialForm.d (PolynomialForm.whitneyForm k I))
      (faceElement p W (faceOperator I : d ⟶ op ⦋l⦌) a)
  let B (l : ℕ) : (levelModule (diagramComplex p W) d).carrier :=
    ∑ I : SimplexFace n l, formTimes (diagramComplex p W) (d := d) (PolynomialForm.whitneyForm k I)
      ((diagramComplex p W).toDGModule.d (faceElement p W (faceOperator I : d ⟶ op ⦋l⦌) a))
  have hB0 : B 0 = 0 := Finset.sum_eq_zero fun I _ => by
    rw [d_faceElement_zero, map_zero]
  have hA : ∀ l, A l = B (l + 1) := by
    intro l
    have h := sum_insert_vertex (n := n) (l := l)
      (fun v I => formTimes (diagramComplex p W) (d := d) (PolynomialForm.whitneyForm k (Fin.cons v ⇑I))
        (faceElement p W (faceOperator I : d ⟶ op ⦋l⦌) a))
      (fun v I hv => by
        rw [PolynomialForm.whitneyForm_eq_zero hv]
        exact map_zero (formTimesAt (diagramComplex p W) d _))
    refine Eq.trans (Finset.sum_congr rfl fun I _ => ?_) (h.trans (Finset.sum_congr rfl fun J _ => ?_))
    · rw [PolynomialForm.d_whitneyForm, formTimes_sum]
    · rw [d_faceElement, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hJ : PolynomialForm.whitneyForm k ⇑J = (-1 : ℤ) ^ (j : ℕ) •
          PolynomialForm.whitneyForm k (Fin.cons (J j) (⇑J ∘ j.succAbove)) := by
        rw [← PolynomialForm.whitneyForm_insertNth]
        exact congrArg _ (Fin.insertNth_self_removeNth j ⇑J).symm
      have hf : (faceOperator J : d ⟶ op ⦋l + 1⦌) ≫ (SimplexCategory.δ j).op =
          faceOperator ((Fin.succAboveOrderEmb j).trans J) :=
        Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ rfl)
      rw [map_zsmul, hJ, formTimes_zsmul, smul_smul, hf, ← pow_add,
        Even.neg_one_pow ⟨(j : ℕ), rfl⟩, one_smul]
      rfl
  have hd : ∀ l, (levelModule (diagramComplex p W) d).d (cyclePart p W d l a) =
      chainSign l • A l + (chainSign l * (-1) ^ l) • B l := by
    intro l
    rw [cyclePart_apply, map_zsmul, map_sum, ← smul_smul, ← smul_add]
    refine congrArg (chainSign l • ·) ((Finset.sum_congr rfl fun I _ => ?_).trans
      (Finset.sum_add_distrib.trans
        (congrArg₂ (· + ·) rfl (Finset.smul_sum (r := (-1 : ℤ) ^ l)).symm)))
    rw [d_formTimes (diagramComplex p W) (PolynomialForm.whitneyForm_mem (k := k) ⇑I), Int.negOnePow_neg,
      Int.coe_negOnePow_natCast]
  show (levelModule (diagramComplex p W) d).d (diagramCycle p W d a) = 0
  rw [diagramCycle_eq_sum p W (d := d) (N := n + 1) (Nat.lt_succ_self n), map_sum]
  let C (l : ℕ) : (levelModule (diagramComplex p W) d).carrier := chainSign (l + 1) • B l
  have hC : ∀ l ∈ Finset.range (n + 1),
      (levelModule (diagramComplex p W) d).d (cyclePart p W d l a) = C l - C (l + 1) := by
    intro l _
    rw [hd, hA, add_comm, sub_eq_add_neg]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [mul_comm, ← chainSign_succ]
    · simp only [C, chainSign_succ (l + 1), chainSign_succ l, ← neg_smul]
      refine congrArg (· • B (l + 1)) ?_
      rw [pow_succ, show -(((-1 : ℤ) ^ l * -1) * ((-1) ^ l * chainSign l)) =
        ((-1 : ℤ) ^ l * (-1) ^ l) * chainSign l by ring, ← pow_add, Even.neg_one_pow ⟨l, rfl⟩,
        one_mul]
  rw [Finset.sum_congr rfl hC, Finset.sum_range_sub']
  have hn : B (n + 1) = 0 := by
    have := isEmpty_simplexFace (Nat.lt_succ_self n)
    simp [B]
  simp only [C, hB0, hn, smul_zero, sub_zero]

/-- The cycles commute with the simplicial operators. -/
theorem restrictModule_diagramCycle {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    (a : DiagramBasis p W d →₀ k) :
    restrictModule (diagramComplex p W) θ (diagramCycle p W d a) =
      diagramCycle p W e (diagramModuleMap p W θ a) := by
  obtain ⟨⟨n⟩⟩ := d
  obtain ⟨⟨m⟩⟩ := e
  rw [diagramCycle_eq_sum p W (N := n + m + 1) (show n < n + m + 1 by omega),
    diagramCycle_eq_sum p W (N := n + m + 1) (show m < n + m + 1 by omega), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [cyclePart_apply, cyclePart_apply, map_zsmul, map_sum]
  refine congrArg _ ?_
  let f : Fin (m + 1) → Fin (n + 1) := θ.unop.toOrderHom
  let T (J : SimplexFace m l) : (levelModule (diagramComplex p W) (op ⦋m⦌)).carrier :=
    formTimes (diagramComplex p W) (d := op ⦋m⦌) (PolynomialForm.whitneyForm k ⇑J)
      (faceElement p W (θ ≫ faceOperator J : _ ⟶ op ⦋l⦌) a)
  classical
  let S : Finset (SimplexFace m l) := Finset.univ.filter fun J => Function.Injective (f ∘ J)
  have hT : ∑ J ∈ S, T J = ∑ J, T J :=
    Finset.sum_filter_of_ne fun J _ hJ => by
      by_contra h
      exact hJ ((congrArg (formTimes (diagramComplex p W) (d := op ⦋m⦌) (PolynomialForm.whitneyForm k ⇑J))
        (faceElement_eq_zero p W (g := θ ≫ faceOperator J) h a)).trans (map_zero _))
  let lifts (I : SimplexFace n l) : Finset (Fin (l + 1) → Fin (m + 1)) :=
    Fintype.piFinset fun i => Finset.univ.filter fun b => f b = I i
  have hsm : ∀ {I : SimplexFace n l} {J}, J ∈ lifts I → StrictMono J ∧ f ∘ J = I := by
    intro I J hJ
    have h : ∀ i, f (J i) = I i := fun i =>
      (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hJ i)).2
    refine ⟨fun i j hij => lt_of_not_ge fun hle => ?_, funext h⟩
    have h' := θ.unop.toOrderHom.monotone hle
    exact absurd (I.strictMono hij) (not_lt.2 ((h j).symm.trans_le (h'.trans_eq (h i))))
  have hR : ∀ J : SimplexFace m l, T J = formTimes (diagramComplex p W) (d := op ⦋m⦌) (PolynomialForm.whitneyForm k ⇑J)
      (faceElement p W (faceOperator J : _ ⟶ op ⦋l⦌) (diagramModuleMap p W θ a)) := fun J =>
    congrArg (formTimes (diagramComplex p W) (d := op ⦋m⦌) (PolynomialForm.whitneyForm k ⇑J))
      (faceElement_comp p W θ (faceOperator J) a).symm
  refine Eq.trans ?_ (hT.trans (Finset.sum_congr rfl fun J _ => hR J))
  refine Eq.trans (Finset.sum_congr rfl fun I _ => ?_)
    ((Finset.sum_sigma (Finset.univ : Finset (SimplexFace n l)) lifts fun x =>
      formTimes (diagramComplex p W) (d := op ⦋m⦌) (PolynomialForm.whitneyForm k x.2)
        (faceElement p W (faceOperator x.1 : _ ⟶ op ⦋l⦌) a)).symm.trans
      (Finset.sum_bij (fun x hx => OrderEmbedding.ofStrictMono x.2
          (hsm (Finset.mem_sigma.1 hx).2).1) ?_ ?_ ?_ ?_))
  · rw [restrictModule_formTimes, PolynomialForm.pullback_whitneyForm]
    exact formTimes_sum (diagramComplex p W) _ _ _
  · intro x hx
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    show Function.Injective (f ∘ x.2)
    rw [(hsm (Finset.mem_sigma.1 hx).2).2]
    exact x.1.injective
  · rintro ⟨I, J⟩ hx ⟨I', J'⟩ hx' h
    obtain rfl : J = J' := congrArg DFunLike.coe h
    obtain rfl : I = I' := DFunLike.coe_injective
      ((hsm (Finset.mem_sigma.1 hx).2).2.symm.trans (hsm (Finset.mem_sigma.1 hx').2).2)
    rfl
  · intro J hJ
    have hJ' : Function.Injective (f ∘ J) := (Finset.mem_filter.1 hJ).2
    refine ⟨⟨OrderEmbedding.ofStrictMono (f ∘ J)
      ((θ.unop.toOrderHom.monotone.comp J.monotone).strictMono_of_injective hJ'), ⇑J⟩, ?_, rfl⟩
    refine Finset.mem_sigma.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun i => ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  · intro x hx
    refine congrArg _ (congrArg (fun g => faceElement p W g a) (Quiver.Hom.unop_inj ?_))
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (hsm (Finset.mem_sigma.1 hx).2).2.symm)

end DerivedGeometry
