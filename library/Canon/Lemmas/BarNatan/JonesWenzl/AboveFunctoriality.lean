/-
The operation on complexes bounded above is functorial in chain maps and in chain homotopies.
-/
import Canon.BarNatan.BoundedAboveOperation
import Mathlib.Algebra.Homology.Homotopy

/-!
# Functoriality of the operation on complexes bounded above

A family of chain maps, one in every slot, induces a chain map between the tensor-type complexes
of complexes bounded above, and slotwise homotopic families induce homotopic maps.  Hence
slotwise homotopy equivalent complexes give homotopy equivalent results.

The computations are made with graded matrices between the summands in each slot: a matrix of
degree `e` has nonzero entries only from degree `p` to degree `p + e`, so in a composite every
slot passes through a single chain object, which is a finite formal sum.

## Main results

* `BarNatan.aboveMat_comp`: the composition law of the induced matrices.
* `BarNatan.boundedAboveMap`: the induced chain map, with `boundedAboveMap_id` and
  `boundedAboveMap_comp`.
* `BarNatan.nonempty_homotopy_boundedAboveMap`: slotwise homotopies.
* `BarNatan.nonempty_homotopyEquiv_boundedAboveOperation`: slotwise homotopy equivalences.
-/

open CategoryTheory

namespace BarNatan

universe v v' u u'

section Slot

variable {A : Type u} [Category.{v} A] [Preadditive A] {c : ComplexShape ℤ}
variable {K L M : HomologicalComplex (Mat_ A) c}

/-- A matrix between the chain objects of two complexes in all pairs of degrees. -/
abbrev SlotMap (K L : HomologicalComplex (Mat_ A) c) : Type v := ∀ p q : ℤ, K.X p ⟶ L.X q

/-- The entry of such a matrix between two summands. -/
def slotEntry (φ : SlotMap K L) (x : ComplexSummand K) (y : ComplexSummand L) :
    (K.X x.1).X x.2 ⟶ (L.X y.1).X y.2 :=
  φ x.1 y.1 x.2 y.2

/-- A matrix has degree `e` when its blocks off that degree vanish. -/
def SlotGraded (φ : SlotMap K L) (e : ℤ) : Prop := ∀ p q : ℤ, q ≠ p + e → φ p q = 0

/-- The composite of a matrix of degree `e` with another one. -/
noncomputable def slotThen (φ : SlotMap K L) (ψ : SlotMap L M) (e : ℤ) : SlotMap K M :=
  fun p q => φ p (p + e) ≫ ψ (p + e) q

/-- The matrix of a chain map. -/
noncomputable def slotHom (f : K ⟶ L) : SlotMap K L :=
  fun p q => if h : p = q then f.f p ≫ (L.XIsoOfEq h).hom else 0

/-- The matrix of a chain map between equal degrees is its component. -/
theorem slotHom_self (f : K ⟶ L) (p : ℤ) : slotHom f p p = f.f p := by
  rw [slotHom, dif_pos rfl, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]

/-- The matrix of a chain map between different degrees is zero. -/
theorem slotHom_of_ne (f : K ⟶ L) {p q : ℤ} (h : p ≠ q) : slotHom f p q = 0 :=
  dif_neg h

/-- The matrix of a chain map has degree zero. -/
theorem slotGraded_slotHom (f : K ⟶ L) : SlotGraded (slotHom f) 0 :=
  fun p q h => slotHom_of_ne f (by omega)

/-- The matrix of a differential has the degree of the shape. -/
theorem slotGraded_d (K : HomologicalComplex (Mat_ A) c) {e : ℤ}
    (he : ∀ i j, c.Rel i j → j = i + e) : SlotGraded (fun p q => K.d p q) e :=
  fun p q h => K.shape p q fun hr => h (he p q hr)

/-- A chain map followed by a matrix, in one pair of degrees. -/
theorem slotThen_slotHom (f : K ⟶ L) (ψ : SlotMap L M) :
    slotThen (slotHom f) ψ 0 = fun p q => f.f p ≫ ψ p q := by
  funext p q
  simp only [slotThen]
  rw [add_zero, slotHom_self]

/-- A matrix followed by the matrix of a chain map, in one pair of degrees. -/
theorem slotThen_slotHom' {φ : SlotMap K L} {e : ℤ} (hφ : SlotGraded φ e) (g : L ⟶ M) :
    slotThen φ (slotHom g) e = fun p q => φ p q ≫ g.f q := by
  funext p q
  by_cases h : q = p + e
  · subst h
    rw [slotThen, slotHom_self]
  · rw [slotThen, slotHom_of_ne g (Ne.symm h), Limits.comp_zero, hφ p q h, Limits.zero_comp]

/-- Chain maps compose as their matrices do. -/
theorem slotThen_slotHom_slotHom (f : K ⟶ L) (g : L ⟶ M) :
    slotThen (slotHom f) (slotHom g) 0 = slotHom (f ≫ g) := by
  rw [slotThen_slotHom]
  funext p q
  by_cases h : p = q
  · subst h
    rw [slotHom_self, slotHom_self, HomologicalComplex.comp_f]
  · rw [slotHom_of_ne g h, slotHom_of_ne (f ≫ g) h, Limits.comp_zero]

/-- The identity entries of a complex are those of the matrix of the identity. -/
theorem summandId_eq_slotEntry (K : HomologicalComplex (Mat_ A) c) (x y : ComplexSummand K) :
    summandId K x y = slotEntry (slotHom (𝟙 K)) x y := by
  obtain ⟨p, a⟩ := x
  obtain ⟨q, b⟩ := y
  by_cases h : p = q
  · subst h
    have h1 : slotHom (𝟙 K) (p : ℤ) p = 𝟙 (K.X p) := slotHom_self _ _
    rw [slotEntry, h1]
    by_cases hab : a = b
    · subst hab
      exact (dif_pos rfl).trans (Mat_.id_apply_self _ _).symm
    · refine (dif_neg fun h' => hab ?_).trans (Mat_.id_apply_of_ne _ _ _ hab).symm
      exact eq_of_heq (Sigma.mk.inj h').2
  · have h1 : slotHom (𝟙 K) (p : ℤ) q = 0 := slotHom_of_ne _ fun h' => h (Subtype.ext h')
    rw [slotEntry, h1]
    exact dif_neg fun h' => h (Sigma.mk.inj h').1

end Slot

/-- The sign of a slot as a power of minus one. -/
theorem operationSign_eq_negOnePow {ι : Type} [Fintype ι] [LinearOrder ι] (r : ι → ℤ) (i : ι) :
    operationSign r i = ((∑ l ∈ Finset.univ.filter (· < i), r l).negOnePow : ℤ) := by
  rw [operationSign, neg_one_pow_natAbs]

/-- A slot's sign does not see a change of the degree in a slot that is not before it. -/
theorem operationSign_add_single_of_le {ι : Type} [Fintype ι] [LinearOrder ι] (r : ι → ℤ)
    {i k : ι} (h : i ≤ k) (e : ℤ) :
    operationSign (fun l => r l + if l = k then e else 0) i = operationSign r i := by
  rw [operationSign, operationSign, Finset.sum_add_distrib, Finset.sum_ite_eq', if_neg, add_zero]
  simpa using h

/-- A slot's sign changes when an odd number is added to the degree in an earlier slot. -/
theorem operationSign_add_single_of_lt {ι : Type} [Fintype ι] [LinearOrder ι] (r : ι → ℤ)
    {i k : ι} (h : k < i) {e : ℤ} (he : Odd e) :
    operationSign (fun l => r l + if l = k then e else 0) i = -operationSign r i := by
  rw [operationSign_eq_negOnePow, operationSign_eq_negOnePow, Finset.sum_add_distrib,
    Finset.sum_ite_eq', if_pos (by simpa using h), Int.negOnePow_add, Int.negOnePow_odd e he]
  simp

/-- The sign of a slot squares to one. -/
theorem operationSign_mul_self {ι : Type} [Fintype ι] [LinearOrder ι] (r : ι → ℤ) (i : ι) :
    operationSign r i * operationSign r i = 1 := by
  rw [operationSign_eq_negOnePow]
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- For a shape that steps by one, two degrees are related when they differ by the step. -/
theorem StepsByOne.exists_rel_iff {c : ComplexShape ℤ} (hc : StepsByOne c) :
    ∃ e : ℤ, Odd e ∧ ∀ i j, c.Rel i j ↔ j = i + e := by
  rcases hc with rfl | rfl
  · exact ⟨1, odd_one, fun i j => eq_comm⟩
  · refine ⟨-1, odd_neg_one, fun i j => ?_⟩
    change j + 1 = i ↔ j = i + -1
    omega

section Operation

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
variable {c : ComplexShape ℤ} {F : (∀ i, C i) ⥤ C'}
variable {Ω Ω' Ω'' : ∀ i, HomologicalComplex (Mat_ (C i)) c}
variable {hΩ : ∀ i, boundedAbove (Ω i)} {hΩ' : ∀ i, boundedAbove (Ω' i)}
  {hΩ'' : ∀ i, boundedAbove (Ω'' i)}

/-- The value of a functor at the entries of matrices, one in every slot. -/
def aboveValue (F : (∀ i, C i) ⥤ C') (φ : ∀ i, SlotMap (Ω i) (Ω' i))
    (x : ∀ i, ComplexSummand (Ω i)) (y : ∀ i, ComplexSummand (Ω' i)) :
    F.obj (fun i => ((Ω i).X (x i).1).X (x i).2) ⟶
      F.obj (fun i => ((Ω' i).X (y i).1).X (y i).2) :=
  F.map ((fun l => slotEntry (φ l) (x l) (y l) :
      ∀ l, ((Ω l).X (x l).1).X (x l).2 ⟶ ((Ω' l).X (y l).1).X (y l).2) :
    (fun l => ((Ω l).X (x l).1).X (x l).2) ⟶ (fun l => ((Ω' l).X (y l).1).X (y l).2))

/-- The matrix between the chain objects in two total degrees made of the values at matrices in
every slot, times a number depending on the multidegree of the source. -/
noncomputable def aboveMat (F : (∀ i, C i) ⥤ C') (hΩ : ∀ i, boundedAbove (Ω i))
    (hΩ' : ∀ i, boundedAbove (Ω' i)) (σ : (ι → ℤ) → ℤ) (φ : ∀ i, SlotMap (Ω i) (Ω' i))
    (r s : ℤ) : aboveObj F Ω hΩ r ⟶ aboveObj F Ω' hΩ' s :=
  fun x y => σ (fun l => ((x.1 l).1 : ℤ)) • aboveValue F φ x.1 y.1

/-- The composite of the values at matrices in every slot, summed over the middle summands. -/
theorem sum_aboveValue_comp (hF : IsSlotAdditive F) (σ τ : (ι → ℤ) → ℤ)
    (φ : ∀ i, SlotMap (Ω i) (Ω' i)) (ψ : ∀ i, SlotMap (Ω' i) (Ω'' i)) (e : ι → ℤ)
    (hφ : ∀ i, SlotGraded (φ i) (e i)) {r s : ℤ} [Fintype (AboveIndex Ω' s)]
    (hs : s = r + ∑ i, e i) (x : AboveIndex Ω r) (z : ∀ i, ComplexSummand (Ω'' i)) :
    ∑ y : AboveIndex Ω' s, (σ (fun l => ((x.1 l).1 : ℤ)) • aboveValue F φ x.1 y.1) ≫
        (τ (fun l => ((y.1 l).1 : ℤ)) • aboveValue F ψ y.1 z) =
      (σ (fun l => ((x.1 l).1 : ℤ)) * τ (fun l => ((x.1 l).1 : ℤ) + e l)) •
        aboveValue F (fun i => slotThen (φ i) (ψ i) (e i)) x.1 z := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : ι → ℤ, p = fun l => ((x.1 l).1 : ℤ) + e l := ⟨_, rfl⟩
  have hcomp : aboveValue F (fun i => slotThen (φ i) (ψ i) (e i)) x.1 z =
      ∑ v : ∀ l, ((Ω' l).X (p l)).ι,
        F.map ((fun l => φ l (x.1 l).1 (p l) (x.1 l).2 (v l) :
            ∀ l, ((Ω l).X (x.1 l).1).X (x.1 l).2 ⟶ ((Ω' l).X (p l)).X (v l)) :
          (fun l => ((Ω l).X (x.1 l).1).X (x.1 l).2) ⟶ (fun l => ((Ω' l).X (p l)).X (v l))) ≫
        F.map ((fun l => ψ l (p l) (z l).1 (v l) (z l).2 :
            ∀ l, ((Ω' l).X (p l)).X (v l) ⟶ ((Ω'' l).X (z l).1).X (z l).2) :
          (fun l => ((Ω' l).X (p l)).X (v l)) ⟶ (fun l => ((Ω'' l).X (z l).1).X (z l).2)) := by
    simp only [← F.map_comp]
    refine (congrArg F.map (funext fun l => ?_)).trans
      (hF.map_sum fun l (w : ((Ω' l).X (p l)).ι) =>
        φ l (x.1 l).1 (p l) (x.1 l).2 w ≫ ψ l (p l) (z l).1 w (z l).2)
    subst hp
    exact Mat_.comp_apply _ _ _ _
  have hdeg : ∀ y : AboveIndex Ω' s, aboveValue F φ x.1 y.1 ≠ 0 →
      (fun l => ((y.1 l).1 : ℤ)) = p := fun y hy => hp.symm ▸ funext fun l => by
    by_contra h
    exact hy (hF.map_eq_zero _ l (congrFun (congrFun (hφ l (x.1 l).1 (y.1 l).1 h) (x.1 l).2)
      (y.1 l).2))
  rw [hcomp, Finset.smul_sum]
  refine Finset.sum_bij_ne_zero (fun y _ hy l =>
    cast (congrArg (fun q => ((Ω' l).X q).ι) (congrFun (hdeg y fun h => hy (by
      rw [h, smul_zero, Limits.zero_comp])) l)) (y.1 l).2) (fun _ _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro y₁ _ h₁ y₂ _ h₂ h
    have d₁ := hdeg y₁ fun h' => h₁ (by rw [h', smul_zero, Limits.zero_comp])
    have d₂ := hdeg y₂ fun h' => h₂ (by rw [h', smul_zero, Limits.zero_comp])
    refine Subtype.ext (funext fun l => ?_)
    have hl := congrFun h l
    have e₁ : (y₁.1 l).1 = (y₂.1 l).1 := Subtype.ext ((congrFun d₁ l).trans (congrFun d₂ l).symm)
    refine Sigma.ext e₁ ?_
    exact ((cast_heq _ _).symm.trans (heq_of_eq hl)).trans (cast_heq _ _)
  · intro v _ hv
    have hne : ∀ l, ¬ Limits.IsZero ((Ω' l).X (p l)) := fun l h => hv (by
      rw [show F.map _ = 0 from hF.map_eq_zero _ l (congrFun (congrFun
          (h.eq_of_tgt (φ l (x.1 l).1 (p l)) 0) (x.1 l).2) (v l)),
        Limits.zero_comp, smul_zero])
    let y : AboveIndex Ω' s := ⟨fun l => ⟨⟨p l, hne l⟩, v l⟩, by
      rw [hs, ← x.2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => congrFun hp l⟩
    refine ⟨y, Finset.mem_univ _, ?_, funext fun l => eq_of_heq (cast_heq _ _)⟩
    intro h0
    apply hv
    replace h0 := (((Preadditive.zsmul_comp _ _ _).trans
      (congrArg (_ • ·) (Preadditive.comp_zsmul _ _ _))).trans (smul_smul _ _ _)).symm.trans h0
    exact (congrArg (fun q => (σ _ * τ q) • _) hp.symm).trans h0
  · intro y _ hy
    have d := hdeg y fun h' => hy (by rw [h', smul_zero, Limits.zero_comp])
    obtain ⟨y, hys⟩ := y
    obtain ⟨q, w, rfl⟩ : ∃ (q : ∀ l, {q : ℤ // ¬ Limits.IsZero ((Ω' l).X q)})
        (w : ∀ l, ((Ω' l).X (q l)).ι), y = fun l => ⟨q l, w l⟩ :=
      ⟨fun l => (y l).1, fun l => (y l).2, rfl⟩
    obtain rfl : (fun l => (q l : ℤ)) = p := d
    refine (((Preadditive.zsmul_comp _ _ _).trans
      (congrArg (_ • ·) (Preadditive.comp_zsmul _ _ _))).trans (smul_smul _ _ _)).trans ?_
    exact congrArg (fun q => (σ _ * τ q) • _) hp

/-- **The composition law** of the matrices induced by matrices in every slot. -/
theorem aboveMat_comp (hF : IsSlotAdditive F) (σ τ : (ι → ℤ) → ℤ)
    (φ : ∀ i, SlotMap (Ω i) (Ω' i)) (ψ : ∀ i, SlotMap (Ω' i) (Ω'' i)) (e : ι → ℤ)
    (hφ : ∀ i, SlotGraded (φ i) (e i)) {r s t : ℤ} (hs : s = r + ∑ i, e i) :
    aboveMat F hΩ hΩ' σ φ r s ≫ aboveMat F hΩ' hΩ'' τ ψ s t =
      aboveMat F hΩ hΩ'' (fun p => σ p * τ (fun l => p l + e l))
        (fun i => slotThen (φ i) (ψ i) (e i)) r t := by
  have := finite_aboveIndex Ω' hΩ' s
  let := Fintype.ofFinite (AboveIndex Ω' s)
  funext x z
  exact sum_aboveValue_comp hF σ τ φ ψ e hφ hs x z.1

/-- The differential as a sum over the slots of induced matrices. -/
theorem aboveD_eq_sum (r s : ℤ) :
    aboveD F Ω hΩ r s = ∑ i, aboveMat F hΩ hΩ (fun p => operationSign p i)
      (Function.update (fun l => slotHom (𝟙 (Ω l))) i fun p q => (Ω i).d p q) r s := by
  funext x y
  rw [mat_sum_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (congrArg F.map (funext fun l => ?_))
  by_cases h : l = i
  · subst h
    rw [if_pos rfl, slotEntry, Function.update_self]
    rfl
  · rw [if_neg h, Function.update_of_ne h]
    exact summandId_eq_slotEntry _ _ _

/-- Induced matrices are additive in each slot. -/
theorem aboveMat_update_add (hF : IsSlotAdditive F) (σ : (ι → ℤ) → ℤ)
    (φ : ∀ i, SlotMap (Ω i) (Ω' i)) (k : ι) (a b : SlotMap (Ω k) (Ω' k)) (r s : ℤ) :
    aboveMat F hΩ hΩ' σ (Function.update φ k (a + b)) r s =
      aboveMat F hΩ hΩ' σ (Function.update φ k a) r s +
        aboveMat F hΩ hΩ' σ (Function.update φ k b) r s := by
  funext x y
  have key : ∀ u : SlotMap (Ω k) (Ω' k), (fun l => slotEntry (Function.update φ k u l) (x.1 l)
      (y.1 l)) = Function.update (fun l => slotEntry (φ l) (x.1 l) (y.1 l)) k
        (slotEntry u (x.1 k) (y.1 k)) := fun u => funext fun l =>
    Function.apply_update (fun l (u : SlotMap (Ω l) (Ω' l)) => slotEntry u (x.1 l) (y.1 l))
      φ k u l
  refine Eq.trans (congrArg (_ • ·) ((congrArg F.map (key (a + b))).trans (hF _ _ _ k _ _)))
    ((smul_add _ _ _).trans ?_)
  exact congrArg₂ (· + ·) (congrArg (_ • ·) (congrArg F.map (key a)).symm)
    (congrArg (_ • ·) (congrArg F.map (key b)).symm)

variable (hF : IsSlotAdditive F) (hc : StepsByOne c)

/-- Between related degrees the differential of the operation is the matrix of its entries. -/
theorem boundedAboveOperation_d {r s : ℤ} (h : c.Rel r s) :
    (boundedAboveOperation F hF hc Ω hΩ).d r s = aboveD F Ω hΩ r s := by
  classical
  exact if_pos h

/-- The chain map induced by chain maps in every slot. -/
noncomputable def boundedAboveMap (hΩ : ∀ i, boundedAbove (Ω i))
    (hΩ' : ∀ i, boundedAbove (Ω' i)) (f : ∀ i, Ω i ⟶ Ω' i) :
    boundedAboveOperation F hF hc Ω hΩ ⟶ boundedAboveOperation F hF hc Ω' hΩ' where
  f r := aboveMat F hΩ hΩ' (fun _ => 1) (fun i => slotHom (f i)) r r
  comm' r s hrs := by
    classical
    change aboveMat F hΩ hΩ' _ _ r r ≫ (if c.Rel r s then aboveD F Ω' hΩ' r s else 0) =
      (if c.Rel r s then aboveD F Ω hΩ r s else 0) ≫ aboveMat F hΩ hΩ' _ _ s s
    obtain ⟨e, -, he⟩ := hc.exists_rel_iff
    rw [if_pos hrs, if_pos hrs, aboveD_eq_sum, aboveD_eq_sum, Preadditive.comp_sum,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aboveMat_comp hF _ _ _ _ (fun _ => 0) (fun l => slotGraded_slotHom (f l)) (by simp),
      aboveMat_comp hF _ _ _ _ (fun l => if l = i then e else 0) (fun l => ?_)
        (by simp [(he r s).1 hrs])]
    · refine congrArg₂ (fun σ φ => aboveMat F hΩ hΩ' σ φ r s) (funext fun p => ?_)
        (funext fun l => ?_)
      · simp
      · by_cases h : l = i
        · subst h
          rw [Function.update_self, Function.update_self, if_pos rfl, slotThen_slotHom,
            slotThen_slotHom' (slotGraded_d (Ω l) fun a b => (he a b).1)]
          funext p q
          exact (f l).comm p q
        · rw [Function.update_of_ne h, Function.update_of_ne h, if_neg h,
            slotThen_slotHom_slotHom, slotThen_slotHom_slotHom, Category.comp_id,
            Category.id_comp]
    · by_cases h : l = i
      · subst h
        rw [Function.update_self, if_pos rfl]
        exact slotGraded_d (Ω l) fun a b => (he a b).1
      · rw [Function.update_of_ne h, if_neg h]
        exact slotGraded_slotHom _

variable (hΩ hΩ' hΩ'')

/-- Identities induce the identity. -/
theorem boundedAboveMap_id :
    boundedAboveMap hF hc hΩ hΩ (fun i => 𝟙 (Ω i)) = 𝟙 _ := by
  classical
  refine HomologicalComplex.hom_ext _ _ fun r => ?_
  funext x y
  change (1 : ℤ) • aboveValue F (fun i => slotHom (𝟙 (Ω i))) x.1 y.1 =
    (𝟙 (aboveObj F Ω hΩ r) : Mat_.Hom _ _) x y
  rw [one_smul]
  by_cases h : x = y
  · subst h
    refine Eq.trans ?_ (Mat_.id_apply_self (aboveObj F Ω hΩ r) x).symm
    refine (congrArg F.map (funext fun l => ?_)).trans (F.map_id _)
    exact (summandId_eq_slotEntry _ _ _).symm.trans (dif_pos rfl)
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 fun h' => h (Subtype.ext h')
    refine Eq.trans ?_ (Mat_.id_apply_of_ne _ _ _ h).symm
    exact hF.map_eq_zero _ l ((summandId_eq_slotEntry _ _ _).symm.trans (dif_neg hl))

/-- The induced maps compose. -/
theorem boundedAboveMap_comp (f : ∀ i, Ω i ⟶ Ω' i) (g : ∀ i, Ω' i ⟶ Ω'' i) :
    boundedAboveMap hF hc hΩ hΩ' f ≫ boundedAboveMap hF hc hΩ' hΩ'' g =
      boundedAboveMap hF hc hΩ hΩ'' (fun i => f i ≫ g i) := by
  refine HomologicalComplex.hom_ext _ _ fun r => ?_
  rw [HomologicalComplex.comp_f]
  change aboveMat F hΩ hΩ' (fun _ => 1) (fun i => slotHom (f i)) r r ≫
    aboveMat F hΩ' hΩ'' (fun _ => 1) (fun i => slotHom (g i)) r r =
      aboveMat F hΩ hΩ'' (fun _ => 1) (fun i => slotHom (f i ≫ g i)) r r
  rw [aboveMat_comp hF _ _ _ _ (fun _ => 0) (fun l => slotGraded_slotHom (f l)) (by simp)]
  exact congrArg₂ (fun σ φ => aboveMat F hΩ hΩ'' σ φ r r) (funext fun _ => one_mul 1)
    (funext fun l => slotThen_slotHom_slotHom (f l) (g l))

/-- Isomorphic complexes in every slot give isomorphic results. -/
noncomputable def boundedAboveMapIso (α : ∀ i, Ω i ≅ Ω' i) :
    boundedAboveOperation F hF hc Ω hΩ ≅ boundedAboveOperation F hF hc Ω' hΩ' where
  hom := boundedAboveMap hF hc hΩ hΩ' fun i => (α i).hom
  inv := boundedAboveMap hF hc hΩ' hΩ fun i => (α i).inv
  hom_inv_id := by simp only [boundedAboveMap_comp, Iso.hom_inv_id, boundedAboveMap_id]
  inv_hom_id := by simp only [boundedAboveMap_comp, Iso.inv_hom_id, boundedAboveMap_id]

/-- **A homotopy in one slot** gives a homotopy of the induced maps. -/
theorem nonempty_homotopy_boundedAboveMap_update (f : ∀ i, Ω i ⟶ Ω' i) (k : ι)
    {g : Ω k ⟶ Ω' k} (h : Homotopy (f k) g) :
    Nonempty (Homotopy (boundedAboveMap hF hc hΩ hΩ' f)
      (boundedAboveMap hF hc hΩ hΩ' (Function.update f k g))) := by
  classical
  obtain ⟨e, ho, he⟩ := hc.exists_rel_iff
  have hh : SlotGraded h.hom (-e) := fun p q hpq => h.zero p q fun hr =>
    hpq (by have := (he q p).1 hr; omega)
  let H : ∀ r s : ℤ, (boundedAboveOperation F hF hc Ω hΩ).X r ⟶
      (boundedAboveOperation F hF hc Ω' hΩ').X s := fun r s =>
    if c.Rel s r then aboveMat F hΩ hΩ' (fun p => operationSign p k)
      (Function.update (fun l => slotHom (f l)) k h.hom) r s else 0
  refine ⟨⟨H, fun r s hrs => if_neg hrs, fun r => ?_⟩⟩
  have h1 : c.Rel r (r + e) := (he _ _).2 rfl
  have h2 : c.Rel (r + -e) r := (he _ _).2 (by omega)
  rw [dNext_eq _ h1, prevD_eq _ h2]
  refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· ≫ ·) ((boundedAboveOperation_d hF hc h1).trans (aboveD_eq_sum _ _))
      (if_pos h1)).symm
    (congrArg₂ (· ≫ ·) (if_pos h2)
      ((boundedAboveOperation_d hF hc h2).trans (aboveD_eq_sum _ _))).symm) rfl)
  change aboveMat F hΩ hΩ' (fun _ => 1) (fun i => slotHom (f i)) r r =
    (∑ i, aboveMat F hΩ hΩ (fun p => operationSign p i)
        (Function.update (fun l => slotHom (𝟙 (Ω l))) i fun p q => (Ω i).d p q) r (r + e)) ≫
      aboveMat F hΩ hΩ' (fun p => operationSign p k)
        (Function.update (fun l => slotHom (f l)) k h.hom) (r + e) r +
    aboveMat F hΩ hΩ' (fun p => operationSign p k)
        (Function.update (fun l => slotHom (f l)) k h.hom) r (r + -e) ≫
      (∑ i, aboveMat F hΩ' hΩ' (fun p => operationSign p i)
        (Function.update (fun l => slotHom (𝟙 (Ω' l))) i fun p q => (Ω' i).d p q) (r + -e) r) +
    aboveMat F hΩ hΩ' (fun _ => 1) (fun i => slotHom (Function.update f k g i)) r r
  rw [
    Preadditive.sum_comp, Preadditive.comp_sum, ← Finset.sum_add_distrib]
  let dh : SlotMap (Ω k) (Ω' k) := slotThen (fun p q => (Ω k).d p q) h.hom e
  let hd : SlotMap (Ω k) (Ω' k) := slotThen h.hom (fun p q => (Ω' k).d p q) (-e)
  have hgd : ∀ (i l : ι), SlotGraded (Function.update (fun l => slotHom (𝟙 (Ω l))) i
      (fun p q => (Ω i).d p q) l) (if l = i then e else 0) := fun i l => by
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, if_pos rfl]
      exact slotGraded_d (Ω l) fun a b => (he a b).1
    · rw [Function.update_of_ne hl, if_neg hl]
      exact slotGraded_slotHom _
  have hgh : ∀ l, SlotGraded (Function.update (fun l => slotHom (f l)) k h.hom l)
      (if l = k then -e else 0) := fun l => by
    by_cases hl : l = k
    · subst hl
      rw [Function.update_self, if_pos rfl]
      exact hh
    · rw [Function.update_of_ne hl, if_neg hl]
      exact slotGraded_slotHom _
  have hL : ∀ i, aboveMat F hΩ hΩ (fun p => operationSign p i)
        (Function.update (fun l => slotHom (𝟙 (Ω l))) i fun p q => (Ω i).d p q) r (r + e) ≫
      aboveMat F hΩ hΩ' (fun p => operationSign p k)
        (Function.update (fun l => slotHom (f l)) k h.hom) (r + e) r =
      aboveMat F hΩ hΩ'
        (fun p => operationSign p i * operationSign (fun l => p l + if l = i then e else 0) k)
        (if i = k then Function.update (fun l => slotHom (f l)) k dh
          else Function.update (Function.update (fun l => slotHom (f l)) i
            fun p q => (f i).f p ≫ (Ω' i).d p q) k h.hom) r r := fun i => by
    rw [aboveMat_comp hF _ _ _ _ _ (hgd i) (by simp)]
    refine congrArg (fun φ => aboveMat F hΩ hΩ' _ φ r r) (funext fun l => ?_)
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl]
      by_cases hl : l = i
      · subst hl
        simp only [Function.update_self, if_pos, dh]
      · simp only [Function.update_of_ne hl, if_neg hl, slotThen_slotHom_slotHom,
          Category.id_comp]
    · rw [if_neg hik]
      by_cases hl : l = k
      · subst hl
        rw [Function.update_of_ne (Ne.symm hik), Function.update_self, Function.update_self,
          if_neg (Ne.symm hik), slotThen_slotHom]
        funext p q
        exact Category.id_comp _
      · by_cases hl' : l = i
        · subst hl'
          rw [Function.update_self, if_pos rfl, Function.update_of_ne hl,
            Function.update_of_ne hl, Function.update_self,
            slotThen_slotHom' (slotGraded_d (Ω l) fun a b => (he a b).1)]
          funext p q
          exact ((f l).comm p q).symm
        · rw [Function.update_of_ne hl', if_neg hl', Function.update_of_ne hl,
            Function.update_of_ne hl, Function.update_of_ne hl', slotThen_slotHom_slotHom,
            Category.id_comp]
  have hR : ∀ i, aboveMat F hΩ hΩ' (fun p => operationSign p k)
        (Function.update (fun l => slotHom (f l)) k h.hom) r (r + -e) ≫
      aboveMat F hΩ' hΩ' (fun p => operationSign p i)
        (Function.update (fun l => slotHom (𝟙 (Ω' l))) i fun p q => (Ω' i).d p q) (r + -e) r =
      aboveMat F hΩ hΩ'
        (fun p => operationSign p k * operationSign (fun l => p l + if l = k then -e else 0) i)
        (if i = k then Function.update (fun l => slotHom (f l)) k hd
          else Function.update (Function.update (fun l => slotHom (f l)) i
            fun p q => (f i).f p ≫ (Ω' i).d p q) k h.hom) r r := fun i => by
    rw [aboveMat_comp hF _ _ _ _ _ hgh (by simp)]
    refine congrArg (fun φ => aboveMat F hΩ hΩ' _ φ r r) (funext fun l => ?_)
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl]
      by_cases hl : l = i
      · subst hl
        simp only [Function.update_self, if_pos, hd]
      · simp only [Function.update_of_ne hl, if_neg hl, slotThen_slotHom_slotHom,
          Category.comp_id]
    · rw [if_neg hik]
      by_cases hl : l = k
      · subst hl
        rw [Function.update_self, Function.update_of_ne (Ne.symm hik), Function.update_self,
          if_pos rfl, slotThen_slotHom' hh]
        funext p q
        exact Category.comp_id _
      · by_cases hl' : l = i
        · subst hl'
          rw [Function.update_self, if_neg hl, Function.update_of_ne hl,
            Function.update_of_ne hl, Function.update_self, slotThen_slotHom]
        · rw [Function.update_of_ne hl', if_neg hl, Function.update_of_ne hl,
            Function.update_of_ne hl, Function.update_of_ne hl', slotThen_slotHom_slotHom,
            Category.comp_id]
  rw [Finset.sum_eq_single k]
  · rw [hL k, hR k, if_pos rfl, if_pos rfl]
    have hsign : ∀ p : ι → ℤ, operationSign p k *
        operationSign (fun l => p l + if l = k then e else 0) k = 1 := fun p => by
      rw [operationSign_add_single_of_le p le_rfl, operationSign_mul_self]
    have hsign' : ∀ p : ι → ℤ, operationSign p k *
        operationSign (fun l => p l + if l = k then -e else 0) k = 1 := fun p => by
      rw [operationSign_add_single_of_le p le_rfl, operationSign_mul_self]
    simp only [hsign, hsign']
    rw [← aboveMat_update_add hF]
    have hkey : slotHom (f k) = dh + hd + slotHom g := by
      funext p q
      change _ = (Ω k).d p (p + e) ≫ h.hom (p + e) q + h.hom p (p + -e) ≫ (Ω' k).d (p + -e) q +
        slotHom g p q
      by_cases hpq : p = q
      · subst hpq
        rw [slotHom_self, slotHom_self, h.comm p, dNext_eq _ ((he _ _).2 rfl),
          prevD_eq _ ((he (p + -e) p).2 (by omega))]
      · rw [slotHom_of_ne _ hpq, slotHom_of_ne _ hpq, hh (p + e) q (by omega),
          (Ω' k).shape _ _ (fun hr => hpq (by have := (he _ _).1 hr; omega)),
          Limits.comp_zero, Limits.comp_zero, add_zero, add_zero]
    have hg : Function.update (fun l => slotHom (f l)) k (slotHom g) =
        fun l => slotHom (Function.update f k g l) :=
      (funext fun l => (Function.apply_update (fun l (u : Ω l ⟶ Ω' l) => slotHom u) f k g l)).symm
    rw [← hg, ← aboveMat_update_add hF, ← hkey, Function.update_eq_self]
  · intro i _ hik
    rw [hL i, hR i, if_neg hik, if_neg hik]
    funext x y
    refine ((add_smul (M := _) _ _ _).symm.trans (Eq.trans (congrArg (· • _) ?_) (zero_smul ℤ _)))
    suffices hs : ∀ p : ι → ℤ,
        operationSign p i * operationSign (fun l => p l + if l = i then e else 0) k +
          operationSign p k * operationSign (fun l => p l + if l = k then -e else 0) i = 0 from hs _
    intro p
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · rw [operationSign_add_single_of_lt _ hlt ho,
        operationSign_add_single_of_le _ hlt.le]
      ring
    · rw [operationSign_add_single_of_le _ hgt.le,
        operationSign_add_single_of_lt _ hgt ho.neg]
      ring
  · exact fun hk => absurd (Finset.mem_univ k) hk

/-- **Homotopies in all slots** give a homotopy of the induced maps. -/
theorem nonempty_homotopy_boundedAboveMap (f g : ∀ i, Ω i ⟶ Ω' i)
    (h : ∀ i, Homotopy (f i) (g i)) :
    Nonempty (Homotopy (boundedAboveMap hF hc hΩ hΩ' f) (boundedAboveMap hF hc hΩ hΩ' g)) := by
  classical
  have key : ∀ J : Finset ι, Nonempty (Homotopy (boundedAboveMap hF hc hΩ hΩ' f)
      (boundedAboveMap hF hc hΩ hΩ' fun i => if i ∈ J then g i else f i)) := fun J => by
    induction J using Finset.induction_on with
    | empty => exact ⟨Homotopy.ofEq (by simp)⟩
    | @insert k J hk ih =>
      obtain ⟨H₁⟩ := ih
      obtain ⟨H₂⟩ := nonempty_homotopy_boundedAboveMap_update hΩ hΩ' hF hc
        (fun i => if i ∈ J then g i else f i) k (g := g k)
        ((Homotopy.ofEq (if_neg hk)).trans (h k))
      refine ⟨H₁.trans (H₂.trans (Homotopy.ofEq (congrArg _ (funext fun i => ?_))))⟩
      by_cases hi : i = k
      · subst hi
        rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
      · rw [Function.update_of_ne hi]
        simp [hi]
  obtain ⟨H⟩ := key Finset.univ
  exact ⟨H.trans (Homotopy.ofEq (congrArg _ (funext fun i => if_pos (Finset.mem_univ i))))⟩

/-- **Homotopy equivalent complexes in every slot give homotopy equivalent results.** -/
theorem nonempty_homotopyEquiv_boundedAboveOperation
    (h : ∀ i, Nonempty (HomotopyEquiv (Ω i) (Ω' i))) :
    Nonempty (HomotopyEquiv (boundedAboveOperation F hF hc Ω hΩ)
      (boundedAboveOperation F hF hc Ω' hΩ')) := by
  let E := fun i => (h i).some
  obtain ⟨H₁⟩ := nonempty_homotopy_boundedAboveMap hΩ hΩ hF hc
    (fun i => (E i).hom ≫ (E i).inv) (fun i => 𝟙 _) fun i => (E i).homotopyHomInvId
  obtain ⟨H₂⟩ := nonempty_homotopy_boundedAboveMap hΩ' hΩ' hF hc
    (fun i => (E i).inv ≫ (E i).hom) (fun i => 𝟙 _) fun i => (E i).homotopyInvHomId
  exact ⟨⟨boundedAboveMap hF hc hΩ hΩ' fun i => (E i).hom,
    boundedAboveMap hF hc hΩ' hΩ fun i => (E i).inv,
    (Homotopy.ofEq (boundedAboveMap_comp hΩ hΩ' hΩ hF hc _ _)).trans
      (H₁.trans (Homotopy.ofEq (boundedAboveMap_id hΩ hF hc))),
    (Homotopy.ofEq (boundedAboveMap_comp hΩ' hΩ hΩ' hF hc _ _)).trans
      (H₂.trans (Homotopy.ofEq (boundedAboveMap_id hΩ' hF hc)))⟩⟩

end Operation

end BarNatan
