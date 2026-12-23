import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.Hull
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.MiddleValue
import Canon.Lemmas.InfinityCat.KanExtension.SplitLegs
import Canon.Lemmas.InfinityCat.SectionKan.Detection

/-!
# The legs of an object over the interval

Among the maps over the interval that keep the gap there is at most one from the identity of the
interval to an object, and there is one exactly when the object has zeros and ones.  Such an object
has three legs: its zeros, its gap and its ones.  Every map from an object at one end of the
interval factors through exactly one of the two outer legs, and the three legs split the fibre of an
infinity-category with several compatible tensor products.

## Main definitions and results

* `Checks.MoritaMapping.Gap`, `Checks.MoritaMapping.gapMiddle`
* `Checks.MoritaMapping.areLegs_endLeg`
* `Checks.MoritaMapping.splitFibre_addLeg`
* `Checks.MoritaMapping.isCoCartesianEdge_of_legs`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.KanExtension SatakeTheory

noncomputable section

namespace Checks.MoritaMapping

namespace OverInterval

variable {x y : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)}

/-- The inclusion of an interval that begins at the place `a`. -/
def shift (a : ℕ) (h₁ : a + len x ≤ len y) (h₂ : ∀ n ≤ len x, a + n < zeros y ↔ n < zeros x) :
    x ⟶ y :=
  mkHom (a + ·) (fun n hn => by omega) (fun m n h _ => by omega) h₂

variable {a : ℕ} {h₁ : a + len x ≤ len y} {h₂ : ∀ n ≤ len x, a + n < zeros y ↔ n < zeros x}

theorem value_shift {n : ℕ} (hn : n ≤ len x) : value (shift a h₁ h₂) n = a + n :=
  value_mkHom _ _ _ hn

theorem gapMaps_shift : gapMaps (shift a h₁ h₂).op :=
  (gapMaps_iff _).2 fun h₀ hl => by
    change value (shift a h₁ h₂) (zeros x) = value (shift a h₁ h₂) (zeros x - 1) + 1
    change 0 < zeros x at h₀
    change zeros x ≤ len x at hl
    rw [value_shift hl, value_shift (by omega)]
    omega

/-- The constant map of a row of letters to the interval. -/
def constObj (n : ℕ) (v : Fin 2) : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) :=
  Over.mk (Y := DeltaN.of fun _ => ⦋n⦌) fun _ => SimplexCategory.const _ _ v

theorem len_constObj (n : ℕ) (v : Fin 2) : len (constObj.{u} n v) = n := rfl

theorem zeros_constObj (n : ℕ) (v : Fin 2) :
    zeros (constObj.{u} n v) = if v = 0 then n + 1 else 0 := by
  have h : ∀ i : Fin (n + 1), v = (0 : Fin 2) ↔ (i : ℕ) < zeros (constObj.{u} n v) := fun i =>
    hom_eq_zero_iff (x := constObj.{u} n v) i
  have h₀ := h 0
  have h₁ := h (Fin.last n)
  have h₂ := zeros_le (constObj.{u} n v)
  rw [len_constObj] at h₂
  rw [Fin.val_zero] at h₀
  rw [Fin.val_last] at h₁
  split_ifs with h'
  · have := h₁.1 h'
    omega
  · have := h₀.not.1 h'
    omega

end OverInterval

open OverInterval

/-- The objects over the interval, with the maps that keep the gap. -/
abbrev Gap : Type u := WideSubcategory gapMaps.{u}

/-- The identity of the interval. -/
def gapMiddle : Gap.{u} := ⟨op (Over.mk (𝟙 _))⟩

theorem len_gapMiddle : len gapMiddle.{u}.obj.unop = 1 := rfl

theorem zeros_gapMiddle : zeros gapMiddle.{u}.obj.unop = 1 := by
  have h : ∀ i : Fin 2, i = (0 : Fin 2) ↔ (i : ℕ) < zeros gapMiddle.{u}.obj.unop := fun i =>
    hom_eq_zero_iff (x := gapMiddle.{u}.obj.unop) i
  have h₀ := (h 0).1 rfl
  have h₁ := (h 1).not.1 (by decide)
  rw [Fin.val_zero] at h₀
  rw [Fin.val_one] at h₁
  omega

variable {x y : Gap.{u}}

/-- The values of a map from the identity of the interval are the last zero and the first one. -/
theorem value_of_gapMiddle (g : x ⟶ gapMiddle) :
    value g.hom.unop 0 + 1 = zeros x.obj.unop ∧ value g.hom.unop 1 = zeros x.obj.unop := by
  have h := (gapMaps_iff g.hom).1 g.property
  rw [zeros_gapMiddle, len_gapMiddle] at h
  have h₀ := value_lt_zeros g.hom.unop (n := 0) (Nat.zero_le _)
  have h₁ := value_lt_zeros g.hom.unop (n := 1) le_rfl
  rw [zeros_gapMiddle] at h₀ h₁
  have h₂ := h one_pos le_rfl
  rw [Nat.sub_self] at h₂
  omega

instance (x : Gap.{u}) : Subsingleton (x ⟶ gapMiddle) where
  allEq f g := by
    refine WideSubcategory.hom_ext _ (Quiver.Hom.unop_inj (hom_ext fun n hn => ?_))
    have hf := value_of_gapMiddle f
    have hg := value_of_gapMiddle g
    rw [len_gapMiddle] at hn
    interval_cases n <;> omega

/-- An object with zeros and ones has a map to the identity of the interval. -/
def gapLeg (hx : ¬ IsEnd x.obj) : x ⟶ gapMiddle :=
  have h := not_isEnd_iff.1 hx
  ⟨(shift (x := gapMiddle.obj.unop) (y := x.obj.unop) (zeros x.obj.unop - 1)
    (by rw [len_gapMiddle]; omega) (fun n hn => by rw [zeros_gapMiddle]; omega)).op, gapMaps_shift⟩

/-- An object lies at an end of the interval exactly when it has no map to the identity of the
interval. -/
theorem isEnd_iff_isEmpty (x : Gap.{u}) : IsEnd x.obj ↔ IsEmpty (x ⟶ gapMiddle) := by
  refine ⟨fun h => ⟨fun g => ?_⟩, fun h => by_contra fun hx => h.false (gapLeg hx)⟩
  have h₁ := value_of_gapMiddle g
  have h₂ := value_le g.hom.unop 1
  have h₃ := isEnd_iff.1 h
  omega

/-- The zeros and the ones of an object that has both. -/
def endRow (x : Gap.{u}) (i : Fin 2) : Gap.{u} :=
  ⟨op (constObj (if i = 0 then zeros x.obj.unop - 1 else len x.obj.unop - zeros x.obj.unop) i)⟩

theorem len_endRow (x : Gap.{u}) (i : Fin 2) : len (endRow x i).obj.unop =
    if i = 0 then zeros x.obj.unop - 1 else len x.obj.unop - zeros x.obj.unop := rfl

theorem zeros_endRow (x : Gap.{u}) (i : Fin 2) : zeros (endRow x i).obj.unop =
    if i = 0 then len (endRow x i).obj.unop + 1 else 0 :=
  zeros_constObj _ _

theorem isEnd_endRow (x : Gap.{u}) (i : Fin 2) : IsEnd (endRow x i).obj := by
  rw [isEnd_iff, zeros_endRow]
  split_ifs
  exacts [Or.inr rfl, Or.inl rfl]

/-- An object with a map to the identity of the interval has zeros and ones. -/
theorem not_isEnd_of_hom (g : x ⟶ gapMiddle) : ¬ IsEnd x.obj :=
  fun h => ((isEnd_iff_isEmpty x).1 h).false g

/-- The place where the zeros or the ones begin. -/
def endStart (x : Gap.{u}) (i : Fin 2) : ℕ := if i = 0 then 0 else zeros x.obj.unop

/-- The zeros and the ones fill the object. -/
theorem endStart_spec (g : x ⟶ gapMiddle) (i : Fin 2) :
    endStart x i + len (endRow x i).obj.unop ≤ len x.obj.unop ∧
      ∀ n ≤ len (endRow x i).obj.unop,
        endStart x i + n < zeros x.obj.unop ↔ n < zeros (endRow x i).obj.unop := by
  have h := not_isEnd_iff.1 (not_isEnd_of_hom g)
  rw [zeros_endRow, len_endRow, endStart]
  constructor
  · split_ifs <;> omega
  · intro n hn
    split_ifs at hn ⊢ <;> omega

/-- The inclusions of the zeros and of the ones. -/
def endLeg (g : x ⟶ gapMiddle) (i : Fin 2) : x ⟶ endRow x i :=
  ⟨(shift (endStart x i) (endStart_spec g i).1 (endStart_spec g i).2).op, gapMaps_shift⟩

theorem value_endLeg (g : x ⟶ gapMiddle) (i : Fin 2) {n : ℕ}
    (hn : n ≤ len (endRow x i).obj.unop) :
    value (endLeg g i).hom.unop n = endStart x i + n :=
  value_shift (h₁ := (endStart_spec g i).1) (h₂ := (endStart_spec g i).2) hn

/-- A map from an object at an end of the interval, in the opposite category, factors through
exactly one of the inclusions of the zeros and of the ones. -/
theorem areLegs_endLeg (g : x ⟶ gapMiddle) :
    AreLegs (fun y : Gap.{u} => IsEmpty (y ⟶ gapMiddle)) (endLeg g) where
  mem i := (isEnd_iff_isEmpty _).1 (isEnd_endRow x i)
  existsUnique {y} hy f := by
    have hy' := (isEnd_iff_isEmpty y).2 hy
    obtain ⟨h₀, h₁⟩ := not_isEnd_iff.1 (not_isEnd_of_hom g)
    -- the values of `f` are all zeros or all ones
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, zeros y.obj.unop = if i = 0 then len y.obj.unop + 1 else 0 := by
      rcases isEnd_iff.1 hy' with h | h
      exacts [⟨1, h⟩, ⟨0, h⟩]
    have hs := endStart_spec g i
    have hf : ∀ n ≤ len y.obj.unop, endStart x i ≤ value f.hom.unop n ∧
        value f.hom.unop n ≤ endStart x i + len (endRow x i).obj.unop := fun n hn => by
      have := value_lt_zeros f.hom.unop (n := n) hn
      have := value_le f.hom.unop n
      rw [len_endRow, endStart]
      split_ifs at hi ⊢ <;> omega
    -- the values of the composite of a leg with a map to an end
    have hv : ∀ (j : Fin 2) (k : endRow x j ⟶ y) (n : ℕ), value (endLeg g j ≫ k).hom.unop n =
        endStart x j + value k.hom.unop n := fun j k n =>
      (value_comp k.hom.unop (endLeg g j).hom.unop n).trans (value_endLeg g j (value_le _ _))
    obtain ⟨k, hk⟩ : ∃ k : endRow x i ⟶ y, ∀ n ≤ len y.obj.unop,
        value k.hom.unop n = value f.hom.unop n - endStart x i := by
      have p₁ : ∀ n ≤ len y.obj.unop,
          value f.hom.unop n - endStart x i ≤ len (endRow x i).obj.unop := fun n hn => by
        have := hf n hn
        omega
      have p₂ : ∀ m n, m ≤ n → n ≤ len y.obj.unop →
          value f.hom.unop m - endStart x i ≤ value f.hom.unop n - endStart x i :=
        fun m n h _ => Nat.sub_le_sub_right (value_mono f.hom.unop h) _
      have p₃ : ∀ n ≤ len y.obj.unop, value f.hom.unop n - endStart x i <
          zeros (endRow x i).obj.unop ↔ n < zeros y.obj.unop := fun n hn => by
        have := hf n hn
        rw [zeros_endRow, hi]
        split_ifs <;> omega
      exact ⟨⟨(mkHom _ p₁ p₂ p₃).op, gapMaps_of_isEnd _ hy'⟩, fun n hn => value_mkHom p₁ p₂ p₃ hn⟩
    refine ⟨⟨i, k⟩, WideSubcategory.hom_ext _ (Quiver.Hom.unop_inj (hom_ext fun n hn => ?_)), ?_⟩
    · have := hf n hn
      refine (hv i k n).trans ?_
      rw [hk n hn]
      omega
    · rintro ⟨j, k'⟩ h
      obtain rfl : j = i := by
        have h' := value_lt_zeros k'.hom.unop (Nat.zero_le _)
        have := value_le k'.hom.unop 0
        rw [zeros_endRow, hi] at h'
        have key : ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b := by decide
        refine key _ _ ?_
        split_ifs at h' with h₁ h₂ h₂ <;> simp_all
      refine congrArg (Sigma.mk j) (WideSubcategory.hom_ext _ (Quiver.Hom.unop_inj
        (hom_ext fun n hn => ?_)))
      have h' : endLeg g j ≫ k' = f := h
      have := hv j k' n
      rw [h'] at this
      rw [hk n hn]
      omega

section Fibre

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)}

/-- A simplex with given first coordinate and given other coordinates. -/
theorem nerveMap_cons_split {J : Type u} [Category.{0} J] (y : J ⥤ (DeltaN.{u} 1)ᵒᵖ)
    (z : J ⥤ (DeltaN.{u} m)ᵒᵖ) :
    nerveMap (HigherCat.DeltaN.cons y z) ≫ HigherCat.NDelta.split m =
      lift (nerveMap y) (nerveMap z) := by
  have hobj : ∀ i, (DeltaN.of.{u} fun _ => (y.obj i).unop.shape 0) = (y.obj i).unop := fun i =>
    ULift.ext _ _ (funext fun k => by rw [Subsingleton.elim k 0])
  have h : HigherCat.DeltaN.cons y z ⋙ (HigherCat.DeltaN.head m).op = y :=
    CategoryTheory.Functor.hext (fun i => congrArg op (hobj i)) fun i j f =>
      HigherCat.DeltaN.heq_of_forall (hobj i) (hobj j) fun k => by
        obtain rfl : k = 0 := Subsingleton.elim _ _
        exact HEq.rfl
  ext d x
  · exact congrArg (fun G => (x : ComposableArrows _ _) ⋙ G) h
  · rfl

/-- The object of `Δᵐ⁺¹` with an object over the interval as its first coordinate. -/
def gapRow (J : Fin m → SimplexCategory) : Gap.{u} ⥤ (DeltaN.{u} (m + 1))ᵒᵖ :=
  HigherCat.DeltaN.cons (wideSubcategoryInclusion gapMaps ⋙ (Over.forget _).op)
    ((Functor.const _).obj (op (DeltaN.of J)))

theorem gapRow_eq (J : Fin m → SimplexCategory) :
    lift (nerveMap (wideSubcategoryInclusion gapMaps.{u})) (SSet.const (NDelta.pt J)) ≫
      intervalBase m = nerveMap (gapRow J) := by
  rw [intervalBase, ← Category.assoc]
  refine (IsIso.comp_inv_eq _).2 (Eq.trans ?_ (nerveMap_cons_split _ _).symm)
  ext d x <;> rfl

/-- The place where a leg begins. -/
def legStart (x : Gap.{u}) (i : Option (Fin 2)) : ℕ :=
  i.elim (zeros x.obj.unop - 1) (endStart x)

/-- The ends of the legs. -/
abbrev legEnd (x : Gap.{u}) (i : Option (Fin 2)) : Gap.{u} := i.elim gapMiddle (endRow x)

theorem value_addLeg (g : x ⟶ gapMiddle) (i : Option (Fin 2)) {n : ℕ}
    (hn : n ≤ len (legEnd x i).obj.unop) :
    value (addLeg g (endLeg g) i).hom.unop n = legStart x i + n := by
  cases i with
  | none =>
    have h := value_of_gapMiddle g
    change n ≤ 1 at hn
    change value g.hom.unop n = zeros x.obj.unop - 1 + n
    interval_cases n <;> omega
  | some i => exact value_endLeg g i hn

/-- The cells of an object with zeros and ones are those of its legs. -/
theorem exists_cellEquiv (g : x ⟶ gapMiddle) :
    ∃ σ : (Σ i : Option (Fin 2), Fin (len (legEnd x i).obj.unop)) ≃ Fin (len x.obj.unop),
      ∀ y, (σ y : ℕ) = legStart x y.1 + y.2 := by
  have h := not_isEnd_iff.1 (not_isEnd_of_hom g)
  have l₀ : len (legEnd x (some 0)).obj.unop = zeros x.obj.unop - 1 := len_endRow x 0
  have l₁ : len (legEnd x (some 1)).obj.unop = len x.obj.unop - zeros x.obj.unop := len_endRow x 1
  have s₀ : legStart x (some 0) = 0 := rfl
  have s₁ : legStart x (some 1) = zeros x.obj.unop := rfl
  have hlt : ∀ (i : Option (Fin 2)) (j : ℕ), j < len (legEnd x i).obj.unop →
      legStart x i + j < len x.obj.unop := by
    rintro (_ | i) j hj
    · change j < 1 at hj
      change zeros x.obj.unop - 1 + j < _
      omega
    · fin_cases i
      · change j < len (legEnd x (some 0)).obj.unop at hj
        change legStart x (some 0) + j < _
        omega
      · change j < len (legEnd x (some 1)).obj.unop at hj
        change legStart x (some 1) + j < _
        omega
  refine ⟨Equiv.ofBijective (fun y => ⟨legStart x y.1 + y.2, hlt y.1 y.2 y.2.2⟩)
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun k => ?_, ?_⟩), fun y => rfl⟩
  · have := k.2
    rcases lt_trichotomy (k : ℕ) (zeros x.obj.unop - 1) with hk | hk | hk
    · exact ⟨⟨some 0, k, hk.trans_eq l₀.symm⟩, Fin.ext (by simp only [s₀, Nat.zero_add])⟩
    · exact ⟨⟨none, (0 : Fin 1)⟩, Fin.ext hk.symm⟩
    · exact ⟨⟨some 1, k - zeros x.obj.unop, by omega⟩, Fin.ext (by simp only [s₁]; omega)⟩
  · rw [Fintype.card_sigma, Fintype.sum_option, Fin.sum_univ_two]
    simp only [Fintype.card_fin]
    change 1 + (len (legEnd x (some 0)).obj.unop + len (legEnd x (some 1)).obj.unop) = _
    omega

/-- The legs of an object with zeros and ones split the fibre over it. -/
theorem splitsFibre_gapRow (hp : IsDeltaMonoidal (m + 1) p) (J : Fin m → SimplexCategory)
    (g : x ⟶ gapMiddle) :
    SplitsFibre (O := (DeltaN.{u} (m + 1))ᵒᵖ) p
      fun i => (gapRow J).map (addLeg g (endLeg g) i) := by
  obtain ⟨σ, hσ⟩ := exists_cellEquiv g
  refine SplitsFibre.of_comp hp.isCoCartesianFibration
    (fun i => splitsFibre_headCell hp ((legEnd x i).obj.unop.left.shape 0) J)
    (splitsFibre_headCell hp (x.obj.unop.left.shape 0) J) σ (fun _ => Iso.refl _) fun ⟨i, j⟩ => ?_
  refine Quiver.Hom.unop_inj (funext (Fin.cases ?_ fun k => ?_))
  · refine (Category.id_comp (SimplexCategory.mkOfSucc (σ ⟨i, j⟩))).trans ?_
    have hv : ∀ y : Fin (len (legEnd x i).obj.unop + 1),
        (((addLeg g (endLeg g) i).hom.unop.left 0).toOrderHom y : ℕ) = legStart x i + y := fun y =>
      (congrArg (fun y => (((addLeg g (endLeg g) i).hom.unop.left 0).toOrderHom y : ℕ))
        (Fin.ext (min_eq_left (Nat.le_of_lt_succ y.2)).symm)).trans
          (value_addLeg g i (Nat.le_of_lt_succ y.2))
    change SimplexCategory.mkOfSucc (σ ⟨i, j⟩) =
      SimplexCategory.mkOfSucc j ≫ (addLeg g (endLeg g) i).hom.unop.left 0
    ext n
    fin_cases n
    · exact (hσ ⟨i, j⟩).trans (hv j.castSucc).symm
    · exact (congrArg (· + 1) (hσ ⟨i, j⟩)).trans (hv j.succ).symm
  · exact (Category.id_comp (𝟙 (J k))).trans (Category.id_comp (𝟙 (J k))).symm

/-- Morphisms that split a fibre do so wherever the base is named otherwise. -/
theorem splitFibre_of_splitsFibre {Q O : Type u} [Category.{0} Q] [Category.{0} O] {M : SSet.{u}}
    {q : M ⟶ nerve O} (G : Q ⥤ O) {I : Type} {b : Q} {c : I → Q} {a : ∀ i, b ⟶ c i}
    (h : SplitsFibre q fun i => G.map (a i)) : SplitFibre q (nerveMap G) a := by
  have key : ∀ {s : (nerve O) _⦋0⦌} {t : I → (nerve O) _⦋0⦌} (e : ∀ i, Edge s (t i))
      (_ : s = nerveEquiv.symm (G.obj b)) (_ : ∀ i, t i = nerveEquiv.symm (G.obj (c i)))
      (_ : ∀ i, (e i).edge = (nerve.edgeMk (G.map (a i))).edge),
      ∃ F : ∀ i, (fibre q s : SSet.{u}) ⟶ fibre q (t i),
        (∀ i, IsAssociatedFunctor q (e i) (F i)) ∧ IsEquivalence (Pi.lift F) := by
    rintro s t e rfl ht he
    obtain rfl : t = fun i => nerveEquiv.symm (G.obj (c i)) := funext ht
    obtain rfl : e = fun i => nerve.edgeMk (G.map (a i)) := funext fun i => Edge.ext (he i)
    exact h
  exact key _ (nerveMap_app_mk₀ G b) (fun i => nerveMap_app_mk₀ G (c i))
    fun i => nerveMap_app_mk₁ G (a i)

/-- **The legs split the fibre**: an object with zeros and ones has as many cells as its zeros, its
gap and its ones. -/
theorem splitFibre_addLeg (hp : IsDeltaMonoidal (m + 1) p) (t : (NDelta.{u} m) _⦋0⦌)
    (g : x ⟶ gapMiddle) :
    SplitFibre p (lift (nerveMap (wideSubcategoryInclusion gapMaps.{u})) (SSet.const t) ≫
      intervalBase m) (addLeg g (endLeg g)) := by
  obtain ⟨J, rfl⟩ : ∃ J, t = NDelta.pt J :=
    ⟨(nerveEquiv t).unop.shape, (nerveEquiv.symm_apply_apply t).symm⟩
  rw [gapRow_eq]
  exact splitFibre_of_splitsFibre (gapRow J) (splitsFibre_gapRow hp J g)

section CoCartesian

variable {F : nerve Gap.{u} ⟶ C}
  (hl : ∀ {x : Gap.{u}} (g : x ⟶ gapMiddle) (i : Option (Fin 2)),
    IsCoCartesianEdge p (F.app _ (nerve.edgeMk (addLeg g (endLeg g) i)).edge))
  (he : ∀ {x y : Gap.{u}} (f : x ⟶ y), IsEnd x.obj → DeltaN.IsInert f.hom.unop.left →
    IsCoCartesianEdge p (F.app _ (nerve.edgeMk f).edge))

include hl he

/-- A map to an object at an end of the interval is sent to a coCartesian edge. -/
theorem isCoCartesianEdge_of_isEnd [InnerFibration p] (f : x ⟶ y) (hy : IsEnd y.obj)
    (hf : DeltaN.IsInert f.hom.unop.left) :
    IsCoCartesianEdge p (F.app _ (nerve.edgeMk f).edge) := by
  by_cases hx : IsEnd x.obj
  · exact he f hx hf
  let g := gapLeg hx
  obtain ⟨⟨i, k⟩, h, -⟩ := (areLegs_endLeg g).existsUnique ((isEnd_iff_isEmpty y).1 hy) f
  obtain rfl : endLeg g i ≫ k = f := h
  have hk : DeltaN.IsInert k.hom.unop.left := (isInert_iff _).2 fun n hn => by
    have h := (isInert_iff _).1 hf n hn
    have hv : ∀ n, value (endLeg g i ≫ k).hom.unop n = endStart x i + value k.hom.unop n :=
      fun n => (value_comp k.hom.unop (endLeg g i).hom.unop n).trans
        (value_endLeg g i (value_le _ _))
    rw [hv, hv] at h
    omega
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff (endLeg g i) k _).2 rfl
  exact (congrArg (IsCoCartesianEdge p) (c.map F).d₁).mp
    (IsCoCartesianEdge.long_of_triangle inferInstance (c.map F).simplex
      ((congrArg (IsCoCartesianEdge p) (c.map F).d₂).mpr (hl g (some i)))
      ((congrArg (IsCoCartesianEdge p) (c.map F).d₀).mpr (he k (isEnd_endRow x i) hk)))

/-- **Families on the maps that keep the gap**: if the legs and the inert maps between the objects
at the ends of the interval are sent to coCartesian edges, so are all inert maps. -/
theorem isCoCartesianEdge_of_legs (hp : IsDeltaMonoidal (m + 1) p) {t : (NDelta.{u} m) _⦋0⦌}
    (hF : F ≫ p = lift (nerveMap (wideSubcategoryInclusion gapMaps.{u})) (SSet.const t) ≫
      intervalBase m) (f : x ⟶ y) (hf : DeltaN.IsInert f.hom.unop.left) :
    IsCoCartesianEdge p (F.app _ (nerve.edgeMk f).edge) := by
  have := hp.isCoCartesianFibration.1
  have : SSet.Quasicategory C := SSet.quasicategory_of_innerFibration p
  by_cases hy : IsEnd y.obj
  · exact isCoCartesianEdge_of_isEnd hl he f hy hf
  let g := gapLeg hy
  obtain ⟨G, hG, hE⟩ := hF ▸ splitFibre_addLeg hp t g
  refine IsCoCartesianEdge.of_pi_lift hp.isCoCartesianFibration ((nerve.edgeMk f).map F) hG hE
    fun i => ?_
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff f (addLeg g (endLeg g) i) _).2 rfl
  refine ⟨_, (nerve.edgeMk (addLeg g (endLeg g) i)).map F, _, hl g i, rfl, ⟨c.map F⟩, ?_⟩
  cases i with
  | none => exact hl (f ≫ g) none
  | some i =>
    refine isCoCartesianEdge_of_isEnd hl he _ (isEnd_endRow y i) ((isInert_iff _).2 fun n hn => ?_)
    change n ≤ len (endRow y i).obj.unop at hn
    have hv : ∀ n ≤ len (endRow y i).obj.unop, value (f ≫ endLeg g i).hom.unop n =
        value f.hom.unop (endStart y i + n) := fun n hn =>
      (value_comp (endLeg g i).hom.unop f.hom.unop n).trans
        (congrArg (value f.hom.unop) (value_endLeg g i hn))
    have hs := endStart_spec g i
    have h := (isInert_iff _).1 hf
    refine (hv n hn).trans (Eq.trans ?_ (congrArg (· + n) (hv 0 (Nat.zero_le _)).symm))
    rw [h (endStart y i + n) (by omega), h (endStart y i + 0) (by omega)]
    omega

end CoCartesian

end Fibre

end Checks.MoritaMapping

end
