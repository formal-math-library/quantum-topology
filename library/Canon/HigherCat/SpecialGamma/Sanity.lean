import Canon.HigherCat.SpecialGamma
import Canon.HigherCat.SpecialGamma.Witnesses.AddedBasePoint
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.DiscreteBinaryProduct
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.PiSnoc
import Canon.Lemmas.HigherCat.GammaPartition
import Canon.Lemmas.HigherCat.MonoidNerve
import Canon.Lemmas.HigherCat.IntervalVertices
import Canon.Lemmas.HigherCat.TerminalLevels
import Canon.Lemmas.HigherCat.Contractible

/-!
# Tests for Segal's special Γ-condition

* The two collapse maps split the Segal morphisms of `⟨k + l⟩` into those of `⟨k⟩` and those of
  `⟨l⟩`; on the tuples of a commutative monoid they keep the first `k` and the last `l` entries.
* For a `Γ`-set, seen as a discrete `Γ`-space, the condition says that the values at `⟨k + l⟩`
  are the products of the values at `⟨k⟩` and `⟨l⟩` and that the value at `⟨0⟩` is a point.
  Segal's `Γ`-set of a commutative monoid is special; the `Γ`-set of the finite pointed sets
  themselves and a constant `Γ`-set on two points are not.
* For a `Γ`-space with Kan values the condition says that all Segal maps to the powers of the
  value at `⟨1⟩` are weak homotopy equivalences: it is a symmetric monoidal Segal space with no
  simplicial direction.
* The condition is invariant under levelwise weak homotopy equivalences of `Γ`-spaces with Kan
  values, and the constant `Γ`-space on the interval is special although none of its comparison
  maps is an isomorphism.
* On the pointed sets `{∗, 1, …, m}` written with an added base point, the condition is
  `CategoryTheory.GammaObject.IsSpecial`: the two categories of finite pointed sets are
  isomorphic and the two conditions correspond.
-/

namespace HigherCat

namespace SpecialGammaSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

/-! ### The collapse maps -/

/-- The collapse onto the first `k` elements followed by a Segal morphism of `⟨k⟩` is the Segal
morphism of `⟨k + l⟩` for the same element. -/
theorem collapseLeft_comp_segalMorphism (k l : ℕ) (γ : Fin k) :
    SegalGamma.collapseLeft k l ≫ SegalGamma.segalMorphism k γ =
      SegalGamma.segalMorphism (k + l) (Fin.castAdd l γ) := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  change (if (if h : j.val ≤ k then (⟨j.val, Nat.lt_succ_of_le h⟩ : Fin (k + 1)) else 0).val =
      γ.succ.val then (1 : Fin 2) else 0) =
    if j.val = (Fin.castAdd l γ).succ.val then (1 : Fin 2) else 0
  have hγ := γ.isLt
  by_cases h : j.val ≤ k
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h, if_neg, if_neg]
    · simp only [Fin.val_succ, Fin.val_castAdd]
      omega
    · simp

/-- The collapse onto the last `l` elements followed by a Segal morphism of `⟨l⟩` is the Segal
morphism of `⟨k + l⟩` for the element shifted by `k`. -/
theorem collapseRight_comp_segalMorphism (k l : ℕ) (γ : Fin l) :
    SegalGamma.collapseRight k l ≫ SegalGamma.segalMorphism l γ =
      SegalGamma.segalMorphism (k + l) (Fin.natAdd k γ) := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  change (if (if k < j.val then (⟨j.val - k, by omega⟩ : Fin (l + 1)) else 0).val =
      γ.succ.val then (1 : Fin 2) else 0) =
    if j.val = (Fin.natAdd k γ).succ.val then (1 : Fin 2) else 0
  have hγ := γ.isLt
  have hj := j.isLt
  by_cases h : k < j.val
  · rw [if_pos h]
    by_cases h2 : j.val = (Fin.natAdd k γ).succ.val
    · rw [if_pos h2, if_pos]
      simp only [Fin.val_succ, Fin.val_natAdd] at h2 ⊢
      omega
    · rw [if_neg h2, if_neg]
      simp only [Fin.val_succ, Fin.val_natAdd] at h2 ⊢
      omega
  · rw [if_neg h, if_neg, if_neg]
    · simp only [Fin.val_succ, Fin.val_natAdd]
      omega
    · simp

/-- The collapse of `⟨m + 1⟩` onto its last element is the last Segal morphism. -/
theorem collapseRight_one (m : ℕ) :
    SegalGamma.collapseRight m 1 = SegalGamma.segalMorphism (m + 1) (Fin.last m) := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  change (if m < j.val then (⟨j.val - m, by omega⟩ : Fin (1 + 1)) else 0) =
    if j.val = (Fin.last m).succ.val then (1 : Fin 2) else 0
  have hj := j.isLt
  by_cases h : m < j.val
  · have h1 : j.val = m + 1 := by omega
    rw [if_pos h, if_pos (by simpa using h1)]
    exact Fin.ext (by simp [h1])
  · have h1 : ¬ j.val = m + 1 := by omega
    rw [if_neg h, if_neg (by simpa using h1)]

/-- Pushing a tuple of elements of a commutative monoid forward along the collapse onto the
first `k` elements keeps its first `k` entries. -/
theorem gammaPush_collapseLeft {M : Type u} [AddCommMonoid M] (k l : ℕ) (a : Fin (k + l) → M) :
    gammaPush (SegalGamma.collapseLeft k l).hom.toFun a = fun γ => a (Fin.castAdd l γ) := by
  funext γ
  unfold gammaPush
  rw [Finset.sum_eq_single (Fin.castAdd l γ)]
  · rw [if_pos]
    change (if h : (Fin.castAdd l γ).succ.val ≤ k then
      (⟨(Fin.castAdd l γ).succ.val, Nat.lt_succ_of_le h⟩ : Fin (k + 1)) else 0) = γ.succ
    have hγ := γ.isLt
    rw [dif_pos (by simp only [Fin.val_succ, Fin.val_castAdd]; omega)]
    rfl
  · intro b _ hb
    rw [if_neg]
    change ¬ (if h : b.succ.val ≤ k then
      (⟨b.succ.val, Nat.lt_succ_of_le h⟩ : Fin (k + 1)) else 0) = γ.succ
    by_cases h : b.succ.val ≤ k
    · rw [dif_pos h]
      intro h2
      apply hb
      have h3 := congrArg Fin.val h2
      simp only [Fin.val_succ] at h3
      exact Fin.ext (by simp only [Fin.val_castAdd]; omega)
    · rw [dif_neg h]
      exact (Fin.succ_ne_zero γ).symm
  · intro h0
    exact absurd (Finset.mem_univ _) h0

/-- Pushing a tuple of elements of a commutative monoid forward along the collapse onto the
last `l` elements keeps its last `l` entries. -/
theorem gammaPush_collapseRight {M : Type u} [AddCommMonoid M] (k l : ℕ)
    (a : Fin (k + l) → M) :
    gammaPush (SegalGamma.collapseRight k l).hom.toFun a = fun γ => a (Fin.natAdd k γ) := by
  funext γ
  unfold gammaPush
  have hγ := γ.isLt
  rw [Finset.sum_eq_single (Fin.natAdd k γ)]
  · rw [if_pos]
    change (if k < (Fin.natAdd k γ).succ.val then
      (⟨(Fin.natAdd k γ).succ.val - k, by omega⟩ : Fin (l + 1)) else 0) = γ.succ
    rw [if_pos (by simp only [Fin.val_succ, Fin.val_natAdd]; omega)]
    exact Fin.ext (by simp only [Fin.val_succ, Fin.val_natAdd]; omega)
  · intro b _ hb
    rw [if_neg]
    change ¬ (if k < b.succ.val then
      (⟨b.succ.val - k, by omega⟩ : Fin (l + 1)) else 0) = γ.succ
    have hb' := b.isLt
    by_cases h : k < b.succ.val
    · rw [if_pos h]
      intro h2
      apply hb
      have h3 := congrArg Fin.val h2
      simp only [Fin.val_succ] at h3 h
      exact Fin.ext (by simp only [Fin.val_natAdd]; omega)
    · rw [if_neg h]
      exact (Fin.succ_ne_zero γ).symm
  · intro h0
    exact absurd (Finset.mem_univ _) h0

/-! ### Discrete `Γ`-spaces -/

/-- A `Γ`-set, seen as a `Γ`-space with discrete values, is special exactly when every value at
`⟨k + l⟩` is, by the two collapse maps, the product of the values at `⟨k⟩` and `⟨l⟩`, and the
value at `⟨0⟩` has exactly one element. -/
theorem isSpecialGamma_comp_discrete_iff (F : SegalGamma ⥤ Type u) :
    IsSpecialGamma (F ⋙ discrete) ↔
      (∀ k l : ℕ, Function.Bijective fun x : F.obj (k + l : ℕ) =>
        (F.map (SegalGamma.collapseLeft k l) x, F.map (SegalGamma.collapseRight k l) x)) ∧
      Nonempty (Unique (F.obj (0 : ℕ))) :=
  and_congr (forall_congr' fun k => forall_congr' fun l =>
    isWeakEquivalence_lift_discrete_map_iff (F.map (SegalGamma.collapseLeft k l))
      (F.map (SegalGamma.collapseRight k l))) (isWeakEquivalence_toUnit_discrete_iff _)

/-- The constant `Γ`-space on a discrete space is special exactly when the space is a point. On
the empty space all the maps to the products are isomorphisms, and only the condition at `⟨0⟩`
fails; on two points both fail. -/
theorem isSpecialGamma_const_discrete_iff (S : Type u) :
    IsSpecialGamma ((Functor.const SegalGamma).obj (discrete.obj S)) ↔ Nonempty (Unique S) := by
  refine (isSpecialGamma_comp_discrete_iff ((Functor.const SegalGamma).obj S)).trans
    ⟨fun h => h.2, ?_⟩
  rintro ⟨h⟩
  have hs : Subsingleton S := inferInstance
  exact ⟨fun k l => ⟨fun a b _ => hs.elim a b, fun p => ⟨(default : S),
    Prod.ext (hs.elim _ _) (hs.elim _ _)⟩⟩, ⟨h⟩⟩

/-- Segal's `Γ`-set of a commutative monoid `M`, with the `m`-tuples of elements of `M` at
`⟨m⟩`, is special: a `(k + l)`-tuple is a `k`-tuple and an `l`-tuple. -/
theorem isSpecialGamma_gammaSet (M : Type u) [AddCommMonoid M] :
    IsSpecialGamma (gammaSet.obj (AddCommMonCat.of M) ⋙ discrete) := by
  refine (isSpecialGamma_comp_discrete_iff _).2 ⟨fun k l => ?_, ⟨⟨⟨fun i => i.elim0⟩,
    fun a => funext fun i => i.elim0⟩⟩⟩
  have e : (fun x : (gammaSet.obj (AddCommMonCat.of M)).obj (k + l : ℕ) =>
      ((gammaSet.obj (AddCommMonCat.of M)).map (SegalGamma.collapseLeft k l) x,
        (gammaSet.obj (AddCommMonCat.of M)).map (SegalGamma.collapseRight k l) x)) =
      fun a : Fin (k + l) → M => ((fun γ => a (Fin.castAdd l γ) : Fin k → M),
        (fun γ => a (Fin.natAdd k γ) : Fin l → M)) := by
    funext a
    exact Prod.ext (gammaPush_collapseLeft k l a) (gammaPush_collapseRight k l a)
  rw [e]
  refine ⟨fun a b h => ?_, fun p => ⟨Fin.addCases p.1 p.2, ?_⟩⟩
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrFun (congrArg Prod.fst h) j
    · exact congrFun (congrArg Prod.snd h) j
  · refine Prod.ext (funext fun γ => ?_) (funext fun γ => ?_)
    · exact Fin.addCases_left (motive := fun _ => M) γ
    · exact Fin.addCases_right (motive := fun _ => M) γ

/-- The `Γ`-set of the finite pointed sets themselves, with `⟨m⟩` at `⟨m⟩`, has one point at
`⟨0⟩` and is not special: `⟨2⟩` has three elements and the product of `⟨1⟩` with itself has
four. -/
theorem not_isSpecialGamma_inducedFunctor_comp_forget :
    IsWeakEquivalence (toUnit ((inducedFunctor (fun m : ℕ => (⟨Fin (m + 1), 0⟩ : Pointed)) ⋙
        forget Pointed ⋙ discrete).obj (0 : ℕ))) ∧
      ¬ IsSpecialGamma (inducedFunctor (fun m : ℕ => (⟨Fin (m + 1), 0⟩ : Pointed)) ⋙
        forget Pointed ⋙ discrete) := by
  refine ⟨(isWeakEquivalence_toUnit_discrete_iff _).2 ⟨(inferInstance : Unique (Fin 1))⟩, ?_⟩
  intro h
  have h1 := ((isSpecialGamma_comp_discrete_iff
    (inducedFunctor (fun m : ℕ => (⟨Fin (m + 1), 0⟩ : Pointed)) ⋙ forget Pointed)).1 h).1 1 1
  have h2 := Fintype.card_of_bijective (α := Fin 3) (β := Fin 2 × Fin 2) h1
  simp at h2

/-! ### The Segal maps -/

/-- The two blocks of `Fin (k + l)`: its first `k` and its last `l` elements. -/
def blockEquiv (k l : ℕ) : (Σ b : Bool, Fin (cond b l k)) ≃ Fin (k + l) where
  toFun x := match x with
    | ⟨false, γ⟩ => Fin.castAdd l γ
    | ⟨true, γ⟩ => Fin.natAdd k γ
  invFun i := Fin.addCases (fun j => ⟨false, j⟩) (fun j => ⟨true, j⟩) i
  left_inv x := by
    obtain ⟨b, γ⟩ := x
    cases b
    · exact Fin.addCases_left _
    · exact Fin.addCases_right _
  right_inv i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]
    · simp only [Fin.addCases_right]

/-- A `Γ`-space with Kan values is special exactly when, for every `m`, the Segal map from its
value at `⟨m⟩` to the `m`-fold power of its value at `⟨1⟩` is a weak homotopy equivalence. -/
theorem isSpecialGamma_iff_forall_isWeakEquivalence_pi_lift (X : SegalGamma ⥤ SSet.{u})
    (hX : ∀ m : SegalGamma, SSet.KanComplex (X.obj m)) :
    IsSpecialGamma X ↔ ∀ m : ℕ, IsWeakEquivalence
      (Pi.lift fun β : Fin m => X.map (SegalGamma.segalMorphism m β)) := by
  have hi : IsIso (toUnit (∏ᶜ fun _ : Fin 0 => X.obj (1 : ℕ))) :=
    ⟨Pi.lift fun i => i.elim0, Limits.Pi.hom_ext _ _ fun i => i.elim0, toUnit_unique _ _⟩
  have h0 : toUnit (X.obj (0 : ℕ)) =
      (Pi.lift fun β : Fin 0 => X.map (SegalGamma.segalMorphism 0 β)) ≫
        toUnit (∏ᶜ fun _ : Fin 0 => X.obj (1 : ℕ)) := toUnit_unique _ _
  constructor
  · intro h m
    induction m with
    | zero =>
      refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso
        (toUnit (∏ᶜ fun _ : Fin 0 => X.obj (1 : ℕ)))) ?_
      rw [← h0]
      exact h.2
    | succ m ih =>
      have := isIso_lift_pi_lift_castSucc_π_last (X.obj (1 : ℕ)) m
      have := hX (1 : ℕ)
      have := hX m
      have := kanComplex_pi fun _ : Fin m => X.obj (1 : ℕ)
      refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso
        (lift (Pi.lift fun i : Fin m => Pi.π (fun _ : Fin (m + 1) => X.obj (1 : ℕ)) i.castSucc)
          (Pi.π (fun _ : Fin (m + 1) => X.obj (1 : ℕ)) (Fin.last m)))) ?_
      have e : (Pi.lift fun β : Fin (m + 1) => X.map (SegalGamma.segalMorphism (m + 1) β)) ≫
          lift (Pi.lift fun i : Fin m => Pi.π (fun _ : Fin (m + 1) => X.obj (1 : ℕ)) i.castSucc)
            (Pi.π (fun _ : Fin (m + 1) => X.obj (1 : ℕ)) (Fin.last m)) =
          lift (X.map (SegalGamma.collapseLeft m 1)) (X.map (SegalGamma.collapseRight m 1)) ≫
            ((Pi.lift fun β : Fin m => X.map (SegalGamma.segalMorphism m β)) ▷
              X.obj (1 : ℕ)) := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · refine Limits.Pi.hom_ext _ _ fun i => ?_
          simp only [Category.assoc, lift_fst, Pi.lift_π, whiskerRight_fst, lift_fst_assoc]
          rw [← X.map_comp, collapseLeft_comp_segalMorphism]
          rfl
        · simp only [Category.assoc, lift_snd, Pi.lift_π, whiskerRight_snd]
          rw [collapseRight_one]
      rw [e]
      exact (h.1 m 1).comp (isWeakEquivalence_whiskerRight_of_kanComplex ih _)
  · intro h
    refine ⟨fun k l => ?_, ?_⟩
    · have hA : IsSymmetricMonoidal (X ⋙ Functor.const (Fin 0 → SimplexCategory)ᵒᵖ) :=
        ⟨fun m => by
          have := hX m
          exact isNFoldSegal_const 0 (X.obj m), fun m _ => h m⟩
      let φ : ∀ b : Bool, @Quiver.Hom SegalGamma _ (k + l : ℕ) (cond b l k : ℕ) := fun b =>
        match b with
        | false => SegalGamma.collapseLeft k l
        | true => SegalGamma.collapseRight k l
      have hφ : ∀ (b : Bool) (γ : Fin (cond b l k)),
          φ b ≫ SegalGamma.segalMorphism (cond b l k) γ =
            SegalGamma.segalMorphism (k + l) (blockEquiv k l ⟨b, γ⟩) := by
        intro b γ
        cases b
        · exact collapseLeft_comp_segalMorphism k l γ
        · exact collapseRight_comp_segalMorphism k l γ
      have hw := hA.isWeakEquivalence_pi_lift_map_app (fun m _ => hX m)
        (fun b : Bool => cond b l k) φ (blockEquiv k l) hφ (op (zeroIndex 0))
      exact (isWeakEquivalence_lift_iff_pi_lift_bool (fun b => X.obj (cond b l k : ℕ))
        (fun b => X.map (φ b))).2 hw
    · rw [h0]
      exact (h 0).comp (isWeakEquivalence_of_isIso _)

/-- A `Γ`-space with Kan values is special exactly when, seen as a `Γ`-object of multisimplicial
spaces with no simplicial direction, it is a symmetric monoidal Segal space. -/
theorem isSpecialGamma_iff_isSymmetricMonoidal_comp_const (X : SegalGamma ⥤ SSet.{u})
    (hX : ∀ m : SegalGamma, SSet.KanComplex (X.obj m)) :
    IsSpecialGamma X ↔
      IsSymmetricMonoidal (X ⋙ Functor.const (Fin 0 → SimplexCategory)ᵒᵖ) := by
  refine (isSpecialGamma_iff_forall_isWeakEquivalence_pi_lift X hX).trans
    ⟨fun h => ⟨fun m => ?_, fun m _ => h m⟩, fun h m => h.2 m (op (zeroIndex 0))⟩
  have := hX m
  exact isNFoldSegal_const 0 (X.obj m)

/-! ### Invariance and a space that is not discrete -/

/-- Segal's special `Γ`-condition is invariant under levelwise weak homotopy equivalences of
`Γ`-spaces with Kan values. -/
theorem isSpecialGamma_iff_of_isWeakEquivalence {X Y : SegalGamma ⥤ SSet.{u}} (j : X ⟶ Y)
    (hj : ∀ m : SegalGamma, IsWeakEquivalence (j.app m))
    (hX : ∀ m : SegalGamma, SSet.KanComplex (X.obj m))
    (hY : ∀ m : SegalGamma, SSet.KanComplex (Y.obj m)) :
    IsSpecialGamma X ↔ IsSpecialGamma Y := by
  refine and_congr (forall_congr' fun k => forall_congr' fun l => ?_)
    (isWeakEquivalence_toUnit_iff (hj (0 : ℕ)))
  have := hX (k : ℕ)
  have := hX (l : ℕ)
  have := hY (k : ℕ)
  have := hY (l : ℕ)
  have e : lift (X.map (SegalGamma.collapseLeft k l)) (X.map (SegalGamma.collapseRight k l)) ≫
      (j.app (k : ℕ) ⊗ₘ j.app (l : ℕ)) =
      j.app (k + l : ℕ) ≫
        lift (Y.map (SegalGamma.collapseLeft k l)) (Y.map (SegalGamma.collapseRight k l)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have ht := isWeakEquivalence_tensorHom_of_kanComplex (hj (k : ℕ)) (hj (l : ℕ))
  constructor
  · intro h
    have h2 := h.comp ht
    rw [e] at h2
    exact (hj (k + l : ℕ)).of_comp_left h2
  · intro h
    have h2 := (hj (k + l : ℕ)).comp h
    rw [← e] at h2
    exact IsWeakEquivalence.of_comp_right ht h2

/-- The constant `Γ`-space on the interval is special: the interval is weakly contractible and
its diagonal is a weak homotopy equivalence. -/
theorem isSpecialGamma_const_stdSimplex_one :
    IsSpecialGamma ((Functor.const SegalGamma).obj (Δ[1] : SSet.{u})) := by
  refine ⟨fun k l => ?_, ?_⟩
  · exact (isWeakEquivalence_lift_iff_pi_lift_bool (fun _ => (Δ[1] : SSet.{u}))
      (fun _ => 𝟙 _)).2 (isWeakEquivalence_pi_lift_id_of_homotopy
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
        (homotopyOfEnds intervalMax lift_id_const_zero_intervalMax
          (lift_id_const_one_intervalMax.trans (SSet.comp_const _ _).symm)))
  · have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
      Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
    exact (isWeakEquivalence_toUnit_iff isWeakEquivalence_stdSimplex_one_from).2
      (isWeakEquivalence_of_isIso _)

/-- The map from the interval to the point is not an isomorphism: the interval has two
vertices. -/
theorem not_isIso_toUnit_stdSimplex_one : ¬ IsIso (toUnit (Δ[1] : SSet.{u})) := by
  intro h
  have ht : IsTerminal (Δ[1] : SSet.{u}) :=
    IsTerminal.ofIso isTerminalTensorUnit (asIso (toUnit (Δ[1] : SSet.{u}))).symm
  have hs := subsingleton_vertices_of_isTerminal ht
  have h01 := hs.elim (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))
    (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective h01) (by decide)

/-! ### Pointed sets with an added base point -/

/-- For a functor `Y` on the pointed sets `{∗, 1, …, m}` written with an added base point,
Segal's special `Γ`-condition `CategoryTheory.GammaObject.IsSpecial` is the condition
`IsSpecialGamma` for `Y` seen on the pointed sets `{0, …, m}`. -/
theorem isSpecialGamma_toFinPointed_comp_iff (Y : GammaObject SSet.{u}) :
    IsSpecialGamma (toFinPointed ⋙ Y) ↔ GammaObject.IsSpecial Y := by
  refine and_congr (forall_congr' fun k => forall_congr' fun l => ?_)
    (weakEquivalences_from_iff _).symm
  rw [weakEquivalences_prod_lift_iff, ← toFinPointed_map_collapseLeft,
    ← toFinPointed_map_collapseRight]
  rfl

/-- A `Γ`-space on the pointed sets `{0, …, m}` is special exactly when, seen on the pointed
sets with an added base point, it satisfies `CategoryTheory.GammaObject.IsSpecial`. -/
theorem isSpecialGamma_iff_isSpecial_ofFinPointed_comp (X : SegalGamma ⥤ SSet.{u}) :
    IsSpecialGamma X ↔ GammaObject.IsSpecial (ofFinPointed ⋙ X) := by
  rw [← isSpecialGamma_toFinPointed_comp_iff, ← Functor.assoc, toFinPointed_comp_ofFinPointed,
    Functor.id_comp]

end SpecialGammaSanity

end HigherCat
