/-
Tests for the multiplicative zigzag of a Γ-object.
-/
import Canon.HigherCat.MultiplicativeZigzag
import Canon.HigherCat.SpecialGamma.Sanity
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal

/-!
# Tests for the multiplicative zigzag of a Γ-object

* The components of the left leg are the maps `X(δ_i)`; the right leg is `X` applied to the one
  map `⟨ℓ⟩ → ⟨1⟩` that sends only the base point to the base point. In arity one both legs are
  identities.
* For Segal's `Γ`-space of a commutative monoid the left leg extracts the entries of an
  `ℓ`-tuple and is a weak homotopy equivalence, and the right leg adds the entries: the zigzag
  presents the `ℓ`-fold sum, in arity zero the zero element.
* In a constant `Γ`-space the right leg is the identity and the left leg is the diagonal. On a
  discrete space with two points the diagonal is no weak homotopy equivalence, and the zigzag
  presents no multiplication; on the interval it is a weak homotopy equivalence and no
  isomorphism.
* The legs are natural in the `Γ`-object, and unchanged by a permutation of the elements of
  `⟨ℓ⟩` up to the same permutation of the factors of the product.
* A `Γ`-space with Kan values is special exactly when the left legs of all its multiplicative
  zigzags are weak homotopy equivalences; this holds in every level of a symmetric monoidal
  n-fold Segal space.
* The zigzag of a functor on the pointed sets written with an added base point,
  `CategoryTheory.GammaObject.multiplicativeZigzag`, is the same diagram.
-/

namespace HigherCat

namespace MultiplicativeZigzagSanity

universe u

open CategoryTheory Simplicial Limits Opposite

variable (X : SegalGamma ⥤ SSet.{u}) (ℓ : ℕ)

/-! ### The two legs -/

/-- The component number `i` of the left leg is the map `X(δ_i)`. -/
theorem map_fst_π (i : Fin ℓ) :
    (multiplicativeZigzag X ℓ).map WalkingSpan.Hom.fst ≫
        Pi.π (fun _ : Fin ℓ => X.obj (1 : ℕ)) i =
      X.map (SegalGamma.segalMorphism ℓ i) :=
  Pi.lift_π _ i

/-- The fold map sends the base point to the base point and every other element to `1`. -/
theorem foldMorphism_apply (j : Fin (ℓ + 1)) :
    (SegalGamma.foldMorphism ℓ).hom.toFun j = if j = 0 then 0 else 1 :=
  rfl

/-- The fold map is the one map `⟨ℓ⟩ → ⟨1⟩` of pointed sets that sends only the base point to
the base point. -/
theorem eq_foldMorphism_iff (f : @Quiver.Hom SegalGamma _ ℓ (1 : ℕ)) :
    f = SegalGamma.foldMorphism ℓ ↔ ∀ j, f.hom.toFun j = 0 → j = 0 := by
  constructor
  · rintro rfl j hj
    by_contra h
    rw [foldMorphism_apply, if_neg h] at hj
    exact absurd hj (by decide)
  · intro h
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j => ?_))
    rw [foldMorphism_apply]
    split_ifs with hj
    · rw [hj]; exact f.hom.map_point
    · have := mt (h j) hj
      revert this
      generalize f.hom.toFun j = y
      revert y
      decide

/-- The right leg is `X` applied to the map `⟨ℓ⟩ → ⟨1⟩` that sends only the base point to the
base point: every element of `⟨ℓ⟩` other than the base point goes to `1`. -/
theorem map_snd_eq_map (f : @Quiver.Hom SegalGamma _ ℓ (1 : ℕ))
    (hf : ∀ j, f.hom.toFun j = 0 → j = 0) :
    (multiplicativeZigzag X ℓ).map WalkingSpan.Hom.snd = X.map f :=
  congrArg X.map ((eq_foldMorphism_iff ℓ f).2 hf).symm

/-! ### Arity one -/

/-- The fold map of `⟨1⟩` is the identity. -/
theorem foldMorphism_one :
    SegalGamma.foldMorphism 1 = (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  change (if j = 0 then (0 : Fin 2) else 1) = j
  revert j
  decide

/-- The map `δ_1` of `⟨1⟩` is the identity. -/
theorem segalMorphism_one :
    SegalGamma.segalMorphism 1 0 = (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  change (if j.val = (0 : Fin 1).succ.val then (1 : Fin 2) else 0) = j
  revert j
  decide

/-- In arity one the right leg is the identity of `X⟨1⟩`: the product of one factor is the
factor. -/
theorem map_snd_one :
    (multiplicativeZigzag X 1).map WalkingSpan.Hom.snd = 𝟙 (X.obj (1 : ℕ)) :=
  (congrArg X.map foldMorphism_one).trans (X.map_id _)

/-- In arity one the one component of the left leg is the identity of `X⟨1⟩`. -/
theorem map_fst_π_one :
    (multiplicativeZigzag X 1).map WalkingSpan.Hom.fst ≫
        Pi.π (fun _ : Fin 1 => X.obj (1 : ℕ)) 0 =
      𝟙 (X.obj (1 : ℕ)) :=
  (Pi.lift_π _ 0).trans ((congrArg X.map segalMorphism_one).trans (X.map_id _))

/-! ### The Γ-space of a commutative monoid -/

/-- Segal's `Γ`-space of a commutative monoid `M`: its value at `⟨m⟩` is the discrete space of
the `m`-tuples of elements of `M`, and a map of pointed sets acts by summing over its fibres. -/
abbrev gammaSpace (M : Type u) [AddCommMonoid M] : SegalGamma ⥤ SSet.{u} :=
  gammaSet.obj (AddCommMonCat.of M) ⋙ discrete

variable (M : Type u) [AddCommMonoid M]

/-- In the `Γ`-space of a commutative monoid, the component number `i` of the left leg picks
the entry number `i` of an `ℓ`-tuple. -/
theorem map_fst_π_gammaSpace_apply (i : Fin ℓ) (c : SimplexCategoryᵒᵖ) (a : Fin ℓ → M) :
    ((multiplicativeZigzag (gammaSpace M) ℓ).map WalkingSpan.Hom.fst ≫
      Pi.π (fun _ : Fin ℓ => (gammaSpace M).obj (1 : ℕ)) i).app c a = fun _ => a i := by
  have h : (multiplicativeZigzag (gammaSpace M) ℓ).map WalkingSpan.Hom.fst ≫
      Pi.π (fun _ : Fin ℓ => (gammaSpace M).obj (1 : ℕ)) i =
      (gammaSpace M).map (SegalGamma.segalMorphism ℓ i) := Pi.lift_π _ i
  rw [h]
  funext j
  exact gammaPush_segalMorphism ℓ i a j

/-- Pushing a tuple forward along the fold map adds its entries. -/
theorem gammaPush_foldMorphism (a : Fin ℓ → M) (j : Fin 1) :
    gammaPush (SegalGamma.foldMorphism ℓ).hom.toFun a j = ∑ i, a i := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  change (∑ i : Fin ℓ, if (if i.succ = 0 then (0 : Fin 2) else 1) = (0 : Fin 1).succ then a i
    else 0) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [if_neg (Fin.succ_ne_zero i)]
  exact if_pos rfl

/-- In the `Γ`-space of a commutative monoid, the right leg adds the entries of an `ℓ`-tuple:
with the left leg, which picks the entries, the zigzag presents the `ℓ`-fold sum of the
monoid. -/
theorem map_snd_gammaSpace_apply (c : SimplexCategoryᵒᵖ) (a : Fin ℓ → M) :
    ((multiplicativeZigzag (gammaSpace M) ℓ).map WalkingSpan.Hom.snd).app c a =
      fun _ => ∑ i, a i :=
  funext fun j => gammaPush_foldMorphism ℓ M a j

/-- In arity two the right leg of the zigzag of the `Γ`-space of a commutative monoid adds the
two entries of a pair. -/
theorem map_snd_gammaSpace_two_apply (c : SimplexCategoryᵒᵖ) (a : Fin 2 → M) :
    ((multiplicativeZigzag (gammaSpace M) 2).map WalkingSpan.Hom.snd).app c a =
      fun _ => a 0 + a 1 :=
  (map_snd_gammaSpace_apply 2 M c a).trans (funext fun _ => Fin.sum_univ_two a)

/-- In arity zero the right leg of the zigzag of the `Γ`-space of a commutative monoid gives
the zero element: the product of no factors is a point, and the zigzag presents the unit. -/
theorem map_snd_gammaSpace_zero_apply (c : SimplexCategoryᵒᵖ) (a : Fin 0 → M) :
    ((multiplicativeZigzag (gammaSpace M) 0).map WalkingSpan.Hom.snd).app c a = fun _ => 0 :=
  (map_snd_gammaSpace_apply 0 M c a).trans (funext fun _ => Fin.sum_univ_zero a)

/-- In the `Γ`-space of a commutative monoid the left leg is a weak homotopy equivalence, as
the source asks: an `ℓ`-tuple is determined by its entries, and all entries occur. -/
theorem isWeakEquivalence_map_fst_gammaSpace :
    IsWeakEquivalence ((multiplicativeZigzag (gammaSpace M) ℓ).map WalkingSpan.Hom.fst) := by
  refine (isWeakEquivalence_pi_lift_discrete_map_iff
    (fun (i : Fin ℓ) (x : Fin ℓ → M) =>
      gammaPush (SegalGamma.segalMorphism ℓ i).hom.toFun x)).2
    ⟨fun x y h => ?_, fun y => ⟨fun i => y i 0, ?_⟩⟩
  · funext i
    have h' := congrFun (congrFun h i) 0
    simpa [gammaPush_segalMorphism] using h'
  · funext i j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact gammaPush_segalMorphism ℓ i _ _

/-! ### Constant Γ-spaces -/

/-- In a constant `Γ`-space the right leg is the identity. -/
theorem map_snd_const (K : SSet.{u}) :
    (multiplicativeZigzag ((Functor.const SegalGamma).obj K) ℓ).map WalkingSpan.Hom.snd = 𝟙 K :=
  rfl

/-- In the constant `Γ`-space on a discrete space `S` the left leg is the diagonal of `S`: it
is a weak homotopy equivalence exactly when the diagonal map from `S` to the `ℓ`-tuples of
elements of `S` is bijective. -/
theorem isWeakEquivalence_map_fst_const_discrete_iff (S : Type u) :
    IsWeakEquivalence ((multiplicativeZigzag ((Functor.const SegalGamma).obj (discrete.obj S))
      ℓ).map WalkingSpan.Hom.fst) ↔ Function.Bijective fun (s : S) (_ : Fin ℓ) => s :=
  isWeakEquivalence_pi_lift_discrete_map_iff fun (_ : Fin ℓ) (s : S) => s

/-- The constant `Γ`-space on the discrete space with two points is no `Γ`-object of the
source: in arity two the left leg of its zigzag is not a weak homotopy equivalence, so that the
zigzag presents no multiplication. -/
theorem not_isWeakEquivalence_map_fst_const_discrete_bool :
    ¬ IsWeakEquivalence ((multiplicativeZigzag ((Functor.const SegalGamma).obj
      (discrete.obj Bool)) 2).map WalkingSpan.Hom.fst) := by
  rw [isWeakEquivalence_map_fst_const_discrete_iff]
  intro h
  obtain ⟨s, hs⟩ := h.2 ![true, false]
  have h0 := congrFun hs 0
  have h1 := congrFun hs 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Bool.noConfusion (h0.symm.trans h1)

/-- In the constant `Γ`-space on the interval the left leg of every zigzag is a weak homotopy
equivalence: the interval contracts onto a vertex, and so do its powers. -/
theorem isWeakEquivalence_map_fst_const_stdSimplex_one :
    IsWeakEquivalence ((multiplicativeZigzag ((Functor.const SegalGamma).obj (Δ[1] : SSet.{u}))
      ℓ).map WalkingSpan.Hom.fst) :=
  isWeakEquivalence_pi_lift_id_of_homotopy (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
    (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
    (homotopyOfEnds intervalMax lift_id_const_zero_intervalMax
      (lift_id_const_one_intervalMax.trans (SSet.comp_const _ _).symm))

/-- In arity two the left leg of the zigzag of the constant `Γ`-space on the interval is not an
isomorphism: a weak homotopy equivalence is all that the source asks of the left leg. -/
theorem not_isIso_map_fst_const_stdSimplex_one :
    ¬ IsIso ((multiplicativeZigzag ((Functor.const SegalGamma).obj (Δ[1] : SSet.{u}))
      2).map WalkingSpan.Hom.fst) :=
  not_isIso_pi_lift_id (a := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))
    (b := SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))
    (fun h => absurd (SSet.stdSimplex.obj₀Equiv.symm.injective h) (by decide))
    (c₁ := (0 : Fin 2)) (c₂ := 1) (by decide)

/-! ### Naturality and symmetry -/

/-- The right legs are natural in the `Γ`-object. -/
theorem map_snd_naturality {X Y : SegalGamma ⥤ SSet.{u}} (α : X ⟶ Y) (ℓ : ℕ) :
    (multiplicativeZigzag X ℓ).map WalkingSpan.Hom.snd ≫ α.app (1 : ℕ) =
      α.app ℓ ≫ (multiplicativeZigzag Y ℓ).map WalkingSpan.Hom.snd :=
  α.naturality _

/-- The components of the left legs are natural in the `Γ`-object. -/
theorem map_fst_π_naturality {X Y : SegalGamma ⥤ SSet.{u}} (α : X ⟶ Y) (ℓ : ℕ) (i : Fin ℓ) :
    ((multiplicativeZigzag X ℓ).map WalkingSpan.Hom.fst ≫
        Pi.π (fun _ : Fin ℓ => X.obj (1 : ℕ)) i) ≫ α.app (1 : ℕ) =
      α.app ℓ ≫ (multiplicativeZigzag Y ℓ).map WalkingSpan.Hom.fst ≫
        Pi.π (fun _ : Fin ℓ => Y.obj (1 : ℕ)) i := by
  have hX : (multiplicativeZigzag X ℓ).map WalkingSpan.Hom.fst ≫
      Pi.π (fun _ : Fin ℓ => X.obj (1 : ℕ)) i = X.map (SegalGamma.segalMorphism ℓ i) :=
    Pi.lift_π _ i
  have hY : (multiplicativeZigzag Y ℓ).map WalkingSpan.Hom.fst ≫
      Pi.π (fun _ : Fin ℓ => Y.obj (1 : ℕ)) i = Y.map (SegalGamma.segalMorphism ℓ i) :=
    Pi.lift_π _ i
  exact (congrArg (fun f => f ≫ α.app (1 : ℕ)) hX).trans
    ((α.naturality (SegalGamma.segalMorphism ℓ i)).trans
      (congrArg (fun f => α.app ℓ ≫ f) hY.symm))

/-- The map of `⟨ℓ⟩` to itself that permutes the elements other than the base point. -/
def permMorphism {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ)) : @Quiver.Hom SegalGamma _ ℓ ℓ :=
  InducedCategory.homMk
    { toFun := Fin.cases 0 fun i => (σ i).succ
      map_point := rfl }

/-- A permutation of `⟨ℓ⟩` followed by the fold map is the fold map. -/
theorem permMorphism_comp_foldMorphism (σ : Equiv.Perm (Fin ℓ)) :
    permMorphism σ ≫ SegalGamma.foldMorphism ℓ = SegalGamma.foldMorphism ℓ := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  change (if (Fin.cases (0 : Fin (ℓ + 1)) (fun i => (σ i).succ) j : Fin (ℓ + 1)) = 0
    then (0 : Fin 2) else 1) = if j = 0 then (0 : Fin 2) else 1
  refine Fin.cases ?_ (fun i => ?_) j
  · rfl
  · rw [Fin.cases_succ, if_neg (Fin.succ_ne_zero _), if_neg (Fin.succ_ne_zero _)]

/-- A permutation `σ` of `⟨ℓ⟩` followed by the map `δ_i` is the map `δ_j` for the element `j`
that `σ` sends to `i`. -/
theorem permMorphism_comp_segalMorphism (σ : Equiv.Perm (Fin ℓ)) (i : Fin ℓ) :
    permMorphism σ ≫ SegalGamma.segalMorphism ℓ i = SegalGamma.segalMorphism ℓ (σ.symm i) := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  change (if (Fin.cases (0 : Fin (ℓ + 1)) (fun k => (σ k).succ) j : Fin (ℓ + 1)).val =
    i.succ.val then (1 : Fin 2) else 0) = if j.val = (σ.symm i).succ.val then (1 : Fin 2) else 0
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Fin.cases_zero, if_neg, if_neg] <;> simp
  · rw [Fin.cases_succ]
    by_cases h : σ k = i
    · rw [if_pos (by rw [h]), if_pos (by rw [← h, Equiv.symm_apply_apply])]
    · rw [if_neg, if_neg]
      · intro h'
        exact h (by
          have : k = σ.symm i := Fin.succ_injective _ (Fin.ext h')
          rw [this, Equiv.apply_symm_apply])
      · intro h'
        exact h (Fin.succ_injective _ (Fin.ext h'))

/-- The right leg does not change under a permutation of the elements of `⟨ℓ⟩`: the
multiplication that the zigzag presents does not depend on the order of the factors. -/
theorem map_permMorphism_comp_map_snd (σ : Equiv.Perm (Fin ℓ)) :
    X.map (permMorphism σ) ≫ (multiplicativeZigzag X ℓ).map WalkingSpan.Hom.snd =
      (multiplicativeZigzag X ℓ).map WalkingSpan.Hom.snd :=
  (X.map_comp _ _).symm.trans (congrArg X.map (permMorphism_comp_foldMorphism ℓ σ))

/-- Under a permutation of the elements of `⟨ℓ⟩` the components of the left leg are permuted
in the same way. -/
theorem map_permMorphism_comp_map_fst_π (σ : Equiv.Perm (Fin ℓ)) (i : Fin ℓ) :
    X.map (permMorphism σ) ≫ (multiplicativeZigzag X ℓ).map WalkingSpan.Hom.fst ≫
        Pi.π (fun _ : Fin ℓ => X.obj (1 : ℕ)) i =
      (multiplicativeZigzag X ℓ).map WalkingSpan.Hom.fst ≫
        Pi.π (fun _ : Fin ℓ => X.obj (1 : ℕ)) (σ.symm i) := by
  have h : ∀ i, (multiplicativeZigzag X ℓ).map WalkingSpan.Hom.fst ≫
      Pi.π (fun _ : Fin ℓ => X.obj (1 : ℕ)) i = X.map (SegalGamma.segalMorphism ℓ i) :=
    fun i => Pi.lift_π _ i
  exact (congrArg (fun f => X.map (permMorphism σ) ≫ f) (h i)).trans
    (((X.map_comp _ _).symm.trans
      (congrArg X.map (permMorphism_comp_segalMorphism ℓ σ i))).trans (h (σ.symm i)).symm)

/-! ### Special Γ-spaces and symmetric monoidal Segal spaces -/

/-- A `Γ`-space with Kan values is special, in the sense of Segal, exactly when the left legs
of all its multiplicative zigzags are weak homotopy equivalences: these are the `Γ`-objects of
the source. -/
theorem isSpecialGamma_iff_forall_isWeakEquivalence_map_fst
    (hX : ∀ m : SegalGamma, SSet.KanComplex (X.obj m)) :
    IsSpecialGamma X ↔
      ∀ ℓ : ℕ, IsWeakEquivalence ((multiplicativeZigzag X ℓ).map WalkingSpan.Hom.fst) :=
  SpecialGammaSanity.isSpecialGamma_iff_forall_isWeakEquivalence_pi_lift X hX

/-- In every level of a symmetric monoidal n-fold Segal space the left legs of the
multiplicative zigzags are weak homotopy equivalences. -/
theorem isWeakEquivalence_map_fst_of_isSymmetricMonoidal {n : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (h : IsSymmetricMonoidal A)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (ℓ : ℕ) :
    IsWeakEquivalence ((multiplicativeZigzag (A ⋙ (evaluation _ _).obj k) ℓ).map
      WalkingSpan.Hom.fst) :=
  h.2 ℓ k

/-! ### Pointed sets with an added base point -/

/-- The functor from the category of the pointed sets `{0, …, m}` to the category of the pointed
sets `{∗, 1, …, m}` written with an added base point: the identity on objects, and on maps the
conjugation by the bijections that send `0` to the added point and `i + 1` to `i`. -/
def toFinPointed : SegalGamma ⥤ FinPointed where
  obj m := m
  map {m k} f := InducedCategory.homMk
    { toFun := fun x => finSuccEquiv k (f.hom.toFun ((finSuccEquiv m).symm x))
      map_point := by
        change finSuccEquiv k (f.hom.toFun ((finSuccEquiv m).symm none)) = none
        rw [finSuccEquiv_symm_none]
        exact (congrArg (finSuccEquiv k) f.hom.map_point).trans (finSuccEquiv_zero) }
  map_id m := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    exact (finSuccEquiv m).apply_symm_apply x
  map_comp {m k l} f g := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    change finSuccEquiv l (g.hom.toFun (f.hom.toFun ((finSuccEquiv m).symm x))) =
      finSuccEquiv l (g.hom.toFun ((finSuccEquiv k).symm
        (finSuccEquiv k (f.hom.toFun ((finSuccEquiv m).symm x)))))
    rw [Equiv.symm_apply_apply]

/-- Every pointed map between the sets `{∗, 1, …, m}` comes from exactly one pointed map
between the sets `{0, …, m}`: the two categories of finite pointed sets are isomorphic. -/
theorem bijective_toFinPointed_map (m k : ℕ) :
    Function.Bijective (toFinPointed.map :
      (@Quiver.Hom SegalGamma _ m k) → (FinPointed.of m ⟶ FinPointed.of k)) := by
  constructor
  · intro f g h
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext x
    have h' := congrArg (fun φ : FinPointed.of m ⟶ FinPointed.of k =>
      φ.hom.toFun (finSuccEquiv m x)) h
    change finSuccEquiv k (f.hom.toFun ((finSuccEquiv m).symm (finSuccEquiv m x))) =
      finSuccEquiv k (g.hom.toFun ((finSuccEquiv m).symm (finSuccEquiv m x))) at h'
    rw [Equiv.symm_apply_apply] at h'
    exact (finSuccEquiv k).injective h'
  · intro φ
    refine ⟨InducedCategory.homMk
      { toFun := fun x => (finSuccEquiv k).symm (φ.hom.toFun (finSuccEquiv m x))
        map_point := ?_ }, ?_⟩
    · change (finSuccEquiv k).symm (φ.hom.toFun (finSuccEquiv m 0)) = 0
      rw [finSuccEquiv_zero]
      exact (congrArg (finSuccEquiv k).symm φ.hom.map_point).trans finSuccEquiv_symm_none
    · apply InducedCategory.hom_ext
      apply Pointed.Hom.ext
      funext x
      exact ((finSuccEquiv k).apply_symm_apply _).trans
        (congrArg φ.hom.toFun ((finSuccEquiv m).apply_symm_apply x))

/-- The map `δ_i` of the pointed sets `{0, …, m}` is the map `δ_i` of the pointed sets with an
added base point. -/
theorem toFinPointed_map_segalMorphism (i : Fin ℓ) :
    toFinPointed.map (SegalGamma.segalMorphism ℓ i) = FinPointed.proj ℓ i := by
  have key : ∀ x : Option (Fin ℓ),
      finSuccEquiv 1 ((SegalGamma.segalMorphism ℓ i).hom.toFun ((finSuccEquiv ℓ).symm x)) =
        x.bind fun j => if j = i then some 0 else none := by
    rintro (_ | j)
    · rfl
    · change finSuccEquiv 1 (if (j.succ).val = i.succ.val then (1 : Fin 2) else 0) =
        if j = i then some 0 else none
      by_cases h : j = i
      · rw [if_pos (by rw [h]), if_pos h]
        rfl
      · rw [if_neg (fun h' => h (Fin.succ_injective _ (Fin.ext h'))), if_neg h]
        rfl
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  exact key x

/-- The fold map of the pointed sets `{0, …, m}` is the fold map of the pointed sets with an
added base point. -/
theorem toFinPointed_map_foldMorphism :
    toFinPointed.map (SegalGamma.foldMorphism ℓ) = FinPointed.fold ℓ := by
  have key : ∀ x : Option (Fin ℓ),
      finSuccEquiv 1 ((SegalGamma.foldMorphism ℓ).hom.toFun ((finSuccEquiv ℓ).symm x)) =
        x.bind fun _ => some 0 := by
    rintro (_ | j)
    · rfl
    · change finSuccEquiv 1 (if j.succ = 0 then (0 : Fin 2) else 1) = some 0
      rw [if_neg (Fin.succ_ne_zero j)]
      rfl
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  exact key x

/-- The multiplicative zigzag of a functor on the pointed sets `{∗, 1, …, m}` written with an
added base point, `CategoryTheory.GammaObject.multiplicativeZigzag`, is the multiplicative
zigzag of the same functor seen on the pointed sets `{0, …, m}`. -/
theorem multiplicativeZigzag_toFinPointed_comp (Y : GammaObject SSet.{u}) :
    multiplicativeZigzag (toFinPointed ⋙ Y) ℓ = GammaObject.multiplicativeZigzag Y ℓ := by
  have h1 : (fun i : Fin ℓ => (toFinPointed ⋙ Y).map (SegalGamma.segalMorphism ℓ i)) =
      fun i => Y.map (FinPointed.proj ℓ i) :=
    funext fun i => congrArg Y.map (toFinPointed_map_segalMorphism ℓ i)
  have h2 : (toFinPointed ⋙ Y).map (SegalGamma.foldMorphism ℓ) = Y.map (FinPointed.fold ℓ) :=
    congrArg Y.map (toFinPointed_map_foldMorphism ℓ)
  change span (Pi.lift fun i : Fin ℓ => (toFinPointed ⋙ Y).map (SegalGamma.segalMorphism ℓ i))
    ((toFinPointed ⋙ Y).map (SegalGamma.foldMorphism ℓ)) =
    span (Pi.lift fun i : Fin ℓ => Y.map (FinPointed.proj ℓ i)) (Y.map (FinPointed.fold ℓ))
  rw [h1, h2]
  rfl

end MultiplicativeZigzagSanity

end HigherCat
