import Canon.InfinityCat.DeltaRestriction
import Canon.InfinityCat.RelativeTensor
import Canon.InfinityCat.NDelta.Sanity
import Canon.Lemmas.InfinityCat.TruthValuesDelta
import Canon.Lemmas.InfinityCat.DeltaBaseChange

/-!
# Tests for the restriction to some of the tensor products

A map `p : C ⟶ N((Δⁿ)ᵒᵖ)` is the restriction to the axes `σ` of `p' : C' ⟶ N((Δᴺ)ᵒᵖ)`, for an
injection `σ` of the `n` axes of `Δⁿ` into the `N` axes of `Δᴺ`, if it is a pullback of `p'`
along the inclusion of these axes.  We check that the inclusion sends `I` to the family with
the coordinate `i` of `I` in the place `σ i` and `[1]` in the other places, which for the first
`n` of `n + m` axes is `(I, [1], …, [1])`, the concatenation with the corolla; that inclusions
of axes compose, and that the inclusion of all the axes is the identity.  A restriction exists,
is unique up to isomorphism over the base and is stable under isomorphism; its fibre over `I`
is the fibre of `p'` over the image of `I`, and it has the same underlying infinity-category.
The restriction of a `Δᴺ`-monoidal infinity-category is `Δⁿ`-monoidal, and its `k`-th tensor
product is the tensor product `σ k` of `p'`; the restrictions to one axis `k` are the
underlying monoidal infinity-categories for the tensor product `k`, restrictions may be taken
in two steps, and the restriction to all the axes is `p'` itself.  The restriction of the
trivial structure is trivial; that of the inclusion of the vertex `([0], [1])` to the first
axis has an object over `[0]`, and that to the second axis has no object; and the restrictions
of the truth values with `N` tensor products have the poset of truth values as underlying
infinity-category and disjunction as every tensor product.
-/

namespace InfinityCat

namespace DeltaRestrictionSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

/-! ### The inclusion of the axes -/

section Incl

variable {n N : ℕ}

/-- The functor from `Δⁿ` to the simplex category that the inclusion of the axes `σ` uses in
the coordinate `j`. -/
noncomputable def axesFactor (σ : Fin n ↪ Fin N) (j : Fin N) : DeltaN.{u} n ⥤ SimplexCategory :=
  Function.extend σ DeltaN.coord (fun _ => (Functor.const _).obj ⦋1⦌) j

/-- In the place `σ i` the inclusion of the axes `σ` uses the coordinate `i`. -/
theorem axesFactor_apply (σ : Fin n ↪ Fin N) (i : Fin n) :
    axesFactor.{u} σ (σ i) = DeltaN.coord i :=
  σ.injective.extend_apply _ _ i

/-- In a place that is not a value of `σ` the inclusion of the axes `σ` uses the constant
functor at `[1]`. -/
theorem axesFactor_of_forall_ne (σ : Fin n ↪ Fin N) {j : Fin N} (hj : ∀ i, σ i ≠ j) :
    axesFactor.{u} σ j = (Functor.const (DeltaN.{u} n)).obj ⦋1⦌ :=
  Function.extend_apply' _ _ j fun h => hj h.choose h.choose_spec

/-- The inclusion of the axes `σ` sends `I` to the family with the coordinate `i` of `I` in the
place `σ i` and `[1]` in the places that are not values of `σ`. -/
theorem axes_obj_of (σ : Fin n ↪ Fin N) (I : Fin n → SimplexCategory) :
    (DeltaN.axes.{u} σ).obj (DeltaN.of I) =
      DeltaN.of (Function.extend σ I fun _ => ⦋1⦌) := by
  refine congrArg DeltaN.of (funext fun j => ?_)
  change (axesFactor.{u} σ j).obj (DeltaN.of I) = _
  by_cases h : ∃ i, σ i = j
  · obtain ⟨i, rfl⟩ := h
    rw [axesFactor_apply, σ.injective.extend_apply]
    rfl
  · rw [axesFactor_of_forall_ne σ fun i hi => h ⟨i, hi⟩, Function.extend_apply' _ _ _ h]
    rfl

/-- The inclusion of the axes `σ` sends the corolla to the corolla. -/
theorem axes_obj_corolla (σ : Fin n ↪ Fin N) :
    (DeltaN.axes.{u} σ).obj (DeltaN.corolla n) = DeltaN.corolla N := by
  refine (axes_obj_of σ _).trans (congrArg DeltaN.of (funext fun j => ?_))
  by_cases h : ∃ i, σ i = j
  · obtain ⟨i, rfl⟩ := h
    rw [σ.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ h]

/-- On vertices, the inclusion of the axes `σ` sends `I` to the family with the coordinate `i`
of `I` in the place `σ i` and `[1]` in the places that are not values of `σ`. -/
theorem axes_app_pt (σ : Fin n ↪ Fin N) (I : Fin n → SimplexCategory) :
    (NDelta.axes.{u} σ).app _ (NDelta.pt I) = NDelta.pt (Function.extend σ I fun _ => ⦋1⦌) := by
  unfold NDelta.axes NDelta.pt
  erw [nerveMap_app_mk₀]
  exact congrArg (fun X => nerveEquiv.symm (op X)) (axes_obj_of σ I)

/-- On vertices, the inclusion of the axes `σ` sends the corolla to the corolla. -/
theorem axes_app_corolla (σ : Fin n ↪ Fin N) :
    (NDelta.axes.{u} σ).app _ (NDelta.corolla n) = NDelta.corolla N := by
  unfold NDelta.axes NDelta.corolla
  erw [nerveMap_app_mk₀]
  exact congrArg (fun X => nerveEquiv.symm (op X)) (axes_obj_corolla σ)

/-- The coordinate `k` of the functor with given coordinate functors. -/
theorem ofFactors_comp_coord {A : Type u} [Category.{0} A] (G : Fin N → (A ⥤ SimplexCategory))
    (k : Fin N) : DeltaN.ofFactors G ⋙ DeltaN.coord k = G k :=
  rfl

/-- The inclusion of all the axes in their places is the identity functor. -/
theorem axes_refl (n : ℕ) : DeltaN.axes.{u} (Function.Embedding.refl (Fin n)) = 𝟭 _ := by
  change DeltaN.ofFactors (axesFactor.{u} (Function.Embedding.refl (Fin n))) =
    DeltaN.ofFactors DeltaN.coord
  exact congrArg DeltaN.ofFactors
    (funext fun j => axesFactor_apply (Function.Embedding.refl (Fin n)) j)

/-- The inclusion of the axes `σ` of `Δᴺ` followed by the inclusion of the axes `τ` of `Δᴹ` is
the inclusion of the axes `τ ∘ σ`. -/
theorem axes_comp_axes {M : ℕ} (σ : Fin n ↪ Fin N) (τ : Fin N ↪ Fin M) :
    DeltaN.axes.{u} σ ⋙ DeltaN.axes τ = DeltaN.axes (σ.trans τ) := by
  change DeltaN.ofFactors (fun j => DeltaN.axes.{u} σ ⋙ axesFactor τ j) =
    DeltaN.ofFactors (axesFactor (σ.trans τ))
  refine congrArg DeltaN.ofFactors (funext fun j => ?_)
  by_cases h : ∃ k, τ k = j
  · obtain ⟨k, rfl⟩ := h
    rw [axesFactor_apply]
    change axesFactor σ k = _
    by_cases h' : ∃ i, σ i = k
    · obtain ⟨i, rfl⟩ := h'
      rw [axesFactor_apply]
      exact (axesFactor_apply (σ.trans τ) i).symm
    · rw [axesFactor_of_forall_ne σ fun i hi => h' ⟨i, hi⟩,
        axesFactor_of_forall_ne (σ.trans τ) fun i hi => h' ⟨i, τ.injective hi⟩]
  · rw [axesFactor_of_forall_ne τ fun k hk => h ⟨k, hk⟩,
      axesFactor_of_forall_ne (σ.trans τ) fun i hi => h ⟨σ i, hi⟩]
    rfl

/-- The inclusion of the first `n` of `n + m` axes is the concatenation with the corolla of
`Δᵐ`: it sends `I` to the coordinates of `I` followed by `m` coordinates `[1]`. -/
theorem axes_castAddEmb (n m : ℕ) :
    DeltaN.axes.{u} (Fin.castAddEmb m) =
      Functor.prod' (𝟭 _) ((Functor.const _).obj (DeltaN.corolla m)) ⋙ DeltaN.append n m := by
  change DeltaN.ofFactors (axesFactor.{u} (Fin.castAddEmb m)) =
    DeltaN.ofFactors (fun j => Functor.prod' (𝟭 _) ((Functor.const _).obj (DeltaN.corolla m)) ⋙
      DeltaN.appendFactor n m j)
  refine congrArg DeltaN.ofFactors (funext fun j => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine (axesFactor_apply (Fin.castAddEmb m) i).trans ?_
    unfold DeltaN.appendFactor
    rw [Fin.addCases_left]
    rfl
  · rw [axesFactor_of_forall_ne (Fin.castAddEmb m) fun i' hi' => ?_]
    · unfold DeltaN.appendFactor
      rw [Fin.addCases_right]
      rfl
    · have := congrArg Fin.val hi'
      simp at this
      omega

/-- The inclusion of the first `n` of `n + m` axes sends `I` to `(I, [1], …, [1])`. -/
theorem axes_castAddEmb_obj_of (m : ℕ) (I : Fin n → SimplexCategory) :
    (DeltaN.axes.{u} (Fin.castAddEmb m)).obj (DeltaN.of I) =
      DeltaN.of (Fin.append I fun _ : Fin m => ⦋1⦌) := by
  refine (axes_obj_of _ I).trans (congrArg DeltaN.of (funext fun j => ?_))
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    exact (Fin.castAddEmb m).injective.extend_apply _ _ i
  · rw [Fin.append_right, Function.extend_apply']
    rintro ⟨i', hi'⟩
    have := congrArg Fin.val hi'
    simp at this
    omega

/-- On vertices, the inclusion of the first `n` of `n + m` axes sends `I` to
`(I, [1], …, [1])`. -/
theorem axes_castAddEmb_app_pt (m : ℕ) (I : Fin n → SimplexCategory) :
    (NDelta.axes.{u} (Fin.castAddEmb m)).app _ (NDelta.pt I) =
      NDelta.pt (Fin.append I fun _ : Fin m => ⦋1⦌) := by
  unfold NDelta.axes NDelta.pt
  erw [nerveMap_app_mk₀]
  exact congrArg (fun X => nerveEquiv.symm (op X)) (axes_castAddEmb_obj_of m I)

end Incl

/-! ### Existence, uniqueness and fibres -/

section Pullback

variable {n N : ℕ} {σ : Fin n ↪ Fin N} {C C' D : SSet.{u}} {p' : C' ⟶ NDelta.{u} N}
  {p : C ⟶ NDelta.{u} n} {q : D ⟶ NDelta.{u} n}

/-- Every `p'` has a restriction to the axes `σ`: the projection from a pullback of `p'` along
the inclusion of these axes. -/
theorem isDeltaRestriction_pullback_snd (σ : Fin n ↪ Fin N) (p' : C' ⟶ NDelta.{u} N) :
    IsDeltaRestriction σ p' (pullback.snd p' (NDelta.axes.{u} σ)) :=
  ⟨pullback.fst _ _, IsPullback.of_hasPullback _ _⟩

/-- Two restrictions of `p'` to the axes `σ` are isomorphic over the base. -/
theorem exists_iso_of_isDeltaRestriction (h : IsDeltaRestriction σ p' p)
    (h' : IsDeltaRestriction σ p' q) : ∃ e : C ≅ D, e.hom ≫ q = p := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨t', sq'⟩ := h'
  exact ⟨sq.isoIsPullback _ _ sq', sq.isoIsPullback_hom_snd _ _ sq'⟩

/-- A map isomorphic over the base to a restriction of `p'` to the axes `σ` is one. -/
theorem isDeltaRestriction_of_iso (h : IsDeltaRestriction σ p' p) (e : D ≅ C)
    (he : e.hom ≫ p = q) : IsDeltaRestriction σ p' q := by
  obtain ⟨t, sq⟩ := h
  exact ⟨e.hom ≫ t, IsPullback.of_iso sq e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp [← he]) (by simp) (by simp)⟩

/-- The fibre over `I` of a restriction of `p'` to the axes `σ` is the fibre of `p'` over the
family with the coordinate `i` of `I` in the place `σ i` and `[1]` in the other places. -/
theorem exists_fibre_iso_of_isDeltaRestriction (h : IsDeltaRestriction σ p' p)
    (I : Fin n → SimplexCategory) :
    ∃ (t : C ⟶ C') (e : (fibre p (NDelta.pt I) : SSet.{u}) ≅
        (fibre p' (NDelta.pt (Function.extend σ I fun _ => ⦋1⦌)) : SSet.{u})),
      e.hom ≫ (fibre p' _).ι = (fibre p _).ι ≫ t := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq (axes_app_pt σ I)
  exact ⟨t, e, he⟩

/-- The fibre over `I` of a restriction of `p'` to the first `n` of its `n + m` axes is the
fibre of `p'` over `(I, [1], …, [1])`. -/
theorem exists_fibre_iso_of_isDeltaRestriction_castAddEmb {m : ℕ}
    {p' : C' ⟶ NDelta.{u} (n + m)} (h : IsDeltaRestriction (Fin.castAddEmb m) p' p)
    (I : Fin n → SimplexCategory) :
    ∃ (t : C ⟶ C') (e : (fibre p (NDelta.pt I) : SSet.{u}) ≅
        (fibre p' (NDelta.pt (Fin.append I fun _ : Fin m => ⦋1⦌)) : SSet.{u})),
      e.hom ≫ (fibre p' _).ι = (fibre p _).ι ≫ t := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq (axes_castAddEmb_app_pt m I)
  exact ⟨t, e, he⟩

/-- The underlying infinity-category of a restriction of `p'` to the axes `σ` is the underlying
infinity-category of `p'`. -/
theorem exists_deltaUnderlying_iso_of_isDeltaRestriction (h : IsDeltaRestriction σ p' p) :
    ∃ (t : C ⟶ C') (e : (deltaUnderlying n p : SSet.{u}) ≅ (deltaUnderlying N p' : SSet.{u})),
      e.hom ≫ (deltaUnderlying N p').ι = (deltaUnderlying n p).ι ≫ t := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq (axes_app_corolla σ)
  exact ⟨t, e, he⟩

end Pullback

/-! ### The Segal condition -/

section Segal

variable {n N : ℕ} {σ : Fin n ↪ Fin N} {C C' : SSet.{u}} {p' : C' ⟶ NDelta.{u} N}
  {p : C ⟶ NDelta.{u} n}

/-- In the place `σ i` the image of an object under the inclusion of the axes `σ` has the
length of its coordinate `i`. -/
theorem len_axesFactor_apply (σ : Fin n ↪ Fin N) (i : Fin n) (X : DeltaN.{u} n) :
    ((axesFactor σ (σ i)).obj X).len = (X.shape i).len := by
  rw [axesFactor_apply]
  rfl

/-- In a place that is not a value of `σ` the image of an object under the inclusion of the
axes `σ` is `[1]`. -/
theorem len_axesFactor_of_forall_ne (σ : Fin n ↪ Fin N) {j : Fin N} (hj : ∀ i, σ i ≠ j)
    (X : DeltaN.{u} n) : ((axesFactor σ j).obj X).len = 1 := by
  rw [axesFactor_of_forall_ne σ hj]
  rfl

/-- In the place `σ i` the inclusion of the axes `σ` does not change the values of the
component `i` of a morphism. -/
theorem val_axesFactor_map_apply (σ : Fin n ↪ Fin N) (i : Fin n) {X Y : DeltaN.{u} n}
    (f : X ⟶ Y) (x : Fin (((axesFactor σ (σ i)).obj X).len + 1)) :
    (((axesFactor σ (σ i)).map f).toOrderHom x : ℕ) =
      (f i).toOrderHom ⟨x, by rw [← len_axesFactor_apply σ i X]; exact x.2⟩ := by
  have key : ∀ (F : DeltaN.{u} n ⥤ SimplexCategory) (hF : F = DeltaN.coord i)
      (x : Fin ((F.obj X).len + 1)) (hx : (x : ℕ) < (X.shape i).len + 1),
      ((F.map f).toOrderHom x : ℕ) = (f i).toOrderHom ⟨x, hx⟩ := by
    intro F hF x hx
    subst hF
    rfl
  exact key _ (axesFactor_apply σ i) x _

/-- In a place that is not a value of `σ` the inclusion of the axes `σ` sends every morphism
to the identity of `[1]`. -/
theorem val_axesFactor_map_of_forall_ne (σ : Fin n ↪ Fin N) {j : Fin N} (hj : ∀ i, σ i ≠ j)
    {X Y : DeltaN.{u} n} (f : X ⟶ Y) (x : Fin (((axesFactor σ j).obj X).len + 1)) :
    (((axesFactor σ j).map f).toOrderHom x : ℕ) = x := by
  have key : ∀ (F : DeltaN.{u} n ⥤ SimplexCategory)
      (hF : F = (Functor.const (DeltaN.{u} n)).obj ⦋1⦌) (x : Fin ((F.obj X).len + 1)),
      ((F.map f).toOrderHom x : ℕ) = x := by
    intro F hF x
    subst hF
    rfl
  exact key _ (axesFactor_of_forall_ne σ hj) x

/-- The cell of the image of `I` under the inclusion of the axes `σ` given by a cell of `I`:
the coordinate `i` of the cell of `I` in the place `σ i`, and the only cell of `[1]` in the
other places. -/
noncomputable def axesCell (σ : Fin n ↪ Fin N) (I : Fin n → SimplexCategory)
    (c : DeltaN.Cell I) : DeltaN.Cell ((DeltaN.axes.{u} σ).obj (DeltaN.of I)).shape :=
  fun j => if h : ∃ i, σ i = j then
    ⟨c h.choose, lt_of_lt_of_eq (c h.choose).2 (by
      have := len_axesFactor_apply σ h.choose (DeltaN.of.{u} I)
      rw [h.choose_spec] at this
      exact this.symm)⟩
  else ⟨0, lt_of_lt_of_eq Nat.one_pos
    (len_axesFactor_of_forall_ne σ (fun i hi => h ⟨i, hi⟩) (DeltaN.of.{u} I)).symm⟩

/-- In the place `σ i` the cell given by a cell `c` of `I` is the coordinate `i` of `c`. -/
theorem axesCell_apply (σ : Fin n ↪ Fin N) (I : Fin n → SimplexCategory) (c : DeltaN.Cell I)
    (i : Fin n) : (axesCell.{u} σ I c (σ i) : ℕ) = c i := by
  have h : ∃ i', σ i' = σ i := ⟨i, rfl⟩
  unfold axesCell
  rw [dif_pos h]
  exact congrArg (fun k => (c k : ℕ)) (σ.injective h.choose_spec)

/-- In a place that is not a value of `σ` the cell given by a cell of `I` is the cell of
`[1]`. -/
theorem axesCell_of_forall_ne (σ : Fin n ↪ Fin N) (I : Fin n → SimplexCategory)
    (c : DeltaN.Cell I) {j : Fin N} (hj : ∀ i, σ i ≠ j) : (axesCell.{u} σ I c j : ℕ) = 0 := by
  unfold axesCell
  rw [dif_neg fun h => hj h.choose h.choose_spec]

/-- The cells of the image of `I` under the inclusion of the axes `σ` are the cells of `I`. -/
noncomputable def axesCellEquiv (σ : Fin n ↪ Fin N) (I : Fin n → SimplexCategory) :
    DeltaN.Cell I ≃ DeltaN.Cell ((DeltaN.axes.{u} σ).obj (DeltaN.of I)).shape where
  toFun := axesCell σ I
  invFun c' := fun i => ⟨c' (σ i),
    lt_of_lt_of_eq (c' (σ i)).2 (len_axesFactor_apply σ i (DeltaN.of.{u} I))⟩
  left_inv c := funext fun i => Fin.ext (axesCell_apply σ I c i)
  right_inv c' := funext fun j => by
    by_cases h : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := h
      exact Fin.ext (axesCell_apply σ I _ i)
    · have hj : ∀ i, σ i ≠ j := fun i hi => h ⟨i, hi⟩
      have h1 := axesCell_of_forall_ne.{u} σ I
        (fun i => ⟨c' (σ i),
          lt_of_lt_of_eq (c' (σ i)).2 (len_axesFactor_apply σ i (DeltaN.of.{u} I))⟩) hj
      have h2 : (c' j : ℕ) < 1 :=
        lt_of_lt_of_eq (c' j).2 (len_axesFactor_of_forall_ne σ hj (DeltaN.of.{u} I))
      exact Fin.ext (h1.trans (by omega))

/-- The restriction of a `Δᴺ`-monoidal infinity-category to the axes `σ` is a `Δⁿ`-monoidal
infinity-category. -/
theorem isDeltaMonoidal_of_isDeltaRestriction (hp' : IsDeltaMonoidal N p')
    (h : IsDeltaRestriction σ p' p) : IsDeltaMonoidal n p := by
  obtain ⟨t, sq⟩ := h
  refine isDeltaMonoidal_of_isPullback_nerveMap (DeltaN.axes.{u} σ) sq hp'
    (axes_obj_corolla σ) fun I => ⟨axesCellEquiv σ I, fun c j x => ?_⟩
  revert x
  by_cases hj : ∃ i, σ i = j
  · obtain ⟨i, rfl⟩ := hj
    intro x
    refine (val_axesFactor_map_apply σ i (DeltaN.cellHom I c) x).trans ?_
    have h0 : (axesCellEquiv.{u} σ I c (σ i) : ℕ) = c i := axesCell_apply σ I c i
    rw [h0]
    change ((SimplexCategory.mkOfSucc (c i)).toOrderHom _ : ℕ) = _
    generalize_proofs hx
    have : ∀ y : Fin 2, ((SimplexCategory.mkOfSucc (c i)).toOrderHom y : ℕ) = c i + y := by
      intro y
      fin_cases y <;> rfl
    exact this ⟨x, hx⟩
  · intro x
    have hj' : ∀ i, σ i ≠ j := fun i hi => hj ⟨i, hi⟩
    refine (val_axesFactor_map_of_forall_ne σ hj' (DeltaN.cellHom I c) x).trans ?_
    have h0 : (axesCellEquiv.{u} σ I c j : ℕ) = 0 := axesCell_of_forall_ne σ I c hj'
    rw [h0, Nat.zero_add]

end Segal

/-! ### All axes, one axis, and restriction in two steps -/

section Axes

variable {n N : ℕ} {C C' C'' D : SSet.{u}}

/-- The inclusion of all the axes in their places is the identity of the base. -/
theorem axes_refl_nerve (n : ℕ) :
    NDelta.axes.{u} (Function.Embedding.refl (Fin n)) = 𝟙 (NDelta.{u} n) := by
  unfold NDelta.axes
  rw [axes_refl]
  rfl

/-- A restriction of `p'` to all of its axes, in their places, is `p'` itself, up to an
isomorphism over the base. -/
theorem isDeltaRestriction_refl_iff (p' : C' ⟶ NDelta.{u} n) (p : C ⟶ NDelta.{u} n) :
    IsDeltaRestriction (Function.Embedding.refl (Fin n)) p' p ↔
      ∃ e : C ≅ C', e.hom ≫ p' = p := by
  constructor
  · rintro ⟨t, sq⟩
    rw [axes_refl_nerve] at sq
    have : IsIso t := sq.isIso_fst_of_isIso
    exact ⟨asIso t, sq.w.trans (Category.comp_id p)⟩
  · rintro ⟨e, he⟩
    refine ⟨e.hom, ?_⟩
    rw [axes_refl_nerve]
    exact IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id p).symm⟩

/-- The injection of one axis into the `N` axes of `Δᴺ` with value `k`. -/
def axis (k : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ => k, Function.injective_of_subsingleton _⟩

/-- The inclusion of the axis `k`, which sends `[m]` to the family with `[m]` in the place `k`
and `[1]` in the other places, is the inclusion of the axes for the injection of one axis with
value `k`. -/
theorem incl_eq_axes (k : Fin N) : DeltaN.incl.{u} k = DeltaN.axes (axis k) := by
  change DeltaN.ofFactors (fun j => DeltaN.coord (0 : Fin 1) ⋙ DeltaN.inclFactor k j) =
    DeltaN.ofFactors (axesFactor (axis k))
  refine congrArg DeltaN.ofFactors (funext fun j => ?_)
  unfold DeltaN.inclFactor
  by_cases h : j = k
  · rw [if_pos h, h]
    exact (axesFactor_apply (axis k) 0).symm
  · rw [if_neg h, axesFactor_of_forall_ne (axis k) fun _ hi => h hi.symm]
    rfl

/-- On the nerves, the inclusion of the axis `k` is the inclusion of the axes for the injection
of one axis with value `k`. -/
theorem incl_eq_axes_nerve (k : Fin N) : NDelta.incl.{u} k = NDelta.axes (axis k) := by
  unfold NDelta.incl NDelta.axes
  rw [incl_eq_axes]

/-- The source's notion, one axis in any place: the underlying monoidal infinity-categories of
an infinity-category `p'` with `N` compatible tensor products for the tensor product `k` are
its restrictions to the axis `k`. -/
theorem isUnderlyingMonoidal_iff_isDeltaRestriction_axis (p' : C' ⟶ NDelta.{u} N) (k : Fin N)
    (r : D ⟶ NDelta.{u} 1) :
    IsUnderlyingMonoidal p' k r ↔ IsDeltaMonoidal N p' ∧ IsDeltaRestriction (axis k) p' r := by
  unfold IsUnderlyingMonoidal IsDeltaRestriction
  rw [incl_eq_axes_nerve]

/-- On the nerves, the inclusion of the axes `σ` followed by the inclusion of the axes `τ` is
the inclusion of the axes `τ ∘ σ`. -/
theorem axes_comp_axes_nerve {M : ℕ} (σ : Fin n ↪ Fin N) (τ : Fin N ↪ Fin M) :
    NDelta.axes.{u} σ ≫ NDelta.axes τ = NDelta.axes (σ.trans τ) := by
  unfold NDelta.axes
  rw [← axes_comp_axes]
  rfl

/-- Restriction in two steps: a restriction to the axes `σ` of a restriction of `p''` to the
axes `τ` is a restriction of `p''` to the axes `τ ∘ σ`. -/
theorem isDeltaRestriction_trans {M : ℕ} {σ : Fin n ↪ Fin N} {τ : Fin N ↪ Fin M}
    {p'' : C'' ⟶ NDelta.{u} M} {p' : C' ⟶ NDelta.{u} N} {p : C ⟶ NDelta.{u} n}
    (h' : IsDeltaRestriction τ p'' p') (h : IsDeltaRestriction σ p' p) :
    IsDeltaRestriction (σ.trans τ) p'' p := by
  obtain ⟨t', sq'⟩ := h'
  obtain ⟨t, sq⟩ := h
  refine ⟨t ≫ t', ?_⟩
  rw [← axes_comp_axes_nerve]
  exact sq.paste_horiz sq'

/-- An underlying monoidal infinity-category of a restriction to the axes `σ` of an
infinity-category `p'` with `N` compatible tensor products is an underlying monoidal
infinity-category of `p'`: the `k`-th tensor product of the restriction is the tensor product
`σ k` of `p'`. -/
theorem isUnderlyingMonoidal_of_isDeltaRestriction {σ : Fin n ↪ Fin N} {p' : C' ⟶ NDelta.{u} N}
    {p : C ⟶ NDelta.{u} n} (hp' : IsDeltaMonoidal N p') (h : IsDeltaRestriction σ p' p)
    {k : Fin n} {r : D ⟶ NDelta.{u} 1} (hr : IsUnderlyingMonoidal p k r) :
    IsUnderlyingMonoidal p' (σ k) r := by
  rw [isUnderlyingMonoidal_iff_isDeltaRestriction_axis] at hr ⊢
  exact ⟨hp', isDeltaRestriction_trans h hr.2⟩

/-- The first tensor product: the restrictions of an infinity-category `p'` with `1 + m`
compatible tensor products to the first of its axes are its underlying monoidal
infinity-categories for the axis `0`. -/
theorem isUnderlyingMonoidal_zero_iff_isDeltaRestriction {m : ℕ} {p' : C' ⟶ NDelta.{u} (1 + m)}
    (hp' : IsDeltaMonoidal (1 + m) p') (r : D ⟶ NDelta.{u} 1) :
    IsUnderlyingMonoidal p' (Fin.castAdd m 0) r ↔ IsDeltaRestriction (Fin.castAddEmb m) p' r := by
  rw [isUnderlyingMonoidal_iff_isDeltaRestriction_axis,
    show axis (Fin.castAdd m (0 : Fin 1)) = Fin.castAddEmb m from
      Function.Embedding.ext fun i => by rw [Subsingleton.elim i 0]; rfl]
  exact and_iff_right hp'

end Axes

/-! ### Models -/

section Models

variable {n N : ℕ} {C D : SSet.{u}}

/-- The restriction of the trivial structure, the identity of the base, to any axes is the
trivial structure. -/
theorem isDeltaRestriction_id (σ : Fin n ↪ Fin N) :
    IsDeltaRestriction σ (𝟙 (NDelta.{u} N)) (𝟙 (NDelta.{u} n)) :=
  ⟨NDelta.axes σ, IsPullback.of_vert_isIso ⟨by simp⟩⟩

/-- The inclusion of the empty simplicial subset is not a restriction of the trivial
structure: a restriction of the identity of the base is an isomorphism. -/
theorem not_isDeltaRestriction_id_bot (σ : Fin n ↪ Fin N) :
    ¬ IsDeltaRestriction σ (𝟙 (NDelta.{u} N)) (⊥ : (NDelta.{u} n).Subcomplex).ι := by
  rintro ⟨t, sq⟩
  have hiso : IsIso (⊥ : (NDelta.{u} n).Subcomplex).ι := sq.isIso_snd_of_isIso
  exact ((inv (⊥ : (NDelta.{u} n).Subcomplex).ι).app (op ⦋0⦌) (NDelta.corolla n)).2

/-- The restriction to the first axis of the inclusion of the vertex `([0], [1])` of the nerve
of the opposite of `Δ²` has an object over `[0]`: the inclusion of the first axis sends `[0]`
to `([0], [1])`, with `[1]` in the last place. -/
theorem exists_app_eq_pt_of_isDeltaRestriction_ofSimplex {p : C ⟶ NDelta.{u} 1}
    (h : IsDeltaRestriction (Fin.castAddEmb 1) (Subcomplex.ofSimplex
      (NDelta.pt.{u} (Fin.append (fun _ : Fin 1 => ⦋0⦌) fun _ : Fin 1 => ⦋1⦌))).ι p) :
    ∃ x : C _⦋0⦌, p.app _ x = NDelta.pt fun _ => ⦋0⦌ := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨x, -, hx⟩ := exists_app_of_isPullback sq
    (⟨_, Subcomplex.mem_ofSimplex_obj _⟩ : (Subcomplex.ofSimplex
      (NDelta.pt.{u} (Fin.append (fun _ : Fin 1 => ⦋0⦌) fun _ : Fin 1 => ⦋1⦌)) : SSet.{u}) _⦋0⦌)
    (NDelta.pt fun _ => ⦋0⦌) (axes_castAddEmb_app_pt 1 _).symm
  exact ⟨x, hx⟩

/-- The place matters: the restriction to the second axis of the inclusion of the vertex
`([0], [1])` of the nerve of the opposite of `Δ²` has no object at all, because the inclusion
of the second axis sends `[k]` to `([1], [k])`, with `[1]` in the first place. -/
theorem isEmpty_of_isDeltaRestriction_ofSimplex_natAddEmb {p : C ⟶ NDelta.{u} 1}
    (h : IsDeltaRestriction (Fin.natAddEmb 1) (Subcomplex.ofSimplex
      (NDelta.pt.{u} (Fin.append (fun _ : Fin 1 => ⦋0⦌) fun _ : Fin 1 => ⦋1⦌))).ι p) :
    IsEmpty (C _⦋0⦌) := by
  obtain ⟨t, sq⟩ := h
  refine ⟨fun x => ?_⟩
  obtain ⟨I, hI⟩ := NDeltaSanity.exists_eq_pt (p.app _ x)
  have hy := vertex_of_mem_ofSimplex_vertex
    (NDelta.pt.{u} (Fin.append (fun _ : Fin 1 => ⦋0⦌) fun _ : Fin 1 => ⦋1⦌))
    (t.app _ x).2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at hy
  have hw := congrArg (fun φ => φ.app (op ⦋0⦌) x) sq.w
  have h1 : NDelta.pt.{u} (Fin.append (fun _ : Fin 1 => ⦋0⦌) fun _ : Fin 1 => ⦋1⦌) =
      NDelta.pt (Function.extend (Fin.natAddEmb 1) I fun _ => ⦋1⦌) :=
    hy.symm.trans (hw.trans ((congrArg ((NDelta.axes.{u} (Fin.natAddEmb 1)).app _) hI).trans
      (axes_app_pt _ I)))
  have h2 := congrFun (NDeltaSanity.pt_injective h1) (Fin.castAdd 1 (0 : Fin 1))
  rw [Fin.append_left, Function.extend_apply'] at h2
  · exact absurd (congrArg SimplexCategory.len h2) (by decide)
  · rintro ⟨i, hi⟩
    have h3 : ((Fin.natAddEmb 1 i : Fin (1 + 1)) : ℕ) = 1 + (i : ℕ) := rfl
    have h4 : ((Fin.castAdd 1 (0 : Fin 1) : Fin (1 + 1)) : ℕ) = 0 := rfl
    have h5 := congrArg Fin.val hi
    omega

/-- Every restriction of the truth values with `N` compatible tensor products to `n` of them
is a `Δⁿ`-monoidal infinity-category whose underlying infinity-category is the poset of truth
values. -/
theorem exists_isThin_of_isDeltaRestriction_deltaProj {σ : Fin n ↪ Fin N} {p : C ⟶ NDelta.{u} n}
    (h : IsDeltaRestriction σ (PropFam.deltaProj.{u} N) p) :
    IsDeltaMonoidal n p ∧ ∃ val : (deltaUnderlying n p : SSet.{u}) _⦋0⦌ → Prop,
      IsThin (deltaUnderlying n p : SSet.{u}) val fun _ => True := by
  refine ⟨isDeltaMonoidal_of_isDeltaRestriction (PropFam.isDeltaMonoidal_deltaProj N) h, ?_⟩
  obtain ⟨t, e, -⟩ := exists_deltaUnderlying_iso_of_isDeltaRestriction h
  exact ⟨_, (PropFam.isThin_fibre (PropFam.isPullback_deltaProj.{u} N)
    (op (DeltaN.corolla.{u} N)) (DeltaN.numCells_corolla.{u} N)).of_iso e⟩

/-- Every tensor product of a restriction of the truth values with `N` compatible tensor
products is disjunction: each underlying monoidal infinity-category of the restriction has
the poset of truth values as underlying infinity-category, and a tensor product of two maps
takes the disjunction of their values. -/
theorem exists_isThin_of_isUnderlyingMonoidal_of_isDeltaRestriction_deltaProj
    {σ : Fin n ↪ Fin N} {p : C ⟶ NDelta.{u} n}
    (h : IsDeltaRestriction σ (PropFam.deltaProj.{u} N) p)
    {k : Fin n} {r : D ⟶ NDelta.{u} 1} (hr : IsUnderlyingMonoidal p k r) :
    ∃ val : (deltaUnderlying 1 r : SSet.{u}) _⦋0⦌ → Prop,
      IsThin (deltaUnderlying 1 r : SSet.{u}) val (fun _ => True) ∧
        ∀ A B G : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r,
          IsBinaryTensor r A B G → ∀ z, val (G.app _ z) ↔ val (A.app _ z) ∨ val (B.app _ z) := by
  obtain ⟨-, t', sq'⟩ := isUnderlyingMonoidal_of_isDeltaRestriction
    (PropFam.isDeltaMonoidal_deltaProj N) h hr
  exact ⟨_, PropFam.isThin_of_isPullback_incl (PropFam.isPullback_deltaProj N) sq',
    fun A B G hG z => PropFam.fibreVal_of_isBinaryTensor_of_isPullback_incl
      (PropFam.isPullback_deltaProj N) sq' hG z⟩

end Models

end DeltaRestrictionSanity

end InfinityCat
