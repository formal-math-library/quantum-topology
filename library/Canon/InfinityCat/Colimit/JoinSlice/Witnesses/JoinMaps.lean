import Canon.AlgebraicTopology.Quasicategory.JoinSlice.Sanity
import Canon.AlgebraicTopology.Quasicategory.Slice.Sanity
import Canon.Lemmas.Quasicategory.SliceUnderApex

/-!
# Maps into a join

For a simplicial set `K` there is at most one map from `(K × Δ[n]) × Δ[1]` to the join `K ⋆ Δ[n]`
that is the projection to `K` at time `0` and the projection to `Δ[n]` at time `1`.  The reason is
that a simplex of the join is determined by its map to `Δ[1]` and its parts in `K` and in `Δ[n]`.

## Main results

* `ComparisonTheorems.ColimitSlice.JoinMaps.exists_desc`: maps out of `K ⋆ Δ[n]`.
* `ComparisonTheorems.ColimitSlice.JoinMaps.simplex_ext`: simplices of `K ⋆ Δ[n]`.
* `ComparisonTheorems.ColimitSlice.JoinMaps.cylinder_hom_ext`: maps from the cylinder to `K ⋆ Δ[n]`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open AugmentedSimplexCategory (inclusion inl' inr' tensorObjOf tensorHomOf inl_comp_tensorHom
  inr_comp_tensorHom)

namespace ComparisonTheorems.ColimitSlice.JoinMaps

/-! ### Operators between joins -/

section Operators

variable {a b p q : SimplexCategory}

/-- Two operators are equal if they have the same values. -/
lemma hom_ext {f g : a ⟶ b} (h : ∀ i, f.toOrderHom i = g.toOrderHom i) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))

/-- Two operators out of a join are equal if they agree on both parts. -/
lemma join_hom_ext {f g : tensorObjOf a b ⟶ p} (hl : inl' a b ≫ f = inl' a b ≫ g)
    (hr : inr' a b ≫ f = inr' a b ≫ g) : f = g :=
  AugmentedSimplexCategory.tensorObj_hom_ext (x := WithInitial.of a) (y := WithInitial.of b)
    (z := WithInitial.of p) f g hl hr

/-- The join of two operators on the left part. -/
lemma inl_tensorHomOf (f : a ⟶ p) (g : b ⟶ q) : inl' a b ≫ tensorHomOf f g = f ≫ inl' p q :=
  inl_comp_tensorHom (x₁ := WithInitial.of a) (y₁ := WithInitial.of p)
    (x₂ := WithInitial.of b) (y₂ := WithInitial.of q) f g

/-- The join of two operators on the right part. -/
lemma inr_tensorHomOf (f : a ⟶ p) (g : b ⟶ q) : inr' a b ≫ tensorHomOf f g = g ≫ inr' p q :=
  inr_comp_tensorHom (x₁ := WithInitial.of a) (y₁ := WithInitial.of p)
    (x₂ := WithInitial.of b) (y₂ := WithInitial.of q) f g

/-- The inclusion of the left part is a monomorphism. -/
lemma inl_cancel {f g : a ⟶ p} (h : f ≫ inl' p q = g ≫ inl' p q) : f = g := by
  refine hom_ext fun i ↦ Fin.ext ?_
  have := congrArg (fun φ : a ⟶ tensorObjOf p q ↦ (φ.toOrderHom i : ℕ)) h
  simpa [AugmentedSimplexCategory.inl'_eval] using this

/-- The inclusion of the right part is a monomorphism. -/
lemma inr_cancel {f g : a ⟶ q} (h : f ≫ inr' p q = g ≫ inr' p q) : f = g := by
  refine hom_ext fun i ↦ Fin.ext ?_
  have := congrArg (fun φ : a ⟶ tensorObjOf p q ↦ (φ.toOrderHom i : ℕ)) h
  simpa [AugmentedSimplexCategory.inr'_eval] using this

/-- The operator `[a] ⋆ [b] ⟶ [1]` that is `0` on `[a]` and `1` on `[b]`. -/
def side (a b : SimplexCategory) : tensorObjOf a b ⟶ ⦋1⦌ :=
  tensorHomOf (SimplexCategory.const a ⦋0⦌ 0) (SimplexCategory.const b ⦋0⦌ 0)

/-- The operator `side p q` is `0` on `[p]`. -/
lemma comp_inl_side (f : a ⟶ p) (i : Fin (a.len + 1)) :
    ((f ≫ inl' p q) ≫ side p q).toOrderHom i = 0 := by
  rw [Category.assoc, side, inl_tensorHomOf]
  rfl

/-- The operator `side p q` is `1` on `[q]`. -/
lemma comp_inr_side (f : a ⟶ q) (i : Fin (a.len + 1)) :
    ((f ≫ inr' p q) ≫ side p q).toOrderHom i = 1 := by
  rw [Category.assoc, side, inr_tensorHomOf]
  rfl

/-- The operators `side a b` are natural. -/
lemma tensorHomOf_side (f : a ⟶ p) (g : b ⟶ q) : tensorHomOf f g ≫ side p q = side a b := by
  apply join_hom_ext
  · rw [← Category.assoc, inl_tensorHomOf, ← Category.id_comp (inl' a b)]
    exact hom_ext fun i ↦ (comp_inl_side f i).trans (comp_inl_side (𝟙 a) i).symm
  · rw [← Category.assoc, inr_tensorHomOf, ← Category.id_comp (inr' a b)]
    exact hom_ext fun i ↦ (comp_inr_side g i).trans (comp_inr_side (𝟙 b) i).symm

/-- A vertex of a join lies in the left part or in the right part. -/
lemma eq_inl_or_eq_inr (i : Fin ((tensorObjOf p q).len + 1)) :
    (∃ h : (i : ℕ) < p.len + 1, (inl' p q).toOrderHom ⟨i, h⟩ = i) ∨
      ∃ h : (i : ℕ) - (p.len + 1) < q.len + 1,
        (inr' p q).toOrderHom ⟨i - (p.len + 1), h⟩ = i := by
  have hi : (i : ℕ) < p.len + q.len + 1 + 1 := i.isLt
  by_cases h : (i : ℕ) < p.len + 1
  · refine Or.inl ⟨h, ?_⟩
    rw [AugmentedSimplexCategory.inl'_eval]
    rfl
  · refine Or.inr ⟨by omega, ?_⟩
    rw [AugmentedSimplexCategory.inr'_eval]
    ext
    simp only [Fin.val_cast, Fin.val_natAdd]
    omega

/-- An operator into a join with values on the left factors through the left part. -/
lemma exists_comp_inl (f : a ⟶ tensorObjOf p q) (hf : ∀ i, (f ≫ side p q).toOrderHom i = 0) :
    ∃ g : a ⟶ p, g ≫ inl' p q = f := by
  have key (i) : ∃ h, (inl' p q).toOrderHom ⟨f.toOrderHom i, h⟩ = f.toOrderHom i :=
    (eq_inl_or_eq_inr (f.toOrderHom i)).resolve_right fun ⟨h, hi⟩ ↦ by
      have := (congrArg (side p q).toOrderHom hi).symm.trans
        (comp_inr_side (𝟙 q) ⟨f.toOrderHom i - (p.len + 1), h⟩)
      exact absurd ((hf i).symm.trans this) (by decide)
  exact ⟨SimplexCategory.mkHom ⟨fun i ↦ ⟨f.toOrderHom i, (key i).choose⟩,
    fun _ _ h ↦ f.toOrderHom.monotone h⟩, hom_ext fun i ↦ (key i).choose_spec⟩

/-- An operator into a join with values on the right factors through the right part. -/
lemma exists_comp_inr (f : a ⟶ tensorObjOf p q) (hf : ∀ i, (f ≫ side p q).toOrderHom i = 1) :
    ∃ g : a ⟶ q, g ≫ inr' p q = f := by
  have key (i) : ∃ h, (inr' p q).toOrderHom ⟨f.toOrderHom i - (p.len + 1), h⟩ =
      f.toOrderHom i :=
    (eq_inl_or_eq_inr (f.toOrderHom i)).resolve_left fun ⟨h, hi⟩ ↦ by
      have := (congrArg (side p q).toOrderHom hi).symm.trans
        (comp_inl_side (𝟙 p) ⟨f.toOrderHom i, h⟩)
      exact absurd ((hf i).symm.trans this) (by decide)
  exact ⟨SimplexCategory.mkHom ⟨fun i ↦ ⟨f.toOrderHom i - (p.len + 1), (key i).choose⟩,
    fun _ _ h ↦ Nat.sub_le_sub_right (f.toOrderHom.monotone h) _⟩,
    hom_ext fun i ↦ (key i).choose_spec⟩

/-- An operator to `[1]` that takes both values is `side a b` for some `a` and `b`. -/
lemma exists_eq_side {m : ℕ} (t : (⦋m⦌ : SimplexCategory) ⟶ ⦋1⦌)
    (h₀ : ¬ ∀ i, t.toOrderHom i = 1) (h₁ : ¬ ∀ i, t.toOrderHom i = 0) :
    ∃ (k l : ℕ) (h : m = k + l + 1), t = eqToHom (congrArg _ h) ≫ side ⦋k⦌ ⦋l⦌ := by
  have two : ∀ v : Fin 2, (v ≠ 1 → v = 0) ∧ (v ≠ 0 → v = 1) := by decide
  obtain ⟨k, hk, hm⟩ : ∃ k, (∀ i, t.toOrderHom i = 0 ↔ (i : ℕ) ≤ k) ∧ k < m := by
    obtain ⟨i, hi, hmax⟩ := (Set.toFinite {i | t.toOrderHom i = 0}).exists_maximal
      ((not_forall.1 h₀).imp fun i hi ↦ (two _).1 hi)
    have key (j) : t.toOrderHom j = 0 ↔ (j : ℕ) ≤ i :=
      ⟨fun hj ↦ (le_total j i).elim id fun h ↦ hmax hj h,
        fun hj ↦ le_antisymm (hi ▸ t.toOrderHom.monotone hj) (Fin.zero_le _)⟩
    obtain ⟨j, hj⟩ := not_forall.1 h₁
    have : (j : ℕ) < m + 1 := j.isLt
    rw [key] at hj
    exact ⟨i, key, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, m = k + l + 1 := ⟨m - (k + 1), by omega⟩
  refine ⟨k, l, rfl, Eq.trans ?_ (Category.id_comp _).symm⟩
  refine join_hom_ext (a := ⦋k⦌) (b := ⦋l⦌) (hom_ext fun i ↦ ?_) (hom_ext fun i ↦ ?_)
  · refine ((hk _).2 ?_).trans (comp_inl_side (𝟙 ⦋k⦌) i).symm
    rw [AugmentedSimplexCategory.inl'_eval]
    exact Nat.lt_succ_iff.1 i.isLt
  · refine ((two _).2 fun h ↦ ?_).trans (comp_inr_side (𝟙 ⦋l⦌) i).symm
    have := (hk ((inr' ⦋k⦌ ⦋l⦌).toOrderHom i)).1 h
    rw [AugmentedSimplexCategory.inr'_eval] at this
    simp only [Fin.val_cast, Fin.val_natAdd, SimplexCategory.len_mk] at this
    omega

end Operators

variable {K C : SSet.{u}} {n : SimplexCategory}

/-! ### Maps out of a join -/

/-- A natural family of simplices of `C` on the joins `[a] ⋆ [n]`, one for every `a`-simplex of `K`,
that restrict to one simplex on `[n]` gives a map `K ⋆ Δ[n] ⟶ C`. -/
theorem exists_desc (F : ∀ a : SimplexCategory, K.obj (op a) → C.obj (op (tensorObjOf a n)))
    (hF : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (x : K.obj (op b)),
      F a (K.map θ.op x) = C.map (tensorHomOf θ (𝟙 n)).op (F b x))
    (c : C.obj (op n)) (hc : ∀ (a : SimplexCategory) (x : K.obj (op a)),
      C.map (inr' a n).op (F a x) = c) :
    ∃ g : join.obj (K, SSet.stdSimplex.obj n) ⟶ C,
      (∀ (a : SimplexCategory) (x : K.obj (op a)),
        ((joinInl K).app (SSet.stdSimplex.obj n) ≫ g).app (op a) x = C.map (inl' a n).op (F a x)) ∧
      (joinInr (SSet.stdSimplex.obj n)).app K ≫ g = SSet.yonedaEquiv.symm c := by
  let p : K ⟶ C :=
    { app a := ↾fun x ↦ C.map (inl' a.unop n).op (F a.unop x)
      naturality a b θ := by
        ext x
        refine (congrArg (C.map (inl' b.unop n).op) (hF θ.unop x)).trans ?_
        refine (Functor.map_comp_apply C _ _ _).symm.trans
          (Eq.trans ?_ (Functor.map_comp_apply C _ _ _))
        exact congrArg (fun φ ↦ C.map (Quiver.Hom.op φ) (F a.unop x))
          (inl_tensorHomOf θ.unop (𝟙 n)) }
  let η : (sliceUnder p).obj (op n) :=
    ⟨{ app b := ↾fun x ↦ (match b, x with
          | ⟨.star⟩, _ => c
          | ⟨.of a⟩, x => F a x)
       naturality := by
         rintro ⟨b | b⟩ ⟨b' | b'⟩ f <;> ext x
         · exact hF (WithInitial.down f.unop) x
         · exact (hc b x).symm
         · exact (show PEmpty from f.unop).elim
         · exact (Functor.map_id_apply C (op n) _).symm }, by
      rintro ⟨b | b⟩ x
      · rfl
      · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _⟩
  obtain ⟨⟨g, hg⟩, h⟩ := (JoinSliceSanity.cosliceEquivSliceUnder p n).surjective η
  refine ⟨g, fun a x ↦ congrArg (fun φ ↦ φ.app (op a) x) hg, ?_⟩
  rw [Equiv.eq_symm_apply]
  exact congrArg ((sliceUnder.apexMap p).app (op n)) h

/-- The inclusion of `K` in the join `K ⋆ Δ[n]` is injective. -/
lemma joinInl_injective (K : SSet.{u}) (n a : SimplexCategory) :
    Function.Injective (((joinInl K).app (SSet.stdSimplex.obj n)).app (op a)) := fun x x' h ↦ by
  -- the simplices of `C` are the families of sets of simplices of `K`
  let C : SSet.{u} :=
    { obj m := ∀ k : SimplexCategory, (k ⟶ m.unop) → Set (K.obj (op k))
      map θ := ↾fun S k ψ ↦ S k (ψ ≫ θ.unop) }
  obtain ⟨g, hg, -⟩ := exists_desc (C := C) (n := n)
    (fun a x k ψ ↦ {w | ∃ φ : k ⟶ a, φ ≫ inl' a n = ψ ∧ K.map φ.op x = w})
    (fun {a b} θ x ↦ by
      funext k ψ
      ext w
      change (∃ φ : k ⟶ a, φ ≫ inl' a n = ψ ∧ K.map φ.op (K.map θ.op x) = w) ↔
        ∃ φ : k ⟶ b, φ ≫ inl' b n = ψ ≫ tensorHomOf θ (𝟙 n) ∧ K.map φ.op x = w
      constructor
      · rintro ⟨φ, rfl, rfl⟩
        exact ⟨φ ≫ θ, by rw [Category.assoc, Category.assoc, inl_tensorHomOf],
          Functor.map_comp_apply K θ.op φ.op x⟩
      · rintro ⟨φ, h, rfl⟩
        obtain ⟨φ', rfl⟩ := exists_comp_inl ψ fun i ↦ by
          rw [← tensorHomOf_side θ (𝟙 n), ← Category.assoc, ← h]
          exact comp_inl_side φ i
        rw [Category.assoc, inl_tensorHomOf, ← Category.assoc] at h
        exact ⟨φ', rfl, inl_cancel h ▸ (Functor.map_comp_apply K θ.op φ'.op x).symm⟩)
    (fun _ _ ↦ ∅) (fun a x ↦ by
      funext k ψ
      refine Set.eq_empty_of_forall_notMem fun w ⟨φ, h, _⟩ ↦ ?_
      have := (comp_inl_side φ 0).symm.trans
        ((congrArg (fun χ ↦ (χ ≫ side a n).toOrderHom 0) h).trans (comp_inr_side ψ 0))
      exact absurd this (by decide))
  have h' := (hg a x).symm.trans ((congrArg (g.app (op a)) h).trans (hg a x'))
  obtain ⟨φ, hφ, rfl⟩ : ∃ φ : a ⟶ a, φ ≫ inl' a n = 𝟙 a ≫ inl' a n ∧ K.map φ.op x' = x :=
    (congrFun (congrFun h' a) (𝟙 a)).subset ⟨𝟙 a, rfl, K.map_id_apply _ x⟩
  exact inl_cancel hφ ▸ K.map_id_apply _ x'

/-- The inclusion of `Δ[n]` in the join `K ⋆ Δ[n]` is injective. -/
lemma joinInr_injective (K : SSet.{u}) (n a : SimplexCategory) :
    Function.Injective (((joinInr (SSet.stdSimplex.obj n)).app K).app (op a)) := fun y y' h ↦ by
  obtain ⟨g, -, hg⟩ := exists_desc (K := K) (C := SSet.stdSimplex.obj (tensorObjOf ⦋0⦌ n)) (n := n)
    (fun a _ ↦ SSet.stdSimplex.objEquiv.symm (tensorHomOf (SimplexCategory.const a ⦋0⦌ 0) (𝟙 n)))
    (fun {a b} θ _ ↦ by
      refine SSet.stdSimplex.objEquiv.injective ?_
      change tensorHomOf (SimplexCategory.const a ⦋0⦌ 0) (𝟙 n) =
        tensorHomOf θ (𝟙 n) ≫ tensorHomOf (SimplexCategory.const b ⦋0⦌ 0) (𝟙 n)
      apply join_hom_ext
      · rw [inl_tensorHomOf, ← Category.assoc, inl_tensorHomOf, Category.assoc, inl_tensorHomOf]
        rfl
      · rw [inr_tensorHomOf, ← Category.assoc, inr_tensorHomOf, Category.assoc, inr_tensorHomOf,
          Category.id_comp (𝟙 n ≫ _)])
    (SSet.stdSimplex.objEquiv.symm (inr' ⦋0⦌ n)) fun a _ ↦ SSet.stdSimplex.objEquiv.injective
      ((inr_tensorHomOf _ (𝟙 n)).trans (Category.id_comp _))
  refine SSet.stdSimplex.objEquiv.injective (inr_cancel (p := ⦋0⦌)
    (SSet.stdSimplex.objEquiv.symm.injective ?_))
  exact (congrArg (fun φ ↦ φ.app (op a) y) hg).symm.trans ((congrArg (g.app (op a)) h).trans
    (congrArg (fun φ ↦ φ.app (op a) y') hg))

/-! ### Simplices of a join -/

/-- A simplicial set, trivially augmented, as a presheaf on `Δ₊`. -/
noncomputable abbrev augmented (X : SSet.{u}) : AugmentedSimplexCategoryᵒᵖ ⥤ Type u :=
  AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse.obj
    ((SimplicialObject.trivAugmentation _).obj X)

variable {L : SSet.{u}} {a b m : SimplexCategory}

/-- The simplex `σ ⋆ τ` of the join `K ⋆ L` for a simplex `σ` of `K` and a simplex `τ` of `L`. -/
noncomputable def joinSimplex (σ : K.obj (op a)) (τ : L.obj (op b)) :
    (join.obj (K, L)).obj (op (tensorObjOf a b)) :=
  Augmented.presheafJoinι (augmented K) (augmented L) (op (WithInitial.of a))
    (op (WithInitial.of b)) (σ, τ)

/-- The operator to `[1]` of a simplex of the join `K ⋆ L` that is `0` on the part in `K` and `1` on
the part in `L`. -/
noncomputable def sideOf (s : (join.obj (K, L)).obj (op m)) : m ⟶ ⦋1⦌ :=
  joinSideEval (augmented K) (augmented L) m s

/-- The part of `σ ⋆ τ` in `K` is `σ`. -/
lemma map_inl_joinSimplex (σ : K.obj (op a)) (τ : L.obj (op b)) :
    (join.obj (K, L)).map (inl' a b).op (joinSimplex σ τ) = ((joinInl K).app L).app (op a) σ := by
  have h := Augmented.presheafJoinι_naturality (augmented K) (augmented L)
    (a := op (WithInitial.of a)) (b := op (WithInitial.of b)) (𝟙 _)
      (WithInitial.starInitial.to (WithInitial.of b)).op σ τ
  refine Eq.trans (congrArg (fun φ : op (WithInitial.of (tensorObjOf a b)) ⟶ op (WithInitial.of a) ↦
    (Augmented.presheafJoin.obj (augmented K, augmented L)).map φ (joinSimplex σ τ))
      (congrArg Quiver.Hom.op (Category.id_comp _).symm)) (h.symm.trans ?_)
  exact congrArg (fun z ↦ Augmented.presheafJoinι (augmented K) (augmented L) _ _ z)
    (Prod.ext (by exact Functor.map_id_apply (augmented K) (op (WithInitial.of a)) σ)
      (Subsingleton.elim (α := ⊤_ (Type u)) _ _))

/-- The part of `σ ⋆ τ` in `L` is `τ`. -/
lemma map_inr_joinSimplex (σ : K.obj (op a)) (τ : L.obj (op b)) :
    (join.obj (K, L)).map (inr' a b).op (joinSimplex σ τ) = ((joinInr L).app K).app (op b) τ := by
  have h := Augmented.presheafJoinι_naturality (augmented K) (augmented L)
    (a := op (WithInitial.of a)) (b := op (WithInitial.of b))
      (WithInitial.starInitial.to (WithInitial.of a)).op (𝟙 _) σ τ
  refine Eq.trans (congrArg (fun φ : op (WithInitial.of (tensorObjOf a b)) ⟶ op (WithInitial.of b) ↦
    (Augmented.presheafJoin.obj (augmented K, augmented L)).map φ (joinSimplex σ τ))
      (congrArg Quiver.Hom.op (Category.id_comp _).symm)) (h.symm.trans ?_)
  exact congrArg (fun z ↦ Augmented.presheafJoinι (augmented K) (augmented L) _ _ z)
    (Prod.ext (Subsingleton.elim (α := ⊤_ (Type u)) _ _)
      (by exact Functor.map_id_apply (augmented L) (op (WithInitial.of b)) τ))

/-- A simplex of `K ⋆ L` over `side a b` is the join of an `a`-simplex of `K` and a `b`-simplex of
`L`. -/
lemma exists_eq_joinSimplex (s : (join.obj (K, L)).obj (op (tensorObjOf a b)))
    (hs : sideOf s = side a b) :
    ∃ (σ : K.obj (op a)) (τ : L.obj (op b)), joinSimplex σ τ = s := by
  obtain ⟨j, ⟨x, y⟩, rfl⟩ := Limits.Types.jointly_surjective_of_isColimit
    (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _
      ((Functor.lanUnit (tensor AugmentedSimplexCategoryᵒᵖ)).app
        ((externalProductBifunctor _ _ _).obj (augmented K, augmented L)))
          (op (WithInitial.of (tensorObjOf a b)))) s
  obtain ⟨⟨⟨c⟩, ⟨d⟩⟩, _, f⟩ := j
  have hf : f.unop ≫ (augmentedToZero c ⊗ₘ augmentedToZero d) = side a b :=
    (congrArg ULift.down ((NatTrans.naturality_apply (joinSideMap _ _) f _).trans
      (congrArg (fun t ↦ joinSideTarget.map f t)
        (joinSideMap_presheafJoinι (augmented K) (augmented L) _ _ x y)))).symm.trans hs
  obtain p | _ := c <;> obtain q | _ := d
  · obtain ⟨g, hg⟩ := exists_comp_inl (inl' a b ≫ f.unop) fun i ↦
      (congrArg (fun φ : tensorObjOf a b ⟶ ⦋1⦌ ↦ (inl' a b ≫ φ).toOrderHom i) hf).trans
        (comp_inl_side (𝟙 a) i)
    obtain ⟨h, hh⟩ := exists_comp_inr (inr' a b ≫ f.unop) fun i ↦
      (congrArg (fun φ : tensorObjOf a b ⟶ ⦋1⦌ ↦ (inr' a b ≫ φ).toOrderHom i) hf).trans
        (comp_inr_side (𝟙 b) i)
    have e : tensorHomOf g h = f.unop :=
      join_hom_ext ((inl_tensorHomOf g h).trans hg) ((inr_tensorHomOf g h).trans hh)
    refine ⟨K.map g.op x, L.map h.op y, ?_⟩
    refine (Augmented.presheafJoinι_naturality (augmented K) (augmented L)
      (a := op (WithInitial.of p)) (a' := op (WithInitial.of a)) (b := op (WithInitial.of q))
        (b' := op (WithInitial.of b)) (Quiver.Hom.op g) (Quiver.Hom.op h) x y).trans ?_
    exact congrArg (fun φ ↦ (Augmented.presheafJoin.obj (augmented K, augmented L)).map φ _)
      (Quiver.Hom.unop_inj e)
  · have := congrArg (fun φ : tensorObjOf a b ⟶ ⦋1⦌ ↦ (inr' a b ≫ φ).toOrderHom 0) hf
    exact absurd (show (0 : Fin 2) = 1 from Eq.trans this (comp_inr_side (𝟙 b) 0)) (by decide)
  · have := congrArg (fun φ : tensorObjOf a b ⟶ ⦋1⦌ ↦ (inl' a b ≫ φ).toOrderHom 0) hf
    exact absurd (show (1 : Fin 2) = 0 from Eq.trans this (comp_inl_side (𝟙 a) 0)) (by decide)
  · exact f.unop.elim

/-- Two simplices of the join `K ⋆ Δ[n]` over the same operator to `[1]` are equal if they have the
same parts in `K` and in `Δ[n]`. -/
theorem simplex_ext {s s' : (join.obj (K, SSet.stdSimplex.obj n)).obj (op m)} {t : m ⟶ ⦋1⦌}
    (hs : sideOf s = t) (hs' : sideOf s' = t)
    (h : ∀ {k : SimplexCategory} (θ : k ⟶ m),
      ((∀ i, (θ ≫ t).toOrderHom i = 0) ∨ ∀ i, (θ ≫ t).toOrderHom i = 1) →
        (join.obj (K, SSet.stdSimplex.obj n)).map θ.op s =
          (join.obj (K, SSet.stdSimplex.obj n)).map θ.op s') : s = s' := by
  have h' (ht : (∀ i, t.toOrderHom i = 0) ∨ ∀ i, t.toOrderHom i = 1) : s = s' := by
    have := h (𝟙 m) (by rwa [Category.id_comp])
    rwa [op_id, Functor.map_id_apply, Functor.map_id_apply] at this
  by_cases h₀ : ∀ i, t.toOrderHom i = 1
  · exact h' (Or.inr h₀)
  by_cases h₁ : ∀ i, t.toOrderHom i = 0
  · exact h' (Or.inl h₁)
  induction m using SimplexCategory.rec with | _ m
  obtain ⟨k, l, rfl, ht⟩ := exists_eq_side t h₀ h₁
  obtain rfl : t = side ⦋k⦌ ⦋l⦌ := ht.trans (Category.id_comp _)
  obtain ⟨σ, τ, rfl⟩ := exists_eq_joinSimplex (a := ⦋k⦌) (b := ⦋l⦌) s hs
  obtain ⟨σ', τ', rfl⟩ := exists_eq_joinSimplex (a := ⦋k⦌) (b := ⦋l⦌) s' hs'
  obtain rfl : σ = σ' := joinInl_injective K n _ ((map_inl_joinSimplex σ τ).symm.trans
    ((h _ (Or.inl (comp_inl_side (𝟙 ⦋k⦌)))).trans (map_inl_joinSimplex σ' τ')))
  obtain rfl : τ = τ' := joinInr_injective K n _ ((map_inr_joinSimplex σ τ).symm.trans
    ((h _ (Or.inr (comp_inr_side (𝟙 ⦋l⦌)))).trans (map_inr_joinSimplex σ τ')))
  rfl

/-! ### Maps from a cylinder to a join -/

/-- A simplex of a cylinder at time `0`. -/
lemma eq_ι₀_app (z : (K ⊗ Δ[1]).obj (op m))
    (hz : ∀ i, (SSet.stdSimplex.objEquiv z.2).toOrderHom i = 0) : z = ι₀.app (op m) z.1 :=
  Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (hom_ext hz))

/-- A simplex of a cylinder at time `1`. -/
lemma eq_ι₁_app (z : (K ⊗ Δ[1]).obj (op m))
    (hz : ∀ i, (SSet.stdSimplex.objEquiv z.2).toOrderHom i = 1) : z = ι₁.app (op m) z.1 :=
  Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (hom_ext hz))

variable {ν ν' : (K ⊗ SSet.stdSimplex.obj n) ⊗ Δ[1] ⟶ join.obj (K, SSet.stdSimplex.obj n)}

/-- A map from the cylinder on `K × Δ[n]` to `K ⋆ Δ[n]` that is the projection to `K` at time `0`
and the projection to `Δ[n]` at time `1` is compatible with the maps to `Δ[1]`. -/
lemma sideOf_app (h₀ : ι₀ ≫ ν = fst K _ ≫ (joinInl K).app _)
    (h₁ : ι₁ ≫ ν = snd K _ ≫ (joinInr _).app K)
    (z : ((K ⊗ SSet.stdSimplex.obj n) ⊗ Δ[1]).obj (op m)) :
    sideOf (ν.app (op m) z) = SSet.stdSimplex.objEquiv z.2 := by
  refine hom_ext fun i ↦ ?_
  let θ : ⦋0⦌ ⟶ m := SimplexCategory.const ⦋0⦌ m i
  let w := ((K ⊗ SSet.stdSimplex.obj n) ⊗ Δ[1]).map θ.op z
  have h : sideOf (ν.app (op ⦋0⦌) w) = θ ≫ sideOf (ν.app (op m) z) :=
    (congrArg sideOf (NatTrans.naturality_apply ν θ.op z)).trans (joinSideEval_map _ _ θ _)
  refine (congrArg (fun φ ↦ φ.toOrderHom 0) h).symm.trans ?_
  by_cases hi : (SSet.stdSimplex.objEquiv z.2).toOrderHom i = 0
  · rw [hi, eq_ι₀_app w fun _ ↦ hi]
    exact (congrArg (fun t ↦ (sideOf (t.app (op ⦋0⦌) w.1)).toOrderHom 0) h₀).trans
      (congrArg (fun g ↦ g.toOrderHom 0) (joinSideEval_ιl (augmented K)
        (augmented (SSet.stdSimplex.obj n)) ⦋0⦌ w.1.1 (Limits.Types.terminalIso.inv PUnit.unit)))
  · replace hi := (by decide : ∀ v : Fin 2, v ≠ 0 → v = 1) _ hi
    rw [hi, eq_ι₁_app w fun _ ↦ hi]
    exact (congrArg (fun t ↦ (sideOf (t.app (op ⦋0⦌) w.1)).toOrderHom 0) h₁).trans
      (congrArg (fun g ↦ g.toOrderHom 0) (joinSideEval_ιr (augmented K)
        (augmented (SSet.stdSimplex.obj n)) ⦋0⦌ (Limits.Types.terminalIso.inv PUnit.unit) w.1.2))

/-- There is at most one map from the cylinder on `K × Δ[n]` to `K ⋆ Δ[n]` that is the projection to
`K` at time `0` and the projection to `Δ[n]` at time `1`. -/
theorem cylinder_hom_ext (h₀ : ι₀ ≫ ν = fst K _ ≫ (joinInl K).app _)
    (h₁ : ι₁ ≫ ν = snd K _ ≫ (joinInr _).app K) (h₀' : ι₀ ≫ ν' = fst K _ ≫ (joinInl K).app _)
    (h₁' : ι₁ ≫ ν' = snd K _ ≫ (joinInr _).app K) : ν = ν' := by
  ext ⟨m⟩ z
  refine simplex_ext (sideOf_app h₀ h₁ z) (sideOf_app h₀' h₁' z) fun {k} θ hθ ↦ ?_
  refine (NatTrans.naturality_apply ν θ.op z).symm.trans
    (Eq.trans ?_ (NatTrans.naturality_apply ν' θ.op z))
  let w := ((K ⊗ SSet.stdSimplex.obj n) ⊗ Δ[1]).map θ.op z
  change ν.app (op k) w = ν'.app (op k) w
  obtain hθ | hθ := hθ
  · refine (congrArg (ν.app (op k)) (eq_ι₀_app w hθ)).trans
      (Eq.trans ?_ (congrArg (ν'.app (op k)) (eq_ι₀_app w hθ)).symm)
    exact congrArg (fun t ↦ t.app (op k) w.1) (h₀.trans h₀'.symm)
  · refine (congrArg (ν.app (op k)) (eq_ι₁_app w hθ)).trans
      (Eq.trans ?_ (congrArg (ν'.app (op k)) (eq_ι₁_app w hθ)).symm)
    exact congrArg (fun t ↦ t.app (op k) w.1) (h₁.trans h₁'.symm)

end ComparisonTheorems.ColimitSlice.JoinMaps
