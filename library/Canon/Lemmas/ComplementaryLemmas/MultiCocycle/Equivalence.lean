import Canon.Lemmas.ComplementaryLemmas.MultiCocycle.Basic
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.Layers
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.GraphFibration
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.MooreOfHomotopy
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.SSet.CofreeCochains

/-!
# Cocycles in several pairs of vertices and ordinary cocycles

The map from the `n`-fold cocycles to the ordinary `n`-cocycles is a homotopy equivalence.  Families
of `n`-fold cocycles indexed by the vertices form a contractible simplicial abelian group, whose
quotient by the constant families is the group of `(n + 1)`-fold cocycles; in the same way the
`(n + 1)`-cocycles are the quotient of the cochains by the `n`-cocycles.  So the claim follows by
induction on `n`.

## Main results

* `ComplementaryLemmas.isMooreEquivalence_quotient`: a Moore equivalence of subgroups of groups without
  homotopy gives one of the quotients.
* `ComplementaryLemmas.MultiCocycle.exists_homotopyInverse`: the map to the ordinary cocycles has a
  homotopy inverse.
-/

universe u

open CategoryTheory DerivedGeometry Function MonoidalCategory CartesianMonoidalCategory Simplicial

namespace ComplementaryLemmas

section Quotient

variable {A A' A'' B B' B'' : SimplicialObject AddCommGrpCat.{u}}

/-- In exact sequences whose middle terms have no homotopy, a Moore equivalence of the first terms
gives one of the last terms. -/
theorem isMooreEquivalence_quotient {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''}
    (ιA : A' ⟶ A) (πA : A ⟶ A'') (ιB : B' ⟶ B) (πB : B ⟶ B'')
    (hιA : ∀ d, Injective (ιA.app d)) (hιB : ∀ d, Injective (ιB.app d))
    (hπA : ∀ d, Surjective (πA.app d)) (hπB : ∀ d, Surjective (πB.app d))
    (hA : ∀ d (a : A.obj d), πA.app d a = 0 ↔ ∃ a', ιA.app d a' = a)
    (hB : ∀ d (b : B.obj d), πB.app d b = 0 ↔ ∃ b', ιB.app d b' = b)
    (hι : f' ≫ ιB = ιA ≫ f) (hπ : f ≫ πB = πA ≫ f'')
    (hA₀ : ∀ ⦃n : ℕ⦄ ⦃a : A _⦋n⦌⦄, HasNoFaces a → IsMooreNull a)
    (hB₀ : ∀ ⦃n : ℕ⦄ ⦃b : B _⦋n⦌⦄, HasNoFaces b → IsMooreNull b)
    (hf' : IsMooreEquivalence f') : IsMooreEquivalence f'' := by
  have hι' : ∀ {d} (a' : A'.obj d), ιB.app d (f'.app d a') = f.app d (ιA.app d a') := app_app_eq hι
  have hπ' : ∀ {d} (a : A.obj d), πB.app d (f.app d a) = f''.app d (πA.app d a) := app_app_eq hπ
  refine ⟨fun n a ha hfa => ?_, fun n b hb => ?_⟩
  · cases n with
    | zero =>
      obtain ⟨a, rfl⟩ := hπA _ a
      exact (hA₀ (a := a) trivial).map πA
    | succ m =>
      obtain ⟨X, rfl, hX⟩ := exists_preimage_horn πA 0 (hπA _) fun j _ => ha j
      obtain ⟨x, hx⟩ := (hA _ (A.δ 0 X)).1 (by rw [app_δ_apply]; exact ha 0)
      obtain ⟨W'', hW₀'', hW''⟩ := hfa
      obtain ⟨W, rfl, hW⟩ := exists_preimage_horn πB 0 (hπB _) hW''
      obtain ⟨z, hz⟩ := (hB _ (f.app _ X - B.δ 0 W)).1 (by
        rw [map_sub, hπ', app_δ_apply, hW₀'', sub_self])
      have hzface : ∀ j : Fin (m + 2), B.δ j (f.app _ X - B.δ 0 W) =
          if j = 0 then ιB.app _ (f'.app _ x) else 0 := fun j => by
        have hW' := hasNoFaces_δ_zero hW j
        rw [map_sub, hW', sub_zero, ← app_δ_apply]
        split_ifs with hj
        · rw [hj, hι', hx]
        · rw [hX j hj, map_zero]
      obtain ⟨v, hv₀, hv⟩ := hf'.injective x
        (HasNoFaces.of_map hιA (hx.symm ▸ hasNoFaces_δ_zero hX))
        ⟨z, hιB _ (by rw [app_δ_apply, hz, hzface, if_pos rfl]),
          fun j hj => hιB _ (by rw [app_δ_apply, hz, hzface, if_neg hj, map_zero])⟩
      have h : HasNoFaces (X - ιA.app _ v) := fun (j : Fin (m + 2)) => by
        rw [map_sub, ← app_δ_apply]
        by_cases hj : j = 0
        · rw [hj, hv₀, hx, sub_self]
        · rw [hv j hj, hX j hj, map_zero, sub_zero]
      have h' := (hA₀ h).map πA
      rwa [map_sub, (hA _ (ιA.app _ v)).2 ⟨v, rfl⟩, sub_zero] at h'
  · cases n with
    | zero =>
      obtain ⟨b, rfl⟩ := hπB _ b
      exact ⟨0, trivial, by rw [map_zero, sub_zero]; exact (hB₀ (b := b) trivial).map πB⟩
    | succ m =>
      obtain ⟨Y, rfl, hY⟩ := exists_preimage_horn πB 0 (hπB _) fun j _ => hb j
      obtain ⟨y, hy⟩ := (hB _ (B.δ 0 Y)).1 (by rw [app_δ_apply]; exact hb 0)
      obtain ⟨x, hx, v, hv₀, hv⟩ := hf'.surjective y
        (HasNoFaces.of_map hιB (hy.symm ▸ hasNoFaces_δ_zero hY))
      obtain ⟨X, hX₀, hX⟩ := hA₀ (hx.map ιA)
      refine ⟨πA.app _ X, fun (j : Fin (m + 2)) => ?_, ?_⟩
      · rw [← app_δ_apply]
        by_cases hj : j = 0
        · rw [hj, hX₀, (hA _ _).2 ⟨x, rfl⟩]
        · rw [hX j hj, map_zero]
      · have h : HasNoFaces (Y - f.app _ X - ιB.app _ v) := fun (j : Fin (m + 2)) => by
          rw [map_sub, map_sub, ← app_δ_apply, ← app_δ_apply]
          by_cases hj : j = 0
          · rw [hj, hv₀, hX₀, map_sub, hy, hι', sub_self]
          · rw [hv j hj, hX j hj, hY j hj, map_zero, map_zero, sub_zero, sub_zero]
        have h' := (hB₀ h).map πB
        rwa [map_sub, (hB _ (ιB.app _ v)).2 ⟨v, rfl⟩, sub_zero, map_sub, hπ'] at h'

end Quotient

section Groups

/-- A simplicial set whose simplices form abelian groups, as a simplicial abelian group. -/
def groupOf (X : SSet.{u}) [∀ k, AddCommGroup (X.obj k)]
    (hX : ∀ ⦃k l : SimplexCategoryᵒᵖ⦄ (θ : k ⟶ l) (x y : X.obj k),
      X.map θ (x + y) = X.map θ x + X.map θ y) : SimplicialObject AddCommGrpCat.{u} where
  obj k := .of (X.obj k)
  map θ := AddCommGrpCat.ofHom (AddMonoidHom.mk' (X.map θ) (hX θ))
  map_id k := AddCommGrpCat.hom_ext (AddMonoidHom.ext (Functor.map_id_apply X k))
  map_comp θ θ' := AddCommGrpCat.hom_ext (AddMonoidHom.ext (Functor.map_comp_apply X θ θ'))

variable {X Y : SSet.{u}} [∀ k, AddCommGroup (X.obj k)] [∀ k, AddCommGroup (Y.obj k)]
  {hX : ∀ ⦃k l : SimplexCategoryᵒᵖ⦄ (θ : k ⟶ l) (x y : X.obj k),
    X.map θ (x + y) = X.map θ x + X.map θ y}
  {hY : ∀ ⦃k l : SimplexCategoryᵒᵖ⦄ (θ : k ⟶ l) (x y : Y.obj k),
    Y.map θ (x + y) = Y.map θ x + Y.map θ y}

/-- An additive map of simplicial sets as a map of simplicial abelian groups. -/
def groupOfMap (f : X ⟶ Y) (hf : ∀ k (x y : X.obj k), f.app k (x + y) = f.app k x + f.app k y) :
    groupOf X hX ⟶ groupOf Y hY where
  app k := AddCommGrpCat.ofHom (AddMonoidHom.mk' (f.app k) (hf k))
  naturality _ _ θ := AddCommGrpCat.hom_ext (AddMonoidHom.ext (NatTrans.naturality_apply f θ))

/-- A simplicial abelian group that contracts to a point has no homotopy. -/
theorem isMooreNull_of_contraction {b : 𝟙_ SSet.{u} ⟶ X} (H : X ⊗ Δ[1] ⟶ X)
    (h₀ : SSet.ι₀ ≫ H = toUnit X ≫ b) (h₁ : SSet.ι₁ ≫ H = 𝟙 X) ⦃n : ℕ⦄
    ⦃x : groupOf X hX _⦋n⦌⦄ (hx : HasNoFaces x) : IsMooreNull x := by
  have e₀ (z : X _⦋n⦌) : (SSet.ι₀ ≫ H).app _ z = (SSet.ι₀ ≫ H).app _ 0 := by
    rw [h₀]
    rfl
  have e₁ (z : X _⦋n⦌) : (SSet.ι₁ ≫ H).app _ z = z := by
    rw [h₁]
    rfl
  have e (z : X _⦋n⦌) : (show X _⦋n⦌ from (SSet.ι₁ ≫ H).app _ z) - (SSet.ι₁ ≫ H).app _ 0 -
      ((SSet.ι₀ ≫ H).app _ z - (SSet.ι₀ ≫ H).app _ 0) = z := by
    rw [e₀ z, e₁, e₁, sub_self, sub_zero, sub_zero]
  exact (congrArg IsMooreNull (e x)).mp
    (isMooreNull_of_homotopy (A := groupOf X hX) (B := groupOf X hX) H hx)

end Groups

namespace MultiCocycle

section Difference

variable {A : Type u} [AddCommGroup A] {n : ℕ} {V : Type}

/-- The differences of the members of a family form a cocycle in one more pair. -/
def difference : (V → MultiCocycle A V n) →+ MultiCocycle A V (n + 1) where
  toFun w := ⟨fun p => (w (p 0).2).1 (Fin.tail p) - (w (p 0).1).1 (Fin.tail p),
    fun i p x y z => by
      obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · simp
      · have h (v : V) : (w v).1 (update (Fin.tail p) i (x, z)) =
            (w v).1 (update (Fin.tail p) i (x, y)) + (w v).1 (update (Fin.tail p) i (y, z)) :=
          (w v).2 i _ x y z
        simp only [Fin.tail_update_succ, h, update_of_ne (Fin.succ_ne_zero i).symm]
        abel⟩
  map_zero' := Subtype.ext (funext fun _ => sub_self _)
  map_add' _ _ := Subtype.ext (funext fun _ => add_sub_add_comm _ _ _ _)

/-- Every cocycle in one more pair is the difference of the members of a family. -/
theorem difference_surjective (v₀ : V) :
    Surjective (difference : (V → MultiCocycle A V n) → MultiCocycle A V (n + 1)) := fun c => by
  refine ⟨fun v => ⟨fun p => c.1 (Fin.cons (v₀, v) p), fun i p x y z => ?_⟩,
    Subtype.ext (funext fun p => ?_)⟩
  · simpa only [← Fin.cons_update] using c.2 i.succ (Fin.cons (v₀, v) p) x y z
  · have e (a : V × V) : (Fin.cons a (Fin.tail p) : Fin (n + 1) → V × V) = update p 0 a := by
      rw [← Fin.update_cons_zero (p 0) (Fin.tail p) a, Fin.cons_self_tail]
    change c.1 (Fin.cons (v₀, (p 0).2) (Fin.tail p)) - c.1 (Fin.cons (v₀, (p 0).1) (Fin.tail p)) = _
    rw [e, e, c.2 0 p v₀ (p 0).1 (p 0).2, Prod.mk.eta, update_eq_self, add_sub_cancel_left]

/-- A family has no differences exactly when it is constant. -/
theorem difference_eq_zero_iff (v₀ : V) {w : V → MultiCocycle A V n} :
    difference w = 0 ↔ ∃ c, (fun _ => c) = w := by
  refine ⟨fun h => ⟨w v₀, funext fun v => Subtype.ext (funext fun p => ?_)⟩, ?_⟩
  · exact sub_eq_zero.1 (congrFun (congrArg Subtype.val h) (Fin.cons (v, v₀) p))
  · rintro ⟨c, rfl⟩
    exact Subtype.ext (funext fun p => sub_self _)

end Difference

variable (A : Type u) [AddCommGroup A] (n : ℕ)

/-- The families of `n`-fold cocycles indexed by the vertices. -/
def families : SSet.{u} where
  obj k := Fin (k.unop.len + 1) → MultiCocycle A (Fin (k.unop.len + 1)) n
  map θ := TypeCat.ofHom fun w v => pull θ.unop.toOrderHom (w (θ.unop.toOrderHom v))

/-- The families on a simplex form a group. -/
instance (k : SimplexCategoryᵒᵖ) : AddCommGroup ((families A n).obj k) :=
  inferInstanceAs (AddCommGroup (Fin (k.unop.len + 1) → MultiCocycle A (Fin (k.unop.len + 1)) n))

/-- The cochains of degree `n` of the standard simplices. -/
abbrev cochains : SSet.{u} := SSet.cofreeCochains A fun _ : Unit => n

/-- The cochains of a simplex form a group. -/
instance (k : SimplexCategoryᵒᵖ) : AddCommGroup ((cochains A n).obj k) :=
  inferInstanceAs (AddCommGroup (Unit → (SSet.stdSimplex.{u}.obj k.unop) _⦋n⦌ → A))

/-- The constant families. -/
def constFamily : space A n ⟶ families A n where
  app _ := TypeCat.ofHom fun c _ => c

/-- The map from the families to the cocycles in one more pair. -/
def differenceMap : families A n ⟶ space A (n + 1) where
  app _ := TypeCat.ofHom difference

/-- The inclusion of the cocycles in the cochains. -/
def cocycleIncl : SSet.cocycleSpace A n ⟶ cochains A n where
  app _ := TypeCat.ofHom fun c _ => c.1

/-- The coboundary of the cochains. -/
def coboundaryMap : cochains A n ⟶ SSet.cocycleSpace A (n + 1) where
  app _ := TypeCat.ofHom fun c => ⟨SSet.coboundary (c ()), SSet.coboundary_coboundary _⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (SSet.coboundary_pullCochain _ _)

/-- The value at the pairs of successive vertices of the member of a family at the first vertex. -/
def toCochains : families A n ⟶ cochains A n :=
  SSet.cofreeCochains.lift fun _ w => steps (w 0)

/-- The coboundary of the values of the first members is the cocycle of the differences. -/
theorem toCochains_coboundaryMap :
    toCochains A n ≫ coboundaryMap A n = differenceMap A n ≫ toCocycleSpace A (n + 1) :=
  SSet.cocycleSpace.hom_ext (funext fun w => by
    change ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • steps (pull j.succAbove (w (j.succAbove 0))) =
      steps (difference w)
    have h := sum_steps (w 0)
    rw [Fin.sum_univ_succ] at h ⊢
    simp only [Fin.succ_succAbove_zero, Fin.val_zero, pow_zero, one_smul] at h ⊢
    rw [eq_neg_of_add_eq_zero_right h, ← sub_eq_add_neg]
    rfl)

/-- The families contract to the zero family. -/
def contraction : families A n ⊗ Δ[1] ⟶ families A n where
  app _ := TypeCat.ofHom fun x v =>
    if (SSet.stdSimplex.objEquiv x.2).toOrderHom v = 0 then 0 else x.1 v
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => funext fun v =>
    (apply_ite (pull θ.unop.toOrderHom) ((SSet.stdSimplex.objEquiv x.2).toOrderHom
      (θ.unop.toOrderHom v) = 0) 0 (x.1 (θ.unop.toOrderHom v))).symm

/-- The contraction ends at the identity. -/
theorem ι₁_contraction : SSet.ι₁ ≫ contraction A n = 𝟙 _ := by
  ext k w
  funext v
  exact if_neg (t := (0 : MultiCocycle A _ n)) (show (1 : Fin 2) ≠ 0 from one_ne_zero)

/-- The map from the `n`-fold cocycles to the ordinary ones, as a map of simplicial abelian
groups. -/
def toCocycleGroup : groupOf (space A n) (fun _ _ _ _ _ => rfl) ⟶
    groupOf (SSet.cocycleSpace A n) fun _ _ _ _ _ => rfl :=
  groupOfMap (toCocycleSpace A n) fun _ _ _ => rfl

/-- The map from the `n`-fold cocycles to the ordinary ones is bijective on homotopy. -/
theorem isMooreEquivalence_toCocycleGroup : IsMooreEquivalence (toCocycleGroup A n) := by
  induction n with
  | zero =>
    refine .of_bijective fun k => ?_
    induction k using Opposite.rec with | _ k =>
    induction k using SimplexCategory.rec with | _ m =>
    let v₀ : (Δ[m] : SSet.{u}) _⦋0⦌ :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)
    refine ⟨fun c c' h => Subtype.ext (funext fun p => ?_), fun z =>
      ⟨⟨fun _ => z.1 v₀, fun i => i.elim0⟩, Subtype.ext (funext fun s =>
        SSet.cocycle_zero_apply_eq z.1 z.2 v₀ s)⟩⟩
    exact (congrArg c.1 (Subsingleton.elim _ _)).trans
      ((congrFun (congrArg Subtype.val h) v₀).trans (congrArg c'.1 (Subsingleton.elim _ _)))
  | succ n ih =>
    obtain ⟨H, h₀, h₁⟩ :=
      SSet.cofreeCochains.exists_homotopy_toUnit (A := A) (deg := fun _ : Unit => n)
    have h (k : SimplexCategoryᵒᵖ) := ConcreteCategory.congr_hom
      (NatTrans.congr_app (toCochains_coboundaryMap A n) k)
    refine isMooreEquivalence_quotient
      (A := groupOf (families A n) fun _ _ _ _ _ => rfl)
      (B := groupOf (cochains A n) fun _ _ _ _ _ => rfl)
      (f := groupOfMap (toCochains A n) fun _ _ _ => rfl)
      (groupOfMap (constFamily A n) fun _ _ _ => rfl)
      (groupOfMap (differenceMap A n) fun _ => map_add difference)
      (groupOfMap (cocycleIncl A n) fun _ _ _ => rfl)
      (groupOfMap (coboundaryMap A n) fun _ _ _ =>
        Subtype.ext (map_add (SSet.coboundaryHom _ _) _ _))
      (fun _ _ _ h => congrFun h 0) (fun _ _ _ h => Subtype.ext (congrFun h ()))
      (fun _ => difference_surjective 0) (fun k z => ?_) (fun _ _ => difference_eq_zero_iff 0)
      (fun _ c => ⟨fun h => ⟨⟨c (), congrArg Subtype.val h⟩, rfl⟩, ?_⟩) rfl
      (NatTrans.ext (funext fun k => AddCommGrpCat.hom_ext (AddMonoidHom.ext (h k))))
      (isMooreNull_of_contraction (b := { app := fun _ => TypeCat.ofHom fun _ => 0 })
        (contraction A n) rfl (ι₁_contraction A n))
      (isMooreNull_of_contraction H h₀ h₁) ih
    · induction k using Opposite.rec with | _ k =>
      induction k using SimplexCategory.rec with | _ m =>
      obtain ⟨e, he⟩ := SSet.exists_coboundary_eq_of_stdSimplex z.1 z.2
      exact ⟨fun _ => e, Subtype.ext he⟩
    · rintro ⟨b, rfl⟩
      exact Subtype.ext b.2

/-- **The map from the `n`-fold cocycles to the ordinary cocycles is a homotopy equivalence.** -/
theorem exists_homotopyInverse : ∃ ν : SSet.cocycleSpace A n ⟶ space A n,
    (∃ H : SSet.cocycleSpace A n ⊗ Δ[1] ⟶ SSet.cocycleSpace A n,
      SSet.ι₀ ≫ H = ν ≫ toCocycleSpace A n ∧ SSet.ι₁ ≫ H = 𝟙 _) ∧
    ∃ K : space A n ⊗ Δ[1] ⟶ space A n,
      SSet.ι₀ ≫ K = toCocycleSpace A n ≫ ν ∧ SSet.ι₁ ≫ K = 𝟙 _ := by
  have := SSet.cocycleSpace.kanComplex A n
  have : SSet.KanComplex (space A n) := SSet.kanComplex_of_addCommGroup _ fun _ _ _ => rfl
  have h : HigherCat.IsWeakEquivalence (toCocycleSpace A n) :=
    (isMooreEquivalence_toCocycleGroup A n).isWeakEquivalence_underlyingSetMap
  obtain ⟨ν, hν, hν'⟩ := h.exists_homotopyInverse
  obtain ⟨K⟩ := HigherCat.nonempty_homotopy_of_mk_eq hν
  obtain ⟨H⟩ := HigherCat.nonempty_homotopy_of_mk_eq hν'
  exact ⟨ν, ⟨H.h, H.h₀, H.h₁⟩, K.h, K.h₀, K.h₁⟩

end MultiCocycle

end ComplementaryLemmas
