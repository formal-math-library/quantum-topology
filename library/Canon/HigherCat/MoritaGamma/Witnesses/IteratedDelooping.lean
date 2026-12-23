import Canon.HigherCat.MoritaGamma.Witnesses.Delooping

/-!
# The Morita category of a commutative monoid for every number of multiplications

For a commutative monoid `M` and a number `n` of multiplications the unit is the only algebra of
`M`, the iterated bimodules of every degree below `n` are units, those of degree `n` are the
elements of `M`, and in each of the `n` directions they compose by the multiplication.  So the
`Γ`-object of composite algebras of `M` has as value at `⟨k⟩` the `n`-fold delooping of `M^k`:
its level at `(I, [j])` is the set of families of elements of `M^k` indexed by the cells of `I`,
with discrete spaces.  When the unit is the only invertible element of `M` this is a complete
`(n + 1)`-fold Segal space, hence a Morita `Γ`-object of `M`.

## Main statements

* `HigherCat.isCompleteNFoldSegal_monoidDelooping`: the levels of a commutative monoid along
  the cut functor form a complete `(n + 1)`-fold Segal space.
* `HigherCat.isMoritaGamma_elementsGamma_monoid`: the iterated delooping is a Morita `Γ`-object.
* `HigherCat.exists_equiv_slice_elementsGamma_monoid_castSucc`: composition in each of the `n`
  directions is the multiplication.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace HigherCat

open InfinityCat InfinityCat.SymmetricMonoidalSanity NUpleSimplicialSpace MoritaGammaSanity

variable {n : ℕ}

/-! ### The functor that varies one index -/

/-- At the varying place the functor that varies one index does not change the values of a
morphism. -/
theorem val_sliceFunctor_map_self (i : Fin n) (J : Fin n → SimplexCategory) {a b : SimplexCategory}
    (g : a ⟶ b) (x : Fin ((((sliceFunctor i J).obj a) i).len + 1)) (hx : (x : ℕ) < a.len + 1) :
    (((sliceFunctor i J).map g i).toOrderHom x : ℕ) = g.toOrderHom ⟨x, hx⟩ := by
  have key : ∀ (F : SimplexCategory ⥤ SimplexCategory) (hF : F = 𝟭 SimplexCategory)
      (x : Fin ((F.obj a).len + 1)) (hx : (x : ℕ) < a.len + 1),
      ((F.map g).toOrderHom x : ℕ) = g.toOrderHom ⟨x, hx⟩ := by
    intro F hF x hx
    subst hF
    rfl
  exact key (if i = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (J i))
    (if_pos rfl) x hx

/-- At a fixed place the functor that varies one index keeps the values of every morphism. -/
theorem val_sliceFunctor_map_of_ne (i : Fin n) (J : Fin n → SimplexCategory) {j : Fin n}
    (h : j ≠ i) {a b : SimplexCategory} (g : a ⟶ b)
    (x : Fin ((((sliceFunctor i J).obj a) j).len + 1)) :
    (((sliceFunctor i J).map g j).toOrderHom x : ℕ) = x := by
  have key : ∀ (F : SimplexCategory ⥤ SimplexCategory)
      (hF : F = (Functor.const SimplexCategory).obj (J j)) (x : Fin ((F.obj a).len + 1)),
      ((F.map g).toOrderHom x : ℕ) = x := by
    intro F hF x
    subst hF
    rfl
  exact key (if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (J j))
    (if_neg h) x

/-- At the varying place the index is the simplex put there. -/
theorem len_sliceFunctor_obj_self (i : Fin n) (J : Fin n → SimplexCategory) (a : SimplexCategory) :
    (((sliceFunctor i J).obj a) i).len = a.len := by
  show ((if i = i then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (J i)).obj a).len = _
  rw [if_pos rfl]
  rfl

/-- At a fixed place the index is the given one. -/
theorem len_sliceFunctor_obj_of_ne (i : Fin n) (J : Fin n → SimplexCategory) {j : Fin n}
    (h : j ≠ i) (a : SimplexCategory) : (((sliceFunctor i J).obj a) j).len = (J j).len := by
  show ((if j = i then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (J j)).obj a).len = _
  rw [if_neg h]
  rfl

/-- The morphism of `Δⁿ` given by a morphism of the varying index. -/
abbrev sliceHom (i : Fin n) (J : Fin n → SimplexCategory) {a b : SimplexCategory} (g : a ⟶ b) :
    DeltaN.of.{u} ((sliceFunctor i J).obj a) ⟶ DeltaN.of ((sliceFunctor i J).obj b) :=
  (DeltaN.lift.{u} n).map ((sliceFunctor i J).map g)

/-- A morphism that keeps the two ends of the varying index gives an active morphism of `Δⁿ`. -/
theorem isActive_sliceFunctor_map (i : Fin n) (J : Fin n → SimplexCategory)
    {a b : SimplexCategory} {g : a ⟶ b} (hg : IsActiveMap g) :
    DeltaN.IsActive (sliceHom.{u} i J g) := by
  intro j
  by_cases h : j = i
  · subst h
    refine ⟨Fin.ext ((val_sliceFunctor_map_self j J g _ (Nat.succ_pos _)).trans
      (congrArg Fin.val hg.1)), Fin.ext ?_⟩
    refine (val_sliceFunctor_map_self j J g _ ((len_sliceFunctor_obj_self j J a).symm ▸
      Nat.lt_succ_self _)).trans ?_
    refine Eq.trans (congrArg (fun y => (g.toOrderHom y : ℕ)) (Fin.ext ?_ :
      (_ : Fin (a.len + 1)) = Fin.last a.len)) ((congrArg Fin.val hg.2).trans
        (len_sliceFunctor_obj_self j J b).symm)
    exact len_sliceFunctor_obj_self j J a
  · refine ⟨Fin.ext (val_sliceFunctor_map_of_ne i J h g _), Fin.ext ?_⟩
    exact (val_sliceFunctor_map_of_ne i J h g _).trans ((len_sliceFunctor_obj_of_ne i J h a).trans
      (len_sliceFunctor_obj_of_ne i J h b).symm)

/-- The values of the morphism that picks out an interval. -/
theorem val_mkOfSucc {l : ℕ} (r : Fin l) (x : Fin (⦋1⦌.len + 1)) :
    ((SimplexCategory.mkOfSucc r).toOrderHom x : ℕ) = (r : ℕ) + x := by
  change Fin 2 at x
  fin_cases x <;> rfl

/-- The cell of `J` with `r` at the place `i` comes from the cell with `0` at that place, in the
index with `[1]` there, along the interval `r`. -/
theorem cellHom_comp_sliceFunctor_map (i : Fin n) (J : Fin n → SimplexCategory) {l : ℕ}
    (r : Fin l) (d : DeltaN.Cell ((sliceFunctor i J).obj ⦋1⦌))
    (c : DeltaN.Cell ((sliceFunctor i J).obj ⦋l⦌)) (hi : (c i : ℕ) = r)
    (hne : ∀ j, j ≠ i → (c j : ℕ) = d j) :
    DeltaN.cellHom.{u} ((sliceFunctor i J).obj ⦋1⦌) d ≫
        sliceHom i J (SimplexCategory.mkOfSucc r) =
      DeltaN.cellHom.{u} ((sliceFunctor i J).obj ⦋l⦌) c := by
  funext j
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
  change Fin (⦋1⦌.len + 1) at x
  show (((sliceFunctor i J).map (SimplexCategory.mkOfSucc r) j).toOrderHom
      ((SimplexCategory.mkOfSucc (d j)).toOrderHom x) : ℕ) =
    ((SimplexCategory.mkOfSucc (c j)).toOrderHom x : ℕ)
  rw [val_mkOfSucc (c j)]
  by_cases h : j = i
  · subst h
    have h0 : (d j : ℕ) = 0 :=
      Nat.lt_one_iff.1 (lt_of_lt_of_eq (d j).2 (len_sliceFunctor_obj_self j J ⦋1⦌))
    have hx : ((SimplexCategory.mkOfSucc (d j)).toOrderHom x : ℕ) < ⦋1⦌.len + 1 := by
      rw [val_mkOfSucc, h0, Nat.zero_add]
      exact x.2
    rw [val_sliceFunctor_map_self j J _ _ hx, val_mkOfSucc, val_mkOfSucc, h0, Nat.zero_add, hi]
  · rw [val_sliceFunctor_map_of_ne i J h, val_mkOfSucc, hne j h]

/-! ### Families indexed by cells -/

section Levels

variable (N : Type u) [CommMonoid N]

/-- The functor `I ↦ N^(cells of I)` of a commutative monoid `N` on the opposite of `Δⁿ`. -/
abbrev monoidCells (n : ℕ) : (DeltaN.{u} n)ᵒᵖ ⥤ Type u :=
  DeltaN.cut.{u} n ⋙ monoidFunctor N

/-- The simplicial set of the families indexed by cells, when the index at one place varies. -/
abbrev monoidSlice (i : Fin n) (J : Fin n → SimplexCategory) : SSet.{u} :=
  (sliceFunctor i J ⋙ DeltaN.lift.{u} n).op ⋙ monoidCells N n

variable {N}

/-- The map induced by the morphism that picks out a cell reads the entry at that cell. -/
theorem monoidCells_map_cellHom (I : Fin n → SimplexCategory) (c : DeltaN.Cell I)
    (x : (monoidCells N n).obj (op (DeltaN.of I))) :
    (monoidCells N n).map (DeltaN.cellHom.{u} I c).op x = fun _ => x (DeltaN.cellEquiv I c) := by
  funext j
  change ∏ a with (DeltaN.cut.{u} n).map (DeltaN.cellHom.{u} I c).op a = some j, x a = _
  refine Finset.prod_eq_single_of_mem _ ?_ fun a ha hne =>
    absurd ((DeltaN.cut_map_cellHom_eq_some_iff I c a j).1 (Finset.mem_filter.1 ha).2) hne
  exact Finset.mem_filter.2
    ⟨Finset.mem_univ _, (DeltaN.cut_map_cellHom_eq_some_iff I c _ j).2 rfl⟩

/-- A family is determined by its entries at the cells. -/
theorem monoidCells_ext {I : Fin n → SimplexCategory}
    {x y : (monoidCells N n).obj (op (DeltaN.of I))}
    (h : ∀ c, x (DeltaN.cellEquiv I c) = y (DeltaN.cellEquiv I c)) : x = y :=
  funext fun a => by
    obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv I).surjective a
    exact h c

/-- An index with a zero has no cells, so there is one family. -/
theorem subsingleton_monoidCells {I : Fin n → SimplexCategory} {i : Fin n}
    (h : (I i).len = 0) : Subsingleton ((monoidCells N n).obj (op (DeltaN.of I))) :=
  ⟨fun _ _ => monoidCells_ext fun c => absurd (c i).2 (not_lt.2 (h.le.trans (Nat.zero_le _)))⟩

/-- The entry of the restriction of a family to an interval of the varying index. -/
theorem monoidSlice_map_mkOfSucc (i : Fin n) (J : Fin n → SimplexCategory) {l : ℕ} (r : Fin l)
    (x : (monoidSlice N i J) _⦋l⦌) (d : DeltaN.Cell ((sliceFunctor i J).obj ⦋1⦌))
    (c : DeltaN.Cell ((sliceFunctor i J).obj ⦋l⦌)) (hi : (c i : ℕ) = r)
    (hne : ∀ j, j ≠ i → (c j : ℕ) = d j) :
    (monoidSlice N i J).map (SimplexCategory.mkOfSucc r).op x (DeltaN.cellEquiv _ d) =
      x (DeltaN.cellEquiv _ c) := by
  let x' : (monoidCells N n).obj (op (DeltaN.of ((sliceFunctor i J).obj ⦋l⦌))) := x
  have h := congrArg (fun f : DeltaN.corolla.{u} n ⟶ DeltaN.of ((sliceFunctor i J).obj ⦋l⦌) =>
    (monoidCells N n).map f.op x') (cellHom_comp_sliceFunctor_map.{u} i J r d c hi hne)
  simp only [op_comp, Functor.map_comp_apply] at h
  rw [monoidCells_map_cellHom, monoidCells_map_cellHom] at h
  exact congrFun h ⟨0, by rw [show ((DeltaN.cut.{u} n).obj (op (DeltaN.corolla.{u} n))).card = 1
    from DeltaN.numCells_corolla.{u} n]; exact Nat.one_pos⟩

/-- The families indexed by cells satisfy Segal's condition in each index. -/
theorem isStrictSegal_monoidSlice (i : Fin n) (J : Fin n → SimplexCategory) :
    (monoidSlice N i J).IsStrictSegal := by
  refine ⟨fun l => ?_⟩
  cases l with
  | zero => exact spine_zero_bijective _
  | succ l =>
    have hlen : ∀ j, j ≠ i → ∀ a b, (((sliceFunctor i J).obj a) j).len =
        (((sliceFunctor i J).obj b) j).len := fun j hj a b =>
      (len_sliceFunctor_obj_of_ne i J hj a).trans (len_sliceFunctor_obj_of_ne i J hj b).symm
    let rc : DeltaN.Cell ((sliceFunctor i J).obj ⦋l + 1⦌) → Fin (l + 1) := fun c =>
      ⟨c i, lt_of_lt_of_eq (c i).2 (len_sliceFunctor_obj_self i J _)⟩
    let dc : DeltaN.Cell ((sliceFunctor i J).obj ⦋l + 1⦌) →
        DeltaN.Cell ((sliceFunctor i J).obj ⦋1⦌) := fun c j =>
      if h : j = i then ⟨0, by subst h; rw [len_sliceFunctor_obj_self]; exact Nat.one_pos⟩
      else Fin.cast (hlen j h _ _) (c j)
    have hdc : ∀ c j, j ≠ i → (c j : ℕ) = dc c j := fun c j hj => by
      simp [dc, dif_neg hj]
    constructor
    · intro x y hxy
      refine monoidCells_ext fun c => ?_
      have h := congrArg (fun p : SSet.Path (monoidSlice N i J) (l + 1) =>
        p.arrow (rc c) (DeltaN.cellEquiv _ (dc c))) hxy
      simp only [SSet.spine_arrow] at h
      rw [monoidSlice_map_mkOfSucc i J (rc c) x (dc c) c rfl (hdc c),
        monoidSlice_map_mkOfSucc i J (rc c) y (dc c) c rfl (hdc c)] at h
      exact h
    · intro p
      refine ⟨fun a => p.arrow (rc ((DeltaN.cellEquiv _).symm a))
        (DeltaN.cellEquiv _ (dc ((DeltaN.cellEquiv _).symm a))),
        SSet.Path.ext' fun r => monoidCells_ext fun d => ?_⟩
      let c : DeltaN.Cell ((sliceFunctor i J).obj ⦋l + 1⦌) := fun j =>
        if h : j = i then ⟨r, by subst h; rw [len_sliceFunctor_obj_self]; exact r.2⟩
        else Fin.cast (hlen j h _ _) (d j)
      have hci : (c i : ℕ) = r := by simp [c]
      have hcne : ∀ j, j ≠ i → (c j : ℕ) = d j := fun j hj => by simp [c, dif_neg hj]
      have h1 : rc c = r := Fin.ext hci
      have h2 : dc c = d := funext fun j => by
        by_cases hj : j = i
        · subst hj
          have h3 := len_sliceFunctor_obj_self j J ⦋1⦌
          exact Fin.ext ((Nat.lt_one_iff.1 (lt_of_lt_of_eq (dc c j).2 h3)).trans
            (Nat.lt_one_iff.1 (lt_of_lt_of_eq (d j).2 h3)).symm)
        · exact Fin.ext ((hdc c j hj).symm.trans (hcne j hj))
      show (monoidSlice N i J).map (SimplexCategory.mkOfSucc r).op _ (DeltaN.cellEquiv _ d) = _
      refine (monoidSlice_map_mkOfSucc i J r _ d c hci hcne).trans ?_
      have key : ∀ c', c' = c → p.arrow (rc c') (DeltaN.cellEquiv _ (dc c')) =
          p.arrow r (DeltaN.cellEquiv _ d) := by
        rintro c' rfl
        exact (congrArg (fun q => p.arrow q (DeltaN.cellEquiv _ (dc c))) h1).trans
          (congrArg (fun q => p.arrow r (DeltaN.cellEquiv _ q)) h2)
      exact key _ ((DeltaN.cellEquiv _).symm_apply_apply c)

/-- Every map keeps the family of units. -/
theorem monoidCells_map_one {X Y : (DeltaN.{u} n)ᵒᵖ} (f : X ⟶ Y) :
    (monoidCells N n).map f (fun _ => 1) = fun _ => 1 :=
  funext fun j =>
    (Finset.prod_const_one : ∏ x with (DeltaN.cut.{u} n).map f x = some j, (1 : N) = 1)

/-- A morphism that keeps the two ends of the varying index gives, at a cell of the source, a
product over cells of the target, and every cell of the target is used once. -/
theorem eq_one_of_monoidSlice_map_eq_one (hN : ∀ x y : N, x * y = 1 → x = 1) (i : Fin n)
    (J : Fin n → SimplexCategory) {a b : SimplexCategory} {g : a ⟶ b} (hg : IsActiveMap g)
    (t : (monoidSlice N i J).obj (op b))
    (ht : (monoidSlice N i J).map g.op t = fun _ => 1) : t = fun _ => 1 := by
  funext c
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1
    (DeltaN.cut_map_ne_none_of_isActive (isActive_sliceFunctor_map.{u} i J hg) c)
  let t' : Fin ((DeltaN.cut.{u} n).obj (op (DeltaN.of ((sliceFunctor i J).obj b)))).card → N := t
  have hp : ∏ x with (DeltaN.cut.{u} n).map (sliceHom.{u} i J g).op x = some d, t' x = 1 :=
    congrFun ht d
  exact hN _ _ ((Finset.mul_prod_erase _ t'
    (Finset.mem_filter.2 ⟨Finset.mem_univ c, hd⟩)).trans hp)

/-- The map on the second simplices given by the middle face keeps the two ends. -/
theorem isActiveMap_δ_one : IsActiveMap (SimplexCategory.δ (1 : Fin 3)) :=
  ⟨rfl, rfl⟩

/-- When a product is the unit only if its first factor is, the families indexed by cells are
complete in each index. -/
theorem isCompleteSegalSpace_monoidSlice (hN : ∀ x y : N, x * y = 1 → x = 1) (i : Fin n)
    (J : Fin n → SimplexCategory) : IsCompleteSegalSpace (monoidSlice N i J ⋙ discrete) := by
  have := isStrictSegal_monoidSlice (N := N) i J
  refine isCompleteSegalSpace_comp_discrete_of_forall_δ _ fun t => ?_
  rintro ⟨v, hv⟩
  have hz : Subsingleton ((monoidSlice N i J) _⦋0⦌) :=
    subsingleton_monoidCells (len_sliceFunctor_obj_self i J ⦋0⦌)
  have hones : ∀ {a b : SimplexCategory} (g : a ⟶ b),
      (monoidSlice N i J).map g.op (fun _ => (1 : N)) = fun _ => 1 := fun _ =>
    monoidCells_map_one _
  have hσ : (monoidSlice N i J).σ 0 v = fun _ => 1 := by
    rw [Subsingleton.elim v fun _ => 1, SimplicialObject.σ_def]
    exact hones _
  rw [hσ, SimplicialObject.δ_def] at hv
  refine ⟨v, ?_⟩
  rw [hσ, SimplicialObject.δ_def, eq_one_of_monoidSlice_map_eq_one hN i J isActiveMap_δ_one t
    hv.symm]
  exact (hones _).symm

variable (N) in
/-- Letting an index before the last vary in the levels gives the families indexed by cells. -/
theorem slice_castSucc_monoidCells (i : Fin n) (K : Fin (n + 1) → SimplexCategory) :
    (sliceFunctor i.castSucc K).op ⋙ elementsLevels (monoidCells N n) =
      monoidSlice N i ((initFunctor n).obj K) := by
  show ((sliceFunctor i.castSucc K ⋙ initFunctor n) ⋙ DeltaN.lift n).op ⋙ monoidCells N n = _
  rw [sliceFunctor_castSucc_comp_initFunctor]

variable (N) in
/-- Letting the last index vary in the levels gives a constant simplicial set. -/
theorem slice_last_monoidCells (K : Fin (n + 1) → SimplexCategory) :
    (sliceFunctor (Fin.last n) K).op ⋙ elementsLevels (monoidCells N n) =
      (Functor.const _).obj
        ((monoidCells N n).obj (op (DeltaN.of ((initFunctor n).obj K)))) := by
  show ((sliceFunctor (Fin.last n) K ⋙ initFunctor n) ⋙ DeltaN.lift n).op ⋙ monoidCells N n = _
  rw [sliceFunctor_last_comp_initFunctor]
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  exact ((monoidCells N n).map_id _).trans
    ((Category.id_comp _).trans (Category.id_comp _)).symm

/-- The place at which an index is frozen holds `[0]`. -/
theorem len_freezeFunctor_obj_self (i : Fin (n + 1)) (K L : Fin (n + 1) → SimplexCategory) :
    (((freezeFunctor i K).obj L) i).len = 0 := by
  show ((if i < i then (Functor.const _).obj (K i)
    else if i = i then (Functor.const _).obj ⦋0⦌
    else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) i).obj L).len = 0
  rw [if_neg (lt_irrefl _), if_pos rfl]
  rfl

variable (N) in
/-- The levels do not vary behind an index `0`. -/
theorem bijective_monoidCells_map_freezeFunctor (i : Fin (n + 1))
    (K L : Fin (n + 1) → SimplexCategory) :
    Function.Bijective
      ((elementsLevels (monoidCells N n)).map ((freezeFunctor i K).map (toZero L)).op) := by
  induction i using Fin.lastCases with
  | cast i =>
    have h : ∀ L, Subsingleton
        ((elementsLevels (monoidCells N n)).obj (op ((freezeFunctor i.castSucc K).obj L))) :=
      fun L => subsingleton_monoidCells (i := i) (len_freezeFunctor_obj_self i.castSucc K L)
    exact ⟨fun a b _ => (h _).elim a b, fun b => ⟨fun _ => (1 : N), (h _).elim _ b⟩⟩
  | last =>
    have hiso : IsIso ((initFunctor n).map ((freezeFunctor (Fin.last n) K).map (toZero L))) := by
      refine (isIso_pi_iff _).2 fun j => ?_
      have key : ∀ (F : (Fin (n + 1) → SimplexCategory) ⥤ SimplexCategory),
          F = (Functor.const _).obj (K j.castSucc) → IsIso (F.map (toZero L)) := by
        rintro F rfl
        exact inferInstanceAs (IsIso (𝟙 (K j.castSucc)))
      exact key (if j.castSucc < Fin.last n then (Functor.const _).obj (K j.castSucc)
        else if j.castSucc = Fin.last n then (Functor.const _).obj ⦋0⦌
        else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.castSucc)
        (if_pos (Fin.castSucc_lt_last j))
    have : IsIso ((elementsLevels (monoidCells N n)).map
        ((freezeFunctor (Fin.last n) K).map (toZero L)).op) :=
      inferInstanceAs (IsIso ((monoidCells N n).map ((DeltaN.lift n).map
        ((initFunctor n).map ((freezeFunctor (Fin.last n) K).map (toZero L)))).op))
    exact (isIso_iff_bijective _).1 this

variable (N) in
/-- For a commutative monoid in which a product is the unit only if its first factor is, the
families indexed by cells form, with discrete spaces, a complete `(n + 1)`-fold Segal space: the
`n`-fold delooping of the monoid. -/
theorem isCompleteNFoldSegal_monoidDelooping (n : ℕ) (hN : ∀ x y : N, x * y = 1 → x = 1) :
    IsCompleteNFoldSegal (elementsLevels (monoidCells N n) ⋙ discrete) := by
  refine ⟨(isNFoldSegal_comp_discrete_iff _).2
    ⟨fun i K => ?_, bijective_monoidCells_map_freezeFunctor N⟩, fun K => discrete_kanComplex _,
    fun i => (satisfiesCSS_comp_discrete_iff _ i).2 fun K => ?_⟩
  · induction i using Fin.lastCases with
    | cast i => exact (slice_castSucc_monoidCells N i K).symm ▸ isStrictSegal_monoidSlice i _
    | last => exact (slice_last_monoidCells N K).symm ▸ isStrictSegal_const _
  · induction i using Fin.lastCases with
    | cast i =>
      exact (slice_castSucc_monoidCells N i (zeroAfter i.castSucc K)).symm ▸
        isCompleteSegalSpace_monoidSlice hN i _
    | last =>
      exact (slice_last_monoidCells N (zeroAfter (Fin.last n) K)).symm ▸
        isCompleteSegalSpace_const_comp_discrete _

/-- The last, first and middle faces of a pair in one index, when every other index is `[1]`:
the two entries and their product.  So in each of the `n` directions the bimodules over the unit
compose by the multiplication. -/
theorem exists_equiv_monoidSlice (i : Fin n) (J : Fin n → SimplexCategory)
    (hJ : ∀ j, j ≠ i → (J j).len = 1) :
    ∃ (e₁ : (monoidSlice N i J) _⦋1⦌ ≃ N) (e₂ : (monoidSlice N i J) _⦋2⦌ ≃ N × N),
      ∀ t, e₁ ((monoidSlice N i J).δ 2 t) = (e₂ t).1 ∧
        e₁ ((monoidSlice N i J).δ 0 t) = (e₂ t).2 ∧
        e₁ ((monoidSlice N i J).δ 1 t) = (e₂ t).1 * (e₂ t).2 := by
  have hlen : ∀ (a : SimplexCategory) j, j ≠ i → (((sliceFunctor i J).obj a) j).len = 1 :=
    fun a j h => (len_sliceFunctor_obj_of_ne i J h a).trans (hJ j h)
  let c : ∀ l, Fin l → DeltaN.Cell ((sliceFunctor i J).obj ⦋l⦌) := fun l r j =>
    if h : j = i then ⟨r, by subst h; rw [len_sliceFunctor_obj_self]; exact r.2⟩
    else ⟨0, by rw [hlen _ j h]; exact Nat.one_pos⟩
  have hc : ∀ l (r : Fin l), (c l r i : ℕ) = r := fun l r => by simp [c]
  have hc' : ∀ l (r : Fin l) j, j ≠ i → (c l r j : ℕ) = 0 := fun l r j h => by simp [c, dif_neg h]
  have hbij : ∀ l, Function.Bijective fun r => DeltaN.cellEquiv _ (c l r) := fun l =>
    (DeltaN.cellEquiv _).bijective.comp ⟨fun r r' h => Fin.ext
      ((hc l r).symm.trans ((congrArg (fun q => (q i : ℕ)) h).trans (hc l r'))), fun d =>
      ⟨⟨d i, lt_of_lt_of_eq (d i).2 (len_sliceFunctor_obj_self i J _)⟩, funext fun j => Fin.ext (by
        by_cases h : j = i
        · subst h
          exact hc l _
        · exact (hc' l _ j h).trans (Nat.lt_one_iff.1 (lt_of_lt_of_eq (d j).2 (hlen _ j h))).symm)⟩⟩
  let σ : ∀ l, Fin l ≃
      Fin ((DeltaN.cut.{u} n).obj (op (DeltaN.of ((sliceFunctor i J).obj ⦋l⦌)))).card := fun l =>
    Equiv.ofBijective _ (hbij l)
  let e : ∀ l, (monoidSlice N i J) _⦋l⦌ ≃ (Fin l → N) := fun l =>
    ((σ l).symm.arrowCongr (Equiv.refl N) :)
  refine ⟨(e 1).trans (Equiv.funUnique (Fin 1) N), (e 2).trans (finTwoArrowEquiv N),
    fun t => ?_⟩
  have hd : ∀ (r : Fin 2), e 1 ((monoidSlice N i J).map (SimplexCategory.mkOfSucc r).op t) 0 =
      e 2 t r := fun r =>
    monoidSlice_map_mkOfSucc i J r t (c 1 0) (c 2 r) (hc 2 r)
      fun j h => (hc' 2 r j h).trans (hc' 1 0 j h).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [SimplicialObject.δ_def, show SimplexCategory.δ (2 : Fin 3) =
      SimplexCategory.mkOfSucc (0 : Fin 2) from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by fin_cases x <;> rfl))]
    exact hd 0
  · rw [SimplicialObject.δ_def, show SimplexCategory.δ (0 : Fin 3) =
      SimplexCategory.mkOfSucc (1 : Fin 2) from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by fin_cases x <;> rfl))]
    exact hd 1
  · let t' : Fin ((DeltaN.cut.{u} n).obj (op (DeltaN.of ((sliceFunctor i J).obj ⦋2⦌)))).card →
        N := t
    have hfib : ∀ x, (DeltaN.cut.{u} n).map
        (sliceHom.{u} i J (SimplexCategory.δ (1 : Fin 3))).op x = some (σ 1 0) := fun x => by
      obtain ⟨d, hd'⟩ := Option.ne_none_iff_exists'.1
        (DeltaN.cut_map_ne_none_of_isActive (isActive_sliceFunctor_map.{u} i J isActiveMap_δ_one) x)
      obtain ⟨r, rfl⟩ := (σ 1).surjective d
      exact hd'.trans (congrArg some (congrArg (σ 1) (Subsingleton.elim r 0)))
    show (monoidCells N n).map (sliceHom.{u} i J (SimplexCategory.δ (1 : Fin 3))).op t (σ 1 0) =
      t' (σ 2 0) * t' (σ 2 1)
    change ∏ x with (DeltaN.cut.{u} n).map
      (sliceHom.{u} i J (SimplexCategory.δ (1 : Fin 3))).op x = some (σ 1 0), t' x = _
    refine (Finset.prod_congr (Finset.filter_true_of_mem fun x _ => hfib x)
      fun _ _ => rfl).trans ?_
    exact (Fintype.prod_equiv (σ 2) (fun r => t' (σ 2 r)) t' fun _ => rfl).symm.trans
      (Fin.prod_univ_two _)

end Levels

/-! ### The Morita category -/

variable (M : Type u) [CommMonoid M]

/-- For a commutative monoid `M` whose only invertible element is the unit, the value at `⟨k⟩`
of the `Γ`-object of composite algebras of `M` with `n` multiplications is a complete
`(n + 1)`-fold Segal space: the `n`-fold delooping of `M^k`. -/
theorem isCompleteNFoldSegal_elementsGamma_monoid (n : ℕ) (hM : ∀ x : M, IsUnit x → x = 1)
    (k : SegalGamma) : IsCompleteNFoldSegal ((elementsGamma (monoidFunctor M) n).obj k) :=
  (isCompleteNFoldSegal_monoidDelooping (Fin (FinPtd.ofGamma.{u}.obj k).card → M) n
    (fun _ _ h => funext fun i => hM _ (IsUnit.of_mul_eq_one _ (congrFun h i)))).of_iso
      (Functor.isoWhiskerRight (Functor.isoWhiskerLeft _
        (monoidPowerCutIso M n (FinPtd.ofGamma.{u}.obj k)).symm) discrete)

/-- A real example for every number of multiplications: for a commutative monoid `M` whose only
invertible element is the unit, the iterated delooping is a Morita `Γ`-object of `M`. -/
theorem isMoritaGamma_elementsGamma_monoid (n : ℕ) (hM : ∀ x : M, IsUnit x → x = 1) :
    IsMoritaGamma (V := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) n
      (elementsGamma (monoidFunctor M) n) :=
  ⟨isSymmetricMonoidal_monoid M, fun D r hr => by
      obtain ⟨t, sq⟩ := id hr
      exact hasGoodRelativeTensorProducts_of_isPullback_elements (monoidFunctor M) sq
        (DeltaOfSymmetricSanity.isDeltaMonoidal (isSymmetricMonoidal_monoid M) hr),
    elementsGamma (monoidFunctor M) n,
    Functor.whiskerLeft (elementsGamma (monoidFunctor M) n) (underlyingSegalCounit (n + 1)),
    isAlgGamma_elementsGamma_monoid M n,
    fun k => isCompletion_underlyingSegalCounit_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_elementsGamma_monoid M n hM k)⟩

/-- With at least one multiplication the value at `⟨k⟩` of the iterated delooping has exactly
one object: the unit is the only algebra. -/
theorem nonempty_unique_obj_elementsGamma_monoid_pos (hn : 0 < n) (k : SegalGamma) :
    Nonempty (Unique ((elementsGamma (monoidFunctor M) n).obj k).Obj) :=
  ⟨@Equiv.unique _ _ (@uniqueOfSubsingleton _
      (subsingleton_monoidCells (N := Fin (FinPtd.ofGamma.{u}.obj k).card → M)
        (I := (initFunctor n).obj (zeroIndex (n + 1))) (i := (⟨0, hn⟩ : Fin n)) rfl)
      (fun _ => (1 : Fin (FinPtd.ofGamma.{u}.obj k).card → M)))
    ((monoidPowerCutIso M n (FinPtd.ofGamma.{u}.obj k)).app
      (op (DeltaN.of ((initFunctor n).obj (zeroIndex (n + 1)))))).toEquiv⟩

/-- The iterated bimodules of top degree and their composition in the value at `⟨k⟩`: in each of
the `n` directions, with every other index before the last equal to `[1]`, the edges are the
families of `k` elements of `M`, the `2`-simplices are the pairs of families, and the middle
face of a pair, the relative tensor product over the unit, is their product. -/
theorem exists_equiv_slice_elementsGamma_monoid_castSucc (k : ℕ) (i : Fin n)
    (K : Fin (n + 1) → SimplexCategory) (hK : ∀ j : Fin n, j ≠ i → (K j.castSucc).len = 1) :
    ∃ (e₁ : ((((elementsGamma (monoidFunctor M) n).obj k).slice i.castSucc K) _⦋1⦌) _⦋0⦌ ≃
        (Fin k → M))
      (e₂ : ((((elementsGamma (monoidFunctor M) n).obj k).slice i.castSucc K) _⦋2⦌) _⦋0⦌ ≃
        (Fin k → M) × (Fin k → M)),
      ∀ t : ((((elementsGamma (monoidFunctor M) n).obj k).slice i.castSucc K) _⦋2⦌) _⦋0⦌,
        e₁ (((((elementsGamma (monoidFunctor M) n).obj k).slice i.castSucc K).δ 2).app
          (op ⦋0⦌) t) = (e₂ t).1 ∧
        e₁ (((((elementsGamma (monoidFunctor M) n).obj k).slice i.castSucc K).δ 0).app
          (op ⦋0⦌) t) = (e₂ t).2 ∧
        e₁ (((((elementsGamma (monoidFunctor M) n).obj k).slice i.castSucc K).δ 1).app
          (op ⦋0⦌) t) = (e₂ t).1 * (e₂ t).2 := by
  obtain ⟨e₁, e₂, h⟩ :=
    exists_equiv_monoidSlice (N := Fin k → M) i ((initFunctor n).obj K) hK
  exact exists_equiv_of_eq_comp_discrete
    (Z := (sliceFunctor i.castSucc K).op ⋙
      elementsLevels (powerFunctor (monoidFunctor M) n (FinPtd.ofGamma.{u}.obj k))) rfl
    (Functor.isoWhiskerLeft (sliceFunctor i.castSucc K).op
      (Functor.isoWhiskerLeft _ (monoidPowerCutIso M n (FinPtd.ofGamma.{u}.obj k))) ≪≫
      eqToIso (slice_castSucc_monoidCells (Fin k → M) i K)) e₁ e₂
    (fun t => (h t).1) (fun t => (h t).2.1) (fun t => (h t).2.2)

end HigherCat
