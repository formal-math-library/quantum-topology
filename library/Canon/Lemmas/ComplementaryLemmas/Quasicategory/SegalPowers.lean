import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveMonoids

/-!
# Commutative monoid objects from functors on finite based sets

A functor on finite based sets that turns the inert maps into products consists of the powers of a
commutative monoid object, its value at the based set `⟨1⟩`.

## Main results

* `ComplementaryLemmas.NerveMonoids.exists_iso_powers`: such functors are powers.
* `ComplementaryLemmas.NerveMonoids.exists_iso_powers_of_isSegalCommMonoid`: so are the commutative monoid
  objects of the nerve of a category.
-/

universe u v

open CategoryTheory SSet Opposite Limits MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace ComplementaryLemmas.NerveMonoids

/-- The based map of a partial map. -/
def basedMap {m n : ℕ} (g : Fin m → Option (Fin n)) :
    (show FinBasedSet.Skel from m) ⟶ (show FinBasedSet.Skel from n) :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun x => x.bind g, rfl⟩)

theorem basedMap_comp {l m n : ℕ} (g : Fin l → Option (Fin m)) (h : Fin m → Option (Fin n)) :
    basedMap g ≫ basedMap h = basedMap fun i => (g i).bind h :=
  InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x =>
    Option.bind_assoc x g h)))

theorem basedMap_some (n : ℕ) : basedMap (some : Fin n → Option (Fin n)) = 𝟙 _ :=
  InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x =>
    Option.bind_fun_some x)))

variable {C : Type u} [Category.{v} C] {F : FinBasedSet.Skel ⥤ C} {T : C}
  (hF : ∀ n : ℕ, Nonempty (IsLimit (Fan.mk (F.obj (show FinBasedSet.Skel from n)) fun i : Fin n =>
    F.map (FinBasedSet.rho n i))))

/-- The point with given coordinates. -/
def tuple {n : ℕ} (a : Fin n → (T ⟶ F.obj (show FinBasedSet.Skel from (1 : ℕ)))) :
    T ⟶ F.obj (show FinBasedSet.Skel from n) :=
  Fan.IsLimit.lift (hF n).some a

theorem tuple_map_rho {n : ℕ} (a : Fin n → (T ⟶ F.obj (show FinBasedSet.Skel from (1 : ℕ))))
    (i : Fin n) : tuple hF a ≫ F.map (FinBasedSet.rho n i) = a i :=
  Fan.IsLimit.fac (hF n).some a i

include hF in
theorem hom_ext_rho {n : ℕ} {p q : T ⟶ F.obj (show FinBasedSet.Skel from n)}
    (h : ∀ i, p ≫ F.map (FinBasedSet.rho n i) = q ≫ F.map (FinBasedSet.rho n i)) : p = q :=
  Fan.IsLimit.hom_ext (hF n).some _ _ h

/-- The value at a based map, after a point. -/
abbrev act {m n : ℕ} (t : T ⟶ F.obj (show FinBasedSet.Skel from m)) (g : Fin m → Option (Fin n)) :
    T ⟶ F.obj (show FinBasedSet.Skel from n) :=
  t ≫ F.map (basedMap g)

theorem act_act {l m n : ℕ} (t : T ⟶ F.obj (show FinBasedSet.Skel from l))
    (g : Fin l → Option (Fin m)) (h : Fin m → Option (Fin n)) :
    act (act t g) h = act t fun i => (g i).bind h := by
  rw [act, act, Category.assoc, ← F.map_comp, basedMap_comp]

theorem act_some {n : ℕ} (t : T ⟶ F.obj (show FinBasedSet.Skel from n)) : act t some = t := by
  rw [act, basedMap_some, F.map_id, Category.comp_id]

/-- A point is the tuple of its coordinates. -/
theorem eq_tuple {n : ℕ} {t : T ⟶ F.obj (show FinBasedSet.Skel from n)}
    {a : Fin n → (T ⟶ F.obj (show FinBasedSet.Skel from (1 : ℕ)))}
    (h : ∀ j, act t (fun i => if i = j then some (0 : Fin 1) else none) = a j) : t = tuple hF a :=
  hom_ext_rho hF fun j => (h j).trans (tuple_map_rho hF a j).symm

theorem act_tuple {n : ℕ} (a : Fin n → (T ⟶ F.obj (show FinBasedSet.Skel from (1 : ℕ))))
    (j : Fin n) : act (tuple hF a) (fun i => if i = j then some (0 : Fin 1) else none) = a j :=
  tuple_map_rho hF a j

/-- The product of two points. -/
def segalMul (a b : T ⟶ F.obj (show FinBasedSet.Skel from (1 : ℕ))) :
    T ⟶ F.obj (show FinBasedSet.Skel from (1 : ℕ)) :=
  act (tuple hF ![a, b]) fun _ => some 0

/-- The unit among the points. -/
def segalOne : T ⟶ F.obj (show FinBasedSet.Skel from (1 : ℕ)) :=
  act (tuple hF ![]) fun _ => some 0

/-- The map that forgets all points gives the unit. -/
theorem act_none {n : ℕ} (t : T ⟶ F.obj (show FinBasedSet.Skel from n)) :
    act t (fun _ => none) = segalOne hF := by
  rw [segalOne, ← eq_tuple hF (t := act t fun _ => none) fun j => j.elim0, act_act]
  rfl

theorem segalOne_mul (a : T ⟶ F.obj (show FinBasedSet.Skel from (1 : ℕ))) :
    segalMul hF (segalOne hF) a = a := by
  rw [segalMul, ← eq_tuple hF (t := act a ![some 1]), act_act]
  · exact (congrArg (act a) (by decide)).trans (act_some a)
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (act_act _ _ _).trans ((congrArg (act a) (by decide)).trans (act_none hF a))
    · exact (act_act _ _ _).trans ((congrArg (act a) (by decide)).trans (act_some a))

theorem segalMul_comm (a b : T ⟶ F.obj (show FinBasedSet.Skel from (1 : ℕ))) :
    segalMul hF a b = segalMul hF b a := by
  rw [segalMul, segalMul, ← eq_tuple hF (t := act (tuple hF ![a, b]) ![some 1, some 0])
    (a := ![b, a]), act_act]
  · exact congrArg (act _) (by decide)
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (act_act _ _ _).trans ((congrArg (act _) (by decide)).trans (act_tuple hF ![a, b] 1))
    · exact (act_act _ _ _).trans ((congrArg (act _) (by decide)).trans (act_tuple hF ![a, b] 0))

theorem segalMul_assoc (a b c : T ⟶ F.obj (show FinBasedSet.Skel from (1 : ℕ))) :
    segalMul hF (segalMul hF a b) c = segalMul hF a (segalMul hF b c) := by
  let t := tuple hF ![a, b, c]
  have ht (j : Fin 3) {g : Fin 3 → Option (Fin 1)}
      (hg : g = fun i => if i = j then some 0 else none) : act t g = ![a, b, c] j :=
    hg ▸ act_tuple hF ![a, b, c] j
  have hab : act t ![some 0, some 1, none] = tuple hF ![a, b] :=
    eq_tuple hF (Fin.forall_fin_two.2
      ⟨(act_act _ _ _).trans (ht 0 (by decide)), (act_act _ _ _).trans (ht 1 (by decide))⟩)
  have hbc : act t ![none, some 0, some 1] = tuple hF ![b, c] :=
    eq_tuple hF (Fin.forall_fin_two.2
      ⟨(act_act _ _ _).trans (ht 1 (by decide)), (act_act _ _ _).trans (ht 2 (by decide))⟩)
  have h₁ : act t ![some 0, some 0, some 1] = tuple hF ![segalMul hF a b, c] := by
    refine eq_tuple hF (Fin.forall_fin_two.2 ⟨?_, (act_act _ _ _).trans (ht 2 (by decide))⟩)
    refine (act_act _ _ _).trans (Eq.trans ?_ (congrArg (fun s => act s fun _ => some 0) hab))
    exact (congrArg (act t) (by decide)).trans (act_act _ _ _).symm
  have h₂ : act t ![some 0, some 1, some 1] = tuple hF ![a, segalMul hF b c] := by
    refine eq_tuple hF (Fin.forall_fin_two.2 ⟨(act_act _ _ _).trans (ht 0 (by decide)), ?_⟩)
    refine (act_act _ _ _).trans (Eq.trans ?_ (congrArg (fun s => act s fun _ => some 0) hbc))
    exact (congrArg (act t) (by decide)).trans (act_act _ _ _).symm
  rw [segalMul, ← h₁, act_act, segalMul, ← h₂, act_act]
  exact congrArg (act t) (by decide)

/-- The points form a commutative monoid. -/
abbrev segalCommMonoid (T : C) :
    CommMonoid (T ⟶ F.obj (show FinBasedSet.Skel from (1 : ℕ))) where
  mul := segalMul hF
  one := segalOne hF
  mul_assoc := segalMul_assoc hF
  one_mul := segalOne_mul hF
  mul_one a := (segalMul_comm hF a _).trans (segalOne_mul hF a)
  mul_comm := segalMul_comm hF

theorem comp_tuple {U : C} (f : U ⟶ T) {n : ℕ}
    (a : Fin n → (T ⟶ F.obj (show FinBasedSet.Skel from (1 : ℕ)))) :
    f ≫ tuple hF a = tuple hF fun i => f ≫ a i :=
  eq_tuple hF fun j => (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (act_tuple hF a j))

/-- The points, as a functor to commutative monoids. -/
def segalPoints : Cᵒᵖ ⥤ CommMonCat :=
  letI (T : C) := segalCommMonoid hF T
  { obj T := CommMonCat.of (T.unop ⟶ F.obj (show FinBasedSet.Skel from (1 : ℕ)))
    map {T U} f := CommMonCat.ofHom
      { toFun t := f.unop ≫ t
        map_one' := by
          refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
          exact hom_ext_rho hF fun i => i.elim0
        map_mul' a b := by
          refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
          exact (comp_tuple hF f.unop ![a, b]).trans (congrArg (tuple hF)
            (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))) }
    map_id T := by
      ext t
      exact Category.id_comp t
    map_comp f g := by
      ext t
      exact Category.assoc g.unop f.unop t }

/-- The value at a based map to `⟨1⟩` is the product of the coordinates that it selects. -/
theorem act_eq_prod {n : ℕ} (t : T ⟶ F.obj (show FinBasedSet.Skel from n)) (S : Finset (Fin n)) :
    letI := segalCommMonoid hF T
    act t (fun i => if i ∈ S then some (0 : Fin 1) else none) =
      ∏ i ∈ S, t ≫ F.map (FinBasedSet.rho n i) := by
  let := segalCommMonoid hF T
  induction S using Finset.induction_on with
  | empty =>
    exact (congrArg (act t) (funext fun i => if_neg (Finset.notMem_empty i))).trans
      (act_none hF t)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, ← ih]
    have h : act t (fun k => if k = i then some (0 : Fin 2) else if k ∈ S then some 1 else none) =
        tuple hF ![t ≫ F.map (FinBasedSet.rho n i),
          act t fun i => if i ∈ S then some 0 else none] := by
      refine eq_tuple hF (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      all_goals
        refine (act_act _ _ _).trans (congrArg (act t) (funext fun k => ?_))
        by_cases hk : k = i <;> by_cases hS : k ∈ S <;> simp_all
    refine Eq.trans ?_ (congrArg (fun s => act s fun _ => some (0 : Fin 1)) h)
    rw [act_act]
    refine congrArg (act t) (funext fun k => ?_)
    by_cases hk : k = i <;> by_cases hS : k ∈ S <;> simp [hk, hS]

/-- The fibre of a based map. -/
abbrev fibre {m n : ℕ} (f : (show FinBasedSet.Skel from m) ⟶ (show FinBasedSet.Skel from n))
    (j : Fin n) : Finset (Fin m) :=
  {i : Fin m | f.hom.hom.toFun (some i) = some j}

/-- A based map followed by an inert map selects a fibre. -/
theorem comp_rho {m n : ℕ} (f : (show FinBasedSet.Skel from m) ⟶ (show FinBasedSet.Skel from n))
    (j : Fin n) : f ≫ FinBasedSet.rho n j =
      basedMap fun i => if i ∈ fibre f j then some (0 : Fin 1) else none := by
  refine InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x => ?_)))
  change (f.hom.hom.toFun x).bind (fun k => if k = j then some 0 else none) = x.bind _
  cases x with
  | none => exact congrArg (Option.bind · _) f.hom.hom.map_point
  | some i =>
    refine Eq.trans ?_ (if_congr (Finset.mem_filter_univ i).symm rfl rfl)
    generalize f.hom.hom.toFun (some i) = y
    cases y with
    | none => rfl
    | some k => simp

variable [CartesianMonoidalCategory C] [BraidedCategory C]

include hF in
/-- **Functors on finite based sets that turn the inert maps into products are the powers of
commutative monoid objects.** -/
theorem exists_iso_powers :
    ∃ (_ : MonObj (F.obj (show FinBasedSet.Skel from (1 : ℕ))))
      (_ : IsCommMonObj (F.obj (show FinBasedSet.Skel from (1 : ℕ)))),
        Nonempty (F ≅ powers (F.obj (show FinBasedSet.Skel from (1 : ℕ)))) := by
  let X := F.obj (show FinBasedSet.Skel from (1 : ℕ))
  let α : (segalPoints hF ⋙ forget _).RepresentableBy X :=
    { homEquiv := Equiv.refl _
      homEquiv_comp := fun _ _ => rfl }
  let hX : MonObj X := .ofRepresentableBy X (segalPoints hF ⋙ forget₂ CommMonCat MonCat) α
  have hX' : IsCommMonObj X := IsCommMonObj.ofRepresentableBy X (segalPoints hF) α
  have key (T : C) : (Hom.commMonoid : CommMonoid (T ⟶ X)) = segalCommMonoid hF T := by
    refine CommMonoid.ext (funext fun a => funext fun b => ?_)
    change lift a b ≫ segalMul hF (fst X X) (snd X X) = segalMul hF a b
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (comp_tuple hF (lift a b) ![fst X X, snd X X]).trans (congrArg (tuple hF)
      (funext (Fin.forall_fin_two.2 ⟨lift_fst a b, lift_snd a b⟩)))
  let e (n : FinBasedSet.Skel) : F.obj n ≅ (powers X).obj n :=
    (hF n).some.conePointUniqueUpToIso (productIsProduct fun _ => X)
  have hπ (n : FinBasedSet.Skel) (i : Fin (show ℕ from n)) :
      (e n).hom ≫ Pi.π (fun _ => X) i = F.map (FinBasedSet.rho n i) :=
    IsLimit.conePointUniqueUpToIso_hom_comp (hF n).some (productIsProduct fun _ => X) ⟨i⟩
  refine ⟨hX, hX', ⟨NatIso.ofComponents e fun {m n} f => Pi.hom_ext _ _ fun j => ?_⟩⟩
  have h₁ : (F.map f ≫ (e n).hom) ≫ Pi.π (fun _ => X) j =
      act (𝟙 (F.obj m)) fun i => if i ∈ fibre f j then some (0 : Fin 1) else none := by
    rw [act, ← comp_rho, Category.id_comp, F.map_comp]
    exact (Category.assoc _ _ _).trans (congrArg (F.map f ≫ ·) (hπ n j))
  have h₂ : ((e m).hom ≫ (powers X).map f) ≫ Pi.π (fun _ => X) j =
      ∏ i ∈ fibre f j, (e m).hom ≫ Pi.π (fun _ => X) i :=
    (Category.assoc _ _ _).trans ((congrArg ((e m).hom ≫ ·) (Pi.lift_π _ j)).trans
      (comp_prod X (e m).hom _ _))
  refine h₁.trans ((act_eq_prod hF _ _).trans (Eq.trans ?_ h₂.symm))
  rw [← key]
  exact Finset.prod_congr rfl fun i _ => (Category.id_comp _).trans (hπ m i).symm

/-- **The commutative monoid objects of the nerve of a category** are the powers of the commutative
monoid objects of the category. -/
theorem exists_iso_powers_of_isSegalCommMonoid
    {M : nerve (AsSmall.{max u v} FinBasedSet.Skel) ⟶ nerve C} (hM : IsSegalCommMonoid M) :
    ∃ (G : C) (_ : MonObj G) (_ : IsCommMonObj G), Nonempty (functorOf M ≅ powers G) :=
  ⟨_, exists_iso_powers fun n =>
    ((isSegalCommMonoid_iff M).1 hM n).map (isLimitMapConeFanMkEquiv (functorOf M) _ _)⟩

end ComplementaryLemmas.NerveMonoids

end
