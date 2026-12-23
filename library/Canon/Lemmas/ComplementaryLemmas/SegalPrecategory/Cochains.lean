import Canon.Lemmas.ComplementaryLemmas.SegalPrecategory.TwoCategory

/-!
# Cochains of simplices

For a commutative monoid `M`, the normalised `1`-cochains of the simplices with values in `M` form a
simplicial monoid `cochains M`.  The simplicial monoid `cocycles M` of the `1`-cocycles is the nerve
of `M`.

* `bijective_restrictFamilies_cocycles`: families of `1`-cocycles on an inner horn extend uniquely
  to the simplex.
-/

open CategoryTheory Limits Opposite Simplicial SSet SSet.DiscreteBisimplicial SimplicialObject

namespace ComplementaryLemmas.SegalPrecategory

variable (M : Type) [AddCommMonoid M]

/-- The normalised `1`-cochains of a simplex: functions of its edges that vanish on the degenerate
edges. -/
def cochainSubmonoid (m : SimplexCategory) : AddSubmonoid ((⦋1⦌ ⟶ m) → M) where
  carrier := {c | ∀ i, c (SimplexCategory.const ⦋1⦌ m i) = 0}
  zero_mem' _ := rfl
  add_mem' hc hd i := by rw [Pi.add_apply, hc, hd, add_zero]

/-- The simplicial monoid of the normalised `1`-cochains of simplices. -/
def cochains : SimplicialObject AddCommMonCat.{0} where
  obj m := AddCommMonCat.of (cochainSubmonoid M m.unop)
  map θ := AddCommMonCat.ofHom
    { toFun c := ⟨fun e ↦ c.1 (e ≫ θ.unop), fun i ↦ c.2 (θ.unop.toOrderHom i)⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := by
    ext c e
    exact congrArg c.1 (Category.comp_id e)
  map_comp _ _ := rfl

/-- The `1`-cocycles of a simplex. -/
def cocycleSubmonoid (m : SimplexCategory) : AddSubmonoid ((⦋1⦌ ⟶ m) → M) where
  carrier := {c | (∀ i, c (SimplexCategory.const ⦋1⦌ m i) = 0) ∧ ∀ s : ⦋2⦌ ⟶ m,
    c (SimplexCategory.δ 1 ≫ s) = c (SimplexCategory.δ 2 ≫ s) + c (SimplexCategory.δ 0 ≫ s)}
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ (add_zero 0).symm⟩
  add_mem' hc hd := ⟨fun i ↦ by rw [Pi.add_apply, hc.1, hd.1, add_zero], fun s ↦ by
    simp only [Pi.add_apply, hc.2, hd.2]
    exact add_add_add_comm _ _ _ _⟩

/-- The simplicial monoid of the `1`-cocycles of simplices, the nerve of the monoid `M`. -/
def cocycles : SimplicialObject AddCommMonCat.{0} where
  obj m := AddCommMonCat.of (cocycleSubmonoid M m.unop)
  map θ := AddCommMonCat.ofHom
    { toFun c := ⟨fun e ↦ c.1 (e ≫ θ.unop), fun i ↦ c.2.1 (θ.unop.toOrderHom i),
        fun s ↦ c.2.2 (s ≫ θ.unop)⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := by
    ext c e
    exact congrArg c.1 (Category.comp_id e)
  map_comp _ _ := rfl

variable {M}

/-- The normalised `1`-cochain of the `1`-simplex with the value `a` at its edge. -/
def cochainOf (a : M) : cochainSubmonoid M ⦋1⦌ :=
  ⟨fun e ↦ if e.toOrderHom 0 = e.toOrderHom 1 then 0 else a, fun _ ↦ if_pos rfl⟩

theorem cochainOf_id (a : M) : (cochainOf a).1 (𝟙 ⦋1⦌) = a := by
  change (if (0 : Fin 2) = 1 then 0 else a) = a
  exact if_neg (by decide)

/-- A normalised `1`-cochain of the `1`-simplex is determined by its value at the edge. -/
theorem cochain_ext {c d : cochainSubmonoid M ⦋1⦌} (h : c.1 (𝟙 ⦋1⦌) = d.1 (𝟙 ⦋1⦌)) : c = d := by
  refine Subtype.ext (funext fun e ↦ ?_)
  obtain ⟨a, rfl⟩ | rfl := SimplexCategory.eq_of_one_to_one e
  · rw [c.2, d.2]
  · exact h

/-- A `1`-cocycle of the `1`-simplex is determined by its value at the edge. -/
theorem cocycle_ext {c d : cocycleSubmonoid M ⦋1⦌} (h : c.1 (𝟙 ⦋1⦌) = d.1 (𝟙 ⦋1⦌)) : c = d :=
  Subtype.ext (congrArg (fun c : cochainSubmonoid M ⦋1⦌ ↦ c.1)
    (cochain_ext (c := ⟨c.1, c.2.1⟩) (d := ⟨d.1, d.2.1⟩) h))

/-- Every normalised `1`-cochain of the `1`-simplex is a cocycle. -/
theorem cochain_add (c : cochainSubmonoid M ⦋1⦌) (s : ⦋2⦌ ⟶ ⦋1⦌) :
    c.1 (SimplexCategory.δ 1 ≫ s) =
      c.1 (SimplexCategory.δ 2 ≫ s) + c.1 (SimplexCategory.δ 0 ≫ s) := by
  have h3 : ∀ a b c : Fin 2, a ≤ b → b ≤ c → a = b ∨ b = c := by decide
  rcases h3 _ _ _ (s.toOrderHom.monotone (show (0 : Fin 3) ≤ 1 by decide))
    (s.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)) with h | h
  · have e1 : SimplexCategory.δ 2 ≫ s = SimplexCategory.const ⦋1⦌ ⦋1⦌ (s.toOrderHom 0) :=
      SimplexCategory.Hom.ext_one_left _ _ rfl h.symm
    have e2 : SimplexCategory.δ 1 ≫ s = SimplexCategory.δ 0 ≫ s :=
      SimplexCategory.Hom.ext_one_left _ _ h rfl
    rw [e1, e2, c.2, zero_add]
  · have e1 : SimplexCategory.δ 0 ≫ s = SimplexCategory.const ⦋1⦌ ⦋1⦌ (s.toOrderHom 1) :=
      SimplexCategory.Hom.ext_one_left _ _ rfl h.symm
    have e2 : SimplexCategory.δ 1 ≫ s = SimplexCategory.δ 2 ≫ s :=
      SimplexCategory.Hom.ext_one_left _ _ rfl h.symm
    rw [e1, e2, c.2, add_zero]

/-- The edge between two vertices. -/
abbrev edge {m : SimplexCategory} (i j : Fin (m.len + 1)) (h : i ≤ j) : ⦋1⦌ ⟶ m :=
  SimplexCategory.mkOfLe i j h

/-- Every edge is the edge between its vertices. -/
theorem edge_eq {m : SimplexCategory} (e : ⦋1⦌ ⟶ m) :
    edge (e.toOrderHom 0) (e.toOrderHom 1) (e.toOrderHom.monotone (Fin.zero_le 1)) = e :=
  SimplexCategory.Hom.ext_one_left _ _

theorem cocycle_self {m : SimplexCategory} (c : cocycleSubmonoid M m) (i : Fin (m.len + 1)) :
    c.1 (edge i i le_rfl) = 0 :=
  (congrArg c.1 (SimplexCategory.mkOfLe_refl i)).trans (c.2.1 i)

theorem cocycle_add {m : SimplexCategory} (c : cocycleSubmonoid M m) {i j k : Fin (m.len + 1)}
    (h : i ≤ j) (h' : j ≤ k) :
    c.1 (edge i k (h.trans h')) = c.1 (edge i j h) + c.1 (edge j k h') := by
  have h1 := c.2.2 (SimplexCategory.mkOfLeComp i j k h h')
  have e0 : SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLeComp i j k h h' = edge i k (h.trans h') :=
    SimplexCategory.Hom.ext_one_left _ _
  have e1 : SimplexCategory.δ 2 ≫ SimplexCategory.mkOfLeComp i j k h h' = edge i j h :=
    SimplexCategory.Hom.ext_one_left _ _
  have e2 : SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLeComp i j k h h' = edge j k h' :=
    SimplexCategory.Hom.ext_one_left _ _
  rw [← e0, ← e1, ← e2]
  exact h1

/-- A `1`-cocycle of a simplex as a functor. -/
def cocycleFunctor {m : SimplexCategory} (c : cocycleSubmonoid M m) :
    Fin (m.len + 1) ⥤ SingleObj (Multiplicative M) where
  obj _ := SingleObj.star _
  map {i j} f := Multiplicative.ofAdd (c.1 (edge i j (leOfHom f)))
  map_id i := congrArg Multiplicative.ofAdd (cocycle_self c i)
  map_comp f g := (congrArg Multiplicative.ofAdd ((cocycle_add c (leOfHom f)
    (leOfHom g)).trans (add_comm _ _)))

/-- The element of a morphism of the category of a monoid. -/
def toElt {x y : SingleObj (Multiplicative M)} (f : x ⟶ y) : M := Multiplicative.toAdd (α := M) f

theorem toElt_comp {x y z : SingleObj (Multiplicative M)} (f : x ⟶ y) (g : y ⟶ z) :
    toElt (f ≫ g) = toElt f + toElt g :=
  add_comm (G := M) _ _

/-- A functor from a simplex to a monoid, as a `1`-cocycle. -/
def functorCocycle {m : SimplexCategory} (F : Fin (m.len + 1) ⥤ SingleObj (Multiplicative M)) :
    cocycleSubmonoid M m :=
  ⟨fun e ↦ toElt (F.map (homOfLE (e.toOrderHom.monotone (Fin.zero_le 1)))),
    fun i ↦ congrArg toElt (F.map_id i), fun s ↦
      (congrArg toElt (F.map_comp (homOfLE (s.toOrderHom.monotone (show (0 : Fin 3) ≤ 1 by decide)))
        (homOfLE (s.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide))))).trans (toElt_comp _ _)⟩

theorem functorCocycle_cocycleFunctor {m : SimplexCategory} (c : cocycleSubmonoid M m) :
    functorCocycle (cocycleFunctor c) = c :=
  Subtype.ext (funext fun e ↦ congrArg c.1 (edge_eq e))

theorem cocycleFunctor_functorCocycle {m : SimplexCategory}
    (F : Fin (m.len + 1) ⥤ SingleObj (Multiplicative M)) :
    cocycleFunctor (functorCocycle F) = F :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl

variable {W V : SSet.{0}}

/-- A map from a simplicial set to the nerve of a monoid, as a family of `1`-cocycles. -/
def nerveFamily (φ : W ⟶ nerve (SingleObj (Multiplicative M))) : families W (cocycles M) :=
  ⟨fun m x ↦ functorCocycle (m := m.unop) (φ.app m x), fun _ m' θ x ↦
    congrArg (functorCocycle (m := m'.unop)) (NatTrans.naturality_apply φ θ x)⟩

/-- A family of `1`-cocycles, as a map to the nerve of a monoid. -/
def familyNerve (f : families W (cocycles M)) : W ⟶ nerve (SingleObj (Multiplicative M)) where
  app m := TypeCat.ofHom fun x ↦ cocycleFunctor (m := m.unop) (f.1 m x)
  naturality m m' θ := by
    ext x
    have h : functorCocycle (m := m'.unop)
        ((nerve _).map θ (cocycleFunctor (m := m.unop) (f.1 m x))) = f.1 m' (W.map θ x) :=
      (congrArg ((cocycles M).map θ).hom (functorCocycle_cocycleFunctor (f.1 m x))).trans
        (f.2 θ x).symm
    exact (congrArg (cocycleFunctor (m := m'.unop)) h.symm).trans (cocycleFunctor_functorCocycle _)

theorem nerveFamily_familyNerve (f : families W (cocycles M)) : nerveFamily (familyNerve f) = f :=
  Subtype.ext (funext fun _ ↦ funext fun _ ↦ functorCocycle_cocycleFunctor _)

/-- Families of `1`-cocycles extend uniquely along inner horns. -/
theorem bijective_restrictFamilies_cocycles {n : ℕ} {k : Fin (n + 3)} (h0 : 0 < k)
    (hn : k < Fin.last (n + 2)) :
    Function.Bijective (restrictFamilies (cocycles M) (horn.{0} (n + 2) k).ι) := by
  have h := bijective_innerHorn_comp_nerve (SingleObj (Multiplicative M)) h0 hn
  have key (f : families (Δ[n + 2] : SSet.{0}) (cocycles M)) :
      (horn.{0} (n + 2) k).ι ≫ familyNerve f =
        familyNerve (restrictFamilies (cocycles M) (horn.{0} (n + 2) k).ι f) := rfl
  constructor
  · intro f g hfg
    rw [← nerveFamily_familyNerve f, ← nerveFamily_familyNerve g]
    exact congrArg nerveFamily (h.1 (congrArg familyNerve hfg))
  · intro f
    obtain ⟨φ, hφ⟩ := h.2 (familyNerve f)
    refine ⟨nerveFamily φ, ?_⟩
    rw [← nerveFamily_familyNerve f, ← hφ]
    rfl

end ComplementaryLemmas.SegalPrecategory
