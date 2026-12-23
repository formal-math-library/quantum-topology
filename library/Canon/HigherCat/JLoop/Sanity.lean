import Canon.HigherCat.JLoop
import Canon.HigherCat.KTuplyMonoidal.Sanity
import Canon.HigherCat.Looping
import Canon.Lemmas.ComplementaryLemmas.JLoop.GroupNerve
import Canon.Lemmas.ComplementaryLemmas.JLoop.ZeroSquare
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Tests of loops in monoidal higher categories

The notion `HigherCat.IsJLoop` of `Canon.HigherCat.JLoop` is tested in general and on two
monoidal higher categories.

* The identity of a `j`-morphism has that morphism as its source and as its target, so the identity
  of `1_{j-1}` is a `j`-loop.
* The objects of the delooping form a connected space, so there is one unit object up to paths.
* The `j`-loops are the objects of the `j`-fold looping at the unit object.
* Maps of monoidal structures send loops to loops.
* In a monoidal `(∞, 1)`-category with one object and one cell, the nerve of the integers, the unit
  object has one endomorphism for every integer, and all of them are 1-loops, although only one
  of them has constant paths at its ends.
* In the monoidal 2-category with the two objects `1` and `Z`, the 1-loops are the two
  endomorphisms of the unit `1`, the identity and an idempotent `d` that is not the identity; the
  1-morphisms from `1` to `Z`, from `Z` to `1` and from `Z` to `Z` are not loops. The 2-loops
  are the endomorphisms of the identity of `1`, of which there are two; the identity of `d`, and
  the 2-morphisms between `d` and the identity of `1`, are not 2-loops.
-/

namespace ComplementaryLemmas

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

/-! ### Higher morphisms -/

namespace IteratedArrow

/-- The source of an identity. -/
theorem source_identity : ∀ (j : ℕ) {N : ℕ} (C : NUpleSimplicialSpace.{u} N) (h : j < N)
    (a : IteratedArrow j C), source j C (identity j C h a) = a
  | _, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _, _, _ => rfl
  | j + 1, _ + 1, C, h, ⟨x, y, b⟩ => congrArg (fun c => (⟨x, y, c⟩ : IteratedArrow (j + 1) C))
      (source_identity j (C.homSpace x y) (Nat.lt_of_succ_lt_succ h) b)

/-- The target of an identity. -/
theorem target_identity : ∀ (j : ℕ) {N : ℕ} (C : NUpleSimplicialSpace.{u} N) (h : j < N)
    (a : IteratedArrow j C), target j C (identity j C h a) = a
  | _, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _, _, _ => rfl
  | j + 1, _ + 1, C, h, ⟨x, y, b⟩ => congrArg (fun c => (⟨x, y, c⟩ : IteratedArrow (j + 1) C))
      (target_identity j (C.homSpace x y) (Nat.lt_of_succ_lt_succ h) b)

/-- The identity `1_{i+1}` of an object is the identity `1_i` of its identity arrow. -/
theorem iteratedIdentity_succ {N : ℕ} (C : NUpleSimplicialSpace.{u} (N + 1)) (x : C.Obj) :
    ∀ (i : ℕ) (h : i + 1 ≤ N + 1), iteratedIdentity C x (i + 1) h =
      ⟨x, x, iteratedIdentity (C.homSpace x x) (C.idHom x) i (Nat.le_of_succ_le_succ h)⟩
  | 0, _ => rfl
  | i + 1, h => by
    rw [iteratedIdentity, iteratedIdentity_succ C x i]
    rfl

/-- The `k`-morphism that an object of the `k`-fold looping at `x` is. -/
noncomputable def ofLoop : (k : ℕ) → {n : ℕ} → (C : NUpleSimplicialSpace.{u} (n + k)) →
    (x : C.Obj) → (iteratedLooping k C x).Obj → IteratedArrow k C
  | 0, _, _, _, b => b
  | k + 1, _, C, x, b => ⟨x, x, ofLoop k (C.homSpace x x) (C.idHom x) b⟩

/-- The ends of a morphism and the morphism itself, from an equality of higher morphisms. -/
theorem mk_eq_mk {j N : ℕ} {C : NUpleSimplicialSpace.{u} (N + 1)} {x y s t : C.Obj}
    {b : IteratedArrow j (C.homSpace x y)} {c : IteratedArrow j (C.homSpace s t)}
    (h : (⟨x, y, b⟩ : IteratedArrow (j + 1) C) = ⟨s, t, c⟩) : x = s ∧ y = t ∧ HEq b c := by
  cases h
  exact ⟨rfl, rfl, HEq.rfl⟩

/-- Different objects of the looping are different morphisms. -/
theorem ofLoop_injective : ∀ (k : ℕ) {n : ℕ} (C : NUpleSimplicialSpace.{u} (n + k)) (x : C.Obj),
    Function.Injective (ofLoop k C x)
  | 0, _, _, _ => fun _ _ h => h
  | k + 1, _, C, x => fun _ _ h =>
    ofLoop_injective k (C.homSpace x x) (C.idHom x) (eq_of_heq (mk_eq_mk h).2.2)

/-- The objects of the `(k + 1)`-fold looping at `x` are the `(k + 1)`-morphisms from `1_k` to
`1_k`. -/
theorem exists_ofLoop_eq_iff : ∀ (k : ℕ) {n : ℕ} (C : NUpleSimplicialSpace.{u} (n + (k + 1)))
    (x : C.Obj) (a : IteratedArrow (k + 1) C),
    (∃ b, ofLoop (k + 1) C x b = a) ↔
      source k C a = iteratedIdentity C x k (by omega) ∧
        target k C a = iteratedIdentity C x k (by omega)
  | 0, n, C, x, ⟨s, t, f⟩ => by
    constructor
    · rintro ⟨b, h⟩
      obtain ⟨rfl, rfl, -⟩ := mk_eq_mk h
      exact ⟨rfl, rfl⟩
    · rintro ⟨h, h'⟩
      obtain rfl : s = x := h
      obtain rfl : t = s := h'
      exact ⟨f, rfl⟩
  | k + 1, n, C, x, ⟨s, t, b⟩ => by
    rw [iteratedIdentity_succ C x k]
    constructor
    · rintro ⟨c, h⟩
      obtain ⟨rfl, rfl, hc⟩ := mk_eq_mk h
      have h' := (exists_ofLoop_eq_iff k (C.homSpace x x) (C.idHom x) b).1 ⟨c, eq_of_heq hc⟩
      exact ⟨congrArg (fun c => (⟨x, x, c⟩ : IteratedArrow (k + 1) C)) h'.1,
        congrArg (fun c => (⟨x, x, c⟩ : IteratedArrow (k + 1) C)) h'.2⟩
    · rintro ⟨h, h'⟩
      change (⟨s, t, source k (C.homSpace s t) b⟩ : IteratedArrow (k + 1) C) = _ at h
      change (⟨s, t, target k (C.homSpace s t) b⟩ : IteratedArrow (k + 1) C) = _ at h'
      obtain ⟨rfl, rfl, h₁⟩ := mk_eq_mk h
      obtain ⟨c, hc⟩ := (exists_ofLoop_eq_iff k (C.homSpace t t) (C.idHom t) b).2
        ⟨eq_of_heq h₁, eq_of_heq (mk_eq_mk h').2.2⟩
      exact ⟨c, congrArg (fun c => (⟨t, t, c⟩ : IteratedArrow (k + 2) C)) hc⟩

/-- The image of a `j`-morphism under a map of multi-simplicial spaces. -/
noncomputable def map : (j : ℕ) → {N : ℕ} → {C C' : NUpleSimplicialSpace.{u} N} → (C ⟶ C') →
    IteratedArrow j C → IteratedArrow j C'
  | 0, _, _, _, F, x => objMap F x
  | _ + 1, 0, _, _, _, a => PEmpty.elim a
  | j + 1, _ + 1, _, _, F, a =>
      ⟨objMap F a.1, objMap F a.2.1, map j (homSpaceMap F a.1 a.2.1) a.2.2⟩

/-- Maps preserve sources. -/
theorem source_map : ∀ (j : ℕ) {N : ℕ} {C C' : NUpleSimplicialSpace.{u} N} (F : C ⟶ C')
    (a : IteratedArrow (j + 1) C), source j C' (map (j + 1) F a) = map j F (source j C a)
  | _, 0, _, _, _, a => PEmpty.elim a
  | 0, _ + 1, _, _, _, _ => rfl
  | j + 1, _ + 1, _, C', F, ⟨x, y, b⟩ =>
    congrArg (fun c => (⟨objMap F x, objMap F y, c⟩ : IteratedArrow (j + 1) C'))
      (source_map j (homSpaceMap F x y) b)

/-- Maps preserve targets. -/
theorem target_map : ∀ (j : ℕ) {N : ℕ} {C C' : NUpleSimplicialSpace.{u} N} (F : C ⟶ C')
    (a : IteratedArrow (j + 1) C), target j C' (map (j + 1) F a) = map j F (target j C a)
  | _, 0, _, _, _, a => PEmpty.elim a
  | 0, _ + 1, _, _, _, _ => rfl
  | j + 1, _ + 1, _, C', F, ⟨x, y, b⟩ =>
    congrArg (fun c => (⟨objMap F x, objMap F y, c⟩ : IteratedArrow (j + 1) C'))
      (target_map j (homSpaceMap F x y) b)

/-- Maps preserve identities. -/
theorem identity_map : ∀ (j : ℕ) {N : ℕ} {C C' : NUpleSimplicialSpace.{u} N} (F : C ⟶ C')
    (h : j < N) (a : IteratedArrow j C),
    identity j C' h (map j F a) = map (j + 1) F (identity j C h a)
  | _, 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _, C', F, _, x =>
    congrArg (fun c => (⟨objMap F x, objMap F x, c⟩ : IteratedArrow 1 C'))
      (objMap_homSpaceMap_idHom F x).symm
  | j + 1, _ + 1, _, C', F, h, ⟨x, y, b⟩ =>
    congrArg (fun c => (⟨objMap F x, objMap F y, c⟩ : IteratedArrow (j + 2) C'))
      (identity_map j (homSpaceMap F x y) (Nat.lt_of_succ_lt_succ h) b)

/-- Maps preserve the iterated identities of an object. -/
theorem iteratedIdentity_map {N : ℕ} {C C' : NUpleSimplicialSpace.{u} N} (F : C ⟶ C') (x : C.Obj) :
    ∀ (i : ℕ) (h : i ≤ N),
      iteratedIdentity C' (objMap F x) i h = map i F (iteratedIdentity C x i h)
  | 0, _ => rfl
  | i + 1, h => by
    rw [iteratedIdentity, iteratedIdentity_map F x i, identity_map, iteratedIdentity]

end IteratedArrow

/-! ### Identity cells -/

/-- The degenerate cell on the cell under `1_i` is the degenerate cell on the object at the
multi-index `(1, …, 1, 0, …, 0)` with `i + 1` ones. -/
theorem identityCell_σ {N : ℕ} (C : NUpleSimplicialSpace.{u} N) (i : Fin N) (x : C.Obj) :
    ((C.slice i (cellIndex N i)).σ 0).app (op ⦋0⦌) (identityCell C i x) =
      (C.map (toZero ((sliceFunctor i (cellIndex N i)).obj ⦋1⦌)).op).app (op ⦋0⦌) x := by
  have h : toZero ((sliceFunctor i (cellIndex N i)).obj ⦋1⦌) =
      (sliceFunctor i (cellIndex N i)).map (SimplexCategory.σ 0) ≫
        toZero ((sliceFunctor i (cellIndex N i)).obj ⦋0⦌) := hom_zeroIndex_ext _ _
  rw [h, op_comp, Functor.map_comp]
  rfl

/-- Different objects have different identity cells. -/
theorem identityCell_injective {N : ℕ} (C : NUpleSimplicialSpace.{u} N) (i : Fin N) :
    Function.Injective (identityCell C i) := by
  intro x y h
  let g : zeroIndex N ⟶ (sliceFunctor i (cellIndex N i)).obj ⦋0⦌ :=
    fun l => SimplexCategory.const ⦋0⦌ _ 0
  have e : ∀ z : C.Obj, (C.map g.op).app (op ⦋0⦌) (identityCell C i z) = z := fun z => by
    have e1 : C.map (toZero ((sliceFunctor i (cellIndex N i)).obj ⦋0⦌)).op ≫ C.map g.op = 𝟙 _ := by
      rw [← C.map_comp, ← op_comp, hom_zeroIndex_ext (g ≫ toZero _) (𝟙 _), op_id, C.map_id]
    exact congrArg (fun t => t.app (op ⦋0⦌) z) e1
  rw [← e x, h, e y]

/-! ### Loops in general -/

section General

open IteratedArrow

variable {N : ℕ} {D : NUpleSimplicialSpace.{u} N} (S : KTuplyMonoidalStructure 1 D)

/-- The objects of the delooping of a monoidal structure form a connected space. So there is a unit
object, and up to paths only one. -/
theorem nonempty_unique_π₀_delooping :
    Nonempty (Unique (SSet.π₀ (S.delooping.obj (op (zeroIndex (1 + N)))))) := by
  have h : IsWeakEquivalence (toUnit (S.delooping.obj (op (zeroIndex (1 + N))))) :=
    (isJConnected_iff 0 S.delooping).1 (S.isKMonoidal.2 0 rfl) (Fin.castAdd N 0) rfl _ rfl
      fun a ha => absurd ha (Fin.not_lt_zero a)
  obtain ⟨c, -⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv (toUnit (Δ[0] : SSet.{u}))))
  refine ⟨⟨⟨c⟩, fun d => ?_⟩⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective d
  exact π₀_mk_eq_of_isWeakEquivalence_toUnit h y x

/-- The delooping of a monoidal structure has an object. -/
theorem nonempty_delooping_obj : Nonempty S.delooping.Obj :=
  let ⟨_⟩ := nonempty_unique_π₀_delooping S
  let ⟨x, _⟩ := SSet.π₀.mk_surjective
    (default : SSet.π₀ (S.delooping.obj (op (zeroIndex (1 + N)))))
  ⟨x⟩

/-- The identity of `1_{j-1}` is a `j`-loop. -/
theorem isJLoop_identity (x : S.delooping.Obj) (i : Fin N) :
    IsJLoop S i (identity i D i.isLt (iteratedIdentity D (S.unitObj x) i i.isLt.le)) :=
  ⟨x, source_identity _ _ _ _, target_identity _ _ _ _⟩

/-- A map of monoidal structures, a map of the deloopings and a map of the `N`-uple simplicial
spaces that commute with the re-indexing isomorphisms, sends the unit object to the unit
object. -/
theorem unitObj_map {D' : NUpleSimplicialSpace.{u} N} {S' : KTuplyMonoidalStructure 1 D'}
    (F : S.delooping ⟶ S'.delooping) (G : D ⟶ D')
    (h : Functor.whiskerLeft (shiftIndexFunctor 1 N).op F ≫ S'.shiftIso.hom =
      S.shiftIso.hom ≫ G) (x : S.delooping.Obj) :
    S'.unitObj (objMap F x) = objMap G (S.unitObj x) :=
  (congrArg ((S'.shiftIso.hom.app (op (zeroIndex N))).app (op ⦋0⦌)) (congrArg
    (fun t => t.app (op ⦋0⦌) x)
      (F.naturality (toZero ((shiftIndexFunctor 1 N).obj (zeroIndex N))).op))).symm.trans
    (congrArg (fun t : (shiftIndexFunctor 1 N).op ⋙ S.delooping ⟶ D' =>
      (t.app (op (zeroIndex N))).app (op ⦋0⦌)
        ((S.delooping.map (toZero ((shiftIndexFunctor 1 N).obj (zeroIndex N))).op).app
          (op ⦋0⦌) x)) h)

/-- A map of monoidal structures sends loops to loops. -/
theorem isJLoop_map {D' : NUpleSimplicialSpace.{u} N} {S' : KTuplyMonoidalStructure 1 D'}
    (F : S.delooping ⟶ S'.delooping) (G : D ⟶ D')
    (h : Functor.whiskerLeft (shiftIndexFunctor 1 N).op F ≫ S'.shiftIso.hom =
      S.shiftIso.hom ≫ G) {i : Fin N} {a : IteratedArrow (i + 1) D} (ha : IsJLoop S i a) :
    IsJLoop S' i (IteratedArrow.map (i + 1) G a) := by
  obtain ⟨x, h₁, h₂⟩ := ha
  refine ⟨objMap F x, ?_, ?_⟩
  · rw [source_map, h₁, unitObj_map S F G h x, iteratedIdentity_map]
  · rw [target_map, h₂, unitObj_map S F G h x, iteratedIdentity_map]

end General

/-- The `(k + 1)`-loops are the objects of the `(k + 1)`-fold looping at the unit object. -/
theorem isJLoop_iff_exists_ofLoop_eq {k n : ℕ} {D : NUpleSimplicialSpace.{u} (n + (k + 1))}
    (S : KTuplyMonoidalStructure 1 D) (a : IteratedArrow (k + 1) D) :
    IsJLoop S ⟨k, by omega⟩ a ↔ ∃ (x : S.delooping.Obj)
      (b : (iteratedLooping (k + 1) D (S.unitObj x)).Obj), IteratedArrow.ofLoop _ _ _ b = a :=
  exists_congr fun _ => (IteratedArrow.exists_ofLoop_eq_iff k D _ a).symm

/-! ### The nerve of the integers -/

section GroupNerve

/-- The unit object of the nerve of the integers. -/
noncomputable def integerUnit : (groupNerveSpace ℤ).Obj :=
  (groupNerveMonoidal ℤ).unitObj (nonempty_delooping_obj (groupNerveMonoidal ℤ)).some

/-- All arrows of the nerve of the integers are 1-loops. -/
theorem isJLoop_groupNerve (a : IteratedArrow 1 (groupNerveSpace ℤ)) :
    IsJLoop (groupNerveMonoidal ℤ) 0 a :=
  ⟨(nonempty_delooping_obj (groupNerveMonoidal ℤ)).some,
    (subsingleton_groupNerveSpace ℤ _).elim _ _, (subsingleton_groupNerveSpace ℤ _).elim _ _⟩

/-- In the nerve of the integers, which has one cell only at every multi-index, the unit object has
one endomorphism for every integer up to homotopy, and each of them is a 1-loop. -/
theorem exists_isJLoop_of_integer :
    ∃ ℓ : ℤ → ((groupNerveSpace ℤ).homSpace integerUnit integerUnit).Obj,
      (∀ m, IsJLoop (groupNerveMonoidal ℤ) 0 ⟨integerUnit, integerUnit, ℓ m⟩) ∧
        Function.Bijective fun m => SSet.π₀.mk (ℓ m) :=
  ⟨groupNerveArrow _ _, fun _ => isJLoop_groupNerve _, bijective_groupNerveArrow _ _⟩

/-- There is more than one 1-loop. -/
theorem exists_isJLoop_ne : ∃ a b : IteratedArrow 1 (groupNerveSpace ℤ),
    IsJLoop (groupNerveMonoidal ℤ) 0 a ∧ IsJLoop (groupNerveMonoidal ℤ) 0 b ∧ a ≠ b := by
  refine ⟨⟨integerUnit, integerUnit, groupNerveArrow _ _ 0⟩,
    ⟨integerUnit, integerUnit, groupNerveArrow _ _ 1⟩, isJLoop_groupNerve _, isJLoop_groupNerve _,
    fun h => ?_⟩
  have h' := eq_of_heq (IteratedArrow.mk_eq_mk (j := 0) (C := groupNerveSpace ℤ) h).2.2
  exact zero_ne_one ((bijective_groupNerveArrow integerUnit integerUnit).1 (congrArg _ h'))

end GroupNerve

/-! ### The monoidal 2-category of the unit and `Z` -/

section TruthValues

variable {N : ℕ} {D : NUpleSimplicialSpace.{u} (N + 1)} (V : ArrowTruthValues D)

/-- When truth values determine objects and arrows, an arrow is the identity of an object of truth
value `true` exactly when it has that truth value. -/
theorem ArrowTruthValues.eq_identity_iff {a b x : D.Obj} (f : (D.homSpace a b).Obj)
    (hx : V.obj x = true) : (⟨a, b, f⟩ : IteratedArrow 1 D) =
      IteratedArrow.iteratedIdentity D x 1 (Nat.le_add_left 1 N) ↔ V.arrow a b f = true := by
  constructor
  · intro h
    obtain ⟨rfl, rfl, hf⟩ := IteratedArrow.mk_eq_mk (j := 0) h
    obtain rfl := eq_of_heq hf
    exact (V.id _).trans hx
  · intro h
    obtain ⟨ha, hb⟩ := V.le a b f h
    obtain rfl := V.obj_injective (ha.trans hx.symm)
    obtain rfl := V.obj_injective (hb.trans hx.symm)
    obtain rfl := V.arrow_injective _ _ (h.trans (ha.symm.trans (V.id _).symm))
    rfl

/-- Then an arrow is a 1-loop exactly when both its ends have truth value `true`. -/
theorem ArrowTruthValues.isJLoop_zero_iff (S : KTuplyMonoidalStructure 1 D)
    (x : S.delooping.Obj) (hS : ∀ x, V.obj (S.unitObj x) = true) {a b : D.Obj}
    (f : (D.homSpace a b).Obj) :
    IsJLoop S 0 ⟨a, b, f⟩ ↔ V.obj a = true ∧ V.obj b = true := by
  constructor
  · rintro ⟨x, h, h'⟩
    exact ⟨(congrArg V.obj h).trans (hS x), (congrArg V.obj h').trans (hS x)⟩
  · rintro ⟨h, h'⟩
    exact ⟨x, V.obj_injective (h.trans (hS x).symm), V.obj_injective (h'.trans (hS x).symm)⟩

end TruthValues

section TwoDimensional

variable {N : ℕ} {D : NUpleSimplicialSpace.{u} (N + 2)} (V : ArrowTruthValues D)
  (S : KTuplyMonoidalStructure 1 D) (x : S.delooping.Obj) (hS : ∀ x, V.obj (S.unitObj x) = true)
  {a b : D.Obj} {f g : (D.homSpace a b).Obj} (t : ((D.homSpace a b).homSpace f g).Obj)

include x hS

/-- Then an arrow between arrows is a 2-loop exactly when these have truth value `true`. -/
theorem ArrowTruthValues.isJLoop_one_iff :
    IsJLoop S 1 ⟨a, b, f, g, t⟩ ↔ V.arrow a b f = true ∧ V.arrow a b g = true := by
  constructor
  · rintro ⟨x, h, h'⟩
    exact ⟨(V.eq_identity_iff f (hS x)).1 h, (V.eq_identity_iff g (hS x)).1 h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨x, (V.eq_identity_iff f (hS x)).2 h, (V.eq_identity_iff g (hS x)).2 h'⟩

include t in
/-- Then an arrow from an identity to an arrow of truth value `false` is no 2-loop. -/
theorem ArrowTruthValues.exists_source_eq (u : D.Obj) (hf : V.arrow a b f = true)
    (hg : V.arrow a b g = false) (hu : V.obj u = true) : ∃ c : IteratedArrow 2 D,
      IteratedArrow.source 1 D c = IteratedArrow.iteratedIdentity D u 1 (Nat.le_add_left 1 _) ∧
        ¬ IsJLoop S 1 c :=
  ⟨⟨a, b, f, g, t⟩, (V.eq_identity_iff f hu).2 hf, fun h =>
    Bool.false_ne_true (hg.symm.trans ((V.isJLoop_one_iff S x hS t).1 h).2)⟩

include t in
/-- Then an arrow from an arrow of truth value `false` to an identity is no 2-loop. -/
theorem ArrowTruthValues.exists_target_eq (u : D.Obj) (hf : V.arrow a b f = false)
    (hg : V.arrow a b g = true) (hu : V.obj u = true) : ∃ c : IteratedArrow 2 D,
      IteratedArrow.target 1 D c = IteratedArrow.iteratedIdentity D u 1 (Nat.le_add_left 1 _) ∧
        ¬ IsJLoop S 1 c :=
  ⟨⟨a, b, f, g, t⟩, (V.eq_identity_iff g hu).2 hg, fun h =>
    Bool.false_ne_true (hf.symm.trans ((V.isJLoop_one_iff S x hS t).1 h).1)⟩

/-- Then two different arrows between arrows of truth value `true` are two 2-loops. -/
theorem ArrowTruthValues.exists_isJLoop_ne (hf : V.arrow a b f = true) (hg : V.arrow a b g = true)
    {t' : ((D.homSpace a b).homSpace f g).Obj} (h : t ≠ t') :
    ∃ c c' : IteratedArrow 2 D, c ≠ c' ∧ IsJLoop S 1 c ∧ IsJLoop S 1 c' := by
  refine ⟨⟨a, b, f, g, t⟩, ⟨a, b, f, g, t'⟩, fun e => h ?_, (V.isJLoop_one_iff S x hS t).2 ⟨hf, hg⟩,
    (V.isJLoop_one_iff S x hS t').2 ⟨hf, hg⟩⟩
  exact eq_of_heq (IteratedArrow.mk_eq_mk (j := 0)
    (eq_of_heq (IteratedArrow.mk_eq_mk (j := 1) e).2.2)).2.2

end TwoDimensional

section ZeroSquare

open CobordismLurie

/-- A 1-morphism is a 1-loop exactly when both its objects are the unit object `1`. -/
theorem isJLoop_squareArrow_iff {a b : (zeroSquareSpace 1).Obj} (f : (squareHom a b).Obj) :
    IsJLoop zeroSquareTensor 0 ⟨a, b, f⟩ ↔ squareObjVal a = true ∧ squareObjVal b = true :=
  squareTruthValues.isJLoop_zero_iff zeroSquareTensor zeroSquareMonoidal.base squareObjVal_unit f

/-- The unit object `1` has an endomorphism that is not the identity and is a 1-loop. -/
theorem exists_isJLoop_idempotent :
    ∃ d : (squareHom (truthObject true) (truthObject true)).Obj,
      squareVal d = false ∧ IsJLoop zeroSquareTensor 0 ⟨_, _, d⟩ :=
  (exists_squareVal_eq_false _ _).imp fun d hd => ⟨hd, (isJLoop_squareArrow_iff d).2
    ⟨squareObjVal_truthObject true, squareObjVal_truthObject true⟩⟩

/-- There are 1-morphisms from `1` to `Z`, and they are not loops, although their source is the unit
object. -/
theorem exists_not_isJLoop_to_Z :
    ∃ f : (squareHom (truthObject true) (truthObject false)).Obj,
      ¬ IsJLoop zeroSquareTensor 0 ⟨_, _, f⟩ :=
  (exists_squareVal_eq_false _ _).imp fun f _ h => Bool.false_ne_true
    ((squareObjVal_truthObject false).symm.trans ((isJLoop_squareArrow_iff f).1 h).2)

/-- There are 1-morphisms from `Z` to `1`, and they are not loops, although their target is the unit
object. -/
theorem exists_not_isJLoop_from_Z :
    ∃ f : (squareHom (truthObject false) (truthObject true)).Obj,
      ¬ IsJLoop zeroSquareTensor 0 ⟨_, _, f⟩ :=
  (exists_squareVal_eq_false _ _).imp fun f _ h => Bool.false_ne_true
    ((squareObjVal_truthObject false).symm.trans ((isJLoop_squareArrow_iff f).1 h).1)

/-- The endomorphisms of `Z` are not loops, although their source and their target agree. -/
theorem not_isJLoop_at_Z (f : (squareHom (truthObject false) (truthObject false)).Obj) :
    ¬ IsJLoop zeroSquareTensor 0 ⟨_, _, f⟩ := fun h =>
  Bool.false_ne_true ((squareObjVal_truthObject false).symm.trans
    ((isJLoop_squareArrow_iff f).1 h).1)

/-- The identity of `1`. -/
noncomputable abbrev unitSquareArrow : (squareHom (truthObject true) (truthObject true)).Obj :=
  idHom (n := 0 + 1) (zeroSquareSpace 1) (truthObject true)

/-- The truth value of the identity of `1`. -/
theorem squareVal_unitSquareArrow : squareVal unitSquareArrow = true :=
  (squareVal_idHom _).trans (squareObjVal_truthObject true)

/-- The identity of `1` has two different endomorphisms, and both are 2-loops. -/
theorem exists_two_isJLoop : ∃ c c' : IteratedArrow 2 (zeroSquareSpace 1),
    c ≠ c' ∧ IsJLoop zeroSquareTensor 1 c ∧ IsJLoop zeroSquareTensor 1 c' := by
  obtain ⟨t, t', h⟩ := exists_ne_squareCell squareVal_unitSquareArrow squareVal_unitSquareArrow
  exact squareTruthValues.exists_isJLoop_ne (N := 0) zeroSquareTensor zeroSquareMonoidal.base
    squareObjVal_unit t squareVal_unitSquareArrow squareVal_unitSquareArrow h

/-- There is a 2-morphism from the identity of `1` to the idempotent `d`, and it is no 2-loop,
although its source is the identity of the unit object. -/
theorem exists_not_isJLoop_to_idempotent : ∃ c : IteratedArrow 2 (zeroSquareSpace 1),
    IteratedArrow.source 1 (zeroSquareSpace 1) c =
        IteratedArrow.iteratedIdentity (zeroSquareSpace 1) (truthObject true) 1 (by decide) ∧
      ¬ IsJLoop zeroSquareTensor 1 c := by
  obtain ⟨d, hd⟩ := exists_squareVal_eq_false (truthObject true) (truthObject true)
  obtain ⟨t⟩ := nonempty_squareCell unitSquareArrow d
  exact squareTruthValues.exists_source_eq (N := 0) zeroSquareTensor zeroSquareMonoidal.base
    squareObjVal_unit t (truthObject true) squareVal_unitSquareArrow hd (squareObjVal_truthObject true)

/-- There is a 2-morphism from the idempotent `d` to the identity of `1`, and it is no 2-loop,
although its target is the identity of the unit object. -/
theorem exists_not_isJLoop_from_idempotent : ∃ c : IteratedArrow 2 (zeroSquareSpace 1),
    IteratedArrow.target 1 (zeroSquareSpace 1) c =
        IteratedArrow.iteratedIdentity (zeroSquareSpace 1) (truthObject true) 1 (by decide) ∧
      ¬ IsJLoop zeroSquareTensor 1 c := by
  obtain ⟨d, hd⟩ := exists_squareVal_eq_false (truthObject true) (truthObject true)
  obtain ⟨t⟩ := nonempty_squareCell d unitSquareArrow
  exact squareTruthValues.exists_target_eq (N := 0) zeroSquareTensor zeroSquareMonoidal.base
    squareObjVal_unit t (truthObject true) hd squareVal_unitSquareArrow (squareObjVal_truthObject true)

end ZeroSquare

end ComplementaryLemmas
