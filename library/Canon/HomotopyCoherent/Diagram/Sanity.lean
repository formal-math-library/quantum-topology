import Canon.HomotopyCoherent.Diagram
import Canon.Lemmas.HomotopyCoherent.Reduce
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.Basic

/-!
# Tests for homotopy coherent diagrams

Values of the operations on sequences of parameters; the maps of an identity morphism and of
two composable morphisms, which are compatible with composition up to a homotopy; the diagram
of a commutative diagram of pointed spaces; a family of maps that is not a diagram; a diagram
is determined by its maps on the sequences of non-identity morphisms, and, where these
sequences have bounded length, maps on them that satisfy the last two cases of the
compatibility condition are the maps of exactly one diagram; a diagram on the chain
`0 < 1 < 2` that does not commute; a diagram on the chain `0 < 1 < 2 < 3` whose map of the
sequence of three morphisms is a family on a square.
-/

namespace HomotopyCoherentDiagram

namespace DiagramSanity

universe v u w

open CategoryTheory

/-- Value. Removing the term of index `1` keeps the term of index `0`. -/
theorem skip_one_zero (t : ℕ → unitInterval) : skip 1 t 0 = t 0 :=
  rfl

/-- Value. Removing the term of index `1` moves the term of index `2` to index `1`. -/
theorem skip_one_one (t : ℕ → unitInterval) : skip 1 t 1 = t 2 :=
  rfl

/-- Value. Removing the first term shifts the sequence. -/
theorem skip_zero_apply (t : ℕ → unitInterval) (j : ℕ) : skip 0 t j = t (j + 1) :=
  rfl

/-- Value. Merging the terms of indices `1` and `2` keeps the term of index `0`. -/
theorem merge_one_zero (t : ℕ → unitInterval) : merge 1 t 0 = t 0 :=
  rfl

/-- Value. Merging the terms of indices `1` and `2` puts their product at index `1`. -/
theorem merge_one_one (t : ℕ → unitInterval) : merge 1 t 1 = t 1 * t 2 :=
  rfl

/-- Value. Merging the terms of indices `1` and `2` moves the term of index `3` to
index `2`. -/
theorem merge_one_two (t : ℕ → unitInterval) : merge 1 t 2 = t 3 :=
  rfl

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {base : ∀ c, X c}

/-- Property. The sequence that consists of one identity morphism gives the identity map. -/
theorem map_id (G : HomotopyCoherentDiagram X base) (x : C)
    (t : Fin ((𝟙 x : x ⟶ x).toPath.length - 1) → unitInterval) (a : X x) :
    G.map (𝟙 x : x ⟶ x).toPath (t, a) = a := by
  have ht : t = fun _ => 0 := funext fun j => j.elim0
  subst ht
  exact (G.map_id_last (Quiver.Path.nil : Quiver.Path x x) (fun _ => 0) a).trans
    (G.map_nil x _ a)

/-- Property. The base point lies in the image of every map of the diagram. -/
theorem exists_map_eq_base (G : HomotopyCoherentDiagram X base) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) : ∃ a, G.map p (t, a) = base y :=
  ⟨base x, G.map_base p t⟩

/-- Property. Where the parameter is `0`, the map of two composable morphisms is the
composite of their maps. -/
theorem map_pair_zero (G : HomotopyCoherentDiagram X base) {x y z : C} (f : x ⟶ y) (g : y ⟶ z)
    (a : X x) :
    G.map (f.toPath.comp g.toPath) (fun _ => 0, a) =
      G.map g.toPath (fun _ => 0, G.map f.toPath (fun _ => 0, a)) :=
  G.map_zero f.toPath g.toPath (fun _ => 0) a rfl

/-- Property. Where the parameter is `1`, the map of two composable morphisms is the map of
their composite. -/
theorem map_pair_one (G : HomotopyCoherentDiagram X base) {x y z : C} (f : x ⟶ y) (g : y ⟶ z)
    (a : X x) :
    G.map (f.toPath.comp g.toPath) (fun _ => 1, a) = G.map (f ≫ g).toPath (fun _ => 0, a) := by
  have h := G.map_one Quiver.Path.nil f g Quiver.Path.nil (fun _ => 1) a rfl
  have hl : G.map (f.toPath.comp g.toPath) (fun _ => 1, a) =
      G.map ((Quiver.Path.nil.cons f).comp (g.toPath.comp Quiver.Path.nil))
        (fun _ : Fin (((Quiver.Path.nil.cons f).comp (g.toPath.comp Quiver.Path.nil)).length - 1)
          => (1 : unitInterval), a) := rfl
  rw [hl, h]
  congr 2
  funext j
  exact j.elim0

/-- The map of one morphism in a homotopy coherent diagram. -/
def mapHom (G : HomotopyCoherentDiagram X base) {x y : C} (f : x ⟶ y) : C(X x, X y) :=
  (G.map f.toPath).comp ((ContinuousMap.const (X x) fun _ => 0).prodMk (ContinuousMap.id (X x)))

/-- Property. The map of an identity morphism is the identity map. -/
theorem mapHom_id (G : HomotopyCoherentDiagram X base) (x : C) :
    mapHom G (𝟙 x) = ContinuousMap.id (X x) := by
  ext a
  exact map_id G x _ a

/-- Property. A homotopy coherent diagram commutes up to homotopy: the composite of the maps
of `f` and of `g` is homotopic to the map of `f ≫ g`, by a homotopy that fixes the base
point. -/
theorem homotopicRel_mapHom_comp (G : HomotopyCoherentDiagram X base) {x y z : C} (f : x ⟶ y)
    (g : y ⟶ z) :
    ContinuousMap.HomotopicRel ((mapHom G g).comp (mapHom G f)) (mapHom G (f ≫ g)) {base x} := by
  refine ⟨{
    toFun := fun q => G.map (f.toPath.comp g.toPath) (fun _ => q.1, q.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun a => map_pair_zero G f g a
    map_one_left := fun a => map_pair_one G f g a
    prop' := ?_ }⟩
  rintro s a rfl
  exact (G.map_base (f.toPath.comp g.toPath) _).trans
    ((G.map_base g.toPath _).symm.trans
      (congrArg (fun b => G.map g.toPath (_, b)) (G.map_base f.toPath _).symm))

/-- Example 4.8. A commutative diagram of pointed spaces, viewed as a homotopy coherent
diagram: the map of a sequence of morphisms is the map of its composite, for all values of the
parameters. -/
def ofFunctor (F : C ⥤ TopCat.{w}) (pt : ∀ c, F.obj c)
    (hpt : ∀ {x y : C} (f : x ⟶ y), F.map f (pt x) = pt y) :
    HomotopyCoherentDiagram (fun c => F.obj c) pt where
  map p := ⟨fun q => F.map (composePath p) q.2, by fun_prop⟩
  map_base p _ := hpt (composePath p)
  map_nil x _ a := by
    change F.map (composePath Quiver.Path.nil) a = a
    simp
  map_zero p q _ a _ := by
    change F.map (composePath (p.comp q)) a = F.map (composePath q) (F.map (composePath p) a)
    simp [composePath_comp]
  map_one p f g q _ a _ := by
    change F.map (composePath ((p.cons f).comp (g.toPath.comp q))) a =
      F.map (composePath ((p.cons (f ≫ g)).comp q)) a
    simp [composePath_comp]
  map_id_first q _ a := by
    change F.map (composePath ((𝟙 _ : _ ⟶ _).toPath.comp q)) a = F.map (composePath q) a
    simp [composePath_comp]
  map_id_middle p q _ a _ _ := by
    change F.map (composePath (p.comp ((𝟙 _ : _ ⟶ _).toPath.comp q))) a =
      F.map (composePath (p.comp q)) a
    simp [composePath_comp]
  map_id_last p _ a := by
    change F.map (composePath (p.cons (𝟙 _))) a = F.map (composePath p) a
    simp

/-- Value. In the diagram of a commutative diagram, the map of two composable morphisms is
the map of their composite for every value of the parameter. -/
theorem ofFunctor_map_pair (F : C ⥤ TopCat.{w}) (pt : ∀ c, F.obj c)
    (hpt : ∀ {x y : C} (f : x ⟶ y), F.map f (pt x) = pt y) {x y z : C} (f : x ⟶ y) (g : y ⟶ z)
    (s : unitInterval) (a : F.obj x) :
    (ofFunctor F pt hpt).map (f.toPath.comp g.toPath) (fun _ => s, a) = F.map (f ≫ g) a := by
  change F.map (composePath (f.toPath.comp g.toPath)) a = F.map (f ≫ g) a
  simp

/-- Non-example. On a space with two points, the maps that send everything to the base
point do not form a homotopy coherent diagram: the empty sequence gives the identity map. -/
theorem not_forall_map_eq_base :
    ¬ ∃ G : HomotopyCoherentDiagram (C := Discrete PUnit.{1}) (fun _ => Bool) fun _ => false,
      ∀ {x y : Discrete PUnit.{1}} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval)
        (a : Bool), G.map p (t, a) = false := by
  rintro ⟨G, h⟩
  have h1 := G.map_nil ⟨PUnit.unit⟩ (fun _ => 0) true
  rw [h] at h1
  exact Bool.false_ne_true h1

/-- Property (Observation 4.12). A homotopy coherent diagram is determined by its maps on the
sequences of non-identity morphisms. -/
theorem map_eq_of_forall_noIdentity (G G' : HomotopyCoherentDiagram X base)
    (h : ∀ {x y : C} (p : Quiver.Path x y), Burnside.NoIdentity p → G.map p = G'.map p)
    {x y : C} (p : Quiver.Path x y) : G.map p = G'.map p :=
  map_eq_of_noIdentity G G' h p

/-- Maps on the sequences of non-identity morphisms of `C`: for every sequence `p` of `n`
composable non-identity morphisms from `x` to `y`, a continuous map
`[0, 1]^(n - 1) × X x → X y`. -/
abbrev NoIdentityMaps (X : C → Type w) [∀ c, TopologicalSpace (X c)] : Type _ :=
  ∀ ⦃x y : C⦄ (p : Quiver.Path x y), Burnside.NoIdentity p →
    C((Fin (p.length - 1) → unitInterval) × X x, X y)

/-- The fourth case of (4.7) on the sequences of non-identity morphisms: where the parameter
between two nonempty parts of a sequence is `0`, the map of the sequence is the map of the
second part after the map of the first part. -/
def ZeroCase (M : NoIdentityMaps X) : Prop :=
  ∀ ⦃x y z : C⦄ (p : Quiver.Path x y) (q : Quiver.Path y z) (hp : Burnside.NoIdentity p)
    (hq : Burnside.NoIdentity q) (hpq : Burnside.NoIdentity (p.comp q)) (t : ℕ → unitInterval)
    (a : X x), 0 < p.length → 0 < q.length → t (p.length - 1) = 0 →
      M (p.comp q) hpq (fun j => t j, a) =
        M q hq (fun j => t (p.length + j), M p hp (fun j => t j, a))

/-- The fifth case of (4.7) on the sequences of non-identity morphisms: where the parameter
between two consecutive morphisms `f` and `g` is `1`, the map of the sequence is the map of
the sequence in which `f` and `g` are composed, without that parameter. -/
def OneCase (M : NoIdentityMaps X) : Prop :=
  ∀ ⦃w x y z z' : C⦄ (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z) (q : Quiver.Path z z')
    (h : Burnside.NoIdentity ((p.cons f).comp (g.toPath.comp q)))
    (h' : Burnside.NoIdentity ((p.cons (f ≫ g)).comp q)) (t : ℕ → unitInterval) (a : X w),
    t p.length = 1 →
      M ((p.cons f).comp (g.toPath.comp q)) h (fun j => t j, a) =
        M ((p.cons (f ≫ g)).comp q) h' (fun j => skip p.length t j, a)

/-- Property (Observation 4.12, second part). Let the sequences of composable non-identity
morphisms of `C` have length at most `m`. Maps on these sequences that keep the base points,
are the identity on the empty sequences and satisfy the last two cases of (4.7) are the maps,
on these sequences, of exactly one homotopy coherent diagram. -/
theorem existsUnique_map_eq_of_noIdentity {m : ℕ} (hC : Burnside.ChainLengthLE C m)
    (M : NoIdentityMaps X)
    (hbase : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hp : Burnside.NoIdentity p)
      (t : Fin (p.length - 1) → unitInterval), M p hp (t, base x) = base y)
    (hnil : ∀ (x : C) (h : Burnside.NoIdentity (Quiver.Path.nil : Quiver.Path x x))
      (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval) (a : X x),
      M Quiver.Path.nil h (t, a) = a)
    (h0 : ZeroCase M) (h1 : OneCase M) :
    ∃! D : HomotopyCoherentDiagram X base,
      ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hp : Burnside.NoIdentity p), D.map p = M p hp := by
  obtain ⟨D, hD⟩ := exists_of_noIdentity_map_eq M hC hbase hnil h0 h1
  have hD' : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hp : Burnside.NoIdentity p),
      D.map p = M p hp := fun x y p hp => by
    ext ⟨t, a⟩
    obtain ⟨t', rfl⟩ := exists_eq_restrict t
    exact hD p hp t' a
  refine ⟨D, hD', fun D' hD'' => ?_⟩
  have key : ∀ {x y : C} (p : Quiver.Path x y), D'.map p = D.map p := fun p =>
    map_eq_of_noIdentity D' D (fun q hq => (hD'' q hq).trans (hD' q hq).symm) p
  obtain ⟨f, _, _, _, _, _, _, _⟩ := D
  obtain ⟨f', _, _, _, _, _, _, _⟩ := D'
  have : @f' = @f := by
    funext x y p
    exact key p
  subst this
  rfl

/-- Example. On a partially ordered set, the identity maps and the constant maps to the base
points form a homotopy coherent diagram: its map of a sequence between different elements is
constant. -/
theorem constant_map_eq_base {P : Type u} [PartialOrder P] (X : P → Type w)
    [∀ c, TopologicalSpace (X c)] (base : ∀ c, X c) {x y : P} (h : x ≠ y) (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a : X x) :
    (constant X base).map p (t, a) = base y :=
  constant_map_of_ne X base h p t a

/-- The maps on the sequences of non-identity morphisms of the chain `0 < 1 < 2`, with the unit
interval at every object: the homotopy `(s, a) ↦ (1 - s) a` on a sequence of two morphisms, the
constant map `0` on the morphism `0 < 2`, and the identity map on the other sequences. -/
noncomputable def chainMap ⦃x y : Fin 3⦄ (p : Quiver.Path x y) (_ : Burnside.NoIdentity p) :
    C((Fin (p.length - 1) → unitInterval) × unitInterval, unitInterval) :=
  if h : p.length = 2 then
    ⟨fun q => unitInterval.symm (q.1 ⟨0, by omega⟩) * q.2,
      (unitInterval.continuous_symm.comp
        ((continuous_apply (⟨0, by omega⟩ : Fin (p.length - 1))).comp continuous_fst)).mul
        continuous_snd⟩
  else if x = 0 ∧ y = 2 then ⟨fun _ => 0, continuous_const⟩
  else ⟨fun q => q.2, continuous_snd⟩

theorem chainMap_of_length_eq_two {x y : Fin 3} (p : Quiver.Path x y) (hp : Burnside.NoIdentity p)
    (h : p.length = 2) (t : ℕ → unitInterval) (a : unitInterval) :
    chainMap p hp (fun j => t j, a) = unitInterval.symm (t 0) * a := by
  rw [chainMap, dif_pos h]
  rfl

theorem chainMap_of_zero_two {y : Fin 3} (p : Quiver.Path (0 : Fin 3) y)
    (hp : Burnside.NoIdentity p) (h : p.length ≠ 2) (hy : y = 2)
    (t : Fin (p.length - 1) → unitInterval) (a : unitInterval) : chainMap p hp (t, a) = 0 := by
  rw [chainMap, dif_neg h, if_pos ⟨rfl, hy⟩]
  rfl

theorem chainMap_of_not {x y : Fin 3} (p : Quiver.Path x y) (hp : Burnside.NoIdentity p)
    (h : p.length ≠ 2) (hxy : ¬(x = 0 ∧ y = 2)) (t : Fin (p.length - 1) → unitInterval)
    (a : unitInterval) : chainMap p hp (t, a) = a := by
  rw [chainMap, dif_neg h, if_neg hxy]
  rfl

/-- Along a sequence of non-identity morphisms of the chain `0 < 1 < 2` the objects grow at
least by the length of the sequence. -/
theorem val_add_length_le {x y : Fin 3} (p : Quiver.Path x y) (hp : Burnside.NoIdentity p) :
    x.val + p.length ≤ y.val :=
  Burnside.rank_add_length_le_of_strictMono (fun i : Fin 3 => i.val) (fun _ _ h => h) p hp

/-- Example. A homotopy coherent diagram that does not commute. On the chain `0 < 1 < 2`, with
the unit interval, based at `0`, at every object, there is a diagram whose maps of `0 < 1` and
of `1 < 2` are the identity, whose map of `0 < 2` is constant, and whose map of the sequence
`0 < 1 < 2` is the homotopy `(s, a) ↦ (1 - s) a` from the composite of the first two maps to
the third. -/
theorem exists_not_commutative :
    ∃ D : HomotopyCoherentDiagram (fun _ : Fin 3 => unitInterval) (fun _ => 0),
      (∀ a, D.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)).toPath (fun _ => 0, a) = a) ∧
      (∀ a, D.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)).toPath (fun _ => 0, a) = a) ∧
      (∀ a, D.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)).toPath (fun _ => 0, a) = 0) ∧
      ∀ s a, D.map ((homOfLE (show (0 : Fin 3) ≤ 1 by decide)).toPath.comp
        (homOfLE (show (1 : Fin 3) ≤ 2 by decide)).toPath) (fun _ => s, a) =
          unitInterval.symm s * a := by
  have hbase : ∀ ⦃x y : Fin 3⦄ (p : Quiver.Path x y) (hp : Burnside.NoIdentity p)
      (t : Fin (p.length - 1) → unitInterval), chainMap p hp (t, (0 : unitInterval)) = 0 := by
    intro x y p hp t
    by_cases h : p.length = 2
    · rw [chainMap, dif_pos h]
      exact mul_zero _
    · by_cases hxy : x = 0 ∧ y = 2
      · obtain ⟨rfl, hy⟩ := hxy
        exact chainMap_of_zero_two p hp h hy t 0
      · exact chainMap_of_not p hp h hxy t 0
  have hnil : ∀ (x : Fin 3) (h : Burnside.NoIdentity (Quiver.Path.nil : Quiver.Path x x))
      (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval)
      (a : unitInterval), chainMap Quiver.Path.nil h (t, a) = a := by
    intro x h t a
    refine chainMap_of_not _ h (by simp) ?_ t a
    rintro ⟨h0, h2⟩
    rw [h0] at h2
    exact absurd h2 (by decide)
  have hzero : ∀ ⦃x y z : Fin 3⦄ (p : Quiver.Path x y) (q : Quiver.Path y z)
      (hp : Burnside.NoIdentity p) (hq : Burnside.NoIdentity q)
      (hpq : Burnside.NoIdentity (p.comp q)) (t : ℕ → unitInterval) (a : unitInterval),
      0 < p.length → 0 < q.length → t (p.length - 1) = 0 →
        chainMap (p.comp q) hpq (fun j => t j, a) =
          chainMap q hq (fun j => t (p.length + j), chainMap p hp (fun j => t j, a)) := by
    intro x y z p q hp hq hpq t a hpl hql ht
    have h₁ := val_add_length_le p hp
    have h₂ := val_add_length_le q hq
    have hz := z.isLt
    have hpl1 : p.length = 1 := by omega
    have hql1 : q.length = 1 := by omega
    have hx : x.val = 0 := by omega
    have hy : y.val = 1 := by omega
    rw [chainMap_of_length_eq_two _ hpq (by rw [Quiver.Path.length_comp]; omega) t a,
      chainMap_of_not p hp (by omega) (fun h => by rw [h.2] at hy; simp at hy) _ a,
      chainMap_of_not q hq (by omega) (fun h => by rw [h.1] at hy; simp at hy) _ a]
    rw [hpl1] at ht
    rw [ht, unitInterval.symm_zero, one_mul]
  have hone : ∀ ⦃w x y z z' : Fin 3⦄ (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
      (q : Quiver.Path z z') (h : Burnside.NoIdentity ((p.cons f).comp (g.toPath.comp q)))
      (h' : Burnside.NoIdentity ((p.cons (f ≫ g)).comp q)) (t : ℕ → unitInterval)
      (a : unitInterval), t p.length = 1 →
        chainMap ((p.cons f).comp (g.toPath.comp q)) h (fun j => t j, a) =
          chainMap ((p.cons (f ≫ g)).comp q) h' (fun j => skip p.length t j, a) := by
    intro w x y z z' p f g q h h' t a ht
    have h₁ := val_add_length_le _ h
    have h₂ := val_add_length_le _ h'
    have hz := z'.isLt
    have hlen : ((p.cons f).comp (g.toPath.comp q)).length = p.length + 2 + q.length := by
      rw [Quiver.Path.length_comp, Quiver.Path.length_comp, Quiver.Path.length_cons,
        Quiver.Path.length_toPath]
      omega
    have hlen' : ((p.cons (f ≫ g)).comp q).length = p.length + 1 + q.length := by
      rw [Quiver.Path.length_comp, Quiver.Path.length_cons]
    have hpl : p.length = 0 := by omega
    have hw : w = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have hz' : z' = 2 := Fin.ext (by simp only [Fin.val_two]; omega)
    subst hw
    rw [chainMap_of_length_eq_two _ h (by omega) t a,
      chainMap_of_zero_two _ h' (by omega) hz' _ a]
    rw [hpl] at ht
    rw [ht, unitInterval.symm_one, zero_mul]
  obtain ⟨D, hD⟩ := exists_of_noIdentity_map_eq chainMap (Burnside.chainLengthLE_fin 2) hbase
    hnil hzero hone
  have hne : ∀ {x y : Fin 3} (hxy : x ≤ y), x ≠ y →
      Burnside.NoIdentity (homOfLE hxy).toPath := fun hxy hne =>
    (Burnside.noIdentity_toPath _).2 fun h => absurd h hne
  have h01 := hne (show (0 : Fin 3) ≤ 1 by decide) (by decide)
  have h12 := hne (show (1 : Fin 3) ≤ 2 by decide) (by decide)
  have h02 := hne (show (0 : Fin 3) ≤ 2 by decide) (by decide)
  refine ⟨D, fun a => ?_, fun a => ?_, fun a => ?_, fun s a => ?_⟩
  · exact (hD _ h01 (fun _ => 0) a).trans
      (chainMap_of_not _ h01 (by decide) (by decide) _ a)
  · exact (hD _ h12 (fun _ => 0) a).trans
      (chainMap_of_not _ h12 (by decide) (by decide) _ a)
  · exact (hD _ h02 (fun _ => 0) a).trans
      (chainMap_of_zero_two _ h02 (by decide) rfl _ a)
  · exact (hD _ ((Burnside.noIdentity_comp _ _).2 ⟨h01, h12⟩) (fun _ => s) a).trans
      (chainMap_of_length_eq_two _ _ rfl (fun _ => s) a)

/-- The coefficient of the map of a sequence of `n` non-identity morphisms of the chain
`0 < 1 < 2 < 3` that climbs `d` steps, at the parameters `u` and `v`: `1` on the empty sequence
and on a morphism `i < i + 1`, `0` on the other morphisms, `1 - u` on `i < i + 1 < i + 2`,
`u (1 - u)` on the other sequences of two morphisms, and `(1 - u) (1 - v) + u v (2 - u - v)` on
`0 < 1 < 2 < 3`. -/
def squareCoeff (n d : ℕ) (u v : ℝ) : ℝ :=
  match n with
  | 0 => 1
  | 1 => if d = 1 then 1 else 0
  | 2 => if d = 2 then 1 - u else u * (1 - u)
  | 3 => (1 - u) * (1 - v) + u * v * (2 - u - v)
  | _ => 0

theorem continuous_squareCoeff (n d : ℕ) :
    Continuous fun uv : ℝ × ℝ => squareCoeff n d uv.1 uv.2 := by
  unfold squareCoeff
  split
  · exact continuous_const
  · exact continuous_const
  · split_ifs <;> fun_prop
  · fun_prop
  · exact continuous_const

/-- The maps on the sequences of non-identity morphisms of the chain `0 < 1 < 2 < 3`, with the
real line at every object: multiplication by the coefficient `squareCoeff` at the first two
parameters. -/
noncomputable def squareMap ⦃x y : Fin 4⦄ (p : Quiver.Path x y) (_ : Burnside.NoIdentity p) :
    C((Fin (p.length - 1) → unitInterval) × ℝ, ℝ) :=
  ⟨fun q => squareCoeff p.length (y.val - x.val)
      (if h : 0 < p.length - 1 then (q.1 ⟨0, h⟩ : ℝ) else 0)
      (if h : 1 < p.length - 1 then (q.1 ⟨1, h⟩ : ℝ) else 0) * q.2, by
    have hU : ∀ i : ℕ, Continuous fun q : (Fin (p.length - 1) → unitInterval) × ℝ =>
        (if h : i < p.length - 1 then (q.1 ⟨i, h⟩ : ℝ) else 0) := by
      intro i
      split_ifs with h
      · exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst)
      · exact continuous_const
    exact ((continuous_squareCoeff _ _).comp ((hU 0).prodMk (hU 1))).mul continuous_snd⟩

theorem squareMap_apply {x y : Fin 4} (p : Quiver.Path x y) (hp : Burnside.NoIdentity p)
    (t : ℕ → unitInterval) (a : ℝ) :
    squareMap p hp (fun j => t j, a) = squareCoeff p.length (y.val - x.val) (t 0) (t 1) * a := by
  change squareCoeff p.length (y.val - x.val)
    (if h : 0 < p.length - 1 then ((t 0 : unitInterval) : ℝ) else 0)
    (if h : 1 < p.length - 1 then ((t 1 : unitInterval) : ℝ) else 0) * a = _
  congr 1
  generalize p.length = n
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => simp [squareCoeff]
  | 3 => simp [squareCoeff]
  | n + 4 => rfl

/-- The coefficients are multiplicative where the parameter between two parts is `0`. -/
theorem squareCoeff_add (np nq dp dq : ℕ) (t : ℕ → ℝ) (hnp : 0 < np) (hnq : 0 < nq)
    (hp : np ≤ dp) (hq : nq ≤ dq) (hd : dp + dq ≤ 3) (ht : t (np - 1) = 0) :
    squareCoeff (np + nq) (dp + dq) (t 0) (t 1) =
      squareCoeff nq dq (t (np + 0)) (t (np + 1)) * squareCoeff np dp (t 0) (t 1) := by
  have h : (np = 1 ∧ nq = 1 ∧ dp = 1 ∧ dq = 1) ∨ (np = 1 ∧ nq = 1 ∧ dp = 1 ∧ dq = 2) ∨
      (np = 1 ∧ nq = 1 ∧ dp = 2 ∧ dq = 1) ∨ (np = 1 ∧ nq = 2 ∧ dp = 1 ∧ dq = 2) ∨
      (np = 2 ∧ nq = 1 ∧ dp = 2 ∧ dq = 1) := by omega
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  simp [squareCoeff] at ht ⊢ <;> simp [ht]

/-- The coefficients where the parameter between two consecutive morphisms is `1`. -/
theorem squareCoeff_skip (np nq d : ℕ) (t : ℕ → unitInterval) (h : np + 2 + nq ≤ d) (hd : d ≤ 3)
    (ht : t np = 1) :
    squareCoeff (np + 2 + nq) d (t 0) (t 1) =
      squareCoeff (np + 1 + nq) d (skip np t 0) (skip np t 1) := by
  have h : (np = 0 ∧ nq = 0 ∧ d = 2) ∨ (np = 0 ∧ nq = 0 ∧ d = 3) ∨ (np = 0 ∧ nq = 1 ∧ d = 3) ∨
      (np = 1 ∧ nq = 0 ∧ d = 3) := by omega
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp [squareCoeff, ht]
  · simp [squareCoeff, ht]
  · have e : skip 0 t 0 = t 1 := rfl
    change (1 - (t 0 : ℝ)) * (1 - t 1) + t 0 * t 1 * (2 - t 0 - t 1) =
      (skip 0 t 0 : ℝ) * (1 - skip 0 t 0)
    rw [e, ht, Set.Icc.coe_one]
    ring
  · have e : skip 1 t 0 = t 0 := rfl
    change (1 - (t 0 : ℝ)) * (1 - t 1) + t 0 * t 1 * (2 - t 0 - t 1) =
      (skip 1 t 0 : ℝ) * (1 - skip 1 t 0)
    rw [e, ht, Set.Icc.coe_one]
    ring

/-- Example. A homotopy coherent diagram with a family of maps on a square. On the chain
`0 < 1 < 2 < 3`, with the real line, based at `0`, at every object, there is a diagram whose
map of a sequence of `n` non-identity morphisms from `x` to `y` is the multiplication by
`squareCoeff n (y - x)` at the first two parameters: on `0 < 1 < 2 < 3` this is
`(1 - u) (1 - v) + u v (2 - u - v)`, which is `1 - v` at `u = 0`, `1 - u` at `v = 0`,
`v (1 - v)` at `u = 1` and `u (1 - u)` at `v = 1`. -/
theorem exists_map_eq_squareCoeff :
    ∃ D : HomotopyCoherentDiagram (fun _ : Fin 4 => ℝ) (fun _ => 0),
      ∀ {x y : Fin 4} (p : Quiver.Path x y), Burnside.NoIdentity p →
        ∀ (t : ℕ → unitInterval) (a : ℝ),
          D.map p (fun j => t j, a) = squareCoeff p.length (y.val - x.val) (t 0) (t 1) * a := by
  have hlen : ∀ {x y : Fin 4} (p : Quiver.Path x y), Burnside.NoIdentity p →
      x.val + p.length ≤ y.val := fun p hp =>
    Burnside.rank_add_length_le_of_strictMono (fun i : Fin 4 => i.val) (fun _ _ h => h) p hp
  have hbase : ∀ ⦃x y : Fin 4⦄ (p : Quiver.Path x y) (hp : Burnside.NoIdentity p)
      (t : Fin (p.length - 1) → unitInterval), squareMap p hp (t, (0 : ℝ)) = 0 :=
    fun x y p hp t => mul_zero _
  have hnil : ∀ (x : Fin 4) (h : Burnside.NoIdentity (Quiver.Path.nil : Quiver.Path x x))
      (t : Fin ((Quiver.Path.nil : Quiver.Path x x).length - 1) → unitInterval) (a : ℝ),
      squareMap Quiver.Path.nil h (t, a) = a := fun x h t a => one_mul a
  have hzero : ∀ ⦃x y z : Fin 4⦄ (p : Quiver.Path x y) (q : Quiver.Path y z)
      (hp : Burnside.NoIdentity p) (hq : Burnside.NoIdentity q)
      (hpq : Burnside.NoIdentity (p.comp q)) (t : ℕ → unitInterval) (a : ℝ),
      0 < p.length → 0 < q.length → t (p.length - 1) = 0 →
        squareMap (p.comp q) hpq (fun j => t j, a) =
          squareMap q hq (fun j => t (p.length + j), squareMap p hp (fun j => t j, a)) := by
    intro x y z p q hp hq hpq t a hpl hql ht
    have h₁ := hlen p hp
    have h₂ := hlen q hq
    have hz := z.isLt
    have e := squareMap_apply q hq (fun j => t (p.length + j)) (squareMap p hp (fun j => t j, a))
    rw [e, squareMap_apply p hp t a, squareMap_apply _ hpq t a, Quiver.Path.length_comp,
      show z.val - x.val = (y.val - x.val) + (z.val - y.val) by omega,
      squareCoeff_add p.length q.length (y.val - x.val) (z.val - y.val) (fun j => (t j : ℝ)) hpl
        hql (by omega) (by omega) (by omega) (by rw [ht]; rfl), mul_assoc]
  have hone : ∀ ⦃w x y z z' : Fin 4⦄ (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
      (q : Quiver.Path z z') (h : Burnside.NoIdentity ((p.cons f).comp (g.toPath.comp q)))
      (h' : Burnside.NoIdentity ((p.cons (f ≫ g)).comp q)) (t : ℕ → unitInterval) (a : ℝ),
      t p.length = 1 →
        squareMap ((p.cons f).comp (g.toPath.comp q)) h (fun j => t j, a) =
          squareMap ((p.cons (f ≫ g)).comp q) h' (fun j => skip p.length t j, a) := by
    intro w x y z z' p f g q h h' t a ht
    have h₁ := hlen _ h
    have hz := z'.isLt
    have hl : ((p.cons f).comp (g.toPath.comp q)).length = p.length + 2 + q.length := by
      rw [Quiver.Path.length_comp, Quiver.Path.length_comp, Quiver.Path.length_cons,
        Quiver.Path.length_toPath]
      omega
    have hl' : ((p.cons (f ≫ g)).comp q).length = p.length + 1 + q.length := by
      rw [Quiver.Path.length_comp, Quiver.Path.length_cons]
    have e := squareMap_apply _ h' (fun j => skip p.length t j) a
    rw [e, squareMap_apply _ h t a, hl, hl',
      squareCoeff_skip p.length q.length (z'.val - w.val) t (by omega) (by omega) ht]
  obtain ⟨D, hD⟩ := exists_of_noIdentity_map_eq squareMap (Burnside.chainLengthLE_fin 3) hbase
    hnil hzero hone
  exact ⟨D, fun p hp t a => (hD p hp t a).trans (squareMap_apply p hp t a)⟩

end DiagramSanity

end HomotopyCoherentDiagram
