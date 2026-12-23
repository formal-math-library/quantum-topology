import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct

/-!
# Smash product functors

Every pointed finite set is a coproduct of copies of `⟨1⟩`.  So a functor of finitely many pointed
finite sets that preserves coproducts in each variable is determined by its value at copies of
`⟨1⟩`: the points of its other values are the images of the points there.  Hence there is exactly
one morphism between two smash product functors.

## Main results

* `ComplementaryLemmas.SmashFunctors.enumerates`: the points of the values.
* `ComplementaryLemmas.SmashFunctors.nonempty_unique_hom`: the unique morphism.
-/

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.SmashFunctors

/-! ### Points of pointed finite sets -/

/-- The value of a map of pointed finite sets. -/
abbrev ap {m n : FinPointed} (f : m ⟶ n) (x : Option (Fin m)) : Option (Fin n) :=
  f.hom.toFun x

/-- The point to which a map out of `⟨1⟩` goes. -/
abbrev pt {n : FinPointed} (f : FinPointed.of 1 ⟶ n) : Option (Fin n) :=
  ap f (some (0 : Fin 1))

/-- The map from `⟨1⟩` to a point that is not the base point. -/
def point {n : ℕ} (k : Fin n) : FinPointed.of 1 ⟶ FinPointed.of n :=
  FinPointed.ofPartial fun _ ↦ some k

/-- Maps of pointed finite sets agree if they agree on the points other than the base point. -/
theorem hom_ext {m n : FinPointed} {f g : m ⟶ n} (h : ∀ k : Fin m, ap f (some k) = ap g (some k)) :
    f = g :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o ↦ by
    rcases o with _ | k
    · exact f.hom.map_point.trans g.hom.map_point.symm
    · exact h k))

/-- Maps out of `⟨1⟩` are points. -/
theorem hom_ext_one {n : FinPointed} {f g : FinPointed.of 1 ⟶ n} (h : pt f = pt g) : f = g :=
  hom_ext fun k ↦ by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h

/-- The copies of `⟨1⟩` in a pointed finite set. -/
def points (n : ℕ) : Cofan fun _ : Fin n ↦ FinPointed.of 1 :=
  Cofan.mk (FinPointed.of n) point

/-- A pointed finite set is the coproduct of copies of `⟨1⟩`. -/
def isColimitPoints (n : ℕ) : IsColimit (points n) :=
  Cofan.IsColimit.mk _ (fun s ↦ FinPointed.ofPartial fun k ↦ pt (s.inj k))
    (fun _ _ ↦ hom_ext_one rfl) fun _ _ h ↦ hom_ext fun k ↦ congrArg pt (h k)

/-- The points of a coproduct: the summands are embedded, and each point other than the base point
lies in exactly one of them. -/
theorem existsUnique_of_isColimit {n : ℕ} {A : FinPointed} {c : Cofan fun _ : Fin n ↦ A}
    (hc : IsColimit c) : (∀ l (q : Fin A), ap (c.inj l) (some q) ≠ none) ∧
      ∀ p : Fin c.pt, ∃! t : Fin n × Fin A, ap (c.inj t.1) (some t.2) = some p := by
  classical
  let s (t : Fin n × Fin A) : Cofan fun _ : Fin n ↦ A := Cofan.mk (FinPointed.of 1) fun l ↦
    FinPointed.ofPartial fun q ↦ if (l, q) = t then some (0 : Fin 1) else none
  have hs (t : Fin n × Fin A) (l : Fin n) (q : Fin A) :
      ap (hc.desc (s t)) (ap (c.inj l) (some q)) = if (l, q) = t then some (0 : Fin 1) else none :=
    congrArg (fun f ↦ ap f (some q)) (hc.fac (s t) ⟨l⟩)
  refine ⟨fun l q h ↦ ?_, fun p ↦ ?_⟩
  · have := hs (l, q) l q
    rw [h, if_pos rfl] at this
    exact absurd ((hc.desc (s (l, q))).hom.map_point.symm.trans this) (Option.some_ne_none _).symm
  · have hp : ∃ t : Fin n × Fin A, ap (c.inj t.1) (some t.2) = some p := by
      by_contra! h
      let f : c.pt ⟶ FinPointed.of 1 :=
        FinPointed.ofPartial fun r ↦ if r = p then some (0 : Fin 1) else none
      have hf : f = FinPointed.ofPartial fun _ ↦ none := hc.hom_ext fun ⟨l⟩ ↦ hom_ext fun q ↦ by
        change ap f (ap (c.inj l) (some q)) =
          ap (FinPointed.ofPartial fun _ ↦ none : c.pt ⟶ FinPointed.of 1) (ap (c.inj l) (some q))
        rcases hr : ap (c.inj l) (some q) with _ | r
        · rfl
        · exact if_neg fun e : r = p ↦ h (l, q) (hr.trans (congrArg some e))
      have := congrArg (fun f ↦ ap f (some p)) hf
      exact absurd ((if_pos rfl).symm.trans this) (Option.some_ne_none _)
    obtain ⟨t, ht⟩ := hp
    refine ⟨t, ht, fun t' ht' ↦ by_contra fun hne ↦ ?_⟩
    have h := (hs t t.1 t.2).symm.trans ((congrArg _ (ht.trans ht'.symm)).trans (hs t t'.1 t'.2))
    rw [if_pos rfl, if_neg hne] at h
    exact Option.some_ne_none _ h

/-- An isomorphism of pointed finite sets moves no point to the base point. -/
theorem ap_iso_ne_none {A B : FinPointed} (e : A ≅ B) {y : Option (Fin A)} (hy : y ≠ none) :
    ap e.hom y ≠ none := fun h ↦
  hy ((congrArg (fun f ↦ ap f y) e.hom_inv_id).symm.trans
    ((congrArg (ap e.inv) h).trans e.inv.hom.map_point))

/-- A pointed finite set isomorphic to `⟨1⟩` has exactly one point other than the base point. -/
theorem exists_forall_ne_none_iff {A : FinPointed} (e : A ≅ FinPointed.of 1) :
    ∃ x : Option (Fin A), ∀ y, y ≠ none ↔ y = x := by
  refine ⟨ap e.inv (some (0 : Fin 1)), fun y ↦ ⟨fun hy ↦ ?_, fun h ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (ap_iso_ne_none e hy)
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (congrArg (fun f ↦ ap f y) e.hom_inv_id).symm.trans (congrArg (ap e.inv) hk)
  · rw [h]
    exact ap_iso_ne_none e.symm (Option.some_ne_none _)

/-! ### The points of the values of a functor -/

section

variable {I : Type}

/-- The sequence of copies of `⟨1⟩`. -/
abbrev ones (I : Type) : I → FinPointed :=
  fun _ ↦ FinPointed.of 1

variable {F : (I → FinPointed) ⥤ FinPointed} {x : Option (Fin (F.obj (ones I)))}

/-- The image of a point under a composite. -/
theorem ap_map_comp {a b c : I → FinPointed} (f : a ⟶ b) (g : b ⟶ c) (z : Option (Fin (F.obj a))) :
    ap (F.map (f ≫ g)) z = ap (F.map g) (ap (F.map f) z) :=
  congrArg (fun f ↦ ap f z) (F.map_comp f g)

variable (F x) in
/-- The points of the value of `F` at `a` are the images of the point `x` under the families of
points of `a`. -/
def Enumerates (a : I → FinPointed) : Prop :=
  (∀ g : ones I ⟶ a, (∀ j, pt (g j) ≠ none) → ap (F.map g) x ≠ none) ∧
    ∀ p : Fin (F.obj a), ∃! g : ones I ⟶ a, (∀ j, pt (g j) ≠ none) ∧ ap (F.map g) x = some p

/-- The value at copies of `⟨1⟩` is enumerated by its only point. -/
theorem enumerates_ones (hx : ∀ y, y ≠ none ↔ y = x) : Enumerates F x (ones I) := by
  have h (g : ones I ⟶ ones I) (hg : ∀ j, pt (g j) ≠ none) : g = 𝟙 _ := funext fun j ↦ by
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (hg j)
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hom_ext_one hk
  have h' : ap (F.map (𝟙 (ones I))) x = x := congrArg (fun f ↦ ap f x) (F.map_id _)
  refine ⟨fun g hg ↦ ?_, fun p ↦ ⟨𝟙 _, ⟨fun _ ↦ Option.some_ne_none _, ?_⟩, fun g hg ↦ h g hg.1⟩⟩
  · rw [h g hg, h']
    exact (hx x).2 rfl
  · exact h'.trans ((hx _).1 (Option.some_ne_none p)).symm

end

/-! ### One variable at a time -/

section

open FinPointed (insertAt)

variable {I : Type} [DecidableEq I] {i : I} {a : I → FinPointed} {n : ℕ}

/-- The values of the insertion of a variable. -/
theorem insertAt_obj (n : FinPointed) : (insertAt i a).obj n = Function.update a i n :=
  funext fun j ↦ by
    change (if j = i then 𝟭 FinPointed else (Functor.const _).obj (a j)).obj n = _
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, Function.update_self, Functor.id_obj]
    · rw [if_neg hj, Function.update_of_ne hj, Functor.const_obj_obj]

/-- A point after the insertion of `⟨1⟩` gives one after the insertion of `⟨n⟩`. -/
theorem pt_comp_ne_none (l : Fin n) (f : ones I ⟶ (insertAt i a).obj (FinPointed.of 1)) (j : I)
    (hf : pt (f j) ≠ none) : pt ((f ≫ (insertAt i a).map (point l)) j) ≠ none := by
  have h (Q : FinPointed ⥤ FinPointed) (hQ : Q = 𝟭 _ ∨ ∃ c, Q = (Functor.const _).obj c)
      (g : FinPointed.of 1 ⟶ Q.obj (FinPointed.of 1)) (hg : pt g ≠ none) :
      pt (g ≫ Q.map (point l)) ≠ none := by
    rcases hQ with rfl | ⟨c, rfl⟩
    · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hg
      change ap (point l) (pt g) ≠ none
      rw [hk]
      exact Option.some_ne_none _
    · exact hg
  refine h (if j = i then 𝟭 FinPointed else (Functor.const _).obj (a j)) ?_ (f j) hf
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

/-- A point after the insertion of `⟨n⟩` comes from one after the insertion of `⟨1⟩`. -/
theorem exists_comp_eq (g : ones I ⟶ (insertAt i a).obj (FinPointed.of n))
    (hg : ∀ j, pt (g j) ≠ none) :
    ∃ (l : Fin n) (f : ones I ⟶ (insertAt i a).obj (FinPointed.of 1)),
      (∀ j, pt (f j) ≠ none) ∧ f ≫ (insertAt i a).map (point l) = g := by
  have h₁ (Q : FinPointed ⥤ FinPointed) (hQ : Q = 𝟭 _)
      (f : FinPointed.of 1 ⟶ Q.obj (FinPointed.of n)) (hf : pt f ≠ none) :
      ∃ l, ∃ f' : FinPointed.of 1 ⟶ Q.obj (FinPointed.of 1),
        pt f' ≠ none ∧ f' ≫ Q.map (point l) = f := by
    subst hQ
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hf
    exact ⟨l, 𝟙 _, Option.some_ne_none _, hom_ext_one hl.symm⟩
  let Q (j : I) : FinPointed ⥤ FinPointed := if j = i then 𝟭 _ else (Functor.const _).obj (a j)
  obtain ⟨l, f, hf, hfl⟩ := h₁ (Q i) (if_pos rfl) (g i) (hg i)
  have h₂ (j : I) : ∃ f : FinPointed.of 1 ⟶ (Q j).obj (FinPointed.of 1),
      pt f ≠ none ∧ f ≫ (Q j).map (point l) = g j := by
    by_cases hj : j = i
    · subst hj
      exact ⟨f, hf, hfl⟩
    · have h (Q : FinPointed ⥤ FinPointed) (hQ : Q = (Functor.const _).obj (a j))
          (f : FinPointed.of 1 ⟶ Q.obj (FinPointed.of n)) (hf : pt f ≠ none) :
          ∃ f' : FinPointed.of 1 ⟶ Q.obj (FinPointed.of 1),
            pt f' ≠ none ∧ f' ≫ Q.map (point l) = f := by
        subst hQ
        exact ⟨f, hf, Category.comp_id _⟩
      exact h _ (if_neg hj) (g j) (hg j)
  choose f' hf' hfl' using h₂
  exact ⟨l, f', hf', funext hfl'⟩

variable {F : (I → FinPointed) ⥤ FinPointed} {x : Option (Fin (F.obj (ones I)))}

/-- Enumeration passes from `⟨1⟩` to `⟨n⟩` in one variable. -/
theorem enumerates_insertAt (h : Enumerates F x ((insertAt i a).obj (FinPointed.of 1)))
    (hF : PreservesFiniteCoproducts (insertAt i a ⋙ F)) (n : ℕ) :
    Enumerates F x ((insertAt i a).obj (FinPointed.of n)) := by
  obtain ⟨hc, hc'⟩ := existsUnique_of_isColimit (c := Cofan.mk _ fun l ↦
    F.map ((insertAt i a).map (point l)))
      (isColimitCofanMkObjOfIsColimit (insertAt i a ⋙ F) _ _ (isColimitPoints n))
  refine ⟨fun g hg ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨l, f, hf, rfl⟩ := exists_comp_eq g hg
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 (h.1 f hf)
    rw [ap_map_comp, hq]
    exact hc l q
  · obtain ⟨⟨l, q⟩, ht, ht'⟩ := hc' p
    obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := h.2 q
    refine ⟨f ≫ (insertAt i a).map (point l), ⟨fun j ↦ pt_comp_ne_none l f j (hf j), ?_⟩,
      fun g ⟨hg, hg'⟩ ↦ ?_⟩
    · rw [ap_map_comp, hf']
      exact ht
    · obtain ⟨l', f', hf₁, rfl⟩ := exists_comp_eq g hg
      obtain ⟨q', hq'⟩ := Option.ne_none_iff_exists'.1 (h.1 f' hf₁)
      rw [ap_map_comp, hq'] at hg'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ht' (l', q') hg')
      rw [hu f' ⟨hf₁, hq'⟩]

end

/-! ### All variables -/

section

open FinPointed (IsSmashProductFunctor)

variable {I : Type} [DecidableEq I] [Finite I] {F G : (I → FinPointed) ⥤ FinPointed}
  {x : Option (Fin (F.obj (ones I)))} {y : Option (Fin (G.obj (ones I)))}

/-- The values of a smash product functor of finitely many variables are enumerated by the point of
its value at copies of `⟨1⟩`. -/
theorem enumerates (hF : IsSmashProductFunctor F) (hx : ∀ z, z ≠ none ↔ z = x)
    (a : I → FinPointed) : Enumerates F x a := by
  have h (s : Finset I) : ∀ a : I → FinPointed, (∀ j ∉ s, a j = FinPointed.of 1) →
      Enumerates F x a := by
    induction s using Finset.induction_on with
    | empty =>
      intro a ha
      obtain rfl : a = ones I := funext fun j ↦ ha j (Finset.notMem_empty j)
      exact enumerates_ones hx
    | insert i s _ ih =>
      intro a ha
      have h := ih (Function.update a i (FinPointed.of 1)) fun j hj ↦ by
        by_cases hji : j = i
        · rw [hji, Function.update_self]
        · rw [Function.update_of_ne hji]
          exact ha j (by simp [hji, hj])
      rw [← insertAt_obj] at h
      have h' := enumerates_insertAt h (hF.2 i a) (a i)
      rwa [insertAt_obj, show FinPointed.of (a i) = a i from rfl, Function.update_eq_self] at h'
  have := Fintype.ofFinite I
  exact h Finset.univ a fun j hj ↦ absurd (Finset.mem_univ j) hj

/-- A family of points of which one is the base point gives the base point. -/
theorem ap_map_eq_none (hF : IsSmashProductFunctor F) (hx : ∀ z, z ≠ none ↔ z = x)
    {a : I → FinPointed} {g : ones I ⟶ a} {i : I} (hg : pt (g i) = none) :
    ap (F.map g) x = none := by
  have h (j : I) : ∃ (b : FinPointed) (u : FinPointed.of 1 ⟶ b) (v : b ⟶ a j), u ≫ v = g j ∧
      (pt (g j) = none → b = FinPointed.of 0) := by
    by_cases hj : pt (g j) = none
    · exact ⟨FinPointed.of 0, FinPointed.ofPartial fun _ ↦ none, FinPointed.ofPartial fun _ ↦ none,
        hom_ext_one hj.symm, fun _ ↦ rfl⟩
    · exact ⟨a j, g j, 𝟙 _, Category.comp_id _, fun h ↦ absurd h hj⟩
  choose b u v huv hb using h
  have hu : ap (F.map (X := ones I) (Y := b) u) x = none := by
    by_contra hne
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨g', ⟨hg', -⟩, -⟩ := (enumerates hF hx b).2 p
    obtain ⟨k, -⟩ := Option.ne_none_iff_exists'.1 (hg' i)
    have h₀ (m : FinPointed) (hm : m = FinPointed.of 0) (k : Fin m) : False := by
      subst hm
      exact k.elim0
    exact h₀ _ (hb i hg) k
  obtain rfl : (show ones I ⟶ b from u) ≫ v = g := funext huv
  rw [ap_map_comp, hu]
  exact (F.map v).hom.map_point

/-- Maps out of a value of a smash product functor agree if they agree on the images of its
point. -/
theorem hom_ext_of_forall (hF : IsSmashProductFunctor F) (hx : ∀ z, z ≠ none ↔ z = x)
    {a : I → FinPointed} {B : FinPointed} {u v : F.obj a ⟶ B}
    (h : ∀ g : ones I ⟶ a, ap u (ap (F.map g) x) = ap v (ap (F.map g) x)) : u = v :=
  hom_ext fun p ↦ by
    obtain ⟨g, ⟨-, hg⟩, -⟩ := (enumerates hF hx a).2 p
    rw [← hg]
    exact h g

variable (F x G y) in
omit [DecidableEq I] [Finite I] in
open Classical in
/-- The comparison of the values of two functors: the image of `x` under a family of points goes to
the image of `y` under it. -/
def comparison (a : I → FinPointed) : F.obj a ⟶ G.obj a :=
  FinPointed.ofPartial fun p ↦
    if h : ∃ g : ones I ⟶ a, (∀ j, pt (g j) ≠ none) ∧ ap (F.map g) x = some p then
      ap (G.map h.choose) y
    else none

variable (hF : IsSmashProductFunctor F) (hx : ∀ z, z ≠ none ↔ z = x)
  (hG : IsSmashProductFunctor G) (hy : ∀ z, z ≠ none ↔ z = y)

include hF hx hG hy in
theorem ap_comparison {a : I → FinPointed} (g : ones I ⟶ a) :
    ap (comparison F G x y a) (ap (F.map g) x) = ap (G.map g) y := by
  by_cases hg : ∃ i, pt (g i) = none
  · obtain ⟨i, hi⟩ := hg
    rw [ap_map_eq_none hF hx hi, ap_map_eq_none hG hy hi]
    exact (comparison F G x y a).hom.map_point
  · have hg' (i : I) : pt (g i) ≠ none := fun h ↦ hg ⟨i, h⟩
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 ((enumerates hF hx a).1 g hg')
    have h : ∃ g : ones I ⟶ a, (∀ j, pt (g j) ≠ none) ∧ ap (F.map g) x = some p := ⟨g, hg', hp⟩
    rw [hp]
    refine (dif_pos h).trans ?_
    rw [((enumerates hF hx a).2 p).unique h.choose_spec ⟨hg', hp⟩]

/-- Two smash product functors of finitely many variables are isomorphic. -/
def comparisonIso : F ≅ G :=
  NatIso.ofComponents
    (fun a ↦
      { hom := comparison F G x y a
        inv := comparison G F y x a
        hom_inv_id := hom_ext_of_forall hF hx fun g ↦
          (congrArg (ap (comparison G F y x a)) (ap_comparison hF hx hG hy g)).trans
            (ap_comparison hG hy hF hx g)
        inv_hom_id := hom_ext_of_forall hG hy fun g ↦
          (congrArg (ap (comparison F G x y a)) (ap_comparison hG hy hF hx g)).trans
            (ap_comparison hF hx hG hy g) })
    fun {a b} f ↦ hom_ext_of_forall hF hx fun g ↦ by
      change ap (comparison F G x y b) (ap (F.map f) (ap (F.map g) x)) =
        ap (G.map f) (ap (comparison F G x y a) (ap (F.map g) x))
      rw [ap_comparison hF hx hG hy, ← ap_map_comp, ap_comparison hF hx hG hy, ap_map_comp]

/-- There is exactly one morphism between two smash product functors of finitely many variables. -/
theorem nonempty_unique_hom (F G : FinPointed.SmashProductFunctors I) :
    Nonempty (Unique (F ⟶ G)) := by
  obtain ⟨x, hx⟩ := exists_forall_ne_none_iff F.of.property.1.some
  obtain ⟨y, hy⟩ := exists_forall_ne_none_iff G.of.property.1.some
  refine ⟨⟨⟨⟨ObjectProperty.isoMk _ (comparisonIso F.of.property hx G.of.property hy)⟩⟩,
    fun α ↦ FinPointed.Aux.smashProductFunctors_hom_ext fun a ↦
      hom_ext_of_forall F.of.property hx fun g ↦ ?_⟩⟩
  have h : ap (α.iso.hom.hom.app (ones I)) x = y := (hy _).1 (ap_iso_ne_none
    ((ObjectProperty.ι _ ⋙ (evaluation _ _).obj (ones I)).mapIso α.iso) ((hx x).2 rfl))
  exact (congrArg (fun f ↦ ap f x) (α.iso.hom.hom.naturality g)).trans
    ((congrArg (ap (G.of.obj.map g)) h).trans
      (ap_comparison F.of.property hx G.of.property hy g).symm)

instance subsingleton_hom (F G : FinPointed.SmashProductFunctors I) : Subsingleton (F ⟶ G) :=
  (nonempty_unique_hom F G).some.instSubsingleton

end

end ComplementaryLemmas.SmashFunctors
