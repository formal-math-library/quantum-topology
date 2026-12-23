import Canon.AlgebraicTopology.Spectrum.EInfinityRing.RingSpace
import Canon.Lemmas.ComplementaryLemmas.StepOperad
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# An `E∞` operad pair with Hausdorff spaces

Let `T = ℕ^(List ℕ)` be the set of trees whose nodes carry a number. The jointly injective tuples of
maps `T → T` form an operad `ComplementaryLemmas.treeOperad`, and the tuples of addresses of which none is
a prefix of another form an operad `ComplementaryLemmas.addressOperad`. The second acts on the first: an
address turns a map into the one that applies it to the subtree there.

The step maps to these two operads, see `ComplementaryLemmas.StepMap`, make up `ComplementaryLemmas.treePair`, an
`E∞` operad pair.
-/

open scoped BigOperators

namespace ComplementaryLemmas

/-- Composition of tuples in a monoid: the entry at the place `l` of the block `i` is
`c i * d i l`. -/
def tupleComp {M : Type} [Monoid M] {k : ℕ} (js : Fin k → ℕ) (c : Fin k → M)
    (d : ∀ i, Fin (js i) → M) : Fin (∑ i, js i) → M :=
  (fun y : Σ i, Fin (js i) => c y.1 * d y.1 y.2) ∘ finSigmaFinEquiv.symm

/-- The entry of a composed tuple at the place `l` of the block `i`. -/
theorem tupleComp_apply {M : Type} [Monoid M] {k : ℕ} (js : Fin k → ℕ) (c : Fin k → M)
    (d : ∀ i, Fin (js i) → M) (i : Fin k) (l : Fin (js i)) :
    tupleComp js c d (finSigmaFinEquiv ⟨i, l⟩) = c i * d i l := by
  change (fun y : Σ i, Fin (js i) => c y.1 * d y.1 y.2)
    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, l⟩)) = _
  rw [Equiv.symm_apply_apply]

/-- The tuples in a monoid `M` with a property `S` that is closed under reindexing and composition
form an operad; its spaces are given the indiscrete topology. -/
def tupleOperad (M : Type) [Monoid M] (S : ∀ k, (Fin k → M) → Prop) (h0 : S 0 Fin.elim0)
    (h1 : S 1 fun _ => 1) (hr : ∀ {m n} (e : Fin m ≃ Fin n) c, S m c → S n (c ∘ e.symm))
    (hc : ∀ {k} (js : Fin k → ℕ) (c : Fin k → M) (d : ∀ i, Fin (js i) → M), S k c →
      (∀ i, S (js i) (d i)) → S _ (tupleComp js c d)) : Operad.{0} where
  ops k := {c : Fin k → M // S k c}
  top _ := ⊤
  uniqueZero := ⟨⟨⟨Fin.elim0, h0⟩⟩, fun c => Subtype.ext (funext fun i => i.elim0)⟩
  one := ⟨fun _ => 1, h1⟩
  relabel e c := ⟨c.1 ∘ e.symm, hr e c.1 c.2⟩
  comp js c d := ⟨tupleComp js c.1 fun i => (d i).1, hc js c.1 _ c.2 fun i => (d i).2⟩
  continuous_relabel _ := continuous_top
  continuous_comp _ := continuous_top
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp c := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext l
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.uniqueSigma_symm_apply,
      tupleComp_apply, one_mul]
  comp_one c := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext i
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaUnique_symm_apply,
      tupleComp_apply, mul_one]
  comp_assoc js ls c d e := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, y⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    obtain ⟨⟨l, r⟩, rfl⟩ := finSigmaFinEquiv.surjective y
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.sigmaCongrRight_apply, Equiv.sigmaAssoc, Equiv.coe_fn_symm_mk,
      Equiv.sigmaCongrLeft_apply, tupleComp_apply, mul_assoc]
  comp_relabel_left e js c d := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    repeat (first | rw [Equiv.symm_apply_apply] | rw [Equiv.sigmaCongrLeft_apply])
    simp only [tupleComp_apply, Function.comp_apply, Equiv.symm_apply_apply]
  comp_relabel_right js js' τ c d := by
    apply Subtype.ext; dsimp only; rw [Equiv.eq_comp_symm]; funext x
    obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.sigmaCongrRight_apply, tupleComp_apply, Equiv.symm_apply_apply]

/-! ### Trees and grafting -/

/-- The trees whose nodes, given by their addresses, carry a natural number. -/
abbrev NumberedTree : Type := List ℕ → ℕ

open Classical in
/-- `graft p φ` applies `φ` to the subtree at the address `p` and fixes the rest. -/
noncomputable def graft (p : List ℕ) (φ : Function.End NumberedTree) :
    Function.End NumberedTree := fun v l =>
  if p <+: l then φ (fun r => v (p ++ r)) (l.drop p.length) else v l

/-- At the addresses `p ++ r` a graft at `p` is the grafted map on the subtree. -/
theorem graft_append_apply (p r : List ℕ) (φ : Function.End NumberedTree) (v : NumberedTree) :
    graft p φ v (p ++ r) = φ (fun r => v (p ++ r)) r := by
  simp [graft, List.prefix_append]

/-- A graft at `p` changes no node outside the subtree at `p`. -/
theorem graft_of_not (p l : List ℕ) (h : ¬ p <+: l) (φ : Function.End NumberedTree)
    (v : NumberedTree) : graft p φ v l = v l := by
  simp [graft, h]

/-- The subtree at `p` after a graft at `p`. -/
theorem graft_sub (p : List ℕ) (φ : Function.End NumberedTree) (v : NumberedTree) :
    (fun r => graft p φ v (p ++ r)) = φ (fun r => v (p ++ r)) :=
  funext fun r => graft_append_apply p r φ v

/-- A graft at the root is the map itself. -/
theorem graft_nil (φ : Function.End NumberedTree) : graft [] φ = φ := by
  funext v l; simp [graft]

/-- Grafting the identity gives the identity. -/
theorem graft_one (p : List ℕ) : graft p 1 = 1 := by
  funext v l
  by_cases h : p <+: l
  · obtain ⟨r, rfl⟩ := h; exact graft_append_apply p r 1 v
  · exact graft_of_not p l h 1 v

/-- Grafting respects composition of maps. -/
theorem graft_mul (p : List ℕ) (φ ψ : Function.End NumberedTree) :
    graft p (φ * ψ) = graft p φ * graft p ψ := by
  funext v l
  change _ = graft p φ (graft p ψ v) l
  by_cases h : p <+: l
  · obtain ⟨r, rfl⟩ := h
    rw [graft_append_apply, graft_append_apply, graft_sub]; rfl
  · rw [graft_of_not p l h, graft_of_not p l h, graft_of_not p l h]

/-- Grafts at `p` and then at `q` below it are grafts at `p ++ q`. -/
theorem graft_append (p q : List ℕ) (φ : Function.End NumberedTree) :
    graft (p ++ q) φ = graft p (graft q φ) := by
  funext v l
  by_cases h : p <+: l
  · obtain ⟨r, rfl⟩ := h
    rw [graft_append_apply]
    by_cases h' : q <+: r
    · obtain ⟨s, rfl⟩ := h'
      rw [graft_append_apply, ← List.append_assoc, graft_append_apply]
      simp only [List.append_assoc]
    · rw [graft_of_not q r h', graft_of_not]
      rwa [List.prefix_append_right_inj]
  · rw [graft_of_not p l h, graft_of_not]
    exact fun h' => h ((List.prefix_append p q).trans h')

/-- Of two addresses neither of which is a prefix of the other, at most one is a prefix of a given
address. -/
theorem not_prefix_of_incomparable {p q l : List ℕ} (hpq : ¬ p <+: q) (hqp : ¬ q <+: p)
    (hp : p <+: l) : ¬ q <+: l := fun hq =>
  (List.prefix_or_prefix_of_prefix hp hq).elim hpq hqp

/-- Grafts at addresses of which neither is a prefix of the other commute. -/
theorem graft_comm (p q : List ℕ) (hpq : ¬ p <+: q) (hqp : ¬ q <+: p)
    (φ ψ : Function.End NumberedTree) : graft p φ * graft q ψ = graft q ψ * graft p φ := by
  have sub : ∀ {p q : List ℕ}, ¬ p <+: q → ¬ q <+: p → ∀ (ψ : Function.End NumberedTree) v,
      (fun r => graft q ψ v (p ++ r)) = fun r => v (p ++ r) := fun hpq hqp ψ v =>
    funext fun r => graft_of_not _ _ (not_prefix_of_incomparable hpq hqp
      (List.prefix_append _ r)) ψ v
  funext v l
  change graft p φ (graft q ψ v) l = graft q ψ (graft p φ v) l
  by_cases hp : p <+: l
  · have hq := not_prefix_of_incomparable hpq hqp hp
    obtain ⟨r, rfl⟩ := hp
    rw [graft_append_apply, graft_of_not _ _ hq, graft_append_apply, sub hpq hqp]
  · by_cases hq : q <+: l
    · obtain ⟨r, rfl⟩ := hq
      rw [graft_of_not _ _ hp, graft_append_apply, graft_append_apply, sub hqp hpq]
    · rw [graft_of_not _ _ hp, graft_of_not _ _ hq, graft_of_not _ _ hq, graft_of_not _ _ hp]

/-- Grafting keeps maps injective with disjoint images. -/
theorem graft_injective (p : List ℕ) {k : ℕ} (c : Fin k → Function.End NumberedTree)
    (hc : Function.Injective fun x : Fin k × NumberedTree => c x.1 x.2) :
    Function.Injective fun x : Fin k × NumberedTree => graft p (c x.1) x.2 := by
  rintro ⟨a, v⟩ ⟨a', v'⟩ h
  have h' : graft p (c a) v = graft p (c a') v' := h
  have h1 : c a (fun r => v (p ++ r)) = c a' (fun r => v' (p ++ r)) := by
    rw [← graft_sub p (c a) v, ← graft_sub p (c a') v', h']
  obtain ⟨rfl, h2⟩ := Prod.mk.inj (hc (a₁ := (a, _)) (a₂ := (a', _)) h1)
  refine Prod.ext rfl (funext fun l => ?_)
  by_cases hp : p <+: l
  · obtain ⟨r, rfl⟩ := hp; exact congrFun h2 r
  · have := congrFun h' l
    rwa [graft_of_not p l hp, graft_of_not p l hp] at this

/-! ### The two operads -/

/-- The operad of tuples of self-maps of `NumberedTree` that are injective with disjoint images. -/
def treeOperad : Operad.{0} :=
  tupleOperad (Function.End NumberedTree)
    (fun k c => Function.Injective fun x : Fin k × NumberedTree => c x.1 x.2)
    (fun x _ _ => x.1.elim0)
    (fun x y h => Prod.ext (Subsingleton.elim _ _) h)
    (fun e c hc x y h => by
      have := hc (a₁ := (e.symm x.1, x.2)) (a₂ := (e.symm y.1, y.2)) h
      exact Prod.ext (e.symm.injective (Prod.mk.inj this).1) (Prod.mk.inj this).2)
    (fun js c d hc hd x y h => by
      obtain ⟨⟨i, l⟩, hx⟩ := finSigmaFinEquiv.surjective x.1
      obtain ⟨⟨i', l'⟩, hy⟩ := finSigmaFinEquiv.surjective y.1
      obtain ⟨x1, v⟩ := x; obtain ⟨y1, w⟩ := y
      dsimp only at hx hy h; subst hx hy
      rw [tupleComp_apply, tupleComp_apply] at h
      obtain ⟨rfl, h'⟩ := Prod.mk.inj (hc (a₁ := (i, d i l v)) (a₂ := (i', d i' l' w)) h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hd i (a₁ := (l, v)) (a₂ := (l', w)) h')
      rfl)

/-- The operad of tuples of addresses of which none is a prefix of another. -/
def addressOperad : Operad.{0} :=
  tupleOperad (FreeMonoid ℕ)
    (fun k g => ∀ i i' : Fin k, i ≠ i' → ¬ (g i).toList <+: (g i').toList)
    (fun i => i.elim0)
    (fun i i' h => (h (Subsingleton.elim _ _)).elim)
    (fun e g hg i i' h => hg _ _ (e.symm.injective.ne h))
    (fun js g h hg hh x y hxy => by
      obtain ⟨⟨a, b⟩, rfl⟩ := finSigmaFinEquiv.surjective x
      obtain ⟨⟨a', b'⟩, rfl⟩ := finSigmaFinEquiv.surjective y
      rw [tupleComp_apply, tupleComp_apply, FreeMonoid.toList_mul, FreeMonoid.toList_mul]
      intro hp
      by_cases ha : a = a'
      · subst ha
        refine hh a b b' (fun hb => hxy (by rw [hb])) ?_
        exact (List.prefix_append_right_inj _).1 hp
      · exact (List.prefix_or_prefix_of_prefix (List.prefix_append _ _)
          (((List.prefix_append _ _).trans hp))).elim (hg a' a (Ne.symm ha)) (hg a a' ha))

/-- The symmetric groups act freely on `treeOperad`: maps with disjoint images are distinct. -/
theorem isSigmaFree_treeOperad : treeOperad.IsSigmaFree := fun k s c h => Equiv.ext fun x => by
  have := congrFun (congrArg Subtype.val h) (s x)
  have hx : c.1 (s.symm (s x)) = c.1 (s x) := this
  rw [Equiv.symm_apply_apply] at hx
  exact (congrArg Prod.fst (c.2 (a₁ := (x, fun _ => 0)) (a₂ := (s x, fun _ => 0))
    (congrFun hx _))).symm

/-- The symmetric groups act freely on `addressOperad`: an address is a prefix of itself. -/
theorem isSigmaFree_addressOperad : addressOperad.IsSigmaFree := fun k s g h =>
  Equiv.ext fun x => by
    by_contra hx
    have := congrFun (congrArg Subtype.val h) (s x)
    have hx' : g.1 (s.symm (s x)) = g.1 (s x) := this
    rw [Equiv.symm_apply_apply] at hx'
    exact g.2 _ _ (Ne.symm hx) (hx' ▸ List.prefix_refl _)

/-- The maps that put a new root with the number `a` above a tree, `a < k`, are injective with
disjoint images. -/
instance (k : ℕ) : Nonempty (treeOperad.ops k) :=
  ⟨⟨fun a v l => l.casesOn (a : ℕ) fun _ r => v r, fun x y h => by
    have h0 := congrFun h []
    have h1 := fun r => congrFun h (0 :: r)
    exact Prod.ext (Fin.ext h0) (funext h1)⟩⟩

/-- The addresses of the first `k` children of the root. -/
instance (k : ℕ) : Nonempty (addressOperad.ops k) :=
  ⟨⟨fun i => FreeMonoid.of (i : ℕ), fun i i' h hp => h (Fin.ext (by
    simpa [FreeMonoid.toList_of] using hp))⟩⟩

/-- Relabelling reindexes the tuple. -/
theorem treeOperad_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (c : treeOperad.ops m) :
    (treeOperad.relabel e c).1 = c.1 ∘ e.symm := rfl

/-! ### The pair -/

/-- The action of the address `g i` on a tuple of maps: they are applied to the subtree there. -/
noncomputable def graftAt {k j : ℕ} (i : Fin k) (g : addressOperad.ops k) (c : treeOperad.ops j) :
    treeOperad.ops j :=
  ⟨fun a => graft (g.1 i).toList (c.1 a), graft_injective _ _ c.2⟩

/-- The root acts as the identity. -/
theorem graftAt_one {j : ℕ} (c : treeOperad.ops j) : graftAt 0 addressOperad.one c = c :=
  Subtype.ext (funext fun a => by
    change graft (FreeMonoid.toList 1) (c.1 a) = c.1 a
    rw [FreeMonoid.toList_one, graft_nil])

/-- Grafting respects composition in `treeOperad`. -/
theorem graftAt_comp_add {k m : ℕ} (i : Fin k) (g : addressOperad.ops k) (js : Fin m → ℕ)
    (c : treeOperad.ops m) (d : ∀ l, treeOperad.ops (js l)) :
    graftAt i g (treeOperad.comp js c d) =
      treeOperad.comp js (graftAt i g c) fun l => graftAt i g (d l) :=
  Subtype.ext (funext fun x => by
    obtain ⟨⟨a, b⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    change graft _ (tupleComp js c.1 (fun i => (d i).1) (finSigmaFinEquiv ⟨a, b⟩)) =
      tupleComp js (fun a => graft (g.1 i).toList (c.1 a))
        (fun l a => graft (g.1 i).toList ((d l).1 a)) (finSigmaFinEquiv ⟨a, b⟩)
    rw [tupleComp_apply, tupleComp_apply, graft_mul])

/-- A composed tuple of addresses acts by the composite of the actions. -/
theorem graftAt_comp_mul {k j : ℕ} (js : Fin k → ℕ) (g : addressOperad.ops k)
    (h : ∀ a, addressOperad.ops (js a)) (a : Fin k) (b : Fin (js a)) (c : treeOperad.ops j) :
    graftAt (finSigmaFinEquiv ⟨a, b⟩) (addressOperad.comp js g h) c =
      graftAt a g (graftAt b (h a) c) :=
  Subtype.ext (funext fun l => by
    change graft (tupleComp js g.1 (fun i => (h i).1) (finSigmaFinEquiv ⟨a, b⟩)).toList (c.1 l) = _
    rw [tupleComp_apply, FreeMonoid.toList_mul, graft_append]
    rfl)

/-- The actions of two entries of a tuple of addresses commute, up to the order of the arguments. -/
theorem graftAt_interchange {k j j' : ℕ} (i i' : Fin k) (hii' : i ≠ i') (g : addressOperad.ops k)
    (c : treeOperad.ops j) (c' : treeOperad.ops j') :
    treeOperad.comp (fun _ => j') (graftAt i g c) (fun _ => graftAt i' g c') =
      treeOperad.relabel (finSigmaFinEquiv.symm.trans ((Equiv.sigmaEquivProd _ _).trans
        ((Equiv.prodComm _ _).trans ((Equiv.sigmaEquivProd _ _).symm.trans finSigmaFinEquiv))))
        (treeOperad.comp (fun _ => j) (graftAt i' g c') fun _ => graftAt i g c) :=
  Subtype.ext (funext fun x => by
    obtain ⟨⟨a, b⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    rw [treeOperad_relabel]
    simp only [Function.comp_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
      Equiv.sigmaEquivProd_symm_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Equiv.sigmaEquivProd_apply, Prod.swap_prod_mk]
    change tupleComp (fun _ => j') (fun a => graft (g.1 i).toList (c.1 a))
        (fun _ b => graft (g.1 i').toList (c'.1 b)) (finSigmaFinEquiv ⟨a, b⟩) =
      tupleComp (fun _ => j) (fun b => graft (g.1 i').toList (c'.1 b))
        (fun _ a => graft (g.1 i).toList (c.1 a)) (finSigmaFinEquiv ⟨b, a⟩)
    rw [tupleComp_apply, tupleComp_apply]
    exact graft_comm _ _ (g.2 i i' hii') (g.2 i' i (Ne.symm hii')) _ _)

/-- An `E∞` operad pair whose spaces are metric: the step maps to `treeOperad` and to
`addressOperad`, with the action of addresses on maps by grafting. -/
noncomputable def treePair : Operad.EInfinityPair.{0} where
  add := StepMap.operad treeOperad
  mul := StepMap.operad addressOperad
  isEInfinity_add := StepMap.isEInfinity_operad isSigmaFree_treeOperad inferInstance
  isEInfinity_mul := StepMap.isEInfinity_operad isSigmaFree_addressOperad inferInstance
  distrib i := StepMap.map₂ (graftAt i)
  continuous_distrib i := StepMap.continuous_map₂ (graftAt i)
  distrib_one _ := StepMap.ext (funext fun _ => graftAt_one _)
  distrib_addOne _ _ := StepMap.ext (funext fun _ => Subtype.ext (funext fun _ => graft_one _))
  distrib_relabel_add _ _ _ _ := rfl
  distrib_relabel_mul _ _ _ _ := rfl
  distrib_comp_add i _ js _ _ := StepMap.ext (funext fun _ => graftAt_comp_add i _ js _ _)
  distrib_comp_mul js _ h a b _ := StepMap.ext (funext fun t =>
    graftAt_comp_mul js _ (fun i => (h i).toFun t) a b _)
  distrib_interchange i i' h _ _ _ :=
    StepMap.ext (funext fun _ => graftAt_interchange i i' h _ _ _)

end ComplementaryLemmas
