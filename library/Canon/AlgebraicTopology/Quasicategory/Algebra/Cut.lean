import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative

/-!
# Cuts and algebras over the category of simplices

A cut of `{0, …, n}` is a division into an initial and a final part.  Cuts make a functor from the
opposite of the simplex category to `Assoc^⊗`, along which algebras over a planar ∞-operad, a map to
the nerve of the opposite of the simplex category, are compared with algebras over `Assoc^⊗`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace SimplexCategory

/-- A cut of `{0, …, n}`: an equivalence relation with at most two classes that are intervals. -/
@[ext] structure Cut (n : ℕ) where
  /-- The equivalence relation. -/
  rel : Setoid (Fin (n + 1))
  convex (a b c : Fin (n + 1)) : a ≤ b → b ≤ c → rel a c → rel a b
  atMostTwo (a b c : Fin (n + 1)) : rel a b ∨ rel b c ∨ rel a c

/-- The cut into the numbers below `t` and the others. -/
def Cut.ofThreshold (n t : ℕ) : Cut n where
  rel := Setoid.ker fun x : Fin (n + 1) => decide (x.val < t)
  convex a b c hab hbc h := by
    rw [Setoid.ker_def] at h ⊢
    rw [Fin.le_def] at hab hbc
    by_cases ha : a.val < t <;> by_cases hb : b.val < t <;> by_cases hc : c.val < t <;>
      simp only [ha, hb, hc, decide_true, decide_false] at h ⊢ <;> omega
  atMostTwo a b c := by
    simp only [Setoid.ker_def]
    by_cases ha : a.val < t <;> by_cases hb : b.val < t <;> by_cases hc : c.val < t <;>
      simp only [ha, hb, hc, decide_true, decide_false, Bool.true_eq_false, Bool.false_eq_true,
        or_self, or_false, or_true]

/-- The cut that belongs to a point of `⟨n⟩ = {*, 0, …, n - 1}`: the base point gives the relation
with one class, and `k` the cut between `k` and `k + 1`. -/
def Cut.ofFinPointed {n : ℕ} (i : Option (Fin n)) : Cut n :=
  Cut.ofThreshold n (i.elim 0 fun k => k.val + 1)

/-- The preimage of a cut under a monotone map. -/
def Cut.comap {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (c : Cut n) : Cut m where
  rel := c.rel.comap α
  convex _ _ _ hab hbd h := c.convex _ _ _ (α.monotone hab) (α.monotone hbd) h
  atMostTwo a b d := c.atMostTwo (α a) (α b) (α d)

/-- The number of elements that `α` sends below `i`. -/
def cutThreshold {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin (m + 1) => (α x).val < i).card

/-- The map that a monotone map `α` from `{0, …, m}` to `{0, …, n}` induces on cuts: the cut between
`k` and `k + 1` goes to its preimage, or to the base point if the preimage has one class. -/
def cutMap {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (k : Fin n) : Option (Fin m) :=
  if h : 0 < cutThreshold α (k.val + 1) ∧ cutThreshold α (k.val + 1) ≤ m then
    some ⟨cutThreshold α (k.val + 1) - 1, by omega⟩ else none

/-- The functor from the opposite of the simplex category to `Assoc^⊗` that sends `[n]` to the set
`⟨n⟩` of its cuts.  The fibres of the maps have the order of the cuts. -/
def cutFunctor : SimplexCategoryᵒᵖ ⥤ Assoc where
  obj a := show Assoc from a.unop.len
  map {a b} f := (⟨FinPointed.ofPartial (cutMap f.unop.toOrderHom), fun j => (List.finRange
      a.unop.len).filter fun k => decide (cutMap f.unop.toOrderHom k = some j),
    fun _ => (List.nodup_finRange _).filter _, fun k j => by
      rw [List.mem_filter, decide_eq_true_iff]
      exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange k, h⟩⟩⟩ : Ass.Hom a.unop.len b.unop.len)
  map_id a := by
    have hext : ∀ {p r : ℕ} (f g : Ass.Hom p r), f.toFinPointed = g.toFinPointed →
        (∀ j, (f.fibre j).Pairwise (· < ·)) → (∀ j, (g.fibre j).Pairwise (· < ·)) → f = g :=
      fun f g h hf hg => Ass.Hom.ext h (funext fun j => List.Perm.eq_of_sortedLE
        ((hf j).imp le_of_lt).sortedLE ((hg j).imp le_of_lt).sortedLE
        ((List.perm_ext_iff_of_nodup (f.nodup j) (g.nodup j)).2 fun i => by
          rw [f.mem_fibre, g.mem_fibre, h]))
    have hk : ∀ k : Fin a.unop.len, cutMap (Hom.toOrderHom (𝟙 a.unop)) k = some k := fun k => by
      have hs : (Finset.univ.filter fun x : Fin (a.unop.len + 1) =>
          ((𝟙 a.unop : a.unop ⟶ a.unop).toOrderHom x).val < k.val + 1) = Finset.Iic k.castSucc := by
        ext x
        simp only [id_toOrderHom, OrderHom.id_coe, id_eq, Order.lt_add_one_iff, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def, Fin.val_castSucc]
      have ht : cutThreshold (Hom.toOrderHom (𝟙 a.unop)) (k.val + 1) = k.val + 1 := by
        rw [cutThreshold, hs, Fin.card_Iic, Fin.val_castSucc]
      unfold cutMap
      split_ifs with h
      · exact congrArg some (Fin.ext (by show cutThreshold _ _ - 1 = _; omega))
      · rw [ht] at h; exact absurd ⟨Nat.succ_pos _, k.isLt⟩ h
    refine hext _ _ (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_)))
      (fun _ => ((List.sortedLT_finRange _).pairwise).filter _)
      (fun _ => List.pairwise_singleton _ _)
    cases o with
    | none => rfl
    | some k => exact hk k
  map_comp {a b c} f g := by
    have hext : ∀ {p r : ℕ} (f g : Ass.Hom p r), f.toFinPointed = g.toFinPointed →
        (∀ j, (f.fibre j).Pairwise (· < ·)) → (∀ j, (g.fibre j).Pairwise (· < ·)) → f = g :=
      fun f g h hf hg => Ass.Hom.ext h (funext fun j => List.Perm.eq_of_sortedLE
        ((hf j).imp le_of_lt).sortedLE ((hg j).imp le_of_lt).sortedLE
        ((List.perm_ext_iff_of_nodup (f.nodup j) (g.nodup j)).2 fun i => by
          rw [f.mem_fibre, g.mem_fibre, h]))
    have key : ∀ {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (i : ℕ) (x : Fin (m + 1)),
        x.val < cutThreshold α i ↔ (α x).val < i := fun α i x => by
      constructor
      · intro hx; by_contra h
        have hle : cutThreshold α i ≤ x.val := by
          rw [cutThreshold, ← Fin.card_Iio x]
          refine Finset.card_le_card fun y hy => ?_
          rw [Finset.mem_filter] at hy; rw [Finset.mem_Iio]; by_contra hxy
          exact h (lt_of_le_of_lt (Fin.le_def.1 (α.monotone (not_lt.1 hxy))) hy.2)
        omega
      · intro hx
        have hle : x.val + 1 ≤ cutThreshold α i := by
          rw [cutThreshold, ← Fin.card_Iic x]
          refine Finset.card_le_card fun y hy => ?_
          rw [Finset.mem_Iic] at hy
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
            lt_of_le_of_lt (Fin.le_def.1 (α.monotone hy)) hx⟩
        omega
    have bound : ∀ {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (i : ℕ),
        cutThreshold α i ≤ m + 1 := fun α i => (Finset.card_filter_le _ _).trans
          (by simp only [Finset.card_univ, Fintype.card_fin, Std.le_refl])
    have uniq : ∀ {m a' b' : ℕ}, a' ≤ m + 1 → b' ≤ m + 1 →
        (∀ x : Fin (m + 1), x.val < a' ↔ x.val < b') → a' = b' := by
      intro m a' b' ha hb h; by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hab | hab
      · exact Nat.lt_irrefl a' ((h ⟨a', by omega⟩).2 hab)
      · exact Nat.lt_irrefl b' ((h ⟨b', by omega⟩).1 hab)
    have spec : ∀ {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (k : Fin n) (j : Fin m),
        cutMap α k = some j ↔ cutThreshold α (k.val + 1) = j.val + 1 := fun α k j => by
      unfold cutMap; split_ifs with h
      · rw [Option.some.injEq, Fin.ext_iff]; show cutThreshold _ _ - 1 = _ ↔ _; omega
      · have := j.isLt; simp only [false_iff]; omega
    have hcomp : ∀ i, cutThreshold (f ≫ g).unop.toOrderHom i =
        cutThreshold g.unop.toOrderHom (cutThreshold f.unop.toOrderHom i) := fun i =>
      uniq (bound _ _) (bound _ _) fun x => (key _ i x).trans
        ((key f.unop.toOrderHom i (g.unop.toOrderHom x)).symm.trans (key _ _ x).symm)
    refine hext _ _ (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_)))
      (fun _ => ((List.sortedLT_finRange _).pairwise).filter _) fun l => ?_
    · cases o with
      | none => rfl
      | some k =>
        refine Option.ext fun j => ?_
        change cutMap _ k = some j ↔
          (cutMap f.unop.toOrderHom k).bind (cutMap g.unop.toOrderHom) = some j
        rw [spec, hcomp, Option.bind_eq_some_iff]
        simp only [spec]
        have h0 : cutThreshold g.unop.toOrderHom 0 = 0 := Nat.eq_zero_of_not_pos fun hp =>
          Nat.not_lt_zero _ ((key _ 0 ⟨0, Nat.succ_pos _⟩).1 hp)
        have hb : cutThreshold g.unop.toOrderHom (b.unop.len + 1) = c.unop.len + 1 :=
          uniq (bound _ _) le_rfl fun x =>
            ⟨fun _ => x.isLt, fun _ => (key _ _ x).2 (g.unop.toOrderHom x).isLt⟩
        have hf := bound f.unop.toOrderHom (k.val + 1)
        have hj : j.val < c.unop.len := j.isLt
        constructor
        · intro h
          have ht0 : cutThreshold f.unop.toOrderHom (k.val + 1) ≠ 0 := fun h' => by
            rw [h', h0] at h; omega
          have ht1 : cutThreshold f.unop.toOrderHom (k.val + 1) ≠ b.unop.len + 1 := fun h' => by
            rw [h', hb] at h; omega
          refine ⟨⟨cutThreshold f.unop.toOrderHom (k.val + 1) - 1, by omega⟩,
            by show cutThreshold _ _ = cutThreshold _ _ - 1 + 1; omega, ?_⟩
          show cutThreshold _ (cutThreshold _ _ - 1 + 1) = _
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)]; exact h
        · rintro ⟨j', h1, h2⟩; rw [h1]; exact h2
    · refine List.pairwise_flatMap.2 ⟨fun _ _ => ((List.sortedLT_finRange _).pairwise).filter _,
        (((List.sortedLT_finRange _).pairwise).filter _).imp fun {j₁ j₂} hj x hx y hy => ?_⟩
      have hx' := (spec _ _ _).1 (of_decide_eq_true (List.mem_filter.1 hx).2)
      have hy' := (spec _ _ _).1 (of_decide_eq_true (List.mem_filter.1 hy).2)
      by_contra hxy; rw [not_lt, Fin.le_def] at hxy
      have hmono : cutThreshold f.unop.toOrderHom (y.val + 1) ≤
          cutThreshold f.unop.toOrderHom (x.val + 1) := Finset.card_le_card fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; omega
      rw [Fin.lt_def] at hj; omega

/-- The objects `([n], S, φ)` with `S` in `Assoc^⊗` for which the morphism `φ` from the cuts of
`[n]` to `S` is an isomorphism. -/
def IsCutTriple : ObjectProperty (Comma cutFunctor (𝟭 Assoc)) := fun X => IsIso X.hom

/-- The category of the triples `([n], S, φ)` of a simplex, an object of `Assoc^⊗` and an
isomorphism `φ` from the cuts of `[n]` to `S`. -/
abbrev CutTriples : Type := ObjectProperty.FullSubcategory IsCutTriple

/-- The functor that sends the triple `([n], S, φ)` to `S`. -/
def CutTriples.forget : CutTriples ⥤ Assoc := ObjectProperty.ι IsCutTriple ⋙ Comma.snd _ _

/-- The functor that sends `[n]` to the triple of `[n]`, its cuts and the identity. -/
def CutTriples.ofSimplex : SimplexCategoryᵒᵖ ⥤ CutTriples :=
  ObjectProperty.lift IsCutTriple
    { obj a := ⟨a, cutFunctor.obj a, 𝟙 _⟩
      map f := ⟨f, cutFunctor.map f, by
        simp only [Functor.id_obj, Category.comp_id, Functor.id_map, Category.id_comp]⟩ }
    fun _ => by dsimp only [IsCutTriple]; infer_instance

end SimplexCategory

namespace SSet

open SimplexCategory

variable {O C : SSet.{u}}

/-- The map of nerves that the functor of cuts induces. It is the functor of cuts of the source: its
value at `{0, …, n}` is the pointed set of the cuts of `{0, …, n}`
(`SimplexCategory.Cut.bijective_ofFinPointed`), and a monotone map acts by preimages of cuts
(`SSet.exists_cutNerve_eq`). -/
def cutNerve : deltaOpNerve.{u} ⟶ assNerve.{u} := uliftFunctor.map (nerveMap cutFunctor)

/-- The map of nerves that sends a triple `([n], S, φ)` to `S`. -/
def cutFibration : (uliftFunctor.obj (nerve CutTriples) : SSet.{u}) ⟶ assNerve.{u} :=
  uliftFunctor.map (nerveMap CutTriples.forget)

/-- The vertex `[n]` of the nerve of the opposite of the simplex category. -/
abbrev deltaOpVertex (n : ℕ) : deltaOpNerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (op ⦋n⦌))

/-- The fibre of `q` over `[n]`. -/
abbrev planarFiber (q : O ⟶ deltaOpNerve.{u}) (n : ℕ) : SSet.{u} := fiber q (deltaOpVertex n)

/-- The fibre of `q` over `[1]`, whose vertices are the colours of a planar ∞-operad. -/
abbrev planarUnderlying (q : O ⟶ deltaOpNerve.{u}) : SSet.{u} := planarFiber q 1

/-- The base change of a map `q` to `Assoc^⊗` along the functor of cuts. -/
def planarOperadOfFibration (q : C ⟶ assNerve.{u}) : pullback q cutNerve.{u} ⟶ deltaOpNerve.{u} :=
  pullback.snd q cutNerve

/-- The map `A` is a section of `q` that sends inert edges to inert edges. -/
def IsAInfinityAlgebra (q : O ⟶ deltaOpNerve.{u}) (A : deltaOpNerve.{u} ⟶ O) : Prop :=
  A ≫ q = 𝟙 _ ∧ ∀ e, IsInertDeltaOpEdge e → IsPlanarInertEdge q (A.app _ e)

/-- The simplices of the space of sections of `q` whose vertices send inert edges to inert edges. -/
def planarAInfinityAlgebras (q : O ⟶ deltaOpNerve.{u}) :
    (relativeFunctorSpace (𝟙 deltaOpNerve.{u}) q).Subcomplex :=
  fullSubcomplex _ fun v => IsAInfinityAlgebra q (relativeFunctorSpace.toHom v)

/-- The map `A` lies over the functor of cuts and sends inert edges to edges that are inert over the
category of finite pointed sets. -/
def IsFibrationAInfinityAlgebra (q : C ⟶ assNerve.{u}) (A : deltaOpNerve.{u} ⟶ C) : Prop :=
  A ≫ q = cutNerve ∧ ∀ e, IsInertDeltaOpEdge e → IsInertOver (q ≫ assProj) (A.app _ e)

/-- The `A∞`-algebra objects `Alg_{A∞}(O)` of the planar ∞-operad `O` that a fibration of
∞-operads `q : O^⊗ ⟶ Assoc^⊗` induces on `N(Δᵒᵖ)`, viewed inside the functors over `Assoc^⊗`: the
full subcategory of `Fun_{Assoc^⊗}(N(Δᵒᵖ), O^⊗)`, formed along the map `[n] ↦ Cut([n])`, on the
functors that send each inert edge of `N(Δᵒᵖ)` to an inert edge of `O^⊗`.

See more: lurie-ha p.468
See more: lurie-ha p.467
See more: lurie-ha p.468
Convention: defined for every map `q` of simplicial sets to `Assoc^⊗`, where the source takes a fibration of ∞-operads; an edge of `O^⊗` is inert when it is coCartesian over `N(Fin∗)` and lies over an inert map; `Alg_{A∞}(O)` is given in the second of the source's two identified forms. -/
def fibrationAInfinityAlgebras (q : C ⟶ assNerve.{u}) :
    (relativeFunctorSpace cutNerve.{u} q).Subcomplex :=
  fullSubcomplex _ fun v => IsFibrationAInfinityAlgebra q (relativeFunctorSpace.toHom v)

/-- The nerve of the opposite of the category of the simplices `[n]` and the strictly monotone maps.
-/
abbrev semiDeltaOpNerve : SSet.{u} := uliftFunctor.obj (nerve SemiSimplexCategoryᵒᵖ)

/-- The inclusion in the nerve of the opposite of the simplex category. -/
def semiDeltaOpInclusion : semiDeltaOpNerve.{u} ⟶ deltaOpNerve.{u} :=
  uliftFunctor.map (nerveMap SemiSimplexCategory.toSimplexCategory.op)

/-- The map `A`, defined on the strictly monotone maps only, lies over the inclusion and sends inert
edges to inert edges. -/
def IsNonunitalAInfinityAlgebra (q : O ⟶ deltaOpNerve.{u}) (A : semiDeltaOpNerve.{u} ⟶ O) :
    Prop :=
  A ≫ q = semiDeltaOpInclusion ∧ ∀ e, IsInertDeltaOpEdge (semiDeltaOpInclusion.app _ e) →
    IsPlanarInertEdge q (A.app _ e)

/-- The simplices of the space of maps over the inclusion whose vertices send inert edges to inert
edges. -/
def nonunitalAInfinityAlgebras (q : O ⟶ deltaOpNerve.{u}) :
    (relativeFunctorSpace semiDeltaOpInclusion.{u} q).Subcomplex :=
  fullSubcomplex _ fun v => IsNonunitalAInfinityAlgebra q (relativeFunctorSpace.toHom v)

end SSet
