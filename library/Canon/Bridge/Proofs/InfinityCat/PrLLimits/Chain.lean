import Canon.Lemmas.InfinityCat.CompactObjects.Transport
import Canon.Bridge.Proofs.InfinityCat.PrLLimits.Simplices
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# Interleaving two sequences

Let `Φ : M ⟶ A` be a map of quasicategories and `e n : x n ⟶ x (n + 1)` edges of `M` whose images
are factored through objects `a n` of `A`.  Then there are diagrams `m` in `M` and `b` in `A` on
the natural numbers, `m` with the vertices `x n`, such that `b` is the image of `m` on even and
takes the values `a n` on odd numbers.  Both parities are cofinal, so in the limit the image of
`colim m` is the colimit of the `a n`.

## Main results

* `InfinityCat.exists_interleaving`, `InfinityCat.exists_interleaving_arrows`: the diagrams.
* `InfinityCat.isCofinal_evens`, `InfinityCat.isCofinal_odds`: cofinality of the parities.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X M A : SSet.{u}}

/-- The natural numbers as a simplicial set. -/
abbrev natNerve : SSet.{u} :=
  nerve (ULift.{u} ℕ)

/-- The vertex `k` of the nerve of the natural numbers. -/
def natVertex (k : ℕ) : natNerve.{u} _⦋0⦌ :=
  nerveEquiv.symm ⟨k⟩

/-- The vertex `k` of a standard simplex. -/
abbrev stdVertex {n : ℕ} (k : Fin (n + 1)) : (Δ[n] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm k

/-- The inclusion of an initial part of the vertices. -/
def initialPart {a b : ℕ} (h : a ≤ b) : Fin (a + 1) →o Fin (b + 1) :=
  ⟨Fin.castLE (Nat.succ_le_succ h), fun _ _ h => h⟩

section OfFamily

variable {c : ℕ → ℕ} (hc : ∀ k, k ≤ c k) (hm : Monotone c) (f : ∀ n, Δ[c n] ⟶ X)

/-- The simplex of `Δ[N]` of a chain of numbers at most `N`. -/
def natSimplex {d : SimplexCategoryᵒᵖ} (s : natNerve.{u}.obj d) (N : ℕ)
    (h : ∀ i, (s.obj i).down ≤ N) : (Δ[N] : SSet.{u}).obj d :=
  SSet.stdSimplex.objMk ⟨fun i => ⟨(s.obj i).down, Nat.lt_succ_of_le (h i)⟩,
    fun i j hij => Fin.le_def.2
      (show (s.obj i).down ≤ (s.obj j).down from leOfHom (X := ULift.{u} ℕ) (s.map (homOfLE hij)))⟩

/-- The largest number of a chain is the last one. -/
theorem obj_le_last {d : SimplexCategoryᵒᵖ} (s : natNerve.{u}.obj d) (i : Fin (d.unop.len + 1)) :
    (s.obj i).down ≤ (s.obj (Fin.last _)).down :=
  leOfHom (X := ULift.{u} ℕ) (s.map (homOfLE (Fin.le_last i)))

/-- The value of a family of simplices on a chain of numbers, computed in the simplex of the
largest one. -/
def familyValue {d : SimplexCategoryᵒᵖ} (s : natNerve.{u}.obj d) : X.obj d :=
  (f (s.obj (Fin.last _)).down).app d
    (natSimplex s _ fun i => (obj_le_last s i).trans (hc _))

variable (hf : ∀ n, orderSimplexMap (initialPart (hm (Nat.le_succ n))) ≫ f (n + 1) = f n)

include hf in
/-- A compatible family restricts along every inclusion of its simplices. -/
theorem castLE_comp_family {n N : ℕ} (h : n ≤ N) :
    orderSimplexMap (initialPart (hm h)) ≫ f N = f n := by
  induction h with
  | refl =>
    refine (congrArg (· ≫ f n) ?_).trans (Category.id_comp _)
    exact (congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ => rfl)))).trans (CategoryTheory.Functor.map_id _ _)
  | @step N h ih =>
    refine Eq.trans ?_ ih
    rw [← hf N, ← Category.assoc, simplexMap_comp]
    rfl

include hf in
/-- The value on a chain may be computed in every simplex that contains it. -/
theorem familyValue_eq {d : SimplexCategoryᵒᵖ} (s : natNerve.{u}.obj d) (N : ℕ)
    (h : ∀ i, (s.obj i).down ≤ c N) : familyValue hc f s = (f N).app d (natSimplex s _ h) := by
  obtain hN | hN := le_total (s.obj (Fin.last _)).down N
  · rw [familyValue, ← castLE_comp_family hm f hf hN]
    rfl
  · rw [familyValue, ← castLE_comp_family hm f hf hN]
    rfl

/-- A compatible family of simplices as a diagram on the natural numbers. -/
def ofFamily : natNerve.{u} ⟶ X where
  app d := ↾familyValue hc f
  naturality d d' φ := by
    ext s
    change familyValue hc f (natNerve.map φ s) = X.map φ (familyValue hc f s)
    rw [familyValue_eq hc hm f hf (natNerve.map φ s) (s.obj (Fin.last _)).down
      fun i => (obj_le_last s _).trans (hc _)]
    exact NatTrans.naturality_apply (f (s.obj (Fin.last _)).down) φ
      (natSimplex s _ fun i => (obj_le_last s i).trans (hc _))

/-- The value of the diagram of a family at a number. -/
theorem ofFamily_natVertex {k : ℕ} (N : ℕ) (h : k ≤ c N) :
    (ofFamily hc hm f hf).app _ (natVertex k) =
      (f N).app _ (stdVertex ⟨k, Nat.lt_succ_of_le h⟩) :=
  (familyValue_eq hc hm f hf (natVertex k) N fun _ => h).trans
    (congrArg ((f N).app _) (SSet.stdSimplex.ext _ _ fun _ => rfl))

end OfFamily

/-- The even numbers. -/
def evens : ULift.{u} ℕ ⥤ ULift.{u} ℕ :=
  Monotone.functor (f := fun n => ⟨2 * n.down⟩) fun _ _ h => Nat.mul_le_mul_left 2 h

/-- The odd numbers. -/
def odds : ULift.{u} ℕ ⥤ ULift.{u} ℕ :=
  Monotone.functor (f := fun n => ⟨2 * n.down + 1⟩)
    fun _ _ h => Nat.succ_le_succ (Nat.mul_le_mul_left 2 h)

/-- The even numbers are cofinal. -/
theorem isCofinal_evens : IsCofinal (nerveMap evens.{u}) :=
  isCofinal_nerveMap_of_adjunction (C := ULift.{u} ℕ) (D := ULift.{u} ℕ)
    (GaloisConnection.adjunction (X := ULift.{u} ℕ) (Y := ULift.{u} ℕ)
      (l := fun n : ULift.{u} ℕ => (⟨(n.down + 1) / 2⟩ : ULift.{u} ℕ))
      (u := fun n : ULift.{u} ℕ => (⟨2 * n.down⟩ : ULift.{u} ℕ)) fun a b => by
        change (a.down + 1) / 2 ≤ b.down ↔ a.down ≤ 2 * b.down
        omega)

/-- The odd numbers are cofinal. -/
theorem isCofinal_odds : IsCofinal (nerveMap odds.{u}) :=
  isCofinal_nerveMap_of_adjunction (C := ULift.{u} ℕ) (D := ULift.{u} ℕ)
    (GaloisConnection.adjunction (X := ULift.{u} ℕ) (Y := ULift.{u} ℕ)
      (l := fun n : ULift.{u} ℕ => (⟨n.down / 2⟩ : ULift.{u} ℕ))
      (u := fun n : ULift.{u} ℕ => (⟨2 * n.down + 1⟩ : ULift.{u} ℕ)) fun a b => by
        change a.down / 2 ≤ b.down ↔ a.down ≤ 2 * b.down + 1
        omega)

/-- The inclusion of the even vertices of `Δ[2 * n]`. -/
def evenVertices (n : ℕ) : Fin (n + 1) →o Fin (2 * n + 1) where
  toFun i := ⟨2 * i.1, by omega⟩
  monotone' _ _ h := Fin.le_def.2 (Nat.mul_le_mul_left 2 (Fin.le_def.1 h))

/-- The inclusion of the even vertices is right anodyne. -/
theorem rightAnodyne_evenVertices (n : ℕ) : SSet.rightAnodyne (orderSimplexMap.{u} (evenVertices n)) :=
  rightAnodyne_simplexMap _
    ⟨fun i => ⟨(i.1 + 1) / 2, by omega⟩,
      fun _ _ h => Fin.le_def.2 (Nat.div_le_div_right (Nat.succ_le_succ (Fin.le_def.1 h)))⟩
    (fun i => Fin.ext (show (2 * i.1 + 1) / 2 = i.1 by omega))
    fun i => Fin.le_def.2 (show i.1 ≤ 2 * ((i.1 + 1) / 2) by omega)

/-- The last three vertices of `Δ[2 * (n + 1)]`. -/
def lastTwo (n : ℕ) : Fin 3 →o Fin (2 * (n + 1) + 1) where
  toFun k := ⟨2 * n + k.1, by omega⟩
  monotone' _ _ h := Fin.le_def.2 (Nat.add_le_add_left (Fin.le_def.1 h) (2 * n))

/-- One step of the interleaving: a pair of simplices in `M` and `A` with the same even part is
lengthened by an edge of `M` and a factorisation of its image. -/
theorem exists_interleaving_step [Quasicategory M] [Quasicategory A] (Φ : M ⟶ A) {n : ℕ}
    (m : Δ[n] ⟶ M) (b : Δ[2 * n] ⟶ A) (hmb : orderSimplexMap (evenVertices n) ≫ b = m ≫ Φ)
    {y y' : M _⦋0⦌} (hy : m.app _ (stdVertex (Fin.last n)) = y) (e : Edge y y') {a : A _⦋0⦌}
    {u : Edge (Φ.app _ y) a} {v : Edge a (Φ.app _ y')} (h : Edge.CompStruct u v (e.map Φ)) :
    ∃ (m' : Δ[n + 1] ⟶ M) (b' : Δ[2 * (n + 1)] ⟶ A),
      orderSimplexMap (initialPart n.le_succ) ≫ m' = m ∧
      orderSimplexMap (initialPart (Nat.mul_le_mul_left 2 n.le_succ)) ≫ b' = b ∧
      orderSimplexMap (evenVertices (n + 1)) ≫ b' = m' ≫ Φ ∧
      m'.app _ (stdVertex (Fin.last (n + 1))) = y' ∧
      b'.app _ (stdVertex ⟨2 * n + 1, by omega⟩) = a ∧
      orderSimplexMap (lastTwo n) ≫ b' = SSet.yonedaEquiv.symm h.simplex := by
  have : Mono (orderSimplexMap.{u} (a := 0) (OrderHom.const _ (Fin.last n))) :=
    rightAnodyne_le_monomorphisms _ (rightAnodyne_lastVertex n)
  obtain ⟨k, hk₀, hk₁, hkc⟩ := exists_cylinder_extension_rightAnodyne
    (orderSimplexMap.{u} (a := 0) (OrderHom.const _ (Fin.last n))) (rightAnodyne_lastVertex n) m
    (k' := snd (Δ[0] : SSet.{u}) Δ[1] ≫ e.toMap) (z := y') (by
      rw [← Category.assoc, ι₀_snd, const_comp]
      refine SSet.yonedaEquiv.injective ?_
      rw [yonedaEquiv_const, SSet.yonedaEquiv_comp]
      exact ((yonedaEquiv_symm_app_zero e.edge).trans e.src_eq).trans
        (hy.symm.trans (congrArg (m.app _) (SSet.stdSimplex.ext _ _ fun _ => rfl))))
    (by
      rw [← Category.assoc, ι₁_snd, const_comp]
      exact congrArg SSet.const ((yonedaEquiv_symm_app_one e.edge).trans e.tgt_eq))
  obtain ⟨m', hm'₁, hm'k, hm'e⟩ := exists_lengthening (OrderHom.id : Fin (n + 1) →o Fin (n + 1))
    (rightAnodyne_simplexMap _ OrderHom.id (fun _ => rfl) fun _ => le_rfl) rfl m k
    (hk₀.trans ((congrArg (· ≫ m) ((congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ rfl))).trans (CategoryTheory.Functor.map_id _ _))).trans
        (Category.id_comp _)).symm) hk₁
  have hlast : lastEdge n ≫ m' = e.toMap := by
    have e₁ : lastEdge.{u} n ≫ addTop n =
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
          (orderSimplexMap (a := 0) (OrderHom.const _ (Fin.last n)) ▷ Δ[1]) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> ext d z <;>
        refine SSet.stdSimplex.ext _ _ fun l => Fin.ext ?_
      · exact min_eq_right (Nat.le_add_right _ _)
      · change ((stepMap (n + 1) (n + 1) ⟨n + (SSet.stdSimplex.asOrderHom z l).1, _⟩)).1 =
          (SSet.stdSimplex.asOrderHom z l).1
        obtain ⟨r, hr⟩ : ∃ r, SSet.stdSimplex.asOrderHom z l = r := ⟨_, rfl⟩
        have key : ∀ r : Fin 2, ∀ hlt : n + r.1 < n + 2,
            (stepMap (n + 1) (n + 1) ⟨n + r.1, hlt⟩).1 = r.1 := by
          intro r hlt
          fin_cases r
          · exact congrArg Fin.val (if_pos (Nat.lt_succ_self n))
          · exact congrArg Fin.val (if_neg (lt_irrefl (n + 1)))
        exact key _ _
    rw [hm'e, reassoc_of% e₁, hkc, lift_snd_assoc, Category.id_comp]
  obtain ⟨g, hg₁, hgk, hge⟩ := exists_lengthening (evenVertices n) (rightAnodyne_evenVertices n)
    rfl b (k ≫ Φ) (by rw [← Category.assoc, hk₀, hmb])
    (by rw [← Category.assoc, hk₁, const_comp])
  have hg : orderSimplexMap (addLast (evenVertices n)) ≫ g = m' ≫ Φ := by
    rw [hgk, ← Category.assoc, ← hm'k]
    refine congrArg (· ≫ Φ) ?_
    refine (congrArg (· ≫ m') ?_).trans (Category.id_comp _)
    refine (congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => Fin.ext ?_)))).trans (CategoryTheory.Functor.map_id _ _)
    by_cases hi : i.1 ≤ n
    · exact addLast_of_le _ i hi
    · exact (addLast_of_not_le _ i hi).trans (by
        have h2 : i.1 < n + 2 := i.2
        change n + 1 = i.1
        omega)
  obtain ⟨-, hτ, -⟩ := h.δ_comp_simplex
  obtain ⟨b', hb'₁, hb'τ⟩ := exists_refinement g (SSet.yonedaEquiv.symm h.simplex) (by
    have hge' : lastEdge (2 * n) ≫ g = e.toMap ≫ Φ := by
      rw [hge, ← hlast, hm'e]
      simp only [Category.assoc]
    rw [hτ, hge']
    exact SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Edge.toMap, Edge.toMap, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      rfl))
  refine ⟨m', b', ?_, ?_, ?_, ?_, ?_, hb'τ⟩
  · refine Eq.trans (congrArg (· ≫ m') ?_) hm'₁
    exact congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => (Fin.succAbove_last_apply i).symm)))
  · refine Eq.trans ?_ ((congrArg (SSet.stdSimplex.δ (Fin.last _) ≫ ·) hb'₁).trans hg₁)
    refine Eq.trans (congrArg (· ≫ b') ?_) (Category.assoc _ _ _)
    ext d z
    refine SSet.stdSimplex.ext _ _ fun l => Fin.ext ?_
    change (SSet.stdSimplex.asOrderHom z l).1 = ((Fin.last (2 * n + 1)).castSucc.succAbove
      ((Fin.last (2 * n + 1)).succAbove (SSet.stdSimplex.asOrderHom z l))).1
    have := (SSet.stdSimplex.asOrderHom z l).2
    rw [Fin.succAbove_last]
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simpa using this))]
    rfl
  · rw [← hg, ← hb'₁, ← Category.assoc (orderSimplexMap (addLast _))]
    refine congrArg (· ≫ b') ?_
    ext d z
    refine SSet.stdSimplex.ext _ _ fun l => Fin.ext ?_
    have key : ∀ i : Fin (n + 2), 2 * i.1 = ((Fin.last (2 * n + 1)).castSucc.succAbove
        (addLast (evenVertices n) i)).1 := fun i => by
      by_cases hi : i.1 ≤ n
      · have e := addLast_of_le (evenVertices n) i hi
        have : (evenVertices n ⟨i.1, Nat.lt_succ_of_le hi⟩).1 = 2 * i.1 := rfl
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simp; omega))]
        simp [e, this]
      · have e := addLast_of_not_le (evenVertices n) i hi
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp [e]))]
        have := i.2
        simp [e]
        omega
    exact key _
  · have h1 := congrArg (fun φ => φ.app (op ⦋0⦌) (stdVertex 1)) hlast
    refine Eq.trans ?_ ((yonedaEquiv_symm_app_one e.edge).trans e.tgt_eq)
    refine Eq.trans ?_ h1
    exact congrArg (m'.app _) (SSet.stdSimplex.ext _ _ fun _ => rfl)
  · have h1 := congrArg (fun φ => φ.app (op ⦋0⦌) (stdVertex 1)) hb'τ
    refine Eq.trans (Eq.trans ?_ h1) ?_
    · exact congrArg (b'.app _) (SSet.stdSimplex.ext _ _ fun _ => rfl)
    · have hd := h.δ_comp_simplex.1
      refine Eq.trans ?_ ((yonedaEquiv_symm_app_one u.edge).trans u.tgt_eq)
      refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋0⦌) (stdVertex 1)) hd)
      exact congrArg ((SSet.yonedaEquiv.symm h.simplex).app _)
        (SSet.stdSimplex.ext _ _ fun _ => rfl)

/-- The arrow between two numbers. -/
def natArrow {i j : ℕ} (h : i ≤ j) : natNerve.{u} _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show (⟨i⟩ : ULift.{u} ℕ) ≤ ⟨j⟩ from h))

/-- **Interleaving.**  Edges of `M` whose images are factored through objects of `A` give a
diagram on the natural numbers in `M` and one in `A` with the same even part, the middle objects
on odd numbers and the two factors on the arrows to and from them. -/
theorem exists_interleaving_arrows [Quasicategory M] [Quasicategory A] (Φ : M ⟶ A) (x : ℕ → M _⦋0⦌)
    (e : ∀ n, Edge (x n) (x (n + 1))) (a : ℕ → A _⦋0⦌) (u : ∀ n, Edge (Φ.app _ (x n)) (a n))
    (v : ∀ n, Edge (a n) (Φ.app _ (x (n + 1))))
    (h : ∀ n, Edge.CompStruct (u n) (v n) ((e n).map Φ)) :
    ∃ (m : natNerve.{u} ⟶ M) (b : natNerve.{u} ⟶ A), nerveMap evens ≫ b = m ≫ Φ ∧
      (∀ n, m.app _ (natVertex n) = x n) ∧ (∀ n, b.app _ (natVertex (2 * n + 1)) = a n) ∧
      ∀ n, b.app _ (natArrow (Nat.le_succ (2 * n))) = (u n).edge ∧
        b.app _ (natArrow (Nat.le_succ (2 * n + 1))) = (v n).edge := by
  let Good (n : ℕ) : Type u := {p : (Δ[n] ⟶ M) × (Δ[2 * n] ⟶ A) //
    orderSimplexMap (evenVertices n) ≫ p.2 = p.1 ≫ Φ ∧ p.1.app _ (stdVertex (Fin.last n)) = x n}
  choose m' b' hm hb heven hlast hmid hlast₂ using fun n (p : Good n) =>
    exists_interleaving_step Φ p.1.1 p.1.2 p.2.1 p.2.2 (e n) (h n)
  let start : Good 0 := ⟨(SSet.yonedaEquiv.symm (x 0), SSet.yonedaEquiv.symm (Φ.app _ (x 0))), by
    refine (congrArg (· ≫ _) ((congrArg SSet.stdSimplex.map (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))).trans
        (CategoryTheory.Functor.map_id _ _))).trans ?_
    exact (Category.id_comp _).trans (SSet.yonedaEquiv.injective
      (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])), by
    rw [SSet.yonedaEquiv_symm_zero, const_app_zero]⟩
  let S : ∀ n, Good n := fun n =>
    Nat.rec start (fun n p => ⟨(m' n p, b' n p), heven n p, hlast n p⟩) n
  refine ⟨ofFamily (c := id) (fun _ => le_rfl) monotone_id (fun n => (S n).1.1)
      fun n => hm n (S n),
    ofFamily (c := fun n => 2 * n) (fun k => by show k ≤ 2 * k; omega)
      (fun _ _ hk => Nat.mul_le_mul_left 2 hk) (fun n => (S n).1.2) fun n => hb n (S n),
    ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · ext d s
    let N := (s.obj (Fin.last _)).down
    refine (familyValue_eq (c := fun n => 2 * n) (fun k => by show k ≤ 2 * k; omega) (fun _ _ hk => Nat.mul_le_mul_left 2 hk) (fun n => (S n).1.2)
      (fun n => hb n (S n)) ((nerveMap evens).app d s) N
      fun i => Nat.mul_le_mul_left 2 (obj_le_last s i)).trans ?_
    exact (congrArg ((S N).1.2.app d) (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
      (congrArg (fun φ => φ.app d (natSimplex s N (obj_le_last s))) (S N).2.1)
  · exact (ofFamily_natVertex (c := id) _ _ _ _ n le_rfl).trans (S n).2.2
  · exact (ofFamily_natVertex (c := fun n => 2 * n) _ _ _ _ (n + 1) (by show 2 * n + 1 ≤ 2 * (n + 1); omega)).trans
      (hmid n (S n))
  · have key : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * (n + 1)) (p q : Fin 3)
        (hp : 2 * n + p.1 = i) (hq : 2 * n + q.1 = j) (hpq : p ≤ q) {A' : A _⦋1⦌},
        A.map (SimplexCategory.mkOfLe p q hpq).op (h n).simplex = A' →
        (ofFamily (c := fun n => 2 * n) (fun k => by show k ≤ 2 * k; omega)
          (fun _ _ hk => Nat.mul_le_mul_left 2 hk) (fun n => (S n).1.2) fun n => hb n (S n)).app _
            (natArrow hij) = A' := by
      intro i j hij hj p q hp hq hpq A' hA
      refine (familyValue_eq (c := fun n => 2 * n) (fun k => by show k ≤ 2 * k; omega)
        (fun _ _ hk => Nat.mul_le_mul_left 2 hk) (fun n => (S n).1.2) (fun n => hb n (S n))
        (natArrow hij) (n + 1) fun r => ?_).trans ?_
      · fin_cases r
        · exact hij.trans hj
        · exact hj
      · refine Eq.trans (congrArg ((S (n + 1)).1.2.app _) ?_)
          ((congrArg (fun φ => φ.app _ (SSet.stdSimplex.objEquiv.symm
            (SimplexCategory.mkOfLe p q hpq))) (hlast₂ n (S n))).trans hA)
        refine SSet.stdSimplex.ext _ _ fun r => ?_
        fin_cases r
        · exact Fin.ext hp.symm
        · exact Fin.ext hq.symm
    have hδ : ∀ (φ ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌),
        (∀ r : Fin 2, φ.toOrderHom r = ψ.toOrderHom r) →
        A.map φ.op (h n).simplex = A.map ψ.op (h n).simplex := fun φ ψ hφ => by
      rw [SimplexCategory.Hom.ext φ ψ (OrderHom.ext _ _ (funext hφ))]
    exact ⟨key _ (by omega) 0 1 rfl rfl (by decide) ((hδ _ _ (by decide)).trans (h n).d₂),
      key _ (by omega) 1 2 rfl rfl (by decide) ((hδ _ _ (by decide)).trans (h n).d₀)⟩

/-- Interleaving, forgetting the arrows. -/
theorem exists_interleaving [Quasicategory M] [Quasicategory A] (Φ : M ⟶ A) (x : ℕ → M _⦋0⦌)
    (e : ∀ n, Edge (x n) (x (n + 1))) (a : ℕ → A _⦋0⦌) (u : ∀ n, Edge (Φ.app _ (x n)) (a n))
    (v : ∀ n, Edge (a n) (Φ.app _ (x (n + 1))))
    (h : ∀ n, Edge.CompStruct (u n) (v n) ((e n).map Φ)) :
    ∃ (m : natNerve.{u} ⟶ M) (b : natNerve.{u} ⟶ A), nerveMap evens ≫ b = m ≫ Φ ∧
      (∀ n, m.app _ (natVertex n) = x n) ∧ ∀ n, b.app _ (natVertex (2 * n + 1)) = a n := by
  obtain ⟨m, b, hmb, hm, hb, -⟩ := exists_interleaving_arrows Φ x e a u v h
  exact ⟨m, b, hmb, hm, hb⟩

end InfinityCat
