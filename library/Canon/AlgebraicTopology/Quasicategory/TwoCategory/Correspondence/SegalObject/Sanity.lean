import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.SegalObject
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Tactic.FinCases

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory.SegalObject

/-- The Čech nerve of `A → *` in `Type`: `n`-simplices are the maps `Fin (n + 1) → A`. -/
def cechPoint (A : Type) : SimplicialObject Type where
  obj n := Fin (n.unop.len + 1) → A
  map f := ↾fun x => x ∘ f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The tuples in `Fin 3` omitting some value, a simplicial subset of
`cechPoint (Fin 3)`. -/
def missingValue : SimplicialObject Type where
  obj n := {x : Fin (n.unop.len + 1) → Fin 3 // ∃ a, ∀ i, x i ≠ a}
  map f := ↾fun x => ⟨x.1 ∘ f.unop.toOrderHom, x.2.imp fun _ h _ => h _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Čech nerve of `A → *` satisfies the Segal condition.
Catalogue: ht-def-segal-object-3. -/
theorem isSegal_cechPoint (A : Type) : (cechPoint A).IsSegal := by
  intro n
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y ⟨h₁, h₂⟩ => ?_, fun (x : Fin (n + 1) → A) (e : Fin 2 → A) h => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_
    change x (Fin.succAbove (Fin.last (n + 1)) (Fin.last n)) = x (Fin.last n).castSucc
    rw [Fin.succAbove_last]
  · funext i
    refine Fin.lastCases (motive := fun i => x i = y i) ?_ (fun j => ?_) i
    · exact congrFun h₂ 1
    · have h := congrFun h₁ j
      change x (Fin.succAbove (Fin.last (n + 1)) j) = y (Fin.succAbove (Fin.last (n + 1)) j) at h
      rwa [Fin.succAbove_last] at h
  · have h0 : x (Fin.last n) = e 0 := congrFun h 0
    refine ⟨Fin.snoc (α := fun _ => A) x (e 1), funext fun (j : Fin (n + 1)) => ?_, funext ?_⟩
    · change Fin.snoc (α := fun _ => A) x (e 1) (Fin.succAbove (Fin.last (n + 1)) j) = x j
      rw [Fin.succAbove_last, Fin.snoc_castSucc]
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · change Fin.snoc (α := fun _ => A) x (e 1) (Fin.last n).castSucc = e 0
        rw [Fin.snoc_castSucc, h0]
      · change Fin.snoc (α := fun _ => A) x (e 1) (Fin.last n).succ = e 1
        rw [Fin.succ_last, Fin.snoc_last]

/-- Non-instance: the tuples in `Fin 3` omitting a value do not form a Segal object (the edges
`(0, 1)` and `(1, 2)` are composable but there is no 2-simplex `(0, 1, 2)`).
Catalogue: ht-def-segal-object-3. -/
theorem not_isSegal_missingValue : ¬ missingValue.IsSegal := by
  intro h
  obtain ⟨z, hz₁, hz₂⟩ := Types.exists_of_isPullback (h 1)
    (⟨(![0, 1] : Fin 2 → Fin 3), 2, by decide⟩ : missingValue _⦋1⦌)
    (⟨(![1, 2] : Fin 2 → Fin 3), 0, by decide⟩ : missingValue _⦋1⦌)
    (Subtype.ext (funext fun _ => rfl))
  obtain ⟨a, ha⟩ := z.2
  have e0 : z.1 0 = 0 := congrArg (fun w => w.1 0) hz₁
  have e1 : z.1 1 = 1 := congrArg (fun w => w.1 1) hz₁
  have e2 : z.1 2 = 2 := congrArg (fun w => w.1 1) hz₂
  fin_cases a
  exacts [ha 0 e0, ha 1 e1, ha 2 e2]

/-- Degenerate: a constant simplicial object is Segal (every Segal square is the square of
identities on `c`).
Catalogue: ht-def-segal-object-3. -/
theorem isSegal_const {C : Type*} [Category C] (c : C) :
    ((SimplicialObject.const C).obj c).IsSegal :=
  fun _ => IsPullback.id_horiz (𝟙 c)

/-- `cechPoint A` as a Segal object acting on `A` (`A^{Fin 1} ≅ A`). -/
def cechPointSegal (A : Type) : SegalObject A where
  obj := cechPoint A
  zeroIso := Equiv.toIso (Equiv.funUnique (Fin 1) A)
  isSegal := isSegal_cechPoint A

/-- The Čech nerve of `Fin 3 → *` (the nerve of the indiscrete category on three objects) as a
Segal object acting on `Fin 3`: the Čech nerve of `c → d` at `d = *`.
Catalogue: ht-def-segal-object-3. -/
abbrev R3 : SegalObject (Fin 3) := cechPointSegal (Fin 3)

/-- The edge `(a, b)` of `R3`, as a morphism from the point. -/
def edge (a b : Fin 3) : Unit ⟶ R3.obj _⦋1⦌ := ↾fun _ => (![a, b] : Fin 2 → Fin 3)

/-- The 2-simplex `(0, 1, 2)` of `R3`, as a morphism from the point. -/
def simplex012 : Unit ⟶ R3.obj _⦋2⦌ := ↾fun _ => (![0, 1, 2] : Fin 3 → Fin 3)

/-- The edges `(0, 1)` and `(1, 2)` are composable. -/
theorem edge_w : edge 0 1 ≫ R3.tgt = edge 1 2 ≫ R3.src := rfl

/-- The source of the edge `(0, 2)` is `0` and its target is `2`.
Catalogue: ht-not-source-target-and-multiplication-maps-of-a-segal-object. -/
theorem src_tgt_cechPoint :
    R3.src (![0, 2] : Fin 2 → Fin 3) = 0 ∧ R3.tgt (![0, 2] : Fin 2 → Fin 3) = 2 :=
  ⟨rfl, rfl⟩

/-- The composite of the edges `(0, 1)` and `(1, 2)` is the edge `(0, 2)`.
Catalogue: ht-not-source-target-and-multiplication-maps-of-a-segal-object. -/
theorem mult_cechPoint :
    pullback.lift (f := R3.tgt) (g := R3.src) (edge 0 1) (edge 1 2) edge_w ≫ R3.mult =
      edge 0 2 := by
  suffices hP : ∀ P : IsPullback (R3.obj.δ (n := 1) 2)
      (R3.obj.map (SimplexCategory.mkOfSucc (n := 2) 1).op) R3.tgt R3.src,
      pullback.lift (f := R3.tgt) (g := R3.src) (edge 0 1) (edge 1 2) edge_w ≫ P.isoPullback.inv ≫
        R3.obj.δ 1 = edge 0 2 from hP _
  intro P
  rw [← Category.assoc, show _ ≫ P.isoPullback.inv = simplex012 from ?_]
  · exact ConcreteCategory.hom_ext _ _ fun ⟨⟩ => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  · rw [Iso.comp_inv_eq]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst]
      exact ConcreteCategory.hom_ext _ _ fun ⟨⟩ => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    · rw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd]
      exact ConcreteCategory.hom_ext _ _ fun ⟨⟩ => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- All morphisms of `Type` as vertical and horizontal maps. -/
def allClasses : CorrespondenceClasses Type where
  vert := ⊤
  horiz := ⊤

/-- The correspondence `M_R` of the Čech nerve of `Fin 3 → *` has the source as its horizontal
(pulled back along) leg and the target as its vertical (pushed forward along) leg.
Catalogue: ht-con-the-monad-m-r-associated-to-a-segal-object. -/
theorem monadSpan_legs_cechPoint :
    (R3.monadSpan allClasses trivial trivial).l (![0, 2] : Fin 2 → Fin 3) = 0 ∧
      (R3.monadSpan allClasses trivial trivial).r (![0, 2] : Fin 2 → Fin 3) = 2 :=
  ⟨rfl, rfl⟩

/-- The nerve of a group `G`, as the tuples `x : Fin (n + 1) → G` with `x 0 = 1`; the
arrow `i → j` of a simplex is `(x i)⁻¹ * x j`, and `f` acts by `x ↦ (x (f 0))⁻¹ * x (f ·)`. -/
def nerveGroup (G : Type) [Group G] : SimplicialObject Type where
  obj n := {x : Fin (n.unop.len + 1) → G // x 0 = 1}
  map f := ↾fun x => ⟨fun i => (x.1 (f.unop.toOrderHom 0))⁻¹ * x.1 (f.unop.toOrderHom i),
    inv_mul_cancel _⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun i => ?_)
    change (x.1 0)⁻¹ * x.1 i = x.1 i
    rw [x.2, inv_one, one_mul]
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun i => ?_)
    change _ = ((x.1 _)⁻¹ * x.1 _)⁻¹ * ((x.1 _)⁻¹ * x.1 _)
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
    rfl

/-- The nerve of a group has a single vertex. -/
theorem nerveGroup_zero_ext {G : Type} [Group G] (a b : (nerveGroup G) _⦋0⦌) : a = b :=
  Subtype.ext (funext fun (i : Fin 1) => ((congrArg a.1 (Subsingleton.elim i 0)).trans
    (a.2.trans b.2.symm)).trans (congrArg b.1 (Subsingleton.elim 0 i)))

/-- The nerve of a group satisfies the Segal condition (a simplex `x` and an edge `e` are
glued to `Fin.snoc x (x n * e 1)`). -/
theorem isSegal_nerveGroup (G : Type) [Group G] : (nerveGroup G).IsSegal := by
  intro n
  rw [Types.isPullback_iff]
  refine ⟨ConcreteCategory.hom_ext _ _ fun _ => nerveGroup_zero_ext _ _,
    fun (x y : {x : Fin (n + 2) → G // x 0 = 1}) ⟨h₁, h₂⟩ => ?_,
    fun (x : {x : Fin (n + 1) → G // x 0 = 1}) (e : {x : Fin 2 → G // x 0 = 1}) _ => ?_⟩
  · have hc : ∀ j : Fin (n + 1), x.1 j.castSucc = y.1 j.castSucc := fun j => by
      have h := congrArg (fun w => w.1 j) h₁
      change (x.1 (Fin.succAbove (Fin.last (n + 1)) 0))⁻¹ *
          x.1 (Fin.succAbove (Fin.last (n + 1)) j) =
        (y.1 (Fin.succAbove (Fin.last (n + 1)) 0))⁻¹ *
          y.1 (Fin.succAbove (Fin.last (n + 1)) j) at h
      rwa [Fin.succAbove_last, Fin.castSucc_zero, x.2, y.2, inv_one, one_mul, one_mul] at h
    refine Subtype.ext (funext fun i => ?_)
    refine Fin.lastCases (motive := fun i => x.1 i = y.1 i) ?_ (fun j => hc j) i
    have h := congrArg (fun w => w.1 1) h₂
    change (x.1 (Fin.last n).castSucc)⁻¹ * x.1 (Fin.last n).succ
      = (y.1 (Fin.last n).castSucc)⁻¹ * y.1 (Fin.last n).succ at h
    rwa [hc, Fin.succ_last, mul_right_inj] at h
  · refine ⟨⟨Fin.snoc (α := fun _ => G) x.1 (x.1 (Fin.last n) * e.1 1), ?_⟩,
      Subtype.ext (funext fun j => ?_), Subtype.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))⟩
    · exact (Fin.snoc_castSucc (α := fun _ => G) (i := 0) ..).trans x.2
    · change (Fin.snoc (α := fun _ => G) x.1 (x.1 (Fin.last n) * e.1 1)
          (Fin.succAbove (Fin.last (n + 1)) 0))⁻¹ * Fin.snoc (α := fun _ => G) x.1
          (x.1 (Fin.last n) * e.1 1) (Fin.succAbove (Fin.last (n + 1)) j) = x.1 j
      rw [Fin.succAbove_last, Fin.snoc_castSucc, Fin.snoc_castSucc, x.2, inv_one, one_mul]
    · change (Fin.snoc (α := fun _ => G) x.1 (x.1 (Fin.last n) * e.1 1)
          (Fin.last n).castSucc)⁻¹ *
        Fin.snoc (α := fun _ => G) x.1 (x.1 (Fin.last n) * e.1 1) (Fin.last n).castSucc = e.1 0
      rw [inv_mul_cancel, e.2]
    · change (Fin.snoc (α := fun _ => G) x.1 (x.1 (Fin.last n) * e.1 1)
          (Fin.last n).castSucc)⁻¹ *
        Fin.snoc (α := fun _ => G) x.1 (x.1 (Fin.last n) * e.1 1) (Fin.last n).succ = e.1 1
      rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, inv_mul_cancel_left]

/-- The nerve of `G` as a Segal object acting on the point. Its edges are the elements
of `G`, all with the same endpoints, so `R_1 → c × c` is not injective once `G` is nontrivial. -/
def nerveGroupSegal (G : Type) [Group G] : SegalObject Unit where
  obj := nerveGroup G
  zeroIso := Equiv.toIso
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => 1, rfl⟩
      left_inv := fun _ => nerveGroup_zero_ext _ _
      right_inv := fun _ => rfl }
  isSegal := isSegal_nerveGroup G

/-- The edge `g` of the nerve of `G` (the simplex `(1, g)`), as a morphism from the
point. -/
def groupEdge {G : Type} [Group G] (g : G) : Unit ⟶ (nerveGroupSegal G).obj _⦋1⦌ :=
  ↾fun _ => ⟨![1, g], rfl⟩

/-- Any two edges of the nerve of `G` are composable. -/
theorem groupEdge_w {G : Type} [Group G] (g h : G) :
    groupEdge g ≫ (nerveGroupSegal G).tgt = groupEdge h ≫ (nerveGroupSegal G).src := rfl

/-- The unit of `M_R` for the nerve of a group `G` (acting on the point) is the identity edge
`1`. Every edge is a morphism of spans from the identity span here, so this pins the unit.
Catalogue: ht-con-the-monad-m-r-associated-to-a-segal-object. -/
theorem monadUnit_nerveGroup (G : Type) [Group G] :
    ((nerveGroupSegal G).monadUnit allClasses trivial trivial).hom = groupEdge 1 :=
  ConcreteCategory.hom_ext _ _ fun ⟨⟩ =>
    Subtype.ext (funext (Fin.forall_fin_two.2 ⟨inv_mul_cancel _, inv_mul_cancel _⟩))

/-- The multiplication of `M_R` for the nerve of a group `G` sends the composable pair of edges
`(g, h)` to the edge `g * h`, in this order. Every map of apexes is a morphism of spans
`M_R ∘ M_R ⟶ M_R` here (for instance the second projection), so this pins the multiplication.
Catalogue: ht-con-the-monad-m-r-associated-to-a-segal-object. -/
theorem monadMul_nerveGroup {G : Type} [Group G] (g h : G) :
    pullback.lift (f := (nerveGroupSegal G).tgt) (g := (nerveGroupSegal G).src) (groupEdge g)
        (groupEdge h) (groupEdge_w g h) ≫
        ((nerveGroupSegal G).monadMul allClasses trivial trivial).hom =
      groupEdge (g * h) := by
  change _ ≫ (nerveGroupSegal G).mult = _
  suffices hP : ∀ P : IsPullback ((nerveGroupSegal G).obj.δ (n := 1) 2)
      ((nerveGroupSegal G).obj.map (SimplexCategory.mkOfSucc (n := 2) 1).op)
      (nerveGroupSegal G).tgt (nerveGroupSegal G).src,
      pullback.lift (f := (nerveGroupSegal G).tgt) (g := (nerveGroupSegal G).src) (groupEdge g)
        (groupEdge h) (groupEdge_w g h) ≫ P.isoPullback.inv ≫ (nerveGroupSegal G).obj.δ 1 =
        groupEdge (g * h) from hP _
  intro P
  let z : Unit ⟶ (nerveGroupSegal G).obj _⦋2⦌ := ↾fun _ => ⟨![1, g, g * h], rfl⟩
  rw [← Category.assoc, show _ ≫ P.isoPullback.inv = z from ?_]
  · refine ConcreteCategory.hom_ext _ _ fun ⟨⟩ =>
      Subtype.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · exact inv_mul_cancel _
    · change (1 : G)⁻¹ * (g * h) = g * h
      rw [inv_one, one_mul]
  · rw [Iso.comp_inv_eq]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst]
      refine ConcreteCategory.hom_ext _ _ fun ⟨⟩ =>
        Subtype.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      · exact (inv_mul_cancel _).symm
      · change g = (1 : G)⁻¹ * g
        rw [inv_one, one_mul]
    · rw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd]
      refine ConcreteCategory.hom_ext _ _ fun ⟨⟩ =>
        Subtype.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      · exact (inv_mul_cancel _).symm
      · change h = g⁻¹ * (g * h)
        rw [inv_mul_cancel_left]

/-- The multiplication span of `c_1`: the 2-simplex `(0, 1, 2)` goes to the active edge `(0, 2)`
on the right and to the inert edges `(0, 1)`, `(1, 2)`, in this order, on the left.
Catalogue: ht-con-associative-algebra-structure-on-c-1-in-corr-c-from-a-segal. -/
theorem mulSpan_cechPoint :
    (R3.mulSpan ⊤ ⊤ trivial trivial).r (![0, 1, 2] : Fin 3 → Fin 3) = (![0, 2] : Fin 2 → Fin 3) ∧
      ((R3.mulSpan ⊤ ⊤ trivial trivial).l ≫ prod.fst) (![0, 1, 2] : Fin 3 → Fin 3) =
        (![0, 1] : Fin 2 → Fin 3) ∧
      ((R3.mulSpan ⊤ ⊤ trivial trivial).l ≫ prod.snd) (![0, 1, 2] : Fin 3 → Fin 3) =
        (![1, 2] : Fin 2 → Fin 3) := by
  refine ⟨funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), ?_, ?_⟩
  · simp only [mulSpan, prod.lift_fst]
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  · simp only [mulSpan, prod.lift_snd]
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The unit span of `c_1` sends the vertex `a` to the degenerate edge `(a, a)`.
Catalogue: ht-con-associative-algebra-structure-on-c-1-in-corr-c-from-a-segal. -/
theorem unitSpan_cechPoint :
    (R3.unitSpan ⊤ ⊤ trivial trivial).r (fun _ => (1 : Fin 3) : Fin 1 → Fin 3) =
      (![1, 1] : Fin 2 → Fin 3) :=
  funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The action span of `R` on `c` pulls back along the source (into the `c` factor) and pushes
forward along the target: for the edge `(0, 2)` these are `0` and `2`.
Catalogue: ht-con-convolution-algebra. -/
theorem actionSpan_cechPoint :
    ((R3.actionSpan ⊤ ⊤ trivial trivial).l ≫ prod.fst) (![0, 2] : Fin 2 → Fin 3) = 0 ∧
      (R3.actionSpan ⊤ ⊤ trivial trivial).r (![0, 2] : Fin 2 → Fin 3) = 2 := by
  refine ⟨?_, rfl⟩
  simp only [actionSpan, prod.lift_fst]
  rfl

/-- The unit `s_0 : c ≅ R_0 → R_1` acts trivially: followed by the left leg of the action span it
is `(𝟙 c, s_0)` (the `c` factor is the source, the `R` factor the identity), and followed by the
right leg it is `𝟙 c`.
Catalogue: ht-con-convolution-algebra. -/
theorem actionSpan_unit {C : Type*} [Category C] [HasFiniteProducts C] {c : C}
    (R : SegalObject c) (Wₗ Wᵣ : MorphismProperty C) (hl : Wₗ (prod.lift R.src (𝟙 _)))
    (hr : Wᵣ R.tgt) :
    (R.zeroIso.inv ≫ R.obj.σ 0) ≫ (R.actionSpan Wₗ Wᵣ hl hr).l =
        prod.lift (𝟙 c) (R.zeroIso.inv ≫ R.obj.σ 0) ∧
      (R.zeroIso.inv ≫ R.obj.σ 0) ≫ (R.actionSpan Wₗ Wᵣ hl hr).r = 𝟙 c := by
  have hs : (R.zeroIso.inv ≫ R.obj.σ 0) ≫ R.src = 𝟙 c := by
    rw [Category.assoc, src, SimplicialObject.σ, ← Functor.map_comp_assoc, ← op_comp,
      Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.σ 0) (𝟙 _), op_id,
      Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  have ht : (R.zeroIso.inv ≫ R.obj.σ 0) ≫ R.tgt = 𝟙 c := by
    rw [Category.assoc, tgt, SimplicialObject.σ, ← Functor.map_comp_assoc, ← op_comp,
      Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) ≫ SimplexCategory.σ 0) (𝟙 _),
      op_id, Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  refine ⟨prod.hom_ext ?_ ?_, ht⟩
  · simp only [actionSpan, Category.assoc, prod.lift_fst]
    simpa only [Category.assoc] using hs
  · simp only [actionSpan, Category.assoc, prod.lift_snd, Category.comp_id]

end CategoryTheory.SegalObject
