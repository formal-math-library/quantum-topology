import Canon.AlgebraicTopology.Quasicategory.Operad.Wreath

open CategoryTheory Opposite

noncomputable section

namespace Operad

namespace WreathSanity

/-- The little `1`-cube `(0, 1/2)`. -/
def cubeLo : LittleCube 1 :=
  ⟨0, fun _ ↦ 1 / 2, fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- The little `1`-cube `(1/2, 1)`. -/
def cubeHi : LittleCube 1 :=
  ⟨fun _ ↦ 1 / 2, 1, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩

/-- The little `2`-cube `(0, 1) × (0, 1/2)`. -/
def cubeLast : LittleCube 2 :=
  ⟨0, ![1, 1 / 2], fun _ ↦ le_rfl, fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num⟩

/-- `cubeLo` and `cubeHi` have disjoint interiors. -/
theorem disjoint_lo_hi : Disjoint cubeLo.openBox cubeHi.openBox :=
  Set.disjoint_left.2 fun _ hx hy ↦
    lt_irrefl (1 / 2 : ℝ) ((Set.mem_univ_pi.1 hy 0).1.trans (Set.mem_univ_pi.1 hx 0).2)

/-- The element `(a, b)` of `P`, with a single class. -/
def ofIoo (a b : ℝ) (ha : -1 ≤ a) (hb : b ≤ 1) : PartitionedInterval where
  carrier := Set.Ioo a b
  subset_Ioo _ hx := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  finite_union := ⟨{(a, b)}, by simp⟩
  rel x y := x ∈ Set.Ioo a b ∧ y ∈ Set.Ioo a b
  mem_of_rel _ _ h := h
  rel_of_mem_component _ hx _ hy := ⟨hx, connectedComponentIn_subset _ _ hy⟩
  rel_symm _ _ h := ⟨h.2, h.1⟩
  rel_trans _ _ _ h h' := ⟨h.1, h'.2⟩
  convex _ _ _ _ _ hy h := ⟨h.1, hy⟩

/-- `I₂ = (−1, 0) ∪ (0, 1)`. -/
def twoIntervals : Set ℝ := Set.Ioo (-1) 0 ∪ Set.Ioo 0 1

/-- `I₂ ⊆ (−1, 1)`. -/
theorem twoIntervals_subset : twoIntervals ⊆ Set.Ioo (-1) 1 := fun _ hx ↦ by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- `I₂` is a finite union of open intervals. -/
theorem twoIntervals_union :
    ∃ s : Finset (ℝ × ℝ), twoIntervals = ⋃ p ∈ s, Set.Ioo p.1 p.2 :=
  ⟨{(-1, 0), (0, 1)}, by ext x; simp [twoIntervals]⟩

/-- `(I₂, ∼)` with the two components identified. -/
def twoGlued : PartitionedInterval where
  carrier := twoIntervals
  subset_Ioo := twoIntervals_subset
  finite_union := twoIntervals_union
  rel x y := x ∈ twoIntervals ∧ y ∈ twoIntervals
  mem_of_rel _ _ h := h
  rel_of_mem_component _ hx _ hy := ⟨hx, connectedComponentIn_subset _ _ hy⟩
  rel_symm _ _ h := ⟨h.2, h.1⟩
  rel_trans _ _ _ h h' := ⟨h.1, h'.2⟩
  convex _ _ _ _ _ hy h := ⟨h.1, hy⟩

/-- `(I₂, ∼)` with the two components separate. -/
def twoApart : PartitionedInterval where
  carrier := twoIntervals
  subset_Ioo := twoIntervals_subset
  finite_union := twoIntervals_union
  rel x y := x ∈ twoIntervals ∧ y ∈ twoIntervals ∧ (x < 0 ↔ y < 0)
  mem_of_rel _ _ h := ⟨h.1, h.2.1⟩
  rel_of_mem_component x hx y hy := by
    have hS := isPreconnected_connectedComponentIn (x := x) (F := twoIntervals)
    have hxS := mem_connectedComponentIn hx
    have hsub := connectedComponentIn_subset twoIntervals x
    have h0 : (0 : ℝ) ∉ twoIntervals := by simp [twoIntervals]
    refine ⟨hx, hsub hy, fun hx0 ↦ ?_, fun hy0 ↦ ?_⟩
    · by_contra hy0
      exact h0 (hsub (hS.Icc_subset hxS hy ⟨hx0.le, not_lt.1 hy0⟩))
    · by_contra hx0
      exact h0 (hsub (hS.Icc_subset hy hxS ⟨hy0.le, not_lt.1 hx0⟩))
  rel_symm _ _ h := ⟨h.2.1, h.1, h.2.2.symm⟩
  rel_trans _ _ _ h h' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
  convex _ _ _ hxy hyz hy h := ⟨h.1, hy, fun hx0 ↦ hyz.trans (h.2.2.1 hx0), fun hy0 ↦ hxy.trans hy0⟩

/-- The morphism `(⟨1⟩) → (⟨1⟩)` of `W` with outer cube `c` and identity fibre map. -/
def cubeMor (k k' : ℕ) (c : LittleCube k) :
    WreathModel.Hom (WreathModel.single k k' 1) (WreathModel.single k k' 1) :=
  ⟨fun _ ↦ some ⟨⟨0, Nat.one_pos⟩, c, LittleCubesTensor.Hom.id k' 1⟩,
    fun a b _ _ _ h _ _ ↦ absurd (Subsingleton.elim (α := Fin 1) a b) h⟩

/-- The morphism `(⟨1⟩) → (⟨1⟩)` of `W` with unit outer cube and inert fibre map. -/
def inertFibre (k k' : ℕ) :
    WreathModel.Hom (WreathModel.single k k' 1) (WreathModel.single k k' 1) :=
  ⟨fun _ ↦ some ⟨⟨0, Nat.one_pos⟩, LittleCube.unit, ⟨fun _ ↦ none, fun _ _ _ _ _ _ h ↦
    by simp only [reduceCtorEq] at h⟩⟩,
    fun a b _ _ _ h _ _ ↦ absurd (Subsingleton.elim (α := Fin 1) a b) h⟩

/-- A point of `T((⟨1⟩, ⟨1⟩))` (`E₁ ≀ E₀`, `n = 1`): outer cubes `(0, 1/2)`, `(1/2, 1)`. -/
def tPoint : (⟨⟨2, fun _ ↦ 1⟩⟩ : WreathModel.Active 1 0) ⟶ ⟨WreathModel.single 1 0 1⟩ :=
  ⟨(⟨fun i ↦ some ⟨⟨0, Nat.one_pos⟩, ![cubeLo, cubeHi] i, ⟨fun _ ↦ some (⟨0, Nat.one_pos⟩,
      LittleCube.unit), fun a b _ _ _ h _ _ ↦ absurd (Subsingleton.elim (α := Fin 1) a b) h⟩⟩,
    fun a b j c d hab ha hb ↦ by
      have hc := (Prod.mk.inj (Option.some.inj ha)).2
      have hd := (Prod.mk.inj (Option.some.inj hb)).2
      subst hc hd
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact disjoint_lo_hi
      · exact disjoint_lo_hi.symm
      · exact absurd rfl hab⟩ : WreathModel.Hom _ _),
    fun _ ↦ ⟨_, rfl, fun _ ↦ Option.some_ne_none _⟩⟩

/-- A point of `U(⟨1⟩)` in `tE⊗₂`, `n = 1`: the cube `(0, 1) × (0, 1/2)`. -/
def uPoint : (⟨(1 : ℕ)⟩ : LittleCubesTensor.Envelope 2) ⟶ ⟨(1 : ℕ)⟩ :=
  ⟨(⟨fun _ ↦ some (⟨0, Nat.one_pos⟩, cubeLast),
    fun a b _ _ _ h _ _ ↦ absurd (Subsingleton.elim (α := Fin 1) a b) h⟩ :
      LittleCubesTensor.Hom 2 1 1), fun _ ↦ Option.some_ne_none _⟩

/-- The point of `U(⟨1⟩)` in `tE⊗₁` given by the cube `(0, 1/2)`. -/
def uPointLo : (⟨(1 : ℕ)⟩ : LittleCubesTensor.Envelope 1) ⟶ ⟨(1 : ℕ)⟩ :=
  ⟨(⟨fun _ ↦ some (⟨0, Nat.one_pos⟩, cubeLo),
    fun a b _ _ _ h _ _ ↦ absurd (Subsingleton.elim (α := Fin 1) a b) h⟩ :
      LittleCubesTensor.Hom 1 1 1), fun _ ↦ Option.some_ne_none _⟩

/-- `(⟨1⟩, ρ = id)` in `E_1`. -/
def markedOne (k : ℕ) : LittleCubesTensor.Marked k 1 := ⟨1, Function.Embedding.refl _⟩

/-- `((⟨1⟩), ρ(0) = (0, 0))` in `W_1`. -/
def wMarkedOne (k : ℕ) : WreathModel.Marked 1 k 1 :=
  ⟨⟨1, fun _ ↦ 1⟩, fun _ ↦ ⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩,
    fun a b _ ↦ Subsingleton.elim (α := Fin 1) a b⟩

/-- The point of `T^1((⟨1⟩), ρ)` for `E₁ ≀ E₀` with outer cube `(0, 1/2)`. -/
def tPointLo : (⟨(wMarkedOne 0).toWreathModel⟩ : WreathModel.Active 1 0) ⟶
    ⟨WreathModel.single 1 0 1⟩ :=
  ⟨(cubeMor 1 0 cubeLo : WreathModel.Hom _ _), fun _ ↦ ⟨_, rfl, fun _ ↦ Option.some_ne_none _⟩⟩

/-- `((⟨1⟩, ⟨1⟩), ρ(0) = (0, 0))` in `W_1`. -/
def wMarkedTwo (k : ℕ) : WreathModel.Marked 1 k 1 :=
  ⟨⟨2, fun _ ↦ 1⟩, fun _ ↦ ⟨0, ⟨0, Nat.one_pos⟩⟩, fun _ _ _ ↦ Subsingleton.elim (α := Fin 1) _ _⟩

/-- The block swap `(⟨1⟩, ⟨1⟩) → (⟨1⟩, ⟨1⟩)` of `W`: unit cubes, identity fibre maps. -/
def swapHom (k : ℕ) :
    WreathModel.Hom (wMarkedTwo k).toWreathModel (wMarkedTwo k).toWreathModel :=
  ⟨fun i ↦ some ⟨i.rev, LittleCube.unit, LittleCubesTensor.Hom.id k 1⟩, fun _ _ _ _ _ hab ha hb ↦
    absurd (Fin.rev_injective ((congrArg Prod.fst (Option.some.inj ha)).trans
      (congrArg Prod.fst (Option.some.inj hb)).symm)) hab⟩

/-- The endomorphism of `(⟨1⟩, ρ = id)` in `E_1` with cube `c`. -/
def markedCubeMor (k : ℕ) (c : LittleCube k) : markedOne k ⟶ markedOne k :=
  ⟨⟨fun _ ↦ some (⟨0, Nat.one_pos⟩, c), fun a b _ _ _ h _ _ ↦
    absurd (Subsingleton.elim (α := Fin 1) a b) h⟩,
    ⟨Equiv.refl _, fun x ↦ by obtain rfl := Subsingleton.elim (α := Fin 1) x ⟨0, Nat.one_pos⟩; rfl⟩,
    fun r ↦ by obtain rfl := Subsingleton.elim (α := Fin 1) r ⟨0, Nat.one_pos⟩; rfl⟩

/-- The endomorphism of `((⟨1⟩), ρ(0) = (0, 0))` in `W_1` with outer cube `c`, identity fibre. -/
def wMarkedCubeMor (k : ℕ) (c : LittleCube 1) : wMarkedOne k ⟶ wMarkedOne k :=
  ⟨cubeMor 1 k c, ⟨fun _ ↦ ⟨_, rfl, fun _ ↦ Option.some_ne_none _⟩, Equiv.refl _, fun x ↦ by
    obtain ⟨i, s⟩ := x
    obtain rfl := Subsingleton.elim (α := Fin 1) i ⟨0, Nat.one_pos⟩
    rfl⟩, fun _ ↦ rfl⟩

/-- The empty element `(∅, ∅)` of `P`. -/
def emptyPI : PartitionedInterval where
  carrier := ∅
  subset_Ioo := Set.empty_subset _
  finite_union := ⟨∅, by simp⟩
  rel _ _ := False
  mem_of_rel _ _ h := h.elim
  rel_of_mem_component _ hx := hx.elim
  rel_symm _ _ h := h
  rel_trans _ _ _ h := h.elim
  convex _ _ _ _ _ _ h := h

end WreathSanity

open WreathSanity

/-- The hom-spaces of `W` are not discrete: moving the outer cube is a continuous path of
morphisms `(⟨1⟩) → (⟨1⟩)`. -/
theorem WreathModel.continuous_cubeMor (k k' : ℕ) : Continuous (cubeMor k k') := by
  refine continuous_induced_rng.2 (continuous_pi fun _ ↦ ?_)
  exact continuous_inl.comp (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const))

/-- The projection `W → tE⊗_k`, `(⟨mᵢ⟩) ↦ ⟨b⟩`, is a functor: the image of a composite is the
composite of the images. -/
theorem WreathModel.outer_comp {k k' : ℕ} {X Y Z : WreathModel k k'} (f : X ⟶ Y) (g : Y ⟶ Z) :
    WreathModel.Hom.outer (f ≫ g) =
      (WreathModel.Hom.outer f).comp (WreathModel.Hom.outer g) := by
  refine Subtype.ext (funext fun i ↦ ?_)
  change WreathModel.outerData (WreathModel.compData f g) i = _
  simp only [WreathModel.outerData, WreathModel.compData, WreathModel.Hom.outer,
    LittleCubesTensor.Hom.comp]
  rcases f.1 i with _ | ⟨j, c, u⟩; · rfl
  simp only [Option.bind_some, Option.map_some]
  rcases g.1 j with _ | ⟨l, d, v⟩ <;> rfl

/-- `W` is a topological category: composition `Map_W(X, Y) × Map_W(Y, Z) → Map_W(X, Z)` is jointly
continuous. -/
theorem WreathModel.continuous_comp {k k' : ℕ} (X Y Z : WreathModel k k') :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) ↦ p.1 ≫ p.2 :=
  (WreathModel.compMap X Y Z).continuous

/-- `θ` fixes the cube convention: the cube of `(i, a)` is `d × c`, with `c` the cube of `i` and `d`
that of `a` in `gᵢ` (the outer `E_k`-coordinates last). -/
theorem WreathModel.totalFunctor_map_cube {k k' : ℕ} {X Y : WreathModel k k'} (f : X ⟶ Y)
    (i : Fin X.len) (a : Fin (X.obj i)) (j : Fin Y.len) (c : LittleCube k)
    (u : LittleCubesTensor.Hom k' (X.obj i) (Y.obj j)) (hf : f.1 i = some ⟨j, c, u⟩)
    (l : Fin (Y.obj j)) (d : LittleCube k') (hu : u.1 a = some (l, d)) :
    ((WreathModel.totalFunctor k k').map f :
      LittleCubesTensor.Hom (k' + k) (∑ i, X.obj i) (∑ j, Y.obj j)).1 (finSigmaFinEquiv ⟨i, a⟩) =
      some (finSigmaFinEquiv ⟨j, l⟩, d.prod c) := by
  change Option.bind ((f : WreathModel.Hom X Y).1
    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, a⟩)).1) _ = _
  rw [Equiv.symm_apply_apply]
  change Option.bind ((f : WreathModel.Hom X Y).1 i) _ = _
  rw [hf]
  change Option.map _ (u.1 a) = _
  rw [hu]
  rfl

/-- Degenerate case: the empty sequence `()` is a zero object of `W` (`Map_W((), Y)` and
`Map_W(Y, ())` are points: `() → Y` has no blocks to send, `Y → ()` sends every block to `∗`). -/
theorem WreathModel.isZero_empty (k k' : ℕ) :
    Limits.IsZero (⟨0, Fin.elim0⟩ : WreathModel k k') := by
  refine ⟨fun Y ↦ ⟨⟨⟨⟨fun i ↦ i.elim0, fun a ↦ a.elim0⟩⟩,
    fun f ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩⟩, fun Y ↦ ⟨⟨⟨⟨fun _ ↦ none,
      fun _ _ _ _ _ _ h ↦ absurd h (by simp only [WreathModel.outerData, Option.map_none,
        reduceCtorEq, not_false_eq_true])⟩⟩, fun f ↦ Subtype.ext (funext fun i ↦ ?_)⟩⟩⟩
  rcases f.1 i with _ | ⟨j, -⟩
  · rfl
  · exact j.elim0

/-- Identities lie in `W₀`. -/
theorem WreathModel.zeroMorphisms_id {k k' : ℕ} (X : WreathModel k k') :
    WreathModel.zeroMorphisms k k' (𝟙 X) :=
  ⟨(WreathModel.activeMorphisms k k').id_mem X, Equiv.refl _, fun _ ↦ rfl⟩

/-- No morphism `(⟨2⟩) → (⟨1⟩)` of `W` lies in `W₀` (no bijection `⟨2⟩° ≅ ⟨1⟩°`), although
active ones exist. -/
theorem WreathModel.not_zeroMorphisms_two_one {k k' : ℕ}
    (f : (⟨1, fun _ ↦ 2⟩ : WreathModel k k') ⟶ ⟨1, fun _ ↦ 1⟩) :
    ¬ WreathModel.zeroMorphisms k k' f := by
  rintro ⟨-, e, -⟩
  have := Fintype.card_congr e
  simp only [Fintype.card_sigma, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Fintype.card_fin, Finset.sum_const, Finset.card_singleton, smul_eq_mul, one_mul,
    Fintype.card_unique, mul_one, OfNat.ofNat_ne_one] at this

/-- A morphism of `W` with an inert fibre map `⟨1⟩ → ⟨1⟩` is not active (it is not in `T`). -/
theorem WreathModel.not_active_inertFibre (k k' : ℕ) :
    ¬ WreathModel.activeMorphisms k k' (inertFibre k k') := by
  intro h
  obtain ⟨p, hp, hact⟩ := h ⟨0, Nat.one_pos⟩
  simp only [inertFibre, Option.some.injEq] at hp
  subst hp
  exact hact ⟨0, Nat.one_pos⟩ rfl

/-- No morphism `⟨2⟩ → ⟨1⟩` of `tE⊗_k` lies in `E` (it would induce a bijection `⟨2⟩ ≅ ⟨1⟩`). -/
theorem LittleCubesTensor.not_equivMorphisms_two_one {k : ℕ} (f : LittleCubesTensor.Hom k 2 1) :
    ¬ LittleCubesTensor.equivMorphisms k (X := (2 : ℕ)) (Y := (1 : ℕ)) f := by
  rintro ⟨e, -⟩
  have := Fintype.card_congr e
  simp only [Fintype.card_fin, Fintype.card_unique, OfNat.ofNat_ne_one] at this

/-- `U(⟨1⟩)` for `n = 0` is empty: there is no active map `⟨1⟩ → ⟨0⟩`. -/
theorem LittleCubesTensor.isEmpty_uFunctor_one_zero (k : ℕ) :
    IsEmpty ((LittleCubesTensor.uFunctor k 0).obj (op ⟨(1 : ℕ)⟩)) := by
  refine ⟨fun f ↦ ?_⟩
  let g : (⟨(1 : ℕ)⟩ : LittleCubesTensor.Envelope k) ⟶ ⟨(0 : ℕ)⟩ := f
  have h := g.property ⟨0, Nat.one_pos⟩
  rcases hf : g.hom.1 ⟨0, Nat.one_pos⟩ with _ | ⟨j, c⟩
  · exact h hf
  · exact j.elim0

/-- `T → U ∘ ξ₀` is `f ↦ ξ(f)`: for `E₁ ≀ E₀` it sends the point of `T((⟨1⟩))` with outer cube
`(0, 1/2)` to the point of `U(⟨1⟩)` with cube `2⁰ × (0, 1/2)`. -/
theorem WreathModel.tToU_tPointLo :
    ((WreathModel.tToU 0 1).app (op ⟨(wMarkedOne 0).toWreathModel⟩) tPointLo).hom.1
      ⟨0, Nat.one_pos⟩ = some (⟨0, Nat.one_pos⟩, (LittleCube.unit : LittleCube 0).prod cubeLo) :=
  rfl

/-- Convexity of `∼`: if `0 ∈ I` and `[−1/2] ∼ [1/2]` then `[−1/2] ∼ [0]`. -/
theorem PartitionedInterval.rel_zero_of_rel (P : PartitionedInterval) (h0 : (0 : ℝ) ∈ P.carrier)
    (h : P.rel (-1 / 2) (1 / 2)) : P.rel (-1 / 2) 0 :=
  P.convex _ _ _ (by norm_num) (by norm_num) h0 h

/-- On `(−1, 0) ∪ (0, 1)`, gluing the components is below separating them in `P`, not above. -/
theorem PartitionedInterval.twoGlued_le_twoApart : twoGlued ≤ twoApart ∧ ¬ twoApart ≤ twoGlued := by
  refine ⟨⟨subset_rfl, fun _ _ hx hy _ ↦ ⟨hx, hy⟩⟩, ?_⟩
  rintro ⟨-, h⟩
  have hm : (-1 / 2 : ℝ) ∈ twoIntervals := Or.inl ⟨by norm_num, by norm_num⟩
  have hp : (1 / 2 : ℝ) ∈ twoIntervals := Or.inr ⟨by norm_num, by norm_num⟩
  have := (h _ _ hm hp ⟨hm, hp⟩).2.2.1 (by norm_num)
  norm_num at this

/-- Degenerate case: for the empty element of `P`, `T_{∅}((⟨1⟩)) = ∅` (every point of `T((⟨1⟩))`
has an outer cube, whose interval is not in `∅`). -/
theorem WreathModel.intervalSubset_emptyPI (k : ℕ) :
    WreathModel.intervalSubset (k := k) emptyPI 1 ⟨WreathModel.single 1 k 1⟩ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun f hf ↦ ?_
  obtain ⟨p, hp, -⟩ := f.property ⟨0, Nat.one_pos⟩
  have hm : p.2.1.coordMid 0 ∈ p.2.1.coordInterval 0 := by
    simp only [LittleCube.coordMid, LittleCube.coordInterval, Set.mem_Ioo]
    constructor <;> linarith [p.2.1.lo_lt_hi 0]
  exact hf.1 _ p hp hm

/-- `U_{I,∼}` reads the last coordinate: `(0, 1) × (0, 1/2) ∈ U_{(−1,0)}(⟨1⟩)` in `tE⊗₂`. -/
theorem LittleCubesTensor.uPoint_mem_intervalSubset :
    uPoint ∈ LittleCubesTensor.intervalSubset (k := 1) (ofIoo (-1) 0 le_rfl (by norm_num)) 1
      ⟨(1 : ℕ)⟩ := by
  refine ⟨fun a j d h ↦ ?_, fun a a' _ _ _ hne _ _ _ ↦
    absurd (Subsingleton.elim (α := Fin 1) a a') hne⟩
  obtain rfl := (Prod.mk.inj (Option.some.inj h)).2
  intro x hx
  have hx' : x ∈ Set.Ioo (2 * 0 - 1 : ℝ) (2 * (1 / 2) - 1) := hx
  exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

/-- With `[x] ∼ [y]` for all of `(−1, 1)`, two outer cubes whose fibre maps to `⟨1⟩ × 2⁰` overlap
are excluded from `T_{I,∼}`. -/
theorem WreathModel.tPoint_not_mem_intervalSubset :
    tPoint ∉ WreathModel.intervalSubset (ofIoo (-1) 1 le_rfl le_rfl) 1
      (⟨⟨2, fun _ ↦ 1⟩⟩ : WreathModel.Active 1 0) := by
  rintro ⟨-, h⟩
  have hrel : (ofIoo (-1) 1 le_rfl le_rfl).rel (cubeLo.coordMid 0) (cubeHi.coordMid 0) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [LittleCube.coordMid, cubeLo, cubeHi]
  have := h ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ _ _ (by decide) rfl rfl hrel
    ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ LittleCube.unit LittleCube.unit rfl rfl
  have hx : (fun i : Fin 0 ↦ i.elim0 : Fin 0 → ℝ) ∈ (LittleCube.unit : LittleCube 0).openBox :=
    Set.mem_univ_pi.2 fun i ↦ i.elim0
  exact Set.disjoint_left.1 this hx hx

/-- For `ρ = id : ⟨1⟩ → ⟨1⟩`, the map `U^1(⟨1⟩, ρ) → U₀^1` is the identity. -/
theorem LittleCubesTensor.Marked.uRestrict_markedOne (k : ℕ)
    (f : (⟨(1 : ℕ)⟩ : LittleCubesTensor.Envelope k) ⟶ ⟨(1 : ℕ)⟩) :
    (markedOne k).uRestrict f = f := by
  change LittleCubesTensor.Marked.markHom (markedOne k) ≫ f = f
  rw [show LittleCubesTensor.Marked.markHom (markedOne k) = 𝟙 _ from rfl]
  exact Category.id_comp f

/-- For `W = (⟨1⟩)` with its point marked, the map `T^1(W, ρ) → T₀^1` is the identity. -/
theorem WreathModel.Marked.tRestrict_wMarkedOne (k : ℕ)
    (f : (⟨(wMarkedOne k).toWreathModel⟩ : WreathModel.Active 1 k) ⟶
      ⟨WreathModel.single 1 k 1⟩) :
    (wMarkedOne k).tRestrict f = f := by
  have hm : WreathModel.Marked.markHom (wMarkedOne k) = 𝟙 _ := by
    refine WideSubcategory.hom_ext _ (Subtype.ext (funext fun r ↦ ?_))
    obtain rfl : r = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    refine congrArg some (Sigma.ext rfl (heq_of_eq (Prod.ext rfl
      (Subtype.ext (funext fun s ↦ ?_)))))
    obtain rfl : s = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    rfl
  change WreathModel.Marked.markHom (wMarkedOne k) ≫ f = f
  rw [hm]
  exact Category.id_comp f

/-- `W_a` morphisms respect the marking: the block swap of `(⟨1⟩, ⟨1⟩)` (a morphism of `W₀`) moves
the marked point `(0, 0)` to `(1, 0)`, so it underlies no endomorphism of the marked object. -/
theorem WreathModel.Marked.ne_swapHom (k : ℕ) (f : wMarkedTwo k ⟶ wMarkedTwo k) :
    f.1 ≠ swapHom k := by
  intro h
  have hm := f.2.2 0
  rw [h] at hm
  have h2 : (0 : Fin 2).rev = 0 := congrArg Sigma.fst (Option.some.inj hm)
  exact absurd h2 (by decide)

/-- `E_1` and `W_1` are topological categories acting continuously on `U^1`, `T^1`, and their
hom-spaces are not discrete: moving the cube of the marked point is a continuous path of
endomorphisms, and its action on a fixed point of `U^1` (resp. `T^1`) is continuous. -/
theorem WreathModel.Marked.continuous_actions_cubeMor (k : ℕ)
    (f : (LittleCubesTensor.Marked.uFunctor k 1).obj (op (markedOne k)))
    (g : (WreathModel.Marked.tFunctor k 1).obj (op (wMarkedOne k))) :
    Continuous (fun c ↦ LittleCubesTensor.Marked.uAction k 1 _ _ (markedCubeMor k c, f)) ∧
      Continuous (fun c ↦ WreathModel.Marked.tAction k 1 _ _ (wMarkedCubeMor k c, g)) := by
  have hu : Continuous (markedCubeMor k) := continuous_induced_rng.2
    (continuous_induced_rng.2 (continuous_pi fun _ ↦ continuous_inl.comp
      (continuous_const.prodMk continuous_id)))
  have ht : Continuous (wMarkedCubeMor k) :=
    continuous_induced_rng.2 (WreathModel.continuous_cubeMor 1 k)
  exact ⟨(LittleCubesTensor.Marked.uAction k 1 _ _).continuous.comp (hu.prodMk continuous_const),
    (WreathModel.Marked.tAction k 1 _ _).continuous.comp (ht.prodMk continuous_const)⟩

/-- `ξ₀ : W_a → E_a` and `T^a → U^a ∘ ξ₀` (HA 5.1.3.6): for `E₁ ≀ E₀`, `a = 1`, `ξ₀` sends
`((⟨1⟩), ρ(0) = (0, 0))` to `(⟨1⟩, ρ(0) = 0)`, and the point of `T^1` with outer cube `(0, 1/2)`
goes to the point of `U^1` with cube `2⁰ × (0, 1/2)`. -/
theorem WreathModel.Marked.tToU_wMarkedOne_tPointLo :
    ((WreathModel.Marked.tToU 0 1).app (op (wMarkedOne 0)) tPointLo).hom.1 ⟨0, Nat.one_pos⟩ =
      some (⟨0, Nat.one_pos⟩, (LittleCube.unit : LittleCube 0).prod cubeLo) ∧
    ((WreathModel.Marked.xi₀ 0 1).obj (wMarkedOne 0)).card = 1 ∧
    (((WreathModel.Marked.xi₀ 0 1).obj (wMarkedOne 0)).mark 0 : ℕ) = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- `Û_{I,∼}` imposes the marking: the cube `(0, 1/2)` does not contain `p = 3/4`. -/
theorem LittleCubesTensor.Marked.uPointLo_not_mem_hatIntervalSubset :
    uPointLo ∉ LittleCubesTensor.Marked.hatIntervalSubset (k := 0) (ofIoo (-1) 1 le_rfl le_rfl)
      (fun _ _ ↦ 3 / 4) (markedOne 1) := by
  rintro ⟨-, h⟩
  have hp := h ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ cubeLo rfl
  have h2 : (3 / 4 : ℝ) < 1 / 2 := (Set.mem_univ_pi.1 hp 0).2
  norm_num at h2

/-- `T̂_{I,∼}` imposes the marking: the cube `2⁰ × (0, 1/2)` does not contain `p = 3/4`. -/
theorem WreathModel.Marked.tPointLo_not_mem_hatIntervalSubset :
    tPointLo ∉ WreathModel.Marked.hatIntervalSubset (k := 0) (ofIoo (-1) 1 le_rfl le_rfl)
      (fun _ _ ↦ 3 / 4) (wMarkedOne 0) := by
  rintro ⟨-, h⟩
  have hp := h ⟨0, Nat.one_pos⟩ _ rfl ⟨0, Nat.one_pos⟩ LittleCube.unit rfl
  have h2 : (3 / 4 : ℝ) < 1 / 2 := (Set.mem_univ_pi.1 hp 0).2
  norm_num at h2

end Operad

end
