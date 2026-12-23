/-
Tests of the disc morphisms of the open category.
-/
import Canon.ChainFactorization.OpenCategory.Discs
import Canon.Lemmas.ChainFactorization.CalabiYau.SquareModel
import Canon.Lemmas.ChainFactorization.ConstantTheory.PointCount
import Canon.Lemmas.ChainFactorization.OpenPresentation.GeneratorValues
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Cyclic
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Differential
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Pairing
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Units
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Zigzag

/-!
# Tests of the disc morphisms

A disc morphism has the degree of its disc and is the identity tensor the disc.  For `d = 0` the
morphisms of the product, unit, pairing and copairing count one point, so they are not zero and
carry the sign of their order; a higher product counts none; the disc with four points is seen by a
ternary operation.  A unit is a cycle, the product of two intervals is one disc with the three
marked points in their order, a unit cancels in it on either side and kills a larger disc, the
zigzag is the strip, the pairing is symmetric and the square followed by it is cyclic with its sign.
The differential of the disc of an operation is the signed sum of the composites of two smaller
ones, so that the signs of the discs are tied to each other: for four points it is the difference
of the two bracketings.

The surfaces without marked points are glued from the discs: the copairing followed by the pairing
is the annulus, which changes by `(-1)^d` when its circles are exchanged, and units at both
intervals of the pairing give the disc.
-/

noncomputable section

namespace ChainFactorization.DiscMorphismSanity

open CategoryTheory TheoryCalabiYau ChainDGCategory DGSymmetricMonoidalCategory

open CellList

universe u

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The degree of the morphism is that of the disc. -/
theorem discHom_degree (g : Disc L) (α : List (L × L)) :
    (discHom g α : (openObject (α ++ g.source) : Open K d L) ⟶ _) ∈
      homDeg (openObject (α ++ g.source)) (openObject (α ++ g.target)) (g.deg d) := by
  have h := chainClass_mem (K := K) (d := d) (g.cellBeside α)
  rwa [g.degree_cellBeside] at h

/-- Values of the degree: a unit and the product of two intervals have degree `0`, the disc with
four marked points has degree `1` and the pairing `d`. -/
theorem discHom_degree_values (a b c e : L) :
    (discHom (.unit a) [] : (openObject [] : Open K d L) ⟶ openObject [(a, a)]) ∈ homDeg _ _ 0 ∧
      (discHom (.mult [a, b, c] (by simp)) [] :
        (openObject [(a, b), (b, c)] : Open K d L) ⟶ openObject [(a, c)]) ∈ homDeg _ _ 0 ∧
      (discHom (.mult [a, b, c, e] (by simp)) [] :
        (openObject [(a, b), (b, c), (c, e)] : Open K d L) ⟶ openObject [(a, e)]) ∈ homDeg _ _ 1 ∧
      (discHom (.pairing a b) [] :
        (openObject [(a, b), (b, a)] : Open K d L) ⟶ openObject []) ∈ homDeg _ _ d :=
  ⟨discHom_degree _ _, discHom_degree _ _, discHom_degree _ _, discHom_degree _ _⟩

/-- The copairing has degree `-d`. -/
theorem discHom_copairing_degree (a b : L) :
    (discHom (.copairing a b) [] :
      (openObject [] : Open K d L) ⟶ openObject [(a, b), (b, a)]) ∈ homDeg _ _ (-d) :=
  discHom_degree _ _

/-- For `d = 0` the discs of degree zero count one point and the others none. -/
theorem discHom_count (g : Disc L) (α : List (L × L)) :
    pointChainCount K _ _
        (discHom g α : (openObject (α ++ g.source) : Open K 0 L) ⟶ _).hom =
      if g.deg 0 = 0 then 1 else 0 := by
  show pointChainCount K _ _ (chainClass K 0 (g.cellBeside α)) = _
  rw [pointChainCount_chainClass (g.isNodal_cellBeside α), pointWeight, g.degree_cellBeside]

/-- For `d = 0` the morphism of a product of two intervals, of a unit, of a pairing and of a
copairing is not zero. -/
theorem discHom_ne_zero (g : Disc L) (α : List (L × L)) (hg : g.deg 0 = 0) :
    (discHom g α : (openObject (α ++ g.source) : Open K 0 L) ⟶ _) ≠ 0 := fun h => by
  have hc := discHom_count (K := K) g α
  rw [h, if_pos hg] at hc
  exact one_ne_zero (α := K) (hc.symm.trans (map_zero _))

/-- The disc with four marked points on four distinct branes is not zero: a theory with a
ternary operation sees it. -/
theorem discHom_square_ne_zero :
    (discHom (.mult [(0 : Fin 4), 1, 2, 3] (by simp)) [] :
      (openObject ([] ++ (Disc.mult [(0 : Fin 4), 1, 2, 3] (by simp)).source) : Open ℚ 0 (Fin 4)) ⟶
        _) ≠ 0 := fun h => by
  have hc := congrArg (fun f => valueChains SquareModel.category rfl rfl f.hom
    (SquareModel.category.perm (IntervalPerm.ofEq (openIntervals_openBoundary _).symm)
      (show OnePoint.Triple from (1, 0, 0)))) h
  have hv := valueChains_cellBeside (Φ := SquareModel.category)
    (Disc.mult [(0 : Fin 4), 1, 2, 3] (by simp)) [] (show OnePoint.Triple from (1, 0, 0))
  have h0 := hv.symm.trans (hc.trans (LinearMap.congr_fun (map_zero _) _))
  change (-1 : ℤ) • SquareModel.category.act (Disc.mult [(0 : Fin 4), 1, 2, 3] (by simp)) []
    (show OnePoint.Triple from (1, 0, 0)) = (0 : OnePoint.Triple) at h0
  rw [SquareModel.act_square] at h0
  replace h0 : ((-1 : ℤ) • (-1 : ℚ)) = 0 := congrArg (fun t : OnePoint.Triple => t.2.2) h0
  norm_num at h0

/-- The unit is a cycle. -/
theorem discHom_unit_cycle (a : L) :
    ChainDGCategory.d (R := K) _ _
        (discHom (.unit a) [] : (openObject ([] ++ (Disc.unit a).source) : Open K d L) ⟶ _) =
      0 := by
  refine InducedCategory.hom_ext ?_
  show boundaryChain K d _ _ (chainClass K d ((Disc.unit a).cellBeside [])) = 0
  rw [boundaryChain_chainClass ((Disc.unit a).isNodal_cellBeside []), CellList.boundarySum]
  rfl

/-- The morphism of a product of two intervals is one disc with the three marked points in their
order, the two incoming ones first. -/
theorem discHom_mult (a b c : L) :
    (discHom (.mult [a, b, c] (by simp)) [] :
        (openObject ([] ++ (Disc.mult [a, b, c] (by simp)).source) : Open K d L) ⟶ _).hom =
      chainClass K d ([.disc [(1, some b), (3, some c), (5, some a)],
          .openOut ⟨0, Nat.one_pos⟩ 5, .openIn ⟨0, Nat.succ_pos _⟩ 1, .openIn ⟨1, Nat.le.refl⟩ 3] :
        CellList (openBoundary [(a, b), (b, c)]) (openBoundary [(a, c)])) :=
  rfl

/-- The first relation of the generators: the disc with two outgoing intervals and the disc with
two incoming ones, glued along one interval, give the strip. -/
theorem discHom_zigzag (a b : L) :
    ((discHom (.copairing b a) [(a, b)] :
          (openObject [(a, b)] : Open K d L) ⟶ openObject [(a, b), (b, a), (a, b)]) ≫
        permHom (IntervalPerm.swapLast [] [(a, b), (b, a)] [(a, b)]) ≫
        discHom (.pairing a b) [(a, b)] ≫
        permHom (IntervalPerm.swapLast [] [(a, b)] []) :
          (openObject [(a, b)] : Open K d L) ⟶ openObject [(a, b)]) = 𝟙 _ :=
  zigzagHom_eq_id a b

/-- The unit relation: a unit put at the second incoming interval of the disc with three marked
points leaves the strip. -/
theorem discHom_unit_right (a b : L) :
    ((betweenHom (.unit b) [(a, b)] [] :
          (openObject [(a, b)] : Open K d L) ⟶ openObject [(a, b), (b, b)]) ≫
        permHom (IntervalPerm.ofEq rfl) ≫ discHom (.mult [a, b, b] (by simp)) [] :
          (openObject [(a, b)] : Open K d L) ⟶ openObject [(a, b)]) = 𝟙 _ :=
  (joinBeside_eq (K := K) (d := d) (Disc.unit b) (.mult [a, b, b] (by simp)) [] [(a, b)] []
    rfl).trans
    (beside_id (K := K) (d := d) [] (γ := [(a, b)]) (joinHom_unit_right a b rfl))

/-- The unit relation on the other side: a unit put at the first incoming interval of the disc
with three marked points leaves the strip. -/
theorem discHom_unit_left (a b : L) :
    ((betweenHom (.unit a) [] [(a, b)] :
          (openObject [(a, b)] : Open K d L) ⟶ openObject [(a, a), (a, b)]) ≫
        permHom (IntervalPerm.ofEq rfl) ≫ discHom (.mult [a, a, b] (by simp)) [] :
          (openObject [(a, b)] : Open K d L) ⟶ openObject [(a, b)]) = 𝟙 _ :=
  (joinBeside_eq (K := K) (d := d) (Disc.unit a) (.mult [a, a, b] (by simp)) [] [] [(a, b)]
    rfl).trans
    (beside_id (K := K) (d := d) [] (γ := [(a, b)]) (joinHom_unit_left a b rfl))

/-- A unit put into a disc with at least four marked points gives zero. -/
theorem discHom_unit_higher (a b c : L) (N : List L) :
    ((betweenHom (.unit a) [] (arcs (a :: b :: c :: N)) :
          (openObject (arcs (a :: b :: c :: N)) : Open K d L) ⟶
            openObject ((a, a) :: arcs (a :: b :: c :: N))) ≫
        permHom (IntervalPerm.ofEq rfl) ≫ discHom (.mult (a :: a :: b :: c :: N) (by simp)) []) =
      0 :=
  (joinBeside_eq (K := K) (d := d) (Disc.unit a) (.mult (a :: a :: b :: c :: N) (by simp)) [] []
    _ rfl).trans
    (beside_zero (K := K) (d := d) [] _ (joinHom_unit_higher a _ (by simp) [] _ rfl))

/-- The morphism of a disc beside intervals is the tensor product of the identity of these
intervals with the disc, in every degree and without a sign. -/
theorem discHom_eq (g : Disc L) (α : List (L × L)) :
    (discHom g α : (openObject (α ++ g.source) : Open K d L) ⟶ _) =
      appendInv α g.source ≫ tensorHom (𝟙 (openObject α : Open K d L)) (discCell g) ≫
        appendHom α g.target := by
  rw [← appendHom_discHom, ← Category.assoc, appendInv_appendHom, Category.id_comp]

/-- The pairing is symmetric: exchanging its intervals exchanges its two branes. -/
theorem discHom_pairing_swap (a b : L) :
    permHom (IntervalPerm.swap [(a, b)] [(b, a)]) ≫ discHom (.pairing b a) [] =
      (discHom (.pairing a b) [] : (openObject [(a, b), (b, a)] : Open K d L) ⟶ openObject []) := by
  refine (congrArg (permHom _ ≫ ·) (discHom_eq (Disc.pairing b a) [])).trans ?_
  refine Eq.trans ?_ (discHom_eq (Disc.pairing a b) []).symm
  rw [← swap_discCell_pairing a b]
  refine Eq.trans ?_ (beside_permHom_comp [] _ _).symm
  exact congrArg (· ≫ _) (congrArg _ (IntervalPerm.ext_pos fun i => by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl))

/-- The disc with four marked points followed by the pairing at its outgoing one. -/
abbrev squarePairing (a b c e : L) : (openObject [(a, b), (b, c), (c, e), (e, a)] : Open K d L) ⟶
    openObject [] :=
  betweenHom (.mult [a, b, c, e] (by simp)) [] [(e, a)] ≫
    permHom (IntervalPerm.ofEq rfl) ≫ discHom (.pairing a e) []

/-- The square followed by the pairing is the closed disc with four incoming intervals. -/
theorem squarePairing_eq (a b c e : L) :
    (squarePairing a b c e : (openObject [(a, b), (b, c), (c, e), (e, a)] : Open K d L) ⟶ _) =
      appendInv [] [(a, b), (b, c), (c, e), (e, a)] ≫
        tensorHom (𝟙 (openObject [] : Open K d L)) (closedJoinHom [a, b, c, e] (by simp)) ≫
          appendHom [] [] := by
  refine (joinBeside_eq (K := K) (d := d) (Disc.mult [a, b, c, e] (by simp)) (.pairing a e) []
    [] [(e, a)] rfl).trans ?_
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  refine Eq.trans (congrArg _ ?_) (permHom_refl _)
  exact IntervalPerm.ext_pos fun _ => rfl

/-- The square followed by the pairing changes sign when its four intervals are turned. -/
theorem discHom_cyclic (a b c e : L) :
    (squarePairing a b c e : (openObject [(a, b), (b, c), (c, e), (e, a)] : Open K d L) ⟶ _) =
      (-1 : K) • (permHom (rotation a b [c, e]) ≫ squarePairing b c e a) := by
  refine (squarePairing_eq a b c e).trans ?_
  refine Eq.trans ?_ (congrArg (fun φ => (-1 : K) • (permHom (rotation a b [c, e]) ≫ φ))
    (squarePairing_eq b c e a)).symm
  refine (congrArg (fun φ => appendInv [] _ ≫ tensorHom (𝟙 (openObject [] : Open K d L)) φ ≫
    appendHom [] []) (closedJoinHom_rotate a b [c, e] (by simp) (by simp))).trans ?_
  have hlin : ∀ {A X Y Y' C : Open K d L} (r : K) (q : A ⟶ tensorObj X Y) (f : Y ⟶ Y')
      (s : tensorObj X Y' ⟶ C), q ≫ tensorHom (𝟙 X) (r • f) ≫ s =
        r • (q ≫ tensorHom (𝟙 X) f ≫ s) := fun r q f s => by
    simp only [map_smul, Linear.smul_comp, Linear.comp_smul]
  refine (hlin _ _ _ _).trans (congrArg₂ (· • ·) ?_ ?_)
  · show (((3 : ℤ).negOnePow : ℤ) : K) = -1
    simp [Int.negOnePow_odd (3 : ℤ) ⟨1, rfl⟩]
  · refine (beside_permHom_comp [] _ _).trans ?_
    exact congrArg (· ≫ _) (congrArg _ (IntervalPerm.ext_pos fun i => by
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl))

/-- A term of the Stasheff relation, beside no intervals. -/
theorem beside_relationHom (M : List L) (hne : M ≠ []) (r s : ℕ) (h : r + s < M.length)
    (hs : 2 ≤ s) (hs' : s + 2 ≤ M.length) :
    (appendInv [] (arcs M) ≫ tensorHom (𝟙 (openObject [] : Open K d L))
        (relationHom M hne r s h hs hs') ≫ appendHom [] [span M hne] :
          (openObject ([] ++ arcs M) : Open K d L) ⟶ openObject ([] ++ [span M hne])) =
      permHom (IntervalPerm.ofEq (arcs_eq_block M r s h)) ≫
        joinBeside (.mult (block M r s) (length_block M r s h hs))
          (.mult (outer M r s) (length_outer M r s h hs')) [] (arcs (M.take (r + 1)))
          (arcs (M.drop (r + s))) (arcs_outer M r s h) ≫
        permHom (IntervalPerm.ofEq (congrArg ([] ++ ·) (span_outer M r s h
          (List.ne_nil_of_length_pos (by have := length_outer M r s h hs'; omega)) hne))) :=
  beside_joinHom (.mult (block M r s) (length_block M r s h hs))
    (.mult (outer M r s) (length_outer M r s h hs')) [] (arcs (M.take (r + 1)))
    (arcs (M.drop (r + s))) (arcs_outer M r s h) _ _ _ _

omit [CharZero K] in
/-- A linear map on a signed double sum over some pairs of indices. -/
theorem map_signedTerms {V W : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (Ψ : V →ₗ[K] W) (S : Finset ℕ) (P : ℕ → ℕ → Prop) [∀ r s, Decidable (P r s)]
    (c : ℕ → ℕ → K) (F : ∀ r s, P r s → V) (G : ∀ r s, P r s → W)
    (hFG : ∀ r s h, Ψ (F r s h) = G r s h) :
    Ψ (∑ r ∈ S, ∑ s ∈ S, if h : P r s then c r s • F r s h else 0) =
      ∑ r ∈ S, ∑ s ∈ S, if h : P r s then c r s • G r s h else 0 := by
  simp only [map_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rw [map_smul, hFG]
  · exact map_zero Ψ

/-- The Stasheff relation in every arity: the differential of the disc of an operation is the
sum, with the sign `(-1)^(r + s(n-1-r-s))`, of the discs that feed the block of the `s` intervals
after the first `r` into the disc on the intervals left. -/
theorem discHom_stasheff (M : List L) (hM : 3 ≤ M.length) :
    ChainDGCategory.d (R := K) _ _
        (discHom (.mult M hM) [] :
          (openObject (arcs M) : Open K d L) ⟶
            openObject [span M (List.ne_nil_of_length_pos (by omega))]) =
      ∑ r ∈ Finset.range M.length, ∑ s ∈ Finset.range M.length,
        if h : r + s < M.length ∧ 2 ≤ s ∧ s + 2 ≤ M.length then
          (((((r : ℤ) + s * ((M.length : ℤ) - 1 - r - s)).negOnePow : ℤ)) : K) •
            (permHom (IntervalPerm.ofEq (arcs_eq_block M r s h.1)) ≫
              joinBeside (.mult (block M r s) (length_block M r s h.1 h.2.1))
                (.mult (outer M r s) (length_outer M r s h.1 h.2.2)) [] (arcs (M.take (r + 1)))
                (arcs (M.drop (r + s))) (arcs_outer M r s h.1) ≫
              permHom (IntervalPerm.ofEq (congrArg ([] ++ ·) (span_outer M r s h.1
                (List.ne_nil_of_length_pos (by
                  have := length_outer M r s h.1 h.2.2; omega))
                (List.ne_nil_of_length_pos (by omega))))))
        else 0 := by
  refine (d_discHom (K := K) (d := d) (Disc.mult M hM) []).trans ?_
  let Ψ : ((openObject (arcs M) : Open K d L) ⟶
      openObject [span M (List.ne_nil_of_length_pos (by omega))]) →ₗ[K]
        ((openObject ([] ++ arcs M) : Open K d L) ⟶
          openObject ([] ++ [span M (List.ne_nil_of_length_pos (by omega))])) :=
    { toFun := fun f => appendInv [] (arcs M) ≫
        tensorHom (𝟙 (openObject [] : Open K d L)) f ≫ appendHom [] _
      map_add' := fun f f' => by simp
      map_smul' := fun c f => by simp }
  show Ψ (ChainDGCategory.d _ _ (discCell (.mult M hM))) = _
  rw [d_discCell_mult]
  exact map_signedTerms Ψ _ _ (relationSign K M.length)
    (fun r s h => relationHom M _ r s h.1 h.2.1 h.2.2) _
    fun r s h => beside_relationHom M _ r s h.1 h.2.1 h.2.2

/-- Four branes have two pairs of indices. -/
theorem sum_pairs_four {W : Type u} [AddCommMonoid W]
    (G : ∀ r s, r + s < 4 ∧ 2 ≤ s ∧ s + 2 ≤ 4 → W) :
    (∑ r ∈ Finset.range 4, ∑ s ∈ Finset.range 4,
      if h : r + s < 4 ∧ 2 ≤ s ∧ s + 2 ≤ 4 then G r s h else 0) =
      G 0 2 (by decide) + G 1 2 (by decide) := by
  simp [Finset.sum_range_succ]

/-- A permutation of a sequence that fixes every position is the identity. -/
theorem permHom_eq_id {α : List (L × L)} {σ : IntervalPerm α α}
    (h : σ = IntervalPerm.refl α) : (permHom σ : (openObject α : Open K d L) ⟶ _) = 𝟙 _ := by
  rw [h, permHom_refl]

/-- The first of the two terms, without its identity permutations. -/
theorem first_term {A B B' C D : List (L × L)} (x : K) (hx : x = 1)
    {σ₀ : IntervalPerm A A} (h₀ : σ₀ = IntervalPerm.refl A) (σ₁ : IntervalPerm A B)
    (f : (openObject B : Open K d L) ⟶ openObject B') (σ₂ : IntervalPerm B' C)
    {σ₃ : IntervalPerm C C} (h₃ : σ₃ = IntervalPerm.refl C)
    (g : (openObject C : Open K d L) ⟶ openObject D)
    {σ₄ : IntervalPerm D D} (h₄ : σ₄ = IntervalPerm.refl D) :
    x • (permHom σ₀ ≫ (permHom σ₁ ≫ f ≫ permHom σ₂ ≫ permHom σ₃ ≫ g) ≫ permHom σ₄) =
      permHom σ₁ ≫ f ≫ permHom σ₂ ≫ g := by
  simp [hx, permHom_eq_id h₀, permHom_eq_id h₃, permHom_eq_id h₄]

/-- The second of the two terms, without permutations. -/
theorem second_term {A B D : List (L × L)} (x : K) (hx : x = -1)
    {σ₀ : IntervalPerm A A} (h₀ : σ₀ = IntervalPerm.refl A) {σ₁ : IntervalPerm A A}
    (h₁ : σ₁ = IntervalPerm.refl A) (f : (openObject A : Open K d L) ⟶ openObject B)
    {σ₂ : IntervalPerm B B} (h₂ : σ₂ = IntervalPerm.refl B)
    {σ₃ : IntervalPerm B B} (h₃ : σ₃ = IntervalPerm.refl B)
    (g : (openObject B : Open K d L) ⟶ openObject D)
    {σ₄ : IntervalPerm D D} (h₄ : σ₄ = IntervalPerm.refl D) :
    x • (permHom σ₀ ≫ (permHom σ₁ ≫ f ≫ permHom σ₂ ≫ permHom σ₃ ≫ g) ≫ permHom σ₄) =
      -(f ≫ g) := by
  simp [hx, permHom_eq_id h₀, permHom_eq_id h₁, permHom_eq_id h₂, permHom_eq_id h₃,
    permHom_eq_id h₄]

/-- The first relation that fixes a sign: the differential of the disc with four marked points is
the product after the product of the first two intervals, less the product after the product of
the last two. -/
theorem discHom_associativity (a b c e : L) :
    ChainDGCategory.d (R := K) _ _
        (discHom (.mult [a, b, c, e] (by simp)) [] :
          (openObject [(a, b), (b, c), (c, e)] : Open K d L) ⟶ openObject [(a, e)]) =
      HSub.hSub (α := (openObject [(a, b), (b, c), (c, e)] : Open K d L) ⟶ openObject [(a, e)])
        (β := (openObject [(a, b), (b, c), (c, e)] : Open K d L) ⟶ openObject [(a, e)])
        ((ObjectProperty.homMk (surfaceRelabel K d
            (IntervalPerm.swapLast [] [(a, b), (b, c)] [(c, e)]).boundaryIso) :
            (openObject [(a, b), (b, c), (c, e)] : Open K d L) ⟶
              openObject [(c, e), (a, b), (b, c)]) ≫
          discHom (.mult [a, b, c] (by simp)) [(c, e)] ≫
          (ObjectProperty.homMk (surfaceRelabel K d
            (IntervalPerm.swapLast [] [(c, e)] [(a, c)]).boundaryIso) :
            (openObject [(c, e), (a, c)] : Open K d L) ⟶ openObject [(a, c), (c, e)]) ≫
          discHom (.mult [a, c, e] (by simp)) [])
        (discHom (.mult [b, c, e] (by simp)) [(a, b)] ≫
          discHom (.mult [a, b, e] (by simp)) []) := by
  refine (discHom_stasheff [a, b, c, e] (by simp)).trans ((sum_pairs_four _).trans ?_)
  simp only [List.length_cons, List.length_nil, joinBeside, betweenHom, Category.assoc]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (sub_eq_add_neg _ _).symm
  · exact first_term _ (by simp [Int.negOnePow_def]) (IntervalPerm.ext_pos fun _ => rfl) _ _ _
      (IntervalPerm.ext_pos fun _ => rfl) _ (IntervalPerm.ext_pos fun _ => rfl)
  · exact second_term _ (by simp [Int.negOnePow_def]) (IntervalPerm.ext_pos fun _ => rfl)
      (IntervalPerm.ext_pos fun i => by
        match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
      _ (IntervalPerm.ext_pos fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      (IntervalPerm.ext_pos fun _ => rfl) _ (IntervalPerm.ext_pos fun _ => rfl)

/-- The unit relation without permutations: a unit beside an interval and then the product of the
two is the strip. -/
theorem discHom_unit (a b : L) :
    (discHom (.unit b) [(a, b)] ≫ discHom (.mult [a, b, b] (by simp)) [] :
      (openObject [(a, b)] : Open K d L) ⟶ openObject [(a, b)]) = 𝟙 _ := by
  refine Eq.trans (Eq.symm ?_) (discHom_unit_right a b)
  have h : (betweenHom (.unit b) [(a, b)] [] :
      (openObject [(a, b)] : Open K d L) ⟶ openObject [(a, b), (b, b)]) =
        discHom (.unit b) [(a, b)] := by
    have h₁ : IntervalPerm.swapLast [(a, b)] (Disc.unit b).source [] = IntervalPerm.refl _ :=
      IntervalPerm.ext_pos fun i => by match i with | ⟨0, _⟩ => rfl
    have h₂ : IntervalPerm.swapLast [(a, b)] [] (Disc.unit b).target = IntervalPerm.refl _ :=
      IntervalPerm.ext_pos fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    refine (congrArg₂ (fun f g => f ≫ discHom (.unit b) [(a, b)] ≫ g) (permHom_eq_id h₁)
      (permHom_eq_id h₂)).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  have h' : (permHom (IntervalPerm.ofEq rfl) :
      (openObject [(a, b), (b, b)] : Open K d L) ⟶ openObject [(a, b), (b, b)]) = 𝟙 _ :=
    permHom_eq_id (IntervalPerm.ext_pos fun _ => rfl)
  exact (congrArg₂ (fun f g => f ≫ g ≫ discHom (.mult [a, b, b] (by simp)) []) h h').trans
    (congrArg (discHom (.unit b) [(a, b)] ≫ ·) (Category.id_comp _))

/-- The annulus without marked points, with one boundary circle on each of two branes: a disc whose
two marked points are joined at a node. -/
def annulus (a b : L) : CellList (openBoundary ([] : List (L × L))) (openBoundary []) :=
  [.disc [(0, some a), (1, some b)], .edge 0 1]

/-- The annulus without marked points is a surface. -/
theorem isNodal_annulus (a b : L) : (annulus a b).IsNodal := by
  refine ⟨by simp [annulus, slots, CellItem.word],
    by simp [annulus, slots, CellItem.word, CellItem.ends], .refl _, .refl _, .refl _, .refl _,
    by simp [annulus], by simp [annulus], fun x y h => ?_, fun o => o.elim0, fun o => o.elim0,
    fun c => c.elim0, fun x hx => ?_, by simp [annulus, closedInSlots, CellItem.closedInIndex]⟩
  · simp [annulus] at h
    obtain ⟨rfl, rfl⟩ := h
    have h : (annulus a b).next = Equiv.swap 0 1 := by
      simp [annulus, next, CellItem.nextSlot, CellItem.word]
    rw [labelBefore, labelBefore, h, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    exact ⟨rfl, rfl⟩
  · simp [annulus, slots, CellItem.word] at hx
    obtain rfl | rfl := hx <;> simp [annulus, CellItem.word, labelAfter, List.lookup]

/-- The disc with two outgoing intervals glued to the disc with two incoming ones is the annulus
without marked points. -/
theorem discHom_annulus (a b : L) :
    (discHom (.copairing a b) [] ≫ discHom (.pairing a b) [] :
      (openObject [] : Open K d L) ⟶ openObject []) =
        ObjectProperty.homMk (chainClass K d (annulus a b)) := by
  have hl := Disc.isNodal_cellBeside [] (Disc.copairing a b)
  have hr := Disc.isNodal_cellBeside [] (Disc.pairing a b)
  have hs := IsNodal.openGlue (β := openBoundary [(a, b), (b, a)]) rfl hl hr
  refine InducedCategory.hom_ext ((glueChain_chainClass (K := K) (d := d) hl hr).trans
    ((glueSum_eq_chainClass K d (β := openBoundary [(a, b), (b, a)]) rfl _ _).trans ?_))
  let X : CellList (openBoundary ([] : List (L × L))) (openBoundary []) :=
    [.disc [(3, some b), (7, some a)]]
  have rel := CellRelation.absorbBivalent (d := d) X [.edge 7 6] 2 6 3 (some a) (some b)
    (by decide)
  refine (chainClass_eq_of_relation K d hs rel).trans ?_
  rw [Int.cast_one, chains_one_smul]
  refine (chainClass_rotate_small (K := K) (d := d) [] [.edge 7 3] (u := [(3, some b)])
    (v := [(7, some a)]) (by simp)).trans ?_
  refine (chainClass_map_mapSlots (Equiv.swap 0 7 * Equiv.swap 1 3) _).symm.trans ?_
  exact congrArg (chainClass K d) rfl

omit [CharZero K] in
/-- Exchanging the two circles of the annulus changes it by `(-1)^d`. -/
theorem annulus_swap (a b : L) :
    chainClass K d (annulus b a) = ((d.negOnePow : ℤ) : K) • chainClass K d (annulus a b) := by
  refine (chainClass_rotate_small (K := K) (d := d) [] [.edge 0 1] (u := [(0, some b)])
    (v := [(1, some a)]) (by simp)).trans ?_
  refine (chainClass_map_mapSlots (Equiv.swap 0 1) _).symm.trans ?_
  exact chainClass_reverse [.disc [(0, some a), (1, some b)]] [] 1 0

/-- For `d = 0` the annulus without marked points counts one point, so it is not zero. -/
theorem discHom_annulus_count (a b : L) :
    pointChainCount K _ _ (discHom (.copairing a b) [] ≫ discHom (.pairing a b) [] :
      (openObject [] : Open K 0 L) ⟶ openObject []).hom = 1 := by
  rw [discHom_annulus]
  refine (pointChainCount_chainClass (isNodal_annulus a b)).trans (if_pos ?_)
  simp [annulus, CellList.degree, CellItem.degree, CellItem.cellDim]

/-- For odd `d` the annulus with both circles on the same brane is zero. -/
theorem discHom_annulus_odd (hd : Odd d) (a : L) :
    (discHom (.copairing a a) [] ≫ discHom (.pairing a a) [] :
      (openObject [] : Open K d L) ⟶ openObject []) = 0 := by
  have h := annulus_swap (K := K) (d := d) a a
  rw [Int.negOnePow_odd d hd, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
  have h2 : (2 : K) • chainClass K d (annulus a a) = 0 := by
    refine (two_smul K (M := SurfaceChains K d _ _) _).trans ?_
    exact (congrArg (_ + ·) (h.trans (neg_one_smul K (M := SurfaceChains K d _ _) _))).trans
      (add_neg_cancel _)
  have h0 : chainClass K d (annulus a a) = 0 :=
    (smul_eq_zero_iff_right (M := SurfaceChains K d _ _) (two_ne_zero (α := K))).1 h2
  exact (discHom_annulus a a).trans (InducedCategory.hom_ext h0)

/-- The disc with one incoming interval. -/
def cap (a : L) : CellList (openBoundary [(a, a)]) (openBoundary []) :=
  [.disc [(0, some a)], .openIn ⟨0, Nat.one_pos⟩ 0]

/-- The disc with one incoming interval is a surface. -/
theorem isNodal_cap (a : L) : (cap a).IsNodal :=
  ⟨by simp [cap, slots, CellItem.word],
  by simp [cap, slots, CellItem.word, CellItem.ends],
  .refl _,
  .refl _,
  .refl _,
  .refl _,
  by simp [cap],
  by simp [cap],
  by simp [cap],
  fun o x h => by
    simp [cap] at h
    obtain ⟨rfl, rfl⟩ := h
    have h : (cap a).next = 1 := by simp [cap, next, CellItem.nextSlot, CellItem.word]
    rw [labelBefore, h]
    exact ⟨rfl, rfl⟩,
  fun o => o.elim0,
  fun c => c.elim0,
  by simp [cap, slots, CellItem.word, labelAfter],
  by simp [cap, closedInSlots, CellItem.closedInIndex]⟩

/-- A unit at one of the intervals of the pairing leaves the disc with one incoming interval. -/
theorem discHom_cap (a : L) :
    (discHom (.unit a) [(a, a)] ≫ discHom (.pairing a a) [] :
      (openObject [(a, a)] : Open K d L) ⟶ openObject []) =
        ObjectProperty.homMk (chainClass K d (cap a)) := by
  have hl := Disc.isNodal_cellBeside [(a, a)] (Disc.unit a)
  have hr := Disc.isNodal_cellBeside [] (Disc.pairing a a)
  have hs := IsNodal.openGlue (β := openBoundary [(a, a), (a, a)]) rfl hl hr
  refine InducedCategory.hom_ext ((glueChain_chainClass (K := K) (d := d) hl hr).trans
    ((glueSum_eq_chainClass K d (β := openBoundary [(a, a), (a, a)]) rfl _ _).trans ?_))
  let i : Fin (openBoundary [(a, a)]).numOpen := ⟨0, Nat.one_pos⟩
  let pre : CellList (openBoundary [(a, a)]) (openBoundary ([] : List (L × L))) :=
    [.disc [(3, some a), (7, some a)]]
  let post : CellList (openBoundary [(a, a)]) (openBoundary ([] : List (L × L))) :=
    [.openIn i 0, .disc [(2, some a)], .edge 7 2]
  let mid : CellList (openBoundary [(a, a)]) (openBoundary ([] : List (L × L))) :=
    [.openIn i 3, .disc [(2, some a)]]
  -- the strip is absorbed
  have h₁ := IsNodal.rotate_append (u := [(0, some a)]) (v := [(8, some a)])
    (show IsNodal (pre ++ .disc ([(0, some a)] ++ [(8, some a)]) :: .edge 3 8 :: post) from hs)
  have rel₁ := CellRelation.absorbBivalent (d := d) pre post 8 0 3 (some a) (some a) (by decide)
  refine ((chainClass_rotate_small (K := K) (d := d) pre (.edge 3 8 :: post) (u := [(0, some a)])
    (v := [(8, some a)]) (by simp)).trans (chainClass_eq_of_relation K d h₁ rel₁)).trans ?_
  rw [Int.cast_one, chains_one_smul]
  have h₂ : IsNodal (pre ++ mid ++ [.edge 7 2]) := rel₁.isNodal h₁ one_ne_zero
  -- the disc of the pairing is absorbed
  have h₃ : IsNodal (mid ++ .disc ([(7, some a)] ++ [(3, some a)]) :: [.edge 2 7]) :=
    IsNodal.rotate_append (u := [(3, some a)]) (v := [(7, some a)])
      (h₂.reverse.of_perm ((List.perm_append_comm (l₁ := pre) (l₂ := mid)).append_right _ |>.trans
        (List.Perm.of_eq (List.append_assoc mid pre _))))
  have rel₂ := CellRelation.absorbBivalent (d := d) mid [] 7 3 2 (some a) (some a) (by decide)
  refine (chainClass_reverse (K := K) (d := d) (pre ++ mid) [] 7 2).trans ?_
  refine (congrArg _ ((chainClass_move_item (K := K) (d := d) _ [] mid [.edge 2 7]).trans
    (congrArg _ ((chainClass_rotate_small (K := K) (d := d) mid [.edge 2 7] (u := [(3, some a)])
      (v := [(7, some a)]) (by simp)).trans (chainClass_eq_of_relation K d h₃ rel₂))))).trans ?_
  rw [Int.cast_one, chains_one_smul, chains_smul_smul, ← Int.cast_mul, ← Units.val_mul,
    ← Int.negOnePow_add, Int.negOnePow_even, Units.val_one, Int.cast_one, chains_one_smul]
  · refine (chainClass_move_block (K := K) (d := d) [] [.openIn i 2] [.disc [(2, some a)]] []
      (by simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount])).trans ?_
    refine (chainClass_map_mapSlots (Equiv.swap 0 2) _).symm.trans ?_
    exact congrArg (chainClass K d) rfl
  · simpa [mid, CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount, mul_add_one,
      add_comm] using Int.even_mul_succ_self d

/-- The disc without marked points: the units glued to both intervals of the pairing. -/
theorem discHom_freeDisc (a : L) :
    (discHom (.unit a) [] ≫ discHom (.unit a) [(a, a)] ≫ discHom (.pairing a a) [] :
      (openObject [] : Open K d L) ⟶ openObject []) =
        ObjectProperty.homMk (chainClass K d [.freeDisc a]) := by
  have hl := Disc.isNodal_cellBeside [] (Disc.unit a)
  have hs := IsNodal.openGlue (β := openBoundary [(a, a)]) rfl hl (isNodal_cap a)
  refine (congrArg (discHom (.unit a) [] ≫ ·) (discHom_cap a)).trans (InducedCategory.hom_ext
    ((glueChain_chainClass (K := K) (d := d) hl (isNodal_cap a)).trans
    ((glueSum_eq_chainClass K d (β := openBoundary [(a, a)]) rfl _ _).trans ?_)))
  let B : CellList (openBoundary ([] : List (L × L))) (openBoundary []) :=
    [.disc [(2, some a)], .edge 1 2]
  have hB : B.degree d = 0 := by
    simp [B, CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  refine (chainClass_move_block (K := K) (d := d) [] B [.disc [(1, some a)]] [] hB).symm.trans ?_
  have rel := CellRelation.absorbUnitPair (d := d) (α := openBoundary ([] : List (L × L)))
    (β := openBoundary []) [] [] 1 2 a (some a) rfl
  have hs' : IsNodal ([.disc [(1, some a)]] ++ B) := hs
  refine (chainClass_eq_of_relation K d (hs'.of_perm List.perm_append_comm) rel).trans ?_
  rw [Int.cast_one, chains_one_smul]
  rfl

end ChainFactorization.DiscMorphismSanity

end
