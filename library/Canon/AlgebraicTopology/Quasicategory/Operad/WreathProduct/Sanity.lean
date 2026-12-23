import Canon.AlgebraicTopology.Quasicategory.Operad.WreathProduct
import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra.Sanity
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  ApproximationSanity

noncomputable section

namespace WreathProductSanity

instance (m : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{u}).obj m) :=
  stdSimplex.objEquiv.subsingleton

/-- The unique `n`-simplex of `Δ[0]`. -/
def pt (n : ℕ) : (Δ[0] : SSet.{u}) _⦋n⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)

/-- The flat simplex of `Δ[0]^⊔` over `τ`. -/
abbrev ptSimplex {n : ℕ} (τ : finPointedNerve.{u} _⦋n⦌) :
    (coproductOperad (Δ[0] : SSet.{u})) _⦋n⦌ :=
  coproductOperad.constSimplex (pt n) τ

/-- `Δ[0]^⊔` over `ρ¹ : ⟨2⟩ → ⟨1⟩` (inert, not active). -/
abbrev projEdge : (coproductOperad (Δ[0] : SSet.{u})) _⦋1⦌ :=
  ptSimplex (finStarEdge (FinPointed.proj 2 0))

/-- `Δ[0]^⊔` over the fold `⟨2⟩ → ⟨1⟩` (active, not inert). -/
abbrev foldEdge' : (coproductOperad (Δ[0] : SSet.{u})) _⦋1⦌ :=
  ptSimplex (finStarEdge (FinPointed.fold 2))

/-- Every edge is `𝟙`-coCartesian. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq => ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- Every simplex of `Δ[0]^⊔` is quasidegenerate everywhere. -/
theorem isQuasidegenerateAt_pt {n : ℕ} (σ : (coproductOperad (Δ[0] : SSet.{u})) _⦋n⦌) (k : Fin n) :
    IsQuasidegenerateAt σ k := fun _ _ _ _ _ _ _ _ => ⟨pt _, Subsingleton.elim _ _⟩

/-- The fold `⟨2⟩ → ⟨1⟩` is not an isomorphism. -/
theorem not_isIso_fold : ¬ IsIso (FinPointed.fold 2) := by
  intro _
  have e := IsIso.hom_inv_id (FinPointed.fold 2)
  have h0 := congrArg
    (fun g : FinPointed.of 2 ⟶ FinPointed.of 2 => g.hom.toFun (some (0 : Fin 2))) e
  have h1 := congrArg
    (fun g : FinPointed.of 2 ⟶ FinPointed.of 2 => g.hom.toFun (some (1 : Fin 2))) e
  change (inv (FinPointed.fold 2)).hom.toFun (some 0) = some 0 at h0
  change (inv (FinPointed.fold 2)).hom.toFun (some 0) = some 1 at h1
  exact absurd (Option.some_injective _ (h0.symm.trans h1)) (by decide)

/-- `ρ¹ : ⟨2⟩ → ⟨1⟩` is not an isomorphism. -/
theorem not_isIso_proj : ¬ IsIso (FinPointed.proj 2 0) := by
  intro _
  have e := IsIso.hom_inv_id (FinPointed.proj 2 0)
  have h1 := congrArg
    (fun g : FinPointed.of 2 ⟶ FinPointed.of 2 => g.hom.toFun (some (1 : Fin 2))) e
  change (inv (FinPointed.proj 2 0)).hom.toFun none = some 1 at h1
  exact Option.some_ne_none _ (h1.symm.trans (inv (FinPointed.proj 2 0)).hom.map_point)

/-- The edge `(τ, g)` of `Comm^⊗ ≀ D^⊗ = N(Fin∗) ×_{N(Fin∗)} (D^⊗)^⊔` given by an edge `g`. -/
def commEdge {D : SSet.{u}} (g : (coproductOperad D) _⦋1⦌) :
    (wreathProduct (𝟙 finPointedNerve.{u}) D) _⦋1⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm ((coproductOperad.proj D).app _ g))
    (SSet.yonedaEquiv.symm g) (by
      rw [Category.comp_id]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]))

/-- The `Comm^⊗`-part of `commEdge g` is the image of `g` in `N(Fin∗)`. -/
theorem commEdge_fst {D : SSet.{u}} (g : (coproductOperad D) _⦋1⦌) :
    (pullback.fst (𝟙 finPointedNerve.{u}) (coproductOperad.proj D)).app _ (commEdge g) =
      (coproductOperad.proj D).app _ g := by
  rw [commEdge, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- The `(D^⊗)^⊔`-part of `commEdge g` is `g`. -/
theorem commEdge_snd {D : SSet.{u}} (g : (coproductOperad D) _⦋1⦌) :
    (pullback.snd (𝟙 finPointedNerve.{u}) (coproductOperad.proj D)).app _ (commEdge g) = g := by
  rw [commEdge, ← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- The nerve of the codiscrete category on `Fin 2`: an `n`-simplex is any `n + 1` colours. -/
def twoColours : SSet.{u} where
  obj n := ULift.{u} (Fin (n.unop.len + 1) → Fin 2)
  map f := ↾fun c => ⟨c.down ∘ f.unop.toOrderHom⟩

/-- The colour of a marked element: `0` for the first element of its `⟨k⟩°`, `1` otherwise. -/
def colourOf (p : ℕ) : Fin 2 := if p = 0 then 0 else 1

open Classical in
/-- The simplex of `twoColours^⊔` over `τ` colouring each thread by its marked elements. -/
def colourSimplex {n : ℕ} (τ : finPointedNerve.{u} _⦋n⦌) :
    (coproductOperad twoColours.{u}) _⦋n⦌ :=
  ({ base := τ
     sec := fun m a x => if markedNerveProj.app (op m) x = finPointedNerve.map a.op τ
       then some ⟨fun i => colourOf ((x.down.obj i).pt : ℕ)⟩ else none
     isSome_sec_iff := fun m a x => by
       split_ifs with h
       · exact iff_of_true rfl h
       · exact iff_of_false Bool.false_ne_true h
     p_sec := fun _ _ _ _ _ => rfl
     sec_map := fun m m' b a x c' h => by
       split_ifs at h with hc; cases h
       rw [if_pos (by rw [NatTrans.naturality_apply, hc, op_comp, Functor.map_comp_apply])]
       rfl } :
    RelativeSections.Simplex markedNerveProj (toUnit _) (toUnit twoColours) ⦋n⦌)

/-- The section of a flat simplex `(c, τ)` at a thread `x` over `a^*τ` is `a^*c`. -/
theorem constSimplex_sec {D : SSet.{u}} {n : ℕ} (c : D _⦋n⦌) (τ : finPointedNerve.{u} _⦋n⦌)
    {m : SimplexCategory} (a : m ⟶ ⦋n⦌)
    (x : (uliftFunctor.{u, 0}.obj (nerve FinPointed.Marked)).obj (op m))
    (hx : markedNerveProj.app _ x = finPointedNerve.map a.op τ) :
    RelativeSections.Simplex.sec (coproductOperad.constSimplex c τ) m a x = some (D.map a.op c) :=
  if_pos hx

open Classical in
/-- A face or degeneracy of a flat simplex is flat: `(c, τ) ↦ (g^*c, g^*τ)`. -/
theorem map_constSimplex {D : SSet.{u}} {n d : ℕ} (c : D _⦋n⦌) (τ : finPointedNerve.{u} _⦋n⦌)
    (g : ⦋d⦌ ⟶ ⦋n⦌) :
    (coproductOperad D).map g.op (coproductOperad.constSimplex c τ) =
      coproductOperad.constSimplex (D.map g.op c) (finPointedNerve.map g.op τ) := by
  refine RelativeSections.ext rfl (funext fun m => funext fun a => funext fun x => ?_)
  change (if _ then _ else _) = (if _ then _ else _)
  rw [Quiver.Hom.unop_op, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]

/-- The section of `colourSimplex τ` at a thread `x` over `a^*τ` colours `x`'s elements. -/
theorem colourSimplex_sec {n : ℕ} (τ : finPointedNerve.{u} _⦋n⦌) {m : SimplexCategory}
    (a : m ⟶ ⦋n⦌) (x : (uliftFunctor.{u, 0}.obj (nerve FinPointed.Marked)).obj (op m))
    (hx : markedNerveProj.app _ x = finPointedNerve.map a.op τ) :
    RelativeSections.Simplex.sec (colourSimplex τ) m a x =
      some ⟨fun i => colourOf ((x.down.obj i).pt : ℕ)⟩ :=
  if_pos hx

/-- A face or degeneracy `f : [1] → [d]` with `f(0) = f(1)` has the same object at both ends. -/
theorem base_obj_eq_of_map {D : SSet.{u}} {d : ℕ} (σ : (coproductOperad D) _⦋d⦌)
    (f : ⦋1⦌ ⟶ ⦋d⦌) (hf : f.toOrderHom 0 = f.toOrderHom 1) :
    ((RelativeSections.Simplex.base ((coproductOperad D).map f.op σ)).down.obj 0 : ℕ) =
      (RelativeSections.Simplex.base ((coproductOperad D).map f.op σ)).down.obj 1 := by
  change ((RelativeSections.Simplex.base σ).down.obj (f.toOrderHom 0) : ℕ) =
    (RelativeSections.Simplex.base σ).down.obj (f.toOrderHom 1)
  rw [hf]

/-- An edge of `D^⊔` whose ends lie over different objects of `Fin∗` is nondegenerate. -/
theorem mem_nonDegenerate_of_base {D : SSet.{u}} (σ : (coproductOperad D) _⦋1⦌)
    (h : ((RelativeSections.Simplex.base σ).down.obj 0 : ℕ) ≠
      (RelativeSections.Simplex.base σ).down.obj 1) :
    σ ∈ (coproductOperad D).nonDegenerate 1 := by
  rw [mem_nonDegenerate_iff_notMem_degenerate, degenerate_eq_iUnion_range_σ]
  simp only [Set.mem_iUnion, Set.mem_range, not_exists]
  intro i y hy
  subst hy
  exact h (base_obj_eq_of_map y (SimplexCategory.σ i) (Subsingleton.elim (α := Fin 1) _ _))

/-- `ρ¹ : ⟨2⟩ → ⟨1⟩` is inert. -/
theorem proj_inert : FinPointed.inert (FinPointed.proj 2 0) := by
  intro j
  obtain rfl := Fin.fin_one_eq_zero j
  refine ⟨some 0, rfl, ?_⟩
  rintro (_ | i) h
  · exact absurd h (by decide)
  · fin_cases i
    · rfl
    · exact absurd h (by decide)

/-- `Comm^⊗ ≀ D^⊗ ≅ (D^⊗)^⊔`: over `𝟙 : N(Fin∗) → N(Fin∗)` the projection to `(D^⊗)^⊔` is an
isomorphism. -/
theorem isIso_wreathProduct_comm_snd (D : SSet.{u}) :
    IsIso (show wreathProduct (𝟙 finPointedNerve.{u}) D ⟶ coproductOperad D from
      pullback.snd _ _) :=
  inferInstance

/-- The law of `WreathProjection` pins `π` on vertices: two carriers agree on every vertex. -/
theorem wreathProjection_app_zero {C D : SSet.{u}} {pC : C ⟶ finPointedNerve.{u}}
    {pD : D ⟶ finPointedNerve.{u}} (P Q : WreathProjection pC pD)
    (v : (wreathProduct pC D) _⦋0⦌) : P.toHom.app _ v = Q.toHom.app _ v := by
  have h := (P.app_one ((wreathProduct pC D).σ 0 v)).trans (Q.app_one _).symm
  rw [← δ_comp_σ_self_apply (0 : Fin 1) v, δ_naturality_apply, δ_naturality_apply]
  exact congrArg _ h

/-- Colours of `Δ[0]^⊔ → N(Fin∗)` at `⟨2⟩`: over `id : ⟨1⟩ → ⟨1⟩` the colour at the source has
`p_D`-image `⟨2⟩`, not the arity `⟨1⟩` of the tuple. -/
theorem colourCard_id_const :
    coproductOperad.colourCard (SSet.const (finStarVertex.{u} 2))
      (ptSimplex (finStarEdge (𝟙 (FinPointed.of 1)))) 0 ⟨0, Nat.one_pos⟩ = 2 := by
  unfold coproductOperad.colourCard
  dsimp only [ptSimplex, coproductOperad.constSimplex]
  split_ifs with h
  · rfl
  · exact (h (congrArg ULift.up (ComposableArrows.ext₀ rfl))).elim

/-- Over `id_⟨1⟩` in `Δ[0]^⊔` with `p_D = const ⟨2⟩`, both ends carry one colour of image `⟨2⟩`. -/
theorem colourCard_id_const_eq_two (k : Fin 2) (i) :
    coproductOperad.colourCard (SSet.const (finStarVertex.{u} 2))
      (ptSimplex (finStarEdge (𝟙 (FinPointed.of 1)))) k i = 2 := by
  unfold coproductOperad.colourCard
  dsimp only [ptSimplex, coproductOperad.constSimplex]
  split_ifs with h
  · rfl
  · exact (h (congrArg ULift.up (ComposableArrows.ext₀ (by fin_cases k <;> rfl)))).elim

/-- Over `id_⟨1⟩` in `Δ[0]^⊔` with `p_D = const ⟨2⟩`, `Σ lᵢ = 2` at both ends. -/
theorem sum_colourCard_id_const (k : Fin 2) :
    ∑ i, coproductOperad.colourCard (SSet.const (finStarVertex.{u} 2))
      (ptSimplex (finStarEdge (𝟙 (FinPointed.of 1)))) k i = 2 := by
  simp only [colourCard_id_const_eq_two]
  fin_cases k <;> rfl

/-- `Φ` over `id_⟨1⟩` in `Δ[0]^⊔` with `p_D = const ⟨2⟩` is the identity of `⟨2⟩`: it sends the
first element to the first element, not to the base point. -/
theorem edgeSumMap_id_const :
    (coproductOperad.edgeSumMap (SSet.const (finStarVertex.{u} 2))
      (ptSimplex (finStarEdge (𝟙 (FinPointed.of 1))))
        ⟨0, by rw [sum_colourCard_id_const]; exact Nat.two_pos⟩).map Fin.val = some 0 := by
  unfold coproductOperad.edgeSumMap
  dsimp only
  split
  next h => exact absurd h (Option.some_ne_none _)
  next j h =>
    have hsec : ∀ x, markedNerveProj.app _ x = finPointedNerve.map (𝟙 ⦋1⦌).op
        (finStarEdge.{u} (𝟙 (FinPointed.of 1))) →
        (ptSimplex (finStarEdge.{u} (𝟙 (FinPointed.of 1)))).sec ⦋1⦌ (𝟙 ⦋1⦌) x =
          some ((Δ[0] : SSet.{u}).map (𝟙 ⦋1⦌).op (pt 1)) :=
      fun x hx => if_pos hx
    erw [hsec _ (ULift.ext _ _ (by
      change (nerveMap FinPointed.markedProj).app (op ⦋1⦌) (ComposableArrows.mk₁ _) = _
      rw [nerveMap_app_mk₁, op_id, Functor.map_id_apply]
      rfl))]
    simp only [Option.bind_some, colourCard_id_const_eq_two]
    obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    rfl

/-- In `Comm^⊗ ≀ Δ[0]`, the edge over `⟨0⟩ → ⟨1⟩` is not inert: its `Comm^⊗` component is not. -/
theorem not_isWreathInert_zero_one (pD : (Δ[0] : SSet.{u}) ⟶ finPointedNerve.{u}) :
    ¬ IsWreathInert (𝟙 _) pD (commEdge (ptSimplex (finStarEdge
      (FinPointed.ofPartial (fun x : Fin 0 => x.elim0) : FinPointed.of 0 ⟶ FinPointed.of 1)))) := by
  intro h
  have h1 := h.1.1
  rw [commEdge_fst] at h1
  obtain ⟨i, hi, -⟩ := h1 ⟨0, Nat.one_pos⟩
  rcases i with _ | x
  · exact absurd hi (by decide)
  · exact x.elim0

/-- In `Comm^⊗ ≀ Δ[0]`, the identity edge over `⟨0⟩` is inert (no threads to check). -/
theorem isWreathInert_id_zero (pD : (Δ[0] : SSet.{u}) ⟶ finPointedNerve.{u}) :
    IsWreathInert (𝟙 _) pD (commEdge (ptSimplex (finStarEdge (𝟙 (FinPointed.of 0))))) := by
  simp only [IsWreathInert, commEdge_fst, commEdge_snd]
  refine ⟨⟨fun j => j.elim0, isCocartesianEdge_id _⟩, fun i => ?_⟩
  have h0 : (show ℕ from (RelativeSections.Simplex.base
      ((pullback.snd (𝟙 finPointedNerve.{u}) (coproductOperad.proj (Δ[0] : SSet.{u}))).app _
        (commEdge (ptSimplex (finStarEdge (𝟙 (FinPointed.of 0))))))).down.left) = 0 := by
    rw [commEdge_snd]
    try rfl
  exact (Fin.cast h0 i).elim0

/-- In `Comm^⊗ ≀ Comm^⊗`, the edge over `id_⟨1⟩` whose one `D`-component is the fold
`⟨2⟩ → ⟨1⟩` is not inert, although its `C`-part `id_⟨1⟩` is: the fold is not inert. -/
theorem not_isWreathInert_fold_component :
    ¬ IsWreathInert (𝟙 finPointedNerve.{u}) (𝟙 finPointedNerve.{u})
      (commEdge (coproductOperad.constSimplex (finStarEdge (FinPointed.fold 2))
        (finStarEdge (𝟙 (FinPointed.of 1))))) := by
  intro h
  have h2 := h.2
  generalize hg : (pullback.snd (𝟙 finPointedNerve.{u})
    (coproductOperad.proj finPointedNerve.{u})).app _ (commEdge _) = g at h2
  rw [commEdge_snd] at hg
  subst hg
  have hs := h2 ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ rfl (finStarEdge (FinPointed.fold 2))
    (by
      refine (constSimplex_sec _ _ (𝟙 _) _ (ULift.ext _ _ ?_)).trans ?_
      · change (nerveMap FinPointed.markedProj).app (op ⦋1⦌) (ComposableArrows.mk₁ _) = _
        rw [nerveMap_app_mk₁, op_id, Functor.map_id_apply]
        rfl
      · rw [op_id, Functor.map_id_apply])
  obtain ⟨i, -, hu⟩ := hs.1 ⟨0, Nat.one_pos⟩
  have h0 := hu (some ⟨0, Nat.two_pos⟩) rfl
  have h1 := hu (some ⟨1, Nat.one_lt_two⟩) rfl
  exact absurd (h0.trans h1.symm) (by decide)

/-- The fold `⟨2⟩ → ⟨1⟩` ends at `⟨1⟩`: closed. -/
theorem isClosedSimplex_fold : coproductOperad.IsClosedSimplex foldEdge'.{u} := rfl

/-- A vertex over `⟨0⟩` is open. -/
theorem not_isClosedSimplex_zero :
    ¬ coproductOperad.IsClosedSimplex (ptSimplex.{u} (finStarVertex 0)) :=
  fun h => Nat.zero_ne_one h

open Classical in
/-- `t(⟨2⟩ →fold ⟨1⟩) = 0`: the fold is active but not an isomorphism. -/
theorem tailLength_fold : coproductOperad.tailLength foldEdge'.{u} = 0 :=
  Nat.findGreatest_eq_zero_iff.2 fun m hm hm1 hP => not_isIso_fold (hP 0 (by omega))

open Classical in
/-- `t(id_⟨1⟩) = 1`. -/
theorem tailLength_id :
    coproductOperad.tailLength (ptSimplex.{u} (finStarEdge (𝟙 (FinPointed.of 1)))) = 1 :=
  Nat.findGreatest_eq_iff.2 ⟨le_rfl, fun _ k _ => by
    obtain rfl := Subsingleton.elim k 0
    exact (inferInstance : IsIso (𝟙 (FinPointed.of 1))), fun _ h₁ h₂ => absurd h₂ (by omega)⟩

open Classical in
/-- `t(⟨2⟩ →ρ¹ ⟨1⟩) = 0`: `ρ¹` is not an isomorphism. -/
theorem tailLength_proj : coproductOperad.tailLength projEdge.{u} = 0 :=
  Nat.findGreatest_eq_zero_iff.2 fun m hm hm1 hP => not_isIso_proj (hP 0 (by omega))

/-- `b(⟨2⟩ →ρ¹ ⟨1⟩) = 1`: `ρ¹` is not active. -/
theorem breakPoint_proj : coproductOperad.breakPoint projEdge.{u} = 1 := by
  have mem1 : 1 ∈ {m | ∀ k : Fin 1, m ≤ (k : ℕ) →
      (k : ℕ) + 1 + coproductOperad.tailLength projEdge.{u} ≤ 1 →
      IsQuasidegenerateAt projEdge.{u} k ∧ FinPointed.IsActive
        ((RelativeSections.Simplex.base projEdge.{u}).down.map' (k : ℕ) ((k : ℕ) + 1)
          (Nat.le_succ _) (Fin.isLt k))} := fun k hk _ => absurd hk (by have := k.isLt; omega)
  refine le_antisymm (Nat.sInf_le mem1) (Nat.one_le_iff_ne_zero.2 fun h => ?_)
  rcases Nat.sInf_eq_zero.1 h with h0 | h0
  · have := (h0 0 le_rfl (by simp [tailLength_proj])).2 (some (1 : Fin 2)) (by decide)
    exact Option.some_ne_none _ this
  · rw [h0] at mem1
    exact mem1

/-- `b(⟨2⟩ →fold ⟨1⟩) = 0`: the fold is active and `Δ[0]^⊔` is quasidegenerate everywhere. -/
theorem breakPoint_fold : coproductOperad.breakPoint foldEdge'.{u} = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl fun k _ _ => ⟨isQuasidegenerateAt_pt _ k, by
    obtain rfl := Subsingleton.elim k 0
    rintro (_ | x) h
    · rfl
    · exact absurd h (Option.some_ne_none _)⟩)

/-- `Δ[0]^⊔ ≅ N(Fin∗)`: every simplex of `Δ[0]^⊔` is flat. -/
theorem isFlat_pt {n : ℕ} (σ : (coproductOperad (Δ[0] : SSet.{u})) _⦋n⦌) :
    coproductOperad.IsFlat σ := by
  refine ⟨pt n, RelativeSections.Simplex.base σ, RelativeSections.Simplex.ext rfl ?_⟩
  funext m a x
  have h := RelativeSections.Simplex.isSome_sec_iff σ m a x
  dsimp only [coproductOperad.constSimplex]
  split_ifs with hc
  · obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 (h.2 hc)
    rw [hc']
    exact congrArg some (Subsingleton.elim _ _)
  · exact (Option.not_isSome_iff_eq_none.1 fun h' => hc (h.1 h')).symm

/-- For `C` without vertices, `C^⊔` has a nonflat vertex (over `⟨0⟩`; `N(Fin∗) × ∅ = ∅`). -/
theorem exists_not_isFlat (C : SSet.{u}) [IsEmpty (C _⦋0⦌)] :
    ∃ σ : (coproductOperad C) _⦋0⦌, ¬ coproductOperad.IsFlat σ := by
  obtain ⟨σ, -⟩ := coproductOperad_vertex_over_zero C
  exact ⟨σ, fun ⟨c, _, _⟩ => IsEmpty.false c⟩

/-- On `Δ[1]`, the section of the flat simplex `(c, τ)` at a thread over the identity of `[1]` is
`c` itself, e.g. the nondegenerate edge `0 → 1` when `c` is that edge. -/
theorem constSimplex_sec_id (c : (Δ[1] : SSet.{u}) _⦋1⦌) (τ : finPointedNerve.{u} _⦋1⦌)
    (x : (uliftFunctor.{u, 0}.obj (nerve FinPointed.Marked)) _⦋1⦌)
    (hx : markedNerveProj.app _ x = τ) :
    RelativeSections.Simplex.sec (coproductOperad.constSimplex c τ) ⦋1⦌ (𝟙 _) x = some c := by
  have h : RelativeSections.Simplex.sec (coproductOperad.constSimplex c τ) ⦋1⦌ (𝟙 _) x =
      some ((Δ[1] : SSet.{u}).map (𝟙 ⦋1⦌).op c) :=
    if_pos (by rw [hx, op_id, Functor.map_id_apply])
  rw [h, op_id, Functor.map_id_apply]

/-- Over an edge out of `⟨2⟩`, `colourSimplex` is not flat: the two elements of `⟨2⟩°` carry the
colours `0` and `1`, while a flat simplex gives both the same colour. -/
theorem not_isFlat_colourSimplex {k : ℕ} (φ : FinPointed.of 2 ⟶ FinPointed.of k) :
    ¬ coproductOperad.IsFlat (colourSimplex.{u} (finStarEdge φ)) := by
  rintro ⟨c, τ, h⟩
  have hx : ∀ p : Fin 2, markedNerveProj.app (op ⦋0⦌)
      (ULift.up (ComposableArrows.mk₀ (⟨2, p⟩ : FinPointed.Marked))) =
        finPointedNerve.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (finStarEdge.{u} φ) :=
    fun p => ULift.ext _ _ (by
      change (nerveMap FinPointed.markedProj).app (op ⦋0⦌) (ComposableArrows.mk₀ _) = _
      rw [nerveMap_app_mk₀]
      exact ComposableArrows.ext₀ rfl)
  have e : (coproductOperad.constSimplex c τ).sec ⦋0⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (ULift.up (ComposableArrows.mk₀ (⟨2, 0⟩ : FinPointed.Marked))) =
    (coproductOperad.constSimplex c τ).sec ⦋0⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (ULift.up (ComposableArrows.mk₀ (⟨2, 1⟩ : FinPointed.Marked))) := rfl
  rw [h, colourSimplex_sec _ _ _ (hx 0), colourSimplex_sec _ _ _ (hx 1)] at e
  exact absurd (congrFun (congrArg ULift.down (Option.some_injective _ e)) 0) (by decide)

/-- A vertex over `⟨k⟩` has complexity `2k - k = k`: all `k` elements are leaves and roots. -/
theorem complexity_zero {D : SSet.{u}} (σ : (coproductOperad D) _⦋0⦌) :
    coproductOperad.complexity σ =
      ((show ℕ from (RelativeSections.Simplex.base σ).down.obj 0) : ℤ) := by
  have hl : ∀ p : Σ i : Fin 1, Fin ((RelativeSections.Simplex.base σ).down.obj i),
      FinPointed.IsLeaf (RelativeSections.Simplex.base σ).down p.1 p.2 :=
    fun p => Or.inl (Fin.val_eq_zero p.1)
  have hr : ∀ p : Σ i : Fin 1, Fin ((RelativeSections.Simplex.base σ).down.obj i),
      FinPointed.IsRoot (RelativeSections.Simplex.base σ).down p.1 p.2 :=
    fun p => Or.inl (Fin.val_eq_zero p.1)
  have hc : Nat.card (Σ i : Fin 1, Fin ((RelativeSections.Simplex.base σ).down.obj i)) =
      (show ℕ from (RelativeSections.Simplex.base σ).down.obj 0) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Fin.sum_univ_one, Fintype.card_fin]
  simp only [coproductOperad.complexity]
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hl), Nat.card_congr (Equiv.subtypeUnivEquiv hr), hc]
  ring

/-- The fold `⟨2⟩ → ⟨1⟩` has 2 leaves (the sources) and 1 root (the target): `c = 2·2 - 1 = 3`. -/
theorem complexity_fold : coproductOperad.complexity foldEdge'.{u} = 3 := by
  have hl : ∀ p : Σ i : Fin 2, Fin ((RelativeSections.Simplex.base foldEdge'.{u}).down.obj i),
      FinPointed.IsLeaf (RelativeSections.Simplex.base foldEdge'.{u}).down p.1 p.2 ↔ p.1 = 0 := by
    rintro ⟨⟨_ | _ | n, hi⟩, j⟩
    · exact ⟨fun _ => rfl, fun _ => Or.inl rfl⟩
    · have hj0 : (j : ℕ) = 0 := Nat.lt_one_iff.1 j.isLt
      refine ⟨fun h => h.elim (fun h => absurd h Nat.one_ne_zero) fun h =>
        (h (some ⟨0, Nat.two_pos⟩)
          (congrArg some (Fin.ext hj0.symm : (⟨0, Nat.one_pos⟩ : Fin 1) = j))).elim,
        fun h => absurd (congrArg Fin.val h) Nat.one_ne_zero⟩
    · omega
  have hr : ∀ p : Σ i : Fin 2, Fin ((RelativeSections.Simplex.base foldEdge'.{u}).down.obj i),
      FinPointed.IsRoot (RelativeSections.Simplex.base foldEdge'.{u}).down p.1 p.2 ↔ p.1 = 1 := by
    rintro ⟨⟨_ | _ | n, hi⟩, j⟩
    · exact ⟨fun h => h.elim (fun h => absurd h Nat.zero_ne_one)
          fun h => (Option.some_ne_none _ h).elim,
        fun h => absurd (congrArg Fin.val h) Nat.zero_ne_one⟩
    · exact ⟨fun _ => rfl, fun _ => Or.inl rfl⟩
    · omega
  simp only [coproductOperad.complexity]
  rw [Nat.card_congr ((Equiv.subtypeEquivRight hl).trans (Equiv.sigmaSubtype 0)),
    Nat.card_congr ((Equiv.subtypeEquivRight hr).trans (Equiv.sigmaSubtype 1)),
    Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

/-- For `C` without vertices, every vertex of `C^⊔` (over `⟨0⟩`) is in class `C`. -/
theorem isOfClass_c_of_isEmpty (C : SSet.{u}) [IsEmpty (C _⦋0⦌)]
    (σ : (coproductOperad C) _⦋0⦌) : coproductOperad.IsOfClass σ .c :=
  ⟨by rw [SSet.nondegenerate_zero]; exact Set.mem_univ _, fun ⟨c, _, _⟩ => IsEmpty.false c,
    fun h => coproductOperad_no_vertex_over_one C σ (congrArg ULift.up (ComposableArrows.ext₀ h))⟩

/-- A flat vertex (open, nondegenerate) is in no class, in particular not in `C`. -/
theorem not_isOfClass_c_flat :
    ¬ coproductOperad.IsOfClass (ptSimplex.{u} (finStarVertex 2)) .c :=
  fun h => h.2.1 ⟨_, _, rfl⟩

open Classical in
/-- `t = 0` for `colourSimplex` over `ρ¹ : ⟨2⟩ → ⟨1⟩`. -/
theorem tailLength_colourSimplex_proj :
    coproductOperad.tailLength (colourSimplex.{u} (finStarEdge (FinPointed.proj 2 0))) = 0 :=
  Nat.findGreatest_eq_zero_iff.2 fun m hm hm1 hP => not_isIso_proj (hP 0 (by omega))

/-- `b = 1` for `colourSimplex` over `ρ¹ : ⟨2⟩ → ⟨1⟩`: `ρ¹` is not active. -/
theorem breakPoint_colourSimplex_proj :
    coproductOperad.breakPoint (colourSimplex.{u} (finStarEdge (FinPointed.proj 2 0))) = 1 := by
  refine le_antisymm (Nat.sInf_le fun k hk _ => absurd hk (by have := k.isLt; omega))
    (Nat.one_le_iff_ne_zero.2 fun h => ?_)
  rcases Nat.sInf_eq_zero.1 h with h0 | h0
  · have := (h0 0 le_rfl (by rw [tailLength_colourSimplex_proj]; decide)).2 (some (1 : Fin 2))
      (by decide)
    exact Option.some_ne_none _ this
  · exact (Set.eq_empty_iff_forall_notMem.1 h0 1
      fun k hk _ => absurd hk (by have := k.isLt; omega))

/-- The edge of `twoColours^⊔` over `ρ¹ : ⟨2⟩ → ⟨1⟩` colouring `(1, 2) ↦ 1` as `(0, 1) ↦ 0`
(its one thread `1 ↦ 1` goes to the constant edge at `0`) is in class `C'`: nondegenerate,
nonflat, closed, `t = 0`, `b = 1 = n`, `ρ¹` inert, quasidegenerate at its edge. -/
theorem isOfClass_c'_colourSimplex_proj :
    coproductOperad.IsOfClass (colourSimplex.{u} (finStarEdge (FinPointed.proj 2 0))) .c' := by
  refine ⟨?_, not_isFlat_colourSimplex _, rfl, breakPoint_colourSimplex_proj,
    tailLength_colourSimplex_proj, 0, breakPoint_colourSimplex_proj.symm, proj_inert, ?_⟩
  · exact mem_nonDegenerate_of_base _ (show (2 : ℕ) ≠ 1 by decide)
  · intro lo d h₁ h₂ h₃ x c hc
    obtain rfl : lo = 0 := by omega
    obtain rfl : d = 0 := by omega
    have hsub : SimplexCategory.subinterval 0 (0 + 1) h₃ = 𝟙 ⦋1⦌ := subinterval_zero_one
    rw [hsub] at hc
    have hx : markedNerveProj.app _ x = finStarEdge.{u} (FinPointed.proj 2 0) := by
      have := ((colourSimplex.{u} (finStarEdge (FinPointed.proj 2 0))).isSome_sec_iff ⦋1⦌
        (𝟙 _) x).1 (by rw [hc]; rfl)
      rwa [op_id, Functor.map_id_apply] at this
    rw [colourSimplex_sec _ _ _ (by rw [hx, op_id, Functor.map_id_apply])] at hc
    obtain rfl := Option.some_injective _ hc
    have h1 : ((x.down.obj 1).pt : ℕ) = 0 := by
      have hc1 := congrArg (fun F : finPointedNerve.{u} _⦋1⦌ => (F.down.obj 1 : ℕ)) hx
      have := (x.down.obj 1).pt.isLt
      change (x.down.obj 1).card = 1 at hc1
      omega
    have h0 : ((x.down.obj 0).pt : ℕ) = 0 := by
      let P : finPointedNerve.{u} _⦋1⦌ → Prop := fun F =>
        ∀ (i : Fin (F.down.obj 0)) (j : Fin (F.down.obj 1)),
          F.down.hom.hom.toFun (some i) = some j → (i : ℕ) = 0
      have hP : P (finStarEdge (FinPointed.proj 2 0)) := by
        intro i j h
        fin_cases i
        · rfl
        · exact absurd (h.symm.trans rfl) (Option.some_ne_none j)
      exact (congrArg P hx).mpr hP (x.down.obj 0).pt (x.down.obj 1).pt (x.down.hom).2
    have hall : ∀ i : Fin 2, ((x.down.obj i).pt : ℕ) = 0 := by
      intro i
      fin_cases i
      exacts [h0, h1]
    refine ⟨⟨fun _ => 0⟩, ULift.ext _ _ (funext fun i => ?_)⟩
    change colourOf _ = (0 : Fin 2)
    rw [colourOf, if_pos (hall i)]

/-- `a(⟨2⟩ →ρ¹ ⟨1⟩)` is the face `δ₁`, since the break point is `1`. -/
theorem associate_proj :
    coproductOperad.associate projEdge.{u} = (coproductOperad _).δ 1 projEdge := by
  simp only [coproductOperad.associate, breakPoint_proj]
  try rfl

/-- `a(⟨2⟩ →ρ¹ ⟨1⟩)` (break point `1`) is the face opposite vertex `1`: the vertex `⟨2⟩`. -/
theorem associate_proj_base :
    (show ℕ from
      (RelativeSections.Simplex.base (coproductOperad.associate projEdge.{u})).down.obj 0)
      = 2 := by
  rw [associate_proj]
  rfl

/-- `a(⟨2⟩ →fold ⟨1⟩)` (break point `0`) is the face opposite vertex `0`: the vertex `⟨1⟩`. -/
theorem associate_fold_base :
    (show ℕ from
      (RelativeSections.Simplex.base (coproductOperad.associate foldEdge'.{u})).down.obj 0)
      = 1 := by
  have : coproductOperad.associate foldEdge'.{u} = (coproductOperad _).δ 0 foldEdge' := by
    simp only [coproductOperad.associate, breakPoint_fold]
    try rfl
  rw [this]
  rfl

/-- Every flat simplex, of any dimension, lies in `K(0)`. -/
theorem constSimplex_mem_filtration_zero {D : SSet.{u}} {d : ℕ} (c : D _⦋d⦌)
    (τ : finPointedNerve.{u} _⦋d⦌) :
    coproductOperad.constSimplex c τ ∈ (coproductOperad.filtration D 0).obj _ :=
  (Subcomplex.ofSimplex_le_iff _ _).1 (le_sup_of_le_left (le_iSup_of_le d (le_iSup_of_le
    (coproductOperad.constSimplex c τ) (le_iSup_of_le (Or.inl ⟨c, τ, rfl⟩) le_rfl))))

/-- Every vertex lies in `K(0)`. -/
theorem vertex_mem_filtration_zero {D : SSet.{u}} (σ : (coproductOperad D) _⦋0⦌) :
    σ ∈ (coproductOperad.filtration D 0).obj _ :=
  (Subcomplex.ofSimplex_le_iff _ _).1 (le_sup_of_le_left (le_iSup_of_le 0 (le_iSup_of_le σ
    (le_iSup_of_le (Or.inr le_rfl) le_rfl))))

/-- `K(n) ⊆ K(n+1)`. -/
theorem filtration_mono (D : SSet.{u}) (n : ℕ) :
    coproductOperad.filtration D n ≤ coproductOperad.filtration D (n + 1) :=
  sup_le (iSup₂_le fun d σ => iSup_le fun h => le_sup_of_le_left (le_iSup_of_le d (le_iSup_of_le σ
      (le_iSup_of_le (h.imp_right fun h => by omega) le_rfl))))
    (iSup₂_le fun σ _ => le_sup_of_le_left (le_iSup_of_le (n + 1) (le_iSup_of_le σ
      (le_iSup_of_le (Or.inr le_rfl) le_rfl))))

/-- The edge of `twoColours^⊔` over the fold `⟨2⟩ → ⟨1⟩` colouring `(1, 2) ↦ 1` as `(0, 1) ↦ 0`
is not in `K(0)`: it is nonflat and nondegenerate, and the fold is not inert, so it is in none of
`A'`, `B'`, `C'`. -/
theorem colourSimplex_fold_notMem_filtration_zero :
    colourSimplex.{u} (finStarEdge (FinPointed.fold 2)) ∉
      (coproductOperad.filtration twoColours.{u} 0).obj (op ⦋1⦌) := by
  intro hmem
  simp only [coproductOperad.filtration, Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union,
    Set.mem_iUnion, Subcomplex.mem_ofSimplex_obj_iff] at hmem
  rcases hmem with ⟨d, σ', hP, f, hf⟩ | ⟨σ', hcl, f, hf⟩
  · rcases hP with ⟨c, τ, rfl⟩ | hd
    · rw [map_constSimplex] at hf
      exact not_isFlat_colourSimplex _ ⟨_, _, hf⟩
    · obtain rfl : d = 0 := by omega
      have := base_obj_eq_of_map σ' f (Subsingleton.elim (α := Fin 1) _ _)
      rw [hf] at this
      exact (show (2 : ℕ) ≠ 1 by decide) this
  · have hne : f.toOrderHom 0 ≠ f.toOrderHom 1 := fun h01 => by
      have := base_obj_eq_of_map σ' f h01
      rw [hf] at this
      exact (show (2 : ℕ) ≠ 1 by decide) this
    have hf1 : f = 𝟙 _ := by
      have h0 : (f.toOrderHom 0 : ℕ) < 2 := (f.toOrderHom 0).isLt
      have h1 : (f.toOrderHom 1 : ℕ) < 2 := (f.toOrderHom 1).isLt
      have hm : (f.toOrderHom 0 : ℕ) ≤ f.toOrderHom 1 := f.toOrderHom.monotone (by decide)
      have hne' : (f.toOrderHom 0 : ℕ) ≠ f.toOrderHom 1 := fun h => hne (Fin.ext h)
      ext i
      fin_cases i
      · change (f.toOrderHom 0 : ℕ) = 0
        omega
      · change (f.toOrderHom 1 : ℕ) = 1
        omega
    rw [hf1, op_id, Functor.map_id_apply] at hf
    subst hf
    have hin : FinPointed.inert (FinPointed.fold 2) := by
      rcases hcl with ⟨-, -, -, -, k, -, hk, -⟩ | ⟨-, -, -, -, -, k, -, hk, -⟩ |
          ⟨-, -, -, -, -, k, -, hk, -⟩ <;>
        (obtain rfl := Fin.fin_one_eq_zero k; exact hk)
    obtain ⟨i, -, hu⟩ := hin 0
    exact absurd ((hu (some 0) rfl).trans (hu (some 1) rfl).symm) (by decide)

/-- If `C^⊗` has no edges, the conditions on `X(n)` are vacuous: `X(n)` is everything. -/
theorem wreathFiltrationMaps_eq_top {C D E : SSet.{u}} [IsEmpty (C _⦋1⦌)]
    {pC : C ⟶ finPointedNerve.{u}} {pD : D ⟶ finPointedNerve.{u}} (P : WreathProjection pC pD)
    (qE : E ⟶ finPointedNerve.{u}) (n : ℕ) : wreathFiltrationMaps P qE n = ⊤ := by
  refine top_le_iff.1 (le_sSup fun v _ => ⟨fun w => ?_, fun w => ?_⟩) <;>
    exact isEmptyElim ((pullback.fst pC ((coproductOperad.filtration D n).ι ≫
      coproductOperad.proj D)).app _ w)

/-- Over `C^⊗ = Δ[0] → ⟨0⟩` and with `E^⊗ = N(Fin∗)`, conditions (i) and (ii) hold for every `F`,
so `X(n)` is everything: each `F(w)` lies over `π(w) : ⟨0⟩ → ⟨0⟩`, which is inert, and is
`𝟙`-coCartesian. -/
theorem wreathFiltrationMaps_over_zero_eq_top {D : SSet.{u}} {pD : D ⟶ finPointedNerve.{u}}
    (P : WreathProjection (SSet.const (finStarVertex.{u} 0) : (Δ[0] : SSet.{u}) ⟶ _) pD)
    (n : ℕ) : wreathFiltrationMaps P (𝟙 finPointedNerve.{u}) n = ⊤ := by
  refine top_le_iff.1 (le_sSup fun v _ => ?_)
  have hv := relativeFunctorSpace.toHom_comp v
  rw [Category.comp_id] at hv
  have key : ∀ w, IsInertOver (𝟙 finPointedNerve.{u}) ((relativeFunctorSpace.toHom v).app _ w) := by
    intro w
    refine ⟨?_, isCocartesianEdge_id _⟩
    rw [hv, NatTrans.id_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.id_apply, P.app_one]
    have hc := congrArg (fun φ => φ.app (op ⦋1⦌)
      ((pullback.map _ _ _ _ (𝟙 _) (coproductOperad.filtration D n).ι (𝟙 _)
        (by simp only [Category.comp_id, Category.id_comp])
        (by simp only [Category.comp_id])).app _ w)) (pullback.condition
          (f := (SSet.const (finStarVertex.{u} 0) : (Δ[0] : SSet.{u}) ⟶ _))
          (g := coproductOperad.proj D))
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hc
    have hempty : ∀ g : (coproductOperad D) _⦋1⦌,
        (show ℕ from (RelativeSections.Simplex.base g).down.right) = 0 →
          Fin (∑ i, coproductOperad.colourCard pD g 1 i) → False := by
      rintro g hg ⟨j, hj⟩
      rw [show ∀ (r : ℕ) (f : Fin r → ℕ), r = 0 → ∑ i, f i = 0 by rintro r f rfl; rfl] at hj
      · exact Nat.not_lt_zero _ hj
      · exact hg
    intro j
    exact (hempty _ ((congrArg (fun F : finPointedNerve.{u} _⦋1⦌ => (show ℕ from F.down.right))
      hc).symm.trans rfl) j).elim
  exact ⟨fun w _ _ _ _ => key w, fun w _ _ => key w⟩

/-- `Δ[1] ≅ N([1]) → N(Fin∗)`, the functor `[1] → Fin∗` naming `ρ¹ : ⟨2⟩ → ⟨1⟩`. -/
def projFunctor : ULift.{0} (Fin 2) ⥤ FinPointed :=
  (show Monotone (ULift.down : ULift.{0} (Fin 2) → Fin 2) from fun _ _ h => h).functor ⋙
    ComposableArrows.mk₁ (FinPointed.proj 2 0)

/-- `Δ[1] → N(Fin∗)`, the edge `ρ¹ : ⟨2⟩ → ⟨1⟩`. -/
def projPC : (Δ[1] : SSet.{0}) ⟶ finPointedNerve.{0} :=
  (stdSimplex.isoNerve 1).hom ≫ nerveMap projFunctor ≫
    HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule.up _

/-- The edge `0 → 1` of `Δ[1]` lies over `ρ¹`. -/
theorem projPC_app_edge :
    projPC.app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) = finStarEdge (FinPointed.proj 2 0) := by
  refine ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl ?_)
  rfl

/-- The arrow `0 ⟶ 1` of `[1]`. -/
abbrev arrow01 : (ULift.up 0 : ULift.{0} (Fin 2)) ⟶ ULift.up 1 :=
  homOfLE (show (0 : Fin 2) ≤ 1 by decide)

/-- `[1] → Fin∗` sends `0 → 1` to `ρ¹`. -/
theorem projFunctor_map_arrow01 : projFunctor.map arrow01 = FinPointed.proj 2 0 := rfl

open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule in
/-- `0 → 1` is strongly coCartesian over `ρ¹`: `ρ¹` has no retraction and is onto `⟨1⟩`. -/
theorem isStrongCocart_arrow01 : IsStrongCocart projFunctor arrow01 := by
  rintro ⟨z⟩ g β hβ
  fin_cases z
  · obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    rw [CategoryTheory.Functor.map_id, projFunctor_map_arrow01] at hβ
    have h1 := congrArg (fun φ : FinPointed.of 2 ⟶ FinPointed.of 2 =>
      φ.hom.toFun (some (1 : Fin 2))) hβ
    change β.hom.toFun none = some (1 : Fin 2) at h1
    exact absurd (h1.symm.trans β.hom.map_point) (Option.some_ne_none _)
  · refine ⟨𝟙 _, ⟨Subsingleton.elim _ _, ?_⟩, fun h _ => Subsingleton.elim _ _⟩
    obtain rfl : g = arrow01 := Subsingleton.elim _ _
    rw [projFunctor_map_arrow01] at hβ
    rw [CategoryTheory.Functor.map_id]
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
    rcases x with _ | i
    · exact β.hom.map_point.symm
    · obtain rfl := Fin.fin_one_eq_zero i
      have h0 := congrArg (fun φ : FinPointed.of 2 ⟶ FinPointed.of 1 =>
        φ.hom.toFun (some (0 : Fin 2))) hβ
      exact h0.symm

/-- A coCartesian edge transported back along an isomorphism `X ≅ Y` of the source. -/
theorem isCocartesianEdge_iso_comp {X Y S : SSet.{u}} (f : X ≅ Y) (q : Y ⟶ S) {e : X _⦋1⦌}
    (he : IsCocartesianEdge q (f.hom.app _ e)) : IsCocartesianEdge (f.hom ≫ q) e := by
  intro n σ τ hσ sq
  obtain ⟨⟨l⟩⟩ := he n (σ ≫ f.hom) τ (by rw [NatTrans.comp_app_apply, hσ])
    ⟨by rw [Category.assoc]; exact sq.w⟩
  exact ⟨⟨{ l := l.l ≫ f.inv
            fac_left := by rw [← Category.assoc, l.fac_left, Category.assoc, f.hom_inv_id,
              Category.comp_id]
            fac_right := by rw [Category.assoc, f.inv_hom_id_assoc, l.fac_right] }⟩⟩

/-- The edge `0 → 1` of `Δ[1]` is inert over `ρ¹`: `ρ¹` is inert and the edge coCartesian. -/
theorem isInertOver_projPC_edge : IsInertOver projPC (yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) := by
  refine ⟨by rw [projPC_app_edge]; exact proj_inert, isCocartesianEdge_iso_comp _ _ ?_⟩
  have h : (stdSimplex.isoNerve 1).hom.app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) =
      ComposableArrows.mk₁ arrow01 := ComposableArrows.ext₁ rfl rfl rfl
  rw [h]
  exact HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule.isCocartesianEdge_comp_up
    _ _ (HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule.isCocartesianEdge_nerveMap
      projFunctor arrow01 isStrongCocart_arrow01)

/-- `K(n) → (D^⊗)^⊔ → N(Fin∗)` for `D^⊗ = N(Fin∗)`. -/
abbrev filtProj (n : ℕ) : (coproductOperad.filtration finPointedNerve.{0} n : SSet.{0}) ⟶
    finPointedNerve.{0} :=
  (coproductOperad.filtration finPointedNerve.{0} n).ι ≫ coproductOperad.proj finPointedNerve.{0}

/-- The flat edge `(ρ¹, ρ¹)` of `N(Fin∗)^⊔`, as an edge of `K(n)`. -/
def flatK (n : ℕ) : (coproductOperad.filtration finPointedNerve.{0} n : SSet.{0}) _⦋1⦌ :=
  ⟨coproductOperad.constSimplex (finStarEdge (FinPointed.proj 2 0))
    (finStarEdge (FinPointed.proj 2 0)),
    (Subcomplex.ofSimplex_le_iff _ _).1 (le_sup_of_le_left (le_iSup_of_le 1 (le_iSup_of_le _
      (le_iSup_of_le (Or.inl ⟨_, _, rfl⟩) le_rfl))))⟩

/-- The edge `(0 → 1, (ρ¹, ρ¹))` of `Δ[1] ×_{N(Fin∗)} K(n)`. -/
def flatEdge (n : ℕ) : (pullback projPC (filtProj n)) _⦋1⦌ :=
  SSet.yonedaEquiv (pullback.lift (𝟙 _) (SSet.yonedaEquiv.symm (flatK n)) (by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
      projPC_app_edge]
    rfl))

/-- The `Δ[1]`-part of `flatEdge n` is `0 → 1`. -/
theorem flatEdge_fst (n : ℕ) :
    (pullback.fst projPC (filtProj n)).app _ (flatEdge n) =
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})) := by
  rw [flatEdge, ← yonedaEquiv_comp, pullback.lift_fst]

/-- The `K(n)`-part of `flatEdge n` is `(ρ¹, ρ¹)`. -/
theorem flatEdge_snd (n : ℕ) : (pullback.snd projPC (filtProj n)).app _ (flatEdge n) = flatK n := by
  rw [flatEdge, ← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- The edges `0 → 1` and `0 → 0` of `Δ[1]` share their source. -/
theorem stdSimplex_δ_one_comp_const_zero :
    SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ 𝟙 Δ[1] =
      SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
  rw [Category.comp_id, CosimplicialObject.δ]
  erw [← Functor.map_comp]
  congr 1
  ext i : 3
  fin_cases i; rfl

/-- The horn `Λ[2, 0] → Δ[1]` with edges `01 ↦ (0 → 1)` and `02 ↦ (0 → 0)`. -/
def hornTwoZeroOne : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  horn₂₀.isPushout.desc (𝟙 _) (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))
    stdSimplex_δ_one_comp_const_zero

/-- `hornTwoZeroOne` has no filler (vertices `0, 1, 0` are not monotone). -/
theorem not_exists_fill_hornTwoZeroOne :
    ¬ ∃ σ : Δ[2] ⟶ (Δ[1] : SSet.{u}), hornTwoZeroOne = Λ[2, 0].ι ≫ σ := by
  rintro ⟨σ, hσ⟩
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.map_surjective σ
  have h₁ := horn₂₀.isPushout.inl_desc (𝟙 _)
    (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) stdSimplex_δ_one_comp_const_zero.{u}
  have h₂ := horn₂₀.isPushout.inr_desc (𝟙 _)
    (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) stdSimplex_δ_one_comp_const_zero.{u}
  rw [← hornTwoZeroOne, hσ, horn.ι_ι_assoc, CosimplicialObject.δ] at h₁ h₂
  erw [← Functor.map_comp] at h₁ h₂
  rw [← SSet.stdSimplex.map_id] at h₁
  have e₁ := congrArg (fun g ↦ g.toOrderHom 1) (SSet.stdSimplex.map_injective h₁)
  have e₂ := congrArg (fun g ↦ g.toOrderHom 1) (SSet.stdSimplex.map_injective h₂)
  have hm := f.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    SimplexCategory.const_apply] at e₁ e₂
  rw [show (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1 = 1 from rfl] at e₁
  rw [show (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1 = 2 from rfl] at e₂
  rw [e₁, e₂] at hm
  exact absurd hm (by decide)

/-- An edge `(e, 0 → 1)` of `X × Δ[1]` is not coCartesian over `S` through the first projection
(the horn with `Δ[1]`-edges `0 → 1`, `0 → 0` has no filler). -/
theorem not_isCocartesianEdge_fst_comp {X S : SSet.{u}} (p : X ⟶ S) (e : X _⦋1⦌) :
    ¬ IsCocartesianEdge (fst X Δ[1] ≫ p)
      ((e, SSet.yonedaEquiv (𝟙 Δ[1])) : (X ⊗ Δ[1] : SSet.{u}) _⦋1⦌) := by
  intro hc
  let s : Δ[2] ⟶ X := SSet.stdSimplex.map (SimplexCategory.σ 1) ≫ SSet.yonedaEquiv.symm e
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = SSet.yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))
  have sq : CommSq (lift (Λ[2, 0].ι ≫ s) hornTwoZeroOne) Λ[2, 0].ι (fst X Δ[1] ≫ p) (s ≫ p) :=
    ⟨by rw [lift_fst_assoc, Category.assoc]⟩
  have hedge : (lift (Λ[2, 0].ι ≫ s) hornTwoZeroOne).app _
      (horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide)) = (e, SSet.yonedaEquiv (𝟙 Δ[1])) := by
    rw [he, ← yonedaEquiv_comp, comp_lift]
    refine Prod.ext ?_ ?_
    · refine (congrArg SSet.yonedaEquiv (lift_fst (horn₂₀.ι₀₁ ≫ Λ[2, 0].ι ≫ s)
        (horn₂₀.ι₀₁ ≫ hornTwoZeroOne))).trans ?_
      rw [← Category.assoc, ← Category.assoc, yonedaEquiv_comp,
        show SSet.yonedaEquiv ((horn₂₀.ι₀₁ ≫ Λ[2, 0].ι) ≫
            SSet.stdSimplex.map (SimplexCategory.σ 1)) =
          SSet.yonedaEquiv (𝟙 Δ[1]) from SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl,
        yonedaEquiv_symm_app_id]
    · refine (congrArg SSet.yonedaEquiv (lift_snd (horn₂₀.ι₀₁ ≫ Λ[2, 0].ι ≫ s)
        (horn₂₀.ι₀₁ ≫ hornTwoZeroOne))).trans ?_
      rw [hornTwoZeroOne, horn₂₀.isPushout.inl_desc]
  obtain ⟨⟨l, hl, -⟩⟩ := hc 0 _ _ hedge sq
  refine not_exists_fill_hornTwoZeroOne ⟨l ≫ snd _ _, ?_⟩
  rw [← Category.assoc, hl, lift_snd]

/-- A vertex of a `largestWith` subcomplex satisfies its predicate. -/
theorem of_mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌}
    (hx : x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌)) : R x := by
  simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at hx
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
  exact hB x hxB

open MonoidalClosed in
/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S`. -/
def vertexOfHom {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (SSet.yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

open MonoidalClosed in
/-- The functor named by `vertexOfHom F` is `F`. -/
theorem toHom_vertexOfHom {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom,
    ← yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- The map `Δ[1] ×_{N(Fin∗)} K(n) → (Δ[1] over ρ¹) ≀ N(Fin∗)` of `X(n)`'s domain. -/
abbrev filtIncl (n : ℕ) : pullback projPC (filtProj n) ⟶
    wreathProduct projPC finPointedNerve.{0} :=
  pullback.map projPC ((coproductOperad.filtration finPointedNerve.{0} n).ι ≫
      coproductOperad.proj finPointedNerve.{0}) projPC
    (coproductOperad.proj finPointedNerve.{0}) (𝟙 _)
    (coproductOperad.filtration finPointedNerve.{0} n).ι (𝟙 _)
    (by simp only [Category.comp_id, Category.id_comp]) (by simp only [Category.comp_id])

/-- The vertex `F = (π, pr_{Δ[1]})` of `Map_{N(Fin∗)}(Δ[1] ×_{N(Fin∗)} K(n), N(Fin∗) × Δ[1])`. -/
def xnVertex (P : WreathProjection projPC (𝟙 finPointedNerve.{0})) (n : ℕ) :
    (relativeFunctorSpace (filtIncl n ≫ P.toHom) (fst finPointedNerve.{0} Δ[1])) _⦋0⦌ :=
  vertexOfHom (lift (filtIncl n ≫ P.toHom) (pullback.fst projPC (filtProj n))) (lift_fst _ _)

/-- `X(n)` excludes a map: for `C^⊗ = Δ[1]` over `ρ¹ : ⟨2⟩ → ⟨1⟩`, `D^⊗ = N(Fin∗)` over `𝟙` and
`E^⊗ = N(Fin∗) × Δ[1]` over the first projection, `F = (π, pr_{Δ[1]})` fails condition (i): it
sends the flat inert edge `(0 → 1, (ρ¹, ρ¹))` to `(π(w), 0 → 1)`, which is not coCartesian. -/
theorem xnVertex_notMem (P : WreathProjection projPC (𝟙 finPointedNerve.{0})) (n : ℕ) :
    xnVertex P n ∉ (wreathFiltrationMaps P (fst finPointedNerve.{0} Δ[1]) n).obj (op ⦋0⦌) := by
  intro hv
  have h := (of_mem_largestWith_zero hv).1 (flatEdge n) (finStarEdge (FinPointed.proj 2 0))
    (by rw [flatEdge_snd, flatEdge_fst, projPC_app_edge]; rfl)
    (by rw [flatEdge_fst]; exact isInertOver_projPC_edge)
    ⟨proj_inert, isCocartesianEdge_id _⟩
  rw [xnVertex, toHom_vertexOfHom] at h
  have he : (lift (filtIncl n ≫ P.toHom) (pullback.fst projPC (filtProj n))).app _ (flatEdge n) =
      ((filtIncl n ≫ P.toHom).app _ (flatEdge n), SSet.yonedaEquiv (𝟙 Δ[1])) :=
    Prod.ext rfl (flatEdge_fst n)
  have hne := not_isCocartesianEdge_fst_comp (𝟙 finPointedNerve.{0})
    ((filtIncl n ≫ P.toHom).app _ (flatEdge n))
  rw [Category.comp_id] at hne
  exact hne (he ▸ h.2)

/-- `X(n) ≠ ⊤` for `C^⊗ = Δ[1]` over `ρ¹`, `D^⊗ = N(Fin∗)`, `E^⊗ = N(Fin∗) × Δ[1]`: conditions
(i) and (ii) exclude the vertex `F = (π, pr_{Δ[1]})` (`xnVertex_notMem`). -/
theorem wreathFiltrationMaps_ne_top (P : WreathProjection projPC (𝟙 finPointedNerve.{0}))
    (n : ℕ) : wreathFiltrationMaps P (fst finPointedNerve.{0} Δ[1]) n ≠ ⊤ := fun h =>
  xnVertex_notMem P n (h ▸ Set.mem_univ _)

end WreathProductSanity

