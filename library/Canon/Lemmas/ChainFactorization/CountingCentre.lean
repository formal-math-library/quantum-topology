import Canon.Lemmas.ChainFactorization.SelfCentre
import Canon.Lemmas.InfinityCat.SumFamilies
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Monoid.NatCast

/-!
# The centre of an algebra in the natural numbers under addition

In the natural numbers with addition as tensor product every action on an algebra `B` has the
value zero at the algebra colour, as `z + b ≤ b` forces `z = 0`.  So there is exactly one action
on `B`: at a member it is the number of marked points times the value of `B`.  It is the centre,
and its algebra is the unit and not `B`.

## Main definitions and results

* `ChainFactorization.countAction B`: this action.
* `ChainFactorization.isCentre_countAction`: it is the centre of `B`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat

noncomputable section

namespace ChainFactorization

namespace ModuleFamily

universe u

/-- Keeping one point is coCartesian. -/
theorem isCoCartesianEdge_keep (X : ModuleFamily.{u}) (i : Fin X.points.1) :
    IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ (keep X i)) := by
  classical
  refine (isCoCartesianEdge_nerveMap_mk₁_iff indexFunctor (keep X i)).2 fun Z g β hβ => ?_
  have hoff : ∀ k, k ≠ i → g.1.1.map k = none := fun k hk => by
    have h1 : g.1.2 k = none := by
      rw [← show (indexFunctor.map (keep X i) k).bind β = g.1.2 k from congrFun hβ k]
      change (if k = i then some (0 : Fin 1) else none).bind β = none
      rw [if_neg hk]
      rfl
    exact Option.map_eq_none_iff.1 ((g.2 k).symm.trans h1)
  have hfib : ∀ j, g.1.1.fibre j = if g.1.1.map i = some j then [i] else [] := fun j => by
    have hmem : ∀ k, k ∈ g.1.1.fibre j → k = i := fun k hk => by
      by_contra hne
      exact Option.some_ne_none j (((g.1.1.mem_fibre k j).1 hk).symm.trans (hoff k hne))
    split_ifs with h
    · have hn := g.1.1.nodup_fibre j
      have h' := (g.1.1.mem_fibre i j).2 h
      rcases hf : g.1.1.fibre j with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rw [hf] at hmem hn h'
      · exact absurd h' List.not_mem_nil
      · rw [hmem a List.mem_cons_self]
      · exact absurd ((hmem a List.mem_cons_self).trans
          (hmem b (List.mem_cons_of_mem _ List.mem_cons_self)).symm)
          (fun e => (List.nodup_cons.1 hn).1 (e ▸ List.mem_cons_self))
    · exact List.eq_nil_iff_forall_not_mem.2 fun k hk => h (hmem k hk ▸ (g.1.1.mem_fibre k j).1 hk)
  let hh : leftModuleOperad.Pair.Hom (colour X i).points Z.points :=
    ⟨((fun _ => g.1.1.map i : Fin 1 → Option (Fin Z.points.1)),
      (fun j => if g.1.1.map i = some j then [0] else [] : Fin Z.points.1 → List (Fin 1))),
      fun j => by
        dsimp only
        split
        exacts [List.nodup_singleton _, List.nodup_nil],
      fun (k : Fin 1) j => by
        obtain rfl : k = 0 := Subsingleton.elim _ _
        dsimp only
        split
        next h => exact ⟨fun _ => h, fun _ => List.mem_cons_self⟩
        next h => exact ⟨fun hm => absurd hm List.not_mem_nil, fun e => absurd e h⟩,
      fun _ (hk : i ∈ X.points.2) j h => g.1.1.mem_of_map_eq hk h,
      fun j hj => by
        obtain ⟨l, s, hl, hs, -⟩ := g.1.1.exists_fibre_eq hj
        have hs' : s ∈ g.1.1.fibre j := hl ▸ List.mem_append_right l List.mem_cons_self
        rw [hfib j] at hs'
        by_cases h : g.1.1.map i = some j
        · rw [if_pos h, List.mem_singleton] at hs'
          exact ⟨[], (0 : Fin 1), if_pos h, (hs' ▸ hs : i ∈ X.points.2),
            fun _ h => absurd h List.not_mem_nil⟩
        · rw [if_neg h] at hs'
          exact absurd hs' List.not_mem_nil⟩
  have hkeep : ∀ k, (keep X i).1.1.map k = if k = i then some (0 : Fin 1) else none := fun _ => rfl
  have hc : ∀ k, β ((colour X i).index k) = (hh.map k).map Z.index := fun k => by
    have := (congrFun hβ i).trans (g.2 i)
    change (if i = i then some (0 : Fin 1) else none).bind β = _ at this
    rwa [if_pos rfl] at this
  refine ⟨(⟨(hh, β), hc⟩ : colour X i ⟶ Z), ⟨rfl, ?_⟩, ?_⟩
  · refine hom_ext (funext fun k => ?_) (funext fun j => ?_) (funext fun a => congrFun hβ a)
    · change ((keep X i).1.1.map k).bind (fun _ => g.1.1.map i) = g.1.1.map k
      rw [hkeep]
      by_cases h : k = i
      · rw [if_pos h, h]
        rfl
      · rw [if_neg h, hoff k h]
        rfl
    · change (hh.fibre j).flatMap (fun _ => [i]) = g.1.1.fibre j
      rw [hfib]
      change (if _ then _ else _ : List (Fin 1)).flatMap _ = _
      split <;> rfl
  · rintro h ⟨rfl, rfl⟩
    refine hom_ext (funext fun k => ?_) (funext fun j => ?_) rfl
    · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (congrArg (fun o => Option.bind o h.1.1.map) ((hkeep i).trans (if_pos rfl))).symm
    · have hm : ∀ k : Fin 1, k ∈ h.1.1.fibre j ↔ h.1.1.map (0 : Fin 1) = some j := fun k => by
        obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact h.1.1.mem_fibre _ j
      have e0 : (keep X i ≫ h).1.1.map i = h.1.1.map (0 : Fin 1) :=
        congrArg (fun o => Option.bind o h.1.1.map) ((hkeep i).trans (if_pos rfl))
      change h.1.1.fibre j = if (keep X i ≫ h).1.1.map i = some j then [(0 : Fin 1)] else []
      rw [e0]
      have hn := h.1.1.nodup_fibre j
      split_ifs with h0
      · rcases hf : h.1.1.fibre j with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rw [hf] at hm hn
        · exact absurd ((hm (0 : Fin 1)).2 h0) List.not_mem_nil
        · rw [Subsingleton.elim (α := Fin 1) a 0]
          rfl
        · exact absurd (Subsingleton.elim (α := Fin 1) a b)
            (fun e => (List.nodup_cons.1 hn).1 (e ▸ List.mem_cons_self))
      · exact List.eq_nil_iff_forall_not_mem.2 fun k hk => h0 ((hm k).1 hk)

/-- The number of marked points in a member. -/
def markedCount (X : ModuleFamily.{u}) (c : Fin X.card) : ℕ :=
  {i | i ∈ X.points.2 ∧ X.index i = c}.ncard

open Classical in
/-- The marked points in a member, as a finite set. -/
theorem markedCount_eq (X : ModuleFamily.{u}) (c : Fin X.card) :
    markedCount X c = (Finset.univ.filter fun i => i ∈ X.points.2 ∧ X.index i = c).card := by
  rw [markedCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

open Classical in
/-- The marked points of the members that go to a member correspond to its marked points. -/
theorem sum_markedCount {X Y : ModuleFamily.{u}} (f : X ⟶ Y) (b : Fin Y.card) :
    ∑ c, (if f.1.2 c = some b then markedCount X c else 0) = markedCount Y b := by
  rw [markedCount_eq]
  have hL : ∑ c, (if f.1.2 c = some b then markedCount X c else 0) =
      (Finset.univ.filter fun i => i ∈ X.points.2 ∧ f.1.2 (X.index i) = some b).card := by
    simp only [markedCount_eq]
    rw [Finset.card_eq_sum_card_fiberwise (f := X.index) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.filter_filter]
    split_ifs with h
    · exact congrArg Finset.card (Finset.filter_congr fun i _ =>
        ⟨fun ⟨h₁, h₂⟩ => ⟨⟨h₁, h₂ ▸ h⟩, h₂⟩, fun ⟨⟨h₁, _⟩, h₂⟩ => ⟨h₁, h₂⟩⟩)
    · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)).symm
      rintro i - ⟨⟨-, h₁⟩, h₂⟩
      exact h (h₂ ▸ h₁)
  have hmap : ∀ i, f.1.2 (X.index i) = some b → ∃ j, f.1.1.map i = some j ∧ Y.index j = b :=
    fun i hi => Option.map_eq_some_iff.1 ((f.2 i).symm.trans hi)
  rw [hL]
  refine Finset.card_bij (fun i hi => (hmap i (Finset.mem_filter.1 hi).2.2).choose)
    (fun i hi => ?_) (fun i hi k hk he => ?_) (fun j hj => ?_)
  · obtain ⟨h₁, h₂⟩ := (hmap i (Finset.mem_filter.1 hi).2.2).choose_spec
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      f.1.1.mem_of_map_eq (Finset.mem_filter.1 hi).2.1 h₁, h₂⟩
  · have h₁ := (hmap i (Finset.mem_filter.1 hi).2.2).choose_spec.1
    have h₂ := (hmap k (Finset.mem_filter.1 hk).2.2).choose_spec.1
    rw [← he] at h₂
    obtain ⟨l, s, hl, -, hls⟩ := f.1.1.exists_fibre_eq
      (f.1.1.mem_of_map_eq (Finset.mem_filter.1 hi).2.1 h₁)
    have last : ∀ x, x ∈ X.points.2 →
        f.1.1.map x = some (hmap i (Finset.mem_filter.1 hi).2.2).choose → x = s := fun x hx hm => by
      rcases List.mem_append.1 (hl ▸ (f.1.1.mem_fibre x _).2 hm) with h | h
      · exact absurd hx (hls x h)
      · exact List.mem_singleton.1 h
    exact (last i (Finset.mem_filter.1 hi).2.1 h₁).trans
      (last k (Finset.mem_filter.1 hk).2.1 h₂).symm
  · obtain ⟨hj, hjb⟩ := (Finset.mem_filter.1 hj).2
    obtain ⟨l, s, hl, hs, -⟩ := f.1.1.exists_fibre_eq hj
    have hsj := (f.1.1.mem_fibre s j).1 (hl ▸ List.mem_append_right l List.mem_cons_self)
    have hm : s ∈ Finset.univ.filter fun i => i ∈ X.points.2 ∧ f.1.2 (X.index i) = some b :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, (f.2 s).trans (by
        rw [hsj]
        exact congrArg some hjb)⟩
    exact ⟨s, hm, Option.some_injective _
      ((hmap s (Finset.mem_filter.1 hm).2.2).choose_spec.1.symm.trans hsj)⟩

/-- The module colour has one marked point. -/
theorem markedCount_module : markedCount module.{u} (0 : Fin 1) = 1 :=
  Set.ncard_eq_one.2 ⟨(0 : Fin 1), Set.ext fun i => iff_of_true
    ⟨Set.mem_univ _, rfl⟩ (Subsingleton.elim (α := Fin 1) i 0)⟩

end ModuleFamily

/-! ### The action -/

variable {L : Type} [AddCommMonoid L]

/-- The push-forward of a product of two families along a smash product is the product of the
push-forwards. -/
theorem push_smash {m m' k k' : ℕ} (α : Fin m → Option (Fin k)) (β : Fin m' → Option (Fin k'))
    (x : Fin m → ℕ) (y : Fin m' → L) (b : Fin k) (b' : Fin k') :
    SumFam.push (fun z => (α (finProdFinEquiv.symm z).1).bind fun c =>
        (β (finProdFinEquiv.symm z).2).map fun c' => finProdFinEquiv (c, c'))
      (fun z => x (finProdFinEquiv.symm z).1 • y (finProdFinEquiv.symm z).2)
        (finProdFinEquiv (b, b')) = SumFam.push α x b • SumFam.push β y b' := by
  unfold SumFam.push
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  simp only [Equiv.symm_apply_apply]
  cases α a <;> cases β a' <;> simp
  split_ifs <;> simp_all

variable [PartialOrder L] [IsOrderedAddMonoid L]

/-- The weights of the members times the values of a family. -/
def countTensor : ModuleFamily.{0} × SumFam L ⥤ SumFam L where
  obj P := ⟨P.1.card * P.2.card, fun z =>
    ModuleFamily.markedCount P.1 (finProdFinEquiv.symm z).1 • P.2.mem (finProdFinEquiv.symm z).2⟩
  map {P Q} h := ⟨FinPtd.smash.{0}.map
      ((h.1.1.2, h.2.1) : (FinPtd.of P.1.card, FinPtd.of P.2.card) ⟶
        (FinPtd.of Q.1.card, FinPtd.of Q.2.card)), fun z => by
    obtain ⟨⟨b, b'⟩, rfl⟩ := finProdFinEquiv.surjective z
    refine le_of_eq_of_le (push_smash h.1.1.2 h.2.1 _ _ b b') ?_
    change _ ≤ ModuleFamily.markedCount Q.1 (finProdFinEquiv.symm (finProdFinEquiv (b, b'))).1 •
      Q.2.mem (finProdFinEquiv.symm (finProdFinEquiv (b, b'))).2
    rw [Equiv.symm_apply_apply]
    refine (nsmul_le_nsmul_right (h.2.2 b') _).trans_eq ?_
    exact congrArg (· • _) (ModuleFamily.sum_markedCount h.1 b)⟩
  map_id P := Subtype.ext
    (FinPtd.smash.{0}.map_id (FinPtd.of.{0} P.1.card, FinPtd.of.{0} P.2.card))
  map_comp {P Q R} h k := Subtype.ext (FinPtd.smash.{0}.map_comp
    ((h.1.1.2, h.2.1) : (FinPtd.of P.1.card, FinPtd.of P.2.card) ⟶
      (FinPtd.of Q.1.card, FinPtd.of Q.2.card))
    ((k.1.1.2, k.2.1) : (FinPtd.of Q.1.card, FinPtd.of Q.2.card) ⟶
      (FinPtd.of R.1.card, FinPtd.of R.2.card)))

variable {E : SSet.{0}} {p : E ⟶ NFin.{0}}
  (B : (FunTensor p (SumFam.proj L) : SSet.{0}) _⦋0⦌)

/-- The map of an algebra. -/
abbrev countFunctor : E ⟶ nerve (SumFam L) := (homVertexEquiv E _).symm B.1

/-- An algebra is a symmetric monoidal functor. -/
theorem isSymMonFunctor_countFunctor : IsSymMonFunctor p (SumFam.proj L) (countFunctor B) :=
  (vertex_mem_fullSubcomplex_iff _).1 B.2.2

/-- The weights of the members times the values of a family, as a map of nerves. -/
def countTensorMap : nerve ModuleFamily.{0} ⊗ nerve (SumFam L) ⟶ nerve (SumFam L) where
  app _ := ↾fun y => Functor.prod' y.1 y.2 ⋙ countTensor
  naturality _ _ _ := rfl

/-- The number of marked points times the value of `B`. -/
def countMap : nerve ModuleFamily.{0} ⊗ E ⟶ nerve (SumFam L) :=
  ((nerve ModuleFamily.{0}) ◁ countFunctor B) ≫ countTensorMap

/-- It lies over the smash product. -/
theorem countMap_comp_proj : countMap B ≫ SumFam.proj L = smashProj moduleEnvelope p := by
  have h := (isSymMonFunctor_countFunctor B).1
  conv_rhs => rw [← h]
  rfl

/-- It is `B` at the module colour. -/
theorem moduleInclusion_comp_countMap : moduleInclusion E ≫ countMap B = countFunctor B := by
  refine NerveOver.hom_ext (SumFam.index L) ?_ fun a => ?_
  · change (moduleInclusion E ≫ countMap B) ≫ SumFam.proj L = countFunctor B ≫ SumFam.proj L
    rw [Category.assoc, countMap_comp_proj, moduleInclusion_comp_smashProj]
    exact (isSymMonFunctor_countFunctor B).1.symm
  · refine ComposableArrows.ext₀ ?_
    let X : SumFam L := ((countFunctor B).app _ a : ComposableArrows (SumFam L) 0).obj 0
    have gen : ∀ (n : ℕ) (y : Fin n → L) (hn : n = X.card),
        (∀ z, y z = X.mem (Fin.cast hn z)) → (⟨n, y⟩ : SumFam L) = X := by
      rintro n y rfl hy
      exact congrArg (SumFam.mk _) (funext hy)
    refine gen _ _ (one_mul _) fun z => ?_
    have hz : (finProdFinEquiv.symm z).2 = Fin.cast (one_mul X.card) z :=
      Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_eq z.2 (one_mul X.card)))
    change ModuleFamily.markedCount ModuleFamily.module.{0} (finProdFinEquiv.symm z).1 •
      X.mem (finProdFinEquiv.symm z).2 = _
    rw [hz, show (finProdFinEquiv.symm z).1 = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _,
      ModuleFamily.markedCount_module, one_nsmul]
    rfl

/-- It sends pairs of coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_countMap (e : (nerve ModuleFamily.{0}) _⦋1⦌) (e' : E _⦋1⦌)
    (he' : IsCoCartesianEdge p e') :
    IsCoCartesianEdge (SumFam.proj L) ((countMap B).app _ (e, e')) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨U, V, g, hg⟩ := ComposableArrows.mk₁_surjective ((countFunctor B).app _ e')
  have hB := (isSymMonFunctor_countFunctor B).2 e' he'
  rw [hg] at hB
  have hval : (countMap B).app (op ⦋1⦌)
      ((ComposableArrows.mk₁ f : (nerve ModuleFamily.{0}) _⦋1⦌), e') =
        ComposableArrows.mk₁ (countTensor.map ((f, g) : (X, U) ⟶ (Y, V))) := by
    change Functor.prod' (ComposableArrows.mk₁ f)
      ((countFunctor B).app _ e' : ComposableArrows (SumFam L) 1) ⋙ _ = _
    rw [hg]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [hval]
  refine (SumFam.isCoCartesianEdge_iff _).2 fun (z : Fin (Y.card * V.card)) => ?_
  obtain ⟨⟨b, b'⟩, rfl⟩ := finProdFinEquiv.surjective z
  refine le_of_le_of_eq ?_ (push_smash f.1.2 g.1 _ _ b b').symm
  change ModuleFamily.markedCount Y (finProdFinEquiv.symm (finProdFinEquiv (b, b'))).1 • _ ≤ _
  rw [Equiv.symm_apply_apply]
  exact (nsmul_le_nsmul_right ((SumFam.isCoCartesianEdge_iff g).1 hB b') _).trans_eq
    (congrArg (· • _) (ModuleFamily.sum_markedCount f b).symm)

/-- The action that is `B` at the module colour and the unit at the algebra colour. -/
def countAction : (algebraActions p (SumFam.proj L) B : SSet.{0}) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ (countMap B),
    ⟨(vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) (countMap_comp_proj B)),
      (vertex_mem_fullSubcomplex_iff _).2 fun e e' _ he' => by
        rw [Equiv.symm_apply_apply]
        exact isCoCartesianEdge_countMap B e e' he'⟩,
    (vertex_mem_fibre_iff _ _ _).2 ((homVertexEquiv E _).symm.injective
      ((congrArg (moduleInclusion E ≫ ·) ((homVertexEquiv _ _).symm_apply_apply _)).trans
        (moduleInclusion_comp_countMap B)))⟩

/-! ### Values of actions -/

/-- The member `n` of the family at a vertex, and zero beyond the family. -/
def sumValue (x : (nerve (SumFam L)) _⦋0⦌) (n : ℕ) : L :=
  let X : SumFam L := (x : ComposableArrows (SumFam L) 0).obj 0
  if h : n < X.card then X.mem ⟨n, h⟩ else 0

/-- Along an edge the target has at least the sums of the source, and no more when the edge is
coCartesian. -/
theorem sumValue_edge {A : SSet.{0}} {π : A ⟶ NFin.{0}} (G : A ⟶ nerve (SumFam L))
    (hG : G ≫ SumFam.proj L = π) (e : A _⦋1⦌) {S T : FinPtd.{0}} (φ : S ⟶ T)
    (hφ : π.app _ e = ComposableArrows.mk₁ φ) (y : Fin T.card) :
    SumFam.push φ (fun x : Fin S.card => sumValue (G.app _ (A.δ 1 e)) x) y ≤
        sumValue (G.app _ (A.δ 0 e)) y ∧
      (IsCoCartesianEdge (SumFam.proj L) (G.app _ e) → sumValue (G.app _ (A.δ 0 e)) y =
        SumFam.push φ (fun x : Fin S.card => sumValue (G.app _ (A.δ 1 e)) x) y) := by
  obtain ⟨P, Q, g, hg⟩ :=
    ComposableArrows.mk₁_surjective (G.app _ e : ComposableArrows (SumFam L) 1)
  have hP : G.app _ (A.δ 1 e) = ComposableArrows.mk₀ P := by
    rw [δ_naturality_apply, hg]
    exact ComposableArrows.ext₀ rfl
  have hQ : G.app _ (A.δ 0 e) = ComposableArrows.mk₀ Q := by
    rw [δ_naturality_apply, hg]
    exact ComposableArrows.ext₀ rfl
  have h : ComposableArrows.mk₁ g ⋙ SumFam.index L = ComposableArrows.mk₁ φ := by
    rw [← hg]
    exact (congrArg (fun ψ => ψ.app _ e) hG).trans hφ
  rw [hP, hQ, hg]
  obtain rfl : FinPtd.of P.card = S :=
    congrArg (fun y : ComposableArrows FinPtd.{0} 1 => y.obj 0) h
  obtain rfl : FinPtd.of Q.card = T :=
    congrArg (fun y : ComposableArrows FinPtd.{0} 1 => y.obj 1) h
  obtain rfl : g.1 = φ := by
    have h' : ComposableArrows.mk₁ ((SumFam.index L).map g) =
        ComposableArrows.mk₁ g ⋙ SumFam.index L :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact ((mk₁_eq_mk₁_iff ((SumFam.index L).map g) φ).1 (h'.trans h)).2.2.trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have hs : (fun x : Fin P.card => sumValue (ComposableArrows.mk₀ P) x) = P.mem :=
    funext fun x => dif_pos x.2
  have ht : sumValue (ComposableArrows.mk₀ Q) y = Q.mem y := dif_pos y.2
  change SumFam.push g.1 (fun x : Fin P.card => sumValue (ComposableArrows.mk₀ P) x) y ≤ _ ∧
    (_ → _ = SumFam.push g.1 (fun x : Fin P.card => sumValue (ComposableArrows.mk₀ P) x) y)
  rw [hs, ht]
  exact ⟨g.2 y, fun hc => le_antisymm ((SumFam.isCoCartesianEdge_iff g).1 hc y) (g.2 y)⟩

variable {B : (FunTensor p (SumFam.proj ℕ) : SSet.{0}) _⦋0⦌}
  (v : (algebraActions p (SumFam.proj ℕ) B : SSet.{0}) _⦋0⦌)

/-- The map of an action. -/
abbrev countActionMap : nerve ModuleFamily.{0} ⊗ E ⟶ nerve (SumFam ℕ) :=
  (homVertexEquiv _ _).symm v.1

/-- An action lies over the smash product. -/
theorem countActionMap_comp_proj :
    countActionMap v ≫ SumFam.proj ℕ = smashProj moduleEnvelope p := by
  refine (homVertexEquiv _ _).injective (Eq.trans ?_ ((vertex_mem_fibre_iff _ _ _).1 v.2.1.1))
  exact congrArg (fun φ => φ) (by
    conv_rhs => rw [← (homVertexEquiv _ _).apply_symm_apply v.1]
    rfl)

variable (s : E _⦋0⦌)

/-- The value of an action at a member and a point of `E`. -/
def countValue (X : ModuleFamily.{0}) (c : Fin X.card) (a : Fin (baseSet p s).card) : ℕ :=
  sumValue ((countActionMap v).app (op ⦋0⦌)
    ((ComposableArrows.mk₀ X : (nerve ModuleFamily.{0}) _⦋0⦌), s)) (finProdFinEquiv (c, a))

/-- Along a morphism of families the values add up to at most those of the target, and exactly
to them where it is coCartesian. -/
theorem countValue_edge {X Y : ModuleFamily.{0}} (f : X ⟶ Y) (b : Fin Y.card)
    (a : Fin (baseSet p s).card) :
    ∑ c, (if f.1.2 c = some b then countValue v s X c a else 0) ≤ countValue v s Y b a ∧
      (InnerFibration p → IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f) →
        countValue v s Y b a = ∑ c, (if f.1.2 c = some b then countValue v s X c a else 0)) := by
  let e : (nerve ModuleFamily.{0} ⊗ E) _⦋1⦌ := (ComposableArrows.mk₁ f, E.σ 0 s)
  have h1 : (nerve ModuleFamily.{0} ⊗ E).δ 1 e =
      ((ComposableArrows.mk₀ X : (nerve ModuleFamily.{0}) _⦋0⦌), s) :=
    Prod.ext (ComposableArrows.ext₀ rfl) (δ_comp_σ_succ_apply (i := 0) s)
  have h0 : (nerve ModuleFamily.{0} ⊗ E).δ 0 e =
      ((ComposableArrows.mk₀ Y : (nerve ModuleFamily.{0}) _⦋0⦌), s) :=
    Prod.ext (ComposableArrows.ext₀ rfl) (δ_comp_σ_self_apply (i := 0) s)
  have hp : (p.app _ (E.σ 0 s) : ComposableArrows FinPtd.{0} 1) =
      ComposableArrows.mk₁ (𝟙 (baseSet p s)) := by
    rw [σ_naturality_apply]
    exact (congrArg ((NFin.{0}).σ 0) ((ComposableArrows.ext₀ rfl :
      (p.app _ s : ComposableArrows FinPtd.{0} 0) = ComposableArrows.mk₀ (baseSet p s)))).trans
        (nerve.σ₀_mk₀_eq _)
  have hidx : (smashProj moduleEnvelope p).app _ e = ComposableArrows.mk₁
      (FinPtd.smash.{0}.map ((f.1.2, 𝟙 (baseSet p s)) :
        (FinPtd.of.{0} X.card, baseSet p s) ⟶ (FinPtd.of.{0} Y.card, baseSet p s))) := by
    change Functor.prod' (ComposableArrows.mk₁ f ⋙ ModuleFamily.indexFunctor)
      (p.app _ (E.σ 0 s)) ⋙ FinPtd.smash = _
    rw [hp]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨hle, heq⟩ := sumValue_edge (countActionMap v) (countActionMap_comp_proj v) e _ hidx
    (finProdFinEquiv (b, a))
  rw [h1, h0] at hle heq
  have hsum : SumFam.push (FinPtd.smash.{0}.map ((f.1.2, 𝟙 (baseSet p s)) :
        (FinPtd.of.{0} X.card, baseSet p s) ⟶ (FinPtd.of.{0} Y.card, baseSet p s)) :
          Fin _ → Option (Fin _))
      (fun x : Fin (X.card * (baseSet p s).card) => sumValue ((countActionMap v).app (op ⦋0⦌)
        ((ComposableArrows.mk₀ X : (nerve ModuleFamily.{0}) _⦋0⦌), s)) x)
      (finProdFinEquiv (b, a)) =
        ∑ c, (if f.1.2 c = some b then countValue v s X c a else 0) := by
    unfold SumFam.push countValue
    change ∑ z : Fin (X.card * (baseSet p s).card), _ = _
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hmap : ∀ a' : Fin (baseSet p s).card, (FinPtd.smash.{0}.map ((f.1.2, 𝟙 (baseSet p s)) :
        (FinPtd.of.{0} X.card, baseSet p s) ⟶ (FinPtd.of.{0} Y.card, baseSet p s)) :
          Fin _ → Option (Fin _)) (finProdFinEquiv (c, a')) =
        (f.1.2 c).map fun d => finProdFinEquiv (d, a') := fun a' => by
      change (f.1.2 (finProdFinEquiv.symm (finProdFinEquiv (c, a'))).1).bind _ = _
      rw [Equiv.symm_apply_apply]
      cases f.1.2 c <;> rfl
    rw [Finset.sum_eq_single a]
    · rw [hmap]
      rcases f.1.2 c with _ | d
      · rfl
      · simp only [Option.map_some, Option.some.injEq]
        split_ifs with h₁ h₂ h₂
        · rfl
        · exact absurd (congrArg Prod.fst
            (finProdFinEquiv.injective (Option.some_injective _ h₁))) h₂
        · exact absurd (congrArg (fun x => some (finProdFinEquiv (x, a))) h₂) h₁
        · rfl
    · intro a' _ ha'
      rw [hmap]
      rcases f.1.2 c with _ | d
      · rfl
      · exact if_neg fun h => ha' (congrArg Prod.snd
          (finProdFinEquiv.injective (Option.some_injective _ h)))
    · exact fun h => absurd (Finset.mem_univ _) h
  unfold countValue at hsum ⊢
  exact ⟨le_of_eq_of_le hsum.symm hle, fun hq he =>
    (heq ((vertex_mem_fullSubcomplex_iff _).1 v.2.1.2 _ _ he (isCoCartesianEdge_σ_zero hq s))).trans
      hsum⟩

/-- At the module colour an action takes the values of `B`. -/
theorem countValue_module (a : Fin (baseSet p s).card) :
    countValue v s ModuleFamily.module (0 : Fin 1) a =
      sumValue ((countFunctor B).app _ s) a := by
  unfold countValue countFunctor
  rw [← (congrArg (homVertexEquiv E _).symm ((vertex_mem_fibre_iff _ _ _).1 v.2.2) :)]
  refine congrArg₂ (fun (z : (nerve ModuleFamily.{0} ⊗ E) _⦋0⦌) (n : ℕ) =>
    sumValue ((countActionMap v).app _ z) n) ?_ ?_
  · exact Prod.ext (ComposableArrows.ext₀ rfl) rfl
  · simp [finProdFinEquiv]

variable (hp : InnerFibration p)
include hp

/-- The values of an action at the algebra colour are zero. -/
theorem countValue_algebra (a : Fin (baseSet p s).card) :
    countValue v s ModuleFamily.algebra (0 : Fin 1) a = 0 := by
  have h1 := (countValue_edge v s ModuleFamily.act (0 : Fin 1) a).1
  have h2 := (countValue_edge v s (ModuleFamily.regroup ModuleFamily.actingPair
    fun _ => (0 : Fin 1)) (0 : Fin 1) a).2 hp (ModuleFamily.isCoCartesianEdge_regroup _ _)
  have hk := (countValue_edge v s (ModuleFamily.keep ModuleFamily.actingPair (1 : Fin 2))
    (0 : Fin 1) a).2 hp (ModuleFamily.isCoCartesianEdge_keep _ _)
  have ht := (countValue_edge v s ModuleFamily.toAlgebra (0 : Fin 1) a).2 hp
    ModuleFamily.isCoCartesianEdge_toAlgebra
  have hm : ModuleFamily.colour ModuleFamily.actingPair.{0} (1 : Fin 2) = ModuleFamily.module :=
    (ModuleFamily.colour_eq_or _ _).resolve_right fun h => by
      have := (congrArg (fun X : ModuleFamily.{0} => X.points.2.Nonempty) h).mp
        ⟨(0 : Fin 1), (Set.mem_singleton _ : (1 : Fin 2) ∈ ({1} : Set (Fin 2)))⟩
      exact this.choose_spec.elim
  have s1 : ∀ F : Fin 2 → ℕ, (∑ c : Fin 2, if (if c = (1 : Fin 2) then some (0 : Fin 1) else none)
      = some (0 : Fin 1) then F c else 0) = F 1 := fun F => by simp
  have s0 : ∀ F : Fin 2 → ℕ, (∑ c : Fin 2, if (if c = (0 : Fin 2) then some (0 : Fin 1) else none)
      = some (0 : Fin 1) then F c else 0) = F 0 := fun F => by simp
  have hk' : countValue v s ModuleFamily.module (0 : Fin 1) a =
      countValue v s ModuleFamily.actingPair (1 : Fin 2) a := by
    refine Eq.trans ?_ (hk.trans (s1 fun c => countValue v s ModuleFamily.actingPair c a))
    congr 1
    exact hm.symm
  have ht' : countValue v s ModuleFamily.algebra (0 : Fin 1) a =
      countValue v s ModuleFamily.actingPair (0 : Fin 2) a :=
    ht.trans (s0 fun c => countValue v s ModuleFamily.actingPair c a)
  have h2' : countValue v s ModuleFamily.algebraModule (0 : Fin 1) a =
      countValue v s ModuleFamily.actingPair (0 : Fin 2) a +
        countValue v s ModuleFamily.actingPair (1 : Fin 2) a :=
    h2.trans ((Finset.sum_congr rfl fun c _ => if_pos rfl).trans
      (Fin.sum_univ_two (fun c : Fin 2 => countValue v s ModuleFamily.actingPair c a)))
  have h1' : countValue v s ModuleFamily.algebraModule (0 : Fin 1) a ≤
      countValue v s ModuleFamily.module (0 : Fin 1) a := by
    refine le_of_eq_of_le ?_ h1
    exact ((Fin.sum_univ_one fun c : Fin 1 =>
      if (some (0 : Fin 1) : Option (Fin 1)) = some (0 : Fin 1) then
        countValue v s ModuleFamily.algebraModule c a else 0).trans (if_pos rfl)).symm
  omega

/-- An action takes at a member the number of its marked points times the value of `B`. -/
theorem countValue_eq (X : ModuleFamily.{0}) (c : Fin X.card) (a : Fin (baseSet p s).card) :
    countValue v s X c a =
      ModuleFamily.markedCount X c * sumValue ((countFunctor B).app _ s) a := by
  classical
  refine ((countValue_edge v s (ModuleFamily.regroup (ModuleFamily.singles X) X.index) c a).2 hp
    (ModuleFamily.isCoCartesianEdge_regroup _ _)).trans ?_
  have hone : ∀ i : Fin X.points.1, countValue v s (ModuleFamily.singles X) i a =
      if i ∈ X.points.2 then sumValue ((countFunctor B).app _ s) a else 0 := fun i => by
    have hi := (countValue_edge v s (ModuleFamily.keep X i) (0 : Fin 1) a).2 hp
      (ModuleFamily.isCoCartesianEdge_keep X i)
    refine Eq.trans (b := countValue v s (ModuleFamily.colour X i) (0 : Fin 1) a) ?_ ?_
    · rw [hi]
      have si : ∀ F : Fin X.points.1 → ℕ, (∑ k, if (if k = i then some (0 : Fin 1) else none) =
          some (0 : Fin 1) then F k else 0) = F i := fun F => by simp
      exact (si fun k => countValue v s (ModuleFamily.singles X) k a).symm.trans
        (Finset.sum_congr rfl fun k _ => if_congr Iff.rfl rfl rfl)
    · by_cases h : i ∈ X.points.2
      · rw [if_pos h, ← countValue_module v s a]
        have e : ModuleFamily.colour X i = ModuleFamily.module :=
          (ModuleFamily.colour_eq_or X i).resolve_right fun e =>
            ((congrArg (fun X : ModuleFamily.{0} => X.points.2.Nonempty) e).mp
              ⟨(0 : Fin 1), h⟩).choose_spec.elim
        congr 1
      · rw [if_neg h]
        refine Eq.trans ?_ (countValue_algebra v s hp a)
        have e : ModuleFamily.colour X i = ModuleFamily.algebra :=
          (ModuleFamily.colour_eq_or X i).resolve_left fun e => by
            obtain ⟨j, hj⟩ := (congrArg (fun X : ModuleFamily.{0} => X.points.2.Nonempty) e).mpr
              ⟨(0 : Fin 1), Set.mem_univ _⟩
            exact h hj
        congr 1
  rw [ModuleFamily.markedCount_eq, Finset.card_eq_sum_ones, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun (i : Fin X.points.1) _ => ?_
  change (if some (X.index i) = some c then countValue v s (ModuleFamily.singles X) i a else 0) = _
  simp only [hone, Option.some.injEq]
  split_ifs <;> simp_all

/-- Every action is the counting one. -/
theorem eq_countAction : v = countAction B := by
  refine Subtype.ext ((homVertexEquiv _ _).symm.injective
    (NerveOver.hom_ext (SumFam.index ℕ) ?_ ?_))
  · exact (countActionMap_comp_proj v).trans (countActionMap_comp_proj (countAction B)).symm
  rintro ⟨x, t⟩
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  refine ComposableArrows.ext₀ ?_
  have hcard : ∀ w : (algebraActions p (SumFam.proj ℕ) B : SSet.{0}) _⦋0⦌,
      (((countActionMap w).app (op ⦋0⦌) ((ComposableArrows.mk₀ X : (nerve ModuleFamily.{0}) _⦋0⦌),
        t) : ComposableArrows (SumFam ℕ) 0).obj 0).card = X.card * (baseSet p t).card := fun w =>
    congrArg (fun y : ComposableArrows FinPtd.{0} 0 => (y.obj 0).card)
      (congrArg (fun φ => φ.app (op ⦋0⦌)
        ((ComposableArrows.mk₀ X : (nerve ModuleFamily.{0}) _⦋0⦌), t))
        (countActionMap_comp_proj w))
  have gen : ∀ {m : ℕ} (P Q : SumFam ℕ) (hP : P.card = m) (hQ : Q.card = m),
      (∀ j : Fin m, sumValue (ComposableArrows.mk₀ P) j = sumValue (ComposableArrows.mk₀ Q) j) →
      P = Q := by
    rintro m ⟨k, x⟩ ⟨_, y⟩ rfl rfl h
    exact congrArg (SumFam.mk _) (funext fun j =>
      (dif_pos j.2).symm.trans ((h j).trans (dif_pos j.2)))
  refine gen _ _ (hcard v) (hcard (countAction B)) fun j => ?_
  obtain ⟨⟨c, a⟩, rfl⟩ := finProdFinEquiv.surjective j
  exact (countValue_eq v t hp X c a).trans (countValue_eq (countAction B) t hp X c a).symm

omit hp v

variable (B)

/-- The counting action is the centre of `B`. -/
theorem isCentre_countAction (hp : InnerFibration p) :
    IsCentre p (SumFam.proj ℕ) B (countAction B) :=
  NerveOver.isHomTerminal_of_forall_eq (SumFam.index ℕ) (inf_le_left.trans inf_le_left)
    (countAction B) fun v => eq_countAction v hp

end ChainFactorization
