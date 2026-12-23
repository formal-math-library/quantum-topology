import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.StrSimplexPart
import Canon.Lemmas.HigherCat.LaxArrowOrdered
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete
import Canon.Lemmas.Tangle.Higher.EmptyFibre

/-!
# The theory that records where the labels in an open and closed set occur

For an open and closed subset `U` of `X`, structured bordisms cut along two directions are sent to
the truth values that say which of their pieces have no label in `U`.  This is a symmetric monoidal
functor to the 2-category of the unit and the object `Z` with `Z ⊗ Z = Z`, which is complete: the
value of a glued piece and of two pieces side by side is the conjunction of their values.

## Main definitions

* `HigherBord.labelTrans hU`: the map of `Γ`-objects.

## Main results

* `HigherBord.PBordSimplex.M_eq_empty_of_spatial`: a family of bordisms with one empty pullback
  is empty.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat

noncomputable section

open Classical in
/-- An entry of a product of diagrams is `true` exactly when all entries are. -/
theorem HigherCat.ZeroLineSquare.prod_val {ι : Type} (s : Finset ι) {i j : ℕ}
    (f : ι → ZeroLineSquare i j) (a b : Fin (i + 1)) (u v : Fin (j + 1)) :
    (∏ x ∈ s, f x).val a b u v = decide (∀ x ∈ s, (f x).val a b u v = true) := by
  induction s using Finset.induction_on with
  | empty => simp [ZeroLineSquare.one_val]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, ZeroLineSquare.mul_val, ih]
    simp [Bool.decide_and]

namespace HigherBord

section Families

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- A family of embedded bordisms is empty if one of its pullbacks along maps of vertex sets is.
A point over an interval of a direction spreads over that interval and the later directions; without
such points the family is compact over compact sets of parameters. -/
theorem PBordSimplex.M_eq_empty_of_spatial (σ : PBordSimplex r n d k l)
    (f : Fin (m + 1) → Fin (l + 1)) (h : (σ.spatial f).M = ∅) : σ.M = ∅ := by
  have key : ∀ i : Fin d, ∀ σ : PBordSimplex r n d k l, (σ.spatial f).M = ∅ → ∀ x ∈ σ.M,
      (σ.I i).b 0 x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).a (Fin.last (k i)) x.2.2 := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      intro σ h x hx
      have single : ∀ j : Fin (k i + 1),
          ¬ ((σ.I i).a j x.2.2 < x.2.1 i ∧ x.2.1 i < (σ.I i).b j x.2.2) := by
        intro j hj
        let g : ∀ t, Fin (k t + 1) →o Fin (k t + 1) :=
          Function.update (fun _ => OrderHom.id) i (OrderHom.const _ j)
        have hg : g i = OrderHom.const _ j := Function.update_self _ _ _
        have hempty : ((σ.reindex g).spatial f).M = ∅ :=
          Set.eq_empty_of_forall_notMem fun y hy => (h ▸ (show y ∈ (σ.spatial f).M from hy.1) :
            y ∈ (∅ : Set (Total r d m)))
        have hxg : x ∈ (σ.reindex g).M := by
          refine ⟨hx, fun t => ?_⟩
          change (σ.I t).a (g t 0) x.2.2 < x.2.1 t ∧ x.2.1 t < (σ.I t).b (g t (Fin.last _)) x.2.2
          by_cases ht : t = i
          · subst ht
            rw [hg]
            exact hj
          · rw [show g t = OrderHom.id from Function.update_of_ne ht _ _]
            exact σ.subset_box x hx t
        have := (σ.reindex g).eq_empty_of_spatial_eq_empty i (fun y hy => ⟨0, ?_⟩)
          (fun y hy i' hi' => ih i' hi' _ hempty y hy) f hempty
        · exact (this ▸ hxg : x ∈ (∅ : Set (Total r d l)))
        · have hb := hy.2 i
          change (σ.I i).a (g i 0) y.2.2 < y.2.1 i ∧
            y.2.1 i < (σ.I i).b (g i (Fin.last _)) y.2.2 at hb
          change (σ.I i).a (g i 0) y.2.2 ≤ y.2.1 i ∧ y.2.1 i ≤ (σ.I i).b (g i 0) y.2.2
          rw [hg] at hb ⊢
          exact ⟨hb.1.le, hb.2.le⟩
      have hb := σ.subset_box x hx i
      exact ⟨not_lt.1 fun hlt => single 0 ⟨hb.1, hlt⟩,
        not_lt.1 fun hlt => single (Fin.last _) ⟨hlt, hb.2⟩⟩
  refine σ.M_eq_empty_of_forall_ne_of_between (fun x hx i => key i σ h x hx)
    (ExtSimplex.map f (ExtSimplex.vertex 0)) fun x hx hxs => ?_
  have hmem : ((x.1, x.2.1, ExtSimplex.vertex 0) : Total r d m) ∈ (σ.spatial f).M := by
    change ((x.1, x.2.1, ExtSimplex.map f (ExtSimplex.vertex 0)) : Total r d l) ∈ σ.M
    rw [← hxs]
    exact hx
  exact (h ▸ hmem : _ ∈ (∅ : Set (Total r d m)))

end Families

/-! ### Labels over given intervals -/

section Labels

variable {X F : Type} {E : X → Type} {d l : ℕ} {U : Set X} {k : Fin d → ℕ}
  {I : ∀ x, IntSimplex (k x) l} {lo lo' hi hi' : ∀ x, Fin (k x + 1)}

/-- A set of points of the graph space has a label in `U` over the intervals `lo x` to `hi x` of
each direction `x`. -/
def HasLabelBetween (I : ∀ x, IntSimplex (k x) l) (U : Set X) (lo hi : ∀ x, Fin (k x + 1))
    (G : Set (GraphInf F E d l)) : Prop :=
  ∃ z ∈ G, z.2.proj ∈ U ∧
    ∀ x, (I x).a (lo x) z.1.1.2.2 < z.1.1.2.1 x ∧ z.1.1.2.1 x < (I x).b (hi x) z.1.1.2.2

/-- A label over given intervals is a label over intervals that contain them. -/
theorem HasLabelBetween.mono {G : Set (GraphInf F E d l)} (hlo : ∀ x, lo' x ≤ lo x)
    (hhi : ∀ x, hi x ≤ hi' x) (h : HasLabelBetween I U lo hi G) : HasLabelBetween I U lo' hi' G :=
  let ⟨z, hz, hzU, hbox⟩ := h
  ⟨z, hz, hzU, fun x => ⟨((I x).a_mono _ _ (hlo x) _).trans_lt (hbox x).1,
    (hbox x).2.trans_le ((I x).b_mono _ _ (hhi x) _)⟩⟩

/-- A cut in the direction `i` covers the piece between two cuts by two pieces. -/
theorem hasLabelBetween_split (G : Set (GraphInf F E d l)) (i : Fin d) (hi₁ : lo i ≤ lo' i)
    (hi₂ : hi' i ≤ hi i) (h : lo' i = hi' i) (hlo : ∀ x, x ≠ i → lo' x = lo x)
    (hhi : ∀ x, x ≠ i → hi' x = hi x) :
    HasLabelBetween I U lo hi G ↔ HasLabelBetween I U lo hi' G ∨ HasLabelBetween I U lo' hi G := by
  constructor
  · rintro ⟨z, hz, hzU, hbox⟩
    by_cases hb : z.1.1.2.1 i < (I i).b (hi' i) z.1.1.2.2
    · refine Or.inl ⟨z, hz, hzU, fun x => ⟨(hbox x).1, ?_⟩⟩
      by_cases hx : x = i
      · exact hx ▸ hb
      · exact hhi x hx ▸ (hbox x).2
    · refine Or.inr ⟨z, hz, hzU, fun x => ⟨?_, (hbox x).2⟩⟩
      by_cases hx : x = i
      · subst hx
        exact h ▸ ((I x).lt _ _).trans_le (not_lt.1 hb)
      · exact hlo x hx ▸ (hbox x).1
  · rintro (h' | h')
    · refine h'.mono (fun _ => le_rfl) fun x => ?_
      by_cases hx : x = i
      · exact hx ▸ hi₂
      · exact (hhi x hx).le
    · refine h'.mono (fun x => ?_) fun _ => le_rfl
      by_cases hx : x = i
      · exact hx ▸ hi₁
      · exact (hlo x hx).ge

end Labels

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {r n d l l' m m' : ℕ} {U : Set X}

section Tuples

variable {k k' : Fin d → ℕ}

/-- The selection of the intervals `lo x` and `hi x` of each direction `x`. -/
def selectEnds {lo hi : ∀ x, Fin (k x + 1)} (h : ∀ x, lo x ≤ hi x) (x : Fin d) :
    Fin (1 + 1) →o Fin (k x + 1) :=
  ⟨![lo x, hi x], Fin.monotone_iff_le_succ.2 fun t => by fin_cases t; exact h x⟩

/-- The graph of a family has a label in `U` over given intervals exactly when the part with
labels in `U`, cut down to the box of these intervals, is not empty. -/
theorem StrSimplex.hasLabelBetween_iff (σ : StrSimplex F E r n d k l) (hU : IsClopen U)
    {lo hi : ∀ x, Fin (k x + 1)} (h : ∀ x, lo x ≤ hi x) :
    HasLabelBetween σ.I U lo hi σ.graphInf ↔
      ((σ.labelPart hU).reindex (selectEnds h)).M.Nonempty := by
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, hzU, hbox⟩
    exact ⟨q.1.1, ⟨q.2.1, hzU⟩, hbox⟩
  · rintro ⟨x, ⟨hx, hxU⟩, hbox⟩
    exact ⟨_, ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩, hxU, hbox⟩

namespace StableStrTuple

/-- Having a label over selected intervals is having a label over these intervals. -/
theorem hasLabelBetween_reindex_iff (p : StableStrTuple F E n d m k l)
    (g : ∀ x, Fin (k' x + 1) →o Fin (k x + 1)) (β : Fin m) (lo hi : ∀ x, Fin (k' x + 1)) :
    HasLabelBetween (p.reindex g).1.1 U lo hi ((p.reindex g).1.2 β) ↔
      HasLabelBetween p.1.1 U (fun x => g x (lo x)) (fun x => g x (hi x)) (p.1.2 β) := by
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨z, hz.1, h⟩
  · rintro ⟨z, hz, hzU, hbox⟩
    exact ⟨z, ⟨hz, fun x => ⟨((p.1.1 x).a_mono _ _ ((g x).monotone (Fin.zero_le _)) _).trans_lt
      (hbox x).1, (hbox x).2.trans_le
        ((p.1.1 x).b_mono _ _ ((g x).monotone (Fin.le_last _)) _)⟩⟩, hzU, hbox⟩

/-- A union of entries has a label over given intervals exactly when one of the entries has. -/
theorem hasLabelBetween_gamma_iff (p : StableStrTuple F E n d m k l)
    (f : Fin (m + 1) → Fin (m' + 1)) (β : Fin m') (lo hi : ∀ x, Fin (k x + 1)) :
    HasLabelBetween (p.gamma f).1.1 U lo hi ((p.gamma f).1.2 β) ↔
      ∃ β', f β'.succ = β.succ ∧ HasLabelBetween p.1.1 U lo hi (p.1.2 β') := by
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨β', hf, hz⟩ := Set.mem_iUnion₂.1 hz
    exact ⟨β', hf, z, hz, h⟩
  · rintro ⟨β', hf, z, hz, h⟩
    exact ⟨z, Set.mem_iUnion₂.2 ⟨_, hf, hz⟩, h⟩

/-- Having a label over given intervals does not depend on the parameter. -/
theorem hasLabelBetween_spatial_iff (p : StableStrTuple F E n d m k l) (hU : IsClopen U)
    {lo hi : ∀ x, Fin (k x + 1)} (h : ∀ x, lo x ≤ hi x) (β : Fin m)
    (f : Fin (l' + 1) → Fin (l + 1)) :
    HasLabelBetween (p.spatial f).1.1 U lo hi ((p.spatial f).1.2 β) ↔
      HasLabelBetween p.1.1 U lo hi (p.1.2 β) := by
  constructor
  · rintro ⟨z, hz, hzU, hbox⟩
    exact ⟨GraphInf.map f z, hz, hzU, hbox⟩
  · intro ho
    obtain ⟨⟨r, hr⟩, -⟩ := p.2
    obtain ⟨σ, hI, hG⟩ := hr β
    rw [← hI, ← hG, σ.hasLabelBetween_iff hU h] at ho
    have hne : (((σ.labelPart hU).reindex (selectEnds h)).spatial f).M.Nonempty := by
      rw [Set.nonempty_iff_ne_empty] at ho ⊢
      exact fun he => ho (PBordSimplex.M_eq_empty_of_spatial _ f he)
    obtain ⟨y, ⟨hy, hyU⟩, hbox⟩ := hne
    change HasLabelBetween (fun x => (p.1.1 x).spatial f) U lo hi (GraphInf.map f ⁻¹' p.1.2 β)
    rw [← hG, ← σ.graphInf_spatial f, ← hI]
    exact ⟨_, ⟨⟨(y, 0), hy, Submodule.zero_mem _⟩, rfl⟩, hyU, hbox⟩

/-- Over a single interval of the first direction there is a label over all intervals of the other
directions or over none. -/
theorem hasLabelBetween_of_single {k : Fin (d + 1) → ℕ} (p : StableStrTuple F E n (d + 1) m k l)
    (hU : IsClopen U) {lo hi lo' hi' : ∀ x, Fin (k x + 1)} (h : ∀ x, lo' x ≤ hi' x)
    (h0 : hi 0 = lo 0) (h1 : lo' 0 = lo 0) (h2 : hi' 0 = lo 0) (β : Fin m)
    (ho : HasLabelBetween p.1.1 U lo hi (p.1.2 β)) :
    HasLabelBetween p.1.1 U lo' hi' (p.1.2 β) := by
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  obtain ⟨σ, hI, hG⟩ := hr β
  rw [← hI, ← hG] at ho ⊢
  obtain ⟨_, ⟨q, rfl⟩, hqU, hbox⟩ := ho
  let g : ∀ t, Fin (k t + 1) →o Fin (k t + 1) :=
    Function.update (fun _ => OrderHom.id) 0 (OrderHom.const _ (lo 0))
  have hg : g 0 = OrderHom.const _ (lo 0) := Function.update_self _ _ _
  have hg' : ∀ t, t ≠ 0 → g t = OrderHom.id := fun t ht => Function.update_of_ne ht _ _
  let τ := (σ.labelPart hU).reindex g
  have hbox_iff : ∀ w : (Fin (d + 1) → ℝ) × ExtSimplex l, w ∈ boxFamily τ.I ↔
      ∀ t, (σ.I t).a (g t 0) w.2 < w.1 t ∧ w.1 t < (σ.I t).b (g t (Fin.last _)) w.2 :=
    fun _ => Iff.rfl
  have hqτ : q.1.1 ∈ τ.M := by
    refine ⟨⟨q.2.1, hqU⟩, (hbox_iff _).2 fun t => ?_⟩
    by_cases ht : t = 0
    · subst ht
      rw [hg]
      exact ⟨(hbox 0).1, h0 ▸ (hbox 0).2⟩
    · rw [hg' t ht]
      exact σ.subset_box _ q.2.1 t
  have hmem : ∀ x ∈ τ.M, ∃ j, (τ.I 0).a j x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (τ.I 0).b j x.2.2 := by
    refine fun x hx => ⟨0, ?_⟩
    have hb := (hbox_iff _).1 hx.2 0
    change (σ.I 0).a (g 0 0) x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (σ.I 0).b (g 0 0) x.2.2
    rw [hg] at hb ⊢
    exact ⟨hb.1.le, hb.2.le⟩
  rcases τ.eq_empty_or_image_upperCoords_eq 0 hmem
      (fun _ _ i' hi' => absurd hi' (Fin.not_lt_zero _)) with he | he
  · exact absurd hqτ (he ▸ Set.notMem_empty _)
  · let s := q.1.1.2.2
    let t : Fin (d + 1) → ℝ := fun x => ((σ.I x).a (lo' x) s + (σ.I x).b (hi' x) s) / 2
    have hlt : ∀ x, (σ.I x).a (lo' x) s < t x ∧ t x < (σ.I x).b (hi' x) s := fun x => by
      have := ((σ.I x).lt (lo' x) s).trans_le ((σ.I x).b_mono _ _ (h x) s)
      constructor <;> simp only [t] <;> linarith
    have ht : ((t, s) : (Fin (d + 1) → ℝ) × ExtSimplex l) ∈ boxFamily τ.I := by
      refine (hbox_iff _).2 fun x => ?_
      by_cases hx : x = 0
      · subst hx
        rw [hg]
        exact ⟨h1 ▸ (hlt 0).1, h2 ▸ (hlt 0).2⟩
      · rw [hg' x hx]
        exact ⟨((σ.I x).a_mono _ _ (Fin.zero_le _) s).trans_lt (hlt x).1,
          (hlt x).2.trans_le ((σ.I x).b_mono _ _ (Fin.le_last _) s)⟩
    obtain ⟨y, ⟨⟨hy, hyU⟩, -⟩, hye⟩ := he ▸ Set.mem_image_of_mem (upperCoords 0) ht
    have hys : y.2.2 = s := (congrArg Prod.snd hye :)
    have hyt : ∀ x, y.2.1 x = t x := fun x => congrFun (congrArg Prod.fst hye) ⟨x, Fin.zero_le _⟩
    refine ⟨_, ⟨⟨(y, 0), hy, Submodule.zero_mem _⟩, rfl⟩, hyU, fun x => ?_⟩
    change (σ.I x).a (lo' x) y.2.2 < y.2.1 x ∧ y.2.1 x < (σ.I x).b (hi' x) y.2.2
    rw [hys, hyt]
    exact hlt x

end StableStrTuple

end Tuples

/-! ### The theory -/

section Theory

variable {k k' : Fin (1 + 1) → ℕ}

/-- An interval of the first direction and one of the second. -/
def intervalPair (a : Fin (k 0 + 1)) (u : Fin (k 1 + 1)) (x : Fin (1 + 1)) : Fin (k x + 1) :=
  Fin.cons (α := fun x => Fin (k x + 1)) a (Fin.cons u finZeroElim) x

/-- Pairs of intervals are ordered in each direction. -/
theorem intervalPair_le {a b : Fin (k 0 + 1)} {u v : Fin (k 1 + 1)} (hab : a ≤ b) (huv : u ≤ v) :
    ∀ x, intervalPair a u x ≤ intervalPair b v x :=
  Fin.forall_fin_two.2 ⟨hab, huv⟩

open Classical in
/-- The diagram of truth values of the pieces of an entry that have no label in `U`. -/
def StableStrTuple.labelSquare (p : StableStrTuple F E n (1 + 1) m k l) (hU : IsClopen U)
    (β : Fin m) : ZeroLineSquare (k 0) (k 1) where
  val a b u v := decide (¬ HasLabelBetween p.1.1 U (intervalPair (a ⊓ b) (u ⊓ v))
    (intervalPair (a ⊔ b) (u ⊔ v)) (p.1.2 β))
  symm₁ a b u v := by rw [inf_comm a b, sup_comm a b]
  symm₂ a b u v := by rw [inf_comm u v, sup_comm u v]
  and₁ a b c u v hab hbc := by
    simp only [inf_eq_left.2 hab, inf_eq_left.2 hbc, inf_eq_left.2 (hab.trans hbc),
      sup_eq_right.2 hab, sup_eq_right.2 hbc, sup_eq_right.2 (hab.trans hbc), ← Bool.decide_and,
      ← not_or, decide_eq_decide, not_iff_not]
    refine Iff.symm ?_
    exact hasLabelBetween_split _ 0 hab hbc rfl (Fin.forall_fin_two.2 ⟨fun h => absurd rfl h,
      fun _ => rfl⟩) (Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩)
  and₂ a b u v w huv hvw := by
    simp only [inf_eq_left.2 huv, inf_eq_left.2 hvw, inf_eq_left.2 (huv.trans hvw),
      sup_eq_right.2 huv, sup_eq_right.2 hvw, sup_eq_right.2 (huv.trans hvw), ← Bool.decide_and,
      ← not_or, decide_eq_decide, not_iff_not]
    refine Iff.symm ?_
    exact hasLabelBetween_split _ 1 huv hvw rfl (Fin.forall_fin_two.2 ⟨fun _ => rfl,
      fun h => absurd rfl h⟩) (Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => absurd rfl h⟩)
  glob a u v := by
    have key : ∀ u v u' v', u' ≤ v' →
        HasLabelBetween p.1.1 U (intervalPair a u) (intervalPair a v) (p.1.2 β) →
          HasLabelBetween p.1.1 U (intervalPair a u') (intervalPair a v') (p.1.2 β) :=
      fun u v _ _ h => p.hasLabelBetween_of_single (lo := intervalPair a u)
        (hi := intervalPair a v) hU (intervalPair_le le_rfl h) rfl rfl rfl β
    simp only [inf_idem, sup_idem, decide_eq_decide, not_iff_not]
    exact ⟨key _ _ _ _ le_rfl, key _ _ _ _ inf_le_sup⟩

namespace StableStrTuple

/-- A piece has the truth value `true` exactly when it has no label in `U`. -/
theorem labelSquare_val_eq_true_iff (p : StableStrTuple F E n (1 + 1) m k l) (hU : IsClopen U)
    (β : Fin m) {a b : Fin (k 0 + 1)} {u v : Fin (k 1 + 1)} (hab : a ≤ b) (huv : u ≤ v) :
    (p.labelSquare hU β).val a b u v = true ↔
      ¬ HasLabelBetween p.1.1 U (intervalPair a u) (intervalPair b v) (p.1.2 β) := by
  classical
  refine decide_eq_true_iff.trans ?_
  rw [inf_eq_left.2 hab, inf_eq_left.2 huv, sup_eq_right.2 hab, sup_eq_right.2 huv]

/-- The truth values do not depend on the parameter. -/
theorem labelSquare_spatial (p : StableStrTuple F E n (1 + 1) m k l) (hU : IsClopen U) (β : Fin m)
    (f : Fin (l' + 1) → Fin (l + 1)) : (p.spatial f).labelSquare hU β = p.labelSquare hU β :=
  ZeroLineSquare.ext (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    decide_eq_decide.2 (not_congr (p.hasLabelBetween_spatial_iff hU
      (intervalPair_le inf_le_sup inf_le_sup) β f)))

/-- The truth values over selected intervals. -/
theorem labelSquare_reindex (p : StableStrTuple F E n (1 + 1) m k l) (hU : IsClopen U) (β : Fin m)
    (g : ∀ x, Fin (k' x + 1) →o Fin (k x + 1)) :
    (p.reindex g).labelSquare hU β =
      ZeroLineSquare.reindex (g 0) (g 1) (p.labelSquare hU β) := by
  refine ZeroLineSquare.ext (funext fun a => funext fun b => funext fun u => funext fun v =>
    decide_eq_decide.2 (not_congr ((p.hasLabelBetween_reindex_iff g β _ _).trans (iff_of_eq ?_))))
  refine congrArg₂ (fun lo hi => HasLabelBetween p.1.1 U lo hi (p.1.2 β)) (funext ?_) (funext ?_)
  · exact Fin.forall_fin_two.2 ⟨(g 0).monotone.map_inf a b, (g 1).monotone.map_inf u v⟩
  · exact Fin.forall_fin_two.2 ⟨(g 0).monotone.map_sup a b, (g 1).monotone.map_sup u v⟩

/-- The truth values of a union of entries are the products of theirs. -/
theorem labelSquare_gamma (p : StableStrTuple F E n (1 + 1) m k l) (hU : IsClopen U)
    (f : Fin (m + 1) → Fin (m' + 1)) (β : Fin m') :
    (p.gamma f).labelSquare hU β =
      ∏ β', if f β'.succ = β.succ then p.labelSquare hU β' else 1 := by
  classical
  refine ZeroLineSquare.ext (funext fun a => funext fun b => funext fun u => funext fun v => ?_)
  rw [ZeroLineSquare.prod_val]
  refine decide_eq_decide.2 ((not_congr (p.hasLabelBetween_gamma_iff f β _ _)).trans ?_)
  simp only [not_exists, not_and, Finset.mem_univ, true_implies]
  refine forall_congr' fun β' => ?_
  by_cases h : f β'.succ = β.succ
  · rw [if_pos h]
    exact (forall_prop_of_true h).trans decide_eq_true_iff.symm
  · rw [if_neg h]
    exact iff_of_true (fun h' => absurd h' h) rfl

end StableStrTuple

variable (F E n) in
/-- Recording where the labels in `U` occur, as a map of `Γ`-objects. -/
def labelTrans (hU : IsClopen U) : PBordStrGamma F E n (1 + 1) ⟶ zeroSquareGamma where
  app m :=
    { app := fun K =>
        { app := fun L => ↾fun p : StableStrTuple F E n (1 + 1) m (fun i => (K.unop i).len)
            L.unop.len => MonoidChain.ofTuple (p.labelSquare hU)
          naturality := fun L L' e => by
            ext p
            exact congrArg MonoidChain.ofTuple
              (funext fun β => p.labelSquare_spatial hU β e.unop.toOrderHom) }
      naturality := fun K K' g => by
        ext L p
        refine MonoidChain.ext_steps fun β => (MonoidChain.ofTuple_step _ β).trans ?_
        exact (StableStrTuple.labelSquare_reindex p hU β fun i => (g.unop i).toOrderHom).trans
          (congrArg (ZeroLineSquare.reindex (g.unop 0).toOrderHom (g.unop 1).toOrderHom)
            (MonoidChain.ofTuple_step _ β).symm) }
  naturality m m' f := by
    ext K L p
    refine MonoidChain.ext_steps fun β => (MonoidChain.ofTuple_step _ β).trans ?_
    refine (StableStrTuple.labelSquare_gamma p hU f.hom.toFun β).trans
      (Eq.trans ?_ (MonoidChain.push_step _ _ β).symm)
    exact Finset.prod_congr rfl fun β' _ =>
      congrArg (fun s => if f.hom.toFun β'.succ = β.succ then s else 1)
        (MonoidChain.ofTuple_step _ β').symm

end Theory

end HigherBord
