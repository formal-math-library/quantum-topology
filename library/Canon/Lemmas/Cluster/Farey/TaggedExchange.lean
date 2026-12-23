/-
The exchange relation of a flip of tagged arcs on a Farey set.
-/
import Canon.Lemmas.Cluster.Farey.TaggedVariable
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# The exchange relation of a tagged flip

Write tagged arcs as a triangulation with the tags changed at some punctures.  The variable of a
side of a square is then the product of the variables of the labels for which it stands, and the
Plücker relation in the square of a flip becomes the exchange relation with the matrix of the
triangulation, whether the old diagonal, the new one, or a side is a loop.

* `Cluster.Farey.CuspModel.exchange_relation`.
-/

open Set FareySet FareySet.IdealTriangulation MarkedSurface ClusterAlgebra

namespace Cluster.Farey.CuspModel

variable {D L : Type*} [Field L] {H : Chart D L} {G C κ₀ : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [IsFareyAction G C] {label : Sym2 C → Option κ₀} {π : C × C × C → D}
  {M : CuspModel H G label π} [Finite D] {P F : Type*} [CoefficientSemifield P] [Field F]
  {E : H.Evaluation P F}
  {S X ι : Type*} [TopologicalSpace S] [TopologicalSpace X] [MulAction G X]
  [SimplyConnectedSpace X] {p : X → S} {cusp : C → Filter X}
  {T V V' : FareySet.IdealTriangulation G p cusp ι} {hι : T.HasEnoughEdges}
  {κ : Type*} {Y : κ → ArcOrbit C G} {σ : Set (CuspOrbit C G)} {x : κ → F} {e : κ ↪ ι}

omit [Finite D] in
/-- A side whose arc is enclosed has the same edge as one of its neighbours in each face. -/
theorem label_eq_or_of_enclosed {v a b : C} {j l : κ} {o : CuspOrbit C G} (hV : V.ArcsAt Y e)
    (hc : IdealTriangulation.IsCorner V.label v a b) (hj : V.label s(v, a) = some (e j))
    (hl : IsLoopAround (Y l) (Y j) o) :
    V.label s(a, b) = V.label s(v, a) ∨ V.label s(b, v) = V.label s(v, a) := by
  have hmem : Y l ∈ V.arcs := hV.arcs_eq ▸ mem_range_self l
  rcases sides_of_isLoopAround hl hmem (hV.label_eq_iff.1 hj) hc with ⟨-, h, -⟩ | ⟨-, h, -⟩
  · exact Or.inr (hj ▸ hV.label_eq_iff.2 h)
  · exact Or.inl (hj ▸ hV.label_eq_iff.2 h)

variable [Fintype κ] [DecidableEq ι]

open Classical in
/-- The variable of an edge that no loop encloses is the product of the variables of the labels
for which it stands. -/
theorem pairVar_eq_prod (hR : M.ExchangeRules E) (hinj : Function.Injective Y)
    (hY : (T.arcSystem hι).IsTriangulation (range Y)) (hV : V.ArcsAt Y e)
    (hx : ∀ i, x i = M.taggedVar E (((T.arcSystem hι).tag (Y i)).toggle σ)) {ρ : κ → κ}
    (hρ : ∀ i, (ρ i = i ∧ ∀ l o, ¬ IsLoopAround (Y l) (Y i) o) ∨
      ∃ o, IsLoopAround (Y (ρ i)) (Y i) o)
    {t : Sym2 C} (ht : V.IsEdge t)
    (hne : ∀ j l o, V.label t = some (e j) → ¬ IsLoopAround (Y l) (Y j) o) :
    M.pairVar E σ t = ∏ i, x i ^ (if V.label t = some (e (ρ i)) then 1 else 0) := by
  obtain ⟨j₀, hj₀⟩ := V.isEdge_iff_exists.1 ht
  have hd : ¬ t.IsDiag := (V.isSimplePair_of_isEdge ht).1
  by_cases hin : IsInnerPair t
  swap
  · rw [hR.pairVar_boundary σ hd hin, eq_comm]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [if_neg fun h => hin ((V.isInnerPair_iff h).2 (hV.isInnerEdge _)), pow_zero]
  obtain ⟨j, rfl⟩ := hV.2 j₀ ((V.isInnerPair_iff hj₀).1 hin)
  have harc : M.pairVar E σ t = M.arcVar E σ (Y j) :=
    (M.arcVar_eq E σ (hV.label_eq_iff.1 hj₀)).symm
  simp only [hj₀, Option.some.injEq, e.injective.eq_iff, harc]
  have hρj : ρ j = j := by
    rcases hρ j with ⟨h, -⟩ | ⟨o, h⟩
    · exact h
    · exact absurd h (hne j _ o hj₀)
  by_cases hloop : ∃ a o, IsLoopAround (Y j) (Y a) o
  · obtain ⟨a, o, hl⟩ := hloop
    have haj : a ≠ j := fun h =>
      ArcSystem.ne_of_isLoop (S := T.arcSystem hι) hl (congrArg Y h.symm)
    have hρa : ρ a = j := by
      rcases hρ a with ⟨-, h⟩ | ⟨o', h⟩
      · exact absurd hl (h j o)
      · exact hinj (T.eq_of_isLoopAround_isLoopAround hι hY (mem_range_self _) (mem_range_self _)
          h hl)
    rw [Finset.prod_eq_mul j a haj.symm ?_ (by simp) (by simp), if_pos hρj.symm, if_pos hρa.symm,
      pow_one, pow_one, hx, hx,
      taggedVar_of_not_isEnclosing (ArcSystem.not_isEnclosing_of_isLoop (S := T.arcSystem hι) hl),
      taggedVar_of_isLoopAround hl, mul_comm, hR.arcVar_mul_arcVar σ hl]
    rintro i - ⟨hij, hia⟩
    rw [if_neg fun h => ?_, pow_zero]
    rcases hρ i with ⟨hi, -⟩ | ⟨o', hi⟩
    · exact hij (hi.symm.trans h.symm)
    · rw [← h] at hi
      exact hia (hinj ((T.arcSystem hι).eq_of_isLoop hi hl).1)
  · push Not at hloop
    have hne' : ¬ (T.arcSystem hι).IsEnclosing (Y j) := by
      rintro ⟨a, o, h⟩
      obtain ⟨i, rfl⟩ := (hY.enclosed (S := T.arcSystem hι) h (mem_range_self j)).1
      exact hloop i o h
    rw [Finset.prod_eq_single j (fun i _ hij => ?_) (by simp), if_pos hρj.symm, pow_one, hx,
      taggedVar_of_not_isEnclosing hne']
    rw [if_neg fun h => ?_, pow_zero]
    rcases hρ i with ⟨hi, -⟩ | ⟨o', hi⟩
    · exact hij (hi.symm.trans h.symm)
    · rw [← h] at hi
      exact hloop i o' hi

open Classical in
/-- The exchange relation in a square, up to a common factor, when at most the first two sides of
one face or the two sides at the first end of the diagonal are equal. -/
theorem exists_factor (hR : M.ExchangeRules E) [DecidableEq κ] (hinj : Function.Injective Y)
    (hY : (T.arcSystem hι).IsTriangulation (range Y)) {k : κ}
    {x' : ArcOrbit C G} (hY' : (T.arcSystem hι).IsTriangulation (range (Function.update Y k x')))
    (hV : V.ArcsAt Y e) (hV' : V'.ArcsAt (Function.update Y k x') e) (hf : V.IsFlip V' (e k))
    {s₁ p₁ q₁ r₁ : C} (hq : V.IsLiftedSquare s₁ p₁ q₁ r₁)
    (hk : V.label s(p₁, r₁) = some (e k))
    (hno₂ : V.label s(r₁, s₁) ≠ V.label s(s₁, p₁))
    (hno₄ : V.label s(r₁, s₁) ≠ V.label s(q₁, r₁))
    (hx : ∀ i, x i = M.taggedVar E (((T.arcSystem hι).tag (Y i)).toggle σ))
    (hx0 : ∀ i, x i ≠ 0) {B : Matrix κ κ ℤ} (hB : IsArcMatrix ι p cusp Y B) :
    ∃ K : F, K ≠ 0 ∧
      M.pairVar E σ s(p₁, r₁) * M.pairVar E σ s(q₁, s₁) =
        K * (x k * M.taggedVar E (((T.arcSystem hι).tag x').toggle σ)) ∧
      M.pairVar E σ s(p₁, q₁) * M.pairVar E σ s(r₁, s₁) = K * ∏ i, x i ^ (B i k).toNat ∧
      M.pairVar E σ s(p₁, s₁) * M.pairVar E σ s(q₁, r₁) = K * ∏ i, x i ^ (-B i k).toNat := by
  obtain ⟨n, T₀, hT₀⟩ := V.exists_liesOver
  have hBk : ∀ i, B i k = Surface.signedCount T₀.side (e i) (e k) := fun i => by
    rw [isArcMatrix_unique hB ⟨V, n, T₀.side, e, hT₀, hV, rfl⟩]
    rfl
  have hρex : ∀ i, ∃ j, (j = i ∧ ∀ l o, ¬ IsLoopAround (Y l) (Y i) o) ∨
      ∃ o, IsLoopAround (Y j) (Y i) o := fun i => by
    by_cases h : ∃ l o, IsLoopAround (Y l) (Y i) o
    · obtain ⟨l, o, h⟩ := h
      exact ⟨l, Or.inr ⟨o, h⟩⟩
    · push Not at h
      exact ⟨i, Or.inl ⟨rfl, h⟩⟩
  choose ρ hρ using hρex
  have hvι : V.HasEnoughEdges := hι
  have hπ : ∀ i, Surface.enclosingEdges T₀.side (e i) = {e (ρ i)} := fun i => by
    obtain ⟨t, hti, hts, hYi⟩ := (Y i).exists_mk
    have ht : Quotient.mk _ t = (Y i).1 := by rw [← hYi]; rfl
    rcases hρ i with ⟨h1, h2⟩ | ⟨o, h⟩
    · rw [h1]
      refine hT₀.enclosingEdges_of_forall_not_isLoopAround hvι (hV.label_eq_iff.2 ht) ht
        fun l hl o => ?_
      rw [hV.arcs_eq] at hl
      obtain ⟨l, rfl⟩ := hl
      exact h2 l o
    · obtain ⟨u, hui, hus, hYl⟩ := (Y (ρ i)).exists_mk
      have hu : Quotient.mk _ u = (Y (ρ i)).1 := by rw [← hYl]; rfl
      exact hT₀.enclosingEdges_of_isLoopAround h (hV.label_eq_iff.2 ht) ht
        (hV.label_eq_iff.2 hu) hu
  let δ : Sym2 C → κ → ℕ := fun t i => if V.label t = some (e (ρ i)) then 1 else 0
  let R : Sym2 C → F := fun t => ∏ i, x i ^ δ t i
  have hRne : ∀ t, R t ≠ 0 := fun t => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i)
  have hcol : ∀ i, B i k = ((δ s(p₁, q₁) i : ℤ) + δ s(r₁, s₁) i) -
      (δ s(q₁, r₁) i + δ s(s₁, p₁) i) := fun i => by
    rw [hBk, hT₀.signedCount_square hf hq hk (hπ i)]
    simp only [δ]
    push_cast
    rfl
  have hnot : ∀ {t u : Sym2 C}, V.label t ≠ V.label u → ∀ i, δ t i = 0 ∨ δ u i = 0 :=
    fun {t u} h i => by
    by_contra hcon
    simp only [δ, ite_eq_right_iff, one_ne_zero, imp_false, not_or, not_not] at hcon
    exact h (hcon.1.trans hcon.2.symm)
  obtain ⟨c1, c2, c3, c4⟩ := hq.corners
  obtain ⟨n1, n2, n3, n4⟩ := hf.label_side_ne hq hk
  obtain ⟨-, hthree⟩ := hf.square_corners hq hk
  have epq : V.IsEdge s(p₁, q₁) := c1.2.1
  have eqr : V.IsEdge s(q₁, r₁) := c2.2.1
  have ers : V.IsEdge s(r₁, s₁) := c3.2.1
  have esp : V.IsEdge s(s₁, p₁) := c4.2.1
  have hkrep : Quotient.mk _ s(p₁, r₁) = (Y k).1 := hV.label_eq_iff.1 hk
  have hXk : M.pairVar E σ s(p₁, r₁) = M.arcVar E σ (Y k) := (M.arcVar_eq E σ hkrep).symm
  have hd : V'.label s(s₁, q₁) = some (e k) := hf.label_diagonal hq hk
  have hd' : V'.label s(q₁, s₁) = some (e k) := by rwa [Sym2.eq_swap]
  have hx'rep : Quotient.mk _ s(q₁, s₁) = x'.1 := by
    simpa using hV'.label_eq_iff.1 hd'
  have hX' : M.pairVar E σ s(q₁, s₁) = M.arcVar E σ x' := (M.arcVar_eq E σ hx'rep).symm
  -- the sides other than glued neighbours
  have hside : ∀ {v a b : C}, IdealTriangulation.IsCorner V.label v a b →
      V.label s(a, b) ≠ V.label s(v, a) → V.label s(b, v) ≠ V.label s(v, a) →
      M.pairVar E σ s(v, a) = R s(v, a) := fun hc h1 h2 => by
    simp only [R, δ]
    exact pairVar_eq_prod hR hinj hY hV hx hρ hc.2.1 fun j l o hj hl =>
      (label_eq_or_of_enclosed hV hc hj hl).elim h1 h2
  have prs : M.pairVar E σ s(r₁, s₁) = R s(r₁, s₁) :=
    hside c3 (Ne.symm hno₂) (by rw [hk]; exact Ne.symm n4)
  have psp : M.pairVar E σ s(s₁, p₁) = R s(s₁, p₁) :=
    hside c4 (by rw [hk]; exact Ne.symm n1) hno₂
  have hpair : ∀ f g : κ → ℕ, (∏ i, x i ^ (f i + g i)) = (∏ i, x i ^ f i) * ∏ i, x i ^ g i :=
    fun f g => by simp only [pow_add, Finset.prod_mul_distrib]
  have hswap : M.pairVar E σ s(p₁, s₁) = M.pairVar E σ s(s₁, p₁) := by rw [Sym2.eq_swap]
  by_cases h13 : V.label s(p₁, q₁) = V.label s(q₁, r₁)
  · -- the diagonal is a loop
    have hqp : V.label s(q₁, r₁) = V.label s(q₁, p₁) := by rw [← h13, Sym2.eq_swap]
    obtain ⟨l, -, a, haV, hla, hl, ha⟩ := exists_isLoopAround_of_corner hvι c2 hqp
    obtain rfl : l = Y k := Subtype.ext (by rw [← hl, ← hkrep, Sym2.eq_swap])
    obtain ⟨j, rfl⟩ : a ∈ range Y := hV.arcs_eq ▸ haV
    have hlab : V.label s(q₁, r₁) = some (e j) := hV.label_eq_iff.2 ha
    have hj0 : ∀ i, δ s(q₁, r₁) i = 0 ∧ δ s(p₁, q₁) i = 0 := fun i => by
      simp only [δ, h13, hlab, and_self, ite_eq_right_iff, one_ne_zero, imp_false,
        Option.some.injEq, e.injective.eq_iff]
      intro h
      rcases hρ i with ⟨h1, h2⟩ | ⟨o, h1⟩
      · exact h2 k _ (by rwa [← h1, ← h])
      · exact (T.arcSystem hι).not_isLoop_of_isLoop hla _ _ (h ▸ h1)
    have hX'ne : ¬ (T.arcSystem hι).IsEnclosing x' := by
      rintro ⟨a, o, h⟩
      have ha' : a ∈ V'.arcs := hV'.arcs_eq ▸
        (hY'.enclosed (S := T.arcSystem hι) h ⟨k, Function.update_self ..⟩).1
      obtain ⟨-, -, d12, d23, d34, d41, -⟩ := hf.isLiftedSquare hq hk
      rcases sides_of_diagonal_isLoopAround (hf.isLiftedSquare hq hk) h hx'rep ha' with
        ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
        have := label_eq_of_mk_eq (U := V') (h1.trans h2.symm)
      · rw [hf.label_eq_of_label_ne eqr n3, hf.label_eq_of_label_ne ers n4] at this
        exact hno₄ this.symm
      · rw [hf.label_eq_of_label_ne esp n1, hf.label_eq_of_label_ne epq n2] at this
        exact hthree 0 1 3 (by decide) (by decide) (by decide) h13 (h13.symm.trans this.symm)
    have hsum : ∀ i, (B i k).toNat = δ s(r₁, s₁) i ∧ (-B i k).toNat = δ s(s₁, p₁) i := fun i => by
      rw [hcol, (hj0 i).1, (hj0 i).2]
      rcases hnot hno₂ i with h | h <;> rw [h] <;> constructor <;> omega
    have hxj : x j = M.arcVar E σ (Y j) := by
      rw [hx, taggedVar_of_not_isEnclosing
        (ArcSystem.not_isEnclosing_of_isLoop (S := T.arcSystem hι) hla)]
    have pqr : M.pairVar E σ s(q₁, r₁) = x j := by rw [hxj, M.arcVar_eq E σ ha]
    have ppq : M.pairVar E σ s(p₁, q₁) = x j := by
      rw [hxj, M.arcVar_eq E σ (hV.label_eq_iff.1 (h13.trans hlab))]
    refine ⟨x j, hx0 j, ?_, ?_, ?_⟩
    · rw [hXk, ← hR.arcVar_mul_arcVar σ hla, hX', taggedVar_of_not_isEnclosing hX'ne, hx k,
        taggedVar_of_isLoopAround hla, hxj, mul_assoc]
    · simp only [fun i => (hsum i).1]
      rw [ppq, prs]
    · simp only [fun i => (hsum i).2]
      rw [pqr, hswap, psp, mul_comm]
  have ppq : M.pairVar E σ s(p₁, q₁) = R s(p₁, q₁) :=
    hside c1 (Ne.symm h13) (by rw [Sym2.eq_swap (a := r₁), hk]; exact Ne.symm n2)
  have pqr : M.pairVar E σ s(q₁, r₁) = R s(q₁, r₁) :=
    hside c2 (by rw [Sym2.eq_swap (a := r₁), hk]; exact Ne.symm n3) h13
  have hkne : ¬ (T.arcSystem hι).IsEnclosing (Y k) := by
    rintro ⟨a, o, h⟩
    have ha' : a ∈ V.arcs :=
      hV.arcs_eq ▸ (hY.enclosed (S := T.arcSystem hι) h (mem_range_self k)).1
    rcases sides_of_diagonal_isLoopAround hq h hkrep ha' with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
      have := label_eq_of_mk_eq (U := V) (h1.trans h2.symm)
    · exact h13 this
    · exact hno₂ this
  have hxk : M.arcVar E σ (Y k) = x k := by rw [hx, taggedVar_of_not_isEnclosing hkne]
  by_cases h14 : V.label s(p₁, q₁) = V.label s(s₁, p₁)
  · -- the new diagonal is a loop
    have d : IdealTriangulation.IsCorner V'.label p₁ q₁ s₁ := by
      obtain ⟨-, f2⟩ := (hf.isLiftedSquare hq hk).sbtw_faces
      obtain ⟨-, -, d12, -, -, d41, d24⟩ := hf.isLiftedSquare hq hk
      exact ⟨sbtw_cyclic_left f2, d12, d24, d41⟩
    have hps : V'.label s(p₁, q₁) = V'.label s(p₁, s₁) := by
      rw [hf.label_eq_of_label_ne epq n2, Sym2.eq_swap (a := p₁) (b := s₁),
        hf.label_eq_of_label_ne esp n1, h14]
    obtain ⟨l, -, a, haV, hla, hl, ha⟩ :=
      exists_isLoopAround_of_corner (show V'.HasEnoughEdges from hι) d hps
    obtain rfl : l = x' := Subtype.ext (by rw [← hl, ← hx'rep])
    have hpq1 : M.arcVar E σ a = R s(p₁, q₁) := by rw [M.arcVar_eq E σ ha, ppq]
    refine ⟨R s(p₁, q₁), hRne _, ?_, ?_, ?_⟩
    · rw [hXk, hxk, hX', ← hR.arcVar_mul_arcVar σ hla, taggedVar_of_isLoopAround hla, hpq1]
      ring
    · rw [ppq, prs]
      refine congrArg (R s(p₁, q₁) * ·) (Finset.prod_congr rfl fun i _ => congrArg (x i ^ ·) ?_)
      rw [hcol]
      have : δ s(p₁, q₁) i = δ s(s₁, p₁) i := by simp only [δ, h14]
      rcases hnot hno₄ i with h | h <;> rw [h, this] <;> omega
    · rw [hswap, psp, pqr]
      have : R s(s₁, p₁) = R s(p₁, q₁) := by simp only [R, δ, h14]
      rw [this]
      refine congrArg (R s(p₁, q₁) * ·) (Finset.prod_congr rfl fun i _ => congrArg (x i ^ ·) ?_)
      rw [hcol]
      have : δ s(p₁, q₁) i = δ s(s₁, p₁) i := by simp only [δ, h14]
      rcases hnot hno₄ i with h | h <;> rw [h, this] <;> omega
  -- no loop is exchanged
  have hX'ne : ¬ (T.arcSystem hι).IsEnclosing x' := by
    rintro ⟨a, o, h⟩
    have ha' : a ∈ V'.arcs := hV'.arcs_eq ▸
      (hY'.enclosed (S := T.arcSystem hι) h ⟨k, Function.update_self ..⟩).1
    rcases sides_of_diagonal_isLoopAround (hf.isLiftedSquare hq hk) h hx'rep ha' with
      ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
      have := label_eq_of_mk_eq (U := V') (h1.trans h2.symm)
    · rw [hf.label_eq_of_label_ne eqr n3, hf.label_eq_of_label_ne ers n4] at this
      exact hno₄ this.symm
    · rw [hf.label_eq_of_label_ne esp n1, hf.label_eq_of_label_ne epq n2] at this
      exact h14 this.symm
  have hsum : ∀ i, (B i k).toNat = δ s(p₁, q₁) i + δ s(r₁, s₁) i ∧
      (-B i k).toNat = δ s(s₁, p₁) i + δ s(q₁, r₁) i := fun i => by
    rw [hcol]
    rcases hnot h13 i with h | h <;> rcases hnot h14 i with h' | h' <;>
      rcases hnot hno₂ i with h'' | h'' <;> rcases hnot hno₄ i with h3 | h3 <;>
        constructor <;> omega
  refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩
  · rw [one_mul, hXk, hxk, hX', taggedVar_of_not_isEnclosing hX'ne]
  · rw [one_mul, ppq, prs]
    simp only [fun i => (hsum i).1, hpair]
    rfl
  · rw [one_mul, hswap, psp, pqr]
    simp only [fun i => (hsum i).2, hpair]
    rfl

/-- **The exchange relation**: the variable of the new tagged arc is that which the exchange with
the coefficient of the square gives. -/
theorem exchange_relation (hR : M.ExchangeRules E) [DecidableEq κ] (hinj : Function.Injective Y)
    (hY : (T.arcSystem hι).IsTriangulation (range Y)) {k : κ}
    {x' : ArcOrbit C G} (hY' : (T.arcSystem hι).IsTriangulation (range (Function.update Y k x')))
    (hV : V.ArcsAt Y e) (hV' : V'.ArcsAt (Function.update Y k x') e) (hf : V.IsFlip V' (e k))
    {s₁ p₁ q₁ r₁ : C} (hq : V.IsLiftedSquare s₁ p₁ q₁ r₁)
    (hk : V.label s(p₁, r₁) = some (e k))
    (hx : ∀ i, x i = M.taggedVar E (((T.arcSystem hι).tag (Y i)).toggle σ))
    (hx0 : ∀ i, x i ≠ 0) {B : Matrix κ κ ℤ} (hB : IsArcMatrix ι p cusp Y B) {y : P}
    (hy : y = M.coefficient E (mark σ p₁) (mark σ q₁) (mark σ r₁) (mark σ s₁)) :
    M.taggedVar E (((T.arcSystem hι).tag x').toggle σ) =
      (E.coeff y * ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat) /
        (E.coeff (y + 1) * x k) := by
  obtain ⟨c1, c2, c3, c4⟩ := hq.corners
  obtain ⟨-, hthree⟩ := hf.square_corners hq hk
  have h1 : sbtw (mark σ p₁).1 (mark σ q₁).1 (mark σ r₁).1 := c1.1
  have h2 : sbtw (mark σ r₁).1 (mark σ s₁).1 (mark σ p₁).1 := c3.1
  have key : ∃ K : F, K ≠ 0 ∧
      M.pairVar E σ s(p₁, r₁) * M.pairVar E σ s(q₁, s₁) =
        K * (x k * M.taggedVar E (((T.arcSystem hι).tag x').toggle σ)) ∧
      M.pairVar E σ s(p₁, q₁) * M.pairVar E σ s(r₁, s₁) = K * ∏ i, x i ^ (B i k).toNat ∧
      M.pairVar E σ s(p₁, s₁) * M.pairVar E σ s(q₁, r₁) = K * ∏ i, x i ^ (-B i k).toNat := by
    by_cases h : V.label s(r₁, s₁) ≠ V.label s(s₁, p₁) ∧ V.label s(r₁, s₁) ≠ V.label s(q₁, r₁)
    · exact exists_factor hR hinj hY hY' hV hV' hf hq hk h.1 h.2 hx hx0 hB
    -- otherwise the square is read from the other end of its diagonal
    have hne : V.label s(p₁, q₁) ≠ V.label s(q₁, r₁) ∧
        V.label s(p₁, q₁) ≠ V.label s(s₁, p₁) := by
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h
      · refine ⟨fun h' => ?_, fun h' => ?_⟩
        · have := IsLiftedSquare.label_eq_of_two_loops (U := V) hι hq h' h
          exact hthree 0 1 3 (by decide) (by decide) (by decide) h' this
        · exact hthree 0 3 2 (by decide) (by decide) (by decide) h' h.symm
      · refine ⟨fun h' => ?_, fun h' => ?_⟩
        · exact hthree 0 1 2 (by decide) (by decide) (by decide) h' h.symm
        · obtain ⟨n1, n2, n3, n4⟩ := hf.label_side_ne hq hk
          have := IsLiftedSquare.label_eq_of_two_loops (U := V') hι (hf.isLiftedSquare hq hk)
            (by rw [hf.label_eq_of_label_ne c2.2.1 n3, hf.label_eq_of_label_ne c3.2.1 n4, h])
            (by rw [hf.label_eq_of_label_ne c4.2.1 n1, hf.label_eq_of_label_ne c1.2.1 n2, h'])
          rw [hf.label_eq_of_label_ne c3.2.1 n4, hf.label_eq_of_label_ne c1.2.1 n2] at this
          exact hthree 0 3 2 (by decide) (by decide) (by decide) h' (h'.symm.trans this.symm)
    obtain ⟨K, hK, e1, e2, e3⟩ := exists_factor hR hinj hY hY' hV hV' hf hq.rotate
      (by rwa [Sym2.eq_swap]) hne.1 hne.2 hx hx0 hB
    refine ⟨K, hK, ?_, ?_, ?_⟩
    · rw [← e1, Sym2.eq_swap (a := p₁), Sym2.eq_swap (a := q₁)]
    · rw [← e2, mul_comm]
    · rw [← e3, Sym2.eq_swap (a := p₁), Sym2.eq_swap (a := r₁) (b := q₁), mul_comm]
  obtain ⟨K, hK, e1, e2, e3⟩ := key
  have hpl := M.clusterVar_mul_clusterVar E h1 h2
  rw [← hy, ← pairVar_mk, ← pairVar_mk, ← pairVar_mk, ← pairVar_mk, ← pairVar_mk, ← pairVar_mk,
    e1, e2, e3] at hpl
  have := E.coeff_ne_zero (y + 1)
  have := hx0 k
  field_simp at hpl ⊢
  linear_combination hpl

end Cluster.Farey.CuspModel
