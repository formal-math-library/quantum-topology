import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalFiller

/-!
# Relative products along a composite

Let `p : C ⟶ O` be an inner fibration and `q : O ⟶ S` a map.  Edges of `C` with a common source that
exhibit it as a product relative to `p ≫ q`, and whose images in `O` exhibit a product relative to
`q`, exhibit a product relative to `p` (Lurie, *Higher topos theory*, Proposition 4.3.1.5).  A
boundary is filled over `S`; the image of the filler in `O` is joined to the given one by a simplex
of one dimension more, and the filler is moved along it.

## Main results

* `ComplementaryLemmas.TensorFunctor.exists_homotopy`: two fillers of a boundary are homotopic relative to
  it.
* `ComplementaryLemmas.TensorFunctor.isRelativeProduct_of_comp`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace ComplementaryLemmas.TensorFunctor

/-! ### Faces of a simplex -/

/-- The value of a simplex of `Δ[n]` at a vertex, as a natural number. -/
abbrev val {n : ℕ} {d : SimplexCategoryᵒᵖ} (z : (Δ[n] : SSet.{u}).obj d)
    (l : Fin (d.unop.len + 1)) : ℕ :=
  (SSet.stdSimplex.asOrderHom z l).val

theorem ext_val {n : ℕ} {d : SimplexCategoryᵒᵖ} {z w : (Δ[n] : SSet.{u}).obj d}
    (h : ∀ l, val z l = val w l) : z = w :=
  SSet.stdSimplex.ext _ _ fun l => Fin.ext (h l)

theorem val_le {n : ℕ} {d : SimplexCategoryᵒᵖ} (z : (Δ[n] : SSet.{u}).obj d)
    (l : Fin (d.unop.len + 1)) : val z l ≤ n :=
  Nat.le_of_lt_succ (SSet.stdSimplex.asOrderHom z l).2

/-- A simplex lies in the boundary when it misses a vertex. -/
theorem mem_boundary {n : ℕ} {d : SimplexCategoryᵒᵖ} {z : (Δ[n] : SSet.{u}).obj d} :
    z ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj d ↔ ∃ v ≤ n, ∀ l, val z l ≠ v := by
  refine (mem_boundary_iff_notMem_range z).trans ⟨fun ⟨v, hv⟩ => ⟨v, Nat.le_of_lt_succ v.2,
    fun l hl => hv ⟨l, Fin.ext hl⟩⟩, fun ⟨v, hv, h⟩ => ⟨⟨v, Nat.lt_succ_of_le hv⟩, ?_⟩⟩
  rintro ⟨l, hl⟩
  exact h l (congrArg Fin.val hl)

/-- A simplex lies in a horn when it misses a further vertex. -/
theorem mem_horn {n : ℕ} {i : Fin (n + 1)} {d : SimplexCategoryᵒᵖ} {z : (Δ[n] : SSet.{u}).obj d} :
    z ∈ (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).obj d ↔
      ∃ v ≤ n, v ≠ i.val ∧ ∀ l, val z l ≠ v := by
  refine (mem_horn_iff_notMem_range z i).trans ⟨fun ⟨v, hi, hv⟩ => ⟨v, Nat.le_of_lt_succ v.2,
    fun h => hi (Fin.ext h), fun l hl => hv ⟨l, Fin.ext hl⟩⟩, fun ⟨v, hv, hi, h⟩ =>
      ⟨⟨v, Nat.lt_succ_of_le hv⟩, fun h => hi (congrArg Fin.val h), ?_⟩⟩
  rintro ⟨l, hl⟩
  exact h l (congrArg Fin.val hl)

theorem val_δ {n : ℕ} {d : SimplexCategoryᵒᵖ} (j : Fin (n + 2)) (z : (Δ[n] : SSet.{u}).obj d)
    (l : Fin (d.unop.len + 1)) : val ((SSet.stdSimplex.δ j).app d z) l =
      if val z l < j.val then val z l else val z l + 1 := by
  change (Fin.succAbove j (SSet.stdSimplex.asOrderHom z l)).val = _
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, val]
  split_ifs <;> rfl

/-- The face opposite to a vertex misses it. -/
theorem val_δ_ne {n : ℕ} {d : SimplexCategoryᵒᵖ} (j : Fin (n + 2)) (z : (Δ[n] : SSet.{u}).obj d)
    (l : Fin (d.unop.len + 1)) : val ((SSet.stdSimplex.δ j).app d z) l ≠ j.val := by
  rw [val_δ]
  split_ifs <;> omega

theorem val_δ_last {n : ℕ} {d : SimplexCategoryᵒᵖ} (z : (Δ[n] : SSet.{u}).obj d)
    (l : Fin (d.unop.len + 1)) :
    val ((SSet.stdSimplex.δ (Fin.last (n + 1))).app d z) l = val z l := by
  rw [val_δ, Fin.val_last, if_pos (Nat.lt_succ_of_le (val_le z l))]

/-- A simplex that misses a vertex lies in the opposite face. -/
theorem exists_δ {n : ℕ} {d : SimplexCategoryᵒᵖ} (j : Fin (n + 2))
    (z : (Δ[n + 1] : SSet.{u}).obj d) (h : ∀ l, val z l ≠ j.val) :
    ∃ w, (SSet.stdSimplex.δ j).app d w = z := by
  have : z ∈ (Subcomplex.range (SSet.stdSimplex.δ j)).obj d := by
    rw [SSet.stdSimplex.range_δ, SSet.stdSimplex.mem_face_iff]
    intro l
    rw [Finset.mem_compl, Finset.mem_singleton]
    exact fun e => h l (congrArg Fin.val e)
  exact this

/-- The degeneracy that repeats the first vertex. -/
abbrev fold (n : ℕ) : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n] := SSet.stdSimplex.σ 0

theorem val_fold {n : ℕ} {d : SimplexCategoryᵒᵖ} (z : (Δ[n + 1] : SSet.{u}).obj d)
    (l : Fin (d.unop.len + 1)) : val ((fold n).app d z) l = val z l - 1 := by
  have h (x : Fin (n + 2)) : (Fin.predAbove 0 x).val = x.val - 1 := by
    cases x using Fin.cases <;> simp
  exact h _

theorem fold_δ_zero {n : ℕ} {d : SimplexCategoryᵒᵖ} (y : (Δ[n] : SSet.{u}).obj d) :
    (fold n).app d ((SSet.stdSimplex.δ 0).app d y) = y :=
  ext_val fun l => by rw [val_fold, val_δ]; simp

theorem fold_δ_one {n : ℕ} {d : SimplexCategoryᵒᵖ} (y : (Δ[n] : SSet.{u}).obj d) :
    (fold n).app d ((SSet.stdSimplex.δ 1).app d y) = y :=
  ext_val fun l => by rw [val_fold, val_δ, Fin.val_one]; split_ifs <;> omega

theorem fold_δ_last {n : ℕ} {d : SimplexCategoryᵒᵖ} (y : (Δ[n + 1] : SSet.{u}).obj d) :
    (fold (n + 1)).app d ((SSet.stdSimplex.δ (Fin.last (n + 2))).app d y) =
      (SSet.stdSimplex.δ (Fin.last (n + 1))).app d ((fold n).app d y) :=
  ext_val fun l => by rw [val_fold, val_δ_last, val_δ_last, val_fold]

/-- A simplex of the second face misses a further vertex when the simplex of the face misses
one. -/
theorem exists_ne_δ_one {n : ℕ} {d : SimplexCategoryᵒᵖ} {y : (Δ[n] : SSet.{u}).obj d} {a : ℕ}
    (h : ∃ v ≤ a, ∀ l, val y l ≠ v) :
    ∃ v ≤ a + 1, v ≠ 1 ∧ ∀ l, val ((SSet.stdSimplex.δ 1).app d y) l ≠ v := by
  obtain ⟨v, hv, h⟩ := h
  refine ⟨if v = 0 then 0 else v + 1, by split_ifs <;> omega, by split_ifs <;> omega, fun l => ?_⟩
  have := h l
  rw [val_δ, Fin.val_one]
  split_ifs <;> omega

/-- One face of a simplex can be replaced, on a simplicial subset, by a simplex that agrees with it
on its common part with the other faces. -/
theorem exists_replace_face {m : ℕ} {X : SSet.{u}} (V : Set ℕ) (j : Fin (m + 2))
    (f : Δ[m + 1] ⟶ X) (w : Δ[m] ⟶ X) (L : (Δ[m + 1] : SSet.{u}).Subcomplex)
    (hw : ∀ d (y : (Δ[m] : SSet.{u}).obj d), (∃ v ∈ V, ∀ l,
      val ((SSet.stdSimplex.δ j).app d y) l ≠ v) →
        w.app d y = f.app d ((SSet.stdSimplex.δ j).app d y))
    (hL : ∀ d (z : (Δ[m + 1] : SSet.{u}).obj d), z ∈ L.obj d →
      (∃ v ∈ V, ∀ l, val z l ≠ v) ∨ ∀ l, val z l ≠ j.val) :
    ∃ g : (L : SSet.{u}) ⟶ X,
      (∀ d (z : (L : SSet.{u}).obj d), (∃ v ∈ V, ∀ l, val z.1 l ≠ v) → g.app d z = f.app d z.1) ∧
      ∀ d (y : (Δ[m] : SSet.{u}).obj d) (hy : (SSet.stdSimplex.δ j).app d y ∈ L.obj d),
        g.app d ⟨_, hy⟩ = w.app d y := by
  have hδ (d) : Function.Injective ((SSet.stdSimplex.δ.{u} j).app d) := fun y y' h =>
    ext_val fun l => by
      have := congrArg (val · l) h
      simp only [val_δ] at this
      split_ifs at this <;> omega
  let R (d) (z : (L : SSet.{u}).obj d) (x : X.obj d) : Prop :=
    ((∃ v ∈ V, ∀ l, val z.1 l ≠ v) ∧ f.app d z.1 = x) ∨
      ∃ y, (SSet.stdSimplex.δ j).app d y = z.1 ∧ w.app d y = x
  have hex (d) (z : (L : SSet.{u}).obj d) : ∃ x, R d z x := (hL d z.1 z.2).elim
    (fun h => ⟨_, .inl ⟨h, rfl⟩⟩) fun h =>
      (exists_δ j z.1 h).elim fun y hy => ⟨_, .inr ⟨y, hy, rfl⟩⟩
  have huniq (d) (z : (L : SSet.{u}).obj d) (x x') (h : R d z x) (h' : R d z x') : x = x' := by
    have key (hz : ∃ v ∈ V, ∀ l, val z.1 l ≠ v) (y) (hy : (SSet.stdSimplex.δ j).app d y = z.1) :
        f.app d z.1 = w.app d y := by
      rw [hw d y (hy ▸ hz), hy]
    rcases h with ⟨hz, rfl⟩ | ⟨y, hy, rfl⟩ <;> rcases h' with ⟨hz', rfl⟩ | ⟨y', hy', rfl⟩
    exacts [rfl, key hz _ hy', (key hz' _ hy).symm, congrArg _ (hδ d (hy.trans hy'.symm))]
  choose g hg using hex
  refine ⟨{ app := fun d => ↾(g d)
            naturality := fun d d' θ => ?_ }, fun d z hz => huniq d z _ _ (hg d z) (.inl ⟨hz, rfl⟩),
    fun d y hy => huniq d _ _ _ (hg d _) (.inr ⟨y, rfl, rfl⟩)⟩
  ext z
  refine huniq d' _ _ _ (hg d' _) ?_
  rcases hg d z with ⟨⟨v, hv, hz⟩, hx⟩ | ⟨y, hy, hx⟩
  · refine .inl ⟨⟨v, hv, fun l => hz _⟩, ?_⟩
    exact (NatTrans.naturality_apply f θ z.1).trans (congrArg (X.map θ) hx)
  · refine .inr ⟨(Δ[m] : SSet.{u}).map θ y, ?_, ?_⟩
    · exact (NatTrans.naturality_apply (SSet.stdSimplex.δ j) θ y).trans
        (congrArg ((Δ[m + 1] : SSet.{u}).map θ) hy)
    · exact (NatTrans.naturality_apply w θ y).trans (congrArg (X.map θ) hx)

/-! ### Homotopies of fillers -/

variable {C O S : SSet.{u}} {p : C ⟶ O} {q : O ⟶ S} {n : ℕ}

/-- The map on the boundary or on the last horn of a simplex of one dimension more that is `w` on
the first face and degenerate on the others. -/
theorem exists_double {k m : ℕ} {X : SSet.{u}} {f w : Δ[m] ⟶ X}
    (L : (Δ[m + 1] : SSet.{u}).Subcomplex)
    (hL : ∀ d (z : (Δ[m + 1] : SSet.{u}).obj d), z ∈ L.obj d ↔ ∃ v ≤ k + 2, ∀ l, val z l ≠ v)
    (h : ∀ d (y : (Δ[m] : SSet.{u}).obj d), (∃ v ≤ k + 1, ∀ l, val y l ≠ v) →
      w.app d y = f.app d y) (q : X ⟶ S) (hq : w ≫ q = f ≫ q) :
    ∃ g : (L : SSet.{u}) ⟶ X, L.ι ≫ fold m ≫ f ≫ q = g ≫ q ∧
      (∀ d (z : (L : SSet.{u}).obj d), (∃ v, 1 ≤ v ∧ v ≤ k + 2 ∧ ∀ l, val z.1 l ≠ v) →
        g.app d z = f.app d ((fold m).app d z.1)) ∧
      ∀ d (y : (Δ[m] : SSet.{u}).obj d) (hy : (SSet.stdSimplex.δ 0).app d y ∈ L.obj d),
        g.app d ⟨_, hy⟩ = w.app d y := by
  obtain ⟨g, hg, hg'⟩ := exists_replace_face {v | 1 ≤ v ∧ v ≤ k + 2} 0 (fold m ≫ f) w L
    (fun d y ⟨v, ⟨hv, hv'⟩, hy⟩ => (h d y ⟨v - 1, by omega, fun l hl => hy l (by
      rw [val_δ, hl]
      simp
      omega)⟩).trans (congrArg (f.app d) (fold_δ_zero y)).symm) fun d z hz => by
      obtain ⟨v, hv, hz⟩ := (hL d z).1 hz
      by_cases h : v = 0
      · exact .inr fun l hl => hz l (hl.trans h.symm)
      · exact .inl ⟨v, ⟨by omega, by omega⟩, hz⟩
  refine ⟨g, ?_, fun d z ⟨v, hv, hv', hz⟩ => hg d z ⟨v, ⟨hv, hv'⟩, hz⟩, hg'⟩
  ext d z
  obtain ⟨z, hz⟩ := z
  obtain ⟨v, hv, h⟩ := (hL d z).1 hz
  by_cases h0 : v = 0
  · obtain ⟨y, rfl⟩ := exists_δ 0 z fun l hl => h l (hl.trans h0.symm)
    refine Eq.trans ?_ (congrArg (q.app d) (hg' d y hz)).symm
    refine (congrArg (fun a => q.app d (f.app d a)) (fold_δ_zero y)).trans ?_
    exact (congrArg (fun a : Δ[m] ⟶ S => a.app d y) hq).symm
  · exact (congrArg (q.app d) (hg d ⟨z, hz⟩ ⟨v, ⟨by omega, hv⟩, h⟩)).symm

/-- **Two fillers of a boundary are homotopic relative to it**, when the boundary has a relative
product as its last vertex.  The homotopy is a simplex of one dimension more with the two fillers as
its first faces and degenerate other faces. -/
theorem exists_homotopy {x : O _⦋0⦌} {e : Fin n → O _⦋1⦌} (hq : IsRelativeProduct q x e) {k : ℕ}
    {ω ω' : Δ[k + 1] ⟶ O} {σ σ' : Fin n → (Δ[k + 2] ⟶ O)}
    (hx : ω.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (k + 1))) = x)
    (he : ∀ i, (σ i).app _ (SegalFiller.lastEdge k).1 = e i)
    (hω : ∀ d (y : (Δ[k + 1] : SSet.{u}).obj d), (∃ v ≤ k + 1, ∀ l, val y l ≠ v) →
      ω'.app d y = ω.app d y)
    (hσ : ∀ i d (y : (Δ[k + 2] : SSet.{u}).obj d), (∃ v ≤ k + 1, ∀ l, val y l ≠ v) →
      (σ' i).app d y = (σ i).app d y)
    (hδ : ∀ i, SSet.stdSimplex.δ (Fin.last (k + 2)) ≫ σ i = ω)
    (hδ' : ∀ i, SSet.stdSimplex.δ (Fin.last (k + 2)) ≫ σ' i = ω') (hωq : ω' ≫ q = ω ≫ q)
    (hσq : ∀ i, σ' i ≫ q = σ i ≫ q) :
    ∃ (W : Δ[k + 2] ⟶ O) (V : Fin n → (Δ[k + 3] ⟶ O)),
      (SSet.stdSimplex.δ 0 ≫ W = ω' ∧ ∀ d (z : (Δ[k + 2] : SSet.{u}).obj d),
        (∃ v, 1 ≤ v ∧ v ≤ k + 2 ∧ ∀ l, val z l ≠ v) →
          W.app d z = ω.app d ((fold (k + 1)).app d z)) ∧
      ∀ i, SSet.stdSimplex.δ (Fin.last (k + 3)) ≫ V i = W ∧ SSet.stdSimplex.δ 0 ≫ V i = σ' i ∧
        ∀ d (z : (Δ[k + 3] : SSet.{u}).obj d), (∃ v, 1 ≤ v ∧ v ≤ k + 2 ∧ ∀ l, val z l ≠ v) →
          (V i).app d z = (σ i).app d ((fold (k + 2)).app d z) := by
  have hL {d} (z : (Δ[k + 3] : SSet.{u}).obj d) :
      z ∈ (Λ[k + 3, Fin.last (k + 3)] : (Δ[k + 3] : SSet.{u}).Subcomplex).obj d ↔
        ∃ v ≤ k + 2, ∀ l, val z l ≠ v := by
    refine mem_horn.trans ⟨fun ⟨v, hv, hv', h⟩ => ⟨v, ?_, h⟩, fun ⟨v, hv, h⟩ => ⟨v, ?_, ?_, h⟩⟩
    · rw [Fin.val_last] at hv'
      omega
    · omega
    · rw [Fin.val_last]
      omega
  obtain ⟨g₀, hg₀q, hg₀, hg₀'⟩ := exists_double ∂Δ[k + 2] (fun d z => mem_boundary) hω q hωq
  choose g hgq hg hg' using fun i => exists_double Λ[k + 3, Fin.last (k + 3)] (fun d z => hL z)
    (hσ i) q (hσq i)
  have hlast (v : (∂Δ[k + 2] : SSet.{u}) _⦋0⦌)
      (hv : v.1 = stdSimplex.obj₀Equiv.symm (Fin.last (k + 2))) : g₀.app _ v = x := by
    have hv' (l) : val v.1 l = k + 2 := congrArg (val · l) hv
    refine (hg₀ _ v ⟨1, le_rfl, by omega, fun l => by rw [hv']; omega⟩).trans (Eq.trans ?_ hx)
    exact congrArg (ω.app _) (ext_val fun l => by rw [val_fold, hv']; rfl)
  have hedge (i) : (g i).app _ (SegalFiller.lastEdge (k + 1)) = e i := by
    have hv (l) : k + 2 ≤ val (SegalFiller.lastEdge.{u} (k + 1)).1 l := by
      fin_cases l
      exacts [le_rfl, Nat.le_succ _]
    refine (hg i _ _ ⟨1, le_rfl, by omega, fun l => by have := hv l; omega⟩).trans
      (Eq.trans ?_ (he i))
    refine congrArg ((σ i).app _) (ext_val fun l => ?_)
    rw [val_fold]
    fin_cases l <;> rfl
  have hface (i) (d) (s : (∂Δ[k + 2] : SSet.{u}).obj d)
      (t : (Λ[k + 3, Fin.last (k + 3)] : SSet.{u}).obj d)
      (hst : t.1 = (SSet.stdSimplex.δ (Fin.last (k + 3))).app d s.1) :
      (g i).app d t = g₀.app d s := by
    obtain ⟨s, hs⟩ := s
    obtain ⟨t, ht⟩ := t
    obtain rfl : t = _ := hst
    obtain ⟨v, hv, h⟩ := mem_boundary.1 hs
    by_cases h0 : v = 0
    · obtain ⟨y, rfl⟩ := exists_δ 0 s fun l hl => h l (hl.trans h0.symm)
      have hy : (SSet.stdSimplex.δ (Fin.last (k + 3))).app d ((SSet.stdSimplex.δ 0).app d y) =
          (SSet.stdSimplex.δ 0).app d ((SSet.stdSimplex.δ (Fin.last (k + 2))).app d y) :=
        ext_val fun l => by rw [val_δ_last, val_δ, val_δ, val_δ_last]; rfl
      have ht' := ht
      rw [hy] at ht'
      refine Eq.trans (congrArg ((g i).app d) (Subtype.ext hy)) ((hg' i d _ ht').trans ?_)
      refine Eq.trans ?_ (hg₀' d y hs).symm
      exact congrArg (fun f : Δ[k + 1] ⟶ O => f.app d y) (hδ' i)
    · refine (hg i d _ ⟨v, by omega, hv, fun l => ?_⟩).trans
        (Eq.trans ?_ (hg₀ d ⟨s, hs⟩ ⟨v, by omega, hv, h⟩).symm)
      · rw [val_δ_last]
        exact h l
      · refine (congrArg ((σ i).app d) (fold_δ_last s)).trans ?_
        exact congrArg (fun f : Δ[k + 1] ⟶ O => f.app d ((fold (k + 1)).app d s)) (hδ i)
  obtain ⟨W, hW, -, hV⟩ := hq (k + 1) g₀ g (fold (k + 1) ≫ ω ≫ q) (fun i => fold (k + 2) ≫ σ i ≫ q)
    hlast hedge hface hg₀q hgq fun i => by
      ext d s
      refine (congrArg (fun a => q.app d ((σ i).app d a)) (fold_δ_last s)).trans ?_
      exact congrArg (fun f : Δ[k + 1] ⟶ O => q.app d (f.app d ((fold (k + 1)).app d s))) (hδ i)
  choose V hV _ hVW using hV
  have hWg {d} (z : (Δ[k + 2] : SSet.{u}).obj d) (hz : ∃ v ≤ k + 2, ∀ l, val z l ≠ v) :
      W.app d z = g₀.app d ⟨z, mem_boundary.2 hz⟩ := by
    rw [← hW]
    rfl
  have hVg (i) {d} (z : (Δ[k + 3] : SSet.{u}).obj d) (hz : ∃ v ≤ k + 2, ∀ l, val z l ≠ v) :
      (V i).app d z = (g i).app d ⟨z, (hL z).2 hz⟩ := by
    rw [← hV]
    rfl
  refine ⟨W, V, ⟨?_, fun d z ⟨v, h₁, h₂, h⟩ => ?_⟩,
    fun i => ⟨hVW i, ?_, fun d z ⟨v, h₁, h₂, h⟩ => ?_⟩⟩
  · ext d y
    exact (hWg _ ⟨0, by omega, val_δ_ne 0 y⟩).trans (hg₀' d y _)
  · exact (hWg z ⟨v, h₂, h⟩).trans (hg₀ d _ ⟨v, h₁, h₂, h⟩)
  · ext d y
    exact (hVg i _ ⟨0, by omega, val_δ_ne 0 y⟩).trans (hg' i d y _)
  · exact (hVg i z ⟨v, h₂, h⟩).trans (hg i d _ ⟨v, h₁, h₂, h⟩)

/-- Away from the second face a homotopy to the image of a simplex `f` is the image of the
degenerate simplex on `f`. -/
theorem app_fold_eq {k m : ℕ} {f : Δ[m] ⟶ C} {τ : Δ[m] ⟶ O} {W : Δ[m + 1] ⟶ O}
    (h₀ : SSet.stdSimplex.δ 0 ≫ W = f ≫ p)
    (hW : ∀ d (z : (Δ[m + 1] : SSet.{u}).obj d), (∃ v, 1 ≤ v ∧ v ≤ k + 2 ∧ ∀ l, val z l ≠ v) →
      W.app d z = τ.app d ((fold m).app d z))
    (hf : ∀ d (y : (Δ[m] : SSet.{u}).obj d), (∃ v ≤ k + 1, ∀ l, val y l ≠ v) →
      p.app d (f.app d y) = τ.app d y) {d : SimplexCategoryᵒᵖ} (z : (Δ[m + 1] : SSet.{u}).obj d)
    (hz : ∃ v ≤ k + 2, v ≠ 1 ∧ ∀ l, val z l ≠ v) :
    p.app d (f.app d ((fold m).app d z)) = W.app d z := by
  obtain ⟨v, hv, hv', hz⟩ := hz
  by_cases h0 : v = 0
  · obtain ⟨y, rfl⟩ := exists_δ 0 z fun l hl => hz l (hl.trans h0.symm)
    rw [fold_δ_zero]
    exact (congrArg (fun f : Δ[m] ⟶ O => f.app d y) h₀).symm
  · refine (hf d _ ⟨v - 1, by omega, fun l hl => hz l ?_⟩).trans (hW d z ⟨v, by omega, hv, hz⟩).symm
    rw [val_fold] at hl
    omega

/-- **Relative products along a composite.**  Edges that exhibit a product relative to `p ≫ q`, with
images that exhibit a product relative to `q`, exhibit a product relative to the inner fibration
`p`. -/
theorem isRelativeProduct_of_comp [InnerFibration p] {x : C _⦋0⦌} {e : Fin n → C _⦋1⦌}
    (h : IsRelativeProduct (p ≫ q) x e)
    (hq : IsRelativeProduct q (p.app _ x) fun i => p.app _ (e i)) : IsRelativeProduct p x e := by
  intro k ω₀ σ₀ τ₀ τ hx he hσ h₀ h₁ hτ
  obtain ⟨ω, hω, hωq, hσ'⟩ := h k ω₀ σ₀ (τ₀ ≫ q) (fun i => τ i ≫ q) hx he hσ
    (by rw [reassoc_of% h₀]) (fun i => by rw [reassoc_of% h₁ i]) fun i => by rw [reassoc_of% hτ i]
  choose σ hσ₀ hσq hσω using hσ'
  have eω (d) (y : (Δ[k + 1] : SSet.{u}).obj d) (hy : ∃ v ≤ k + 1, ∀ l, val y l ≠ v) :
      p.app d (ω.app d y) = τ₀.app d y := by
    have h₂ : ∂Δ[k + 1].ι ≫ ω ≫ p = ∂Δ[k + 1].ι ≫ τ₀ := by rw [reassoc_of% hω, h₀]
    exact congrArg (fun f : (∂Δ[k + 1] : SSet.{u}) ⟶ O => f.app d ⟨y, mem_boundary.2 hy⟩) h₂
  have eσ (i d) (y : (Δ[k + 2] : SSet.{u}).obj d) (hy : ∃ v ≤ k + 1, ∀ l, val y l ≠ v) :
      p.app d ((σ i).app d y) = (τ i).app d y := by
    have h₂ : Λ[k + 2, Fin.last (k + 2)].ι ≫ σ i ≫ p = Λ[k + 2, Fin.last (k + 2)].ι ≫ τ i := by
      rw [reassoc_of% hσ₀ i, h₁]
    obtain ⟨v, hv, hy⟩ := hy
    exact congrArg (fun f : (Λ[k + 2, Fin.last (k + 2)] : SSet.{u}) ⟶ O => f.app d ⟨y,
      mem_horn.2 ⟨v, by omega, by simp; omega, hy⟩⟩) h₂
  have hx' : τ₀.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (k + 1))) = p.app _ x := by
    have h₂ : ∃ v ≤ k + 1, ∀ l, val (stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)) :
        (Δ[k + 1] : SSet.{u}) _⦋0⦌) l ≠ v := ⟨0, by omega, fun _ => Nat.succ_ne_zero k⟩
    refine (eω _ _ h₂).symm.trans (congrArg (p.app _) ?_)
    rw [← hx ⟨_, mem_boundary.2 h₂⟩ rfl, ← hω]
    rfl
  have he' (i) : (τ i).app _ (SegalFiller.lastEdge k).1 = p.app _ (e i) := by
    refine (eσ i _ _ ⟨0, by omega, fun l => ?_⟩).symm.trans (congrArg (p.app _) ?_)
    · fin_cases l <;> exact Nat.succ_ne_zero _
    · rw [← he i, ← hσ₀ i]
      rfl
  obtain ⟨W, V, ⟨hW₀, hW⟩, hV⟩ := exists_homotopy hq (ω := τ₀) (ω' := ω ≫ p) (σ := τ)
    (σ' := fun i => σ i ≫ p) hx' he' eω eσ hτ (fun i => by rw [← Category.assoc, hσω])
    (by rw [Category.assoc, hωq]) fun i => by rw [Category.assoc, hσq]
  choose hVW hV₀ hV using hV
  have hinner {m : ℕ} : HasLiftingProperty (Λ[m + 2, 1] : Subcomplex.{u} _).ι p :=
    mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions Fin.zero_lt_one
      (Fin.lt_def.2 (by rw [Fin.val_one, Fin.val_last]; omega)))
  have mem_horn_one {m : ℕ} {d} {z : (Δ[m + 2] : SSet.{u}).obj d} :
      z ∈ (Λ[m + 2, 1] : (Δ[m + 2] : SSet.{u}).Subcomplex).obj d ↔
        ∃ v ≤ m + 2, v ≠ 1 ∧ ∀ l, val z l ≠ v := mem_horn
  have sq₀ : CommSq (Λ[k + 2, 1].ι ≫ fold (k + 1) ≫ ω) Λ[k + 2, 1].ι p W := ⟨by
    ext d z
    exact app_fold_eq hW₀ hW eω z.1 (mem_horn_one.1 z.2)⟩
  obtain ⟨W', hW'₀, hW'p⟩ : ∃ W' : Δ[k + 2] ⟶ C, (∀ d (z : (Δ[k + 2] : SSet.{u}).obj d),
      (∃ v ≤ k + 2, v ≠ 1 ∧ ∀ l, val z l ≠ v) →
        W'.app d z = ω.app d ((fold (k + 1)).app d z)) ∧ W' ≫ p = W :=
    ⟨sq₀.lift, fun d z hz => congrArg (fun f : (Λ[k + 2, 1] : SSet.{u}) ⟶ C =>
      f.app d ⟨z, mem_horn_one.2 hz⟩) sq₀.fac_left, sq₀.fac_right⟩
  choose g hg hg' using fun i => exists_replace_face {v | v ≤ k + 2 ∧ v ≠ 1} (Fin.last (k + 3))
    (fold (k + 2) ≫ σ i) W' Λ[k + 3, 1] (fun d y ⟨v, hv, hy⟩ => by
      refine (hW'₀ d y ⟨v, hv.1, hv.2, fun l => by rw [← val_δ_last]; exact hy l⟩).trans ?_
      refine Eq.trans ?_ (congrArg ((σ i).app d) (fold_δ_last y)).symm
      exact (congrArg (fun f : Δ[k + 1] ⟶ C => f.app d ((fold (k + 1)).app d y)) (hσω i)).symm)
    fun d z hz => by
      obtain ⟨v, hv, hv', hz⟩ := mem_horn_one.1 hz
      by_cases hl : v = k + 3
      · exact .inr fun l h => hz l (h.trans hl.symm)
      · exact .inl ⟨v, ⟨by omega, hv'⟩, hz⟩
  have sq (i) : CommSq (g i) Λ[k + 3, 1].ι p (V i) := ⟨by
    ext d ⟨z, hz⟩
    obtain ⟨v, hv, hv', h⟩ := mem_horn_one.1 hz
    by_cases hl : v = k + 3
    · obtain ⟨y, rfl⟩ := exists_δ (Fin.last (k + 3)) z fun l h' => h l (h'.trans hl.symm)
      refine (congrArg (p.app d) (hg' i d y hz)).trans ?_
      refine (congrArg (fun f : Δ[k + 2] ⟶ O => f.app d y) hW'p).trans ?_
      exact (congrArg (fun f : Δ[k + 2] ⟶ O => f.app d y) (hVW i)).symm
    · refine (congrArg (p.app d) (hg i d ⟨z, hz⟩ ⟨v, ⟨by omega, hv'⟩, h⟩)).trans ?_
      exact app_fold_eq (hV₀ i) (hV i) (eσ i) z ⟨v, by omega, hv', h⟩⟩
  choose V' hV'g hV'p using fun i => (⟨(sq i).lift, (sq i).fac_left, (sq i).fac_right⟩ :
    ∃ V' : Δ[k + 3] ⟶ C, Λ[k + 3, 1].ι ≫ V' = g i ∧ V' ≫ p = V i)
  have hV'₀ (i d) (z : (Δ[k + 3] : SSet.{u}).obj d) (hz : ∃ v ≤ k + 2, v ≠ 1 ∧ ∀ l, val z l ≠ v) :
      (V' i).app d z = (σ i).app d ((fold (k + 2)).app d z) := by
    obtain ⟨v, hv, hv', hz⟩ := hz
    refine Eq.trans ?_ (hg i d ⟨z, mem_horn_one.2 ⟨v, by omega, hv', hz⟩⟩ ⟨v, ⟨hv, hv'⟩, hz⟩)
    rw [← hV'g]
    rfl
  refine ⟨SSet.stdSimplex.δ 1 ≫ W', ?_, ?_, fun i => ⟨SSet.stdSimplex.δ 1 ≫ V' i, ?_, ?_, ?_⟩⟩
  · rw [← hω]
    ext d y
    exact (hW'₀ d _ (exists_ne_δ_one (mem_boundary.1 y.2))).trans
      (congrArg (ω.app d) (fold_δ_one y.1))
  · rw [Category.assoc, hW'p]
    ext d y
    exact (hW d _ ⟨1, le_rfl, by omega, val_δ_ne 1 y⟩).trans (congrArg (τ₀.app d) (fold_δ_one y))
  · rw [← hσ₀]
    ext d y
    obtain ⟨v, hv, hv', h⟩ := mem_horn.1 y.2
    rw [Fin.val_last] at hv'
    exact (hV'₀ i d _ (exists_ne_δ_one ⟨v, by omega, h⟩)).trans
      (congrArg ((σ i).app d) (fold_δ_one y.1))
  · rw [Category.assoc, hV'p]
    ext d y
    exact (hV i d _ ⟨1, le_rfl, by omega, val_δ_ne 1 y⟩).trans
      (congrArg ((τ i).app d) (fold_δ_one y))
  · ext d y
    have hy : (SSet.stdSimplex.δ 1).app d ((SSet.stdSimplex.δ (Fin.last (k + 2))).app d y) =
        (SSet.stdSimplex.δ (Fin.last (k + 3))).app d ((SSet.stdSimplex.δ 1).app d y) :=
      ext_val fun l => by rw [val_δ_last, val_δ 1, val_δ 1, val_δ_last]; rfl
    refine (congrArg ((V' i).app d) hy).trans (Eq.trans ?_ (hg' i d _ (mem_horn_one.2
      ⟨k + 3, by omega, by omega, val_δ_ne (Fin.last (k + 3)) _⟩)))
    rw [← hV'g]
    rfl

end ComplementaryLemmas.TensorFunctor
