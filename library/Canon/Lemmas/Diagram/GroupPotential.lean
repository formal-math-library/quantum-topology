/-
Group-valued potentials on the regions of a planar code.
-/
import Canon.Lemmas.Diagram.ConnectSumSplit
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Pieces
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded

/-!
# Group-valued potentials on the regions of a planar code

Let `M` give an element of a group to every dart of a connected code, inverse elements to the two
ends of an arc, and elements with product `1` to the four darts around every crossing.  Then `M`
is a coboundary: there is a function `Y` on the corners, constant along every region, with
`Y d = M d * Y (rot d)`.

A spanning tree of the graph of regions gives `Y` with this equation on its arcs.  The other arcs
are one fewer than the crossings and, the code being drawn on the sphere, they connect all
crossings; so they form a tree, and the equation holds on each of them by induction from the
leaves.

## Main results

* `Diagram.PD.exists_groupPotential`: the potential exists, with any corner sent to `1`.
-/

namespace Diagram

namespace PD

section Tree

variable {V X : Type*}

/-- In a rooted tree of darts, given by a height and a dart towards the root at every other
vertex, an inverse-symmetric function that lives on the tree and cannot be non-trivial at exactly
one dart of a vertex is trivial. -/
theorem eq_one_of_supported_tree [Finite V] {G : Type*} [Group G] (p : X → V) (e : X → X) (r : V)
    (h : V → ℕ) (pd : V → X) (hp : ∀ v, v ≠ r → p (pd v) = v)
    (hlt : ∀ v, v ≠ r → h (p (e (pd v))) < h v) (f : X → G) (hf : ∀ x, f (e x) = (f x)⁻¹)
    (hsupp : ∀ x, f x ≠ 1 → ∃ v, v ≠ r ∧ (x = pd v ∨ x = e (pd v)))
    (hloc : ∀ x, (∀ y, p y = p x → y ≠ x → f y = 1) → f x = 1) (x : X) : f x = 1 := by
  have key : ∀ v, v ≠ r → f (pd v) = 1 := by
    by_contra! hcon
    obtain ⟨v, hv, hmax⟩ := Set.exists_max_image {v | v ≠ r ∧ f (pd v) ≠ 1} h (Set.toFinite _)
      hcon
    refine hv.2 (hloc _ fun y hy hne => by_contra fun hfy => ?_)
    rw [hp v hv.1] at hy
    obtain ⟨w, hw, rfl | rfl⟩ := hsupp y hfy
    · exact hne (congrArg pd ((hp w hw).symm.trans hy))
    · have h1 := hlt w hw
      rw [hy] at h1
      have h2 := hmax w ⟨hw, fun h0 => hfy (by rw [hf, h0, inv_one])⟩
      omega
  by_contra hx
  obtain ⟨v, hv, rfl | rfl⟩ := hsupp x hx
  · exact hx (key v hv)
  · exact hx (by rw [hf, key v hv, inv_one])

/-- If every vertex is reached from `r` along allowed darts, there is a tree of allowed darts
rooted at `r`. -/
theorem exists_tree_of_reflTransGen [Nonempty X] (p : X → V) (e : X → X) (r : V) (A : X → Prop)
    (hr : ∀ v, Relation.ReflTransGen (fun a b => ∃ x, A x ∧ p x = b ∧ p (e x) = a) r v) :
    ∃ (h : V → ℕ) (pd : V → X),
      ∀ v, v ≠ r → p (pd v) = v ∧ h (p (e (pd v))) < h v ∧ A (pd v) := by
  classical
  let R : ℕ → V → Prop := fun k => Nat.rec (motive := fun _ => V → Prop) (fun v => v = r)
    (fun _ prev v => prev v ∨ ∃ x, A x ∧ p x = v ∧ prev (p (e x))) k
  have hR : ∀ v, ∃ k, R k v := fun v => by
    induction hr v with
    | refl => exact ⟨0, rfl⟩
    | tail _ hab ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨x, hA, hb, ha⟩ := hab
      exact ⟨k + 1, Or.inr ⟨x, hA, hb, ha ▸ hk⟩⟩
  let h : V → ℕ := fun v => Nat.find (hR v)
  have hstep : ∀ v, v ≠ r → ∃ x, p x = v ∧ h (p (e x)) < h v ∧ A x := by
    intro v hv
    show ∃ x, p x = v ∧ Nat.find (hR (p (e x))) < Nat.find (hR v) ∧ A x
    have h0 := Nat.find_spec (hR v)
    cases hk : Nat.find (hR v) with
    | zero => rw [hk] at h0; exact absurd h0 hv
    | succ k =>
      rw [hk] at h0
      rcases h0 with h0 | ⟨x, hA, hx, hprev⟩
      · exact absurd (Nat.find_le h0 : Nat.find (hR v) ≤ k) (by omega)
      · exact ⟨x, hx, Nat.lt_succ_of_le (Nat.find_le hprev), hA⟩
  choose f hf1 hf2 hf3 using hstep
  refine ⟨h,
    fun v => if hv : v = r then Classical.arbitrary X else f v hv, fun v hv => ?_⟩
  simp only [dif_neg hv]
  exact ⟨hf1 v hv, hf2 v hv, hf3 v hv⟩

/-- A rooted tree of darts on a finite set of vertices has two darts for each vertex but the
root. -/
theorem ncard_tree_darts [Fintype V] [Finite X] (p : X → V)
    (e : X → X) (he : ∀ x, e (e x) = x) (r : V) (h : V → ℕ) (pd : V → X)
    (hp : ∀ v, v ≠ r → p (pd v) = v) (hlt : ∀ v, v ≠ r → h (p (e (pd v))) < h v) :
    {x | ∃ v, v ≠ r ∧ (x = pd v ∨ x = e (pd v))}.ncard = 2 * (Fintype.card V - 1) := by
  have hset : {x | ∃ v, v ≠ r ∧ (x = pd v ∨ x = e (pd v))} =
      pd '' {r}ᶜ ∪ (e ∘ pd) '' {r}ᶜ := by
    ext x
    simp [and_or_left, exists_or, eq_comm]
  have hinj : Set.InjOn pd {r}ᶜ := fun v hv w hw hvw => by
    rw [← hp v hv, hvw, hp w hw]
  have hdisj : Disjoint (pd '' {r}ᶜ) ((e ∘ pd) '' {r}ᶜ) := by
    rw [Set.disjoint_left]
    rintro x ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
    have h1 := hlt w hw
    rw [show e (pd w) = pd v from hwv, hp v hv] at h1
    have h2 := hlt v hv
    rw [← show e (pd w) = pd v from hwv, he, hp w hw] at h2
    omega
  have hinj' : Set.InjOn (e ∘ pd) {r}ᶜ := fun v hv w hw hvw =>
    hinj hv hw (by simpa [he] using congrArg e hvw)
  rw [hset, Set.ncard_union_eq hdisj, hinj.ncard_image, hinj'.ncard_image, Set.ncard_compl,
    Nat.card_eq_fintype_card, Set.ncard_singleton, two_mul]

end Tree

variable {D : PD}

/-- The regions of a connected code are joined across its arcs. -/
theorem reflTransGen_regions (hc : D.IsConnected) (d₀ : D.Dart)
    (F : Quotient (Equiv.Perm.SameCycle.setoid D.nextCorner)) :
    Relation.ReflTransGen (fun a b => ∃ x : D.Dart, True ∧
      (⟦x⟧ : Quotient (Equiv.Perm.SameCycle.setoid D.nextCorner)) = b ∧ ⟦D.edge x⟧ = a) ⟦d₀⟧ F := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep F
  set R := fun a b : Quotient (Equiv.Perm.SameCycle.setoid D.nextCorner) =>
    ∃ x : D.Dart, True ∧ ⟦x⟧ = b ∧ ⟦D.edge x⟧ = a
  have hrot : ∀ x : D.Dart, R ⟦x⟧ ⟦D.rot x⟧ := fun x => ⟨D.edge x, trivial,
    Quotient.sound (⟨1, by rw [zpow_one]; exact congrArg D.rot (D.edge_edge x)⟩ :
      D.nextCorner.SameCycle (D.edge x) (D.rot x)),
    congrArg _ (D.edge_edge x)⟩
  have hedge : ∀ x : D.Dart, R ⟦D.edge x⟧ ⟦x⟧ := fun x => ⟨x, trivial, rfl, rfl⟩
  have hturn : ∀ (c : D.Crossing) (i : ZMod 4) (k : ℕ),
      Relation.ReflTransGen R ⟦(c, i)⟧ ⟦(c, i + (k : ZMod 4))⟧ := by
    intro c i k
    induction k with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.tail (hrot (c, i + k))
  have hround : ∀ (c : D.Crossing) (i j : ZMod 4), Relation.ReflTransGen R ⟦(c, i)⟧ ⟦(c, j)⟧ := by
    intro c i j
    have := hturn c i (j - i).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  suffices ∀ c, ∀ i, Relation.ReflTransGen R ⟦d₀⟧ ⟦(c, i)⟧ from this d.1 d.2
  intro c
  induction (hc.loops_eq_zero_and_reflTransGen d₀.1).2 c with
  | refl => exact fun i => hround _ _ _
  | @tail a b _ hab ih =>
    obtain ⟨i, rfl⟩ := hab
    intro j
    refine (ih i).trans (Relation.ReflTransGen.head ?_ (hround _ (D.edge (a, i)).2 j))
    simpa [D.edge_edge] using hedge (D.edge (a, i))

/-- **Group-valued potentials on the regions.**  Let `M` give inverse elements of a group to the
two ends of every arc of a connected code and elements with product `1` to the four darts around
every crossing.  Then some function on the corners is constant along the regions, is `1` at a
given corner and has `M` as coboundary. -/
theorem exists_groupPotential (hc : D.IsConnected) {W : Type*} [Group W] (M : D.Dart → W)
    (hedge : ∀ d, M (D.edge d) = (M d)⁻¹)
    (hcross : ∀ d, M d * M (D.rot d) * M (D.rot (D.rot d)) * M (D.rot (D.rot (D.rot d))) = 1)
    (d₀ : D.Dart) :
    ∃ Y : D.Dart → W, Y d₀ = 1 ∧ (∀ d, Y (D.nextCorner d) = Y d) ∧
      ∀ d, Y d = M d * Y (D.rot d) := by
  classical
  have : Nonempty D.Dart := ⟨d₀⟩
  set s := Equiv.Perm.SameCycle.setoid D.nextCorner
  let p : D.Dart → Quotient s := fun d => ⟦d⟧
  have hnext : ∀ d, p (D.nextCorner d) = p d := fun d =>
    Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _))
  -- a spanning tree of the regions, and the potential along it
  obtain ⟨h, pd, htree⟩ := exists_tree_of_reflTransGen p D.edge (p d₀) (fun _ => True)
    fun F => reflTransGen_regions hc d₀ F
  let Y₁ : Quotient s → W := (measure h).wf.fix fun v IH =>
    if hv : v = p d₀ then 1 else M (pd v) * IH (p (D.edge (pd v))) (htree v hv).2.1
  have hY0 : Y₁ (p d₀) = 1 := by simp only [Y₁]; rw [WellFounded.fix_eq, dif_pos rfl]
  have hY1 : ∀ v, v ≠ p d₀ → Y₁ v = M (pd v) * Y₁ (p (D.edge (pd v))) := fun v hv => by
    simp only [Y₁]
    rw [WellFounded.fix_eq, dif_neg hv]
  let Y : D.Dart → W := fun d => Y₁ (p d)
  have hYnext : ∀ d, Y (D.nextCorner d) = Y d := fun d => congrArg Y₁ (hnext d)
  have hYrot : ∀ d, Y (D.rot d) = Y (D.edge d) := fun d => by
    conv_lhs => rw [← D.edge_edge d]
    exact hYnext (D.edge d)
  -- the defect
  let K : D.Dart → W := fun d => (Y d)⁻¹ * M d * Y (D.rot d)
  have hKedge : ∀ d, K (D.edge d) = (K d)⁻¹ := fun d => by
    simp only [K, mul_inv_rev, inv_inv, hedge, hYrot, D.edge_edge, mul_assoc]
  have hKtree : ∀ v, v ≠ p d₀ → K (pd v) = 1 := fun v hv => by
    have h1 : Y (pd v) = M (pd v) * Y (D.edge (pd v)) := by
      show Y₁ (p (pd v)) = _
      rw [(htree v hv).1]
      exact hY1 v hv
    simp only [K, hYrot, h1]
    group
  let T : D.Dart → Prop := fun x => ∃ v, v ≠ p d₀ ∧ (x = pd v ∨ x = D.edge (pd v))
  have hTedge : ∀ x, T x → T (D.edge x) := by
    rintro x ⟨v, hv, rfl | rfl⟩
    · exact ⟨v, hv, Or.inr rfl⟩
    · exact ⟨v, hv, Or.inl (D.edge_edge _)⟩
  -- the other arcs connect the crossings
  have hconn : ∀ c, Relation.ReflTransGen
      (fun a b => ∃ x : D.Dart, ¬T x ∧ x.1 = b ∧ (D.edge x).1 = a) d₀.1 c := by
    set R := fun a b : D.Crossing => ∃ x : D.Dart, ¬T x ∧ x.1 = b ∧ (D.edge x).1 = a
    let χ : D.Crossing → ℤ := fun c => if Relation.ReflTransGen R d₀.1 c then 1 else 0
    let z : D.Dart → Multiplicative ℤ := fun x =>
      Multiplicative.ofAdd (χ x.1 - χ (D.edge x).1)
    have hz : ∀ x, z x = 1 := by
      refine eq_one_of_supported_tree p D.edge (p d₀) h pd (fun v hv => (htree v hv).1)
        (fun v hv => (htree v hv).2.1) z (fun x => ?_) (fun x hx => by_contra fun hT => hx ?_)
        fun x hx => ?_
      · simp only [z, D.edge_edge, ← ofAdd_neg, neg_sub]
      · have h1 : R x.1 (D.edge x).1 :=
          ⟨D.edge x, fun ht => hT (D.edge_edge x ▸ hTedge _ ht), rfl, by rw [D.edge_edge]⟩
        have h2 : R (D.edge x).1 x.1 := ⟨x, hT, rfl, rfl⟩
        have hiff : Relation.ReflTransGen R d₀.1 x.1 ↔ Relation.ReflTransGen R d₀.1 (D.edge x).1 :=
          ⟨fun ha => ha.tail h1, fun ha => ha.tail h2⟩
        simp only [z, χ, hiff, sub_self, ofAdd_zero]
      · have hsum : ∑ y ∈ Finset.univ.filter (fun y => p y = p x),
            (χ y.1 - χ (D.edge y).1) = 0 := by
          rw [Finset.sum_sub_distrib, sub_eq_zero]
          symm
          refine Finset.sum_equiv D.nextCorner (fun y => ?_) fun y _ => ?_
          · simp [hnext]
          · rfl
        rw [Finset.sum_eq_single_of_mem x (by simp) fun y hy hne => show χ y.1 - χ (D.edge y).1 = 0
          from congrArg Multiplicative.toAdd (hx y (Finset.mem_filter.1 hy).2 hne)] at hsum
        simp only [z, hsum, ofAdd_zero]
    intro c
    induction (hc.loops_eq_zero_and_reflTransGen d₀.1).2 c with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      obtain ⟨i, rfl⟩ := hab
      by_contra hb
      have := hz (a, i)
      simp [z, χ, if_pos ih, if_neg hb] at this
  obtain ⟨g, cd, hctree⟩ := exists_tree_of_reflTransGen Prod.fst D.edge d₀.1 (fun x => ¬T x) hconn
  -- by Euler's formula the two trees have all the darts
  have hall : ∀ x, T x ∨ ∃ c, c ≠ d₀.1 ∧ (x = cd c ∨ x = D.edge (cd c)) := by
    have h1 := ncard_tree_darts p D.edge D.edge_edge (p d₀) h pd (fun v hv => (htree v hv).1)
      fun v hv => (htree v hv).2.1
    have h2 := ncard_tree_darts Prod.fst D.edge D.edge_edge d₀.1 g cd
      (fun v hv => (hctree v hv).1) fun v hv => (hctree v hv).2.1
    have hdisj : Disjoint {x | T x}
        {x | ∃ c, c ≠ d₀.1 ∧ (x = cd c ∨ x = D.edge (cd c))} := by
      rw [Set.disjoint_left]
      rintro x hx ⟨c, hc', rfl | rfl⟩
      · exact (hctree c hc').2.2 hx
      · exact (hctree c hc').2.2 (D.edge_edge (cd c) ▸ hTedge _ hx)
    have hF : Fintype.card (Quotient s) = D.numCrossings + 2 := by
      have hn : D.numFaces = Nat.card (Quotient s) := numCycles_eq_natCard_sameCycle D.nextCorner
      have hp1 := D.isConnected_iff_numPieces_add_loops.1 hc
      have hp2 := D.numPieces_pos_iff.2 d₀.1.pos
      have := D.numFaces_eq
      rw [Nat.card_eq_fintype_card] at hn
      omega
    have hu := Set.ncard_union_eq hdisj
    rw [h1, h2, hF, Fintype.card_fin] at hu
    intro x
    refine (Set.eq_univ_iff_forall (s := {x | T x} ∪
      {x | ∃ c, c ≠ d₀.1 ∧ (x = cd c ∨ x = D.edge (cd c))})).1 ?_ x
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    have := d₀.1.pos
    refine le_of_le_of_eq ?_ hu.symm
    omega
  have hK : ∀ x, K x = 1 := by
    refine eq_one_of_supported_tree Prod.fst D.edge d₀.1 g cd (fun v hv => (hctree v hv).1)
      (fun v hv => (hctree v hv).2.1) K hKedge (fun x hx => (hall x).resolve_left ?_) fun x hx => ?_
    · rintro ⟨v, hv, rfl | rfl⟩
      · exact hx (hKtree v hv)
      · exact hx (by rw [hKedge, hKtree v hv, inv_one])
    · have hne : ∀ j : ZMod 4, j ≠ 0 → K (x.1, x.2 + j) = 1 := fun j hj =>
        hx _ rfl fun e => hj (by simpa using congrArg Prod.snd e)
      have e1 : K (D.rot x) = 1 := hne 1 (by decide)
      have e2 : K (D.rot (D.rot x)) = 1 := by
        have := hne 2 (by decide)
        rwa [show D.rot (D.rot x) = (x.1, x.2 + 2) from Prod.ext rfl (by
          show x.2 + 1 + 1 = x.2 + 2; ring)]
      have e3 : K (D.rot (D.rot (D.rot x))) = 1 := by
        have := hne 3 (by decide)
        rwa [show D.rot (D.rot (D.rot x)) = (x.1, x.2 + 3) from Prod.ext rfl (by
          show x.2 + 1 + 1 + 1 = x.2 + 3; ring)]
      have e4 : D.rot (D.rot (D.rot (D.rot x))) = x := Prod.ext rfl (by
        show x.2 + 1 + 1 + 1 + 1 = x.2
        rw [add_assoc, add_assoc, add_assoc, show (1 : ZMod 4) + (1 + (1 + 1)) = 0 by decide,
          add_zero])
      have hprod : K x * K (D.rot x) * K (D.rot (D.rot x)) * K (D.rot (D.rot (D.rot x))) =
          (Y x)⁻¹ * (M x * M (D.rot x) * M (D.rot (D.rot x)) * M (D.rot (D.rot (D.rot x)))) *
            Y (D.rot (D.rot (D.rot (D.rot x)))) := by
        simp only [K, mul_assoc, mul_inv_cancel_left]
      rw [e1, e2, e3, e4, hcross, mul_one, mul_one, mul_one, mul_one, inv_mul_cancel] at hprod
      exact hprod
  refine ⟨Y, hY0, hYnext, fun d => ?_⟩
  have := hK d
  simp only [K, mul_assoc] at this
  rw [inv_mul_eq_one] at this
  exact this

end PD

end Diagram
