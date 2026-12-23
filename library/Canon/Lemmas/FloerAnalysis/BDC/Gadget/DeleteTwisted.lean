/-
Twisted domains of the code without the first arc of a strip.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.DeleteCode
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.TwistedFill
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexDomains

/-!
# Vertices of the code without the first arc of a strip

A twisted domain of a code without deletable crossings fills in to a flat function with the same
twist, index and excess.  When the crossings are the first arc of a strip it gives a domain of a
vertex of the whole code with the second resolution at the strip, and all periodic ones arise in
this way.

## Main results

* `FloerAnalysis.Gadget.IsDeletable.exists_flat_of_isTwisted`: filling in.
* `FloerAnalysis.Gadget.IsStripDeletion.hasDegree_image_iff`: degrees correspond.
* `FloerAnalysis.Gadget.IsStripDeletion.isTorsion_image_iff`: torsion generators correspond.
* `FloerAnalysis.Gadget.IsStripDeletion.periodicDomainsEquiv`: the periodic domains correspond.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour alternation cornerSum)

variable {m m' g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {e : Fin m' → Fin m}
  {ι₁ : Type*} [Fintype ι₁] {a₁ b₁ : ι₁ → Fin m'} {f : Fin m' × ZMod 4 → ℤ}
  {x y : Finset (Fin m')} {w : ι₁ → ℤ}

section Lift

variable (hd : IsDeletable hc (Set.range e) P) (he : Injective e)
include he

omit [Fintype ι₁] in
/-- The excess of the restriction. -/
theorem excess_comp_liftDart (D : Fin m × ZMod 4 → ℤ) (i : ι₁) :
    excess a₁ b₁ (D ∘ liftDart e) x y i =
      excess (e ∘ a₁) (e ∘ b₁) D (x.image e) (y.image e) i := by
  simp only [excess, endCount, cornerSum, comp_apply, liftDart, he.mem_finset_image]

include hd

/-- The twisted index of the restriction of a flat function. -/
theorem IsDeletable.twistedIndex_comp_liftDart {D : Fin m × ZMod 4 → ℤ}
    (hD : IsFlat edge (Set.range e) P D) :
    twistedIndex (isDartCode_deleteEdge (hc := hc) e hd.meets he) a₁ b₁ (D ∘ liftDart e)
        x y w =
      twistedIndex hc (e ∘ a₁) (e ∘ b₁) D (x.image e) (y.image e) w := by
  rw [twistedIndex, twistedIndex, hd.indexSum_comp_liftDart he hD]
  simp only [endCount, comp_apply, he.mem_finset_image]

/-- **A twisted domain fills in to a flat function.** -/
theorem IsDeletable.exists_flat_of_isTwisted
    (hf : IsTwisted (deleteEdge e hd.meets (hc := hc)) (deleteBase hc e P) a₁ b₁ f x y w) :
    ∃ D, IsFlat edge (Set.range e) P D ∧ D ∘ liftDart e = f ∧ ∀ p, alternation D p =
      (if p ∈ y.image e then 1 else 0) - (if p ∈ x.image e then 1 else 0) +
        ∑ i, w i * ((if p = e (a₁ i) then 1 else 0) - (if p = e (b₁ i) then 1 else 0)) := by
  have hD := hd.isFlat_fill (hd.isKeptInvariant_liftFun he hf.1 hf.2.1)
  have hl := hd.fill_liftFun_liftDart he hf.1 hf.2.1
  refine ⟨_, hD, funext hl, fun p => ?_⟩
  by_cases hp : p ∈ Set.range e
  · obtain ⟨q, rfl⟩ := hp
    simp only [he.mem_finset_image, he.eq_iff]
    rw [← hf.2.2 q]
    simp only [alternation, show ∀ j, ((e q, j) : Fin m × ZMod 4) = liftDart e (q, j) from
      fun j => rfl, hl]
  · have hx : ∀ z : Finset (Fin m'), p ∉ z.image e := fun z hz =>
      let ⟨q, _, hq⟩ := mem_image.1 hz; hp ⟨q, hq⟩
    have hne : ∀ q, p ≠ e q := fun q hq => hp ⟨q, hq.symm⟩
    have h0 := hD.balanced hp
    simp only [alternation, if_neg (hx y), if_neg (hx x), if_neg (hne _), sub_self, mul_zero,
      sum_const_zero, add_zero]
    linarith

end Lift

variable {o : Fin m × ZMod 4} {L k N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {a b : ι → Fin m}
  {l : ι} {s : ι → Bool} {φ : ι₁ → ι} {δ : ℤ}

/-- The data of a strip at the pair `l` and of the code without its first arc: `φ` numbers the
other pairs, which lie off the circle of the strip. -/
structure IsStripDeletion (hc : IsDartCode edge circ) (P : Finset (Fin m × ZMod 4))
    (o : Fin m × ZMod 4) (L k N : ℕ) (a b : ι → Fin m) (l : ι) (φ : ι₁ → ι)
    (e : Fin m' → Fin m) (a₁ b₁ : ι₁ → Fin m') : Prop where
  /-- There is a strip. -/
  strip : IsStrip hc o P L k N
  /-- The pair is the end of the first rung. -/
  pair : a l = pt hc o k ∧ b l = pt hc o 0
  /-- The other pairs are off the circle. -/
  other : ∀ l', l' ≠ l → ∀ i < L, pt hc o i ≠ a l' ∧ pt hc o i ≠ b l'
  /-- The other pairs are numbered once. -/
  injective : Injective φ
  /-- The pair itself has no number. -/
  ne : ∀ i, φ i ≠ l
  /-- Every other pair has a number. -/
  exists_eq : ∀ j, j ≠ l → ∃ i, φ i = j
  /-- The first ends of the other pairs. -/
  map_fst : ∀ i, a (φ i) = e (a₁ i)
  /-- The second ends of the other pairs. -/
  map_snd : ∀ i, b (φ i) = e (b₁ i)
  /-- The kept crossings are numbered once. -/
  emb : Injective e
  /-- The crossings of the first arc are deleted. -/
  range_eq : Set.range e = outsideArc hc o k
  /-- They may be deleted. -/
  deletable : IsDeletable hc (Set.range e) P

variable (H : IsStripDeletion hc P o L k N a b l φ e a₁ b₁)
include H

omit [Fintype ι] [Fintype ι₁] [DecidableEq ι] in
theorem IsStripDeletion.extend_self (w : ι₁ → ℤ) : extend φ w 0 l = 0 :=
  extend_apply' _ _ _ fun ⟨i, hi⟩ => H.ne i hi

omit [DecidableEq ι] in
/-- A sum over the other pairs. -/
theorem IsStripDeletion.sum_extend (w : ι₁ → ℤ) (F : ι → ℤ) :
    ∑ j, extend φ w 0 j * F j = ∑ i, w i * F (φ i) := by
  refine (sum_of_injOn φ H.injective.injOn (fun i _ => mem_univ _) (fun j _ hj => ?_)
    fun i _ => by rw [H.injective.extend_apply]).symm
  rcases eq_or_ne j l with rfl | hne
  · rw [H.extend_self, zero_mul]
  · obtain ⟨i, rfl⟩ := H.exists_eq j hne
    exact absurd ⟨i, mem_univ i, rfl⟩ hj

/-- A twisted domain of the code without the first arc as a twisted domain of the code. -/
theorem IsStripDeletion.exists_squareOff
    (hf : IsTwisted (deleteEdge e H.deletable.meets (hc := hc)) (deleteBase hc e P) a₁ b₁ f x y
      w) :
    ∃ D, IsFlat edge (Set.range e) P D ∧ D ∘ liftDart e = f ∧
      IsTwisted edge P a b (squareOff hc o k D) (x.image e) (y.image e)
        (update (extend φ w 0) l (squareGap hc o k D)) ∧
      twistedIndex hc a b (squareOff hc o k D) (x.image e) (y.image e)
          (update (extend φ w 0) l (squareGap hc o k D)) =
        twistedIndex (isDartCode_deleteEdge (hc := hc) e H.deletable.meets H.emb)
          a₁ b₁ f x y w ∧
      (∀ i, excess a b (squareOff hc o k D) (x.image e) (y.image e) (φ i) =
        excess a₁ b₁ f x y i) ∧
      ∀ p q, IsAt hc o L (x.image e) p → IsAt hc o L (y.image e) q →
        excess a b (squareOff hc o k D) (x.image e) (y.image e) l = 2 * squareGap hc o k D := by
  classical
  obtain ⟨D, hD, rfl, heq⟩ := H.deletable.exists_flat_of_isTwisted H.emb hf
  have hD' : IsFlat edge (outsideArc hc o k) P D := H.range_eq ▸ hD
  have hd' : IsDeletable hc (outsideArc hc o k) P := H.range_eq ▸ H.deletable
  have hw := H.extend_self w
  have heq' : ∀ p, alternation D p =
      (if p ∈ y.image e then 1 else 0) - (if p ∈ x.image e then 1 else 0) +
        ∑ j, extend φ w 0 j * ((if p = a j then 1 else 0) - (if p = b j then 1 else 0)) :=
    fun p => by rw [heq, H.sum_extend]; simp only [H.map_fst, H.map_snd]
  refine ⟨D, hD, rfl, H.strip.isTwisted_squareOff H.pair hd' hD' hw heq', ?_, fun i => ?_,
    fun p q hp hq => ?_⟩
  · rw [H.strip.twistedIndex_squareOff H.pair hw,
      H.deletable.twistedIndex_comp_liftDart H.emb hD, twistedIndex, twistedIndex, H.sum_extend]
    simp only [endCount, comp_apply, H.map_fst, H.map_snd]
  · rw [H.strip.excess_squareOff_of_ne (H.other _ (H.ne i)), excess_comp_liftDart H.emb]
    simp only [excess, endCount, comp_apply, H.map_fst, H.map_snd]
  · have key : ∀ {z : Finset (Fin m')} {t : ℕ}, IsAt hc o L (z.image e) t → t ≠ k := by
      intro z t ht htk
      obtain ⟨r, -, hr⟩ := mem_image.1 ((ht.2 t ht.1).2 rfl)
      have hout : pt hc o t ∈ outsideArc hc o k := H.range_eq ▸ ⟨r, hr⟩
      have := H.strip.lt_left
      exact hout t (by omega) htk.le rfl
    exact H.strip.excess_squareOff H.pair hd' hD' hw heq' H.other hp hq (key hp) (key hq)

/-- A domain of a vertex of the code without the first arc. -/
theorem IsStripDeletion.exists_vertexDomain (hs : s l = false)
    (hf : IsVertexDomain (deleteEdge e H.deletable.meets (hc := hc)) (deleteBase hc e P) a₁ b₁
      (s ∘ φ) f x y w) {p q : ℕ} (hp : IsAt hc o L (x.image e) p)
    (hq : IsAt hc o L (y.image e) q) :
    ∃ D, IsFlat edge (Set.range e) P D ∧ D ∘ liftDart e = f ∧
      IsVertexDomain edge P a b s (squareOff hc o k D) (x.image e) (y.image e)
        (update (extend φ w 0) l (squareGap hc o k D)) ∧
      twistedIndex hc a b (squareOff hc o k D) (x.image e) (y.image e)
          (update (extend φ w 0) l (squareGap hc o k D)) =
        twistedIndex (isDartCode_deleteEdge (hc := hc) e H.deletable.meets H.emb) a₁ b₁ f x y
          w := by
  obtain ⟨D, hD, e1, h1, h2, h3, h4⟩ := H.exists_squareOff hf.1
  refine ⟨D, hD, e1, ⟨h1, fun j => ?_⟩, h2⟩
  rcases eq_or_ne j l with rfl | hne
  · rw [h4 p q hp hq, update_self, hs]
    rfl
  · obtain ⟨i, rfl⟩ := H.exists_eq j hne
    rw [h3, hf.2, update_of_ne hne, H.injective.extend_apply, comp_apply]

/-- **Degrees of the code without the first arc.** -/
theorem IsStripDeletion.hasDegree_image (hs : s l = false)
    (hx : IsGenerator (fun p => circ (e p.1, p.2)) x)
    (hy : IsGenerator (fun p => circ (e p.1, p.2)) y)
    (h : HasDegree (isDartCode_deleteEdge (hc := hc) e H.deletable.meets H.emb)
      (deleteBase hc e P) a₁ b₁ (s ∘ φ) x y δ) :
    HasDegree hc P a b s (x.image e) (y.image e) δ := by
  obtain ⟨f, w, hf, rfl⟩ := h
  obtain ⟨p, hp⟩ := H.strip.exists_isAt ((isGenerator_image_iff H.emb x).2 hx)
  obtain ⟨q, hq⟩ := H.strip.exists_isAt ((isGenerator_image_iff H.emb y).2 hy)
  obtain ⟨D, -, -, h1, h2⟩ := H.exists_vertexDomain hs hf hp hq
  exact ⟨_, _, h1, h2⟩

/-- A domain of the vertex, filled in. -/
theorem IsStripDeletion.exists_flat_vertexDomain (hs : s l = false)
    {q : Fin m × ZMod 4 → ℤ} {c : ι → ℤ}
    (hq : IsVertexDomain edge P a b s q (x.image e) (y.image e) c) :
    IsFlat edge (Set.range e) P (q + c l • bump hc o k) ∧
      squareOff hc o k (q + c l • bump hc o k) = q ∧
      squareGap hc o k (q + c l • bump hc o k) = c l ∧
      IsVertexDomain (deleteEdge e H.deletable.meets (hc := hc)) (deleteBase hc e P) a₁ b₁
        (s ∘ φ) ((q + c l • bump hc o k) ∘ liftDart e) x y (c ∘ φ) ∧
      twistedIndex hc a b q (x.image e) (y.image e) c =
        twistedIndex (isDartCode_deleteEdge (hc := hc) e H.deletable.meets H.emb) a₁ b₁
          ((q + c l • bump hc o k) ∘ liftDart e) x y (c ∘ φ) := by
  classical
  have hout : ∀ i, 1 ≤ i → i ≤ k → pt hc o i ∉ x.image e ∧ pt hc o i ∉ y.image e := by
    intro i h1 h2
    constructor <;> intro hi <;> obtain ⟨r, -, hr⟩ := mem_image.1 hi <;>
      exact (H.range_eq ▸ ⟨r, hr⟩ : pt hc o i ∈ outsideArc hc o k) i h1 h2 rfl
  obtain ⟨D, hD', h1, h2, heq⟩ := H.strip.exists_flat_of_excess H.pair H.other hout hq.1
    (by rw [hq.2, hs]; rfl)
  obtain rfl : D = q + c l • bump hc o k := by
    rw [← h1]
    funext d
    simp [squareOff_apply, h2]
  have hD : IsFlat edge (Set.range e) P _ := H.range_eq.symm ▸ hD'
  have ext' : update c l 0 = extend φ (c ∘ φ) 0 := funext fun j => by
    rcases eq_or_ne j l with rfl | hne
    · rw [update_self, H.extend_self]
    · obtain ⟨i, rfl⟩ := H.exists_eq j hne
      rw [update_of_ne hne, H.injective.extend_apply, comp_apply]
  refine ⟨hD, h1, h2, ⟨⟨(H.deletable.comp_liftDart_invariant hD).1,
    (H.deletable.comp_liftDart_invariant hD).2, fun r => ?_⟩, fun i => ?_⟩, ?_⟩
  · have e1 := heq (e r)
    rw [ext', H.sum_extend] at e1
    simp only [H.map_fst, H.map_snd, H.emb.eq_iff, H.emb.mem_finset_image] at e1
    exact e1
  · rw [excess_comp_liftDart H.emb]
    have e1 : excess a b (squareOff hc o k (q + c l • bump hc o k)) (x.image e) (y.image e) (φ i) =
        excess a b (q + c l • bump hc o k) (x.image e) (y.image e) (φ i) :=
      H.strip.excess_squareOff_of_ne (H.other _ (H.ne i)) _
    rw [h1, hq.2] at e1
    rw [comp_apply, comp_apply, e1]
    simp only [excess, endCount, comp_apply, H.map_fst, H.map_snd]
  · have key := H.strip.twistedIndex_squareOff (x := x.image e) (y := y.image e)
      (D := q + c l • bump hc o k) H.pair (w := update c l 0) (update_self ..)
    rw [h1, h2, update_idem, update_eq_self, ext'] at key
    rw [key, H.deletable.twistedIndex_comp_liftDart H.emb hD, twistedIndex, twistedIndex,
      H.sum_extend]
    simp only [endCount, comp_apply, H.map_fst, H.map_snd]

/-- **Degrees in the code without the first arc** are those of the vertex of the code. -/
theorem IsStripDeletion.hasDegree_image_iff (hs : s l = false)
    (hx : IsGenerator (fun p => circ (e p.1, p.2)) x)
    (hy : IsGenerator (fun p => circ (e p.1, p.2)) y) :
    HasDegree hc P a b s (x.image e) (y.image e) δ ↔
      HasDegree (isDartCode_deleteEdge (hc := hc) e H.deletable.meets H.emb)
        (deleteBase hc e P) a₁ b₁ (s ∘ φ) x y δ := by
  refine ⟨?_, H.hasDegree_image hs hx hy⟩
  rintro ⟨q, c, hq, rfl⟩
  obtain ⟨-, -, -, hv, hi⟩ := H.exists_flat_vertexDomain hs hq
  exact ⟨_, _, hv, hi.symm⟩

/-- A periodic domain of the vertex, filled in. -/
theorem IsStripDeletion.exists_flat_periodic (hs : s l = false)
    {q : Fin m × ZMod 4 → ℤ} {c : ι → ℤ} (hq : IsVertexDomain edge P a b s q ∅ ∅ c) :
    IsFlat edge (Set.range e) P (q + c l • bump hc o k) ∧
      squareOff hc o k (q + c l • bump hc o k) = q ∧
      squareGap hc o k (q + c l • bump hc o k) = c l ∧
      IsVertexDomain (deleteEdge e H.deletable.meets (hc := hc)) (deleteBase hc e P) a₁ b₁
        (s ∘ φ) ((q + c l • bump hc o k) ∘ liftDart e) ∅ ∅ (c ∘ φ) := by
  obtain ⟨h0, h1, h2, h3, -⟩ := H.exists_flat_vertexDomain (x := ∅) (y := ∅) hs
    (q := q) (c := c) (by simpa using hq)
  exact ⟨h0, h1, h2, h3⟩

/-- **Torsion generators of the code without the first arc** are those of the vertex. -/
theorem IsStripDeletion.isTorsion_image_iff (hs : s l = false)
    (hx : IsGenerator (fun p => circ (e p.1, p.2)) x) :
    IsTorsion hc P a b s (x.image e) ↔
      IsTorsion (isDartCode_deleteEdge (hc := hc) e H.deletable.meets H.emb)
        (deleteBase hc e P) a₁ b₁ (s ∘ φ) x := by
  classical
  constructor
  · intro h f w hf
    obtain ⟨p, hp⟩ := H.strip.exists_isAt ((isGenerator_image_iff H.emb x).2 hx)
    obtain ⟨D, -, -, hv, hi⟩ := H.exists_vertexDomain hs (hf.loop x) hp hp
    rw [← hi]
    refine h _ _ ⟨⟨hv.1.1, hv.1.2.1, fun r => by simpa using hv.1.2.2 r⟩, fun j => ?_⟩
    rw [excess_self _ ∅ (x.image e)]
    exact hv.2 j
  · intro h q c hq
    obtain ⟨-, -, -, hv, hi⟩ := H.exists_flat_vertexDomain (x := x) (y := x) hs (hq.loop _)
    rw [hi]
    exact h _ _ (by simpa using (H.exists_flat_periodic hs hq).2.2.2)

/-- **The periodic domains correspond**, when some generator lies off the first arc. -/
noncomputable def IsStripDeletion.periodicDomainsEquiv (hs : s l = false)
    (hx : IsGenerator (fun p => circ (e p.1, p.2)) x) :
    periodicDomains edge P a b s ≃ₗ[ℤ]
      periodicDomains (deleteEdge e H.deletable.meets (hc := hc)) (deleteBase hc e P) a₁ b₁
        (s ∘ φ) :=
  LinearEquiv.ofBijective
    { toFun := fun p => ⟨((p.1.1 + p.1.2 l • bump hc o k) ∘ liftDart e, p.1.2 ∘ φ),
        (H.exists_flat_periodic hs p.2).2.2.2⟩
      map_add' := fun p q => Subtype.ext <| Prod.ext
        (funext fun d => by simp; ring) rfl
      map_smul' := fun r p => Subtype.ext <| Prod.ext
        (funext fun d => by simp; ring) rfl } <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro p hp
      obtain ⟨hD, h1, h2, -⟩ := H.exists_flat_periodic hs p.2
      have e1 : (p.1.1 + p.1.2 l • bump hc o k) ∘ liftDart e = 0 :=
        congrArg (fun z => z.1.1) hp
      have e2 : p.1.2 ∘ φ = 0 := congrArg (fun z => z.1.2) hp
      have e3 := H.deletable.fill_liftFun_comp H.emb hD
      rw [e1] at e3
      have e4 : p.1.1 + p.1.2 l • bump hc o k = 0 := by
        rw [← e3]
        funext d
        simp [fill, liftFun, Function.extend]
      rw [e4] at h1 h2
      refine Subtype.ext (Prod.ext ?_ (funext fun j => ?_))
      · rw [← h1]
        funext d
        simp [squareOff_apply, squareGap]
      · rcases eq_or_ne j l with rfl | hne
        · rw [← h2]
          simp [squareGap]
        · obtain ⟨i, rfl⟩ := H.exists_eq j hne
          exact congrFun e2 i
    · rintro ⟨⟨f, w⟩, hf⟩
      have hf' : IsVertexDomain _ _ a₁ b₁ (s ∘ φ) f ∅ ∅ w := hf
      obtain ⟨p, hp⟩ := H.strip.exists_isAt ((isGenerator_image_iff H.emb x).2 hx)
      obtain ⟨D, -, hDf, hv, -⟩ := H.exists_vertexDomain hs (hf'.loop x) hp hp
      have hv0 : IsVertexDomain edge P a b s (squareOff hc o k D) ∅ ∅
          (update (extend φ w 0) l (squareGap hc o k D)) := by
        refine ⟨⟨hv.1.1, hv.1.2.1, fun r => ?_⟩, fun j => ?_⟩
        swap
        · rw [excess_self _ ∅ (x.image e)]
          exact hv.2 j
        have := hv.1.2.2 r
        simp only [notMem_empty, if_false, sub_self, zero_add] at this ⊢
        exact this
      refine ⟨⟨(squareOff hc o k D, update (extend φ w 0) l (squareGap hc o k D)), hv0⟩,
        Subtype.ext (Prod.ext ?_ (funext fun i => ?_))⟩
      · show (squareOff hc o k D + update (extend φ w 0) l (squareGap hc o k D) l •
          bump hc o k) ∘ liftDart e = f
        rw [← hDf, update_self]
        funext d
        simp [squareOff_apply]
      · show update (extend φ w 0) l (squareGap hc o k D) (φ i) = w i
        rw [update_of_ne (H.ne i), H.injective.extend_apply]

end FloerAnalysis.Gadget
