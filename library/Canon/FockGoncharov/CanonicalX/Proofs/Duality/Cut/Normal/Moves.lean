import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Normal.Flip
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Petal

/-!
# Moves at a loop of a band chart

A loop at an original hole whose stem ends next to a band side, or next to a second such loop,
gives by a few flips a chart with one band more.

## Main results

* `exists_more_bands_of_band`, `exists_more_bands_of_loop`: the two words.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} {Γ : TrivalentRibbonGraph E} {B : Finset E}

/-- An edge whose other end is not at the vertex of the first is no loop. -/
theorem IsVertex.not_isLoop {a p q : E × Bool} (h : IsVertex Γ a p q) (hp : otherEnd a ≠ p)
    (hq : otherEnd a ≠ q) : ¬ Γ.IsLoop a.1 := fun hl => by
  rcases h.of_sameVertex (sameVertex_otherEnd hl) with e | e | e
  · exact otherEnd_ne a e
  · exact hp e
  · exact hq e

/-- A set that contains the last end of each of its vertices is left only from inside. -/
theorem rot_notMem {S : Set (E × Bool)} (hS : ∀ s ∈ S, Γ.rot (Γ.rot s) ∈ S) {z : E × Bool}
    (hz : z ∉ S) : Γ.rot z ∉ S := fun h => hz (Γ.rot_rot_rot z ▸ hS _ h)

/-- The edges at a vertex where the edge of `x` arrives, followed by `c` and `p`, are different
when the first two are no loops. -/
theorem fst_ne_of_fork {x c p : E × Bool} (hN : IsVertex Γ (otherEnd x) c p)
    (hx : ¬ Γ.IsLoop x.1) (hc : ¬ Γ.IsLoop c.1) : x.1 ≠ c.1 ∧ p.1 ≠ x.1 ∧ p.1 ≠ c.1 := by
  obtain ⟨n1, n2, n3⟩ := hN.ne
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rcases Reversal.eq_or_eq_otherEnd e.symm with h | h
    · have hs : SameVertex Γ (otherEnd x) c := Or.inr (Or.inl hN.1.symm)
      rw [h] at hs
      exact hx (isLoop_of_sameVertex hs.symm)
    · exact n1 h.symm
  · rcases Reversal.eq_or_eq_otherEnd e with h | h
    · have hs : SameVertex Γ (otherEnd x) p := Or.inr (Or.inr (by rw [hN.1, hN.2]))
      rw [h] at hs
      exact hx (isLoop_of_sameVertex hs.symm)
    · exact n3 h
  · rcases Reversal.eq_or_eq_otherEnd e with h | h
    · exact n2 h.symm
    · exact hc (isLoop_of_sameVertex (by rw [← h]; exact Or.inr (Or.inl hN.2.symm)))

/-- A vertex with two ends on bands and a third edge that is no loop has one free end. -/
theorem IsVertex.single_free {a b d : E × Bool} (h : IsVertex Γ a b d) (n₁ : otherEnd d ≠ a)
    (n₂ : otherEnd d ≠ b) (ha : a.1 ∈ B) (hb : b.1 ∈ B) (hd : d.1 ∉ B) (z : E × Bool)
    (hz : z = a ∨ z = b ∨ z = d) :
    ∃ f, SameVertex Γ z f ∧ IsTreeEdge Γ B f.1 ∧
      ∀ w, SameVertex Γ f w → w ≠ f → ¬ IsTreeEdge Γ B w.1 := by
  refine ⟨d, ?_, ⟨h.rotate.rotate.not_isLoop n₁ n₂, hd⟩, fun w hw hne hf => ?_⟩
  · rcases hz with rfl | rfl | rfl
    · exact Or.inr (Or.inr (by rw [h.1, h.2]))
    · exact Or.inr (Or.inl h.2.symm)
    · exact SameVertex.refl _ _
  · rcases h.rotate.rotate.of_sameVertex hw with rfl | rfl | rfl
    · exact hne rfl
    · exact hf.2 ha
    · exact hf.2 hb

variable [DecidableEq E]

/-- **A loop next to a band side.** The stem `x` of the loop of `y` arrives between the parent
`p` and the stem `c` of the band side `u`, `v`; four flips give two bands in place of one. -/
theorem exists_more_bands_of_band (hc : IsBandChart Γ B) {y x c p u v : E × Bool}
    (hy : IsVertex Γ y (otherEnd y) x) (hN : IsVertex Γ (otherEnd x) c p)
    (hM : IsVertex Γ (otherEnd c) u v) (hx : IsTreeEdge Γ B x.1) (hcf : IsTreeEdge Γ B c.1)
    (hp : IsTreeEdge Γ B p.1) (hu : u.1 ∈ B) (hv : v.1 ∈ B) (hb : IsBand Γ v.1 u.1) :
    ∃ (w : List E) (B' : Finset E), IsBandChart (flips Γ w) B' ∧ B.card + 2 ≤ B'.card := by
  have hyl : Γ.IsLoop y.1 := (Reversal.isLoop_iff_rot Γ y).2 (Or.inl hy.1)
  have hou : Γ.rot (otherEnd u) = otherEnd v := by
    rcases Reversal.eq_or_eq_otherEnd (show (Γ.rot (otherEnd u)).1 = v.1 from hb.rot_fst _)
      with e | e
    · exact absurd (Γ.rot.injective (e.trans hM.2.symm)) (otherEnd_ne u)
    · exact e
  set g := Γ.rot (otherEnd v) with hg
  have hM' : IsVertex Γ (otherEnd u) (otherEnd v) g := ⟨hou, rfl⟩
  have hgf : IsTreeEdge Γ B g.1 := by
    obtain ⟨f, hf, hff⟩ := hc.exists_free (show (otherEnd u).1 ∈ B from hu)
    rcases hM'.of_sameVertex hf with rfl | rfl | rfl
    · exact absurd hu hff.2
    · exact absurd hv hff.2
    · exact hff
  -- the edges and ends that differ
  have nyB : ∀ z : E × Bool, z.1 ∈ B → y.1 ≠ z.1 := fun z hz e => hc.not_isLoop hz (e ▸ hyl)
  have nyF : ∀ z : E × Bool, IsTreeEdge Γ B z.1 → y.1 ≠ z.1 := fun z hz e => hz.1 (e ▸ hyl)
  have nFB : ∀ z z' : E × Bool, IsTreeEdge Γ B z.1 → z'.1 ∈ B → z.1 ≠ z'.1 := fun z z' hz hz' e =>
    hz.2 (Finset.mem_coe.2 (e ▸ hz'))
  have nuv : u.1 ≠ v.1 := hb.ne.symm
  obtain ⟨nxc, nxp, ncp⟩ := fst_ne_of_fork hN hx.1 hcf.1
  have ngx : g.1 ≠ x.1 := fun e => by
    rcases Reversal.eq_or_eq_otherEnd e with h | h
    · exact (nyB v hv) (congrArg Prod.fst (Γ.rot.injective (h.trans hy.2.symm))).symm
    · exact nFB p v hp hv (congrArg Prod.fst (Γ.rot.injective (h.trans hN.rot_last.symm))).symm
  have ngc : g.1 ≠ c.1 := fun e => by
    rcases Reversal.eq_or_eq_otherEnd e with h | h
    · exact nFB x v hx hv (congrArg Prod.fst (Γ.rot.injective (h.trans hN.1.symm))).symm
    · exact otherEnd_ne v (Γ.rot.injective (h.trans hM.rot_last.symm))
  have ends : ∀ z z' : E × Bool, z.1 ≠ z'.1 → z ≠ z' ∧ z ≠ otherEnd z' ∧ otherEnd z ≠ z' ∧
      otherEnd z ≠ otherEnd z' := fun z z' h =>
    ⟨fun e => h (congrArg Prod.fst e :), fun e => h (congrArg Prod.fst e :),
      fun e => h (congrArg Prod.fst e :), fun e => h (congrArg Prod.fst e :)⟩
  obtain ⟨yx, yx', y'x, y'x'⟩ := ends y x (nyF x hx)
  obtain ⟨yc, yc', y'c, y'c'⟩ := ends y c (nyF c hcf)
  obtain ⟨yp, -, y'p, -⟩ := ends y p (nyF p hp)
  obtain ⟨yu, yu', y'u, y'u'⟩ := ends y u (nyB u hu)
  obtain ⟨yv, yv', y'v, y'v'⟩ := ends y v (nyB v hv)
  obtain ⟨yg, -, y'g, -⟩ := ends y g (nyF g hgf)
  obtain ⟨xc, xc', x'c, x'c'⟩ := ends x c nxc
  obtain ⟨xu, xu', x'u, x'u'⟩ := ends x u (nFB x u hx hu)
  obtain ⟨xv, xv', x'v, x'v'⟩ := ends x v (nFB x v hx hv)
  obtain ⟨cu, cu', c'u, c'u'⟩ := ends c u (nFB c u hcf hu)
  obtain ⟨cv, cv', c'v, c'v'⟩ := ends c v (nFB c v hcf hv)
  obtain ⟨pu, pu', -, -⟩ := ends p u (nFB p u hp hu)
  obtain ⟨pv, pv', -, -⟩ := ends p v (nFB p v hp hv)
  obtain ⟨uv, uv', u'v, u'v'⟩ := ends u v nuv
  -- the four flips
  set Γ₁ := Γ.flip x.1
  obtain ⟨a₁, b₁⟩ : IsVertex Γ₁ x (otherEnd y) c ∧ IsVertex Γ₁ (otherEnd x) p y :=
    hy.rotate.rotate.flip hN hx.1
  have k₁ : IsVertex Γ₁ (otherEnd u) (otherEnd v) g := hM'.flip_outside
    (outside_of_isVertex hy.rotate.rotate hN xu'.symm yu'.symm y'u'.symm x'u'.symm cu'.symm
      pu'.symm)
  have m₁ : IsVertex Γ₁ (otherEnd c) u v := hM.flip_outside
    (outside_of_isVertex hy.rotate.rotate hN xc'.symm yc'.symm y'c'.symm x'c'.symm (otherEnd_ne c)
      fun e => ncp (congrArg Prod.fst e).symm)
  set Γ₂ := Γ₁.flip c.1
  have hl₂ : ¬ Γ₁.IsLoop c.1 := a₁.rotate.rotate.not_isLoop xc'.symm y'c'.symm
  obtain ⟨a₂, b₂⟩ : IsVertex Γ₂ c (otherEnd y) u ∧ IsVertex Γ₂ (otherEnd c) v x :=
    a₁.rotate.rotate.flip m₁ hl₂
  have k₂ : IsVertex Γ₂ y (otherEnd x) p := b₁.rotate.rotate.flip_outside
    (outside_of_isVertex a₁.rotate.rotate m₁ yc yx (otherEnd_ne y).symm yc' yu yv)
  have n₂ : IsVertex Γ₂ (otherEnd u) (otherEnd v) g := k₁.flip_outside
    (outside_of_isVertex a₁.rotate.rotate m₁ cu'.symm xu'.symm y'u'.symm c'u'.symm (otherEnd_ne u)
      u'v)
  set Γ₃ := Γ₂.flip v.1
  have hl₃ : ¬ Γ₂.IsLoop v.1 := b₂.rotate.not_isLoop xv'.symm c'v'.symm
  obtain ⟨a₃, b₃⟩ : IsVertex Γ₃ v (otherEnd c) g ∧ IsVertex Γ₃ (otherEnd v) (otherEnd u) x :=
    b₂.rotate.flip n₂.rotate hl₃
  have k₃ : IsVertex Γ₃ y (otherEnd x) p := k₂.flip_outside
    (outside_of_isVertex b₂.rotate n₂.rotate yv yx yc' yv' yg yu')
  have n₃ : IsVertex Γ₃ (otherEnd y) u c := a₂.rotate.flip_outside
    (outside_of_isVertex b₂.rotate n₂.rotate y'v y'x y'c' y'v' y'g y'u')
  set Γ₄ := Γ₃.flip u.1
  have hl₄ : ¬ Γ₃.IsLoop u.1 := n₃.rotate.not_isLoop cu'.symm y'u'.symm
  obtain ⟨a₄, b₄⟩ : IsVertex Γ₄ u (otherEnd y) x ∧ IsVertex Γ₄ (otherEnd u) (otherEnd v) c :=
    n₃.rotate.flip b₃.rotate hl₄
  have k₄ : IsVertex Γ₄ y (otherEnd x) p := k₃.flip_outside
    (outside_of_isVertex n₃.rotate b₃.rotate yu yc (otherEnd_ne y).symm yu' yx yv')
  have n₄ : IsVertex Γ₄ v (otherEnd c) g := a₃.flip_outside
    (outside_of_isVertex n₃.rotate b₃.rotate uv.symm cv.symm y'v.symm u'v.symm xv.symm
      (otherEnd_ne v).symm)
  -- the chart
  set B' : Finset E := insert y.1 (insert x.1 (insert c.1 (B.erase u.1))) with hB'
  have hmem : ∀ e, e ∈ B' ↔ e = y.1 ∨ e = x.1 ∨ e = c.1 ∨ (e ≠ u.1 ∧ e ∈ B) := fun e => by
    simp [hB']
  set S : Set (E × Bool) := {z | z = y ∨ z = otherEnd y ∨ z = x ∨ z = otherEnd x ∨ z = c ∨ z = p ∨
    z = otherEnd c ∨ z = u ∨ z = v ∨ z = otherEnd u ∨ z = otherEnd v ∨ z = g} with hS
  have hSrot : ∀ s ∈ S, Γ.rot (Γ.rot s) ∈ S := by
    intro s hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hS, hy.1, hy.2, hy.rot_last, hN.1, hN.2, hN.rot_last, hM.1, hM.2, hM.rot_last, hM'.1,
        hM'.2, hM'.rot_last]
  have hout : ∀ z, z ∉ S → Γ₄.rot z = Γ.rot z ∧ Γ.rot z ∉ S := by
    intro z hz
    refine ⟨?_, rot_notMem hSrot hz⟩
    simp only [hS, Set.mem_ofPred_eq, not_or] at hz
    obtain ⟨zy, zy', zx, zx', zc, zp, zc', zu, zv, zu', zv', zg⟩ := hz
    rw [(outside_of_isVertex n₃.rotate b₃.rotate zu zc zy' zu' zx zv').flip_rot,
      (outside_of_isVertex b₂.rotate n₂.rotate zv zx zc' zv' zg zu').flip_rot,
      (outside_of_isVertex a₁.rotate.rotate m₁ zc zx zy' zc' zu zv).flip_rot,
      (outside_of_isVertex hy.rotate.rotate hN zx zy zy' zx' zc zp).flip_rot]
  have inS : ∀ z a : E × Bool, a ∈ S → otherEnd a ∈ S → z.1 = a.1 → z ∈ S := fun z a ha ha' e => by
    rcases Reversal.eq_or_eq_otherEnd e with rfl | rfl <;> assumption
  have hold : ∀ z ∈ S, z.1 ∈ B → z.1 = u.1 ∨ z.1 = v.1 := by
    intro z hz hzB
    rcases hz with e | e | e | e | e | e | e | e | e | e | e | e <;> subst e
    exacts [(hc.not_isLoop hzB hyl).elim, (hc.not_isLoop hzB hyl).elim, (hx.2 hzB).elim,
      (hx.2 hzB).elim, (hcf.2 hzB).elim, (hp.2 hzB).elim, (hcf.2 hzB).elim, Or.inl rfl, Or.inr rfl,
      Or.inl rfl, Or.inr rfl, (hgf.2 hzB).elim]
  refine ⟨[x.1, c.1, v.1, u.1], B', (hc.of_local (Γ' := Γ₄) hout ?_ ?_ ?_ ?_).1, ?_⟩
  · intro z hz
    have m₀ : ∀ a, a ∈ S → otherEnd a ∈ S → z.1 ≠ a.1 := fun a ha ha' e => hz (inS z a ha ha' e)
    rw [hmem]
    have := m₀ y (by simp [hS]) (by simp [hS])
    have := m₀ x (by simp [hS]) (by simp [hS])
    have := m₀ c (by simp [hS]) (by simp [hS])
    have := m₀ u (by simp [hS]) (by simp [hS])
    tauto
  · intro z hz hzB hoz
    rcases (hmem _).1 hzB with e | e | e | ⟨-, he⟩
    · exact hz (inS z y (by simp [hS]) (by simp [hS]) e)
    · exact hz (inS z x (by simp [hS]) (by simp [hS]) e)
    · exact hz (inS z c (by simp [hS]) (by simp [hS]) e)
    rcases hold (otherEnd z) hoz he with e | e
    · exact hz (inS z u (by simp [hS]) (by simp [hS]) e)
    · exact hz (inS z v (by simp [hS]) (by simp [hS]) e)
  · intro e he hS'
    have hb₁ : IsBand Γ₄ x.1 y.1 := by
      refine ⟨k₄.not_isLoop y'x' y'p, fun i => ?_⟩
      rcases Reversal.eq_or_eq_otherEnd (show ((y.1, i) : E × Bool).1 = y.1 from rfl) with h | h
      · rw [h, k₄.1]; rfl
      · rw [h, a₄.2]
    have hb₂ : IsBand Γ₄ c.1 v.1 := by
      refine ⟨n₄.not_isLoop c'v'.symm fun h => nFB g v hgf hv (congrArg Prod.fst h).symm,
        fun i => ?_⟩
      rcases Reversal.eq_or_eq_otherEnd (show ((v.1, i) : E × Bool).1 = v.1 from rfl) with h | h
      · rw [h, n₄.1]; rfl
      · rw [h, b₄.2]
    have hvB : v.1 ∈ B' := (hmem _).2 (Or.inr (Or.inr (Or.inr ⟨nuv.symm, hv⟩)))
    rcases (hmem _).1 he with rfl | rfl | rfl | ⟨hne, he'⟩
    · exact ⟨x.1, (hmem _).2 (by simp), Or.inr hb₁⟩
    · exact ⟨y.1, (hmem _).2 (by simp), Or.inl hb₁⟩
    · exact ⟨v.1, hvB, Or.inl hb₂⟩
    obtain hev : e = v.1 := (hold (e, false) (hS' false) he').resolve_left hne
    subst hev
    exact ⟨c.1, (hmem _).2 (by simp), Or.inr hb₂⟩
  · have hyB : y.1 ∈ B' := (hmem _).2 (by simp)
    have hxB : x.1 ∈ B' := (hmem _).2 (by simp)
    have hcB : c.1 ∈ B' := (hmem _).2 (by simp)
    have hvB : v.1 ∈ B' := (hmem _).2 (Or.inr (Or.inr (Or.inr ⟨nuv.symm, hv⟩)))
    have hpB : p.1 ∉ B' := by
      rw [hmem]
      rintro (e | e | e | ⟨-, e⟩)
      exacts [nyF p hp e.symm, nxp e, ncp e, hp.2 e]
    have hgB : g.1 ∉ B' := by
      rw [hmem]
      rintro (e | e | e | ⟨-, e⟩)
      exacts [nyF g hgf e.symm, ngx e, ngc e, hgf.2 e]
    have huB : u.1 ∉ B' := by
      rw [hmem]
      rintro (e | e | e | ⟨e, -⟩)
      exacts [nyB u hu e.symm, nFB x u hx hu e.symm, nFB c u hcf hu e.symm, e rfl]
    have P₁ := k₄.single_free (fun e => nyF p hp (congrArg Prod.fst e :).symm)
      (fun e => nxp (congrArg Prod.fst e :)) hyB hxB hpB
    have P₂ := a₄.rotate.single_free y'u'.symm xu'.symm hyB hxB huB
    have P₃ := b₄.rotate.single_free
      (by rw [otherEnd_otherEnd_eq]; exact uv') (by rw [otherEnd_otherEnd_eq]; exact cu.symm)
      hvB hcB huB
    have P₄ := n₄.single_free (fun e => nFB g v hgf hv (congrArg Prod.fst e :))
      (fun e => ngc (congrArg Prod.fst e :)) hvB hcB hgB
    intro z hz
    rcases hz with e | e | e | e | e | e | e | e | e | e | e | e
    · exact P₁ z (Or.inl e)
    · exact P₂ z (Or.inl e)
    · exact P₂ z (Or.inr (Or.inl e))
    · exact P₁ z (Or.inr (Or.inl e))
    · exact P₃ z (Or.inr (Or.inl e))
    · exact P₁ z (Or.inr (Or.inr e))
    · exact P₄ z (Or.inr (Or.inl e))
    · exact P₂ z (Or.inr (Or.inr e))
    · exact P₄ z (Or.inl e)
    · exact P₃ z (Or.inr (Or.inr e))
    · exact P₃ z (Or.inl e)
    · exact P₄ z (Or.inr (Or.inr e))
  · have h1 : c.1 ∉ B.erase u.1 := fun h => hcf.2 (Finset.mem_of_mem_erase h)
    have h2 : x.1 ∉ insert c.1 (B.erase u.1) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨nxc, fun _ => hx.2⟩
    have h3 : y.1 ∉ insert x.1 (insert c.1 (B.erase u.1)) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨nyF x hx, nyF c hcf, fun _ h => hc.not_isLoop h hyl⟩
    have := Finset.card_pos.2 ⟨u.1, hu⟩
    rw [hB', Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h1, Finset.card_erase_of_mem hu]
    omega

/-- **Two loops next to each other.** The stem `x` of the loop of `y` arrives between the parent
`p` and the stem `c` of the loop of `m`; three flips give a new band. -/
theorem exists_more_bands_of_loop (hc : IsBandChart Γ B) {y x c p m : E × Bool}
    (hy : IsVertex Γ y (otherEnd y) x) (hN : IsVertex Γ (otherEnd x) c p)
    (hM : IsVertex Γ (otherEnd c) m (otherEnd m)) (hx : IsTreeEdge Γ B x.1)
    (hcf : IsTreeEdge Γ B c.1) (hp : IsTreeEdge Γ B p.1) :
    ∃ (w : List E) (B' : Finset E), IsBandChart (flips Γ w) B' ∧ B.card + 2 ≤ B'.card := by
  have hyl : Γ.IsLoop y.1 := (Reversal.isLoop_iff_rot Γ y).2 (Or.inl hy.1)
  have hml : Γ.IsLoop m.1 := (Reversal.isLoop_iff_rot Γ m).2 (Or.inl hM.2)
  have nF : ∀ a z : E × Bool, Γ.IsLoop a.1 → IsTreeEdge Γ B z.1 → a.1 ≠ z.1 := fun a z ha hz e =>
    hz.1 (e ▸ ha)
  obtain ⟨nxc, nxp, ncp⟩ := fst_ne_of_fork hN hx.1 hcf.1
  have nym : y.1 ≠ m.1 := fun e => by
    rcases Reversal.eq_or_eq_otherEnd e with h | h
    · have h' : Γ.rot x = Γ.rot (otherEnd c) := by rw [hy.rot_last, hM.1, h]
      exact nxc (congrArg Prod.fst (Γ.rot.injective h') :)
    · have h' : Γ.rot x = Γ.rot m := by rw [hy.rot_last, hM.2, h]
      exact nF m x hml hx (congrArg Prod.fst (Γ.rot.injective h') :).symm
  have ends : ∀ z z' : E × Bool, z.1 ≠ z'.1 → z ≠ z' ∧ z ≠ otherEnd z' ∧ otherEnd z ≠ z' ∧
      otherEnd z ≠ otherEnd z' := fun z z' h =>
    ⟨fun e => h (congrArg Prod.fst e :), fun e => h (congrArg Prod.fst e :),
      fun e => h (congrArg Prod.fst e :), fun e => h (congrArg Prod.fst e :)⟩
  obtain ⟨yx, yx', y'x, y'x'⟩ := ends y x (nF y x hyl hx)
  obtain ⟨yc, yc', y'c, y'c'⟩ := ends y c (nF y c hyl hcf)
  obtain ⟨yp, -, y'p, -⟩ := ends y p (nF y p hyl hp)
  obtain ⟨ym, ym', y'm, y'm'⟩ := ends y m nym
  obtain ⟨xc, xc', x'c, x'c'⟩ := ends x c nxc
  obtain ⟨mx, mx', m'x, m'x'⟩ := ends m x (nF m x hml hx)
  obtain ⟨mc, mc', m'c, m'c'⟩ := ends m c (nF m c hml hcf)
  obtain ⟨mp, -, m'p, -⟩ := ends m p (nF m p hml hp)
  -- the three flips
  set Γ₁ := Γ.flip x.1
  obtain ⟨a₁, b₁⟩ : IsVertex Γ₁ x (otherEnd y) c ∧ IsVertex Γ₁ (otherEnd x) p y :=
    hy.rotate.rotate.flip hN hx.1
  have m₁ : IsVertex Γ₁ (otherEnd c) m (otherEnd m) := hM.flip_outside
    (outside_of_isVertex hy.rotate.rotate hN xc'.symm yc'.symm y'c'.symm x'c'.symm (otherEnd_ne c)
      fun e => ncp (congrArg Prod.fst e :).symm)
  set Γ₂ := Γ₁.flip c.1
  have hl₂ : ¬ Γ₁.IsLoop c.1 := a₁.rotate.rotate.not_isLoop xc'.symm y'c'.symm
  obtain ⟨a₂, b₂⟩ : IsVertex Γ₂ c (otherEnd y) m ∧ IsVertex Γ₂ (otherEnd c) (otherEnd m) x :=
    a₁.rotate.rotate.flip m₁ hl₂
  have k₂ : IsVertex Γ₂ y (otherEnd x) p := b₁.rotate.rotate.flip_outside
    (outside_of_isVertex a₁.rotate.rotate m₁ yc yx (otherEnd_ne y).symm yc' ym ym')
  set Γ₃ := Γ₂.flip m.1
  have hl₃ : ¬ Γ₂.IsLoop m.1 := a₂.rotate.rotate.not_isLoop m'c y'm'.symm
  obtain ⟨a₃, b₃⟩ : IsVertex Γ₃ m (otherEnd y) x ∧ IsVertex Γ₃ (otherEnd m) (otherEnd c) c :=
    a₂.rotate.rotate.flip b₂.rotate hl₃
  have k₃ : IsVertex Γ₃ y (otherEnd x) p := k₂.flip_outside
    (outside_of_isVertex a₂.rotate.rotate b₂.rotate ym yc (otherEnd_ne y).symm ym' yx yc')
  -- the chart
  set B' : Finset E := insert y.1 (insert x.1 B) with hB'
  have hmem : ∀ e, e ∈ B' ↔ e = y.1 ∨ e = x.1 ∨ e ∈ B := fun e => by simp [hB']
  set S : Set (E × Bool) := {z | z = y ∨ z = otherEnd y ∨ z = x ∨ z = otherEnd x ∨ z = c ∨ z = p ∨
    z = otherEnd c ∨ z = m ∨ z = otherEnd m} with hS
  have hSrot : ∀ s ∈ S, Γ.rot (Γ.rot s) ∈ S := by
    intro s hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hS, hy.1, hy.2, hy.rot_last, hN.1, hN.2, hN.rot_last, hM.1, hM.2, hM.rot_last]
  have hout : ∀ z, z ∉ S → Γ₃.rot z = Γ.rot z ∧ Γ.rot z ∉ S := by
    intro z hz
    refine ⟨?_, rot_notMem hSrot hz⟩
    simp only [hS, Set.mem_ofPred_eq, not_or] at hz
    obtain ⟨zy, zy', zx, zx', zc, zp, zc', zm, zm'⟩ := hz
    rw [(outside_of_isVertex a₂.rotate.rotate b₂.rotate zm zc zy' zm' zx zc').flip_rot,
      (outside_of_isVertex a₁.rotate.rotate m₁ zc zx zy' zc' zm zm').flip_rot,
      (outside_of_isVertex hy.rotate.rotate hN zx zy zy' zx' zc zp).flip_rot]
  have inS : ∀ z a : E × Bool, a ∈ S → otherEnd a ∈ S → z.1 = a.1 → z ∈ S := fun z a ha ha' e => by
    rcases Reversal.eq_or_eq_otherEnd e with rfl | rfl <;> assumption
  have hold : ∀ z : E × Bool, z ∈ S → z.1 ∉ B := by
    intro z hz hzB
    rcases hz with e | e | e | e | e | e | e | e | e <;> rw [e] at hzB
    · exact hc.not_isLoop hzB hyl
    · exact hc.not_isLoop hzB hyl
    · exact hx.2 hzB
    · exact hx.2 hzB
    · exact hcf.2 hzB
    · exact hp.2 hzB
    · exact hcf.2 hzB
    · exact hc.not_isLoop hzB hml
    · exact hc.not_isLoop hzB hml
  refine ⟨[x.1, c.1, m.1], B', (hc.of_local (Γ' := Γ₃) hout ?_ ?_ ?_ ?_).1, ?_⟩
  · intro z hz
    have m₀ : ∀ a, a ∈ S → otherEnd a ∈ S → z.1 ≠ a.1 := fun a ha ha' e => hz (inS z a ha ha' e)
    rw [hmem]
    have := m₀ y (by simp [hS]) (by simp [hS])
    have := m₀ x (by simp [hS]) (by simp [hS])
    tauto
  · intro z hz hzB hoz
    rcases (hmem _).1 hzB with e | e | e
    · exact hz (inS z y (by simp [hS]) (by simp [hS]) e)
    · exact hz (inS z x (by simp [hS]) (by simp [hS]) e)
    · exact hold _ hoz e
  · intro e he hS'
    have hb₁ : IsBand Γ₃ x.1 y.1 := by
      refine ⟨k₃.not_isLoop y'x' y'p, fun i => ?_⟩
      rcases Reversal.eq_or_eq_otherEnd (show ((y.1, i) : E × Bool).1 = y.1 from rfl) with h | h
      · rw [h, k₃.1]; rfl
      · rw [h, a₃.2]
    rcases (hmem _).1 he with rfl | rfl | he'
    · exact ⟨x.1, (hmem _).2 (by simp), Or.inr hb₁⟩
    · exact ⟨y.1, (hmem _).2 (by simp), Or.inl hb₁⟩
    · exact absurd he' (hold _ (hS' false))
  · have hyB : y.1 ∈ B' := (hmem _).2 (by simp)
    have hxB : x.1 ∈ B' := (hmem _).2 (by simp)
    have hpB : p.1 ∉ B' := by
      rw [hmem]
      rintro (e | e | e)
      exacts [nF y p hyl hp e.symm, nxp e, hp.2 e]
    have hmB : m.1 ∉ B' := by
      rw [hmem]
      rintro (e | e | e)
      exacts [nym e.symm, nF m x hml hx e, hc.not_isLoop e hml]
    have hl : Γ₃.IsLoop c.1 := isLoop_of_sameVertex (Or.inr (Or.inr
      (by rw [b₃.rot_last, b₃.1])))
    have P₁ := k₃.single_free (fun e => nF y p hyl hp (congrArg Prod.fst e :).symm)
      (fun e => nxp (congrArg Prod.fst e :)) hyB hxB hpB
    have P₂ := a₃.rotate.single_free y'm'.symm m'x hyB hxB hmB
    have P₃ : ∀ z, z = otherEnd m ∨ z = otherEnd c ∨ z = c →
        ∃ f, SameVertex Γ₃ z f ∧ IsTreeEdge Γ₃ B' f.1 ∧
          ∀ w, SameVertex Γ₃ f w → w ≠ f → ¬ IsTreeEdge Γ₃ B' w.1 := by
      intro z hz
      refine ⟨otherEnd m, ?_, ⟨b₃.not_isLoop (by rw [otherEnd_otherEnd_eq]; exact mc')
        (by rw [otherEnd_otherEnd_eq]; exact mc), hmB⟩, fun w hw hne hf => ?_⟩
      · rcases hz with rfl | rfl | rfl
        · exact SameVertex.refl _ _
        · exact Or.inr (Or.inr (by rw [b₃.2, b₃.rot_last]))
        · exact Or.inr (Or.inl b₃.rot_last.symm)
      · rcases b₃.of_sameVertex hw with rfl | rfl | rfl
        · exact hne rfl
        · exact hf.1 hl
        · exact hf.1 hl
    intro z hz
    rcases hz with e | e | e | e | e | e | e | e | e
    · exact P₁ z (Or.inl e)
    · exact P₂ z (Or.inl e)
    · exact P₂ z (Or.inr (Or.inl e))
    · exact P₁ z (Or.inr (Or.inl e))
    · exact P₃ z (Or.inr (Or.inr e))
    · exact P₁ z (Or.inr (Or.inr e))
    · exact P₃ z (Or.inr (Or.inl e))
    · exact P₂ z (Or.inr (Or.inr e))
    · exact P₃ z (Or.inl e)
  · have h2 : x.1 ∉ B := hx.2
    have h3 : y.1 ∉ insert x.1 B := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨nF y x hyl hx, fun h => hc.not_isLoop h hyl⟩
    rw [hB', Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2]

end ConjectureProofs.FGDuality.Cut
