import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Normal.Moves

/-!
# The exchange of a loop with the outer face

In a component with one band side and one loop at an original hole three flips exchange the face
inside the loop with the outer one and keep the band.

## Main definitions

* `IsBadLoop`: a loop that violates the normal form.

## Main results

* `exists_fewer_bad_loops`: the exchange makes the bad loops fewer.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} {B : Finset E}

omit [DecidableEq E] in
/-- The loop of `y` violates the normal form for the degrees `D`. -/
def IsBadLoop (Γ : TrivalentRibbonGraph E) (B : Finset E) (D : Γ.Hole → ℤ) (y : E × Bool) :
    Prop :=
  Γ.rot y = otherEnd y ∧ ¬ (Γ.IsLoop (Γ.rot (otherEnd (Γ.rot (otherEnd y)))).1 ∨
    ((Γ.rot (otherEnd (Γ.rot (otherEnd y)))).1 ∈ B ∧ D (Γ.hole y) ≤ D (Γ.hole (otherEnd y))))

omit [DecidableEq E] in
/-- A chart is normal when no loop is bad. -/
theorem isNormal_iff (D : Γ.Hole → ℤ) : IsNormal Γ B D ↔ ∀ y, ¬ IsBadLoop Γ B D y :=
  ⟨fun h y hy => hy.2 (h y hy.1), fun h y hy => by_contra fun hn => h y ⟨hy, hn⟩⟩

/-- **Three flips exchange a loop and the outer face.** The stem `x` of the loop of `y` arrives
at the band side `u`, `v`, and the degree inside the loop is larger than the one outside. -/
theorem exists_fewer_bad_loops (hc : IsBandChart Γ B) (D : Γ.Hole → ℤ) {y x u v : E × Bool}
    (hy : IsVertex Γ y (otherEnd y) x) (hM : IsVertex Γ (otherEnd x) u v)
    (hx : IsTreeEdge Γ B x.1) (hu : u.1 ∈ B) (hv : v.1 ∈ B) (hb : IsBand Γ v.1 u.1)
    (hlt : D (Γ.hole (otherEnd y)) < D (Γ.hole y)) :
    ∃ (w : List E) (B' : Finset E), IsBandChart (flips Γ w) B' ∧ B.card ≤ B'.card ∧
      (∀ z, IsBadLoop (flips Γ w) B' (D ∘ (flipsHole Γ w).symm) z → IsBadLoop Γ B D z) ∧
      ¬ IsBadLoop (flips Γ w) B' (D ∘ (flipsHole Γ w).symm) y := by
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
  have nyB : ∀ z : E × Bool, z.1 ∈ B → y.1 ≠ z.1 := fun z hz e => hc.not_isLoop hz (e ▸ hyl)
  have nyF : ∀ z : E × Bool, IsTreeEdge Γ B z.1 → y.1 ≠ z.1 := fun z hz e => hz.1 (e ▸ hyl)
  have nFB : ∀ z z' : E × Bool, IsTreeEdge Γ B z.1 → z'.1 ∈ B → z.1 ≠ z'.1 := fun z z' hz hz' e =>
    hz.2 (Finset.mem_coe.2 (e ▸ hz'))
  have nuv : u.1 ≠ v.1 := hb.ne.symm
  have ngx : g.1 ≠ x.1 := fun e => by
    rcases Reversal.eq_or_eq_otherEnd e with h | h
    · exact (nyB v hv) (congrArg Prod.fst (Γ.rot.injective (h.trans hy.2.symm))).symm
    · exact otherEnd_ne v (Γ.rot.injective (h.trans hM.rot_last.symm))
  have ends : ∀ z z' : E × Bool, z.1 ≠ z'.1 → z ≠ z' ∧ z ≠ otherEnd z' ∧ otherEnd z ≠ z' ∧
      otherEnd z ≠ otherEnd z' := fun z z' h =>
    ⟨fun e => h (congrArg Prod.fst e :), fun e => h (congrArg Prod.fst e :),
      fun e => h (congrArg Prod.fst e :), fun e => h (congrArg Prod.fst e :)⟩
  obtain ⟨yx, yx', y'x, y'x'⟩ := ends y x (nyF x hx)
  obtain ⟨yu, yu', y'u, y'u'⟩ := ends y u (nyB u hu)
  obtain ⟨yv, yv', y'v, y'v'⟩ := ends y v (nyB v hv)
  obtain ⟨yg, -, y'g, -⟩ := ends y g (nyF g hgf)
  obtain ⟨xu, xu', x'u, x'u'⟩ := ends x u (nFB x u hx hu)
  obtain ⟨xv, xv', x'v, x'v'⟩ := ends x v (nFB x v hx hv)
  obtain ⟨gx, gx', -, -⟩ := ends g x ngx
  obtain ⟨gu, gu', -, -⟩ := ends g u (nFB g u hgf hu)
  obtain ⟨gv, gv', g'v, -⟩ := ends g v (nFB g v hgf hv)
  obtain ⟨uv, uv', u'v, u'v'⟩ := ends u v nuv
  -- the three flips
  set Γ₁ := Γ.flip x.1
  obtain ⟨a₁, b₁⟩ : IsVertex Γ₁ x (otherEnd y) u ∧ IsVertex Γ₁ (otherEnd x) v y :=
    hy.rotate.rotate.flip hM hx.1
  have k₁ : IsVertex Γ₁ (otherEnd u) (otherEnd v) g := hM'.flip_outside
    (outside_of_isVertex hy.rotate.rotate hM xu'.symm yu'.symm y'u'.symm x'u'.symm
      (otherEnd_ne u) u'v)
  set Γ₂ := Γ₁.flip v.1
  have hl₂ : ¬ Γ₁.IsLoop v.1 := b₁.rotate.not_isLoop yv'.symm x'v'.symm
  obtain ⟨a₂, b₂⟩ : IsVertex Γ₂ v (otherEnd x) g ∧ IsVertex Γ₂ (otherEnd v) (otherEnd u) y :=
    b₁.rotate.flip k₁.rotate hl₂
  have k₂ : IsVertex Γ₂ x (otherEnd y) u := a₁.flip_outside
    (outside_of_isVertex b₁.rotate k₁.rotate xv yx.symm (otherEnd_ne x).symm xv' gx.symm xu')
  set Γ₃ := Γ₂.flip u.1
  have hl₃ : ¬ Γ₂.IsLoop u.1 := k₂.rotate.rotate.not_isLoop xu'.symm y'u'.symm
  obtain ⟨a₃, b₃⟩ : IsVertex Γ₃ u (otherEnd y) y ∧ IsVertex Γ₃ (otherEnd u) (otherEnd v) x :=
    k₂.rotate.rotate.flip b₂.rotate hl₃
  have k₃ : IsVertex Γ₃ v (otherEnd x) g := a₂.flip_outside
    (outside_of_isVertex k₂.rotate.rotate b₂.rotate uv.symm xv.symm y'v.symm u'v.symm yv.symm
      (otherEnd_ne v).symm)
  -- the chart
  set B' : Finset E := insert x.1 (B.erase u.1) with hB'
  have hmem : ∀ e, e ∈ B' ↔ e = x.1 ∨ (e ≠ u.1 ∧ e ∈ B) := fun e => by simp [hB']
  set S : Set (E × Bool) := {z | z = y ∨ z = otherEnd y ∨ z = x ∨ z = otherEnd x ∨ z = u ∨ z = v ∨
    z = otherEnd u ∨ z = otherEnd v ∨ z = g} with hS
  have hSrot : ∀ s ∈ S, Γ.rot (Γ.rot s) ∈ S := by
    intro s hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hS, hy.1, hy.2, hy.rot_last, hM.1, hM.2, hM.rot_last, hM'.1, hM'.2, hM'.rot_last]
  have hout : ∀ z, z ∉ S → Γ₃.rot z = Γ.rot z ∧ Γ.rot z ∉ S := by
    intro z hz
    refine ⟨?_, rot_notMem hSrot hz⟩
    simp only [hS, Set.mem_ofPred_eq, not_or] at hz
    obtain ⟨zy, zy', zx, zx', zu, zv, zu', zv', zg⟩ := hz
    rw [(outside_of_isVertex k₂.rotate.rotate b₂.rotate zu zx zy' zu' zy zv').flip_rot,
      (outside_of_isVertex b₁.rotate k₁.rotate zv zy zx' zv' zg zu').flip_rot,
      (outside_of_isVertex hy.rotate.rotate hM zx zy zy' zx' zu zv).flip_rot]
  have inS : ∀ z a : E × Bool, a ∈ S → otherEnd a ∈ S → z.1 = a.1 → z ∈ S := fun z a ha ha' e => by
    rcases Reversal.eq_or_eq_otherEnd e with rfl | rfl <;> assumption
  have hmemB : ∀ z, z ∉ S → (z.1 ∈ B' ↔ z.1 ∈ B) := by
    intro z hz
    have m₀ : ∀ a, a ∈ S → otherEnd a ∈ S → z.1 ≠ a.1 := fun a ha ha' e => hz (inS z a ha ha' e)
    rw [hmem]
    have := m₀ x (by simp [hS]) (by simp [hS])
    have := m₀ u (by simp [hS]) (by simp [hS])
    tauto
  have hxB : x.1 ∈ B' := (hmem _).2 (by simp)
  have hvB : v.1 ∈ B' := (hmem _).2 (Or.inr ⟨nuv.symm, hv⟩)
  have hold : ∀ z ∈ S, z.1 ∈ B → z.1 = u.1 ∨ z.1 = v.1 := by
    intro z hz hzB
    rcases hz with e | e | e | e | e | e | e | e | e <;> subst e
    exacts [(hc.not_isLoop hzB hyl).elim, (hc.not_isLoop hzB hyl).elim, (hx.2 hzB).elim,
      (hx.2 hzB).elim, Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl, (hgf.2 hzB).elim]
  have hchart : IsBandChart Γ₃ B' ∧
      ∀ z, z ∉ S → (IsTreeEdge Γ₃ B' z.1 ↔ IsTreeEdge Γ B z.1) := by
    refine hc.of_local hout hmemB ?_ ?_ ?_
    · intro z hz hzB hoz
      rcases (hmem _).1 hzB with e | ⟨-, he⟩
      · exact hz (inS z x (by simp [hS]) (by simp [hS]) e)
      rcases hold (otherEnd z) hoz he with e | e
      · exact hz (inS z u (by simp [hS]) (by simp [hS]) e)
      · exact hz (inS z v (by simp [hS]) (by simp [hS]) e)
    · intro e he hS'
      have hb₁ : IsBand Γ₃ x.1 v.1 := by
        refine ⟨k₃.not_isLoop x'v'.symm gv'.symm, fun i => ?_⟩
        rcases Reversal.eq_or_eq_otherEnd (show ((v.1, i) : E × Bool).1 = v.1 from rfl) with h | h
        · rw [h, k₃.1]; rfl
        · rw [h, b₃.2]
      rcases (hmem _).1 he with rfl | ⟨hne, he'⟩
      · exact ⟨v.1, hvB, Or.inl hb₁⟩
      obtain hev : e = v.1 := (hold (e, false) (hS' false) he').resolve_left hne
      subst hev
      exact ⟨x.1, hxB, Or.inr hb₁⟩
    · have huB : u.1 ∉ B' := by
        rw [hmem]
        rintro (e | ⟨e, -⟩)
        exacts [nFB x u hx hu e.symm, e rfl]
      have hgB : g.1 ∉ B' := by
        rw [hmem]
        rintro (e | ⟨-, e⟩)
        exacts [ngx e, hgf.2 e]
      have hl : Γ₃.IsLoop y.1 := isLoop_of_sameVertex
        (Or.inr (Or.inr (by rw [a₃.rot_last, a₃.1])))
      have P₁ := k₃.single_free (fun e => nFB g v hgf hv (congrArg Prod.fst e :))
        (fun e => ngx (congrArg Prod.fst e :)) hvB hxB hgB
      have P₃ := b₃.rotate.single_free (by rw [otherEnd_otherEnd_eq]; exact uv')
        (by rw [otherEnd_otherEnd_eq]; exact xu.symm) hvB hxB huB
      have P₂ : ∀ z, z = u ∨ z = otherEnd y ∨ z = y → ∃ f, SameVertex Γ₃ z f ∧
          IsTreeEdge Γ₃ B' f.1 ∧ ∀ w, SameVertex Γ₃ f w → w ≠ f → ¬ IsTreeEdge Γ₃ B' w.1 := by
        intro z hz
        refine ⟨u, ?_, ⟨a₃.not_isLoop y'u'.symm yu'.symm, huB⟩, fun w hw hne hf => ?_⟩
        · rcases hz with rfl | rfl | rfl
          · exact SameVertex.refl _ _
          · exact Or.inr (Or.inr (by rw [a₃.2, a₃.rot_last]))
          · exact Or.inr (Or.inl a₃.rot_last.symm)
        · rcases a₃.of_sameVertex hw with rfl | rfl | rfl
          · exact hne rfl
          · exact hf.1 hl
          · exact hf.1 hl
      intro z hz
      rcases hz with e | e | e | e | e | e | e | e | e
      · exact P₂ z (Or.inr (Or.inr e))
      · exact P₂ z (Or.inr (Or.inl e))
      · exact P₃ z (Or.inr (Or.inl e))
      · exact P₁ z (Or.inr (Or.inl e))
      · exact P₂ z (Or.inl e)
      · exact P₁ z (Or.inl e)
      · exact P₃ z (Or.inr (Or.inr e))
      · exact P₃ z (Or.inl e)
      · exact P₁ z (Or.inr (Or.inr e))
  set D' := D ∘ (flipsHole Γ [x.1, v.1, u.1]).symm with hD'
  have hDeq : ∀ z : E × Bool, z.1 ≠ x.1 → z.1 ≠ v.1 → z.1 ≠ u.1 →
      D' (Γ₃.hole z) = D (Γ.hole z) := by
    intro z n1 n2 n3
    have h : flipsHole Γ [x.1, v.1, u.1] (Γ.hole z) = Γ₃.hole z := by
      simp only [flipsHole_cons, flipsHole_nil]
      rw [flipHole_hole Γ _ z n1, flipHole_hole _ _ z n2, flipHole_hole _ _ z n3]
    show D ((flipsHole Γ [x.1, v.1, u.1]).symm (Γ₃.hole z)) = _
    rw [← h, Equiv.symm_apply_apply]
  -- a loop of the new chart is the old one reversed or one away from the flips
  have new : ∀ z, Γ₃.rot z = otherEnd z → z ∈ S → z = otherEnd y := by
    intro z hz hzS
    rcases hzS with e | e | e | e | e | e | e | e | e
    · rw [e, a₃.rot_last] at hz
      exact absurd hz y'u.symm
    · exact e
    · rw [e, b₃.rot_last] at hz
      exact absurd hz.symm x'u'
    · rw [e, k₃.2, otherEnd_otherEnd_eq] at hz
      exact absurd hz gx
    · rw [e, a₃.1] at hz
      exact absurd hz y'u'
    · rw [e, k₃.1] at hz
      exact absurd hz x'v'
    · rw [e, b₃.1, otherEnd_otherEnd_eq] at hz
      exact absurd hz.symm uv'
    · rw [e, b₃.2, otherEnd_otherEnd_eq] at hz
      exact absurd hz xv
    · rw [e, k₃.rot_last] at hz
      exact absurd hz g'v.symm
  refine ⟨[x.1, v.1, u.1], B', hchart.1, ?_, fun z hz => ?_, fun hbad => ?_⟩
  · rw [hB', Finset.card_insert_of_notMem (fun h => hx.2 (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hu]
    omega
  · obtain ⟨hz₁, hz₂⟩ := hz
    change Γ₃.rot z = otherEnd z at hz₁
    change ¬ (Γ₃.IsLoop _ ∨ _ ∧ D' (Γ₃.hole z) ≤ D' (Γ₃.hole (otherEnd z))) at hz₂
    by_cases hzS : z ∈ S
    · obtain rfl := new z hz₁ hzS
      refine absurd (Or.inr ⟨?_, ?_⟩) hz₂
      · show (Γ₃.rot (otherEnd (Γ₃.rot (otherEnd (otherEnd y))))).1 ∈ B'
        rw [otherEnd_otherEnd_eq, a₃.rot_last, b₃.1]
        exact hvB
      · rw [otherEnd_otherEnd_eq, hDeq y (nyF x hx) (nyB v hv) (nyB u hu),
          hDeq (otherEnd y) (nyF x hx) (nyB v hv) (nyB u hu)]
        exact hlt.le
    obtain ⟨e₁, h₁⟩ := hout z hzS
    have hrotz : Γ.rot z = otherEnd z := e₁.symm.trans hz₁
    have hoz : otherEnd z ∉ S := hrotz ▸ h₁
    obtain ⟨e₂, h₂⟩ := hout _ hoz
    set s := Γ.rot (otherEnd z) with hs
    have hne : ∀ a, a ∈ S → otherEnd a ∈ S → z.1 ≠ a.1 := fun a ha ha' e => hzS (inS z a ha ha' e)
    have D1 : D' (Γ₃.hole z) = D (Γ.hole z) := hDeq z (hne x (by simp [hS]) (by simp [hS]))
      (hne v (by simp [hS]) (by simp [hS])) (hne u (by simp [hS]) (by simp [hS]))
    have D2 : D' (Γ₃.hole (otherEnd z)) = D (Γ.hole (otherEnd z)) :=
      hDeq (otherEnd z) (hne x (by simp [hS]) (by simp [hS]))
        (hne v (by simp [hS]) (by simp [hS])) (hne u (by simp [hS]) (by simp [hS]))
    simp only [show flips Γ [x.1, v.1, u.1] = Γ₃ from rfl] at hz₂
    rw [D1, D2, show Γ₃.rot (otherEnd z) = s from e₂] at hz₂
    refine ⟨hrotz, fun hgood => hz₂ ?_⟩
    by_cases hos : otherEnd s ∈ S
    · have hsg : otherEnd s = g := by
        rcases hos with e | e | e | e | e | e | e | e | e
        rotate_right
        · exact e
        all_goals
          exfalso
          refine h₂ ?_
          rw [← otherEnd_otherEnd_eq s, e]
          simp [hS, otherEnd_otherEnd_eq]
      rw [hsg] at hgood ⊢
      rw [hM'.rot_last] at hgood
      rw [k₃.rot_last]
      refine Or.inr ⟨hvB, ?_⟩
      rcases hgood with hl | ⟨-, hle⟩
      · exact absurd hl (hc.not_isLoop hu)
      · exact hle
    · obtain ⟨e₃, h₃⟩ := hout _ hos
      rw [e₃]
      refine hgood.imp (fun hl => ?_) fun h => ⟨(hmemB _ h₃).2 h.1, h.2⟩
      by_contra hn
      by_cases hB₀ : (Γ.rot (otherEnd s)).1 ∈ B
      · exact hc.not_isLoop hB₀ hl
      · exact ((hchart.2 _ h₃).1 ⟨hn, fun h => hB₀ ((hmemB _ h₃).1 h)⟩).1 hl
  · have h : Γ₃.rot y = otherEnd y := hbad.1
    rw [a₃.rot_last] at h
    exact y'u.symm h

end ConjectureProofs.FGDuality.Cut
