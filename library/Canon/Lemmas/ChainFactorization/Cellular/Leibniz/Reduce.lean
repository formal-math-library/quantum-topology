/-
Chains are spanned by cells without removable small discs.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Respects
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueSurface
import Canon.Lemmas.ChainFactorization.Cellular.GlueFactor
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelationLeft

/-!
# Reduced cells span the chains

In a cell a disc with two slots that meets an edge leading elsewhere is absorbed, and a disc with
one slot is absorbed by the component at the far end of its edge or kills the cell, unless that
component is an annulus met at its marked point.  Thus linear maps on chains agree once they agree
on reduced cells, and the Leibniz rule for gluing has to be proved for reduced second cells only.

## Main results

* `ChainFactorization.CellList.IsReduced`: the cells in which nothing is to absorb.
* `ChainFactorization.surfaceChains_ext_reduced`: linear maps are determined by reduced cells.
* `ChainFactorization.CellList.signedSum_boundarySum_glueTerms_of_reduced`: the reduction of the
  Leibniz rule.
-/

universe w u

namespace ChainFactorization

open CellList CellItem List

variable {L : Type u}

/-- Distinct members of a list may be brought to its front. -/
theorem exists_perm_append_of_mem {ι : Type*} {X l : List ι} (hX : X.Nodup)
    (h : ∀ x ∈ X, x ∈ l) : ∃ rest, l ~ X ++ rest := by
  obtain ⟨X', hp, hs⟩ := subperm_of_subset hX h
  obtain ⟨rest, hr⟩ := hs.exists_perm_append
  exact ⟨rest, hr.trans (hp.append_right rest)⟩

namespace CellList

variable {α β : OpenClosedBoundary L}

/-- Every unstable disc at an end of an edge holds the other end too, or is a unit at the marked
point of an annulus. -/
def IsReduced (r : CellList α β) : Prop :=
  ∀ a b, (CellItem.edge a b ∈ r ∨ CellItem.edge b a ∈ r) → ∀ x ∈ r, a ∈ x.word.map Prod.fst →
    x.isStable = false →
      b ∈ x.word.map Prod.fst ∨
        (x.word.map Prod.fst = [a] ∧ ∃ c z w, CellItem.annulus c (z :: w) ∈ r ∧ z.1 = b)

/-- Two discs with one slot each that share an edge have a brane on their circle. -/
theorem IsNodal.label_ne_none_of_unit_pair {r : CellList α β} (h : r.IsNodal) {a b : ℕ}
    {la lb : Option L} (ha : disc [(a, la)] ∈ r) (hb : disc [(b, lb)] ∈ r) (he : edge b a ∈ r) :
    lb ≠ none := by
  rintro rfl
  have hnext : ∀ {z : ℕ} {lz : Option L}, disc [(z, lz)] ∈ r → r.next z = z := fun hz => by
    rw [next_apply_of_mem_word h.nodup_slots hz (by simp [CellItem.word])]
    simp [CellItem.word]
  obtain ⟨hba, hab⟩ := h.opposite_edge he
  have hfb : r.faceStep b = a := by rw [faceStep, Equiv.Perm.mul_apply, hnext hb, hba]
  have hfa : r.faceStep a = b := by rw [faceStep, Equiv.Perm.mul_apply, hnext ha, hab]
  have hlab : r.labelAfter b = none := labelAfter_eq h.nodup_slots hb (by simp [CellItem.word])
  have hslot : b ∈ r.slots := h.end_mem_slots he (by simp [CellItem.ends])
  obtain ⟨z, hz, i, rfl⟩ := h.closed_face b hslot hlab
  obtain ⟨c, hc⟩ := mem_closedInSlots.1 hz
  have hend : (r.faceStep ^ i) b ∈ (edge b a : CellItem L (Fin β.numClosed) (Fin α.numClosed)
      (Fin α.numOpen) (Fin β.numOpen)).ends := by
    rcases Equiv.Perm.zpow_apply_eq_of_apply_apply_eq_self (f := r.faceStep) (x := b)
      (by rw [hfb, hfa]) i with e | e <;> simp [e, hfb, CellItem.ends]
  exact absurd (h.eq_of_mem_ends he hc hend (by simp [CellItem.ends])) (by simp)

variable {K : Type w} [CommRing K] {d : ℤ} {S : Submodule K (SurfaceChains K d α β)}

/-- A reordering of a list whose chain is in a submodule has its chain there. -/
theorem chainClass_mem_of_perm {r r' : CellList α β} (p : r ~ r') (h : chainClass K d r' ∈ S) :
    chainClass K d r ∈ S := by
  obtain ⟨s, hs⟩ := exists_chainClass_perm (K := K) (d := d) p []
  rw [nil_append, nil_append] at hs
  rw [hs]
  exact S.smul_mem _ h

/-- An edge of a list may be turned when its chain is to lie in a submodule. -/
theorem IsNodal.chainClass_mem_of_edge {pre post : CellList α β} {a b : ℕ}
    {e : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (he : e = edge a b ∨ e = edge b a) (h : IsNodal (pre ++ e :: post))
    (hS : IsNodal (pre ++ edge b a :: post) → chainClass K d (pre ++ edge b a :: post) ∈ S) :
    chainClass K d (pre ++ e :: post) ∈ S := by
  rcases he with rfl | rfl
  · rw [chainClass_reverse]
    exact S.smul_mem _ (hS h.reverse)
  · exact hS h

variable {r : CellList α β}

/-- A disc with two slots at an edge to another slot is absorbed. -/
theorem IsNodal.chainClass_mem_of_bivalent (hr : r.IsNodal)
    (IH : ∀ r' : CellList α β, r'.IsNodal → r'.length < r.length → chainClass K d r' ∈ S)
    {w : List (ℕ × Option L)} (hw : w.length = 2) (hx : disc w ∈ r) {a b : ℕ}
    (he : edge a b ∈ r ∨ edge b a ∈ r) (ha : a ∈ w.map Prod.fst) (hb : b ∉ w.map Prod.fst) :
    chainClass K d r ∈ S := by
  obtain ⟨e, he', hev⟩ : ∃ e ∈ r, e = edge a b ∨ e = edge b a := by
    rcases he with h | h
    exacts [⟨_, h, .inl rfl⟩, ⟨_, h, .inr rfl⟩]
  obtain ⟨rest, p⟩ := exists_perm_append_of_mem (X := [disc w, e]) (l := r)
    (by rcases hev with rfl | rfl <;> simp) (by simp [hx, he'])
  refine chainClass_mem_of_perm p (IsNodal.chainClass_mem_of_edge (pre := [disc w]) hev
    (hr.of_perm p) fun hs => ?_)
  have key : ∀ la q, b ≠ q.1 → IsNodal (disc [(a, la), q] :: edge b a :: rest) →
      chainClass K d (disc [(a, la), q] :: edge b a :: rest) ∈ S := by
    rintro la ⟨q, lb⟩ hq hs'
    have rel := CellRelation.absorbBivalent (d := d) [] rest a q b la lb hq
    rw [chainClass_eq_of_relation K d hs' rel]
    refine S.smul_mem _ (IH _ (rel.isNodal hs' one_ne_zero) ?_)
    simp only [nil_append, length_map]
    have := p.length_eq
    simp at this
    omega
  obtain ⟨q, t, rfl⟩ := length_eq_two.1 hw
  simp only [map_cons, map_nil, mem_cons, not_mem_nil, or_false, not_or] at ha hb
  rcases ha with rfl | rfl
  · exact key q.2 t hb.2 hs
  · have hs' : IsNodal ([] ++ disc ([q] ++ [t]) :: edge b t.1 :: rest) := hs
    change chainClass K d ([] ++ disc ([q] ++ [t]) :: edge b t.1 :: rest) ∈ S
    rw [chainClass_rotate_small _ _ (by simp)]
    exact key t.2 q hb.1 hs'.rotate_append

/-- **A cell that is not reduced comes from shorter cells.** -/
theorem IsNodal.chainClass_mem_of_not_isReduced (hr : r.IsNodal) (hn : ¬r.IsReduced)
    (IH : ∀ r' : CellList α β, r'.IsNodal → r'.length < r.length → chainClass K d r' ∈ S) :
    chainClass K d r ∈ S := by
  simp only [IsReduced, not_forall, not_or, exists_prop] at hn
  obtain ⟨a, b, he, x, hx, hax, hst, hbx, hex⟩ := hn
  cases x <;> simp [CellItem.word] at hax
  case annulus => simp [CellItem.isStable] at hst
  rename_i w
  simp only [CellItem.isStable, decide_eq_false_iff_not, not_le] at hst
  have hw : w.length = 1 ∨ w.length = 2 := by
    have := length_pos_of_ne_nil (hr.disc_ne_nil w hx)
    omega
  rcases hw with hw | hw
  swap
  · exact hr.chainClass_mem_of_bivalent IH hw hx he (by simpa using hax) hbx
  obtain ⟨q, rfl⟩ := length_eq_one_iff.1 hw
  obtain ⟨a', la⟩ := q
  obtain rfl : a = a' := by simpa using hax
  replace hbx : b ≠ a := by simpa [CellItem.word] using hbx
  replace hex : ∀ c z u, annulus c (z :: u) ∈ r → z.1 ≠ b := fun c z u h e =>
    hex ⟨rfl, c, z, u, h, e⟩
  have hbs : b ∈ r.slots := by
    rcases he with h | h <;> exact hr.end_mem_slots h (by simp [CellItem.ends])
  obtain ⟨⟨b', lb⟩, hbw, rfl⟩ := mem_map.1 hbs
  obtain ⟨y, hy, hby⟩ := mem_flatMap.1 hbw
  have hxy : disc [(a, la)] ≠ y := by
    rintro rfl
    simp [CellItem.word, hbx] at hby
  obtain ⟨e, he', hev⟩ : ∃ e ∈ r, e = edge a b' ∨ e = edge b' a := by
    rcases he with h | h
    exacts [⟨_, h, .inl rfl⟩, ⟨_, h, .inr rfl⟩]
  obtain ⟨rest, p⟩ := exists_perm_append_of_mem (X := [disc [(a, la)], e, y]) (l := r)
    (by
      rcases hev with rfl | rfl <;> simp only [nodup_cons, mem_cons, not_mem_nil, or_false,
        nodup_nil, and_true, not_or, not_false_eq_true] <;>
      refine ⟨⟨by simp, hxy⟩, ?_⟩ <;> rintro rfl <;> simp [CellItem.word] at hby)
    (by simp [hx, he', hy])
  have hlen : rest.length + 3 = r.length := by simp [p.length_eq]
  -- a disc with two slots at the far end is absorbed in the first place
  by_cases hy₂ : ∃ u, y = disc u ∧ u.length = 2
  · obtain ⟨u, rfl, hu⟩ := hy₂
    refine hr.chainClass_mem_of_bivalent IH hu hy (a := b') (b := a) he.symm
      (mem_map_of_mem hby) fun hau => hxy ?_
    exact eq_of_mem_word (by simpa [CellList.slots, map_flatMap] using hr.nodup_slots) hx hy
      (by simp [CellItem.word]) hau
  refine chainClass_mem_of_perm p (IsNodal.chainClass_mem_of_edge (pre := [disc [(a, la)]])
    (post := y :: rest) hev (hr.of_perm p) fun hs => ?_)
  simp only [cons_append, nil_append] at hs ⊢
  cases y with
  | annulus c u =>
    obtain ⟨v, u', rfl⟩ := append_of_mem hby
    have hv : v ≠ [] := fun h => hex c (b', lb) u' (by simpa [h] using hy) rfl
    rw [← nil_append (disc [(a, la)] :: _), chainClass_unit_annulus _ _ hv]
    exact S.zero_mem
  | disc u =>
    obtain ⟨v, u', rfl⟩ := append_of_mem hby
    rcases lt_trichotomy ((v ++ (b', lb) :: u').length) 3 with h3 | h3 | h3
    · have h1 : (v ++ (b', lb) :: u').length = 1 := by
        have : (v ++ (b', lb) :: u').length ≠ 2 := fun h => hy₂ ⟨_, rfl, h⟩
        simp at this h3 ⊢
        omega
      obtain ⟨rfl, rfl⟩ : v = [] ∧ u' = [] := by
        simp only [length_append, length_cons] at h1
        exact ⟨length_eq_zero_iff.1 (by omega), length_eq_zero_iff.1 (by omega)⟩
      simp only [nil_append] at hs ⊢
      obtain ⟨m, rfl⟩ := Option.ne_none_iff_exists'.1 <|
        hs.label_ne_none_of_unit_pair (a := a) (b := b') (la := la) (lb := lb) (by simp) (by simp)
          (by simp)
      have rel := CellRelation.absorbUnitPair (d := d) (α := α) (β := β) [] rest b' a m la
        (hs.unit_label_eq (a := b') (la := some m) (lb := la) (b := a)
          (x := .disc [(b', some m)]) (by simp) (by simp) (by simp) (by simp [CellItem.word])).symm
      rw [chainClass_eq_of_relation K d hs rel]
      exact S.smul_mem _ (IH _ (rel.isNodal hs one_ne_zero) (by simp; omega))
    · obtain ⟨q₁, q₂, hq⟩ := length_eq_two.1 (show (u' ++ v).length = 2 by simp at h3 ⊢; omega)
      have hs' : IsNodal ([disc [(a, la)], edge b' a] ++ disc (v ++ (b', lb) :: u') :: rest) := hs
      change chainClass K d
        ([disc [(a, la)], edge b' a] ++ disc (v ++ (b', lb) :: u') :: rest) ∈ S
      rw [chainClass_rotate_small _ _ h3.le]
      have hs₂ := hs'.rotate_append
      simp only [cons_append, nil_append, hq] at hs₂ ⊢
      have ht := hs₂.unit_labels (v := []) (a := b') (la := lb) (lb := la) (b := a)
        (w := [q₁, q₂]) (x := .disc [(b', lb), q₁, q₂]) (by simp) (by simp) (by simp) rfl (by simp)
      have rel := CellRelation.absorbUnit (d := d) (α := α) (β := β) [] rest b' a lb la q₁ q₂ ht.1
        (by simpa using ht.2)
      rw [chainClass_eq_of_relation K d hs₂ rel]
      exact S.smul_mem _ (IH _ (rel.isNodal hs₂ one_ne_zero) (by simp; omega))
    · have e₀ := chainClass_unit_disc_of_mem (K := K) (d := d) ([] : CellList α β) [] rest
        (a := b') (b := a) (lb := la) (show (b', lb) ∈ v ++ (b', lb) :: u' by simp) h3
      exact (show chainClass K d _ = 0 from e₀) ▸ S.zero_mem
  | _ => simp [CellItem.word] at hby

/-- **Reduced cells span the chains.** -/
theorem IsNodal.chainClass_mem_of_reduced
    (h : ∀ r : CellList α β, r.IsNodal → r.IsReduced → chainClass K d r ∈ S) :
    ∀ r : CellList α β, r.IsNodal → chainClass K d r ∈ S := by
  intro r
  induction hN : r.length using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    intro hr
    by_cases hred : r.IsReduced
    · exact h r hr hred
    · exact hr.chainClass_mem_of_not_isReduced hred fun r' hr' hlt =>
        ih _ (hN ▸ hlt) r' rfl hr'

end CellList

variable {K : Type w} [CommRing K] {d : ℤ} {α β γ : OpenClosedBoundary L}

/-- Linear maps on chains that agree on reduced cells are equal. -/
theorem surfaceChains_ext_reduced {M : Type*} [AddCommGroup M] [Module K M]
    {F G : SurfaceChains K d α β →ₗ[K] M}
    (h : ∀ r : CellList α β, r.IsNodal → r.IsReduced →
      F (chainClass K d r) = G (chainClass K d r)) :
    F = G :=
  surfaceChains_ext fun r hr =>
    IsNodal.chainClass_mem_of_reduced (S := LinearMap.eqLocus F G) h r hr

namespace CellList

/-- **The Leibniz rule may assume a reduced second cell.** -/
theorem signedSum_boundarySum_glueTerms_of_reduced
    (hG : ∀ l' : CellList α β, l'.IsNodal →
      RespectsRelations K d (glueSum K d l' : CellList β γ → SurfaceChains K d α γ))
    {l : CellList α β} {r : CellList β γ} (hl : l.IsNodal) (hr : r.IsNodal)
    (H : ∀ r' : CellList β γ, r'.IsNodal → r'.IsReduced →
      signedSum K (boundarySum K d) (glueTerms d l r') =
        signedSum K (glueSum K d l) (r'.boundaryTerms d) +
          (((r'.degree d).negOnePow : ℤ) : K) •
            signedSum K (fun t => glueSum K d t r') (l.boundaryTerms d)) :
    signedSum K (boundarySum K d) (glueTerms d l r) =
      signedSum K (glueSum K d l) (r.boundaryTerms d) +
        (((r.degree d).negOnePow : ℤ) : K) •
          signedSum K (fun t => glueSum K d t r) (l.boundaryTerms d) := by
  have hB := fun {α' β' : OpenClosedBoundary L} =>
    respects_boundarySum K d (α := α') (β := β')
  have hT : RespectsRelations K d fun s : CellList β γ =>
      (((s.degree d).negOnePow : ℤ) : K) •
        signedSum K (fun t => glueSum K d t s) (l.boundaryTerms d) := by
    intro s c s' hs h
    refine ⟨fun hs' hd => ?_, fun hn => ?_⟩
    · simp only [hd]
      rw [signedSum_congr (g := fun t => (c : K) • glueSum K d t s')
          fun t ht => (hG t.2 (isNodal_boundaryTerms d hl ht).1 s c s' hs h).1 hs' hd,
        signedSum_smul_chains, chains_smul_smul, chains_smul_smul, mul_comm]
    · simp only
      rw [signedSum_eq_zero fun t ht => (hG t.2 (isNodal_boundaryTerms d hl ht).1 s c s' hs h).2
        hn, chains_smul_zero]
  let φ := liftChains (glueSum K d l) (hG l hl)
  have e₁ : ∀ {s : CellList β γ}, s.IsNodal →
      signedSum K (boundarySum K d) (glueTerms d l s) =
        (liftChains _ hB).comp φ (chainClass K d s) := fun {s} hs => by
    rw [LinearMap.comp_apply, liftChains_chainClass _ hs, glueSum, map_signedSum]
    exact signedSum_congr fun t ht =>
      (liftChains_chainClass hB (isNodal_glueTerms hl hs d ht)).symm
  have e₂ : ∀ {s : CellList β γ}, s.IsNodal →
      signedSum K (glueSum K d l) (s.boundaryTerms d) +
        (((s.degree d).negOnePow : ℤ) : K) •
          signedSum K (fun t => glueSum K d t s) (l.boundaryTerms d) =
        (φ.comp (liftChains _ hB) + liftChains _ hT) (chainClass K d s) := fun {s} hs => by
    rw [LinearMap.add_apply, LinearMap.comp_apply, liftChains_chainClass _ hs,
      liftChains_chainClass _ hs, boundarySum, map_signedSum]
    exact congrArg (· + _) (signedSum_congr fun t ht =>
      (liftChains_chainClass _ (isNodal_boundaryTerms d hs ht).1).symm)
  rw [e₁ hr, e₂ hr]
  exact LinearMap.congr_fun (surfaceChains_ext_reduced fun s hs hred => by
    rw [← e₁ hs, ← e₂ hs, H s hs hred]) _

end CellList

end ChainFactorization
