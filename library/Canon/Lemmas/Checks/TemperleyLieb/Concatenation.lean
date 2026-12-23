import Canon.Lemmas.Checks.TemperleyLieb.Drawing
import Canon.Lemmas.Jordan.ArcPaths
import Canon.Lemmas.Topology.FiniteUnionComponents
import Canon.TemperleyLieb.Algebra

/-!
# Products of Temperley–Lieb diagrams as concatenated drawings

The sources multiply two diagrams by drawing one next to the other, so that the marked points on
their common border agree: the links form new links and closed curves, and every closed curve
becomes a factor, the loop value (Ridout and Saint-Aubin, p.4; Khovanov, p.11). The library joins
the pairings of the marked points one after the other (`TemperleyLiebB.stack`). Both agree:

* `exists_isStacked`: two drawings, one on top of the other, form a drawing and finitely many Jordan
  curves;
* `IsStacked.describes`: the new drawing is described by `Diagram.comp`, and the number of curves is
  `Diagram.loops`;
* `IsStacked.compose_single`, `IsStacked.basis_mul_basis`: composites in the Temperley–Lieb category
  and products in the Temperley–Lieb algebra are therefore those of the sources;
* `exists_tlCat_concatenation`: the same in the Temperley–Lieb category, from two diagrams alone.
-/

open Set Sum Complex Jordan TemperleyLiebB

noncomputable section

namespace Checks.TemperleyLieb

universe u'

/-- A stack of two pairings is read off the components of the two pictures put together. -/
theorem stack_eq_of_components {l m p : ℕ} {K : Type*} [Finite K]
    {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    {ρ : Fin l ⊕ Fin p → Fin l ⊕ Fin p} (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅)
    (hρ : IsPairing ρ ∅) {κ : Fin l ⊕ Fin m → K} {κ' : Fin m ⊕ Fin p → K}
    (hmid : ∀ j, κ (inr j) = κ' (inl j)) (hκ : ∀ x, κ (σ x) = κ x) (hκ' : ∀ x, κ' (τ x) = κ' x)
    (hconn : ∀ (c : Fin l ⊕ Fin m → Bool) (c' : Fin m ⊕ Fin p → Bool), Compat σ c → Compat τ c' →
      (∀ j, c (inr j) = c' (inl j)) → ∃ g : K → Bool, (∀ x, g (κ x) = c x) ∧ ∀ x, g (κ' x) = c' x)
    (hsurj : ∀ k, k ∈ range κ ∨ k ∈ range κ')
    (hout : ∀ x y, Sum.elim (κ ∘ inl) (κ' ∘ inr) x = Sum.elim (κ ∘ inl) (κ' ∘ inr) y ↔
      y = x ∨ y = ρ x) :
    (stack σ τ).1 = ρ ∧
      (stack σ τ).2 = Nat.card {k // k ∉ range (Sum.elim (κ ∘ inl) (κ' ∘ inr))} := by
  classical
  have := Fintype.ofFinite K
  set κ₀ : Fin l ⊕ Fin p → K := Sum.elim (κ ∘ inl) (κ' ∘ inr) with hκ₀
  have key : (2 : ℕ) ^ (stack σ τ).2 • colMatrix Bool (stack σ τ).1 =
      2 ^ Nat.card {k // k ∉ range κ₀} • colMatrix Bool ρ := by
    rw [← Fintype.card_bool, ← colMatrix_mul hσ hτ]
    ext x z
    rw [Matrix.mul_apply, Matrix.smul_apply]
    simp only [colMatrix]
    let e : Fin l ⊕ Fin p → Bool := Sum.elim x z
    let P : (Fin m → Bool) → Prop := fun y => Compat σ (Sum.elim x y) ∧ Compat τ (Sum.elim y z)
    have h1 : ∑ y, wt σ (Sum.elim x y) * wt τ (Sum.elim y z) = Nat.card {y // P y} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [wt, P]
      split_ifs <;> simp_all
    rw [h1]
    -- the colouring of the components given by one of the middle points
    have hg : ∀ y, P y → ∃ g : K → Bool, (∀ o, g (κ₀ o) = e o) ∧ ∀ j, g (κ (inr j)) = y j := by
      intro y hy
      obtain ⟨g, hg, hg'⟩ := hconn _ _ hy.1 hy.2 fun _ => rfl
      refine ⟨g, ?_, fun j => hg (inr j)⟩
      rintro (i | i)
      exacts [hg (inl i), hg' (inr i)]
    by_cases hc : Compat ρ e
    · have hwt : wt ρ (Sum.elim x z) = 1 := if_pos hc
      rw [hwt, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, ← Nat.card_fun]
      symm
      -- the colour of a component, given the colours of the loops
      have hE : ∀ k : K, ∃ v : Bool, ∀ o, κ₀ o = k → v = e o := by
        intro k
        by_cases hk : k ∈ range κ₀
        · obtain ⟨o, rfl⟩ := hk
          refine ⟨e o, fun o' ho' => ?_⟩
          rcases (hout o' o).1 ho' with rfl | rfl
          exacts [rfl, hc _]
        · exact ⟨true, fun o ho => absurd ⟨o, ho⟩ hk⟩
      choose v hv using hE
      let G : ({k // k ∉ range κ₀} → Bool) → K → Bool := fun h k =>
        if hk : k ∈ range κ₀ then v k else h ⟨k, hk⟩
      have hGout : ∀ h o, G h (κ₀ o) = e o := fun h o => by
        rw [show G h (κ₀ o) = v (κ₀ o) from dif_pos (mem_range_self o)]
        exact hv _ o rfl
      have hGP : ∀ h, P fun j => G h (κ (inr j)) := by
        intro h
        have e1 : (Sum.elim x fun j => G h (κ (inr j)) : Fin l ⊕ Fin m → Bool) = G h ∘ κ := by
          funext w
          rcases w with i | j
          exacts [(hGout h (inl i)).symm, rfl]
        have e2 : (Sum.elim (fun j => G h (κ (inr j))) z : Fin m ⊕ Fin p → Bool) = G h ∘ κ' := by
          funext w
          rcases w with j | i
          exacts [congrArg (G h) (hmid j), (hGout h (inr i)).symm]
        refine ⟨fun w => ?_, fun w => ?_⟩
        · rw [e1]
          exact congrArg (G h) (hκ w)
        · rw [e2]
          exact congrArg (G h) (hκ' w)
      refine Nat.card_congr (Equiv.ofBijective (fun h => ⟨fun j => G h (κ (inr j)), hGP h⟩)
        ⟨fun h h' hh => ?_, fun ⟨y, hy⟩ => ?_⟩)
      · have hh' : ∀ j, G h (κ (inr j)) = G h' (κ (inr j)) := fun j =>
          congrFun (congrArg Subtype.val hh) j
        have hGG : ∀ k, G h k = G h' k := by
          intro k
          rcases hsurj k with ⟨i | j, rfl⟩ | ⟨j | i, rfl⟩
          · exact (hGout h (inl i)).trans (hGout h' (inl i)).symm
          · exact hh' j
          · rw [← hmid]
            exact hh' j
          · exact (hGout h (inr i)).trans (hGout h' (inr i)).symm
        funext k
        have := hGG k
        rwa [show G h k = h k from dif_neg k.2, show G h' k = h' k from dif_neg k.2] at this
      · obtain ⟨g, hg0, hgy⟩ := hg y hy
        refine ⟨fun k => g k, Subtype.ext (funext fun j => ?_)⟩
        show G (fun k => g k) (κ (inr j)) = y j
        rw [← hgy j]
        by_cases hk : κ (inr j) ∈ range κ₀
        · obtain ⟨o, ho⟩ := hk
          rw [← ho]
          exact (hGout (fun k => g k) o).trans (hg0 o).symm
        · exact dif_neg hk
    · have hwt : wt ρ (Sum.elim x z) = 0 := if_neg hc
      rw [hwt, smul_zero, Nat.card_eq_zero]
      refine Or.inl ⟨fun ⟨y, hy⟩ => hc fun o => ?_⟩
      obtain ⟨g, hg0, -⟩ := hg y hy
      rw [← hg0, ← hg0, (hout o (ρ o)).2 (Or.inr rfl)]
  exact (eq_of_pow_smul_colMatrix_eq (isPairing_stack hσ hτ) hρ key).symm

/-- Arcs whose ends are put together in pairs form arcs and Jordan curves. -/
theorem exists_paths_of_glued {W : Type*} [Fintype W] {P : W → ℂ} {F θ : W → W} {B : W → Set ℂ}
    (hF : ∀ w, F (F w) = w) (hFne : ∀ w, F w ≠ w) (hθ : ∀ w, θ (θ w) = w)
    (hP : ∀ v w, P v = P w ↔ v = w ∨ v = θ w) (hB : ∀ w, IsArc (B w) (P w) (P (F w)))
    (hBF : ∀ w, B (F w) = B w)
    (hmeet : ∀ v w, w ≠ v → w ≠ F v → ∀ z ∈ B v ∩ B w, z = P v ∨ z = P (F v))
    (hfree : ∀ v w, θ w = w → P w ∈ B v → w = v ∨ w = F v) :
    ∃ N 𝒞 : Set (Set ℂ), 𝒞.Finite ∧ (∀ C ∈ 𝒞, IsJordanCurve C ∧ ∀ w, θ w = w → P w ∉ C) ∧
      (∀ A ∈ N, ∃ v w, IsArc A (P v) (P w) ∧ θ v = v ∧ θ w = w ∧
        ∀ x, θ x = x → P x ∈ A → x = v ∨ x = w) ∧
      (N ∪ 𝒞).PairwiseDisjoint id ∧ ⋃₀ (N ∪ 𝒞) = ⋃ w, B w := by
  classical
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat W
  set I : Finset W := Finset.univ.filter fun w => r w < r (F w) with hI
  have mem_I : ∀ w, w ∈ I ↔ r w < r (F w) := fun w => by simp [hI]
  have hrep : ∀ w, w ∈ I ∨ F w ∈ I := fun w => by
    rw [mem_I, mem_I, hF]
    exact lt_or_gt_of_ne fun h => hFne w (hr h).symm
  have hI' : ∀ v ∈ I, ∀ w ∈ I, w ≠ v → w ≠ F v := by
    rintro v hv w hw - rfl
    rw [mem_I, hF] at hw
    exact lt_asymm ((mem_I v).1 hv) hw
  set E : Set ℂ := P '' {w | θ w = w} with hE
  have hPE : ∀ w, P w ∈ E ↔ θ w = w := by
    refine fun w => ⟨?_, fun h => ⟨w, h, rfl⟩⟩
    rintro ⟨v, hv, hvw⟩
    rcases (hP v w).1 hvw with rfl | rfl
    · exact hv
    · have : θ (θ w) = θ w := hv
      rw [hθ] at this
      exact this.symm
  obtain ⟨J, hJ, B', p, q, 𝒞, h𝒞, hC, hB', -, hdis, hun, -⟩ :=
    exists_paths_of_arcs (E := E) (δ := fun _ _ => 0) (I := I) (A := B) (a := P)
      (b := fun w => P (F w)) (w := fun _ => 0) (fun w _ => hB w)
      (fun v hv w hw hvw z hz => hmeet v w hvw.symm (hI' v hv w hw hvw.symm) z hz)
      (fun v _ z hz => by
        obtain ⟨hzv, w, hw, rfl⟩ := hz
        rcases hfree v w hw hzv with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl])
      (fun v hv z hz => by
        obtain ⟨w, hw, rfl⟩ : ∃ w, (w = v ∨ w = F v) ∧ P w = z := by
          rcases hz with rfl | rfl
          exacts [⟨v, Or.inl rfl, rfl⟩, ⟨F v, Or.inr rfl, rfl⟩]
        by_cases hθw : θ w = w
        · refine Or.inl ⟨(hPE w).2 hθw, fun j hj hzj => ?_⟩
          by_contra hjv
          have hjF := hI' v hv j hj hjv
          rcases hfree j w hθw hzj with rfl | rfl
          · exact hw.elim hjv hjF
          · rcases hw with h | h
            · exact hjF (by rw [← h, hF])
            · exact hjv (by rw [← hF j, h, hF])
        · refine Or.inr ⟨fun h => hθw ((hPE w).1 h), ?_⟩
          have hend : ∀ j, (P w = P j ∨ P w = P (F j)) ↔
              (w = j ∨ w = F j) ∨ (θ w = j ∨ θ w = F j) := fun j => by
            rw [eq_comm, hP, eq_comm (a := P w), hP]
            constructor
            · rintro ((h | h) | (h | h))
              exacts [Or.inl (Or.inl h.symm), Or.inr (Or.inl h.symm), Or.inl (Or.inr h.symm),
                Or.inr (Or.inr h.symm)]
            · rintro ((h | h) | (h | h))
              exacts [Or.inl (Or.inl h.symm), Or.inr (Or.inl h.symm), Or.inl (Or.inr h.symm),
                Or.inr (Or.inr h.symm)]
          have hne : θ w ≠ F w := fun h => (hB w).ne (((hP (F w) w).2 (Or.inr h.symm)).symm)
          have hwF : ∀ j, (w = j ∨ w = F j) → ∀ i, (w = i ∨ w = F i) → j = i ∨ j = F i := by
            rintro j (rfl | rfl) i h
            · exact h
            · rcases h with h | h
              · exact Or.inr (by rw [← h, hF])
              · exact Or.inl (by rw [← hF j, h, hF])
          obtain ⟨j, hj, hjw⟩ : ∃ j ∈ I, θ w = j ∨ θ w = F j := by
            rcases hrep (θ w) with h | h
            exacts [⟨_, h, Or.inl rfl⟩, ⟨_, h, Or.inr (hF _).symm⟩]
          refine ⟨j, ⟨hj, ?_, (hend j).2 (Or.inr hjw)⟩, ?_⟩
          · rintro rfl
            rcases hw with rfl | rfl <;> rcases hjw with h | h
            · exact hθw h
            · exact hne h
            · exact hne (h.trans (hF _).symm)
            · exact hθw h
          · rintro i ⟨hi, hiv, hiw⟩
            rcases (hend i).1 hiw with h | h
            · exact absurd (hwF i h v hw) (not_or.2 ⟨hiv, hI' v hv i hi hiv⟩)
            · by_contra hij
              have h1 := hI' j hj i hi hij
              rcases h with h | h <;> rcases hjw with h' | h'
              · exact hij (h.symm.trans h')
              · exact h1 (h.symm.trans h')
              · exact h1 (by rw [← h', h, hF])
              · exact hij (by rw [← hF i, ← h, h', hF]))
      (fun _ _ => rfl) (fun _ _ _ => by simp) (fun _ _ => le_rfl) fun _ _ => le_rfl
  refine ⟨B' '' J, 𝒞, h𝒞, fun C hC' => ⟨(hC C hC').1, fun w hw h =>
    disjoint_left.1 (hC C hC').2 h ((hPE w).2 hw)⟩, ?_, hdis, hun.trans ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨harc, hend⟩ := hB' k hk
    have h1 : p k ∈ E := (hend ▸ mem_insert _ _ : p k ∈ B' k ∩ E).2
    have h2 : q k ∈ E := (hend ▸ mem_insert_of_mem _ rfl : q k ∈ B' k ∩ E).2
    obtain ⟨v, hv, hvp⟩ := h1
    obtain ⟨w, hw, hwq⟩ := h2
    refine ⟨v, w, hvp.symm ▸ hwq.symm ▸ harc, hv, hw, fun x hx hxk => ?_⟩
    have : P x ∈ B' k ∩ E := ⟨hxk, (hPE x).2 hx⟩
    rw [hend] at this
    rcases this with h | h
    · rcases (hP x v).1 (h.trans hvp.symm) with h' | h'
      exacts [Or.inl h', Or.inl (h'.trans hv)]
    · rcases (hP x w).1 (h.trans hwq.symm) with h' | h'
      exacts [Or.inr h', Or.inr (h'.trans hw)]
  · refine Subset.antisymm (iUnion₂_subset fun w _ => subset_iUnion B w) (iUnion_subset fun w => ?_)
    rcases hrep w with h | h
    · exact subset_iUnion₂_of_subset w h subset_rfl
    · rw [← hBF]
      exact subset_iUnion₂_of_subset (F w) h subset_rfl

/-- Two drawings put on top of each other form the drawing `N` and the closed curves `𝒞`. -/
structure IsStacked (s u : ℝ) {l p : ℕ} (a : Fin l → ℝ) (c : Fin p → ℝ) (L M N 𝒞 : Set (Set ℂ)) :
    Prop where
  isDrawing : IsDrawing s u a c N
  isJordanCurve : ∀ C ∈ 𝒞, IsJordanCurve C ∧ ∀ z ∈ C, z.im ∈ Ioo s u
  finite : 𝒞.Finite
  disjoint : (N ∪ 𝒞).PairwiseDisjoint id
  sUnion_eq : ⋃₀ (N ∪ 𝒞) = ⋃₀ (L ∪ M)

variable {l m p : ℕ} {s t u : ℝ} {a : Fin l → ℝ} {b : Fin m → ℝ} {c : Fin p → ℝ}
  {L M N 𝒞 : Set (Set ℂ)}

/-- The marked points of two strips, one on top of the other, with the middle ones twice. -/
def stackedPoint (s t u : ℝ) (a : Fin l → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) :
    (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → ℂ :=
  Sum.elim (markedPoint s t a b) (markedPoint t u b c)

/-- The exchange of the two copies of the middle points. -/
def middleSwap : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)
  | inl (inl i) => inl (inl i)
  | inl (inr j) => inr (inl j)
  | inr (inl j) => inl (inr j)
  | inr (inr k) => inr (inr k)

/-- Two of the marked points agree only if they are the two copies of a middle point. -/
theorem stackedPoint_eq_iff (hst : s < t) (htu : t < u) (ha : StrictMono a) (hb : StrictMono b)
    (hc : StrictMono c) (v w : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) :
    stackedPoint s t u a b c v = stackedPoint s t u a b c w ↔ v = w ∨ v = middleSwap w := by
  have h1 := injective_markedPoint hst ha hb
  have h2 := injective_markedPoint htu hb hc
  have him : ∀ {z w : ℂ}, z = w → z.im = w.im := fun h => congrArg im h
  constructor
  · intro h
    rcases v with v | v <;> rcases w with w | w
    · exact Or.inl (congrArg inl (h1 h))
    · rcases v with i | j <;> rcases w with j' | k
      · exact absurd (him h) hst.ne
      · exact absurd (him h) (hst.trans htu).ne
      · exact Or.inr (congrArg _ (congrArg inr (hb.injective (congrArg re h))))
      · exact absurd (him h) htu.ne
    · rcases v with j | k <;> rcases w with i | j'
      · exact absurd (him h) hst.ne'
      · exact Or.inr (congrArg _ (congrArg inl (hb.injective (congrArg re h))))
      · exact absurd (him h) (hst.trans htu).ne'
      · exact absurd (him h) htu.ne'
    · exact Or.inl (congrArg inr (h2 h))
  · rintro (rfl | rfl)
    · rfl
    · rcases w with (i | j) | (j | k) <;> rfl

/-- The links of two drawings, one on top of the other, meet in marked points only. -/
theorem IsFamily.eq_of_mem_inter {f : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {A : Fin l ⊕ Fin m → Set ℂ}
    {g : Fin m ⊕ Fin p → Fin m ⊕ Fin p} {B : Fin m ⊕ Fin p → Set ℂ} (hA : IsFamily s t a b f A)
    (hB : IsFamily t u b c g B) (hst : s < t) (htu : t < u)
    {v w : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)} (hvw : w ≠ v) (hvw' : w ≠ Sum.map f g v) {z : ℂ}
    (hz : z ∈ Sum.elim A B v) (hz' : z ∈ Sum.elim A B w) :
    z = stackedPoint s t u a b c v ∨ z = stackedPoint s t u a b c (Sum.map f g v) := by
  rcases v with v | v <;> rcases w with w | w
  · exact absurd hz' (disjoint_left.1 (hA.disjoint v w (fun h => hvw (h ▸ rfl))
      fun h => hvw' (h ▸ rfl)) hz)
  · have h1 : z.im = t := le_antisymm (hA.im_mem hst hz).2 (hB.im_mem htu hz').1
    exact (or_assoc.2 (hA.between v z hz)).resolve_right fun h => h.2.ne h1
  · have h1 : z.im = t := le_antisymm (hA.im_mem hst hz').2 (hB.im_mem htu hz).1
    exact (or_assoc.2 (hB.between v z hz)).resolve_right fun h => h.1.ne' h1
  · exact absurd hz' (disjoint_left.1 (hB.disjoint v w (fun h => hvw (h ▸ rfl))
      fun h => hvw' (h ▸ rfl)) hz)

/-- Two drawings can be put on top of each other. -/
theorem exists_isStacked (hst : s < t) (htu : t < u) (ha : StrictMono a) (hb : StrictMono b)
    (hc : StrictMono c) (hL : IsDrawing s t a b L) (hM : IsDrawing t u b c M) :
    ∃ N 𝒞, IsStacked s u a c L M N 𝒞 := by
  obtain ⟨f, A, hA, rfl⟩ := hL.exists_isFamily hst ha hb
  obtain ⟨g, B, hB, rfl⟩ := hM.exists_isFamily htu hb hc
  have hP := stackedPoint_eq_iff hst htu ha hb hc
  obtain ⟨N, 𝒞, hfin, h𝒞, hN, hdis, hun⟩ := exists_paths_of_glued
    (P := stackedPoint s t u a b c) (F := Sum.map f g) (θ := middleSwap) (B := Sum.elim A B)
    (by rintro (v | v); exacts [congrArg inl (hA.involutive v), congrArg inr (hB.involutive v)])
    (by rintro (v | v) h; exacts [hA.ne v (inl_injective h), hB.ne v (inr_injective h)])
    (by rintro ((i | j) | (j | k)) <;> rfl) hP
    (by rintro (v | v); exacts [hA.isArc v, hB.isArc v])
    (by rintro (v | v); exacts [hA.partner v, hB.partner v])
    (fun v w hvw hvw' z hz => hA.eq_of_mem_inter hB hst htu hvw hvw' hz.1 hz.2)
    (by
      rintro (v | v) ((i | j) | (j | k)) hw h
      · exact ((hA.mem_iff (y := inl i)).1 h).imp (congrArg inl) (congrArg inl)
      · exact absurd hw (by simp [middleSwap])
      · exact absurd hw (by simp [middleSwap])
      · exact absurd (hA.im_mem hst h).2 (not_le.2 htu)
      · exact absurd (hB.im_mem htu h).1 (not_le.2 hst)
      · exact absurd hw (by simp [middleSwap])
      · exact absurd hw (by simp [middleSwap])
      · exact ((hB.mem_iff (y := inr k)).1 h).imp (congrArg inr) (congrArg inr))
  have hunion : ⋃ w, Sum.elim A B w = ⋃₀ (range A ∪ range B) := by
    rw [iUnion_sum, sUnion_union, sUnion_range, sUnion_range]
    rfl
  -- the outer marked points
  let out : Fin l ⊕ Fin p → (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) := Sum.map inl inr
  have hout : ∀ x, stackedPoint s t u a b c (out x) = markedPoint s u a c x := by
    rintro (i | k) <;> rfl
  have hθ : ∀ w : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p), middleSwap w = w ↔ ∃ x, out x = w := by
    rintro ((i | j) | (j | k))
    · exact ⟨fun _ => ⟨inl i, rfl⟩, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by simp [middleSwap]), by rintro ⟨x | x, h⟩ <;> simp [out] at h⟩
    · exact ⟨fun h => absurd h (by simp [middleSwap]), by rintro ⟨x | x, h⟩ <;> simp [out] at h⟩
    · exact ⟨fun _ => ⟨inr k, rfl⟩, fun _ => rfl⟩
  have hbet : ∀ z ∈ ⋃₀ (N ∪ 𝒞), (∃ x, z = markedPoint s u a c x) ∨ z.im ∈ Ioo s u := by
    intro z hz
    have key : (∃ w, z = stackedPoint s t u a b c w) ∨ z.im ∈ Ioo s u := by
      rw [hun] at hz
      obtain ⟨w | w, hw⟩ := mem_iUnion.1 hz
      · rcases hA.between w z hw with h | h | h
        · exact Or.inl ⟨inl w, h⟩
        · exact Or.inl ⟨inl (f w), h⟩
        · exact Or.inr ⟨h.1, h.2.trans htu⟩
      · rcases hB.between w z hw with h | h | h
        · exact Or.inl ⟨inr w, h⟩
        · exact Or.inl ⟨inr (g w), h⟩
        · exact Or.inr ⟨hst.trans h.1, h.2⟩
    rcases key with ⟨(i | j) | (j | k), rfl⟩ | h
    exacts [Or.inl ⟨inl i, rfl⟩, Or.inr ⟨hst, htu⟩, Or.inr ⟨hst, htu⟩, Or.inl ⟨inr k, rfl⟩,
      Or.inr h]
  refine ⟨N, 𝒞, ⟨fun A' hA' => ?_, hdis.subset subset_union_left, fun x => ?_⟩,
    fun C hC => ⟨(h𝒞 C hC).1, fun z hz => ?_⟩, hfin, hdis, hun.trans hunion⟩
  · obtain ⟨v, w, harc, hv, hw, hend⟩ := hN A' hA'
    obtain ⟨x, rfl⟩ := (hθ v).1 hv
    obtain ⟨y, rfl⟩ := (hθ w).1 hw
    rw [hout, hout] at harc
    refine ⟨x, y, harc, fun z hz => ?_⟩
    rcases hbet z ⟨A', Or.inl hA', hz⟩ with ⟨x', rfl⟩ | h
    · rw [← hout] at hz
      rcases hend (out x') ((hθ _).2 ⟨x', rfl⟩) hz with h | h
      · exact Or.inl (by rw [← hout, ← hout, h])
      · exact Or.inr (Or.inl (by rw [← hout, ← hout, h]))
    · exact Or.inr (Or.inr h)
  · have hx : markedPoint s u a c x ∈ ⋃₀ (N ∪ 𝒞) := by
      rw [hun, ← hout]
      refine mem_iUnion.2 ⟨out x, ?_⟩
      rcases x with i | k
      exacts [(hA.isArc _).left_mem, (hB.isArc _).left_mem]
    obtain ⟨A', hA' | hA', hxA⟩ := hx
    · exact ⟨A', hA', hxA⟩
    · rw [← hout] at hxA
      exact absurd hxA ((h𝒞 A' hA').2 _ ((hθ _).2 ⟨x, rfl⟩))
  · rcases hbet z ⟨C, Or.inr hC, hz⟩ with ⟨x, rfl⟩ | h
    · rw [← hout] at hz
      exact absurd hz ((h𝒞 C hC).2 _ ((hθ _).2 ⟨x, rfl⟩))
    · exact h

/-- The links and closed curves of two drawings on top of each other: they are the components of the
picture, each of them contains marked points, and a colouring of the marked points which is constant
on the links and at the middle points comes from a colouring of the components. -/
theorem IsStacked.exists_components (hst : s < t) (htu : t < u) (ha : StrictMono a)
    (hb : StrictMono b) (hc : StrictMono c) (hL : IsDrawing s t a b L) (hM : IsDrawing t u b c M)
    {d : Diagram l m} {e : Diagram m p} (hd : Describes s t a b L d) (he : Describes t u b c M e)
    (h : IsStacked s u a c L M N 𝒞) :
    ∃ κ : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → ↥(N ∪ 𝒞),
      (∀ w (k : ↥(N ∪ 𝒞)), stackedPoint s t u a b c w ∈ k.1 ↔ κ w = k) ∧ Function.Surjective κ ∧
      (∀ w, κ (Sum.map d.1 e.1 w) = κ w) ∧
      ∀ col : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → Bool, (∀ w, col (Sum.map d.1 e.1 w) = col w) →
        (∀ w, col (middleSwap w) = col w) → ∃ g : ↥(N ∪ 𝒞) → Bool, ∀ w, g (κ w) = col w := by
  classical
  obtain ⟨f, A, hA, rfl⟩ := hL.exists_isFamily hst ha hb
  obtain ⟨g, B, hB, rfl⟩ := hM.exists_isFamily htu hb hc
  obtain rfl := hA.eq_of_describes hd
  obtain rfl := hB.eq_of_describes he
  let S : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → Set ℂ := Sum.elim A B
  let P := stackedPoint s t u a b c
  let K := ↥(N ∪ 𝒞)
  have hSP : ∀ w, P w ∈ S w := by
    rintro (x | x)
    exacts [(hA.isArc x).left_mem, (hB.isArc x).left_mem]
  have hScon : ∀ w, IsPreconnected (S w) := by
    rintro (x | x)
    exacts [(hA.isArc x).isPreconnected, (hB.isArc x).isPreconnected]
  have hScl : ∀ w, IsClosed (S w) := by
    rintro (x | x)
    exacts [(hA.isArc x).isCompact.isClosed, (hB.isArc x).isCompact.isClosed]
  have hKcl : ∀ k : K, IsClosed k.1 ∧ IsConnected k.1 := by
    rintro ⟨C, hC | hC⟩
    · obtain ⟨x, y, hxy, -⟩ := h.isDrawing.isArc C hC
      exact ⟨hxy.isCompact.isClosed, hxy.isConnected⟩
    · obtain ⟨γ, hγ, -, he⟩ := (h.isJordanCurve _ hC).1
      exact ⟨he ▸ (isCompact_range hγ).isClosed, he ▸ isConnected_range hγ⟩
  have : Finite K := by
    obtain ⟨-, C, -, hC⟩ := h.isDrawing.exists_isFamily (hst.trans htu) ha hc
    exact ((hC ▸ finite_range C).union h.finite).to_subtype
  have hKd : Pairwise (Function.onFun Disjoint fun k : K => k.1) := fun k k' hne =>
    h.disjoint k.2 k'.2 fun e => hne (Subtype.ext e)
  have hunion : ⋃ k : K, k.1 = ⋃ w, S w := by
    rw [← sUnion_eq_iUnion, h.sUnion_eq, iUnion_sum, sUnion_union, sUnion_range, sUnion_range]
    rfl
  have huniq : ∀ {z : ℂ} {k k' : K}, z ∈ k.1 → z ∈ k'.1 → k = k' := fun {z k k'} hz hz' => by
    by_contra hne
    exact disjoint_left.1 (hKd hne) hz hz'
  have hSK : ∀ (w) (k : K), (S w ∩ k.1).Nonempty → S w ⊆ k.1 := fun w k hk =>
    (hScon w).subset_of_subset_iUnion_of_pairwise_disjoint (fun k => (hKcl k).1) hKd
      (hunion ▸ subset_iUnion S w) hk
  have hex : ∀ w, ∃ k : K, P w ∈ k.1 := fun w =>
    mem_iUnion.1 (hunion ▸ mem_iUnion.2 ⟨w, hSP w⟩ : P w ∈ ⋃ k : K, k.1)
  choose κ hκ using hex
  have hκS : ∀ w, S w ⊆ (κ w).1 := fun w => hSK w _ ⟨P w, hSP w, hκ w⟩
  refine ⟨κ, fun w k => ⟨fun hw => huniq (hκ w) hw, fun hw => hw ▸ hκ w⟩, fun k => ?_, ?_,
    fun col hcolF hcolM => ?_⟩
  · obtain ⟨z, hz⟩ := (hKcl k).2.nonempty
    obtain ⟨w, hw⟩ := mem_iUnion.1 (hunion ▸ mem_iUnion.2 ⟨k, hz⟩ : z ∈ ⋃ w, S w)
    exact ⟨w, huniq (hκ w) (hSK w k ⟨z, hw, hz⟩ (hSP w))⟩
  · rintro (x | x)
    exacts [huniq (hκ _) (hκS (inl x) (hA.isArc x).right_mem),
      huniq (hκ _) (hκS (inr x) (hB.isArc x).right_mem)]
  · have hcolP : ∀ v w, P v = P w → col v = col w := by
      intro v w hvw
      rcases (stackedPoint_eq_iff hst htu ha hb hc v w).1 hvw with rfl | rfl
      exacts [rfl, hcolM w]
    let T : Bool → Set ℂ := fun β => ⋃ w ∈ {w | col w = β}, S w
    have hT : ∀ β, IsClosed (T β) := fun β => (toFinite _).isClosed_biUnion fun w _ => hScl w
    have hTT : ∀ z, z ∈ T true → z ∈ T false → False := by
      intro z hz hz'
      obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 hz
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz'
      have hv : col v = true := hv
      have hw : col w = false := hw
      have n1 : w ≠ v := by
        rintro rfl
        exact Bool.false_ne_true (hw.symm.trans hv)
      have n2 : w ≠ Sum.map d.1 e.1 v := by
        rintro rfl
        exact Bool.false_ne_true (hw.symm.trans ((hcolF v).trans hv))
      have n3 : v ≠ Sum.map d.1 e.1 w := by
        rintro rfl
        exact Bool.false_ne_true (hw.symm.trans ((hcolF w).symm.trans hv))
      obtain ⟨v', hv', rfl⟩ : ∃ v', col v' = col v ∧ P v' = z := by
        rcases hA.eq_of_mem_inter hB hst htu n1 n2 hzv hzw with e | e
        exacts [⟨v, rfl, e.symm⟩, ⟨_, hcolF v, e.symm⟩]
      obtain ⟨w', hw', e'⟩ : ∃ w', col w' = col w ∧ P w' = P v' := by
        rcases hA.eq_of_mem_inter hB hst htu n1.symm n3 hzw hzv with e | e
        exacts [⟨w, rfl, e.symm⟩, ⟨_, hcolF w, e.symm⟩]
      exact Bool.false_ne_true (hw.symm.trans (hw'.symm.trans ((hcolP _ _ e').trans
        (hv'.trans hv))))
    have hdich : ∀ k : K, k.1 ⊆ T true ∨ k.1 ⊆ T false := by
      intro k
      have hk : k.1 ⊆ T true ∪ T false := fun z hz => by
        obtain ⟨w, hw⟩ := mem_iUnion.1 (hunion ▸ mem_iUnion.2 ⟨k, hz⟩ : z ∈ ⋃ w, S w)
        cases hcw : col w
        · exact Or.inr (mem_iUnion₂.2 ⟨w, hcw, hw⟩)
        · exact Or.inl (mem_iUnion₂.2 ⟨w, hcw, hw⟩)
      refine isPreconnected_iff_subset_of_disjoint_closed.1 (hKcl k).2.isPreconnected _ _ (hT _)
        (hT _) hk ?_
      exact eq_empty_iff_forall_notMem.2 fun z hz => hTT z hz.2.1 hz.2.2
    refine ⟨fun k => decide (k.1 ⊆ T true), fun w => ?_⟩
    have hw : P w ∈ T (col w) := mem_iUnion₂.2 ⟨w, rfl, hSP w⟩
    cases hcw : col w
    · rw [hcw] at hw
      exact decide_eq_false fun hsub => hTT _ (hsub (hκ w)) hw
    · rw [hcw] at hw
      exact decide_eq_true ((hdich (κ w)).resolve_right fun hsub => hTT _ hw (hsub (hκ w)))

/-- The diagram of two drawings on top of each other is the composite of their diagrams, and the
closed curves are counted by `loops`. -/
theorem IsStacked.describes (hst : s < t) (htu : t < u) (ha : StrictMono a) (hb : StrictMono b)
    (hc : StrictMono c) (hL : IsDrawing s t a b L) (hM : IsDrawing t u b c M) {d : Diagram l m}
    {e : Diagram m p} (hd : Describes s t a b L d) (he : Describes t u b c M e)
    (h : IsStacked s u a c L M N 𝒞) :
    Describes s u a c N (d.comp e) ∧ 𝒞.ncard = d.loops e := by
  have hsu := hst.trans htu
  obtain ⟨κ, hκ, hsurj, hκF, hconn⟩ := h.exists_components hst htu ha hb hc hL hM hd he
  obtain ⟨r, hr, -⟩ := h.isDrawing.existsUnique_diagram hsu ha hc
  obtain ⟨k, C, hC, rfl⟩ := h.isDrawing.exists_isFamily hsu ha hc
  obtain rfl := hC.eq_of_describes hr
  have : Finite ↥(range C ∪ 𝒞) := ((finite_range C).union h.finite).to_subtype
  have hout : ∀ x, Sum.elim (κ ∘ inl ∘ inl) (κ ∘ inr ∘ inr) x =
      (⟨C x, Or.inl (mem_range_self x)⟩ : ↥(range C ∪ 𝒞)) := by
    rintro (i | j)
    exacts [(hκ _ _).1 (hC.isArc (inl i)).left_mem, (hκ _ _).1 (hC.isArc (inr j)).left_mem]
  obtain ⟨h1, h2⟩ := stack_eq_of_components (κ := κ ∘ inl) (κ' := κ ∘ inr)
    d.isPairing e.isPairing r.isPairing
    (fun j => (hκ (inl (inr j)) _).1 ((hκ (inr (inl j)) _).2 rfl))
    (fun x => hκF (inl x)) (fun x => hκF (inr x))
    (fun c₁ c₂ hc₁ hc₂ hmid => by
      obtain ⟨g, hg⟩ := hconn (Sum.elim c₁ c₂) (by rintro (x | x); exacts [hc₁ x, hc₂ x])
        (by rintro ((i | j) | (j | k)); exacts [rfl, (hmid j).symm, hmid j, rfl])
      exact ⟨g, fun x => hg (inl x), fun x => hg (inr x)⟩)
    (fun k => by
      obtain ⟨x | x, hx⟩ := hsurj k
      exacts [Or.inl ⟨x, hx⟩, Or.inr ⟨x, hx⟩])
    (ρ := r.1) (fun x y => by
      refine Iff.trans ?_ hC.mem_iff
      refine (Eq.congr (hout x) (hout y)).trans ⟨fun hxy => ?_, fun hxy => ?_⟩
      · have hCxy : C x = C y := congrArg Subtype.val hxy
        exact hCxy ▸ (hC.isArc y).left_mem
      · refine Subtype.ext (by_contra fun hne => ?_)
        exact disjoint_left.1 (h.disjoint (Or.inl (mem_range_self x)) (Or.inl (mem_range_self y))
          hne) hxy (hC.isArc y).left_mem)
  have hr' : d.comp e = r := Subtype.ext h1
  refine ⟨hr' ▸ hr, ?_⟩
  rw [show d.loops e = _ from h2, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun C' : 𝒞 => ⟨⟨C'.1, Or.inr C'.2⟩, ?_⟩) ⟨?_, ?_⟩)
  · rintro ⟨x, hx⟩
    have hx' : C x = C'.1 := congrArg Subtype.val ((hout x).symm.trans hx)
    exact (im_markedPoint_mem hsu x).2 ((h.isJordanCurve _ C'.2).2 _ (hx' ▸ (hC.isArc x).left_mem))
  · intro C₁ C₂ h12
    exact Subtype.ext (congrArg (fun k => k.1.1) h12)
  · rintro ⟨⟨_, ⟨x, rfl⟩ | hk⟩, hk'⟩
    · exact absurd ⟨x, hout x⟩ hk'
    · exact ⟨⟨_, hk⟩, rfl⟩

/-- The composite of two diagrams is the diagram of the concatenated drawing, times the loop value
for every closed curve. -/
theorem IsStacked.compose_single {k : Type*} [CommRing k] {δ : k} (hst : s < t) (htu : t < u)
    (ha : StrictMono a) (hb : StrictMono b) (hc : StrictMono c) (hL : IsDrawing s t a b L)
    (hM : IsDrawing t u b c M) {d : Diagram l m} {e : Diagram m p} {r : Diagram l p}
    (hd : Describes s t a b L d) (he : Describes t u b c M e) (h : IsStacked s u a c L M N 𝒞)
    (hr : Describes s u a c N r) :
    compose δ (Finsupp.single d 1) (Finsupp.single e 1) = Finsupp.single r (δ ^ 𝒞.ncard) := by
  obtain ⟨h1, h2⟩ := h.describes hst htu ha hb hc hL hM hd he
  rw [(h.isDrawing.existsUnique_diagram (hst.trans htu) ha hc).unique hr h1, h2,
    compose_single_single, one_mul, one_mul]

/-- The product of two diagrams in the Temperley–Lieb algebra is the diagram of the concatenated
drawing, times the loop value for every closed curve. -/
theorem IsStacked.basis_mul_basis {k : Type u'} [CommRing k] {δ : k} {n : ℕ} {a b c : Fin n → ℝ}
    (hst : s < t) (htu : t < u) (ha : StrictMono a) (hb : StrictMono b) (hc : StrictMono c)
    (hL : IsDrawing s t a b L) (hM : IsDrawing t u b c M) {d e r : Diagram n n}
    (hd : Describes s t a b L d) (he : Describes t u b c M e) (h : IsStacked s u a c L M N 𝒞)
    (hr : Describes s u a c N r) :
    TL.basis k δ n e * TL.basis k δ n d = δ ^ 𝒞.ncard • TL.basis k δ n r := by
  have e1 : ∀ x : Diagram n n, TL.basis k δ n x = (Finsupp.single x 1 : Diagram n n →₀ k) :=
    congrFun Finsupp.coe_basisSingleOne
  rw [e1, e1, e1]
  refine (h.compose_single hst htu ha hb hc hL hM hd he hr).trans ?_
  show _ = δ ^ 𝒞.ncard • (Finsupp.single r 1 : Diagram n n →₀ k)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **Composition in the Temperley–Lieb category is concatenation.** Any two diagrams have drawings.
Two drawings of them, one on top of the other, consist of the links of a third diagram and of closed
curves, and the composite is the third diagram times the loop value for every closed curve. -/
theorem exists_tlCat_concatenation {k : Type u'} [CommRing k] {δ : k} (hst : s < t) (htu : t < u)
    (ha : StrictMono a) (hb : StrictMono b) (hc : StrictMono c) (d : Diagram l m)
    (e : Diagram m p) :
    (∃ L M, (IsDrawing s t a b L ∧ Describes s t a b L d) ∧
      IsDrawing t u b c M ∧ Describes t u b c M e) ∧
    ∀ L M, IsDrawing s t a b L → Describes s t a b L d →
      IsDrawing t u b c M → Describes t u b c M e →
      ∃ (N 𝒞 : Set (Set ℂ)) (r : Diagram l p), IsStacked s u a c L M N 𝒞 ∧ Describes s u a c N r ∧
        @CategoryTheory.CategoryStruct.comp (TLCat k δ) _ (TLCat.obj k δ l) (TLCat.obj k δ m)
          (TLCat.obj k δ p) (Finsupp.single d 1) (Finsupp.single e 1) =
            Finsupp.single r (δ ^ 𝒞.ncard) := by
  obtain ⟨L₀, hL₀⟩ := exists_isDrawing hst ha hb d
  obtain ⟨M₀, hM₀⟩ := exists_isDrawing htu hb hc e
  refine ⟨⟨L₀, M₀, hL₀, hM₀⟩, fun L M hL hd hM he => ?_⟩
  obtain ⟨N, 𝒞, h⟩ := exists_isStacked hst htu ha hb hc hL hM
  have hr := (h.describes hst htu ha hb hc hL hM hd he).1
  exact ⟨N, 𝒞, d.comp e, h, hr, h.compose_single hst htu ha hb hc hL hM hd he hr⟩

end Checks.TemperleyLieb
