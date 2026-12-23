/-
Two networks that agree near a frontier can be spliced along it.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Basic

/-!
# Existence of splices

## Main results

* `DefectTQFT.FRS.Network.exists_isSplice`: two networks that agree near the frontier of an open
  set, both flat there, have a splice along it.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- An attached leg stays one on a curve through its end in the same way. -/
theorem _root_.DefectTQFT.FRS.SameAt.isAttachedAt {f f' : ℝ → X.carrier × ℝ}
    {ν ν' : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {g : ℝ × ℝ → X.carrier} {e top : Bool} {x : ℝ}
    (h : SameAt f ν (level e) f' ν' (level e)) (ha : IsAttachedAt f' ν' g e top x) :
    IsAttachedAt f ν g e top x := by
  obtain ⟨ep, ef, y, hy, ev⟩ := h
  obtain ⟨hp, ⟨α, β, hβ, hv⟩, hν⟩ := ha
  refine ⟨ep.trans hp, ⟨y * α, y * β, mul_pos hy hβ, ?_⟩, ef.trans hν⟩
  rw [ev, smul_comm, hv, Prod.smul_mk, smul_zero, smul_add, smul_smul, smul_smul, mul_assoc]

/-- Legs are attached inside their coupons. -/
theorem leg_point (N : Network X) {c : Fin N.graph.coupons} {top : Bool}
    {b : Fin N.graph.ribbons × Bool} (hb : b ∈ N.graph.legs c top) :
    ∃ x ∈ Ioo (0 : ℝ) 1, N.strand b.1 (level b.2) = (N.plaque c (x, level top), 0) := by
  obtain ⟨xs, -, hxs, hf⟩ := N.legs_attached c top
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
  rw [List.forall₂_iff_get] at hf
  have hi' : i < xs.length := hf.1 ▸ hi
  exact ⟨xs[i], hxs _ (List.getElem_mem hi'), (hf.2 i hi hi').1⟩

theorem level_mem_Icc (e : Bool) : level e ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [level]

/-- A point of the coupons on a base lies in the square. -/
theorem mk_level_mem_unitSquare {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (top : Bool) :
    (x, level top) ∈ unitSquare :=
  ⟨Ioo_subset_Icc_self hx, level_mem_Icc top⟩

/-- A mapped list is related to itself. -/
theorem forall₂_pmap {α β : Type*} {p : α → Prop} {f : ∀ a, p a → β} {R : β → α → Prop} :
    ∀ (l : List α) (H : ∀ a ∈ l, p a), (∀ a (h : p a), a ∈ l → R (f a h) a) →
      List.Forall₂ R (l.pmap f H) l
  | [], _, _ => List.Forall₂.nil
  | a :: l, H, h => List.Forall₂.cons (h a (H a List.mem_cons_self) List.mem_cons_self)
      (forall₂_pmap l (fun b hb => H b (List.mem_cons_of_mem a hb))
        fun b hb hbl => h b hb (List.mem_cons_of_mem a hbl))

/-- A related list stays related when mapped. -/
theorem forall₂_pmap_left {α β γ : Type*} {p : α → Prop} {f : ∀ a, p a → β} {R : α → γ → Prop}
    {S : β → γ → Prop} (h : ∀ a (ha : p a) c, R a c → S (f a ha) c) :
    ∀ {l : List α} {m : List γ} (H : ∀ a ∈ l, p a), List.Forall₂ R l m →
      List.Forall₂ S (l.pmap f H) m := by
  intro l m H hR
  induction hR with
  | nil => exact List.Forall₂.nil
  | cons h₁ _ ih => exact List.Forall₂.cons (h _ _ _ h₁) (ih _)

/-- Legs of the same colours carry the same object. -/
theorem baseColour_eq_of_forall₂ {Γ Γ₀ : RibbonGraphB} (hd : ∀ r, Γ.dir r = true)
    (hd₀ : ∀ r, Γ₀.dir r = true) {col : Fin Γ.ribbons → C} {col₀ : Fin Γ₀.ribbons → C}
    {c : Fin Γ.coupons} {c₀ : Fin Γ₀.coupons} {top : Bool}
    (h : List.Forall₂ (fun b b₀ => b.2 = b₀.2 ∧ col b.1 = col₀ b₀.1) (Γ.legs c top)
      (Γ₀.legs c₀ top)) : Γ.baseColour col c top = Γ₀.baseColour col₀ c₀ top := by
  refine congrArg tensorList ?_
  generalize Γ.legs c top = l at h
  generalize Γ₀.legs c₀ top = l₀ at h
  induction h with
  | nil => rfl
  | cons h₁ _ ih =>
    rw [List.map_cons, List.map_cons, ih]
    simp only [RibbonGraphB.legColour, RibbonGraphB.upward, hd, hd₀, h₁.1]
    rw [h₁.2]

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- A morphism read between equal objects. -/
theorem exists_hom_of_eq {Y Z Y' Z' : C} (g : Y' ⟶ Z') (hY : Y = Y') (hZ : Z = Z') :
    ∃ f : Y ⟶ Z, Arrow.mk f = Arrow.mk g := by
  subst hY hZ
  exact ⟨g, rfl⟩

variable {h : X.carrier → ℝ} {O U : Set X.carrier} {N N' : Network X}

/-- **Splices exist.** -/
theorem exists_isSplice (hN : N.IsSpliceable O U) (hN' : N'.IsSpliceable O U) (hO : IsOpen O)
    (hU : IsOpen U) (hOU : frontier O ⊆ U) (hpos : ∀ x ∈ U, 0 < h x)
    (hagree : AgreeOn h N N' U) : ∃ H, IsSplice O N N' H := by
  classical
  choose f ν a b σ hs using fun r : {r : Fin N'.graph.ribbons // (N'.outsideTimes O r).Nonempty} =>
    exists_splicedStrand hN hN' hO hU hOU hpos hagree r.2
  set e := Fintype.equivFin (SplicedIndex N N' O) with he
  set F : SplicedIndex N N' O → ℝ → X.carrier × ℝ := Sum.elim f fun ρ => N.strand ρ.1 with hF
  set Φ : SplicedIndex N N' O → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    Sum.elim ν fun ρ => N.framing ρ.1 with hΦ
  set col : SplicedIndex N N' O → C :=
    fun i => i.elim (fun r => N'.colouring.ribbon r.1) fun ρ => N.colouring.ribbon ρ.1 with hcol
  have hinj : ∀ i j, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, F i τ = F j τ' →
      i = j ∧ τ = τ' :=
    fun i j τ hτ τ' hτ' e =>
      splicedFamily_injective (F := F) (Φ := Φ) hs (fun _ => rfl) hτ hτ' e
  have hframed : ∀ i, IsFramedCurve (F i) (Φ i) := by
    rintro (r | ρ)
    exacts [(hs r).framed, N.isFramedCurve ρ.1]
  -- where the ends go
  have hbin : ∀ (b : Fin N.graph.ribbons × Bool), (N.strand b.1 (level b.2)).1 ∈ O →
      ∃ i, col i = N.colouring.ribbon b.1 ∧
        SameAt (F i) (Φ i) (level b.2) (N.strand b.1) (N.framing b.1) (level b.2) := by
    rintro ⟨ρ, eb⟩ hin
    obtain ⟨i, τ, hτ, hsame, h0, h1, hc⟩ := exists_splicedFamily_in (F := F) (Φ := Φ) hs
      (fun _ => rfl) hN hN' hO hU hOU hpos hagree (fun _ => rfl) ρ (level_mem_Icc eb) hin
    have : τ = level eb := by
      cases eb
      · exact (h0 rfl).trans rfl
      · exact (h1 rfl).trans rfl
    exact ⟨i, hc.symm, this ▸ hsame⟩
  have hbout : ∀ (b : Fin N'.graph.ribbons × Bool), (N'.strand b.1 (level b.2)).1 ∉ O →
      ∃ i, col i = N'.colouring.ribbon b.1 ∧
        SameAt (F i) (Φ i) (level b.2) (N'.strand b.1) (N'.framing b.1) (level b.2) := by
    rintro ⟨r, eb⟩ hout
    obtain ⟨r', τ, hτ, rfl, hστ⟩ :=
      exists_splicedFamily_out (F := F) (Φ := Φ) hs r (level_mem_Icc eb) hout
    have H := hs r'
    refine ⟨.inl r', rfl, ?_⟩
    suffices hτe : τ = level eb by
      have := H.same τ hτ
      rw [hστ] at this
      exact hτe ▸ this
    have hma := (H.mem_outsideTimes (left_mem_Icc.2 H.lt.le)).1
    have hmb := (H.mem_outsideTimes (right_mem_Icc.2 H.lt.le)).1
    cases eb
    · have hσ0 : σ r' τ = 0 := hστ
      have ha0 : σ r' (a r') = 0 :=
        le_antisymm (hσ0 ▸ H.strictMono.monotoneOn (left_mem_Icc.2 H.lt.le) hτ hτ.1) hma.1
      exact (H.strictMono.injOn hτ (left_mem_Icc.2 H.lt.le) (hσ0.trans ha0.symm)).trans
        ((H.start_iff hN' hN hO).2 ha0)
    · have hσ1 : σ r' τ = 1 := hστ
      have hb1 : σ r' (b r') = 1 :=
        le_antisymm hmb.2 (hσ1 ▸ H.strictMono.monotoneOn hτ (right_mem_Icc.2 H.lt.le) hτ.2)
      exact (H.strictMono.injOn hτ (right_mem_Icc.2 H.lt.le) (hσ1.trans hb1.symm)).trans
        ((H.finish_iff hN' hN hO).2 hb1)
  choose bin hbinc hbins using hbin
  choose bout hboutc hbouts using hbout
  -- the coupons
  let κ := {c // N.plaque c '' unitSquare ⊆ O} ⊕
    {c // Disjoint (N'.plaque c '' unitSquare) (closure O)}
  set eκ := Fintype.equivFin κ with heκ
  have hlegin : ∀ (c : {c // N.plaque c '' unitSquare ⊆ O}) top, ∀ b ∈ N.graph.legs c.1 top,
      (N.strand b.1 (level b.2)).1 ∈ O := fun c top b hb => by
    obtain ⟨x, hx, hp⟩ := N.leg_point hb
    rw [hp]
    exact c.2 (mem_image_of_mem _ (mk_level_mem_unitSquare hx top))
  have hlegout : ∀ (c : {c // Disjoint (N'.plaque c '' unitSquare) (closure O)}) top,
      ∀ b ∈ N'.graph.legs c.1 top, (N'.strand b.1 (level b.2)).1 ∉ O := fun c top b hb hin => by
    obtain ⟨x, hx, hp⟩ := N'.leg_point hb
    rw [hp] at hin
    exact c.2.notMem_of_mem_left (mem_image_of_mem _ (mk_level_mem_unitSquare hx top))
      (subset_closure hin)
  let L : κ → Bool → List (Fin (Fintype.card (SplicedIndex N N' O)) × Bool) := fun x top =>
    x.elim (fun c => (N.graph.legs c.1 top).pmap (fun b hb => (e (bin b hb), b.2)) (hlegin c top))
      fun c => (N'.graph.legs c.1 top).pmap (fun b hb => (e (bout b hb), b.2)) (hlegout c top)
  -- a leg of a copy determines its source
  have hptin : ∀ b hb b' hb', (e (bin b hb), b.2) = (e (bin b' hb'), b'.2) → b = b' := by
    intro b hb b' hb' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hp := (hbins b hb).1
    rw [e.injective h1, h2, (hbins b' hb').1] at hp
    exact Prod.ext (N.strand_injective _ _ _ (level_mem_Icc _) _ (level_mem_Icc _) hp).1.symm h2
  have hptout : ∀ b hb b' hb', (e (bout b hb), b.2) = (e (bout b' hb'), b'.2) → b = b' := by
    intro b hb b' hb' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hp := (hbouts b hb).1
    rw [e.injective h1, h2, (hbouts b' hb').1] at hp
    exact Prod.ext (N'.strand_injective _ _ _ (level_mem_Icc _) _ (level_mem_Icc _) hp).1.symm h2
  have hptmix : ∀ b hb b' hb', (e (bin b hb), b.2) ≠ (e (bout b' hb'), b'.2) := by
    intro b hb b' hb' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hp := (hbins b hb).1
    rw [e.injective h1, h2, (hbouts b' hb').1] at hp
    exact hb' (by rw [hp, ← h2]; exact hb)
  have hnodup : ∀ x top, (L x top).Nodup := by
    rintro (c | c) top
    · exact (N.graph.legs_nodup c.1 top).pmap fun b hb b' hb' h => hptin b hb b' hb' h
    · exact (N'.graph.legs_nodup c.1 top).pmap fun b hb b' hb' h => hptout b hb b' hb' h
  have hdisj : ∀ x top x' top', (x, top) ≠ (x', top') → (L x top).Disjoint (L x' top') := by
    rintro (c | c) top (c' | c') top' hne z hz hz'
    · obtain ⟨b, hb, rfl⟩ := List.mem_pmap.1 hz
      obtain ⟨b', hb', h'⟩ := List.mem_pmap.1 hz'
      obtain rfl := hptin _ _ _ _ h'
      exact N.graph.legs_disjoint c.1 top c'.1 top'
        (fun h => hne (by obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [Subtype.ext h1, h2])) hb hb'
    · obtain ⟨b, hb, rfl⟩ := List.mem_pmap.1 hz
      obtain ⟨b', hb', h'⟩ := List.mem_pmap.1 hz'
      exact hptmix _ _ _ _ h'.symm
    · obtain ⟨b, hb, rfl⟩ := List.mem_pmap.1 hz
      obtain ⟨b', hb', h'⟩ := List.mem_pmap.1 hz'
      exact hptmix _ _ _ _ h'
    · obtain ⟨b, hb, rfl⟩ := List.mem_pmap.1 hz
      obtain ⟨b', hb', h'⟩ := List.mem_pmap.1 hz'
      obtain rfl := hptout _ _ _ _ h'
      exact N'.graph.legs_disjoint c.1 top c'.1 top'
        (fun h => hne (by obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [Subtype.ext h1, h2])) hb hb'
  let Γ : RibbonGraphB :=
    { ribbons := Fintype.card (SplicedIndex N N' O)
      coupons := Fintype.card κ
      dir := fun _ => true
      annular := fun _ => false
      legs := fun j top => L (eκ.symm j) top
      legs_nodup := fun j top => hnodup _ top
      legs_disjoint := fun j top j' top' hne => hdisj _ top _ top' fun h => hne (by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        rw [eκ.symm.injective h1, h2])
      annular_not_leg := fun _ _ _ _ h => absurd h Bool.false_ne_true }
  let kd : κ → CouponKind X := fun x => x.elim (fun c => N.kind c.1) fun c => N'.kind c.1
  let P : κ → ℝ × ℝ → X.carrier := fun x => x.elim (fun c => N.plaque c.1) fun c => N'.plaque c.1
  let M : κ → Arrow C := fun x => x.elim (fun c => Arrow.mk (N.colouring.coupon c.1))
    fun c => Arrow.mk (N'.colouring.coupon c.1)
  let colΓ : Fin Γ.ribbons → C := fun r => col (e.symm r)
  have hmor : ∀ x : κ, ∃ g : Γ.baseColour colΓ (eκ x) false ⟶ Γ.baseColour colΓ (eκ x) true,
      Arrow.mk g = M x := by
    rintro (c | c)
    · refine exists_hom_of_eq (N.colouring.coupon c.1)
        (baseColour_eq_of_forall₂ (fun _ => rfl) N.dir_eq ?_)
        (baseColour_eq_of_forall₂ (fun _ => rfl) N.dir_eq ?_) <;>
      · show List.Forall₂ _ (L (eκ.symm (eκ (.inl c))) _) _
        rw [Equiv.symm_apply_apply]
        exact forall₂_pmap _ _ fun b hb _ => ⟨rfl, by simp [colΓ, hbinc]⟩
    · refine exists_hom_of_eq (N'.colouring.coupon c.1)
        (baseColour_eq_of_forall₂ (fun _ => rfl) N'.dir_eq ?_)
        (baseColour_eq_of_forall₂ (fun _ => rfl) N'.dir_eq ?_) <;>
      · show List.Forall₂ _ (L (eκ.symm (eκ (.inr c))) _) _
        rw [Equiv.symm_apply_apply]
        exact forall₂_pmap _ _ fun b hb _ => ⟨rfl, by simp [colΓ, hboutc]⟩
  have hmor' : ∀ j, ∃ g : Γ.baseColour colΓ j false ⟶ Γ.baseColour colΓ j true,
      Arrow.mk g = M (eκ.symm j) := fun j => by
    obtain ⟨x, rfl⟩ := eκ.surjective j
    rw [Equiv.symm_apply_apply]
    exact hmor x
  choose g hg using hmor'
  have hPin : ∀ c : {c // N.plaque c '' unitSquare ⊆ O}, ∀ q ∈ unitSquare,
      N.plaque c.1 q ∈ O := fun c q hq => c.2 (mem_image_of_mem _ hq)
  have hPout : ∀ c : {c // Disjoint (N'.plaque c '' unitSquare) (closure O)}, ∀ q ∈ unitSquare,
      N'.plaque c.1 q ∉ O := fun c q hq hin =>
    c.2.notMem_of_mem_left (mem_image_of_mem _ hq) (subset_closure hin)
  let H : Network X :=
    { graph := Γ
      colouring := ⟨colΓ, g⟩
      kind := fun j => kd (eκ.symm j)
      strand := fun r => F (e.symm r)
      framing := fun r => Φ (e.symm r)
      plaque := fun j => P (eκ.symm j)
      dir_eq := fun _ => rfl
      annular_eq := fun _ => rfl
      strand_contMDiffOn := fun r => (hframed _).smooth
      framing_continuousOn := fun r => (hframed _).framing
      framing_independent := fun r => (hframed _).independent
      plaque_contMDiffOn := fun j => by
        rcases eκ.symm j with c | c
        exacts [N.plaque_contMDiffOn c.1, N'.plaque_contMDiffOn c.1]
      plaque_interior := fun j => by
        rcases eκ.symm j with c | c
        exacts [N.plaque_interior c.1, N'.plaque_interior c.1]
      plaque_positive := fun j => by
        rcases eκ.symm j with c | c
        exacts [N.plaque_positive c.1, N'.plaque_positive c.1]
      plaque_injective := fun j j' q hq q' hq' h => by
        obtain ⟨x, rfl⟩ := eκ.surjective j
        obtain ⟨x', rfl⟩ := eκ.surjective j'
        simp only [Equiv.symm_apply_apply] at h
        rcases x with c | c <;> rcases x' with c' | c'
        · obtain ⟨h1, h2⟩ := N.plaque_injective c.1 c'.1 q hq q' hq' h
          exact ⟨by rw [Subtype.ext h1], h2⟩
        · have e' : N.plaque c.1 q = N'.plaque c'.1 q' := h
          exact absurd (e' ▸ hPin c q hq) (hPout c' q' hq')
        · have e' : N'.plaque c.1 q = N.plaque c'.1 q' := h
          exact absurd (e'.symm ▸ hPin c' q' hq') (hPout c q hq)
        · obtain ⟨h1, h2⟩ := N'.plaque_injective c.1 c'.1 q hq q' hq' h
          exact ⟨by rw [Subtype.ext h1], h2⟩
      strand_injective := fun r r' s hs' s' hs'' h => by
        obtain ⟨h1, h2⟩ := hinj _ _ s hs' s' hs'' h
        exact ⟨e.symm.injective h1, h2⟩
      strand_plaque := fun r j τ hτ q hq h => by
        obtain ⟨i, rfl⟩ := e.surjective r
        obtain ⟨x, rfl⟩ := eκ.surjective j
        simp only [Equiv.symm_apply_apply] at h
        show ∃ eb top, (e i, eb) ∈ L (eκ.symm (eκ x)) top ∧ _
        rw [Equiv.symm_apply_apply]
        rcases x with c | c
        · have hin : (F i τ).1 ∈ O := by rw [h]; exact hPin c q hq
          obtain ⟨ρ, s, hs', hsame⟩ : ∃ ρ, ∃ s ∈ Icc (0 : ℝ) 1, F i τ = N.strand ρ s := by
            rcases i with r | ρ
            · obtain ⟨ρ, s, hs', -, -, hsame, -⟩ := (hs r).exists_inside hτ hin
              exact ⟨ρ, s, hs', hsame.1⟩
            · exact ⟨ρ.1, τ, hτ, rfl⟩
          obtain ⟨eb, top, hleg, hse, hq2⟩ :=
            N.strand_plaque ρ c.1 s hs' q hq (hsame.symm.trans h)
          subst hse
          obtain ⟨h1, h2⟩ := hinj (bin _ (hlegin c top _ hleg)) i _ (level_mem_Icc _) τ hτ
            ((hbins _ (hlegin c top _ hleg)).1.trans hsame.symm)
          exact ⟨eb, top, List.mem_pmap.2 ⟨_, hleg, Prod.ext (congrArg e h1) rfl⟩, h2.symm, hq2⟩
        · have hout : (F i τ).1 ∉ O := by rw [h]; exact hPout c q hq
          obtain ⟨r, s, hs', hsame⟩ : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, F i τ = N'.strand r s := by
            rcases i with r | ρ
            · have hm := ((hs r).outside τ hτ).1 hout
              exact ⟨r.1, σ r τ, ((hs r).mem_outsideTimes hm).1, ((hs r).same τ hm).1⟩
            · refine absurd (show τ ∈ N.outsideTimes O ρ.1 from ⟨hτ, hout⟩) ?_
              rw [ρ.2]
              exact id
          obtain ⟨eb, top, hleg, hse, hq2⟩ :=
            N'.strand_plaque r c.1 s hs' q hq (hsame.symm.trans h)
          subst hse
          obtain ⟨h1, h2⟩ := hinj (bout _ (hlegout c top _ hleg)) i _ (level_mem_Icc _) τ hτ
            ((hbouts _ (hlegout c top _ hleg)).1.trans hsame.symm)
          exact ⟨eb, top, List.mem_pmap.2 ⟨_, hleg, Prod.ext (congrArg e h1) rfl⟩, h2.symm, hq2⟩
      legs_attached := fun j top => by
        obtain ⟨x, rfl⟩ := eκ.surjective j
        show ∃ xs : List ℝ, _ ∧ _ ∧ List.Forall₂ _ (L (eκ.symm (eκ x)) top) xs
        simp only [Equiv.symm_apply_apply]
        rcases x with c | c
        · obtain ⟨xs, h1, h2, h3⟩ := N.legs_attached c.1 top
          refine ⟨xs, h1, h2, forall₂_pmap_left (fun b hb x hbx => ?_) (hlegin c top) h3⟩
          simpa [P] using (hbins b hb).isAttachedAt hbx
        · obtain ⟨xs, h1, h2, h3⟩ := N'.legs_attached c.1 top
          refine ⟨xs, h1, h2, forall₂_pmap_left (fun b hb x hbx => ?_) (hlegout c top) h3⟩
          simpa [P] using (hbouts b hb).isAttachedAt hbx }
  have hcopyin : ∀ c : {c // N.plaque c '' unitSquare ⊆ O}, IsCopy H (eκ (.inl c)) N c.1 :=
    fun c => ⟨by simp [H, P], by simp [H, kd],
      (hg _).trans (by simp [M]), fun top => by
      show List.Forall₂ _ (L (eκ.symm (eκ (.inl c))) top) _
      rw [Equiv.symm_apply_apply]
      exact forall₂_pmap _ _ fun b hb _ => ⟨rfl, by simp [H, colΓ, hbinc],
        by simpa [H] using hbins b hb⟩⟩
  have hcopyout : ∀ c : {c // Disjoint (N'.plaque c '' unitSquare) (closure O)},
      IsCopy H (eκ (.inr c)) N' c.1 :=
    fun c => ⟨by simp [H, P], by simp [H, kd],
      (hg _).trans (by simp [M]), fun top => by
      show List.Forall₂ _ (L (eκ.symm (eκ (.inr c))) top) _
      rw [Equiv.symm_apply_apply]
      exact forall₂_pmap _ _ fun b hb _ => ⟨rfl, by simp [H, colΓ, hboutc],
        by simpa [H] using hbouts b hb⟩⟩
  refine ⟨H, fun j => ?_, fun c hc => ⟨_, hcopyin ⟨c, hc⟩⟩, fun c hc => ⟨_, hcopyout ⟨c, hc⟩⟩,
    fun r => ?_, fun ρ s hs' hin => ?_, fun r' s hs' hout => ?_⟩
  · obtain ⟨x, rfl⟩ := eκ.surjective j
    rcases x with c | c
    · exact Or.inl ⟨by simpa [H, P] using c.2, c.1, hcopyin c⟩
    · exact Or.inr ⟨by simpa [H, P] using c.2, c.1, hcopyout c⟩
  · obtain ⟨i, rfl⟩ := e.surjective r
    rcases i with r | ρ
    · exact Or.inr ⟨r.1, a r, b r, σ r, by simp [H, colΓ, col], by simpa [H, F, Φ] using hs r⟩
    · exact Or.inl ⟨ρ.1, ρ.2, by simp [H, F], by simp [H, Φ], by simp [H, colΓ, col]⟩
  · obtain ⟨i, τ, hτ, hsame, -, -, hc⟩ := exists_splicedFamily_in (F := F) (Φ := Φ) hs
      (fun _ => rfl) hN hN' hO hU hOU hpos hagree (fun _ => rfl) ρ hs' hin
    exact ⟨e i, τ, hτ, by simpa [H, colΓ] using hc.symm, by simpa [H] using hsame⟩
  · obtain ⟨r, τ, hτ, rfl, hστ⟩ := exists_splicedFamily_out (F := F) (Φ := Φ) hs r' hs' hout
    refine ⟨e (.inl r), τ, (hs r).mem_Icc hτ, by simp [H, colΓ, col], ?_⟩
    simpa [H, F, Φ, hστ] using (hs r).same τ hτ

end DefectTQFT.FRS.Network

end
