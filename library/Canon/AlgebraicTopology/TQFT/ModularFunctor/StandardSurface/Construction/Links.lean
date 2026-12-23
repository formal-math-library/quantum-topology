import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Base
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace Links

variable {α : Type} (r : α → α → Prop)

theorem eqv_mem {S : Set α} (hS : ∀ a b, r a b → (a ∈ S ↔ b ∈ S)) {a b : α}
    (h : Relation.EqvGen r a b) : a ∈ S ↔ b ∈ S := by
  induction h with
  | rel x y hxy => exact hS x y hxy
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem chain_inj (q : ℕ → α) (K : ℕ) (hq : ∀ i, i < K → r (q i) (q (i + 1)))
    (hin : ∀ a b c, r a c → r b c → a = b) (h0 : ∀ x, ¬ r x (q 0)) :
    ∀ i j, i < j → j ≤ K → q i ≠ q j := by
  intro i
  induction i with
  | zero =>
    intro j hj hjK he
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h := hq j' (by omega)
    rw [← he] at h
    exact h0 _ h
  | succ i ih =>
    intro j hj hjK he
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h := hq j' (by omega)
    rw [← he] at h
    exact ih j' (by omega) (by omega) (hin _ _ _ (hq i (by omega)) h)

theorem path_case [Finite α] (hout : ∀ a b c, r a b → r a c → b = c)
    (hin : ∀ a b c, r a c → r b c → a = b) (hc : ∀ a b, Relation.EqvGen r a b)
    (a₀ : α) (h0 : ∀ x, ¬ r x a₀) : ∃ (k : ℕ) (p : Fin (k + 1) ≃ α),
    ∀ a b, r a b ↔ ∃ i : Fin (k + 1), (i : ℕ) + 1 < k + 1 ∧ a = p i ∧ b = p (i + 1) := by
  classical
  let s : α → α := fun a => if h : ∃ b, r a b then h.choose else a
  have hs : ∀ a, (∃ b, r a b) → r a (s a) := fun a h => by
    simp only [s, dif_pos h]; exact h.choose_spec
  let q : ℕ → α := fun i => s^[i] a₀
  have hqs : ∀ i, q (i + 1) = s (q i) := fun i => Function.iterate_succ_apply' s i a₀
  have hex : ∃ K, ¬ ∃ b, r (q K) b := by
    by_contra hne
    push Not at hne
    have hch := chain_inj r q 0 (fun m _ => by rw [hqs]; exact hs _ (hne m)) hin h0
    have hinj : Function.Injective q := by
      intro i j he
      by_contra hij
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact chain_inj r q j (fun m _ => by rw [hqs]; exact hs _ (hne m)) hin h0 i j h le_rfl he
      · exact chain_inj r q i (fun m _ => by rw [hqs]; exact hs _ (hne m)) hin h0 j i h le_rfl
          he.symm
    exact not_injective_infinite_finite q hinj
  let K := Nat.find hex
  have hK : ¬ ∃ b, r (q K) b := Nat.find_spec hex
  have hlt : ∀ i, i < K → r (q i) (q (i + 1)) := fun i hi => by
    rw [hqs]; exact hs _ (by by_contra h; exact Nat.find_min hex hi h)
  have hinjK := chain_inj r q K hlt hin h0
  let p : Fin (K + 1) → α := fun i => q i
  have hpK : ∀ i : Fin (K + 1), (∃ b, r (p i) b) → (i : ℕ) < K := by
    intro i hb
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 i.2) with h | h
    · exact h
    · exact absurd (h ▸ hb) hK
  have hp1 : ∀ i : Fin (K + 1), (i : ℕ) < K → p (i + 1) = q (i + 1) := by
    intro i hi
    simp only [p]
    rw [Fin.val_add_one_of_lt' (by omega)]
  have pinj : Function.Injective p := by
    intro i j he
    apply Fin.ext
    by_contra hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hinjK _ _ h (by omega) he
    · exact hinjK _ _ h (by omega) he.symm
  have psurj : Function.Surjective p := by
    intro b
    refine (eqv_mem r (S := range p) ?_ (hc a₀ b)).1 ⟨0, rfl⟩
    intro x y hxy
    constructor
    · rintro ⟨i, rfl⟩
      have hi := hpK i ⟨y, hxy⟩
      exact ⟨⟨i + 1, by omega⟩, hout _ _ _ (hlt i hi) hxy⟩
    · rintro ⟨j, rfl⟩
      cases hj : (j : ℕ) with
      | zero => exact absurd (show r x a₀ by simpa [p, q, hj] using hxy) (h0 x)
      | succ j' =>
        have e : p j = q (j' + 1) := by simp only [p, hj]
        rw [e] at hxy
        exact ⟨⟨j', by omega⟩, (hin _ _ _ hxy (hlt j' (by omega))).symm⟩
  refine ⟨K, Equiv.ofBijective p ⟨pinj, psurj⟩, fun a b => ?_⟩
  change r a b ↔ ∃ i : Fin (K + 1), (i : ℕ) + 1 < K + 1 ∧ a = p i ∧ b = p (i + 1)
  constructor
  · intro hab
    obtain ⟨i, rfl⟩ := psurj a
    have hi := hpK i ⟨b, hab⟩
    refine ⟨i, by omega, rfl, ?_⟩
    rw [hp1 i hi]
    exact hout _ _ _ hab (hlt i hi)
  · rintro ⟨i, hi, rfl, rfl⟩
    rw [hp1 i (by omega)]
    exact hlt i (by omega)

theorem cycle_case [Finite α] [Nonempty α] (hout : ∀ a b c, r a b → r a c → b = c)
    (hin : ∀ a b c, r a c → r b c → a = b) (hc : ∀ a b, Relation.EqvGen r a b)
    (hpred : ∀ a, ∃ x, r x a) : ∃ (k : ℕ) (p : Fin (k + 1) ≃ α),
    ∀ a b, r a b ↔ ∃ i, a = p i ∧ b = p (i + 1) := by
  classical
  choose pr hpr using hpred
  have prinj : Function.Injective pr := fun a b h =>
    hout _ _ _ (hpr a) (by rw [h]; exact hpr b)
  have prsurj := Finite.injective_iff_surjective.1 prinj
  have hsucc : ∀ a, ∃ b, r a b := fun a => by
    obtain ⟨b, hb⟩ := prsurj a
    exact ⟨b, hb ▸ hpr b⟩
  choose s hs using hsucc
  have hrs : ∀ a b, r a b ↔ b = s a :=
    fun a b => ⟨fun h => hout _ _ _ h (hs a), fun h => h ▸ hs a⟩
  have sinj : Function.Injective s := fun a b h => hin _ _ _ (hs a) (by rw [h]; exact hs b)
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hper := Function.minimalPeriod_pos_of_mem_periodicPts (sinj.mem_periodicPts a₀)
  obtain ⟨k, hk⟩ : ∃ k, Function.minimalPeriod s a₀ = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hper).symm⟩
  let p : Fin (k + 1) → α := fun i => s^[i] a₀
  have hp1 : ∀ i : Fin (k + 1), p (i + 1) = s (p i) := by
    intro i
    simp only [p]
    rw [← Function.iterate_succ_apply' s, ← Function.iterate_mod_minimalPeriod_eq, hk,
      Fin.val_add_one]
    split_ifs with h
    · subst h
      simp [← hk, Function.iterate_minimalPeriod]
    · rw [Nat.mod_eq_of_lt]
      have := Fin.val_lt_last h
      omega
  have pinj : Function.Injective p := fun i j h =>
    Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (by simp [hk, Fin.is_le])
      (by simp [hk, Fin.is_le]) h)
  have psurj : Function.Surjective p := by
    intro b
    refine (eqv_mem r (S := range p) ?_ (hc a₀ b)).1 ⟨0, rfl⟩
    intro x y hxy
    rw [hrs] at hxy
    subst hxy
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i + 1, hp1 i⟩
    · rintro ⟨j, hj⟩
      refine ⟨j - 1, sinj ?_⟩
      rw [← hp1, sub_add_cancel, hj]
  refine ⟨k, Equiv.ofBijective p ⟨pinj, psurj⟩, fun a b => ?_⟩
  change r a b ↔ ∃ i, a = p i ∧ b = p (i + 1)
  rw [hrs]
  constructor
  · rintro rfl
    obtain ⟨i, rfl⟩ := psurj a
    exact ⟨i, rfl, (hp1 i).symm⟩
  · rintro ⟨i, rfl, rfl⟩
    exact hp1 i

end Links

theorem linkEnum : LinkEnum := by
  intro α _ _ r hout hin hc
  by_cases h : ∃ a₀, ∀ x, ¬ r x a₀
  · obtain ⟨a₀, h0⟩ := h
    obtain ⟨k, p, hp⟩ := Links.path_case r hout hin hc a₀ h0
    exact ⟨k, p, Or.inl hp⟩
  · push Not at h
    obtain ⟨k, p, hp⟩ := Links.cycle_case r hout hin hc h
    exact ⟨k, p, Or.inr hp⟩

namespace Links

theorem rot3 {V : Type} (a b c : V) : ![a, b, c] ∘ finRotate 3 = ![b, c, a] := by
  funext i; fin_cases i <;> rfl

theorem swap3 {V : Type} (a b c : V) : ![a, b, c] ∘ Equiv.swap 0 1 = ![b, a, c] := by
  funext i; fin_cases i <;> rfl

theorem eta3 {V : Type} (g : Fin 3 → V) : g = ![g 0, g 1, g 2] := by
  funext i; fin_cases i <;> rfl

variable {V ι : Type} [Fintype V] {K : Tri V ι}

omit [Fintype V] in
theorem rotp (hK : K.Good) {a b c : V} (h : K.pos ![a, b, c]) : K.pos ![b, c, a] := by
  have := hK.cyc _ h; rwa [rot3] at this

theorem bv_indep : AffineIndependent ℝ (bv (V := V)) := by
  have e : (bv (V := V)) =
      (EuclideanSpace.basisFun (Fin (Fintype.card V)) ℝ).toBasis ∘ Fintype.equivFin V := by
    funext v; simp [bv]
  rw [e]
  exact ((EuclideanSpace.basisFun (Fin (Fintype.card V)) ℝ).toBasis.linearIndependent.comp
    _ (Fintype.equivFin V).injective).affineIndependent

theorem bv_inj : Function.Injective (bv (V := V)) := bv_indep.injective

omit [Fintype V] in
/-- a positive triangle through w, rotated to start at w -/
theorem pos_at (hK : K.Good) {g : Fin 3 → V} (hg : K.pos g) {w : V} (i : Fin 3) (hi : g i = w) :
    ∃ p q, K.pos ![w, p, q] ∧ ∀ j, g j = w ∨ g j = p ∨ g j = q := by
  rw [eta3 g] at hg
  fin_cases i
  · refine ⟨g 1, g 2, hi ▸ hg, fun j => ?_⟩
    fin_cases j <;> simp [← hi]
  · refine ⟨g 2, g 0, hi ▸ rotp hK hg, fun j => ?_⟩
    fin_cases j <;> simp [← hi]
  · refine ⟨g 0, g 1, hi ▸ rotp hK (rotp hK hg), fun j => ?_⟩
    fin_cases j <;> simp [← hi]

theorem sub_pair {β : Type} [DecidableEq β] {t : Finset β} {x y : β} (h : t ⊆ {x, y})
    (hn : t.Nonempty) : t = {x} ∨ t = {y} ∨ t = {x, y} := by
  obtain ⟨z, hz⟩ := hn
  by_cases hx : x ∈ t <;> by_cases hy : y ∈ t
  · refine Or.inr (Or.inr (Finset.Subset.antisymm h ?_))
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  · refine Or.inl (Finset.Subset.antisymm (fun u hu => ?_) (by simpa using hx))
    have := h hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl
    · rfl
    · exact absurd hu hy
  · refine Or.inr (Or.inl (Finset.Subset.antisymm (fun u hu => ?_) (by simpa using hy)))
    have := h hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl
    · exact absurd hu hx
    · rfl
  · exfalso
    have := h hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> contradiction

theorem mem_faces {T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (Fintype.card V)))}
    (hT : IsCx K T) {f : Fin 3 → V} (hf : K.pos f) {t : Finset _} (hn : t.Nonempty)
    (h : ∀ y ∈ t, ∃ i, y = bv (f i)) : t ∈ T.faces := by
  refine (hT t).2 ⟨hn, f, hf, fun y hy => ?_⟩
  obtain ⟨i, rfl⟩ := h y hy
  simp

/-- the neighbours of w -/
abbrev Nb (K : Tri V ι) (w : V) : Type := {a // ∃ x, K.pos ![w, a, x] ∨ K.pos ![w, x, a]}

theorem link_faces (hK : K.Good)
    {T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (Fintype.card V)))}
    (hT : IsCx K T) (w : V) (t : Finset (EuclideanSpace ℝ (Fin (Fintype.card V)))) :
    t ∈ (T.link {bv w}).faces ↔ (∃ a : Nb K w, t = {bv a.1}) ∨
      ∃ a b : Nb K w, K.pos ![w, a.1, b.1] ∧ t = {bv a.1, bv b.1} := by
  change t ∈ T.faces ∧ Disjoint {bv w} t ∧ {bv w} ∪ t ∈ T.faces ↔ _
  rw [Finset.disjoint_singleton_left]
  constructor
  · rintro ⟨ht, hw, hu⟩
    obtain ⟨-, g, hg, hsub⟩ := (hT _).1 hu
    obtain ⟨i, hi⟩ : ∃ i, bv (g i) = bv w := by
      simpa using hsub (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    obtain ⟨p, q, hpq, hj⟩ := pos_at hK hg i (bv_inj hi)
    have htsub : t ⊆ {bv p, bv q} := by
      intro y hy
      obtain ⟨j, rfl⟩ : ∃ j, bv (g j) = y := by simpa using hsub (Finset.mem_union_right _ hy)
      rcases hj j with h | h | h <;> rw [h] at hy ⊢
      · exact absurd hy hw
      · simp
      · simp
    have hn := ((hT t).1 ht).1
    rcases sub_pair htsub hn with h | h | h
    · exact Or.inl ⟨⟨p, q, Or.inl hpq⟩, h⟩
    · exact Or.inl ⟨⟨q, p, Or.inr hpq⟩, h⟩
    · exact Or.inr ⟨⟨p, q, Or.inl hpq⟩, ⟨q, p, Or.inr hpq⟩, hpq, h⟩
  · rintro (⟨⟨a, x, hx⟩, rfl⟩ | ⟨⟨a, _⟩, ⟨b, _⟩, hab, rfl⟩)
    · rcases hx with hx | hx
      · have hwa : w ≠ a := (hK.inj _ hx).ne (by decide : (0 : Fin 3) ≠ 1)
        refine ⟨mem_faces hT hx (by simp) fun y hy => ⟨1, by simpa using hy⟩,
          by simpa using (bv_inj.ne hwa), mem_faces hT hx (by simp) fun y hy => ?_⟩
        simp only [Finset.mem_union, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · have hwa : w ≠ a := (hK.inj _ hx).ne (by decide : (0 : Fin 3) ≠ 2)
        refine ⟨mem_faces hT hx (by simp) fun y hy => ⟨2, by simpa using hy⟩,
          by simpa using (bv_inj.ne hwa), mem_faces hT hx (by simp) fun y hy => ?_⟩
        simp only [Finset.mem_union, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
    · have hwa : w ≠ a := (hK.inj _ hab).ne (by decide : (0 : Fin 3) ≠ 1)
      have hwb : w ≠ b := (hK.inj _ hab).ne (by decide : (0 : Fin 3) ≠ 2)
      refine ⟨mem_faces hT hab (by simp) fun y hy => ?_, ?_,
        mem_faces hT hab (by simp) fun y hy => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · simp [bv_inj.ne hwa, bv_inj.ne hwb]
      · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩

omit [Fintype V] in
theorem eqv_sub {P : V → Prop} {R : V → V → Prop} (hR : ∀ a b, R a b → P a ∧ P b) {a b : V}
    (h : Relation.EqvGen R a b) :
    a = b ∨ ∃ ha hb, Relation.EqvGen (fun x y : Subtype P => R x y) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | rel x y hxy => exact Or.inr ⟨(hR x y hxy).1, (hR x y hxy).2, .rel _ _ hxy⟩
  | refl => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | ⟨ha, hb, h⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, ha, .symm _ _ h⟩
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨ha, hb, h1⟩
    · exact ih2
    · rcases ih2 with rfl | ⟨_, hc, h2⟩
      · exact Or.inr ⟨ha, hb, h1⟩
      · exact Or.inr ⟨ha, hc, .trans _ _ _ h1 h2⟩

end Links

theorem cxMfd : LinkPL → LinkEnum → CxMfd := by
  intro hPL hE V ι _ K T hK hT
  refine ⟨?_, fun v hv => ?_⟩
  · refine (Finset.univ.image (bv (V := V))).powerset.finite_toSet.subset fun t ht => ?_
    obtain ⟨-, f, -, hsub⟩ := (hT t).1 ht
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hsub hy)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨-, f, hf, hsub⟩ := (hT {v}).1 hv
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hsub (Finset.mem_singleton_self v))
  obtain ⟨w, rfl⟩ : ∃ w, v = bv w := ⟨f i, hi.symm⟩
  show (T.link {bv w}).IsCombinatorialSphere 1 ∨ (T.link {bv w}).IsCombinatorialBall 1
  have hout : ∀ a b c : Links.Nb K w, K.pos ![w, a.1, b.1] → K.pos ![w, a.1, c.1] → b = c :=
    fun a b c h1 h2 =>
      Subtype.ext (hK.opp _ _ _ _ (Links.rotp hK (Links.rotp hK h1))
        (Links.rotp hK (Links.rotp hK h2)))
  have hin : ∀ a b c : Links.Nb K w, K.pos ![w, a.1, c.1] → K.pos ![w, b.1, c.1] → a = b :=
    fun a b c h1 h2 => Subtype.ext (hK.opp _ _ _ _ (Links.rotp hK h1) (Links.rotp hK h2))
  have hconn : ∀ a b : Links.Nb K w,
      Relation.EqvGen (fun a b : Links.Nb K w => K.pos ![w, a.1, b.1]) a b := by
    intro a b
    rcases Links.eqv_sub (P := fun a => ∃ x, K.pos ![w, a, x] ∨ K.pos ![w, x, a])
      (fun a b h => ⟨⟨b, Or.inl h⟩, ⟨a, Or.inr h⟩⟩) (hK.link w a.1 b.1 a.2 b.2) with
      h | ⟨_, _, h⟩
    · rw [Subtype.ext h]; exact .refl _
    · exact h
  obtain ⟨p0, q0, h0⟩ := hK.cover w
  have : Nonempty (Links.Nb K w) := ⟨⟨p0, q0, Or.inl h0⟩⟩
  have hne : (⟨p0, q0, Or.inl h0⟩ : Links.Nb K w) ≠ ⟨q0, p0, Or.inr h0⟩ := fun e =>
    (hK.inj _ h0).ne (by decide : (1 : Fin 3) ≠ 2) (congrArg Subtype.val e)
  obtain ⟨k, p, hp⟩ := hE (Links.Nb K w) _ hout hin hconn
  have hP : AffineIndependent ℝ fun i => bv (p i).1 :=
    Links.bv_indep.comp_embedding ⟨fun i => (p i).1, fun i j h => p.injective (Subtype.ext h)⟩
  have hv1 : ∀ t : Finset (EuclideanSpace ℝ (Fin (Fintype.card V))),
      (∃ a : Links.Nb K w, t = {bv a.1}) ↔ ∃ i, t = {bv (p i).1} := fun t =>
    ⟨fun h => h.elim fun a h => ⟨p.symm a, by rw [h, Equiv.apply_symm_apply]⟩,
      fun h => h.elim fun i h => ⟨p i, h⟩⟩
  have hlk := Links.link_faces hK hT w
  rcases hp with hp | hp
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
      rcases k with _ | k'
      · exact absurd (p.symm.injective (Subsingleton.elim (α := Fin 1) _ _)) hne
      · exact ⟨k', rfl⟩
    refine Or.inr ((hPL _ k' _ _ hP).1 fun t => ?_)
    rw [hlk, hv1]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨a, b, hab, rfl⟩
      obtain ⟨i, hi, rfl, rfl⟩ := (hp a b).1 hab
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨p i, p (i + 1), (hp _ _).2 ⟨i, hi, rfl, rfl⟩, rfl⟩
  · obtain ⟨k', rfl, hk'⟩ : ∃ k', k = k' + 1 ∧ 1 ≤ k' := by
      rcases k with _ | _ | k'
      · have h := (hp (p 0) (p 0)).2 ⟨0, rfl, rfl⟩
        exact ((hK.inj _ h).ne (by decide : (1 : Fin 3) ≠ 2) rfl).elim
      · have h1 := (hp (p 0) (p 1)).2 ⟨0, rfl, rfl⟩
        have h2 := (hp (p 1) (p 0)).2 ⟨1, rfl, rfl⟩
        have h3 := hK.asym _ (Links.rotp hK h1)
        rw [Links.swap3] at h3
        exact absurd (Links.rotp hK h2) h3
      · exact ⟨k' + 1, rfl, by omega⟩
    refine Or.inl ((hPL _ k' _ _ hP).2 hk' fun t => ?_)
    rw [hlk, hv1]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨a, b, hab, rfl⟩
      obtain ⟨i, rfl, rfl⟩ := (hp a b).1 hab
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨p i, p (i + 1), (hp _ _).2 ⟨i, rfl, rfl⟩, rfl⟩

namespace PLLinks
open Geometry Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [DecidableEq E] [DecidableEq F]

omit [DecidableEq E] [DecidableEq F] in
/-- an affine map with prescribed values on an affinely independent family -/
lemma exists_affine_extend {ι : Type*} {q : ι → E} (hq : AffineIndependent ℝ q) (w : ι → F) :
    ∃ B : E →ᵃ[ℝ] F, ∀ i, B (q i) = w i := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨AffineMap.const ℝ E 0, fun i => isEmptyElim i⟩
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ q i₀).1 hq
  let f := (Module.Basis.span hli).constr ℝ fun i => w i - w i₀
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  refine ⟨⟨fun x => g (x - q i₀) + w i₀, g, fun p v => ?_⟩, fun i => ?_⟩
  · show g (v + p - q i₀) + w i₀ = g v + (g (p - q i₀) + w i₀)
    rw [add_sub_assoc, map_add, add_assoc]
  · show g (q i - q i₀) + w i₀ = w i
    by_cases hi : i = i₀
    · subst hi; simp
    have h1 : q i - q i₀ = ((Module.Basis.span hli ⟨i, hi⟩ :
        Submodule.span ℝ (range fun i : {x // x ≠ i₀} => (q i -ᵥ q i₀ : E))) : E) := by
      rw [Module.Basis.span_apply]; rfl
    have h2 := LinearMap.congr_fun hg (Module.Basis.span hli ⟨i, hi⟩)
    rw [LinearMap.comp_apply, Submodule.subtype_apply] at h2
    rw [h1, h2]
    show (Module.Basis.span hli).constr ℝ (fun i => w i - w i₀) (Module.Basis.span hli ⟨i, hi⟩)
      + w i₀ = w i
    rw [Module.Basis.constr_basis, sub_add_cancel]

omit [DecidableEq E] in
/-- an affine map fixing a set pointwise fixes its convex hull -/
lemma affine_fix_convexHull (C : E →ᵃ[ℝ] E) {s : Set E} (hs : ∀ v ∈ s, C v = v) :
    ∀ x ∈ convexHull ℝ s, C x = x := by
  have hc : Convex ℝ {x | C x = x} := by
    have h := (convex_singleton (0 : E)).affine_preimage (C - AffineMap.id ℝ E)
    have he : {x | C x = x} = (C - AffineMap.id ℝ E) ⁻¹' {0} := by
      ext x; simp [sub_eq_zero]
    rw [he]; exact h
  exact fun x hx => convexHull_min hs hc hx

section general
variable {K : SimplicialComplex ℝ E} {M : SimplicialComplex ℝ F} (A : E →ᵃ[ℝ] F)

omit [DecidableEq E] in
lemma image_convexHull_finset (s : Finset E) :
    A '' convexHull ℝ (s : Set E) = convexHull ℝ ((s.image A : Finset F) : Set F) := by
  rw [AffineMap.image_convexHull, Finset.coe_image]

variable (hinj : ∀ s ∈ K.faces, ∀ s' ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s', A v = A w → v = w)
  (hf : ∀ s ∈ K.faces, s.image A ∈ M.faces)
include hinj hf

omit [DecidableEq E] in
lemma exists_leftInv {s : Finset E} (hs : s ∈ K.faces) :
    ∃ B : F →ᵃ[ℝ] E, ∀ x ∈ convexHull ℝ (s : Set E), B (A x) = x := by
  have hind := M.indep (hf s hs)
  have hw : ∀ y : (s.image A : Set F), ∃ v ∈ s, A v = y := fun y =>
    Finset.mem_image.1 (Finset.mem_coe.1 y.2)
  obtain ⟨B, hB⟩ := exists_affine_extend hind fun y => (hw y).choose
  refine ⟨B, affine_fix_convexHull (B.comp A) fun v hv => ?_⟩
  have hv' : A v ∈ (s.image A : Set F) := Finset.mem_coe.2 (Finset.mem_image_of_mem A hv)
  have h := hB ⟨A v, hv'⟩
  have hc := (hw ⟨A v, hv'⟩).choose_spec
  rw [AffineMap.comp_apply, h]
  exact hinj s hs s hs _ hc.1 v hv hc.2

lemma injOn_space {x y : E} (hx : x ∈ K.space) (hy : y ∈ K.space) (h : A x = A y) : x = y := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  obtain ⟨s', hs', hys⟩ := mem_space_iff.1 hy
  have h1 : A x ∈ convexHull ℝ ((s.image A : Finset F) : Set F) :=
    image_convexHull_finset A s ▸ ⟨x, hxs, rfl⟩
  have h2 : A x ∈ convexHull ℝ ((s'.image A : Finset F) : Set F) :=
    h ▸ image_convexHull_finset A s' ▸ ⟨y, hys, rfl⟩
  have h3 := M.inter_subset_convexHull (hf s hs) (hf s' hs') ⟨h1, h2⟩
  have hi : (s.image A : Set F) ∩ (s'.image A : Set F) ⊆ A '' ((s ∩ s' : Finset E) : Set E) := by
    rintro _ ⟨hu, hu'⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
    obtain ⟨w, hw, hvw⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu')
    have := hinj s' hs' s hs w hw v hv hvw
    subst this
    exact ⟨w, Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hv, hw⟩), rfl⟩
  have h4 := convexHull_mono hi h3
  rw [← AffineMap.image_convexHull] at h4
  obtain ⟨z, hz, hzx⟩ := h4
  have hzs : z ∈ convexHull ℝ (s : Set E) :=
    convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_left) hz
  have hzs' : z ∈ convexHull ℝ (s' : Set E) :=
    convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_right) hz
  obtain ⟨B, hB⟩ := exists_leftInv A hinj hf hs
  obtain ⟨B', hB'⟩ := exists_leftInv A hinj hf hs'
  have e1 : x = z := calc
    x = B (A x) := (hB x hxs).symm
    _ = B (A z) := by rw [hzx]
    _ = z := hB z hzs
  have e2 : y = z := calc
    y = B' (A y) := (hB' y hys).symm
    _ = B' (A z) := by rw [hzx, h]
    _ = z := hB' z hzs'
  rw [e1, e2]

omit hinj [DecidableEq E] in
lemma mapsTo_space {x : E} (hx : x ∈ K.space) : A x ∈ M.space := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  exact convexHull_subset_space (hf s hs) (image_convexHull_finset A s ▸ ⟨x, hxs, rfl⟩)

end general

/-- a bijection of polyhedra given by an affine map carrying the faces of `K` onto the faces of
a triangulation `M` of `|L|` -/
def plEquivOfAffine {K : SimplicialComplex ℝ E} {M L : SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (hM : M.faces.Finite) (hL : L.faces.Finite) (hML : M.space = L.space)
    (A : E →ᵃ[ℝ] F)
    (hinj : ∀ s ∈ K.faces, ∀ s' ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s', A v = A w → v = w)
    (hf : ∀ s ∈ K.faces, s.image A ∈ M.faces)
    (hs : ∀ t ∈ M.faces, ∃ s ∈ K.faces, s.image A = t) : PLEquiv K L :=
  have hsurj : ∀ y : L.space, ∃ x ∈ K.space, A x = y := by
    intro ⟨y, hy⟩
    rw [← hML] at hy
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
    obtain ⟨s, hs', rfl⟩ := hs t ht
    rw [← image_convexHull_finset] at hyt
    obtain ⟨x, hx, rfl⟩ := hyt
    exact ⟨x, convexHull_subset_space hs' hx, rfl⟩
  { toFun := fun x => ⟨A x, hML ▸ mapsTo_space A hf x.2⟩
    invFun := fun y => ⟨(hsurj y).choose, (hsurj y).choose_spec.1⟩
    left_inv := fun x => Subtype.ext (injOn_space A hinj hf (hsurj _).choose_spec.1 x.2
      (hsurj ⟨A x, _⟩).choose_spec.2)
    right_inv := fun y => Subtype.ext (hsurj y).choose_spec.2
    isPLMap_toFun := ⟨hK, K, hK, rfl, fun _ _ => ⟨A, fun _ _ => rfl⟩⟩
    isPLMap_invFun := ⟨hL, M, hM, hML, fun t ht => by
      obtain ⟨s, hs', rfl⟩ := hs t ht
      obtain ⟨B, hB⟩ := exists_leftInv A hinj hf hs'
      refine ⟨B, fun y hy => ?_⟩
      rw [← image_convexHull_finset] at hy
      obtain ⟨x, hx, hxy⟩ := hy
      have h1 := (hsurj y).choose_spec
      show (hsurj y).choose = B y
      have hBy : B y = x := by rw [← hxy, hB x hx]
      rw [hBy]
      exact injOn_space A hinj hf h1.1 (convexHull_subset_space hs' hx) (h1.2.trans hxy.symm)⟩ }

omit [AddCommGroup F] [Module ℝ F] in
lemma subset_pair_nonempty {a b : F} {t : Finset F} (h : t ⊆ {a, b}) (ht : t.Nonempty) :
    t = {a} ∨ t = {b} ∨ t = {a, b} := by
  by_cases ha : a ∈ t <;> by_cases hb : b ∈ t
  · exact Or.inr (Or.inr (Finset.Subset.antisymm h (Finset.insert_subset ha
      (Finset.singleton_subset_iff.2 hb))))
  · refine Or.inl ((Finset.Nonempty.subset_singleton_iff ht).1 fun x hx => ?_)
    rcases Finset.mem_insert.1 (h hx) with rfl | hx'
    · exact Finset.mem_singleton_self _
    · rw [Finset.mem_singleton.1 hx'] at hx; exact absurd hx hb
  · refine Or.inr (Or.inl ((Finset.Nonempty.subset_singleton_iff ht).1 fun x hx => ?_))
    rcases Finset.mem_insert.1 (h hx) with rfl | hx'
    · exact absurd hx ha
    · exact hx'
  · obtain ⟨x, hx⟩ := ht
    rcases Finset.mem_insert.1 (h hx) with rfl | hx'
    · exact absurd hx ha
    · rw [Finset.mem_singleton.1 hx'] at hx; exact absurd hx hb

omit [DecidableEq F] in
lemma affineIndependent_singleton (a : F) :
    AffineIndependent ℝ ((↑) : ({a} : Finset F) → F) := by
  have : Subsingleton ({a} : Finset F) := ⟨fun x y => Subtype.ext <| by
    rw [Finset.mem_singleton.1 x.2, Finset.mem_singleton.1 y.2]⟩
  exact affineIndependent_of_subsingleton ℝ _

lemma affineIndependent_pair {a b : F} (hab : a ≠ b) :
    AffineIndependent ℝ ((↑) : ({a, b} : Finset F) → F) := by
  have h := (affineIndependent_of_ne (k := ℝ) hab).range
  refine h.mono ?_
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx'
  · exact ⟨0, rfl⟩
  · exact ⟨1, (Finset.mem_singleton.1 hx').symm⟩

omit [DecidableEq F] in
lemma exists_of_mem_pair {a b x : F} (hx : x ∈ convexHull ℝ ({a, b} : Set F)) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ x = a + c • (b - a) := by
  rw [convexHull_pair, segment_eq_image'] at hx
  obtain ⟨c, ⟨h0, h1⟩, rfl⟩ := hx
  exact ⟨c, h0, h1, rfl⟩

omit [DecidableEq F] in
lemma seg_l (ℓ : F →ₗ[ℝ] ℝ) {a b x : F} (hab : ℓ a < ℓ b)
    (hx : x ∈ convexHull ℝ ({a, b} : Set F)) :
    ℓ a ≤ ℓ x ∧ ℓ x ≤ ℓ b ∧ (ℓ x = ℓ a → x = a) ∧ (ℓ x = ℓ b → x = b) := by
  obtain ⟨c, h0, h1, rfl⟩ := exists_of_mem_pair hx
  have hl : ℓ (a + c • (b - a)) = ℓ a + c * (ℓ b - ℓ a) := by
    rw [map_add, map_smul, map_sub, smul_eq_mul]
  rw [hl]
  refine ⟨by nlinarith, by nlinarith, fun h => ?_, fun h => ?_⟩
  · have : c = 0 := by
      have h2 : c * (ℓ b - ℓ a) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact h3
      · linarith
    rw [this, zero_smul, add_zero]
  · have : c = 1 := by
      have h2 : (c - 1) * (ℓ b - ℓ a) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith
    rw [this, one_smul, add_sub_cancel]

omit [DecidableEq F] in
lemma seg_zero (ℓ : F →ₗ[ℝ] ℝ) {a b x : F} (ha : 0 ≤ ℓ a) (hb : 0 ≤ ℓ b)
    (hx : x ∈ convexHull ℝ ({a, b} : Set F)) (h : ℓ x = 0) :
    (x = a ∧ ℓ a = 0) ∨ (x = b ∧ ℓ b = 0) ∨ (ℓ a = 0 ∧ ℓ b = 0) := by
  obtain ⟨c, h0, h1, rfl⟩ := exists_of_mem_pair hx
  have hl : ℓ (a + c • (b - a)) = (1 - c) * ℓ a + c * ℓ b := by
    rw [map_add, map_smul, map_sub, smul_eq_mul]; ring
  rw [hl] at h
  rcases h0.eq_or_lt with hc | hc
  · subst hc; left; refine ⟨by rw [zero_smul, add_zero], by linarith⟩
  rcases h1.eq_or_lt with hc' | hc'
  · subst hc'; right; left; refine ⟨by rw [one_smul, add_sub_cancel], by linarith⟩
  right; right
  have h2 : (1 - c) * ℓ a = 0 := by nlinarith
  have h3 : c * ℓ b = 0 := by nlinarith
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.1 h2 with h4 | h4
    · linarith
    · exact h4
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact h4

lemma val_succ {k : ℕ} {i : Fin (k + 2)} (h : (i : ℕ) + 1 < k + 2) :
    ((i + 1 : Fin (k + 2)) : ℕ) = i + 1 := by
  rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt h]

/-- the vertices `f i` and the edges `{f i, f (i + 1)}` with `R i` -/
def FacesR {X : Type*} [DecidableEq X] {k : ℕ} (R : Fin (k + 2) → Prop) (f : Fin (k + 2) → X)
    (s : Finset X) : Prop :=
  (∃ i, s = {f i}) ∨ ∃ i, R i ∧ s = {f i, f (i + 1)}

section path
variable {k : ℕ} (q : Fin (k + 2) → F) (ℓ : F →ₗ[ℝ] ℝ)

/-- the faces of the path `q 0, q 1, …, q (k + 1)` -/
def PathF (s : Finset F) : Prop := FacesR (fun i : Fin (k + 2) => (i : ℕ) + 1 < k + 2) q s

variable {q ℓ} (hq : StrictMono (ℓ ∘ q))
include hq

omit [DecidableEq F] in
lemma lt_succ' {i : Fin (k + 2)} (hi : (i : ℕ) + 1 < k + 2) : ℓ (q i) < ℓ (q (i + 1)) :=
  hq (Fin.lt_def.2 (by rw [val_succ hi]; omega))

omit [DecidableEq F] in
lemma vert_edge {i j : Fin (k + 2)} (hi : (i : ℕ) + 1 < k + 2)
    (h : q j ∈ convexHull ℝ ({q i, q (i + 1)} : Set F)) : j = i ∨ j = i + 1 := by
  obtain ⟨h1, h2, -, -⟩ := seg_l ℓ (lt_succ' hq hi) h
  have h1' : i ≤ j := hq.le_iff_le.1 h1
  have h2' : j ≤ i + 1 := hq.le_iff_le.1 h2
  rw [Fin.le_def] at h1' h2'
  rw [val_succ hi] at h2'
  rcases Nat.lt_or_ge (i : ℕ) j with h3 | h3
  · right; exact Fin.ext (by rw [val_succ hi]; omega)
  · left; exact Fin.ext (by omega)

omit [DecidableEq F] in
lemma edge_edge {i j : Fin (k + 2)} (hi : (i : ℕ) + 1 < k + 2) (hj : (j : ℕ) + 1 < k + 2)
    (hij : i < j) {x : F} (hx : x ∈ convexHull ℝ ({q i, q (i + 1)} : Set F))
    (hx' : x ∈ convexHull ℝ ({q j, q (j + 1)} : Set F)) : x = q (i + 1) ∧ x = q j := by
  obtain ⟨-, h2, -, h4⟩ := seg_l ℓ (lt_succ' hq hi) hx
  obtain ⟨h1', -, h3', -⟩ := seg_l ℓ (lt_succ' hq hj) hx'
  have h5 : ℓ (q (i + 1)) ≤ ℓ (q j) := hq.monotone (Fin.le_def.2 (by
    rw [val_succ hi]; exact Fin.lt_def.1 hij))
  exact ⟨h4 (by linarith), h3' (by linarith)⟩

lemma path_inter {s t : Finset F} (hs : PathF q s) (ht : PathF q t) {x : F}
    (hx : x ∈ convexHull ℝ (s : Set F)) (hxt : x ∈ convexHull ℝ (t : Set F)) :
    s = t ∨ (x ∈ s ∧ x ∈ t) := by
  rcases hs with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases ht with ⟨j, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [Finset.coe_singleton, convexHull_singleton] at hx hxt
    subst hx
    exact Or.inr ⟨Finset.mem_singleton_self _, Finset.mem_singleton.2 hxt⟩
  · rw [Finset.coe_singleton, convexHull_singleton] at hx
    subst hx
    rw [Finset.coe_pair] at hxt
    refine Or.inr ⟨Finset.mem_singleton_self _, ?_⟩
    rcases vert_edge hq hj hxt with rfl | rfl <;> simp
  · rw [Finset.coe_singleton, convexHull_singleton] at hxt
    subst hxt
    rw [Finset.coe_pair] at hx
    refine Or.inr ⟨?_, Finset.mem_singleton_self _⟩
    rcases vert_edge hq hi hx with rfl | rfl <;> simp
  · rw [Finset.coe_pair] at hx hxt
    rcases lt_trichotomy i j with h | rfl | h
    · obtain ⟨h1, h2⟩ := edge_edge hq hi hj h hx hxt
      exact Or.inr ⟨by rw [h1]; simp, by rw [h2]; simp⟩
    · exact Or.inl rfl
    · obtain ⟨h1, h2⟩ := edge_edge hq hj hi h hxt hx
      exact Or.inr ⟨by rw [h2]; simp, by rw [h1]; simp⟩

omit [DecidableEq F] in
lemma injective_q : Function.Injective q := fun _ _ h => hq.injective (by simp [h])

omit [AddCommGroup F] [Module ℝ F] hq in
lemma pathF_lower {s : Finset F} (hs : PathF q s) :
    s.Nonempty ∧ ∀ t, t ≤ s → t.Nonempty → PathF q t := by
  rcases hs with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
  · refine ⟨Finset.singleton_nonempty _, fun t ht hne => Or.inl ⟨i, ?_⟩⟩
    exact (Finset.Nonempty.subset_singleton_iff hne).1 ht
  · refine ⟨Finset.insert_nonempty _ _, fun t ht hne => ?_⟩
    rcases subset_pair_nonempty ht hne with rfl | rfl | rfl
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inl ⟨i + 1, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

lemma pathF_indep {s : Finset F} (hs : PathF q s) : AffineIndependent ℝ ((↑) : s → F) := by
  rcases hs with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
  · exact affineIndependent_singleton _
  · exact affineIndependent_pair fun h => (lt_succ' hq hi).ne (by rw [h])

/-- the path complex on `q 0, …, q (k + 1)`, a simplicial complex since `ℓ ∘ q` is strictly
monotone -/
def pathCx : SimplicialComplex ℝ F where
  faces := {s | PathF q s}
  isRelLowerSet_faces := fun _ hs => pathF_lower hs
  indep hs := pathF_indep hq hs
  inter_subset_convexHull {s t} hs ht x hx := by
    rcases path_inter hq hs ht hx.1 hx.2 with rfl | h
    · rw [Set.inter_self]; exact hx.1
    · exact subset_convexHull ℝ _ (Set.mem_inter (Finset.mem_coe.2 h.1) (Finset.mem_coe.2 h.2))

end path

lemma facesR_finite {X : Type*} [DecidableEq X] {k : ℕ} {R : Fin (k + 2) → Prop}
    (f : Fin (k + 2) → X) :
    {s | FacesR R f s}.Finite := by
  refine ((Set.finite_range fun i => ({f i} : Finset X)).union
    (Set.finite_range fun i => ({f i, f (i + 1)} : Finset X))).subset ?_
  rintro s (⟨i, rfl⟩ | ⟨i, -, rfl⟩)
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

/-- a complex whose faces are the vertices and some consecutive edges of an affinely independent
family is PL equivalent to `L` once `|L|` carries a complex of the same combinatorial shape -/
def plEquivOfFacesR {k : ℕ} {R : Fin (k + 2) → Prop} {p : Fin (k + 2) → E}
    {T : SimplicialComplex ℝ E} (hT : ∀ s, s ∈ T.faces ↔ FacesR R p s)
    {q : Fin (k + 2) → F} (hq : Function.Injective q) {M L : SimplicialComplex ℝ F}
    (hM : ∀ s, s ∈ M.faces ↔ FacesR R q s) (hL : L.faces.Finite) (hML : M.space = L.space)
    (A : E →ᵃ[ℝ] F) (hA : ∀ i, A (p i) = q i) : PLEquiv T L := by
  have hv : ∀ s ∈ T.faces, ∀ v ∈ s, ∃ i, v = p i := by
    intro s hs v hv
    rcases (hT s).1 hs with ⟨i, rfl⟩ | ⟨i, -, rfl⟩
    · exact ⟨i, Finset.mem_singleton.1 hv⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv'
      · exact ⟨i, rfl⟩
      · exact ⟨i + 1, Finset.mem_singleton.1 hv'⟩
  refine plEquivOfAffine ((facesR_finite p).subset fun s hs => (hT s).1 hs)
    ((facesR_finite q).subset fun s hs => (hM s).1 hs) hL hML A ?_ ?_ ?_
  · intro s hs s' hs' v hv' w hw' h
    obtain ⟨i, rfl⟩ := hv s hs v hv'
    obtain ⟨j, rfl⟩ := hv s' hs' w hw'
    rw [hA, hA] at h
    rw [hq h]
  · intro s hs
    rw [hM]
    rcases (hT s).1 hs with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i, by rw [Finset.image_singleton, hA]⟩
    · exact Or.inr ⟨i, hi, by rw [Finset.image_insert, Finset.image_singleton, hA, hA]⟩
  · intro t ht
    rcases (hM t).1 ht with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨{p i}, (hT _).2 (Or.inl ⟨i, rfl⟩), by rw [Finset.image_singleton, hA]⟩
    · exact ⟨{p i, p (i + 1)}, (hT _).2 (Or.inr ⟨i, hi, rfl⟩),
        by rw [Finset.image_insert, Finset.image_singleton, hA, hA]⟩

/-- the point `j / n` of the way from `a` to `b` -/
def subdiv (a b : F) (n j : ℕ) : F := a + ((j : ℝ) / n) • (b - a)

omit [DecidableEq F] in
lemma subdiv_mem {a b : F} {n j : ℕ} (hj : j ≤ n) :
    subdiv a b n j ∈ convexHull ℝ ({a, b} : Set F) := by
  rw [convexHull_pair, segment_eq_image']
  refine ⟨(j : ℝ) / n, ⟨by positivity, ?_⟩, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hj

omit [DecidableEq F] in
lemma seg_subset {a b : F} {n j : ℕ} (hj : j + 1 ≤ n) :
    convexHull ℝ ({subdiv a b n j, subdiv a b n (j + 1)} : Set F) ⊆
      convexHull ℝ ({a, b} : Set F) :=
  convexHull_min (Set.insert_subset_iff.2 ⟨subdiv_mem (by omega),
    Set.singleton_subset_iff.2 (subdiv_mem hj)⟩) (convex_convexHull ℝ _)

omit [DecidableEq F] in
lemma exists_seg {a b x : F} {n : ℕ} (hn : 0 < n) (hx : x ∈ convexHull ℝ ({a, b} : Set F)) :
    ∃ j < n, x ∈ convexHull ℝ ({subdiv a b n j, subdiv a b n (j + 1)} : Set F) := by
  obtain ⟨t, h0, h1, rfl⟩ := exists_of_mem_pair hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set j := min ⌊t * n⌋₊ (n - 1) with hjdef
  have hjn : j < n := by omega
  have hj1 : (j : ℝ) ≤ t * n :=
    le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by positivity))
  have hj2 : t * n ≤ j + 1 := by
    rcases le_total ⌊t * n⌋₊ (n - 1) with h | h
    · rw [hjdef, min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · rw [hjdef, min_eq_right h]
      have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; nlinarith
  refine ⟨j, hjn, ?_⟩
  rw [convexHull_pair, segment_eq_image']
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = t * n - j := ⟨_, rfl⟩
  refine ⟨u, ⟨by linarith, by linarith⟩, ?_⟩
  have key : (j : ℝ) / n + u * (((j : ℝ) + 1) / n - j / n) = t := by
    rw [hu]; field_simp; ring
  simp only [subdiv]
  push_cast
  calc a + ((j : ℝ) / n) • (b - a) +
        u • (a + (((j : ℝ) + 1) / n) • (b - a) - (a + ((j : ℝ) / n) • (b - a)))
      = a + ((j : ℝ) / n + u * (((j : ℝ) + 1) / n - j / n)) • (b - a) := by module
    _ = a + t • (b - a) := by rw [key]

/-- the vertex `e j` of the standard simplex -/
abbrev e {n : ℕ} (j : Fin n) : Fin n →₀ ℝ := Finsupp.single j 1

lemma e_injective {n : ℕ} : Function.Injective (e (n := n)) :=
  Finsupp.single_left_injective one_ne_zero

omit [DecidableEq E] in
lemma space_eq_convexHull {K : SimplicialComplex ℝ E} {T : Finset E} (hT : T ∈ K.faces)
    (h : ∀ s ∈ K.faces, s ⊆ T) : K.space = convexHull ℝ (T : Set E) := by
  refine le_antisymm (fun x hx => ?_) (convexHull_subset_space hT)
  obtain ⟨s, hs, hx⟩ := mem_space_iff.1 hx
  exact convexHull_mono (Finset.coe_subset.2 (h s hs)) hx

lemma stdSimplex_one_space :
    (stdSimplex 1).space = convexHull ℝ ({e 0, e 1} : Set (Fin 2 →₀ ℝ)) := by
  have hT : (Finset.univ : Finset (Fin 2)).image e ∈ (stdSimplex 1).faces :=
    ⟨Finset.univ, Finset.univ_nonempty, rfl⟩
  have hTeq : (Finset.univ : Finset (Fin 2)).image e = {e 0, e 1} := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} from by decide, Finset.image_insert,
      Finset.image_singleton]
  rw [← Finset.coe_pair, ← hTeq]
  refine space_eq_convexHull hT fun s hs => ?_
  obtain ⟨u, -, rfl⟩ := hs
  exact Finset.image_subset_image (Finset.subset_univ u)

/-- `k + 2` equally spaced points on `Δ¹` -/
def qPath (k : ℕ) (i : Fin (k + 2)) : Fin 2 →₀ ℝ := subdiv (e 0) (e 1) (k + 1) i

lemma qPath_mono (k : ℕ) :
    StrictMono ((Finsupp.lapply (R := ℝ) (M := ℝ) (1 : Fin 2)) ∘ qPath k) := by
  intro i j hij
  simp only [Function.comp, qPath, subdiv, Finsupp.lapply_apply, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.sub_apply, e, Finsupp.single_apply]
  norm_num
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)

lemma pathCx_qPath_space (k : ℕ) :
    (pathCx (qPath_mono k)).space = (stdSimplex 1).space := by
  rw [stdSimplex_one_space]
  ext x
  rw [mem_space_iff]
  constructor
  · rintro ⟨s, (⟨i, rfl⟩ | ⟨i, hi, rfl⟩), hx⟩
    · rw [Finset.coe_singleton, convexHull_singleton] at hx
      rw [hx]; exact subdiv_mem (by omega)
    · rw [Finset.coe_pair] at hx
      refine seg_subset (n := k + 1) (j := i) (by omega) ?_
      rw [qPath, qPath, val_succ hi] at hx
      exact hx
  · intro hx
    obtain ⟨j, hj, hx⟩ := exists_seg (Nat.succ_pos k) hx
    have hj' : ((⟨j, by omega⟩ : Fin (k + 2)) : ℕ) + 1 < k + 2 := by simp only; omega
    refine ⟨_, Or.inr ⟨⟨j, by omega⟩, hj', rfl⟩, ?_⟩
    rw [Finset.coe_pair, qPath, qPath, val_succ hj']
    exact hx

theorem pathPL (N k : ℕ) (p : Fin (k + 2) → EuclideanSpace ℝ (Fin N))
    (T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) (hp : AffineIndependent ℝ p)
    (hT : ∀ s, s ∈ T.faces ↔ (∃ i, s = {p i}) ∨ ∃ i : Fin (k + 2), (i : ℕ) + 1 < k + 2 ∧
      s = {p i, p (i + 1)}) : T.IsCombinatorialBall 1 := by
  obtain ⟨A, hA⟩ := exists_affine_extend hp (qPath k)
  exact ⟨plEquivOfFacesR hT (injective_q (qPath_mono k)) (fun _ => Iff.rfl)
    ((Set.toFinite _).image _) (pathCx_qPath_space k) A hA⟩

omit [AddCommGroup F] [Module ℝ F] in
lemma facesR_lower {k : ℕ} {R : Fin (k + 2) → Prop} {q : Fin (k + 2) → F} {s : Finset F}
    (hs : FacesR R q s) : s.Nonempty ∧ ∀ t, t ≤ s → t.Nonempty → FacesR R q t := by
  rcases hs with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
  · refine ⟨Finset.singleton_nonempty _, fun t ht hne => Or.inl ⟨i, ?_⟩⟩
    exact (Finset.Nonempty.subset_singleton_iff hne).1 ht
  · refine ⟨Finset.insert_nonempty _ _, fun t ht hne => ?_⟩
    rcases subset_pair_nonempty ht hne with rfl | rfl | rfl
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inl ⟨i + 1, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

lemma facesR_indep {k : ℕ} {R : Fin (k + 2) → Prop} {q : Fin (k + 2) → F}
    (hq : Function.Injective q) {s : Finset F} (hs : FacesR R q s) :
    AffineIndependent ℝ ((↑) : s → F) := by
  rcases hs with ⟨i, rfl⟩ | ⟨i, -, rfl⟩
  · exact affineIndependent_singleton _
  · refine affineIndependent_pair fun h => ?_
    have h1 := congrArg Fin.val (hq h)
    rw [Fin.val_add_one] at h1
    split_ifs at h1 with h2
    · rw [h2] at h1; simp at h1
    · omega

section cycle
variable {k : ℕ} {q : Fin (k + 2) → F} {ℓ ℓ' : F →ₗ[ℝ] ℝ} (hq : StrictMono (ℓ ∘ q))
  (h0 : ∀ i, 0 ≤ ℓ' (q i)) (hz : ∀ i, ℓ' (q i) = 0 ↔ (i = 0 ∨ i = Fin.last (k + 1)))
  (hk : 1 ≤ k)

omit [AddCommGroup F] [Module ℝ F] in
lemma facesR_true_iff {s : Finset F} :
    FacesR (fun _ => True) q s ↔ PathF q s ∨ s = {q (Fin.last (k + 1)), q 0} := by
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, -, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · by_cases hi : (i : ℕ) + 1 < k + 2
      · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
      · have : i = Fin.last (k + 1) := Fin.ext (by simp; omega)
        subst this
        rw [Fin.last_add_one]
        exact Or.inr rfl
  · rintro ((⟨i, rfl⟩ | ⟨i, -, rfl⟩) | rfl)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, trivial, rfl⟩
    · exact Or.inr ⟨Fin.last (k + 1), trivial, by rw [Fin.last_add_one]⟩

include h0 hz hk in
lemma closing_inter {s : Finset F} (hs : PathF q s) {x : F}
    (hx : x ∈ convexHull ℝ (({q (Fin.last (k + 1)), q 0} : Finset F) : Set F))
    (hxs : x ∈ convexHull ℝ (s : Set F)) :
    x ∈ ({q (Fin.last (k + 1)), q 0} : Finset F) ∧ x ∈ s := by
  have hl0 : ℓ' (q 0) = 0 := (hz 0).2 (Or.inl rfl)
  have hll : ℓ' (q (Fin.last (k + 1))) = 0 := (hz _).2 (Or.inr rfl)
  rw [Finset.coe_pair] at hx
  have hlx : ℓ' x = 0 := by
    obtain ⟨c, -, -, rfl⟩ := exists_of_mem_pair hx
    rw [map_add, map_smul, map_sub, hl0, hll]; simp
  have hmem : ∀ j, x = q j → ℓ' (q j) = 0 → x ∈ ({q (Fin.last (k + 1)), q 0} : Finset F) := by
    intro j hj hj0
    rcases (hz j).1 hj0 with rfl | rfl <;> simp [hj]
  rcases hs with ⟨j, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [Finset.coe_singleton, convexHull_singleton] at hxs
    subst hxs
    exact ⟨hmem j rfl (hlx), Finset.mem_singleton_self _⟩
  · rw [Finset.coe_pair] at hxs
    rcases seg_zero ℓ' (h0 i) (h0 (i + 1)) hxs hlx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hmem i h1 h2, by rw [h1]; simp⟩
    · exact ⟨hmem _ h1 h2, by rw [h1]; simp⟩
    · exfalso
      have hv := val_succ hi
      rcases (hz i).1 h1 with rfl | rfl
      · rcases (hz _).1 h2 with h3 | h3
        · have := congrArg Fin.val h3; simp at this
        · have := congrArg Fin.val h3; simp at this; omega
      · simp at hi

include hq h0 hz hk in
lemma cyc_inter {s t : Finset F} (hs : FacesR (fun _ => True) q s)
    (ht : FacesR (fun _ => True) q t) {x : F}
    (hx : x ∈ convexHull ℝ (s : Set F)) (hxt : x ∈ convexHull ℝ (t : Set F)) :
    s = t ∨ (x ∈ s ∧ x ∈ t) := by
  rcases facesR_true_iff.1 hs with hs | rfl <;> rcases facesR_true_iff.1 ht with ht | rfl
  · exact path_inter hq hs ht hx hxt
  · exact Or.inr (closing_inter h0 hz hk hs hxt hx).symm
  · exact Or.inr (closing_inter h0 hz hk ht hx hxt)
  · exact Or.inl rfl

include hq h0 hz hk in
/-- the cycle complex on `q 0, …, q (k + 1)` -/
def cycCx : SimplicialComplex ℝ F where
  faces := {s | FacesR (fun _ => True) q s}
  isRelLowerSet_faces := fun _ hs => facesR_lower hs
  indep hs := facesR_indep (injective_q hq) hs
  inter_subset_convexHull {s t} hs ht x hx := by
    rcases cyc_inter hq h0 hz hk hs ht hx.1 hx.2 with rfl | h
    · rw [Set.inter_self]; exact hx.1
    · exact subset_convexHull ℝ _ (Set.mem_inter (Finset.mem_coe.2 h.1) (Finset.mem_coe.2 h.2))

end cycle

/-- `e₁`, then `k + 1` equally spaced points from `e₂` to `e₀` -/
def qCyc (k : ℕ) (i : Fin (k + 2)) : Fin 3 →₀ ℝ :=
  if (i : ℕ) = 0 then e 1 else subdiv (e 2) (e 0) k ((i : ℕ) - 1)

lemma subdiv_apply (k j : ℕ) :
    (subdiv (e 2) (e 0) k j : Fin 3 →₀ ℝ) 0 = (j : ℝ) / k ∧
      (subdiv (e 2) (e 0) k j : Fin 3 →₀ ℝ) 1 = 0 ∧
      (subdiv (e 2) (e 0) k j : Fin 3 →₀ ℝ) 2 = 1 - (j : ℝ) / k := by
  simp [subdiv, e]; ring

/-- `x ↦ x₀ - x₁` -/
def ℓc : (Fin 3 →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.lapply 0 - Finsupp.lapply 1

/-- `x ↦ x₂` -/
def ℓc' : (Fin 3 →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.lapply 2

lemma ℓc_qCyc (k : ℕ) (i : Fin (k + 2)) :
    ℓc (qCyc k i) = if (i : ℕ) = 0 then -1 else (((i : ℕ) - 1 : ℕ) : ℝ) / k := by
  unfold qCyc ℓc
  split_ifs with h
  · simp [e]
  · obtain ⟨h1, h2, -⟩ := subdiv_apply k ((i : ℕ) - 1)
    simp only [LinearMap.sub_apply, Finsupp.lapply_apply, h1, h2, sub_zero]

lemma ℓc'_qCyc (k : ℕ) (i : Fin (k + 2)) :
    ℓc' (qCyc k i) = if (i : ℕ) = 0 then 0 else 1 - (((i : ℕ) - 1 : ℕ) : ℝ) / k := by
  unfold qCyc ℓc'
  split_ifs with h
  · simp [e]
  · obtain ⟨-, -, h3⟩ := subdiv_apply k ((i : ℕ) - 1)
    simp only [Finsupp.lapply_apply, h3]

variable {k : ℕ} (hk : 1 ≤ k)
include hk

lemma qCyc_mono : StrictMono (ℓc ∘ qCyc k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  intro i j hij
  have hij' : (i : ℕ) < j := hij
  simp only [Function.comp, ℓc_qCyc]
  split_ifs with h1 h2 h2
  · omega
  · have : (0 : ℝ) ≤ (((j : ℕ) - 1 : ℕ) : ℝ) / k := by positivity
    linarith
  · omega
  · exact div_lt_div_of_pos_right (by exact_mod_cast (by omega)) hk'

lemma qCyc_nonneg (i : Fin (k + 2)) : 0 ≤ ℓc' (qCyc k i) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [ℓc'_qCyc]
  split_ifs with h
  · exact le_rfl
  · rw [sub_nonneg, div_le_one hk']
    exact_mod_cast (by omega : (i : ℕ) - 1 ≤ k)

lemma qCyc_zero_iff (i : Fin (k + 2)) :
    ℓc' (qCyc k i) = 0 ↔ (i = 0 ∨ i = Fin.last (k + 1)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [ℓc'_qCyc]
  split_ifs with h
  · exact ⟨fun _ => Or.inl (Fin.ext h), fun _ => rfl⟩
  · rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hk'.ne', Nat.cast_inj]
    constructor
    · intro h2; right; exact Fin.ext (by simp; omega)
    · rintro (rfl | rfl)
      · simp at h
      · simp

omit hk in
lemma qCyc_zero : qCyc k 0 = e 1 := by simp [qCyc]

omit hk in
lemma qCyc_one : qCyc k 1 = e 2 := by
  simp [qCyc, subdiv]

lemma qCyc_last : qCyc k (Fin.last (k + 1)) = e 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  simp [qCyc, subdiv, div_self hk']

omit hk in
lemma qCyc_pos {i : Fin (k + 2)} (h : (i : ℕ) ≠ 0) :
    qCyc k i = subdiv (e 2) (e 0) k ((i : ℕ) - 1) := by simp [qCyc, h]

omit hk in
lemma mem_bd {x : Fin 3 →₀ ℝ} : x ∈ (stdSimplexBoundary 2).space ↔
    x ∈ convexHull ℝ {e 0, e 1} ∨ x ∈ convexHull ℝ {e 1, e 2} ∨
      x ∈ convexHull ℝ {e 2, e 0} := by
  have hpair : ∀ a b : Fin 3, ((({a, b} : Finset (Fin 3)) : Set (Fin 3))).image e =
      {e a, e b} := by
    intro a b; rw [Finset.coe_pair, Set.image_insert_eq, Set.image_singleton]
  have hface : ∀ a b : Fin 3, a ≠ b →
      ({a, b} : Finset (Fin 3)).image e ∈ (stdSimplexBoundary 2).faces := by
    intro a b hab
    refine ⟨{a, b}, ⟨Finset.insert_nonempty _ _, fun h => ?_⟩, rfl⟩
    have := congrArg Finset.card h
    rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [mem_space_iff]
  constructor
  · rintro ⟨s, ⟨u, ⟨-, hu⟩, rfl⟩, hx⟩
    rw [Finset.coe_image] at hx
    have hsub : u ⊆ {0, 1} ∨ u ⊆ {1, 2} ∨ u ⊆ {2, 0} :=
      (by decide : ∀ u : Finset (Fin 3), u ≠ Finset.univ →
        u ⊆ {0, 1} ∨ u ⊆ {1, 2} ∨ u ⊆ {2, 0}) u hu
    rcases hsub with h | h | h
    · left; rw [← hpair]; exact convexHull_mono (Set.image_mono (Finset.coe_subset.2 h)) hx
    · right; left; rw [← hpair]
      exact convexHull_mono (Set.image_mono (Finset.coe_subset.2 h)) hx
    · right; right; rw [← hpair]
      exact convexHull_mono (Set.image_mono (Finset.coe_subset.2 h)) hx
  · rintro (h | h | h)
    · exact ⟨_, hface 0 1 (by decide), by rw [Finset.coe_image, hpair]; exact h⟩
    · exact ⟨_, hface 1 2 (by decide), by rw [Finset.coe_image, hpair]; exact h⟩
    · exact ⟨_, hface 2 0 (by decide), by rw [Finset.coe_image, hpair]; exact h⟩

lemma cycCx_qCyc_space :
    (cycCx (qCyc_mono hk) (qCyc_nonneg hk) (qCyc_zero_iff hk) hk).space =
      (stdSimplexBoundary 2).space := by
  ext x
  rw [mem_bd, mem_space_iff]
  constructor
  · rintro ⟨s, (⟨i, rfl⟩ | ⟨i, -, rfl⟩), hx⟩
    · rw [Finset.coe_singleton, convexHull_singleton] at hx
      subst hx
      by_cases h : (i : ℕ) = 0
      · left; rw [show i = 0 from Fin.ext h, qCyc_zero]
        exact subset_convexHull ℝ _ (by simp)
      · right; right; rw [qCyc_pos h]; exact subdiv_mem (by omega)
    · rw [Finset.coe_pair] at hx
      by_cases h0 : (i : ℕ) = 0
      · have : i = 0 := Fin.ext h0
        subst this
        right; left
        rwa [zero_add, qCyc_zero, qCyc_one] at hx
      by_cases hl : (i : ℕ) = k + 1
      · have : i = Fin.last (k + 1) := Fin.ext hl
        subst this
        left
        rw [Fin.last_add_one, qCyc_zero, qCyc_last hk] at hx
        exact hx
      · right; right
        have hi : (i : ℕ) + 1 < k + 2 := by omega
        have h1 : ((i + 1 : Fin (k + 2)) : ℕ) ≠ 0 := by rw [val_succ hi]; omega
        rw [qCyc_pos h0, qCyc_pos h1, val_succ hi] at hx
        refine seg_subset (n := k) (j := (i : ℕ) - 1) (by omega) ?_
        rw [show (i : ℕ) + 1 - 1 = (i : ℕ) - 1 + 1 by omega] at hx
        exact hx
  · rintro (h | h | h)
    · refine ⟨_, Or.inr ⟨Fin.last (k + 1), trivial, rfl⟩, ?_⟩
      rw [Finset.coe_pair, Fin.last_add_one, qCyc_zero, qCyc_last hk]
      exact h
    · refine ⟨_, Or.inr ⟨0, trivial, rfl⟩, ?_⟩
      rw [Finset.coe_pair, zero_add, qCyc_zero, qCyc_one]
      exact h
    · obtain ⟨j, hj, hx⟩ := exists_seg (by omega : 0 < k) h
      have hi : (((⟨j + 1, by omega⟩ : Fin (k + 2)) : ℕ)) + 1 < k + 2 := by simp only; omega
      refine ⟨_, Or.inr ⟨⟨j + 1, by omega⟩, trivial, rfl⟩, ?_⟩
      rw [Finset.coe_pair, qCyc_pos (by simp), qCyc_pos (by rw [val_succ hi]; omega),
        val_succ hi]
      exact hx

omit hk in
theorem cycPL (N : ℕ) (p : Fin (k + 2) → EuclideanSpace ℝ (Fin N))
    (T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) (hp : AffineIndependent ℝ p)
    (hk : 1 ≤ k) (hT : ∀ s, s ∈ T.faces ↔ (∃ i, s = {p i}) ∨ ∃ i, s = {p i, p (i + 1)}) :
    T.IsCombinatorialSphere 1 := by
  obtain ⟨A, hA⟩ := exists_affine_extend hp (qCyc k)
  refine ⟨plEquivOfFacesR (R := fun _ => True) (fun s => (hT s).trans ?_)
    (injective_q (qCyc_mono hk)) (fun _ => Iff.rfl) ((Set.toFinite _).image _)
    (cycCx_qCyc_space hk) A hA⟩
  exact or_congr Iff.rfl ⟨fun ⟨i, h⟩ => ⟨i, trivial, h⟩, fun ⟨i, _, h⟩ => ⟨i, h⟩⟩

end PLLinks

/-- paths of `k + 2` affinely independent points are combinatorial `1`-balls, cycles of at least
three affinely independent points are combinatorial `1`-spheres -/
theorem linkPL : LinkPL := fun N k p T hp =>
  ⟨fun hT => PLLinks.pathPL N k p T hp hT, fun hk hT => PLLinks.cycPL N p T hp hk hT⟩

end StandardSurfaceConstruction

end
