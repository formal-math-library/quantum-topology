/-
Deleting the first arcs of several strips.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.FarTrans
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Persists

/-!
# A code without the first arcs of several strips

The first arcs of finitely many strips on different circles may be deleted at once.  Deleting one
arc more from the code without the others gives the same code with the same basepoint.

## Main results

* `FloerAnalysis.Gadget.isDeletable_outsideArcs`: the first arcs may be deleted together.
* `FloerAnalysis.Gadget.deleteBase_deleteBase`: the basepoint after deleting in two steps.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {ι : Type*} {o : ι → Fin m × ZMod 4}
  {L k N : ι → ℕ}

/-- The crossings outside the first arcs of a set of strips. -/
def outsideArcs (hc : IsDartCode edge circ) (o : ι → Fin m × ZMod 4) (k : ι → ℕ) (T : Finset ι) :
    Set (Fin m) :=
  {p | ∀ j ∈ T, p ∈ outsideArc hc (o j) (k j)}

theorem outsideArcs_anti {T T' : Finset ι} (hT : T' ⊆ T) :
    outsideArcs hc o k T ⊆ outsideArcs hc o k T' :=
  fun _ hp j hj => hp j (hT hj)

/-- A set that contains one meeting every circle meets every circle. -/
theorem MeetsCircles.mono {K K' : Set (Fin m)} (hK : MeetsCircles circ K) (hsub : K ⊆ K') :
    MeetsCircles circ K' :=
  fun b p => (hK b p).imp fun _ h => ⟨hsub h.1, h.2⟩

/-- Sets that agree on a lower circle have the same lines along it. -/
theorem last_congr {K K' : Set (Fin m)} (hK : MeetsCircles circ K) (hK' : MeetsCircles circ K')
    {c : Fin g} (heq : ∀ p, circ (p, false) = c → (p ∈ K ↔ p ∈ K')) (u : Fin m × ZMod 4) :
    endColour u = false → circ (u.1, false) = c → last hc K u = last hc K' u := by
  refine line_induction (hc := hc) (motive := fun u => endColour u = false →
    circ (u.1, false) = c → last hc K u = last hc K' u) hK
    (fun u hu hcol hcirc => ?_) (fun u hu ih hcol hcirc => ?_) u
  all_goals
    have hcirc' : circ ((edge u).1, false) = c := by
      have e := hc.circ_edge u
      rw [hcol] at e
      exact e.trans hcirc
  · rw [last_eq hu, last_eq ((heq _ hcirc').1 hu)]
  · rw [← last_east hK hu, ← last_east hK' (mt (heq _ hcirc').2 hu)]
    exact ih ((endColour_east hc u).trans hcol) (by rw [east_eq]; exact hcirc')

variable (h : ∀ j, IsStrip hc (o j) P (L j) (k j) (N j))
  (hdist : Injective fun j => circ ((o j).1, false))

include h hdist

/-- On the circle of one strip of the set only its arc is deleted. -/
theorem mem_outsideArcs_iff {T : Finset ι} {j : ι} (hj : j ∈ T) {p : Fin m}
    (hp : circ (p, false) = circ ((o j).1, false)) :
    p ∈ outsideArcs hc o k T ↔ p ∈ outsideArc hc (o j) (k j) := by
  refine ⟨fun h' => h' j hj, fun h' i _ => ?_⟩
  rcases eq_or_ne i j with rfl | hne
  · exact h'
  · obtain ⟨n, -, rfl⟩ := (h j).exists_pt_eq hp
    exact (h i).pt_mem_outsideArc (h j) (hdist.ne hne) n

/-- **The first arcs of strips on different circles may be deleted together.** -/
theorem isDeletable_outsideArcs {T : Finset ι} (hK : MeetsCircles circ (outsideArcs hc o k T))
    (hsat : ∀ d, faceNext edge d ∈ P ↔ d ∈ P)
    (hnice : ∀ d, d ∉ P →
      faceNext edge (faceNext edge (faceNext edge (faceNext edge d))) = d) :
    IsDeletable hc (outsideArcs hc o k T) P := by
  have hone : ∀ j ∈ T, IsDeletable hc (outsideArc hc (o j) (k j)) P := fun j hj =>
    (h j).isDeletable (hK.mono fun _ hp => hp j hj) hsat hnice
  have hcirc : ∀ (j : ι) (u : Fin m × ZMod 4), u.1 ∉ outsideArc hc (o j) (k j) →
      circ (u.1, false) = circ ((o j).1, false) := fun j u hu => by
    obtain ⟨i, -, -, hi⟩ := not_mem_outsideArc hu
    rw [← hi, (h j).circ_pt]
  have hdel : ∀ {p : Fin m}, p ∉ outsideArcs hc o k T →
      ∃ j ∈ T, p ∉ outsideArc hc (o j) (k j) := fun hp => by simpa [outsideArcs] using hp
  refine ⟨hK, hsat, hnice, fun w hw hp hq => ?_, fun w hw hp hq => ?_, fun w hw hp => ?_⟩
  · obtain ⟨j, hj, hpj⟩ := hdel hp
    obtain ⟨h1, h2⟩ := (hone j hj).boundary w hw hpj (hq j hj)
    refine ⟨(mem_outsideArcs_iff h hdist hj ?_).2 h1, fun h' => h2 (h' j hj)⟩
    rcases (h j).boundary_cases hw hpj (hq j hj) with rfl | rfl
    · rw [facePrev, rotate_corner hc (o j), show (2 : ZMod 4) + 1 = 3 from rfl,
        (h j).edge_rung (h j).one_le]
      exact (h j).circ_pt _
    · have e : edge (corner hc (o j) (k j) 1) = corner hc (o j) 0 3 := by
        simpa using (h j).rung 0 (Nat.zero_le _)
      rw [facePrev, rotate_corner hc (o j), show (0 : ZMod 4) + 1 = 1 from rfl, e]
      exact (h j).circ_pt _
  · obtain ⟨j, hj, hpj⟩ := hdel hp
    exact (hone j hj).boundary_ne w hw hpj (hq j hj)
  · by_cases hq : (edge w).1 ∈ outsideArcs hc o k T
    · rw [skipNext, last_eq hq, start_of_mem (show (faceNext edge w).1 ∈ _ from hq)]
    obtain ⟨j, hj, hqj⟩ := hdel hq
    have hc1 : circ (w.1, false) = circ ((o j).1, false) := by
      have e := hc.circ_edge w
      rw [hw] at e
      exact e.symm.trans (hcirc j (edge w) hqj)
    have e := (hone j hj).junction w hw (hp j hj)
    have hl : skipNext hc (outsideArcs hc o k T) w = skipNext hc (outsideArc hc (o j) (k j)) w := by
      rw [skipNext, skipNext, last_congr hK (hone j hj).meets (fun _ => mem_outsideArcs_iff h hdist hj) w hw hc1]
    have hm : (skipNext hc (outsideArc hc (o j) (k j)) w).1 ∈ outsideArcs hc o k T := by
      refine (mem_outsideArcs_iff h hdist hj ?_).2 (edge_last_mem (hone j hj).meets w)
      have e' := circ_far (hc := hc) (K := outsideArc hc (o j) (k j)) w
      rw [hw] at e'
      exact e'.trans hc1
    rw [hl, ← start_of_subset (hc := hc) (hone j hj).meets hK (fun _ hp => hp j hj)
      (faceNext edge w),
      ← e, start_of_mem hm]

omit hdist in
/-- At a boundary arc of a further strip the code without the others has no basepoint. -/
theorem notMem_deleteBase {T : Finset ι} {j : ι} (hj : ∀ i ∈ T, circ ((o i).1, false) ≠
      circ ((o j).1, false)) {m₁ : ℕ} {e₁ : Fin m₁ → Fin m} (he₁ : Injective e₁)
    (hr₁ : Set.range e₁ = outsideArcs hc o k T) (hd : IsDeletable hc (Set.range e₁) P)
    {d : Fin m₁ × ZMod 4} (hcol : endColour d = false)
    (hp : (liftDart e₁ d).1 ∉ outsideArc hc (o j) (k j))
    (hq : (edge (liftDart e₁ d)).1 ∈ outsideArc hc (o j) (k j)) :
    d ∉ deleteBase hc e₁ P := by
  have hkeep : ∀ i, pt hc (o j) i ∈ Set.range e₁ := fun i => by
    rw [hr₁]
    exact fun i' hi' => (h i').pt_mem_outsideArc (h j) (hj i' hi') i
  obtain ⟨o₁, ho₁⟩ := exists_liftDart_eq (u := o j) (hkeep 0)
  have hc₁ := isDartCode_deleteEdge (hc := hc) e₁ hd.meets he₁
  have h₁ := IsStrip.persists (hR := hd.meets) (hc' := hc₁) ho₁ hkeep (h j) he₁ hd
  have hl := lift_corner (hR := hd.meets) (hc' := hc₁) ho₁ hkeep
  refine h₁.off 1 le_rfl (h j).one_le d (mem_square_iff.2 ?_)
  rcases (h j).boundary_cases (w := liftDart e₁ d) hcol hp hq with e | e
  · exact Or.inl (liftDart_injective he₁ (e.trans (hl 1 2).symm))
  · refine Or.inr (Or.inr (Or.inl (liftDart_injective he₁ (e.trans ?_))))
    rw [hl]
    rfl

omit h hdist

/-- **Deleting in two steps gives the same basepoint.** -/
theorem deleteBase_deleteBase {m₁ m₂ : ℕ} {e₁ : Fin m₁ → Fin m} {e₂ : Fin m₂ → Fin m₁}
    (he₁ : Injective e₁) (he₂ : Injective e₂) (hd₁ : IsDeletable hc (Set.range e₁) P)
    (hd : IsDeletable hc (Set.range (e₁ ∘ e₂)) P)
    (hd₂ : IsDeletable (isDartCode_deleteEdge (hc := hc) e₁ hd₁.meets he₁) (Set.range e₂)
      (deleteBase hc e₁ P))
    (hoff : ∀ d, endColour d = false → (liftDart e₁ d).1 ∉ Set.range (e₁ ∘ e₂) →
      (edge (liftDart e₁ d)).1 ∈ Set.range (e₁ ∘ e₂) → d ∉ deleteBase hc e₁ P) :
    deleteBase (isDartCode_deleteEdge (hc := hc) e₁ hd₁.meets he₁) e₂ (deleteBase hc e₁ P) =
      deleteBase hc (e₁ ∘ e₂) P := by
  classical
  set hc₁ := isDartCode_deleteEdge (hc := hc) e₁ hd₁.meets he₁
  have hsub : Set.range (e₁ ∘ e₂) ⊆ Set.range e₁ := Set.range_comp_subset_range _ _
  have he : Injective (e₁ ∘ e₂) := he₁.comp he₂
  have hedge : deleteEdge e₂ hd₂.meets (hc := hc₁) = deleteEdge (e₁ ∘ e₂) hd.meets (hc := hc) :=
    funext (deleteEdge_deleteEdge hd₁.meets he₁ hd₂.meets he₂)
  set B := deleteBase hc (e₁ ∘ e₂) P with hB
  let G : Fin m₂ × ZMod 4 → ℤ := fun a => if a ∈ B then 0 else 1
  have hGf : ∀ a, G (faceNext (deleteEdge (e₁ ∘ e₂) hd.meets (hc := hc)) a) = G a := fun a =>
    if_congr (faceNext_mem_deleteBase hd.meets he a) rfl rfl
  have hGi := hd.isKeptInvariant_liftFun he hGf fun a ha => if_pos ha
  set D := fill hc (Set.range (e₁ ∘ e₂)) (liftFun (e₁ ∘ e₂) G)
  have hD : IsFlat edge (Set.range (e₁ ∘ e₂)) P D := hd.isFlat_fill hGi
  have hstart : ∀ u, endColour u = true → D (start hc (Set.range e₁) u) = D u := fun u hu => by
    simp only [D, fill, endColour_start, hu, if_true, start_of_subset hd₁.meets hd.meets hsub]
  have hzero : ∀ d ∈ deleteBase hc e₁ P, D (liftDart e₁ d) = 0 := by
    suffices key : ∀ (x : Fin m × ZMod 4), x ∈ P → endColour x = true → ∀ (n : ℕ) d,
        (skipNext hc (Set.range e₁))^[n] (start hc (Set.range e₁) x) = liftDart e₁ d →
          D (liftDart e₁ d) = 0 by
      intro d hd'
      obtain ⟨x, hx, hcol, n, hn⟩ := (mem_filter.1 hd').2
      exact key x hx hcol n d hn
    intro x hx hcol n
    induction n with
    | zero =>
      intro d hn
      rw [← hn, iterate_zero_apply, hstart x hcol]
      exact hD.zero x hx hcol
    | succ n ih =>
      intro d hn
      set v := (skipNext hc (Set.range e₁))^[n] (start hc (Set.range e₁) x) with hv
      have hvK : v.1 ∈ Set.range e₁ := by
        rcases n with _ | n
        · exact start_mem hd₁.meets _
        · rw [hv, iterate_succ_apply']
          exact edge_last_mem hd₁.meets _
      obtain ⟨a, ha⟩ := exists_liftDart_eq hvK
      have haz : D v = 0 := ha ▸ ih a ha.symm
      rw [iterate_succ_apply', ← hv] at hn
      rw [← hn]
      cases hvc : endColour v
      · rw [hd₁.junction v hvc hvK,
          hstart _ (by rw [endColour_faceNext hc, hvc]; rfl),
          show D (faceNext edge v) = D v from hd.fill_faceNext hGi v fun _ h1 h2 =>
            absurd (mem_filter.2 ⟨mem_univ _, x, hx, hcol, n, ha.symm⟩)
              (hoff a (by rw [← endColour_liftDart (e := e₁), ha, hvc]) (ha ▸ h1) (ha ▸ h2)), haz]
      · have hl : endColour (last hc (Set.range e₁) v) = true := (endColour_last v).trans hvc
        rw [skipNext, hD.upper _ hl, ← hstart _ hl, start_last hd₁.meets, hstart v hvc, haz]
  have hiter : ∀ (a : Fin m₂ × ZMod 4) (n : ℕ) (d : Fin m₂ × ZMod 4),
      (skipNext hc₁ (Set.range e₂))^[n] (liftDart e₂ a) = liftDart e₂ d ↔
      (skipNext hc (Set.range (e₁ ∘ e₂)))^[n] (liftDart (e₁ ∘ e₂) a) =
        liftDart (e₁ ∘ e₂) d := by
    intro a n d
    rw [← liftDart_faceNext_iterate hd₂.meets, ← liftDart_faceNext_iterate hd.meets, hedge,
      (liftDart_injective he₂).eq_iff, (liftDart_injective he).eq_iff]
  have horbit : ∀ (S : Finset (Fin m₂ × ZMod 4)),
      (∀ d, faceNext (deleteEdge (e₁ ∘ e₂) hd.meets (hc := hc)) d ∈ S ↔ d ∈ S) →
        ∀ (a : Fin m₂ × ZMod 4) (n : ℕ),
          (faceNext (deleteEdge (e₁ ∘ e₂) hd.meets (hc := hc)))^[n] a ∈ S ↔ a ∈ S := by
    intro S hS a n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', hS, ih]
  ext d
  constructor
  · intro hd'
    obtain ⟨x₁, hx₁, hcol, n, hn⟩ := (mem_filter.1 hd').2
    obtain ⟨a, ha⟩ := exists_liftDart_eq (start_mem (hc := hc₁) hd₂.meets x₁)
    rw [← ha, hiter, ← liftDart_faceNext_iterate hd.meets,
      (liftDart_injective he).eq_iff] at hn
    rw [← hn, horbit B (faceNext_mem_deleteBase hd.meets he)]
    have ha' : liftDart (e₁ ∘ e₂) a = start hc (Set.range (e₁ ∘ e₂)) (liftDart e₁ x₁) := by
      rw [← liftDart_start hd₁.meets he₁ hd₂.meets]
      exact congrArg (liftDart e₁) ha
    have e := hzero x₁ hx₁
    simp only [D, fill, endColour_liftDart, hcol, if_true, ← ha', liftFun_apply he] at e
    by_contra hne
    simp [G, hne] at e
  · intro hd'
    obtain ⟨x, hx, hcol, n, hn⟩ := (mem_filter.1 hd').2
    obtain ⟨x₁, hx₁⟩ := exists_liftDart_eq (start_mem (hc := hc) hd₁.meets x)
    have hcol₁ : endColour x₁ = true := by
      rw [← endColour_liftDart (e := e₁), hx₁, endColour_start, hcol]
    obtain ⟨a, ha⟩ := exists_liftDart_eq (start_mem (hc := hc₁) hd₂.meets x₁)
    have ha' : liftDart (e₁ ∘ e₂) a = start hc (Set.range (e₁ ∘ e₂)) x := by
      rw [← start_of_subset hd₁.meets hd.meets hsub x, ← hx₁,
        ← liftDart_start hd₁.meets he₁ hd₂.meets]
      exact congrArg (liftDart e₁) ha
    rw [← ha', ← hiter, ha] at hn
    exact mem_filter.2 ⟨mem_univ _, x₁,
      mem_filter.2 ⟨mem_univ _, x, hx, hcol, 0, hx₁.symm⟩, hcol₁, n, hn⟩

end FloerAnalysis.Gadget
