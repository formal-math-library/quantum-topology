/-
Moving links that rest outside a small disc about an event.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.MovingPieces
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.NearEvent
import Canon.Bridge.Proofs.Lasagna.CableBraid.PairStretch.SecondMove
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RestingCrossings

/-!
# Resting outside a disc

Near an event two moving links with one shadow rest outside a small disc about its place.  The
crossings outside keep their places and stay reversed or not, the crossings over the disc are
those of the branches at the event, reversed as these are.

## Main definitions

* `CurveFamily.AgreesOff`: two times with the same points off a set;
* `CurveFamily.RestsOff`: the times near one agree with it off a set;
* `CurveFamily.IsWindowed`: windows about the branches at an event and a disc about its place.

## Main results

* `CurveFamily.IsShadowTwin.mem_reversedCrossings_iff_of_agreesOff`;
* `CurveFamily.IsWindowed.eventually_crossing`, `CurveFamily.IsWindowed.eventually_branched`;
* `CurveFamily.IsTripleAt.twin_swap_top`, `CurveFamily.IsTripleAt.twin_swap_bottom`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

namespace CurveFamily

variable {F F' : CurveFamily} {τ₀ s s' τ : ℝ} {O : Set (ℝ × ℝ)}

/-- At two times the points are the same or both over `O`. -/
def AgreesOff (F : CurveFamily) (O : Set (ℝ × ℝ)) (s s' : ℝ) : Prop :=
  ∀ i u, (F.plane i (s, u) = F.plane i (s', u) ∧ F.height i (s, u) = F.height i (s', u)) ∨
    (F.plane i (s, u) ∈ O ∧ F.plane i (s', u) ∈ O)

/-- Near the time `τ₀` the moving link rests off `O`. -/
def RestsOff (F : CurveFamily) (τ₀ : ℝ) (O : Set (ℝ × ℝ)) : Prop :=
  ∀ᶠ τ in 𝓝 τ₀, F.AgreesOff O τ τ₀

theorem AgreesOff.symm (h : F.AgreesOff O s s') : F.AgreesOff O s' s := fun i u =>
  (h i u).imp (fun e => ⟨e.1.symm, e.2.symm⟩) And.symm

theorem AgreesOff.trans (h : F.AgreesOff O s τ) (h' : F.AgreesOff O τ s') :
    F.AgreesOff O s s' := fun i u => by
  rcases h i u with ⟨e₁, e₂⟩ | ⟨m₁, m₂⟩ <;> rcases h' i u with ⟨e₁', e₂'⟩ | ⟨m₁', m₂'⟩
  exacts [.inl ⟨e₁.trans e₁', e₂.trans e₂'⟩, .inr ⟨e₁ ▸ m₁', m₂'⟩, .inr ⟨m₁, e₁' ▸ m₂⟩,
    .inr ⟨m₁, m₂'⟩]

/-- Points that agree are points of the links that are equal. -/
theorem AgreesOff.curve_eq_or (h : F.AgreesOff O s s') (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (i : Fin F.numComponents) (u : ℝ) :
    (F.link hs').curve i u = (F.link hs).curve i u ∨
      (F.link hs').shadow i u ∈ O ∧ (F.link hs).shadow i u ∈ O :=
  (h i u).imp (fun e => by simp [link, e.1, e.2]) fun e => by
    rw [link_shadow, link_shadow]
    exact e.symm

/-- Off `O` the two links have one image. -/
theorem AgreesOff.image_eq (h : F.AgreesOff O s s') (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) :
    (F.link hs).image \ cylinderOver O = (F.link hs').image \ cylinderOver O := by
  ext x
  simp only [Link.image, Set.mem_sdiff, mem_iUnion, mem_range]
  refine and_congr_left fun hx => exists_congr fun i => exists_congr fun u => ?_
  rcases h.curve_eq_or hs hs' i u with e | ⟨m', m⟩
  · rw [e]
  · exact ⟨fun e => absurd (e ▸ m : x ∈ cylinderOver O) hx,
      fun e => absurd (e ▸ m' : x ∈ cylinderOver O) hx⟩

theorem RestsOff.mono {O' : Set (ℝ × ℝ)} (h : F.RestsOff τ₀ O) (hO : O ⊆ O') :
    F.RestsOff τ₀ O' :=
  Filter.Eventually.mono h fun _ hτ i u => (hτ i u).imp_right fun e => ⟨hO e.1, hO e.2⟩

/-- A moving link that rests off a set has one image off it near the time. -/
theorem RestsOff.eventually_image_eq (h : F.RestsOff τ₀ O) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
      (F.link hτ).image \ cylinderOver O = (F.link hτ₀).image \ cylinderOver O :=
  Filter.Eventually.mono h fun _ e hτ => e.image_eq hτ hτ₀

section Twin

variable {e : Fin F.numComponents ≃ Fin F'.numComponents}

theorem IsShadowTwin.symm (he : F.IsShadowTwin F' e) : F'.IsShadowTwin F e.symm := fun i p => by
  rw [← he, e.apply_symm_apply]

/-- Switchings of drawings at agreeing times have points that agree. -/
theorem IsShadowTwin.agree_of_agreesOff (he : F.IsShadowTwin F' e) (h : F.AgreesOff O s s')
    (h' : F'.AgreesOff O s s') {hs : s ∈ Icc (0 : ℝ) 1} {hs' : s' ∈ Icc (0 : ℝ) 1}
    {D E : LinkDiagram} {V : D.Drawing (F.link hs)} {W : E.Drawing (F.link hs')}
    {U : Finset (Fin D.numCrossings)} {U' : Finset (Fin E.numCrossings)}
    (hU : V.reversedCrossings (F'.link hs) e = U)
    (hU' : W.reversedCrossings (F'.link hs') e = U') :
    (F'.link hs).image \ cylinderOver O = (F'.link hs').image \ cylinderOver O ∧
      ∀ (p : Fin (F.link hs).numComponents × ℝ) (q : Fin (F.link hs').numComponents × ℝ),
        (F.link hs).shadow p.1 p.2 ∉ O → (F.link hs).curve p.1 p.2 = (F.link hs').curve q.1 q.2 →
          (F'.link hs).curve ((V.reversedSwitching (he.shadow_eq hs) hU).component p.1) p.2 =
            (F'.link hs').curve ((W.reversedSwitching (he.shadow_eq hs') hU').component q.1) q.2 :=
  LinkDiagram.Drawing.Switching.agree_of_curves _ _ (Equiv.refl _)
    (fun i u => h.curve_eq_or hs hs' i u) fun i u => by
      rcases h'.curve_eq_or hs hs' (e i) u with e' | e'
      · exact .inr e'
      · rw [link_shadow, link_shadow] at e'
        refine .inl ⟨?_, ?_⟩
        · exact (congrFun (link_shadow hs' i) u).symm ▸ he i (s', u) ▸ e'.1
        · exact (congrFun (link_shadow hs i) u).symm ▸ he i (s, u) ▸ e'.2

/-- Outside the set a crossing stays reversed or not reversed. -/
theorem IsShadowTwin.mem_reversedCrossings_iff_of_agreesOff (he : F.IsShadowTwin F' e)
    (h : F.AgreesOff O s s') (h' : F'.AgreesOff O s s') {hs : s ∈ Icc (0 : ℝ) 1}
    {hs' : s' ∈ Icc (0 : ℝ) 1} (hgen : (F.link hs').IsGeneric) {D E : LinkDiagram}
    {V : D.Drawing (F.link hs)} {W : E.Drawing (F.link hs')} {c : Fin D.numCrossings}
    {c' : Fin E.numCrossings} (hp : W.crossingPoint c' = V.crossingPoint c)
    (hout : V.crossingPoint c ∉ O) :
    c' ∈ W.reversedCrossings (F'.link hs') e ↔ c ∈ V.reversedCrossings (F'.link hs) e := by
  let p : Bool → Fin F.numComponents × ℝ := fun b => V.strand (c, b)
  let q : Bool → Fin F.numComponents × ℝ := fun b => W.strand (c', b)
  have hpV : ∀ b, F.plane (p b).1 (s, (p b).2) = V.crossingPoint c := fun b =>
    (congrFun (link_shadow hs _) _).symm.trans (V.shadow_strand c b)
  have hqW : ∀ b, (F.link hs').shadow (q b).1 (q b).2 = W.crossingPoint c' := fun b =>
    W.shadow_strand c' b
  have hoff : ∀ b, F.plane (p b).1 (s', (p b).2) = V.crossingPoint c ∧
      F.height (p b).1 (s', (p b).2) = F.height (p b).1 (s, (p b).2) ∧
      F'.height (e (p b).1) (s', (p b).2) = F'.height (e (p b).1) (s, (p b).2) := fun b => by
    obtain ⟨e₁, e₂⟩ := (h (p b).1 (p b).2).resolve_right fun m => hout (hpV b ▸ m.1)
    obtain ⟨-, e₃⟩ := (h' (e (p b).1) (p b).2).resolve_right fun m =>
      hout (by rw [← hpV b, ← he]; exact m.1)
    exact ⟨e₁.symm.trans (hpV b), e₂.symm, e₃.symm⟩
  have hhigh : F.height (p false).1 (s', (p false).2) < F.height (p true).1 (s', (p true).2) := by
    rw [(hoff false).2.1, (hoff true).2.1]
    exact (link_height_lt_iff hs _ _).1 (V.higher c)
  have hhigh' : F.height (q false).1 (s', (q false).2) < F.height (q true).1 (s', (q true).2) :=
    (link_height_lt_iff hs' _ _).1 (W.higher c')
  have hcases : ∀ b, SameParam (q true) (p b) ∨ SameParam (q false) (p b) := fun b =>
    (hgen.sameParam_or (p := q true) (q := q false) (r := p b) ((hqW true).trans (hqW false).symm)
      ((hqW true).trans (hp.trans ((congrFun (link_shadow hs' _) _).trans (hoff b).1).symm))
      ).resolve_left fun hq => hhigh'.ne' (height_eq_of_sameParam hq s').symm
  have hmatch : SameParam (q true) (p true) ∧ SameParam (q false) (p false) := by
    rcases hcases true with h₁ | h₁ <;> rcases hcases false with h₂ | h₂
    · exact absurd ((height_eq_of_sameParam h₂ s').trans (height_eq_of_sameParam h₁ s').symm)
        hhigh.ne
    · exact ⟨h₁, h₂⟩
    · rw [height_eq_of_sameParam h₁, height_eq_of_sameParam h₂] at hhigh
      exact absurd hhigh hhigh'.not_gt
    · exact absurd ((height_eq_of_sameParam h₂ s').trans (height_eq_of_sameParam h₁ s').symm)
        hhigh.ne
  have hq : ∀ b, SameParam (q b) (p b) →
      F'.height (e (q b).1) (s', (q b).2) = F'.height (e (p b).1) (s, (p b).2) := fun b hb =>
    (height_eq_of_sameParam (F := F') (p := (e (q b).1, (q b).2)) (q := (e (p b).1, (p b).2))
      ⟨congrArg e hb.1, hb.2⟩ s').symm.trans (hoff b).2.2
  refine Iff.trans ?_ (LinkDiagram.Drawing.mem_reversedCrossings V).symm
  refine (LinkDiagram.Drawing.mem_reversedCrossings W).trans
    ((link_height_lt_iff hs' (_, _) (_, _)).trans
      (Iff.trans ?_ (link_height_lt_iff hs (_, _) (_, _)).symm))
  exact Iff.of_eq (congrArg₂ (· < ·) (hq true hmatch.1) (hq false hmatch.2))

end Twin

/-- Windows about the branches over the point `x₀` at the time `τ₀` with ends off a disc about it,
which has no other meeting and holds no component. -/
structure IsWindowed (F : CurveFamily) (τ₀ : ℝ) {ι : Type*} (b : ι → Fin F.numComponents × ℝ)
    (x₀ : ℝ × ℝ) (ρ r : ℝ) : Prop where
  pos : 0 < ρ
  le_quarter : ρ ≤ 1 / 4
  radius_pos : 0 < r
  point : ∀ i, F.plane (b i).1 (τ₀, (b i).2) = x₀
  sep : ∀ i j, i ≠ j → ∀ u v, |u - (b i).2| ≤ ρ → |v - (b j).2| ≤ ρ →
    ¬ SameParam ((b i).1, u) ((b j).1, v)
  ends : ∀ i, F.plane (b i).1 (τ₀, (b i).2 - ρ) ∉ roundDisc x₀ r ∧
    F.plane (b i).1 (τ₀, (b i).2 + ρ) ∉ roundDisc x₀ r
  far : ∀ p q, F.IsMeeting τ₀ p q → F.plane p.1 (τ₀, p.2) ≠ x₀ →
    F.plane p.1 (τ₀, p.2) ∉ roundDisc x₀ r
  out : ∀ i, ∃ u, F.plane i (τ₀, u) ∉ roundDisc x₀ r
  branch : ∀ p : Fin F.numComponents × ℝ, F.plane p.1 (τ₀, p.2) = x₀ → ∃ i, SameParam (b i) p

/-- Small discs about the only point off which the meetings are at finitely many places have
windows. -/
theorem exists_isWindowed {ι : Type*} [Finite ι] (b : ι → Fin F.numComponents × ℝ) (x₀ : ℝ × ℝ)
    (himm : ∀ i t, partialParam (F.plane i) (τ₀, t) ≠ 0)
    (hpt : ∀ i, F.plane (b i).1 (τ₀, (b i).2) = x₀)
    (hb : ∀ i j, i ≠ j → ¬ SameParam (b i) (b j))
    (hbranch : ∀ p : Fin F.numComponents × ℝ, F.plane p.1 (τ₀, p.2) = x₀ → ∃ i, SameParam (b i) p)
    {C : Type*} [Finite C] (P : C → ℝ × ℝ)
    (hP : ∀ p q, F.IsMeeting τ₀ p q → F.plane p.1 (τ₀, p.2) ≠ x₀ →
      ∃ d, F.plane p.1 (τ₀, p.2) = P d) :
    ∃ ρ, ∀ᶠ r in 𝓝[>] (0 : ℝ), F.IsWindowed τ₀ b x₀ ρ r := by
  have hb₀ : ∀ c : ℝ, 0 < c → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ c := fun c hc =>
    (eventually_le_nhds hc).filter_mono nhdsWithin_le_nhds
  have hsep : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → ∀ u v, |u - (b i).2| ≤ ρ →
      |v - (b j).2| ≤ ρ → ¬ SameParam ((b i).1, u) ((b j).1, v) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun ρ hne => absurd hij hne
    obtain ⟨w, hw, hw'⟩ := exists_pos_forall_not_sameParam (hb i j hij)
    exact (hb₀ w hw).mono fun ρ hρ _ u v hu hv => hw' u v (hu.trans hρ) (hv.trans hρ)
  obtain ⟨ρ, ⟨hle, hs⟩, hρ⟩ :=
    (((hb₀ (1 / 4) (by norm_num)).and hsep).and self_mem_nhdsWithin).exists
  replace hρ : 0 < ρ := hρ
  have hne : ∀ i d, |d| = ρ → F.plane (b i).1 (τ₀, (b i).2 + d) ≠ x₀ := fun i d hd he => by
    obtain ⟨j, hj⟩ := hbranch ((b i).1, (b i).2 + d) he
    by_cases hij : j = i
    · subst hij
      obtain ⟨-, k, hk⟩ := hj
      simp only at hk
      have hk0 : (k : ℝ) = d := by linarith
      have h₂ : |k| < 1 := by exact_mod_cast (show |(k : ℝ)| < 1 by rw [hk0, hd]; linarith)
      obtain rfl : k = 0 := Int.abs_lt_one_iff.1 h₂
      simp [← hk0] at hd
      linarith
    · exact hs j i hij (b j).2 _ (by simpa using hρ.le) (by rw [add_sub_cancel_left, hd]) hj
  choose u hu using fun i => show ∃ u, F.plane i (τ₀, u) ≠ x₀ by
    by_contra! hall
    exact himm i 0 ((F.hasDerivAt_plane i τ₀ 0).unique (by
      simpa only [hall] using hasDerivAt_const (0 : ℝ) x₀))
  refine ⟨ρ, ?_⟩
  filter_upwards [show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin,
    eventually_all.2 fun i => (eventually_notMem_roundDisc (hne i (-ρ)
      (by rw [abs_neg, abs_of_pos hρ]))).and
        (eventually_notMem_roundDisc (hne i ρ (abs_of_pos hρ))),
    eventually_all.2 fun i => eventually_notMem_roundDisc (hu i),
    (eventually_all.2 fun d => eventually_imp_distrib_left.2 eventually_notMem_roundDisc :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ d, P d ≠ x₀ → P d ∉ roundDisc x₀ r)]
    with r hr hends hout hfar
  refine ⟨hρ, hle, hr, hpt, hs, fun i => ?_, fun p q hpq hx => ?_, fun i => ⟨u i, hout i⟩,
    hbranch⟩
  · simpa only [← sub_eq_add_neg] using hends i
  · obtain ⟨d, hd⟩ := hP p q hpq hx
    rw [hd] at hx ⊢
    exact hfar d hx

/-- A triple point has windows. -/
theorem IsTripleAt.exists_isWindowed {a b c : Fin F.numComponents × ℝ}
    (h : F.IsTripleAt τ₀ a b c) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ ρ, ∀ᶠ r in 𝓝[>] (0 : ℝ), F.IsWindowed τ₀ ![a, b, c] (F.plane a.1 (τ₀, a.2)) ρ r := by
  obtain ⟨C, _, _, P₀, -, -, -, -, hm, -, -, hlist, -⟩ := h.exists_list hτ₀
  have hns : ∀ i j : Fin 3, i ≠ j → ¬ SameParam (![a, b, c] i) (![a, b, c] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h.isMeeting_top_middle.2, h.isMeeting_top_bottom.2,
      fun hs => h.isMeeting_top_middle.2 hs.symm, absurd rfl hij, h.isMeeting_middle_bottom.2,
      fun hs => h.isMeeting_top_bottom.2 hs.symm, fun hs => h.isMeeting_middle_bottom.2 hs.symm,
      absurd rfl hij]
  refine CurveFamily.exists_isWindowed _ _ h.immersed (fun i => ?_) hns (fun p hp => ?_)
    (fun d => F.plane (P₀ (d, true)).1 (τ₀, (P₀ (d, true)).2)) fun p q hpq _ => ?_
  · fin_cases i
    exacts [rfl, h.isMeeting_top_middle.1.symm, h.isMeeting_top_bottom.1.symm]
  · by_cases ha : SameParam a p
    · exact ⟨0, ha⟩
    · rcases h.sameParam_of_isMeeting p ⟨hp.symm, ha⟩ with e | e
      exacts [⟨1, e⟩, ⟨2, e⟩]
  · obtain ⟨d, β, hd, -⟩ := hlist p q hpq
    refine ⟨d, (plane_eq_of_sameParam hd τ₀).trans ?_⟩
    cases β
    exacts [(hm d).symm, rfl]

/-- A tangency has windows. -/
theorem IsTangencyAt.exists_isWindowed {a b : Fin F.numComponents × ℝ}
    (h : F.IsTangencyAt τ₀ a b) (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      F.IsWindowed τ₀ (fun k => cond k a b) (F.plane a.1 (τ₀, a.2)) ρ r := by
  obtain ⟨C, _, P, -, -, -, -, -, -, hlist, -⟩ := h.exists_lists hτ₀ one_pos
  refine CurveFamily.exists_isWindowed _ _ h.immersed (fun k => ?_) (fun i j hij => ?_)
    (fun p hp => ?_) (fun z => F.plane (P τ₀ z).1 (τ₀, (P τ₀ z).2)) fun p q hpq hx => ?_
  · cases k
    exacts [h.isMeeting.1.symm, rfl]
  · cases i <;> cases j
    exacts [absurd rfl hij, fun hs => h.isMeeting.2 hs.symm, h.isMeeting.2, absurd rfl hij]
  · by_cases ha : SameParam a p
    · exact ⟨true, ha⟩
    · exact ⟨false, h.noTriple a b p h.isMeeting ⟨hp.symm, ha⟩⟩
  · obtain ⟨z, hz⟩ := hlist p q hpq fun h0 => hx (h.plane_eq_of_cross_eq_zero hpq h0)
    exact ⟨z, plane_eq_of_sameParam hz τ₀⟩

variable {ι : Type*} {b : ι → Fin F.numComponents × ℝ} {x₀ : ℝ × ℝ} {ρ r : ℝ}

theorem IsWindowed.not_sameParam (h : F.IsWindowed τ₀ b x₀ ρ r) {i j : ι} (hij : i ≠ j) :
    ¬ SameParam (b i) (b j) :=
  h.sep i j hij _ _ (by simpa using h.pos.le) (by simpa using h.pos.le)

theorem IsWindowed.apart (h : F.IsWindowed τ₀ b x₀ ρ r) {i j : ι} {p : Fin F.numComponents × ℝ}
    (hi : IsNearParam ρ p (b i)) (hj : IsNearParam ρ p (b j)) : i = j := by
  by_contra hij
  exact h.not_sameParam hij (hi.sameParam_of_sep hj fun _ => h.sep i j hij)

theorem IsWindowed.height_ne (h : F.IsWindowed τ₀ b x₀ ρ r) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) {i j : ι}
    (hij : i ≠ j) : F.height (b i).1 (τ₀, (b i).2) ≠ F.height (b j).1 (τ₀, (b j).2) :=
  height_ne_of_isMeeting hτ₀ ⟨(h.point i).trans (h.point j).symm, h.not_sameParam hij⟩

theorem IsNearParam.mono {n : ℕ} {ρ ρ' : ℝ} {z p : Fin n × ℝ} (h : IsNearParam ρ z p)
    (hle : ρ ≤ ρ') : IsNearParam ρ' z p :=
  let ⟨u, hu, hu'⟩ := h
  ⟨u, hu.trans hle, hu'⟩

/-- Near the time the strands of a crossing over the disc are near two branches, in their order. -/
theorem IsWindowed.exists_pos_eventually_crossing [Finite ι] (h : F.IsWindowed τ₀ b x₀ ρ r)
    (himm : ∀ i t, partialParam (F.plane i) (τ₀, t) ≠ 0) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ ρ₁ > 0, ∀ ρ', 0 < ρ' → ρ' ≤ ρ₁ → ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
      ∀ (D : LinkDiagram) (V : D.Drawing (F.link hτ)) c, V.crossingPoint c ∈ roundDisc x₀ r →
        ∃ i j, IsNearParam ρ' (V.strand (c, true)) (b i) ∧
          IsNearParam ρ' (V.strand (c, false)) (b j) ∧ i ≠ j ∧
          F.height (b j).1 (τ₀, (b j).2) < F.height (b i).1 (τ₀, (b i).2) := by
  obtain ⟨ρa, hρa, hnear⟩ := exists_pos_eventually_near himm
    (isClosed_le (by fun_prop) continuous_const : IsClosed (roundDisc x₀ r)) b
    fun p q hpq hK => h.branch p (by_contra fun hx => h.far p q hpq hx hK)
  have hlt : ∀ i j, ∃ ρb > 0, ∀ ρ', 0 < ρ' → ρ' ≤ ρb → ∀ᶠ τ in 𝓝 τ₀,
      ∀ p q : Fin F.numComponents × ℝ, IsNearParam ρ' p (b i) → IsNearParam ρ' q (b j) →
        F.height (b j).1 (τ₀, (b j).2) < F.height (b i).1 (τ₀, (b i).2) →
          F.height q.1 (τ, q.2) < F.height p.1 (τ, p.2) := fun i j => by
    by_cases hh : F.height (b j).1 (τ₀, (b j).2) < F.height (b i).1 (τ₀, (b i).2)
    · obtain ⟨w, hw, hw'⟩ := exists_pos_eventually_height_lt hh
      exact ⟨w, hw, fun ρ' h₁ h₂ => (hw' ρ' h₁ h₂).mono fun τ hτ p q hp hq _ => hτ p q hp hq⟩
    · exact ⟨1, one_pos, fun _ _ _ => .of_forall fun _ _ _ _ _ h' => absurd h' hh⟩
  choose ρb hρb hb using hlt
  have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), w ≤ ρa ∧ ∀ i j, w ≤ ρb i j :=
    ((eventually_le_nhds hρa).and (eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_le_nhds (hρb i j))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ₁, ⟨h₁a, h₁b⟩, hρ₁⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨ρ₁, hρ₁, fun ρ' hρ' hle => ?_⟩
  filter_upwards [hnear ρ' hρ' (hle.trans h₁a),
    eventually_all.2 fun i => eventually_all.2 fun j => hb i j ρ' hρ' (hle.trans (h₁b i j))]
    with τ hn hl hτ D V c hc
  have hV : ∀ β, F.plane (V.strand (c, β)).1 (τ, (V.strand (c, β)).2) = V.crossingPoint c :=
    fun β => (congrFun (link_shadow hτ _) _).symm.trans (V.shadow_strand c β)
  have hhigh : F.height (V.strand (c, false)).1 (τ, (V.strand (c, false)).2) <
      F.height (V.strand (c, true)).1 (τ, (V.strand (c, true)).2) :=
    (link_height_lt_iff hτ _ _).1 (V.higher c)
  obtain ⟨i, j, hi, hj, hns⟩ := hn (V.strand (c, true)) (V.strand (c, false))
    ⟨(hV true).trans (hV false).symm, fun hs => hhigh.ne (height_eq_of_sameParam hs τ)⟩
    ((hV true).symm ▸ hc)
  have hij : i ≠ j := fun e => hns (e ▸ ⟨rfl, 0, by simp⟩)
  refine ⟨i, j, hi, hj, hij, (h.height_ne hτ₀ hij).lt_or_gt.resolve_left fun hgt => ?_⟩
  exact hhigh.not_gt (hl j i _ _ hj hi hgt)

/-- **The crossings over the disc near the time** are reversed as their branches are. -/
theorem IsWindowed.eventually_crossing [Finite ι] (h : F.IsWindowed τ₀ b x₀ ρ r)
    (himm : ∀ i t, partialParam (F.plane i) (τ₀, t) ≠ 0) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    {e : Fin F.numComponents ≃ Fin F'.numComponents} (he : F.IsShadowTwin F' e) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, ∀ (D : LinkDiagram) (V : D.Drawing (F.link hτ)) c,
      V.crossingPoint c ∈ roundDisc x₀ r →
        ∃ i j, IsNearParam ρ (V.strand (c, true)) (b i) ∧
          IsNearParam ρ (V.strand (c, false)) (b j) ∧
          F.height (b j).1 (τ₀, (b j).2) < F.height (b i).1 (τ₀, (b i).2) ∧
          (c ∈ V.reversedCrossings (F'.link hτ) e ↔
            F'.height (e (b i).1) (τ₀, (b i).2) < F'.height (e (b j).1) (τ₀, (b j).2)) := by
  obtain ⟨ρ₁, hρ₁, hcr⟩ := h.exists_pos_eventually_crossing himm hτ₀
  let b' : ι → Fin F'.numComponents × ℝ := fun i => (e (b i).1, (b i).2)
  have hlt : ∀ i j, ∃ ρb > 0, ∀ ρ', 0 < ρ' → ρ' ≤ ρb → ∀ᶠ τ in 𝓝 τ₀,
      ∀ p q : Fin F'.numComponents × ℝ, IsNearParam ρ' p (b' i) → IsNearParam ρ' q (b' j) →
        F'.height (b' j).1 (τ₀, (b' j).2) < F'.height (b' i).1 (τ₀, (b' i).2) →
          F'.height q.1 (τ, q.2) < F'.height p.1 (τ, p.2) := fun i j => by
    by_cases hh : F'.height (b' j).1 (τ₀, (b' j).2) < F'.height (b' i).1 (τ₀, (b' i).2)
    · obtain ⟨w, hw, hw'⟩ := exists_pos_eventually_height_lt (F := F') hh
      exact ⟨w, hw, fun ρ' h₁ h₂ => (hw' ρ' h₁ h₂).mono fun τ hτ p q hp hq _ => hτ p q hp hq⟩
    · exact ⟨1, one_pos, fun _ _ _ => .of_forall fun _ _ _ _ _ h' => absurd h' hh⟩
  choose ρb hρb hb using hlt
  obtain ⟨ρ', ⟨h₁, h₂, h₃⟩, hρ'⟩ := (((eventually_le_nhds hρ₁).and ((eventually_le_nhds h.pos).and
    (eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_le_nhds (hρb i j)))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Ioi 0)).exists
  replace hρ' : 0 < ρ' := hρ'
  filter_upwards [hcr ρ' hρ' h₁,
    eventually_all.2 fun i => eventually_all.2 fun j => hb i j ρ' hρ' (h₃ i j)]
    with τ hc hl hτ D V c hcK
  obtain ⟨i, j, hi, hj, hij, hord⟩ := hc hτ D V c hcK
  refine ⟨i, j, hi.mono h₂, hj.mono h₂, hord, ?_⟩
  have hi' : IsNearParam ρ' (e (V.strand (c, true)).1, (V.strand (c, true)).2) (b' i) := by
    obtain ⟨u, hu, h₁', h₂'⟩ := hi
    exact ⟨u, hu, congrArg e h₁', h₂'⟩
  have hj' : IsNearParam ρ' (e (V.strand (c, false)).1, (V.strand (c, false)).2) (b' j) := by
    obtain ⟨u, hu, h₁', h₂'⟩ := hj
    exact ⟨u, hu, congrArg e h₁', h₂'⟩
  refine (LinkDiagram.Drawing.mem_reversedCrossings V).trans
    ((link_height_lt_iff hτ (_, _) (_, _)).trans ⟨fun hr => ?_, fun hr => hl j i _ _ hj' hi' hr⟩)
  have hne : F'.height (b' i).1 (τ₀, (b' i).2) ≠ F'.height (b' j).1 (τ₀, (b' j).2) :=
    height_ne_of_isMeeting hτ₀ ⟨by
      show F'.plane (e (b i).1) (τ₀, (b i).2) = F'.plane (e (b j).1) (τ₀, (b j).2)
      rw [he, he, h.point, h.point],
      fun hs => h.not_sameParam hij ⟨e.injective hs.1, hs.2⟩⟩
  exact hne.lt_or_gt.resolve_right fun hgt => hr.not_gt (hl i j _ _ hi' hj' hgt)

/-- **Three branches near a triple point.** -/
theorem IsWindowed.eventually_branched {b : Fin 3 → Fin F.numComponents × ℝ}
    (h : F.IsWindowed τ₀ b x₀ ρ r) (himm : ∀ i t, partialParam (F.plane i) (τ₀, t) ≠ 0)
    (hcross : ∀ i j, i ≠ j → F.cross τ₀ (b i) (b j) ≠ 0) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (hord : ∀ i j, i < j → F.height (b j).1 (τ₀, (b j).2) < F.height (b i).1 (τ₀, (b i).2)) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, ∀ (D : LinkDiagram) (V : D.Drawing (F.link hτ)),
      IsBranched hτ V (openRoundDisc x₀ r) b ρ := by
  obtain ⟨ρ₁, hρ₁, hcr⟩ := h.exists_pos_eventually_crossing himm hτ₀
  have hu : ∀ i j, ∃ ρb > 0, ∀ ρ', 0 < ρ' → ρ' ≤ ρb → ∀ᶠ τ in 𝓝 τ₀,
      ∀ p q p' q' : Fin F.numComponents × ℝ, i ≠ j →
      IsNearParam ρ' p (b i) → IsNearParam ρ' q (b j) → IsNearParam ρ' p' (b i) →
      IsNearParam ρ' q' (b j) → F.plane p.1 (τ, p.2) = F.plane q.1 (τ, q.2) →
      F.plane p'.1 (τ, p'.2) = F.plane q'.1 (τ, q'.2) → SameParam p p' := fun i j => by
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun _ _ _ => .of_forall fun _ _ _ _ _ h' => absurd hij h'⟩
    obtain ⟨w, hw, hw'⟩ := exists_pos_eventually_unique (hcross i j hij)
    exact ⟨w, hw, fun ρ' h₁ h₂ => (hw' ρ' h₁ h₂).mono fun τ hτ p q p' q' _ a1 a2 a3 a4 a5 a6 =>
      (hτ p q p' q' a1 a2 a3 a4 a5 a6).1⟩
  choose ρb hρb hb using hu
  obtain ⟨ρ', ⟨h₁, h₂, h₃⟩, hρ'⟩ := (((eventually_le_nhds hρ₁).and ((eventually_le_nhds h.pos).and
    (eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_le_nhds (hρb i j)))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Ioi 0)).exists
  replace hρ' : 0 < ρ' := hρ'
  have hends : ∀ᶠ τ in 𝓝 τ₀, ∀ i, F.plane (b i).1 (τ, (b i).2 - ρ) ∉ roundDisc x₀ r ∧
      F.plane (b i).1 (τ, (b i).2 + ρ) ∉ roundDisc x₀ r :=
    eventually_all.2 fun i =>
      (((F.contDiff_plane _).continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
        |>.eventually ((isClosed_le (by fun_prop) continuous_const : IsClosed (roundDisc x₀ r)
          ).isOpen_compl.mem_nhds (h.ends i).1)).and
      (((F.contDiff_plane _).continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
        |>.eventually ((isClosed_le (by fun_prop) continuous_const : IsClosed (roundDisc x₀ r)
          ).isOpen_compl.mem_nhds (h.ends i).2))
  have hsub : openRoundDisc x₀ r ⊆ roundDisc x₀ r :=
    subset_closure.trans (closure_openRoundDisc_subset _ _)
  filter_upwards [hcr ρ' hρ' h₁,
    eventually_all.2 fun i => eventually_all.2 fun j => hb i j ρ' hρ' (h₃ i j), hends]
    with τ hc hl he hτ D V
  have hex : ∀ c, V.crossingPoint c ∈ openRoundDisc x₀ r → ∃ i j, i < j ∧
      IsNearParam ρ' (V.strand (c, true)) (b i) ∧
      IsNearParam ρ' (V.strand (c, false)) (b j) := fun c hcO => by
    obtain ⟨i, j, hi, hj, hij, hlt⟩ := hc hτ D V c (hsub hcO)
    exact ⟨i, j, hij.lt_or_gt.resolve_right fun hgt => hlt.not_gt (hord j i hgt), hi, hj⟩
  refine ⟨fun i => ⟨fun hm => (he i).1 (hsub hm), fun hm => (he i).2 (hsub hm)⟩,
    fun i j p => h.apart, fun c hcO => ?_, fun c c' hcO hcO' i j hi hj hi' hj' => ?_⟩
  · obtain ⟨i, j, hij, hi, hj⟩ := hex c hcO
    exact ⟨i, j, hij, hi.mono h₂, hj.mono h₂⟩
  obtain ⟨i₁, j₁, hij, a1, a2⟩ := hex c hcO
  obtain ⟨i₂, j₂, -, a3, a4⟩ := hex c' hcO'
  obtain rfl := h.apart (a1.mono h₂) hi
  obtain rfl := h.apart (a2.mono h₂) hj
  obtain rfl := h.apart (a3.mono h₂) hi'
  obtain rfl := h.apart (a4.mono h₂) hj'
  have hV : ∀ d β, F.plane (V.strand (d, β)).1 (τ, (V.strand (d, β)).2) = V.crossingPoint d :=
    fun d β => (congrFun (link_shadow hτ _) _).symm.trans (V.shadow_strand d β)
  have hsame := hl _ _ _ _ _ _ hij.ne a1 a2 a3 a4 ((hV c true).trans (hV c false).symm)
    ((hV c' true).trans (hV c' false).symm)
  exact V.crossingPoint_injective ((hV c true).symm.trans
    ((plane_eq_of_sameParam hsame τ).symm.trans (hV c' true)))

section Triple

variable {e : Fin F.numComponents ≃ Fin F'.numComponents} {a b c : Fin F.numComponents × ℝ}

/-- A parameter of a twin is the image of one of the moving link. -/
private theorem IsShadowTwin.exists_eq (p : Fin F'.numComponents × ℝ) :
    ∃ q : Fin F.numComponents × ℝ, (e q.1, q.2) = p :=
  ⟨(e.symm p.1, p.2), Prod.ext (e.apply_symm_apply _) rfl⟩

/-- A triple point of a twin that orders the branches in another way. -/
theorem IsTripleAt.twin_of_order (h : F.IsTripleAt τ₀ a b c) (he : F.IsShadowTwin F' e)
    {x y z : Fin F.numComponents × ℝ} (hperm : [x, y, z].Perm [a, b, c])
    (hyx : F'.height (e y.1) (τ₀, y.2) < F'.height (e x.1) (τ₀, x.2))
    (hzy : F'.height (e z.1) (τ₀, z.2) < F'.height (e y.1) (τ₀, y.2))
    (hspeed : ¬ ∃ α β γ : ℝ,
      partialTime (F.plane x.1) (τ₀, x.2) + α • partialParam (F.plane x.1) (τ₀, x.2) =
          partialTime (F.plane y.1) (τ₀, y.2) + β • partialParam (F.plane y.1) (τ₀, y.2) ∧
        partialTime (F.plane x.1) (τ₀, x.2) + α • partialParam (F.plane x.1) (τ₀, x.2) =
          partialTime (F.plane z.1) (τ₀, z.2) + γ • partialParam (F.plane z.1) (τ₀, z.2)) :
    F'.IsTripleAt τ₀ (e x.1, x.2) (e y.1, y.2) (e z.1, z.2) := by
  have hpl : ∀ i, F'.plane (e i) = F.plane i := fun i => funext (he i)
  have hsp : ∀ {p q : Fin F.numComponents × ℝ},
      SameParam (e p.1, p.2) (e q.1, q.2) ↔ SameParam p q := fun {p q} =>
    and_congr_left' e.injective.eq_iff
  have hmeet : ∀ p q : Fin F.numComponents × ℝ,
      F'.IsMeeting τ₀ (e p.1, p.2) (e q.1, q.2) ↔ F.IsMeeting τ₀ p q := fun p q => by
    simp only [IsMeeting, hpl, hsp]
  have hx₀ : ∀ p ∈ [x, y, z], F.plane p.1 (τ₀, p.2) = F.plane a.1 (τ₀, a.2) := fun p hp => by
    have := hperm.mem_iff.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl
    exacts [rfl, h.isMeeting_top_middle.1.symm, h.isMeeting_top_bottom.1.symm]
  have hall : ∀ p : Fin F.numComponents × ℝ, F.plane p.1 (τ₀, p.2) = F.plane a.1 (τ₀, a.2) →
      SameParam x p ∨ SameParam y p ∨ SameParam z p := fun p hp => by
    have hmem : ∀ w ∈ [a, b, c], SameParam w p → SameParam x p ∨ SameParam y p ∨ SameParam z p :=
      fun w hw hwp => by
      have := hperm.mem_iff.2 hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl
      exacts [.inl hwp, .inr (.inl hwp), .inr (.inr hwp)]
    by_cases ha : SameParam a p
    · exact hmem a (by simp) ha
    · rcases h.sameParam_of_isMeeting p ⟨hp.symm, ha⟩ with e' | e'
      exacts [hmem b (by simp) e', hmem c (by simp) e']
  have hne : ∀ {p q : Fin F.numComponents × ℝ},
      F'.height (e q.1) (τ₀, q.2) < F'.height (e p.1) (τ₀, p.2) → ¬ SameParam p q :=
    fun {p q} hlt hs => hlt.ne (height_eq_of_sameParam (F := F') (hsp.2 hs) τ₀)
  refine
    { immersed := fun i t => by
        obtain ⟨i, rfl⟩ := e.surjective i
        rw [hpl]
        exact h.immersed i t
      cross_ne := fun p q hpq => by
        obtain ⟨p, rfl⟩ := IsShadowTwin.exists_eq (e := e) p
        obtain ⟨q, rfl⟩ := IsShadowTwin.exists_eq (e := e) q
        simp only [cross, hpl]
        exact h.cross_ne p q ((hmeet p q).1 hpq)
      isMeeting_top_middle := (hmeet x y).2
        ⟨(hx₀ x (by simp)).trans (hx₀ y (by simp)).symm, hne hyx⟩
      isMeeting_top_bottom := (hmeet x z).2
        ⟨(hx₀ x (by simp)).trans (hx₀ z (by simp)).symm, hne (hzy.trans hyx)⟩
      isMeeting_middle_bottom := (hmeet y z).2
        ⟨(hx₀ y (by simp)).trans (hx₀ z (by simp)).symm, hne hzy⟩
      middle_lt_top := hyx
      bottom_lt_middle := hzy
      sameParam := fun p q w hpq hpw hqw => ?_
      sameParam_of_isMeeting := fun q hq => ?_
      speed_ne := by simpa only [hpl] using hspeed }
  · obtain ⟨p, rfl⟩ := IsShadowTwin.exists_eq (e := e) p
    obtain ⟨q, rfl⟩ := IsShadowTwin.exists_eq (e := e) q
    obtain ⟨w, rfl⟩ := IsShadowTwin.exists_eq (e := e) w
    simp only [hsp]
    refine hall p ?_
    rcases h.sameParam p q w ((hmeet p q).1 hpq) ((hmeet p w).1 hpw) (mt hsp.2 hqw) with
      e' | e' | e'
    exacts [plane_eq_of_sameParam e' τ₀,
      (plane_eq_of_sameParam e' τ₀).trans h.isMeeting_top_middle.1.symm,
      (plane_eq_of_sameParam e' τ₀).trans h.isMeeting_top_bottom.1.symm]
  · obtain ⟨q, rfl⟩ := IsShadowTwin.exists_eq (e := e) q
    obtain ⟨hqx, hqn⟩ := (hmeet x q).1 hq
    simp only [hsp]
    exact ((hall q (hqx.symm.trans (hx₀ x (by simp)))).resolve_left hqn)

/-- A triple point of a twin with the two upper branches reversed. -/
theorem IsTripleAt.twin_swap_top (h : F.IsTripleAt τ₀ a b c) (he : F.IsShadowTwin F' e)
    (hab : F'.height (e a.1) (τ₀, a.2) < F'.height (e b.1) (τ₀, b.2))
    (hca : F'.height (e c.1) (τ₀, c.2) < F'.height (e a.1) (τ₀, a.2)) :
    F'.IsTripleAt τ₀ (e b.1, b.2) (e a.1, a.2) (e c.1, c.2) :=
  h.twin_of_order he (List.Perm.swap a b [c]) hab hca fun ⟨α, β, γ, h₁, h₂⟩ =>
    h.speed_ne ⟨β, α, γ, h₁.symm, h₁.symm.trans h₂⟩

/-- A triple point of a twin with the two lower branches reversed. -/
theorem IsTripleAt.twin_swap_bottom (h : F.IsTripleAt τ₀ a b c) (he : F.IsShadowTwin F' e)
    (hca : F'.height (e c.1) (τ₀, c.2) < F'.height (e a.1) (τ₀, a.2))
    (hbc : F'.height (e b.1) (τ₀, b.2) < F'.height (e c.1) (τ₀, c.2)) :
    F'.IsTripleAt τ₀ (e a.1, a.2) (e c.1, c.2) (e b.1, b.2) :=
  h.twin_of_order he ((List.Perm.swap b c []).cons a) hca hbc fun ⟨α, β, γ, h₁, h₂⟩ =>
    h.speed_ne ⟨α, γ, β, h₂, h₁⟩

end Triple

end CurveFamily

namespace LinkCobordism

variable {A B : Link} {T : LinkCobordism A B} {F : CurveFamily} {s s' : ℝ} {O : Set (ℝ × ℝ)}

/-- Times that agree off a set make a local isotopy piece. -/
theorem isLocalIsotopyPiece_of_agreesOff
    (hT : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ (F.link hτ)) (hss : s ≤ s')
    (hsub : Icc s s' ⊆ Icc (0 : ℝ) 1) (h : ∀ τ ∈ Icc s s', F.AgreesOff O τ s)
    (hout : ∀ i, ∃ u, F.plane i (s, u) ∉ closure O) :
    T.IsLocalIsotopyPiece s s' (F.link (hsub (left_mem_Icc.2 hss)))
      (F.link (hsub (right_mem_Icc.2 hss))) O := by
  refine ⟨fun i => ?_, sweepOfPart hT hss hsub, fun τ hτ => ?_⟩
  · obtain ⟨u, hu⟩ := hout i
    exact ⟨u, (congrFun (CurveFamily.link_shadow (hsub (left_mem_Icc.2 hss)) i) u).symm ▸ hu⟩
  · refine CurveFamily.AgreesOff.image_eq ?_ (hsub (projIcc s s' hss τ).2)
      (hsub (left_mem_Icc.2 hss))
    rw [projIcc_of_mem hss hτ]
    exact h τ hτ

end LinkCobordism

end Canon

end
