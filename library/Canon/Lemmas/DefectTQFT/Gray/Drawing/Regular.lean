/-
Regular pictures.
-/
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Stack
import Canon.Lemmas.DefectTQFT.Gray.Engine.MarkVolume
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Regular pictures

A point of a picture is a turn when nearby its stratum does not cover, projected to the plane of
the last two coordinates for a surface and to the last axis for a line, a neighbourhood of its
image. A marked set is regular when surfaces meet each line parallel to the first axis in finitely
many points, lines each plane of constant height in finitely many, creases are turns and the marks
are steady inside strata off the creases; it is bent when lines may also change their sign at
turns in the interior, as at the top of an arch. Both are tame, as no turn lies inside a tuple
whose value does not vanish. Regularity passes to pictures glued along open sets, or along closed
sets on whose common creases the picture turns, and to reparametrised ones, and stacks of surfaces
at continuous heights are regular away from the places where two of them meet.

## Main definitions and results

* `DefectTQFT.IsDrawingTurn`, `DefectTQFT.IsDrawingTurn.transfer`, `DefectTQFT.IsDrawingTurn.comp`,
  `DefectTQFT.isTurn_of_side`.
* `DefectTQFT.IsRegularPicture`, `DefectTQFT.IsRegularPicture.union`,
  `DefectTQFT.IsRegularPicture.union_of_isOpen`, `DefectTQFT.IsRegularPicture.comp`,
  `DefectTQFT.IsRegularPicture.insertPoint`, `DefectTQFT.isRegularPicture_stack`.
* `DefectTQFT.IsBentPicture`, `DefectTQFT.IsBentPicture.union`, `DefectTQFT.IsBentPicture.isTame`.
-/

noncomputable section

open Set Filter Topology

namespace DefectTQFT

universe u

variable {L : Fin 4 → Type u}

/-- The surface or line through `q` turns back at `q`: nearby its projection to the plane of the
last two coordinates, or to the last axis, misses points arbitrarily close to that of `q`. -/
def IsDrawingTurn (X : Set (Fin 3 → ℝ)) (μ : (Fin 3 → ℝ) → Mark L) (q : Fin 3 → ℝ) : Prop :=
  ∃ U ∈ 𝓝 q,
    ((μ q).stratum.1 = 2 ∧
        (fun r => (r 1, r 2)) '' {r | r ∈ U ∩ X ∧ (μ r).stratum = (μ q).stratum} ∉ 𝓝 (q 1, q 2)) ∨
      ((μ q).stratum.1 = 1 ∧
        (fun r => r 2) '' {r | r ∈ U ∩ X ∧ (μ r).stratum = (μ q).stratum} ∉ 𝓝 (q 2))

/-- A turn stays a turn when nearby the stratum has no further points. -/
theorem IsDrawingTurn.transfer {X Y : Set (Fin 3 → ℝ)} {μ ν : (Fin 3 → ℝ) → Mark L} {q : Fin 3 → ℝ}
    (h : IsDrawingTurn X μ q) (he : (ν q).stratum = (μ q).stratum)
    (hev : ∀ᶠ r in 𝓝 q, r ∈ Y → (ν r).stratum = (μ q).stratum →
      r ∈ X ∧ (μ r).stratum = (μ q).stratum) : IsDrawingTurn Y ν q := by
  obtain ⟨U, hU, h⟩ := h
  refine ⟨U ∩ _, inter_mem hU hev, ?_⟩
  rw [he]
  have key : ∀ {β : Type} [TopologicalSpace β] (π : (Fin 3 → ℝ) → β),
      π '' {r | r ∈ U ∩ X ∧ (μ r).stratum = (μ q).stratum} ∉ 𝓝 (π q) →
        π '' {r | r ∈ (U ∩ {r | r ∈ Y → (ν r).stratum = (μ q).stratum →
          r ∈ X ∧ (μ r).stratum = (μ q).stratum}) ∩ Y ∧ (ν r).stratum = (μ q).stratum} ∉ 𝓝 (π q) :=
    fun π hn hn' => hn (mem_of_superset hn' (image_mono fun r hr =>
      ⟨⟨hr.1.1.1, (hr.1.1.2 hr.1.2 hr.2).1⟩, (hr.1.1.2 hr.1.2 hr.2).2⟩))
  exact h.imp (fun h => ⟨h.1, key (fun r => (r 1, r 2)) h.2⟩)
    fun h => ⟨h.1, key (fun r => r 2) h.2⟩

/-- A turn is pulled back to a turn by a map that, near it, acts on the last two coordinates and
on the last one by maps with continuous right inverses. -/
theorem IsDrawingTurn.comp {S T : Set (Fin 3 → ℝ)} {ν : (Fin 3 → ℝ) → Mark L}
    {h : (Fin 3 → ℝ) → Fin 3 → ℝ} {q : Fin 3 → ℝ} (ht : IsDrawingTurn T ν (h q)) (hc : Continuous h)
    (hm : MapsTo h S T) {g : ℝ × ℝ → ℝ × ℝ} (hg : ContinuousAt g (h q 1, h q 2))
    (hg0 : g (h q 1, h q 2) = (q 1, q 2))
    (hg12 : ∀ r ∈ S, ∀ w, g w = (r 1, r 2) → (h r 1, h r 2) = w)
    (hg2 : ∀ r ∈ S, ∀ z, (g (h q 1, z)).2 = r 2 → h r 2 = z) :
    IsDrawingTurn S (fun r => ν (h r)) q := by
  obtain ⟨U, hU, ht⟩ := ht
  refine ⟨h ⁻¹' U, hc.continuousAt hU, ht.imp (fun ht => ⟨ht.1, fun hn => ht.2 ?_⟩)
    fun ht => ⟨ht.1, fun hn => ht.2 ?_⟩⟩
  · refine mem_of_superset (hg.preimage_mem_nhds (hg0.symm ▸ hn)) ?_
    rintro w ⟨r, ⟨⟨hrU, hrS⟩, hr⟩, e⟩
    exact ⟨h r, ⟨⟨hrU, hm hrS⟩, hr⟩, hg12 r hrS w e.symm⟩
  · have hg' : Tendsto (fun z => (g (h q 1, z)).2) (𝓝 (h q 2)) (𝓝 (q 2)) := by
      have := (hg.comp (x := h q 2) (f := fun z => (h q 1, z)) (by fun_prop)).snd.tendsto
      simpa [hg0] using this
    refine mem_of_superset (hg' hn) ?_
    rintro z ⟨r, ⟨⟨hrU, hrS⟩, hr⟩, e⟩
    exact ⟨h r, ⟨⟨hrU, hm hrS⟩, hr⟩, hg2 r hrS z e.symm⟩

/-- A surface that nearby lies on one side of a point in the middle coordinate turns there. -/
theorem isTurn_of_side {X : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark L} {q : Fin 3 → ℝ}
    (h2 : (μ q).stratum.1 = 2) {σ : ℝ} (hσ : σ ≠ 0)
    (hside : ∀ᶠ r in 𝓝 q, r ∈ X → (μ r).stratum = (μ q).stratum → 0 ≤ σ * (r 1 - q 1)) :
    IsDrawingTurn X μ q := by
  refine ⟨_, hside, .inl ⟨h2, fun hn => ?_⟩⟩
  have ht : Tendsto (fun a : ℝ => (q 1 - a * σ, q 2)) (𝓝[>] 0) (𝓝 (q 1, q 2)) :=
    ((by fun_prop : Continuous fun a : ℝ => (q 1 - a * σ, q 2)).tendsto' 0 _
      (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨a, ha, ha0⟩ := ((ht.eventually_mem hn).and self_mem_nhdsWithin).exists
  obtain ⟨r, ⟨⟨hrU, hrX⟩, hr⟩, e⟩ := ha
  simp only [Prod.mk.injEq] at e
  have hpos := mul_pos (show (0 : ℝ) < a from ha0) (mul_self_pos.2 hσ)
  have := hrU hrX hr
  rw [e.1] at this
  nlinarith

/-- The marks are steady off the creases, creases are turns, surfaces and lines are transversal
to the first axis and to the horizontal planes, and there are no points. -/
structure IsRegularPicture (μ : (Fin 3 → ℝ) → Mark L) (X : Set (Fin 3 → ℝ)) : Prop where
  steady : IsSteady X μ
  folded : ∀ q ∈ X, ∀ x, μ q = .crease x → IsDrawingTurn X μ q
  finite_surface : ∀ y z, {q ∈ X | q 1 = y ∧ q 2 = z ∧ (μ q).stratum.1 = 2}.Finite
  finite_line : ∀ z, {q ∈ X | q 2 = z ∧ (μ q).stratum.1 = 1}.Finite
  ne_point : ∀ q ∈ X, (μ q).stratum.1 ≠ 0

/-- As a regular picture, except that at a turn in the interior a line may change its sign. -/
structure IsBentPicture (μ : (Fin 3 → ℝ) → Mark L) (X : Set (Fin 3 → ℝ)) : Prop where
  steady : ∀ q ∈ X, (∀ x, μ q ≠ .crease x) →
    ((μ q).stratum.1 = 1 ∧ X ∈ 𝓝 q ∧ IsDrawingTurn X μ q) ∨
      ∀ᶠ r in 𝓝[X] q, (μ r).stratum = (μ q).stratum → μ r = μ q
  folded : ∀ q ∈ X, ∀ x, μ q = .crease x → IsDrawingTurn X μ q
  finite_surface : ∀ y z, {q ∈ X | q 1 = y ∧ q 2 = z ∧ (μ q).stratum.1 = 2}.Finite
  finite_line : ∀ z, {q ∈ X | q 2 = z ∧ (μ q).stratum.1 = 1}.Finite
  ne_point : ∀ q ∈ X, (μ q).stratum.1 ≠ 0

/-- A regular picture is bent. -/
theorem IsRegularPicture.isBent {μ : (Fin 3 → ℝ) → Mark L} {X : Set (Fin 3 → ℝ)}
    (h : IsRegularPicture μ X) : IsBentPicture μ X where
  steady q hq hc := .inr (h.steady q hq hc)
  folded := h.folded
  finite_surface := h.finite_surface
  finite_line := h.finite_line
  ne_point := h.ne_point

namespace IsRegularPicture

variable {μ ν : (Fin 3 → ℝ) → Mark L} {S T : Set (Fin 3 → ℝ)}

/-- A part of a regular picture is regular. -/
theorem mono (h : IsRegularPicture μ T) (hST : S ⊆ T) : IsRegularPicture μ S where
  steady q hq hc := (h.steady q (hST hq) hc).filter_mono (nhdsWithin_mono q hST)
  folded q hq x hx := (h.folded q (hST hq) x hx).transfer rfl
    (.of_forall fun _ hr e => ⟨hST hr, e⟩)
  finite_surface y z := (h.finite_surface y z).subset fun _ hq => ⟨hST hq.1, hq.2⟩
  finite_line z := (h.finite_line z).subset fun _ hq => ⟨hST hq.1, hq.2⟩
  ne_point q hq := h.ne_point q (hST hq)

/-- Only the marks on the set matter. -/
theorem congr (h : IsRegularPicture ν S) (e : EqOn μ ν S) : IsRegularPicture μ S where
  steady q hq hc := by
    filter_upwards [h.steady q hq fun x => e hq ▸ hc x, self_mem_nhdsWithin] with r hr hrS
    rwa [e hrS, e hq]
  folded q hq x hx := (h.folded q hq x (e hq ▸ hx)).transfer (by rw [e hq])
    (.of_forall fun r hr hs => ⟨hr, by rwa [e hr] at hs⟩)
  finite_surface y z := (h.finite_surface y z).subset
    fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, e hq.1 ▸ hq.2.2.2⟩
  finite_line z := (h.finite_line z).subset fun q hq => ⟨hq.1, hq.2.1, e hq.1 ▸ hq.2.2⟩
  ne_point q hq := e hq ▸ h.ne_point q hq

/-- Regular pictures glue along open sets. -/
theorem union_of_isOpen {U V : Set (Fin 3 → ℝ)} (hU : IsRegularPicture μ (S ∩ U))
    (hV : IsRegularPicture μ (S ∩ V)) (oU : IsOpen U) (oV : IsOpen V) (hS : S ⊆ U ∪ V) :
    IsRegularPicture μ S where
  steady q hq hc := by
    have key : ∀ {W : Set (Fin 3 → ℝ)}, IsOpen W → q ∈ W → IsRegularPicture μ (S ∩ W) →
        ∀ᶠ r in 𝓝[S] q, (μ r).stratum = (μ q).stratum → μ r = μ q := fun {W} oW hqW hW =>
      (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (oW.mem_nhds hqW))).symm ▸
        hW.steady q ⟨hq, hqW⟩ hc
    exact (hS hq).elim (fun h => key oU h hU) fun h => key oV h hV
  folded q hq x hx := by
    have key : ∀ {W : Set (Fin 3 → ℝ)}, IsOpen W → q ∈ W → IsRegularPicture μ (S ∩ W) →
        IsDrawingTurn S μ q := fun {W} oW hqW hW => (hW.folded q ⟨hq, hqW⟩ x hx).transfer rfl (by
      filter_upwards [oW.mem_nhds hqW] with r hrW hr e using ⟨⟨hr, hrW⟩, e⟩)
    exact (hS hq).elim (fun h => key oU h hU) fun h => key oV h hV
  finite_surface y z := ((hU.finite_surface y z).union (hV.finite_surface y z)).subset
    fun q hq => (hS hq.1).elim (fun h => .inl ⟨⟨hq.1, h⟩, hq.2⟩) fun h => .inr ⟨⟨hq.1, h⟩, hq.2⟩
  finite_line z := ((hU.finite_line z).union (hV.finite_line z)).subset
    fun q hq => (hS hq.1).elim (fun h => .inl ⟨⟨hq.1, h⟩, hq.2⟩) fun h => .inr ⟨⟨hq.1, h⟩, hq.2⟩
  ne_point q hq := (hS hq).elim (fun h => hU.ne_point q ⟨hq, h⟩) fun h => hV.ne_point q ⟨hq, h⟩

/-- Regular pictures glue along closed sets on whose common creases the union turns. -/
theorem union (hS : IsRegularPicture μ S) (hT : IsRegularPicture μ T) (cS : IsClosed S)
    (cT : IsClosed T) (hjoint : ∀ q ∈ S ∩ T, ∀ x, μ q = .crease x → IsDrawingTurn (S ∪ T) μ q) :
    IsRegularPicture μ (S ∪ T) where
  steady q _ hc := by
    have key : ∀ {U : Set (Fin 3 → ℝ)}, IsClosed U → IsRegularPicture μ U →
        ∀ᶠ r in 𝓝 q, r ∈ U → (μ r).stratum = (μ q).stratum → μ r = μ q := fun {U} cU hU => by
      by_cases hq : q ∈ U
      · exact eventually_nhdsWithin_iff.1 (hU.steady q hq hc)
      · exact (cU.isOpen_compl.eventually_mem hq).mono fun r hr hrU => absurd hrU hr
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [key cS hS, key cT hT] with r h₁ h₂ hr
    exact hr.elim h₁ h₂
  folded q hq x hx := by
    by_cases hqS : q ∈ S
    · by_cases hqT : q ∈ T
      · exact hjoint q ⟨hqS, hqT⟩ x hx
      refine (hS.folded q hqS x hx).transfer rfl ?_
      filter_upwards [cT.isOpen_compl.mem_nhds hqT] with r hrT hr e
      exact ⟨hr.resolve_right hrT, e⟩
    · refine (hT.folded q (hq.resolve_left hqS) x hx).transfer rfl ?_
      filter_upwards [cS.isOpen_compl.mem_nhds hqS] with r hrS hr e
      exact ⟨hr.resolve_left hrS, e⟩
  finite_surface y z := ((hS.finite_surface y z).union (hT.finite_surface y z)).subset
    fun q hq => hq.1.elim (fun h => .inl ⟨h, hq.2⟩) fun h => .inr ⟨h, hq.2⟩
  finite_line z := ((hS.finite_line z).union (hT.finite_line z)).subset
    fun q hq => hq.1.elim (fun h => .inl ⟨h, hq.2⟩) fun h => .inr ⟨h, hq.2⟩
  ne_point q hq := hq.elim (hS.ne_point q) (hT.ne_point q)

/-- A reparametrisation which is injective along the first axis on surfaces and on horizontal
planes on lines, and pulls turning creases back to turns, keeps regularity. -/
theorem comp {h : (Fin 3 → ℝ) → Fin 3 → ℝ} (hν : IsRegularPicture ν T) (hc : Continuous h)
    (hm : MapsTo h S T)
    (hlev : ∀ q ∈ S, ∀ r ∈ S, q 2 = r 2 → h q 2 = h r 2)
    (hfib : ∀ q ∈ S, ∀ r ∈ S, q 1 = r 1 → q 2 = r 2 →
      h q 1 = h r 1 ∧ (h q 0 = h r 0 → q 0 = r 0))
    (hline : ∀ q ∈ S, ∀ r ∈ S, q 2 = r 2 → (ν (h q)).stratum.1 = 1 → h q = h r → q = r)
    (hturn : ∀ q ∈ S, ∀ x, ν (h q) = .crease x → IsDrawingTurn T ν (h q) →
      IsDrawingTurn S (fun r => ν (h r)) q) :
    IsRegularPicture (fun q => ν (h q)) S where
  steady q hq hc' :=
    ((hc.tendsto q).inf (tendsto_principal_principal.2 hm)).eventually
      (hν.steady (h q) (hm hq) hc')
  folded q hq x hx := hturn q hq x hx (hν.folded (h q) (hm hq) x hx)
  finite_surface y z := by
    rcases eq_empty_or_nonempty {q ∈ S | q 1 = y ∧ q 2 = z ∧ (ν (h q)).stratum.1 = 2} with
      he | ⟨q₀, hq₀, e₁, e₂, -⟩
    · simp [he]
    refine Finite.of_finite_image (f := h) (((hν.finite_surface (h q₀ 1) (h q₀ 2))).subset ?_) ?_
    · rintro _ ⟨q, ⟨hq, h₁, h₂, h₃⟩, rfl⟩
      exact ⟨hm hq, (hfib q hq q₀ hq₀ (h₁.trans e₁.symm) (h₂.trans e₂.symm)).1,
        hlev q hq q₀ hq₀ (h₂.trans e₂.symm), h₃⟩
    · intro q hq r hr e
      have h0 := (hfib q hq.1 r hr.1 (hq.2.1.trans hr.2.1.symm)
        (hq.2.2.1.trans hr.2.2.1.symm)).2 (congrFun e 0)
      funext i
      fin_cases i
      exacts [h0, hq.2.1.trans hr.2.1.symm, hq.2.2.1.trans hr.2.2.1.symm]
  finite_line z := by
    rcases eq_empty_or_nonempty {q ∈ S | q 2 = z ∧ (ν (h q)).stratum.1 = 1} with
      he | ⟨q₀, hq₀, e₂, -⟩
    · simp [he]
    refine Finite.of_finite_image (f := h) ((hν.finite_line (h q₀ 2)).subset ?_) ?_
    · rintro _ ⟨q, ⟨hq, h₂, h₃⟩, rfl⟩
      exact ⟨hm hq, hlev q hq q₀ hq₀ (h₂.trans e₂.symm), h₃⟩
    · exact fun q hq r hr e => hline q hq.1 r hr.1 (hq.2.1.trans hr.2.1.symm) hq.2.2 e
  ne_point q hq := hν.ne_point (h q) (hm hq)

/-- One bulk is regular. -/
theorem bulk (u : L 3) (S : Set (Fin 3 → ℝ)) : IsRegularPicture (fun _ => .bulk u) S where
  steady _ _ _ := .of_forall fun _ _ => rfl
  folded _ _ _ h := nomatch h
  finite_surface _ _ := finite_empty.subset fun _ h => absurd h.2.2.2 (by decide : (3 : Fin 4) ≠ 2)
  finite_line _ := finite_empty.subset fun _ h => absurd h.2.2 (by decide : (3 : Fin 4) ≠ 1)
  ne_point _ _ := (by decide : (3 : Fin 4) ≠ 0)

/-- A point of the square times the last axis, drawn as a line or as a crease, put into a picture
without lines and creases that is regular away from it. At a crease the surface of the picture
lies on one side in the middle coordinate. -/
theorem insertPoint {g : Mark L} (x₀ y₀ : ℝ)
    (hg : g.stratum.1 = 1 ∨ ∃ x, g = .crease x ∧ ∃ σ : ℝ, σ ≠ 0 ∧
      ∀ q : Fin 3 → ℝ, q 1 = y₀ → q 0 = x₀ → ∀ᶠ r in 𝓝 q,
        r ∈ S → (ν r).stratum.1 = 2 → 0 ≤ σ * (r 1 - y₀))
    (hν : IsRegularPicture ν {q | q ∈ S ∧ ¬(q 1 = y₀ ∧ q 0 = x₀)})
    (hno : ∀ q, (ν q).stratum.1 ≠ 1) (hnc : ∀ q x, ν q ≠ .crease x) :
    IsRegularPicture (fun q => if q 1 = y₀ ∧ q 0 = x₀ then g else ν q) S where
  steady q hq hc := by
    by_cases hqs : q 1 = y₀ ∧ q 0 = x₀
    · rcases hg with hg | ⟨x, rfl, -⟩
      · refine .of_forall fun r e => ?_
        simp only [if_pos hqs] at e ⊢
        by_cases hrs : r 1 = y₀ ∧ r 0 = x₀
        · rw [if_pos hrs]
        · rw [if_neg hrs] at e
          exact absurd ((congrArg Sigma.fst e).trans hg) (hno r)
      · exact absurd (if_pos hqs) (hc x)
    · have hopen : IsOpen {r : Fin 3 → ℝ | ¬(r 1 = y₀ ∧ r 0 = x₀)} :=
        ((isClosed_eq (continuous_apply 1) continuous_const).inter
          (isClosed_eq (continuous_apply 0) continuous_const)).isOpen_compl
      filter_upwards [eventually_nhdsWithin_iff.2 <|
          (eventually_nhdsWithin_iff.1 (hν.steady q ⟨hq, hqs⟩ (hnc q))).and
            (hopen.eventually_mem hqs) |>.mono fun r hr (hrS : r ∈ S) => And.intro
              (hr.1 ⟨hrS, hr.2⟩) hr.2] with r hr
      simpa only [if_neg hqs, if_neg (show ¬(r 1 = y₀ ∧ r 0 = x₀) from hr.2)] using hr.1
  folded q _ x hx := by
    by_cases hqs : q 1 = y₀ ∧ q 0 = x₀
    swap
    · rw [if_neg hqs] at hx
      exact absurd hx (hnc q x)
    rw [if_pos hqs] at hx
    subst hx
    rcases hg with hg | ⟨x', -, σ, hσ, hside⟩
    · exact absurd hg (by decide : (2 : Fin 4) ≠ 1)
    refine isTurn_of_side (by simp only [if_pos hqs]; rfl) hσ ?_
    filter_upwards [hside q hqs.1 hqs.2] with r hr hrS e
    simp only [if_pos hqs] at e
    rw [hqs.1]
    by_cases hrs : r 1 = y₀ ∧ r 0 = x₀
    · simp [hrs.1]
    · simp only [if_neg hrs] at e
      exact hr hrS (congrArg Sigma.fst e)
  finite_surface y z := ((hν.finite_surface y z).insert ![x₀, y₀, z]).subset
    fun q ⟨hq, h₁, h₂, h₃⟩ => by
      split_ifs at h₃ with h
      · left
        funext i
        fin_cases i
        exacts [h.2, h.1, h₂]
      · exact .inr ⟨⟨hq, h⟩, h₁, h₂, h₃⟩
  finite_line z := (finite_singleton ![x₀, y₀, z]).subset fun q ⟨_, h₂, h₃⟩ => by
    split_ifs at h₃ with h
    · funext i
      fin_cases i
      exacts [h.2, h.1, h₂]
    · exact absurd h₃ (hno q)
  ne_point q hq := by
    split_ifs with h
    · rcases hg with hg | ⟨x, rfl, -⟩
      · rw [hg]; decide
      · simp [Mark.stratum]
    · exact hν.ne_point q ⟨hq, h⟩

end IsRegularPicture

/-- A stack of surfaces shows only surfaces and bulks. -/
theorem stackMark_cases {s t : L 2 → L 3} (a : L 3) (l : List ((L 2 × ℤˣ) × ℝ)) (x : ℝ) :
    (∃ p ∈ l, p.2 = x ∧ stackMark s t a l x = .surface p.1) ∨
      ∃ u, stackMark s t a l x = .bulk u := by
  cases e : l.find? fun p => decide (p.2 = x) with
  | none => exact .inr ⟨_, by simp only [stackMark, e]; rfl⟩
  | some p =>
    exact .inl ⟨p, List.mem_of_find?_eq_some e, by simpa using List.find?_some e,
      by simp [stackMark, e]⟩

/-- A stack shows no line. -/
theorem stratum_stackMark_ne_one {s t : L 2 → L 3} (a : L 3) (l : List ((L 2 × ℤˣ) × ℝ))
    (x : ℝ) : (stackMark s t a l x).stratum.1 ≠ 1 := by
  rcases stackMark_cases (s := s) (t := t) a l x with ⟨p, -, -, e⟩ | ⟨u, e⟩ <;> rw [e]
  exacts [(by decide : (2 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 1)]

/-- A stack shows no crease. -/
theorem stackMark_ne_crease {s t : L 2 → L 3} (a : L 3) (l : List ((L 2 × ℤˣ) × ℝ)) (x : ℝ)
    (y : L 2) : stackMark s t a l x ≠ .crease y := fun h => by
  rcases stackMark_cases (s := s) (t := t) a l x with ⟨p, -, -, e⟩ | ⟨u, e⟩ <;> rw [e] at h <;>
    cases h

/-- Stacks at continuous heights are regular where no two surfaces meet. -/
theorem isRegularPicture_stack {s t : L 2 → L 3} (a : L 3) (l : List (L 2 × ℤˣ))
    {h : ℕ → ℝ → ℝ} (hc : ∀ j, Continuous (h j)) {S : Set (Fin 3 → ℝ)}
    (hinj : ∀ q ∈ S, ∀ i j, i < l.length → j < l.length → h i (q 1) = q 0 → h j (q 1) = q 0 →
      i = j) :
    IsRegularPicture (fun q => stackMark s t a (placed l fun j => h j (q 1)) (q 0)) S where
  steady q hq _ := by
    have hev : ∀ᶠ r in 𝓝 q, ∀ j < l.length, h j (r 1) = r 0 → h j (q 1) = q 0 := by
      refine (eventually_all_finite (finite_Iio l.length)).2 fun j _ => ?_
      by_cases e : h j (q 1) = q 0
      · exact .of_forall fun _ _ => e
      · exact ((isOpen_ne_fun ((hc j).comp (continuous_apply 1))
          (continuous_apply 0)).eventually_mem
            (show (h j ∘ fun r : Fin 3 → ℝ => r 1) q ≠ q 0 from e)).mono fun r hr h' =>
            absurd h' hr
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with r hr e
    rcases stackMark_cases (s := s) (t := t) a (placed l fun j => h j (q 1)) (q 0) with
      ⟨p, hp, hpx, eq⟩ | ⟨u, eq⟩ <;>
      rcases stackMark_cases (s := s) (t := t) a (placed l fun j => h j (r 1)) (r 0) with
        ⟨p', hp', hpx', eq'⟩ | ⟨u', eq'⟩ <;> rw [eq, eq'] at e ⊢
    · simp only [placed, List.mem_map] at hp hp'
      obtain ⟨⟨y, i⟩, hi, rfl⟩ := hp
      obtain ⟨⟨y', i'⟩, hi', rfl⟩ := hp'
      obtain ⟨hil, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hi)
      obtain ⟨hil', rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hi')
      obtain rfl := hinj q hq i' i hil' hil (hr i' hil' hpx') hpx
      rfl
    · exact absurd (congrArg Sigma.fst e) (by decide : (3 : Fin 4) ≠ 2)
    · exact absurd (congrArg Sigma.fst e) (by decide : (2 : Fin 4) ≠ 3)
    · simp only [Mark.stratum, Sigma.mk.injEq, heq_eq_eq, true_and] at e
      rw [e]
  folded _ _ x e := absurd e (stackMark_ne_crease a _ _ x)
  finite_surface y z := by
    refine ((finite_Iio l.length).image fun j => (![h j y, y, z] : Fin 3 → ℝ)).subset ?_
    rintro q ⟨-, rfl, rfl, h₃⟩
    rcases stackMark_cases (s := s) (t := t) a (placed l fun j => h j (q 1)) (q 0) with
      ⟨p, hp, hpx, -⟩ | ⟨u, e'⟩
    · obtain ⟨j, hj, e⟩ := exists_index_of_mem_placed hp
      exact ⟨j, hj, by funext i; fin_cases i <;> simp [← hpx, e]⟩
    · exact absurd ((congrArg (fun μ => μ.stratum.1) e').symm.trans h₃)
        (by decide : (3 : Fin 4) ≠ 2)
  finite_line _ := finite_empty.subset fun _ hq => stratum_stackMark_ne_one a _ _ hq.2.2
  ne_point q _ := by
    rcases stackMark_cases (s := s) (t := t) a (placed l fun j => h j (q 1)) (q 0) with
      ⟨p, -, -, e⟩ | ⟨u, e⟩ <;> rw [e] <;> simp [Mark.stratum]

variable {μ : (Fin 3 → ℝ) → Mark L} {X : Set (Fin 3 → ℝ)}

/-- A triangle inside a surface that projects nondegenerately to the plane of the last two
coordinates contains no turn. -/
theorem not_isTurn_of_det_ne {x : L 2} {q : Fin 3 → Fin 3 → ℝ}
    (hq : ∀ w ∈ stdSimplex ℝ (Fin 3), (∀ a, 0 < w a) →
      ∑ a, w a • q a ∈ X ∧ (μ (∑ a, w a • q a)).stratum = ⟨2, x⟩)
    (hd : (q 1 2 - q 0 2) * (q 2 1 - q 0 1) - (q 1 1 - q 0 1) * (q 2 2 - q 0 2) ≠ 0)
    {w : Fin 3 → ℝ} (hw : w ∈ stdSimplex ℝ (Fin 3)) (h0 : ∀ a, 0 < w a) :
    ¬IsDrawingTurn X μ (∑ a, w a • q a) := fun ht => by
  set p : Fin 3 → ℝ := ∑ a, w a • q a with hp
  have hσ : (μ p).stratum = ⟨2, x⟩ := (hq w hw h0).2
  obtain ⟨U, hU, ⟨-, hn⟩ | ⟨h1, -⟩⟩ := ht
  swap
  · rw [hσ] at h1
    exact absurd h1 (by decide : (2 : Fin 4) ≠ 1)
  rw [hσ] at hn
  -- the weights at which the triangle passes over a point of the plane
  set d : ℝ := (q 1 2 - q 0 2) * (q 2 1 - q 0 1) - (q 1 1 - q 0 1) * (q 2 2 - q 0 2) with hd'
  set α : ℝ × ℝ → ℝ := fun z =>
    ((z.2 - p 2) * (q 2 1 - q 0 1) - (z.1 - p 1) * (q 2 2 - q 0 2)) / d with hα
  set β : ℝ × ℝ → ℝ := fun z =>
    ((z.1 - p 1) * (q 1 2 - q 0 2) - (z.2 - p 2) * (q 1 1 - q 0 1)) / d with hβ
  set W : ℝ × ℝ → Fin 3 → ℝ := fun z => ![w 0 - α z - β z, w 1 + α z, w 2 + β z] with hW
  have hWc : Continuous W := continuous_pi fun i => by
    fin_cases i <;> simp [hW, hα, hβ] <;> fun_prop
  have hW₀ : W (p 1, p 2) = w := by funext i; fin_cases i <;> simp [hW, hα, hβ]
  have hsum : ∀ z, ∑ a, W z a = 1 := fun z => by
    simp only [Fin.sum_univ_three, hW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [hw.2, Fin.sum_univ_three w]
  have hproj : ∀ z, ((∑ a, W z a • q a) 1, (∑ a, W z a • q a) 2) = z := fun z => by
    simp only [Fin.sum_univ_three, hW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hα, hβ, hp]
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> rw [hd'] <;> ring
  refine hn (mem_of_superset (inter_mem ?_ ?_) fun z hz => ⟨∑ a, W z a • q a,
    ⟨⟨hz.2, (hq (W z) ⟨fun a => (hz.1 a).le, hsum z⟩ hz.1).1⟩,
      (hq (W z) ⟨fun a => (hz.1 a).le, hsum z⟩ hz.1).2⟩, hproj z⟩)
  · exact eventually_all.2 fun a => (((continuous_apply a).comp hWc).tendsto' _ (w a)
      (congrFun hW₀ a)).eventually_const_lt (h0 a)
  · refine (Continuous.tendsto' (by fun_prop) _ p ?_) hU
    rw [hW₀]

/-- A segment inside a line that is not horizontal contains no turn. -/
theorem not_isTurn_of_level_ne {Y : L 1} {q : Fin 2 → Fin 3 → ℝ}
    (hq : ∀ w ∈ stdSimplex ℝ (Fin 2), (∀ a, 0 < w a) →
      ∑ a, w a • q a ∈ X ∧ (μ (∑ a, w a • q a)).stratum = ⟨1, Y⟩)
    (hd : q 1 2 - q 0 2 ≠ 0)
    {w : Fin 2 → ℝ} (hw : w ∈ stdSimplex ℝ (Fin 2)) (h0 : ∀ a, 0 < w a) :
    ¬IsDrawingTurn X μ (∑ a, w a • q a) := fun ht => by
  set p : Fin 3 → ℝ := ∑ a, w a • q a with hp
  have hσ : (μ p).stratum = ⟨1, Y⟩ := (hq w hw h0).2
  obtain ⟨U, hU, ⟨h2, -⟩ | ⟨-, hn⟩⟩ := ht
  · rw [hσ] at h2
    exact absurd h2 (by decide : (1 : Fin 4) ≠ 2)
  rw [hσ] at hn
  set W : ℝ → Fin 2 → ℝ := fun z =>
    ![w 0 - (z - p 2) / (q 1 2 - q 0 2), w 1 + (z - p 2) / (q 1 2 - q 0 2)] with hW
  have hWc : Continuous W := continuous_pi fun i => by
    fin_cases i <;> simp [hW] <;> fun_prop
  have hW₀ : W (p 2) = w := by funext i; fin_cases i <;> simp [hW]
  have hsum : ∀ z, ∑ a, W z a = 1 := fun z => by
    simp only [Fin.sum_univ_two, hW, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hw.2, Fin.sum_univ_two w]
  have hproj : ∀ z, (∑ a, W z a • q a) 2 = z := fun z => by
    simp only [Fin.sum_univ_two, hW, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hp]
    field_simp
    ring
  refine hn (mem_of_superset (inter_mem ?_ ?_) fun z hz => ⟨∑ a, W z a • q a,
    ⟨⟨hz.2, (hq (W z) ⟨fun a => (hz.1 a).le, hsum z⟩ hz.1).1⟩,
      (hq (W z) ⟨fun a => (hz.1 a).le, hsum z⟩ hz.1).2⟩, hproj z⟩)
  · exact eventually_all.2 fun a => (((continuous_apply a).comp hWc).tendsto' _ (w a)
      (congrFun hW₀ a)).eventually_const_lt (h0 a)
  · refine (Continuous.tendsto' (by fun_prop) _ p ?_) hU
    rw [hW₀]

/-- No turn lies inside a tuple for which a mark of its stratum has a non-zero value. -/
theorem not_isTurn_of_orientValue_ne {σ : Σ i, L i} {m : Mark L} (hm : m.stratum = σ) {k : ℕ}
    {q : Fin (k + 1) → Fin 3 → ℝ}
    (hq : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), (∀ a, 0 < w a) →
      ∑ a, w a • q a ∈ X ∧ (μ (∑ a, w a • q a)).stratum = σ)
    (hne : m.orientValue (List.ofFn fun a : Fin k => q a.succ - q 0) ≠ 0)
    {w : Fin (k + 1) → ℝ} (hw : w ∈ stdSimplex ℝ (Fin (k + 1))) (h0 : ∀ a, 0 < w a) :
    ¬IsDrawingTurn X μ (∑ a, w a • q a) := by
  subst hm
  cases m with
  | bulk u =>
    rintro ⟨U, -, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> rw [(hq w hw h0).2] at h <;>
      exact absurd h (by simp [Mark.stratum])
  | crease x => exact absurd (Mark.orientValue_crease x _) hne
  | surface x =>
    rcases k with _ | _ | _ | k <;> simp [Mark.orientValue, List.ofFn_succ] at hne
    exact not_isTurn_of_det_ne hq hne hw h0
  | line Y τ =>
    rcases k with _ | _ | k <;> simp [Mark.orientValue, List.ofFn_succ] at hne
    exact not_isTurn_of_level_ne hq hne hw h0
  | point P τ =>
    rintro ⟨U, -, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> rw [(hq w hw h0).2] at h <;>
      exact absurd h (by simp [Mark.stratum])

namespace IsBentPicture

/-- A bent picture is steady away from its turns. -/
theorem isSteady (h : IsBentPicture μ X) :
    IsSteady {q ∈ X | ¬IsDrawingTurn X μ q} μ := fun q hq hc =>
  ((h.steady q hq.1 hc).resolve_left fun h' => hq.2 h'.2.2).filter_mono
    (nhdsWithin_mono q fun _ hr => hr.1)

/-- Only the marks on the set matter. -/
theorem congr {ν : (Fin 3 → ℝ) → Mark L} (h : IsBentPicture ν X) (e : EqOn μ ν X) :
    IsBentPicture μ X where
  steady q hq hc := by
    rcases h.steady q hq fun x => e hq ▸ hc x with ⟨h1, hn, ht⟩ | h'
    · exact .inl ⟨e hq ▸ h1, hn, ht.transfer (by rw [e hq])
        (.of_forall fun r hr hs => ⟨hr, by rwa [e hr] at hs⟩)⟩
    · refine .inr ?_
      filter_upwards [h', self_mem_nhdsWithin] with r hr hrS
      rwa [e hrS, e hq]
  folded q hq x hx := (h.folded q hq x (e hq ▸ hx)).transfer (by rw [e hq])
    (.of_forall fun r hr hs => ⟨hr, by rwa [e hr] at hs⟩)
  finite_surface y z := (h.finite_surface y z).subset
    fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, e hq.1 ▸ hq.2.2.2⟩
  finite_line z := (h.finite_line z).subset fun q hq => ⟨hq.1, hq.2.1, e hq.1 ▸ hq.2.2⟩
  ne_point q hq := e hq ▸ h.ne_point q hq

/-- Bent pictures glue along closed sets on whose common creases the union turns. -/
theorem union {S T : Set (Fin 3 → ℝ)} (hS : IsBentPicture μ S) (hT : IsBentPicture μ T)
    (cS : IsClosed S) (cT : IsClosed T)
    (hjoint : ∀ q ∈ S ∩ T, ∀ x, μ q = .crease x → IsDrawingTurn (S ∪ T) μ q) :
    IsBentPicture μ (S ∪ T) where
  steady q _ hc := by
    have key : ∀ {U : Set (Fin 3 → ℝ)}, IsClosed U → IsBentPicture μ U →
        ((μ q).stratum.1 = 1 ∧ U ∈ 𝓝 q ∧ IsDrawingTurn U μ q) ∨
          ∀ᶠ r in 𝓝 q, r ∈ U → (μ r).stratum = (μ q).stratum → μ r = μ q := fun {U} cU hU => by
      by_cases hq : q ∈ U
      · exact (hU.steady q hq hc).imp id eventually_nhdsWithin_iff.1
      · exact .inr ((cU.isOpen_compl.eventually_mem hq).mono fun r hr hrU => absurd hrU hr)
    rcases key cS hS, key cT hT with ⟨⟨h1, hn, ht⟩ | k₁, ⟨h1', hn', ht'⟩ | k₂⟩
    case inr.inr =>
      refine .inr (eventually_nhdsWithin_iff.2 ?_)
      filter_upwards [k₁, k₂] with r h₁ h₂ hr
      exact hr.elim h₁ h₂
    all_goals first
      | exact .inl ⟨h1, mem_of_superset hn subset_union_left, ht.transfer rfl
          (by filter_upwards [hn] with r hr _ e using ⟨hr, e⟩)⟩
      | exact .inl ⟨h1', mem_of_superset hn' subset_union_right, ht'.transfer rfl
          (by filter_upwards [hn'] with r hr _ e using ⟨hr, e⟩)⟩
  folded q hq x hx := by
    by_cases hqS : q ∈ S
    · by_cases hqT : q ∈ T
      · exact hjoint q ⟨hqS, hqT⟩ x hx
      refine (hS.folded q hqS x hx).transfer rfl ?_
      filter_upwards [cT.isOpen_compl.mem_nhds hqT] with r hrT hr e
      exact ⟨hr.resolve_right hrT, e⟩
    · refine (hT.folded q (hq.resolve_left hqS) x hx).transfer rfl ?_
      filter_upwards [cS.isOpen_compl.mem_nhds hqS] with r hrS hr e
      exact ⟨hr.resolve_left hrS, e⟩
  finite_surface y z := ((hS.finite_surface y z).union (hT.finite_surface y z)).subset
    fun q hq => hq.1.elim (fun h => .inl ⟨h, hq.2⟩) fun h => .inr ⟨h, hq.2⟩
  finite_line z := ((hS.finite_line z).union (hT.finite_line z)).subset
    fun q hq => hq.1.elim (fun h => .inl ⟨h, hq.2⟩) fun h => .inr ⟨h, hq.2⟩
  ne_point q hq := hq.elim (hS.ne_point q) (hT.ne_point q)

/-- A bent picture is tame. -/
theorem isTame (h : IsBentPicture μ X) : IsTame X μ (fun _ => []) 0 where
  isVolume σ k q W hq hW hW0 := by
    rcases k with _ | k
    · simp [markVolume]
    have hq' : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), (∀ a, 0 < w a) →
        ∑ a, w a • q a ∈ X ∧ (μ (∑ a, w a • q a)).stratum = σ := fun w hw hw0 =>
      ⟨(hq w hw hw0).1, Option.some_inj.1 (hq w hw hw0).2⟩
    by_cases hgood : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), (∀ a, 0 < w a) →
        ¬IsDrawingTurn X μ (∑ a, w a • q a)
    · exact markVolume_means μ _ (fun w hw w' hw' hw0 hw0' => ⟨h.isSteady.eq_of_hull
        (fun v hv hv0 => ⟨⟨(hq' v hv hv0).1, hgood v hv hv0⟩, (hq' v hv hv0).2⟩)
        (fun v hv hv0 x hx => hgood v hv hv0 (h.folded _ (hq' v hv hv0).1 x hx))
        hw hw' hw0 hw0', rfl⟩) hW hW0
    -- around a turn all values vanish
    simp only [not_forall, not_not] at hgood
    obtain ⟨w, hw, hw0, hturn⟩ := hgood
    set e : Fin (k + 1) → ℝ := fun _ => ((k : ℝ) + 1)⁻¹
    have he : e ∈ stdSimplex ℝ (Fin (k + 1)) := ⟨fun _ => by positivity, by simp [e]; field_simp⟩
    have he0 : ∀ a, 0 < e a := fun _ => by simp only [e]; positivity
    -- the value is that of any mark of the stratum up to a factor
    have hval : ∀ r : Fin (k + 1) → Fin 3 → ℝ, (μ (∑ a, e a • r a)).stratum = σ →
        ∀ m : Mark L, m.stratum = σ → (∀ x, m ≠ .crease x) →
          markVolume (fun _ => m) (fun _ => []) (k + 1) r = 0 →
            markVolume μ (fun _ => []) (k + 1) r = 0 := fun r hr m hm hmc h0 => by
      obtain ⟨c, hc⟩ := Mark.exists_orientValue_eq (hr.trans hm.symm) hmc
      simp only [markVolume] at h0 ⊢
      rw [hc, h0, mul_zero]
    obtain ⟨m, hm, hmc⟩ : ∃ m : Mark L, m.stratum = σ ∧ ∀ x, m ≠ .crease x := by
      obtain ⟨i, x⟩ := σ
      obtain ⟨-, -, ⟨h2, -⟩ | ⟨h1, -⟩⟩ := hturn
      · rw [(hq' w hw hw0).2] at h2
        subst h2
        exact ⟨.surface (x, 1), rfl, fun _ => nofun⟩
      · rw [(hq' w hw hw0).2] at h1
        subst h1
        exact ⟨.line x 1, rfl, fun _ => nofun⟩
    have hflat : markVolume (fun _ => m) (fun _ => []) (k + 1) q = 0 := by
      by_contra hne
      exact not_isTurn_of_orientValue_ne hm hq' (by simpa [markVolume] using hne) hw hw0 hturn
    rw [hval q (hq' e he he0).2 m hm hmc hflat, mul_zero]
    refine hval _ ?_ m hm hmc (by
      rw [markVolume_means (fun _ => m) (fun _ => []) (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩) hW hW0,
        hflat, mul_zero])
    rw [sum_smul_sum e (fun i => W i) q]
    exact (hq' _ ((convex_stdSimplex ℝ _).sum_mem (fun i _ => he.1 i) he.2
      fun i _ => ⟨fun j => (hW0 i j).le, hW i⟩) fun a => weights_pos he fun i => hW0 i a).2
  ne_zero σ k q hpos hk hq hind := by
    rcases k with _ | k
    · exact absurd hpos (lt_irrefl 0)
    set e : Fin (k + 1) → ℝ := fun _ => ((k : ℝ) + 1)⁻¹
    have he : e ∈ stdSimplex ℝ (Fin (k + 1)) :=
      ⟨fun _ => by positivity, by simp [e]; field_simp⟩
    have he0 : ∀ a, 0 < e a := fun _ => by simp only [e]; positivity
    set x₀ : Fin 3 → ℝ := ∑ a, e a • q a
    set v : Fin k → Fin 3 → ℝ := fun a => q a.succ - q 0 with hv
    obtain ⟨hx₀, hσ⟩ := hq e he he0
    -- no combination of the frame keeps to a finite set of the stratum
    have key : ∀ (A : Set (Fin 3 → ℝ)) (c : Fin k → ℝ), c ≠ 0 → A.Finite →
        (∀ r ∈ X, ∀ t : ℝ, r = x₀ + t • ∑ a, c a • v a → (μ r).stratum = σ → r ∈ A) → False := by
      intro A c hc hA hmem
      set b : Fin (k + 1) → ℝ := Fin.cons (-∑ a, c a) c
      have hb : ∑ a, b a = 0 := by simp [b, Fin.sum_univ_succ]
      have hbv : ∑ a, b a • q a = ∑ a, c a • v a := by
        simp [b, Fin.sum_univ_succ, hv, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul,
          neg_smul]
        abel
      have hne : ∑ a, c a • v a ≠ 0 := fun h0 => hc (funext fun a => by
        simpa [b] using congrFun (hind b hb (hbv.trans h0)) a.succ)
      have hopen : ∀ᶠ t : ℝ in 𝓝 0, ∀ a, 0 < (e + t • b) a := by
        refine eventually_all.2 fun a => ?_
        exact ((by fun_prop : Continuous fun t : ℝ => (e + t • b) a).tendsto' 0 (e a)
          (by simp)).eventually_const_lt (he0 a)
      have hinf : {t : ℝ | ∀ a, 0 < (e + t • b) a}.Infinite := infinite_of_mem_nhds 0 hopen
      refine (hinf.image (f := fun t : ℝ => x₀ + t • ∑ a, c a • v a) ?_) (hA.subset ?_)
      · intro t _ t' _ ht
        exact smul_left_injective ℝ hne (add_left_cancel ht)
      · rintro _ ⟨t, ht, rfl⟩
        have := hq (e + t • b) ⟨fun a => (ht a).le, by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum, hb, he.2]⟩ ht
        have e' : ∑ a, (e + t • b) a • q a = x₀ + t • ∑ a, c a • v a := by
          simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hbv, x₀]
        rw [e'] at this
        exact hmem _ this.1 t rfl this.2
    have hval : markVolume μ (fun _ => []) (k + 1) q = (μ x₀).orientValue (List.ofFn v) := by
      simp [markVolume, x₀, e, hv]
    rw [hval]
    -- a mark of the stratum reads the frame
    have hread : ∀ m : Mark L, m.stratum = σ → (∀ x, m ≠ .crease x) →
        m.orientValue (List.ofFn v) ≠ 0 := by
      intro m hm hmc
      subst hm
      cases m with
      | crease x => exact absurd rfl (hmc x)
      | bulk u =>
        obtain rfl : k = 3 := Nat.succ_injective hk
        intro h0
        obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2
          (show (Matrix.of ![v 0, v 1, v 2]).det = 0 by simpa [Mark.orientValue] using h0)
        refine key {x₀} c hc (finite_singleton _) fun r _ t hr _ => ?_
        have : ∑ a, c a • v a = 0 := by
          funext i
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hc0 i
        simp [hr, this]
      | surface x =>
        obtain rfl : k = 2 := Nat.succ_injective hk
        intro h0
        have hdet : (Matrix.of ![![v 0 1, v 0 2], ![v 1 1, v 1 2]]).det = 0 := by
          have : ((x.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 x.2.ne_zero
          simp [Mark.orientValue, List.ofFn_succ, this] at h0
          rw [Matrix.det_fin_two]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
        obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
        refine key _ c hc (h.finite_surface (x₀ 1) (x₀ 2)) fun r hr t e hs => ⟨hr, ?_, ?_, ?_⟩
        · have := congrFun hc0 0
          simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at this
          simp [e, Fin.sum_univ_two]
          linear_combination t * this
        · have := congrFun hc0 1
          simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at this
          simp [e, Fin.sum_univ_two]
          linear_combination t * this
        · rw [hs]; rfl
      | line Y τ =>
        obtain rfl : k = 1 := Nat.succ_injective hk
        intro h0
        have : ((τ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 τ.ne_zero
        have h2 : v 0 2 = 0 := by simpa [Mark.orientValue, List.ofFn_succ, this] using h0
        refine key _ 1 one_ne_zero (h.finite_line (x₀ 2)) fun r hr t e hs => ⟨hr, ?_, ?_⟩
        · simp [e, h2]
        · rw [hs]; rfl
      | point P τ =>
        obtain rfl : k = 0 := Nat.succ_injective hk
        simp [Mark.orientValue]
    cases hμ : μ x₀ with
    | crease x =>
      -- a crease is a turn, and no turn lies inside
      have hx : σ = ⟨2, x⟩ := by rw [← hσ, hμ]; rfl
      subst hx
      refine absurd (h.folded x₀ hx₀ x hμ)
        (not_isTurn_of_orientValue_ne (m := .surface (x, 1)) rfl hq ?_ he he0)
      simpa [hv] using hread (.surface (x, 1)) rfl fun _ => nofun
    | _ => exact hread _ (hμ ▸ hσ) fun _ => nofun

end IsBentPicture

/-- A regular picture is tame. -/
theorem IsRegularPicture.isTame (h : IsRegularPicture μ X) : IsTame X μ (fun _ => []) 0 :=
  h.isBent.isTame

end DefectTQFT

end
