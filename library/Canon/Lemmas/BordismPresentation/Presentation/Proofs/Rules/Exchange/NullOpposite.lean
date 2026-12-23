/-
Opposite sides of sides with a null-homotopic first belt and equal circles.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Invariance

/-!
# Opposite sides over chosen components

A null-homotopic belt has its feet in two components, one of which is no sphere when the component
of the belt is none.  When the first belt of a side is null-homotopic and the two circles are the
same, a square over the feet of the first handle and over any two components under those of the
second, one of them a sphere, gives an opposite side standing over these two.

## Main results

* `BordismPresentation.Surgery.IsBelt.not_mem_of_nullhomotopic`: the feet of a null belt.
* `BordismPresentation.Surgery.IsBelt.exists_linked_not_isOfType`: a foot off the spheres.
* `BordismPresentation.Surgery.Side.exists_opposite_of_nullhomotopic`: the opposite side.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {L M : ClosedOrientedManifold 2} {x : L ⟶ M} {γ : C(Circle, M.carrier)}

/-- **The feet of a null belt lie in two components.** -/
theorem IsBelt.not_mem_of_nullhomotopic (hx : IsBelt x γ) (hn : γ.Nullhomotopic) :
    ∃ z z', Linked x z (γ 1) ∧ Linked x z' (γ 1) ∧ z' ∉ connectedComponent z := by
  obtain ⟨W, d, e, h, rfl, H, hγ, hd⟩ := hx.exists_feet_standsOn
  refine ⟨d false 0, d true 0, hd.linked false, hd.linked true, fun hm => ?_⟩
  obtain ⟨P, hP, hγP⟩ := exists_plane_of_nullhomotopic (isEmbedding_of_belt H hγ) hn
  obtain ⟨⟨i, hi⟩, j, hj⟩ := H.exists_footTop_subset hγ hP hγP
  obtain ⟨z, hz, hzf⟩ := exists_notMem_feet H.disc (d i 0)
  obtain ⟨T, -, hTe, -⟩ := H.exists_topMap
  have hall : ∀ k, connectedComponent (d k 0) = connectedComponent (d false 0) := fun k => by
    cases k
    exacts [rfl, (connectedComponent_eq hm).symm]
  have hw : T ⟨z, hzf⟩ ∈ footTop W d e j :=
    ⟨z, by rwa [hall j, ← hall i], hzf, hTe _⟩
  exact hj hw (image_mono ball_subset_closedBall (hi ⟨z, hz, hzf, hTe _⟩))

/-- A null belt in a component which is no sphere has a foot on one which is none. -/
theorem IsBelt.exists_linked_not_isOfType (hx : IsBelt x γ) (hn : γ.Nullhomotopic)
    (hγ : ¬Surface.IsOfType (connectedComponent (γ 1)) 0 0 0) :
    ∃ z, Linked x z (γ 1) ∧ ¬Surface.IsOfType (connectedComponent z) 0 0 0 := by
  obtain ⟨z, z', hz, hz', hne⟩ := hx.not_mem_of_nullhomotopic hn
  by_cases hs : Surface.IsOfType (connectedComponent z) 0 0 0
  · exact ⟨z', hz', fun hs' => hγ (hx.isOfType_zero_of_spheres hz hz' hne hs hs')⟩
  · exact ⟨z, hz, hs⟩

namespace Side

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {S : StandardPieces D Z} {K : ClosedOrientedManifold 2} {X : K ⟶ M}
  {a b : C(Circle, M.carrier)}

/-- When the first belt is null-homotopic and the second handle joins its component with the image
of another, the second circle is null-homotopic or the first. -/
theorem nullhomotopic_or_sameCircle_of_hasFeetOver (Q : Side X a b)
    (hab : Apart (some a) (some b)) {p r : Bool → K.carrier} (hp : StandsOn Q.fst Q.belt₁ p)
    (hr : Q.HasFeetOver r) (hc : Q.belt₁.Nullhomotopic) {i₀ : Bool} (h₁ : ¬OnPair p (r i₀))
    (h₀ : OnPair p (r (!i₀))) : b.Nullhomotopic ∨ SameCircle b a := by
  obtain ⟨l, -, hst, hne⟩ := hr.exists_images hp h₁ h₀
  exact Q.nullhomotopic_or_sameCircle hab hc ((hr _).2 ⟨!i₀, (hp _).2 h₀⟩) hst hne

variable (hsq : ∀ (K : ClosedOrientedManifold 2) (p q : Bool → K.carrier), HasSquareOver S p q)
include hsq

/-- **The opposite side over chosen components.**  The first belt is null-homotopic, the circles
are the same, `t` lies under the other foot of the second handle and `u` under the first belt,
one of them on a sphere: an opposite side stands on those of the two which are no spheres. -/
theorem exists_opposite_of_nullhomotopic (Q : Side X a b) (hba : SameCircle b a)
    (hc : Q.belt₁.Nullhomotopic) {h : Q.middle.carrier}
    (hh : Linked Q.snd h (Q.belt₂ 1)) (hne : h ∉ connectedComponent (Q.belt₁ 1)) {t u : K.carrier}
    (ht : Linked Q.fst t h) (hu : Linked Q.fst u (Q.belt₁ 1))
    (hsph : Surface.IsOfType (connectedComponent t) 0 0 0 ∨
      Surface.IsOfType (connectedComponent u) 0 0 0) :
    ∃ N : Side X b a, IsMixed S Q N ∧ IsMixed S N Q ∧
      ∀ z, (z ∈ connectedComponent t ∨ z ∈ connectedComponent u) →
        ¬Surface.IsOfType (connectedComponent z) 0 0 0 → Linked N.fst z (N.belt₁ 1) := by
  obtain ⟨z₀, z₁, hz₀, hz₁, hz⟩ := Q.isBelt_fst.not_mem_of_nullhomotopic hc
  let p : Bool → K.carrier := fun i => bif i then z₁ else z₀
  have hp : StandsOn Q.fst Q.belt₁ p :=
    StandsOn.of_linked Q.isBelt_fst (fun i => by cases i; exacts [hz₀, hz₁]) hz
  have hpne : ∀ i, p (!i) ∉ connectedComponent (p i) := fun i => by
    cases i
    exacts [hz, fun hm => hz (mem_connectedComponent_symm hm)]
  let r : Bool → K.carrier := fun i => bif i then t else u
  have htp : ¬OnPair p t := fun hm => hne (((hp t).2 hm).mem Q.isBelt_fst.separated ht)
  have hup : OnPair p u := (hp u).1 hu
  have htu : t ∉ connectedComponent u := fun hm => htp (hup.congr hm)
  -- the second handle stands over the two
  have hc₂ : Linked Q.snd (Q.belt₁ 1) (Q.belt₂ 1) := Q.linked_belt₁.congr mem_connectedComponent
    (mem_connectedComponent_of_sameCircle (hba.trans Q.sameCircle))
  have hy : StandsOn Q.snd Q.belt₂ fun i => bif i then h else Q.belt₁ 1 :=
    StandsOn.of_linked Q.isBelt_snd (fun i => by cases i; exacts [hc₂, hh]) hne
  have hQ : Q.HasFeetOver r := fun l => by
    constructor
    · intro hl
      obtain ⟨i, hi⟩ := (hy l).1 hl
      cases i
      exacts [⟨false, hu.congr mem_connectedComponent hi⟩,
        ⟨true, ht.congr mem_connectedComponent hi⟩]
    · rintro ⟨_ | _, hi⟩
      · exact hc₂.congr (hu.mem Q.isBelt_fst.separated hi) mem_connectedComponent
      · exact hh.congr (ht.mem Q.isBelt_fst.separated hi) mem_connectedComponent
  -- the square
  obtain ⟨M', X₀, U, V, A, B, hUV, hv, -, hm, hm', hpA, hrB⟩ := hsq K p r
  have hA : A.HasFeetOver r := fun l => ⟨fun hl => A.exists_linked_of_linked_snd B hm.1 hrB hl,
    fun ⟨i, hi⟩ => A.linked_snd_of_linked B hrB hi⟩
  have hB : B.HasFeetOver p := fun l => ⟨fun hl => B.exists_linked_of_linked_snd A hm'.1 hpA hl,
    fun ⟨i, hi⟩ => B.linked_snd_of_linked A hpA hi⟩
  obtain ⟨j, hj⟩ := hp.exists_isOfType_zero Q.isBelt_fst hc
  have hcA : A.belt₁.Nullhomotopic := hpA.nullhomotopic A.isBelt_fst hj (hpne j)
  have hcB : B.belt₁.Nullhomotopic := by
    rcases hsph with hs | hs
    · exact hrB.nullhomotopic B.isBelt_fst (i := true) hs
        fun hm => htu (mem_connectedComponent_symm hm)
    · exact hrB.nullhomotopic B.isBelt_fst (i := false) hs htu
  -- the foot of the first handle off `u`
  obtain ⟨k, hk⟩ := hup
  have hoff : ¬OnPair r (p (!k)) := by
    rintro ⟨_ | _, hm⟩
    · exact hpne k (mem_connectedComponent_trans hk hm)
    · exact htp ⟨!k, mem_connectedComponent_symm hm⟩
  have hUV' : SameCircle U V := by
    rcases A.nullhomotopic_or_sameCircle_of_hasFeetOver hUV hpA hA hcA (i₀ := true) htp
      ⟨k, hk⟩ with hV | hV
    · rcases B.nullhomotopic_or_sameCircle_of_hasFeetOver hUV.symm hrB hB hcB (i₀ := !k) hoff
        (by rw [Bool.not_not]; exact ⟨false, mem_connectedComponent_symm hk⟩) with hU | hU
      · exact sameCircle_of_nullhomotopic hU hV (mem_connectedComponent_trans
          (mem_connectedComponent_of_sameCircle A.sameCircle)
          (((hA _).2 ⟨false, (hpA _).2 ⟨k, hk⟩⟩).mem A.isBelt_snd.separated A.linked_belt₁))
      · exact hU
    · exact hV.symm
  obtain ⟨f, hf, g₁, hg₁, g, hg, e₁, e₂, -, hfix⟩ :=
    Q.exists_isTranslate_of_nullhomotopic A hp hpA hQ hA hc hcA
  have hg₂ : SameCircle ((g.toHomeomorph : C(M.carrier, M'.carrier)).comp Q.belt₂) A.belt₂ := by
    cases e₂.outCircle with
    | some h => exact h
  obtain ⟨N, -, hN, hN', hNl⟩ := exists_opposite_of_isTranslate Q hv hm hm' e₁ e₂
    ((((hba.trans Q.sameCircle).map _).trans hg₂).trans (A.sameCircle.symm.trans hUV'))
  refine ⟨N, hN, hN', fun z hz hzs => (hNl z).2 ((hrB (f z)).2 ?_)⟩
  rcases hz with hz | hz
  · exact ⟨true, mem_connectedComponent_trans hz
      (hfix z fun hm => htp (hm.congr (mem_connectedComponent_symm hz)))⟩
  · -- a foot which is no sphere is kept
    have hg₁c : SameCircle ((g₁.toHomeomorph : C(Q.middle.carrier, A.middle.carrier)).comp Q.belt₁)
        A.belt₁ := by
      cases e₁.outCircle with
      | some h => exact h
    obtain ⟨i, hi⟩ := (hpA (f z)).1 (((linked_iff_of_comm e₁.comm z (Q.belt₁ 1)).2
      ((hp z).2 (OnPair.congr ⟨k, hk⟩ hz))).congr mem_connectedComponent
        (mem_connectedComponent_of_sameCircle hg₁c))
    have hfz : ¬Surface.IsOfType (connectedComponent (f z)) 0 0 0 := fun hs =>
      hzs (f.symm_apply_apply z ▸ isOfType_zero_apply f.symm hs)
    obtain rfl : i = k := by
      by_contra hik
      obtain rfl : i = !k := by cases i <;> cases k <;> simp_all
      obtain rfl | rfl : j = k ∨ j = !k := by cases j <;> cases k <;> simp
      · exact hzs (connectedComponent_eq (mem_connectedComponent_trans hk hz) ▸ hj)
      · exact hfz (connectedComponent_eq hi ▸ hj)
    exact ⟨false, mem_connectedComponent_trans (mem_connectedComponent_symm hk) hi⟩

end Side

end BordismPresentation.Surgery
