/-
Families of fibre maps of one bore and what they carry.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetCover
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.Isotopy

/-!
# Moving one bore by a family

At each time and each height over the sheet an affine map of the plane moves one bore; it is still
outside the middle and the image stays in the bore or in the middle off the other bore.  Glued
with the identity such a family gives, at each time, an immersion of the model region that is
injective, smoothly in the time.  So it carries links of the region by isotopies and keeps the
linking integrals of disjoint curves.

## Main definitions and results

* `FarFloer.HaydenSundberg.bundleMove`, `FarFloer.HaydenSundberg.IsBundle`,
  `FarFloer.HaydenSundberg.bundlePlace`.
* `FarFloer.HaydenSundberg.IsBundle.isotopicB`, `FarFloer.HaydenSundberg.IsBundle.exists_link`,
  `FarFloer.HaydenSundberg.IsBundle.linkingIntegral_eq`.
-/

open Set Filter Knot
open scoped ContDiff Topology Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The map of space that at the height `u` over the sheet sends the offset `d` from `c` to
`A u + M u d`. -/
def bundleMove (X : ℝ → ℝ) (c : ℂ) (A : ℝ → ℂ) (M : ℝ → ℂ →L[ℝ] ℂ) (p : E3) : E3 :=
  (sheetCoord X).symm
    ((sheetCoord X p).1, A (sheetCoord X p).1 + M (sheetCoord X p).1 ((sheetCoord X p).2 - c))

/-- A family of fibre maps of the bore `b`, with the parameter first. -/
structure IsBundle (S : SheetData) (b : Fin 2) (c : ℂ) (A : ℝ → ℝ → ℂ)
    (M : ℝ → ℝ → ℂ →L[ℝ] ℂ) : Prop where
  /-- The points are smooth. -/
  contDiff_A : ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.1 p.2
  /-- The linear maps are smooth. -/
  contDiff_M : ContDiff ℝ ∞ fun p : ℝ × ℝ => M p.1 p.2
  /-- The linear maps are injective. -/
  injective : ∀ s u, Function.Injective (M s u)
  /-- Outside the middle nothing moves. -/
  still : ∀ s u, 1 ≤ (u / S.ε) ^ 2 → A s u = c ∧ M s u = ContinuousLinearMap.id ℝ ℂ
  /-- In the middle the image stays in the bore, or in the middle off the other bore. -/
  inside : ∀ s (u : ℝ) (q : ℂ), (u / S.ε) ^ 2 ≤ 1 →
    S.holeQ (SheetData.boreHole b) (planePoint q) < 4 →
      S.holeQ (SheetData.boreHole b) (planePoint (A s u + M s u (q - c))) < 4 ∨
        (S.corePlanar (planePoint (A s u + M s u (q - c))) = 1 ∧
          ∀ j, j ≠ b → 4 ≤ S.holeQ (SheetData.boreHole j) (planePoint (A s u + M s u (q - c))))

variable {S : SheetData} {b : Fin 2} {c : ℂ} {A : ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ →L[ℝ] ℂ}

open Classical in
/-- The fibre maps on their bore and the identity elsewhere. -/
def bundlePlace (S : SheetData) (b : Fin 2) (c : ℂ) (A : ℝ → ℝ → ℂ) (M : ℝ → ℝ → ℂ →L[ℝ] ℂ)
    (s : ℝ) (p : E3) : E3 :=
  if p ∈ S.boreSet b then bundleMove S.X c (A s) (M s) p else p

/-- On the bore it is the fibre map. -/
theorem bundlePlace_of_mem {s : ℝ} {p : E3} (h : p ∈ S.boreSet b) :
    bundlePlace S b c A M s p = bundleMove S.X c (A s) (M s) p :=
  if_pos h

/-- Off the bore it is the identity. -/
theorem bundlePlace_of_notMem {s : ℝ} {p : E3} (h : p ∉ S.boreSet b) :
    bundlePlace S b c A M s p = p :=
  if_neg h

/-- The straightened image of a point. -/
theorem sheetCoord_bundleMove (X : ℝ → ℝ) (c : ℂ) (A : ℝ → ℂ) (M : ℝ → ℂ →L[ℝ] ℂ) (p : E3) :
    sheetCoord X (bundleMove X c A M p) = ((sheetCoord X p).1,
      A (sheetCoord X p).1 + M (sheetCoord X p).1 ((sheetCoord X p).2 - c)) :=
  (sheetCoord X).apply_symm_apply _

namespace IsBundle

variable (B : IsBundle S b c A M) (H : S.IsGood)

include B in
/-- Outside the middle nothing moves. -/
theorem bundleMove_eq_self {s : ℝ} {p : E3} (h : 1 ≤ S.across p ^ 2) :
    bundleMove S.X c (A s) (M s) p = p := by
  obtain ⟨hA, hM⟩ := B.still s (sheetCoord S.X p).1 h
  simp [bundleMove, hA, hM]

include B H in
/-- Off the middle of the bore it is the identity. -/
theorem bundlePlace_eq_self {s : ℝ} {p : E3}
    (h : p ∈ S.outerSet ∨ ∃ j, j ≠ b ∧ p ∈ S.boreSet j) : bundlePlace S b c A M s p = p := by
  by_cases hb : p ∈ S.boreSet b
  swap
  · exact bundlePlace_of_notMem hb
  rw [bundlePlace_of_mem hb]
  rcases h with (h | h) | ⟨j, hj, h⟩
  · exact B.bundleMove_eq_self h.le
  · exact absurd (H.corePlanar_eq_one_of_boreSet hb) h.ne
  · exact absurd (H.eq_of_boreSet h hb) hj

include B H in
/-- The family is smooth on the region. -/
theorem contDiffAt_bundlePlace {s : ℝ} {p : E3} (hp : p ∈ S.modelRegion) :
    ContDiffAt ℝ ∞ (fun x : ℝ × E3 => bundlePlace S b c A M x.1 x.2) (s, p) := by
  by_cases hb : p ∈ S.boreSet b
  · have hu : ContDiff ℝ ∞ fun x : ℝ × E3 => sheetCoord S.X x.2 :=
      (contDiff_sheetCoord H.contDiff_X).comp contDiff_snd
    have harg : ContDiff ℝ ∞ fun x : ℝ × E3 => (x.1, (sheetCoord S.X x.2).1) :=
      contDiff_fst.prodMk hu.fst
    have hmove : ContDiff ℝ ∞ fun x : ℝ × E3 => bundleMove S.X c (A x.1) (M x.1) x.2 :=
      (contDiff_sheetCoord_symm H.contDiff_X).comp (hu.fst.prodMk
        ((B.contDiff_A.comp harg).add ((B.contDiff_M.comp harg).clm_apply
          (hu.snd.sub contDiff_const))))
    refine hmove.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [((SheetData.IsGood.isOpen_boreSet b).preimage continuous_snd).mem_nhds
      (show (s, p) ∈ Prod.snd ⁻¹' S.boreSet b from hb)] with x hx
    exact bundlePlace_of_mem hx
  · have hW : IsOpen (S.outerSet ∪ ⋃ j, ⋃ (_ : j ≠ b), S.boreSet j) :=
      H.isOpen_outerSet.union (isOpen_iUnion fun j => isOpen_iUnion fun _ =>
        SheetData.IsGood.isOpen_boreSet j)
    have hpW : p ∈ S.outerSet ∪ ⋃ j, ⋃ (_ : j ≠ b), S.boreSet j := by
      rcases hp with hp | hp
      · exact Or.inl hp
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
        exact Or.inr (mem_iUnion₂.2 ⟨j, fun e => hb (e ▸ hj), hj⟩)
    refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hW.preimage continuous_snd).mem_nhds
      (show (s, p) ∈ Prod.snd ⁻¹' _ from hpW)] with x hx
    refine B.bundlePlace_eq_self H ?_
    rcases hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 hx
      exact Or.inr ⟨j, hj, hj'⟩

include B in
/-- At each time it is injective on the region. -/
theorem injOn_bundlePlace (s : ℝ) : InjOn (bundlePlace S b c A M s) S.modelRegion := by
  have hmix : ∀ {x y}, x ∈ S.boreSet b → y ∈ S.modelRegion → y ∉ S.boreSet b →
      bundleMove S.X c (A s) (M s) x ≠ y := by
    intro x y hx hy hyb h
    have hacross : S.across y = S.across x := by
      rw [BoreMoves.across_eq, BoreMoves.across_eq, ← h, sheetCoord_bundleMove]
    by_cases hle : S.across x ^ 2 ≤ 1
    swap
    · exact hyb ((h.symm.trans (B.bundleMove_eq_self (not_le.1 hle).le)) ▸ hx)
    have hplane : sheetPlane y = planePoint (A s (sheetCoord S.X x).1 +
        M s (sheetCoord S.X x).1 ((sheetCoord S.X x).2 - c)) := by
      have e := congrArg Prod.snd (sheetCoord_bundleMove S.X c (A s) (M s) x)
      simp only [h] at e
      rw [← e]
      rfl
    rcases B.inside s (sheetCoord S.X x).1 (sheetCoord S.X x).2 hle hx with hin | ⟨hcore, hoff⟩
    · rw [← hplane] at hin
      exact hyb hin
    rw [← hplane] at hcore hoff
    rcases hy with (hy | hy) | hy
    · exact not_lt.2 (hacross ▸ hle) hy
    · exact hy.ne hcore
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      exact not_le.2 hj (hoff j fun e => hyb (e ▸ hj))
  intro x hx y hy h
  by_cases hxb : x ∈ S.boreSet b <;> by_cases hyb : y ∈ S.boreSet b
  · rw [bundlePlace_of_mem hxb, bundlePlace_of_mem hyb, bundleMove, bundleMove,
      (sheetCoord S.X).symm.injective.eq_iff, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [h₁, add_right_inj] at h₂
    exact (sheetCoord S.X).injective (Prod.ext h₁ (sub_left_injective (B.injective _ _ h₂)))
  · rw [bundlePlace_of_mem hxb, bundlePlace_of_notMem hyb] at h
    exact absurd h (hmix hxb hy hyb)
  · rw [bundlePlace_of_notMem hxb, bundlePlace_of_mem hyb] at h
    exact absurd h.symm (hmix hyb hx hxb)
  · rwa [bundlePlace_of_notMem hxb, bundlePlace_of_notMem hyb] at h

include B H in
/-- It carries moving curves to moving curves. -/
theorem deriv_bundlePlace_comp_ne_zero {s : ℝ} {γ : ℝ → E3} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (hd : deriv γ t ≠ 0) (hp : γ t ∈ S.modelRegion) :
    deriv (fun x => bundlePlace S b c A M s (γ x)) t ≠ 0 := by
  by_cases hb : γ t ∈ S.boreSet b
  swap
  · have hO : S.outerSet ∪ ⋃ j, ⋃ (_ : j ≠ b), S.boreSet j ∈ 𝓝 (γ t) := by
      refine (H.isOpen_outerSet.union (isOpen_iUnion fun j => isOpen_iUnion fun _ =>
        SheetData.IsGood.isOpen_boreSet j)).mem_nhds ?_
      rcases hp with hp | hp
      · exact Or.inl hp
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
        exact Or.inr (mem_iUnion₂.2 ⟨j, fun e => hb (e ▸ hj), hj⟩)
    rw [EventuallyEq.deriv_eq (f := γ)]
    · exact hd
    filter_upwards [hγ.continuousAt.preimage_mem_nhds hO] with x hx
    refine B.bundlePlace_eq_self H ?_
    rcases hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 hx
      exact Or.inr ⟨j, hj, hj'⟩
  rw [EventuallyEq.deriv_eq (f := fun x => bundleMove S.X c (A s) (M s) (γ x))
    (eventuallyEq_of_mem
      (hγ.continuousAt.preimage_mem_nhds ((SheetData.IsGood.isOpen_boreSet b).mem_nhds hb))
      fun x hx => bundlePlace_of_mem hx)]
  intro h0
  set p := fun x => sheetCoord S.X (γ x) with hp'
  have hpd : HasDerivAt p (deriv p t) t :=
    (((contDiff_sheetCoord H.contDiff_X).differentiable (by simp) (γ t)).comp t hγ).hasDerivAt
  have hu : HasDerivAt (fun x => (p x).1) (deriv p t).1 t := hpd.fst
  have hq : HasDerivAt (fun x => (p x).2 - c) (deriv p t).2 t := hpd.snd.sub_const c
  have harg : ∀ x, ContDiff ℝ ∞ fun u : ℝ => ((x : ℝ), u) := fun x =>
    contDiff_const.prodMk contDiff_id
  have hA : HasDerivAt (fun x => A s (p x).1) ((deriv p t).1 • deriv (A s) (p t).1) t :=
    ((B.contDiff_A.comp (harg s)).differentiable (by simp) _).hasDerivAt.scomp t hu
  have hM : HasDerivAt (fun x => M s (p x).1) ((deriv p t).1 • deriv (M s) (p t).1) t :=
    ((B.contDiff_M.comp (harg s)).differentiable (by simp) _).hasDerivAt.scomp t hu
  have hall := hu.prodMk (hA.add (hM.clm_apply hq))
  have hzero : deriv (fun x => sheetCoord S.X (bundleMove S.X c (A s) (M s) (γ x))) t = 0 := by
    have hdm : DifferentiableAt ℝ (fun x => bundleMove S.X c (A s) (M s) (γ x)) t :=
      (((contDiff_sheetCoord_symm H.contDiff_X).differentiable (by simp) _).comp t
        hall.differentiableAt :)
    have h1 := ((contDiff_sheetCoord H.contDiff_X).differentiable (by simp) _).hasFDerivAt
      |>.comp_hasDerivAt t hdm.hasDerivAt
    rw [show (fun x => sheetCoord S.X (bundleMove S.X c (A s) (M s) (γ x))) =
      sheetCoord S.X ∘ fun x => bundleMove S.X c (A s) (M s) (γ x) from rfl, h1.deriv, h0,
      map_zero]
  simp only [sheetCoord_bundleMove] at hzero
  obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 (hall.deriv.symm.trans hzero)
  simp [h1] at h2
  have h3 : deriv p t = 0 :=
    Prod.ext h1 ((map_eq_zero_iff _ (B.injective s (p t).1)).1 h2)
  refine hd ?_
  have h4 := ((contDiff_sheetCoord_symm H.contDiff_X).differentiable (by simp) (p t)).hasFDerivAt
    |>.comp_hasDerivAt t hpd
  rw [show (sheetCoord S.X).symm ∘ p = γ from funext fun x => (sheetCoord S.X).symm_apply_apply _,
    h3, map_zero] at h4
  exact h4.deriv

variable {n : ℕ} (K : Link 𝓘(ℝ, E3) E3 n) (hK : ∀ i t, K i t ∈ S.modelRegion)

include B H hK in
/-- At each time the carried link is a link, smoothly in the time. -/
theorem exists_link_family : ∃ F : ℝ → Link 𝓘(ℝ, E3) E3 n,
    (∀ s i t, F s i t = bundlePlace S b c A M s (K i t)) ∧
      ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞ fun p : ℝ × ℝ => F p.1 i p.2 := by
  have hpair : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, K i q.2) := fun i =>
    contDiff_fst.prodMk ((K.contDiff i).comp contDiff_snd)
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => bundlePlace S b c A M p.1 (K i p.2) := fun i => by
    rw [contDiff_iff_contDiffAt]
    intro p
    have h : ContDiffAt ℝ ∞ (fun x : ℝ × E3 => bundlePlace S b c A M x.1 x.2) (p.1, K i p.2) :=
      B.contDiffAt_bundlePlace H (hK i p.2)
    exact ContDiffAt.comp (f := fun q : ℝ × ℝ => (q.1, K i q.2)) p h (hpair i).contDiffAt
  have hcd : ∀ s i, ContDiff ℝ ∞ fun t => bundlePlace S b c A M s (K i t) := fun s i =>
    (hsm i).comp (f := fun t : ℝ => (s, t)) (contDiff_const.prodMk contDiff_id)
  have hper : ∀ s i, Function.Periodic (fun t => bundlePlace S b c A M s (K i t)) (2 * Real.pi) :=
    fun s i t => congrArg (bundlePlace S b c A M s) (K.periodic i t)
  have hne : ∀ s i t, deriv (fun x => bundlePlace S b c A M s (K i x)) t ≠ 0 := fun s i t =>
    B.deriv_bundlePlace_comp_ne_zero H ((K.contDiff i).differentiable (by simp) t)
      (K.deriv_ne_zero i t) (hK i t)
  have hinj : ∀ s i j x y, bundlePlace S b c A M s (K i x) = bundlePlace S b c A M s (K j y) →
      i = j ∧ ∃ k : ℤ, x - y = k * (2 * Real.pi) := fun s i j x y h =>
    K.injective (B.injOn_bundlePlace s (hK i x) (hK j y) h)
  exact ⟨fun s => Link.ofContDiff (fun i t => bundlePlace S b c A M s (K i t))
    (hcd s) (hper s) (hne s) (hinj s), fun _ _ _ => rfl,
    fun i => Link.contMDiff_prod_iff_contDiff.2 (hsm i)⟩

include B H hK in
/-- **The links carried by the two ends of the family are isotopic.** -/
theorem isotopicB {L L' : Link 𝓘(ℝ, E3) E3 n}
    (hL : ∀ i t, L i t = bundlePlace S b c A M 0 (K i t))
    (hL' : ∀ i t, L' i t = bundlePlace S b c A M 1 (K i t)) : L.IsotopicB L' := by
  obtain ⟨F, hF, hsm⟩ := B.exists_link_family H K hK
  exact ⟨F, hsm, Link.ext fun i t => by rw [hF, hL], Link.ext fun i t => by rw [hF, hL']⟩

include B H hK in
/-- At the end of the family the carried link is a link. -/
theorem exists_link : ∃ L : Link 𝓘(ℝ, E3) E3 n, ∀ i t, L i t = bundlePlace S b c A M 1 (K i t) :=
  let ⟨F, hF, _⟩ := B.exists_link_family H K hK
  ⟨F 1, hF 1⟩

omit K

include B H in
/-- **The family keeps the linking integral of two disjoint curves.** -/
theorem linkingIntegral_eq {α β : ℝ → E3} (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β)
    (hpα : Function.Periodic α (2 * Real.pi)) (hpβ : Function.Periodic β (2 * Real.pi))
    (hrα : ∀ t, α t ∈ S.modelRegion) (hrβ : ∀ t, β t ∈ S.modelRegion) (hne : ∀ x y, α x ≠ β y) :
    linkingIntegral (fun t => bundlePlace S b c A M 0 (α t))
        (fun t => bundlePlace S b c A M 0 (β t)) =
      linkingIntegral (fun t => bundlePlace S b c A M 1 (α t))
        (fun t => bundlePlace S b c A M 1 (β t)) := by
  have hsm : ∀ {γ : ℝ → E3}, ContDiff ℝ 2 γ → (∀ t, γ t ∈ S.modelRegion) →
      ContDiff ℝ 2 fun p : ℝ × ℝ => bundlePlace S b c A M p.1 (γ p.2) := fun {γ} hγ hr =>
    contDiff_iff_contDiffAt.2 fun p =>
      ((B.contDiffAt_bundlePlace H (hr p.2)).of_le ENat.LEInfty.out).comp
        (f := fun q : ℝ × ℝ => (q.1, γ q.2)) p
          (contDiff_fst.prodMk (hγ.comp contDiff_snd)).contDiffAt
  exact linkingIntegral_eq_of_contDiff_family
    (g₁ := fun s t => bundlePlace S b c A M s (α t))
    (g₂ := fun s t => bundlePlace S b c A M s (β t))
    (hsm hα hrα) (hsm hβ hrβ) (fun s t => congrArg (bundlePlace S b c A M s) (hpα t))
    (fun s t => congrArg (bundlePlace S b c A M s) (hpβ t))
    (fun s x y h => hne x y (B.injOn_bundlePlace s (hrα x) (hrβ y) h)) 0 1

end IsBundle

end FarFloer.HaydenSundberg

end
