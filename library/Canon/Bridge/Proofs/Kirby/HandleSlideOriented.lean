/-
Handle slides as oriented band slides of the other part of the library.
-/
import Canon.Bridge.Proofs.Kirby.SlideBanded
import Canon.Bridge.Proofs.Kirby.SlideSpace
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Manifold.Surgery.OrientedSlide

/-!
# Handle slides as oriented band slides

A handle slide of the 3-sphere is, up to isotopy, an oriented band slide of framed links of period
one in space: the numbering, the framings and the directions of all components are kept, except
perhaps the direction of the component that slides, which is reversed only when the new component
runs against it.

## Main results

* `Canon.SpatialFramedLink.IsOrientedBandSlide.reverseKept`
* `Kirby.IsHandleSlideAt.exists_isOrientedBandSlide`
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function Metric

namespace Canon.SpatialFramedLink

/-- A component of a framed link with some components reversed runs through the component in
the other parameter. -/
theorem reverseComponents_eq_comp (A : SpatialFramedLink) (r : Fin A.numComponents → Bool)
    (k : Fin A.numComponents) :
    (A.reverseComponents r).curve k = A.curve k ∘ Knot.Link.flip (r k) ∧
      (A.reverseComponents r).framing k = A.framing k ∘ Knot.Link.flip (r k) := by
  constructor <;> funext t <;> cases hk : r k <;>
    simp [reverseComponents, Link.reverseComponents, Knot.Link.flip, hk]

/-- **An oriented band slide stays one when components other than the one that slides are
reversed in both links.** -/
theorem IsOrientedBandSlide.reverseKept {A B : SpatialFramedLink}
    {e : Fin A.numComponents ≃ Fin B.numComponents} {i j : Fin A.numComponents}
    (h : A.IsOrientedBandSlide B e i j) (r : Fin A.numComponents → Bool) (hr : r i = false) :
    (A.reverseComponents r).IsOrientedBandSlide (B.reverseComponents (r ∘ e.symm)) e i j := by
  obtain ⟨ε, φ, hb, hdir⟩ := h
  obtain ⟨hij, ⟨hε, hind, hinj, hdis⟩, hs, hφi, hφd, hk, hd, hci, hcp, hann, hun, hcut, hv₁, hv₂,
    hv₃, hk₁, hk₂⟩ := hb
  set A' := A.reverseComponents r
  set B' := B.reverseComponents (r ∘ e.symm)
  have hA : ∀ k, A'.curve k = A.curve k ∘ Knot.Link.flip (r k) ∧
      A'.framing k = A.framing k ∘ Knot.Link.flip (r k) := A.reverseComponents_eq_comp r
  have hB : ∀ k, B'.curve (e k) = B.curve (e k) ∘ Knot.Link.flip (r k) ∧
      B'.framing (e k) = B.framing (e k) ∘ Knot.Link.flip (r k) := fun k => by
    simpa using B.reverseComponents_eq_comp (r ∘ e.symm) (e k)
  have hfl : ∀ b, Surjective (Knot.Link.flip b) := fun b t => ⟨_, Knot.Link.flip_flip b t⟩
  have hid : Knot.Link.flip false = id := rfl
  have hrg : ∀ k, range (A'.curve k) = range (A.curve k) := fun k =>
    (hA k).1 ▸ (hfl _).range_comp _
  have hAi : A'.curve i = A.curve i ∧ A'.framing i = A.framing i := by
    simpa [hr, hid] using hA i
  have hBi : B'.curve (e i) = B.curve (e i) ∧ B'.framing (e i) = B.framing (e i) := by
    simpa [hr, hid] using hB i
  have hpush : ∀ s, A'.pushOff j s = A.pushOff j s ∘ Knot.Link.flip (r j) := fun s => by
    funext t
    show A'.curve j t + s • A'.framing j t = _
    rw [(hA j).1, (hA j).2]
    rfl
  have hrp : range (A'.pushOff j ε) = range (A.pushOff j ε) := hpush ε ▸ (hfl _).range_comp _
  have hsolve : ∀ (b : Bool) (t u : ℝ), (∃ m : ℤ, Knot.Link.flip b u = Knot.Link.flip b t + m) →
      ∃ m : ℤ, u = t + m := fun b t u ⟨m, hm⟩ => by
    cases b
    · exact ⟨m, hm⟩
    · exact ⟨-m, by simp only [Knot.Link.flip, cond_true] at hm; push_cast; linarith⟩
  refine ⟨ε, φ, ⟨hij, ⟨hε, fun s hs' t => ?_, fun s hs' u hu t v e' => ?_,
    fun k hk' s hs' t u e' => ?_⟩, hs, hφi, hφd, fun k hk' => ?_, fun k hk' => ?_, ?_, ?_,
    fun s hs' t q hq hq' => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hpush, (hA j).2]
    cases hj : r j
    · exact hind s hs' t
    · have hd' : deriv (A.pushOff j s ∘ Knot.Link.flip true) t =
          -deriv (A.pushOff j s) (-t) := deriv_comp_neg _ _
      rw [hd']
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      have := LinearIndependent.pair_iff.1 (hind s hs' (-t)) (-x) y (by
        simpa [Knot.Link.flip] using hxy)
      exact ⟨neg_eq_zero.1 this.1, this.2⟩
  · rw [hpush, hpush] at e'
    obtain ⟨h1, h2⟩ := hinj s hs' u hu _ _ e'
    exact ⟨h1, hsolve _ _ _ h2⟩
  · rw [hpush, (hA k).1] at e'
    exact hdis k hk' s hs' _ _ e'
  · obtain ⟨h1, h2⟩ := hk k hk'
    exact ⟨(hB k).1.trans ((congrArg (fun f => f ∘ Knot.Link.flip (r k)) h1).trans (hA k).1.symm),
      (hB k).2.trans ((congrArg (fun f => f ∘ Knot.Link.flip (r k)) h2).trans (hA k).2.symm)⟩
  · exact (hrg k).symm ▸ hd k hk'
  · exact (congrArg (fun S => φ ⁻¹' S ∩ bandCube) (hrg i)).trans hci
  · exact (congrArg (fun S => φ ⁻¹' S ∩ bandCube) hrp).trans hcp
  · exact fun e' => hann s hs' _ q hq hq' (e'.trans (congrFun (hpush s) t))
  · refine Eq.trans ?_ (hun.trans ?_)
    · exact congrArg (fun f => range f \ φ '' bandCube) hBi.1
    · exact congrArg (fun S => S \ φ '' bandCube) (congrArg₂ (· ∪ ·) (hrg i).symm hrp.symm)
  · exact fun x hx => hcut ⟨(congrArg range hBi.1) ▸ hx.1, hx.2⟩
  · intro t q hq hqt
    obtain ⟨c, hc, h2⟩ := hv₁ t q hq (hqt.trans (congrFun hAi.1 t))
    exact ⟨c, hc, (congrFun hAi.2 t).trans h2⟩
  · intro t q hq hqt
    obtain ⟨c, hc, h2⟩ := hv₂ _ q hq (hqt.trans (congrFun (hpush ε) t))
    exact ⟨c, hc, (congrFun (hA j).2 t).trans h2⟩
  · intro t q hq hqt
    obtain ⟨c, hc, h2⟩ := hv₃ t q hq (hqt.trans (congrFun hBi.1 t))
    exact ⟨c, hc, (congrFun hBi.2 t).trans h2⟩
  · intro t u hn ht
    obtain ⟨c, hc, h2⟩ := hk₁ t u (fun hm => hn ((congrFun hBi.1 t).symm ▸ hm))
      ((congrFun hBi.1 t).symm.trans (ht.trans (congrFun hAi.1 u)))
    exact ⟨c, hc, (congrFun hBi.2 t).trans (h2.trans (congrArg (c • ·) (congrFun hAi.2 u).symm))⟩
  · intro t u hn ht
    obtain ⟨c, hc, h2⟩ := hk₂ t _ (fun hm => hn ((congrFun hBi.1 t).symm ▸ hm))
      ((congrFun hBi.1 t).symm.trans (ht.trans (congrFun (hpush ε) u)))
    exact ⟨c, hc, (congrFun hBi.2 t).trans (h2.trans (congrArg (c • ·) (congrFun (hA j).2 u).symm))⟩
  · intro t u hn ht
    obtain ⟨c, hc, h2⟩ := hdir t u (fun hm => hn ((congrFun hBi.1 t).symm ▸ hm))
      ((congrFun hBi.1 t).symm.trans (ht.trans (congrFun hAi.1 u)))
    refine ⟨c, hc, ((congrArg (fun f => deriv f t) hBi.1).trans h2).trans ?_⟩
    exact congrArg (c • ·) (congrArg (fun f => deriv f u) hAi.1).symm

end Canon.SpatialFramedLink

namespace Kirby

/-- A band sum of two knots of period `2π` read in period one. -/
theorem IsBandSum.bandCurves {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {K₁ K₂ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : IsBandSum b K₁ K₂ K)
    (h₁ : Codirected K K₁) (h₂ : Codirected K K₂) :
    BandCurves (fun t => K₁ 0 (2 * π * t)) (fun t => K₂ 0 (2 * π * t))
      (fun t => K 0 (2 * π * t)) b := by
  obtain ⟨⟨hb, hinj, hd, hl, hr⟩, hdis, hsub, hleft, hright, -⟩ := h
  have hloop : ∀ J : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      IsEmbeddedLoop fun t => J 0 (2 * π * t) := fun J =>
    { smooth := (J.toPeriodOne.smooth (0 : Fin 1))
      periodic := J.toPeriodOne.periodic (0 : Fin 1)
      deriv_ne_zero := J.toPeriodOne.deriv_ne_zero (0 : Fin 1)
      eq_imp := fun s t e => (J.toPeriodOne.eq_imp (0 : Fin 1) (0 : Fin 1) s t e).2 }
  have hcar : ∀ J : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      range (fun t => J 0 (2 * π * t)) = J.carrier := fun J => by
    have hp : Surjective fun t : ℝ => 2 * π * t :=
      fun y => ⟨y / (2 * π), mul_div_cancel₀ y (by positivity)⟩
    rw [show (fun t => J 0 (2 * π * t)) = J 0 ∘ fun t => 2 * π * t from rfl, hp.range_comp,
      Knot.Link.carrier, iUnion_eq_const fun a : Fin 1 => by rw [Fin.fin_one_eq_zero a]]
  have hco : ∀ {J : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}, Codirected K J →
      ∀ s t, K 0 (2 * π * s) = J 0 (2 * π * t) → ∃ c : ℝ, 0 < c ∧
        deriv (fun t => K 0 (2 * π * t)) s = c • deriv (fun t => J 0 (2 * π * t)) t := by
    intro J hJ s t e
    obtain ⟨c, hc, hv⟩ := hJ _ _ e
    refine ⟨c, hc, ?_⟩
    simp only [mfderiv_eq_fderiv] at hv
    rw [Knot.Link.deriv_curve_comp_const_mul, Knot.Link.deriv_curve_comp_const_mul, smul_comm c,
      ← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (2 * π) • v) hv
  exact
    { left := hloop K₁
      right := hloop K₂
      sum := hloop K
      smooth := hb.contDiff
      injOn := hinj
      injective_fderiv := fun p hp => by rw [← mfderiv_eq_fderiv]; exact hd p hp
      mem_left := fun p hp => by rw [hcar]; exact hl p hp
      mem_right := fun p hp => by rw [hcar]; exact hr p hp
      ne := fun s t e => Set.disjoint_left.1 hdis (hcar K₁ ▸ mem_range_self (f := fun t =>
        K₁ 0 (2 * π * t)) s) (hcar K₂ ▸ ⟨t, e.symm⟩)
      sum_subset := fun θ => by rw [hcar, hcar]; exact hsub (hcar K ▸ mem_range_self θ)
      left_subset := fun t ht => hcar K ▸ hleft ⟨hcar K₁ ▸ mem_range_self t, ht⟩
      right_subset := fun t ht => hcar K ▸ hright ⟨hcar K₂ ▸ mem_range_self t, ht⟩
      left_codirected := hco h₁
      right_codirected := hco h₂ }

/-- Framed links of period one isotopic with their numberings give isotopic links in the
sphere. -/
theorem isotopicB_toSphere_of_isIsotopicVia {n : ℕ} {F G : Canon.SpatialFramedLink}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {a : Fin n ≃ Fin F.numComponents}
    (hK : ∀ l t, F.curve (a l) t = K l (2 * π * t))
    {c : Fin F.numComponents ≃ Fin G.numComponents} (h : F.IsIsotopicVia G c) :
    K.toSphere.IsotopicB (Knot.IntFramedLink.ofPeriodOne G (a.trans c)).toSphere.toLink := by
  obtain ⟨ψ, r, hψ, -⟩ := h
  exact (Knot.Link.isotopicB_ofPeriodOne (a.trans c) ψ (fun l => r (a l)) fun l t => by
    refine Eq.trans (congrArg (ψ.toFun 1) ?_) (hψ (a l) t)
    exact (hK l t).symm).toSphere

/-- A knot that runs in the direction of another one and of that one reversed meets it
nowhere. -/
theorem Codirected.reorient_false {m n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin m} {l : Fin n}
    {ε : Fin m → Bool} (h : Codirected (L'.component l) (L.component i))
    (h' : Codirected (L'.component l) ((L.reorient ε).component i)) {s t : ℝ}
    (hst : L' l s = L i t) : ε i = false := by
  by_contra hε
  rw [Bool.not_eq_false] at hε
  obtain ⟨c, hc, hv⟩ := h s t hst
  obtain ⟨c', hc', hv'⟩ := h' s (-t) (by
    show L' l s = L i (Knot.Link.flip (ε i) (-t))
    rw [hε, Knot.Link.flip_true, neg_neg]
    exact hst)
  have key : ∀ (x y : EuclideanSpace ℝ (Fin 3)) {c c' : ℝ}, 0 < c → 0 < c' → x = c • y →
      x = c' • -y → y = 0 := fun x y c c' hc hc' e e' => by
    have h0 : (c + c') • y = 0 := by
      rw [add_smul, ← e, e', smul_neg, neg_add_cancel]
    exact (smul_eq_zero.1 h0).resolve_left (by positivity)
  have hneg : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => L i (-u)) (-t) (1 : ℝ) =
      -mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ) := by
    have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i ∘ fun u : ℝ => -u) (-t) =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) (- -t)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => -u) (-t)) :=
      mfderiv_comp (-t) ((L.contMDiff i).mdifferentiable (by simp) _)
        ((Knot.Link.contMDiff_flip true).mdifferentiable (by simp) _)
    have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => -u) (-t) = -ContinuousLinearMap.id ℝ ℝ := by
      rw [mfderiv_eq_fderiv]
      exact (hasFDerivAt_id (-t)).neg.fderiv
    refine (congrArg (fun φ => φ (1 : ℝ)) (h3.trans (congrArg _ h4))).trans ?_
    show (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) (- -t)) (-(1 : ℝ)) = _
    rw [neg_neg]
    exact map_neg _ _
  have he : ((L.reorient ε).component i) 0 = fun u : ℝ => L i (-u) := funext fun u => by
    show L i (Knot.Link.flip (ε i) u) = _
    rw [hε, Knot.Link.flip_true]
  rw [he] at hv'
  have h0 := key _ _ hc hc' hv
      (hv'.trans (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => c' • x) hneg))
  refine L.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring ?_)
  exact h0

/-- **A handle slide of the sphere is an oriented band slide in space.** Only the sliding
component may change its direction, and it does not when the new component runs along it. -/
theorem IsHandleSlideAt.exists_isOrientedBandSlide {m n : ℕ} {e : Fin m ≃ Fin n} {i j : Fin m}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsHandleSlideAt e i j L L') :
    ∃ (δ : Bool) (A B : Canon.SpatialFramedLink) (a : Fin m ≃ Fin A.numComponents)
      (b : Fin n ≃ Fin B.numComponents),
      (Codirected (L'.toLink.component (e i)) (L.toLink.component i) → δ = false) ∧
      (L.toLink.reorient (update (fun _ => false) i δ)).IsotopicB
        (Knot.IntFramedLink.ofPeriodOne A a).toSphere.toLink ∧
      (∀ k, L.framing k = A.framingNumber (a k)) ∧
      L'.toLink.IsotopicB (Knot.IntFramedLink.ofPeriodOne B b).toSphere.toLink ∧
      (∀ k, L'.framing k = B.framingNumber (b k)) ∧
      A.IsOrientedBandSlide B ((a.symm.trans e).trans b) (a i) (a j) := by
  classical
  obtain ⟨K, K', ε, T, b, hLK, hKf, hLK', hKf', hij, hco₀, hkeep, hlk, hmiss, htor, hsum, hc₁, hc₂,
    hfr⟩ := h.exists_space
  obtain ⟨-, -, ε₀, T₀, b₀, -, -, -, hsum₀, -⟩ := id h
  -- the links of period one
  let η : Fin m → Bool := fun k => if k = i then ε i else if k = j then ε j else false
  let η' : Fin n → Bool := fun l => if l = e j then ε j else false
  obtain ⟨v, hv, hvn⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply
    (K.toLink.reorient η).toPeriodOne K.framing
  obtain ⟨v', hv', hvn'⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply
    (K'.toLink.reorient η').toPeriodOne K'.framing
  let F : Canon.SpatialFramedLink := ⟨(K.toLink.reorient η).toPeriodOne, v, hv⟩
  let G : Canon.SpatialFramedLink := ⟨(K'.toLink.reorient η').toPeriodOne, v', hv'⟩
  have hηi : η i = ε i := if_pos rfl
  have hηj : η j = ε j := by simp [η, hij.symm]
  have hη' : ∀ k, k ≠ i → η' (e k) = η k := fun k hk => by
    by_cases hkj : k = j
    · subst hkj; simp [η', hηj]
    · simp [η', η, hk, hkj]
  have hη'i : η' (e i) = false := by simp [η', hij]
  have hFi : F.curve i = fun t => ((K.toLink.reorient ε).component i) 0 (2 * π * t) := funext
    fun t => congrArg (fun b => K.toLink i (Knot.Link.flip b (2 * π * t))) hηi
  have hFj : ∀ t, F.curve j t = (K.toLink.reorient ε) j (2 * π * t) := fun t =>
    congrArg (fun b => K.toLink j (Knot.Link.flip b (2 * π * t))) hηj
  have hGi : G.curve (e i) = fun t => (K'.toLink.component (e i)) 0 (2 * π * t) := funext fun t =>
    congrArg (fun b => K'.toLink (e i) (Knot.Link.flip b (2 * π * t))) hη'i
  have hFr : ∀ k, range (F.curve k) = range (K.toLink k) := fun k => by
    have hs : Surjective fun t : ℝ => Knot.Link.flip (η k) (2 * π * t) := fun y =>
      ⟨Knot.Link.flip (η k) y / (2 * π), by
        simp [mul_div_cancel₀ _ (show (2 * π) ≠ 0 by positivity), Knot.Link.flip_flip]⟩
    exact hs.range_comp (K.toLink k)
  let P : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := T.toPeriodOne j
  have hopen := T.isOpenTubeFamily_toPeriodOne
  have hP : IsSmoothTubeMap P :=
    { smooth := hopen.smooth j
      periodic := hopen.periodic j
      eq_imp := fun p q e' => (hopen.eq_imp j j p q e').2
      deriv_bijective := hopen.deriv_bijective j }
  have hcore : ∀ t, P (t, 0) = F.curve j t := fun t => (T.core j _).trans (hFj t).symm
  have hPne : ∀ k, k ≠ j → ∀ t, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ s,
      P (t, z) ≠ F.curve k s := fun k hk t z _ s e' => by
    obtain ⟨u, hu⟩ : F.curve k s ∈ range ((K.toLink.reorient ε) k) := by
      have h1 : F.curve k s ∈ range (K.toLink k) := hFr k ▸ mem_range_self s
      obtain ⟨u, hu⟩ := h1
      exact ⟨Knot.Link.flip (ε k) u, by
        rw [Knot.Link.reorient_apply, Knot.Link.flip_flip, hu]⟩
    exact hk (T.injective (i := j) (j := k) (e'.trans (hu.symm.trans (T.core k u).symm))).1.symm
  have hd : Canon.AreDisjointLoops (F.curve j) fun t => P (t, 1) := by
    have := hopen.areDisjointLoops j (c := 1) one_ne_zero
    rw [show F.curve j = (K.toLink.reorient ε).toPeriodOne.curve j from funext hFj]
    simpa [P] using this
  have hnum : Canon.linkingNumber hd = F.framingNumber j := by
    refine Eq.trans ?_ (hlk.trans (hvn j).symm)
    have hj : F.curve j = (K.toLink.reorient ε).toPeriodOne.curve j := funext hFj
    rw [← T.linkingNumber_toPeriodOne j (hj ▸ hd)]
    congr 1
  have hB : BandCurves (F.curve i) (fun t => P (t, 1)) (G.curve (e i)) b := by
    rw [hFi, hGi]
    exact hsum.bandCurves hc₁ hc₂
  have hlink : F.linkingMatrix i j = (K.toLink.reorient ε).linkingNumber i j := by
    refine (dif_neg hij).trans ?_
    refine (Knot.Link.linkingNumber_toPeriodOne (K.toLink.reorient η) hij).trans ?_
    rw [Knot.Link.linkingNumber, Knot.Link.linkingNumber, if_neg hij, if_neg hij]
    congr 1 <;> funext t
    · exact congrArg (fun b => K.toLink i (Knot.Link.flip b t)) hηi
    · exact congrArg (fun b => K.toLink j (Knot.Link.flip b t)) hηj
  obtain ⟨A, B, a, c, hFA, hGB, hAB⟩ :=
      exists_isOrientedBandSlide_of_band (F := F) (G := G) e (i := i) (j := j) hij hP hcore
    hPne hB (fun k hk => funext fun t => by
      show K'.toLink (e k) (Knot.Link.flip (η' (e k)) (2 * π * t)) =
        K.toLink k (Knot.Link.flip (η k) (2 * π * t))
      rw [(hkeep k hk).1, hη' k hk])
    (fun p hp k hk => hFr k ▸ hmiss p hp k hk)
    (fun p hp t z hz e' => htor p hp ⟨(2 * π * t, z), ⟨trivial, hz⟩, e'⟩)
    hd hnum (fun k hk => (hvn' (e k)).trans ((hkeep k hk).2.trans (hvn k).symm))
    (by rw [hlink]; exact (hvn' (e i)).trans (by rw [hfr, hvn i, hvn j]))
  -- put the second component back in its direction
  let r : Fin A.numComponents → Bool := fun k => if k = a j then ε j else false
  let q : Fin B.numComponents → Bool := r ∘ ((a.symm.trans e).trans c).symm
  have hri : r (a i) = false := if_neg fun h' => hij (a.injective h')
  have hiso₁ : (L.toLink.reorient (update (fun _ => false) i (ε i))).IsotopicB
      (Knot.IntFramedLink.ofPeriodOne (A.reverseComponents r) a).toSphere.toLink := by
    have hFA' := hFA.reverseComponents r
    have hcur : ∀ (l : Fin m) t, (F.reverseComponents (r ∘ a)).curve l t =
        (K.toLink.reorient (update (fun _ => false) i (ε i))) l (2 * π * t) := fun l t => by
      refine (congrFun (F.reverseComponents_eq_comp (r ∘ a) l).1 t).trans ?_
      show K.toLink l (Knot.Link.flip (η l) (2 * π * Knot.Link.flip (r (a l)) t)) = _
      show _ = K.toLink l (Knot.Link.flip (update (fun _ => false) i (ε i) l) (2 * π * t))
      congr 1
      have hra : r (a l) = if l = j then ε j else false :=
        if_congr a.injective.eq_iff rfl rfl
      rw [hra]
      rcases eq_or_ne l i with hl | hl
      · rw [if_neg (hl ▸ hij), hl, hηi, Function.update_self, Knot.Link.flip_false]
      · rw [Function.update_of_ne hl, Knot.Link.flip_false]
        rcases eq_or_ne l j with hl' | hl'
        · rw [if_pos hl', hl', hηj]
          cases ε j <;> simp [Knot.Link.flip]
        · rw [if_neg hl', show η l = false from (if_neg hl).trans (if_neg hl'),
            Knot.Link.flip_false, Knot.Link.flip_false]
    have hK : (L.toLink.reorient (update (fun _ => false) i (ε i))).IsotopicB
        (K.toLink.reorient (update (fun _ => false) i (ε i))).toSphere := by
      rw [Knot.Link.toSphere_reorient]
      exact hLK.reorient _
    exact hK.trans (isotopicB_toSphere_of_isIsotopicVia (F := F.reverseComponents (r ∘ a))
      (a := Equiv.refl (Fin m)) hcur hFA')
  have hiso₂ : L'.toLink.IsotopicB
      (Knot.IntFramedLink.ofPeriodOne (B.reverseComponents q) c).toSphere.toLink := by
    have hGB' := hGB.reverseComponents q
    have hcur : ∀ (l : Fin n) t, (G.reverseComponents (q ∘ c)).curve l t =
        K'.toLink l (2 * π * t) := fun l t => by
      refine (congrFun (G.reverseComponents_eq_comp (q ∘ c) l).1 t).trans ?_
      obtain ⟨k, rfl⟩ := e.surjective l
      show K'.toLink (e k) (Knot.Link.flip (η' (e k)) (2 * π * Knot.Link.flip (q (c (e k))) t)) = _
      have hqc : q (c (e k)) = if k = j then ε j else false := by
        show r (((a.symm.trans e).trans c).symm (c (e k))) = _
        have hk' : ((a.symm.trans e).trans c).symm (c (e k)) = a k :=
          (Equiv.symm_apply_eq _).2 (congrArg (fun x => c (e x)) (a.symm_apply_apply k).symm)
        exact (congrArg r hk').trans (if_congr a.injective.eq_iff rfl rfl)
      congr 1
      rw [hqc]
      rcases eq_or_ne k j with hk | hk
      · rw [if_pos hk, show η' (e k) = ε j from if_pos (congrArg e hk)]
        cases ε j <;> simp [Knot.Link.flip]
      · rw [if_neg hk, show η' (e k) = false from if_neg (e.injective.ne hk),
          Knot.Link.flip_false, Knot.Link.flip_false]
    exact hLK'.trans (isotopicB_toSphere_of_isIsotopicVia (F := G.reverseComponents (q ∘ c))
      (a := Equiv.refl (Fin n)) hcur hGB')
  have hf₁ : ∀ k, L.framing k = (A.reverseComponents r).framingNumber (a k) := fun k => by
    obtain ⟨ψ, g, hψ, hg⟩ := hFA
    refine ((congrFun hKf k).symm.trans ((hvn k).symm.trans
      (Canon.SpatialFramedLink.framingNumber_eq_of_isotopy a ψ g hψ hg k).symm)).trans ?_
    exact (A.framingNumber_reverseComponents r (a k)).symm
  have hf₂ : ∀ k, L'.framing k = (B.reverseComponents q).framingNumber (c k) := fun k => by
    obtain ⟨ψ, g, hψ, hg⟩ := hGB
    refine ((congrFun hKf' k).symm.trans ((hvn' k).symm.trans
      (Canon.SpatialFramedLink.framingNumber_eq_of_isotopy c ψ g hψ hg k).symm)).trans ?_
    exact (B.framingNumber_reverseComponents q (c k)).symm
  refine ⟨ε i, A.reverseComponents r, B.reverseComponents q, a, c, fun hco => ?_, hiso₁, hf₁,
    hiso₂, hf₂, hAB.reverseKept r hri⟩
  -- a point at which the new component meets the component that slides
  obtain ⟨⟨-, hinj, -, hl, -⟩, -, -, hleft, -, -⟩ := hsum₀
  have h0 : b₀ (0, 0) ∈ ((L.toLink.reorient ε₀).component i).carrier :=
    (hl _ ⟨le_rfl, zero_le_one⟩).2 rfl
  have hedge : b₀ (0, 0) ∉ b₀ '' {p | p.1 = 0 ∧ p.2 ∈ Ioo (0 : ℝ) 1} := by
    rintro ⟨p, ⟨hp₁, hp₂⟩, hp⟩
    have hmem : p ∈ Icc (0 : ℝ × ℝ) 1 :=
      ⟨⟨hp₁.ge, hp₂.1.le⟩, ⟨hp₁.le.trans zero_le_one, hp₂.2.le⟩⟩
    exact hp₂.1.ne' (congrArg Prod.snd (hinj hmem ⟨le_rfl, zero_le_one⟩ hp))
  obtain ⟨a', t, ht⟩ := mem_iUnion.1 h0
  obtain ⟨b', s, hs⟩ := mem_iUnion.1 (hleft ⟨h0, hedge⟩)
  exact hco.reorient_false hco₀ (s := s) (t := Knot.Link.flip (ε₀ i) t) (hs.trans ht.symm)

end Kirby

end
