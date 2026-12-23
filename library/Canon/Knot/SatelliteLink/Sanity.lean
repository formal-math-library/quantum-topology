/-
Tests for satellites and parallels of knots.
-/
import Canon.Knot.SatelliteLink
import Canon.Knot.Cable
import Canon.Knot.WhiteheadDouble
import Canon.Knot.WhiteheadDouble.Sanity
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.GreatCircleLinking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.ParallelExistence
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Knot.SatelliteLink.Scale
import Canon.Lemmas.Knot.SatelliteLinkUnique
import Canon.Lemmas.Knot.TubeCurve

/-!
# Tests for `Knot.IsSatelliteLink` and `Knot.IsParallelLink`

* The choice of the tube is harmless: the satellites of a framed link by a pattern are isotopic.
* Every framed link is its own satellite by the cores; the cores of a companion with framing `f`
  moved off the centre are the parallels with framing `f`, and two of them have linking number
  the framing of their component, so the framing of the companion counts.
* With the Whitehead pattern the satellites are the Whitehead doubles.
* Every knot has parallels for every framing and every number of copies; the single copy is the
  knot itself, every copy of `IsParallelLink` starts with the knot, and two copies have linking
  number the framing, so parallels with different framings differ.
* With the torus pattern of type `(p, q)` the satellites are the cables of `Knot.IsCable`.
* A satellite decorating one component is one of that component with its own framing, whatever
  the framings of the others.
* The size of the pattern in the disc is harmless: it may be shrunk towards the cores.
* The pattern of a satellite is made of closed curves: each goes a whole number of times around
  its solid torus and stays in a smaller concentric one.
-/

namespace Knot

open scoped Manifold ContDiff
open Metric (sphere)

variable {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m k : ℕ}
  {l : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {φ : Fin l → ℤ}
  {c : Fin m → Fin l} {P : Fin m → ℝ → ℝ × ℂ}
  {S S' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- Two satellites of a framed link by one pattern are isotopic. -/
theorem IsSatelliteLink.isotopicB (h : IsSatelliteLink o L φ c P S)
    (h' : IsSatelliteLink o L φ c P S') : S.IsotopicB S' := by
  obtain ⟨hP, -, A, hfA, hoA, D, hD, hS⟩ := h
  obtain ⟨-, -, B, hfB, hoB, D', hD', hS'⟩ := h'
  exact hS.trans ((A.isotopicB_of_families B c φ (fun j => hfA _) (fun j => hfB _) hoA hoB hP
    hD' hD).symm.trans hS'.symm)

/-- A link isotopic to a satellite is a satellite by the same pattern. -/
theorem IsSatelliteLink.of_isotopic (h : IsSatelliteLink o L φ c P S) (h' : S'.IsotopicB S) :
    IsSatelliteLink o L φ c P S' := by
  obtain ⟨hP, hn, T, hz, ho, D, hD, hS⟩ := h
  exact ⟨hP, hn, T, hz, ho, D, hD, h'.trans hS⟩

/-- Every link has a tube with any given framings that preserves orientation. -/
theorem Tube.exists_hasFraming_preservesOrientation
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) (φ : Fin l → ℤ) :
    ∃ T : Tube L, (∀ j, T.HasFraming j (φ j)) ∧ T.PreservesOrientation o := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T₀, -, -, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  obtain ⟨T, hz, ho, -⟩ := Tube.exists_isZeroFramed_preservesOrientation T₀ o
  refine ⟨T.twist φ, fun j => ?_, fun j => (Tube.twist_preserves_iff φ).2 (ho j)⟩
  have h := (T.hasFraming_twist_iff φ j 0).2 ((T.isZeroFramed_iff_forall_hasFraming_zero).1 hz j)
  rwa [zero_add] at h

/-- Every framed link is its satellite by the cores of the solid tori, one on each component. -/
theorem isSatelliteLink_cores_iff (S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) :
    IsSatelliteLink o L φ id (fun _ s => (s, (0 : ℂ))) S ↔ S.IsotopicB L := by
  constructor
  · rintro ⟨-, -, T, -, -, D, hD, hS⟩
    obtain rfl : D = L := Link.ext fun j t => by rw [hD, id_eq, T.core]
    exact hS
  · intro h
    obtain ⟨T, hf, ho⟩ := Tube.exists_hasFraming_preservesOrientation o L φ
    exact ⟨fun _ => contDiff_id.prodMk contDiff_const, fun _ _ => by norm_num, T, hf, ho, L,
      fun i t => (T.core i t).symm, h⟩

/-- The satellite depends only on the isotopy class of the companion. -/
theorem IsSatelliteLink.of_isotopic_companion
    {K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSatelliteLink o K 0 (fun _ => 0) P S) (hK : K.IsotopicB K') :
    IsSatelliteLink o K' 0 (fun _ => 0) P S := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  obtain ⟨hP, hn, T, hz, ho, D, hD, hS⟩ := isSatelliteLink_knot_iff.1 h
  obtain rfl : K.mapDiffeo (ψ 1) = K' := Link.ext hψ1
  refine isSatelliteLink_knot_iff.2 ⟨hP, hn, T.mapDiffeo (ψ 1), (T.isZeroFramed_mapDiffeo_iff _).2 hz,
    ho.mapDiffeo (o.preserves_of_diffeomorph_family ψ hψ hψ0 1), D.mapDiffeo (ψ 1),
    fun i s => ?_, hS.trans ?_⟩
  · rw [Link.mapDiffeo_apply, hD i s]
    rfl
  · exact Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩

/-- With the twisted Whitehead pattern the satellites are the Whitehead doubles. -/
theorem isSatelliteLink_whiteheadPattern_iff (t : ℤ) (b : Bool)
    (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsSatelliteLink o K 0 (fun _ => 0) (fun _ => whiteheadPattern t b) D ↔
      IsWhiteheadDouble o K t b D := by
  rw [isSatelliteLink_knot_iff]
  constructor
  · rintro ⟨-, -, T, hz, ho, D', hD', h⟩
    exact ⟨T, hz, ho, D', fun s => hD' 0 s, h⟩
  · rintro ⟨T, hz, ho, D', hD', h⟩
    refine ⟨fun _ => contDiff_whiteheadPattern t b, fun _ s => ?_, T, hz, ho, D', fun i s => ?_, h⟩
    · rw [norm_whiteheadPattern_snd]
      exact norm_whiteheadClasp_snd_lt_one b s
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hD' s

/-- The first copy of a parallel is the knot, with its direction. -/
theorem IsParallelLink.component_zero_isotopicB {f : ℤ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    (h : IsParallelLink o f K L) : (L.component 0).IsotopicB K := by
  obtain ⟨-, -, T, -, -, D, hD, hL⟩ := isSatelliteLink_knot_iff.1 h
  have e : D.component 0 = K := Link.ext fun j t => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    show D 0 t = K 0 t
    rw [hD, ← T.core 0 t]
    simp [parallelPattern]
  rw [← e]
  exact hL.component 0

/-- The parallel with one copy is the knot. -/
theorem isParallelLink_one_iff (f : ℤ)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsParallelLink o f K L ↔ L.IsotopicB K := by
  have key : ∀ D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, D.component 0 = D :=
    fun D => Link.ext fun j t => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
  constructor
  · intro h
    have h' := IsParallelLink.component_zero_isotopicB (k := 0) h
    rwa [key] at h'
  · intro h
    obtain ⟨L', hL'⟩ := exists_isParallelLink o K 1 f
    have h' := IsParallelLink.component_zero_isotopicB (k := 0) hL'
    rw [key] at h'
    exact hL'.of_isotopic (h.trans h'.symm)

/-- In the standard 3-sphere every two copies of a parallel have linking number the framing. -/
theorem IsParallelLink.sphereLinkingNumber_eq {f : ℤ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : IsParallelLink (Manifold.sphereOrientation 3) f K L) {i j : Fin k} (hij : i < j) :
    L.sphereLinkingNumber i j = f := by
  obtain ⟨-, -, T, hz, ho, D, hD, hL⟩ := isSatelliteLink_knot_iff.1 h
  set T' := T.twist fun _ => f
  let e : Fin 2 ↪ Fin k := ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [hij.ne, hij.ne']⟩
  let r : ℝ → Fin 2 → ℝ := fun u c =>
    if c = 0 then (1 - Real.smoothTransition u) * ((i : ℕ) / k)
    else (1 - Real.smoothTransition u) * ((j : ℕ) / k) + Real.smoothTransition u
  let a : ℝ → Fin 2 → ℂ := fun u c => (r u c : ℂ)
  have hgap : ∀ u : ℝ, (1 - Real.smoothTransition u) * ((i : ℕ) / k : ℝ) <
      (1 - Real.smoothTransition u) * ((j : ℕ) / k) + Real.smoothTransition u := by
    intro u
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have hk : (0 : ℝ) < k := Nat.cast_pos.2 i.pos
    have hd : ((i : ℕ) / k : ℝ) < ((j : ℕ) : ℝ) / k :=
      div_lt_div_of_pos_right (Nat.cast_lt.2 hij) hk
    rcases h0.eq_or_lt with h2 | h2
    · rw [← h2]
      linarith
    · nlinarith
  have ha : ∀ u, Function.Injective (a u) := by
    intro u c d hcd
    have hr : r u c = r u d := Complex.ofReal_injective hcd
    have := hgap u
    fin_cases c <;> fin_cases d <;> simp [r] at hr ⊢ <;> linarith
  choose F hF using fun u => T'.exists_constLink (a u) (ha u)
  have hFs : Link.IsSmoothFamily F := by
    intro c
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 c := by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      refine Complex.ofRealCLM.contDiff.comp (?_ : ContDiff ℝ ∞ fun p : ℝ × ℝ => r p.1 c)
      by_cases hc : c = 0
      · simp only [r, if_pos hc]
        exact (contDiff_const.sub h1).mul contDiff_const
      · simp only [r, if_neg hc]
        exact ((contDiff_const.sub h1).mul contDiff_const).add h1
    refine ((T'.contMDiff 0).comp ((Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Link.contMDiff_prod_iff_contDiff.2 hc))).congr fun p => ?_
    exact hF p.1 c p.2
  have h0 : F 0 = D.sublink e := Link.ext fun c t => by
    rw [hF]
    show _ = D (e c) t
    rw [hD, Tube.apply_parallelPattern]
    fin_cases c <;> simp [a, r, e, T', Real.smoothTransition.zero] <;> rfl
  have h1 : F 1 = T'.corePair 0 := Link.ext fun c t => by
    rw [hF]
    fin_cases c <;> simp [a, r, T', Tube.corePair, Real.smoothTransition.one]
  have hiso : (D.sublink e).IsotopicB (T'.corePair 0) := by
    rw [← h0, ← h1]
    exact Link.isotopic_of_isSmoothFamily hFs 0 1
  rw [hL.sphereLinkingNumber_eq]
  have h2 := hiso.sphereLinkingNumber_eq 0 1
  rw [Link.sphereLinkingNumber_sublink,
    Tube.sphereLinkingNumber_corePair_twist_of_isZeroFramed hz ho] at h2
  exact h2

/-- The 2-parallels of a knot with framings `f` and `g` are different links unless `f = g`; in
particular the parallel with framing `1` is not one with framing `0`. -/
theorem exists_isParallelLink_not (f g : ℤ) (hfg : f ≠ g) :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      IsParallelLink (Manifold.sphereOrientation 3) f K L ∧
        ¬ IsParallelLink (Manifold.sphereOrientation 3) g K L := by
  obtain ⟨L, hL⟩ := exists_isParallelLink (Manifold.sphereOrientation 3) K 2 f
  refine ⟨L, hL, fun h => hfg ?_⟩
  rw [← hL.sphereLinkingNumber_eq (i := 0) (j := 1) (by decide),
    h.sphereLinkingNumber_eq (i := 0) (j := 1) (by decide)]

/-- The copies of the core off the centre of a knot with framing `f` are its parallels with
framing `f`: the framing of the companion is that of the parallel. -/
theorem isSatelliteLink_constPattern_iff_isParallelLink (f : ℤ)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    IsSatelliteLink o K (fun _ => f) (fun _ => 0) (fun i s => (s, ((i : ℕ) : ℂ) / k)) L ↔
      IsParallelLink o f K L := by
  have hn : ∀ i : Fin k, ‖((i : ℕ) : ℂ) / k‖ < 1 := fun i => by
    simpa [parallelPattern] using norm_parallelPattern_lt_one k 0 i 0
  rw [IsParallelLink, isSatelliteLink_knot_iff]
  constructor
  · rintro ⟨-, -, T, hf, ho, D, hD, h⟩
    refine ⟨contDiff_parallelPattern k f, norm_parallelPattern_lt_one k f, T.twist fun _ => -f,
      ?_, fun j => (Tube.twist_preserves_iff _).2 (ho j), D, fun i s => ?_, h⟩
    · rw [Tube.isZeroFramed_iff_forall_hasFraming_zero]
      intro j
      have := (T.hasFraming_twist_iff (fun _ => -f) j f).2 (hf j)
      rwa [add_neg_cancel] at this
    · rw [hD, parallelPattern, Tube.twist_apply, mul_left_comm, ← Complex.exp_add]
      push_cast
      simp
  · rintro ⟨-, -, T, hz, ho, D, hD, h⟩
    refine ⟨fun _ => contDiff_id.prodMk contDiff_const, fun i _ => hn i, T.twist fun _ => f,
      fun j => ?_, fun j => (Tube.twist_preserves_iff _).2 (ho j), D, fun i s => ?_, h⟩
    · have := (T.hasFraming_twist_iff (fun _ => f) j 0).2
        ((T.isZeroFramed_iff_forall_hasFraming_zero).1 hz j)
      rwa [zero_add] at this
    · rw [hD, Tube.apply_parallelPattern]

/-- Two copies of one component of the companion have the linking number that is its framing. -/
theorem sphereLinkingNumber_of_isSatelliteLink_constPattern {k : ℕ} (f : ℤ)
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : IsSatelliteLink (Manifold.sphereOrientation 3) K (fun _ => f) (fun _ => 0)
      (fun i s => (s, ((i : ℕ) : ℂ) / k)) L) {i j : Fin k} (hij : i < j) :
    L.sphereLinkingNumber i j = f :=
  ((isSatelliteLink_constPattern_iff_isParallelLink f L).1 h).sphereLinkingNumber_eq hij

/-- In the standard 3-sphere the `(p, q)`-cables are the satellites by the torus curve of type
`(p, q)` inside the solid torus. -/
theorem isCable_iff_isSatelliteLink (p q : ℤ)
    (C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsCable p q K C ↔ IsSatelliteLink (Manifold.sphereOrientation 3) K 0 (fun _ => 0)
      (fun _ t => ((q : ℝ) * t, (1 / 2 : ℂ) * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I))) C := by
  have hh : (1 / 2 : ℂ) ≠ 0 := by norm_num
  rw [isSatelliteLink_knot_iff]
  constructor
  · rintro ⟨T, hz, ho, C', hC', h⟩
    have hpq : IsCoprime p q := by
      by_contra hc
      exact T.not_torus_of_not_isCoprime 0 1 hc C' fun t => by rw [hC' t, one_mul]
    have e : C' = T.torusKnot 0 p q 1 one_ne_zero hpq := Link.ext fun j t => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [hC' t, Tube.torusKnot_apply, one_mul]
    refine ⟨fun _ => (contDiff_const.mul contDiff_id).prodMk (contDiff_const.mul
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
          contDiff_const).cexp), fun _ t => ?_, T, hz, ho, T.torusKnot 0 p q (1 / 2) hh hpq,
      fun i t => ?_, (e ▸ h).trans (T.torusKnot_isotopic 0 p q one_ne_zero hh hpq)⟩
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
      norm_num
    · rw [Tube.torusKnot_apply]
  · rintro ⟨-, -, T, hz, ho, D, hD, h⟩
    have hpq : IsCoprime p q := by
      by_contra hc
      exact T.not_torus_of_not_isCoprime 0 (1 / 2) hc D fun t => hD 0 t
    have e : D = T.torusKnot 0 p q (1 / 2) hh hpq := Link.ext fun j t => by
      rw [hD, Tube.torusKnot_apply]
    exact ⟨T, hz, ho, T.torusKnot 0 p q 1 one_ne_zero hpq,
      fun t => by rw [Tube.torusKnot_apply, one_mul],
      (e ▸ h).trans (T.torusKnot_isotopic 0 p q hh one_ne_zero hpq)⟩

/-- A satellite that decorates only the component `j` of a companion is a satellite of that
component alone, framed as it is in the companion. -/
theorem IsSatelliteLink.component {j : Fin l} (h : IsSatelliteLink o L φ (fun _ => j) P S) :
    IsSatelliteLink o (L.component j) (fun _ => φ j) (fun _ => 0) P S := by
  obtain ⟨hP, hn, T, hf, ho, D, hD, hS⟩ := h
  let T' : Tube (L.component j) :=
    { toFun := fun _ => T j
      contMDiff' := fun _ => T.contMDiff j
      periodic' := fun _ => T.periodic j
      mfderiv_injective' := fun _ => T.mfderiv_injective j
      injective' := fun a b _ _ _ _ e => ⟨Subsingleton.elim a b, (T.injective e).2⟩
      core' := fun _ => T.core j }
  exact ⟨hP, hn, T', fun _ => hf j, fun _ => ho j, D, hD, hS⟩

/-- So in the standard 3-sphere the copies of the component `j` have the linking number `φ j`,
whatever the framings of the other components are. -/
theorem sphereLinkingNumber_of_isSatelliteLink_component {l k : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {φ : Fin l → ℤ} (j : Fin l)
    {S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : IsSatelliteLink (Manifold.sphereOrientation 3) L φ (fun _ => j)
      (fun i s => (s, ((i : ℕ) : ℂ) / k)) S) {a b : Fin k} (hab : a < b) :
    S.sphereLinkingNumber a b = φ j :=
  sphereLinkingNumber_of_isSatelliteLink_constPattern (φ j) h.component hab

/-- A pattern is made of closed curves in the interior of its solid torus: the curve `P i` goes
a whole number `w` of times around the torus in each period and stays in a smaller concentric
solid torus. -/
theorem IsSatelliteLink.pattern_closed (h : IsSatelliteLink o L φ c P S) (i : Fin m) :
    ∃ (w : ℤ) (r : ℝ), r < 1 ∧ ∀ s, P i (s + 2 * Real.pi) = P i s + ((w : ℝ) * (2 * Real.pi), 0) ∧
      ‖(P i s).2‖ ≤ r := by
  obtain ⟨hP, hn, T, -, -, D, hD, -⟩ := h
  have hstep : ∀ s, (P i (s + 2 * Real.pi)).2 = (P i s).2 ∧
      ∃ k : ℤ, (P i (s + 2 * Real.pi)).1 - (P i s).1 = k * (2 * Real.pi) := fun s => by
    have e : T (c i) (P i (s + 2 * Real.pi)) = T (c i) (P i s) := by
      rw [← hD, ← hD]
      exact D.periodic' i s
    exact ⟨(T.injective e).2.1, (T.injective e).2.2⟩
  have hc := (hP i).continuous
  obtain ⟨w, hw⟩ : ∃ w : ℤ, ∀ s,
      (P i (s + 2 * Real.pi)).1 - (P i s).1 = (w : ℝ) * (2 * Real.pi) := by
    choose k hk using fun s => (hstep s).2
    have hval : ∀ s, (k s : ℝ) =
        ((P i (s + 2 * Real.pi)).1 - (P i s).1) / (2 * Real.pi) := fun s => by
      rw [hk, mul_div_cancel_right₀]
      positivity
    have hk' : Continuous k := by
      rw [(Int.isClosedEmbedding_coe_real.isEmbedding).continuous_iff, Function.comp_def]
      simp only [hval]
      fun_prop
    obtain ⟨w, hw⟩ : ∃ w, ∀ s, k s = w :=
      ⟨k 0, fun s => PreconnectedSpace.constant inferInstance hk'⟩
    exact ⟨w, fun s => by rw [hk, hw]⟩
  have hper : Function.Periodic (fun s => ‖(P i s).2‖) (2 * Real.pi) := fun s => by
    simp only [(hstep s).1]
  obtain ⟨u, -, hu⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMaxOn
    (Set.nonempty_Icc.2 (by positivity)) (by fun_prop : Continuous fun s => ‖(P i s).2‖).continuousOn
  refine ⟨w, ‖(P i u).2‖, hn i u, fun s => ⟨Prod.ext ?_ ?_, ?_⟩⟩
  · rw [Prod.fst_add]
    linarith [hw s]
  · simp [(hstep s).1]
  · obtain ⟨t, ht, e⟩ := hper.exists_mem_Ico₀ (by positivity) s
    exact (le_of_eq e).trans (hu (Set.Ico_subset_Icc_self ht))

/-- Only the place of the pattern up to scale counts: shrinking it towards the cores by a factor
`t` in `(0, 1]` gives the same satellites. -/
theorem isSatelliteLink_scale_iff {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hb : ∀ i s, ‖(P i s).2‖ < 1) :
    IsSatelliteLink o L φ c (fun i s => ((P i s).1, (t : ℂ) * (P i s).2)) S ↔
      IsSatelliteLink o L φ c P S := by
  refine ⟨fun h => ?_, fun h => h.smul_pattern ht fun i s =>
    (mul_le_of_le_one_left (norm_nonneg _) ht1).trans_lt (h.2.1 i s)⟩
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have h' := h.smul_pattern (inv_pos.2 ht) fun i s => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, ← mul_assoc,
      inv_mul_cancel₀ ht.ne', one_mul]
    exact hb i s
  simpa [ht0] using h'

end Knot
