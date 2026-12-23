/-
Two surgeries with diffeomorphic results give links with homeomorphic complements.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Separation.PushedTube
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# Separated links

If surgeries on knots `K` and `A` are diffeomorphic preserving orientation, the new core of each
may be moved off the other.  Then the first core is a knot `J` in the manifold of `A` and the
second a knot `c` in that of `K`, and the links `(K, c)` and `(A, J)` have homeomorphic
complements, with the boundary tori glued by the matrices of the surgeries.

## Main results

* `FarFloer.LensSpace.surgery_apply_exp`: the gluing rule solved for the new coordinates.
* `FarFloer.LensSpace.exists_separated_links_of_surgeryMap`: for given maps and diffeomorphism.
* `FarFloer.LensSpace.exists_separated_links`: the two links with tubes and gluing rules.
-/

noncomputable section

open Set Knot
open scoped Manifold ContDiff

namespace FarFloer.LensSpace

open OpenPartialHomeomorph (univBall)

/-- The gluing rule solved for the coordinates in the new solid torus. -/
theorem surgery_apply_exp {Y M : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Link (𝓡 3) Y 1} {T : Tube K}
    {p q r s : ℤ} (hdet : s * p - q * r = 1) {e : K.complement → M} {h : ℝ × ℂ → M}
    (hglue : ∀ (y : K.complement) (t u θ : ℝ),
      (y : Y) = T 0 ((q : ℝ) * θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (y : K.complement) (a b u : ℝ)
    (hy : (y : Y) = T 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I))) :
    e y = h ((p : ℝ) * a - q * b,
      Complex.exp ((u : ℂ) + (((s : ℝ) * b - r * a : ℝ) : ℂ) * Complex.I)) := by
  have hd : (s : ℝ) * p - q * r = 1 := by exact_mod_cast hdet
  refine hglue y _ u _ ?_
  rw [hy, show (q : ℝ) * (s * b - r * a) + s * (p * a - q * b) = a by linear_combination a * hd,
    show (p : ℝ) * (s * b - r * a) + r * (p * a - q * b) = b by linear_combination b * hd]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] [T2Space Y']
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- **Separated links of surgery maps.**  An orientation preserving diffeomorphism `Φ` that puts
the new core of the surgery map `g₀` off that of `g₀'` gives links `(K, c)` and `(A, J)` with a
homeomorphism of complements; in the tubes it is the matrix of the first surgery from `K` to `J`
and that of the second from `c` to `A`, and `g₀'` carries `J` onto the image of the first core. -/
theorem exists_separated_links_of_surgeryMap {oY : Manifold.Orientation (𝓡 3) Y}
    {oY' : Manifold.Orientation (𝓡 3) Y'} {oM : Manifold.Orientation (𝓡 3) M}
    {oN : Manifold.Orientation (𝓡 3) N} {K : Link (𝓡 3) Y 1} {T : Tube K}
    {A : Link (𝓡 3) Y' 1} {U : Tube A} {p q p' q' : ℤ} {g₀ : Y → M} {g₀' : Y' → N}
    (hg₀ : Manifold3.IsSurgeryMap oY T ![p] ![q] oM g₀)
    (hg₀' : Manifold3.IsSurgeryMap oY' U ![p'] ![q'] oN g₀') {Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N}
    (hΦ : oM.Preserves oN Φ)
    (hoff : ∀ x, x ∉ g₀ '' (K.complement : Set Y) → Φ x ∈ g₀' '' (A.complement : Set Y')) :
    ∃ (Lk : Link (𝓡 3) Y 2) (Lk' : Link (𝓡 3) Y' 2) (Tk : Tube Lk) (Tk' : Tube Lk')
      (c : Lk.complement ≃ₜ Lk'.complement) (r s r' s' : ℤ) (ρ ρ' : ℝ),
      s * p - q * r = 1 ∧ s' * p' - q' * r' = 1 ∧ 0 < ρ ∧ 0 < ρ' ∧
      Lk.component 0 = K ∧ Lk'.component 0 = A ∧
      Tk.PreservesOrientation oY ∧ Tk'.PreservesOrientation oY' ∧
      (∀ x, Tk 0 x = T 0 (x.1, univBall (0 : ℂ) ρ x.2)) ∧
      (∀ x, Tk' 0 x = U 0 (x.1, univBall (0 : ℂ) ρ' x.2)) ∧
      (∀ (y : Lk.complement) (a b u : ℝ),
        (y : Y) = Tk 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
        (c y : Y') = Tk' 1 ((p : ℝ) * a - q * b,
          Complex.exp ((u : ℂ) + (((s : ℝ) * b - r * a : ℝ) : ℂ) * Complex.I))) ∧
      (∀ (y : Lk.complement) (a b u : ℝ),
        (y : Y) = Tk 1 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
        (c y : Y') = Tk' 0 ((q' : ℝ) * b + s' * a,
          Complex.exp ((u : ℂ) + (((p' : ℝ) * b + r' * a : ℝ) : ℂ) * Complex.I))) ∧
      ∀ x : M, (x ∉ g₀ '' (K.complement : Set Y) ↔ ∃ t, g₀' (Lk' 1 t) = Φ x) := by
  obtain ⟨hMT, hTo, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue, -, -⟩ := hg₀
  obtain ⟨hNT, hUo, h', r', s', he', hes', heo', hhs', hho', hcov', hdet', hglue', -, -⟩ := hg₀'
  set e : K.complement → M := fun y => g₀ y with he_def
  set e' : A.complement → N := fun y => g₀' y with he'_def
  -- the new cores, their tubes and the inverses of the two embeddings
  obtain ⟨C, TC, f, hTC, hf, hfs, ⟨oC, hoC, hoCf⟩, -, hfe, -⟩ :=
    Manifold3.SurgeryData.exists_dual he hes heo hhs
      (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
  obtain ⟨D, TD, g, hTD, hg, hgs, ⟨oD, hoD, hoDg⟩, -, hge, -⟩ :=
    Manifold3.SurgeryData.exists_dual he' hes' heo' hhs'
      (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho' i x)) hcov' hdet'
      hglue'
  rw [Manifold.Orientation.eq_restrictOpens_of_preserves hoC] at hoCf
  rw [Manifold.Orientation.eq_restrictOpens_of_preserves hoD] at hoDg
  have hTCo : TC.PreservesOrientation oM := fun i => by
    rw [show (TC i : ℝ × ℂ → M) = h i from funext (hTC i)]
    exact hho i
  have hTDo : TD.PreservesOrientation oN := fun i => by
    rw [show (TD i : ℝ × ℂ → N) = h' i from funext (hTD i)]
    exact hho' i
  have hrC : range e = (C.complement : Set M) := Manifold3.SurgeryData.range_eq_complement
    he.isEmbedding.isInducing (fun i => (hhs i).continuous) hcov hglue
    fun i t => by rw [← TC.core, hTC]
  have hrD : range e' = (D.complement : Set N) := Manifold3.SurgeryData.range_eq_complement
    he'.isEmbedding.isInducing (fun i => (hhs' i).continuous) hcov' hglue'
    fun i t => by rw [← TD.core, hTD]
  have hmC : ∀ y, e y ∈ C.complement := fun y => hrC.subset ⟨y, rfl⟩
  have hmD : ∀ y, e' y ∈ D.complement := fun y => hrD.subset ⟨y, rfl⟩
  have hfe' : ∀ y, f ⟨e y, hmC y⟩ = y := fun y => hfe _ y rfl
  have hge' : ∀ y, g ⟨e' y, hmD y⟩ = y := fun y => hge _ y rfl
  have hef : ∀ m : C.complement, ∃ y : K.complement, e y = m ∧ f m = y := fun m => by
    obtain ⟨y, hy⟩ := hrC.symm.subset m.2
    exact ⟨y, hy, hfe m y hy.symm⟩
  have heg : ∀ m : D.complement, ∃ y : A.complement, e' y = m ∧ g m = y := fun m => by
    obtain ⟨y, hy⟩ := hrD.symm.subset m.2
    exact ⟨y, hy, hge m y hy.symm⟩
  have hT : ∀ (y : K.complement) (a b u : ℝ),
      (y : Y) = T 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
      e y = TC 0 ((p : ℝ) * a - q * b,
        Complex.exp ((u : ℂ) + (((s 0 : ℝ) * b - r 0 * a : ℝ) : ℂ) * Complex.I)) :=
    fun y a b u hy => (surgery_apply_exp (hdet 0) (hglue 0) y a b u hy).trans (hTC 0 _).symm
  have hU : ∀ (y : A.complement) (a b u : ℝ),
      (y : Y') = U 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
      e' y = TD 0 ((p' : ℝ) * a - q' * b,
        Complex.exp ((u : ℂ) + (((s' 0 : ℝ) * b - r' 0 * a : ℝ) : ℂ) * Complex.I)) :=
    fun y a b u hy => (surgery_apply_exp (hdet' 0) (hglue' 0) y a b u hy).trans (hTD 0 _).symm
  have himg : ∀ x : M, x ∈ g₀ '' (K.complement : Set Y) ↔ x ∈ range e := fun x =>
    ⟨fun ⟨y, hy, hx⟩ => ⟨⟨y, hy⟩, hx⟩, fun ⟨y, hx⟩ => ⟨y, y.2, hx⟩⟩
  have hoffC : ∀ t, Φ (C 0 t) ∈ D.complement := fun t => by
    obtain ⟨y, hy, hyx⟩ := hoff (C 0 t) fun hmem =>
      (Link.mem_complement _ _).1 (hrC.subset ((himg _).1 hmem)) 0 t rfl
    exact hrD.subset ⟨⟨y, hy⟩, hyx⟩
  obtain ⟨ρ, hρ, hρD⟩ := TC.exists_pos_forall_mem_of_isOpen 0
    (D.complement.isOpen.preimage Φ.continuous) hoffC
  set S : Set N := (fun x => Φ (TC 0 x)) '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 ρ) with hS
  have hSmem : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ ρ → Φ (TC 0 (t, w)) ∈ S := fun t w hw => by
    obtain ⟨t', ht', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
    exact ⟨(t', w), ⟨Ico_subset_Icc_self ht', mem_closedBall_zero_iff.2 hw⟩,
      by rw [Tube.apply_add_int_mul]⟩
  have hSsub : S ⊆ D.complement := by
    rintro - ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact hρD t w (mem_closedBall_zero_iff.1 hw)
  have hSc : IsClosed S := ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
    (Φ.continuous.comp (TC.continuous 0))).isClosed
  obtain ⟨ρ', hρ', hρS⟩ := TD.exists_pos_forall_mem_of_isOpen 0 hSc.isOpen_compl
    fun t ht => (Link.mem_complement _ _).1 (hSsub ht) 0 t rfl
  have hρC : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ ρ' → Φ.symm (TD 0 (t, w)) ∈ C.complement := fun t w hw => by
    refine (Link.mem_complement _ _).2 fun i t' e' => hρS t w hw ?_
    rw [Subsingleton.elim i 0, ← TC.core] at e'
    have := hSmem t' 0 (by simp [hρ.le])
    rwa [e', Φ.apply_symm_apply] at this
  obtain ⟨J, TJ, hTJo, hTJ⟩ := exists_pushed_tube hTCo hΦ hg hgs hoDg hρ hρD
  obtain ⟨c₀, Tc, hTco, hTc⟩ := exists_pushed_tube hTDo hΦ.diffeomorph_symm hf hfs hoCf hρ' hρC
  obtain ⟨T₁, hT₁o, hT₁⟩ := T.exists_univBall hTo (R := fun _ => ρ) fun _ => hρ
  obtain ⟨U₁, hU₁o, hU₁⟩ := U.exists_univBall hUo (R := fun _ => ρ') fun _ => hρ'
  have hexp : ∀ z : ℂ, z ≠ 0 → z =
      Complex.exp (((Complex.log z).re : ℂ) + ((Complex.log z).im : ℂ) * Complex.I) :=
    fun z hz => by
    rw [Complex.re_add_im, Complex.exp_log hz]
  have hnorm : ∀ (z : ℂ) (b : ℝ), z ≠ 0 →
      ‖Complex.exp (((Complex.log z).re : ℂ) + (b : ℂ) * Complex.I)‖ = ‖z‖ := fun z b hz => by
    rw [Complex.norm_exp]
    simp [Complex.log_re, Real.exp_log (norm_pos_iff.2 hz)]
  obtain ⟨Lk, Tk, hTk0, hTk1, hLk0, hLk1⟩ := T₁.exists_snoc Tc fun i x y hxy => by
    obtain ⟨hy, ey⟩ := hTc y
    obtain ⟨y₀, he₀, hf₀⟩ := hef ⟨_, hy⟩
    rw [ey, hf₀, hT₁, Subsingleton.elim i 0] at hxy
    rcases eq_or_ne (univBall (0 : ℂ) ρ x.2) 0 with h0 | h0
    · rw [h0, T.core] at hxy
      exact (Link.mem_complement _ _).1 y₀.2 0 x.1 hxy
    rw [hexp _ h0] at hxy
    have e1 := hT y₀ _ _ _ hxy.symm
    rw [he₀] at e1
    set Z := univBall (0 : ℂ) ρ x.2
    have h2 := hSmem ((p : ℝ) * x.1 - q * (Complex.log Z).im) _
      ((hnorm Z ((s 0 : ℝ) * (Complex.log Z).im - r 0 * x.1) h0).trans_le
        (norm_univBall_le hρ x.2))
    rw [← e1, Φ.apply_symm_apply] at h2
    exact hρS _ _ (norm_univBall_le hρ' y.2) h2
  obtain ⟨Lk', Tk', hTk0', hTk1', hLk0', hLk1'⟩ := U₁.exists_snoc TJ fun i x y hxy => by
    obtain ⟨hy, ey⟩ := hTJ y
    obtain ⟨y₀, he₀, hg₀⟩ := heg ⟨_, hy⟩
    rw [ey, hg₀, hU₁, Subsingleton.elim i 0] at hxy
    rcases eq_or_ne (univBall (0 : ℂ) ρ' x.2) 0 with h0 | h0
    · rw [h0, U.core] at hxy
      exact (Link.mem_complement _ _).1 y₀.2 0 x.1 hxy
    rw [hexp _ h0] at hxy
    have e1 := hU y₀ _ _ _ hxy.symm
    rw [he₀] at e1
    set Z := univBall (0 : ℂ) ρ' x.2
    have h2 := hρS ((p' : ℝ) * x.1 - q' * (Complex.log Z).im) _
      ((hnorm Z ((s' 0 : ℝ) * (Complex.log Z).im - r' 0 * x.1) h0).trans_le
        (norm_univBall_le hρ' x.2))
    rw [← e1] at h2
    exact h2 (hSmem _ _ (norm_univBall_le hρ y.2))
  -- the cores
  have hc₀ : ∀ t, ∃ ht, Lk 1 t = f ⟨Φ.symm (D 0 t), ht⟩ := fun t => by
    obtain ⟨hx, e⟩ := hTc (t, 0)
    simp only [OpenPartialHomeomorph.univBall_apply_zero, TD.core] at hx e
    exact ⟨hx, (hLk1 t).trans ((Tc.core 0 t).symm.trans e)⟩
  have hJ : ∀ t, ∃ ht, Lk' 1 t = g ⟨Φ (C 0 t), ht⟩ := fun t => by
    obtain ⟨hx, e⟩ := hTJ (t, 0)
    simp only [OpenPartialHomeomorph.univBall_apply_zero, TC.core] at hx e
    exact ⟨hx, (hLk1' t).trans ((TJ.core 0 t).symm.trans e)⟩
  -- the complements
  have hK : ∀ y : Lk.complement, (y : Y) ∈ K.complement := fun y =>
    (Link.mem_complement _ _).2 fun i t => by
      rw [← hLk0 i t]
      exact (Link.mem_complement _ _).1 y.2 _ t
  have hA : ∀ y : Lk'.complement, (y : Y') ∈ A.complement := fun y =>
    (Link.mem_complement _ _).2 fun i t => by
      rw [← hLk0' i t]
      exact (Link.mem_complement _ _).1 y.2 _ t
  have hD : ∀ y : Lk.complement, Φ (e ⟨y, hK y⟩) ∈ D.complement := fun y =>
    (Link.mem_complement _ _).2 fun i t ht => by
      obtain ⟨hx, hcore⟩ := hc₀ t
      refine (Link.mem_complement _ _).1 y.2 1 t ?_
      rw [hcore, ← hfe' ⟨y, hK y⟩]
      congr 1
      exact Subtype.ext (by simp [Subsingleton.elim i 0 ▸ ht])
  have hC : ∀ y : Lk'.complement, Φ.symm (e' ⟨y, hA y⟩) ∈ C.complement := fun y =>
    (Link.mem_complement _ _).2 fun i t ht => by
      obtain ⟨hx, hcore⟩ := hJ t
      refine (Link.mem_complement _ _).1 y.2 1 t ?_
      rw [hcore, ← hge' ⟨y, hA y⟩]
      congr 1
      exact Subtype.ext (by simp [Subsingleton.elim i 0 ▸ ht])
  have hto : ∀ y : Lk.complement, g ⟨_, hD y⟩ ∈ Lk'.complement := fun y => by
    obtain ⟨y₀, he₀, hg₀⟩ := heg ⟨_, hD y⟩
    refine (Link.mem_complement _ _).2 (Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩)
    · rw [show Lk' 0 t = A 0 t from hLk0' 0 t, hg₀]
      exact (Link.mem_complement _ _).1 y₀.2 0 t
    · intro ht
      obtain ⟨hx, hcore⟩ := hJ t
      rw [hcore] at ht
      exact (Link.mem_complement _ _).1 (hmC ⟨y, hK y⟩) 0 t
        (Φ.injective (congrArg Subtype.val (hg.injective ht)))
  have hfrom : ∀ y : Lk'.complement, f ⟨_, hC y⟩ ∈ Lk.complement := fun y => by
    obtain ⟨y₀, he₀, hf₀⟩ := hef ⟨_, hC y⟩
    refine (Link.mem_complement _ _).2 (Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩)
    · rw [show Lk 0 t = K 0 t from hLk0 0 t, hf₀]
      exact (Link.mem_complement _ _).1 y₀.2 0 t
    · intro ht
      obtain ⟨hx, hcore⟩ := hc₀ t
      rw [hcore] at ht
      exact (Link.mem_complement _ _).1 (hmD ⟨y, hA y⟩) 0 t
        (Φ.symm.injective (congrArg Subtype.val (hf.injective ht)))
  let c : Lk.complement ≃ₜ Lk'.complement :=
    { toFun := fun y => ⟨_, hto y⟩
      invFun := fun y => ⟨_, hfrom y⟩
      left_inv := fun y => by
        obtain ⟨y₀, he₀, hg₀⟩ := heg ⟨_, hD y⟩
        refine Subtype.ext ((congrArg f (Subtype.ext ?_)).trans (hfe' ⟨y, hK y⟩))
        have : (⟨_, hA ⟨_, hto y⟩⟩ : A.complement) = y₀ := Subtype.ext hg₀
        exact (congrArg Φ.symm ((congrArg e' this).trans he₀)).trans (Φ.symm_apply_apply _)
      right_inv := fun y => by
        obtain ⟨y₀, he₀, hf₀⟩ := hef ⟨_, hC y⟩
        refine Subtype.ext ((congrArg g (Subtype.ext ?_)).trans (hge' ⟨y, hA y⟩))
        have : (⟨_, hK ⟨_, hfrom y⟩⟩ : K.complement) = y₀ := Subtype.ext hf₀
        exact (congrArg Φ ((congrArg e this).trans he₀)).trans (Φ.apply_symm_apply _)
      continuous_toFun := (hg.continuous.comp ((Φ.continuous.comp (he.continuous.comp
        (continuous_subtype_val.subtype_mk hK))).subtype_mk hD)).subtype_mk hto
      continuous_invFun := (hf.continuous.comp ((Φ.symm.continuous.comp (he'.continuous.comp
        (continuous_subtype_val.subtype_mk hA))).subtype_mk hC)).subtype_mk hfrom }
  refine ⟨Lk, Lk', Tk, Tk', c, r 0, s 0, r' 0, s' 0, ρ, ρ', hdet 0, hdet' 0, hρ, hρ',
    Link.ext fun i t => ?_, Link.ext fun i t => ?_, ?_, ?_, fun x => ?_, fun x => ?_,
    fun y a b u hy => ?_, fun y a b u hy => ?_, fun x => ?_⟩
  · rw [Subsingleton.elim i 0]
    exact hLk0 0 t
  · rw [Subsingleton.elim i 0]
    exact hLk0' 0 t
  · intro i
    induction i using Fin.lastCases with
    | last => rw [show (Tk (Fin.last 1) : ℝ × ℂ → Y) = Tc 0 from funext hTk1]; exact hTco 0
    | cast i => rw [show (Tk i.castSucc : ℝ × ℂ → Y) = T₁ i from funext (hTk0 i)]; exact hT₁o i
  · intro i
    induction i using Fin.lastCases with
    | last => rw [show (Tk' (Fin.last 1) : ℝ × ℂ → Y') = TJ 0 from funext hTk1']; exact hTJo 0
    | cast i => rw [show (Tk' i.castSucc : ℝ × ℂ → Y') = U₁ i from funext (hTk0' i)]; exact hU₁o i
  · exact (hTk0 0 x).trans (hT₁ 0 x)
  · exact (hTk0' 0 x).trans (hU₁ 0 x)
  · obtain ⟨u', hu'⟩ := exists_univBall_exp hρ u
    have hy' := hy.trans ((hTk0 0 _).trans (hT₁ 0 _))
    rw [hu'] at hy'
    have e1 := hT ⟨y, hK y⟩ a b u' hy'
    obtain ⟨hx, e2⟩ := hTJ ((p : ℝ) * a - q * b,
      Complex.exp ((u : ℂ) + (((s 0 : ℝ) * b - r 0 * a : ℝ) : ℂ) * Complex.I))
    refine Eq.trans ?_ ((hTk1' _).trans e2).symm
    exact congrArg g (Subtype.ext ((congrArg Φ e1).trans (by simp only [hu'])))
  · obtain ⟨u', hu'⟩ := exists_univBall_exp hρ' u
    obtain ⟨hx, e2⟩ := hTc (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I))
    obtain ⟨y₀, he₀, hf₀⟩ := hef ⟨_, hx⟩
    have hy₀ : (⟨y, hK y⟩ : K.complement) = y₀ :=
      Subtype.ext (hy.trans ((hTk1 _).trans (e2.trans hf₀)))
    let z : A.complement := ⟨U 0 ((q' : ℝ) * b + s' 0 * a,
      Complex.exp ((u' : ℂ) + (((p' : ℝ) * b + r' 0 * a : ℝ) : ℂ) * Complex.I)),
      U.mem_complement 0 _ (Complex.exp_ne_zero _)⟩
    have hz := hglue' 0 z a u' b rfl
    refine Eq.trans ?_ ((hTk0' 0 _).trans (hU₁ 0 _)).symm
    refine Eq.trans ((congrArg g (Subtype.ext ?_)).trans (hge' z)) (by simp only [hu']; rfl)
    refine (congrArg Φ ((congrArg e hy₀).trans he₀)).trans ((Φ.apply_symm_apply _).trans ?_)
    refine Eq.trans ?_ hz.symm
    rw [hTD]
    simp only [hu']
  · have hval : ∀ t, g₀' (Lk' 1 t) = Φ (C 0 t) := fun t => by
      obtain ⟨hx, hcore⟩ := hJ t
      obtain ⟨y₀, he₀, hg₁⟩ := heg ⟨_, hx⟩
      rw [hcore, hg₁]
      exact he₀
    constructor
    · intro hx
      have hxC : x ∉ C.complement := fun hc => hx ((himg x).2 (hrC.symm.subset hc))
      rw [Link.mem_complement] at hxC
      push Not at hxC
      obtain ⟨i, t, rfl⟩ := hxC
      exact ⟨t, by rw [Subsingleton.elim i 0, hval]⟩
    · rintro ⟨t, ht⟩ hmem
      rw [hval] at ht
      exact (Link.mem_complement _ _).1 (hrC.subset ((himg x).1 hmem)) 0 t (Φ.injective ht)

/-- **Separated links.**  Surgeries with coefficients `p / q` on `K` and `p' / q'` on `A` that are
diffeomorphic preserving orientation give links `(K, c)` and `(A, J)` with a homeomorphism of
complements; in the tubes it is the matrix of the first surgery from `K` to `J` and that of the
second from `c` to `A`. -/
theorem exists_separated_links {oY : Manifold.Orientation (𝓡 3) Y}
    {oY' : Manifold.Orientation (𝓡 3) Y'} {oM : Manifold.Orientation (𝓡 3) M}
    {oN : Manifold.Orientation (𝓡 3) N} {K : Link (𝓡 3) Y 1} {T : Tube K}
    {A : Link (𝓡 3) Y' 1} {U : Tube A} {p q p' q' : ℤ}
    (hM : Manifold3.IsOrientedDehnSurgery oY T ![p] ![q] oM)
    (hN : Manifold3.IsOrientedDehnSurgery oY' U ![p'] ![q'] oN) (hMN : oM.Diffeomorphic oN) :
    ∃ (Lk : Link (𝓡 3) Y 2) (Lk' : Link (𝓡 3) Y' 2) (Tk : Tube Lk) (Tk' : Tube Lk')
      (c : Lk.complement ≃ₜ Lk'.complement) (r s r' s' : ℤ) (ρ ρ' : ℝ),
      s * p - q * r = 1 ∧ s' * p' - q' * r' = 1 ∧ 0 < ρ ∧ 0 < ρ' ∧
      Lk.component 0 = K ∧ Lk'.component 0 = A ∧
      Tk.PreservesOrientation oY ∧ Tk'.PreservesOrientation oY' ∧
      (∀ x, Tk 0 x = T 0 (x.1, univBall (0 : ℂ) ρ x.2)) ∧
      (∀ x, Tk' 0 x = U 0 (x.1, univBall (0 : ℂ) ρ' x.2)) ∧
      (∀ (y : Lk.complement) (a b u : ℝ),
        (y : Y) = Tk 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
        (c y : Y') = Tk' 1 ((p : ℝ) * a - q * b,
          Complex.exp ((u : ℂ) + (((s : ℝ) * b - r * a : ℝ) : ℂ) * Complex.I))) ∧
      ∀ (y : Lk.complement) (a b u : ℝ),
        (y : Y) = Tk 1 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
        (c y : Y') = Tk' 0 ((q' : ℝ) * b + s' * a,
          Complex.exp ((u : ℂ) + (((p' : ℝ) * b + r' * a : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨g₀, hg₀⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap ..).1 hM
  obtain ⟨g₀', hg₀'⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap ..).1 hN
  obtain ⟨-, -, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := id hg₀
  obtain ⟨-, -, h', r', s', he', -, -, hhs', hho', hcov', hdet', hglue', -, -⟩ := id hg₀'
  have : T2Space M := hM.1
  have : T2Space N := hN.1
  obtain ⟨C, TC, hTC⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hdet hglue
  obtain ⟨D, TD, hTD⟩ := Manifold3.SurgeryData.exists_tube he'.isEmbedding hhs'
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho' i x)) hdet' hglue'
  -- move the core of the first surgery off that of the second
  obtain ⟨Φ₀, hΦ₀⟩ := hMN
  obtain ⟨Ψ, hΨ, hoff⟩ := TD.exists_diffeomorph_core_mem_complement (C.mapDiffeo Φ₀) oN
  obtain ⟨Lk, Lk', Tk, Tk', c, r, s, r', s', ρ, ρ', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀,
    h₁₁, h₁₂, -⟩ := exists_separated_links_of_surgeryMap hg₀ hg₀' (hΦ₀.diffeomorph_trans hΨ)
      fun x hx => by
    have hxC : x ∉ C.complement := fun hc => by
      rw [← SetLike.mem_coe, ← Manifold3.SurgeryData.range_eq_complement he.isInducing
        (fun i => (hhs i).continuous) hcov hglue fun i t => by rw [← TC.core, hTC]] at hc
      obtain ⟨y, hy⟩ := hc
      exact hx ⟨y, y.2, hy⟩
    rw [Link.mem_complement] at hxC
    push Not at hxC
    obtain ⟨i, t, rfl⟩ := hxC
    have hD := hoff i t
    rw [← SetLike.mem_coe, ← Manifold3.SurgeryData.range_eq_complement he'.isInducing
      (fun i => (hhs' i).continuous) hcov' hglue' fun i t => by rw [← TD.core, hTD]] at hD
    obtain ⟨y, hy⟩ := hD
    exact ⟨y, y.2, hy⟩
  exact ⟨Lk, Lk', Tk, Tk', c, r, s, r', s', ρ, ρ', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀,
    h₁₁, h₁₂⟩

end FarFloer.LensSpace
