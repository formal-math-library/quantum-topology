import Canon.AlgebraicGeometry.Hitchin.SpectralCurve

/-!
# Sections of spectral curves

The sections of the spectral curve of `a₁, …, aᵣ` over the base are the sections `t` of the line
bundle with `t ^ r - a₁ t ^ (r - 1) + ⋯ + (-1) ^ r aᵣ = 0`.  On an affine open with a generator `e`
of the line bundle, where `t = τ e`, the section sends the variable to `τ`.

## Main results

* `ComplementaryLemmas.SpectralCurve.horner`: the left-hand side of the equation.
* `ComplementaryLemmas.SpectralCurve.sectionsEquiv`: the sections of the curve are the roots.
* `ComplementaryLemmas.SpectralCurve.fromSpec_sectionOf`: the section of a root on a chart.
-/

noncomputable section

universe u

open CategoryTheory Limits Polynomial AlgebraicGeometry Scheme.Modules TopologicalSpace

namespace ComplementaryLemmas.SpectralCurve

section Ring

variable {R : Type u} [CommRing R] {r : ℕ}

/-- The values `1`, `τ - α₁`, `τ ^ 2 - α₁ τ + α₂`, … of Horner's scheme. -/
def hornerValue (α : Fin r → R) (τ : R) : ℕ → R
  | 0 => 1
  | k + 1 => hornerValue α τ k * τ + if h : k < r then (-1) ^ (k + 1) * α ⟨k, h⟩ else 0

/-- The values of Horner's scheme, written out. -/
theorem hornerValue_eq (α : Fin r → R) (τ : R) (k : ℕ) :
    hornerValue α τ k = τ ^ k + ∑ i ∈ Finset.range k,
      (if h : i < r then (-1) ^ (i + 1) * α ⟨i, h⟩ else 0) * τ ^ (k - 1 - i) := by
  induction k with
  | zero => simp [hornerValue]
  | succ k ih =>
    rw [hornerValue, ih, Finset.sum_range_succ, add_mul, ← pow_succ, Finset.sum_mul, add_assoc]
    congr 2
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_assoc, ← pow_succ]
      congr 2
      have := Finset.mem_range.1 hi
      omega
    · simp

/-- The value of the spectral polynomial is the last value of Horner's scheme. -/
theorem eval_map_eval (α : Fin r → R) (τ : R) :
    ((spectralPolynomial r R).map (MvPolynomial.eval α)).eval τ = hornerValue α τ r := by
  rw [map_eval_eq, hornerValue_eq, Finset.sum_range]
  simp [eval_finsetSum]

variable {P : R[X]} {τ : R}

/-- The map to `R` from the ring with a root of `P` adjoined that a root of `P` in `R` gives. -/
def atRoot (hτ : P.eval τ = 0) : AdjoinRoot P →+* R :=
  AdjoinRoot.lift (RingHom.id R) τ hτ

/-- This map is the identity on `R`. -/
theorem atRoot_comp_of (hτ : P.eval τ = 0) :
    (atRoot hτ).comp (AdjoinRoot.of P) = RingHom.id R :=
  AdjoinRoot.lift_comp_of hτ

/-- This map sends the adjoined root to the root in `R`. -/
theorem atRoot_root (hτ : P.eval τ = 0) : atRoot hτ (AdjoinRoot.root P) = τ :=
  AdjoinRoot.lift_root hτ

/-- Retractions of the ring with a root adjoined are roots. -/
theorem exists_eq_atRoot (φ : AdjoinRoot P →+* R) (h : φ.comp (AdjoinRoot.of P) = RingHom.id R) :
    ∃ (τ : R) (hτ : P.eval τ = 0), φ = atRoot hτ := by
  have hτ : P.eval (φ (AdjoinRoot.root P)) = 0 := by
    rw [← eval₂_id, ← h, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
  exact ⟨_, hτ, AdjoinRoot.ringHom_ext (h.trans (atRoot_comp_of hτ).symm) (atRoot_root hτ).symm⟩

end Ring

variable {Y : Scheme.{u}} {D : Y.Modules} {r : ℕ}
  (a : ∀ i : Fin r, Γ(tensorPower D (i + 1), ⊤))

/-- The section `t ^ k - a₁ t ^ (k - 1) + ⋯ + (-1) ^ k aₖ` of the power `D ^ k`, by Horner's
scheme. -/
def horner (t : Γ(D, ⊤)) : (k : ℕ) → Γ(tensorPower D k, ⊤)
  | 0 => (1 : Γ(Y, ⊤))
  | k + 1 => (show Γ(tensorPower D (k + 1), ⊤) from Scheme.Modules.tmul (horner t k) t) +
      if h : k < r then ((-1) ^ (k + 1) : Γ(Y, ⊤)) • a ⟨k, h⟩ else 0

/-- A step of Horner's scheme. -/
theorem horner_succ (t : Γ(D, ⊤)) (k : ℕ) : horner a t (k + 1) =
    (show Γ(tensorPower D (k + 1), ⊤) from Scheme.Modules.tmul (horner a t k) t) +
      if h : k < r then ((-1) ^ (k + 1) : Γ(Y, ⊤)) • a ⟨k, h⟩ else 0 :=
  rfl

/-- Restriction of sections is additive. -/
theorem res_sum {M : Y.Modules} {U V : Y.Opens} (h : V ≤ U) (x y : Γ(M, U)) :
    M.res h (x + y) = M.res h x + M.res h y :=
  map_add (M.presheaf.map (homOfLE h).op).hom x y

/-- On a chart, Horner's expression is that of the coordinate times a power of the generator. -/
theorem res_horner (c : Chart D) (t : Γ(D, ⊤)) (k : ℕ) :
    (tensorPower D k).res le_top (horner a t k) =
      hornerValue (c.coeff a) (coord c.isGenerator (D.res le_top t)) k • powSection c.gen k := by
  induction k with
  | zero =>
    refine (map_one (Y.presheaf.map (homOfLE (le_top : c.opens ≤ ⊤)).op).hom).trans ?_
    exact (one_smul Γ(Y, c.opens) (1 : Γ(Y, c.opens))).symm
  | succ k ih =>
    have h1 : (tensorPower D (k + 1)).res (le_top : c.opens ≤ ⊤)
        (show Γ(tensorPower D (k + 1), ⊤) from Scheme.Modules.tmul (horner a t k) t) =
        (hornerValue (c.coeff a) (coord c.isGenerator (D.res le_top t)) k *
          coord c.isGenerator (D.res le_top t)) • powSection c.gen (k + 1) := by
      refine (res_tmul le_top (horner a t k) t).trans ((congrArg₂ tmul ih
        (coord_smul c.isGenerator (D.res le_top t)).symm).trans ?_)
      rw [smul_tmul_left, tmul_smul_right, smul_smul]
      rfl
    have h2 : (tensorPower D (k + 1)).res (le_top : c.opens ≤ ⊤)
        (if h : k < r then ((-1) ^ (k + 1) : Γ(Y, ⊤)) • a ⟨k, h⟩ else 0) =
          (if h : k < r then (-1) ^ (k + 1) * c.coeff a ⟨k, h⟩ else 0) •
            powSection c.gen (k + 1) := by
      split_ifs with h
      · rw [res_smul, mul_smul, map_pow, map_neg, map_one]
        exact congrArg (((-1) ^ (k + 1) : Γ(Y, c.opens)) • ·)
          (coord_smul (c.isGenerator.powSection (k + 1)) _).symm
      · rw [zero_smul]
        exact map_zero ((tensorPower D (k + 1)).presheaf.map (homOfLE le_top).op).hom
    rw [horner_succ, res_sum, h1, h2, hornerValue, add_smul]

/-- Charts are arbitrarily small. -/
theorem exists_chart (hD : D.IsInvertible) {U : Y.Opens} {x : Y} (hx : x ∈ U) :
    ∃ c : Chart D, x ∈ c.opens ∧ c.opens ≤ U := by
  obtain ⟨_, ⟨c, rfl⟩, hxc, hc⟩ := Opens.isBasis_iff_nbhd.1 (isBasis_chart hD) hx
  exact ⟨c, c.isAffineOpen.opensRange_fromSpec.le hxc,
    c.isAffineOpen.opensRange_fromSpec.ge.trans hc⟩

/-- Horner's expression vanishes if and only if the coordinates on all charts are roots. -/
theorem horner_eq_zero_iff (hD : D.IsInvertible) (t : Γ(D, ⊤)) : horner a t r = 0 ↔
    ∀ c : Chart D, (c.equation a).eval (coord c.isGenerator (D.res le_top t)) = 0 := by
  constructor
  · intro h c
    have h1 := res_horner a c t r
    rw [h] at h1
    refine (eval_map_eval _ _).trans ((c.isGenerator.powSection r c.opens le_rfl).1 ?_)
    simp only [res_self, zero_smul]
    refine h1.symm.trans ?_
    exact map_zero ((tensorPower D r).presheaf.map (homOfLE le_top).op).hom
  · intro h
    refine eq_of_nhds_res_eq fun x _ => ?_
    obtain ⟨c, hx, -⟩ := exists_chart hD (Opens.mem_top x)
    refine ⟨c.opens, le_top, hx, ?_⟩
    rw [res_horner, ← eval_map_eval]
    refine (congrArg (· • powSection c.gen r) (h c)).trans ((zero_smul _ _).trans ?_)
    exact (map_zero ((tensorPower D r).presheaf.map (homOfLE le_top).op).hom).symm

namespace Chart

variable {a} {c c' : Chart D}

/-- The map to the functions on a chart that a root of the equation gives. -/
def pointRing {τ : Γ(Y, c.opens)} (hτ : (c.equation a).eval τ = 0) :
    CommRingCat.of (AdjoinRoot (c.equation a)) ⟶ Γ(Y, c.opens) :=
  CommRingCat.ofHom (atRoot hτ)

/-- The point of the curve over a chart that a root of the equation gives. -/
def point {τ : Γ(Y, c.opens)} (hτ : (c.equation a).eval τ = 0) : Spec Γ(Y, c.opens) ⟶ c.curve a :=
  Spec.map (pointRing hτ)

/-- Equal roots give equal points. -/
theorem point_congr {τ τ' : Γ(Y, c.opens)} (h : τ = τ') (hτ : (c.equation a).eval τ = 0)
    (hτ' : (c.equation a).eval τ' = 0) : point hτ = point hτ' := by
  subst h
  rfl

/-- Different roots give different points. -/
theorem eq_of_point_eq {τ τ' : Γ(Y, c.opens)} {hτ : (c.equation a).eval τ = 0}
    {hτ' : (c.equation a).eval τ' = 0} (h : point hτ = point hτ') : τ = τ' :=
  (atRoot_root hτ).symm.trans ((RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Spec.map_injective h)) (AdjoinRoot.root _)).trans (atRoot_root hτ'))

/-- These points are sections over the chart. -/
theorem point_proj {τ : Γ(Y, c.opens)} (hτ : (c.equation a).eval τ = 0) :
    point hτ ≫ c.proj a = 𝟙 _ :=
  (Spec.map_comp _ _).symm.trans ((congrArg Spec.map
    (CommRingCat.hom_ext (atRoot_comp_of hτ))).trans (Spec.map_id _))

/-- Points of the curve over a chart are roots of the equation. -/
theorem exists_eq_point {σ : Spec Γ(Y, c.opens) ⟶ c.curve a} (hσ : σ ≫ c.proj a = 𝟙 _) :
    ∃ (τ : Γ(Y, c.opens)) (hτ : (c.equation a).eval τ = 0), σ = point hτ := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective σ
  obtain ⟨τ, hτ, h⟩ := exists_eq_atRoot φ.hom (congrArg CommRingCat.Hom.hom (Spec.map_injective
    ((Spec.map_comp _ _).trans (hσ.trans (Spec.map_id _).symm))))
  exact ⟨τ, hτ, congrArg Spec.map (CommRingCat.hom_ext h)⟩

/-- The inclusion of the ring over a larger chart in that over a smaller one. -/
def mapRing (h : c ≤ c') :
    CommRingCat.of (AdjoinRoot (c'.equation a)) ⟶ CommRingCat.of (AdjoinRoot (c.equation a)) :=
  CommRingCat.ofHom (rootHom _ (equation_map a h))

/-- The maps of rings for a smaller and a larger chart agree if and only if the roots do. -/
theorem pointRing_comp_iff (h : c.opens ≤ c'.opens) {τ : Γ(Y, c.opens)} {τ' : Γ(Y, c'.opens)}
    (hτ : (c.equation a).eval τ = 0) (hτ' : (c'.equation a).eval τ' = 0) :
    pointRing hτ' ≫ Y.presheaf.map (homOfLE h).op = mapRing h ≫ pointRing hτ ↔
      Y.presheaf.map (homOfLE h).op τ' = ratio h * τ := by
  have h3 : (pointRing hτ' ≫ Y.presheaf.map (homOfLE h).op).hom (AdjoinRoot.root _) =
      Y.presheaf.map (homOfLE h).op τ' :=
    congrArg (Y.presheaf.map (homOfLE h).op) (atRoot_root hτ')
  have h4 : (mapRing h ≫ pointRing hτ).hom (AdjoinRoot.root _) = ratio h * τ := by
    refine (congrArg (atRoot hτ) (rootHom_root _ (equation_map a h))).trans ?_
    rw [map_mul, atRoot_root]
    exact congrArg (· * τ) (RingHom.congr_fun (atRoot_comp_of hτ) (ratio h))
  rw [← h3, ← h4]
  refine ⟨fun e => RingHom.congr_fun (congrArg CommRingCat.Hom.hom e) _, fun e =>
    CommRingCat.hom_ext (AdjoinRoot.ringHom_ext (RingHom.ext fun x => ?_) e)⟩
  refine (congrArg (Y.presheaf.map (homOfLE h).op)
    (RingHom.congr_fun (atRoot_comp_of hτ') x)).trans ?_
  refine Eq.trans ?_ (congrArg (atRoot hτ)
    (RingHom.congr_fun (rootHom_comp_of _ (equation_map a h)) x)).symm
  exact (RingHom.congr_fun (atRoot_comp_of hτ) _).symm

/-- Two points of the curve over a smaller and a larger chart agree if and only if the roots do, up
to the change of generator. -/
theorem map_point_iff (h : c.opens ≤ c'.opens) {τ : Γ(Y, c.opens)} {τ' : Γ(Y, c'.opens)}
    (hτ : (c.equation a).eval τ = 0) (hτ' : (c'.equation a).eval τ' = 0) :
    Spec.map (Y.presheaf.map (homOfLE h).op) ≫ point hτ' = point hτ ≫ map a h ↔
      Y.presheaf.map (homOfLE h).op τ' = ratio h * τ := by
  rw [← pointRing_comp_iff h hτ hτ', ← Spec.map_inj]
  have h1 : Spec.map (pointRing hτ' ≫ Y.presheaf.map (homOfLE h).op) =
    Spec.map (Y.presheaf.map (homOfLE h).op) ≫ point hτ' := Spec.map_comp _ _
  have h2 : Spec.map (mapRing h ≫ pointRing hτ) = point hτ ≫ map a h := Spec.map_comp _ _
  rw [h1, h2]
  exact Iff.rfl

end Chart

variable (hD : D.IsInvertible)

/-- The inclusion of the curve over a chart. -/
def incl (c : Chart D) : c.curve a ⟶ (spectralCurve hD a).left :=
  colimit.ι (gluingData a hD).functor c

/-- The curve over a chart is the part of the spectral curve over it. -/
theorem isPullback_incl (c : Chart D) :
    IsPullback (incl a hD c) (c.proj a) (spectralCurve hD a).hom c.isAffineOpen.fromSpec :=
  ((gluingData a hD).isPullback_natTrans_ι_toBase c).flip

/-- The inclusions of the curves over the charts are compatible. -/
theorem map_incl {c c' : Chart D} (h : c ≤ c') : c.map a h ≫ incl a hD c' = incl a hD c :=
  colimit.w (gluingData a hD).functor (homOfLE h)

/-- The coordinates of a section on a smaller and a larger chart. -/
theorem coord_res {c c' : Chart D} (h : c ≤ c') (t : Γ(D, ⊤)) :
    Y.presheaf.map (homOfLE h).op (coord c'.isGenerator (D.res le_top t)) =
      Chart.ratio h * coord c.isGenerator (D.res le_top t) := by
  have h1 := congrArg (D.res (show c.opens ≤ c'.opens from h))
    (coord_smul c'.isGenerator (D.res le_top t))
  rw [res_smul, res_res] at h1
  refine (c'.isGenerator.res h c.opens le_rfl).1 ?_
  simp only [res_self]
  rw [mul_comm, mul_smul, Chart.ratio_smul, coord_smul]
  exact h1

/-- The section of the spectral curve that a root gives. -/
theorem exists_section {t : Γ(D, ⊤)}
    (ht : ∀ c : Chart D, (c.equation a).eval (coord c.isGenerator (D.res le_top t)) = 0) :
    ∃ s : Y ⟶ (spectralCurve hD a).left, ∀ c : Chart D,
      c.isAffineOpen.fromSpec ≫ s = Chart.point (ht c) ≫ incl a hD c := by
  have h {c c' : Chart D} (h : c ≤ c') : Spec.map (Y.presheaf.map (homOfLE h).op) ≫
      Chart.point (ht c') ≫ incl a hD c' = Chart.point (ht c) ≫ incl a hD c := by
    rw [← map_incl a hD h, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ incl a hD c') ((Chart.map_point_iff h (ht c) (ht c')).2 (coord_res h t))
  have h' {c c' : (cover hD).I₀} (f : c ⟶ c') : (cover hD).trans f ≫ Chart.point (ht c') ≫
      incl a hD c' = Chart.point (ht c) ≫ incl a hD c :=
    (congrArg (· ≫ Chart.point (ht c') ≫ incl a hD c') (cover_trans hD (leOfHom f))).trans
      (h (leOfHom f))
  exact ⟨(cover hD).glueMorphismsOfLocallyDirected _ h', fun c =>
    (cover hD).map_glueMorphismsOfLocallyDirected _ h' c⟩

include hD in
/-- Compatible sections over the charts glue. -/
theorem exists_glue (m : ∀ c : Chart D, Γ(D, c.opens))
    (hm : ∀ {c c' : Chart D} (h : c ≤ c'), D.res (show c.opens ≤ c'.opens from h) (m c') = m c) :
    ∃ t : Γ(D, ⊤), ∀ c, D.res le_top t = m c := by
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨D.presheaf, D.isSheaf⟩
    (fun c : Chart D => c.opens) ⊤ (fun _ => homOfLE le_top) (fun x _ => by
      obtain ⟨c, hx, -⟩ := exists_chart hD (Opens.mem_top x)
      exact Opens.mem_iSup.2 ⟨c, hx⟩) m fun c c' => by
        refine eq_of_nhds_res_eq (M := D) fun x hx => ?_
        obtain ⟨b, hxb, hb⟩ := exists_chart hD hx
        refine ⟨b.opens, hb, hxb, ?_⟩
        refine (res_res _ _ _).trans ((hm (hb.trans inf_le_left)).trans
          ((hm (hb.trans inf_le_right)).symm.trans (res_res _ _ _).symm))
  exact ⟨t, ht⟩

/-- The root that a section of the spectral curve gives. -/
theorem exists_root {s : Y ⟶ (spectralCurve hD a).left} (hs : s ≫ (spectralCurve hD a).hom = 𝟙 Y) :
    ∃ (t : Γ(D, ⊤))
      (ht : ∀ c : Chart D, (c.equation a).eval (coord c.isGenerator (D.res le_top t)) = 0),
      ∀ c : Chart D, c.isAffineOpen.fromSpec ≫ s = Chart.point (ht c) ≫ incl a hD c := by
  have h0 (c : Chart D) : ∃ (τ : Γ(Y, c.opens)) (hτ : (c.equation a).eval τ = 0),
      c.isAffineOpen.fromSpec ≫ s = Chart.point hτ ≫ incl a hD c := by
    have w : (c.isAffineOpen.fromSpec ≫ s) ≫ (spectralCurve hD a).hom =
        𝟙 _ ≫ c.isAffineOpen.fromSpec := by
      rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
    obtain ⟨τ, hτ, h⟩ := Chart.exists_eq_point ((isPullback_incl a hD c).lift_snd _ _ w)
    exact ⟨τ, hτ, by rw [← h, IsPullback.lift_fst]⟩
  choose τ hτ h using h0
  have hr {c c' : Chart D} (l : c ≤ c') :
      Y.presheaf.map (homOfLE l).op (τ c') = Chart.ratio l * τ c := by
    refine (Chart.map_point_iff l (hτ c) (hτ c')).1 ((isPullback_incl a hD c').hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, map_incl, ← h, ← h, ← Category.assoc]
      exact congrArg (· ≫ s) (IsAffineOpen.map_fromSpec _ c.isAffineOpen (homOfLE l).op)
    · rw [Category.assoc, Category.assoc, Chart.point_proj, Category.comp_id,
        (Chart.isPullback_map a l).w, ← Category.assoc, Chart.point_proj, Category.id_comp]
      rfl
  obtain ⟨t, ht⟩ := exists_glue hD (fun c => τ c • c.gen) fun {c c'} l => by
    rw [res_smul, ← Chart.ratio_smul l, smul_smul, mul_comm, ← hr l]
    rfl
  have hc (c : Chart D) : coord c.isGenerator (D.res le_top t) = τ c := coord_eq _ (ht c).symm
  refine ⟨t, fun c => by rw [hc, hτ], fun c => (h c).trans ?_⟩
  exact congrArg (· ≫ incl a hD c) (Chart.point_congr (hc c).symm (hτ c) _)

/-- The section of the spectral curve that a root of its equation gives. -/
def sectionOf (t : {t : Γ(D, ⊤) // horner a t r = 0}) : Y ⟶ (spectralCurve hD a).left :=
  (exists_section a hD ((horner_eq_zero_iff a hD t.1).1 t.2)).choose

/-- On a chart, this section is the map that sends the variable to the coordinate of the root. -/
theorem fromSpec_sectionOf (t : {t : Γ(D, ⊤) // horner a t r = 0}) (c : Chart D) :
    c.isAffineOpen.fromSpec ≫ sectionOf a hD t =
      Chart.point ((horner_eq_zero_iff a hD t.1).1 t.2 c) ≫ incl a hD c :=
  (exists_section a hD ((horner_eq_zero_iff a hD t.1).1 t.2)).choose_spec c

/-- It is a section. -/
theorem sectionOf_hom (t : {t : Γ(D, ⊤) // horner a t r = 0}) :
    sectionOf a hD t ≫ (spectralCurve hD a).hom = 𝟙 Y := by
  have h (c : Chart D) : c.isAffineOpen.fromSpec ≫ sectionOf a hD t ≫ (spectralCurve hD a).hom =
      c.isAffineOpen.fromSpec ≫ 𝟙 Y := by
    rw [← Category.assoc, fromSpec_sectionOf, Category.assoc, (isPullback_incl a hD c).w,
      ← Category.assoc, Chart.point_proj, Category.id_comp, Category.comp_id]
  exact (cover hD).hom_ext _ _ h

/-- **The sections of a spectral curve** are the roots `t` of the equation
`t ^ r - a₁ t ^ (r - 1) + ⋯ + (-1) ^ r aᵣ = 0` among the sections of the line bundle. -/
def sectionsEquiv : {t : Γ(D, ⊤) // horner a t r = 0} ≃
    {s : Y ⟶ (spectralCurve hD a).left // s ≫ (spectralCurve hD a).hom = 𝟙 Y} :=
  Equiv.ofBijective (fun t => ⟨sectionOf a hD t, sectionOf_hom a hD t⟩) <| by
    refine ⟨fun t t' h => Subtype.ext (eq_of_nhds_res_eq fun x _ => ?_), fun s => ?_⟩
    · obtain ⟨c, hx, -⟩ := exists_chart hD (Opens.mem_top x)
      refine ⟨c.opens, le_top, hx, ?_⟩
      have h1 := congrArg (c.isAffineOpen.fromSpec ≫ ·) (congrArg Subtype.val h)
      dsimp only at h1
      rw [fromSpec_sectionOf, fromSpec_sectionOf] at h1
      have h2 := Chart.eq_of_point_eq ((isPullback_incl a hD c).hom_ext h1
        ((Chart.point_proj _).trans (Chart.point_proj _).symm))
      rw [← coord_smul c.isGenerator (D.res le_top t.1), h2, coord_smul]
    · obtain ⟨t, ht, h⟩ := exists_root a hD s.2
      refine ⟨⟨t, (horner_eq_zero_iff a hD t).2 ht⟩,
        Subtype.ext ((cover hD).hom_ext _ _ fun c => ?_)⟩
      exact (fromSpec_sectionOf a hD _ c).trans (h c).symm

/-- A spectral curve has a section if and only if its equation has a root. -/
theorem exists_section_iff :
    (∃ s : Y ⟶ (spectralCurve hD a).left, s ≫ (spectralCurve hD a).hom = 𝟙 Y) ↔
      ∃ t : Γ(D, ⊤), horner a t r = 0 :=
  ⟨fun ⟨s, hs⟩ => ⟨_, ((sectionsEquiv a hD).symm ⟨s, hs⟩).2⟩,
    fun ⟨t, ht⟩ => ⟨_, sectionOf_hom a hD ⟨t, ht⟩⟩⟩

end ComplementaryLemmas.SpectralCurve
