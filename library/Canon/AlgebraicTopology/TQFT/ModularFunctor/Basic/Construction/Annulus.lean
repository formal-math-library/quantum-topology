import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Annulus

/-- the unit circle of ℝ² -/
abbrev Sph : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- the data of `IsAnnulus` -/
structure Ann (Y : ExtendedSurface) where
  e : Y.carrier ≃ₜ Sph × unitInterval
  i₀ : Y.boundaryIndex
  i₁ : Y.boundaryIndex
  ne : i₀ ≠ i₁
  all : ∀ j, j = i₀ ∨ j = i₁
  r₀ : range (e ∘ Y.param i₀) = univ ×ˢ {0}
  r₁ : range (e ∘ Y.param i₁) = univ ×ˢ {1}
  refl : ∀ s t : stdPLCircle, (t : Fin (2 + 1) →₀ ℝ) =
    Finsupp.equivMapDomain (Equiv.swap 1 2) (s : Fin (2 + 1) →₀ ℝ) →
      (e (Y.param i₁ t)).1 = (e (Y.param i₀ s)).1

variable {Y : ExtendedSurface} (hs : SurfTop) (hc : CircTop) (D : Ann Y)

include hs hc in
lemma emb0 : IsEmbedding (paramC Y D.i₀) := by
  have := hc.1
  have := (hs Y).2.1
  refine ((paramC Y D.i₀).continuous.isClosedEmbedding fun a b h => ?_).isEmbedding
  rw [paramC_apply hs, paramC_apply hs] at h
  exact Y.param_injective D.i₀ h

lemma e_param0 (s : stdPLCircle) : (D.e (Y.param D.i₀ s)).2 = 0 := by
  have : (D.e ∘ Y.param D.i₀) s ∈ range (D.e ∘ Y.param D.i₀) := mem_range_self s
  rw [D.r₀] at this
  exact this.2

include hs in
lemma mem0 (y : Y.carrier) : D.e.symm ((D.e y).1, 0) ∈ range (paramC Y D.i₀) := by
  have : ((D.e y).1, (0 : unitInterval)) ∈ range (D.e ∘ Y.param D.i₀) := by
    rw [D.r₀]; exact ⟨mem_univ _, rfl⟩
  obtain ⟨s, hs'⟩ := this
  exact ⟨s, by rw [paramC_apply hs, ← hs']; simp⟩

/-- the retraction of the annulus onto its circle `i₀`, read in `S¹` -/
def kap : C(Y.carrier, stdPLCircle) :=
  ⟨fun y => (emb0 hs hc D).toHomeomorph.symm ⟨_, mem0 hs D y⟩,
    (emb0 hs hc D).toHomeomorph.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩

lemma p0_kap (y : Y.carrier) : paramC Y D.i₀ (kap hs hc D y) = D.e.symm ((D.e y).1, 0) := by
  have := congrArg Subtype.val
    ((emb0 hs hc D).toHomeomorph.apply_symm_apply ⟨_, mem0 hs D y⟩)
  exact this

lemma kap_p0 : (kap hs hc D).comp (paramC Y D.i₀) = ContinuousMap.id _ := by
  ext1 s
  apply (emb0 hs hc D).injective
  simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, p0_kap]
  rw [paramC_apply hs, ← e_param0 D s]
  simp

lemma kap_p1 : (kap hs hc D).comp (paramC Y D.i₁) = reflC := by
  ext1 t
  apply (emb0 hs hc D).injective
  simp only [ContinuousMap.comp_apply, p0_kap]
  have ht : (t : Fin (2 + 1) →₀ ℝ) =
      Finsupp.equivMapDomain (Equiv.swap 1 2) (stdPLCircle.reflect t : Fin (2 + 1) →₀ ℝ) := by
    conv_lhs => rw [← stdPLCircle.reflect_reflect t]
    exact stdPLCircle.reflectLinear_apply _
  rw [paramC_apply hs, D.refl _ _ ht, paramC_apply hs, ← e_param0 D (stdPLCircle.reflect t)]
  simp [reflC]

/-- the deformation of the annulus onto its circle `i₀` -/
def Hm : ((paramC Y D.i₀).comp (kap hs hc D)).Homotopy (ContinuousMap.id Y.carrier) where
  toFun p := D.e.symm ((D.e p.2).1,
    ⟨(p.1 : ℝ) * ((D.e p.2).2 : ℝ), unitInterval.mul_mem p.1.2 (D.e p.2).2.2⟩)
  continuous_toFun := by
    refine D.e.symm.continuous.comp (Continuous.prodMk (by fun_prop) ?_)
    exact Continuous.subtype_mk (by fun_prop) _
  map_zero_left y := by
    simp only [ContinuousMap.comp_apply, p0_kap, Set.Icc.coe_zero, zero_mul]
    rfl
  map_one_left y := by
    simp only [Set.Icc.coe_one, one_mul, ContinuousMap.id_apply]
    exact D.e.symm_apply_apply y

omit [NeZero n] in
lemma hol_add (Y : ExtendedSurface) (i : Y.boundaryIndex) (ρ ρ' : Coc (ZMod n) Y.carrier) :
    hol Y i (ρ + ρ') = hol Y i ρ + hol Y i ρ' := by
  simp only [hol, map_add, ev_add]

omit [NeZero n] in
lemma hol_cob (Y : ExtendedSurface) (i : Y.boundaryIndex) (g : Y.carrier → ZMod n) :
    hol Y i (cob g) = 0 := by
  simp only [hol, pull_cob, ev_cob, sub_self]

omit [NeZero n] in
lemma hol_add_cob (Y : ExtendedSurface) (i : Y.boundaryIndex) (ρ : Coc (ZMod n) Y.carrier)
    (g : Y.carrier → ZMod n) : hol Y i (ρ + cob g) = hol Y i ρ := by
  rw [hol_add, hol_cob, add_zero]

omit [NeZero n] in
lemma hol0_kap (σ : Coc (ZMod n) stdPLCircle) :
    hol Y D.i₀ (pull (kap hs hc D) σ) = ev σ stdLoop := by
  show ev (pull ((kap hs hc D).comp (paramC Y D.i₀)) σ) stdLoop = _
  rw [kap_p0]; rfl

omit [NeZero n] in
lemma hol1_kap (h6 : LoopReflect (ZMod n)) (σ : Coc (ZMod n) stdPLCircle) :
    hol Y D.i₁ (pull (kap hs hc D) σ) = - ev σ stdLoop := by
  show ev (pull ((kap hs hc D).comp (paramC Y D.i₁)) σ) stdLoop = _
  rw [kap_p1]; exact h6 σ

omit [NeZero n] in
/-- HomotopyInv for the deformation onto the circle `i₀` -/
lemma decomp (h3 : HomotopyInv (ZMod n)) (ρ : Coc (ZMod n) Y.carrier) :
    ∃ u : Y.carrier → ZMod n, ρ = pull (kap hs hc D) (pull (paramC Y D.i₀) ρ) + cob u :=
  ⟨_, (h3 _ _ _ _ (Hm hs hc D) ρ).symm⟩

include hs hc in
omit [NeZero n] in
lemma hol_rel (h3 : HomotopyInv (ZMod n)) (h6 : LoopReflect (ZMod n))
    (ρ : Coc (ZMod n) Y.carrier) : hol Y D.i₁ ρ = - hol Y D.i₀ ρ := by
  obtain ⟨u, hu⟩ := decomp n hs hc D h3 ρ
  conv_lhs => rw [hu]
  rw [hol_add_cob, hol1_kap n hs hc D h6]; rfl

/-- a cocycle on the circle with holonomy a -/
def sig (h5 : CircleEx (ZMod n)) (a : ZMod n) : Coc (ZMod n) stdPLCircle := (h5 a).choose

omit [NeZero n] in
lemma sig_spec (h5 : CircleEx (ZMod n)) (a : ZMod n) : ev (sig n h5 a) stdLoop = a :=
  (h5 a).choose_spec

/-- the standard bundle with holonomy a around the circle `i₀` -/
def rhoA (h5 : CircleEx (ZMod n)) (a : ZMod n) : Coc (ZMod n) Y.carrier :=
  pull (kap hs hc D) (sig n h5 a)

omit [NeZero n] in
lemma hol_rhoA (h5 : CircleEx (ZMod n)) (a : ZMod n) : hol Y D.i₀ (rhoA n hs hc D h5 a) = a := by
  rw [rhoA, hol0_kap, sig_spec]

omit [NeZero n] in
/-- every bundle is a standard one up to gauge -/
lemma struct (h3 : HomotopyInv (ZMod n)) (h4 : CircleGen (ZMod n)) (h5 : CircleEx (ZMod n))
    (ρ : Coc (ZMod n) Y.carrier) :
    ∃ g : Y.carrier → ZMod n, ρ = rhoA n hs hc D h5 (hol Y D.i₀ ρ) + cob g := by
  obtain ⟨u, hu⟩ := decomp n hs hc D h3 ρ
  set τ := pull (paramC Y D.i₀) ρ
  have h0 : ev (τ - sig n h5 (hol Y D.i₀ ρ)) stdLoop = 0 := by
    show ev τ stdLoop - ev (sig n h5 (hol Y D.i₀ ρ)) stdLoop = 0
    rw [sig_spec]; exact sub_self _
  obtain ⟨g₀, -, hg₀⟩ := h4 _ h0
  refine ⟨g₀ ∘ kap hs hc D + u, ?_⟩
  have hτ : τ = sig n h5 (hol Y D.i₀ ρ) + cob g₀ := by rw [← hg₀]; abel
  conv_lhs => rw [hu, hτ]
  rw [map_add, pull_cob, map_add, rhoA, add_assoc]

/-- a path from the base point of `i₀` to any point -/
def join (y : Y.carrier) : Path (bp Y D.i₀) y := by
  have := hc.2.2.1
  refine (((PathConnectedSpace.somePath (vtx 0) (kap hs hc D y)).map
    (paramC Y D.i₀).continuous).cast ?_ rfl).trans ((Hm hs hc D).evalAt y)
  rw [bp, paramC_apply hs]

include hs hc in
omit [NeZero n] in
lemma cob_zero (g : Y.carrier → ZMod n) (hg : cob g = 0) (y : Y.carrier) :
    g y = g (bp Y D.i₀) := by
  have := congrArg (fun ρ => ev ρ (join hs hc D y)) hg
  simp only [ev_cob] at this
  exact sub_eq_zero.mp this

lemma chi_ne_zero (b a : ZMod n) : chi n b a ≠ 0 := right_ne_zero_of_mul_eq_one (chi_neg_mul n b a)

lemma chi_add_left (b b' a : ZMod n) : chi n (b + b') a = chi n b a * chi n b' a := by
  simp only [chi, mul_add, AddChar.map_add_eq_mul]

lemma chi_neg_left (b a : ZMod n) : chi n (-b) a = chi n b (-a) := by
  simp only [chi, mul_neg, neg_mul]

lemma wt_two (Y : LES n) (D : Ann Y.toExtendedSurface) (g : Y.toExtendedSurface.carrier → ZMod n) :
    wt n Y g = chi n (Y.label D.i₀).2 (g (bp _ D.i₀)) * chi n (Y.label D.i₁).2 (g (bp _ D.i₁)) := by
  rw [wt, ← finprod_mem_univ]
  have : (univ : Set Y.toExtendedSurface.boundaryIndex) = {D.i₀, D.i₁} := by
    ext j; simp only [mem_univ, mem_insert_iff, mem_singleton_iff, true_iff]; exact D.all j
  rw [this, finprod_mem_pair D.ne]

lemma wt_match (Y : LES n) (D : Ann Y.toExtendedSurface)
    (hb : (Y.label D.i₁).2 = -(Y.label D.i₀).2) (g : Y.toExtendedSurface.carrier → ZMod n) :
    wt n Y g = chi n (Y.label D.i₀).2 (g (bp _ D.i₀) - g (bp _ D.i₁)) := by
  rw [wt_two n Y D, hb, chi_neg_left, sub_eq_add_neg, chi_add]

variable (Y : LES n) (E : Ann Y.toExtendedSurface)

include hs hc in
lemma vanish_a (h3 : HomotopyInv (ZMod n)) (h6 : LoopReflect (ZMod n))
    (ha : (Y.label E.i₁).1 ≠ -(Y.label E.i₀).1) : ∀ φ ∈ Vsp n Y, φ = 0 := by
  intro φ hφ
  funext ρ
  by_cases h : hol _ E.i₀ ρ = (Y.label E.i₀).1
  · refine hφ.supp ρ E.i₁ ?_
    rw [hol_rel n hs hc E h3 h6, h]
    exact fun h' => ha h'.symm
  · exact hφ.supp ρ E.i₀ h

lemma vanish_b (hb : (Y.label E.i₁).2 ≠ -(Y.label E.i₀).2) : ∀ φ ∈ Vsp n Y, φ = 0 := by
  intro φ hφ
  funext ρ
  have hb' : (Y.label E.i₀).2 + (Y.label E.i₁).2 ≠ 0 :=
    fun h => hb (eq_neg_of_add_eq_zero_right h)
  obtain ⟨c, hc'⟩ := chi_ne_one n hb'
  have h := hφ.equiv ρ (fun _ => c)
  have h0 : cob (A := ZMod n) (X := Y.toExtendedSurface.carrier) (fun _ => c) = 0 :=
    coc_ext fun _ _ _ => sub_self c
  rw [h0, add_zero, wt_two n Y E, ← chi_add_left] at h
  have : (1 - chi n ((Y.label E.i₀).2 + (Y.label E.i₁).2) c) * φ ρ = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd (sub_eq_zero.1 h').symm hc'
  · exact h'

open scoped Classical in
/-- the generator of V for matching labels -/
def phi (h3 : HomotopyInv (ZMod n)) (h4 : CircleGen (ZMod n)) (h5 : CircleEx (ZMod n))
    (ρ : Coc (ZMod n) Y.toExtendedSurface.carrier) : ℂ :=
  if hol _ E.i₀ ρ = (Y.label E.i₀).1 then wt n Y (struct n hs hc E h3 h4 h5 ρ).choose else 0

lemma phi_mem (h3 : HomotopyInv (ZMod n)) (h4 : CircleGen (ZMod n)) (h5 : CircleEx (ZMod n))
    (h6 : LoopReflect (ZMod n)) (hm : Y.label E.i₁ = -Y.label E.i₀) :
    phi n hs hc Y E h3 h4 h5 ∈ Vsp n Y := by
  have ha : (Y.label E.i₁).1 = -(Y.label E.i₀).1 := by rw [hm]; rfl
  have hb : (Y.label E.i₁).2 = -(Y.label E.i₀).2 := by rw [hm]; rfl
  refine ⟨fun ρ g => ?_, fun ρ i h => ?_⟩
  · unfold phi
    by_cases h : hol _ E.i₀ ρ = (Y.label E.i₀).1
    · rw [if_pos (by rw [hol_add_cob]; exact h), if_pos h]
      have e1 := (struct n hs hc E h3 h4 h5 (ρ + cob g)).choose_spec
      have e2 := (struct n hs hc E h3 h4 h5 ρ).choose_spec
      set G := (struct n hs hc E h3 h4 h5 (ρ + cob g)).choose
      set G' := (struct n hs hc E h3 h4 h5 ρ).choose
      rw [hol_add_cob] at e1
      have k1 := eq_sub_of_add_eq' e1.symm
      have k2 := eq_sub_of_add_eq' e2.symm
      have hcob : cob (G - G' - g) = 0 := by
        rw [map_sub, map_sub, k1, k2]; abel
      have hd := cob_zero n hs hc E _ hcob (bp _ E.i₁)
      simp only [Pi.sub_apply] at hd
      rw [wt_match n Y E hb, wt_match n Y E hb, wt_match n Y E hb, ← chi_add]
      congr 1
      linear_combination -hd
    · rw [if_neg (by rw [hol_add_cob]; exact h), if_neg h, mul_zero]
  · unfold phi
    rcases E.all i with rfl | rfl
    · rw [if_neg h]
    · rw [if_neg]
      intro h'
      apply h
      rw [hol_rel n hs hc E h3 h6, h', ha]

lemma phi_ne (h3 : HomotopyInv (ZMod n)) (h4 : CircleGen (ZMod n)) (h5 : CircleEx (ZMod n))
    (hm : Y.label E.i₁ = -Y.label E.i₀) :
    phi n hs hc Y E h3 h4 h5 (rhoA n hs hc E h5 (Y.label E.i₀).1) ≠ 0 := by
  have hb : (Y.label E.i₁).2 = -(Y.label E.i₀).2 := by rw [hm]; rfl
  unfold phi
  rw [if_pos (hol_rhoA n hs hc E h5 _), wt_match n Y E hb]
  exact chi_ne_zero n _ _

lemma eval_inj (h3 : HomotopyInv (ZMod n)) (h4 : CircleGen (ZMod n)) (h5 : CircleEx (ZMod n))
    (φ : Coc (ZMod n) Y.toExtendedSurface.carrier → ℂ) (hφ : φ ∈ Vsp n Y)
    (h0 : φ (rhoA n hs hc E h5 (Y.label E.i₀).1) = 0) : φ = 0 := by
  funext ρ
  show φ ρ = 0
  by_cases h : hol _ E.i₀ ρ = (Y.label E.i₀).1
  · obtain ⟨g, hg⟩ := struct n hs hc E h3 h4 h5 ρ
    rw [hg, hφ.equiv, h, h0, mul_zero]
  · exact hφ.supp ρ E.i₀ h

include hs hc in
theorem core (h3 : HomotopyInv (ZMod n)) (h4 : CircleGen (ZMod n)) (h5 : CircleEx (ZMod n))
    (h6 : LoopReflect (ZMod n)) :
    (Y.label E.i₁ = -Y.label E.i₀ → Module.finrank ℂ (Vsp n Y) = 1) ∧
      (Y.label E.i₁ ≠ -Y.label E.i₀ → Module.finrank ℂ (Vsp n Y) = 0) := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · set ρ₀ := rhoA n hs hc E h5 (Y.label E.i₀).1
    let f : Vsp n Y →ₗ[ℂ] ℂ := (LinearMap.proj ρ₀).comp (Vsp n Y).subtype
    have hf : Function.Bijective f := by
      refine ⟨(injective_iff_map_eq_zero f).2 fun φ h => Subtype.ext ?_, fun z => ?_⟩
      · exact eval_inj n hs hc Y E h3 h4 h5 φ.1 φ.2 h
      · refine ⟨(z / phi n hs hc Y E h3 h4 h5 ρ₀) • ⟨_, phi_mem n hs hc Y E h3 h4 h5 h6 hm⟩, ?_⟩
        show (z / phi n hs hc Y E h3 h4 h5 ρ₀) * phi n hs hc Y E h3 h4 h5 ρ₀ = z
        exact div_mul_cancel₀ z (phi_ne n hs hc Y E h3 h4 h5 hm)
    exact (LinearEquiv.ofBijective f hf).finrank_eq.trans (Module.finrank_self ℂ)
  · have hv : ∀ φ ∈ Vsp n Y, φ = 0 := by
      by_cases ha : (Y.label E.i₁).1 = -(Y.label E.i₀).1
      · refine vanish_b n Y E fun hb => hm (Prod.ext ?_ ?_)
        · exact ha
        · exact hb
      · exact vanish_a n hs hc Y E h3 h6 ha
    have : Vsp n Y = ⊥ := (Submodule.eq_bot_iff _).2 hv
    rw [this, finrank_bot]

end Annulus

namespace Annulus
theorem annulusDim (h1 : SurfTop) (h2 : CircTop) (h3 : HomotopyInv (ZMod n))
    (h4 : CircleGen (ZMod n)) (h5 : CircleEx (ZMod n)) (h6 : LoopReflect (ZMod n)) :
    AnnulusDim n := by
  intro Y hY i j hij
  obtain ⟨e, i₀, i₁, hne, hall, r0, r1, hr⟩ := hY
  have hdual : Y.label i = dual (Y.label j) ↔ Y.label i₁ = -Y.label i₀ := by
    show Y.label i = -Y.label j ↔ Y.label i₁ = -Y.label i₀
    rcases hall i with hi | hi <;> rcases hall j with hj | hj <;> subst hi hj <;>
      first | exact absurd rfl hij | exact Iff.rfl |
        exact ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
  let E : Ann Y.toExtendedSurface := ⟨e, i₀, i₁, hne, hall, r0, r1, hr⟩
  exact (core n h1 h2 Y E h3 h4 h5 h6).imp (fun h hl => h (hdual.1 hl))
    fun h hl => h fun h' => hl (hdual.2 h')

end Annulus

end DijkgraafWitten
