import Canon.Lemmas.Alexander.SeifertPresentation
import Canon.Lemmas.Alexander.TrivialQuotient
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.SeifertAlexander
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistClasses
import Canon.Lemmas.FiniteTypeFoundations.Regluing.AlexanderTransfer
import Canon.Lemmas.FiniteTypeFoundations.Regluing.CutHomology
import Canon.Lemmas.FiniteTypeFoundations.Regluing.LoopCircle
import Canon.Lemmas.FiniteTypeFoundations.Regluing.SurfaceLoops

/-!
# The Alexander polynomial of a knot spanned by handles of a surface

The knot of a twist model spanned by a piece `B` of the surface of a splitting of a simply
connected manifold, whose loops carry the classes of the first handles of a frame while those off
`B` have none there, has the Seifert matrix `Ω L` restricted to the first handles, `L` the
projection to the classes killed by the second piece.

## Main results

* `seifertCorner_sub_transpose`: its skew part is the symplectic form;
* `isNormalizedAlexanderPolynomial_knot_of_classes`: the polynomial.
-/

open LaurentPolynomial Matrix Set Topology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open MoritaCore Regluing BandTwist

variable {n m : ℕ}

/-- The Seifert matrix of the first handles. -/
def seifertCorner (n m : ℕ) (L : Matrix (Fin (n + m) ⊕ Fin (n + m)) (Fin (n + m) ⊕ Fin (n + m)) ℤ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ :=
  (omegaMatrix (n + m) * L).submatrix (firstIndex n m) (firstIndex n m)

/-- The skew part of the Seifert matrix is the symplectic form. -/
theorem seifertCorner_sub_transpose
    {L : Matrix (Fin (n + m) ⊕ Fin (n + m)) (Fin (n + m) ⊕ Fin (n + m)) ℤ}
    (hL : omegaMatrix (n + m) * L + Lᵀ * omegaMatrix (n + m) = omegaMatrix (n + m)) :
    seifertCorner n m L - (seifertCorner n m L)ᵀ = ((1 : ℤˣ) : ℤ) • omegaMatrix n := by
  have h : omegaMatrix (n + m) * L - (omegaMatrix (n + m) * L)ᵀ = omegaMatrix (n + m) := by
    rw [Matrix.transpose_mul, omegaMatrix_transpose, Matrix.mul_neg, sub_neg_eq_add, hL]
  ext i j
  have hij := congrFun (congrFun h (firstIndex n m i)) (firstIndex n m j)
  simp only [seifertCorner, Matrix.sub_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Units.val_one, one_smul] at hij ⊢
  rw [hij]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [omegaMatrix, Matrix.J, Matrix.one_apply, Fin.ext_iff]

/-- The restriction of the classes to the first handles. -/
def firstPart (n m : ℕ) : Vec (n + m) →+ (Fin n ⊕ Fin n → ℤ) where
  toFun v i := v (firstIndex n m i)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The classes in the first handles. -/
def firstInclude (n m : ℕ) : (Fin n ⊕ Fin n → ℤ) →+ Vec (n + m) where
  toFun w := Sum.elim (Fin.append (fun i => w (Sum.inl i)) 0)
    (Fin.append (fun i => w (Sum.inr i)) 0)
  map_zero' := by
    funext a
    rcases a with a | a <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp
  map_add' w w' := by
    funext a
    rcases a with a | a <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp

/-- A class without coordinates in the last handles is one of the first. -/
theorem firstInclude_firstPart {v : Vec (n + m)} (hv : ∀ i, v (lastIndex n m i) = 0) :
    firstInclude n m (firstPart n m v) = v := by
  funext a
  rcases a with a | a <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) a
  · simp [firstInclude, firstPart]
  · simpa [firstInclude] using (hv (Sum.inl i)).symm
  · simp [firstInclude, firstPart]
  · simpa [firstInclude] using (hv (Sum.inr i)).symm

/-- The classes of the first handles. -/
theorem firstInclude_single (j : Fin n ⊕ Fin n) :
    firstInclude n m (Pi.single j 1) = Pi.single (firstIndex n m j) 1 := by
  funext a
  rcases a with a | a <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
    rcases j with j | j <;>
      simp [firstInclude, Pi.single_apply, Fin.ext_iff] <;> omega

/-- The form commutes with the restriction to the first handles. -/
theorem omegaMatrix_mulVec_firstPart (v : Vec (n + m)) :
    omegaMatrix n *ᵥ firstPart n m v = firstPart n m (omegaMatrix (n + m) *ᵥ v) := by
  funext i
  rcases i with i | i <;>
    simp [firstPart, omegaMatrix, Matrix.J, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.one_apply, apply_ite Neg.neg, ite_mul]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SimplyConnectedSpace M]
  {oM : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {gH : ℕ}
  {τ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {D : TwistModel oM H₁ H₂ τ}
  {c : ↥(H₁ ∩ H₂) × ℝ → M} {B : Set ↥(H₁ ∩ H₂)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [SimplyConnectedSpace M] in
/-- Levels on the same side of the pushed piece give the same loops. -/
theorem sameLoops_levelMap (hc : IsBicollar H₁ H₂ c) {G : Type} [CommGroup G]
    (ρ : PathTransport ↥(cutSet c B)ᶜ G) {s t : ℝ} (hs : s ≠ -1 / 2) (ht : t ≠ -1 / 2)
    (h : s < -1 / 2 ∧ t < -1 / 2 ∨ -1 / 2 < s ∧ -1 / 2 < t) :
    SameLoops (ρ.comap (levelMap hc B s hs)) (ρ.comap (levelMap hc B t ht)) := by
  refine sameLoops_comap_of_homotopic ρ ⟨⟨⟨fun q => ⟨c (q.2, (1 - (q.1 : ℝ)) * s + q.1 * t),
    notMem_cutSet hc (Or.inl ?_)⟩, (hc.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩,
    fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ne_of_lt (convex_Iio (-1 / 2 : ℝ) h₁ h₂ (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring))
    · exact ne_of_gt (convex_Ioi (-1 / 2 : ℝ) h₁ h₂ (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring))
  · simp [levelMap]
  · simp [levelMap]

/-- **The Alexander polynomial of the knot.** -/
theorem isNormalizedAlexanderPolynomial_knot_of_classes
    (hH : Manifold3.IsHeegaardSplitting gH H₁ H₂) (hc : IsBicollar H₁ H₂ c)
    (hsp : D.IsSpanned c B)
    (Tc : PathTransport ↥(H₁ ∩ H₂) (Multiplicative (Vec (n + m))))
    (hall : ∀ (A : Type) [AddCommGroup A] (ρ : PathTransport ↥(H₁ ∩ H₂) (Multiplicative A)),
      ∃ χ : Vec (n + m) →+ A, SameLoops ρ (Tc.map (AddMonoidHom.toMultiplicative χ)))
    (L : Matrix (Fin (n + m) ⊕ Fin (n + m)) (Fin (n + m) ⊕ Fin (n + m)) ℤ)
    (hL : omegaMatrix (n + m) * L + Lᵀ * omegaMatrix (n + m) = omegaMatrix (n + m))
    (hchar : ∀ (A : Type) [AddCommGroup A] (χ : Vec (n + m) →+ A),
      (∃ σ₁ : PathTransport ↥H₁ (Multiplicative A), SameLoops (σ₁.comap (inclFst H₁ H₂))
        (Tc.map (AddMonoidHom.toMultiplicative
          (χ.comp (1 - L).mulVecLin.toAddMonoidHom)))) ∧
      ∃ σ₂ : PathTransport ↥H₂ (Multiplicative A), SameLoops (σ₂.comap (inclSnd H₁ H₂))
        (Tc.map (AddMonoidHom.toMultiplicative (χ.comp L.mulVecLin.toAddMonoidHom))))
    (hout : ∀ (y : ↥(H₁ ∩ H₂)) (p : Path y y), (∀ t, p t ∉ closure B) →
      ∀ i, Multiplicative.toAdd (Tc.toFun p) (firstIndex n m i) = 0)
    (hin : ∀ (y : ↥(H₁ ∩ H₂)) (p : Path y y), (∀ t, p t ∈ B) →
      ∀ i, Multiplicative.toAdd (Tc.toFun p) (lastIndex n m i) = 0)
    (hgen : ∀ i, ∃ (y : ↥(H₁ ∩ H₂)) (p : Path y y), (∀ t, p t ∈ B) ∧
      Multiplicative.toAdd (Tc.toFun p) = Pi.single (firstIndex n m i) 1) :
    Alexander.IsNormalizedAlexanderPolynomial ↥D.knot.complement
      (seifertDet (seifertCorner n m L)) := by
  have hs := isTwoSidedSplitting hH
  set h₀ := isRegluingData_id (oM := oM) hs
  have hK : h₀.knot D = D.knot := Knot.Link.ext fun _ _ => rfl
  suffices Alexander.IsNormalizedAlexanderPolynomial ↥(h₀.knot D).complement
      (seifertDet (seifertCorner n m L)) by rwa [hK] at this
  have : PathConnectedSpace ↥(H₁ ∩ H₂) := pathConnectedSpace_surface hH
  have : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.1 hsp.isPathConnected
  set U := h₀.cutCompl D c B
  let toM : C(U, ↥(cutSet c B)ᶜ) := ⟨fun u => ⟨((u : ↥(h₀.knot D).complement) : M), fun h =>
    u.2 ⟨_, h, rfl⟩⟩, by fun_prop⟩
  let toU : C(↥(cutSet c B)ᶜ, U) := ⟨fun x => ⟨⟨x, fun h => x.2 (by
    rw [hK] at h
    exact hsp.carrier_subset_cutSet h)⟩, fun ⟨_, hy, hyx⟩ => x.2 (hyx ▸ hy)⟩, by fun_prop⟩
  have hUpc : IsPathConnected U := by
    have hiX : IsEmbedding (fun u : U => ((u : ↥(h₀.knot D).complement) : M)) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    rw [isPathConnected_iff_pathConnectedSpace, pathConnectedSpace_iff_univ,
      hiX.isInducing.isPathConnected_iff, image_univ, h₀.range_cutCompl hsp, image_id]
    exact isPathConnected_compl_cutSet hs hc hsp.closure_ne_univ
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hUpc
  have hopen : IsOpen U := by
    simp only [U, IsRegluingData.cutCompl, image_id]
    exact (isClosed_cutSet hs hc).isOpen_compl.preimage continuous_subtype_val
  obtain ⟨u₀⟩ : Nonempty U := inferInstance
  obtain ⟨nh, hn, hnU, hrel, huniv⟩ := Alexander.exists_module_of_cut.{0}
    (h₀.pushCollar hs hc hsp) (h₀.isOpenEmbedding_pushCollar hs hc hsp) U hopen hUpc
    (h₀.compl_cutCompl hs hc hsp)
    (h₀.pushOff hs hc hsp 1 one_ne_zero) (h₀.pushOff hs hc hsp (-1) (neg_ne_zero.2 one_ne_zero))
    (fun _ => rfl) (fun _ => rfl) u₀
  -- the classes of the complement at a level
  let Hu := Additive (Abelianization (FundamentalGroup U u₀))
  let toHu : Abelianization (FundamentalGroup U u₀) →* Multiplicative Hu :=
    MonoidHom.mk' (fun a => Multiplicative.ofAdd (Additive.ofMul a)) fun _ _ => rfl
  let ρ : PathTransport ↥(cutSet c B)ᶜ (Multiplicative Hu) :=
    ((classTransport u₀).map toHu).comap toU
  obtain ⟨χa, hχa⟩ := hall Hu (ρ.comap (levelMap hc B (-7 / 8) (by norm_num)))
  obtain ⟨χb, hχb⟩ := hall Hu (ρ.comap (levelMap hc B 0 (by norm_num)))
  let Ip : (Fin n ⊕ Fin n → ℤ) →+ Hu := χb.comp (firstInclude n m)
  let Im : (Fin n ⊕ Fin n → ℤ) →+ Hu := χa.comp (firstInclude n m)
  have hlevel : ∀ (s : ℝ) (hs0 : s ≠ 0) (z : ↥(H₁ ∩ H₂)) (p : Path z z),
      (ρ.comap (levelMap hc B (pushLevel s) fun e => hs0 (pushLevel_eq_iff.1 e))).toFun p =
        Multiplicative.ofAdd ((if 0 < s then χb else χa) (Multiplicative.toAdd (Tc.toFun p))) := by
    intro s hs0 z p
    have hlt : pushLevel s < -1 / 2 ∧ s < 0 ∨ -1 / 2 < pushLevel s ∧ 0 < s := by
      rcases lt_or_gt_of_ne hs0 with h | h
      · refine Or.inl ⟨?_, h⟩
        have := Real.arctan_lt_zero.2 h
        simp only [pushLevel]
        linarith [div_neg_of_neg_of_pos this (by positivity : (0 : ℝ) < 2 * Real.pi)]
      · refine Or.inr ⟨?_, h⟩
        have := Real.arctan_pos.2 h
        simp only [pushLevel]
        linarith [div_pos this (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rcases hlt with ⟨hl, hneg⟩ | ⟨hl, hpos⟩
    · rw [if_neg (not_lt.2 hneg.le)]
      exact (sameLoops_levelMap hc ρ _ _ (Or.inl ⟨hl, by norm_num⟩) z p).trans (hχa z p)
    · rw [if_pos hpos]
      exact (sameLoops_levelMap hc ρ _ _ (Or.inr ⟨hl, by norm_num⟩) z p).trans (hχb z p)
  -- the classes of the push-offs
  let cls : C(Circle, B) → Vec (n + m) := fun γ => Multiplicative.toAdd
    (Tc.toFun (circleLoop ((⟨Subtype.val, continuous_subtype_val⟩ : C(B, ↥(H₁ ∩ H₂))).comp γ)))
  have hpush : ∀ (γ : C(Circle, B)) (s : ℝ) (hs0 : s ≠ 0) (g : FundamentalGroup U u₀),
      RepresentsLoop g ((h₀.pushOff hs hc hsp s hs0).comp γ) →
      Additive.ofMul (Abelianization.of g) = (if 0 < s then χb else χa) (cls γ) := by
    intro γ s hs0 g hg
    rw [← classTransport_circleLoop hg]
    refine Multiplicative.ofAdd.injective (Eq.trans ?_ (hlevel s hs0 _ _))
    exact congrArg toHu ((classTransport u₀).toFun_congr _ _ fun _ => rfl)
  have hclsB : ∀ γ, firstInclude n m (firstPart n m (cls γ)) = cls γ := fun γ =>
    firstInclude_firstPart (hin _ _ fun t => Subtype.coe_prop _)
  have hbasis : ∀ j, ∃ γ : C(Circle, B), cls γ = Pi.single (firstIndex n m j) 1 := by
    intro j
    obtain ⟨y, p, hp, hpT⟩ := hgen j
    let yB : B := ⟨y, by simpa using hp 0⟩
    let q : Path yB yB := p.subtypeMk hp
    obtain ⟨γ, hγ1, hγ⟩ := exists_circleLoop_eq q
    refine ⟨γ, Eq.trans ?_ hpT⟩
    exact congrArg Multiplicative.toAdd (Tc.toFun_congr _ _ fun t => congrArg Subtype.val (hγ t))
  -- the coordinates of the complement
  obtain ⟨⟨σ₁, hσ₁⟩, -⟩ := hchar _ (firstPart n m)
  obtain ⟨-, σ₂, hσ₂⟩ := hchar _ (-firstPart n m)
  obtain ⟨τc, hτc⟩ := exists_transport_compl_cutSet (B := B) hs hc σ₁ σ₂ fun y p => by
    refine (hσ₁ _ (p.map continuous_subtype_val)).trans
      (Eq.trans ?_ (hσ₂ _ (p.map continuous_subtype_val)).symm)
    refine congrArg Multiplicative.ofAdd ?_
    have h0 : firstPart n m (Multiplicative.toAdd (Tc.toFun (p.map continuous_subtype_val))) = 0 :=
      funext (hout _ (p.map continuous_subtype_val) fun t => (p t).2)
    show firstPart n m ((1 - L) *ᵥ _) = -firstPart n m (L *ᵥ _)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, h0, zero_sub]
  obtain ⟨f, hf⟩ := exists_map_classTransport u₀ (τc.comap toM)
  let ℓ₀ : Hu →+ (Fin n ⊕ Fin n → ℤ) := MonoidHom.toAdditiveLeft f
  have hℓ : ∀ (γ : C(Circle, B)) (s : ℝ) (hs0 : s ≠ 0),
      ℓ₀ ((if 0 < s then χb else χa) (cls γ)) =
        if 0 < s then -firstPart n m (L *ᵥ cls γ)
        else firstPart n m (cls γ) - firstPart n m (L *ᵥ cls γ) := by
    intro γ s hs0
    obtain ⟨g, hg⟩ := exists_representsLoop u₀ ((h₀.pushOff hs hc hsp s hs0).comp γ)
    rw [← hpush γ s hs0 g hg, ← classTransport_circleLoop hg]
    refine (congrArg Multiplicative.toAdd (hf _ _)).trans ?_
    have e : (τc.comap toM).toFun (circleLoop ((h₀.pushOff hs hc hsp s hs0).comp γ)) =
        (τc.comap (levelMap hc B (pushLevel s) fun e => hs0 (pushLevel_eq_iff.1 e))).toFun
          (circleLoop ((⟨Subtype.val, continuous_subtype_val⟩ : C(B, ↥(H₁ ∩ H₂))).comp γ)) :=
      τc.toFun_congr _ _ fun _ => rfl
    rw [e]
    have hlv := pushLevel_mem s
    split_ifs with hpos
    · have hgt : -1 / 2 < pushLevel s := by
        have := Real.arctan_pos.2 hpos
        simp only [pushLevel]
        linarith [div_pos this (by positivity : (0 : ℝ) < 2 * Real.pi)]
      rw [(hτc _ _).2 hgt (by linarith [hlv.2]) _ _, hσ₂ _ _]
      rfl
    · have hlt' : pushLevel s < -1 / 2 := by
        have := Real.arctan_lt_zero.2 (lt_of_le_of_ne (not_lt.1 hpos) hs0)
        simp only [pushLevel]
        linarith [div_neg_of_neg_of_pos this (by positivity : (0 : ℝ) < 2 * Real.pi)]
      rw [(hτc _ _).1 hlt' _ _, hσ₁ _ _]
      show firstPart n m ((1 - L) *ᵥ _) = _
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub]
  -- the presentation
  let bas : Module.Basis (Fin (2 * n)) ℤ (Fin n ⊕ Fin n → ℤ) :=
    (Pi.basisFun ℤ (Fin n ⊕ Fin n)).reindex (halves n)
  let ℓ : Hu →+ (Fin (2 * n) → ℤ) :=
    ((LinearMap.funLeft ℤ ℤ (halves n).symm) ∘ₗ (-omegaMatrix n).mulVecLin).toAddMonoidHom.comp ℓ₀
  let κ : Hu →+ Alexander.Module nh hn :=
    MonoidHom.toAdditiveLeft (Abelianization.lift
      { toFun := fun g => Multiplicative.ofAdd (Alexander.Module.mk nh hn ⟨_, hnU g⟩)
        map_one' := by
          rw [← ofAdd_zero, ← Alexander.Module.mk_one nh hn]
          exact congrArg _ (congrArg _ (Subtype.ext (map_one _)))
        map_mul' := fun a b => by
          rw [← ofAdd_add, ← Alexander.Module.mk_mul]
          exact congrArg _ (congrArg _ (Subtype.ext (map_mul _ a b))) })
  have hκ : ∀ g : FundamentalGroup U u₀, κ (Additive.ofMul (Abelianization.of g)) =
      Alexander.Module.mk nh hn ⟨_, hnU g⟩ := fun _ => rfl
  have hcol : ∀ j i,
      ℓ (Ip (bas j)) i = reindex (halves n) (halves n) (seifertCorner n m L) i j ∧
      ℓ (Im (bas j)) i = reindex (halves n) (halves n) (seifertCorner n m L) j i := by
    intro j i
    obtain ⟨γ, hγ⟩ := hbasis ((halves n).symm j)
    have hb : firstInclude n m (bas j) = cls γ := by
      rw [hγ, ← firstInclude_single]
      simp [bas]
    have hp := hℓ γ 1 one_ne_zero
    have hm := hℓ γ (-1) (neg_ne_zero.2 one_ne_zero)
    rw [if_pos one_pos, if_pos one_pos] at hp
    rw [if_neg (by norm_num), if_neg (by norm_num)] at hm
    have hcorner : ∀ i', (omegaMatrix n *ᵥ firstPart n m (L *ᵥ cls γ)) i' =
        seifertCorner n m L i' ((halves n).symm j) := fun i' => by
      rw [omegaMatrix_mulVec_firstPart, Matrix.mulVec_mulVec, hγ, Matrix.mulVec_single_one]
      rfl
    constructor
    · simp only [ℓ, Ip, AddMonoidHom.comp_apply, hb, hp, LinearMap.toAddMonoidHom_coe,
        LinearMap.comp_apply, LinearMap.funLeft_apply, Matrix.mulVecLin_apply, Matrix.neg_mulVec,
        Matrix.mulVec_neg, neg_neg, reindex_apply, submatrix_apply, hcorner]
    · simp only [ℓ, Im, AddMonoidHom.comp_apply, hb, hm, LinearMap.toAddMonoidHom_coe,
        LinearMap.comp_apply, LinearMap.funLeft_apply, Matrix.mulVecLin_apply, Matrix.neg_mulVec,
        Matrix.mulVec_sub, reindex_apply, submatrix_apply, Pi.sub_apply]
      have hskew := congrFun (congrFun (seifertCorner_sub_transpose hL) ((halves n).symm i))
        ((halves n).symm j)
      simp only [Matrix.sub_apply, Matrix.transpose_apply, Units.val_one, one_smul] at hskew
      have hfirst : firstPart n m (cls γ) = Pi.single ((halves n).symm j) 1 := by
        rw [hγ]
        funext a
        rcases a with a | a <;> rcases (halves n).symm j with b | b <;>
          simp [firstPart, Pi.single_apply, Fin.ext_iff]
      rw [hfirst, Matrix.mulVec_single_one]
      rw [Pi.neg_apply, Pi.neg_apply, hcorner, Matrix.col_apply]
      linarith
  have hrelB : ∀ w, κ (Im w) = (T 1 : ℤ[T;T⁻¹]) • κ (Ip w) := by
    intro w
    refine DFunLike.congr_fun (f := (κ.comp Im).toIntLinearMap)
      (g := ((DistribSMul.toAddMonoidHom _ (T 1 : ℤ[T;T⁻¹])).comp (κ.comp Ip)).toIntLinearMap)
      ((Pi.basisFun ℤ (Fin n ⊕ Fin n)).ext fun j => ?_) w
    obtain ⟨γ, hγ⟩ := hbasis j
    obtain ⟨gp, hgp⟩ := exists_representsLoop u₀ ((h₀.pushOff hs hc hsp 1 one_ne_zero).comp γ)
    obtain ⟨gm, hgm⟩ := exists_representsLoop u₀
      ((h₀.pushOff hs hc hsp (-1) (neg_ne_zero.2 one_ne_zero)).comp γ)
    have hp := hpush γ 1 one_ne_zero gp hgp
    have hm := hpush γ (-1) (neg_ne_zero.2 one_ne_zero) gm hgm
    rw [if_pos one_pos, hγ, ← firstInclude_single] at hp
    rw [if_neg (by norm_num), hγ, ← firstInclude_single] at hm
    show κ (Im (Pi.basisFun ℤ _ j)) = (T 1 : ℤ[T;T⁻¹]) • κ (Ip (Pi.basisFun ℤ _ j))
    rw [Pi.basisFun_apply, show Im (Pi.single j 1) = _ from hm.symm,
      show Ip (Pi.single j 1) = _ from hp.symm, hκ, hκ]
    exact hrel γ gp gm hgp hgm
  have hsub : ∀ y : M, Subsingleton (Abelianization (FundamentalGroup M y)) := fun y =>
    Function.Surjective.subsingleton (f := Abelianization.of) QuotientGroup.mk_surjective
  have := isCyclic_abelianization_complement hsub (h₀.tube D) (u₀ : ↥(h₀.knot D).complement)
  have hker := nh.ker_eq_commutator_of_isCyclic_abelianization hn
  have hdet := det_sub_transpose_reindex (seifertCorner_sub_transpose hL)
  have hord := Alexander.isOrder_det_of_seifert_presentation bas κ Ip Im ℓ
    (reindex (halves n) (halves n) (seifertCorner n m L)) (fun i j => (hcol j i).1)
    (fun i j => (hcol j i).2) hdet hrelB
    (fun A _ _ g hg => by
      obtain ⟨F, hF, hu⟩ := huniv A g fun γ gp gm hgp hgm => by
        rw [hpush γ 1 one_ne_zero gp hgp, hpush γ (-1) (neg_ne_zero.2 one_ne_zero) gm hgm,
          if_pos one_pos, if_neg (by norm_num), ← hclsB γ]
        exact hg _
      refine ⟨F, fun a => ?_, fun F' hF' => hu F' fun a => (congrArg F' (hκ a)).symm.trans (hF' _)⟩
      obtain ⟨a, rfl⟩ := Additive.ofMul.surjective a
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      exact (congrArg F (hκ a)).trans (hF a))
    fun A _ _ hA G => Alexander.Module.linearMap_eq_zero_of_ker_eq_commutator nh hn hker hA G
  obtain ⟨hinv, hone⟩ := isConwayNormalized_seifertDet (seifertCorner_sub_transpose hL)
  have hXp : PathConnectedSpace ↥(h₀.knot D).complement := by
    have hp := (h₀.tube D).isPathConnected_compl_range 0
    rw [← Knot.Tube.coe_complement_eq_compl_range] at hp
    exact isPathConnected_iff_pathConnectedSpace.1 hp
  refine ⟨⟨hXp, u₀, nh, hn, hker, ?_⟩, hinv, hone⟩
  rw [← seifertDet_reindex]
  exact hord.unit_mul (isUnit_T _)

end FiniteTypeFoundations
