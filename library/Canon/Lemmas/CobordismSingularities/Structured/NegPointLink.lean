import Canon.CobordismSingularities.Structured.Bord
import Canon.Lemmas.CobordismSingularities.Structured.NegBody

/-!
# Links of codimension one reflected

A link of codimension one has body coordinates alone.  Negating all of them, and with them the
points and vectors of these links among the sources of the identifications of walls, takes the
bordisms and singularity data of a shape to those of the shape with these links reflected: the
strata and the points of the walls stay where they are.

## Main definitions

* `CobordismSingularities.StructuredShape.negPointLink X`: the shape with reflected links.
* `CobordismSingularities.negPointWall`: the same reparametrisation of identifications of walls.

## Main results

* `CobordismSingularities.StructuredShape.IsStratified.negPointLink`.
* `CobordismSingularities.StructuredShape.IsLinkFibre.negPointLink`,
  `CobordismSingularities.StructuredShape.IsLinkBundle.negPointLink`.
-/

open CategoryTheory Bundle HigherBord

open scoped ContDiff

namespace CobordismSingularities

variable {n k l m : ℕ}

/-- The sign with which the coordinates of a link of codimension `i + 1` are read. -/
def pointLinkSign (i : ℕ) : ℝ := if i = 0 then -1 else 1

/-- A link of positive length is read as it is. -/
theorem pointLinkSign_of_pos {i : ℕ} (h : 0 < i) : pointLinkSign i = 1 := if_neg h.ne'

/-- The sign is one or minus one. -/
theorem pointLinkSign_mul_self (i : ℕ) : pointLinkSign i * pointLinkSign i = 1 := by
  unfold pointLinkSign; split <;> norm_num

/-- Reading twice changes nothing. -/
theorem pointLinkSign_smul_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (i : ℕ) (x : M) :
    pointLinkSign i • pointLinkSign i • x = x := by
  rw [smul_smul, pointLinkSign_mul_self, one_smul]

/-- A triple of an identification of a wall of codimension `i + 1`, its point of the link read
with the sign. -/
def negPointWall (i : ℕ) (w : WallGraph n l) : WallGraph n l :=
  ((w.1.1, pointLinkSign i • w.1.2), w.2)

/-- A continuous family of smooth maps after a rescaling is one. -/
theorem IsSmoothFamily.comp_smul {A : Type} [TopologicalSpace A] {r r' : ℕ} {U : Set A}
    {Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ)} (h : IsSmoothFamily U Ψ) (c d : ℝ) :
    IsSmoothFamily U fun a e => d • Ψ a (c • e) := by
  let g : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := c • ContinuousLinearMap.id ℝ _
  let P : (Fin r' → ℝ) →L[ℝ] (Fin r' → ℝ) := d • ContinuousLinearMap.id ℝ _
  refine ⟨fun a ha => P.contDiff.comp ((h.1 a ha).comp g.contDiff), fun q => ?_⟩
  have hd : ∀ a ∈ U, ∀ e, iteratedFDeriv ℝ q (fun e => d • Ψ a (c • e)) e =
      P.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ q (Ψ a) (g e)).compContinuousLinearMap fun _ => g) := fun a ha e => by
    have h1 : ContDiff ℝ q (Ψ a) := (h.1 a ha).of_le (WithTop.coe_le_coe.2 le_top)
    rw [← g.iteratedFDeriv_comp_right h1 e le_rfl,
      ← P.iteratedFDeriv_comp_left (h1.comp g.contDiff).contDiffAt le_rfl]
    rfl
  refine ContinuousOn.congr ?_ fun p hp => hd p.1 hp.1 p.2
  refine (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin q => Fin r → ℝ) (Fin r' → ℝ) (Fin r' → ℝ) P).continuous.comp_continuousOn
    ((ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin q => g)).continuous.comp_continuousOn ?_)
  exact (h.2 q).comp (continuous_fst.prodMk (g.continuous.comp continuous_snd)).continuousOn
    fun p hp => ⟨hp.1, trivial⟩

/-- Scaling commutes with padding by zeros. -/
theorem extendZero_smul {r : ℕ} (c : ℝ) (v : Fin r → ℝ) :
    extendZero r (c • v) = c • extendZero r v := by
  funext p
  by_cases h : p < r <;> simp [extendZero, h]

/-- An identification of a wall stays one when the points of the link are rescaled. -/
theorem IsWallMap.negPoint {i₀ i : ℕ} {D : Set (FamilyVector n l × PointVector)}
    {W : Set (WallGraph n l)} (h : IsWallMap k i D W) :
    IsWallMap k i ((fun p => (p.1, pointLinkSign i₀ • p.2)) ⁻¹' D) (negPointWall i₀ ⁻¹' W) := by
  obtain ⟨ι, hW, hc, hinj, hproj, hpt, hlin, hsm⟩ := h
  let σ : FamilyVector n l × PointVector → FamilyVector n l × PointVector :=
    fun p => (p.1, pointLinkSign i₀ • p.2)
  have hσ : ∀ p, σ (σ p) = p := fun p => Prod.ext rfl (pointLinkSign_smul_smul i₀ p.2)
  have hσc : Continuous σ := continuous_fst.prodMk ((continuous_const_smul _).comp continuous_snd)
  refine ⟨fun p => ι (σ p), ?_, hc.comp hσc.continuousOn fun _ hp => hp, fun p hp q hq he => ?_,
    fun p hp => hproj _ hp, fun p hp q hq h1 h2 => hpt _ hp _ hq h1
      (congrArg (pointLinkSign i₀ • ·) h2), fun s e => ?_, fun p₀ hp₀ => ?_⟩
  · subst hW
    ext w
    constructor
    · rintro ⟨q, hq, hw⟩
      have h1 : q = σ w.1 := congrArg Prod.fst hw
      exact ⟨w.1, (Set.mem_of_eq_of_mem h1.symm hq :), Prod.ext rfl
        ((congrArg ι h1.symm).trans (congrArg Prod.snd hw :))⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨σ p, hp, rfl⟩
  · exact (hσ p).symm.trans ((congrArg σ (hinj hp hq he)).trans (hσ q))
  · obtain ⟨L, hL⟩ := hlin s (pointLinkSign i₀ • e)
    refine ⟨L ∘ₗ LinearMap.id.prodMap (pointLinkSign i₀ • LinearMap.id), fun p hp h1 h2 => ?_⟩
    exact hL _ hp h1 (congrArg (pointLinkSign i₀ • ·) h2)
  · obtain ⟨U, hU, hpU, r, r', Ψ, hΨ, hr⟩ := hsm _ hp₀
    refine ⟨U, hU, hpU, r, r', fun x e => (1 : ℝ) • Ψ x (pointLinkSign i₀ • e),
      hΨ.comp_smul _ _, fun p hp hs h0 => ?_⟩
    obtain ⟨e, u, he, hι⟩ := hr _ hp hs h0
    refine ⟨pointLinkSign i₀ • e, pointLinkSign i₀ • u, ?_, ?_⟩
    · rw [← pointLinkSign_smul_smul i₀ p.2, show pointLinkSign i₀ • p.2 = _ from he]
      exact Prod.ext (extendZero_smul _ _).symm (extendZero_smul _ _).symm
    · show ι (σ p) = _
      refine (show ι (σ p) = _ from hι).trans ?_
      simp only [one_smul, pointLinkSign_smul_smul]
      refine Prod.ext rfl (congrArg (extendZero r') ?_)
      let g : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := pointLinkSign i₀ • ContinuousLinearMap.id ℝ _
      have hg : g (pointLinkSign i₀ • e) = e := pointLinkSign_smul_smul i₀ e
      have hd : HasFDerivAt (Ψ p.1.1) (fderiv ℝ (Ψ p.1.1) e) (g (pointLinkSign i₀ • e)) :=
        hg.symm ▸ ((hΨ.1 _ hs).differentiable (by simp) e).hasFDerivAt
      refine Eq.trans ?_ (congrArg (fun L : (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ) =>
        L (pointLinkSign i₀ • u)) (hd.comp _ g.hasFDerivAt).fderiv).symm
      exact (congrArg (fderiv ℝ (Ψ p.1.1) e) (pointLinkSign_smul_smul i₀ u)).symm

namespace StructuredShape

variable (X : StructuredShape n k)

/-- The shape with the links of codimension one reflected, in the links and in the sources of the
identifications of the walls inside links. -/
def negPointLink : StructuredShape n k :=
  ⟨X.bundle, fun i j => {q | ((pointLinkSign i • q.1.1, q.1.2), q.2) ∈ X.link i j},
    fun i i' j => {w | ((w.1.1, pointLinkSign i' • w.1.2), w.2) ∈ X.linkWall i i' j}⟩

/-- The sources of the identifications are those of the shape, read with the sign. -/
theorem wallDomain_negPointLink (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (G : Set (X.Graph i.succ l)) :
    X.negPointLink.wallDomain i j G =
      (fun p : FamilyVector n l × PointVector => (p.1, pointLinkSign i • p.2)) ⁻¹'
        X.wallDomain i j G := by
  ext p
  constructor
  · rintro ⟨zS, hS, zE, hE, hx, rfl⟩
    exact ⟨zS, hS, _, hE, hx, rfl⟩
  · rintro ⟨zS, hS, zE, hE, hx, hp⟩
    refine ⟨zS, hS, ((pointLinkSign i • zE.1.1, zE.1.2), zE.2), ?_, hx, ?_⟩
    · show ((pointLinkSign i • pointLinkSign i • zE.1.1, zE.1.2), zE.2) ∈ X.link i j
      rwa [pointLinkSign_smul_smul]
    · refine Prod.ext (congrArg Prod.fst hp :) ?_
      exact (pointLinkSign_smul_smul (i : ℕ) p.2).symm.trans
        (congrArg (fun q : FamilyVector n l × PointVector => pointLinkSign i • q.2) hp)

/-- The products of walls with cones are the same. -/
theorem coneGraph_negPointLink (i : Fin k) (j : Fin ((i : ℕ) + 1)) (G : Set (X.Graph i.succ l))
    (W : Set (WallGraph n l)) :
    X.negPointLink.coneGraph i j G (negPointWall i ⁻¹' W) = X.coneGraph i j G W := by
  ext z
  constructor
  · rintro ⟨zS, hS, zE, hE, p, hp, a, b, ha, hv, h⟩
    exact ⟨zS, hS, _, hE, p, hp, a, b, ha, hv, h⟩
  · rintro ⟨zS, hS, zE, hE, p, hp, a, b, ha, hv, h⟩
    refine ⟨zS, hS, ((pointLinkSign i • zE.1.1, zE.1.2), zE.2), ?_, p, ?_, a, b, ha, hv, h⟩
    · show ((pointLinkSign i • pointLinkSign i • zE.1.1, zE.1.2), zE.2) ∈ X.link i j
      rwa [pointLinkSign_smul_smul]
    · show ((zS.1, pointLinkSign i • pointLinkSign i • zE.1.1), p) ∈ W
      rwa [pointLinkSign_smul_smul]

variable {X}

/-- Collars of the shape with reflected links. -/
theorem IsCollared.negPointLink {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ} {G : Set (X.Graph i.succ l)}
    {Gj : Set (X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l)} {W : Set (WallGraph n l)}
    (h : X.IsCollared i j ε G Gj W) :
    X.negPointLink.IsCollared i j ε G Gj (negPointWall i ⁻¹' W) := fun z hz =>
  (h z hz).trans (Set.ext_iff.1 (X.coneGraph_negPointLink i j G W) z).symm

/-- Corners of the shape with reflected links. -/
theorem IsNested.negPointLink {i : Fin k} {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)}
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ} {G : Set (X.Graph i.succ l)}
    {Wij Wii' Wi'j : Set (WallGraph n l)} (h : X.IsNested i i' j ε G Wij Wii' Wi'j) :
    X.negPointLink.IsNested i i' j ε G (negPointWall i ⁻¹' Wij) (negPointWall i ⁻¹' Wii')
      (negPointWall i' ⁻¹' Wi'j) := by
  have e : pointLinkSign i = 1 := pointLinkSign_of_pos ((Nat.zero_le _).trans_lt i'.isLt)
  intro zS hS eS heS y e' p p' a a' b b' ha ha1 ha' ha'1 hv hy hp hp'
  have key := h zS hS ((pointLinkSign i • eS.1.1, eS.1.2), eS.2) heS y (pointLinkSign i' • e') p p'
    a a' b b' ha ha1 ha' ha'1 hv hy hp ?_
  · simpa [Set.mem_preimage, negPointWall, e] using key
  · show (((zS.2.proj, pointLinkSign i • eS.1.1), pointLinkSign i' • e'), p') ∈ X.linkWall i i' j
    rw [e, one_smul]
    exact hp'

/-- Bordisms of the shape with reflected links: the same strata and walls, reparametrised. -/
theorem IsStratified.negPointLink {K : Fin n → ℕ} {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    {W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)}
    (h : X.IsStratified I G W) :
    X.negPointLink.IsStratified I G fun i j β => negPointWall i ⁻¹' W i j β := by
  refine ⟨h.1, h.2.1, fun i j β => ?_, fun i j β => ?_, fun i i' j β => ?_⟩
  · rw [X.wallDomain_negPointLink]
    exact (h.2.2.1 i j β).negPoint
  · obtain ⟨ε, hc, hpos, hcol⟩ := h.2.2.2.1 i j β
    exact ⟨ε, hc, hpos, hcol.negPointLink⟩
  · obtain ⟨ε, hc, hpos, hn⟩ := h.2.2.2.2 i i' j β
    exact ⟨ε, hc, hpos, hn.negPointLink⟩

/-- The strata of a link of positive length, read through a frame, are the same. -/
theorem frameCylinder_negPointLink {i : Fin k} (hi : 0 < (i : ℕ))
    (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber) :
    X.negPointLink.frameCylinder i α = X.frameCylinder i α := by
  funext j
  ext z
  refine and_congr_right' (and_congr_right' (exists_congr fun b => exists_congr fun v =>
    and_congr_right' ?_))
  show ((pointLinkSign i • (z.1.1.1, z.1.2.1), _), z.2) ∈ X.link i j ↔ _
  rw [pointLinkSign_of_pos hi, one_smul]
  exact Iff.rfl

/-- The fibres of the reflected links are closed bordisms of the shorter shape with reflected
links. -/
theorem IsLinkFibre.negPointLink {i : Fin k}
    {α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber}
    (h : X.IsLinkFibre i α) : X.negPointLink.IsLinkFibre i α := by
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
  · have hno : ∀ a : Fin (i : ℕ), False := fun a => by have := a.isLt; omega
    refine ⟨fun j => ?_, fun j β z hz p hp => ?_, fun a => (hno a).elim, fun a => (hno a).elim,
      fun a => (hno a).elim⟩
    · have hj : (i : ℕ) - (j : ℕ) ≤ 0 := by omega
      have hG : (fun _ : Fin 1 => X.negPointLink.frameCylinder i α j) =
          fun _ : Fin 1 => negBodyGraph 0 ⁻¹' X.frameCylinder i α j := funext fun _ => ?_
      · show IsBundleStratum _ _ fun _ : Fin 1 => X.negPointLink.frameCylinder i α j
        rw [hG]
        exact (h.1 j).negBody (k := 0) hj
      ext z
      have e : ((pointLinkSign i • (z.1.1.1, z.1.2.1) : PointVector)) =
          (negBody 0 z.1.1.1, negBody 0 z.1.2.1) := by
        rw [show pointLinkSign i = -1 from if_pos hi]
        refine Prod.ext (funext fun p => ?_) (funext fun p => ?_) <;> simp [negBody]
      refine and_congr_right' (and_congr_right' (exists_congr fun b => exists_congr fun v =>
        and_congr_right' ?_))
      show ((pointLinkSign i • ((z.1.1.1, z.1.2.1) : PointVector), _), z.2) ∈ X.link i j ↔ _
      rw [e]
      rfl
    · have hs : pointLinkSign i = -1 := if_pos hi
      obtain ⟨hb, hl, b, v, hv, hq⟩ := hz
      have hz' : ((((-z.1.1.1, z.1.1.2), (-z.1.2.1, z.1.2.2)), z.2) :
          (X.truncate i i.isLt.le).Graph j 0) ∈ X.frameCylinder i α j := by
        refine ⟨hb, hl, b, v, hv, ?_⟩
        have hq' : ((pointLinkSign i • ((z.1.1.1, z.1.2.1) : PointVector), _), z.2) ∈
          X.link i j := hq
        rw [hs, neg_one_smul] at hq'
        exact hq'
      obtain ⟨h1, h2⟩ := h.2.1 j 0 _ hz' p hp
      exact ⟨neg_eq_zero.1 h1, neg_eq_zero.1 h2⟩
  · have h' : X.negPointLink.IsLinkFibre i α ↔ (X.truncate i i.isLt.le).negPointLink.IsStratified
        (K := fun d => (morphismIndex n i d).len) (m := 1) (linkIntervals n i)
        (fun j _ => X.frameCylinder i α j)
        fun i' j _ => negPointWall i' ⁻¹' X.frameWalls i α i' j := by
      rw [← X.frameCylinder_negPointLink hi α]
      exact Iff.rfl
    exact h'.2 (StructuredShape.IsStratified.negPointLink h)

/-- The reflected links form bundles. -/
theorem IsLinkBundle.negPointLink {i : Fin k} (h : X.IsLinkBundle i) :
    X.negPointLink.IsLinkBundle i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun j => ?_, fun i' j => ?_, fun i' j w₀ hw₀ => ?_, fun x₀ => ?_⟩
  · obtain ⟨F, hF, hL⟩ := h1 j
    let R : PointVector × (ℝ × (X.bundle i.succ).Total) →
        PointVector × (ℝ × (X.bundle i.succ).Total) := fun q => (pointLinkSign i • q.1, q.2)
    have hR : Continuous R := ((continuous_const_smul _).comp continuous_fst).prodMk continuous_snd
    let S : Set (PointVector × (ℝ × (X.bundle i.succ).Total)) :=
      Prod.fst '' X.negPointLink.link i j
    have hm : ∀ q : ↥S, R q.1 ∈ Prod.fst '' X.link i j := fun ⟨_, z, hz, rfl⟩ => ⟨_, hz, rfl⟩
    refine ⟨fun q : ↥S => F ⟨R q.1, hm q⟩,
      hF.comp (Continuous.subtype_mk (hR.comp continuous_subtype_val) hm), ?_⟩
    ext z
    constructor
    · intro hz
      obtain ⟨c, hc⟩ := hL.subset (show (R z.1, z.2) ∈ X.link i j from hz)
      exact ⟨⟨z.1, z, hz, rfl⟩, Prod.ext rfl
        ((congrArg F (Subtype.ext (congrArg Prod.fst hc :).symm)).trans (congrArg Prod.snd hc :))⟩
    · rintro ⟨q, rfl⟩
      let q' : ↥S := q
      exact hL.symm.subset ⟨⟨R q'.1, hm q'⟩, rfl⟩
  · obtain ⟨F, hW, hc⟩ := h2 i' j
    let σ : ((X.bundle i.succ).Base × PointVector) × PointVector →
        ((X.bundle i.succ).Base × PointVector) × PointVector :=
      fun q => (q.1, pointLinkSign i' • q.2)
    have hσc : Continuous σ := continuous_fst.prodMk ((continuous_const_smul _).comp continuous_snd)
    refine ⟨fun q => F (σ q), ?_, hc.comp hσc.continuousOn ?_⟩
    · ext w
      constructor
      · intro hw
        obtain ⟨q, -, hq⟩ := hW.subset (show (σ w.1, w.2) ∈ X.linkWall i i' j from hw)
        exact ⟨w.1, ⟨w, hw, rfl⟩, Prod.ext rfl
          ((congrArg F (congrArg Prod.fst hq :).symm).trans (congrArg Prod.snd hq :))⟩
      · rintro ⟨q, ⟨w, hw, rfl⟩, rfl⟩
        exact hW.symm.subset ⟨σ w.1, ⟨_, hw, rfl⟩, rfl⟩
    · rintro q ⟨w, hw, rfl⟩
      exact ⟨_, hw, rfl⟩
  · obtain ⟨U, hU, hwU, r, r', Ψ, hΨ, hr⟩ :=
      h3 i' j ((w₀.1.1, pointLinkSign i' • w₀.1.2), w₀.2) hw₀
    refine ⟨U, hU, hwU, r, r', fun x e => (1 : ℝ) • Ψ x (pointLinkSign i' • e),
      hΨ.comp_smul _ _, fun w hw hs h0 => ?_⟩
    obtain ⟨e, u, he, hι⟩ := hr _ hw hs h0
    refine ⟨pointLinkSign i' • e, pointLinkSign i' • u, ?_, ?_⟩
    · rw [← pointLinkSign_smul_smul (i' : ℕ) w.1.2, show pointLinkSign i' • w.1.2 = _ from he]
      exact Prod.ext (extendZero_smul _ _).symm (extendZero_smul _ _).symm
    · refine (show w.2 = _ from hι).trans ?_
      simp only [one_smul, pointLinkSign_smul_smul]
      refine Prod.ext rfl (congrArg (extendZero r') ?_)
      let g : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := pointLinkSign i' • ContinuousLinearMap.id ℝ _
      have hg : g (pointLinkSign i' • e) = e := pointLinkSign_smul_smul (i' : ℕ) e
      have hd : HasFDerivAt (Ψ (w.1.1.1, w.1.1.2.1)) (fderiv ℝ (Ψ (w.1.1.1, w.1.1.2.1)) e)
          (g (pointLinkSign i' • e)) :=
        hg.symm ▸ ((hΨ.1 _ hs).differentiable (by simp) e).hasFDerivAt
      refine Eq.trans ?_ (congrArg (fun L : (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ) =>
        L (pointLinkSign i' • u)) (hd.comp _ g.hasFDerivAt).fderiv).symm
      exact (congrArg (fderiv ℝ (Ψ (w.1.1.1, w.1.1.2.1)) e)
        (pointLinkSign_smul_smul (i' : ℕ) u)).symm
  · obtain ⟨U, r, ε, hU, hx, hε, htr, hfr⟩ := h4 x₀
    refine ⟨U, r, ε, hU, hx, hε, fun j => ?_, fun α hα => ?_⟩
    · obtain ⟨f, g, hf, hg, hfg, ψ, hψ, hr⟩ := htr j
      let s := pointLinkSign i
      have hs : ∀ {M : Type} [AddCommGroup M] [Module ℝ M] (x : M), s • s • x = x :=
        fun x => pointLinkSign_smul_smul _ x
      let ρ : (X.bundle i.succ).Base × PointVector → (X.bundle i.succ).Base × PointVector :=
        fun q => (q.1, s • q.2)
      have hρ : Continuous ρ := continuous_fst.prodMk
          ((continuous_const_smul _).comp continuous_snd)
      have hV : X.negPointLink.linkVectors i j = ρ ⁻¹' X.linkVectors i j := by
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨_, hz, rfl⟩
        · rintro ⟨z, hz, hzw⟩
          refine ⟨((s • z.1.1, z.1.2), z.2), ?_, ?_⟩
          · show ((s • s • z.1.1, z.1.2), z.2) ∈ X.link i j
            rwa [hs]
          · exact Prod.ext (congrArg Prod.fst hzw :)
              ((congrArg (fun q : (X.bundle i.succ).Base × PointVector => s • q.2) hzw).trans
                (hs _))
      have hmem : ∀ {x q}, (x, q) ∈ X.linkVectors i j →
          (x, s • q) ∈ X.negPointLink.linkVectors i j := fun {x q} hq =>
        hV.symm.subset (show (x, s • s • q) ∈ X.linkVectors i j by rwa [hs])
      have hmem' : ∀ {x q}, (x, q) ∈ X.negPointLink.linkVectors i j →
          (x, s • q) ∈ X.linkVectors i j := fun {x q} hq => hV.subset hq
      refine ⟨fun q => s • f (ρ q), fun q => s • g (ρ q),
        (hf.comp hρ.continuousOn ?_).const_smul s, (hg.comp hρ.continuousOn ?_).const_smul s,
        fun x hx' => ⟨fun q hq => ?_, fun q hq => ?_⟩,
        fun x e => s • ψ x (s • e), hψ.comp_smul _ _, fun x hx' q hq => ?_⟩
      · rintro ⟨x, q⟩ ⟨hx', hq⟩
        exact ⟨hx', hmem' hq⟩
      · rintro ⟨x, q⟩ ⟨hq, hx'⟩
        exact ⟨hmem' hq, hx'⟩
      · obtain ⟨h5, h6⟩ := (hfg x hx').1 _ (hmem' hq)
        refine ⟨hmem h5, ?_⟩
        show s • g (x, s • s • f (x, s • q)) = q
        rw [hs, h6, hs]
      · obtain ⟨h5, h6⟩ := (hfg x hx').2 _ (hmem' hq)
        refine ⟨hmem h5, ?_⟩
        show s • f (x, s • s • g (x, s • q)) = q
        rw [hs, h6, hs]
      · obtain ⟨e, u, he, hf'⟩ := hr x hx' _ (hmem' hq)
        refine ⟨s • e, s • u, ?_, ?_⟩
        · rw [← hs q, he]
          exact Prod.ext (extendZero_smul _ _).symm (extendZero_smul _ _).symm
        · show s • f (x, s • q) = _
          rw [hf']
          let c : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := s • ContinuousLinearMap.id ℝ _
          have hc : c (s • e) = e := hs e
          have hd : HasFDerivAt (ψ x) (fderiv ℝ (ψ x) e) (c (s • e)) :=
            hc.symm ▸ ((hψ.1 _ hx').differentiable (by simp) e).hasFDerivAt
          have hd' : fderiv ℝ (fun y => s • ψ x (s • y)) (s • e) (s • u) =
              s • fderiv ℝ (ψ x) e (s • s • u) :=
            congrArg (fun L : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) => L (s • u))
              ((hd.comp _ c.hasFDerivAt).const_smul s).fderiv
          simp only [hd', hs, extendZero_smul]
          rfl
    · obtain ⟨hcol, hn⟩ := hfr α hα
      refine ⟨fun i' j => ?_, fun i' i'' j => ?_⟩
      · rw [X.frameCylinder_negPointLink ((Nat.zero_le _).trans_lt i'.isLt) α]
        exact (hcol i' j).negPointLink
      · rw [X.frameCylinder_negPointLink ((Nat.zero_le _).trans_lt i'.isLt) α]
        exact (hn i' i'' j).negPointLink

/-- Reading the points of links with the sign commutes with moving walls off a new hyperplane. -/
theorem shiftWalls_negPointWall
    (W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)) (i : Fin (k + 1))
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    shiftWalls (fun i j β => negPointWall i ⁻¹' W i j β) i j β =
      negPointWall i ⁻¹' shiftWalls W i j β := by
  induction i using Fin.lastCases with
  | last => simp [shiftWalls]
  | cast i =>
    simp only [shiftWalls, Fin.lastCases_castSucc]
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨negPointWall i v, hv, rfl⟩
    · rintro ⟨v, hv, hvw⟩
      refine ⟨negPointWall i v, ?_, ?_⟩
      · show ((v.1.1, pointLinkSign i • pointLinkSign i • v.1.2), v.2) ∈ W i j β
        rwa [pointLinkSign_smul_smul]
      · show negPointWall i (WallGraph.shift v) = w
        rw [hvw]
        exact Prod.ext (Prod.ext rfl (pointLinkSign_smul_smul (i : ℕ) w.1.2)) rfl

end StructuredShape

end CobordismSingularities
