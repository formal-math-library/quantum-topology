/-
A field across the bands of a glued link, vertical in coordinates of space.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.FieldPieces
import Canon.Bridge.Proofs.GilmerMasbaum.SeamStrips

/-!
# A field across glued bands

Two links end in products at a seam.  A field of the second piece across its bands, on one side
of all strips at the seam outside coordinates of space and vertical in them, extends across the
bands of the glued link: it is a sign times the cross product of velocity and width along the
first link, it changes over along the strips above the seam, and it is vertical in the
coordinates, in whose plane the bands of the first link lie that meet them.

## Main definitions

* `BordismB.SeamFieldData`: what is asked of the field and of the coordinates.

## Main results

* `BordismB.SeamFieldData.exists_field`: the field.
-/

noncomputable section

open Set Function Filter Manifold Module
open scoped Manifold ContDiff Topology

open Canon.Skein.BoxAlgebra (pieceVel pieceWidth IsFieldAlong)
open Canon.Skein.LineKink (Space)
open _root_.Skein (IsRelLinkParam productEnd seamStrip endGerm)
open _root_.Skein.KRel (coreDom)

namespace BordismB

variable {M N P : ClosedOrientedManifold 2} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {l n₁ m₁ n₂ m₂ : ℕ}

/-- Links of the two pieces of a gluing which end in products at the seam, coordinates of space
in the gluing, and a field of the second piece across its bands which is vertical in them and on
one side of the strips at the seam outside them. -/
structure SeamFieldData (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier)
    (η : Fin l → ℝ → N.carrier) (b₁ : Fin n₁ → ℝ × ℝ → W₁.carrier)
    (a₁ : Fin m₁ → ℝ × ℝ → W₁.carrier) (b₂ : Fin n₂ → ℝ × ℝ → W₂.carrier)
    (a₂ : Fin m₂ → ℝ × ℝ → W₂.carrier) (κ δ : ℝ) (φ : Space → X.carrier) (win : Fin l → Prop)
    (Z : W₂.carrier → Space) (ε : ℝ) : Prop where
  /-- The pieces form a gluing. -/
  gluing : IsGluing W₁ W₂ X j₁ j₂
  /-- The intervals are smooth. -/
  smooth_ends : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (η i) (Icc (-1) 1)
  /-- The intervals are immersed. -/
  immersed_ends : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (η i) (Icc (-1) 1) t ≠ 0
  /-- The intervals are disjoint. -/
  ends_injective : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
    η i t = η i' t' → i = i' ∧ t = t'
  /-- The first link. -/
  param₁ : IsRelLinkParam (𝓡∂ (2 + 1)) univ
    (fun i t => W₁.outCollar (halfLineMk 0, η i t)) b₁ a₁
  /-- The second link. -/
  param₂ : IsRelLinkParam (𝓡∂ (2 + 1)) univ
    (fun i t => W₂.inCollar (halfLineMk 0, η i (-t))) b₂ a₂
  /-- The speed is positive. -/
  speed_pos : 0 < κ
  /-- The depth of the products. -/
  depth_mem : δ ∈ Ioc (0 : ℝ) (1 / 4)
  /-- The first link ends in products. -/
  product₁ : ∀ j e i,
    (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j) e (0, t) = W₁.outCollar (halfLineMk 0, η i t)) →
      ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₁ j) e (s, t) = productEnd W₁.outCollar (η i) κ (s, t)
  /-- The second link ends in products. -/
  product₂ : ∀ j e i,
    (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₂ j) e (0, t) = W₂.inCollar (halfLineMk 0, η i (-t))) →
      ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₂ j) e (s, t) = productEnd W₂.inCollar (fun t => η i (-t)) κ (s, t)
  /-- The coordinates are a local diffeomorphism. -/
  chart : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ φ
  /-- The coordinates are injective. -/
  chart_injective : Injective φ
  /-- The field is one across the bands of the second link. -/
  field : ∀ y, ∀ σ ∈ interior (coreDom y),
    IsFieldAlong (𝓡∂ (2 + 1)) (Sum.elim b₂ a₂ y) σ Z
  /-- The field is vertical in the coordinates. -/
  field_vertical : ∀ y, ∀ σ ∈ interior (coreDom y), ∀ z,
    φ z = j₂ (Sum.elim b₂ a₂ y (σ, 0)) → mfderiv (𝓡 3) (𝓡∂ (2 + 1)) φ z Canon.Skein.vertical =
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (Sum.elim b₂ a₂ y (σ, 0)) (Z (Sum.elim b₂ a₂ y (σ, 0)))
  /-- The sign. -/
  sign_sq : ε * ε = 1
  /-- Outside the coordinates the field is on one side of the strips at the seam. -/
  field_side : ∀ i, ¬win i → ∀ x ∈ Ioo (0 : ℝ) δ,
    Canon.IsPositiveFrame
      (W₂.orientation.toOther.orient (productEnd W₂.inCollar (η i) κ (x, 0)))
      (Canon.frameTriple finrank_euclideanSpace_fin
        (pieceVel (𝓡∂ (2 + 1)) (productEnd W₂.inCollar (η i) κ) x)
        (pieceWidth (𝓡∂ (2 + 1)) (productEnd W₂.inCollar (η i) κ) x)
        (ε • Z (productEnd W₂.inCollar (η i) κ (x, 0))))
  /-- A piece of the first link lies in the plane of the coordinates or misses them. -/
  flat₁ : ∀ y,
    (∀ σ ∈ interior (coreDom y), ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ),
        j₁ (Sum.elim b₁ a₁ y q) ∈ φ '' {z | z 2 = 0}) ∨
      ∀ σ ∈ interior (coreDom y), j₁ (Sum.elim b₁ a₁ y (σ, 0)) ∉ range φ
  /-- A strip in the window lies in the plane of the coordinates. -/
  flat_strip : ∀ i, win i → ∀ x ∈ Ioo (-δ) δ, ∀ᶠ q in 𝓝 ((x, 0) : ℝ × ℝ),
    seamStrip (bicollar W₁ W₂ j₁ j₂) (η i) κ q ∈ φ '' {z | z 2 = 0}
  /-- A strip outside the window misses the coordinates. -/
  miss_strip : ∀ i, ¬win i → ∀ x ∈ Ioo (-δ) δ,
    seamStrip (bicollar W₁ W₂ j₁ j₂) (η i) κ (x, 0) ∉ range φ

namespace SeamFieldData

variable {η : Fin l → ℝ → N.carrier} {b₁ : Fin n₁ → ℝ × ℝ → W₁.carrier}
  {a₁ : Fin m₁ → ℝ × ℝ → W₁.carrier} {b₂ : Fin n₂ → ℝ × ℝ → W₂.carrier}
  {a₂ : Fin m₂ → ℝ × ℝ → W₂.carrier} {κ δ : ℝ} {φ : Space → X.carrier} {win : Fin l → Prop}
  {Z : W₂.carrier → Space} {ε : ℝ}

/-- The change over along a strip: `0` below a quarter and `1` above half of the depth. -/
def crossover (δ x : ℝ) : ℝ := Real.smoothTransition ((x - δ / 4) / (δ / 4))

/-- The change over is smooth. -/
lemma contDiff_crossover (δ : ℝ) : ContDiff ℝ ∞ (crossover δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- It is zero below a quarter of the depth. -/
lemma crossover_eq_zero {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ δ / 4) : crossover δ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- It is one above half of the depth. -/
lemma crossover_eq_one {δ x : ℝ} (hδ : 0 < δ) (hx : δ / 2 ≤ x) : crossover δ x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).2 (by linarith))

omit b₂ a₂ in
/-- **The field across the glued bands**, one for all second links with the same field. -/
theorem exists_field (hφi : Injective φ) :
    ∃ W : X.carrier → Space,
      (∀ z, W (φ z) = mfderiv (𝓡 3) (𝓡∂ (2 + 1)) φ z Canon.Skein.vertical) ∧
      ∀ {n₂ m₂ : ℕ} {b₂ : Fin n₂ → ℝ × ℝ → W₂.carrier} {a₂ : Fin m₂ → ℝ × ℝ → W₂.carrier},
        SeamFieldData j₁ j₂ η b₁ a₁ b₂ a₂ κ δ φ win Z ε →
        ∀ y : (Fin n₁ ⊕ Fin m₁) ⊕ (Fin n₂ ⊕ Fin m₂) ⊕ Fin l,
        ∀ σ ∈ interior (Sum.elim coreDom
            (Sum.elim coreDom fun _ => Ioo (-δ) δ) y),
          IsFieldAlong (𝓡∂ (2 + 1)) (Sum.elim (fun y q => j₁ (Sum.elim b₁ a₁ y q))
            (Sum.elim (fun y q => j₂ (Sum.elim b₂ a₂ y q))
              fun i => seamStrip (bicollar W₁ W₂ j₁ j₂) (η i) κ) y) σ W := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace (2 + 1)) :=
    inferInstanceAs (SecondCountableTopology {p : EuclideanSpace ℝ (Fin 3) // 0 ≤ p 0})
  have : SecondCountableTopology X.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (2 + 1)) X.carrier
  obtain ⟨C, hC⟩ := Canon.exists_isCrossField (J := 𝓡∂ (2 + 1)) finrank_euclideanSpace_fin
    X.orientation.toOther
  let S : Fin l → ℝ × ℝ → X.carrier := fun i => seamStrip (bicollar W₁ W₂ j₁ j₂) (η i) κ
  let S₂ : Fin l → ℝ × ℝ → W₂.carrier := fun i => productEnd W₂.inCollar (η i) κ
  let r₁ : Fin n₁ ⊕ Fin m₁ → ℝ × ℝ → X.carrier := fun y q => j₁ (Sum.elim b₁ a₁ y q)
  let cr : (ℝ × ℝ → X.carrier) → ℝ → Space := fun r s =>
    C (r (s, 0)) (pieceVel (E := Space) (𝓡∂ (2 + 1)) r s)
      (pieceWidth (E := Space) (𝓡∂ (2 + 1)) r s)
  let dj : W₂.carrier → Space → Space := fun v u => mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ v u
  let bl : Fin l → ℝ → Space := fun i x =>
    (1 - crossover δ x) • ε • cr (S i) x + crossover δ x • dj (S₂ i (x, 0)) (Z (S₂ i (x, 0)))
  let W : X.carrier → Space := fun w =>
    if hw : ∃ z, φ z = w then mfderiv (𝓡 3) (𝓡∂ (2 + 1)) φ hw.choose Canon.Skein.vertical
    else if hs : ∃ ix : Fin l × ℝ, ix.2 ∈ Ioo (-δ) δ ∧ S ix.1 (ix.2, 0) = w then
      bl hs.choose.1 hs.choose.2
    else if hv : ∃ v, j₂ v = w then dj hv.choose (Z hv.choose)
    else if hy : ∃ ys : (Fin n₁ ⊕ Fin m₁) × ℝ,
        ys.2 ∈ interior (coreDom ys.1) ∧ r₁ ys.1 (ys.2, 0) = w then
      ε • cr (r₁ hy.choose.1) hy.choose.2
    else 0
  have hline : ∀ x : ℝ, Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (𝓝 x) (𝓝 (x, 0)) := fun x =>
    (continuous_id.prodMk continuous_const).tendsto x
  -- the four values
  have hWφ : ∀ z, W (φ z) = mfderiv (𝓡 3) (𝓡∂ (2 + 1)) φ z Canon.Skein.vertical := fun z => by
    have hex : ∃ z', φ z' = φ z := ⟨z, rfl⟩
    refine (dif_pos hex).trans ?_
    rw [hφi hex.choose_spec]
  refine ⟨W, hWφ, fun {n₂ m₂ b₂ a₂} h => ?_⟩
  have hg := h.gluing
  have hκ := h.speed_pos
  have hδ := h.depth_mem.1
  have hδ1 : δ ≤ 1 := h.depth_mem.2.trans (by norm_num)
  have hWS : ∀ i x, x ∈ Ioo (-δ) δ → S i (x, 0) ∉ range φ → W (S i (x, 0)) = bl i x := by
    intro i x hx hout
    have hex : ∃ ix : Fin l × ℝ, ix.2 ∈ Ioo (-δ) δ ∧ S ix.1 (ix.2, 0) = S i (x, 0) :=
      ⟨(i, x), hx, rfl⟩
    refine ((dif_neg fun hz : ∃ z, φ z = S i (x, 0) => hout hz).trans (dif_pos hex)).trans ?_
    obtain ⟨e1, e2⟩ := hg.seamStrip_inj h.ends_injective hκ.ne' hex.choose_spec.2
    rw [e1, e2]
  have hS2 : ∀ i x, 0 ≤ x → ∀ t, S i (x, t) = j₂ (S₂ i (x, t)) := fun i x hx t =>
    hg.bicollar_of_nonneg (mul_nonneg hκ.le hx) _
  have hS1 : ∀ i x, x ≤ 0 → ∀ t,
      S i (x, t) = j₁ (W₁.outCollar (halfLineMk (-(κ * x)), η i t)) := fun i x hx t =>
    IsGluing.bicollar_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hκ.le hx) _
  have hinner₁ : ∀ y, ∀ σ ∈ interior (coreDom y), ∀ v,
      j₁ (Sum.elim b₁ a₁ y (σ, 0)) ≠ j₂ v := by
    intro y σ hσ v he
    obtain ⟨u, hu, -⟩ := (hg.eq_iff _ _).1 he
    have hb : Sum.elim b₁ a₁ y (σ, 0) ∈ (𝓡∂ (2 + 1)).boundary W₁.carrier := by
      rw [W₁.boundary_eq, hu]
      exact Or.inr ⟨_, by simp [halfLineMk], rfl⟩
    exact ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (h.param₁.piece_smooth y hσ).2.2 hb
  have hinner₂ : ∀ y, ∀ σ ∈ interior (coreDom y), ∀ v,
      j₁ v ≠ j₂ (Sum.elim b₂ a₂ y (σ, 0)) := by
    intro y σ hσ v he
    obtain ⟨u, -, hu⟩ := (hg.eq_iff _ _).1 he
    have hb : Sum.elim b₂ a₂ y (σ, 0) ∈ (𝓡∂ (2 + 1)).boundary W₂.carrier := by
      rw [W₂.boundary_eq, hu]
      exact Or.inl ⟨_, by simp [halfLineMk], rfl⟩
    exact ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (h.param₂.piece_smooth y hσ).2.2 hb
  have hr₁ : ∀ y, ∀ σ ∈ interior (coreDom y),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (r₁ y) (σ, 0) ∧
        LinearIndependent ℝ
          ![pieceVel (E := Space) (𝓡∂ (2 + 1)) (r₁ y) σ,
            pieceWidth (E := Space) (𝓡∂ (2 + 1)) (r₁ y) σ] := by
    intro y σ hσ
    obtain ⟨hs, hli, -⟩ := h.param₁.piece_smooth y hσ
    refine ⟨(hg.contMDiff_left _).comp _ hs, ?_⟩
    obtain ⟨L, hL⟩ : ∃ L : Space →L[ℝ] Space,
        L = mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ (Sum.elim b₁ a₁ y (σ, 0)) := ⟨_, rfl⟩
    have hLi : Injective L := hL ▸ hg.injective_mfderiv_left _
    have key : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (r₁ y) (σ, 0) v : Space) =
        L (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Sum.elim b₁ a₁ y) (σ, 0) v) := fun v => by
      rw [show r₁ y = j₁ ∘ Sum.elim b₁ a₁ y from rfl,
        mfderiv_comp _ ((hg.contMDiff_left _).mdifferentiableAt (by simp))
          (hs.mdifferentiableAt (by simp)), hL]
      rfl
    have h2 := hli.map' L.toLinearMap (LinearMap.ker_eq_bot.2 hLi)
    rw [show pieceVel (E := Space) (𝓡∂ (2 + 1)) (r₁ y) σ = L (pieceVel _ _ σ) from key (1, 0),
      show pieceWidth (E := Space) (𝓡∂ (2 + 1)) (r₁ y) σ = L (pieceWidth _ _ σ) from key (0, 1)]
    rwa [show (L.toLinearMap ∘ ![pieceVel (E := Space) (𝓡∂ (2 + 1)) (Sum.elim b₁ a₁ y) σ,
        pieceWidth (E := Space) (𝓡∂ (2 + 1)) (Sum.elim b₁ a₁ y) σ] : Fin 2 → Space) =
      ![L (pieceVel _ _ σ), L (pieceWidth _ _ σ)] from funext fun k => by fin_cases k <;> rfl]
      at h2
  have hWr₁ : ∀ y, ∀ σ ∈ interior (coreDom y), r₁ y (σ, 0) ∉ range φ →
      W (r₁ y (σ, 0)) = ε • cr (r₁ y) σ := by
    intro y σ hσ hout
    have cr_eq : ∀ (r : ℝ × ℝ → X.carrier) (y' : Fin n₁ ⊕ Fin m₁) (x σ' v w : ℝ),
        σ' ∈ interior (coreDom y') → v * w = 1 →
        r =ᶠ[𝓝 ((x, 0) : ℝ × ℝ)] (fun q => r₁ y' (σ' + v * (q.1 - x), w * q.2)) →
          cr r x = cr (r₁ y') σ' := by
      intro r y' x σ' v w hσ' hvw he
      obtain ⟨e1, e2⟩ := Canon.Skein.BoxAlgebra.pieceVel_pieceWidth_of_eventuallyEq
        ((hr₁ y' σ' hσ').1.mdifferentiableAt (by simp)) he
      have e0 : r (x, 0) = r₁ y' (σ', 0) := by simpa using he.eq_of_nhds
      simp only [cr]
      rw [e1, e2, e0]
      have hb : ∀ (B : Space →L[ℝ] Space →L[ℝ] Space) (a b : Space),
          B (v • a) (w • b) = B a b := fun B a b => by
        rw [map_smul, map_smul, smul_apply, smul_smul, mul_comm w v, hvw, one_smul]
      exact hb (C (r₁ y' (σ', 0))) _ _
    have hsame : ∀ y' σ', σ' ∈ interior (coreDom y') → r₁ y' (σ', 0) = r₁ y (σ, 0) →
        cr (r₁ y') σ' = cr (r₁ y) σ := by
      intro y' σ' hσ' he
      obtain ⟨-, hev⟩ := h.param₁.piece_unique hσ' hσ (hg.injective_left he)
      exact cr_eq _ y σ' σ 1 1 hσ (one_mul 1) (hev.fun_comp j₁)
    have hno : ¬∃ v, j₂ v = r₁ y (σ, 0) := fun ⟨v, hv⟩ => hinner₁ y σ hσ v hv.symm
    by_cases hs : ∃ ix : Fin l × ℝ, ix.2 ∈ Ioo (-δ) δ ∧ S ix.1 (ix.2, 0) = r₁ y (σ, 0)
    · obtain ⟨⟨i, x⟩, hx, he⟩ := hs
      rw [← he, hWS i x hx (he ▸ hout)]
      have hx0 : x < 0 := not_le.1 fun hx0 => hno ⟨_, (hS2 i x hx0 0).symm.trans he⟩
      obtain ⟨y', σ', v, w, hσ', hvw, hev⟩ := IsGluing.exists_piece_of_strip_neg (X := X) (j₁ := j₁) (W₂ := W₂) (j₂ := j₂) h.ends_injective
        h.param₁ hκ.le hδ1 h.product₁ i (x := x) ⟨hx.1, hx0⟩
      have e0 : r₁ y' (σ', 0) = r₁ y (σ, 0) := by
        rw [← he]
        simpa using hev.eq_of_nhds.symm
      simp only [bl, crossover_eq_zero hδ (by linarith : x ≤ δ / 4), sub_zero, one_smul,
        zero_smul, add_zero]
      rw [cr_eq (S i) y' x σ' v w hσ' hvw hev, hsame y' σ' hσ' e0]
    · have hex : ∃ ys : (Fin n₁ ⊕ Fin m₁) × ℝ,
          ys.2 ∈ interior (coreDom ys.1) ∧ r₁ ys.1 (ys.2, 0) = r₁ y (σ, 0) :=
        ⟨(y, σ), hσ, rfl⟩
      refine ((dif_neg fun hz : ∃ z, φ z = r₁ y (σ, 0) => hout hz).trans ((dif_neg hs).trans
        ((dif_neg hno).trans (dif_pos hex)))).trans ?_
      rw [hsame _ _ hex.choose_spec.1 hex.choose_spec.2]
  -- strips
  have hstrip : ∀ i, ∀ x ∈ Ioo (-δ) δ, IsFieldAlong (𝓡∂ (2 + 1)) (S i) x W := by
    intro i x hx
    have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (S i) (x, 0) := by
      have hn : (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((x, 0) : ℝ × ℝ) :=
        prod_mem_nhds univ_mem (Icc_mem_nhds (by norm_num) (by norm_num))
      refine ContMDiffOn.contMDiffAt ?_ hn
      exact hg.contMDiff_bicollar.comp_contMDiffOn ((contDiff_const.mul contDiff_fst).contMDiff
        |>.contMDiffOn.prodMk ((h.smooth_ends i).comp (contDiff_snd (E := ℝ) (F := ℝ)
          (n := ∞)).contMDiff.contMDiffOn fun q hq => hq.2))
    have hli : LinearIndependent ℝ ![pieceVel (E := Space) (𝓡∂ (2 + 1)) (S i) x,
        pieceWidth (E := Space) (𝓡∂ (2 + 1)) (S i) x] := by
      rcases lt_or_ge x 0 with hx0 | hx0
      · obtain ⟨y, σ, v, w, hσ, hvw, hev⟩ := IsGluing.exists_piece_of_strip_neg (X := X) (j₁ := j₁)
          (W₂ := W₂) (j₂ := j₂) h.ends_injective h.param₁ hκ.le hδ1 h.product₁ i (x := x)
          ⟨hx.1, hx0⟩
        obtain ⟨e1, e2⟩ := Canon.Skein.BoxAlgebra.pieceVel_pieceWidth_of_eventuallyEq
          ((hr₁ y σ hσ).1.mdifferentiableAt (by simp)) hev
        rw [show pieceVel (E := Space) (𝓡∂ (2 + 1)) (S i) x = v • _ from e1,
          show pieceWidth (E := Space) (𝓡∂ (2 + 1)) (S i) x = w • _ from e2]
        have hu := (hr₁ y σ hσ).2.units_smul ![Units.mk0 v (left_ne_zero_of_mul_eq_one hvw),
          Units.mk0 w (right_ne_zero_of_mul_eq_one hvw)]
        convert hu using 1
        funext k
        fin_cases k <;> rfl
      · have hq : ((x, 0) : ℝ × ℝ) ∈ _root_.Skein.bandRect :=
          ⟨⟨hx0, hx.2.le.trans hδ1⟩, by norm_num, by norm_num⟩
        have hu := (_root_.Skein.uniqueDiffOn_bandRect _ hq).uniqueMDiffWithinAt
        have hP := (W₂.isCollarMap_inCollar.contMDiffOn_productEnd (h.smooth_ends i) hκ.le _
          hq).mdifferentiableWithinAt (by simp)
        have hinj : Injective
            (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (S i) (x, 0)) := by
          rw [← mfderivWithin_eq_mfderiv hu (hsm.mdifferentiableAt (by simp)),
            mfderivWithin_congr (f := j₂ ∘ S₂ i) (fun q hq' => hS2 i q.1 hq'.1.1 q.2)
              (hS2 i x hx0 0),
            mfderiv_comp_mfderivWithin _ ((hg.contMDiff_right _).mdifferentiableAt (by simp)) hP hu]
          exact (hg.injective_mfderiv_right _).comp
            (W₂.isCollarMap_inCollar.injective_mfderivWithin_productEnd (h.smooth_ends i)
              (h.immersed_ends i) hκ hq)
        exact (_root_.Skein.OtherBridge.injective_mfderiv_iff_linearIndependent
          (I := 𝓡∂ (2 + 1)) (M := X.carrier) (fun _ : Fin 1 => S i) 0 x).1 hinj
    by_cases hw : win i
    · exact Canon.Skein.BoxAlgebra.isFieldAlong_vertical h.chart h.chart_injective hsm hli
        (h.flat_strip i hw x hx) hWφ
    refine Canon.Skein.BoxAlgebra.isFieldAlong_blend hC hsm hli h.sign_sq
      (contDiff_crossover δ) ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      (Z := fun s => dj (S₂ i (s, 0)) (Z (S₂ i (s, 0)))) ?_ ?_ ?_
    · rcases lt_or_ge x (δ / 4) with hx4 | hx4
      · refine Or.inr ?_
        filter_upwards [Iio_mem_nhds hx4] with s hs using crossover_eq_zero hδ (le_of_lt hs)
      · refine Or.inl ?_
        have hx0 : x ∈ Ioo (0 : ℝ) δ := ⟨lt_of_lt_of_le (by linarith) hx4, hx.2⟩
        obtain ⟨y, σ, v, w, hσ, hvw, hev⟩ := IsGluing.exists_piece_of_strip_pos h.ends_injective
          h.param₂ hδ1 h.product₂ i hx0
        have hv : v ≠ 0 := left_ne_zero_of_mul_eq_one hvw
        have hw' : w ≠ 0 := right_ne_zero_of_mul_eq_one hvw
        refine ((hg.contMDiff_right.contMDiff_tangentMap le_rfl _).comp x
          ((h.field y σ hσ).of_eventuallyEq hv hw' hev).smooth).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hx0.1] with s hs
        simp only [comp_apply, tangentMap]
        rw [hS2 i s (le_of_lt hs) 0]
    · intro hne
      have hx4 : δ / 4 < x := not_le.1 fun hle => hne (crossover_eq_zero hδ hle)
      have hx0 : x ∈ Ioo (0 : ℝ) δ := ⟨by linarith, hx.2⟩
      have hev : S i =ᶠ[𝓝 ((x, 0) : ℝ × ℝ)] j₂ ∘ S₂ i := by
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx0.1)]
          with q hq using hS2 i q.1 (le_of_lt hq) q.2
      obtain ⟨y, σ, v, w, hσ, hvw, hev'⟩ := IsGluing.exists_piece_of_strip_pos h.ends_injective
        h.param₂ hδ1 h.product₂ i hx0
      have hsm₂ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (S₂ i) (x, 0) :=
        ((h.field y σ hσ).of_eventuallyEq (left_ne_zero_of_mul_eq_one hvw)
          (right_ne_zero_of_mul_eq_one hvw) hev').piece_smooth
      have hint : S₂ i (x, 0) ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := by
        rintro ⟨q, hq, he⟩
        have := congrArg halfLineCoord (Prod.ext_iff.1 (W₂.injective_inCollar he)).1
        rw [halfLineCoord_mk_of_nonneg (mul_nonneg hκ.le hx0.1.le)] at this
        exact (mul_pos hκ hx0.1).ne' (this.symm.trans hq)
      have hpres := (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1
        (hg.2.2.2.2.1 _ hint).2
      have key : ∀ u : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (S i) (x, 0) u : Space) =
          dj (S₂ i (x, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (S₂ i) (x, 0) u) := fun u => by
        rw [hev.mfderiv_eq, mfderiv_comp _ ((hg.contMDiff_right _).mdifferentiableAt (by simp))
          (hsm₂.mdifferentiableAt (by simp))]
        rfl
      have h2 := (hpres.isPositiveFrame_frameTriple (h := finrank_euclideanSpace_fin)
        (h' := finrank_euclideanSpace_fin) _ _ _).2 (h.field_side i hw x hx0)
      rw [show pieceVel (E := Space) (𝓡∂ (2 + 1)) (S i) x = dj (S₂ i (x, 0)) _ from key (1, 0),
        show pieceWidth (E := Space) (𝓡∂ (2 + 1)) (S i) x = dj (S₂ i (x, 0)) _ from key (0, 1),
        hS2 i x hx0.1.le 0,
        ← show dj (S₂ i (x, 0)) (ε • Z (S₂ i (x, 0))) = ε • dj (S₂ i (x, 0)) (Z (S₂ i (x, 0))) from
          map_smul (Canon.differential (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (S₂ i (x, 0))) ε _]
      exact h2
    · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
      exact hWS i s hs (h.miss_strip i hw s hs)
  rintro (y | y | i) σ hσ
  · -- the first link
    obtain ⟨hs, hli⟩ := hr₁ y σ hσ
    rcases h.flat₁ y with hflat | hmiss
    · exact Canon.Skein.BoxAlgebra.isFieldAlong_vertical h.chart h.chart_injective hs hli
        (hflat σ hσ) hWφ
    · refine Canon.Skein.BoxAlgebra.isFieldAlong_blend hC hs hli h.sign_sq
        (contDiff_const (c := (0 : ℝ))) ⟨le_rfl, zero_le_one⟩ (Z := fun _ => (0 : Space))
        (Or.inr (Eventually.of_forall fun _ => rfl)) (fun hne => absurd rfl hne) ?_
      filter_upwards [isOpen_interior.mem_nhds hσ] with s hs'
      show W (r₁ y (s, 0)) = (1 - (0 : ℝ)) • ε • cr (r₁ y) s + (0 : ℝ) • (0 : Space)
      rw [hWr₁ y s hs' (hmiss s hs'), sub_zero, one_smul, zero_smul, add_zero]
  · -- the second link
    have hfield := h.field y σ hσ
    by_cases hin : j₂ (Sum.elim b₂ a₂ y (σ, 0)) ∈ range φ
    · refine hfield.map hg.contMDiff_right (hg.injective_mfderiv_right _) ?_
      filter_upwards [isOpen_interior.mem_nhds hσ,
        (((hg.contMDiff_right _).comp _ hfield.piece_smooth).continuousAt.tendsto.comp
          (hline σ)).eventually (h.chart.isOpenMap.isOpen_range.mem_nhds hin)] with s hs ⟨z, hz⟩
      have hz' : φ z = j₂ (Sum.elim b₂ a₂ y (s, 0)) := hz
      rw [← hz', hWφ]
      exact h.field_vertical y s hs z hz'
    by_cases hzone : ∃ ix : Fin l × ℝ, ix.2 ∈ Ioo (-δ) δ ∧
        S ix.1 (ix.2, 0) = j₂ (Sum.elim b₂ a₂ y (σ, 0))
    · obtain ⟨⟨i, x⟩, hx, he⟩ := hzone
      have hx0 : 0 < x := not_le.1 fun hx0 => hinner₂ y σ hσ _ ((hS1 i x hx0 0).symm.trans he)
      obtain ⟨y', σ', v, w, hσ', hvw, hev⟩ := IsGluing.exists_piece_of_strip_pos h.ends_injective
        h.param₂ hδ1 h.product₂ i (x := x) ⟨hx0, hx.2⟩
      have hv := left_ne_zero_of_mul_eq_one hvw
      have hw' := right_ne_zero_of_mul_eq_one hvw
      have e0 : Sum.elim b₂ a₂ y (σ, 0) = Sum.elim b₂ a₂ y' (σ', 0) := by
        have e := hev.eq_of_nhds
        simp only [sub_self, mul_zero, add_zero] at e
        exact (hg.injective_right (he.symm.trans (hS2 i x hx0.le 0))).trans e
      obtain ⟨-, hev'⟩ := h.param₂.piece_unique hσ hσ' e0
      refine (hstrip i x hx).of_eventuallyEq (v := v⁻¹) (w := w⁻¹) (inv_ne_zero hv)
        (inv_ne_zero hw') ?_
      have hback : Tendsto (fun q : ℝ × ℝ => ((x + v⁻¹ * (q.1 - σ), w⁻¹ * q.2) : ℝ × ℝ))
          (𝓝 ((σ, 0) : ℝ × ℝ)) (𝓝 (x, 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [hev', hback.eventually hev,
        hback.eventually (continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx0))]
        with q h1 h2 h3
      show j₂ (Sum.elim b₂ a₂ y q) = S i (x + v⁻¹ * (q.1 - σ), w⁻¹ * q.2)
      rw [h1, hS2 i _ (le_of_lt h3) _]
      refine congrArg j₂ (Eq.trans ?_ h2.symm)
      refine congrArg (Sum.elim b₂ a₂ y') (Prod.ext ?_ ?_)
      · show σ' + 1 * (q.1 - σ) = σ' + v * (x + v⁻¹ * (q.1 - σ) - x)
        rw [add_sub_cancel_left, mul_inv_cancel_left₀ hv, one_mul]
      · show 1 * q.2 = w * (w⁻¹ * q.2)
        rw [mul_inv_cancel_left₀ hw', one_mul]
    · refine hfield.map hg.contMDiff_right (hg.injective_mfderiv_right _) ?_
      let K : Set X.carrier := ⋃ i, (fun x => S i (x, 0)) '' Icc (0 : ℝ) (δ / 2)
      have hK : IsClosed K := (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
        fun x hx => (((hstrip i x ⟨by linarith [hx.1], by linarith [hx.2]⟩).piece_smooth
          ).continuousAt.comp (f := fun u : ℝ => ((u, 0) : ℝ × ℝ))
            (hline x)).continuousWithinAt).isClosed
      have hnK : j₂ (Sum.elim b₂ a₂ y (σ, 0)) ∈ Kᶜ := fun hm => by
        obtain ⟨i, x, hx, he⟩ := mem_iUnion.1 hm
        exact hzone ⟨(i, x), ⟨by linarith [hx.1], by linarith [hx.2]⟩, he⟩
      filter_upwards [isOpen_interior.mem_nhds hσ,
        (((hg.contMDiff_right _).comp _ hfield.piece_smooth).continuousAt.tendsto.comp
          (hline σ)).eventually (hK.isOpen_compl.mem_nhds hnK)] with s hs hsK
      by_cases hz : j₂ (Sum.elim b₂ a₂ y (s, 0)) ∈ range φ
      · obtain ⟨z, hz⟩ := hz
        rw [← hz, hWφ]
        exact h.field_vertical y s hs z hz
      by_cases hz' : ∃ ix : Fin l × ℝ, ix.2 ∈ Ioo (-δ) δ ∧
          S ix.1 (ix.2, 0) = j₂ (Sum.elim b₂ a₂ y (s, 0))
      · obtain ⟨⟨i, x⟩, hx, he⟩ := hz'
        have hx0 : 0 < x := not_le.1 fun hx0 => hinner₂ y s hs _ ((hS1 i x hx0 0).symm.trans he)
        have hx2 : δ / 2 ≤ x := le_of_lt (not_le.1 fun hle =>
          hsK (mem_iUnion.2 ⟨i, x, ⟨hx0.le, hle⟩, he⟩))
        have e2 : S₂ i (x, 0) = Sum.elim b₂ a₂ y (s, 0) :=
          hg.injective_right ((hS2 i x hx0.le 0).symm.trans he)
        rw [← he, hWS i x hx (he ▸ hz)]
        simp only [bl, crossover_eq_one hδ hx2, sub_self, zero_smul, zero_add, one_smul, e2]
        rfl
      · have hex : ∃ v, j₂ v = j₂ (Sum.elim b₂ a₂ y (s, 0)) := ⟨_, rfl⟩
        refine ((dif_neg fun hh : ∃ z, φ z = j₂ (Sum.elim b₂ a₂ y (s, 0)) => hz hh).trans
          ((dif_neg hz').trans (dif_pos hex))).trans ?_
        rw [hg.injective_right hex.choose_spec]
  · exact hstrip i σ (interior_subset hσ)

end SeamFieldData

end BordismB

end
