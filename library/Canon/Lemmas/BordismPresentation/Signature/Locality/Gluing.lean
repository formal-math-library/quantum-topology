/-
Locality of the signature in vertical gluings, whatever the placing of the sides.
-/
import Canon.Lemmas.Bordism.Unoriented.SegmentTransition
import Canon.Lemmas.Bordism.Unoriented.TwoSumGluing
import Canon.Lemmas.Bordism.Unoriented.TwoVGlueSegments
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Faces
import Canon.Lemmas.BordismPresentation.Signature.Locality.Vertical
import Canon.Lemmas.BordismPresentation.Signature.ShiftedGluing
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph

/-!
# Locality of the signature in vertical gluings

Two vertical gluings may place the sides by different maps of the segment.  These differ by a
diffeomorphism of the segment which is the identity near its ends, so the map which respects
the pieces extends to the closed-up 3-manifolds by this turn of the two cylinders, and the
differences of signatures add.

## Main results

* `BordismPresentation.Signature.exists_segmentDiffeomorph`.
* `BordismPresentation.Signature.gluingLocality`.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

/-- Two pairs of maps of the segment which stack the cylinder over a manifold, if it has a point,
differ by an orientation-preserving diffeomorphism of the segment which is the identity near the
two ends. -/
theorem exists_segmentDiffeomorph {m : ℕ} (M : Unoriented.BordismB.ClosedManifold m)
    {k₁ k₂ k₁' k₂' : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hk : Unoriented.BordismB.IsGluing (Unoriented.BordismB.cylinder M)
      (Unoriented.BordismB.cylinder M) (Unoriented.BordismB.cylinder M)
      (Unoriented.BordismB.cylinderMap M k₁) (Unoriented.BordismB.cylinderMap M k₂))
    (hk' : Unoriented.BordismB.IsGluing (Unoriented.BordismB.cylinder M)
      (Unoriented.BordismB.cylinder M) (Unoriented.BordismB.cylinder M)
      (Unoriented.BordismB.cylinderMap M k₁') (Unoriented.BordismB.cylinderMap M k₂')) :
    ∃ D : Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1,
      (Manifold.Orientation.icc 0 1).Preserves (Manifold.Orientation.icc 0 1) D ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ u : Icc (0 : ℝ) 1, ((u : ℝ) < δ ∨ 1 - δ < (u : ℝ)) → D u = u) ∧
      (Nonempty M.carrier → ∀ u, D (k₁ u) = k₁' u ∧ D (k₂ u) = k₂' u) := by
  rcases isEmpty_or_nonempty M.carrier with hM | hM
  · exact ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _,
      ⟨1, one_pos, fun _ _ => rfl⟩, fun h => (not_nonempty_iff.2 hM h).elim⟩
  obtain ⟨ℓ, hℓ, hℓ₁, hℓ₂, δ, hδ, h0, h1⟩ :=
    Unoriented.BordismB.exists_segment_comparison hk' hk
  obtain ⟨ℓ', hℓ', hℓ₁', hℓ₂', -⟩ := Unoriented.BordismB.exists_segment_comparison hk hk'
  have hinv : ∀ u, ℓ' (ℓ u) = u := fun u => by
    rcases Unoriented.BordismB.exists_eq_of_isGluing_cylinderMap hk u with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [hℓ₁, hℓ₁']
    · rw [hℓ₂, hℓ₂']
  have hinv' : ∀ u, ℓ (ℓ' u) = u := fun u => by
    rcases Unoriented.BordismB.exists_eq_of_isGluing_cylinderMap hk' u with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [hℓ₁', hℓ₁]
    · rw [hℓ₂', hℓ₂]
  let D : Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 :=
    { toEquiv := ⟨ℓ, ℓ', hinv, hinv'⟩
      contMDiff_toFun := hℓ
      contMDiff_invFun := hℓ' }
  have hD : ∀ u : Icc (0 : ℝ) 1, ((u : ℝ) < δ ∨ 1 - δ < (u : ℝ)) → D u = u := fun u hu =>
    hu.elim (h0 u) (h1 u)
  refine ⟨D, ?_, ⟨δ, hδ, hD⟩, fun _ u => ⟨hℓ₁ u, hℓ₂ u⟩⟩
  refine Manifold.Orientation.preserves_diffeomorph_of_eq_off (n := ∞) (by simp) _ D
    (D := univ) (C := {u : Icc (0 : ℝ) 1 | δ ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1 - δ}) isPreconnected_univ
    ((isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const))
    (subset_univ _) (fun u hu => hD u ?_) (x₀ := 0) (mem_univ _) ?_
  · by_contra! hcon
    exact hu hcon
  · exact fun h => absurd h.1 (not_le.2 hδ)

/-- Near a face, the collars of the ends of a cylinder stay near its ends. -/
theorem collar_fst_near {Y : Type} (p : EuclideanHalfSpace 1 × Y) {r : ℝ} (hp : p.1.1 0 < r) :
    ((cylinderInCollar Y p).1 : ℝ) < r ∧ 1 - r < ((cylinderOutCollar Y p).1 : ℝ) := by
  have ht : (0 : ℝ) ≤ p.1.1 0 := p.1.2
  have hle : collarProfile (p.1.1 0) ≤ p.1.1 0 := div_le_self ht (by linarith)
  rw [cylinderInCollar_fst, cylinderOutCollar_fst]
  show collarProfile (p.1.1 0) < r ∧ 1 - r < 1 - collarProfile (p.1.1 0)
  constructor <;> linarith

/-- A map of collars which carries the places of two stacked cylinders to those for a second
pair turns the collar by the change of places. -/
theorem apply_collar_eq {m : ℕ} {M : Unoriented.BordismB.ClosedManifold m} {X X' : Type}
    {ψ : X → X'} {D k₁ k₂ k₁' k₂' : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hk : Unoriented.BordismB.IsGluing (Unoriented.BordismB.cylinder M)
      (Unoriented.BordismB.cylinder M) (Unoriented.BordismB.cylinder M)
      (Unoriented.BordismB.cylinderMap M k₁) (Unoriented.BordismB.cylinderMap M k₂))
    (hD : Nonempty M.carrier → ∀ u, D (k₁ u) = k₁' u ∧ D (k₂ u) = k₂' u)
    {c : EuclideanHalfSpace 1 × (Unoriented.BordismB.cylinder M).carrier → X}
    {c' : EuclideanHalfSpace 1 × (Unoriented.BordismB.cylinder M).carrier → X'} {δ : ℝ}
    (h₁ : ∀ p : EuclideanHalfSpace 1 × (Unoriented.BordismB.cylinder M).carrier, p.1.1 0 < δ →
      ψ (c (p.1, Unoriented.BordismB.cylinderMap M k₁ p.2)) =
        c' (p.1, Unoriented.BordismB.cylinderMap M k₁' p.2))
    (h₂ : ∀ p : EuclideanHalfSpace 1 × (Unoriented.BordismB.cylinder M).carrier, p.1.1 0 < δ →
      ψ (c (p.1, Unoriented.BordismB.cylinderMap M k₂ p.2)) =
        c' (p.1, Unoriented.BordismB.cylinderMap M k₂' p.2))
    (p : EuclideanHalfSpace 1 × (Unoriented.BordismB.cylinder M).carrier) (hp : p.1.1 0 < δ) :
    ψ (c p) = c' (p.1, Unoriented.BordismB.cylinderMap M D p.2) := by
  obtain ⟨t, q⟩ := p
  have hM : Nonempty M.carrier := ⟨(Unoriented.BordismB.cylinderDiffeomorph M q).2⟩
  rcases hk.exists_eq q with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [Unoriented.BordismB.cylinderMap_cylinderMap,
      show D ∘ k₁ = k₁' from funext fun u => (hD hM u).1]
    exact h₁ (t, w) hp
  · rw [Unoriented.BordismB.cylinderMap_cylinderMap,
      show D ∘ k₂ = k₂' from funext fun u => (hD hM u).2]
    exact h₂ (t, w) hp

/-- The inclusions of the two cylinders into a closed-up 3-manifold are injective. -/
theorem injective_inclIn_inclOut {A B : Obj} {f g : Hom A B} (z : TwoHom f g) :
    Injective z.inclIn ∧ Injective z.inclOut := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ, -, hR, hn,
    -, eI, -, eO⟩ := z.isClosedUp
  rw [eI, eO]
  exact ⟨hn.2.1.1.comp (hR.1.2.1.2.comp (hQ.2.2.1.2.1.1.comp hP.2.2.1.2.1.1)),
    hn.2.1.1.comp (hR.1.2.1.2.comp hQ.2.2.1.2.1.2)⟩

variable {A B : Obj} {f g h : Hom A B}

/-- The maps which place the sides of the bordism of a gluing place the cylinders over the
bounding surfaces, wherever these meet a side. -/
theorem placing_eq {x : TwoHom f g} {y : TwoHom g h} {z : TwoHom f h}
    {κ₁ κ₂ k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} {j₁ : x.bordism.carrier → z.bordism.carrier}
    {j₂ : y.bordism.carrier → z.bordism.carrier} {i₁ : x.bounding.carrier → z.bounding.carrier}
    {i₂ : y.bounding.carrier → z.bounding.carrier}
    (hB₁ : ∀ p, z.boundaryIncl (z.inclBordism (j₁ p)) = i₁ (x.boundaryIncl (x.inclBordism p)))
    (hB₂ : ∀ p, z.boundaryIncl (z.inclBordism (j₂ p)) = i₂ (y.boundaryIncl (y.inclBordism p)))
    (hIn : ∀ (u : Icc (0 : ℝ) 1) (p : A.bounding.carrier),
      z.boundaryIncl (z.inclIn (κ₁ u, p)) = i₁ (x.boundaryIncl (x.inclIn (u, p))) ∧
        z.boundaryIncl (z.inclIn (κ₂ u, p)) = i₂ (y.boundaryIncl (y.inclIn (u, p))))
    (hOut : ∀ (u : Icc (0 : ℝ) 1) (p : B.bounding.carrier),
      z.boundaryIncl (z.inclOut (κ₁ u, p)) = i₁ (x.boundaryIncl (x.inclOut (u, p))) ∧
        z.boundaryIncl (z.inclOut (κ₂ u, p)) = i₂ (y.boundaryIncl (y.inclOut (u, p))))
    (hk : Unoriented.BordismB.TwoBordism.IsVGluing k₁ k₂ x.bordism.forget y.bordism.forget
      z.bordism.forget j₁ j₂) :
    (Nonempty A.manifold.carrier → κ₁ = k₁ ∧ κ₂ = k₂) ∧
      (Nonempty B.manifold.carrier → κ₁ = k₁ ∧ κ₂ = k₂) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ε, hε, hM₁, hM₂, hN₁, hN₂⟩ := hk
  have h0 : ∀ {M : ClosedOrientedManifold 1} (c : (BordismB.cylinder M).carrier),
      (Manifold.halfLineMk 0, c).1.1 0 < ε := fun c =>
    Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε c
  have hinj : ∀ {t t' : z.closed.carrier}, z.boundaryIncl t = z.boundaryIncl t' → t = t' :=
    fun h => (Prod.ext_iff.1 (z.bounding.injective_collar h)).2
  obtain ⟨hI, hO⟩ := injective_inclIn_inclOut z
  refine ⟨fun ⟨a⟩ => ⟨funext fun u => congrArg Prod.fst (hI (hinj ?_) :
      ((κ₁ u, A.bounding.outEnd a) : Icc (0 : ℝ) 1 × A.bounding.carrier) =
        (k₁ u, A.bounding.outEnd a)),
    funext fun u => congrArg Prod.fst (hI (hinj ?_) :
      ((κ₂ u, A.bounding.outEnd a) : Icc (0 : ℝ) 1 × A.bounding.carrier) =
        (k₂ u, A.bounding.outEnd a))⟩,
    fun ⟨b⟩ => ⟨funext fun u => congrArg Prod.fst (hO (hinj ?_) :
      ((κ₁ u, B.bounding.outEnd b) : Icc (0 : ℝ) 1 × B.bounding.carrier) =
        (k₁ u, B.bounding.outEnd b)),
    funext fun u => congrArg Prod.fst (hO (hinj ?_) :
      ((κ₂ u, B.bounding.outEnd b) : Icc (0 : ℝ) 1 × B.bounding.carrier) =
        (k₂ u, B.bounding.outEnd b))⟩⟩
  · rw [(hIn u _).1, x.isClosedUp.faces.2.2.1 u a, z.isClosedUp.faces.2.2.1 (k₁ u) a, ← hB₁]
    exact congrArg (fun r => z.boundaryIncl (z.inclBordism r))
      ((hM₁ (_, _) (h0 _)).trans (congrArg (fun r => z.bordism.inCollar (_, r))
        (Unoriented.BordismB.cylinderMap_symm_apply _ _ _)))
  · rw [(hIn u _).2, y.isClosedUp.faces.2.2.1 u a, z.isClosedUp.faces.2.2.1 (k₂ u) a, ← hB₂]
    exact congrArg (fun r => z.boundaryIncl (z.inclBordism r))
      ((hM₂ (_, _) (h0 _)).trans (congrArg (fun r => z.bordism.inCollar (_, r))
        (Unoriented.BordismB.cylinderMap_symm_apply _ _ _)))
  · erw [(hOut u _).1, ← x.isClosedUp.faces.2.2.2 u b, ← z.isClosedUp.faces.2.2.2 (k₁ u) b, ← hB₁]
    exact congrArg (fun r => z.boundaryIncl (z.inclBordism r))
      ((hN₁ (_, _) (h0 _)).trans (congrArg (fun r => z.bordism.outCollar (_, r))
        (Unoriented.BordismB.cylinderMap_symm_apply _ _ _)))
  · erw [(hOut u _).2, ← y.isClosedUp.faces.2.2.2 u b, ← z.isClosedUp.faces.2.2.2 (k₂ u) b, ← hB₂]
    exact congrArg (fun r => z.boundaryIncl (z.inclBordism r))
      ((hN₂ (_, _) (h0 _)).trans (congrArg (fun r => z.bordism.outCollar (_, r))
        (Unoriented.BordismB.cylinderMap_symm_apply _ _ _)))

/-- **Differences of signatures are local in every vertical gluing.** -/
theorem gluingLocality (A B : Obj) : GluingLocality A B := by
  intro f g h x x' y y' z z' j₁ j₂ i₁ i₂ j₁' j₂' i₁' i₂' ψ₁ ψ₂ hz hz' hψ₁ hψ₂ U U' hU hU'
    U₁ U₁' U₂ U₂' hU₁ hU₁' hU₂ hU₂' hT₁ hT₂ n n' n₁ n₁' n₂ n₂' hn hn' hn₁ hn₁' hn₂ hn₂'
  obtain ⟨κ₁, κ₂, hX, hG⟩ := hz
  obtain ⟨κ₁', κ₂', hX', hG'⟩ := hz'
  obtain ⟨-, -, -, hB₁, hB₂, hIn, hOut⟩ := id hG
  obtain ⟨-, -, -, hB₁', hB₂', hIn', hOut'⟩ := id hG'
  obtain ⟨k₁, k₂, hk⟩ := hX.exists_isVGluing_forget
  obtain ⟨k₁', k₂', hk'⟩ := hX'.exists_isVGluing_forget
  obtain ⟨hκA, hκB⟩ := placing_eq hB₁ hB₂ hIn hOut hk
  obtain ⟨hκA', hκB'⟩ := placing_eq hB₁' hB₂' hIn' hOut' hk'
  obtain ⟨-, -, -, -, -, -, ⟨es, hes, hS⟩, ⟨et, het, hT⟩, gM, gN, e, he, hM₁, hM₂, hN₁, hN₂⟩ := hk
  obtain ⟨-, -, -, -, -, -, ⟨es', hes', hS'⟩, ⟨et', het', hT'⟩, gM', gN', e', he', hM₁', hM₂',
    hN₁', hN₂'⟩ := hk'
  obtain ⟨DA, hDA, ⟨dA, hdA, hDA₀⟩, hDA₁⟩ := exists_segmentDiffeomorph _ gM gM'
  obtain ⟨DB, hDB, ⟨dB, hdB, hDB₀⟩, hDB₁⟩ := exists_segmentDiffeomorph _ gN gN'
  obtain ⟨hψ₁o, ε₁, hε₁, hs₁, ht₁, hi₁, ho₁⟩ := id hψ₁
  obtain ⟨hψ₂o, ε₂, hε₂, hs₂, ht₂, hi₂, ho₂⟩ := id hψ₂
  obtain ⟨ψ, hψ, hψj₁, hψj₂⟩ := IsSeamGluing.exists_diffeomorph hX.1
    (IsSeamGluing.comp_of_collar_eq hX'.1 ψ₁ ψ₂ hψ₁o hψ₂o (lt_min hε₁ hε₂)
      (fun p hp => ht₁ p (hp.trans_le (min_le_left _ _)))
      (fun p hp => hs₂ p (hp.trans_le (min_le_right _ _)))) x.bordism.injective_targetCollar
  obtain ⟨δ, hδ, d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, dA', dB'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε₁ ∧
      δ ≤ ε₂ ∧ δ ≤ es ∧ δ ≤ et ∧ δ ≤ e ∧ δ ≤ es' ∧ δ ≤ et' ∧ δ ≤ e' ∧ δ ≤ dA ∧ δ ≤ dB := by
    refine ⟨min (min (min ε₁ ε₂) (min es et)) (min (min e es') (min (min et' e') (min dA dB))),
      ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨⟨⟨hε₁, hε₂⟩, hes, het⟩, ⟨he, hes'⟩, ⟨het', he'⟩, hdA, hdB⟩
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  let eA := ((Unoriented.BordismB.cylinderDiffeomorph A.manifold.forget).trans
    (DA.prodCongr (Diffeomorph.refl (𝓡 1) A.manifold.carrier ∞))).trans
      (Unoriented.BordismB.cylinderDiffeomorph A.manifold.forget).symm
  let eB := ((Unoriented.BordismB.cylinderDiffeomorph B.manifold.forget).trans
    (DB.prodCongr (Diffeomorph.refl (𝓡 1) B.manifold.carrier ∞))).trans
      (Unoriented.BordismB.cylinderDiffeomorph B.manifold.forget).symm
  let ΦA := DA.prodCongr (Diffeomorph.refl (𝓡∂ (1 + 1)) A.bounding.carrier ∞)
  let ΦB := DB.prodCongr (Diffeomorph.refl (𝓡∂ (1 + 1)) B.bounding.reverse.carrier ∞)
  have hside : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A.manifold).carrier,
      p.1.1 0 < δ → ψ (z.bordism.inCollar p) = z'.bordism.inCollar (p.1, eA p.2) :=
    apply_collar_eq gM hDA₁
      (fun p hp => (congrArg ψ (hM₁ p (hp.trans_le d₅)).symm).trans ((hψj₁ _).trans
        ((congrArg j₁' (hi₁ p (hp.trans_le d₁))).trans (hM₁' p (hp.trans_le d₈)))))
      fun p hp => (congrArg ψ (hM₂ p (hp.trans_le d₅)).symm).trans ((hψj₂ _).trans
        ((congrArg j₂' (hi₂ p (hp.trans_le d₂))).trans (hM₂' p (hp.trans_le d₈))))
  have hside' : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier,
      p.1.1 0 < δ → ψ (z.bordism.outCollar p) = z'.bordism.outCollar (p.1, eB p.2) :=
    apply_collar_eq gN hDB₁
      (fun p hp => (congrArg ψ (hN₁ p (hp.trans_le d₅)).symm).trans ((hψj₁ _).trans
        ((congrArg j₁' (ho₁ p (hp.trans_le d₁))).trans (hN₁' p (hp.trans_le d₈)))))
      fun p hp => (congrArg ψ (hN₂ p (hp.trans_le d₅)).symm).trans ((hψj₂ _).trans
        ((congrArg j₂' (ho₂ p (hp.trans_le d₂))).trans (hN₂' p (hp.trans_le d₈))))
  obtain ⟨φ, hφ, zB, zS, zI, zO, zT⟩ := z.isClosedUp.exists_diffeomorph_of_sides z'.isClosedUp ψ hψ
    ΦA (hDA.prodMap (Manifold.Orientation.preserves_diffeomorph_refl _)
      (DA.mdifferentiable (by simp)) mdifferentiable_id)
    ΦB (hDB.prodMap (Manifold.Orientation.preserves_diffeomorph_refl _)
      (DB.mdifferentiable (by simp)) mdifferentiable_id)
    eA eB hδ
    (fun p hp => (congrArg ψ (hS p (hp.trans_le d₃)).symm).trans ((hψj₁ _).trans
      ((congrArg j₁' (hs₁ p (hp.trans_le d₁))).trans (hS' p (hp.trans_le d₆)))))
    (fun p hp => (congrArg ψ (hT p (hp.trans_le d₄)).symm).trans ((hψj₂ _).trans
      ((congrArg j₂' (ht₂ p (hp.trans_le d₂))).trans (hT' p (hp.trans_le d₇)))))
    hside hside'
    (fun p _ => by simp only [ΦA, eA, TwoBordism.cylinder, sideCollar]; rfl)
    (fun p _ => by simp only [ΦB, eB, TwoBordism.cylinder, sideCollar]; rfl)
    (fun p hp => ⟨Prod.ext (hDA₀ _ (Or.inl (collar_fst_near p (hp.trans_le dA')).1)) rfl,
      Prod.ext (hDA₀ _ (Or.inr (collar_fst_near p (hp.trans_le dA')).2)) rfl⟩)
    (fun p hp => ⟨Prod.ext (hDB₀ _ (Or.inl (collar_fst_near p (hp.trans_le dB')).1)) rfl,
      Prod.ext (hDB₀ _ (Or.inr (collar_fst_near p (hp.trans_le dB')).2)) rfl⟩)
  have hcA : ∀ p : A.bounding.carrier, Nonempty A.manifold.carrier := fun p =>
    ⟨(A.componentwise.1 p).choose⟩
  have hcB : ∀ p : B.bounding.carrier, Nonempty B.manifold.carrier := fun p =>
    ⟨(B.componentwise.1 p).choose⟩
  have hI : ∀ (u : Icc (0 : ℝ) 1) (p : A.bounding.carrier),
      φ (z.inclIn (κ₁ u, p)) = z'.inclIn (κ₁' u, p) ∧
        φ (z.inclIn (κ₂ u, p)) = z'.inclIn (κ₂' u, p) := fun u p => by
    obtain ⟨rfl, rfl⟩ := hκA (hcA p)
    obtain ⟨rfl, rfl⟩ := hκA' (hcA p)
    exact ⟨(zI _).trans (congrArg (fun w => z'.inclIn (w, p)) (hDA₁ (hcA p) u).1),
      (zI _).trans (congrArg (fun w => z'.inclIn (w, p)) (hDA₁ (hcA p) u).2)⟩
  have hO : ∀ (u : Icc (0 : ℝ) 1) (p : B.bounding.carrier),
      φ (z.inclOut (κ₁ u, p)) = z'.inclOut (κ₁' u, p) ∧
        φ (z.inclOut (κ₂ u, p)) = z'.inclOut (κ₂' u, p) := fun u p => by
    obtain ⟨rfl, rfl⟩ := hκB (hcB p)
    obtain ⟨rfl, rfl⟩ := hκB' (hcB p)
    exact ⟨(zO _).trans (congrArg (fun w => z'.inclOut (w, p)) (hDB₁ (hcB p) u).1),
      (zO _).trans (congrArg (fun w => z'.inclOut (w, p)) (hDB₁ (hcB p) u).2)⟩
  obtain ⟨φ₁, hφ₁⟩ := x.isClosedUp.exists_diffeomorph x'.isClosedUp ψ₁ hψ₁o hε₁ hs₁ ht₁ hi₁ ho₁
  obtain ⟨φ₂, hφ₂⟩ := y.isClosedUp.exists_diffeomorph y'.isClosedUp ψ₂ hψ₂o hε₂ hs₂ ht₂ hi₂ ho₂
  have hzB₁ : ∀ p, φ (z.inclBordism (j₁ p)) = z'.inclBordism (j₁' (ψ₁ p)) := fun p =>
    (zB _).trans (congrArg z'.inclBordism (hψj₁ p))
  have hzB₂ : ∀ p, φ (z.inclBordism (j₂ p)) = z'.inclBordism (j₂' (ψ₂ p)) := fun p =>
    (zB _).trans (congrArg z'.inclBordism (hψj₂ p))
  have hUU' := mem_iff_of_forall_inclBordism (φ := φ) φ.continuous hU hU' fun q => by
    rcases (hX.1.2.2.1.1.symm ▸ mem_univ q : q ∈ range j₁ ∪ range j₂) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [hzB₁, hB₁, hB₁', ← hU₁, ← hU₁']
      exact hT₁ p
    · rw [hzB₂, hB₂, hB₂', ← hU₂, ← hU₂']
      exact hT₂ p
  have key := signature_sub_eq_of_gluings hG hG' hφ₁ hφ₂ hφ zS zT hzB₁ hzB₂ hI hO hU hU' hUU'
    hU₁ hU₁' hU₂ hU₂' hn hn' hn₁ hn₁' hn₂ hn₂'
  linarith

end BordismPresentation.Signature
