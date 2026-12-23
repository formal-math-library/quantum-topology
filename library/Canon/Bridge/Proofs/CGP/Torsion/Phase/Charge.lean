/-
The charge of the opposite of a field with the Euler structure presented by a charge.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Adapted
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Balance
import Canon.Bridge.Proofs.CGP.Torsion.Phase.DistinguishedDegree
import Canon.Bridge.Proofs.CGP.Torsion.Phase.ExteriorBalance
import Canon.Bridge.Proofs.CGP.Torsion.Phase.ExteriorChain
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Seam
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpaceChain
import Canon.CGP.QuadraticLinking

/-!
# The charge of a presented structure

If the Euler structure of the opposite of a field is presented by the charge `k` on a tube, the
field has on a reading of the tube in space a charge `kv` with `k = 2 - kv` up to twice the image
of the linking matrix: on a spanning chain of a component the balance of the glued field is `k`
and that of the opposite of an adapted field is `-kv`, and their degrees on the meridian discs
are one and zero.

## Main results

* `CGP.exists_hasCharge_of_isChargeStructure`
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Function Metric Canon Canon.FieldDegree Matrix Manifold3.IsChargeStructure
  CGP.IsQuadraticLinkingValue
open Canon.Link.IsSurgeryGluing (coordField)
open Knot (spherePole stereoInv_ne_spherePole)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

namespace Canon

/-- Homotopic fields have homotopic opposites. -/
theorem AreHomotopicOn.neg {A : Set M} {X Y : ∀ x : M, TangentSpace (𝓡 3) x}
    (h : AreHomotopicOn A X Y) : AreHomotopicOn A (fun x => -X x) fun x => -Y x := by
  obtain ⟨H, hc, hne, h0, h1⟩ := h
  refine ⟨fun s x => -H s x, ?_, fun s x => neg_ne_zero.2 (hne s x),
    fun x => congrArg Neg.neg (h0 x), fun x => congrArg Neg.neg (h1 x)⟩
  exact (NonsingularVectorField.continuous_smul_family hc (continuous_const (y := (-1 : ℝ)))).congr
    fun p => congrArg (Bundle.TotalSpace.mk _) (neg_one_smul ℝ _)

/-- Fields of one Euler structure of a connected manifold are homotopic off any point. -/
theorem areHomotopicOn_of_mk_eq [ConnectedSpace M] {X Y : ∀ x : M, TangentSpace (𝓡 3) x}
    {hX : _root_.SmoothEulerStructure.IsRelativeVectorField (𝓡 3) X}
    {hY : _root_.SmoothEulerStructure.IsRelativeVectorField (𝓡 3) Y}
    (h : _root_.SmoothEulerStructure.mk X hX = _root_.SmoothEulerStructure.mk Y hY) (p : M) :
    AreHomotopicOn {p}ᶜ X Y := by
  obtain ⟨F, hF, hne, h01⟩ := Quotient.exact h p
  have hmem : ∀ x : ({p}ᶜ : Set M), (x : M) ∈ connectedComponent p \ {p} := fun x =>
    ⟨by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, x.2⟩
  refine ⟨fun s x => F s x, ?_, fun s x => (hne s s.2 _ (hmem x)).1,
    fun x => (h01 _ (hmem x)).1, fun x => (h01 _ (hmem x)).2⟩
  exact hF.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun q => ⟨q.1.2, hmem q.2⟩

namespace Link.IsSurgeryGluing

variable {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ)
include g

/-- The new solid tori do not meet the point at infinity. -/
theorem solid_ne_pole (i : Fin L.numComponents) (p : ℝ × ℂ) : σ i p ≠ ψ spherePole := by
  have hpole : ∀ x : EuclideanSpace ℝ (Fin 3), toSphereThree x ≠ spherePole := fun x => by
    rw [Knot.toSphereThree_eq_stereoInv]
    exact stereoInv_ne_spherePole x
  have hout : spherePole ∈ L.sphereImageᶜ := fun ⟨x, _, e⟩ => hpole x e
  obtain ⟨t, z⟩ := p
  rcases eq_or_ne z 0 with rfl | hz
  · exact fun e => g.core_notMem i t ⟨spherePole, hout, e.symm⟩
  have hr := norm_pos_iff.2 hz
  have hu : unitPoint (Complex.arg z / (2 * π)) = z / (‖z‖ : ℂ) := by
    rw [unitPoint, Circle.coe_exp, eq_div_iff (Complex.ofReal_ne_zero.2 hr.ne'), mul_comm]
    rw [show 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z by field_simp]
    exact Complex.norm_mul_exp_arg_mul_I z
  intro e
  rw [show z = (‖z‖ : ℂ) * unitPoint (Complex.arg z / (2 * π)) by
      rw [hu]; field_simp [Complex.ofReal_ne_zero.2 hr.ne'],
    g.gluing i t _ _ hr] at e
  refine hpole _ (g.exterior_injective (fun hm => ?_) hout e)
  refine g.tubes.apply_notMem_image _ ?_ (toSphereThree_injective.mem_set_image.1 hm)
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)

variable (i : Fin L.numComponents) (c : Fin L.numComponents → ℤ) {r : ℝ} (hr : 0 < r)

/-- Two fields whose degrees on a chain differ by the turn between their constant values on the
rim have the same balance. -/
theorem HasBalance.of_sub {f f' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {E : Set (EuclideanSpace ℝ (Fin 3))} (hf : ContinuousOn f E) (hf' : ContinuousOn f' E)
    {S : singularChains (EuclideanSpace ℝ (Fin 3)) 2} (hS : S ∈ chainsWithin E 2)
    {ρ ρ' : EuclideanSpace ℝ (Fin 3)} (hρ : ρ ≠ 0) (hρ' : ρ' ≠ 0) {n : ℤ}
    (h : degreeClass (fieldPush f' 2 S) - degreeClass (fieldPush f 2 S) = g.rimArc i c hr ρ ρ')
    (hb : g.HasBalance i c hr f S ρ n) : g.HasBalance i c hr f' S ρ' n := by
  have h' := congrArg negClass h
  rw [map_sub, ← degreeClass_fieldPush_neg hf' hS, ← degreeClass_fieldPush_neg hf hS,
    g.negClass_rimArc i c hr hρ hρ'] at h'
  have t1 := g.rimArc_trans i c hr hρ hρ' (neg_ne_zero.2 hρ')
  have t2 := g.rimArc_trans i c hr hρ (neg_ne_zero.2 hρ) (neg_ne_zero.2 hρ')
  unfold HasBalance at hb ⊢
  convert hb using 1
  linear_combination (norm := abel) h - h' + t1 - t2

end Link.IsSurgeryGluing

end Canon

namespace Knot.Tube.SpaceReading

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  (S : T.SpaceReading) {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Link (𝓡 3) M n} {T' : Tube K} {s : Fin n → ℤ} {o : ManifoldOrientation (𝓡 3) M}
  (g : S.link.toLink.IsSurgeryGluing o S.tube (φ ∘ S.toDiffeo.symm) (S.solidTubes T' s))

/-- A point of space in the exterior is off the link. -/
theorem spaceExterior_subset_complement : S.spaceExterior ⊆ S.link.toLink.complement := by
  intro y hy hm
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hm
  obtain ⟨j, rfl⟩ := S.index.surjective i
  refine hy (mem_iUnion.2 ⟨j, (2 * π * t, compressDisc 0), ⟨mem_univ _, ?_⟩, ?_⟩)
  · simp [compressDisc_zero]
  · rw [← S.hasTubeFramings.1.core, S.spaceMap_tube]

include g in
/-- A field without zeros on a new solid torus read on a meridian disc. -/
theorem exists_discMap (j : Fin n) {Z : ∀ x : M, TangentSpace (𝓡 3) x}
    (hc : ContinuousOn (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) M)) (solidTorus T' j))
    (h0 : ∀ x ∈ solidTorus T' j, Z x ≠ 0) :
    ∃ W : C(ℂ, EuclideanSpace ℝ (Fin 3)), (∀ z, W z ≠ 0) ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      W z = coordField (S.solidTubes T' s (S.index j)) Z (0, ((1 / 8 : ℝ) : ℂ) * z) := by
  let q : ℂ → ℝ × ℂ := fun z => (0, ((1 / 8 : ℝ) : ℂ) * discRetract z)
  have hq : ∀ z, S.solidTubes T' s (S.index j) (q z) ∈ solidTorus T' j := by
    intro z
    have h1 : ‖((1 / 8 : ℝ) : ℂ) * discRetract z‖ ≤ 1 / 8 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      nlinarith [norm_discRetract_le z, norm_nonneg (discRetract z)]
    refine ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, (S.solidTubes_apply _ _ _ _ _).symm⟩
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj, norm_compressDisc]
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h, compressRadius_eighth]
    · exact ((compressRadius_strictMono (mem_Ici.2 (norm_nonneg _))
        (mem_Ici.2 (by norm_num)) h).trans_eq compressRadius_eighth).le
  have hqc : Continuous q := by fun_prop
  have hσ : Continuous (S.solidTubes T' s (S.index j)) := continuous_iff_continuousAt.2 fun p =>
    (g.solid_localDiffeomorph (S.index j) p).contMDiffAt.continuousAt
  refine ⟨⟨fun z => coordField (S.solidTubes T' s (S.index j)) Z (q z),
    continuous_iff_continuousAt.2 fun z => g.continuousAt_coordField (S.index j) hqc.continuousAt
      (hc.comp_continuous (hσ.comp hqc) hq).continuousAt⟩, fun z h => h0 _ (hq z) ?_,
    fun z hz => ?_⟩
  · have h3 := congrArg (fun v => differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
      (S.solidTubes T' s (S.index j)) (q z) (UnknotTube.splitEquiv v)) h
    simp only [ContinuousMap.coe_mk, coordField, ContinuousLinearEquiv.apply_symm_apply,
      map_zero] at h3
    exact (g.differential_solid_inverse (S.index j) _ _).symm.trans h3
  · show coordField _ _ (q z) = _
    simp only [q, discRetract_of_le hz]

end Knot.Tube.SpaceReading

namespace CGP

variable [ConnectedSpace M]

/-- **The charge of a presented structure.**  If the structure of `-v` is presented by the charge
`k` on a tube, then on a reading of the tube in space `v` has a charge `kv` with
`k = 2 - kv` up to twice the image of the linking matrix. -/
theorem exists_hasCharge_of_isChargeStructure {oN : Manifold.Orientation (𝓡 3) M} {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {k : Fin n → ℤ}
    (v : Canon.NonsingularVectorField 3 M)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun x => -v x)
    (h : Manifold3.IsChargeStructure oN Tb φ k (SmoothEulerStructure.mk (fun x => -v x) hv)) :
    ∃ (S : Tb.SpaceReading) (σ : Fin S.link.numComponents → ℝ × ℂ → M)
      (kv : Fin S.link.numComponents → ℤ) (d : Fin n → ℤ),
      S.link.toLink.IsSurgeryGluing oN.toOther S.tube (φ ∘ S.toDiffeo.symm) σ ∧
      S.link.toLink.HasCharge oN.toOther S.tube (φ ∘ S.toDiffeo.symm) σ v kv ∧
      ∀ j, k j = 2 - kv (S.index j) + 2 * (framedLinkingMatrix Tb *ᵥ d) j := by
  obtain ⟨hmap, -, u, K, T', u₀, u₁, G, hG, ⟨l, V, hchern, hlk⟩, hdir, hu₀, hu₁, hglue, hmk⟩ := h
  have hu : IsRelativeOn (range fun j => collar Tb j 1) Tb.exterior u := by
    obtain ⟨-, ⟨_, huu', -⟩, -⟩ := hchern
    exact huu'.1
  have hu₁r : ∀ j, IsRelativeOn {innerCollar T' j} (solidTorus T' j) u₁ := fun j => by
    obtain ⟨-, -, -, -, -, ⟨_, huu', -⟩, -⟩ := hu₁ j
    exact huu'.1
  obtain ⟨S, hp⟩ := Knot.Tube.exists_avoiding_spaceReading Tb V
  obtain ⟨s, hs, g⟩ := S.exists_isSurgeryGluing hmap hdir
  have hsign := S.tubeSign_eq_one hmap.2.1
  have := g.t2Space
  obtain ⟨kv, hkv⟩ := g.exists_hasCharge v
  obtain ⟨-, va, w, C, hC, hva, hcf, hkva⟩ := id hkv
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have hρ : Knot.Tube.SpaceReading.rimVec (-1) 0 ≠ 0 :=
    Knot.Tube.SpaceReading.rimVec_ne_zero (by norm_num)
  have hρG : Canon.FieldDegree.vec (1 / (2 * π)) 0 ≠ 0 := fun h => by
    simp [Canon.FieldDegree.vec_eq_zero, Real.pi_ne_zero] at h
  have hu1 := S.tube_of_seam g hs hu₀ hglue
  obtain ⟨X, hGX, hXrim, hXdeg, hXdisc⟩ := S.exists_seamField g hs hu hu₀ hglue hG
  -- the two fields are homotopic off the point at infinity
  set A : Set M := {(φ ∘ S.toDiffeo.symm) spherePole}ᶜ
  have hhom : AreHomotopicOn A X.toFun fun x => -va x :=
    ((hGX.mono (subset_univ _)).symm.trans (areHomotopicOn_of_mk_eq hmk _)).trans
      (hva.areHomotopicOn _).neg
  have hpull : (pullVector ((φ ∘ S.toDiffeo.symm) ∘ toSphereThree) fun x => -va x) =
      fun y => -pullVector ((φ ∘ S.toDiffeo.symm) ∘ toSphereThree) (fun x => va x) y :=
    funext fun y => map_neg (differential (𝓡 3) (𝓡 3) _ y).inverse (va _)
  have hvarim : g.IsRimConstant hr (pullVector ((φ ∘ S.toDiffeo.symm) ∘ toSphereThree)
      fun x => -va x) axis := by
    have hr' := hcf.isRimConstant g hsign hr (by norm_num)
    refine ⟨fun i a => ?_, fun j a => ?_⟩
    · rw [hpull]
      show -pullVector _ _ _ = _
      rw [hr'.1, (isFrame_twisted (g.isFrame_longFrame i hr)).map_neg, neg_neg]
    · rw [hpull]
      show -pullVector _ _ _ = _
      rw [hr'.2, (g.isFrame_merFrame j hr).map_neg, neg_neg]
  obtain ⟨d, hd⟩ := g.exists_balance_sub hr hhom (fun i z _ => g.solid_ne_pole i _)
    (fun j t => g.solid_ne_pole j _) hρG axis_ne_zero hXrim hvarim
  obtain ⟨ε, hε⟩ := S.exists_exteriorChain
  refine ⟨S, S.solidTubes T' s, kv, fun j => -(ε (S.index j) * d (S.index j)), g, hkv,
    fun j => ?_⟩
  set c : Fin S.link.numComponents → ℤ := fun m => ε m * S.link.linkingMatrix (S.index j) m
  obtain ⟨S₀, hS₀, hS₀b⟩ := hε (S.index j)
  obtain ⟨Sc, hSc, hScb, hbu⟩ :=
    S.exists_hasBalance_of_hasChernClassOn g hs hlk hp hchern hu1 j c hS₀ hS₀b
  have hScC : Sc ∈ chainsWithin S.link.toLink.complement 2 :=
    chainsWithin_mono S.spaceExterior_subset_complement hSc
  have hScA : Sc ∈ chainsWithin (g.spaceDomain A) 2 :=
    chainsWithin_mono (show S.spaceExterior ⊆ g.spaceDomain A from fun y hy =>
      ⟨S.spaceExterior_subset_complement hy,
      fun e => stereoInv_ne_spherePole y (by
        rw [← Knot.toSphereThree_eq_stereoInv]
        exact g.exterior_injective
          (fun hm => S.spaceExterior_subset_complement hy
            (toSphereThree_injective.mem_set_image.1 hm))
          (fun ⟨x, _, e'⟩ => stereoInv_ne_spherePole x
            ((congrFun Knot.toSphereThree_eq_stereoInv x).symm.trans e')) e)⟩) hSc
  have hbX := Link.IsSurgeryGluing.HasBalance.of_sub g (S.index j) c hr (S.continuousOn_read hu.1)
    ((g.continuousOn_pullVector X.continuous_toFun).mono S.spaceExterior_subset_complement) hSc
    hρ hρG (hXdeg (S.index j) c Sc hSc hScb) hbu
  have hbv := g.hasBalance_neg (S.index j) c hr neg_axis_ne_zero
    (hcf.hasBalance g hsign hC (S.index j) c hr (by norm_num) hScC hScb)
  rw [← hpull, neg_neg, ← hkva] at hbv
  -- the degrees on the disc
  obtain ⟨W₁, hW₁, hW₁e⟩ := S.exists_discMap g j (hu₁r j).1 (hu₁r j).2.1
  obtain ⟨WX, -, hWXe⟩ := S.exists_discMap g j X.continuous_toFun.continuousOn
    fun x _ => X.ne_zero x
  obtain ⟨Wv, hWv, hWve⟩ := S.exists_discMap g j va.continuous_toFun.continuousOn
    fun x _ => va.ne_zero x
  let Wn : C(ℂ, EuclideanSpace ℝ (Fin 3)) := ⟨fun z => -Wv z, Wv.continuous.neg⟩
  have hdX := hXdisc j W₁ WX 1 hW₁ hW₁e hWXe
    (S.hasOutDegree_distinguished g j (hsign (S.index j)) (hu₁ j) hW₁e)
  have hdv : HasDiscDegree (g.longFrame (S.index j) hr) Wn axis 0 := by
    have := HasDiscDegree.neg (W' := Wn) (g.isFrame_longFrame _ hr) hWv (fun _ => rfl)
      neg_axis_ne_zero (hcf.hasDiscDegree g hsign (S.index j) hr (by norm_num) hWve)
      (g.hasTurnDegree_longFrame _ hr (hsign _))
    rwa [neg_neg, neg_add_cancel] at this
  have hWne : ∀ z : ℂ, ‖z‖ ≤ 1 → Wn z = coordField (S.solidTubes T' s (S.index j))
      (fun x => -va x) (0, ((1 / 8 : ℝ) : ℂ) * z) := fun z hz => by
    rw [Link.IsSurgeryGluing.coordField_neg]
    exact congrArg Neg.neg (hWve z hz)
  have key := hd (S.index j) c Sc hScA hScb _ _ _ _ WX Wn hWXe hWne hdX hdv hbX hbv
  have hsum : (framedLinkingMatrix Tb *ᵥ fun m => -(ε (S.index m) * d (S.index m))) j =
      -∑ m, c m * d m := by
    rw [← S.index.sum_comp fun m => c m * d m, ← Finset.sum_neg_distrib]
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← S.linkingMatrix_eq]
    simp only [c]
    ring
  linarith

end CGP
