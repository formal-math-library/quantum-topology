/-
The parity of the integers that present a smooth Euler structure on a surgery.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Charge
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeParity

/-!
# The parity of the Chern exponents of a glued field

A nonsingular field glued from an exterior field with Chern exponents `k` and the distinguished
fields of the directed solid tori has exponents congruent to one plus the total linking number of
each component with the others. The field is compared with a charge field of the earlier
development, as for a presented structure, without assuming this congruence.

## Main results

* `Export.exists_hasCharge_of_isChargeField`
* `Export.isCharge_of_isChargeField`
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Function Metric Canon Canon.FieldDegree Matrix Manifold3.IsChargeStructure
  CGP.IsQuadraticLinkingValue CGP
open Canon.Link.IsSurgeryGluing (coordField)
open Knot (spherePole stereoInv_ne_spherePole)

namespace Export

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {oN : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {k : Fin n → ℤ}
  {u : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y}
  {K : Knot.Link (𝓡 3) M n} {T' : Knot.Tube K} {u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The opposite of a field glued from an exterior field with Chern exponents `k` and distinguished
fields of the solid tori has a charge `kv` on a reading of the tube in space, and `k j + kv j` is
even for each component. -/
theorem exists_hasCharge_of_isChargeField
    (hmap : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 oN φ)
    (hk : IsChargeField Tb k u) (hdir : IsDirectedTube Tb φ T')
    (hu₀ : ∀ y ∈ Tb.exterior, u₀ (φ y) = mfderiv (𝓡 3) (𝓡 3) φ y (u y))
    (hu₁ : ∀ j, IsDistinguishedField T' j u₁) (hglue : IsGluedField T' u₀ u₁ G)
    (hG : _root_.SmoothEulerStructure.IsRelativeVectorField (𝓡 3) G)
    (v : Canon.NonsingularVectorField 3 M)
    (hv : _root_.SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun x => -v x)
    (hmk : _root_.SmoothEulerStructure.mk G hG =
      _root_.SmoothEulerStructure.mk (fun x => -v x) hv) :
    ∃ (S : Tb.SpaceReading) (σ : Fin S.link.numComponents → ℝ × ℂ → M)
      (kv : Fin S.link.numComponents → ℤ),
      S.link.toLink.HasCharge oN.toOther S.tube (φ ∘ S.toDiffeo.symm) σ v kv ∧
      ∀ j, ∃ e : ℤ, k j = 2 - kv (S.index j) + 2 * e := by
  obtain ⟨l, V, hchern, hlk⟩ := hk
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
  refine ⟨S, S.solidTubes T' s, kv, hkv, fun j => ⟨-∑ m,
      ε m * S.link.linkingMatrix (S.index j) m * d m, ?_⟩⟩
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
  linarith

/-- The exponents of the Chern class of such a glued field have the parity of a charge. -/
theorem isCharge_of_isChargeField
    (hmap : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 oN φ)
    (hk : IsChargeField Tb k u) (hdir : IsDirectedTube Tb φ T')
    (hu₀ : ∀ y ∈ Tb.exterior, u₀ (φ y) = mfderiv (𝓡 3) (𝓡 3) φ y (u y))
    (hu₁ : ∀ j, IsDistinguishedField T' j u₁) (hglue : IsGluedField T' u₀ u₁ G)
    (hG : _root_.SmoothEulerStructure.IsRelativeVectorField (𝓡 3) G) :
    IsCharge L k := by
  let v : Canon.NonsingularVectorField 3 M :=
    ⟨fun x => -G x, (NonsingularVectorField.continuous_smul_family hG.1
      (continuous_const (y := (-1 : ℝ)))).congr
        fun x => congrArg (Bundle.TotalSpace.mk _) (neg_one_smul ℝ _),
      fun x => neg_ne_zero.2 (hG.2.1 x)⟩
  have hvG : (fun x => -v x) = G := funext fun x => neg_neg (G x)
  obtain ⟨S, σ, kv, hkv, he⟩ := exists_hasCharge_of_isChargeField hmap hk hdir hu₀ hu₁ hglue hG v
    (hvG ▸ hG) (by congr 1; exact hvG.symm)
  intro j
  obtain ⟨e, he⟩ := he j
  obtain ⟨a, ha⟩ := SpatialFramedLink.two_dvd_of_hasCharge hkv (S.index j)
  have hs : ∑ m ∈ Finset.univ.erase (S.index j), S.link.linkingMatrix (S.index j) m =
      ∑ i, L.sphereLinkingNumber j i := by
    rw [← Finset.sum_erase (a := j) (s := Finset.univ) (Knot.Link.sphereLinkingNumber_self L j)]
    refine (Finset.sum_equiv S.index (fun i => ?_) fun i hi => ?_).symm
    · simp
    · rw [S.linkingMatrix_eq]
      exact (if_neg (Finset.ne_of_mem_erase hi).symm).symm
  rw [hs] at ha
  refine ⟨1 - a + e, ?_⟩
  linarith

end Export
