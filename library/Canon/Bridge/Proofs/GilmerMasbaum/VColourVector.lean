/-
Links coloured by powers of the colour v in a connected filling give lattice vectors.
-/
import Canon.Bridge.Proofs.BHMV.PairSum
import Canon.Bridge.Proofs.GilmerMasbaum.ColourRelationVanishing
import Canon.Bridge.Proofs.GilmerMasbaum.FramedTubes
import Canon.Lemmas.GilmerMasbaum.VColourSpan
import Canon.Lemmas.WRT.KappaSquare
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryExistence
import Canon.Other.Proofs.Lemmas.Skein.Threading.TurnedCircles
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.SurgeryAxiom

/-!
# The `v`-coloured links of a connected filling

Let `p = 2d + 1` be prime, `a` a primitive `2p`-th root of unity, `v = (z + 2) / (1 - a²)` and `O` a
subring of `ℂ` with `a`, and with `i` when `p ≡ 1 (mod 4)`.  A component coloured by the Kirby
colour with twists, times `η`, is up to a power of `κ` a surgered component, and every `v ^ j`
is an `O`-combination of these colours modulo the negligible colour relation.  So a link
in a connected filling with components coloured `v ^ j` gives an `O`-combination of the
vectors of connected fillings.

## Main results

* `Canon.WeightedBordism.exists_connected_vector_eq_smul_twistedColor`: surgery of every component;
* `Canon.WeightedBordism.skeinVector_vColour_mem_span`: the `v`-coloured links;
* `Canon.WeightedBordism.skeinVector_vColour_mem_span_bare`: fillings without links are enough.

`Canon.Bridge.Proofs.GilmerMasbaum.LatticeTransfer` identifies this span with the lattice `S_p`.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

/-- The Kirby colour of the even colours with `k` twists is the twisted colour of the level. -/
theorem Skein.twistedColor_levelColours_eq_sum {p d : ℕ} (hd : p = 2 * d + 1) (a : ℂˣ) (k : ℤ) :
    WRT.twistedColor a (WRT.levelColours p) k =
      ∑ i : Fin ((p - 1) / 2), (ProductToSum.circleWeight a (bhmvColour p i : ℤ) *
        (((((-1 : ℂˣ) ^ (bhmvColour p i : ℤ)) *
          a ^ ((bhmvColour p i : ℤ) * bhmvColour p i + 2 * bhmvColour p i)) ^ k : ℂˣ) : ℂ)) •
        Chebyshev.S ℂ (bhmvColour p i : ℤ) := by
  have hodd : Odd p := ⟨d, hd⟩
  have hc : ∀ i, bhmvColour p i = 2 * i := fun i => if_neg (Nat.not_even_iff_odd.2 hodd)
  have hs : WRT.levelColours p = Finset.univ.image fun i : Fin ((p - 1) / 2) => 2 * (i : ℕ) := by
    rw [WRT.levelColours_of_odd hodd]
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, t, rfl⟩
      exact ⟨⟨t, by omega⟩, by simp only; omega⟩
    · rintro ⟨i, rfl⟩
      exact ⟨by omega, even_two_mul _⟩
  rw [hs, WRT.twistedColor, Finset.sum_image fun i _ j _ h => Fin.ext (by simpa using h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc, smul_eq_C_mul, WRT.twistFactor, ProductToSum.circleWeight]
  congr 2
  rw [show ((2 * (i : ℕ) : ℕ) : ℤ) * (2 * (i : ℕ) : ℕ) + 2 * (2 * (i : ℕ) : ℕ) =
      ((2 * (i : ℕ) * (2 * (i : ℕ) + 2) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
  rfl

variable {p d : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  {S : ExtendedSurface}

/-- A link whose components are coloured by twisted Kirby colours gives, up to `η ^ n κ ^ s`, the
vector of the filling surgered along it. -/
theorem WeightedBordism.exists_connected_vector_eq_smul_twistedColor
    (x : WeightedBordism ExtendedSurface.empty S) [ConnectedSpace x.bordism.carrier]
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {f : M → x.bordism.carrier}
    (hf : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving o x.bordism.orientation f)
    (hd : p = 2 * d + 1) (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (q : SkeinModule (I := collarModel 2) x.bordism.orientation ℂ a →ₗ[ℂ] bhmvSpace θ S)
    (hq : ∀ L hL, q (SkeinModule.mk (I := collarModel 2) x.bordism.orientation ℂ a L) =
      bhmvSpace.vector θ (x.withLink L hL))
    (K : FramedLink (𝓡 3) M) (k : Fin K.numComponents → ℤ) :
    ∃ (y : WeightedBordism ExtendedSurface.empty S) (_ : ConnectedSpace y.bordism.carrier) (s : ℤ),
      bhmvSpace.vector θ (y.withLink (FramedLink.emptyLink _ _) fun i => i.elim0) =
        (LinkDiagram.so3Eta p a ^ K.numComponents * LinkDiagram.bhmvKappa p a ^ s) •
          q (SkeinModule.map ℂ a hf.contMDiff hfi hfo (SkeinModule.threadEach o a K
            fun i => WRT.twistedColor a (WRT.levelColours p) (k i))) := by
  classical
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  -- the link with `k` turns added
  choose u hus hup huproj hpos using fun i => Skein.exists_positive_normal hE o
    (K.isFramedLinkBand.smooth i) (K.isFramedLinkBand.periodic i)
    (K.isFramedLinkBand.independent i)
  have hu : ∀ i, Skein.IsNormalField K i (u i) := fun i =>
    ⟨hus i, hup i, huproj i, fun t => by
      obtain ⟨g, -, -, hg⟩ := hpos i t
      refine (Skein.linearIndependent_triple_iff hE).1 (Decidable.by_contra fun hdep => hg.ne' ?_)
      exact g.map_linearDependent _ hdep⟩
  let φ : Fin K.numComponents → ℝ → ℝ := fun i t => (k i : ℝ) * (2 * Real.pi) * t
  have hφ : ∀ i, Skein.IsAngle (φ i) (k i) := fun i =>
    ⟨contDiff_const.mul contDiff_id, fun t => by simp only [φ]; ring⟩
  have hb : IsFramedLinkBand fun i t => Skein.rotatedPoint (K.band i t) (u i t) (φ i t) := by
    have h := fun i => (hu i).isFramedLinkBand_rotated (hφ i)
    refine ⟨fun i => ?_, fun i => ?_,
      fun i j s t hst => K.isFramedLinkBand.injective i j s t hst, fun i t => ?_⟩
    · simpa using (h i).smooth i
    · simpa using (h i).periodic i
    · have e : update K.band i (fun t => Skein.rotatedPoint (K.band i t) (u i t) (φ i t)) i =
          fun t => Skein.rotatedPoint (K.band i t) (u i t) (φ i t) := update_self ..
      have h' := (h i).independent i t
      rw [e] at h'
      exact h'
  let K' : FramedLink (𝓡 3) M := ⟨K.numComponents, _, hb⟩
  have hK' : SkeinModule.threadEach o a K' (fun _ => Skein.levelKirbyColour a p) =
      SkeinModule.threadEach o a K fun i => WRT.twistedColor a (WRT.levelColours p) (k i) := by
    have h := SkeinModule.threadEach_sum_of_turns (o := o) (A := a) hE (L := K) (L' := K')
      (Equiv.refl _) (s := Finset.univ) (fun i _ => hu i) (fun i _ => hpos i) (fun i _ => hφ i)
      (fun i _ _ => rfl) (fun i hi => absurd (Finset.mem_univ i) hi)
      (fun i : Fin ((p - 1) / 2) => ProductToSum.circleWeight a (bhmvColour p i : ℤ))
      (fun i => bhmvColour p i) (fun _ => X)
    simp only [Finset.mem_univ, if_true] at h
    have e : Skein.levelKirbyColour a p = ∑ i : Fin ((p - 1) / 2),
        ProductToSum.circleWeight a (bhmvColour p i : ℤ) •
          Chebyshev.S ℂ (bhmvColour p i : ℤ) := by
      simp only [Skein.levelKirbyColour, smul_eq_C_mul]
      exact Finset.sum_range _
    rw [show (fun _ => Skein.levelKirbyColour a p) = ((fun _ : Fin K.numComponents =>
      ∑ i : Fin ((p - 1) / 2), ProductToSum.circleWeight a (bhmvColour p i : ℤ) •
        Chebyshev.S ℂ (bhmvColour p i : ℤ)) ∘ (Equiv.refl _).symm) from funext fun _ => e]
    refine h.trans (congrArg _ (funext fun i => ?_))
    exact (Skein.twistedColor_levelColours_eq_sum hd a (k i)).symm
  -- surgery along it
  obtain ⟨τM, hτM, hthread⟩ := K'.exists_isFramedLinkTubes o
  let τ : Fin K'.numComponents → Circle × ℂ → x.bordism.carrier := fun i => f ∘ τM i
  have hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior x.bordism.carrier := by
    rintro i _ ⟨z, rfl⟩
    exact x.isInteriorPoint_of_embedding hf.contMDiff hfo _
  have hτ : IsFramedLinkTubes x.bordism.orientation τ := by
    refine ⟨fun i => (hτM.tube i).comp_of_range_subset (subset_univ _) hfi.injOn
      (fun z _ => hf z) (fun z _ => hfo z), fun i j hij => ?_, inferInstance⟩
    show Disjoint (range (f ∘ τM i)) (range (f ∘ τM j))
    rw [range_comp, range_comp]
    exact Set.disjoint_image_of_injective hfi (hτM.disjoint hij)
  obtain ⟨δ, hδ, hS⟩ := x.bordism.exists_isSurgeryAlong hτ hint
  obtain ⟨W, σ, ψ, hW, -, -⟩ := hS δ ⟨hδ, le_rfl⟩
  have : ConnectedSpace W.carrier := hW.gluing.connectedSpace
  obtain ⟨s, hs⟩ := exists_vector_withLink_eq_smul (x := x) (x' := ⟨W, 0⟩) hp ha hθ hf.contMDiff
    hfi hfo hτM (fun _ _ => rfl) hW
  obtain ⟨C, ec, hC, hCi⟩ := hτM.exists_straightCores
  let L : FramedLink (𝓡 3) M := FramedLink.emptyLink (𝓡 3) M
  let L' : FramedLink (collarModel 2) W.carrier := FramedLink.emptyLink _ _
  have hempty : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
      [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N]
      [ChartedSpace H' N] [IsManifold J ∞ N],
      (FramedLink.emptyLink J N).support = ∅ := iUnion_eq_empty.2 fun i => Fin.elim0 i
  have hLC : Disjoint L.image C.image := disjoint_left.2 fun z hz => by
    obtain ⟨i, -, -⟩ := FramedLink.mem_image.1 hz
    exact Fin.elim0 i
  have hv := hs L (fun i => i.elim0) C ec hC hCi hLC L' (fun i => i.elim0)
    (by rw [hempty, hempty, image_empty, image_empty]) q hq
  refine ⟨⟨W, 0⟩, ‹ConnectedSpace W.carrier›, s, hv.trans ?_⟩
  rw [← hK', ← hthread C ec hC]
  congr 3
  let e0 : Fin C.numComponents ≃ Fin (L.union C hLC).numComponents :=
    finCongr (Nat.zero_add _).symm
  refine (congrArg (SkeinModule.threadEach o a (L.union C hLC)) (funext fun i => ?_)).trans
    (SkeinModule.threadEach_of_band_eq (K := C) (K' := L.union C hLC) e0 (fun _ => false)
      (fun i t => ?_) fun _ => Skein.levelKirbyColour a p)
  · obtain ⟨j, rfl⟩ : ∃ j, Fin.natAdd _ j = i :=
      ⟨⟨i, (Nat.zero_add C.numComponents) ▸ i.2⟩, Fin.ext (Nat.zero_add _)⟩
    simp [Function.comp]
  · have : e0 i = Fin.natAdd L.numComponents i := Fin.ext (Nat.zero_add _).symm
    rw [this]
    simp [FramedLink.union]

/-- A link in a connected filling with its components coloured by powers of
`(z + 2) / (1 - a²)` gives a combination over `O` of the vectors of connected fillings without
links. -/
theorem WeightedBordism.skeinVector_vColour_mem_span_bare [Fact p.Prime]
    (x : WeightedBordism ExtendedSurface.empty S) [ConnectedSpace x.bordism.carrier]
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {f : M → x.bordism.carrier}
    (hf : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving o x.bordism.orientation f)
    (hd : p = 2 * d + 1) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    {O : Subring ℂ} (haO : (a : ℂ) ∈ O) (hI : p % 4 = 1 → Complex.I ∈ O)
    (q : SkeinModule (I := collarModel 2) x.bordism.orientation ℂ a →ₗ[ℂ] bhmvSpace θ S)
    (hq : ∀ L hL, q (SkeinModule.mk (I := collarModel 2) x.bordism.orientation ℂ a L) =
      bhmvSpace.vector θ (x.withLink L hL))
    (K : FramedLink (𝓡 3) M) (j : Fin K.numComponents → ℕ) :
    q (SkeinModule.map ℂ a hf.contMDiff hfi hfo (SkeinModule.threadEach o a K
        fun i => (C (1 - (a : ℂ) ^ 2)⁻¹ * (X + C 2)) ^ j i)) ∈
      Submodule.span O {v | ∃ y : WeightedBordism ExtendedSurface.empty S,
        ConnectedSpace y.bordism.carrier ∧
          v = bhmvSpace.vector θ (y.withLink (FramedLink.emptyLink _ _) fun i => i.elim0)} := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hp : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  choose c hcO hc using fun i =>
    KirbyColour.exists_dvd_vColourPow_sub_twistedColor hd ha haO hI (j i)
  rw [x.skeinVector_threadEach_congr hf.contMDiff hfi hfo hd hp ha hθ q hq K
    (P' := fun i => ∑ k : Fin d, C (c i k * WRT.eta p a) *
      WRT.twistedColor a (WRT.levelColours p) (k : ℤ)) fun i => by
      simpa only [C_mul, mul_assoc] using hc i]
  simp only [← smul_eq_C_mul]
  rw [SkeinModule.threadEach_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun g _ => ?_
  rw [map_smul, map_smul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  obtain ⟨y, hy, s, hs⟩ := x.exists_connected_vector_eq_smul_twistedColor hf hfi hfo hd hp ha hθ
    q hq K fun i => (g i : ℤ)
  obtain ⟨κ, hκ⟩ := KirbyColour.exists_unit_eq_kappa hp2 ha haO hI
  have hκs : ∀ z : ℤ, LinkDiagram.bhmvKappa p a ^ z ∈ O := fun z => by
    rw [← WRT.kappa_eq_bhmvKappa, ← hκ]
    have h := congrArg Units.val (map_zpow (Units.map (O.subtype : O →* ℂ)) κ z)
    rw [Units.val_zpow_eq_zpow_val] at h
    exact (show _ = (((κ : O) : ℂ)) ^ z from h) ▸ ((κ ^ z : Oˣ) : O).2
  have e : ((∏ i, c i (g i)) * WRT.eta p a ^ K.numComponents) •
      q (SkeinModule.map ℂ a hf.contMDiff hfi hfo (SkeinModule.threadEach o a K
        fun i => WRT.twistedColor a (WRT.levelColours p) (g i : ℤ))) =
      ((∏ i, c i (g i)) * LinkDiagram.bhmvKappa p a ^ (-s)) •
        bhmvSpace.vector θ (y.withLink (FramedLink.emptyLink _ _) fun i => i.elim0) := by
    rw [hs, smul_smul, ← WRT.eta_eq_so3Eta, mul_assoc, mul_left_comm _ (WRT.eta p a ^ _),
      ← zpow_add₀ (LinkDiagram.bhmvKappa_ne_zero ha hp), neg_add_cancel, zpow_zero, mul_one]
  rw [e]
  exact Submodule.smul_mem _ (⟨_, O.mul_mem (O.prod_mem fun i _ => hcO i (g i)) (hκs _)⟩ : O)
    (Submodule.subset_span ⟨y, hy, rfl⟩)

/-- A link in a connected filling with its components coloured by powers of
`(z + 2) / (1 - a²)` gives a combination over `O` of the vectors of connected fillings. -/
theorem WeightedBordism.skeinVector_vColour_mem_span [Fact p.Prime]
    (x : WeightedBordism ExtendedSurface.empty S) [ConnectedSpace x.bordism.carrier]
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {f : M → x.bordism.carrier}
    (hf : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving o x.bordism.orientation f)
    (hd : p = 2 * d + 1) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    {O : Subring ℂ} (haO : (a : ℂ) ∈ O) (hI : p % 4 = 1 → Complex.I ∈ O)
    (q : SkeinModule (I := collarModel 2) x.bordism.orientation ℂ a →ₗ[ℂ] bhmvSpace θ S)
    (hq : ∀ L hL, q (SkeinModule.mk (I := collarModel 2) x.bordism.orientation ℂ a L) =
      bhmvSpace.vector θ (x.withLink L hL))
    (K : FramedLink (𝓡 3) M) (j : Fin K.numComponents → ℕ) :
    q (SkeinModule.map ℂ a hf.contMDiff hfi hfo (SkeinModule.threadEach o a K
        fun i => (C (1 - (a : ℂ) ^ 2)⁻¹ * (X + C 2)) ^ j i)) ∈
      Submodule.span O {v | ∃ y : LinkedBordism ExtendedSurface.empty S,
        ConnectedSpace y.bordism.carrier ∧ v = bhmvSpace.vector θ y} := by
  refine Submodule.span_mono ?_
    (x.skeinVector_vColour_mem_span_bare hf hfi hfo hd ha hθ haO hI q hq K j)
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨_, hy, rfl⟩

end Canon

end
