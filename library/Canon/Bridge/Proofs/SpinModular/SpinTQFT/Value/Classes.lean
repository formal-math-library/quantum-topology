/-
Classes off a link with given parities on a gluing.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Parities
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Readings
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TransportedKnot
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# Classes off a link and their parities

On a gluing along a surgery link `F` with a link read off it as `R`, a class with the value one on
turns on the frames of the complement of the link has given parities about `F` and `R` exactly
when these are the linking coefficients of the class on the coordinate frame of space, and
admissible parities are those of exactly one class: the complement is covered by space off both
links, thin solid tori and a small ball.

## Main results

* `Canon.SpinModular.hasParitiesBeside_iff`
* `Canon.SpinModular.existsUnique_class_parities`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Real

namespace Canon.SpinModular

open _root_.SpinModular (HasTurnValue HasLinkingValues existsUnique_linkingValues
  exists_meridianSign existsUnique_hom_linkingValues matrixParity_frameCurve
  existsUnique_hasTurnValue_of_field existsUnique_hasTurnValue_extension
  existsUnique_hom_solidTorus existsUnique_classOn_of_pieces twoTorsionHom_intCast)
open Canon.SpinBall (PosMatrix matrixParity)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {F R : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {L : FramedLink (𝓡 3) M}
  {ι : Fin L.numComponents ≃ Fin R.numComponents}

/-- Parities about the two links, as coefficients about the components of their union. -/
def jointParities (hRF : R.IsApart F) (v : Fin F.numComponents → ZMod 2)
    (e : Fin R.numComponents → ZMod 2) : Fin (R.join F hRF).toLink.numComponents → ZMod 2 :=
  Fin.append e v

/-- The combination of parities by linking numbers with the union is the sum of those with the
two links. -/
theorem sum_linkingNumber_smul (hRF : R.IsApart F) (v : Fin F.numComponents → ZMod 2)
    (e : Fin R.numComponents → ZMod 2) {γ₀ : ℝ → E3}
    (hdis : ∀ i, AreDisjointLoops γ₀ ((R.join F hRF).toLink.curve i))
    {lk : Fin F.numComponents → ℤ} {lk' : Fin R.numComponents → ℤ}
    (hlk : ∀ j, (lk j : ℝ) = gaussLinkingIntegral γ₀ (F.curve j))
    (hlk' : ∀ j, (lk' j : ℝ) = gaussLinkingIntegral γ₀ (R.curve j)) :
    ∑ i, Canon.linkingNumber (hdis i) • jointParities hRF v e i =
      ∑ j, (lk j : ZMod 2) * v j + ∑ j, (lk' j : ZMod 2) * e j := by
  refine (Fin.sum_univ_add (fun i : Fin (R.numComponents + F.numComponents) =>
    Canon.linkingNumber (hdis i) • jointParities hRF v e i)).trans ((congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)).trans
        (add_comm _ _))
  · rw [linkingNumber_eq_of_eq_intCast _ (k := lk' j)
      ((congrArg (gaussLinkingIntegral γ₀) (SpatialFramedLink.join_curve_left hRF j)).trans
        (hlk' j).symm), zsmul_eq_mul]
    exact congrArg _ (Fin.append_left e v j)
  · rw [linkingNumber_eq_of_eq_intCast _ (k := lk j)
      ((congrArg (gaussLinkingIntegral γ₀) (SpatialFramedLink.join_curve_right hRF j)).trans
        (hlk j).symm), zsmul_eq_mul]
    exact congrArg _ (Fin.append_right e v j)

/-- A class with the value one on turns has parities about the two links exactly when they are
its linking coefficients on the coordinate frame of space. -/
theorem hasParitiesBeside_iff (g : F.toLink.IsSurgeryGluing o τ ψ σ) (hRF : R.IsApart F)
    (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t))
    {eJ : C(↥(R.join F hRF).toLink.complement, ↥(framesOver o L.imageᶜ))}
    (he : ∀ x, (eJ x).1 = g.exteriorFrame (readComplementMap hRF x))
    {s : OffClass o L.image} (hs : HasTurnValue (1 : ZMod 2) s)
    (v : Fin F.numComponents → ZMod 2) (e : Fin R.numComponents → ZMod 2) :
    HasParitiesBeside F R ψ s v e ↔ HasLinkingValues (R.join F hRF).toLink
      (s.comp (singularHomologyMap 1 eJ)) (jointParities hRF v e) := by
  let J : Link := (R.join F hRF).toLink
  let α : singularHomology 1 ↥J.complement →+ ZMod 2 := s.comp (singularHomologyMap 1 eJ)
  have key : ∀ (K : SpatialFramedLink) (i : Fin K.numComponents)
      (γ : C(Circle, ↥(framesOver o L.imageᶜ))) (d : C(Circle, ↥J.complement)),
      (∀ t, (d (Circle.exp (2 * π * t))).1 = K.curve i t) →
      K.IsFrameCurve (ψ ∘ toSphereThree) i
        ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(framesOver o L.imageᶜ), PositiveFrames o 3)).comp γ) →
      s (closedCurveClass γ) = 1 + (K.framingNumber i : ZMod 2) + α (closedCurveClass d) := by
    intro K i γ d hd hγ
    obtain ⟨A, hA, hA1⟩ :=
      matrixParity_frameCurve g K i ((readComplementMap hRF).comp d) hd _ hγ
    rw [apply_eq_parity_add g hs he (γ := γ) (d := d) (A := A) fun z => DFunLike.congr_fun hA z,
      hA1, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  have hdis : ∀ (K : SpatialFramedLink) (i : Fin K.numComponents)
      (d : C(Circle, ↥J.complement)), (∀ t, (d (Circle.exp (2 * π * t))).1 = K.curve i t) →
      ∀ l, AreDisjointLoops (K.curve i) (J.curve l) := fun K i d hd l =>
    { contDiff_left := (K.smooth i).of_le (by simp)
      contDiff_right := (J.smooth l).of_le (by simp)
      periodic_left := K.periodic i
      periodic_right := J.periodic l
      apply_ne := fun a b h => (d (Circle.exp (2 * π * a))).2
        (mem_iUnion.2 ⟨l, b, h.symm.trans (hd a).symm⟩) }
  constructor
  · intro h
    obtain ⟨T, hT⟩ := J.exists_isOpenTubeFamily
    obtain ⟨w, hw, -⟩ := existsUnique_linkingValues hT α
    suffices jointParities hRF v e = w from this ▸ hw
    funext j
    obtain ⟨ε, hε, hlk⟩ := exists_meridianSign hT j
    obtain ⟨K, i, hKi⟩ := hT.exists_meridianKnot j
    have hd : ∀ t, (hT.discCircle j (Circle.exp (2 * π * t))).1 = K.curve i t := fun t => by
      rw [hKi]
      rfl
    have hK : ∀ t, K.curve i t ∉ F.toLink.image ∧ K.curve i t ∉ R.toLink.image := fun t => by
      rw [← hd]
      exact (mem_complement_join hRF _).1 (hT.discCircle j _).2
    obtain ⟨γ₁, hγ₁⟩ := SpatialFramedLink.exists_isFrameCurve g K i fun t => (hK t).1
    obtain ⟨γ, rfl⟩ := exists_offLift (X := L.image) hγ₁ fun t => by
      rw [← hd]
      exact notMem_image_of_reading g hRF hR (hT.discCircle j _)
    have hl := hdis K i _ hd
    have e1 := h K i (fun t => (hK t).1) (fun t => (hK t).2) γ hγ₁
      (fun l => Canon.linkingNumber (hl (surgeryIndex hRF l)))
      (fun l => Canon.linkingNumber (hl (readIndex hRF l)))
      (fun l => (linkingNumber_cast _).trans
        (congrArg _ (SpatialFramedLink.join_curve_right hRF l)))
      fun l => (linkingNumber_cast _).trans
        (congrArg _ (SpatialFramedLink.join_curve_left hRF l))
    rw [key K i γ _ hd hγ₁, add_assoc (1 + (K.framingNumber i : ZMod 2)), add_right_inj,
      hw.apply_discCircle hT hlk] at e1
    replace e1 := e1.trans (sum_linkingNumber_smul hRF v e hl
      (lk := fun l => Canon.linkingNumber (hl (surgeryIndex hRF l)))
      (lk' := fun l => Canon.linkingNumber (hl (readIndex hRF l)))
      (fun l => (linkingNumber_cast _).trans
        (congrArg _ (SpatialFramedLink.join_curve_right hRF l)))
      fun l => (linkingNumber_cast _).trans
        (congrArg _ (SpatialFramedLink.join_curve_left hRF l))).symm
    rw [show ∑ l, Canon.linkingNumber (hl l) • jointParities hRF v e l =
        ε • jointParities hRF v e j from ?_] at e1
    · have := congrArg (ε • ·) e1.symm
      simp only [smul_smul, hε, one_smul] at this
      exact this
    · have hc : ∀ l, Canon.linkingNumber (hl l) =
          Canon.linkingNumber (hT.areDisjointLoops_tubeMeridian j l) := fun l => by
        simp only [Canon.linkingNumber, hKi]
      simp only [hc, hlk]
      rw [Finset.sum_eq_single j (fun l _ hl => by rw [if_neg hl, zero_smul])
        fun hj => absurd (Finset.mem_univ j) hj, if_pos rfl]
  · intro h K i hKF hKR γ hγ lk lk' hlk hlk'
    obtain ⟨d₀, hd₀⟩ := K.exists_circleMap_complement i hKF
    have hdR : ∀ z, (d₀ z).1 ∈ J.complement := fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
      refine (mem_complement_join hRF _).2 ⟨(d₀ _).2, ?_⟩
      rw [hd₀]
      exact hKR t
    let d : C(Circle, ↥J.complement) := ⟨fun z => ⟨_, hdR z⟩, by fun_prop⟩
    have hl := hdis K i d hd₀
    rw [key K i γ d hd₀ hγ, h d _ hl hd₀, sum_linkingNumber_smul hRF v e hl hlk hlk', ← add_assoc]

/-- Longitudes in tubes that avoid the link read link it as the cores do. -/
theorem gaussLinkingIntegral_longitude (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (hRF : R.IsApart F) (i : Fin F.numComponents) (j : Fin R.numComponents)
    (hav : ∀ t z u, τ i (t, z) ≠ R.curve j u) (r : ℝ) :
    gaussLinkingIntegral (fun t => τ i (t, (r : ℂ))) (R.curve j) = (loopLinking hRF j i : ℝ) := by
  have hsm : ContDiff ℝ ∞ (uncurry fun x t : ℝ => τ i (t, (x : ℂ))) :=
    (hτ.1.smooth i).comp (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  have hdis : ∀ x : ℝ, AreDisjointLoops (fun t => τ i (t, (x : ℂ))) (R.curve j) := fun x =>
    { contDiff_left := (hsm.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      contDiff_right := (R.smooth j).of_le (by simp)
      periodic_left := fun t => hτ.1.periodic i t _
      periodic_right := R.periodic j
      apply_ne := fun t u => hav t _ u }
  have key := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun (x : ℝ) t => τ i (t, (x : ℂ))) (Δ := fun _ => R.curve j)
    hsm.continuous (contDiff_deriv_snd hsm).continuous ((R.smooth j).continuous.comp continuous_snd)
    (((R.smooth j).continuous_deriv (by simp)).comp continuous_snd) hdis r 0
  rw [key, loopLinking_cast hRF j i, show (fun t => τ i (t, (((0 : ℝ)) : ℂ))) = F.curve i from
    funext fun t => by simpa using hτ.1.core i t]
  exact gaussLinkingIntegral_comm (γ := R.curve j) (δ := F.curve i)
    { contDiff_left := (R.smooth j).of_le (by simp)
      contDiff_right := (F.smooth i).of_le (by simp)
      periodic_left := R.periodic j
      periodic_right := F.periodic i
      apply_ne := fun a b h => hRF j i a b h }

/-- The complement of the link is covered by space off both links and open sets that fill up the
cover of the manifold without meeting the link. -/
theorem compl_image_eq_union {κ : Type} {P : κ → Set M}
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (hRF : R.IsApart F)
    (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t))
    (hP : ∀ a, Disjoint (P a) L.image) (hcover : ∀ x, x ∈ range g.spatial ∨ ∃ a, x ∈ P a) :
    L.imageᶜ = range (g.spatial.comp (readComplementMap hRF)) ∪ ⋃ a, P a := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset ?_ (iUnion_subset fun a =>
    (hP a).subset_compl_right))
  · rcases hcover x with ⟨q, rfl⟩ | h
    · refine .inl ⟨⟨q.1, (mem_complement_join hRF q.1).2 ⟨q.2, fun hm => hx ?_⟩⟩, rfl⟩
      obtain ⟨k, t, ht⟩ := mem_iUnion.1 hm
      show ψ (toSphereThree q.1) ∈ L.image
      rw [← ht]
      exact mem_image_of_reading hR k t
    · exact .inr (mem_iUnion.2 h)
  · rintro _ ⟨x, rfl⟩
    exact notMem_image_of_reading g hRF hR x

/-- A small ball about the added point misses a closed set without that point and the solid tori
and meets space in a punctured ball. -/
theorem exists_pointBall_avoiding (g : F.toLink.IsSurgeryGluing o τ ψ σ) {C : Set M}
    (hC : IsClosed C) (hpC : ψ SphereThree.northPole ∉ C) :
    ∃ W : Set M, IsOpen W ∧ Disjoint W C ∧
      (∀ j, Disjoint W (Link.IsSurgeryGluing.solidTorus σ j)) ∧ IsSimplyConnected W ∧
      IsSimplyConnected (range g.spatial ∩ W) ∧
      (∀ x, x ∈ range g.spatial ∨ x ∈ W ∨ ∃ j, x ∈ Link.IsSurgeryGluing.solidTorus σ j) ∧
      ∃ e : C(↥W, PositiveFrames o 3), ∀ y, PositiveFrames.foot o 3 (e y) = y.1 := by
  obtain ⟨W₀, hW₀o, hW₀d, -, -, hW₀c, e₀, he₀⟩ := g.exists_pointBall
  set p := ψ SphereThree.northPole
  have hN : SphereThree.northPole ∈ F.toLink.sphereImageᶜ := fun ⟨x, _, hx⟩ =>
    toSphereThree_ne_northPole x hx
  have hp : p ∉ range g.spatial := fun ⟨x, hx⟩ =>
    toSphereThree_ne_northPole x.1 (g.exterior_injective (F.toLink.complementMap x).2 hN hx)
  have hcov : ∀ x, x ∈ range g.spatial ∨ x = p ∨
      ∃ j, x ∈ Link.IsSurgeryGluing.solidTorus σ j := fun x => by
    rcases g.cover x with ⟨q, hq, rfl⟩ | ⟨j, t, rfl⟩
    · rcases eq_or_ne q SphereThree.northPole with rfl | hq'
      · exact .inr (.inl rfl)
      · have e := toSphereThree_ofSphereThree hq'
        exact .inl ⟨⟨ofSphereThree q, fun h => hq ⟨_, h, e⟩⟩, congrArg ψ e⟩
    · exact .inr (.inr ⟨j, _, ⟨trivial, mem_ball_self one_pos⟩, rfl⟩)
  have hpW : p ∈ W₀ := by
    rcases hW₀c p with h | h | ⟨j, ⟨t, z⟩, htz, hz⟩
    · exact absurd h hp
    · exact h
    · rcases eq_or_ne z 0 with rfl | hz0
      · exact absurd ⟨_, hN, hz.symm⟩ (g.core_notMem j t)
      · refine absurd ?_ hp
        rw [← hz]
        exact ((Set.ext_iff.1 (g.solidTorus_inter_spatial j) _).2
          ⟨(t, z), ⟨trivial, htz.2, hz0⟩, rfl⟩).1
  set c := chartAt E3 p
  have hsrc : p ∈ c.source := mem_chart_source _ _
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (c.image_mem_nhds hsrc
    (Filter.inter_mem (c.open_source.mem_nhds hsrc)
      ((hW₀o.inter hC.isOpen_compl).mem_nhds ⟨hpW, hpC⟩)))
  have htarget : ball (c p) r ⊆ c.target := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hball hy
    exact c.map_source hz.1
  set φ : E3 → M := c.symm ∘ OpenPartialHomeomorph.univBall (c p) r with hφdef
  have hb : ∀ v, OpenPartialHomeomorph.univBall (c p) r v ∈ ball (c p) r := fun v =>
    OpenPartialHomeomorph.univBall_target (c p) hr ▸
      (OpenPartialHomeomorph.univBall (c p) r).map_source (by simp)
  have hφ : Topology.IsOpenEmbedding φ := by
    have hs : ((OpenPartialHomeomorph.univBall (c p) r).trans c.symm).source = univ :=
      eq_univ_of_forall fun v => ⟨by simp, htarget (hb v)⟩
    exact OpenPartialHomeomorph.isOpenEmbedding _ hs
  have h0 : φ 0 = p := by
    show c.symm _ = p
    rw [OpenPartialHomeomorph.univBall_apply_zero, c.left_inv hsrc]
  have hφW : ∀ v, φ v ∈ W₀ ∧ φ v ∉ C := fun v => by
    obtain ⟨z, hz, he⟩ := hball (hb v)
    show c.symm _ ∈ W₀ ∧ c.symm _ ∉ C
    rw [← he, c.left_inv hz.1]
    exact hz.2
  have hinter : range g.spatial ∩ range φ = φ '' {0}ᶜ := by
    ext x
    constructor
    · rintro ⟨hx, v, rfl⟩
      exact ⟨v, fun h => hp (by rw [mem_singleton_iff] at h; rwa [h, h0] at hx), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, mem_range_self v⟩
      rcases hcov (φ v) with h | h | ⟨j, h⟩
      · exact h
      · exact absurd (hφ.injective (h.trans h0.symm)) hv
      · exact absurd h (disjoint_left.1 (hW₀d j) (hφW v).1)
  have hdim : 2 < Module.finrank ℝ E3 := by simp
  have hsub : range φ ⊆ W₀ := range_subset_iff.2 fun v => (hφW v).1
  refine ⟨range φ, hφ.isOpen_range, disjoint_left.2 fun x ⟨v, hv⟩ => hv ▸ (hφW v).2,
    fun j => (hW₀d j).mono_left hsub, ?_, ?_, fun x => ?_,
    e₀.comp (ContinuousMap.inclusion hsub), fun y => he₀ _⟩
  · rw [← image_univ, hφ.isEmbedding.isSimplyConnected_image, ← compl_empty]
    exact isSimplyConnected_compl_finite hdim finite_empty
  · rw [hinter, hφ.isEmbedding.isSimplyConnected_image]
    exact isSimplyConnected_compl_finite hdim (finite_singleton 0)
  · rcases hcov x with h | h | h
    · exact .inl h
    · exact .inr (.inl ⟨0, h0.trans h.symm⟩)
    · exact .inr (.inr h)

/-- Admissible parities extend in one way over solid tori and a ball that avoid the link. -/
theorem existsUnique_classOn_parities [T2Space M]
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (hRF : R.IsApart F)
    (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t))
    (hav : ∀ i t z, σ i (t, z) ∉ L.image) (hpole : ψ SphereThree.northPole ∉ L.image)
    {v : Fin F.numComponents → ZMod 2} {e : Fin R.numComponents → ZMod 2}
    (hv : IsAdmissibleBeside hRF v e)
    {eJ : C(↥(R.join F hRF).toLink.complement, ↥(framesOver o L.imageᶜ))}
    (he : ∀ x, (eJ x).1 = g.exteriorFrame (readComplementMap hRF x))
    (hlong : ∀ i j r, gaussLinkingIntegral (fun t => τ i (t, ((r : ℝ) : ℂ))) (R.curve j) =
      (loopLinking hRF j i : ℝ)) :
    ∃! s : OffClass o L.image, HasTurnValue (1 : ZMod 2) s ∧
      HasLinkingValues (R.join F hRF).toLink (s.comp (singularHomologyMap 1 eJ))
        (jointParities hRF v e) := by
  classical
  have hc : (1 : ZMod 2) + 1 = 0 := by decide
  let J : Link := (R.join F hRF).toLink
  have hop : Topology.IsOpenEmbedding (readComplementMap hRF) :=
    .of_continuous_injective_isOpenMap (readComplementMap hRF).continuous
      (fun x y h => Subtype.ext (congrArg (fun q : ↥F.toLink.complement => q.1) h))
      fun V hV => by
        obtain ⟨W, hW, rfl⟩ := hV
        refine ⟨W ∩ J.complement, hW.inter J.isCompact_image.isClosed.isOpen_compl, ?_⟩
        ext q
        constructor
        · rintro ⟨hqW, hqJ⟩
          exact ⟨⟨q.1, hqJ⟩, hqW, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨hx, x.2⟩
  have hemb : Topology.IsOpenEmbedding (g.spatial.comp (readComplementMap hRF)) :=
    g.isOpenEmbedding_spatial.comp hop
  set U : Set M := range (g.spatial.comp (readComplementMap hRF)) with hUdef
  let hUhom : ↥J.complement ≃ₜ ↥U := hemb.isEmbedding.toHomeomorph
  let back : C(↥U, ↥J.complement) := ⟨hUhom.symm, hUhom.symm.continuous⟩
  let eU : C(↥U, PositiveFrames o 3) := g.exteriorFrame.comp ((readComplementMap hRF).comp back)
  have heU : ∀ x, PositiveFrames.foot o 3 (eU x) = x := fun x =>
    congrArg Subtype.val (hUhom.apply_symm_apply x)
  obtain ⟨T, hT⟩ := J.exists_isOpenTubeFamily
  obtain ⟨α, hα, hαuniq⟩ := existsUnique_hom_linkingValues hT (jointParities hRF v e)
  obtain ⟨u₀, ⟨hu₀, hu₀d⟩, hu₀uniq⟩ :=
    existsUnique_hasTurnValue_of_field hc eU heU (α.comp (singularHomologyMap 1 back))
  obtain ⟨W, hWo, hWL, hWd, hWs, hWU, hcover, eW, heW⟩ :=
    exists_pointBall_avoiding g
      (show IsClosed L.image by
        rw [L.image_eq_iUnion]
        exact isClosed_iUnion_of_finite L.isClosed_range_curve) hpole
  choose η f hη hfoot hf using g.exists_solidFrame
  let P : Option (Fin F.numComponents) → Set M := fun a =>
    a.elim W (Link.IsSurgeryGluing.solidTorus σ)
  have hPo : ∀ a, IsOpen (P a) := fun a => by
    cases a
    exacts [hWo, g.isOpen_solidTorus _]
  have hPd : Pairwise fun a b => Disjoint (P a) (P b) := fun a b hab => by
    cases a <;> cases b
    exacts [absurd rfl hab, hWd _, (hWd _).symm,
      g.disjoint_solidTorus fun h => hab (congrArg some h)]
  have hPL : ∀ a, Disjoint (P a) L.image := fun a => by
    cases a with
    | none => exact hWL
    | some i => exact disjoint_left.2 fun x ⟨⟨t, z⟩, _, hx⟩ hm => hav i t z (hx ▸ hm)
  have hY : L.imageᶜ = U ∪ ⋃ a, P a :=
    compl_image_eq_union g hRF hR hPL fun x =>
      (hcover x).imp id fun h => h.elim (fun h => ⟨none, h⟩) fun ⟨j, h⟩ => ⟨some j, h⟩
  have hUP : ∀ a, U ∩ P a = range g.spatial ∩ P a := fun a =>
    Subset.antisymm (inter_subset_inter_left _ (range_subset_iff.2 fun q => ⟨_, rfl⟩))
      fun x hx => by
      refine ⟨?_, hx.2⟩
      obtain ⟨q, rfl⟩ := hx.1
      refine ⟨⟨q.1, (mem_complement_join hRF q.1).2 ⟨q.2, fun hm => ?_⟩⟩, rfl⟩
      obtain ⟨k, t, ht⟩ := mem_iUnion.1 hm
      refine disjoint_left.1 (hPL a) hx.2 ?_
      show ψ (toSphereThree q.1) ∈ L.image
      rw [← ht]
      exact mem_image_of_reading hR k t
  have hconn : ∀ a, IsPathConnected (U ∩ P a) := fun a => by
    rw [hUP]
    cases a with
    | none => exact hWU.isPathConnected
    | some i =>
      rw [inter_comm]
      exact g.isPathConnected_inter_spatial (g.isOpen_solidTorus i)
        (Link.IsSurgeryGluing.isPreconnected_solidTorus_param.image _
          (g.continuous_solid i).continuousOn)
        ⟨σ i (0, 0), _, ⟨trivial, mem_ball_self one_pos⟩, rfl⟩
  have hval : ∀ d : C(Circle, ↥U), u₀ (closedCurveClass ((_root_.Canon.fieldLift eU heU).comp d)) =
      α (closedCurveClass (back.comp d)) := fun d => by
    rw [hu₀d, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  have hpiece : ∀ a, ∃! u : singularHomology 1 ↥(framesOver o (P a)) →+ ZMod 2,
      HasTurnValue (1 : ZMod 2) u ∧ restrictHom (inter_subset_right (s := framesOver o U)) u =
        restrictHom inter_subset_left u₀ := fun a => by
    cases a with
    | none =>
      have := hWs.simplyConnectedSpace
      have : SimplyConnectedSpace ↥(U ∩ W) := by
        rw [show U ∩ W = range g.spatial ∩ W from hUP none]
        exact hWU.simplyConnectedSpace
      refine existsUnique_hasTurnValue_extension hc eW heW u₀ hu₀ ⟨0, ?_, fun β _ => ?_⟩
      · refine addMonoidHom_ext_closedCurveClass fun d => ?_
        have h0 : closedCurveClass (X := ↥(U ∩ W)) d = 0 := closedCurveClass_eq_zero d
        exact (congrArg _ h0).trans ((map_zero _).trans (((congrArg _ h0).trans (map_zero _)).symm))
      · exact addMonoidHom_ext_closedCurveClass fun d => by
          rw [closedCurveClass_eq_zero, map_zero, map_zero]
    | some i =>
      obtain ⟨Φ, hΦ⟩ := g.exists_solidTorusHomeomorph i
      obtain ⟨m, hm, -⟩ := g.exists_discBoundary i (r := 1 / 2) (by norm_num) (by norm_num)
      obtain ⟨d, A, hd, hA, hdm, hcomb⟩ :=
        g.exists_longitude hτ i (f i) (hf i) (r := 1 / 2) (by norm_num) (by norm_num) m hm
      have hmU : ∀ z, (m z).1 ∈ U ∩ P (some i) := fun z => by
        rw [hUP]
        exact ⟨⟨d z, hdm z⟩, (m z).2⟩
      have hdJ : ∀ z, (d z).1 ∈ J.complement := fun z => by
        obtain ⟨⟨x, hx⟩, -⟩ := hmU z
        rw [← g.isOpenEmbedding_spatial.injective (hx.trans (hdm z).symm)]
        exact x.2
      let m' : C(Circle, ↥(U ∩ P (some i))) := ⟨fun z => ⟨(m z).1, hmU z⟩, by fun_prop⟩
      refine existsUnique_hasTurnValue_extension hc (f i) (hfoot i) u₀ hu₀
        (existsUnique_hom_solidTorus inter_subset_right Φ (fun p => ?_) _ (r := 1 / 2)
          (by norm_num) (by norm_num) m' (fun z => ?_) ?_)
      · rw [show U ∩ Link.IsSurgeryGluing.solidTorus σ i =
            range g.spatial ∩ Link.IsSurgeryGluing.solidTorus σ i from hUP (some i),
          g.solidTorus_inter_spatial i, hΦ,
          show Link.onSolidTorus (σ i) (p.1, p.2.1) = σ i (Complex.arg p.1 / (2 * π), p.2.1)
            from rfl]
        refine ⟨?_, fun hz => mem_image_of_mem _ ⟨trivial, p.2.2, hz⟩⟩
        rintro ⟨q, ⟨-, -, hq⟩, hqe⟩ hz
        exact hq ((g.solid_eq_imp hqe).2.1.symm.trans hz)
      · refine ⟨?_, (hm z).trans ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
          norm_num
        · rw [hΦ]
          show _ = σ i (Complex.arg (((1 : Circle) : ℂ)) / (2 * π), _)
          simp
      · refine (congrArg u₀ (singularHomologyMap_closedCurveClass _ _)).trans ?_
        let dJ : C(Circle, ↥J.complement) := ⟨fun z => ⟨_, hdJ z⟩, by fun_prop⟩
        let dU : C(Circle, ↥U) := (⟨hUhom, hUhom.continuous⟩ : C(↥J.complement, ↥U)).comp dJ
        have hback : back.comp dU = dJ := ContinuousMap.ext fun z => hUhom.symm_apply_apply (dJ z)
        refine (hu₀.apply_closedCurveClass hc eU heU _ dU A fun z => ?_).trans ?_
        · show (f i) (m z) = PositiveFrames.combine (A z)
            (g.exteriorFrame (readComplementMap hRF ((back.comp dU) z)))
          rw [hback]
          exact DFunLike.congr_fun hcomb z
        · have hsm : ContDiff ℝ 1 fun t => τ i (t, ((1 / 2 : ℝ) : ℂ)) :=
            ((hτ.1.smooth i).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
          have hdis : ∀ l, AreDisjointLoops (fun t => τ i (t, ((1 / 2 : ℝ) : ℂ))) (J.curve l) :=
            fun l =>
            { contDiff_left := hsm
              contDiff_right := (J.smooth l).of_le (by simp)
              periodic_left := fun t => hτ.1.periodic i t _
              periodic_right := J.periodic l
              apply_ne := fun a b h => (dJ (Circle.exp (2 * π * a))).2
                (mem_iUnion.2 ⟨l, b, h.symm.trans (hd a).symm⟩) }
          have hlF : ∀ l, (F.linkingMatrix i l : ℝ) =
              gaussLinkingIntegral (fun t => τ i (t, ((1 / 2 : ℝ) : ℂ))) (F.curve l) := fun l => by
            have hd' : AreDisjointLoops (fun t => τ i (t, ((1 / 2 : ℝ) : ℂ))) (F.curve l) :=
              { contDiff_left := hsm
                contDiff_right := (F.smooth l).of_le (by simp)
                periodic_left := fun t => hτ.1.periodic i t _
                periodic_right := F.periodic l
                apply_ne := fun a b h => (by norm_num : (1 / 2 : ℝ) ≠ 0) (Complex.ofReal_eq_zero.1
                  (hτ.1.eq_imp i l _ _ (h.trans (hτ.1.core l b).symm)).2.1) }
            rw [← SpatialFramedLink.linkingNumber_longitude_of_pos hτ i l (by norm_num) hd'.symm,
              linkingNumber_comm hd', linkingNumber_cast]
          rw [hval, hback, hA, hα dJ _ hdis hd,
            sum_linkingNumber_smul hRF v e hdis hlF fun j => (hlong i j _).symm,
            twoTorsionHom_intCast, zsmul_one, ← add_assoc]
          exact hv i
  obtain ⟨s, ⟨hs, hsu⟩, huniq⟩ :=
    existsUnique_classOn_of_pieces (hemb.isOpen_range) hPo hPd hY eU heU hconn u₀ hu₀ hpiece
  have hrest : ∀ (t : OffClass o L.image) (d : C(Circle, ↥J.complement)),
      restrictHom (show framesOver o U ⊆ framesOver o L.imageᶜ from
        preimage_mono (hY ▸ subset_union_left)) t
        (closedCurveClass ((_root_.Canon.fieldLift eU heU).comp
          ((⟨hUhom, hUhom.continuous⟩ : C(↥J.complement, ↥U)).comp d))) =
        t.comp (singularHomologyMap 1 eJ) (closedCurveClass d) := fun t d => by
    rw [restrictHom_closedCurveClass, AddMonoidHom.comp_apply,
      singularHomologyMap_closedCurveClass]
    refine congrArg (fun d => t (closedCurveClass d)) (ContinuousMap.ext fun z => Subtype.ext ?_)
    refine Eq.trans ?_ (he (d z)).symm
    exact congrArg g.exteriorFrame (congrArg (readComplementMap hRF)
      (hUhom.symm_apply_apply (d z)))
  refine ⟨s, ⟨hs, ?_⟩, fun t ht => huniq t ⟨ht.1, ?_⟩⟩
  · suffices s.comp (singularHomologyMap 1 eJ) = α by rwa [this]
    refine addMonoidHom_ext_closedCurveClass fun d => ?_
    rw [← hrest, hsu, hval]
    exact congrArg (fun d => α (closedCurveClass d))
      (ContinuousMap.ext fun z => hUhom.symm_apply_apply (d z))
  · refine hu₀uniq _ ⟨ht.1.restrictHom _, fun d => ?_⟩
    obtain ⟨d, rfl⟩ :
        ∃ d', (⟨hUhom, hUhom.continuous⟩ : C(↥J.complement, ↥U)).comp d' = d :=
      ⟨back.comp d, ContinuousMap.ext fun z => hUhom.apply_symm_apply (d z)⟩
    rw [hrest, hαuniq _ ht.2, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    exact congrArg (fun d => α (closedCurveClass d))
      (ContinuousMap.ext fun z => (hUhom.symm_apply_apply (d z)).symm)

/-- **Admissible parities are those of exactly one class off the link.** -/
theorem existsUnique_class_parities [T2Space M]
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (hRF : R.IsApart F)
    (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t))
    {v : Fin F.numComponents → ZMod 2} {e : Fin R.numComponents → ZMod 2}
    (hv : IsAdmissibleBeside hRF v e) :
    ∃! s : OffClass o L.image, HasTurnValue (1 : ZMod 2) s ∧ HasParitiesBeside F R ψ s v e := by
  have hclosed : IsClosed L.image := by
    rw [L.image_eq_iUnion]
    exact isClosed_iUnion_of_finite L.isClosed_range_curve
  have hoffF : ∀ c t, R.curve c t ∉ F.toLink.image := fun c t hm => by
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
    exact hRF c l t u hu.symm
  have hLs : ∀ x ∈ L.image, ∃ q : ↥F.toLink.complement, q.1 ∈ R.toLink.image ∧
      g.spatial q = x := fun x hx => by
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact ⟨⟨_, hoffF (ι j) t⟩, mem_iUnion.2 ⟨ι j, t, rfl⟩, by rw [hR]; rfl⟩
  have hcore : ∀ i t, σ i (t, 0) ∉ L.image := fun i t hm => by
    obtain ⟨q, -, hq⟩ := hLs _ hm
    exact g.core_notMem i t ⟨_, (F.toLink.complementMap q).2, hq⟩
  have hpole : ψ SphereThree.northPole ∉ L.image := fun hm => by
    obtain ⟨q, -, hq⟩ := hLs _ hm
    exact toSphereThree_ne_northPole q.1 (g.exterior_injective (F.toLink.complementMap q).2
      (fun ⟨x, _, hx⟩ => toSphereThree_ne_northPole x hx) hq)
  choose δ hδ hδav using fun i =>
    exists_radius_notMem (g.continuous_solid i) (g.solid_periodic i) hclosed (hcore i)
  choose δ' hδ' hδav' using fun i => hτ.1.exists_thin i R.toLink.isCompact_image.isClosed
    fun t hm => by
      obtain ⟨c, u, hu⟩ := mem_iUnion.1 hm
      exact hRF c i u t hu
  have hmin : ∀ i, 0 < min (δ i) (δ' i) := fun i => lt_min (hδ i) (hδ' i)
  obtain ⟨eJ, he⟩ := exists_offField g hRF hR
  have h := existsUnique_classOn_parities (hτ.shrink hmin) (g.shrink hmin) hRF hR
    (fun i t z => hδav i t _ ((norm_squeeze_lt (hmin i) z).trans_le (min_le_left _ _))) hpole hv he
    (fun i j r => gaussLinkingIntegral_longitude (hτ.shrink hmin) hRF i j
      (fun t z u hu => hδav' i t _ ((norm_squeeze_lt (hmin i) z).trans_le (min_le_right _ _))
        (mem_iUnion.2 ⟨j, u, hu.symm⟩)) r)
  obtain ⟨s, ⟨hs, hsv⟩, huniq⟩ := h
  exact ⟨s, ⟨hs, (hasParitiesBeside_iff g hRF hR he hs v e).2 hsv⟩,
    fun t ht => huniq t ⟨ht.1, (hasParitiesBeside_iff g hRF hR he ht.1 v e).1 ht.2⟩⟩

end Canon.SpinModular

end
