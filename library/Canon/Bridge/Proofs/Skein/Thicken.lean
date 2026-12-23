/-
The class of annuli obtained by thickening a link with a framing field.
-/
import Canon.Bridge.Proofs.Skein.Reindex
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Thickening links along their framings

The other part of the library's framed links are curves with a vector field that is nowhere tangent to them,
ours are sets swept out by embedded annuli.  A link in the interior is thickened along its field
to a germ of bands; the class of the annuli does not depend on the germ and is unchanged along
smooth families of links, and every class arises in this way when there is no boundary.

## Main definitions and results

* `Skein.OtherBridge.IsGermOf`, `Skein.OtherBridge.exists_isGermOf`: germs along a link.
* `Skein.OtherBridge.linkClass`: the class, with `Skein.OtherBridge.linkClass_eq_germClass`.
* `Skein.OtherBridge.linkClass_eq_of_family`, `Skein.OtherBridge.linkClass_eq_of_isIsotopic`:
  invariance under isotopy.
* `Skein.OtherBridge.exists_isGermOf_of_isBandGerm`, `Skein.OtherBridge.exists_linkClass_eq`:
  every germ, hence every class, comes from a link.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A germ along a link: its cores and widths are the curves and the framing vectors. -/
def IsGermOf (L : Canon.FramedLink I M) (b : Fin L.numComponents → ℝ × ℝ → M) : Prop :=
  IsBandGerm I b ∧ ∀ i t,
    tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = L.band i t

/-- The framing vector of a link, in the model space. -/
def framingVec (L : Canon.FramedLink I M) (j : Fin L.numComponents) (t : ℝ) : E :=
  (L.band j t).2

/-- The link does not meet the boundary. -/
def IsInterior (L : Canon.FramedLink I M) : Prop :=
  ∀ x ∈ L.image, I.IsInteriorPoint x

omit [IsManifold I ∞ M] in
/-- The width of a germ has the period of the germ. -/
theorem coreWidth_add_one {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) (i : Fin n)
    (s : ℝ) : coreWidth (I := I) b i (s + 1) = coreWidth (I := I) b i s := by
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + 1, p.2)
  have hT : HasFDerivAt T (ContinuousLinearMap.id ℝ (ℝ × ℝ)) ((s, 0) : ℝ × ℝ) := by
    refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := (s, (0 : ℝ)))).add_const 1).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, (0 : ℝ)))) |>.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    simp
  have h := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i) (T (s, 0)) from
    (hb.1 i).mdifferentiableAt (by simp)).hasMFDerivAt.comp ((s, 0) : ℝ × ℝ)
      hT.hasMFDerivAt).mfderiv
  rw [show b i ∘ T = b i from funext fun p => hb.2.1 i p.1 p.2] at h
  exact (DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ))).symm

omit [IsManifold I ∞ M] in
/-- The framed point of a germ at a core parameter. -/
theorem tangentMap_core_eq_iff {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n) (s : ℝ)
    (p : TangentBundle I M) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(s, 0), ((0 : ℝ), (1 : ℝ))⟩ = p ↔
      b i (s, 0) = p.proj ∧ coreWidth (I := I) b i s = (p.2 : E) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Bundle.TotalSpace.ext h1 (heq_of_eq h2)

/-- The cores of a germ along a link are its curves. -/
theorem IsGermOf.core {L : Canon.FramedLink I M} {b : Fin L.numComponents → ℝ × ℝ → M}
    (hb : IsGermOf L b) (i : Fin L.numComponents) (s : ℝ) : b i (s, 0) = L.curve i s :=
  ((tangentMap_core_eq_iff b i s _).1 (hb.2 i s)).1

/-- The widths of a germ along a link are its framing vectors. -/
theorem IsGermOf.width {L : Canon.FramedLink I M} {b : Fin L.numComponents → ℝ × ℝ → M}
    (hb : IsGermOf L b) (i : Fin L.numComponents) (s : ℝ) :
    coreWidth (I := I) b i s = framingVec L i s :=
  ((tangentMap_core_eq_iff b i s _).1 (hb.2 i s)).2

variable [T2Space M] [FiniteDimensional ℝ E]

/-- **Germs along a family of links.**  A smooth family of links in the interior is followed by a
smooth family of germs whose framed core points are those of the links. -/
theorem exists_germ_family {n : ℕ} (Φ : Fin n → ℝ × ℝ → TangentBundle I M)
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hband : ∀ v ∈ Icc (0 : ℝ) 1, Canon.IsFramedLinkBand fun i t => Φ i (v, t))
    (hint : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, I.IsInteriorPoint (Φ i (v, t)).proj) :
    ∃ B : ℝ → Fin n → ℝ × ℝ → M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2) ∧
      ∀ u, IsBandGerm I (B u) ∧ ∀ i t,
        tangentMap 𝓘(ℝ, ℝ × ℝ) I (B u i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ =
          Φ i (Real.smoothTransition u, t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ i => i.elim0, fun i => i.elim0, fun u => ⟨⟨fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩⟩
  have : Nonempty M := ⟨(Φ ⟨0, hn⟩ (0, 0)).proj⟩
  have hproj : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p => (Φ i p).proj := fun i =>
    (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp (hΦ i)
  set K : Set M := ⋃ i, (fun p => (Φ i p).proj) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) with hKdef
  have hK : IsCompact K :=
    isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image (hproj i).continuous
  have hKint : ∀ y ∈ K, I.IsInteriorPoint y := by
    intro y hy
    obtain ⟨i, ⟨v, t⟩, ⟨hv, -⟩, rfl⟩ := mem_iUnion.1 hy
    exact hint i v hv t
  have hmemK : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, (Φ i (v, t)).proj ∈ K := by
    intro i v hv t
    refine mem_iUnion.2 ⟨i, (v, Int.fract t), ⟨hv, Int.fract_nonneg t,
      (Int.fract_lt_one t).le⟩, ?_⟩
    have h := ((hband v hv).periodic i).sub_int_mul_eq (x := t) ⌊t⌋
    simp only [mul_one, Int.self_sub_floor] at h
    exact congrArg Bundle.TotalSpace.proj h
  obtain ⟨N, j, π, W, U, hj, hU, hKU, hW, hjW, -, -, hπ, hπj⟩ :=
    exists_embedding_retraction hK hKint
  let g : Fin n → ℝ × ℝ → Fin N → E × ℝ := fun i p =>
    (tangentMap I 𝓘(ℝ, Fin N → E × ℝ) j (Φ i p)).2
  let c : Fin n → ℝ × ℝ → Fin N → E × ℝ := fun i p => j (Φ i p).proj
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    ((contMDiff_snd_tangentBundle_modelSpace (Fin N → E × ℝ) 𝓘(ℝ, Fin N → E × ℝ)).comp
      ((hj.contMDiff_tangentMap (by simp)).comp (hΦ i))).contDiff
  have hc : ∀ i, ContDiff ℝ ∞ (c i) := fun i => (hj.comp (hproj i)).contDiff
  let G : Fin n → ℝ × ℝ × ℝ → Fin N → E × ℝ := fun i p =>
    c i (p.1, p.2.1) + p.2.2 • g i (p.1, p.2.1)
  have hper : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ s a, G i (v, s + 1, a) = G i (v, s, a) := by
    intro i v hv s a
    have h : Φ i (v, s + 1) = Φ i (v, s) := (hband v hv).periodic i s
    have h1 : c i (v, s + 1) = c i (v, s) := congrArg (fun p : TangentBundle I M => j p.proj) h
    have h2 : g i (v, s + 1) = g i (v, s) := congrArg (fun p : TangentBundle I M =>
      ((tangentMap I 𝓘(ℝ, Fin N → E × ℝ) j p).2 : Fin N → E × ℝ)) h
    simp only [G, h1, h2]
  have hGsm : ∀ i, ContDiff ℝ ∞ (G i) := by
    intro i
    have := hc i
    have := hg i
    fun_prop
  obtain ⟨δ, hδ, B, -, -, hBsm, hBsm1, hBper, hBcore, hBd⟩ := exists_retracted_family hj hU hW hπ
    hjW hπj G hGsm hper (fun v i s => (Φ i (v, s)).proj)
    (fun i v hv s => ⟨hKU (hmemK i v hv s), by simp [G, c]⟩)
  refine ⟨B, hBsm, fun u => ?_⟩
  set v := Real.smoothTransition u with hv
  have hvI : v ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  -- the velocity and the framing at each core point
  have hD : ∀ i t, coreVel (I := I) (B u) i t =
        (Canon.curveVelocity I (fun r => (Φ i (v, r)).proj) t : E) ∧
      coreWidth (I := I) (B u) i t = ((Φ i (v, t)).2 : E) := by
    intro i t
    let J : E →L[ℝ] (Fin N → E × ℝ) := mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j (Φ i (v, t)).proj
    let vel : E := Canon.curveVelocity I (fun r => (Φ i (v, r)).proj) t
    let w : E := (Φ i (v, t)).2
    let A : ℝ × ℝ →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight vel +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
    let γ : ℝ → M := fun r => (Φ i (v, r)).proj
    have hγ : ContMDiff 𝓘(ℝ) I ∞ γ :=
      (hproj i).comp (f := fun r : ℝ => (v, r)) (ContDiff.contMDiff (by fun_prop))
    have hjγ : HasDerivAt (fun r => c i (v, r)) (J vel) t := by
      let Dγ : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I γ t
      have hm : HasFDerivAt (j ∘ γ) (J.comp Dγ) t :=
        ((hj.mdifferentiableAt (x := γ t) (by simp)).hasMFDerivAt.comp t
          (hγ.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
      exact hm.hasDerivAt
    have hgd : DifferentiableAt ℝ (fun q : ℝ × ℝ => g i (v, q.1)) (t, 0) := by
      have := hg i
      exact (ContDiff.differentiable (n := ∞) (by fun_prop) (by simp)).differentiableAt
    have hfd : HasFDerivAt (fun q : ℝ × ℝ => G i (v, q)) (J.comp A) (t, 0) := by
      refine ((hjγ.hasFDerivAt.comp ((t, 0) : ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ)
        (p := (t, (0 : ℝ))))).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := (t, (0 : ℝ)))).smul
          hgd.hasFDerivAt)).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨x, y⟩
      show x • J vel + ((0 : ℝ) • fderiv ℝ (fun q : ℝ × ℝ => g i (v, q.1)) (t, 0) (x, y) +
        y • J w) = J (x • vel + y • w)
      rw [map_add, map_smul, map_smul, zero_smul, zero_add]
    have hA := hBd u i t A (J.comp A) (fun _ => rfl) hfd
    refine ⟨(hA ((1 : ℝ), (0 : ℝ))).trans ?_, (hA ((0 : ℝ), (1 : ℝ))).trans ?_⟩
    · show (1 : ℝ) • vel + (0 : ℝ) • w = vel
      simp
    · show (0 : ℝ) • vel + (1 : ℝ) • w = w
      simp
  refine ⟨isBandGerm_of_linearIndependent (hBsm1 u) (hBper u) (fun i t => ?_)
    (fun i i' s s' h => ?_) (fun i s => ?_), fun i t => ?_⟩
  · rw [(hD i t).1, (hD i t).2]
    exact (hband v hvI).independent i t
  · rw [hBcore, hBcore] at h
    exact (hband v hvI).injective i i' s s' h
  · rw [hBcore]
    exact hint i v hvI s
  · exact (tangentMap_core_eq_iff _ i t _).2 ⟨hBcore u i t, (hD i t).2⟩

/-- A link in the interior has a germ along it. -/
theorem exists_isGermOf {L : Canon.FramedLink I M} (hL : IsInterior L) : ∃ b, IsGermOf L b := by
  obtain ⟨B, -, hB⟩ := exists_germ_family (fun i p => L.band i p.2)
    (fun i => (L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff)
    (fun _ _ => L.isFramedLinkBand) (fun i _ _ t => hL _ (L.proj_band_mem_image i t))
  exact ⟨B 0, hB 0⟩

open scoped Classical in
/-- The class of the annuli obtained by thickening a link along its framing; the empty class for
a link which meets the boundary. -/
def linkClass (L : Canon.FramedLink I M) : LinkClass I M :=
  if h : IsInterior L then germClass (exists_isGermOf h).choose
  else Quotient.mk (FramedLink.isotopySetoid I M) ∅

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- A link with a germ along it is in the interior. -/
theorem IsGermOf.isInterior {L : Canon.FramedLink I M} {b : Fin L.numComponents → ℝ × ℝ → M}
    (hb : IsGermOf L b) : IsInterior L := by
  intro x hx
  obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
  show I.IsInteriorPoint (L.curve i t)
  rw [← hb.core]
  exact hb.1.2.2.2.2 i t

/-- **The class of a link** is that of any germ along it. -/
theorem linkClass_eq_germClass {L : Canon.FramedLink I M} {b : Fin L.numComponents → ℝ × ℝ → M}
    (hb : IsGermOf L b) : linkClass L = germClass b := by
  refine (dif_pos hb.isInterior).trans ?_
  have hc := (exists_isGermOf hb.isInterior).choose_spec
  exact germClass_eq_of_core_eq hc.1 hb.1 (fun i s => (hc.core i s).trans (hb.core i s).symm)
    fun i s => (hc.width i s).trans (hb.width i s).symm

/-- **Invariance along a family.**  Links joined by a smooth family of links in the interior, up
to numbering and directions, have the same class. -/
theorem linkClass_eq_of_family {L L' : Canon.FramedLink I M}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (r : Fin L.numComponents → Bool)
    (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, Canon.IsFramedLinkBand fun i t => Φ i (u, t))
    (hint : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, I.IsInteriorPoint (Φ i (u, t)).proj)
    (h0 : ∀ i t, Φ i (0, t) = L.band i t)
    (h1 : ∀ i t, Φ i (1, t) = L'.band (e i) (if r i then -t else t)) :
    linkClass L = linkClass L' := by
  obtain ⟨B, hB, hBg⟩ := exists_germ_family Φ hs hband hint
  have hB0 : IsGermOf L (B 0) := ⟨(hBg 0).1, fun i t => by
    rw [(hBg 0).2, Real.smoothTransition.zero, h0]⟩
  have hd : ∀ j t, L'.band j t =
      Φ (e.symm j) (1, runSign (r (e.symm j)) * t) := by
    intro j t
    rw [h1, ← runSign_mul, ← mul_assoc, runSign_mul_self, one_mul, e.apply_symm_apply]
  have hint' : IsInterior L' := by
    intro x hx
    obtain ⟨j, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    rw [hd]
    exact hint _ 1 (right_mem_Icc.2 zero_le_one) _
  obtain ⟨b', hb'⟩ := exists_isGermOf hint'
  rw [linkClass_eq_germClass hB0, linkClass_eq_germClass hb', ← germClass_reindexGerm e r hb'.1,
    germClass_eq_of_family hB fun u _ => (hBg u).1]
  have key : ∀ i t, B 1 i (t, 0) = reindexGerm e r b' i (t, 0) ∧
      coreWidth (I := I) (B 1) i t = coreWidth (I := I) (reindexGerm e r b') i t := by
    intro i t
    have hp := (tangentMap_core_eq_iff (B 1 : _) i t _).1
      (((hBg 1).2 i t).trans (by rw [Real.smoothTransition.one, h1, ← runSign_mul]))
    refine ⟨hp.1.trans (hb'.core _ _).symm, ?_⟩
    rw [coreWidth_reindexGerm e r i (hb'.1.1 (e i)), hb'.width]
    exact hp.2
  exact germClass_eq_of_core_eq (hBg 1).1 (isBandGerm_reindexGerm e r hb'.1)
    (fun i s => (key i s).1) fun i s => (key i s).2

/-- **Isotopy invariance** in a manifold without boundary. -/
theorem linkClass_eq_of_isIsotopic [BoundarylessManifold I M] {L L' : Canon.FramedLink I M}
    (h : L.IsIsotopic L') : linkClass L = linkClass L' := by
  induction h with
  | rel x y hxy =>
    obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := hxy
    exact linkClass_eq_of_family e r Φ hs (fun u _ => hb u)
      (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) h0 h1
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- Every germ is the germ along a link. -/
theorem exists_isGermOf_of_isBandGerm {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) :
    ∃ (h : Canon.IsFramedLinkBand fun (i : Fin n) (t : ℝ) =>
      tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩),
      IsGermOf ⟨n, _, h⟩ b := by
  refine ⟨⟨fun i => ?_, fun i t => ?_, fun i j s t h => hb.2.2.2.1 i j s t h, fun i t => ?_⟩,
    hb, fun i t => rfl⟩
  · have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun t : ℝ =>
        (⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := by
      have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun p : ℝ × ℝ =>
          (⟨p, ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
        contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
      exact h2.comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (ContDiff.contMDiff (by fun_prop))
    exact ((hb.1 i).contMDiff_tangentMap (by simp)).comp h1
  · refine (tangentMap_core_eq_iff b i (t + 1) _).2 ⟨hb.2.1 i t 0, ?_⟩
    show coreWidth (I := I) b i (t + 1) = coreWidth (I := I) b i t
    exact coreWidth_add_one hb i t
  · have := linearIndependent_core hb i t
    rw [coreVel_eq_curveVelocity i (hb.1 i) t] at this
    exact this

/-- Every class is the class of a link when there is no boundary. -/
theorem exists_linkClass_eq [BoundarylessManifold I M] (c : LinkClass I M) :
    ∃ L : Canon.FramedLink I M, linkClass L = c := by
  induction c using Quotient.inductionOn with
  | h K =>
    obtain ⟨n, b, hb, hK⟩ := K.exists_bands
    obtain ⟨h, hg⟩ := exists_isGermOf_of_isBandGerm hb.isBandGerm
    exact ⟨_, (linkClass_eq_germClass hg).trans (germClass_eq_of_isBandFamily hb K hK)⟩

end Skein.OtherBridge
