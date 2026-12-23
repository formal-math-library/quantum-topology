/-
Automorphisms of the fundamental group of a closed surface realised by diffeomorphisms which fix
a disc pointwise.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inducing
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Orientation
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.Push
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.Surface.MapOfEqConj
import Canon.Lemmas.Surface.PointPush.Exists
import Canon.Lemmas.Surface.TypeCompact
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Realisation by diffeomorphisms which fix a disc

Let `X` be a closed oriented surface of positive genus and `e` a smoothly embedded plane.  An
automorphism of the fundamental group at `e 0` which is a product of commutators of automorphisms
is induced by an orientation-preserving diffeomorphism which is the identity near the disc
`e '' closedBall 0 1`.

Route: by the theorem of Dehn, Nielsen and Baer every automorphism is induced, up to conjugation,
by a homeomorphism; a commutator of homeomorphisms preserves orientation, so it is isotopic to an
orientation-preserving diffeomorphism; point pushes remove the displacement of the base point and
the conjugation; pushes supported in the embedded plane straighten the disc.

## Main results

* `Surface.exists_diffeoGroup_eqOn_disc_of_fixed`: straightening a disc about a fixed point.
* `Surface.IsOfType.exists_diffeoGroup_eqOn_disc_map_eq`: the realisation.
-/

open Set Filter Metric Module Function
open scoped Manifold ContDiff Topology unitInterval
open FundamentalGroup

namespace Surface

section Orientation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

/-- A homeomorphism which carries an orientation to the opposite one carries that one back. -/
private theorem homeomorphPreserves_neg_self {o : Manifold.Orientation (𝓡 2) X} {h : X ≃ₜ X}
    (hh : o.HomeomorphPreserves (-o) h) : (-o).HomeomorphPreserves o h := by
  rw [Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart] at hh ⊢
  intro x hx
  obtain ⟨A, U, G, hA, hrest⟩ := hh x hx
  exact ⟨A, U, G, (Manifold.Orientation.reindex_map_neg A.finrank_eq A (o.toFun x)).trans
    ((congrArg Neg.neg hA).trans (neg_neg (o.toFun (h x)))), hrest⟩

variable [ConnectedSpace X] (o : Manifold.Orientation (𝓡 2) X)

/-- Among homeomorphisms of a connected oriented surface the orientation-preserving ones have
index at most two: a product preserves orientation exactly when both or none of the factors
do. -/
private theorem mul_mem_homeoGroup_iff (f g : X ≃ₜ X) :
    f * g ∈ homeoGroup o (∅ : Set X) ↔
      (f ∈ homeoGroup o (∅ : Set X) ↔ g ∈ homeoGroup o (∅ : Set X)) := by
  by_cases hg : g ∈ homeoGroup o (∅ : Set X)
  · simp only [hg, iff_true]
    exact Subgroup.mul_mem_cancel_right _ hg
  · simp only [hg, iff_false]
    constructor
    · exact fun h hf => hg ((Subgroup.mul_mem_cancel_left _ hf).1 h)
    · intro hf
      have hg' := (o.homeomorphPreserves_or_neg o g).resolve_left
        fun h => hg (mem_homeoGroup_empty h)
      have hf' := (o.homeomorphPreserves_or_neg o f).resolve_left
        fun h => hf (mem_homeoGroup_empty h)
      have hfn := homeomorphPreserves_neg_self hf'
      exact mem_homeoGroup_empty
        (hg'.trans_of_isInteriorPoint hfn fun _ _ => BoundarylessManifold.isInteriorPoint)

/-- A commutator of homeomorphisms of a connected oriented surface preserves orientation. -/
private theorem commutator_mem_homeoGroup (f g : X ≃ₜ X) :
    f * g * f⁻¹ * g⁻¹ ∈ homeoGroup o (∅ : Set X) := by
  simp only [mul_mem_homeoGroup_iff, inv_mem_iff]
  tauto

end Orientation

section Conjugation

variable {G : Type*} [Group G]

private theorem conj_map_conj (ψ : MulAut G) (b c y : G) :
    MulAut.conj b (ψ (MulAut.conj c y)) = MulAut.conj (b * ψ c) (ψ y) := by
  simp [mul_assoc]

private theorem eq_conj_inv_of_conj_map_eq (ψ : MulAut G) {a b y : G}
    (h : MulAut.conj b (ψ y) = a) : y = MulAut.conj (ψ⁻¹ b⁻¹) (ψ⁻¹ a) := by
  subst h
  simp [mul_assoc]

private theorem conj_inv_conj (b y : G) : MulAut.conj b⁻¹ (MulAut.conj b y) = y := by
  simp [mul_assoc]

private theorem eq_conj_of_conj_eq {b c y z : G} (h : MulAut.conj b z = c * y * c⁻¹) :
    y = MulAut.conj (c⁻¹ * b) z := by
  rw [map_mul, MulAut.mul_apply, h]
  simp [mul_assoc]

end Conjugation

section BasePoint

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- Products of homeomorphisms fixing the base point induce composites. -/
private theorem mapOfEq_mul {f g : X ≃ₜ X} (hf : f x = x) (hg : g x = x) (hfg : (f * g) x = x)
    (a : FundamentalGroup X x) :
    mapOfEq ((f * g : X ≃ₜ X) : C(X, X)) hfg a =
      mapOfEq (f : C(X, X)) hf (mapOfEq (g : C(X, X)) hg a) :=
  (DFunLike.congr_fun (mapOfEq_comp (g : C(X, X)) (f : C(X, X)) hg hf
    (show f (g x) = x by rw [hg, hf])) a).symm

/-- A map homotopic to the identity induces the change of base point along the track of the base
point. -/
private theorem mapOfEq_eq_mulEquivOfPath_track {g : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy g) {y : X} (hg : g x = y) (p : Path x y)
    (hp : ∀ t, p t = H (t, x)) (a : FundamentalGroup X x) :
    mapOfEq g hg a = fundamentalGroupMulEquivOfPath p a := by
  subst hg
  obtain rfl : p = H.evalAt x := Path.ext (funext hp)
  rw [mapOfEq_rfl_apply, map_eq_mulEquivOfPath_evalAt H x a]
  exact congrArg (fundamentalGroupMulEquivOfPath (H.evalAt x)) (map_id_apply x a)

/-- A map homotopic to the identity which fixes the base point induces the conjugation by the
track of the base point. -/
private theorem mapOfEq_eq_conj_of_track {g : C(X, X)} (H : (ContinuousMap.id X).Homotopy g)
    (hg : g x = x) (p : Path x x) (hp : ∀ t, p t = H (t, x)) (a : FundamentalGroup X x) :
    mapOfEq g hg a = MulAut.conj (fromPath (Path.Homotopic.Quotient.mk p)) a :=
  (mapOfEq_eq_mulEquivOfPath_track H hg p hp a).trans (fundamentalGroupMulEquivOfPath_loop p a)

end BasePoint

section Realisation

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {g : ℕ} {x : X}

/-- A product of commutators of automorphisms of the fundamental group is induced, up to
conjugation, by an orientation-preserving homeomorphism. -/
private theorem exists_homeoGroup_map_eq_conj [ConnectedSpace X]
    (o : Manifold.Orientation (𝓡 2) X) (hX : IsOfType X g 0 0) (hg : 1 ≤ g)
    {φ : MulAut (FundamentalGroup X x)} (hφ : φ ∈ commutator (MulAut (FundamentalGroup X x))) :
    ∃ f ∈ homeoGroup o (∅ : Set X), ∃ (hfx : f x = x) (b : FundamentalGroup X x),
      ∀ a, mapOfEq (f : C(X, X)) hfx a = MulAut.conj b (φ a) := by
  let R : MulAut (FundamentalGroup X x) → (X ≃ₜ X) → Prop := fun ψ f =>
    ∃ (hfx : f x = x) (b : FundamentalGroup X x),
      ∀ a, mapOfEq (f : C(X, X)) hfx a = MulAut.conj b (ψ a)
  have hmul : ∀ ψ χ f k, R ψ f → R χ k → R (ψ * χ) (f * k) := by
    rintro ψ χ f k ⟨hf, b, hb⟩ ⟨hk, c, hc⟩
    refine ⟨show f (k x) = x by rw [hk, hf], b * ψ c, fun a => ?_⟩
    refine (mapOfEq_mul hf hk _ a).trans ?_
    rw [hc, hb]
    exact conj_map_conj ψ b c (χ a)
  have hinv : ∀ ψ f, R ψ f → R ψ⁻¹ f⁻¹ := by
    rintro ψ f ⟨hf, b, hb⟩
    have hf' : f⁻¹ x = x := (congrArg f.symm hf).symm.trans (f.symm_apply_apply x)
    refine ⟨hf', ψ⁻¹ b⁻¹, fun a => ?_⟩
    have h1 : mapOfEq (f : C(X, X)) hf (mapOfEq ((f⁻¹ : X ≃ₜ X) : C(X, X)) hf' a) = a := by
      have he : ((f : C(X, X)).comp ((f⁻¹ : X ≃ₜ X) : C(X, X))) = ContinuousMap.id X :=
        ContinuousMap.ext f.apply_symm_apply
      refine (DFunLike.congr_fun (mapOfEq_comp _ _ hf' hf (show f (f⁻¹ x) = x by rw [hf', hf]))
        a).trans ?_
      simp only [he]
      exact Surface.MapOfEq.mapOfEq_id a
    rw [hb] at h1
    exact eq_conj_inv_of_conj_map_eq ψ h1
  let S : Subgroup (MulAut (FundamentalGroup X x)) :=
    { carrier := {ψ | ∃ f ∈ homeoGroup o (∅ : Set X), R ψ f}
      one_mem' := ⟨1, one_mem _, rfl, 1, fun a => by
        refine (Surface.MapOfEq.mapOfEq_id a).trans ?_
        rw [map_one]
        rfl⟩
      mul_mem' := by
        rintro ψ χ ⟨f, hf, hfR⟩ ⟨k, hk, hkR⟩
        exact ⟨f * k, mul_mem hf hk, hmul ψ χ f k hfR hkR⟩
      inv_mem' := by
        rintro ψ ⟨f, hf, hfR⟩
        exact ⟨f⁻¹, inv_mem hf, hinv ψ f hfR⟩ }
  have hle : commutator (MulAut (FundamentalGroup X x)) ≤ S := by
    rw [commutator_def, Subgroup.commutator_le]
    intro ψ _ χ _
    obtain ⟨f, hf⟩ := hX.exists_homeomorph_map_eq_conj hg ψ
    obtain ⟨k, hk⟩ := hX.exists_homeomorph_map_eq_conj hg χ
    exact ⟨_, commutator_mem_homeoGroup o f k,
      hmul _ _ _ _ (hmul _ _ _ _ (hmul ψ χ f k hf hk) (hinv ψ f hf)) (hinv χ k hk)⟩
  exact hle hφ

/-- A product of commutators of automorphisms of the fundamental group is induced by an
orientation-preserving diffeomorphism fixing the base point. -/
private theorem exists_diffeoGroup_map_eq [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (o : Manifold.Orientation (𝓡 2) X) (hX : IsOfType X g 0 0) (hg : 1 ≤ g)
    {φ : MulAut (FundamentalGroup X x)} (hφ : φ ∈ commutator (MulAut (FundamentalGroup X x))) :
    ∃ d ∈ diffeoGroup o (∅ : Set X), ∃ hdx : d x = x,
      ∀ a, mapOfEq (d : C(X, X)) hdx a = φ a := by
  obtain ⟨f, hf, hfx, b, hb⟩ := exists_homeoGroup_map_eq_conj o hX hg hφ
  obtain ⟨d, hd, hfd⟩ := exists_mem_diffeoGroup_isotopicThrough o hf
  obtain ⟨G, hG0, hG1, -⟩ := Homeomorph.isotopicThrough_iff.1 hfd
  let H : (f : C(X, X)).Homotopy (d : C(X, X)) :=
    { toContinuousMap := G, map_zero_left := hG0, map_one_left := hG1 }
  -- carry the base point back
  obtain ⟨F, p, hF, hFs, hF0, hp, -⟩ := exists_isotopy_tracking o
    (((H.evalAt x).symm.cast rfl hfx.symm : Path (d x) x))
    fun _ => BoundarylessManifold.isInteriorPoint
  let k : X ≃ₜ X := F 1 * d
  have hk : k ∈ diffeoGroup o (∅ : Set X) := mul_mem (hF 1) hd
  have hkx : k x = x := by
    have h := hp 1
    rw [Path.target] at h
    exact h.symm
  let H₂ : (d : C(X, X)).Homotopy (k : C(X, X)) :=
    { toFun := fun q => F q.1 (d q.2)
      continuous_toFun := hFs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (d.continuous.comp continuous_snd))
      map_zero_left := fun y => by simp [hF0]
      map_one_left := fun y => rfl }
  obtain ⟨δ, hδ⟩ := Surface.MapOfEq.exists_mapOfEq_eq_conj (H.trans H₂) hfx hkx
  -- remove the conjugation
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath ((δ⁻¹ * b)⁻¹))
  obtain ⟨L, q, hL, hLs, hL0, hq, hql⟩ :=
    exists_isotopy_tracking o l fun _ => BoundarylessManifold.isInteriorPoint
  have hLx : L 1 x = x := by
    have h := hq 1
    rw [Path.target] at h
    exact h.symm
  let H₃ : (ContinuousMap.id X).Homotopy ((L 1 : X ≃ₜ X) : C(X, X)) :=
    { toFun := fun q => L q.1 q.2
      continuous_toFun := hLs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun y => by simp [hL0]
      map_one_left := fun y => rfl }
  refine ⟨L 1 * k, mul_mem (hL 1) hk, show L 1 (k x) = x by rw [hkx, hLx], fun a => ?_⟩
  have h1 : mapOfEq (k : C(X, X)) hkx a = MulAut.conj (δ⁻¹ * b) (φ a) := by
    have h := hδ a
    rw [hb] at h
    exact eq_conj_of_conj_eq h
  have h2 : fromPath (Path.Homotopic.Quotient.mk q) = (δ⁻¹ * b)⁻¹ := by
    rw [show Path.Homotopic.Quotient.mk q = Path.Homotopic.Quotient.mk l from Quotient.sound hql,
      hl]
  refine (mapOfEq_mul hLx hkx _ a).trans ?_
  rw [h1, mapOfEq_eq_conj_of_track H₃ hLx q hq, h2]
  exact conj_inv_conj (δ⁻¹ * b) (φ a)

/-- A push inside an injective image of the plane which fixes the base point of that image induces
the identity on the fundamental group. -/
private theorem mapOfEq_eq_self_of_isPush (o : Manifold.Orientation (𝓡 2) X)
    {e : EuclideanSpace ℝ (Fin 2) → X} (he : Topology.IsEmbedding e) {Φ : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X}
    (hΦ : Manifold.IsPush o (range e) Φ) (hΦ0 : Φ (e 0) = e 0)
    (a : FundamentalGroup X (e 0)) :
    mapOfEq ((Φ.toHomeomorph : X ≃ₜ X) : C(X, X)) hΦ0 a = a := by
  obtain ⟨ψ, hψ, -, -, hψ0, hψ1, C, -, hC, hid⟩ := hΦ
  let H : (ContinuousMap.id X).Homotopy ((Φ.toHomeomorph : X ≃ₜ X) : C(X, X)) :=
    { toFun := fun q => ψ q.1 q.2
      continuous_toFun := hψ.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun y => by simp [hψ0]
      map_one_left := fun y => by simp [hψ1] }
  let p : Path (e 0) (e 0) := (H.evalAt (e 0)).cast rfl hΦ0.symm
  have hmem : ∀ t : I, p t ∈ range e := by
    intro t
    show ψ t (e 0) ∈ range e
    by_contra hne
    exact hne ⟨0, ((ψ t).injective (hid t _ fun h => hne (hC h))).symm⟩
  let h := he.toHomeomorph
  have h0 : h.symm ⟨e 0, mem_range_self 0⟩ = 0 :=
    h.injective ((h.apply_symm_apply _).trans (Subtype.ext rfl))
  let γ : Path (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
    { toFun := fun t => h.symm ⟨p t, hmem t⟩
      continuous_toFun := h.symm.continuous.comp (p.continuous.subtype_mk hmem)
      source' := by simpa using h0
      target' := by simpa using h0 }
  have hγ : γ.map he.continuous = p := by
    ext t
    exact congrArg Subtype.val (h.apply_symm_apply ⟨p t, hmem t⟩)
  have hp : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk (Path.refl (e 0)) := by
    have he0 : (Path.refl (0 : EuclideanSpace ℝ (Fin 2))).map he.continuous = Path.refl (e 0) :=
      Path.ext rfl
    rw [← hγ, ← he0]
    exact Path.Homotopic.Quotient.eq.2
      ((SimplyConnectedSpace.paths_homotopic γ (Path.refl 0)).map ⟨e, he.continuous⟩)
  rw [mapOfEq_eq_conj_of_track H hΦ0 p (fun t => rfl), hp,
    show fromPath (Path.Homotopic.Quotient.mk (Path.refl (e 0))) =
      (1 : FundamentalGroup X (e 0)) from rfl, map_one]
  rfl

/-- **Fixing a disc.**  An orientation-preserving diffeomorphism which fixes the centre of an
embedded disc has the action on the fundamental group at the centre of one which is the identity
near the disc. -/
theorem exists_diffeoGroup_eqOn_disc_of_fixed [T2Space X] (o : Manifold.Orientation (𝓡 2) X)
    {e : EuclideanSpace ℝ (Fin 2) → X}
    (he : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ e) (hinj : Injective e)
    (hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e z))
    {d : X ≃ₜ X} (hd : d ∈ diffeoGroup o (∅ : Set X)) (hdx : d (e 0) = e 0) :
    ∃ F ∈ diffeoGroup o (∅ : Set X), ∃ U : Set X, IsOpen U ∧ e '' closedBall 0 1 ⊆ U ∧
      EqOn F id U ∧ ∃ hfix : F (e 0) = e 0,
        ∀ a, mapOfEq (F : C(X, X)) hfix a = mapOfEq (d : C(X, X)) hdx a := by
  have hlocal : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ e := fun z =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun _ => he.contMDiffAt) (hbij z)
  have hemb : Topology.IsOpenEmbedding e :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap he.continuous hinj
      hlocal.isLocalHomeomorph.isOpenMap
  obtain ⟨oE, hor⟩ :=
    Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) hlocal o
  have hemd : ∀ z, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e z :=
    fun z => (he z).mdifferentiableAt (by simp)
  -- the scale at which `d` keeps the disc in the plane
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1
    ((hemb.isOpen_range.preimage d.continuous).preimage he.continuous) 0
    ⟨0, hdx.symm⟩
  set ε : ℝ := δ / 3 with hεdef
  have hε : 0 < ε := by positivity
  let S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ε • ContinuousLinearMap.id ℝ _
  have hSdet : 0 < LinearMap.det (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    by simp [S]; positivity
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z =>
    invFun e (d (e (S z)))
  let W : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2
  have hW : ∀ z ∈ W, d (e (S z)) ∈ range e := fun z hz => by
    refine hδU ?_
    rw [mem_ball_zero_iff] at hz ⊢
    simp only [S, _root_.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg hε.le]
    nlinarith [hεdef]
  have heψ : ∀ z ∈ W, e (ψ z) = d (e (S z)) := fun z hz => invFun_eq (hW z hz)
  have hdsm := contMDiff_of_mem_diffeoGroup hd
  have hψsm : ∀ z ∈ W, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ z := by
    intro z hz
    have hl := hlocal (ψ z)
    have hc : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ (fun w => d (e (S w))) z :=
      (hdsm.comp (he.comp S.contDiff.contMDiff)).contMDiffAt
    have hinv : ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (invFun e) (d (e (S z))) := by
      rw [← heψ z hz]
      refine hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy
      exact hinj ((invFun_eq ⟨_, hl.localInverse_right_inv hy⟩).trans
        (hl.localInverse_right_inv hy).symm)
    exact hinv.comp z hc
  have hψinj : InjOn ψ W := by
    intro z hz w hw h
    have h' := congrArg e h
    rw [heψ z hz, heψ w hw] at h'
    have h'' := hinj (d.injective h')
    simpa [S, hε.ne'] using h''
  have hψdet : ∀ z ∈ W, 0 < (fderiv ℝ ψ z).det := by
    intro z hz
    have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ z := (hψsm z hz).mdifferentiableAt (by simp)
    have hSd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) S z := (S.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) oE).PreservesAt o
        ((d : X → X) ∘ e ∘ S) z :=
      Manifold.Orientation.PreservesAt.comp (hd.1.1.2.2 (e (S z)))
        ((hor (S z)).comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos oE
          (by rw [ContinuousLinearMap.fderiv]; exact hSdet)) (hemd _) hSd)
        (hdsm.mdifferentiableAt (by simp)) ((hemd _).comp z hSd)
    have h2 : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) oE).PreservesAt o
        (e ∘ ψ) z := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (heψ w hw).symm
    have h3 := (hor (ψ z)).of_comp_left h2 (hemd _) hψd
    have h4 := (Manifold.carriesOrientation_iff_sign_det oE oE oE
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ z)).1 h3
    simp only [if_true, one_mul, mfderiv_eq_fderiv] at h4
    exact sign_eq_one_iff.1 h4.symm
  have hψ0 : ψ 0 = 0 := hinj (by rw [heψ 0 (mem_ball_self (by norm_num))]; simpa using hdx)
  -- the two supported families
  obtain ⟨Θc, hΘc, hΘc1⟩ := Manifold.exists_supportedFamily_eqOn_ball
    (isOpen_univ : IsOpen (univ : Set (EuclideanSpace ℝ (Fin 2)))) (subset_univ _)
    S.contDiff.contDiffOn
    (fun z _ w _ h => by simpa [S, hε.ne'] using h)
    (fun z _ => by
      rw [ContinuousLinearMap.fderiv]
      exact (LinearEquiv.smulOfNeZero ℝ _ ε hε.ne').bijective)
    (by rw [ContinuousLinearMap.fderiv]; exact hSdet)
  obtain ⟨Θ, hΘ, hΘ1⟩ := Manifold.exists_supportedFamily_eqOn_ball
    (isOpen_ball : IsOpen W) (closedBall_subset_ball one_lt_two)
    (fun z hz => (contMDiffAt_iff_contDiffAt.1 (hψsm z hz)).contDiffWithinAt) hψinj
    (fun z hz => (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _
      (hψdet z hz).ne').bijective)
    (hψdet 0 (mem_ball_self (by norm_num)))
  obtain ⟨Φc, hΦc, hΦce⟩ := hΘc.exists_isPush oE isOpen_univ he.contMDiffOn
    (fun z _ => hor z) hinj.injOn (o := o)
  obtain ⟨Φ, hΦ, hΦe⟩ := hΘ.exists_isPush oE isOpen_univ he.contMDiffOn
    (fun z _ => hor z) hinj.injOn (o := o)
  rw [image_univ] at hΦc hΦ
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_closedBall_self zero_le_one
  have hc0 : Φc (e 0) = e 0 := by
    rw [hΦce 0 (mem_univ _), hΘc1.self_of_nhdsSet 0 h0]
    simp
  have hΦ0 : Φ (e 0) = e 0 := by
    rw [hΦe 0 (mem_univ _), hΘ1.self_of_nhdsSet 0 h0, hψ0]
  have hmemPush : ∀ {Ψ : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X}, Manifold.IsPush o (range e) Ψ →
      Ψ.toHomeomorph ∈ diffeoGroup o (∅ : Set X) := fun {Ψ} h =>
    ⟨⟨⟨Ψ.contMDiff, Ψ.symm.contMDiff, h.preserves⟩, fun _ hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim⟩, image_empty _⟩
  have hΦ0' : Φ.symm (e 0) = e 0 := (congrArg Φ.symm hΦ0.symm).trans (Φ.symm_apply_apply _)
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    interior ({z | Θc 1 z = S z} ∩ {z | Θ 1 z = ψ z} ∩ W)
  refine ⟨Φ.symm.toHomeomorph * d * Φc.toHomeomorph,
    mul_mem (mul_mem (hmemPush hΦ.symm) hd) (hmemPush hΦc), e '' V,
    hemb.isOpenMap _ isOpen_interior, image_mono ?_, ?_, ?_, fun a => ?_⟩
  · exact subset_interior_iff_mem_nhdsSet.2 (inter_mem (inter_mem hΘc1 hΘ1)
      (isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball one_lt_two)))
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨hzc, hzψ⟩, hzW⟩ := interior_subset hz
    show Φ.symm (d (Φc (e z))) = e z
    rw [hΦce z (mem_univ _), hzc, ← heψ z hzW, ← hzψ, ← hΦe z (mem_univ _),
      Diffeomorph.symm_apply_apply]
  · show Φ.symm (d (Φc (e 0))) = e 0
    rw [hc0, hdx, hΦ0']
  · have hΦd : (Φ.symm.toHomeomorph * d) (e 0) = e 0 :=
      show Φ.symm (d (e 0)) = e 0 by rw [hdx, hΦ0']
    refine (mapOfEq_mul hΦd hc0 _ a).trans ((mapOfEq_mul hΦ0' hdx _ _).trans ?_)
    rw [mapOfEq_eq_self_of_isPush o hemb.isEmbedding hΦc hc0,
      mapOfEq_eq_self_of_isPush o hemb.isEmbedding hΦ.symm hΦ0']

/-- **Realisation fixing a disc.**  An automorphism of the fundamental group of a closed oriented
surface of positive genus which is a product of commutators is induced by an
orientation-preserving diffeomorphism which is the identity near a given embedded disc with
centre at the base point. -/
theorem IsOfType.exists_diffeoGroup_eqOn_disc_map_eq (o : Manifold.Orientation (𝓡 2) X)
    (hX : IsOfType X g 0 0) (hg : 1 ≤ g) {e : EuclideanSpace ℝ (Fin 2) → X}
    (he : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ e) (hinj : Injective e)
    (hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e z))
    {φ : MulAut (FundamentalGroup X (e 0))}
    (hφ : φ ∈ commutator (MulAut (FundamentalGroup X (e 0)))) :
    ∃ F ∈ diffeoGroup o (∅ : Set X), ∃ U : Set X, IsOpen U ∧ e '' closedBall 0 1 ⊆ U ∧
      EqOn F id U ∧ ∃ hfix : F (e 0) = e 0,
        ∀ a, mapOfEq (F : C(X, X)) hfix a = φ a := by
  have := hX.t2Space
  have := hX.compactSpace
  have := hX.connectedSpace
  obtain ⟨d, hd, hdx, hdφ⟩ := exists_diffeoGroup_map_eq o hX hg hφ
  obtain ⟨F, hF, U, hU, hsub, hid, hfix, h⟩ :=
    exists_diffeoGroup_eqOn_disc_of_fixed o he hinj hbij hd hdx
  exact ⟨F, hF, U, hU, hsub, hid, hfix, fun a => (h a).trans (hdφ a)⟩

end Realisation

end Surface
