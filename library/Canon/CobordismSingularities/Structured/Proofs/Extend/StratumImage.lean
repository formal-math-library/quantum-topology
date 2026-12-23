import Canon.CobordismSingularities.Structured.Stratum
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.FramedFamily
import Canon.Lemmas.CobordismProgram.LongManifold.Projection
import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# Images of strata under maps that are immersive along the doubles

A map of the positions of the doubles of a stratum, smooth on an open set around them, injective on
their union and with derivative injective on their vertical spaces, carries the stratum to a
stratum: the times and the parameters stay, the vectors go along the derivative and keep their
values.  As the derivative need not be injective off the tangent spaces, the local equations of
the image come from the local parametrisations of the doubles.

## Main definitions

* `CobordismSingularities.Extend.movePoint f`, `moveVec f`, `moveGraph f`: the maps of points, of
  vertical vectors and of graphs given by a map `f` of the positions.

## Main results

* `CobordismSingularities.Extend.exists_isLocalEquation_image`: the local equation of the image of
  a submanifold under a map immersive on it.
* `CobordismSingularities.Extend.exists_pBordSimplex_move`: the image of a family of bordisms.
* `CobordismSingularities.Extend.exists_stratum_move`, `isBundleStratum_move`: that of a stratum.
-/

open Bundle Filter Function HigherBord Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

section LocalImage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M O : Set E} {M' : Set E'} {Φ : E → E'} {x : E}

/-- The local equation of the image of a submanifold under a map which is smooth near the point
and whose derivative there is injective on the kernel of an equation of the submanifold. -/
theorem exists_isLocalEquation_image {c : ℕ} {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F)
    (hx : x ∈ M) (hO : IsOpen O) (hxO : x ∈ O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (hinj : ∀ e, fderiv ℝ F x e = 0 → fderiv ℝ Φ x e = 0 → e = 0)
    (h1 : ∀ᶠ z in 𝓝 x, z ∈ M → Φ z ∈ M')
    (h2 : ∀ W ∈ 𝓝 x, ∀ᶠ y in 𝓝 (Φ x), y ∈ M' → y ∈ Φ '' (M ∩ W)) :
    ∃ (c' : ℕ) (F' : E' → Fin c' → ℝ),
      c' + Module.finrank ℝ E = c + Module.finrank ℝ E' ∧ IsLocalEquation M' (Φ x) F' ∧
      ∀ e' : E', fderiv ℝ F' (Φ x) e' = 0 ↔
        ∃ e, fderiv ℝ F x e = 0 ∧ fderiv ℝ Φ x e = e' := by
  have hx0 : F x = 0 := hF.apply_eq_zero hx
  obtain ⟨hFs, hFsur, U, hU, hxU, hMU⟩ := hF
  set D : E →L[ℝ] (Fin c → ℝ) := fderiv ℝ F x with hD
  obtain ⟨Sl, hSl⟩ := (D : E →ₗ[ℝ] Fin c → ℝ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hFsur)
  let S : (Fin c → ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap Sl
  have hDS : ∀ w, D (S w) = w := fun w => LinearMap.congr_fun hSl w
  let T : Submodule ℝ E := LinearMap.ker (D : E →ₗ[ℝ] Fin c → ℝ)
  let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - S.comp D
  have hP : ∀ e, P e = e - S (D e) := fun e => rfl
  have hPT : ∀ e, P e ∈ T := fun e => by
    change D (e - S (D e)) = 0
    rw [map_sub, hDS, sub_self]
  let pT : E →L[ℝ] T := P.codRestrict T hPT
  have hpT : ∀ e, (pT e : E) = e - S (D e) := fun e => rfl
  -- a diffeomorphism near `x` that flattens `M` onto the kernel
  let q : E → E := fun z => (pT z : E) + S (F z)
  have hq : ContDiff ℝ ∞ q :=
    ((T.subtypeL.comp pT).contDiff).add (S.contDiff.comp hFs)
  have hdq : ∀ v, fderiv ℝ q x v = v := by
    intro v
    have hd : HasFDerivAt q (T.subtypeL.comp pT + S.comp D) x :=
      (T.subtypeL.comp pT).hasFDerivAt.add
        (S.hasFDerivAt.comp x (hFs.differentiable (by simp) x).hasFDerivAt)
    rw [hd.fderiv]
    change (pT v : E) + S (D v) = v
    rw [hpT, sub_add_cancel]
  obtain ⟨τ, hτ, hτq, hqτ⟩ := exists_smooth_localInverse hq hdq
  have hqx : q x = (pT x : E) := by simp [q, hx0]
  have hτx : τ (q x) = x := hτq.self_of_nhds
  have hdτ : fderiv ℝ τ (q x) = ContinuousLinearMap.id ℝ E := by
    ext v
    have h : HasFDerivAt (τ ∘ q) ((fderiv ℝ τ (q x)).comp (fderiv ℝ q x)) x :=
      (hτ.differentiable (by simp) _).hasFDerivAt.comp x
        (hq.differentiable (by simp) x).hasFDerivAt
    have h' := h.unique ((hasFDerivAt_id x).congr_of_eventuallyEq hτq)
    have := DFunLike.congr_fun h' v
    rwa [ContinuousLinearMap.comp_apply, hdq] at this
  -- the parametrisation of `M` by the kernel, composed with `Φ`
  let para : T → E := fun a => τ (q x + (a : E))
  have hpara : ContDiff ℝ ∞ para := hτ.comp (contDiff_const.add T.subtypeL.contDiff)
  have hpara0 : para 0 = x := by simp [para, hτx]
  have hdpara : HasFDerivAt para T.subtypeL 0 := by
    have h0 : HasFDerivAt (fun a : T => q x + (a : E)) T.subtypeL 0 :=
      (T.subtypeL.hasFDerivAt).const_add _
    have hτ' : HasFDerivAt τ (ContinuousLinearMap.id ℝ E) (q x + ((0 : T) : E)) := by
      have := (hτ.differentiable (by simp) (q x)).hasFDerivAt
      rw [hdτ] at this
      simpa using this
    exact HasFDerivAt.comp (f := fun a : T => q x + (a : E)) 0 hτ' h0
  have hlim : Tendsto para (𝓝 0) (𝓝 x) := by
    simpa [hpara0] using hpara.continuous.tendsto 0
  have hpM : ∀ᶠ a in 𝓝 (0 : T), para a ∈ M := by
    have ht : Tendsto (fun a : T => q x + (a : E)) (𝓝 0) (𝓝 (q x)) := by
      simpa using (tendsto_const_nhds (x := q x)).add (continuous_subtype_val.tendsto (0 : T))
    filter_upwards [ht.eventually hqτ, hlim (hU.mem_nhds hxU)] with a ha haU
    have hmem : (pT (para a) : E) + S (F (para a)) = (pT x : E) + (a : E) := by
      rw [← hqx]
      exact ha
    have hFa : F (para a) = 0 := by
      have h := congrArg D hmem
      rw [map_add, map_add, hDS, show D (pT (para a) : E) = 0 from (pT (para a)).2,
        show D (pT x : E) = 0 from (pT x).2, show D (a : E) = 0 from a.2] at h
      simpa using h
    exact ((Set.ext_iff.1 hMU _).2 ⟨hFa, haU⟩).1
  obtain ⟨Ψ, hΨ, V, hV, hV0, -, hΨeq⟩ := exists_contDiff_eventuallyEq_of_contDiffAt
    (E := T) (G := fun a => Φ (para a)) (hO.preimage hpara.continuous) (x := 0)
    (show para 0 ∈ O by rw [hpara0]; exact hxO)
    (fun a ha => ((hΦ.contDiffAt (hO.mem_nhds ha)).comp a hpara.contDiffAt))
  have hΨ0 : Ψ 0 = Φ x := by rw [hΨeq 0 hV0, hpara0]
  have hdΨ : ∀ a : T, fderiv ℝ Ψ 0 a = fderiv ℝ Φ x (a : E) := by
    intro a
    have hΦd : HasFDerivAt Φ (fderiv ℝ Φ x) (para 0) := by
      rw [hpara0]
      exact ((hΦ.contDiffAt (hO.mem_nhds hxO)).differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivAt Ψ ((fderiv ℝ Φ x).comp T.subtypeL) 0 :=
      (hΦd.comp 0 hdpara).congr_of_eventuallyEq
        (eventually_of_mem (hV.mem_nhds hV0) hΨeq)
    rw [hd.fderiv]
    rfl
  have hinjΨ : Injective (fderiv ℝ Ψ 0) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => Subtype.ext ?_
    exact hinj a a.2 (by rw [← hdΨ a]; exact ha)
  have heq0 : IsLocalEquation (Set.univ : Set T) 0 (fun _ => (0 : Fin 0 → ℝ)) :=
    ⟨contDiff_const, fun w => ⟨0, Subsingleton.elim _ _⟩, Set.univ, isOpen_univ, trivial, by
      ext z; simp⟩
  obtain ⟨c', F', hc', hF', hker⟩ := heq0.exists_image (M' := M') hΨ hinjΨ
    (by
      filter_upwards [hV.mem_nhds hV0, hpM, hlim.eventually h1] with a ha hM h _
      rw [hΨeq a ha]
      exact h hM)
    (fun W hW => by
      rw [hΨ0]
      have hpTc : Tendsto (fun z => pT z - pT x) (𝓝 x) (𝓝 0) := by
        simpa using (pT.continuous.tendsto x).sub (tendsto_const_nhds (x := pT x))
      have hN := (hpTc (inter_mem hW (hV.mem_nhds hV0)))
      filter_upwards [h2 _ (inter_mem hN (inter_mem (hU.mem_nhds hxU) hτq))] with y hy hyM
      obtain ⟨z, ⟨hzM, ⟨hzW, hzV⟩, hzU, hzτ⟩, rfl⟩ := hy hyM
      refine ⟨pT z - pT x, ⟨trivial, hzW⟩, ?_⟩
      rw [hΨeq _ hzV]
      refine congrArg Φ ?_
      have hFz : F z = 0 := ((Set.ext_iff.1 hMU _).1 ⟨hzM, hzU⟩).1
      have hqz : q z = (pT z : E) := by simp [q, hFz]
      change τ (q x + (((pT z - pT x : T)) : E)) = z
      rw [Submodule.coe_sub, hqx, add_sub_cancel, ← hqz]
      exact hzτ)
  rw [hΨ0] at hF' hker
  refine ⟨c', F', ?_, hF', fun e' => ?_⟩
  · have h := LinearMap.finrank_range_add_finrank_ker (D : E →ₗ[ℝ] Fin c → ℝ)
    rw [LinearMap.range_eq_top.2 hFsur, finrank_top, Module.finrank_fin_fun] at h
    change c + Module.finrank ℝ T = _ at h
    omega
  · rw [hker]
    constructor
    · rintro ⟨a, -, ha⟩
      exact ⟨a, a.2, by rw [← hdΨ a]; exact ha⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, he⟩, by simp, hdΨ ⟨e, he⟩⟩

/-- Submersivity passes to the image under a map immersive on the submanifold that respects the
projections, and the tangent space of the image is the image of that of the submanifold. -/
theorem isSubmersiveOnAt_image {d : ℕ} {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} (h : IsSubmersiveOnAt d M p T x)
    (hO : IsOpen O) (hxO : x ∈ O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (hinj : ∀ e ∈ tangentSpace M x, fderiv ℝ Φ x e = 0 → e = 0)
    (h1 : ∀ᶠ z in 𝓝 x, z ∈ M → Φ z ∈ M')
    (h2 : ∀ W ∈ 𝓝 x, ∀ᶠ y in 𝓝 (Φ x), y ∈ M' → y ∈ Φ '' (M ∩ W))
    {p' : E' →ₗ[ℝ] G} (hp : ∀ e, p' (fderiv ℝ Φ x e) = p e) :
    IsSubmersiveOnAt d M' p' T (Φ x) ∧
      tangentSpace M' (Φ x) = (tangentSpace M x).map (fderiv ℝ Φ x : E →ₗ[ℝ] E') := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  obtain ⟨hxM, c, F, hc, hF, hmaps, hT⟩ := h
  have hT' := tangentSpace_eq_ker hF hxM
  obtain ⟨c', F', hc', hF', hker⟩ := exists_isLocalEquation_image hF hxM hO hxO hΦ
    (fun e he => hinj e (by rw [hT']; exact he)) h1 h2
  refine ⟨⟨h1.self_of_nhds hxM, c', F', by omega, hF', fun e' he' => ?_, fun w hw => ?_⟩, ?_⟩
  · obtain ⟨e, he, rfl⟩ := (hker e').1 he'
    exact (hp e).symm ▸ hmaps e he
  · obtain ⟨e, he, rfl⟩ := hT w hw
    exact ⟨fderiv ℝ Φ x e, (hker _).2 ⟨e, he, rfl⟩, hp e⟩
  · rw [tangentSpace_eq_ker hF' (h1.self_of_nhds hxM), hT']
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_map, ContinuousLinearMap.coe_coe]
    exact hker v

end LocalImage

variable {r R n N j c l m : ℕ} {K : Fin n → ℕ}

/-- The map of the points given by a map of the positions: times and parameters stay. -/
def movePoint (f : Ambient r n l → Fin R → ℝ) (x : Total r n l) : Total R n l :=
  (f x.toAmbient, x.2)

/-- The map of the vertical vectors at a point given by the derivative of a map of positions. -/
def moveVec (f : Ambient r n l → Fin R → ℝ) (x : Total r n l) :
    ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin R → ℝ) × (Fin n → ℝ) :=
  ((fderiv ℝ f x.toAmbient).comp ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ)).prod
    ((ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ)).prod 0))).prod
    (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ))

/-- The map of vectors in coordinates. -/
theorem moveVec_apply (f : Ambient r n l → Fin R → ℝ) (x : Total r n l)
    (u : (Fin r → ℝ) × (Fin n → ℝ)) :
    moveVec f x u = (fderiv ℝ f x.toAmbient (u.1, u.2, 0), u.2) := rfl

/-- The map of graphs given by a map of positions in `ℝ^r`: it reads the first `r` coordinates of
a point and of a vector, moves them by the map and its derivative and keeps the values. -/
def moveGraph {B : Type} {F : Type} {E : B → Type} (f : Ambient r n l → Fin R → ℝ)
    (z : GraphInf F E n l) : GraphInf F E n l :=
  (((movePoint f ((fun p : Fin r => z.1.1.1 p), z.1.1.2)).toInf,
    (extendZero R (moveVec f ((fun p : Fin r => z.1.1.1 p), z.1.1.2)
      ((fun p : Fin r => z.1.2.1 p), z.1.2.2)).1, z.1.2.2)), z.2)

/-- On the points and vectors in `ℝ^r` the map of graphs moves them by the map and its
derivative. -/
theorem moveGraph_apply {B : Type} {F : Type} {E : B → Type} (f : Ambient r n l → Fin R → ℝ)
    (x : Total r n l) (u : (Fin r → ℝ) × (Fin n → ℝ)) (v : TotalSpace F E) :
    moveGraph f ((x.toInf, (extendZero r u.1, u.2)), v) =
      (((movePoint f x).toInf, (extendZero R (moveVec f x u).1, (moveVec f x u).2)), v) := by
  have h : ∀ w : Fin r → ℝ, (fun p : Fin r => extendZero r w p) = w := fun w =>
    funext fun p => dif_pos p.isLt
  have hx : ((fun p : Fin r => x.toInf.1 p), x.toInf.2) = x := Prod.ext (h x.1) rfl
  simp only [moveGraph, hx, h]
  rfl

variable {f : Ambient r n l → Fin R → ℝ} {O : Set (Ambient r n l)}

/-- The derivative of the map of ambient spaces that moves the positions alone. -/
theorem fderiv_move (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) {z : Ambient r n l} (hz : z ∈ O)
    (e : Ambient r n l) :
    fderiv ℝ (fun e : Ambient r n l => ((f e, e.2) : Ambient R n l)) z e =
      (fderiv ℝ f z e, e.2) := by
  have h : HasFDerivAt (fun e : Ambient r n l => ((f e, e.2) : Ambient R n l))
      ((fderiv ℝ f z).prod (ContinuousLinearMap.snd ℝ (Fin r → ℝ)
        ((Fin n → ℝ) × (Fin (l + 1) → ℝ)))) z :=
    ((hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.prodMk
      hasFDerivAt_snd
  rw [h.fderiv]
  rfl

/-- The map of points is continuous on the points over the open set. -/
theorem continuousOn_movePoint {M : Set (Total r n l)} (hMO : ∀ x ∈ M, x.toAmbient ∈ O)
    (hf : ContDiffOn ℝ ∞ f O) : ContinuousOn (movePoint f) M :=
  (hf.continuousOn.comp Total.continuous_toAmbient.continuousOn hMO).prodMk
    continuous_snd.continuousOn

/-- Near the image of a point of a family the image consists of images of points near it. -/
theorem eventually_mem_movePoint (σ : PBordSimplex r N n K l)
    (hMO : ∀ x ∈ σ.M, x.toAmbient ∈ O) (hf : ContDiffOn ℝ ∞ f O)
    (hinj : Set.InjOn (movePoint f) σ.M) {x : Total r n l} (hx : x ∈ σ.M)
    {W : Set (Total r n l)} (hW : W ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (movePoint f x), y ∈ movePoint f '' σ.M → y ∈ movePoint f '' (σ.M ∩ W) := by
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨Q, hQ, hxQ, hQI⟩ := exists_compact_subset (isOpen_boxes σ.I) (σ.subset_box x hx)
  have hC : IsCompact ((σ.M ∩ Prod.snd ⁻¹' Q) \ interior W) :=
    (σ.proper Q hQI hQ).diff isOpen_interior
  have hnot : movePoint f x ∉ movePoint f '' ((σ.M ∩ Prod.snd ⁻¹' Q) \ interior W) := by
    rintro ⟨z, ⟨⟨hz, -⟩, hzW⟩, hzx⟩
    exact hzW (hinj hz hx hzx ▸ mem_interior_iff_mem_nhds.2 hW)
  have hclosed : IsClosed (movePoint f '' ((σ.M ∩ Prod.snd ⁻¹' Q) \ interior W)) :=
    (hC.image_of_continuousOn ((continuousOn_movePoint hMO hf).mono
      fun z hz => hz.1.1)).isClosed
  filter_upwards [hclosed.isOpen_compl.mem_nhds hnot,
    (isOpen_interior.preimage continuous_snd).mem_nhds
      (show (movePoint f x).2 ∈ interior Q from hxQ)] with y hy hyQ
  rintro ⟨z, hz, rfl⟩
  refine ⟨z, ⟨hz, ?_⟩, rfl⟩
  by_contra hzW
  exact hy ⟨z, ⟨⟨hz, (interior_subset hyQ : (movePoint f z).2 ∈ Q)⟩,
    fun h => hzW (interior_subset h)⟩, rfl⟩

/-- The image of a family of bordisms under a map of positions which is smooth around it, injective
on it and immersive along its vertical spaces. -/
theorem exists_pBordSimplex_move (σ : PBordSimplex r N n K l) (hO : IsOpen O)
    (hMO : ∀ x ∈ σ.M, x.toAmbient ∈ O) (hf : ContDiffOn ℝ ∞ f O)
    (hinj : Set.InjOn (movePoint f) σ.M)
    (hd : ∀ x ∈ σ.M, Set.InjOn (moveVec f x) (verticalSpace σ.M x))
    (hbdd : Bornology.IsBounded (Prod.fst '' (movePoint f '' σ.M))) :
    ∃ τ : PBordSimplex R N n K l, τ.I = σ.I ∧ τ.M = movePoint f '' σ.M ∧
      ∀ x ∈ σ.M, ∀ v, v ∈ verticalSpace τ.M (movePoint f x) ↔
        ∃ u ∈ verticalSpace σ.M x, moveVec f x u = v := by
  let Ψ : Ambient r n l → Ambient R n l := fun e => (f e, e.2)
  have hΨ : ContDiffOn ℝ ∞ Ψ O := hf.prodMk contDiff_snd.contDiffOn
  have hpt : ∀ x : Total r n l, (movePoint f x).toAmbient = Ψ x.toAmbient := fun _ => rfl
  have hdΨ : ∀ x ∈ σ.M, ∀ e, fderiv ℝ Ψ x.toAmbient e = (fderiv ℝ f x.toAmbient e, e.2) :=
    fun x hx e => fderiv_move hO hf (hMO x hx) e
  have hinjT : ∀ x ∈ σ.M, ∀ e ∈ tangentSpace (Total.toAmbient '' σ.M) x.toAmbient,
      fderiv ℝ Ψ x.toAmbient e = 0 → e = 0 := by
    intro x hx e he h0
    rw [hdΨ x hx] at h0
    have h2 : e.2 = 0 := congrArg Prod.snd h0
    have he' : e = (e.1, 0, 0) := Prod.ext rfl h2
    have hmem : ((e.1, 0) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ verticalSpace σ.M x := by
      refine Submodule.mem_comap.2 ?_
      change ((e.1, 0, 0) : Ambient r n l) ∈ _
      rwa [← he']
    have h1 : moveVec f x (e.1, 0) = moveVec f x 0 := by
      rw [moveVec_apply, map_zero]
      refine Prod.ext ?_ rfl
      change fderiv ℝ f x.toAmbient ((e.1, 0, 0) : Ambient r n l) = 0
      rw [← he']
      exact congrArg Prod.fst h0
    have h3 : e.1 = 0 := congrArg Prod.fst (hd x hx hmem (zero_mem _) h1)
    rw [he', h3]
    rfl
  have hcond : ∀ x ∈ σ.M,
      (∀ᶠ z in 𝓝 x.toAmbient, z ∈ Total.toAmbient '' σ.M →
        Ψ z ∈ Total.toAmbient '' (movePoint f '' σ.M)) ∧
      ∀ W ∈ 𝓝 x.toAmbient, ∀ᶠ y in 𝓝 (Ψ x.toAmbient),
        y ∈ Total.toAmbient '' (movePoint f '' σ.M) →
          y ∈ Ψ '' (Total.toAmbient '' σ.M ∩ W) := by
    intro x hx
    constructor
    · refine Eventually.of_forall ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    · intro W hW
      have h := eventually_mem_movePoint σ hMO hf hinj hx
        (Total.continuous_toAmbient.continuousAt.preimage_mem_nhds hW)
      rw [Total.isInducing_toAmbient.nhds_eq_comap, eventually_comap] at h
      rw [← hpt]
      filter_upwards [h] with y hy
      rintro ⟨y', hy', rfl⟩
      obtain ⟨z, ⟨hz, hzW⟩, rfl⟩ := hy y' rfl hy'
      exact ⟨z.toAmbient, ⟨⟨z, hz, rfl⟩, hzW⟩, rfl⟩
  have hsub : ∀ {G : Type} [AddCommGroup G] [Module ℝ G] (p : Ambient r n l →ₗ[ℝ] G)
      (p' : Ambient R n l →ₗ[ℝ] G) (T : Submodule ℝ G) (x : Total r n l), x ∈ σ.M →
      (∀ (v : Fin R → ℝ) (e : Ambient r n l), p' (v, e.2) = p e) →
      IsSubmersiveOnAt (N + l) (Total.toAmbient '' σ.M) p T x.toAmbient →
      IsSubmersiveOnAt (N + l) (Total.toAmbient '' (movePoint f '' σ.M)) p' T
          (movePoint f x).toAmbient ∧
        tangentSpace (Total.toAmbient '' (movePoint f '' σ.M)) (movePoint f x).toAmbient =
          (tangentSpace (Total.toAmbient '' σ.M) x.toAmbient).map
            (fderiv ℝ Ψ x.toAmbient : Ambient r n l →ₗ[ℝ] Ambient R n l) :=
    fun p p' T x hx hp h => isSubmersiveOnAt_image h hO (hMO x hx) hΨ (hinjT x hx)
      (hcond x hx).1 (hcond x hx).2 fun e => by rw [hdΨ x hx]; exact hp _ e
  have hcompact : ∀ Q, Q ⊆ boxFamily σ.I → IsCompact Q →
      IsCompact (movePoint f '' σ.M ∩ Prod.snd ⁻¹' Q) := fun Q hQ hQc => by
    rw [← Set.image_inter_preimage]
    exact (σ.proper Q hQ hQc).image_of_continuousOn
      ((continuousOn_movePoint hMO hf).mono fun _ hz => hz.1)
  let τ : PBordSimplex R N n K l :=
    { I := σ.I
      M := movePoint f '' σ.M
      subset_box := by
        rintro _ ⟨x, hx, rfl⟩
        exact σ.subset_box x hx
      isBounded := hbdd
      isClosed := fun x hx hb =>
        have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
        mem_of_mem_closure_of_isCompact_inter_preimage (isOpen_boxes σ.I) hcompact hx hb
      proper := hcompact
      submersion := by
        rintro _ ⟨x, hx, rfl⟩
        exact (hsub (simplexProj r n l) (simplexProj R n l) _ x hx (fun _ _ => rfl)
          (σ.submersion x hx)).1
      cut_submersive := by
        rintro i k _ ⟨x, hx, rfl⟩ h1 h2
        exact (hsub (cutProj r n l i) (cutProj R n l i) _ x hx (fun _ _ => rfl)
          (σ.cut_submersive i k x hx h1 h2)).1 }
  refine ⟨τ, rfl, rfl, fun x hx v => ?_⟩
  have hT := (hsub (simplexProj r n l) (simplexProj R n l) _ x hx (fun _ _ => rfl)
    (σ.submersion x hx)).2
  unfold verticalSpace
  rw [Submodule.mem_comap, show τ.M = movePoint f '' σ.M from rfl, hT, Submodule.mem_map]
  constructor
  · rintro ⟨e, he, hev⟩
    rw [ContinuousLinearMap.coe_coe, hdΨ x hx] at hev
    have h0 : e.2.2 = 0 := congrArg (fun z : Ambient R n l => z.2.2) hev
    have heq : e = (e.1, e.2.1, 0) := Prod.ext rfl (Prod.ext rfl h0)
    refine ⟨(e.1, e.2.1), Submodule.mem_comap.2 ?_, ?_⟩
    · change ((e.1, e.2.1, 0) : Ambient r n l) ∈ _
      rwa [← heq]
    · rw [moveVec_apply, ← heq]
      exact Prod.ext (congrArg (fun z => z.1) hev :) (congrArg (fun z => z.2.1) hev :)
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(u.1, u.2, 0), Submodule.mem_comap.1 hu, by
      rw [ContinuousLinearMap.coe_coe, hdΨ x hx]; rfl⟩

variable {B : Type} {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
  {σ : PBordSimplex r (n - j) n K l} {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}

/-- The image of the graph of a structure: the points move by the map, the vectors by its
derivative, and the values stay. -/
theorem isBundleGraph_move (h : IsBundleGraph σ c G) (hO : IsOpen O)
    (hMO : ∀ x ∈ σ.M, x.toAmbient ∈ O) (hf : ContDiffOn ℝ ∞ f O)
    (hinj : Set.InjOn (movePoint f) σ.M)
    (hd : ∀ x ∈ σ.M, Set.InjOn (moveVec f x) (verticalSpace σ.M x))
    (hpos : ∀ x ∈ σ.M, (∀ p : Fin R, (p : ℕ) < c → 0 ≤ f x.toAmbient p) ↔
      ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p)
    (τ : PBordSimplex R (n - j) n K l) (hτ : τ.M = movePoint f '' σ.M)
    (hV : ∀ x ∈ σ.M, ∀ v, v ∈ verticalSpace τ.M (movePoint f x) ↔
      ∃ u ∈ verticalSpace σ.M x, moveVec f x u = v)
    {Φ : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l →
      GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l}
    (hΦ : ∀ x ∈ σ.M, ∀ u ∈ verticalSpace σ.M x, ∀ v,
      Φ ((x.toInf, (extendZero r u.1, u.2)), v) =
        (((movePoint f x).toInf, (extendZero R (moveVec f x u).1, (moveVec f x u).2)), v)) :
    IsBundleGraph τ c (Φ '' G) := by
  obtain ⟨F, hF, hlin, rfl⟩ := h
  have hex : ∀ q : cornerBundle τ.M c, ∃ p : cornerBundle σ.M c,
      movePoint f p.1.1 = q.1.1 ∧ moveVec f p.1.1 p.1.2 = q.1.2 := by
    intro q
    have hq : q.1.1 ∈ movePoint f '' σ.M := hτ ▸ q.2.1.1
    obtain ⟨x, hx, hxq⟩ := hq
    have hv : q.1.2 ∈ verticalSpace τ.M (movePoint f x) := hxq.symm ▸ q.2.1.2
    obtain ⟨u, hu, huq⟩ := (hV x hx _).1 hv
    refine ⟨⟨(x, u), ⟨hx, hu⟩, (hpos x hx).1 fun p hp => ?_⟩, hxq, huq⟩
    have := q.2.2 p hp
    rwa [← hxq] at this
  choose χ hχ₁ hχ₂ using hex
  have hχeq : ∀ (q : cornerBundle τ.M c) (p : cornerBundle σ.M c),
      movePoint f p.1.1 = q.1.1 → moveVec f p.1.1 p.1.2 = q.1.2 → χ q = p := by
    intro q p h1 h2
    have e1 : (χ q).1.1 = p.1.1 := hinj (χ q).2.1.1 p.2.1.1 ((hχ₁ q).trans h1.symm)
    have e2 : (χ q).1.2 ∈ verticalSpace σ.M p.1.1 := by
      rw [← e1]
      exact (χ q).2.1.2
    refine Subtype.ext (Prod.ext e1 (hd p.1.1 p.2.1.1 e2 p.2.1.2 ?_))
    rw [← e1, hχ₂ q, ← h2, e1]
  have hχpt : Continuous fun q : cornerBundle τ.M c => (χ q).1.1 := by
    refine continuous_iff_continuousAt.2 fun q W hW => ?_
    have h := eventually_mem_movePoint σ hMO hf hinj (χ q).2.1.1 hW
    rw [hχ₁ q] at h
    refine Filter.mem_map.2 (mem_of_superset
      ((continuous_fst.comp continuous_subtype_val).continuousAt.preimage_mem_nhds h)
      fun q' hq' => ?_)
    obtain ⟨z, ⟨hzM, hzW⟩, hz⟩ := hq' ⟨_, (χ q').2.1.1, hχ₁ q'⟩
    change (χ q').1.1 ∈ W
    rwa [← hinj hzM (χ q').2.1.1 (hz.trans (hχ₁ q').symm)]
  let P : cornerBundle τ.M c →
      ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) := fun q =>
    CobordismProgram.LongManifold.verticalProjection σ.M (χ q).1.1
  have hsubm : CobordismProgram.LongManifold.IsSubmersed (n - j) σ.M := σ.submersion
  have hχM : Continuous fun q : cornerBundle τ.M c => (⟨(χ q).1.1, (χ q).2.1.1⟩ : σ.M) :=
    hχpt.subtype_mk _
  have hP : Continuous P := by
    exact Continuous.comp
      (g := fun x : σ.M => CobordismProgram.LongManifold.verticalProjection σ.M x.1)
      (f := fun q : cornerBundle τ.M c => (⟨(χ q).1.1, (χ q).2.1.1⟩ : σ.M))
      (CobordismProgram.LongManifold.continuous_verticalProjection hsubm) hχM
  have hχvec : Continuous fun q : cornerBundle τ.M c => (χ q).1.2 := by
    refine EmbeddedFamily.continuous_of_injective_apply
      (A := fun q => ((moveVec f (χ q).1.1).comp (P q)).prod (ContinuousLinearMap.id ℝ _ - P q))
      (u := fun q => (q.1.2, 0)) ?_ ((continuous_snd.comp continuous_subtype_val).prodMk
        continuous_const) (fun q => ?_) fun q => ?_
    · have hA : Continuous fun q : cornerBundle τ.M c => moveVec f (χ q).1.1 := by
        have hDf : Continuous fun q : cornerBundle τ.M c =>
            fderiv ℝ f (χ q).1.1.toAmbient :=
          (hf.continuousOn_fderiv_of_isOpen hO (by simp)).comp_continuous
            (Total.continuous_toAmbient.comp hχpt) fun q => hMO _ (χ q).2.1.1
        exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
          ((hDf.clm_comp continuous_const).prodMk continuous_const)
      exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
        ((hA.clm_comp hP).prodMk (continuous_const.sub hP))
    · refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have h1 : moveVec f (χ q).1.1 (P q u) = 0 := congrArg Prod.fst hu
      have h2 : u - P q u = 0 := congrArg Prod.snd hu
      rw [← sub_eq_zero.1 h2] at h1
      have hmem : u ∈ verticalSpace σ.M (χ q).1.1 := (sub_eq_zero.1 h2).symm ▸
        CobordismProgram.LongManifold.verticalProjection_mem _ _
      exact hd _ (χ q).2.1.1 hmem (zero_mem _) (h1.trans (map_zero _).symm)
    · change (moveVec f (χ q).1.1 (P q (χ q).1.2), (χ q).1.2 - P q (χ q).1.2) = _
      rw [show P q (χ q).1.2 = (χ q).1.2 from
        CobordismProgram.LongManifold.verticalProjection_eq_self (χ q).2.1.2, hχ₂, sub_self]
  have hχc : Continuous χ :=
    continuous_induced_rng.2 (hχpt.prodMk hχvec)
  refine ⟨F ∘ χ, hF.comp hχc, fun y hy hypos => ?_, ?_⟩
  · rw [hτ] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hxpos := (hpos x hx).1 hypos
    obtain ⟨a, e, he⟩ := hlin x hx hxpos
    let L : verticalSpace σ.M x ≃ₗ[ℝ] verticalSpace τ.M (movePoint f x) :=
      LinearEquiv.ofBijective ((moveVec f x).toLinearMap.restrict
        fun u hu => (hV x hx _).2 ⟨u, hu, rfl⟩)
        ⟨fun u v h => Subtype.ext (hd x hx u.2 v.2 (congrArg Subtype.val h)), fun v => by
          obtain ⟨u, hu, huv⟩ := (hV x hx v.1).1 v.2
          exact ⟨⟨u, hu⟩, Subtype.ext huv⟩⟩
    refine ⟨a, L.symm.trans e, fun q hq => ?_⟩
    obtain ⟨⟨y, w⟩, hq'⟩ := q
    obtain rfl : y = movePoint f x := hq
    have hmem : (L.symm ⟨w, hq'.1.2⟩).1 ∈ verticalSpace σ.M x := (L.symm _).2
    have hw : moveVec f x (L.symm ⟨w, hq'.1.2⟩).1 = w :=
      congrArg Subtype.val (L.apply_symm_apply ⟨w, hq'.1.2⟩)
    have hχq := hχeq ⟨(movePoint f x, w), hq'⟩
      ⟨(x, (L.symm ⟨w, hq'.1.2⟩).1), ⟨hx, hmem⟩, hxpos⟩ rfl hw
    rw [Function.comp_apply, hχq]
    exact he _ rfl
  · ext z
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      rw [hΦ _ p.2.1.1 _ p.2.1.2]
      have hmem : (movePoint f p.1.1, moveVec f p.1.1 p.1.2) ∈ cornerBundle τ.M c :=
        ⟨⟨hτ ▸ Set.mem_image_of_mem _ p.2.1.1, (hV _ p.2.1.1 _).2 ⟨_, p.2.1.2, rfl⟩⟩,
          (hpos _ p.2.1.1).2 p.2.2⟩
      refine ⟨⟨_, hmem⟩, Prod.ext rfl ?_⟩
      exact congrArg F (hχeq ⟨_, hmem⟩ p rfl rfl)
    · rintro ⟨q, rfl⟩
      refine ⟨_, ⟨χ q, rfl⟩, ?_⟩
      rw [hΦ _ (χ q).2.1.1 _ (χ q).2.1.2, hχ₁, hχ₂]
      rfl

variable {I : ∀ d : Fin n, IntSimplex (K d) l}
  {Gs : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}

/-- The image of a stratum under a map of positions, with the doubles of the image. -/
theorem exists_stratum_move (σ : Fin m → PBordSimplex r (n - j) n K l)
    (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M))
    (hσ : ∀ β, (σ β).I = I ∧ IsBundleGraph (σ β) c (Gs β))
    (hO : IsOpen O) (hMO : ∀ β, ∀ x ∈ (σ β).M, x.toAmbient ∈ O) (hf : ContDiffOn ℝ ∞ f O)
    (hinj : Set.InjOn (movePoint f) (⋃ β, (σ β).M))
    (hd : ∀ β, ∀ x ∈ (σ β).M, Set.InjOn (moveVec f x) (verticalSpace (σ β).M x))
    (hbdd : ∀ β, Bornology.IsBounded (Prod.fst '' (movePoint f '' (σ β).M)))
    (hsym : ∀ β, IsWallSymmetric (movePoint f '' (σ β).M) c)
    (hpos : ∀ β, ∀ x ∈ (σ β).M, (∀ p : Fin R, (p : ℕ) < c → 0 ≤ f x.toAmbient p) ↔
      ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p)
    {Φ : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l →
      GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l}
    (hΦ : ∀ β, ∀ x ∈ (σ β).M, ∀ u ∈ verticalSpace (σ β).M x, ∀ v,
      Φ ((x.toInf, (extendZero r u.1, u.2)), v) =
        (((movePoint f x).toInf, (extendZero R (moveVec f x u).1, (moveVec f x u).2)), v)) :
    ∃ τ : Fin m → PBordSimplex R (n - j) n K l,
      Pairwise (Function.onFun Disjoint fun β => (τ β).M) ∧
      ∀ β, (τ β).I = I ∧ IsWallSymmetric (τ β).M c ∧ IsBundleGraph (τ β) c (Φ '' Gs β) ∧
        (τ β).M = movePoint f '' (σ β).M ∧
        ∀ x ∈ (σ β).M, ∀ v, v ∈ verticalSpace (τ β).M (movePoint f x) ↔
          ∃ u ∈ verticalSpace (σ β).M x, moveVec f x u = v := by
  have hinjβ : ∀ β, Set.InjOn (movePoint f) (σ β).M := fun β =>
    hinj.mono (Set.subset_iUnion (fun β => (σ β).M) β)
  have hex := fun β =>
    exists_pBordSimplex_move (σ β) hO (hMO β) hf (hinjβ β) (hd β) (hbdd β)
  choose τ hI hM hV using hex
  refine ⟨τ, fun β β' hne => ?_, fun β => ⟨(hI β).trans (hσ β).1, (hM β).symm ▸ hsym β,
    isBundleGraph_move (hσ β).2 hO (hMO β) hf (hinjβ β) (hd β) (hpos β) (τ β) (hM β) (hV β)
      (hΦ β), hM β, hV β⟩⟩
  change Disjoint (τ β).M (τ β').M
  rw [hM, hM, Set.disjoint_iff_inter_eq_empty, ← hinj.image_inter
    (Set.subset_iUnion (fun β => (σ β).M) β) (Set.subset_iUnion (fun β => (σ β).M) β'),
    Set.disjoint_iff_inter_eq_empty.1 (hdisj hne), Set.image_empty]

/-- The image of a stratum under a map of positions is a stratum. -/
theorem isBundleStratum_move (σ : Fin m → PBordSimplex r (n - j) n K l)
    (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M))
    (hσ : ∀ β, (σ β).I = I ∧ IsBundleGraph (σ β) c (Gs β))
    (hO : IsOpen O) (hMO : ∀ β, ∀ x ∈ (σ β).M, x.toAmbient ∈ O) (hf : ContDiffOn ℝ ∞ f O)
    (hinj : Set.InjOn (movePoint f) (⋃ β, (σ β).M))
    (hd : ∀ β, ∀ x ∈ (σ β).M, Set.InjOn (moveVec f x) (verticalSpace (σ β).M x))
    (hbdd : ∀ β, Bornology.IsBounded (Prod.fst '' (movePoint f '' (σ β).M)))
    (hsym : ∀ β, IsWallSymmetric (movePoint f '' (σ β).M) c)
    (hpos : ∀ β, ∀ x ∈ (σ β).M, (∀ p : Fin R, (p : ℕ) < c → 0 ≤ f x.toAmbient p) ↔
      ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p) :
    IsBundleStratum c I fun β => moveGraph f '' Gs β := by
  obtain ⟨τ, hdisjτ, hτ⟩ := exists_stratum_move σ hdisj hσ hO hMO hf hinj hd hbdd hsym hpos
    fun β x _ u _ v => moveGraph_apply f x u v
  exact ⟨R, τ, hdisjτ, fun β => ⟨(hτ β).1, (hτ β).2.1, (hτ β).2.2.1⟩⟩

variable {B' : Type} {E' : B' → Type} [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E')]

end CobordismSingularities.Extend
