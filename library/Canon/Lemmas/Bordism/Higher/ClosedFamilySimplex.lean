import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Framed bordisms given by families of embeddings

A smooth family over `ℝ^l` of embeddings of a compact framed manifold in `ℝ^r × ℝ^n`, bounded in
`ℝ^r` and lying strictly between the two intervals in every direction, is an `l`-simplex of the
level `(1, …, 1)` of the space of framed bordisms, whose graph consists of the pushed forward
vectors of the framing.

## Main definitions and results

* `HigherBord.familyGraph J F`: the graph.
* `HigherBord.exists_strSimplex_familyGraph`: the simplex.
-/

open Bundle Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

variable {r n l : ℕ}

/-- The point of the extended simplex with given coordinates after the first. -/
def timePoint (t : Fin l → ℝ) : ExtSimplex l :=
  ⟨Fin.cons (1 - ∑ i, t i) t, by simp [Fin.sum_cons]⟩

/-- Every point of the extended simplex is the point of its coordinates after the first. -/
theorem timePoint_tail (s : ExtSimplex l) : timePoint (fun i => s.1 i.succ) = s := by
  refine Subtype.ext (funext (Fin.cases ?_ fun i => ?_))
  · have h := s.2
    rw [Fin.sum_univ_succ] at h
    simp only [timePoint, Fin.cons_zero]
    linarith
  · simp [timePoint]

/-- The coordinates of the extended simplex depend smoothly on those after the first. -/
theorem contDiff_timePoint : ContDiff ℝ ∞ fun t : Fin l → ℝ => (timePoint t).1 := by
  refine contDiff_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [timePoint, Fin.cons_zero]
    fun_prop
  · simp only [timePoint, Fin.cons_succ]
    fun_prop

section Family

variable [NeZero n] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]

/-- The point at the time `t` of a family of maps to `ℝ^r × ℝ^n`. -/
def familyPoint (J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ)) (p : (Fin l → ℝ) × M) :
    Total r n l :=
  ((J p.1 p.2).1, (J p.1 p.2).2, timePoint p.1)

variable (r) in
/-- The graph of a family of maps of a framed manifold: at the image of every point the vector
`v` is the value of the image of the vector `F x v` of the framing. -/
def familyGraph (J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ))
    (F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x) :
    Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l) :=
  range fun q : ((Fin l → ℝ) × M) × EuclideanSpace ℝ (Fin n) =>
    (((familyPoint J q.1).toInf,
      extendZeroProd r n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J q.1.1) q.1.2
        (F q.1.2 q.2))),
      (⟨PUnit.unit, q.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))))

/-- The points under the graph of a family are its images. -/
theorem support_familyGraph (J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ))
    (F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x) :
    GraphInf.support (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (familyGraph r J F) =
      range fun p => (familyPoint J p).toInf := by
  ext y
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q.1, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, ⟨(p, 0), rfl⟩, rfl⟩

variable [CompactSpace M] [IsManifold (𝓡∂ n) ∞ M] [BoundarylessManifold (𝓡∂ n) M]

/-- A bounded smooth family of embeddings of a compact framed manifold between intervals is a
simplex of the space of framed bordisms with the pushed forward framing. -/
theorem exists_strSimplex_familyGraph (I : ∀ _ : Fin n, IntSimplex 1 l)
    (J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ))
    (hJ : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞
      (fun q : (Fin l → ℝ) × M => J q.1 q.2))
    (hinj : ∀ t, Injective (J t))
    (hd : ∀ t x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x))
    (hbdd : Bornology.IsBounded (range fun q : (Fin l → ℝ) × M => (J q.1 q.2).1))
    (hbtw : ∀ t x i, (I i).b 0 (timePoint t) < (J t x).2 i ∧
      (J t x).2 i < (I i).a (Fin.last 1) (timePoint t))
    (F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x)
    (hF : Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ n) M)) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n (fun _ => 1) l,
      σ.I = I ∧ σ.graphInf = familyGraph r J F := by
  let V := (Fin r → ℝ) × (Fin n → ℝ)
  have hJt : ∀ t, ContMDiff (𝓡∂ n) 𝓘(ℝ, V) ∞ (J t) := fun t =>
    (hJ.comp (contMDiff_const.prodMk contMDiff_id) :)
  -- the map to the ambient space
  let e : (Fin l → ℝ) × M → Ambient r n l := fun p => (familyPoint J p).toAmbient
  have he : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l) ∞ e :=
    ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ)).contMDiff.comp hJ).prodMk_space
      (((ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ)).contMDiff.comp hJ).prodMk_space
        (contDiff_timePoint.contMDiff.comp contMDiff_fst))
  have hpt : Continuous (familyPoint J) :=
    (continuous_fst.comp hJ.continuous).prodMk ((continuous_snd.comp hJ.continuous).prodMk
      ((contDiff_timePoint.continuous.comp continuous_fst).subtype_mk _))
  have einj : Injective e := fun p q h => by
    have h1 : p.1 = q.1 := funext fun i => by
      simpa [e, familyPoint, timePoint, Total.toAmbient] using
        congrFun (congrArg (fun z : Ambient r n l => z.2.2) h) i.succ
    refine Prod.ext h1 (hinj p.1 ?_)
    have h2 : ((J p.1 p.2).1, (J p.1 p.2).2) = ((J q.1 q.2).1, (J q.1 q.2).2) :=
      Prod.ext (congrArg (fun z : Ambient r n l => z.1) h)
        (congrArg (fun z : Ambient r n l => z.2.1) h)
    rw [h1] at h2 ⊢
    exact h2
  let tp : Ambient r n l →L[ℝ] (Fin l → ℝ) :=
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have htp : tp ∘ e = Prod.fst := funext fun p => funext fun i => by
    simp [tp, e, familyPoint, timePoint, Total.toAmbient]
  have hemb : IsClosedEmbedding e := by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap he.continuous einj ?_
    refine (isProperMap_of_comp_of_t2 he.continuous tp.continuous ?_).isClosedMap
    rw [htp]
    exact isProperMap_fst_of_compactSpace
  let ι : V →L[ℝ] Ambient r n l := (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.snd ℝ _ _).prod 0)
  -- the differential
  have hde0 : ∀ t x (v : TangentSpace (𝓡∂ n) x),
      mfderiv (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l) e (t, x) ((0 : Fin l → ℝ), v) =
        ι (mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J t) x v) := by
    intro t x v
    refine (mfderiv_prod_eq_add_apply (he.mdifferentiableAt (by simp))).trans ?_
    refine (congrArg (· + _) (map_zero _)).trans ((zero_add _).trans ?_)
    let g : V → Ambient r n l := fun u => ((0, 0, (timePoint t).1) : Ambient r n l) + ι u
    have hg : ∀ u, HasFDerivAt g ι u := fun u => ι.hasFDerivAt.const_add _
    have h : (fun z => e (t, z)) = g ∘ J t := funext fun z =>
      Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm (add_zero _).symm)
    have hc : mfderiv (𝓡∂ n) 𝓘(ℝ, Ambient r n l) (g ∘ J t) x =
        ι.comp (mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J t) x) := by
      rw [mfderiv_comp x (hg _).differentiableAt.mdifferentiableAt
        ((hJt t).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, (hg _).fderiv]
      rfl
    change mfderiv (𝓡∂ n) 𝓘(ℝ, Ambient r n l) (fun z => e (t, z)) x v = _
    rw [h]
    exact DFunLike.congr_fun hc v
  have htd : ∀ p w, tp (mfderiv (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l) e p w) =
      w.1 := by
    intro p w
    have hc := mfderiv_comp p ((tp.contMDiffAt (n := ∞)).mdifferentiableAt (by simp))
      (he.mdifferentiableAt (by simp) (x := p))
    rw [htp, mfderiv_fst, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hc
    exact (congrArg (fun L => L w) hc).symm
  have hvec : ∀ t x w, tp (mfderiv (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l) e (t, x) w)
      = 0 → mfderiv (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l) e (t, x) w =
        ι (mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J t) x w.2) := by
    intro t x w h
    rw [htd] at h
    obtain ⟨w₁, w₂⟩ := w
    subst h
    exact hde0 t x w₂
  have hde : ∀ p, Injective
      (mfderiv (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l) e p) := by
    rintro ⟨t, x⟩
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h1 : w.1 = 0 := (htd _ w).symm.trans (by rw [hw]; exact map_zero tp)
    have h2 := (hvec t x w (by rw [hw]; exact map_zero tp)).symm.trans hw
    have h3 : mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J t) x w.2 = 0 :=
      Prod.ext (congrArg (fun z : Ambient r n l => z.1) h2)
        (congrArg (fun z : Ambient r n l => z.2.1) h2)
    exact Prod.ext h1 ((injective_iff_map_eq_zero _).1 (hd t x) w.2 h3)
  have hfin : Module.finrank ℝ ((Fin l → ℝ) × EuclideanSpace ℝ (Fin n)) = n + l := by
    simp [Module.finrank_prod, add_comm]
  have hsub : IsSubmanifold (n + l) (range e) :=
    hfin ▸ isSubmanifold_range_of_isClosedEmbedding he hemb hde
  -- the tangent spaces
  let D : (Fin l → ℝ) × M → ((Fin l → ℝ) × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] Ambient r n l :=
    fun p => (mfderiv (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l) e p).toLinearMap
  have hker : ∀ p {c : ℕ} {G : Ambient r n l → Fin c → ℝ}, IsLocalEquation (range e) (e p) G →
      LinearMap.ker (fderiv ℝ G (e p) : Ambient r n l →ₗ[ℝ] Fin c → ℝ) =
        LinearMap.range (D p) := by
    intro p c G hG
    obtain ⟨hGs, hGsur, U, hUo, hpU, hUeq⟩ := id hG
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rintro _ ⟨w, rfl⟩
      have hev : (G ∘ e) =ᶠ[𝓝 p] fun _ => (0 : Fin c → ℝ) := by
        filter_upwards [(hUo.preimage he.continuous).mem_nhds hpU] with q hq
        exact (hUeq.subset ⟨mem_range_self q, hq⟩).1
      have hc := mfderiv_comp p (hGs.contMDiff.mdifferentiableAt (by simp))
        (he.mdifferentiableAt (by simp) (x := p))
      rw [hev.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv] at hc
      exact (congrArg (fun L => L w) hc).symm
    · rw [← tangentSpace_eq_ker hG (mem_range_self p),
        finrank_tangentSpace hsub (mem_range_self p),
        LinearMap.finrank_range_of_inj (f := D p) (hde p)]
      exact hfin
  let S : Set (Total r n l) := range (familyPoint J)
  have himg : Total.toAmbient '' S = range e := (range_comp _ _).symm
  have hclosed : IsClosed S := by
    have hinjA : Injective (Total.toAmbient (r := r) (d := n) (l := l)) := fun a b h =>
      Prod.ext (congrArg (fun z : Ambient r n l => z.1) h)
        (Prod.ext (congrArg (fun z : Ambient r n l => z.2.1) h)
          (Subtype.ext (congrArg (fun z : Ambient r n l => z.2.2) h)))
    rw [← preimage_image_eq S hinjA, himg]
    exact hemb.isClosed_range.preimage Total.continuous_toAmbient
  have hbddS : Bornology.IsBounded (Prod.fst '' S) := by
    rw [← range_comp]
    exact hbdd
  let τ : PBordSimplex r n n (fun _ => 1) l :=
    { I := I
      M := S
      subset_box := by
        rintro _ ⟨⟨t, x⟩, rfl⟩ i
        exact ⟨((I i).lt 0 _).trans (hbtw t x i).1,
          (hbtw t x i).2.trans ((I i).lt (Fin.last 1) _)⟩
      isBounded := hbddS
      isClosed := fun y hy _ => hclosed.closure_subset hy
      proper := fun _ hK hKc =>
        isCompact_inter_preimage_of_isBounded hbddS
          (fun y hy _ => hclosed.closure_subset hy) hK hKc
      submersion := by
        rintro _ ⟨p, rfl⟩
        obtain ⟨c, G, hc, hG⟩ := hsub (e p) (mem_range_self p)
        rw [himg]
        refine ⟨mem_range_self p, c, G, hc, hG, fun v hv => ?_, fun w hw => ?_⟩
        · refine hG.mem_simplexDirection (fun y hy => ?_) (mem_range_self p) hv
          obtain ⟨q, rfl⟩ := hy
          simpa [e, familyPoint, Total.toAmbient] using (timePoint q.1).2
        refine ⟨mfderiv (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l) e p
          ((fun i : Fin l => w i.succ), (0 : EuclideanSpace ℝ (Fin n))), ?_, ?_⟩
        · have hmem := (hker p hG).ge (LinearMap.mem_range_self (D p)
            ((fun i : Fin l => w i.succ), (0 : EuclideanSpace ℝ (Fin n))))
          exact hmem
        · -- the simplex coordinates of the image
          let tot : Ambient r n l →L[ℝ] ℝ := ∑ i, (ContinuousLinearMap.proj i).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
          have hsum : tot ∘ e = fun _ => (1 : ℝ) := funext fun q => by
            simpa [tot, e, familyPoint, Total.toAmbient] using (timePoint q.1).2
          set u := mfderiv (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l) e p
            ((fun i : Fin l => w i.succ), (0 : EuclideanSpace ℝ (Fin n))) with hu
          have hd1 : tot u = 0 := by
            have hc' := mfderiv_comp p ((tot.contMDiffAt (n := ∞)).mdifferentiableAt (by simp))
              (he.mdifferentiableAt (by simp) (x := p))
            rw [hsum, mfderiv_const, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hc'
            exact (DFunLike.congr_fun hc' _).symm
          have hd2 : ∀ i : Fin l, u.2.2 i.succ = w i.succ := fun i => congrFun (htd p _) i
          have htot : ∀ z : Ambient r n l, tot z = ∑ i, z.2.2 i := fun z => by simp [tot]
          have hd1' : ∑ i, u.2.2 i = 0 := (htot u).symm.trans hd1
          have hw' : ∑ i, w i = 0 := by simpa [simplexDirection] using hw
          refine funext (Fin.cases ?_ hd2)
          rw [Fin.sum_univ_succ] at hd1' hw'
          simp only [hd2] at hd1'
          exact show u.2.2 0 = w 0 by linarith
      cut_submersive := by
        rintro i j _ ⟨⟨t, x⟩, rfl⟩ h1 h2
        exfalso
        have h := hbtw t x i
        fin_cases j
        · exact absurd h2 (not_le.2 h.1)
        · exact absurd h1 (not_le.2 h.2) }
  -- the vertical spaces
  let L : (Fin l → ℝ) × M → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V := fun p =>
    (mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J p.1) p.2).toLinearMap.comp (F p.2).toLinearMap
  have hL : ∀ p, Injective (L p) := fun p => (hd p.1 p.2).comp (F p.2).injective
  have hvert : ∀ p, verticalSpace S (familyPoint J p) = LinearMap.range (L p) := by
    intro p
    obtain ⟨c, G, -, hG⟩ := hsub (e p) (mem_range_self p)
    have hT : tangentSpace (Total.toAmbient '' S) (familyPoint J p).toAmbient =
        LinearMap.range (D p) := by
      rw [himg]
      exact (tangentSpace_eq_ker hG (mem_range_self p)).trans (hker p hG)
    ext u
    rw [verticalSpace, Submodule.mem_comap, hT]
    change ((u.1, u.2, 0) : Ambient r n l) ∈ _ ↔ _
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨t, x⟩ := p
      change mfderiv (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l) e (t, x) w = _ at hw
      have h0 := hvec t x w (by rw [hw]; simp [tp]; rfl)
      rw [hw] at h0
      refine ⟨(F x).symm w.2, ?_⟩
      change mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J t) x (F x ((F x).symm w.2)) = u
      refine (congrArg (mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J t) x) ((F x).apply_symm_apply w.2)).trans ?_
      have h1 := congrArg (fun z : Ambient r n l => ((z.1, z.2.1) : V)) h0
      exact h1.symm
    · rintro ⟨v, rfl⟩
      exact ⟨((0 : Fin l → ℝ), F p.2 v), hde0 p.1 p.2 (F p.2 v)⟩
  have hemb' : IsEmbedding (familyPoint J) :=
    IsEmbedding.of_comp hpt Total.continuous_toAmbient hemb.isEmbedding
  let φ : (Fin l → ℝ) × M ≃ₜ S := hemb'.toHomeomorph
  have hφ : ∀ y : S, familyPoint J (φ.symm y) = y := fun y =>
    congrArg Subtype.val (φ.apply_symm_apply y)
  let triv : ∀ y : S, verticalSpace S (y : Total r n l) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := fun y =>
    (LinearEquiv.ofEq _ _ ((congrArg (verticalSpace S) (hφ y)).symm.trans (hvert _))).trans
      (LinearEquiv.ofInjective (L (φ.symm y)) (hL _)).symm
  have htriv : ∀ (y : S) (u : verticalSpace S (y : Total r n l)),
      L (φ.symm y) (triv y u) = u := fun y u =>
    congrArg Subtype.val ((LinearEquiv.ofInjective (L (φ.symm y)) (hL _)).apply_symm_apply _)
  -- the pushed forward framing is continuous
  have hLc : Continuous fun q : ((Fin l → ℝ) × M) × EuclideanSpace ℝ (Fin n) => L q.1 q.2 := by
    let G : (Fin l → ℝ) × M → V := fun p => J p.1 p.2
    have hG : Continuous fun ξ : TangentBundle (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) ((Fin l → ℝ) × M) =>
        (mfderiv (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, V) G ξ.1 ξ.2 : V) := by
      have h1 : Continuous (tangentMap (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, V) G) :=
        hJ.continuous_tangentMap (by simp)
      exact (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous).comp h1
    have hzero : Continuous fun t : Fin l → ℝ =>
        ((⟨t, 0⟩ : TangentBundle 𝓘(ℝ, Fin l → ℝ) (Fin l → ℝ))) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin l → ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    have hc : Continuous fun q : ((Fin l → ℝ) × M) × EuclideanSpace ℝ (Fin n) =>
        (equivTangentBundleProd 𝓘(ℝ, Fin l → ℝ) (Fin l → ℝ) (𝓡∂ n) M).symm
          ((⟨q.1.1, 0⟩ : TangentBundle 𝓘(ℝ, Fin l → ℝ) (Fin l → ℝ)),
            (⟨q.1.2, F q.1.2 q.2⟩ : TangentBundle (𝓡∂ n) M)) :=
      (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
        ((hzero.comp (continuous_fst.comp continuous_fst)).prodMk
          (hF.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    refine (hG.comp hc).congr fun q => ?_
    change mfderiv (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, V) G (q.1.1, q.1.2)
      ((0 : Fin l → ℝ), F q.1.2 q.2) = _
    refine (mfderiv_prod_eq_add_apply (hJ.mdifferentiableAt (by simp))).trans ?_
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  have hcoef : Continuous fun q : verticalBundle S => triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩ := by
    refine continuous_iff_continuousAt.2 fun q₀ => ?_
    obtain ⟨ρ, hρ⟩ := (L (φ.symm ⟨q₀.1.1, q₀.2.1⟩)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (hL _))
    let ρc : V →L[ℝ] EuclideanSpace ℝ (Fin n) := LinearMap.toContinuousLinearMap ρ
    let N : (Fin l → ℝ) × M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      fun p => LinearMap.toContinuousLinearMap (ρ.comp (L p))
    have hN : Continuous N := continuous_clm_apply.2 fun v =>
      ρc.continuous.comp (hLc.comp (continuous_id.prodMk continuous_const))
    have hN0 : N (φ.symm ⟨q₀.1.1, q₀.2.1⟩) = 1 :=
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun hρ v
    let P : verticalBundle S → (Fin l → ℝ) × M := fun q => φ.symm ⟨q.1.1, q.2.1⟩
    have hP : Continuous P := φ.symm.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    have hunit : ∀ᶠ q in 𝓝 q₀, IsUnit (N (P q)) :=
      ((hN.comp hP).continuousAt.preimage_mem_nhds
        (Units.isOpen.mem_nhds (show IsUnit (N (P q₀)) by rw [hN0]; exact isUnit_one)))
    have hinv : ContinuousAt (fun q => Ring.inverse (N (P q)) (ρc q.1.2)) q₀ := by
      refine ContinuousAt.clm_apply ?_
        (ρc.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
      refine ContinuousAt.comp (g := Ring.inverse) (f := N ∘ P) ?_ (hN.comp hP).continuousAt
      have h1 := NormedRing.inverse_continuousAt
        (1 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ)
      change ContinuousAt Ring.inverse (N (P q₀))
      rw [hN0]
      exact h1
    refine hinv.congr ?_
    filter_upwards [hunit] with q hq
    have h1 : N (P q) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) = ρc q.1.2 :=
      congrArg ρ (htriv _ _)
    rw [← h1]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ hq) _
  let σ : StrSimplex (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n (fun _ => 1) l :=
    StrSimplex.ofContinuous τ (fun _ => PUnit.unit) continuous_const triv
      ((Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin n))).continuous_iff.2
        (continuous_const.prodMk hcoef))
  refine ⟨σ, rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨⟨y, u⟩, hy, hu⟩, rfl⟩
    refine ⟨(φ.symm ⟨y, hy⟩, triv ⟨y, hy⟩ ⟨u, hu⟩), ?_⟩
    refine Prod.ext (Prod.ext (congrArg Total.toInf (hφ ⟨y, hy⟩)) ?_) rfl
    exact congrArg (extendZeroProd r n) (htriv ⟨y, hy⟩ ⟨u, hu⟩)
  · rintro ⟨⟨p, v⟩, rfl⟩
    have hy : familyPoint J p ∈ S := mem_range_self p
    have hu : L p v ∈ verticalSpace S (familyPoint J p) := by
      rw [hvert]
      exact LinearMap.mem_range_self _ v
    refine ⟨⟨(familyPoint J p, L p v), hy, hu⟩, Prod.ext rfl ?_⟩
    have hp : φ.symm ⟨familyPoint J p, hy⟩ = p := φ.symm_apply_apply p
    have h1 := htriv ⟨familyPoint J p, hy⟩ ⟨L p v, hu⟩
    rw [hp] at h1
    exact congrArg (TotalSpace.mk PUnit.unit) (hL p h1)

end Family

end HigherBord
