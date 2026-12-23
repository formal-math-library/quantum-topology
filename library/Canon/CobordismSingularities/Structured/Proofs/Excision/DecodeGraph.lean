import Canon.CobordismSingularities.Proofs.Excision.DecodeGraph
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.Members
import Canon.CobordismSingularities.Structured.Proofs.Excision.DecodeWalls
import Canon.CobordismSingularities.Structured.Proofs.Excision.OfShape
import Canon.CobordismSingularities.Structured.Proofs.Excision.PushValue
import Canon.Lemmas.Topology.VectorBundleSum

/-!
# The graphs of the strata of a smooth family of structured configurations

The points of the strata of a family of configurations of a structured shape, each with the
combinations of the vectors of a representative of its value and the same combinations of the
frame, form graphs; rotated representatives give the same pairs.  If the manifolds of the family
are those of a smooth tuple, the doubles of each codimension are smooth families and the graphs
are those of structures in the bundles on their orthants.  The structures are continuous because
representatives can be lifted continuously through the open map to classes.

## Main definitions

* `CobordismSingularities.Structured.Excision.memberRep v j β s r`: `r` represents the value of a
  stratum at the point `s` of its double.
* `CobordismSingularities.Structured.Excision.familyGraph v j β`: the graph of a stratum of a
  part.

## Main results

* `CobordismSingularities.Structured.Excision.IsConfigMember.mem_memberStrata_iff`: the strata of
  a member.
* `CobordismSingularities.Structured.Excision.isBundleStratum_familyGraph`: the graphs form strata.
* `CobordismSingularities.Structured.Excision.familyGraph_support`: they use the coordinates of
  the strata.
-/

open Bundle Set HigherBord Canon
open Canon.Bordism (inclLinear projLinear projLinear_inclLinear)
open CobordismSingularities.Excision (coordPart fold liftVector liftLinear IsStandIn placeCoord
  coordPart_placeCoord isStandIn_placeCoord continuous_placeCoord_toInf exists_value_of_mem
  exists_doubles_of_turn mem_part_of_tuple_iff map_eq_zero_of_mem_tangentSpace)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ}

/-- **The strata of a member**: the points of the orthant of a double over the standard point of
the sphere, with their values. -/
theorem IsConfigMember.mem_memberStrata_iff {Y : ConfigShape n k} (hk : k ≤ n)
    {μ : ConfigMember Y m K} (h : IsConfigMember μ) {β : Fin m} {y : ℕ → ℝ} {t : Fin n → ℝ}
    {w : ConfigValue Y} :
    ((y, t), w) ∈ memberStrata μ β ↔ (∀ q < k - codim w, 0 ≤ y q) ∧
      (placeCoord n (codim w) y, t) ∈ μ.base.part β ∧
      μ.value (placeCoord n (codim w) y, t) = some w := by
  constructor
  · rintro ⟨e, he, v, hv, heq⟩
    obtain rfl : w = v := congrArg Prod.snd heq
    obtain rfl : y = foldedCoord e.1 w :=
      congrArg (fun z : Canon.Bordism.Ambient n × ConfigValue Y ↦ z.1.1) heq
    obtain rfl : t = e.2 :=
      congrArg (fun z : Canon.Bordism.Ambient n × ConfigValue Y ↦ z.1.2) heq
    refine ⟨fun q hq ↦ by simp [foldedCoord, fold, hq], h.invariant β e he w hv _
      (isStandIn_placeCoord ((Nat.lt_succ_iff.1 w.1.isLt).trans hk) _) ?_⟩
    show fold (k - codim w) (coordPart n (placeCoord n (codim w) (foldedCoord e.1 w))) = _
    rw [coordPart_placeCoord]
    funext q
    simp only [foldedCoord, fold]
    split_ifs <;> simp
  · rintro ⟨hpos, he, hw⟩
    refine ⟨_, he, w, hw, Prod.ext (Prod.ext ?_ rfl) rfl⟩
    show y = fold (k - codim w) (coordPart n (placeCoord n (codim w) y))
    rw [coordPart_placeCoord]
    funext q
    simp only [fold]
    split_ifs with hq
    exacts [(abs_of_nonneg (hpos q hq)).symm, rfl]

/-- A map is continuous if it is continuous in a lift through an open surjection. -/
theorem continuous_of_lift {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {ρ : B → C} (hρ : IsOpenMap ρ)
    (hsurj : Function.Surjective ρ) {θ : A → C} (hθ : Continuous θ) {h : A → D}
    (hh : Continuous fun p : {p : A × B // ρ p.2 = θ p.1} ↦ h p.1.1) : Continuous h := by
  refine continuous_def.2 fun V hV ↦ isOpen_iff_mem_nhds.2 fun a ha ↦ ?_
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 (hV.preimage hh)
  obtain ⟨b, hb⟩ := hsurj (θ a)
  have hab : (a, b) ∈ W := (Set.ext_iff.1 hWV ⟨(a, b), hb⟩).2 ha
  obtain ⟨U₁, U₂, hU₁, hU₂, ha₁, hb₂, hsub⟩ := isOpen_prod_iff.1 hW a b hab
  refine Filter.mem_of_superset ((hU₁.inter ((hρ _ hU₂).preimage hθ)).mem_nhds
    ⟨ha₁, b, hb₂, hb⟩) ?_
  rintro a' ⟨ha', b', hb', he⟩
  exact (Set.ext_iff.1 hWV ⟨(a', b'), he⟩).1 (hsub ⟨ha', hb'⟩)

variable {X : StructuredShape n k}

/-- `r` represents the value of the stratum `j` of a part at the point `s` of its double. -/
def memberRep (v : ExtSimplex l → ConfigMember (ofShape X) m K) (j : Fin (k + 1)) (β : Fin m)
    (s : TotalInf n l) (r : StratumRep (ofShape X) j) : Prop :=
  ((s.1, s.2.1), mkValue j r) ∈ memberStrata (v s.2.2) β

/-- The graph of the stratum of codimension `j` of a part: over a point of the strata, the
combinations of the vectors of a representative of its value, with the same combinations of the
frame. -/
def familyGraph (v : ExtSimplex l → ConfigMember (ofShape X) m K) (j : Fin (k + 1))
    (β : Fin m) : Set (X.Graph j l) :=
  {z | ∃ r : StratumRep (ofShape X) j, memberRep v j β z.1.1 r ∧
    ∃ a : Fin (n - (j : ℕ)) → ℝ, z.1.2 = frameComb (j : ℕ) r.vec a ∧
      z.2 = ⟨r.frame.proj, ∑ q, a q • r.frame.basis q⟩}

/-- The combination of the vectors of a rotated frame is that of the frame with the coefficients
rotated back. -/
theorem mk_sum_smul_basis_smul {j : Fin (k + 1)}
    (g : Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ) (r : StratumRep (ofShape X) j)
    (a : Fin (n - (j : ℕ)) → ℝ) :
    (⟨(g • r).frame.proj, ∑ q, a q • (g • r).frame.basis q⟩ : (X.bundle j).Total) =
      ⟨r.frame.proj, ∑ q, frameSMul g⁻¹ a q • r.frame.basis q⟩ :=
  congrArg (TotalSpace.mk r.frame.proj) ((Finset.sum_congr rfl fun q _ ↦
    congrArg (a q • ·) (Bundle.rotateBasis_apply g r.frame.basis q)).trans
      (sum_smul_frameSMul g a r.frame.basis))

variable {v : ExtSimplex l → ConfigMember (ofShape X) m K} {q : StablePBordTuple n n m K l}

/-- At a point of a part over the standard point of the `j`-sphere the value has
codimension `j`. -/
theorem IsConfigMember.codim_eq {Y : ConfigShape n k} {μ : ConfigMember Y m K}
    (h : IsConfigMember μ) {j : ℕ} {β : Fin m} {y : ℕ → ℝ} {t : Fin n → ℝ}
    (he : (placeCoord n j y, t) ∈ μ.base.part β) {w : ConfigValue Y}
    (hw : μ.value (placeCoord n j y, t) = some w) : codim w = j :=
  Nat.cast_injective (R := ℝ) ((h.standIn β _ he w hw).tag.symm.trans (by simp [placeCoord]))

/-- **The doubles in a smooth family of structured configurations** are smooth families; a vector
is vertical for one when its lift is tangent to the member. -/
theorem exists_doubles (hk : k ≤ n) (hv : IsConfigFamily v)
    (hq : q.toFamily.member = fun s ↦ (v s).base) (j : Fin (k + 1)) :
    ∃ (R : ℕ) (τ : Fin m → PBordSimplex R (n - j) n K l), ∀ β, (τ β).I = q.1.1 ∧
      Total.toInf '' (τ β).M = {y | (placeCoord n j y.1, y.2.1) ∈ (v y.2.2).base.part β} ∧
      ∀ x ∈ (τ β).M, ∀ e : Canon.Bordism.Ambient n,
        (∃ u ∈ verticalSpace (τ β).M x, (extendZero R u.1, u.2) = e) ↔
          liftVector e ∈ Submodule.span ℝ (tangentConeAt ℝ (v x.2.2).base.union
            (placeCoord n j x.toInf.1, x.2.1)) := by
  refine exists_doubles_of_turn hq (show (j : ℕ) ≤ n by omega) (fun β s e he ↦
    let ⟨w, hw⟩ := exists_value_of_mem hv.fieldFamily he
    ⟨_, (hv.member s).standIn β _ he w hw⟩) fun β s e he hej z hz hzc ↦ ?_
  obtain ⟨w, hw⟩ := exists_value_of_mem hv.fieldFamily he
  have hc : (j : ℕ) = codim w :=
    Nat.cast_injective (R := ℝ) (hej.tag.symm.trans ((hv.member s).standIn β _ he w hw).tag)
  exact ((hv.member s).invariant β _ he w hw z (hc ▸ hz) (by simp only [foldedCoord, hzc])).1

/-- **The graph of a stratum is that of a structure in the bundle on the orthant of its
double.** -/
theorem isBundleGraph_familyGraph (hk : k ≤ n) (hv : IsConfigFamily v) (j : Fin (k + 1))
    (β : Fin m) {R : ℕ} (τ : PBordSimplex R (n - j) n K l)
    (hM : Total.toInf '' τ.M = {y | (placeCoord n j y.1, y.2.1) ∈ (v y.2.2).base.part β})
    (hV : ∀ x ∈ τ.M, ∀ e : Canon.Bordism.Ambient n,
      (∃ u ∈ verticalSpace τ.M x, (extendZero R u.1, u.2) = e) ↔
        liftVector e ∈ Submodule.span ℝ (tangentConeAt ℝ (v x.2.2).base.union
          (placeCoord n j x.toInf.1, x.2.1))) :
    IsBundleGraph τ (k - j) (familyGraph v j β) := by
  let P := {x : Total R n l // x ∈ τ.M ∧ ∀ p : Fin R, (p : ℕ) < k - j → 0 ≤ x.1 p}
  have hmem : ∀ x : P, (placeCoord n j x.1.toInf.1, x.1.2.1) ∈ (v x.1.2.2).base.part β :=
    fun x ↦ hM.subset ⟨x.1, x.2.1, rfl⟩
  have hpos : ∀ x : P, ∀ p < k - (j : ℕ), 0 ≤ x.1.toInf.1 p := fun x p hp ↦ by
    show 0 ≤ extendZero R x.1.1 p
    simp only [extendZero]
    split_ifs with hpR
    exacts [x.2.2 ⟨p, hpR⟩ hp, le_rfl]
  obtain ⟨w₀, hw₀c, hw₀⟩ := hv.fieldFamily.exists_value
  let w : P → ConfigValue (ofShape X) := fun x ↦ w₀ ⟨(_, x.1.2.2), mem_iUnion.2 ⟨β, hmem x⟩⟩
  have hwv : ∀ x : P, (v x.1.2.2).value (placeCoord n j x.1.toInf.1, x.1.2.1) = some (w x) :=
    fun x ↦ (hw₀ ⟨(_, x.1.2.2), mem_iUnion.2 ⟨β, hmem x⟩⟩).1
  have hwc : Continuous w := hw₀c.comp
    ((continuous_placeCoord_toInf.comp continuous_subtype_val).subtype_mk _)
  have hcodim : ∀ x : P, codim (w x) = j := fun x ↦
    (hv.member _).codim_eq (hmem x) (hwv x)
  have hcls : ∀ x : P, ∃ θ : StratumValue (ofShape X) j, w x = ⟨j, θ⟩ := fun x ↦ by
    obtain ⟨i, θ, hiθ⟩ : ∃ i θ, w x = ⟨i, θ⟩ := ⟨_, _, rfl⟩
    obtain rfl : i = j := Fin.ext ((congrArg codim hiθ).symm.trans (hcodim x))
    exact ⟨θ, hiθ⟩
  choose θ hθ using hcls
  have hθc : Continuous θ :=
    (Topology.IsEmbedding.sigmaMk (i := j)).continuous_iff.2 (hwc.congr hθ)
  have hval : ∀ (x : P) (r : StratumRep (ofShape X) j), Quotient.mk _ r = θ x →
      w x = mkValue j r := fun x r hr ↦ (hθ x).trans (hr ▸ rfl)
  -- the vectors of a representative
  let A : StratumRep (ofShape X) j →
      ((Fin (n - (j : ℕ)) → ℝ) →L[ℝ] (Fin R → ℝ) × (Fin n → ℝ)) := fun r ↦
    ∑ d : Fin (n - (j : ℕ)), ContinuousLinearMap.smulRightL ℝ _ _
      (ContinuousLinearMap.proj d : (Fin (n - (j : ℕ)) → ℝ) →L[ℝ] ℝ)
      (projLinear n R (r.vec (d.castLE (Nat.sub_le _ _))))
  have hAc : Continuous A := continuous_finsetSum _ fun d _ ↦
    (ContinuousLinearMap.continuous _).comp ((projLinear n R).continuous.comp
      ((continuous_apply _).comp Rep.continuous_frame_vec.snd))
  have hA' : ∀ r a, A r a = projLinear n R (frameComb (j : ℕ) r.vec a) :=
    fun r a ↦ by simp [A, frameComb]
  have hA : ∀ (x : P) (r : StratumRep (ofShape X) j), Quotient.mk _ r = θ x →
      Function.Injective (A r) ∧ ∀ a, A r a ∈ verticalSpace τ.M x.1 ∧
        inclLinear n R (A r a) = frameComb (j : ℕ) r.vec a := fun x r hr ↦ by
    obtain ⟨hli, hd, -⟩ := (hv.member _).frame β _ (hmem x) _ (hwv x) (by
      rw [hcodim x, coordPart_placeCoord]
      exact hpos x) j r (hval x r hr)
    have hincl : ∀ a, A r a ∈ verticalSpace τ.M x.1 ∧
        inclLinear n R (A r a) = frameComb (j : ℕ) r.vec a := fun a ↦ by
      obtain ⟨u, hu, hue⟩ := (hV x.1 x.2.1 (frameComb (j : ℕ) r.vec a)).2 (by
        have hm : ∀ e : Canon.Bordism.Ambient n, liftVector e = liftLinear n e := fun _ ↦ rfl
        simp only [hm, frameComb, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
        exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (hd _).1)
      have hue' := (inclLinear_eq u).trans hue
      have : A r a = u := by rw [hA', ← hue', projLinear_inclLinear]
      exact this ▸ ⟨hu, hue'⟩
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, hincl⟩
    exact funext (Fintype.linearIndependent_iff.1 hli a
      (show frameComb (j : ℕ) r.vec a = 0 by rw [← (hincl a).2, ha, map_zero]))
  choose r₀ hr₀ using fun x : P ↦ Quotient.exists_rep (θ x)
  have hiso : ∀ x : P, ∃ e : verticalSpace τ.M x.1 ≃ₗ[ℝ] (Fin (n - (j : ℕ)) → ℝ),
      ∀ u, A (r₀ x) (e u) = u.1 := fun x ↦ by
    obtain ⟨hinj, hmemA⟩ := hA x _ (hr₀ x)
    have : FiniteDimensional ℝ (verticalSpace τ.M x.1) := inferInstance
    let ψ : (Fin (n - (j : ℕ)) → ℝ) →ₗ[ℝ] verticalSpace τ.M x.1 :=
      (A (r₀ x)).toLinearMap.codRestrict _ fun a ↦ (hmemA a).1
    let e := LinearMap.linearEquivOfInjective ψ
      (fun a a' h ↦ hinj (congrArg Subtype.val h))
      (by rw [Module.finrank_fin_fun, τ.finrank_verticalSpace x.2.1])
    exact ⟨e.symm, fun u ↦ congrArg Subtype.val (e.apply_symm_apply u)⟩
  choose e he using hiso
  let prj : cornerBundle τ.M (k - j) → P := fun p ↦ ⟨p.1.1, p.2.1.1, p.2.2⟩
  have hprj : Continuous prj := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  let coeff : cornerBundle τ.M (k - j) → Fin (n - (j : ℕ)) → ℝ := fun p ↦
    e (prj p) ⟨p.1.2, p.2.1.2⟩
  let F : cornerBundle τ.M (k - j) → (X.bundle j).Total := fun p ↦
    ⟨(r₀ (prj p)).frame.proj, ∑ d, coeff p d • (r₀ (prj p)).frame.basis d⟩
  -- the value at a vector does not depend on the representative
  have hF : ∀ p r a, Quotient.mk _ r = θ (prj p) → A r a = p.1.2 →
      F p = ⟨r.frame.proj, ∑ d, a d • r.frame.basis d⟩ := fun p r a hr ha ↦ by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact (hr.trans (hr₀ (prj p)).symm))
    have hc : coeff p = frameSMul g⁻¹ a := by
      refine (hA (prj p) _ (hr₀ _)).1 ((he (prj p) _).trans (ha.symm.trans ?_))
      simp only [hA', Rep.smul_vec]
      exact congrArg _ (frameComb_padSMul g _ a)
    rw [mk_sum_smul_basis_smul]
    simp only [F, hc]
  have hFc : Continuous F := by
    refine continuous_of_lift (A := cornerBundle τ.M (k - j))
      (ρ := Quotient.mk (MulAction.orbitRel (Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ)
        (StratumRep (ofShape X) j)))
      isOpenMap_quotient_mk'_mul Quotient.mk_surjective (hθc.comp hprj) ?_
    choose c hc using fun p : {p : cornerBundle τ.M (k - j) × StratumRep (ofShape X) j //
        Quotient.mk _ p.2 = θ (prj p.1)} ↦ show ∃ a, A p.1.2 a = p.1.1.1.2 by
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
        (Quotient.exact (p.2.trans (hr₀ (prj p.1.1)).symm))
      refine ⟨frameSMul g (coeff p.1.1),
        Eq.trans ?_ (he (prj p.1.1) ⟨p.1.1.1.2, p.1.1.2.1.2⟩)⟩
      rw [← hg]
      simp only [hA', Rep.smul_vec]
      refine congrArg _ ((frameComb_padSMul g _ _).trans ?_)
      rw [← frameSMul_mul, inv_mul_cancel, frameSMul_one]
    have hp : Continuous fun p : {p : cornerBundle τ.M (k - j) × StratumRep (ofShape X) j //
        Quotient.mk _ p.2 = θ (prj p.1)} ↦ p.1.2 := continuous_snd.comp continuous_subtype_val
    have hcc : Continuous c :=
      EmbeddedFamily.continuous_of_injective_apply (hAc.comp hp)
        (continuous_snd.comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_subtype_val)))
        (fun p ↦ (hA _ _ p.2).1) hc
    have hfr := Rep.continuous_frame_vec.fst.comp hp
    refine (continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin (n - (j : ℕ))))
      (E := (X.bundle j).Fiber) Finset.univ (OrthonormalFrameB.continuous_proj.comp hfr)
      (c := fun d p ↦ c p d) (v := fun d p ↦ p.1.2.frame.basis d)
      (fun d _ ↦ (continuous_apply d).comp hcc)
      (fun d _ ↦ (OrthonormalFrameB.continuous_basis_apply d).comp hfr)).congr fun p ↦ ?_
    exact (hF p.1.1 p.1.2 (c p) p.2 (hc p)).symm
  refine ⟨F, hFc, fun x hx hx' ↦ ⟨(r₀ ⟨x, hx, hx'⟩).frame.proj,
    (e ⟨x, hx, hx'⟩).trans (r₀ ⟨x, hx, hx'⟩).frame.basis.toBasis.equivFun.symm,
    fun p hp ↦ ?_⟩, Set.ext fun z ↦ ?_⟩
  · obtain ⟨⟨y, u⟩, hyu⟩ := p
    obtain rfl : y = x := hp
    exact congrArg (TotalSpace.mk _) (by
      simp only [LinearEquiv.trans_apply, Module.Basis.equivFun_symm_apply,
        OrthonormalBasis.coe_toBasis]; rfl)
  constructor
  · rintro ⟨r, hr, a, hvec, hlab⟩
    obtain ⟨⟨⟨y, t, s⟩, d⟩, b⟩ := z
    obtain ⟨hypos, hym, hyv⟩ := ((hv.member s).mem_memberStrata_iff hk).1 hr
    obtain ⟨x, hx, hxy⟩ : ((y, t, s) : TotalInf n l) ∈ Total.toInf '' τ.M := by
      rw [hM]
      exact hym
    have hx' : ∀ p : Fin R, (p : ℕ) < k - j → 0 ≤ x.1 p := fun p hp ↦ by
      have : x.toInf.1 p = x.1 p := dif_pos p.2
      rw [← this, hxy]
      exact hypos p hp
    let x' : P := ⟨x, hx, hx'⟩
    have hwu : w x' = mkValue j r := by
      refine Option.some_injective _ ((hwv x').symm.trans (Eq.trans ?_ hyv))
      show (v x.2.2).value (placeCoord n j x.toInf.1, x.2.1) = _
      rw [show x.2 = (t, s) from congrArg Prod.snd hxy, hxy]
      rfl
    have hrθ : Quotient.mk _ r = θ x' :=
      (eq_of_heq (Sigma.mk.inj_iff.1 ((hθ x').symm.trans hwu)).2).symm
    obtain ⟨hAm, hAe⟩ := (hA x' r hrθ).2 a
    refine ⟨⟨(x, A r a), ⟨hx, hAm⟩, hx'⟩, Prod.ext (Prod.ext hxy ?_) ?_⟩
    · exact (inclLinear_eq _).symm.trans (hAe.trans hvec.symm)
    · exact (hF _ r a hrθ rfl).trans hlab.symm
  · rintro ⟨p, rfl⟩
    let x := prj p
    refine ⟨r₀ x, ((hv.member _).mem_memberStrata_iff hk).2 ?_, coeff p, ?_, rfl⟩
    · exact ⟨hpos x, hmem x, (hwv x).trans (congrArg some (hval x _ (hr₀ x)))⟩
    · refine (inclLinear_eq p.1.2).symm.trans ?_
      exact (congrArg (inclLinear n R) (he x ⟨p.1.2, p.2.1.2⟩).symm).trans
        ((hA x _ (hr₀ x)).2 _).2

/-- **The graphs of a smooth family of structured configurations form strata.** -/
theorem isBundleStratum_familyGraph (hk : k ≤ n) (hv : IsConfigFamily v)
    (hq : q.toFamily.member = fun s ↦ (v s).base) (j : Fin (k + 1)) :
    IsBundleStratum (k - (j : ℕ)) q.1.1 (familyGraph v j) := by
  obtain ⟨R, τ, hτ⟩ := exists_doubles hk hv hq j
  refine ⟨R, τ, fun β γ hne ↦ Disjoint.of_image (f := Total.toInf) ?_,
    fun β ↦ ⟨(hτ β).1, ?_, isBundleGraph_familyGraph hk hv j β (τ β) (hτ β).2.1 (hτ β).2.2⟩⟩
  · rw [(hτ β).2.1, (hτ γ).2.1]
    refine Set.disjoint_left.2 fun y hy hy' ↦ ?_
    exact Set.disjoint_left.1 (q.2.2 hne) ((mem_part_of_tuple_iff hq).1 hy)
      ((mem_part_of_tuple_iff hq).1 hy')
  · intro x hx p hp
    have hmem : (placeCoord n j x.toInf.1, x.2.1) ∈ (v x.2.2).base.part β :=
      (hτ β).2.1.subset ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := exists_value_of_mem hv.fieldFamily hmem
    have hc := (hv.member _).codim_eq hmem hw
    let y : Total R n l := (Function.update x.1 p (-(x.1 p)), x.2)
    have hfold : fold (k - j) y.toInf.1 = fold (k - j) x.toInf.1 := funext fun i ↦ by
      rcases eq_or_ne i p with rfl | hi
      · simp [fold, hp, y, Total.toInf, extendZero]
      · have : y.toInf.1 i = x.toInf.1 i := by
          show extendZero R _ i = extendZero R _ i
          simp only [extendZero]
          split_ifs with hiR
          · exact Function.update_of_ne (fun h ↦ hi (congrArg Fin.val h)) _ _
          · rfl
        simp only [fold, this]
    have hmem' := ((hv.member _).invariant β _ hmem w hw (placeCoord n j y.toInf.1)
      (hc ▸ isStandIn_placeCoord (show (j : ℕ) ≤ n by omega) _) (by
        show fold (k - codim w) _ = fold (k - codim w) _
        rw [hc, coordPart_placeCoord, coordPart_placeCoord, hfold])).1
    obtain ⟨y', hy', he⟩ : y.toInf ∈ Total.toInf '' (τ β).M := by
      rw [(hτ β).2.1]
      exact hmem'
    obtain rfl : y' = y := Total.toInf_injective he
    exact hy'

/-- **The graphs use only the coordinates of their strata.** -/
theorem familyGraph_support (hk : k ≤ n) (hv : IsConfigFamily v)
    (hq : q.toFamily.member = fun s ↦ (v s).base) (j : Fin (k + 1)) (β : Fin m)
    {z : X.Graph j l} (hz : z ∈ familyGraph v j β) {p : ℕ}
    (hp : p ∉ stratumCoords k (j : ℕ)) : z.1.1.1 p = 0 ∧ z.1.2.1 p = 0 := by
  obtain ⟨R, τ, hτ⟩ := exists_doubles hk hv hq j
  obtain ⟨hI, hM, hV⟩ := hτ β
  obtain ⟨F, -, -, hG⟩ := isBundleGraph_familyGraph hk hv j β (τ β) hM hV
  rw [hG] at hz
  obtain ⟨c, rfl⟩ := hz
  have hzero : ∀ x ∈ (τ β).M, x.toInf.1 p = 0 := fun x hx ↦ by
    have hmem : (placeCoord n j x.toInf.1, x.2.1) ∈ (v x.2.2).base.part β :=
      hM.subset ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := exists_value_of_mem hv.fieldFamily hmem
    have hc := (hv.member _).codim_eq hmem hw
    simpa [coordPart_placeCoord] using (hv.member _).support β _ hmem w hw p (hc ▸ hp)
  refine ⟨hzero _ c.2.1.1, ?_⟩
  show extendZero R c.1.2.1 p = 0
  by_cases hpR : p < R
  · simp only [extendZero, dif_pos hpR]
    exact map_eq_zero_of_mem_tangentSpace ((τ β).submersion _ c.2.1.1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R ↦ ℝ) ⟨p, hpR⟩).comp
        (ContinuousLinearMap.fst ℝ (Fin R → ℝ) _))
      (by
        rintro _ ⟨x, hx, rfl⟩
        have h := (hzero x hx).trans (hzero _ c.2.1.1).symm
        simpa [Total.toInf, extendZero, hpR, Total.toAmbient] using h)
      c.2.1.2
  · exact dif_neg hpR

end CobordismSingularities.Structured.Excision
