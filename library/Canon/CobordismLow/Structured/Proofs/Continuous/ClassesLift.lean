import Canon.CobordismLow.Structured.Proofs.Continuous.Classes

/-!
# Classes of tangential frames come from structured bordisms

Continuous admissible classes of orthonormal frames and vertical vectors on a smooth simplex of
bordisms define a structure on it: the map to the base is that of the frames, and a vertical
vector goes to the combination of the frame with its coefficients in the vectors.  Near a point
a continuous family of frames picks continuous representatives.  So the members with classes of
tuples of structured bordisms are exactly the smooth families of members with classes.

## Main results

* `CobordismLow.exists_structure_of_classes`
* `CobordismLow.exists_strMembers_eq`
-/

open Set Filter Bundle Canon Canon.Bordism HigherBord
open scoped Topology

namespace CobordismLow

variable {n m l r : ℕ} {k : Fin n → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] in
/-- The vectors of a pair of a frame and a tuple, moved to another frame of the same fibre, only
depend on the class of the pair. -/
theorem frameSMul_frameMatrix_congr (S : ∀ y, OrthonormalBasis (Fin n) ℝ (E y))
    {z z' : OrthonormalFrameB n E × (Fin n → Canon.Bordism.Ambient n)}
    (h : (structureClassSetoid (n := n) (OrthonormalFrameB n E)).r z z') :
    frameSMul (frameMatrix z.1.basis (S z.1.proj)) z.2 =
      frameSMul (frameMatrix z'.1.basis (S z'.1.proj)) z'.2 := by
  obtain ⟨g, hu, hv⟩ := h
  obtain ⟨u, v⟩ := z
  obtain ⟨u', v'⟩ := z'
  obtain rfl : g • u = u' := hu
  obtain rfl : frameSMul g v = v' := hv
  rw [← frameSMul_mul]
  refine congrArg (fun a ↦ frameSMul a v) (rotateBasis_injective u.basis ?_)
  show rotateBasis (frameMatrix u.basis (S u.proj)) u.basis =
    rotateBasis (frameMatrix (rotateBasis g u.basis) (S u.proj) * g) u.basis
  rw [rotateBasis_mul, rotateBasis_frameMatrix, rotateBasis_frameMatrix]

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- Moving the vectors of a class to frames continuous over an open set is continuous at the
classes over that set. -/
theorem continuousAt_frameSMul_frameMatrix (S : ∀ y, OrthonormalBasis (Fin n) ℝ (E y))
    {U : Set X} (hU : IsOpen U)
    (hS : ∀ j, ContinuousOn (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (S y j)) U)
    (z : OrthonormalFrameB n E × (Fin n → Canon.Bordism.Ambient n)) (hz : z.1.proj ∈ U) :
    ContinuousAt (Quotient.lift
      (fun z : OrthonormalFrameB n E × (Fin n → Canon.Bordism.Ambient n) ↦
        frameSMul (frameMatrix z.1.basis (S z.1.proj)) z.2)
      fun _ _ h ↦ frameSMul_frameMatrix_congr S h) (Quotient.mk _ z) := by
  refine isOpenQuotientMap_class.continuousAt_comp_iff.1 ?_
  have hopen : IsOpen {z : OrthonormalFrameB n E × (Fin n → Canon.Bordism.Ambient n) |
      z.1.proj ∈ U} := hU.preimage (OrthonormalFrameB.continuous_proj.comp continuous_fst)
  refine ContinuousOn.continuousAt (s := {z | z.1.proj ∈ U}) ?_ (hopen.mem_nhds hz)
  refine continuousOn_pi.2 fun j ↦ ?_
  show ContinuousOn (fun z : OrthonormalFrameB n E × (Fin n → Canon.Bordism.Ambient n) ↦
    ∑ i, (frameMatrix z.1.basis (S z.1.proj) : Matrix (Fin n) (Fin n) ℝ) j i • z.2 i) _
  refine continuousOn_finsetSum _ fun i _ ↦ ContinuousOn.smul
    (f := fun z : OrthonormalFrameB n E × (Fin n → Canon.Bordism.Ambient n) ↦
      (frameMatrix z.1.basis (S z.1.proj) : Matrix (Fin n) (Fin n) ℝ) j i)
    (g := fun z : OrthonormalFrameB n E × (Fin n → Canon.Bordism.Ambient n) ↦ z.2 i)
    ?_ ((continuous_apply i).comp continuous_snd).continuousOn
  exact ContinuousOn.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E)
    (b := fun z : OrthonormalFrameB n E × (Fin n → Canon.Bordism.Ambient n) ↦ z.1.proj)
    (v := fun z ↦ z.1.basis i) (w := fun z ↦ S z.1.proj j)
    ((OrthonormalFrameB.continuous_basis_apply i).comp continuous_fst).continuousOn
    ((hS j).comp (OrthonormalFrameB.continuous_proj.comp continuous_fst).continuousOn
      fun _ h ↦ h)

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- Independent vectors spanning the image of a space of vertical vectors, matched with a frame,
give an isomorphism of the space with the fibre of the frame. -/
theorem exists_linearEquiv_of_span_eq {y : X} (b : OrthonormalBasis (Fin n) ℝ (E y))
    {V : Submodule ℝ ((Fin r → ℝ) × (Fin n → ℝ))} {v : Fin n → Canon.Bordism.Ambient n}
    (hli : LinearIndependent ℝ v)
    (hspan : Submodule.span ℝ (range v) = V.map (inclLinear n r).toLinearMap) :
    ∃ e : V ≃ₗ[ℝ] E y, ∀ j,
      ((e.symm (b j)) : (Fin r → ℝ) × (Fin n → ℝ)) = projLinear n r (v j) ∧
        inclLinear n r (projLinear n r (v j)) = v j := by
  have hincl : ∀ j, inclLinear n r (projLinear n r (v j)) = v j := fun j ↦ by
    obtain ⟨a, -, ha⟩ := hspan.le (Submodule.subset_span (mem_range_self j))
    rw [← ha]
    exact congrArg _ (projLinear_inclLinear a)
  have hw : (inclLinear n r).toLinearMap ∘ (fun j ↦ projLinear n r (v j)) = v := funext hincl
  have hind : LinearIndependent ℝ fun j ↦ projLinear n r (v j) :=
    LinearIndependent.of_comp (inclLinear n r).toLinearMap (by rwa [hw])
  have hV : Submodule.span ℝ (range fun j ↦ projLinear n r (v j)) = V := by
    refine Submodule.map_injective_of_injective (f := (inclLinear n r).toLinearMap)
      (Function.LeftInverse.injective projLinear_inclLinear) ?_
    rw [Submodule.map_span, ← range_comp, hw]
    exact hspan
  let B : Module.Basis (Fin n) ℝ V :=
    (Module.Basis.span hind).map (LinearEquiv.ofEq _ _ hV)
  refine ⟨B.equiv b.toBasis (Equiv.refl _), fun j ↦ ⟨?_, hincl j⟩⟩
  have h : B.equiv b.toBasis (Equiv.refl _) (B j) = b j := by simp
  rw [← h, LinearEquiv.symm_apply_apply]
  simp [B, Module.Basis.span_apply]

/-- Continuous admissible classes on a simplex of bordisms come from a structure on it. -/
theorem exists_structure_of_classes (τ : PBordSimplex r n n k l) (c : τ.M → FrameClass n E)
    (hc : Continuous c) (hadm : ∀ x u v, c x = Quotient.mk _ (u, v) →
      LinearIndependent ℝ v ∧ Submodule.span ℝ (range v) =
        (verticalSpace τ.M x.1).map (inclLinear n r).toLinearMap) :
    ∃ (base : τ.M → X) (hbase : Continuous base)
      (triv : ∀ x : τ.M, verticalSpace τ.M x ≃ₗ[ℝ] E (base x))
      (hcont : Continuous fun q : verticalBundle τ.M ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (base ⟨q.1.1, q.2.1⟩)
          (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)),
      ∀ (x : τ.M) (b : OrthonormalBasis (Fin n) ℝ (E (base x))),
        strClass (StrSimplex.ofContinuous τ base hbase triv hcont) x b = c x := by
  have hout : ∀ x, Quotient.mk _ (c x).out = c x := fun x ↦ Quotient.out_eq _
  let u : τ.M → OrthonormalFrameB n E := fun x ↦ (c x).out.1
  let v : τ.M → Fin n → Canon.Bordism.Ambient n := fun x ↦ (c x).out.2
  have hv : ∀ x, LinearIndependent ℝ (v x) ∧ Submodule.span ℝ (range (v x)) =
      (verticalSpace τ.M x.1).map (inclLinear n r).toLinearMap :=
    fun x ↦ hadm x _ _ (hout x).symm
  choose triv htriv using fun x : τ.M ↦
    exists_linearEquiv_of_span_eq (u x).basis (hv x).1 (hv x).2
  let proj : FrameClass n E → X := Quotient.lift (fun z ↦ z.1.proj) fun z z' ⟨g, hg, _⟩ ↦ by
    show z.1.proj = z'.1.proj
    rw [← hg]
    rfl
  have hproj : ∀ x, proj (c x) = (u x).proj := fun x ↦ congrArg proj (hout x).symm
  have hbase : Continuous fun x ↦ (u x).proj :=
    ((Continuous.quotient_lift (OrthonormalFrameB.continuous_proj.comp continuous_fst) _).comp
      hc).congr hproj
  have hcont : Continuous fun q : verticalBundle τ.M ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (u ⟨q.1.1, q.2.1⟩).proj
        (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) := by
    have hpt : Continuous fun q : verticalBundle τ.M ↦ (⟨q.1.1, q.2.1⟩ : τ.M) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
    obtain ⟨U, hU, hq₀, S, hS⟩ := OrthonormalFrameB.exists_continuousOn_frames (n := n) (E := E)
      (u ⟨q₀.1.1, q₀.2.1⟩).proj
    let W : Set (verticalBundle τ.M) := {q | (u ⟨q.1.1, q.2.1⟩).proj ∈ U}
    refine ContinuousOn.continuousAt (s := W) ?_ ((hU.preimage (hbase.comp hpt)).mem_nhds hq₀)
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    let f : OrthonormalFrameB n E × (Fin n → Canon.Bordism.Ambient n) →
        Fin n → Canon.Bordism.Ambient n := fun z ↦
      frameSMul (frameMatrix z.1.basis (S z.1.proj)) z.2
    let Φ : FrameClass n E → Fin n → Canon.Bordism.Ambient n :=
      Quotient.lift f fun _ _ h ↦ frameSMul_frameMatrix_congr S h
    have hΦ : ∀ z : OrthonormalFrameB n E × (Fin n → Canon.Bordism.Ambient n), z.1.proj ∈ U →
        ContinuousAt Φ (Quotient.mk _ z) := continuousAt_frameSMul_frameMatrix S hU hS
    let x : W → τ.M := fun q ↦ ⟨q.1.1.1, q.1.2.1⟩
    have hx : Continuous x := hpt.comp continuous_subtype_val
    have hΦc : Continuous fun q : W ↦ Φ (c (x q)) :=
      continuous_iff_continuousAt.2 fun q ↦ by
        refine ContinuousAt.comp (g := Φ) ?_ (hc.comp hx).continuousAt
        show ContinuousAt Φ (c (x q))
        rw [← hout (x q)]
        exact hΦ _ q.2
    have hsym : ∀ (q : W) j, ((triv (x q)).symm (S (u (x q)).proj j) :
        (Fin r → ℝ) × (Fin n → ℝ)) = projLinear n r (Φ (c (x q)) j) := fun q j ↦ by
      have h1 : Φ (c (x q)) = f (u (x q), v (x q)) := congrArg Φ (hout (x q)).symm
      rw [h1]
      conv_lhs => rw [← rotateBasis_frameMatrix (u (x q)).basis (S (u (x q)).proj),
        rotateBasis_apply]
      simp only [f, frameSMul, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
        (htriv _ _).1, v]
    let a : W → Fin n → ℝ := fun q j ↦
      (S (u (x q)).proj).repr (triv (x q) ⟨q.1.1.2, q.1.2.2⟩) j
    have hsum : ∀ q : W, ∑ j, a q j • S (u (x q)).proj j = triv (x q) ⟨q.1.1.2, q.1.2.2⟩ :=
      fun q ↦ (S (u (x q)).proj).sum_repr _
    have ha : Continuous a := by
      refine continuous_coordinates (fun q j ↦ projLinear n r (Φ (c (x q)) j))
        (continuous_pi fun j ↦ (projLinear n r).continuous.comp ((continuous_apply j).comp hΦc))
        (fun q ↦ ?_) (fun q : W ↦ q.1.1.2)
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) a fun q ↦ ?_
      · rw [show (fun j ↦ projLinear n r (Φ (c (x q)) j)) =
            (verticalSpace τ.M (x q).1).subtype ∘ (triv (x q)).symm ∘
              (S (u (x q)).proj).toBasis from funext fun j ↦ by simp [hsym]]
        exact ((S (u (x q)).proj).toBasis.linearIndependent.map' (triv (x q)).symm.toLinearMap
          (LinearEquiv.ker _)).map' _ (Submodule.ker_subtype _)
      · simp only [← hsym, ← Submodule.coe_smul, ← Submodule.coe_sum, ← map_smul, ← map_sum,
          hsum, LinearEquiv.symm_apply_apply]
    exact (continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E) (Y := W)
      (Finset.univ : Finset (Fin n)) (f := fun q ↦ (u (x q)).proj) (hbase.comp hx)
      (c := fun j q ↦ a q j) (v := fun j q ↦ S (u (x q)).proj j)
      (fun j _ ↦ (continuous_apply j).comp ha)
      (fun j _ ↦ (hS j).comp_continuous (hbase.comp hx) fun q ↦ q.2)).congr
        fun q ↦ congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) _) (hsum q)
  refine ⟨fun x ↦ (u x).proj, hbase, triv, hcont, fun x b ↦ ?_⟩
  refine (strClass_eq (σ := StrSimplex.ofContinuous τ (fun x ↦ (u x).proj) hbase triv hcont) x b
    (u x).basis).trans ?_
  refine Eq.trans (congrArg (Quotient.mk _) (a₂ := (c x).out) ?_) (hout x)
  refine Prod.ext rfl (funext fun j ↦ ?_)
  show inclLinear n r _ = v x j
  rw [← (htriv x j).2]
  exact congrArg _ (htriv x j).1

/-- A smooth family of members with classes comes from a tuple of structured bordisms. -/
theorem exists_strMembers_eq
    {v : ExtSimplex l → FieldMember (structureClassType n (OrthonormalFrameB n E)) m k}
    (hv : IsFieldMemberFamily v) {T : StablePBordTuple n n m k l}
    (hT : T.toFamily.member = fun s ↦ (v s).base) :
    ∃ p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k l, strMembers p = v := by
  obtain ⟨-, hnone, w, hw, hwv⟩ := hv
  have hmem : ∀ q, q ∈ T.toFamily.total → q.1 ∈ (v q.2).base.union := fun q hq ↦ by
    rw [← congrFun hT q.2]
    exact ParamFamily.mem_union_member.2 hq
  obtain ⟨r, hσ⟩ := T.2.1
  choose σ hσI hσM using hσ
  have hpart : ∀ β, T.toFamily.part β = paramBundle (Total.toInf '' (σ β).M) := fun β ↦
    congrArg paramBundle (hσM β).symm
  have hincl : ∀ β (x : (σ β).M),
      paramIncl r ((x.1.1, x.1.2.1), x.1.2.2) ∈ T.toFamily.part β := fun β x ↦ by
    rw [hpart]
    exact ⟨x.1, x.2, rfl⟩
  let c : ∀ β, (σ β).M → FrameClass n E := fun β x ↦
    w ⟨paramIncl r ((x.1.1, x.1.2.1), x.1.2.2), hmem _ (mem_iUnion.2 ⟨β, hincl β x⟩)⟩
  have hc : ∀ β, Continuous (c β) := fun β ↦ hw.comp ((((continuous_paramIncl r).comp
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))).comp continuous_subtype_val).subtype_mk _)
  have hadm : ∀ β (x : (σ β).M) (u : OrthonormalFrameB n E)
      (a : Fin n → Canon.Bordism.Ambient n), c β x = Quotient.mk _ (u, a) →
      LinearIndependent ℝ a ∧ Submodule.span ℝ (range a) =
        (verticalSpace (σ β).M x.1).map (inclLinear n r).toLinearMap := fun β x u a h ↦ by
    obtain ⟨hli, hspan⟩ := (hwv _).2 u a h
    refine ⟨hli, hspan.trans ?_⟩
    rw [← congrFun hT, ← T.toFamily.paramTangent_total_eq_span,
      T.toFamily.paramTangent_total (hincl β x), hpart,
      paramTangent_paramIncl fun _ hv _ hj ↦ eq_zero_of_mem_paramBundle hv hj,
      paramIncl_preimage_paramBundle,
      span_tangentConeAt_eq_verticalSpace x.2 ((σ β).submersion x.1 x.2)]
  choose base hbase triv hcont hcls using
    fun β ↦ exists_structure_of_classes (σ β) (c β) (hc β) (hadm β)
  let τ : ∀ β, StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k l := fun β ↦
    StrSimplex.ofContinuous (σ β) (base β) (hbase β) (triv β) (hcont β)
  have hsupp : ∀ β, GraphInf.support (EuclideanSpace ℝ (Fin n)) E (τ β).graphInf = T.1.2 β :=
    fun β ↦ (τ β).image_graphInf.trans (hσM β)
  let p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k l :=
    ⟨(T.1.1, fun β ↦ (τ β).graphInf), ⟨r, fun β ↦ ⟨τ β, hσI β, rfl⟩⟩, fun β γ h ↦ by
      show Disjoint (GraphInf.support _ _ _) (GraphInf.support _ _ _)
      rw [hsupp, hsupp]
      exact T.2.2 h⟩
  have hp : p.forget = T := Subtype.ext (Prod.ext rfl (funext hsupp))
  refine ⟨p, funext fun s ↦ FieldMember.ext ?_ (funext fun e ↦ ?_)⟩
  · show p.forget.toFamily.member s = _
    rw [hp]
    exact congrFun hT s
  · by_cases he : (e, s) ∈ p.forget.toFamily.total
    · rw [strMembers_value p he, (hwv ⟨(e, s), hmem _ (hp ▸ he)⟩).1]
      obtain ⟨β, hβ⟩ := mem_iUnion.1 (hp ▸ he : (e, s) ∈ T.toFamily.total)
      rw [hpart] at hβ
      obtain ⟨x, hx, hxq⟩ := hβ
      obtain ⟨b⟩ := nonempty_fibreBasis (n := n) (E := E) (base β ⟨x, hx⟩)
      refine congrArg some ((classAt_eq (β := β) (σ := τ β) rfl (x := ⟨x, hx⟩) hxq b).trans
        ((hcls β ⟨x, hx⟩ b).trans (congrArg w (Subtype.ext ?_))))
      exact Prod.ext (Prod.ext (congrArg Prod.fst hxq : extendZero r x.1 = e.1)
        (congrArg (fun y : TotalInf n l ↦ y.2.1) hxq :))
        (congrArg (fun y : TotalInf n l ↦ y.2.2) hxq :)
    · have h1 : e ∉ (p.forget.toFamily.member s).union := fun h ↦
        he (ParamFamily.mem_union_member.1 h)
      have h2 : (v s).value e = none := hnone s e fun h ↦ h1 (by
        rw [hp, congrFun hT s]
        exact h)
      simp only [strMembers, withValue]
      rw [dif_neg h1, h2]

end CobordismLow
