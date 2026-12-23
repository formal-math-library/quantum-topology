import Canon.CobordismLow.Structured.Proofs.Continuous.FieldMember
import Canon.Lemmas.Topology.OrthonormalFrameTrivial

/-!
# The classes of tangential frames of tuples of structured bordisms

At a point of a bordism with a structure in a vector bundle with inner products an orthonormal
frame of the fibre over the point and its preimage among the vertical tangent vectors form a
class for the orthogonal group which does not depend on the frame.  So a tuple of structured
bordisms gives a family of members with such classes, and determines it injectively.

## Main definitions

* `CobordismLow.strVec`, `CobordismLow.strClass`: the vectors and the class at a point.
* `CobordismLow.classAt`: the class at a point of a tuple.
* `CobordismLow.strMembers`: the family of members with classes of a tuple.

## Main results

* `CobordismLow.isFieldMemberFamily_strMembers`
* `CobordismLow.strMembers_injective`
-/

open Set Filter Bundle Canon Canon.Bordism HigherBord
open scoped Topology

namespace CobordismLow

variable {n m l r : ℕ} {k : Fin n → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

variable (n E) in
/-- The classes of orthonormal frames of a bundle with tuples of vectors. -/
abbrev FrameClass : Type :=
  Quotient (structureClassSetoid (n := n) (OrthonormalFrameB n E))

variable {σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k l}

variable (σ) in
/-- The preimage of a frame of the fibre among the vertical tangent vectors, in `ℝ^∞ × ℝ^n`. -/
noncomputable def strVec (x : σ.M) (b : OrthonormalBasis (Fin n) ℝ (E (σ.base x))) :
    Fin n → Canon.Bordism.Ambient n := fun j ↦
  inclLinear n r ((σ.triv x).symm (b j) : verticalSpace σ.M x.1)

variable (σ) in
/-- The class of a frame of the fibre and its preimage. -/
noncomputable def strClass (x : σ.M) (b : OrthonormalBasis (Fin n) ℝ (E (σ.base x))) :
    FrameClass n E :=
  Quotient.mk _ (OrthonormalFrameB.mk (σ.base x) b, strVec σ x b)

/-- A combination of the vectors of a basis is the image of the combination in the fibre. -/
theorem sum_smul_strVec (x : σ.M) (b : OrthonormalBasis (Fin n) ℝ (E (σ.base x)))
    (c : Fin n → ℝ) : ∑ j, c j • strVec σ x b j =
      inclLinear n r ((σ.triv x).symm (∑ j, c j • b j) : verticalSpace σ.M x.1) := by
  simp only [strVec, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]

/-- Rotating a basis rotates its vectors. -/
theorem frameSMul_strVec (g : Matrix.orthogonalGroup (Fin n) ℝ) (x : σ.M)
    (b : OrthonormalBasis (Fin n) ℝ (E (σ.base x))) :
    frameSMul g (strVec σ x b) = strVec σ x (rotateBasis g b) := funext fun j ↦ by
  simp only [frameSMul, sum_smul_strVec, ← rotateBasis_apply]
  rfl

/-- The class does not depend on the frame. -/
theorem strClass_eq (x : σ.M) (b b' : OrthonormalBasis (Fin n) ℝ (E (σ.base x))) :
    strClass σ x b = strClass σ x b' :=
  Quotient.sound ⟨frameMatrix b b',
    congrArg (OrthonormalFrameB.mk (σ.base x)) (rotateBasis_frameMatrix b b'),
    (frameSMul_strVec _ x b).trans (by rw [rotateBasis_frameMatrix])⟩

/-- The representatives of the class at a point are the frames with their preimages. -/
theorem exists_basis_of_strClass_eq {x : σ.M} {b : OrthonormalBasis (Fin n) ℝ (E (σ.base x))}
    {u : OrthonormalFrameB n E} {v : Fin n → Canon.Bordism.Ambient n}
    (h : strClass σ x b = Quotient.mk _ (u, v)) :
    ∃ b', u = OrthonormalFrameB.mk (σ.base x) b' ∧ v = strVec σ x b' := by
  obtain ⟨g, hu, hv⟩ := Quotient.exact h
  exact ⟨rotateBasis g b, hu.symm, hv.symm.trans (frameSMul_strVec g x b)⟩

/-- The vectors of a frame at a point are linearly independent and span the vertical tangent
space. -/
theorem linearIndependent_strVec (x : σ.M) (b : OrthonormalBasis (Fin n) ℝ (E (σ.base x))) :
    LinearIndependent ℝ (strVec σ x b) ∧ Submodule.span ℝ (range (strVec σ x b)) =
      (verticalSpace σ.M x.1).map (inclLinear n r).toLinearMap := by
  set L : E (σ.base x) →ₗ[ℝ] Canon.Bordism.Ambient n := (inclLinear n r).toLinearMap ∘ₗ
    (verticalSpace σ.M x.1).subtype ∘ₗ (σ.triv x).symm.toLinearMap with hL
  have hfun : strVec σ x b = L ∘ b.toBasis := funext fun j ↦ by simp [strVec, hL]
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.2
    ((Function.LeftInverse.injective projLinear_inclLinear).comp
      (Subtype.val_injective.comp (σ.triv x).symm.injective))
  refine ⟨hfun ▸ b.toBasis.linearIndependent.map' L hker, ?_⟩
  rw [hfun, range_comp, ← Submodule.map_span, b.toBasis.span_eq, Submodule.map_top, hL,
    LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    Submodule.range_subtype]

/-- The graph of a structured simplex, by its structure maps. -/
theorem mem_graphInf_iff {z : GraphInf (EuclideanSpace ℝ (Fin n)) E n l} :
    z ∈ σ.graphInf ↔ ∃ x : σ.M, ∃ w : verticalSpace σ.M x.1,
      z = ((x.1.toInf, inclLinear n r w), TotalSpace.mk' _ (σ.base x) (σ.triv x w)) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩,
      Prod.ext (Prod.ext rfl (inclLinear_eq q.1.2).symm) rfl⟩
  · rintro ⟨x, w, rfl⟩
    exact ⟨⟨(x.1, w.1), x.2, w.2⟩, Prod.ext (Prod.ext rfl (inclLinear_eq w.1).symm) rfl⟩

section Tuple

variable (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k l)

/-- A member lies over the manifold of a structured simplex. -/
theorem exists_strSimplex (β : Fin m) :
    ∃ (r : ℕ) (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k l),
      σ.I = p.1.1 ∧ σ.graphInf = p.1.2 β ∧
      p.forget.toFamily.part β = paramBundle (Total.toInf '' σ.M) := by
  obtain ⟨r, h⟩ := p.2.1
  obtain ⟨σ, hI, hG⟩ := h β
  refine ⟨r, σ, hI, hG, congrArg paramBundle ?_⟩
  show GraphInf.support _ _ (p.1.2 β) = _
  rw [← hG]
  exact σ.image_graphInf

/-- A point of a part comes from a point of the structured bordism. -/
theorem exists_strPoint {β : Fin m}
    (hM : p.forget.toFamily.part β = paramBundle (Total.toInf '' σ.M))
    {q : Canon.Bordism.Ambient n × ExtSimplex l} (hq : q ∈ p.forget.toFamily.part β) :
    ∃ x : σ.M, x.1.toInf = FramedTuple.pointInf q := by
  rw [hM] at hq
  obtain ⟨x, hx, hxq⟩ := hq
  exact ⟨⟨x, hx⟩, hxq⟩

/-- A pair of a frame and vectors represents the class of a tuple at a point when every
combination of the vectors goes to the combination of the frame. -/
def IsRepAt (q : Canon.Bordism.Ambient n × ExtSimplex l)
    (x : OrthonormalFrameB n E × (Fin n → Canon.Bordism.Ambient n)) : Prop :=
  ∃ β, ∀ c : Fin n → ℝ, ((FramedTuple.pointInf q, ∑ j, c j • x.2 j),
    TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x.1.proj (∑ j, c j • x.1.basis j)) ∈ p.1.2 β

variable {p} in
/-- A representative at a point of a member is a frame at this point with its preimage. -/
theorem exists_basis_of_isRepAt {β : Fin m} (hG : σ.graphInf = p.1.2 β) {x : σ.M}
    {q : Canon.Bordism.Ambient n × ExtSimplex l} (hx : x.1.toInf = FramedTuple.pointInf q)
    {u : OrthonormalFrameB n E} {v : Fin n → Canon.Bordism.Ambient n}
    (h : IsRepAt p q (u, v)) :
    ∃ b, u = OrthonormalFrameB.mk (σ.base x) b ∧ v = strVec σ x b := by
  obtain ⟨γ, hγ⟩ := h
  obtain rfl : γ = β := by
    by_contra hne
    refine Set.disjoint_left.1 (p.2.2 hne) ⟨_, hγ 0, rfl⟩ ?_
    show FramedTuple.pointInf q ∈ GraphInf.support _ _ (p.1.2 β)
    rw [← hG, ← hx]
    exact σ.image_graphInf.symm.le ⟨x.1, x.2, rfl⟩
  have key : ∀ c : Fin n → ℝ, ∃ w : verticalSpace σ.M x.1,
      ∑ j, c j • v j = inclLinear n r w ∧
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) u.proj (∑ j, c j • u.basis j) =
        TotalSpace.mk' _ (σ.base x) (σ.triv x w) := fun c ↦ by
    obtain ⟨x', w, hz⟩ := mem_graphInf_iff.1 (hG.symm ▸ hγ c)
    obtain rfl : x' = x := Subtype.ext (Total.toInf_injective
      ((congrArg (fun z ↦ z.1.1) hz).symm.trans hx.symm :))
    exact ⟨w, (congrArg (fun z ↦ z.1.2) hz :), (congrArg Prod.snd hz :)⟩
  obtain ⟨y, b⟩ := u
  obtain ⟨w₀, -, h₀⟩ := key 0
  obtain rfl : y = σ.base x := congrArg TotalSpace.proj h₀
  refine ⟨b, rfl, funext fun i ↦ ?_⟩
  obtain ⟨w, hw, hz⟩ := key (Pi.single i 1)
  have hz' : (b i : E (σ.base x)) = σ.triv x w := by
    have h1 := TotalSpace.mk_inj.1 hz
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h1
    exact h1
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hw
  rw [strVec, hz', LinearEquiv.symm_apply_apply]
  exact hw

end Tuple

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- Every fibre has an orthonormal basis. -/
theorem nonempty_fibreBasis (y : X) : Nonempty (OrthonormalBasis (Fin n) ℝ (E y)) :=
  let ⟨_, _, _, S, _⟩ := OrthonormalFrameB.exists_continuousOn_frames (n := n) (E := E) y
  ⟨S y⟩

section Tuple

variable (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k l)

/-- Every point of a tuple has a representative. -/
theorem exists_isRepAt {q : Canon.Bordism.Ambient n × ExtSimplex l}
    (hq : q ∈ p.forget.toFamily.total) : ∃ x, IsRepAt p q x := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
  obtain ⟨r, σ, -, hG, hM⟩ := exists_strSimplex p β
  obtain ⟨x, hx⟩ := exists_strPoint p hM hβ
  obtain ⟨b⟩ := nonempty_fibreBasis (n := n) (E := E) (σ.base x)
  refine ⟨(OrthonormalFrameB.mk (σ.base x) b, strVec σ x b), β, fun c ↦ ?_⟩
  rw [← hG, ← hx, mem_graphInf_iff]
  refine ⟨x, (σ.triv x).symm (∑ j, c j • b j), ?_⟩
  rw [LinearEquiv.apply_symm_apply, ← sum_smul_strVec x b c]
  rfl

/-- The class of a tuple at a point. -/
noncomputable def classAt (q : p.forget.toFamily.total) : FrameClass n E :=
  Quotient.mk _ (exists_isRepAt p q.2).choose

variable {p} in
/-- The class at a point of a member is that of any frame at it. -/
theorem classAt_eq {β : Fin m} (hG : σ.graphInf = p.1.2 β) {q : p.forget.toFamily.total}
    {x : σ.M} (hx : x.1.toInf = FramedTuple.pointInf q.1)
    (b : OrthonormalBasis (Fin n) ℝ (E (σ.base x))) : classAt p q = strClass σ x b := by
  obtain ⟨b', hu, hv⟩ := exists_basis_of_isRepAt hG hx (u := (exists_isRepAt p q.2).choose.1)
    (v := (exists_isRepAt p q.2).choose.2) (exists_isRepAt p q.2).choose_spec
  rw [classAt, ← Prod.mk.eta (p := (exists_isRepAt p q.2).choose), hu, hv]
  exact strClass_eq x b' b

/-- The class of a structured simplex is continuous in the point. -/
theorem continuous_strClass (f : σ.M → FrameClass n E)
    (hf : ∀ x b, f x = strClass σ x b) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  obtain ⟨U, hU, hx₀, S, hS⟩ :=
    OrthonormalFrameB.exists_continuousOn_frames (n := n) (E := E) (σ.base x₀)
  refine ContinuousOn.continuousAt (s := σ.base ⁻¹' U) ?_
    ((hU.preimage σ.continuous_base).mem_nhds hx₀)
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  refine Continuous.congr (f := fun x : σ.base ⁻¹' U ↦ strClass σ x.1 (S (σ.base x.1))) ?_
    fun x ↦ (hf x.1 _).symm
  refine continuous_quotient_mk'.comp (Continuous.prodMk ?_ (continuous_pi fun j ↦ ?_))
  · exact OrthonormalFrameB.isInducing_toProd.continuous_iff.2
      ((σ.continuous_base.comp continuous_subtype_val).prodMk (continuous_pi fun i ↦
        (hS i).comp_continuous (σ.continuous_base.comp continuous_subtype_val) fun x ↦ x.2))
  · set h := σ.isHomeomorph_triv.homeomorph
    let e : σ.base ⁻¹' U → TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Pullback σ.base E) :=
      fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x.1 (S (σ.base x.1) j)
    have he : Continuous e := (inducing_pullbackTotalSpaceEmbedding _ _ σ.base).continuous_iff.2
      (continuous_subtype_val.prodMk
        ((hS j).comp_continuous (σ.continuous_base.comp continuous_subtype_val) fun x ↦ x.2))
    have hfr : ∀ x, strVec σ x.1 (S (σ.base x.1)) j = inclLinear n r (h.symm (e x)).1.2 :=
      fun x ↦ by
        rw [show h.symm (e x) = ⟨(x.1.1, ((σ.triv x.1).symm (S (σ.base x.1) j) :
          verticalSpace σ.M x.1.1)), x.1.2, ((σ.triv x.1).symm (S (σ.base x.1) j)).2⟩ from ?_]
        · rfl
        · rw [Homeomorph.symm_apply_eq]
          exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x.1)
            ((σ.triv x.1).apply_symm_apply _).symm
    exact ((inclLinear n r).continuous.comp ((continuous_snd.comp continuous_subtype_val).comp
      (h.symm.continuous.comp he))).congr fun x ↦ (hfr x).symm

/-- The class of a tuple is continuous. -/
theorem continuous_classAt : Continuous (classAt p) := by
  refine (locallyFinite_of_finite fun β ↦
    {q : p.forget.toFamily.total | q.1 ∈ p.forget.toFamily.part β}).continuous
    (iUnion_eq_univ_iff.2 fun q ↦ let ⟨β, h⟩ := mem_iUnion.1 q.2; ⟨β, h⟩)
    (fun β ↦ p.forget.toFamily.isClosed_part_total β)
    fun β ↦ continuousOn_iff_continuous_domRestrict.2 ?_
  obtain ⟨r, σ, -, hG, hM⟩ := exists_strSimplex p β
  let B : ∀ x : σ.M, OrthonormalBasis (Fin n) ℝ (E (σ.base x)) := fun x ↦
    (nonempty_fibreBasis (n := n) (E := E) (σ.base x)).some
  have hX : ∀ q : {q : p.forget.toFamily.total | q.1 ∈ p.forget.toFamily.part β},
      ∃ x : σ.M, x.1 = (fun i : Fin r ↦ q.1.1.1.1 i, q.1.1.1.2, q.1.1.2) ∧
        x.1.toInf = FramedTuple.pointInf q.1.1 := fun q ↦ by
    obtain ⟨x, hx⟩ := exists_strPoint p hM q.2
    refine ⟨x, Prod.ext (funext fun i ↦ ?_) (congrArg Prod.snd hx :), hx⟩
    exact (dif_pos i.2).symm.trans (congrFun (congrArg Prod.fst hx) (i : ℕ))
  choose ξ hξ hξ' using hX
  have hξc : Continuous ξ := continuous_induced_rng.2 (by
    rw [show Subtype.val ∘ ξ = fun q ↦ (fun i : Fin r ↦ q.1.1.1.1 i, q.1.1.1.2, q.1.1.2) from
      funext hξ]
    exact continuous_toTotal.comp (continuous_subtype_val.comp continuous_subtype_val))
  exact ((continuous_strClass (fun x ↦ strClass σ x (B x)) fun x b ↦ strClass_eq x _ b).comp
    hξc).congr fun q ↦ (classAt_eq hG (hξ' q) (B (ξ q))).symm

/-- The classes of a tuple are admissible for the vertical tangent spaces. -/
theorem isAdmissible_classAt (q : p.forget.toFamily.total) :
    (structureClassType n (OrthonormalFrameB n E)).IsAdmissible
      (paramTangent p.forget.toFamily.total q.1) (classAt p q) := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
  obtain ⟨r, σ, -, hG, hM⟩ := exists_strSimplex p β
  obtain ⟨x, hx⟩ := exists_strPoint p hM hβ
  obtain ⟨b⟩ := nonempty_fibreBasis (n := n) (E := E) (σ.base x)
  intro u v huv
  obtain ⟨b', -, rfl⟩ := exists_basis_of_strClass_eq ((classAt_eq hG hx b).symm.trans huv)
  refine ⟨(linearIndependent_strVec x b').1, (linearIndependent_strVec x b').2.trans ?_⟩
  have hz : ∀ v ∈ p.forget.toFamily.part β, ∀ j, r ≤ j → v.1.1 j = 0 := fun v hv j hj ↦
    eq_zero_of_mem_paramBundle (hM ▸ hv) hj
  have hq : paramIncl r ((x.1.1, x.1.2.1), x.1.2.2) = q.1 :=
    Prod.ext (Prod.ext (congrArg Prod.fst hx : extendZero r x.1.1 = q.1.1.1)
      (congrArg (fun y : TotalInf n l ↦ y.2.1) hx :))
      (congrArg (fun y : TotalInf n l ↦ y.2.2) hx :)
  rw [p.forget.toFamily.paramTangent_total hβ, ← hq, paramTangent_paramIncl hz, hM,
    paramIncl_preimage_paramBundle,
    span_tangentConeAt_eq_verticalSpace x.2 (σ.submersion x.1 x.2)]

/-- The family of members with classes of a tuple of structured bordisms. -/
noncomputable def strMembers :
    ExtSimplex l → FieldMember (structureClassType n (OrthonormalFrameB n E)) m k :=
  withValue p.forget.toFamily.member fun q ↦
    classAt p ⟨q.1, ParamFamily.mem_union_member.1 q.2⟩

/-- The member at a point of the bordism has the class there as its value. -/
theorem strMembers_value {e : Canon.Bordism.Ambient n} {s : ExtSimplex l}
    (h : (e, s) ∈ p.forget.toFamily.total) :
    (strMembers p s).value e = some (classAt p ⟨(e, s), h⟩) := by
  have h' : e ∈ (p.forget.toFamily.member s).union := ParamFamily.mem_union_member.2 h
  simp only [strMembers, withValue]
  rw [dif_pos h']
  rfl

/-- The members of a tuple form a family of members with fields. -/
theorem isFieldMemberFamily_strMembers : IsFieldMemberFamily (strMembers p) := by
  have hw : Continuous (fun q : totalSet p.forget.toFamily.member ↦
      classAt p ⟨q.1, ParamFamily.mem_union_member.1 q.2⟩) :=
    (continuous_classAt p).comp (continuous_subtype_val.subtype_mk _)
  exact isFieldMemberFamily_withValue (D := structureClassType n (OrthonormalFrameB n E))
    ⟨p.forget.toFamily, rfl⟩ hw fun q ↦
      p.forget.toFamily.paramTangent_total_eq_span q.1 ▸
        isAdmissible_classAt p ⟨q.1, ParamFamily.mem_union_member.1 q.2⟩

variable {p} in
/-- A point of the graph of a tuple is read off the class. -/
theorem mem_of_classAt_eq {p' : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n m k l}
    (hf : p.forget = p'.forget) (hc : strMembers p = strMembers p') {β : Fin m}
    {z : GraphInf (EuclideanSpace ℝ (Fin n)) E n l} (hz : z ∈ p.1.2 β) : z ∈ p'.1.2 β := by
  obtain ⟨r, σ, -, hG, hM⟩ := exists_strSimplex p β
  obtain ⟨r', σ', -, hG', hM'⟩ := exists_strSimplex p' β
  rw [← hG, mem_graphInf_iff] at hz
  obtain ⟨x, w, rfl⟩ := hz
  obtain ⟨b⟩ := nonempty_fibreBasis (n := n) (E := E) (σ.base x)
  let e : Canon.Bordism.Ambient n := (extendZero r x.1.1, x.1.2.1)
  have he : (e, x.1.2.2) ∈ p.forget.toFamily.part β := by
    rw [hM]
    exact ⟨x.1, x.2, rfl⟩
  have he' : (e, x.1.2.2) ∈ p'.forget.toFamily.part β := hf ▸ he
  obtain ⟨x', hx'⟩ := exists_strPoint p' hM' he'
  obtain ⟨b₁⟩ := nonempty_fibreBasis (n := n) (E := E) (σ'.base x')
  have h := congrArg (fun v ↦ (v x.1.2.2).value e) hc
  simp only [strMembers_value _ (mem_iUnion.2 ⟨β, he⟩),
    strMembers_value _ (mem_iUnion.2 ⟨β, he'⟩)] at h
  replace h := Option.some_injective _ h
  rw [classAt_eq hG (x := x) rfl b, classAt_eq hG' hx' b₁] at h
  obtain ⟨b', hu, hv⟩ := exists_basis_of_strClass_eq h.symm
  let c : Fin n → ℝ := fun j ↦ b.repr (σ.triv x w) j
  have hw : ∑ j, c j • b j = σ.triv x w := b.sum_repr _
  rw [← hG', mem_graphInf_iff]
  refine ⟨x', (σ'.triv x').symm (∑ j, c j • b' j), ?_⟩
  rw [LinearEquiv.apply_symm_apply, ← sum_smul_strVec x' b' c, ← hv, sum_smul_strVec, hw,
    LinearEquiv.symm_apply_apply]
  refine Prod.ext (Prod.ext hx'.symm rfl) ?_
  rw [← hw]
  exact congrArg (fun u : OrthonormalFrameB n E ↦
    TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) u.proj (∑ j, c j • u.basis j)) hu

/-- A tuple of structured bordisms is determined by its members with classes. -/
theorem strMembers_injective :
    Function.Injective (strMembers (n := n) (E := E) (m := m) (k := k) (l := l)) := fun p p' h ↦ by
  have hf : p.forget = p'.forget := StablePBordTuple.toFamily_injective
    (ParamFamily.member_injective (congrArg (fun v ↦ fun s ↦ FieldMember.base (v s)) h :))
  refine Subtype.ext (Prod.ext (congrArg (fun t : StablePBordTuple n n m k l ↦ t.1.1) hf :) ?_)
  funext β
  refine Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · exact mem_of_classAt_eq hf h hz
  · exact mem_of_classAt_eq hf.symm h.symm hz

end Tuple

end CobordismLow
