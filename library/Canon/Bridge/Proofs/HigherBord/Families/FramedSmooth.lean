import Canon.Bridge.Proofs.HigherBord.Families.Framed
import Canon.Bridge.Proofs.HigherBord.Families.Smooth
import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.StrHomeomorph

/-!
# Smooth framed tuples over extended simplices

A tuple of disjoint framed bordisms over an extended simplex gives a framed tuple of families,
whose vectors are the preimages of the standard basis of `ℝ^n` under the structure maps. The
conversion is injective, turns the change of parameters into the pullback, and a framed tuple
comes from a tuple of framed bordisms as soon as its underlying tuple of families is smooth.

## Main definitions

* `HigherBord.FramedTuple.toFamily`: the framed tuple of families of a tuple of framed bordisms.

## Main results

* `HigherBord.FramedTuple.toFamily_spatial`
* `HigherBord.FramedTuple.exists_toFamily_eq`: the converse.
-/

open CategoryTheory Set Filter Bundle Canon.Bordism
open scoped Topology

namespace HigherBord

variable {n d m l l' r : ℕ} {k : Fin n → ℕ}

theorem inclLinear_eq (v : (Fin r → ℝ) × (Fin d → ℝ)) :
    inclLinear d r v = (extendZero r v.1, v.2) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases h : j < r <;> simp [inclLinear, extendZero, h]

namespace ParamFamily

variable {P : Type} [TopologicalSpace P] {K : Fin d → ℕ}

/-- Near a point of a member, the union of a tuple is that member. -/
theorem eventually_mem_total_iff (F : ParamFamily n d m K P) {β : Fin m}
    {p : Canon.Bordism.Ambient d × P} (hp : p ∈ F.part β) :
    ∀ᶠ q in 𝓝 p, q ∈ F.total ↔ q ∈ F.part β := by
  have hnot : ∀ γ, γ ≠ β → p ∉ closure (F.part γ) := fun γ hγ h ↦ by
    obtain ⟨N, hN⟩ := F.isFamily γ
    obtain ⟨N', hN'⟩ := F.isFamily β
    exact Set.disjoint_left.1 (F.disjoint hγ.symm) hp (hN.isClosed p h (hN'.mem_box p hp))
  have hev : ∀ᶠ q in 𝓝 p, ∀ γ, γ ≠ β → q ∉ F.part γ := eventually_all.2 fun γ ↦ by
    by_cases hγ : γ = β
    · exact Eventually.of_forall fun _ h ↦ absurd hγ h
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (hnot γ hγ)] with q hq _ h
      exact hq (subset_closure h)
  filter_upwards [hev] with q hq
  refine ⟨fun h ↦ ?_, fun h ↦ mem_iUnion.2 ⟨β, h⟩⟩
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 h
  by_contra hne
  exact hq γ (fun e ↦ hne (e ▸ hγ)) hγ

/-- At a point of a member, the union of a tuple has the tangent space of that member. -/
theorem paramTangent_total (F : ParamFamily n d m K P) {β : Fin m}
    {p : Canon.Bordism.Ambient d × P} (hp : p ∈ F.part β) :
    paramTangent F.total p = paramTangent (F.part β) p := by
  have h := (Continuous.prodMk_left (X := Canon.Bordism.Ambient d) p.2).continuousAt.eventually
    (F.eventually_mem_total_iff hp)
  unfold paramTangent
  congr 1
  exact tangentConeAt_congr
    (nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventuallyEq_set.2 (h.mono fun _ he ↦ he)))

/-- A member is closed in the union. -/
theorem isClosed_part_total (F : ParamFamily n d m K P) (β : Fin m) :
    IsClosed {p : F.total | p.1 ∈ F.part β} := by
  obtain ⟨N, hN⟩ := F.isFamily β
  have hbox : ∀ p : F.total, paramTime p.1 ∈ F.grid.box := fun p ↦ by
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
    obtain ⟨N', hN'⟩ := F.isFamily γ
    exact hN'.mem_box _ hγ
  have heq : {p : F.total | p.1 ∈ F.part β} = Subtype.val ⁻¹' closure (F.part β) :=
    Set.ext fun p ↦ ⟨fun h ↦ subset_closure h, fun h ↦ hN.isClosed _ h (hbox p)⟩
  exact heq ▸ isClosed_closure.preimage continuous_subtype_val

end ParamFamily

/-- The standard basis vectors of `ℝ^n` in the total space of the trivial bundle over a point. -/
noncomputable abbrev stdVector (j : Fin n) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) :=
  ⟨PUnit.unit, EuclideanSpace.single j 1⟩

variable {σ : StrSimplex (EuclideanSpace ℝ (Fin n))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n k l}

variable (σ) in
/-- The vectors of the framing of a framed simplex. -/
noncomputable def StrSimplex.frame (x : σ.M) (j : Fin n) : (Fin r → ℝ) × (Fin n → ℝ) :=
  ((σ.triv x).symm (EuclideanSpace.single j 1) : verticalSpace σ.M x.1)

theorem StrSimplex.continuous_frame : Continuous σ.frame := by
  refine continuous_pi fun j ↦ ?_
  set h := σ.isHomeomorph_triv.homeomorph
  let e : σ.M → TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Pullback σ.base (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) :=
    fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x (EuclideanSpace.single j 1)
  have he : Continuous e := (inducing_pullbackTotalSpaceEmbedding _ _ σ.base).continuous_iff.2
    (continuous_id.prodMk ((Bundle.Trivial.homeomorphProd PUnit
      (EuclideanSpace ℝ (Fin n))).isInducing.continuous_iff.2
        (continuous_const (y := ((PUnit.unit : PUnit), EuclideanSpace.single j (1 : ℝ))))))
  have hfr : (fun x ↦ σ.frame x j) = fun x ↦ (h.symm (e x)).1.2 := funext fun x ↦ by
    have h1 : h.symm (e x) = ⟨(x.1, σ.frame x j), x.2,
        ((σ.triv x).symm (EuclideanSpace.single j 1)).2⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x)
        ((σ.triv x).apply_symm_apply _).symm
    rw [h1]
  rw [hfr]
  exact (continuous_snd.comp continuous_subtype_val).comp (h.symm.continuous.comp he)

/-- A vertical vector is the combination of the frame by its image. -/
theorem StrSimplex.sum_smul_frame (x : σ.M) (u : verticalSpace σ.M x.1) :
    ∑ j, (σ.triv x u : EuclideanSpace ℝ (Fin n)) j • σ.frame x j = u := by
  have h : (σ.triv x).symm (∑ j, (σ.triv x u : EuclideanSpace ℝ (Fin n)) j •
      EuclideanSpace.single j (1 : ℝ)) = u := by
    rw [show (∑ j, (σ.triv x u : EuclideanSpace ℝ (Fin n)) j •
      EuclideanSpace.single j (1 : ℝ)) = σ.triv x u from ?_, LinearEquiv.symm_apply_apply]
    ext i
    simp [Pi.single_apply]
  conv_rhs => rw [← h, map_sum, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl

theorem StrSimplex.linearIndependent_frame (x : σ.M) : LinearIndependent ℝ (σ.frame x) := by
  have h := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.map'
    (σ.triv x).symm.toLinearMap (LinearEquiv.ker _)).map'
      (verticalSpace σ.M x.1).subtype (Submodule.ker_subtype _)
  have hfr : σ.frame x = (verticalSpace σ.M x.1).subtype ∘ (σ.triv x).symm.toLinearMap ∘
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := funext fun j ↦ by
    simp [StrSimplex.frame]
  rw [hfr]
  exact h

theorem StrSimplex.span_frame (x : σ.M) :
    Submodule.span ℝ (range (σ.frame x)) = verticalSpace σ.M x.1 := by
  refine le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j ↦
    ((σ.triv x).symm (EuclideanSpace.single j 1)).2)) fun v hv ↦ ?_
  have h : (∑ j, (σ.triv x ⟨v, hv⟩ : EuclideanSpace ℝ (Fin n)) j • σ.frame x j) ∈
      Submodule.span ℝ (range (σ.frame x)) := Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
  rwa [σ.sum_smul_frame x ⟨v, hv⟩] at h

/-- The graph of a framed simplex in terms of its frame. -/
theorem StrSimplex.mem_graphInf_iff_sum_frame {z : GraphInf (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l} :
    z ∈ σ.graphInf ↔ ∃ x : σ.M, x.1.toInf = z.1.1 ∧
      z.1.2 = ∑ j, (z.2.2 : EuclideanSpace ℝ (Fin n)) j • inclLinear n r (σ.frame x j) := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨⟨q.1.1, q.2.1⟩, rfl, ?_⟩
    have h := congrArg (inclLinear n r) (σ.sum_smul_frame ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)
    simp only [map_sum, map_smul] at h
    exact (inclLinear_eq q.1.2).symm.trans h.symm
  · rintro ⟨x, hx, hz⟩
    obtain ⟨⟨y, w⟩, ⟨b, c⟩⟩ := z
    let u := (σ.triv x).symm (c : EuclideanSpace ℝ (Fin n))
    refine ⟨⟨(x.1, (u : (Fin r → ℝ) × (Fin n → ℝ))), x.2, u.2⟩, ?_⟩
    have hc : σ.triv x u = c := (σ.triv x).apply_symm_apply _
    refine Prod.ext (Prod.ext hx ?_) ?_
    · show (extendZero r u.1.1, u.1.2) = w
      rw [← inclLinear_eq, ← σ.sum_smul_frame x u, hc]
      simpa only [map_sum, map_smul] using hz.symm
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦
        (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))) hc

/-- The vectors over a point of a framed simplex which go to a basis vector. -/
theorem StrSimplex.mem_graphInf_stdVector_iff (x : σ.M) {w : Canon.Bordism.Ambient n}
    {j : Fin n} :
    ((x.1.toInf, w), stdVector j) ∈ σ.graphInf ↔ w = inclLinear n r (σ.frame x j) := by
  have hsum : ∑ i, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i •
      inclLinear n r (σ.frame x i) = inclLinear n r (σ.frame x j) := by
    simp
  rw [σ.mem_graphInf_iff_sum_frame]
  constructor
  · rintro ⟨x', hx', hw⟩
    obtain rfl : x' = x := Subtype.ext (Total.toInf_injective hx')
    exact hw.trans hsum
  · exact fun hw ↦ ⟨x, rfl, hw.trans hsum.symm⟩

/-- The simplices of tuples of disjoint framed bordisms. -/
abbrev FramedTuple (n m : ℕ) (k : Fin n → ℕ) (l : ℕ) : Type :=
  StableStrTuple (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
    n n m k l

namespace FramedTuple

variable (p : FramedTuple n m k l)

/-- A point over an extended simplex, as a point of `ℝ^∞ × ℝ^n × |Δ^l|_e`. -/
abbrev pointInf (q : Canon.Bordism.Ambient n × ExtSimplex l) : TotalInf n l :=
  (q.1.1, q.1.2, q.2)

/-- A member lies over the manifold of a framed simplex. -/
theorem exists_simplex (β : Fin m) : ∃ (r : ℕ) (σ : StrSimplex (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n k l),
    σ.I = p.1.1 ∧ σ.graphInf = p.1.2 β ∧
      p.forget.toFamily.part β = paramBundle (Total.toInf '' σ.M) := by
  obtain ⟨r, h⟩ := p.2.1
  obtain ⟨σ, hI, hG⟩ := h β
  refine ⟨r, σ, hI, hG, congrArg paramBundle ?_⟩
  show GraphInf.support _ _ (p.1.2 β) = _
  rw [← hG]
  exact σ.image_graphInf

theorem exists_point {β : Fin m} {σ : StrSimplex (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n k l}
    (hM : p.forget.toFamily.part β = paramBundle (Total.toInf '' σ.M))
    {q : Canon.Bordism.Ambient n × ExtSimplex l} (hq : q ∈ p.forget.toFamily.part β) :
    ∃ x : σ.M, x.1.toInf = pointInf q := by
  rw [hM] at hq
  obtain ⟨x, hx, hxq⟩ := hq
  exact ⟨⟨x, hx⟩, hxq⟩

/-- Over a point of the union exactly one vector goes to each basis vector. -/
theorem existsUnique_vector {q : Canon.Bordism.Ambient n × ExtSimplex l}
    (hq : q ∈ p.forget.toFamily.total) (j : Fin n) :
    ∃! w, ∃ β, ((pointInf q, w), stdVector j) ∈ p.1.2 β := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
  obtain ⟨r, σ, -, hG, hM⟩ := p.exists_simplex β
  obtain ⟨x, hx⟩ := p.exists_point hM hβ
  refine ⟨inclLinear n r (σ.frame x j), ⟨β, hG ▸ hx ▸ (σ.mem_graphInf_stdVector_iff x).2 rfl⟩,
    fun w ⟨γ, hγ⟩ ↦ ?_⟩
  obtain rfl : γ = β := by
    by_contra hne
    exact Set.disjoint_left.1 (p.2.2 hne) ⟨_, hγ, rfl⟩ hβ
  rw [← hG, ← hx] at hγ
  exact (σ.mem_graphInf_stdVector_iff x).1 hγ

/-- The vectors of the framing of a tuple. -/
noncomputable def vec (q : p.forget.toFamily.total) (j : Fin n) : Canon.Bordism.Ambient n :=
  (p.existsUnique_vector q.2 j).exists.choose

theorem vec_eq {β : Fin m} {σ : StrSimplex (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n k l}
    (hG : σ.graphInf = p.1.2 β) {q : p.forget.toFamily.total} (x : σ.M)
    (hx : x.1.toInf = pointInf q.1) :
    p.vec q = fun j ↦ inclLinear n r (σ.frame x j) := funext fun j ↦
  (p.existsUnique_vector q.2 j).unique (p.existsUnique_vector q.2 j).exists.choose_spec
    ⟨β, hG ▸ hx ▸ (σ.mem_graphInf_stdVector_iff x).2 rfl⟩

theorem continuous_vec : Continuous p.vec := by
  refine (locallyFinite_of_finite fun β ↦
    {q : p.forget.toFamily.total | q.1 ∈ p.forget.toFamily.part β}).continuous
    (iUnion_eq_univ_iff.2 fun q ↦ let ⟨β, h⟩ := mem_iUnion.1 q.2; ⟨β, h⟩)
    (fun β ↦ p.forget.toFamily.isClosed_part_total β)
    fun β ↦ continuousOn_iff_continuous_domRestrict.2 ?_
  obtain ⟨r, σ, -, hG, hM⟩ := p.exists_simplex β
  let X : {q : p.forget.toFamily.total | q.1 ∈ p.forget.toFamily.part β} → Total r n l :=
    fun q ↦ (fun i : Fin r ↦ q.1.1.1.1 i, q.1.1.1.2, q.1.1.2)
  have hX : ∀ q, ∃ x : σ.M, x.1 = X q ∧ x.1.toInf = pointInf q.1.1 := fun q ↦ by
    obtain ⟨x, hx⟩ := p.exists_point hM q.2
    refine ⟨x, Prod.ext (funext fun i ↦ ?_) (congrArg Prod.snd hx :), hx⟩
    exact (dif_pos i.2).symm.trans (congrFun (congrArg Prod.fst hx) (i : ℕ))
  have hXM : ∀ q, X q ∈ σ.M := fun q ↦ by
    obtain ⟨x, hx, -⟩ := hX q
    exact hx ▸ x.2
  have hcont : Continuous fun q ↦ fun j ↦ inclLinear n r (σ.frame ⟨X q, hXM q⟩ j) :=
    continuous_pi fun j ↦ (inclLinear n r).continuous.comp ((continuous_apply j).comp
      (StrSimplex.continuous_frame.comp ((continuous_toTotal.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)))
  refine hcont.congr fun q ↦ ?_
  obtain ⟨x, hx, hx'⟩ := hX q
  obtain rfl : x = ⟨X q, hXM q⟩ := Subtype.ext hx
  exact (p.vec_eq hG _ hx').symm

/-- The framed tuple of families of a tuple of framed bordisms. -/
noncomputable def toFamily : FramedParamFamily n m k (ExtSimplex l) :=
  ⟨p.forget.toFamily,
    { vec := p.vec
      continuous_vec := p.continuous_vec
      linearIndependent := fun q ↦ by
        obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
        obtain ⟨r, σ, -, hG, hM⟩ := p.exists_simplex β
        obtain ⟨x, hx⟩ := p.exists_point hM hβ
        rw [p.vec_eq hG x hx]
        exact (σ.linearIndependent_frame x).map' (inclLinear n r).toLinearMap
          (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective projLinear_inclLinear))
      span_eq := fun q ↦ by
        obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
        obtain ⟨r, σ, -, hG, hM⟩ := p.exists_simplex β
        obtain ⟨x, hx⟩ := p.exists_point hM hβ
        have hz : ∀ v ∈ p.forget.toFamily.part β, ∀ j, r ≤ j → v.1.1 j = 0 := fun v hv j hj ↦
          eq_zero_of_mem_paramBundle (hM ▸ hv) hj
        have hq : paramIncl r ((x.1.1, x.1.2.1), x.1.2.2) = q.1 :=
          Prod.ext (Prod.ext (congrArg Prod.fst hx : extendZero r x.1.1 = q.1.1.1)
            (congrArg (fun y : TotalInf n l ↦ y.2.1) hx :))
            (congrArg (fun y : TotalInf n l ↦ y.2.2) hx :)
        rw [p.vec_eq hG x hx, p.forget.toFamily.paramTangent_total hβ, ← hq,
          paramTangent_paramIncl hz, hM, paramIncl_preimage_paramBundle,
          span_tangentConeAt_eq_verticalSpace x.2 (σ.submersion x.1 x.2), ← σ.span_frame x,
          Submodule.map_span, ← range_comp]
        rfl }⟩

/-- The graph of a member in terms of the framing. -/
theorem mem_graph_iff {β : Fin m} {z : GraphInf (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l} :
    z ∈ p.1.2 β ↔ ∃ hq : ((z.1.1.1, z.1.1.2.1), z.1.1.2.2) ∈ p.forget.toFamily.part β,
      z.1.2 = ∑ j, (z.2.2 : EuclideanSpace ℝ (Fin n)) j •
        p.toFamily.vecAt (mem_iUnion.2 ⟨β, hq⟩) j := by
  obtain ⟨r, σ, -, hG, hM⟩ := p.exists_simplex β
  rw [← hG, σ.mem_graphInf_iff_sum_frame]
  constructor
  · rintro ⟨x, hx, hw⟩
    refine ⟨hM ▸ ⟨x.1, x.2, hx⟩, hw.trans (Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_)⟩
    exact (congrFun (p.vec_eq hG x hx) j).symm
  · rintro ⟨hq, hw⟩
    obtain ⟨x, hx⟩ := p.exists_point hM hq
    refine ⟨x, hx, hw.trans (Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_)⟩
    exact congrFun (p.vec_eq hG x hx) j

theorem toFamily_injective : Function.Injective (toFamily (n := n) (m := m) (k := k) (l := l)) :=
  fun p p' h ↦ by
  have hf : p.forget = p'.forget :=
    StablePBordTuple.toFamily_injective (congrArg Sigma.fst h)
  refine Subtype.ext (Prod.ext (congrArg (fun t : StablePBordTuple n n m k l ↦ t.1.1) hf) ?_)
  funext β
  ext z
  rw [p.mem_graph_iff, p'.mem_graph_iff]
  have hvec : ∀ {q} (hq : q ∈ p.toFamily.1.total) (hq' : q ∈ p'.toFamily.1.total),
      p.toFamily.vecAt hq = p'.toFamily.vecAt hq' := by
    revert h
    generalize p.toFamily = A
    generalize p'.toFamily = B
    rintro rfl q hq hq'
    rfl
  have hpart : p.forget.toFamily.part β = p'.forget.toFamily.part β := by rw [hf]
  constructor
  · rintro ⟨hq, hw⟩
    exact ⟨hpart ▸ hq, hw.trans (Finset.sum_congr rfl fun j _ ↦
      congrArg _ (congrFun (hvec _ _) j))⟩
  · rintro ⟨hq, hw⟩
    exact ⟨hpart.symm ▸ hq, hw.trans (Finset.sum_congr rfl fun j _ ↦
      congrArg _ (congrFun (hvec _ _).symm j))⟩

/-- The change of parameters is the pullback. -/
theorem toFamily_spatial (f : Fin (l' + 1) → Fin (l + 1)) :
    toFamily (p.spatial f) = p.toFamily.pull ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩ := by
  refine FramedParamFamily.ext' ?_ fun q hq hq' ↦ funext fun j ↦ ?_
  · show (StableStrTuple.forget (p.spatial f)).toFamily = _
    rw [StableStrTuple.forget_spatial]
    rfl
  · obtain ⟨β, hβ⟩ := (FramedTuple.existsUnique_vector (p.spatial f) hq j).exists.choose_spec
    exact ((p.existsUnique_vector (FramedParamFamily.mem_total_of_mem_pull hq') j).unique
      (p.existsUnique_vector (FramedParamFamily.mem_total_of_mem_pull hq') j).exists.choose_spec
      ⟨β, hβ⟩).symm

end FramedTuple

/-- A linear isomorphism onto `ℝ^n` given by a basis varies continuously with the basis. -/
theorem continuous_coordinates {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (w : X → Fin n → V) (hw : Continuous w)
    (hind : ∀ x, LinearIndependent ℝ (w x)) (u : X → V) (hu : Continuous u)
    (c : X → Fin n → ℝ) (hc : ∀ x, ∑ j, c x j • w x j = u x) : Continuous c := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination ℝ (w x₀)) (LinearMap.ker_eq_bot.2
      ((hind x₀).fintypeLinearCombination_injective))
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  let A : X → Matrix (Fin n) (Fin n) ℝ := fun x ↦ Matrix.of fun i j ↦ L (w x j) i
  have hA : Continuous A := continuous_matrix fun i j ↦
    (continuous_apply i).comp (hLc.comp ((continuous_apply j).comp hw))
  have hAc : ∀ x, (A x).mulVec (c x) = L (u x) := fun x ↦ by
    rw [← hc x, map_sum]
    funext i
    simp [A, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hA0 : A x₀ = 1 := by
    ext i j
    have := congrFun (LinearMap.congr_fun hL (Pi.single j 1)) i
    simp [Fintype.linearCombination_apply, Pi.single_apply] at this
    simpa [A, Matrix.one_apply] using this
  have hdet : ∀ᶠ x in 𝓝 x₀, IsUnit (A x).det := by
    have hd : ContinuousAt (fun x ↦ (A x).det) x₀ := hA.matrix_det.continuousAt
    refine (hd.eventually_ne (y := (0 : ℝ)) ?_).mono fun x hx ↦ isUnit_iff_ne_zero.2 hx
    rw [hA0, Matrix.det_one]
    exact one_ne_zero
  refine ContinuousAt.congr (f := fun x ↦ (A x)⁻¹.mulVec (L (u x))) ?_ (hdet.mono fun x hx ↦ ?_)
  · refine (Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.comp
      (ContinuousAt.prodMk ?_ (hLc.comp hu).continuousAt)
    refine ContinuousAt.comp (continuousAt_matrix_inv _ ?_) hA.continuousAt
    rw [hA0, Matrix.det_one]
    exact NormedRing.inverse_continuousAt (1 : ℝˣ)
  · show (A x)⁻¹.mulVec (L (u x)) = c x
    rw [← hAc x, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hx, Matrix.one_mulVec]

/-- A framed tuple of families whose underlying tuple is smooth comes from a tuple of framed
bordisms. -/
theorem FramedTuple.exists_toFamily_eq (F : FramedParamFamily n m k (ExtSimplex l))
    (hF : F.1.IsSmooth) : ∃ p : FramedTuple n m k l, p.toFamily = F := by
  obtain ⟨T, hT⟩ := hF
  obtain ⟨r, hσ⟩ := T.2.1
  choose σ hσI hσM using hσ
  have hpart : ∀ β, F.1.part β = paramBundle (Total.toInf '' (σ β).M) := fun β ↦ by
    rw [← hT]
    exact congrArg paramBundle (hσM β).symm
  have hmem : ∀ β (x : (σ β).M), paramIncl r ((x.1.1, x.1.2.1), x.1.2.2) ∈ F.1.part β :=
    fun β x ↦ by rw [hpart]; exact ⟨x.1, x.2, rfl⟩
  let w : ∀ β, (σ β).M → Fin n → (Fin r → ℝ) × (Fin n → ℝ) := fun β x j ↦
    projLinear n r (F.vecAt (mem_iUnion.2 ⟨β, hmem β x⟩) j)
  have hvert : ∀ β (x : (σ β).M), Submodule.span ℝ
      (range (F.vecAt (mem_iUnion.2 ⟨β, hmem β x⟩))) =
        (verticalSpace (σ β).M x.1).map (inclLinear n r).toLinearMap := fun β x ↦ by
    refine (F.2.span_eq _).trans ?_
    rw [F.1.paramTangent_total (hmem β x), hpart,
      paramTangent_paramIncl fun _ hv _ hj ↦ eq_zero_of_mem_paramBundle hv hj,
      paramIncl_preimage_paramBundle,
      span_tangentConeAt_eq_verticalSpace x.2 ((σ β).submersion x.1 x.2)]
  have hincl : ∀ β (x : (σ β).M) j, inclLinear n r (w β x j) =
      F.vecAt (mem_iUnion.2 ⟨β, hmem β x⟩) j := fun β x j ↦ by
    obtain ⟨v, -, hv⟩ := (hvert β x).le (Submodule.subset_span (mem_range_self j))
    show inclLinear n r (projLinear n r _) = _
    rw [← hv]
    exact congrArg _ (projLinear_inclLinear v)
  have hind : ∀ β (x : (σ β).M), LinearIndependent ℝ (w β x) := fun β x ↦ by
    refine LinearIndependent.of_comp (inclLinear n r).toLinearMap ?_
    rw [show (inclLinear n r).toLinearMap ∘ w β x = _ from funext (hincl β x)]
    exact F.2.linearIndependent _
  have hspan : ∀ β (x : (σ β).M),
      Submodule.span ℝ (range (w β x)) = verticalSpace (σ β).M x.1 := fun β x ↦ by
    refine Submodule.map_injective_of_injective (f := (inclLinear n r).toLinearMap)
      (Function.LeftInverse.injective projLinear_inclLinear) ?_
    rw [Submodule.map_span, ← range_comp,
      show (inclLinear n r).toLinearMap ∘ w β x = _ from funext (hincl β x)]
    exact hvert β x
  let B : ∀ β (x : (σ β).M), Module.Basis (Fin n) ℝ (verticalSpace (σ β).M x.1) := fun β x ↦
    (Module.Basis.span (hind β x)).map (LinearEquiv.ofEq _ _ (hspan β x))
  let triv : ∀ β (x : (σ β).M), verticalSpace (σ β).M x.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun β x ↦ (B β x).equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hwc : ∀ β, Continuous (w β) := fun β ↦ continuous_pi fun j ↦
    (projLinear n r).continuous.comp ((continuous_apply j).comp (F.2.continuous_vec.comp
      (((continuous_paramIncl r).comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))).comp continuous_subtype_val |>.subtype_mk _)))
  have hBw : ∀ β (x : (σ β).M) j, ((B β x j : verticalSpace (σ β).M x.1) :
      (Fin r → ℝ) × (Fin n → ℝ)) = w β x j := fun β x j ↦ by
    simp [B, Module.Basis.span_apply]
  have hcont : ∀ β, Continuous fun q : verticalBundle (σ β).M ↦
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) PUnit.unit
        (triv β ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) : TotalSpace (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) := fun β ↦ by
    refine (Bundle.Trivial.homeomorphProd PUnit
      (EuclideanSpace ℝ (Fin n))).isInducing.continuous_iff.2 (continuous_const.prodMk
        ((PiLp.continuous_toLp 2 _).comp ?_))
    refine continuous_coordinates (fun q : verticalBundle (σ β).M ↦ w β ⟨q.1.1, q.2.1⟩)
      ((hwc β).comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
      (fun q ↦ hind β _) (fun q ↦ q.1.2) (continuous_snd.comp continuous_subtype_val) _
      fun q ↦ ?_
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      ((map_sum (verticalSpace (σ β).M q.1.1).subtype _ Finset.univ).symm.trans
        (congrArg Subtype.val ((B β ⟨q.1.1, q.2.1⟩).sum_equivFun ⟨q.1.2, q.2.2⟩)))
    rw [map_smul, Submodule.subtype_apply, hBw]
    rfl
  let τ : ∀ β, StrSimplex (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n k l := fun β ↦
    StrSimplex.ofContinuous (σ β) (fun _ ↦ PUnit.unit) continuous_const (triv β) (hcont β)
  have hsupp : ∀ β, GraphInf.support _ _ (τ β).graphInf = T.1.2 β := fun β ↦
    (τ β).image_graphInf.trans (hσM β)
  let p : FramedTuple n m k l :=
    ⟨(T.1.1, fun β ↦ (τ β).graphInf), ⟨r, fun β ↦ ⟨τ β, hσI β, rfl⟩⟩, fun β γ h ↦ by
      show Disjoint (GraphInf.support _ _ _) (GraphInf.support _ _ _)
      rw [hsupp, hsupp]
      exact T.2.2 h⟩
  have hp : p.forget = T := Subtype.ext (Prod.ext rfl (funext hsupp))
  refine ⟨p, FramedParamFamily.ext' (by rw [← hT, ← hp]; rfl) fun q hq hq' ↦ ?_⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hq'
  rw [hpart] at hβ
  obtain ⟨x, hx, hxq⟩ := hβ
  show p.vec ⟨q, hq⟩ = _
  rw [p.vec_eq (β := β) (σ := τ β) rfl ⟨x, hx⟩ hxq]
  have hqx : paramIncl r ((x.1, x.2.1), x.2.2) = q :=
    Prod.ext (Prod.ext (congrArg Prod.fst hxq : extendZero r x.1 = q.1.1)
      (congrArg (fun y : TotalInf n l ↦ y.2.1) hxq :))
      (congrArg (fun y : TotalInf n l ↦ y.2.2) hxq :)
  funext j
  have hfr : (τ β).frame ⟨x, hx⟩ j = w β ⟨x, hx⟩ j := by
    rw [← hBw]
    show (((triv β ⟨x, hx⟩).symm (EuclideanSpace.single j 1) :) :
      (Fin r → ℝ) × (Fin n → ℝ)) = _
    congr 1
    simp [triv, Module.Basis.equivFun_symm_apply, Pi.single_apply]
  rw [hfr, hincl]
  subst hqx
  rfl

end HigherBord
