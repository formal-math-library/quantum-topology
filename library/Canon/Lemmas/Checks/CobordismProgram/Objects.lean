import Canon.Lemmas.CobordismProgram.ObjectModel

/-!
# Objects of the cobordism category are closed manifolds with a structure

In the source an object is a number `a` and a closed submanifold `M` of `ℝ^∞` of dimension `d - 1`
with an `E`-structure on the sum of a line and the tangent bundle of `M`.  The library stores `M`
as the structured cylinder `ℝ × M`.  Here both forms are compared: the cylinders of the objects are
exactly the cylinders of such manifolds.

## Main definitions

* `Checks.IsLineSumStructure F M f`: `f` is a bundle map from `ℝ ⊕ TM` to the bundle `E`.
* `Checks.cylinderGraph f`: its graph over `ℝ × M`, in `ℝ^∞`.

## Main results

* `Checks.existsUnique_cobObj`: a number and a closed structured manifold are one object.
* `Checks.exists_eq_cylinderGraph`: every object is of this form.
-/

open Bundle HigherBord CobordismProgram

namespace Checks

variable {X F : Type} {E : X → Type} {r d : ℕ}

/-- The total space of the sum of a line and the tangent bundle of `M ⊆ ℝ^r`: the triples of a
point, a tangent vector at it and a number. -/
def lineSumTangent (M : Set (Fin r → ℝ)) : Set ((Fin r → ℝ) × (Fin r → ℝ) × ℝ) :=
  {q | q.1 ∈ M ∧ q.2.1 ∈ tangentSpace M q.1}

/-- The graph, in `ℝ^∞`, of the translation invariant structure on `ℝ × M` given by a map on
`ℝ ⊕ TM`. -/
def cylinderGraph {M : Set (Fin r → ℝ)} (f : lineSumTangent M → TotalSpace F E) :
    Set (GraphInf F E 1 0) :=
  {z | ∃ q : lineSumTangent M, z.1.1.1 = extendZero r q.1.1 ∧
    z.1.2 = (extendZero r q.1.2.1, fun _ => q.1.2.2) ∧ z.2 = f q}

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]

variable (F) in
/-- The map `f` is a bundle map from the sum of a line and the tangent bundle of `M` to the bundle
`E`: it is continuous, and a linear isomorphism onto a fibre over each point of `M`. -/
def IsLineSumStructure (M : Set (Fin r → ℝ)) (f : lineSumTangent M → TotalSpace F E) : Prop :=
  Continuous f ∧ ∀ (p : Fin r → ℝ) (hp : p ∈ M), ∃ (b : X) (L : (tangentSpace M p × ℝ) ≃ₗ[ℝ] E b),
    ∀ w : tangentSpace M p × ℝ, f ⟨(p, w.1, w.2), hp, w.1.2⟩ = TotalSpace.mk' F b (L w)

variable {M : Set (Fin r → ℝ)}

/-- The vertical vectors of `ℝ × M` are the pairs of a tangent vector of `M` and a number. -/
def verticalEquiv (hM : IsSubmanifold d M) {x : Total r 1 0} (hx : x.1 ∈ M) :
    verticalSpace (timeProduct M) x ≃ₗ[ℝ] (tangentSpace M x.1 × ℝ) where
  toFun v := (⟨v.1.1, (mem_verticalSpace_timeProduct hM hx _).1 v.2⟩, v.1.2 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨(w.1.1, fun _ => w.2), (mem_verticalSpace_timeProduct hM hx _).2 w.1.2⟩
  left_inv v :=
    Subtype.ext (Prod.ext rfl (funext fun i => congrArg v.1.2 (Subsingleton.elim 0 i)))
  right_inv _ := rfl

/-- A number and a closed manifold with a structure on the sum of a line and its tangent bundle
are exactly one object of the cobordism category. -/
theorem existsUnique_cobObj (hM : IsSubmanifold d M) (hc : IsCompact M)
    {f : lineSumTangent M → TotalSpace F E} (hf : IsLineSumStructure F M f) (a : ℝ) :
    ∃! A : CobObj F E (d + 1) 0, (∀ s, A.time s = a) ∧ A.cylinder = cylinderGraph f := by
  have hmem (q : verticalBundle (timeProduct M)) :
      (q.1.1.1, q.1.2.1, q.1.2.2 0) ∈ lineSumTangent M :=
    ⟨q.2.1, (mem_verticalSpace_timeProduct hM q.2.1 _).1 q.2.2⟩
  let g : verticalBundle (timeProduct M) → TotalSpace F E := fun q => f ⟨_, hmem q⟩
  have hg : IsBundleMap F (timeProduct M) g := by
    refine ⟨hf.1.comp (Continuous.subtype_mk (by fun_prop) hmem), fun x => ?_⟩
    obtain ⟨b, L, hL⟩ := hf.2 x.1.1 x.2
    exact ⟨b, (verticalEquiv hM x.2).trans L, fun v => hL (verticalEquiv hM x.2 v)⟩
  have hgraph : bundleGraph g = cylinderGraph f := by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨⟨_, hmem q⟩, rfl, Prod.ext rfl (funext fun i => congrArg q.1.2.2
        (Subsingleton.elim i 0)), rfl⟩
    · rintro ⟨q, h₁, h₂, h₃⟩
      exact ⟨⟨((q.1.1, z.1.1.2), q.1.2.1, fun _ => q.1.2.2), q.2.1,
        (mem_verticalSpace_timeProduct hM q.2.1 _).2 q.2.2⟩,
        Prod.ext (Prod.ext (Prod.ext h₁.symm rfl) h₂.symm) h₃.symm⟩
  refine ⟨⟨fun _ => a, ⟨fun _ => a, contDiff_const, fun _ => rfl⟩, cylinderGraph f, ?_,
    .of_isFamily (isFamily_timeProduct hM hc) hg hgraph⟩, ⟨fun _ => rfl, rfl⟩, fun A hA => ?_⟩
  · rintro t z ⟨q, h⟩
    exact ⟨q, h⟩
  · exact CobObj.ext (funext hA.1) hA.2

/-- If `ℝ × M` is a family of manifolds of dimension `d + 1` over the point, then `M` is a closed
manifold of dimension `d`. -/
theorem isSubmanifold_of_isFamily_timeProduct
    (h : IsFamily (d + 1) Set.univ (timeProduct M)) : IsSubmanifold d M ∧ IsCompact M := by
  constructor
  · intro p hp
    let N : Set ((Fin r → ℝ) × (Fin 1 → ℝ)) := {y | y.1 ∈ M}
    have h₁ := (h.submersion (p, 0, ExtSimplex.vertex 0) hp).mono
      (0 : (Fin (0 + 1) → ℝ) →ₗ[ℝ] ℝ) (T' := ⊥)
      (fun w' hw' => ⟨0, Submodule.zero_mem _, ((Submodule.mem_bot ℝ).1 hw').symm ▸ rfl⟩)
      (fun _ _ => Submodule.zero_mem _)
    have hcomp : (0 : (Fin (0 + 1) → ℝ) →ₗ[ℝ] ℝ).comp (simplexProj r 1 0) =
        (0 : (Fin r → ℝ) × (Fin 1 → ℝ) →ₗ[ℝ] ℝ).comp
          (Ambient.toBase r 1 : Ambient r 1 0 →ₗ[ℝ] (Fin r → ℝ) × (Fin 1 → ℝ)) :=
      LinearMap.ext fun e => rfl
    rw [hcomp] at h₁
    obtain ⟨hpN, c, F, hc, hF, -⟩ := IsSubmersiveOnAt.of_toAmbient_zero (N := N)
      (x := (p, 0, ExtSimplex.vertex 0)) hp h₁
    have hT (w : Fin 1 → ℝ) : fderiv ℝ F (p, 0) (0, w) = 0 := by
      have hw : ((0, w) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈ tangentSpace N (p, 0) := by
        refine mem_tangentSpace_of_hasDerivAt (γ := fun t : ℝ => (p, t • w)) ?_ (by simp)
          (Filter.Eventually.of_forall fun t => hp)
        exact (hasDerivAt_const 0 p).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w)
      rwa [tangentSpace_eq_ker hF hpN] at hw
    obtain ⟨hsm, hsur, U, hU, hpU, hNU⟩ := hF
    let j : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin 1 → ℝ) := .inl ℝ _ _
    have hd : HasFDerivAt (F ∘ j) ((fderiv ℝ F (p, 0)).comp j) p :=
      HasFDerivAt.comp p (hsm.differentiable (by simp) (p, 0)).hasFDerivAt j.hasFDerivAt
    refine ⟨c, F ∘ j, ?_, hsm.comp j.contDiff, fun y => ?_, j ⁻¹' U, hU.preimage j.continuous,
      hpU, ?_⟩
    · rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at hc
      rw [Module.finrank_fin_fun]
      omega
    · obtain ⟨⟨v, w⟩, rfl⟩ := hsur y
      refine ⟨v, ?_⟩
      rw [hd.fderiv, show ((v, w) : (Fin r → ℝ) × (Fin 1 → ℝ)) = (v, 0) + (0, w) by simp, map_add,
        hT, add_zero]
      rfl
    · rw [Set.preimage_comp, ← Set.preimage_inter, ← hNU]
      rfl
  · have hK := h.isCompact_inter ({0} ×ˢ Set.univ) (Set.subset_univ _)
      (isCompact_singleton.prod (Set.subsingleton_univ_iff.2
        ⟨fun s t => s.eq_vertex_zero.trans t.eq_vertex_zero.symm⟩).isCompact)
    convert hK.image continuous_fst using 1
    ext p
    exact ⟨fun hp => ⟨(p, 0, ExtSimplex.vertex 0), ⟨hp, rfl, trivial⟩, rfl⟩,
      fun ⟨x, hx, h⟩ => h ▸ hx.1⟩

/-- Every object of the cobordism category is a number with a closed manifold with a structure on
the sum of a line and its tangent bundle. -/
theorem exists_eq_cylinderGraph (A : CobObj F E (d + 1) 0) :
    ∃ (r : ℕ) (M : Set (Fin r → ℝ)) (f : lineSumTangent M → TotalSpace F E), IsSubmanifold d M ∧
      IsCompact M ∧ IsLineSumStructure F M f ∧ A.cylinder = cylinderGraph f := by
  obtain ⟨U, -, hs, r, C, f, hC, hf, hG⟩ := A.isFamily (ExtSimplex.vertex 0)
  obtain rfl : U = Set.univ := Set.eq_univ_of_forall fun s => s.eq_vertex_zero ▸ hs
  rw [Set.preimage_univ, Set.inter_univ] at hC
  replace hG : bundleGraph f = A.cylinder := by simpa using hG
  have key (q : verticalBundle C) (t : ℝ) : ∃ q' : verticalBundle C,
      q'.1 = ((q.1.1.1, fun i => q.1.1.2.1 i + t, q.1.1.2.2), q.1.2) ∧ f q' = f q := by
    have hz := A.translate_mem t ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), f q)
      (hG ▸ ⟨q, rfl⟩)
    rw [← hG] at hz
    obtain ⟨q', hq'⟩ := hz
    have h₁ : extendZero r q'.1.1.1 = extendZero r q.1.1.1 := congrArg (fun z => z.1.1.1) hq'
    have h₂ : q'.1.1.2 = (fun i => q.1.1.2.1 i + t, q.1.1.2.2) := congrArg (fun z => z.1.1.2) hq'
    have h₃ : extendZero r q'.1.2.1 = extendZero r q.1.2.1 := congrArg (fun z => z.1.2.1) hq'
    have h₄ : q'.1.2.2 = q.1.2.2 := congrArg (fun z => z.1.2.2) hq'
    exact ⟨q', Prod.ext (Prod.ext (extendZero_injective r h₁) h₂)
      (Prod.ext (extendZero_injective r h₃) h₄), congrArg Prod.snd hq'⟩
  obtain ⟨M, rfl⟩ : ∃ M, C = timeProduct M := by
    refine ⟨{p | (p, 0, ExtSimplex.vertex 0) ∈ C}, Set.ext fun x => ?_⟩
    have hx (x : Total r 1 0) (hx : x ∈ C) (t : Fin 1 → ℝ) : (x.1, t, ExtSimplex.vertex 0) ∈ C := by
      obtain ⟨q', hq', -⟩ := key ⟨(x, 0), hx, Submodule.zero_mem _⟩ (t 0 - x.2.1 0)
      have h := q'.2.1
      rw [hq'] at h
      convert h using 3
      · exact funext fun i => by rw [Subsingleton.elim i 0]; simp
      · exact x.2.2.eq_vertex_zero.symm
    refine ⟨fun h => hx x h 0, fun h => ?_⟩
    have h' := hx _ h x.2.1
    rwa [← x.2.2.eq_vertex_zero] at h'
  obtain ⟨hM, hc⟩ := isSubmanifold_of_isFamily_timeProduct hC
  have hmem (q : lineSumTangent M) (t : Fin 1 → ℝ) (s : ExtSimplex 0) :
      ((q.1.1, t, s), q.1.2.1, fun _ => q.1.2.2) ∈ verticalBundle (timeProduct M) :=
    ⟨q.2.1, (mem_verticalSpace_timeProduct hM q.2.1 _).2 q.2.2⟩
  refine ⟨r, M, fun q => f ⟨_, hmem q 0 (ExtSimplex.vertex 0)⟩, hM, hc,
    ⟨hf.1.comp (Continuous.subtype_mk (by fun_prop) fun q => hmem q 0 _), fun p hp => ?_⟩, ?_⟩
  · obtain ⟨b, L, hL⟩ := hf.2 ⟨(p, 0, ExtSimplex.vertex 0), hp⟩
    let T := verticalEquiv (x := (p, 0, ExtSimplex.vertex 0)) hM hp
    exact ⟨b, T.symm.trans L, fun w => hL (T.symm w)⟩
  · rw [← hG]
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨q', hq', hf'⟩ := key q (-q.1.1.2.1 0)
      refine ⟨⟨(q.1.1.1, q.1.2.1, q.1.2.2 0), q.2.1,
        (mem_verticalSpace_timeProduct hM q.2.1 _).1 q.2.2⟩, rfl,
        Prod.ext rfl (funext fun i => congrArg q.1.2.2 (Subsingleton.elim i 0)), ?_⟩
      refine hf'.symm.trans (congrArg f (Subtype.ext (hq'.trans (Prod.ext (Prod.ext rfl
        (Prod.ext (funext fun i => ?_) q.1.1.2.2.eq_vertex_zero))
          (Prod.ext rfl (funext fun i => congrArg q.1.2.2 (Subsingleton.elim i 0)))))))
      rw [Subsingleton.elim i 0]
      exact add_neg_cancel _
    · rintro ⟨q, h₁, h₂, h₃⟩
      obtain ⟨q', hq', hf'⟩ := key ⟨_, hmem q 0 (ExtSimplex.vertex 0)⟩ (z.1.1.2.1 0)
      refine ⟨q', Prod.ext (Prod.ext ((congrArg (fun y => y.1.toInf) hq').trans ?_)
        ((congrArg (fun y => (extendZero r y.2.1, y.2.2)) hq').trans h₂.symm)) (hf'.trans h₃.symm)⟩
      refine Prod.ext h₁.symm (Prod.ext (funext fun i => ?_) z.1.1.2.2.eq_vertex_zero.symm)
      rw [Subsingleton.elim i 0]
      exact zero_add _

end Checks
