import Canon.Bordism.Higher.BoxBordism
import Canon.Lemmas.Bordism.Higher.StrBundle
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.GaussStructure
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Tangential structures on bordisms embedded in a box

A bordism embedded in a box is a family of embedded bordisms over the one-point extended simplex
`|Δ^0|_e`.  This file compares the two ways to put an `(X, E)`-structure on it: on the tangent
bundle of the bordism, a subspace of `M × (ℝ^r × ℝ^d)`, and on the vertical tangent bundle of the
family over the point.  The tangent spaces of the bordism are the vertical tangent spaces of the
family, the two bundles are homeomorphic, and an isomorphism of one of them with the pullback of
`E` is one of the other.
-/

open Bundle Filter Topology

namespace HigherBord

section Pushforward

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- The derivative at `x` of a map `φ` carries the tangent space at `x` of a subset `M` with a
local equation at its point `x` into the tangent space of the image of `M` at `φ x`. -/
theorem map_mem_tangentSpace_image [CompleteSpace E] {M : Set E} {x : E} (hx : x ∈ M) {c : ℕ}
    {G : E → Fin c → ℝ} (hG : IsLocalEquation M x G) {φ : E → E'} {L : E →L[ℝ] E'}
    (hφ : HasFDerivAt φ L x) {v : E} (hv : v ∈ tangentSpace M x) :
    L v ∈ tangentSpace (φ '' M) (φ x) := by
  rw [tangentSpace_eq_ker hG hx] at hv
  obtain ⟨γ, hγ, h0, hM⟩ := hG.exists_curve hx (by simpa using hv)
  have hφ' : HasFDerivAt φ L (γ 0) := h0 ▸ hφ
  refine mem_tangentSpace_of_hasDerivAt (γ := φ ∘ γ) (hφ'.comp_hasDerivAt 0 hγ)
    (by rw [Function.comp_apply, h0]) ?_
  filter_upwards [hM] with t ht
  exact ⟨γ t, ht, rfl⟩

end Pushforward

section Bridge

variable {r n d : ℕ} {k : Fin d → ℕ}

/-- The base of a family over the one-point extended simplex: the set of the points of
`ℝ^r × ℝ^d` over which the family has a point. -/
theorem PBordSimplex.setOf_vertex_mem_eq (σ : PBordSimplex r n d k 0)
    {M : Set ((Fin r → ℝ) × (Fin d → ℝ))} (hM : σ.M = {x | (x.1, x.2.1) ∈ M}) :
    {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M} = M := by
  ext y
  rw [hM]
  rfl

/-- A bordism embedded in a box is a submanifold of `ℝ^r × ℝ^d` of its dimension. -/
theorem IsBoxBordism.isSubmanifold {I : ∀ i : Fin d, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)}
    {M : Set ((Fin r → ℝ) × (Fin d → ℝ))} (h : IsBoxBordism r n I M) : IsSubmanifold n M := by
  obtain ⟨σ, -, hM⟩ := h
  have := σ.isSubmanifold_base
  rwa [σ.setOf_vertex_mem_eq hM] at this

/-- Over the one-point extended simplex the vertical tangent spaces of a family of embedded
bordisms are the tangent spaces of its base, the bordism itself. -/
theorem PBordSimplex.verticalSpace_eq_tangentSpace (σ : PBordSimplex r n d k 0)
    {M : Set ((Fin r → ℝ) × (Fin d → ℝ))} (hM : σ.M = {x | (x.1, x.2.1) ∈ M})
    {x : Total r d 0} (hx : x ∈ σ.M) :
    verticalSpace σ.M x = tangentSpace M (x.1, x.2.1) := by
  have hxM : (x.1, x.2.1) ∈ M := by
    rw [hM] at hx
    exact hx
  have hx' : x.toAmbient ∈ Total.toAmbient '' σ.M := ⟨x, hx, rfl⟩
  have himg : (Ambient.toBase r d) '' (Total.toAmbient '' σ.M) = M := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hM] at hz
      exact hz
    · intro hy
      exact ⟨_, ⟨(y.1, y.2, ExtSimplex.vertex 0), by rw [hM]; exact hy, rfl⟩, rfl⟩
  have himg' : (fun y : (Fin r → ℝ) × (Fin d → ℝ) =>
      Ambient.ofBase r d y + ((0, 0, fun _ => 1) : Ambient r d 0)) '' M =
        Total.toAmbient '' σ.M := by
    ext e
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(y.1, y.2, ExtSimplex.vertex 0), by rw [hM]; exact hy, ?_⟩
      refine Prod.ext (by simp [Total.toAmbient, Ambient.ofBase_apply])
        (Prod.ext (by simp [Total.toAmbient, Ambient.ofBase_apply]) ?_)
      funext i
      rw [Fin.fin_one_eq_zero i]
      simp [Total.toAmbient, Ambient.ofBase_apply, ExtSimplex.vertex]
    · rintro ⟨z, hz, rfl⟩
      rw [hM] at hz
      refine ⟨(z.1, z.2.1), hz, ?_⟩
      refine Prod.ext (by simp [Total.toAmbient, Ambient.ofBase_apply])
        (Prod.ext (by simp [Total.toAmbient, Ambient.ofBase_apply]) ?_)
      funext i
      have h := z.2.2.2
      rw [Fin.sum_univ_one] at h
      rw [Fin.fin_one_eq_zero i]
      simp [Total.toAmbient, Ambient.ofBase_apply, h]
  have : CompleteSpace (Ambient r d 0) := FiniteDimensional.complete ℝ _
  have : CompleteSpace ((Fin r → ℝ) × (Fin d → ℝ)) := FiniteDimensional.complete ℝ _
  apply le_antisymm
  · intro v hv
    obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion x hx
    have h := map_mem_tangentSpace_image hx' hF (Ambient.toBase r d).hasFDerivAt
      (v := (v.1, v.2, 0)) hv
    rw [himg] at h
    exact h
  · intro v hv
    obtain ⟨c, G, -, hG⟩ := σ.isSubmanifold_base (x.1, x.2.1)
      (by rw [σ.setOf_vertex_mem_eq hM]; exact hxM)
    rw [σ.setOf_vertex_mem_eq hM] at hG
    have h := map_mem_tangentSpace_image hxM hG
      ((Ambient.ofBase r d).hasFDerivAt.add_const ((0, 0, fun _ => 1) : Ambient r d 0)) hv
    rw [himg'] at h
    have hpt : Ambient.ofBase r d (x.1, x.2.1) + ((0, 0, fun _ => 1) : Ambient r d 0) =
        x.toAmbient := by
      refine Prod.ext (by simp [Total.toAmbient, Ambient.ofBase_apply])
        (Prod.ext (by simp [Total.toAmbient, Ambient.ofBase_apply]) ?_)
      funext i
      have h := x.2.2.2
      rw [Fin.sum_univ_one] at h
      rw [Fin.fin_one_eq_zero i]
      simp [Total.toAmbient, Ambient.ofBase_apply, h]
    rw [hpt] at h
    exact h

end Bridge

section Structure

variable {r n d : ℕ} {k : Fin d → ℕ} {M : Set ((Fin r → ℝ) × (Fin d → ℝ))}

/-- The points of a family over the one-point extended simplex lie over its base. -/
theorem PBordSimplex.mem_base (σ : PBordSimplex r n d k 0) (hM : σ.M = {x | (x.1, x.2.1) ∈ M})
    {x : Total r d 0} (hx : x ∈ σ.M) : (x.1, x.2.1) ∈ M := by
  rw [hM] at hx
  exact hx

/-- The map from the tangent bundle of the base `M` of a family `σ` over the one-point extended
simplex to the vertical tangent bundle of the family. -/
def PBordSimplex.toVerticalBundle (σ : PBordSimplex r n d k 0)
    (hM : σ.M = {x | (x.1, x.2.1) ∈ M})
    (p : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
      p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))}) : verticalBundle σ.M :=
  ⟨((p.1.1.1.1, p.1.1.1.2, ExtSimplex.vertex 0), p.1.2),
    have h : ((p.1.1.1.1, p.1.1.1.2, ExtSimplex.vertex 0) : Total r d 0) ∈ σ.M := by
      rw [hM]
      exact p.1.1.2
    ⟨h, by rw [σ.verticalSpace_eq_tangentSpace hM h]; exact p.2⟩⟩

/-- The map from the vertical tangent bundle of a family `σ` over the one-point extended simplex
to the tangent bundle of its base `M`. -/
def PBordSimplex.ofVerticalBundle (σ : PBordSimplex r n d k 0)
    (hM : σ.M = {x | (x.1, x.2.1) ∈ M}) (q : verticalBundle σ.M) :
    {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
      p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))} :=
  ⟨(⟨(q.1.1.1, q.1.1.2.1), σ.mem_base hM q.2.1⟩, q.1.2),
    (σ.verticalSpace_eq_tangentSpace hM q.2.1) ▸ q.2.2⟩

/-- The map from the tangent bundle of the base to the vertical tangent bundle is continuous. -/
theorem PBordSimplex.continuous_toVerticalBundle (σ : PBordSimplex r n d k 0)
    (hM : σ.M = {x | (x.1, x.2.1) ∈ M}) : Continuous (σ.toVerticalBundle hM) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun p : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
      p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))} =>
        ((p.1.1 : (Fin r → ℝ) × (Fin d → ℝ))) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  exact ((continuous_fst.comp h1).prodMk ((continuous_snd.comp h1).prodMk continuous_const)).prodMk
    (continuous_snd.comp continuous_subtype_val)

/-- The map from the vertical tangent bundle to the tangent bundle of the base is continuous. -/
theorem PBordSimplex.continuous_ofVerticalBundle (σ : PBordSimplex r n d k 0)
    (hM : σ.M = {x | (x.1, x.2.1) ∈ M}) : Continuous (σ.ofVerticalBundle hM) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun q : verticalBundle σ.M => (q.1.1 : Total r d 0) :=
    continuous_fst.comp continuous_subtype_val
  exact (Continuous.subtype_mk ((continuous_fst.comp h1).prodMk
    (continuous_fst.comp (continuous_snd.comp h1))) _).prodMk
    (continuous_snd.comp continuous_subtype_val)

/-- Going to the vertical tangent bundle and back is the identity. -/
theorem PBordSimplex.ofVerticalBundle_toVerticalBundle (σ : PBordSimplex r n d k 0)
    (hM : σ.M = {x | (x.1, x.2.1) ∈ M})
    (p : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
      p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))}) :
    σ.ofVerticalBundle hM (σ.toVerticalBundle hM p) = p :=
  rfl

/-- The map from the tangent bundle of the base to the vertical tangent bundle induces the
topology of the tangent bundle. -/
theorem PBordSimplex.isInducing_toVerticalBundle (σ : PBordSimplex r n d k 0)
    (hM : σ.M = {x | (x.1, x.2.1) ∈ M}) : IsInducing (σ.toVerticalBundle hM) :=
  IsInducing.of_comp (σ.continuous_toVerticalBundle hM) (σ.continuous_ofVerticalBundle hM)
    (by
      have h : σ.ofVerticalBundle hM ∘ σ.toVerticalBundle hM = id :=
        funext (σ.ofVerticalBundle_toVerticalBundle hM)
      rw [h]
      exact IsInducing.id)

/-- Linear isomorphisms from the tangent spaces of a subset `N` of a normed space onto the fibres
of `E` over the values of a map `f` form a bijection from the tangent bundle of `N` onto the
pullback of `E` along `f`. -/
theorem bijective_tangent_triv {X : Type*} (F : Type*) {E : X → Type*} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {N : Set A}
    (f : N → X) (triv : ∀ y : N, tangentSpace N (y : A) ≃ₗ[ℝ] E (f y)) :
    Function.Bijective fun p : {p : N × A // p.2 ∈ tangentSpace N (p.1 : A)} =>
      (TotalSpace.mk' F p.1.1 (triv p.1.1 ⟨p.1.2, p.2⟩) : TotalSpace F (Bundle.Pullback f E)) := by
  constructor
  · rintro ⟨⟨y, v⟩, hv⟩ ⟨⟨y', v'⟩, hv'⟩ h
    have h1 : y = y' := congrArg (fun z : TotalSpace F (Bundle.Pullback f E) => z.proj) h
    subst h1
    have h' : (TotalSpace.mk' F y (triv y ⟨v, hv⟩) : TotalSpace F (Bundle.Pullback f E)) =
        TotalSpace.mk' F y (triv y ⟨v', hv'⟩) := h
    have h2 : triv y ⟨v, hv⟩ = triv y ⟨v', hv'⟩ :=
      (TotalSpace.mk_inj (F := F) (E := Bundle.Pullback f E) (b := y)).mp h'
    have h3 : v = v' := congrArg Subtype.val ((triv y).injective h2)
    subst h3
    rfl
  · rintro ⟨y, e⟩
    refine ⟨⟨(y, ((triv y).symm e : A)), ((triv y).symm e).2⟩, ?_⟩
    exact congrArg (fun u : E (f y) => (TotalSpace.mk' F y u : TotalSpace F (Bundle.Pullback f E)))
      ((triv y).apply_symm_apply e)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- A structured simplex over the one-point extended simplex gives a tangential structure on its
base `M`: if a map `f` from `M` to `X` and linear isomorphisms `triv y` from the tangent spaces
of `M` onto the fibres of `E` over the values of `f` take the values of the total map of the
simplex, then `f` is continuous and the map from the tangent bundle of `M` to the pullback of
`E` along `f` is a homeomorphism. -/
theorem StrSimplex.isHomeomorph_tangent (σ : StrSimplex F E r n d k 0)
    (hM : σ.M = {x | (x.1, x.2.1) ∈ M}) (f : M → X)
    (triv : ∀ y : M, tangentSpace M (y : (Fin r → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] E (f y))
    (h : ∀ (q : verticalBundle σ.M) (hy : (q.1.1.1, q.1.1.2.1) ∈ M)
      (hv : q.1.2 ∈ tangentSpace M (q.1.1.1, q.1.1.2.1)),
      σ.total q = TotalSpace.mk' F (f ⟨_, hy⟩) (triv ⟨_, hy⟩ ⟨q.1.2, hv⟩)) :
    Continuous f ∧
      IsHomeomorph fun p : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
          p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))} =>
        (TotalSpace.mk' F p.1.1 (triv p.1.1 ⟨p.1.2, p.2⟩) :
          TotalSpace F (Bundle.Pullback f E)) := by
  have htot : ∀ p : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
      p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))},
      σ.total (σ.toPBordSimplex.toVerticalBundle hM p) =
        TotalSpace.mk' F (f p.1.1) (triv p.1.1 ⟨p.1.2, p.2⟩) := fun p =>
    h (σ.toPBordSimplex.toVerticalBundle hM p) p.1.1.2 p.2
  have hθ := σ.toPBordSimplex.continuous_toVerticalBundle hM
  constructor
  · have hzero : Continuous fun y : M =>
        (⟨(y, 0), Submodule.zero_mem _⟩ : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
          p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))}) :=
      Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
    have h1 : Continuous fun y : M => (σ.total (σ.toPBordSimplex.toVerticalBundle hM
        ⟨(y, 0), Submodule.zero_mem _⟩)).proj :=
      (FiberBundle.continuous_proj F E).comp (σ.continuous_total.comp (hθ.comp hzero))
    refine h1.congr fun y => ?_
    rw [htot]
  · rw [isHomeomorph_iff_isEmbedding_surjective]
    have hbij := bijective_tangent_triv F f triv
    refine ⟨⟨?_, hbij.1⟩, hbij.2⟩
    have hι : IsInducing fun y : (Fin r → ℝ) × (Fin d → ℝ) =>
        ((y.1, y.2, ExtSimplex.vertex 0) : Total r d 0) :=
      IsInducing.of_comp (g := fun x : Total r d 0 => (x.1, x.2.1)) (by fun_prop)
        (by fun_prop) IsInducing.id
    have hj : IsInducing fun z : M × TotalSpace F E =>
        (((z.1.1.1, z.1.1.2, ExtSimplex.vertex 0) : Total r d 0), z.2) :=
      (hι.comp IsInducing.subtypeVal).prodMap IsInducing.id
    have h1 : IsInducing ((fun q : verticalBundle σ.M => ((q.1.1 : Total r d 0), σ.total q)) ∘
        σ.toPBordSimplex.toVerticalBundle hM) :=
      σ.isEmbedding_total.isInducing.comp (σ.toPBordSimplex.isInducing_toVerticalBundle hM)
    have h2 : ((fun q : verticalBundle σ.M => ((q.1.1 : Total r d 0), σ.total q)) ∘
        σ.toPBordSimplex.toVerticalBundle hM) =
        (fun z : M × TotalSpace F E =>
          (((z.1.1.1, z.1.1.2, ExtSimplex.vertex 0) : Total r d 0), z.2)) ∘
        ((pullbackTotalSpaceEmbedding f : TotalSpace F (Bundle.Pullback f E) → _) ∘
          fun p : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
              p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))} =>
            (TotalSpace.mk' F p.1.1 (triv p.1.1 ⟨p.1.2, p.2⟩) :
              TotalSpace F (Bundle.Pullback f E))) := by
      funext p
      exact Prod.ext rfl (htot p)
    rw [h2] at h1
    exact ((inducing_pullbackTotalSpaceEmbedding F E f).of_comp_iff).1 (hj.of_comp_iff.1 h1)

/-- A tangential structure on the base `M` of a family `τ` over the one-point extended simplex
gives a structured simplex: a continuous map `f` from `M` to `X` and linear isomorphisms
`triv y` from the tangent spaces of `M` onto the fibres of `E` over the values of `f` that form
a continuous map from the tangent bundle of `M` to the total space of `E` are the values of the
total map of a structured simplex on `τ`. -/
theorem PBordSimplex.exists_strSimplex_of_continuous (τ : PBordSimplex r n d k 0)
    (hM : τ.M = {x | (x.1, x.2.1) ∈ M}) (f : M → X) (hf : Continuous f)
    (triv : ∀ y : M, tangentSpace M (y : (Fin r → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] E (f y))
    (hcont : Continuous fun p : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
        p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))} =>
      TotalSpace.mk' F (f p.1.1) (triv p.1.1 ⟨p.1.2, p.2⟩)) :
    ∃ σ : StrSimplex F E r n d k 0, σ.toPBordSimplex = τ ∧
      ∀ (q : verticalBundle σ.M) (hy : (q.1.1.1, q.1.1.2.1) ∈ M)
        (hv : q.1.2 ∈ tangentSpace M (q.1.1.1, q.1.1.2.1)),
        σ.total q = TotalSpace.mk' F (f ⟨_, hy⟩) (triv ⟨_, hy⟩ ⟨q.1.2, hv⟩) := by
  have hmem : ∀ x : τ.M, ((x : Total r d 0).1, (x : Total r d 0).2.1) ∈ M := fun x =>
    τ.mem_base hM x.2
  refine ⟨StrSimplex.ofContinuous τ (fun x => f ⟨_, hmem x⟩)
    (hf.comp (Continuous.subtype_mk (by fun_prop) _))
    (fun x => (LinearEquiv.ofEq _ _ (τ.verticalSpace_eq_tangentSpace hM x.2)).trans
      (triv ⟨_, hmem x⟩))
    (hcont.comp (τ.continuous_ofVerticalBundle hM)), rfl, fun q hy hv => rfl⟩

/-- On a bordism embedded in a box, continuous linear isomorphisms from the tangent spaces onto
the fibres of `E` form an isomorphism of vector bundles: if the map from the tangent bundle of
the base `M` of a family over the one-point extended simplex to the total space of `E` is
continuous, then the map to the pullback of `E` is a homeomorphism. -/
theorem PBordSimplex.isHomeomorph_tangent_of_continuous (τ : PBordSimplex r n d k 0)
    (hM : τ.M = {x | (x.1, x.2.1) ∈ M}) (f : M → X) (hf : Continuous f)
    (triv : ∀ y : M, tangentSpace M (y : (Fin r → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] E (f y))
    (hcont : Continuous fun p : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
        p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))} =>
      TotalSpace.mk' F (f p.1.1) (triv p.1.1 ⟨p.1.2, p.2⟩)) :
    IsHomeomorph fun p : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
        p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))} =>
      (TotalSpace.mk' F p.1.1 (triv p.1.1 ⟨p.1.2, p.2⟩) :
        TotalSpace F (Bundle.Pullback f E)) := by
  obtain ⟨σ, rfl, h⟩ := τ.exists_strSimplex_of_continuous hM f hf triv hcont
  exact (σ.isHomeomorph_tangent hM f triv h).2

/-- The map to `X` that a structured simplex over the one-point extended simplex gives on its
base `M`. -/
def StrSimplex.tangentBase (σ : StrSimplex F E r n d k 0) (hM : σ.M = {x | (x.1, x.2.1) ∈ M})
    (y : M) : X :=
  σ.base ⟨(y.1.1, y.1.2, ExtSimplex.vertex 0), by rw [hM]; exact y.2⟩

/-- The linear isomorphisms from the tangent spaces of the base `M` onto the fibres of `E` that
a structured simplex over the one-point extended simplex gives: a tangent vector of `M` is a
vertical tangent vector of the family, and goes to its image under the structure. -/
noncomputable def StrSimplex.tangentTriv (σ : StrSimplex F E r n d k 0)
    (hM : σ.M = {x | (x.1, x.2.1) ∈ M}) (y : M) :
    tangentSpace M (y : (Fin r → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] E (σ.tangentBase hM y) :=
  (LinearEquiv.ofEq _ _ (σ.toPBordSimplex.verticalSpace_eq_tangentSpace hM
    (x := (y.1.1, y.1.2, ExtSimplex.vertex 0)) (by rw [hM]; exact y.2)).symm).trans
    (σ.triv ⟨(y.1.1, y.1.2, ExtSimplex.vertex 0), by rw [hM]; exact y.2⟩)

/-- The value of the isomorphism on a tangent vector is the value of the structure on it. -/
theorem StrSimplex.tangentTriv_apply (σ : StrSimplex F E r n d k 0)
    (hM : σ.M = {x | (x.1, x.2.1) ∈ M}) (y : M)
    (v : tangentSpace M (y : (Fin r → ℝ) × (Fin d → ℝ))) :
    TotalSpace.mk' F (σ.tangentBase hM y) (σ.tangentTriv hM y v) =
      σ.total ⟨((y.1.1, y.1.2, ExtSimplex.vertex 0), v.1), by rw [hM]; exact y.2,
        by
          rw [σ.toPBordSimplex.verticalSpace_eq_tangentSpace hM (by rw [hM]; exact y.2)]
          exact v.2⟩ :=
  rfl

/-- A structured simplex over the one-point extended simplex is a tangential structure on its
base: its map to `X` is continuous on the base, and its isomorphisms form a homeomorphism from
the tangent bundle of the base onto the pullback of `E`. -/
theorem StrSimplex.isHomeomorph_tangentTriv (σ : StrSimplex F E r n d k 0)
    (hM : σ.M = {x | (x.1, x.2.1) ∈ M}) :
    Continuous (σ.tangentBase hM) ∧
      IsHomeomorph fun p : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
          p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))} =>
        (TotalSpace.mk' F p.1.1 (σ.tangentTriv hM p.1.1 ⟨p.1.2, p.2⟩) :
          TotalSpace F (Bundle.Pullback (σ.tangentBase hM) E)) := by
  refine σ.isHomeomorph_tangent hM _ _ fun q hy hv => ?_
  rw [σ.tangentTriv_apply hM ⟨_, hy⟩ ⟨q.1.2, hv⟩]
  exact σ.total_congr
    (Prod.ext (Prod.ext rfl (Prod.ext rfl (ExtSimplex.eq_vertex_zero _))) rfl)

/-- The fibres of a vector bundle have the dimension of its model fibre. -/
theorem finrank_fibre_eq (x : X) : Module.finrank ℝ (E x) = Module.finrank ℝ F :=
  ((trivializationAt F E x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt F E x)).toLinearEquiv.finrank_eq

end Structure

section Dimension

variable {r n d : ℕ} {k : Fin d → ℕ}

/-- A non-empty bordism embedded in a box has at most the dimension of the ambient space. -/
theorem IsBoxBordism.le_of_nonempty
    {I : ∀ i : Fin d, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)}
    {M : Set ((Fin r → ℝ) × (Fin d → ℝ))} (h : IsBoxBordism r n I M) (hne : M.Nonempty) :
    n ≤ r + d := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨c, -, hc, -⟩ := h.isSubmanifold y hy
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at hc
  omega

end Dimension

section Gauss

variable {r n d : ℕ} {k : Fin d → ℕ}

/-- Every bordism embedded in a box has a tangential structure for the tautological bundle over
the Grassmannian of `n`-planes of `ℝ^(r+d)`: the Gauss map, which sends a point to the tangent
plane at that point, with the identity of that plane. -/
theorem IsBoxBordism.exists_gauss {I : ∀ i : Fin d, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)}
    {M : Set ((Fin r → ℝ) × (Fin d → ℝ))} (h : IsBoxBordism r n I M) :
    ∃ (f : M → RealGrassmannian n (EuclideanSpace ℝ (Fin r ⊕ Fin d)))
      (triv : ∀ y : M, tangentSpace M (y : (Fin r → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ]
        RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d)) (f y)),
      (∀ y : M, (f y).toSubmodule =
        (tangentSpace M (y : (Fin r → ℝ) × (Fin d → ℝ))).map
          ((euclid r d).toLinearEquiv : _ →ₗ[ℝ] _)) ∧
      (∀ (y : M) (v : tangentSpace M (y : (Fin r → ℝ) × (Fin d → ℝ))),
        (triv y v).val = euclid r d v) ∧
      Continuous f ∧
      IsHomeomorph fun p : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
          p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))} =>
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.1.1 (triv p.1.1 ⟨p.1.2, p.2⟩) :
          TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Pullback f
            (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))))) := by
  obtain ⟨σ, -, hM⟩ := h
  have hM' : σ.gaussStr.M = {x | (x.1, x.2.1) ∈ M} := hM
  refine ⟨σ.gaussStr.tangentBase hM', σ.gaussStr.tangentTriv hM', fun y => ?_, fun y v => rfl,
    σ.gaussStr.isHomeomorph_tangentTriv hM'⟩
  have hy : ((y.1.1, y.1.2, ExtSimplex.vertex 0) : Total r d 0) ∈ σ.M := by
    rw [hM]
    exact y.2
  change (σ.gauss ⟨_, hy⟩).toSubmodule = _
  rw [σ.toSubmodule_gauss, verticalPlane, σ.verticalSpace_eq_tangentSpace hM hy]

end Gauss

section Open

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} {k : Fin n → ℕ} {B : Set ((Fin 0 → ℝ) × (Fin n → ℝ))}

/-- The linear isomorphisms from the tangent spaces of an open subset `B` of `ℝ^0 × ℝ^n`, which
are the whole space, onto the fibres of `E` given by linear isomorphisms `g y` from `ℝ^n`: at
the point `y` a vector `(u, w)` goes to `g y w`. -/
noncomputable def openTriv (hB : IsOpen B) {f : B → X}
    (g : ∀ y : B, (Fin n → ℝ) ≃ₗ[ℝ] E (f y)) (y : B) :
    tangentSpace B (y : (Fin 0 → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] E (f y) :=
  (LinearEquiv.ofTop _ (tangentSpace_eq_top_of_mem_nhds (hB.mem_nhds y.2))).trans
    (LinearEquiv.uniqueProd.trans (g y))

omit [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The value of the isomorphism on a tangent vector `(u, w)` is `g y w`. -/
theorem openTriv_apply (hB : IsOpen B) {f : B → X} (g : ∀ y : B, (Fin n → ℝ) ≃ₗ[ℝ] E (f y))
    (y : B) (v : tangentSpace B (y : (Fin 0 → ℝ) × (Fin n → ℝ))) :
    openTriv hB g y v = g y v.1.2 :=
  rfl

/-- An open box with a constant map to a point `x` of `X` and a constant frame of the fibre of
`E` over `x`: if an open subset `B` of `ℝ^0 × ℝ^n` is the base of a family of embedded bordisms
over the one-point extended simplex, then a linear isomorphism `g` from `ℝ^n` onto the fibre
of `E` over `x` gives a homeomorphism from the tangent bundle of `B` onto the pullback of `E`
along the constant map. -/
theorem PBordSimplex.isHomeomorph_openTriv_const [∀ x, IsTopologicalAddGroup (E x)]
    [∀ x, ContinuousSMul ℝ (E x)] (τ : PBordSimplex 0 n n k 0)
    (hM : τ.M = {x | (x.1, x.2.1) ∈ B}) (hB : IsOpen B) (x : X) (g : (Fin n → ℝ) ≃ₗ[ℝ] E x) :
    IsHomeomorph fun p : {p : B × ((Fin 0 → ℝ) × (Fin n → ℝ)) //
        p.2 ∈ tangentSpace B (p.1 : (Fin 0 → ℝ) × (Fin n → ℝ))} =>
      (TotalSpace.mk' F p.1.1 (openTriv hB (f := fun _ => x) (fun _ => g) p.1.1 ⟨p.1.2, p.2⟩) :
        TotalSpace F (Bundle.Pullback (fun _ : B => x) E)) := by
  refine τ.isHomeomorph_tangent_of_continuous hM _ continuous_const _ ?_
  have hg : Continuous g := g.toLinearMap.continuous_of_finiteDimensional
  have h : Continuous fun p : {p : B × ((Fin 0 → ℝ) × (Fin n → ℝ)) //
      p.2 ∈ tangentSpace B (p.1 : (Fin 0 → ℝ) × (Fin n → ℝ))} =>
      TotalSpace.mk' F x (g p.1.2.2) :=
    (FiberBundle.continuous_totalSpaceMk F E x).comp
      (hg.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  exact h

/-- The open unit cube of `ℝ^0 × ℝ^n` is open. -/
theorem isOpen_unitCube (n : ℕ) :
    IsOpen {x : (Fin 0 → ℝ) × (Fin n → ℝ) | ∀ i, 0 < x.2 i ∧ x.2 i < 1} := by
  have h : {x : (Fin 0 → ℝ) × (Fin n → ℝ) | ∀ i, 0 < x.2 i ∧ x.2 i < 1} =
      ⋂ i, {x : (Fin 0 → ℝ) × (Fin n → ℝ) | 0 < x.2 i ∧ x.2 i < 1} := by
    ext x
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))

/-- The open unit cube of `ℝ^0 × ℝ^n`, with the interval `[0, 1]` in every direction, is an
`n`-dimensional bordism embedded in a box. -/
theorem isBoxBordism_unitCube (n : ℕ) :
    IsBoxBordism 0 n (k := fun _ : Fin n => 0) (fun _ => ((fun _ => 0), (fun _ => 1)))
      {x | ∀ i, 0 < x.2 i ∧ x.2 i < 1} :=
  ⟨PBordSimplex.box fun _ => IntSimplex.const 0 0 0 1 one_pos, fun _ _ => rfl, rfl⟩

end Open

section Interval

/-- The open unit interval of `ℝ^0 × ℝ` is open. -/
theorem isOpen_unitInterval :
    IsOpen {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} :=
  (isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))

/-- The open unit interval of `ℝ^0 × ℝ` is the base of the box spanned by the interval
`[0, 1]`. -/
theorem PBordSimplex.box_M_unitInterval :
    (PBordSimplex.box fun _ : Fin 1 => IntSimplex.const 0 0 0 1 one_pos).M =
      {x | (x.1, x.2.1) ∈ {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1}} := by
  ext x
  exact ⟨fun h => h 0, fun h i => by rw [Fin.fin_one_eq_zero i]; exact h⟩

/-- The open unit interval of `ℝ^0 × ℝ`, with the interval `[0, 1]`, is a `1`-dimensional
bordism embedded in a box. -/
theorem isBoxBordism_unitInterval :
    IsBoxBordism 0 1 (k := fun _ : Fin 1 => 0) (fun _ => ((fun _ => 0), (fun _ => 1)))
      {x | 0 < x.2 0 ∧ x.2 0 < 1} :=
  ⟨PBordSimplex.box fun _ => IntSimplex.const 0 0 0 1 one_pos, fun _ _ => rfl,
    PBordSimplex.box_M_unitInterval⟩

/-- The framing of the open unit interval of `ℝ^0 × ℝ` by a nowhere vanishing function `c`: the
linear isomorphisms from its tangent spaces onto the fibre `ℝ` of the trivial line bundle over
a point that send the tangent vector `(u, w)` at `y` to `c y * w 0`. -/
noncomputable def intervalFraming
    (c : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} → ℝ) (hc : ∀ y, c y ≠ 0)
    (y : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1}) :
    tangentSpace {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1}
      (y : (Fin 0 → ℝ) × (Fin 1 → ℝ)) ≃ₗ[ℝ] Bundle.Trivial PUnit.{1} ℝ PUnit.unit :=
  openTriv isOpen_unitInterval (E := Bundle.Trivial PUnit.{1} ℝ) (f := fun _ => PUnit.unit)
    (fun y => (LinearEquiv.funUnique (Fin 1) ℝ ℝ).trans
      (LinearEquiv.smulOfNeZero ℝ ℝ (c y) (hc y))) y

/-- The value of the framing on the tangent vector `(u, w)` at `y` is `c y * w 0`. -/
theorem intervalFraming_apply
    (c : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} → ℝ) (hc : ∀ y, c y ≠ 0)
    (y : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1})
    (v : tangentSpace {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1}
      (y : (Fin 0 → ℝ) × (Fin 1 → ℝ))) :
    intervalFraming c hc y v = c y * v.1.2 0 :=
  rfl

/-- The framing of the open unit interval by a nowhere vanishing function `c` is an isomorphism
of vector bundles from the tangent bundle onto the trivial line bundle exactly when `c` is
continuous. -/
theorem isHomeomorph_intervalFraming_iff
    (c : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} → ℝ) (hc : ∀ y, c y ≠ 0) :
    (IsHomeomorph fun p : {p : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} ×
        ((Fin 0 → ℝ) × (Fin 1 → ℝ)) //
          p.2 ∈ tangentSpace {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1}
            (p.1 : (Fin 0 → ℝ) × (Fin 1 → ℝ))} =>
      (TotalSpace.mk' ℝ p.1.1 (intervalFraming c hc p.1.1 ⟨p.1.2, p.2⟩) :
        TotalSpace ℝ (Bundle.Pullback
          (fun _ : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} => PUnit.unit)
          (Bundle.Trivial PUnit.{1} ℝ)))) ↔ Continuous c := by
  constructor
  · intro h
    have h1 : Continuous fun z : TotalSpace ℝ (Bundle.Trivial PUnit.{1} ℝ) => z.2 :=
      continuous_snd.comp (Bundle.Trivial.homeomorphProd PUnit.{1} ℝ).continuous
    have h2 := h1.comp ((Pullback.continuous_lift ℝ (Bundle.Trivial PUnit.{1} ℝ)
      (fun _ : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} => PUnit.unit)).comp
      h.continuous)
    have hs : Continuous fun y : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} =>
        (⟨(y, (0, fun _ => 1)), by
          rw [tangentSpace_eq_top_of_mem_nhds (isOpen_unitInterval.mem_nhds y.2)]
          exact Submodule.mem_top⟩ :
          {p : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} ×
            ((Fin 0 → ℝ) × (Fin 1 → ℝ)) //
              p.2 ∈ tangentSpace {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1}
                (p.1 : (Fin 0 → ℝ) × (Fin 1 → ℝ))}) :=
      Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
    refine (h2.comp hs).congr fun y => ?_
    change c y * 1 = c y
    rw [mul_one]
  · intro h
    refine (PBordSimplex.box fun _ : Fin 1 => IntSimplex.const 0 0 0 1 one_pos
      ).isHomeomorph_tangent_of_continuous (F := ℝ) (E := Bundle.Trivial PUnit.{1} ℝ)
        PBordSimplex.box_M_unitInterval (fun _ => PUnit.unit) continuous_const
        (intervalFraming c hc) ?_
    rw [(Bundle.Trivial.isInducing_toProd PUnit.{1} ℝ).continuous_iff]
    have h3 : Continuous fun p : {p : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} ×
        ((Fin 0 → ℝ) × (Fin 1 → ℝ)) //
          p.2 ∈ tangentSpace {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1}
            (p.1 : (Fin 0 → ℝ) × (Fin 1 → ℝ))} => (PUnit.unit, c p.1.1 * p.1.2.2 0) :=
      continuous_const.prodMk ((h.comp (continuous_fst.comp continuous_subtype_val)).mul
        ((continuous_apply 0).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
    exact h3

/-- A framing of the open unit interval is no homeomorphism onto the total space of the trivial
line bundle over a point itself, in place of its pullback to the interval: the zero vectors at
two points have the same image. -/
theorem not_isHomeomorph_intervalFraming_total
    (c : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} → ℝ) (hc : ∀ y, c y ≠ 0) :
    ¬ IsHomeomorph fun p : {p : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} ×
        ((Fin 0 → ℝ) × (Fin 1 → ℝ)) //
          p.2 ∈ tangentSpace {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1}
            (p.1 : (Fin 0 → ℝ) × (Fin 1 → ℝ))} =>
      (TotalSpace.mk' ℝ PUnit.unit (intervalFraming c hc p.1.1 ⟨p.1.2, p.2⟩) :
        TotalSpace ℝ (Bundle.Trivial PUnit.{1} ℝ)) := by
  intro h
  have h1 : ((0, fun _ => 1 / 4) : (Fin 0 → ℝ) × (Fin 1 → ℝ)) ∈
      {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} := by norm_num
  have h2 : ((0, fun _ => 3 / 4) : (Fin 0 → ℝ) × (Fin 1 → ℝ)) ∈
      {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} := by norm_num
  have h3 := h.injective (a₁ := ⟨(⟨_, h1⟩, 0), Submodule.zero_mem _⟩)
    (a₂ := ⟨(⟨_, h2⟩, 0), Submodule.zero_mem _⟩) (by
      change (TotalSpace.mk' ℝ PUnit.unit (c ⟨_, h1⟩ * (0 : ℝ)) :
        TotalSpace ℝ (Bundle.Trivial PUnit.{1} ℝ)) = TotalSpace.mk' ℝ PUnit.unit (c ⟨_, h2⟩ * 0)
      rw [mul_zero, mul_zero])
  have h4 := congrFun (congrArg (fun p => (p.1.1 : (Fin 0 → ℝ) × (Fin 1 → ℝ)).2) h3) 0
  norm_num at h4

/-- The function on the open unit interval with the value `1` below `1/2` and the value `-1`
from `1/2` on. -/
noncomputable def intervalFlip
    (y : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1}) : ℝ :=
  if y.1.2 0 < 1 / 2 then 1 else -1

/-- The function `intervalFlip` vanishes nowhere. -/
theorem intervalFlip_ne_zero (y : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1}) :
    intervalFlip y ≠ 0 := by
  unfold intervalFlip
  split_ifs <;> norm_num

/-- The function `intervalFlip` is not continuous: it jumps at `1/2`. -/
theorem not_continuous_intervalFlip : ¬ Continuous intervalFlip := by
  intro h
  let y₀ : {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} :=
    ⟨(0, fun _ => 1 / 2), by norm_num⟩
  have hmem : ∀ m : ℕ, ((0, fun _ => 1 / 2 - 1 / 4 * (1 / ((m : ℝ) + 1))) :
      (Fin 0 → ℝ) × (Fin 1 → ℝ)) ∈
        {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1} := by
    intro m
    have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h2 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    constructor
    · change (0 : ℝ) < 1 / 2 - 1 / 4 * (1 / ((m : ℝ) + 1))
      linarith
    · change 1 / 2 - 1 / 4 * (1 / ((m : ℝ) + 1)) < (1 : ℝ)
      linarith
  have hlim : Tendsto (fun m : ℕ => (⟨_, hmem m⟩ :
      {x : (Fin 0 → ℝ) × (Fin 1 → ℝ) | 0 < x.2 0 ∧ x.2 0 < 1})) atTop (𝓝 y₀) := by
    rw [tendsto_subtype_rng]
    refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun _ => ?_)
    have h1 : Tendsto (fun m : ℕ => 1 / 2 - 1 / 4 * (1 / ((m : ℝ) + 1))) atTop
        (𝓝 (1 / 2 - 1 / 4 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [mul_zero, sub_zero] at h1
    exact h1
  have h1 : Tendsto (fun m : ℕ => intervalFlip ⟨_, hmem m⟩) atTop (𝓝 (intervalFlip y₀)) :=
    (h.tendsto y₀).comp hlim
  have h2 : ∀ m : ℕ, intervalFlip ⟨_, hmem m⟩ = 1 := by
    intro m
    have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    unfold intervalFlip
    rw [if_pos]
    change 1 / 2 - 1 / 4 * (1 / ((m : ℝ) + 1)) < 1 / 2
    linarith
  have h3 : intervalFlip y₀ = -1 := by
    unfold intervalFlip
    rw [if_neg]
    change ¬ ((1 : ℝ) / 2 < 1 / 2)
    exact lt_irrefl _
  rw [h3] at h1
  have h4 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun m => (h2 m).symm)
  norm_num at h4

end Interval

end HigherBord
