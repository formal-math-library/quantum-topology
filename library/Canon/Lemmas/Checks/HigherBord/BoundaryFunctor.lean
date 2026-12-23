import Canon.Bordism.Higher.ColouredPoint
import Canon.Lemmas.Bordism.Higher.StrStabilize

/-!
# The coloured boundary of a bordism is a bordism

A bordism with coloured boundary from `M` to `M'` determines a bordism from the coloured boundary
of `M` to that of `M'`.  In the model of `Canon.Bordism.Higher.ColouredBoundary` the coloured
boundary is the part on the hyperplane of `ℝ^∞` where the first coordinate vanishes.  Without
that coordinate it is a family of embedded bordisms of one dimension less, with the same
intervals: the bordism crosses the hyperplane transversally, so the boundary is a manifold, and
it does so inside every cut, so the boundary is cut transversally as well.  Taking the coloured
boundary commutes with the faces, with the maps of extended simplices and with disjoint unions,
so it is a map of `Γ`-objects: a symmetric monoidal functor from the bordisms with coloured
boundary to the bordisms of one dimension less.

## Main definitions

* `Checks.BoundaryFunctor.slice σ h1 h2`: the part on the hyperplane of a family of bordisms.
* `Checks.BoundaryFunctor.boundary F E n d`: the functor that takes the coloured boundary.

## Main results

* `Checks.BoundaryFunctor.total_boundary_inclusion`: the bordisms without coloured boundary have
  empty boundary.
* `Checks.BoundaryFunctor.total_boundary_colouredPoint`: the boundary of the interval with one
  coloured end is a point.
-/

open scoped ContDiff
open CategoryTheory Opposite Bundle Simplicial HigherBord

namespace Checks.BoundaryFunctor

section Slice

variable {E E' G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [AddCommGroup G] [Module ℝ G]

/-- A linear map `p` that is a submersion on a manifold `M` stays one on the preimage of `M` under
a linear map `L` onto a hyperplane, at a point where some tangent vector `u` of `M` leaves the
hyperplane and `p` kills `u`. -/
theorem isSubmersiveOnAt_preimage {d : ℕ} {M : Set E} (L : E' →L[ℝ] E) {x' : E'}
    {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} (h : IsSubmersiveOnAt (d + 1) M p T (L x'))
    {u : E} (hu : u ∈ tangentSpace M (L x')) (hpu : p u = 0)
    (hL : ∀ y : E, ∃ (e : E') (a : ℝ), y = L e + a • u)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E' + 1) :
    IsSubmersiveOnAt d (L ⁻¹' M) (p.comp (L : E' →ₗ[ℝ] E)) T x' := by
  obtain ⟨hxM, c, F, hc, hF, hmaps, hT⟩ := h
  have hFu : fderiv ℝ F (L x') u = 0 := by simpa using tangentSpace_le_ker hF hu
  refine ⟨hxM, c, F ∘ L, by omega, hF.comp_linear L fun y => ?_, fun e he => ?_, fun w hw => ?_⟩
  · obtain ⟨e, rfl⟩ := hF.2.1 y
    obtain ⟨e', a, rfl⟩ := hL e
    exact ⟨e', by simp [hFu]⟩
  · rw [fderiv_comp_linear hF.1 L x'] at he
    exact hmaps _ he
  · obtain ⟨e, he, rfl⟩ := hT w hw
    obtain ⟨e', a, rfl⟩ := hL e
    refine ⟨e', ?_, by simp [hpu]⟩
    rw [fderiv_comp_linear hF.1 L x']
    simpa [hFu] using he

end Slice

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- The points of `ℝ^(r+1) × ℝ^d × |Δ^l|_e` whose first coordinate vanishes, as the points of
`ℝ^r × ℝ^d × |Δ^l|_e`. -/
def consZero (x : Total r d l) : Total (r + 1) d l := (Fin.cons 0 x.1, x.2)

/-- The inclusion of `ℝ^r × ℝ^d × ℝ^(l+1)` into `ℝ^(r+1) × ℝ^d × ℝ^(l+1)` as the hyperplane where
the first coordinate vanishes. -/
noncomputable def ambientCons (r d l : ℕ) : Ambient r d l →L[ℝ] Ambient (r + 1) d l :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => (Fin.cons 0 e.1, e.2)
      map_add' := fun e e' => Prod.ext (funext fun i => by
        refine Fin.cases ?_ (fun i => ?_) i <;> simp) rfl
      map_smul' := fun a e => Prod.ext (funext fun i => by
        refine Fin.cases ?_ (fun i => ?_) i <;> simp) rfl }

/-- Putting a vanishing coordinate in front is continuous. -/
theorem continuous_consZero : Continuous (consZero (r := r) (d := d) (l := l)) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_snd
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using continuous_const
  · have h : Continuous fun x : Total r d l => x.1 i := (continuous_apply i).comp continuous_fst
    exact h

/-- The preimage of a set under the inclusion of the hyperplane, in the ambient space. -/
theorem image_preimage_consZero (M : Set (Total (r + 1) d l)) :
    Total.toAmbient '' (consZero ⁻¹' M) = ambientCons r d l ⁻¹' (Total.toAmbient '' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨consZero x, hx, rfl⟩
  · rintro ⟨y, hy, hye⟩
    have h1 : y.1 = Fin.cons 0 e.1 := congrArg Prod.fst hye
    have h2 : (y.2.1, y.2.2.1) = e.2 := congrArg Prod.snd hye
    refine ⟨(e.1, y.2), ?_, Prod.ext rfl h2⟩
    have : consZero (e.1, y.2) = y := Prod.ext h1.symm rfl
    exact this ▸ hy

/-- Submersivity on a family of bordisms passes to its part on the hyperplane where the first
coordinate vanishes, at a point with a vertical tangent vector that leaves the hyperplane and
that the linear map kills. -/
theorem isSubmersiveOnAt_preimage_consZero {c : ℕ} {M : Set (Total (r + 1) d l)} {G : Type*}
    [AddCommGroup G] [Module ℝ G] {p : Ambient (r + 1) d l →ₗ[ℝ] G} {T : Submodule ℝ G}
    {x : Total r d l}
    (h : IsSubmersiveOnAt (c + 1) (Total.toAmbient '' M) p T (consZero x).toAmbient)
    {u : (Fin (r + 1) → ℝ) × (Fin d → ℝ)} (hu : u ∈ verticalSpace M (consZero x))
    (hu0 : u.1 0 ≠ 0) (hpu : p (u.1, u.2, 0) = 0) :
    IsSubmersiveOnAt c (Total.toAmbient '' (consZero ⁻¹' M))
      (p.comp (ambientCons r d l : Ambient r d l →ₗ[ℝ] Ambient (r + 1) d l)) T x.toAmbient := by
  rw [image_preimage_consZero]
  refine isSubmersiveOnAt_preimage (ambientCons r d l) (x' := x.toAmbient) h
    (u := (u.1, u.2, 0)) hu hpu (fun y => ?_) ?_
  · refine ⟨(fun i => y.1 i.succ - y.1 0 / u.1 0 * u.1 i.succ, y.2 - (y.1 0 / u.1 0) • (u.2, 0)),
      y.1 0 / u.1 0, Prod.ext (funext fun i => ?_) ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [ambientCons, hu0]
      · simp [ambientCons]
    · simp [ambientCons]
  · rw [finrank_ambient, finrank_ambient]
    omega

/-- The part on the hyperplane of a bounded family is bounded. -/
theorem isBounded_preimage_consZero {M : Set (Total (r + 1) d l)}
    (h : Bornology.IsBounded (Prod.fst '' M)) :
    Bornology.IsBounded (Prod.fst '' (consZero ⁻¹' M)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
  refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h := hC _ ⟨_, hx, rfl⟩
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).2 fun i => ?_
  simpa [consZero] using (norm_le_pi_norm (consZero x).1 i.succ).trans h

/-- The part on the hyperplane where the first coordinate vanishes of a family of bordisms of
dimension `n + 1` that crosses the hyperplane transversally, also inside the cuts, is a family
of bordisms of dimension `n` with the same intervals. -/
noncomputable def slice (σ : PBordSimplex (r + 1) (n + 1) d k l)
    (h1 : ∀ x ∈ σ.M, x.1 0 = 0 → ∃ u ∈ verticalSpace σ.M x, u.1 0 ≠ 0)
    (h2 : ∀ i j, ∀ x ∈ σ.M, x.1 0 = 0 → (σ.I i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (σ.I i).b j x.2.2 →
        ∃ u ∈ verticalSpace σ.M x, u.1 0 ≠ 0 ∧ ∀ i', i ≤ i' → u.2 i' = 0) :
    PBordSimplex r n d k l where
  I := σ.I
  M := consZero ⁻¹' σ.M
  subset_box _ hx := σ.subset_box _ hx
  isBounded := isBounded_preimage_consZero σ.isBounded
  isClosed _ hx hbox := σ.isClosed _ (continuous_consZero.closure_preimage_subset σ.M hx) hbox
  proper _ hK hKc := isCompact_inter_preimage_of_isBounded
    (isBounded_preimage_consZero σ.isBounded)
    (fun _ hx hbox => σ.isClosed _ (continuous_consZero.closure_preimage_subset σ.M hx) hbox) hK hKc
  submersion x hx := by
    obtain ⟨u, hu, hu0⟩ := h1 _ hx rfl
    have h := σ.submersion _ hx
    rw [show n + 1 + l = n + l + 1 by omega] at h
    exact isSubmersiveOnAt_preimage_consZero h hu hu0 rfl
  cut_submersive i j x hx ha hb := by
    obtain ⟨u, hu, hu0, hui⟩ := h2 i j _ hx rfl ha hb
    have h := σ.cut_submersive i j _ hx ha hb
    rw [show n + 1 + l = n + l + 1 by omega] at h
    exact isSubmersiveOnAt_preimage_consZero h hu hu0 (Prod.ext (funext fun i' => hui _ i'.2) rfl)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The points under a graph on the hyperplane of `ℝ^∞`, without their first coordinate, which
vanishes there. -/
def onWall {X F : Type} {E : X → Type} (G : Set (GraphInf F E d l)) : Set (TotalInf d l) :=
  {x | ∃ z ∈ G, z.1.1 = (shiftInf 0 x.1, x.2)}

/-- The points on the hyperplane of the preimage of a graph under a map of extended simplices. -/
theorem onWall_preimage_map {X F : Type} {E : X → Type} (f : Fin (m + 1) → Fin (l + 1))
    (G : Set (GraphInf F E d l)) :
    onWall (GraphInf.map f ⁻¹' G) = TotalInf.map f ⁻¹' onWall G := by
  ext x
  constructor
  · rintro ⟨z, hz, hzx⟩
    exact ⟨GraphInf.map f z, hz, congrArg (TotalInf.map f) hzx⟩
  · rintro ⟨z, hz, hzx⟩
    refine ⟨(((shiftInf 0 x.1, x.2), z.1.2), z.2), ?_, rfl⟩
    have : GraphInf.map f (((shiftInf 0 x.1, x.2), z.1.2), z.2) = z :=
      Prod.ext (Prod.ext hzx.symm rfl) rfl
    exact this ▸ hz

/-- The points on the hyperplane of the part of a graph over a set of box and simplex
coordinates. -/
theorem onWall_inter {X F : Type} {E : X → Type} (G : Set (GraphInf F E d l))
    (J : Set ((Fin d → ℝ) × ExtSimplex l)) :
    onWall (G ∩ {z | z.1.1.2 ∈ J}) = onWall G ∩ Prod.snd ⁻¹' J := by
  ext x
  constructor
  · rintro ⟨z, ⟨hz, hzJ⟩, hzx⟩
    have h1 := congrArg Prod.snd hzx
    have h2 : z.1.1.2 = x.2 := h1
    exact ⟨⟨z, hz, hzx⟩, (h2 ▸ hzJ : x.2 ∈ J)⟩
  · rintro ⟨⟨z, hz, hzx⟩, hxJ⟩
    have h1 := congrArg Prod.snd hzx
    have h2 : z.1.1.2 = x.2 := h1
    exact ⟨z, ⟨hz, (h2.symm ▸ hxJ : z.1.1.2 ∈ J)⟩, hzx⟩

/-- The points on the hyperplane of a union of graphs. -/
theorem onWall_iUnion {X F : Type} {E : X → Type} {ι : Sort*} (G : ι → Set (GraphInf F E d l)) :
    onWall (⋃ i, G i) = ⋃ i, onWall (G i) := by
  ext x
  constructor
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
    exact Set.mem_iUnion.2 ⟨i, z, hi, hzx⟩
  · intro hx
    obtain ⟨i, z, hz, hzx⟩ := Set.mem_iUnion.1 hx
    exact ⟨z, Set.mem_iUnion.2 ⟨i, hz⟩, hzx⟩

/-- The part on the hyperplane of a structured family of bordisms of dimension `n + 1` that
crosses the hyperplane transversally, also inside the cuts, is a family of bordisms of dimension
`n` with the same intervals. -/
theorem exists_slice (σ : StrSimplex F E (r + 1) (n + 1) d k l)
    (h : GraphInf.IsTransverse σ.I σ.graphInf) :
    ∃ τ : PBordSimplex r n d k l, τ.I = σ.I ∧ Total.toInf '' τ.M = onWall σ.graphInf := by
  have hz : ∀ v : Fin (r + 1) → ℝ, extendZero (r + 1) v 0 = v 0 := fun v => by simp [extendZero]
  refine ⟨slice σ.toPBordSimplex (fun x hx h0 => ?_) fun i j x hx h0 ha hb => ?_, rfl, ?_⟩
  · obtain ⟨_, ⟨q, rfl⟩, hq, hne⟩ := h.1 _ ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩
      ((hz x.1).trans h0)
    have hqx : q.1.1 = x := Total.toInf_injective hq
    exact ⟨q.1.2, hqx ▸ q.2.2, fun h => hne ((hz _).trans h)⟩
  · obtain ⟨_, ⟨q, rfl⟩, hq, hne, hbox⟩ := h.2 i j _ ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩
      ((hz x.1).trans h0) ha hb
    have hqx : q.1.1 = x := Total.toInf_injective hq
    exact ⟨q.1.2, hqx ▸ q.2.2, fun h => hne ((hz _).trans h), hbox⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, ⟨⟨(consZero x, 0), hx, Submodule.zero_mem _⟩, rfl⟩, ?_⟩
      exact Prod.ext (extendZero_eq_shiftInf _ rfl) rfl
    · rintro ⟨_, ⟨q, rfl⟩, hq⟩
      have h0 : q.1.1.1 0 = 0 := (hz _).symm.trans (congrFun (congrArg Prod.fst hq) 0)
      refine ⟨(fun i => q.1.1.1 i.succ, q.1.1.2), ?_, ?_⟩
      · have : consZero (fun i => q.1.1.1 i.succ, q.1.1.2) = q.1.1 :=
          Prod.ext (funext fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp [consZero, h0])
            rfl
        exact (this ▸ q.2.1 : consZero _ ∈ σ.M)
      · have h2 : q.1.1.2 = y.2 := congrArg Prod.snd hq
        refine Prod.ext (shiftInf_injective 0 ?_) h2
        exact (extendZero_eq_shiftInf q.1.1.1 h0).symm.trans (congrArg Prod.fst hq)

/-- The coloured boundaries of the entries of a tuple of disjoint bordisms with coloured
boundary, without the first coordinate of `ℝ^∞`, form a tuple of disjoint bordisms of one
dimension less. -/
theorem isPBordTuple_onWall (p : StableBdryTuple F E (n + 1) d m k l) :
    IsPBordTuple n p.1.1 fun β => onWall (p.1.2 β) := by
  obtain ⟨q, hI, htr, hG⟩ := p.2
  obtain ⟨⟨r, hr⟩, hdisj⟩ := q.2
  have hwall : ∀ β, onWall (p.1.2 β) = onWall (q.1.2 β) := fun β => by
    rw [hG β]
    ext x
    constructor
    · rintro ⟨z, hz, hzx⟩
      exact ⟨z, hz.1, hzx⟩
    · rintro ⟨z, hz, hzx⟩
      have h0 : z.1.1.1 0 = 0 := congrFun (congrArg Prod.fst hzx) 0
      exact ⟨z, ⟨hz, h0.ge⟩, hzx⟩
  refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' => ?_⟩
  · obtain ⟨σ, hσI, hσG⟩ := hr β
    obtain ⟨τ, hτI, hτG⟩ := σ.exists_graphInf_eq (Nat.le_succ r)
    have hτ : GraphInf.IsTransverse τ.I τ.graphInf := by
      rw [hτI, hτG, hσI, hσG, hI]
      exact htr β
    obtain ⟨ρ, hρI, hρM⟩ := exists_slice τ hτ
    exact ⟨ρ, hρI.trans (hτI.trans (hσI.trans hI)),
      (hρM.trans (congrArg onWall (hτG.trans hσG))).trans (hwall β).symm⟩
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨z, hz, hzx⟩ : x ∈ onWall (q.1.2 β) := hwall β ▸ hx
    obtain ⟨z', hz', hzx'⟩ : x ∈ onWall (q.1.2 β') := hwall β' ▸ hx'
    exact Set.disjoint_left.1 (hdisj hββ') ⟨z, hz, hzx⟩ ⟨z', hz', hzx'⟩

variable (F E) in
/-- The coloured boundary, as a map of `Γ`-objects from the bordisms of dimension `n + 1` with
coloured boundary to the bordisms of dimension `n`: a bordism from `M` to `M'` goes to a bordism
from the coloured boundary of `M` to that of `M'`. -/
def boundary (n d : ℕ) : PBordStrBdryGamma F E (n + 1) d ⟶ PBordGamma n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p =>
            (⟨(p.1.1, fun β => onWall (p.1.2 β)), isPBordTuple_onWall p⟩ :
              StablePBordTuple n d m _ _)
          naturality := fun L L' f => by
            ext p : 3
            exact Subtype.ext (Prod.ext rfl (funext fun β => onWall_preimage_map _ _)) }
      naturality := fun K K' g => by
        ext L p : 4
        exact Subtype.ext (Prod.ext rfl (funext fun β => onWall_inter _ _)) }
  naturality m m' f := by
    ext K L p : 6
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    exact (onWall_iUnion _).trans (Set.iUnion_congr fun β => onWall_iUnion _)

/-- The bordisms without coloured boundary have empty boundary. -/
theorem total_boundary_inclusion {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (q : (((PBordStrGamma F E (n + 1) d).obj m).obj K).obj L) (β : Fin m) :
    PBordGamma.total ((((boundary F E n d).app m).app K).app L
      ((((PBordStrBdryGamma.inclusion F E (n + 1) d).app m).app K).app L q)) β = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro x ⟨_, ⟨z, -, rfl⟩, hzx⟩
  exact one_ne_zero (congrFun (congrArg Prod.fst hzx) 0 : (1 : ℝ) = 0)

/-- The boundary of the interval with one coloured end is a point, thickened by its normal
directions: the slice of the open cube at the height `1/2`, at the origin of `ℝ^∞`. -/
theorem total_boundary_colouredPoint {X : Type} [TopologicalSpace X] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E] (x : X)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (E x)) :
    PBordGamma.total ((((boundary (EuclideanSpace ℝ (Fin (n + 1))) E n (n + 1)).app (1 : ℕ)).app
        (op ((HigherCat.consFunctor n).obj (⦋1⦌, HigherCat.zeroIndex n)))).app (op ⦋0⦌)
          (PBordStrBdryGamma.colouredPoint x b)) 0 =
      {y | y.1 = 0 ∧ (∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1) ∧ y.2.1 0 = 1 / 2} := by
  have hbox : ∀ q : (Fin (n + 1) → ℝ) × ExtSimplex 0,
      q ∈ boxFamily (PBordStrBdryGamma.colouredPoint x b).1.1 ↔ ∀ i, 0 < q.1 i ∧ q.1 i < 1 :=
    fun q => forall_congr' fun i => by cases i using Fin.cases <;> exact Iff.rfl
  ext y
  constructor
  · rintro ⟨_, ⟨⟨q, rfl⟩, -⟩, hq⟩
    have hv : q.1.1.1 0 = q.1.1.2.1 0 - 1 / 2 := q.2.1.2
    have h1 : extendZero 1 q.1.1.1 = shiftInf 0 y.1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    have h3 : q.1.1.2 = y.2 := h2
    have h0 : q.1.1.1 0 = 0 := (extendZero_one_zero _).symm.trans (congrFun h1 0)
    refine ⟨funext fun i => ?_, (hbox _).1 (h3 ▸ q.2.1.1), ?_⟩
    · simpa [extendZero, shiftInf] using (congrFun h1 (i + 1)).symm
    · rw [← h3]
      linarith
  · rintro ⟨h0, hy, ht⟩
    have hM : ((0 : Fin 1 → ℝ), y.2) ∈ (PBordSimplex.graphBox
        (PBordStrBdryGamma.colouredPoint x b).1.1 (ContinuousLinearMap.proj 0) (1 / 2)).M :=
      ⟨(hbox _).2 hy, by simp [ht]⟩
    refine ⟨_, ⟨⟨⟨((0, y.2), 0), hM, Submodule.zero_mem _⟩, rfl⟩, ?_⟩, ?_⟩
    · exact (extendZero_one_zero 0).ge
    · refine Prod.ext (funext fun i => ?_) rfl
      cases i <;> simp [Total.toInf, extendZero, shiftInf, h0]

end Checks.BoundaryFunctor
