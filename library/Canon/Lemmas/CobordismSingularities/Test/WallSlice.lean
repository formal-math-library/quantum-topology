import Canon.Lemmas.CobordismProgram.Retract.Double
import Canon.Bordism.Higher.FramedBoundary
import Canon.Bordism.Higher.Postcompose

/-!
# The wall of a framed family that crosses the hyperplane

A framed family of dimension `n + 1` that crosses the hyperplane `x₀ = 0` transversally, also
inside its cuts, and whose frame is inward there, meets the hyperplane in a framed family of
dimension `n`: the wall, framed by the first `n` vectors.  Its graph consists of the triples over
the hyperplane whose value has last coordinate zero.

## Main definitions

* `CobordismSingularities.Test.wallGraph G`: the triples of the wall of a graph.
* `CobordismSingularities.Test.labelledWallGraph X G`: the same with the label of a point.

## Main results

* `CobordismSingularities.Test.isSubmersiveOnAt_inter_ker`: a transverse section by a hyperplane.
* `CobordismSingularities.Test.exists_strSimplex_wall`: the wall of a framed family.
* `CobordismSingularities.Test.exists_stableStrTuple_wall`,
  `exists_stableStrTuple_labelledWall`: the wall of a tuple with free boundary.
-/

open HigherBord Bundle
open scoped ContDiff

namespace CobordismSingularities.Test

open CobordismProgram.Fold (FrGraph frame frame_mem vecCoord mem_graphInf_iff)

noncomputable section

section Hyperplane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [AddCommGroup G] [Module ℝ G]

/-- A linear form that vanishes at a point and not on all the tangent vectors killed by `p` cuts a
set on which `p` is submersive in one on which it is submersive, of one dimension less, whose
tangent space is the kernel of the form in the tangent space. -/
theorem isSubmersiveOnAt_inter_ker {D : ℕ} {M : Set E} {p : E →ₗ[ℝ] G} {T : Submodule ℝ G}
    {x : E} (L : E →L[ℝ] ℝ) (hLx : L x = 0) {u : E} (hu : u ∈ tangentSpace M x) (hpu : p u = 0)
    (hLu : L u ≠ 0) (h : IsSubmersiveOnAt (D + 1) M p T x) :
    IsSubmersiveOnAt D (M ∩ {e | L e = 0}) p T x ∧
      tangentSpace (M ∩ {e | L e = 0}) x =
        tangentSpace M x ⊓ LinearMap.ker (L : E →ₗ[ℝ] ℝ) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨hxM, c, F, hc, hF, hmaps, hT⟩ := h
  obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := hF
  have hFe : IsLocalEquation M x F := ⟨hFs, hsurj, U, hU, hxU, hMU⟩
  have htan : tangentSpace M x = LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) :=
    tangentSpace_eq_ker hFe hxM
  rw [htan] at hu
  have hu0 : fderiv ℝ F x u = 0 := hu
  let A : E → Fin (c + 1) → ℝ := fun e => Fin.cons (L e) (F e)
  let A' : E →L[ℝ] (Fin (c + 1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.cons L fun i => (ContinuousLinearMap.proj i).comp (fderiv ℝ F x))
  have hA : ContDiff ℝ ∞ A := by
    refine contDiff_pi.2 (Fin.cases ?_ fun i => ?_)
    · simpa [A] using L.contDiff
    · simpa [A] using contDiff_pi.1 hFs i
  have hd : HasFDerivAt A A' x := by
    refine hasFDerivAt_pi'.2 (Fin.cases ?_ fun i => ?_)
    · have : (ContinuousLinearMap.proj (0 : Fin (c + 1))).comp A' = L := by
        ext e
        simp [A']
      rw [this]
      simpa [A] using L.hasFDerivAt
    · have : (ContinuousLinearMap.proj i.succ).comp A' =
          (ContinuousLinearMap.proj i).comp (fderiv ℝ F x) := by
        ext e
        simp [A']
      rw [this]
      simpa [A] using hasFDerivAt_pi'.1 ((hFs.differentiable (by simp) x).hasFDerivAt) i
  have hker : ∀ e, A' e = 0 ↔ L e = 0 ∧ fderiv ℝ F x e = 0 := fun e => by
    constructor
    · exact fun h => ⟨by simpa [A'] using congrFun h 0,
        funext fun i => by simpa [A'] using congrFun h i.succ⟩
    · rintro ⟨h1, h2⟩
      refine funext (Fin.cases ?_ fun i => ?_)
      · simpa [A'] using h1
      · simpa [A'] using congrFun h2 i
  have hAeq : IsLocalEquation (M ∩ {e | L e = 0}) x A := by
    refine ⟨hA, fun y => ?_, U, hU, hxU, ?_⟩
    · obtain ⟨e, he⟩ := hsurj (Fin.tail y)
      refine ⟨e + ((y 0 - L e) / L u) • u, ?_⟩
      rw [hd.fderiv]
      refine funext (Fin.cases ?_ fun i => ?_)
      · simp [A', hLu]
      · simp [A', hu0, he, Fin.tail]
    · ext e
      have he := Set.ext_iff.1 hMU e
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at he ⊢
      constructor
      · rintro ⟨⟨hM, hL⟩, heU⟩
        refine ⟨funext (Fin.cases ?_ fun i => ?_), heU⟩
        · simpa [A] using hL
        · simpa [A] using congrFun (he.1 ⟨hM, heU⟩).1 i
      · rintro ⟨h0, heU⟩
        exact ⟨⟨(he.2 ⟨funext fun i => by simpa [A] using congrFun h0 i.succ, heU⟩).1,
          by simpa [A] using congrFun h0 0⟩, heU⟩
  refine ⟨⟨⟨hxM, hLx⟩, c + 1, A, by omega, hAeq, fun e he => ?_, fun w hw => ?_⟩, ?_⟩
  · rw [hd.fderiv, hker] at he
    exact hmaps e he.2
  · obtain ⟨e, he, hpe⟩ := hT w hw
    refine ⟨e - (L e / L u) • u, ?_, by simp [map_sub, hpu, hpe]⟩
    rw [hd.fderiv, hker]
    exact ⟨by simp [hLu], by simp [he, hu0]⟩
  · rw [tangentSpace_eq_ker hAeq ⟨hxM, hLx⟩, hd.fderiv, htan]
    ext e
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_inf, hker]
    exact and_comm

end Hyperplane

section Family

variable {r n d l l' : ℕ} {k : Fin d → ℕ}

/-- The first position of a point of the ambient space of a family. -/
def firstPos (r d l : ℕ) : Ambient (r + 1) d l →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin (r + 1) → ℝ) _)

/-- The points of a family on the hyperplane. -/
def wallSet (M : Set (Total (r + 1) d l)) : Set (Total (r + 1) d l) := M ∩ {x | x.1 0 = 0}

/-- In the ambient space the wall is the section by the hyperplane. -/
theorem image_wallSet (M : Set (Total (r + 1) d l)) :
    Total.toAmbient '' wallSet M = Total.toAmbient '' M ∩ {e | firstPos r d l e = 0} := by
  ext e
  constructor
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h0⟩
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    exact ⟨x, ⟨hx, h0⟩, rfl⟩

/-- The vertical vectors of the wall of a family of bordisms at a point where some vertical vector
leaves the hyperplane are those tangent to it. -/
theorem mem_verticalSpace_wallSet (σ : PBordSimplex (r + 1) (n + 1) d k l)
    {x : Total (r + 1) d l} (hx : x ∈ wallSet σ.M)
    (h : ∃ u ∈ verticalSpace σ.M x, u.1 0 ≠ 0) (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    v ∈ verticalSpace (wallSet σ.M) x ↔ v ∈ verticalSpace σ.M x ∧ v.1 0 = 0 := by
  obtain ⟨u, hu, hne⟩ := h
  have hd : n + 1 + l = n + l + 1 := by omega
  obtain ⟨-, ht⟩ := isSubmersiveOnAt_inter_ker (p := simplexProj (r + 1) d l) (firstPos r d l)
    (x := x.toAmbient) hx.2 hu rfl hne (hd ▸ σ.submersion x hx.1)
  rw [verticalSpace, verticalSpace, Submodule.mem_comap, Submodule.mem_comap, image_wallSet, ht,
    Submodule.mem_inf]
  exact Iff.rfl

/-- The wall of a family of bordisms with, at each point on the hyperplane, a vertical vector that
leaves it, also inside the cuts. -/
def wallFamily (σ : PBordSimplex (r + 1) (n + 1) d k l)
    (hcross : ∀ x ∈ wallSet σ.M, ∃ u ∈ verticalSpace σ.M x, u.1 0 ≠ 0)
    (hcut : ∀ i j, ∀ x ∈ wallSet σ.M, (σ.I i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (σ.I i).b j x.2.2 →
      ∃ u ∈ verticalSpace σ.M x, u.1 0 ≠ 0 ∧ ∀ j', i ≤ j' → u.2 j' = 0) :
    PBordSimplex (r + 1) n d k l where
  I := σ.I
  M := wallSet σ.M
  subset_box x hx := σ.subset_box x hx.1
  isBounded := σ.isBounded.subset (Set.image_mono Set.inter_subset_left)
  isClosed x hx hb := ⟨σ.isClosed x (closure_mono Set.inter_subset_left hx) hb,
    (IsClosed.closure_subset_iff (isClosed_eq ((continuous_apply 0).comp continuous_fst)
      continuous_const)).2 Set.inter_subset_right hx⟩
  proper K hK hKc := by
    have h := (σ.proper K hK hKc).inter_right
      (show IsClosed {x : Total (r + 1) d l | x.1 0 = 0} from
        isClosed_eq ((continuous_apply 0).comp continuous_fst) continuous_const)
    rwa [wallSet, Set.inter_right_comm]
  submersion x hx := by
    obtain ⟨u, hu, hne⟩ := hcross x hx
    have hd : n + 1 + l = n + l + 1 := by omega
    rw [image_wallSet]
    exact (isSubmersiveOnAt_inter_ker (x := x.toAmbient) (firstPos r d l) hx.2 hu rfl hne
      (hd ▸ σ.submersion x hx.1)).1
  cut_submersive i j x hx h1 h2 := by
    obtain ⟨u, hu, hne, h0⟩ := hcut i j x hx h1 h2
    have hd : n + 1 + l = n + l + 1 := by omega
    rw [image_wallSet]
    exact (isSubmersiveOnAt_inter_ker (x := x.toAmbient) (firstPos r d l) hx.2 hu
      (Prod.ext (funext fun j' => h0 j'.1 j'.2) rfl) hne
      (hd ▸ σ.cut_submersive i j x hx.1 h1 h2)).1

/-- The graph space of framed families of dimension `n`. -/
abbrev FrGraph' (n d l : ℕ) : Type :=
  GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) d l

/-- A value of dimension `n` as one of dimension `n + 1` with last coordinate zero. -/
def padValue (a : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc a.ofLp 0)

/-- The wall of a graph: the triples over the hyperplane whose value, padded by zero, is a value
of the graph. -/
def wallGraph (G : Set (FrGraph n d l)) : Set (FrGraph' n d l) :=
  {w | w.1.1.1 0 = 0 ∧
    (w.1, TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) PUnit.unit (padValue w.2.2)) ∈ G}

/-- The wall only sees the part of a graph over the half-space. -/
theorem wallGraph_inter_halfSpace (G : Set (FrGraph n d l)) :
    wallGraph (G ∩ GraphInf.halfSpace (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d l) = wallGraph G := by
  ext z
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1.ge⟩⟩

variable (σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l)

/-- A triple of the graph over a point of the family has a vertical vector as its vector. -/
theorem exists_verticalSpace_of_mem_graphInf {x : Total (r + 1) d l}
    {z : FrGraph n d l} (hz : z ∈ σ.graphInf) (hzx : z.1.1 = x.toInf) :
    ∃ u ∈ verticalSpace σ.M x, z.1.2 = extendZeroProd (r + 1) d u := by
  obtain ⟨q, rfl⟩ := hz
  have he : q.1.1 = x := Prod.ext (extendZero_injective _ (congrArg Prod.fst hzx))
    (congrArg (fun p : TotalInf d l => p.2) hzx :)
  exact ⟨q.1.2, he ▸ q.2.2, rfl⟩

/-- A family whose points are the wall of a framed family, inward framed there and crossing the
hyperplane, is framed by the first vectors of the frame. -/
theorem exists_strSimplex_wall_aux (hin : GraphInf.IsInwardFramed σ.graphInf)
    (wl : PBordSimplex (r + 1) n d k l) (hM : wl.M = wallSet σ.M)
    (hvert : ∀ x ∈ wl.M, ∀ v ∈ verticalSpace σ.M x, v.1 0 = 0 → v ∈ verticalSpace wl.M x) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (r + 1) n d k l,
      τ.I = wl.I ∧ τ.M = wl.M ∧ τ.graphInf = wallGraph σ.graphInf := by
  have hmem : ∀ x : wl.M, x.1 ∈ wallSet σ.M := fun x => hM.subset x.2
  let p : wl.M → σ.M := fun x => ⟨x.1, (hmem x).1⟩
  have hfr : ∀ x : wl.M, (∀ j ≠ Fin.last n, vecCoord r d (frame σ (p x) j) = 0) ∧
      0 < vecCoord r d (frame σ (p x) (Fin.last n)) := fun x =>
    CobordismProgram.Retract.vecCoord_frame_of_wall σ hin (p x) (hmem x).2
  obtain ⟨τ, hτ, hG⟩ := CobordismProgram.Fold.exists_strSimplex_frame wl
    (fun x i => frame σ (p x) i.castSucc)
    (continuous_pi fun i => (continuous_apply i.castSucc).comp
      ((CobordismProgram.Fold.continuous_frame σ).comp (continuous_subtype_val.subtype_mk _)))
    (fun x i => hvert x.1 x.2 _ (frame_mem σ (p x) _)
      ((hfr x).1 _ (Fin.castSucc_lt_last i).ne))
    (fun x => (CobordismProgram.Fold.linearIndependent_frame σ (p x)).comp _
      (Fin.castSucc_injective n))
  refine ⟨τ, congrArg PBordSimplex.I hτ, congrArg PBordSimplex.M hτ, ?_⟩
  rw [hG]
  ext w
  have hsum : ∀ x : σ.M, ∑ i, padValue w.2.2 i • frame σ x i =
      ∑ i, (show EuclideanSpace ℝ (Fin n) from w.2.2) i • frame σ x i.castSucc := fun x => by
    simp [Fin.sum_univ_castSucc, padValue]
  constructor
  · rintro ⟨x, hx, hv⟩
    refine ⟨?_, (mem_graphInf_iff σ _).2 ⟨p x, hx, hv.trans ?_⟩⟩
    · rw [hx]
      simpa [Total.toInf, extendZero] using (hmem x).2
    · exact congrArg _ (hsum _).symm
  · rintro ⟨hw0, hw⟩
    obtain ⟨x, hx, hv⟩ := (mem_graphInf_iff σ _).1 hw
    have hx0 : x.1.1 0 = 0 := by
      have h := hw0
      rw [show w.1.1 = x.1.toInf from hx] at h
      simpa [Total.toInf, extendZero] using h
    exact ⟨⟨x.1, hM.symm.subset ⟨x.2, hx0⟩⟩, hx, hv.trans (congrArg _ (hsum x))⟩

/-- **The wall of a framed family** that crosses the hyperplane transversally, also inside the
cuts, inward framed there. -/
theorem exists_strSimplex_wall (htr : GraphInf.IsTransverse σ.I σ.graphInf)
    (hin : GraphInf.IsInwardFramed σ.graphInf) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (r + 1) n d k l,
      τ.I = σ.I ∧ τ.M = wallSet σ.M ∧ τ.graphInf = wallGraph σ.graphInf := by
  have h0 : ∀ x ∈ wallSet σ.M,
      ((x.toInf, 0), TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) PUnit.unit 0) ∈
        σ.graphInf ∧ x.toInf.1 0 = 0 := fun x hx => by
    refine ⟨(mem_graphInf_iff σ _).2 ⟨⟨x, hx.1⟩, rfl, by simp⟩, ?_⟩
    simpa [Total.toInf, extendZero] using hx.2
  have hcross : ∀ x ∈ wallSet σ.M, ∃ u ∈ verticalSpace σ.M x, u.1 0 ≠ 0 := fun x hx => by
    obtain ⟨z, hz, hzx, hne⟩ := htr.1 _ (h0 x hx).1 (h0 x hx).2
    obtain ⟨u, hu, he⟩ := exists_verticalSpace_of_mem_graphInf σ hz hzx
    exact ⟨u, hu, by simpa [he, extendZeroProd, extendZero] using hne⟩
  have hcut : ∀ i j, ∀ x ∈ wallSet σ.M, (σ.I i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (σ.I i).b j x.2.2 →
      ∃ u ∈ verticalSpace σ.M x, u.1 0 ≠ 0 ∧ ∀ j', i ≤ j' → u.2 j' = 0 := fun i j x hx h1 h2 => by
    obtain ⟨z, hz, hzx, hne, hbox⟩ := htr.2 i j _ (h0 x hx).1 (h0 x hx).2 h1 h2
    obtain ⟨u, hu, he⟩ := exists_verticalSpace_of_mem_graphInf σ hz hzx
    refine ⟨u, hu, by simpa [he, extendZeroProd, extendZero] using hne, fun j' hj' => ?_⟩
    simpa [he, extendZeroProd] using hbox j' hj'
  obtain ⟨τ, hI, hM, hG⟩ := exists_strSimplex_wall_aux σ hin
    (wallFamily σ.toPBordSimplex hcross hcut) rfl fun x hx v hv hv0 =>
      (mem_verticalSpace_wallSet σ.toPBordSimplex hx (hcross x hx) v).2 ⟨hv, hv0⟩
  exact ⟨τ, hI, hM, hG⟩

/-- A point of the wall of a graph is a point of the graph. -/
theorem support_wallGraph_subset (G : Set (FrGraph n d l)) :
    GraphInf.support _ _ (wallGraph G) ⊆ GraphInf.support _ _ G := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨(w.1, TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) PUnit.unit (padValue w.2.2)),
    hw.2, rfl⟩

/-- The walls of the parts of a tuple with free boundary form a tuple of framed bordisms of
dimension `n`. -/
theorem exists_stableStrTuple_wall {m : ℕ} (p : StableFrBdryTuple n d m k l) :
    ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l,
      q.1.1 = p.1.1.1 ∧ ∀ β, q.1.2 β = wallGraph (p.1.1.2 β) := by
  obtain ⟨q, hI, htr, hG⟩ := p.1.2
  obtain ⟨⟨r, hσ⟩, hdisj⟩ := q.2
  choose σ₀ hσI hσG using hσ
  choose σ hσI' hσG' using fun β => StrSimplex.exists_graphInf_eq (Nat.le_succ r) (σ₀ β)
  have hI₀ : ∀ β, (σ β).I = p.1.1.1 := fun β => (hσI' β).trans ((hσI β).trans hI)
  have hGσ : ∀ β, (σ β).graphInf = q.1.2 β := fun β => (hσG' β).trans (hσG β)
  have hw : ∀ β, wallGraph (p.1.1.2 β) = wallGraph (q.1.2 β) := fun β => by
    rw [hG β, wallGraph_inter_halfSpace]
  choose τ hτI _hτM hτG using fun β => exists_strSimplex_wall (σ β)
    (hI₀ β ▸ hGσ β ▸ htr β) fun z hz h0 => p.2 β z (hG β ▸ ⟨hGσ β ▸ hz, h0.ge⟩) h0
  refine ⟨⟨(p.1.1.1, fun β => wallGraph (p.1.1.2 β)),
    ⟨r + 1, fun β => ⟨τ β, (hτI β).trans (hI₀ β), ?_⟩⟩, fun β β' hne => ?_⟩, rfl, fun β => rfl⟩
  · rw [hτG β, hGσ β]
    exact (hw β).symm
  · show Disjoint (GraphInf.support _ _ (wallGraph _)) (GraphInf.support _ _ (wallGraph _))
    rw [hw β, hw β']
    exact (hdisj hne).mono (support_wallGraph_subset _) (support_wallGraph_subset _)

/-- The wall of a graph with the single label of a one-point space `X`. -/
def labelledWallGraph (X : Type) (G : Set (FrGraph n d l)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) d l) :=
  {w | w.1.1.1 0 = 0 ∧
    (w.1, TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) PUnit.unit (padValue w.2.2)) ∈ G}

/-- The walls of the parts of a tuple with free boundary form a tuple of framed bordisms of
dimension `n` labelled in any one-point space. -/
theorem exists_stableStrTuple_labelledWall {m : ℕ} (X : Type) [TopologicalSpace X] [Unique X]
    (p : StableFrBdryTuple n d m k l) :
    ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) n d m k l,
      q.1.1 = p.1.1.1 ∧ ∀ β, q.1.2 β = labelledWallGraph X (p.1.1.2 β) := by
  obtain ⟨q, hI, hG⟩ := exists_stableStrTuple_wall p
  let Φ : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) →
      TotalSpace (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) :=
    fun v => TotalSpace.mk' _ (default : X) v.2.2
  have hΦ : IsFibrewiseIso Φ := by
    refine ⟨?_, fun _ _ => default, fun _ _ => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)),
      continuous_const, fun _ => rfl⟩
    refine (Bundle.Trivial.isInducing_toProd X (EuclideanSpace ℝ (Fin n))).continuous_iff.2
      (continuous_const.prodMk ?_)
    exact continuous_snd.comp ((Bundle.Trivial.isInducing_toProd PUnit
      (EuclideanSpace ℝ (Fin n))).continuous.comp continuous_snd)
  refine ⟨q.postcomp Φ hΦ, hI, fun β => ?_⟩
  show GraphInf.post Φ '' q.1.2 β = _
  rw [hG β]
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hw
    exact ⟨(w.1, TotalSpace.mk' _ PUnit.unit w.2.2), hw,
      Prod.ext rfl (TotalSpace.ext (Subsingleton.elim _ _) (heq_of_eq rfl))⟩

end Family

end

end CobordismSingularities.Test
