/-
The total complexes of cells and the maps that a function on cells induces on them.
-/
import Canon.ChainFactorization.CellularGluing
import Canon.Lemmas.ChainFactorization.Cellular.Quotient
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module

/-!
# Chains of cells in all degrees

The morphism complex of Costello's category between two objects of `M_Λ` is the sum over the
degrees of the chains of cells.  A function on nodal surfaces with values in a module that is
compatible with the relations between cells induces a linear map on it; the boundary, gluing and
disjoint union of chains arise in this way from the terms of the operations on cells.

## Main definitions

* `ChainFactorization.chainsOfDegree`: the homogeneous chains, into which all chains decompose.
* `ChainFactorization.liftChains`, `ChainFactorization.liftChains₂`: the maps induced by functions
  of one or two surfaces.
-/

universe w u

namespace ChainFactorization

open scoped DirectSum

variable (K : Type w) [CommRing K] {L : Type u} (d : ℤ) {α β γ : OpenClosedBoundary L}

variable (α β) in
/-- The chains of degree `m` inside the chains of all degrees. -/
noncomputable abbrev chainsOfDegree (m : ℤ) : Submodule K (SurfaceChains K d α β) :=
  LinearMap.range (DirectSum.lof K ℤ (fun m => CellGroup K d α β m) m)

/-- A function on nodal surfaces respects the relations: related surfaces have proportional values,
a related list that is no surface of the same degree counting as `0`. -/
def RespectsRelations {M : Type*} [AddCommGroup M] [Module K M] (f : CellList α β → M) : Prop :=
  ∀ l c l', l.IsNodal → CellRelation d l c l' →
    (l'.IsNodal → l'.degree d = l.degree d → f l = (c : K) • f l') ∧
      (¬(l'.IsNodal ∧ l'.degree d = l.degree d) → f l = 0)

variable {K d}

/-- The class of the chain of a nodal surface. -/
theorem ofStable_cellClass {m : ℤ} (l : CellList α β) :
    ofStable K d α β m (cellClass K d m l) = nodalClass K d m l :=
  (LinearEquiv.ofBijective (ofStable K d α β m)
    (FurtherTheory.Costello.bijective_ofStable K d α β m)).apply_symm_apply _

/-- The chain of a cell. -/
theorem cellClass_eq_mk {m : ℤ} (l : SurfaceCell d α β m) :
    cellClass K d m l.1 = Submodule.Quotient.mk (Finsupp.single l 1) :=
  (FurtherTheory.Costello.bijective_ofStable K d α β m).injective
    ((ofStable_cellClass l.1).trans (FurtherTheory.Costello.ofStable_single K l).symm)

/-- The chain of a list is zero or, up to a sign, that of a stable surface of the same degree. -/
theorem cellClass_eq_zero_or_exists_isStable {m : ℤ} (l : CellList α β) :
    cellClass K d m l = 0 ∨ ∃ l' : CellList α β, ((l'.IsNodal ∧ l'.degree d = m) ∧ l'.IsStable) ∧
      ∃ u : ℤˣ, cellClass K d m l = ((u : ℤ) : K) • cellClass K d m l' := by
  have hi := (FurtherTheory.Costello.bijective_ofStable K d α β m).injective
  refine (nodalClass_eq_zero_or_exists_isStable (K := K) l).imp (fun h => hi ?_)
    fun ⟨l', hl', u, hu⟩ => ⟨l', hl', u, hi ?_⟩
  · rw [ofStable_cellClass, h, map_zero]
  · rw [map_smul, ofStable_cellClass, ofStable_cellClass, hu]

/-- Relations are killed by the linear extension of a function that respects them. -/
theorem cellRelations_le_ker {M : Type*} [AddCommGroup M] [Module K M] {f : CellList α β → M}
    (hf : RespectsRelations K d f) (m : ℤ) :
    cellRelations K d α β m ≤
      LinearMap.ker (Finsupp.linearCombination K fun z : NodalCell d α β m => f z.1) := by
  refine Submodule.span_le.2 ?_
  rintro v ⟨l, c, l', hl, h, rfl⟩
  have h' := hf l c l' hl.1 h
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul]
  unfold freeCell
  rw [dif_pos hl, Finsupp.linearCombination_single, one_smul]
  by_cases hl' : l'.IsNodal ∧ l'.degree d = m
  · rw [dif_pos hl', Finsupp.linearCombination_single, one_smul,
      h'.1 hl'.1 (hl'.2.trans hl.2.symm), sub_self]
  · rw [dif_neg hl', map_zero, smul_zero, sub_zero]
    exact h'.2 fun hx => hl' ⟨hx.1, hx.2.trans hl.2⟩

/-- The linear map on chains induced by a function on nodal surfaces that respects the relations. -/
noncomputable def liftChains {M : Type*} [AddCommGroup M] [Module K M] (f : CellList α β → M)
    (hf : RespectsRelations K d f) : SurfaceChains K d α β →ₗ[K] M :=
  DirectSum.toModule K ℤ M fun m =>
    (cellRelations K d α β m).liftQ _ (cellRelations_le_ker hf m) ∘ₗ ofStable K d α β m

/-- The induced map takes the value `f l` at the chain of a nodal surface `l`. -/
theorem liftChains_chainClass {M : Type*} [AddCommGroup M] [Module K M] {f : CellList α β → M}
    (hf : RespectsRelations K d f) {l : CellList α β} (hl : l.IsNodal) :
    liftChains f hf (chainClass K d l) = f l := by
  rw [chainClass, liftChains, DirectSum.toModule_lof, LinearMap.comp_apply, ofStable_cellClass]
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [freeCell, dif_pos ⟨hl, rfl⟩, Finsupp.linearCombination_single, one_smul]

/-- Linear maps on chains that agree on every surface are equal. -/
theorem surfaceChains_ext {M : Type*} [AddCommGroup M] [Module K M]
    {F G : SurfaceChains K d α β →ₗ[K] M}
    (h : ∀ l : CellList α β, l.IsNodal → F (chainClass K d l) = G (chainClass K d l)) :
    F = G := by
  refine DirectSum.linearMap_ext K fun m =>
    Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun z => LinearMap.ext_ring ?_)
  obtain ⟨l, hl, rfl⟩ := z
  have h' := h l hl.toIsNodal
  rw [chainClass, cellClass_eq_mk ⟨l, hl, rfl⟩] at h'
  exact h'

/-- A function that respects the relations changes with the orientation by its sign, so its
extension to chains is the induced map. -/
theorem extendToChains_eq_liftChains {M : Type*} [AddCommGroup M] [Module K M]
    {f : CellList α β → M} (hf : RespectsRelations K d f) :
    extendToChains K d f = liftChains f hf := by
  have h (m : ℤ) : reorientations K d α β m ≤
      LinearMap.ker (Finsupp.linearCombination K fun l : SurfaceCell d α β m => f l.1) := by
    rw [reorientations, Submodule.span_le]
    rintro _ ⟨l, l', c, h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, sub_eq_zero]
    exact (hf _ _ _ l.2.1.toIsNodal h).1 l'.2.1.toIsNodal (l'.2.2.trans l.2.2.symm)
  rw [extendToChains, dif_pos h]
  refine DirectSum.linearMap_ext K fun m =>
    Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_)
  obtain ⟨l, hl, rfl⟩ := l
  have e := liftChains_chainClass hf hl.toIsNodal
  rw [chainClass, cellClass_eq_mk ⟨l, hl, rfl⟩] at e
  refine Eq.trans ?_ e.symm
  simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  simp

section Homogeneous

/-- The chain of a list of items has the degree of the list. -/
theorem chainClass_mem (l : CellList α β) :
    chainClass K d l ∈ chainsOfDegree K d α β (l.degree d) :=
  LinearMap.mem_range_self _ _

/-- A linear map that sends every cell of degree `m` into `S` sends every chain of degree `m`
into `S`. -/
theorem mem_of_mem_chainsOfDegree {M : Type*} [AddCommGroup M] [Module K M]
    (F : SurfaceChains K d α β →ₗ[K] M) (S : Submodule K M) {m : ℤ}
    (h : ∀ l : CellList α β, l.IsNodal → l.degree d = m → F (chainClass K d l) ∈ S)
    {x : SurfaceChains K d α β} (hx : x ∈ chainsOfDegree K d α β m) : F x ∈ S := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simpa only [map_add] using add_mem hf hg
  | single z b =>
    obtain ⟨l, hl, rfl⟩ := z
    have e : DirectSum.lof K ℤ (fun m => CellGroup K d α β m) (l.degree d)
        ((reorientations K d α β (l.degree d)).mkQ (Finsupp.single ⟨l, hl, rfl⟩ b)) =
          b • chainClass K d l := by
      rw [← Finsupp.smul_single_one, map_smul, map_smul, chainClass, cellClass_eq_mk ⟨l, hl, rfl⟩]
      rfl
    rw [e, map_smul]
    exact S.smul_mem b (h l hl.toIsNodal rfl)

/-- A signed sum of cells of degree `m` is a chain of degree `m`. -/
theorem signedSum_mem_chainsOfDegree {m : ℤ} {ts : List (ℤ × CellList α β)}
    (h : ∀ t ∈ ts, t.2.degree d = m) :
    signedSum K (chainClass K d) ts ∈ chainsOfDegree K d α β m :=
  list_sum_mem fun _ hz => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
    exact Submodule.smul_mem _ _ (h t ht ▸ chainClass_mem t.2)

variable (K d α β) in
/-- Every chain is uniquely a sum of homogeneous chains. -/
noncomputable instance : DirectSum.Decomposition (chainsOfDegree K d α β) :=
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.toModule K ℤ _ fun m =>
      DirectSum.lof K ℤ (fun m => chainsOfDegree K d α β m) m ∘ₗ LinearMap.rangeRestrict _)
    (DirectSum.linearMap_ext K fun m => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.id_apply]
      exact DirectSum.coeLinearMap_of _ m _)
    (DirectSum.linearMap_ext K fun m => LinearMap.ext fun ⟨_, x, hx⟩ => by
      subst hx
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      erw [DirectSum.coeLinearMap_of]
      erw [DirectSum.toModule_lof]
      rfl)

end Homogeneous

section Bilinear

variable {α' β' : OpenClosedBoundary L} {M : Type*} [AddCommGroup M] [Module K M]
  {f : CellList α β → CellList α' β' → M}

/-- A function of two surfaces that respects the relations in each gives a function of the first
surface into linear maps that respects them. -/
theorem respectsRelations_curry (hl : ∀ r, r.IsNodal → RespectsRelations K d fun l => f l r)
    (hr : ∀ l, l.IsNodal → RespectsRelations K d (f l)) :
    RespectsRelations K d fun l => extendToChains K d (f l) :=
  fun l c l' hs h => ⟨fun hs' hd => surfaceChains_ext fun r hr' => by
      beta_reduce
      rw [LinearMap.smul_apply, extendToChains_eq_liftChains (hr l hs),
        extendToChains_eq_liftChains (hr l' hs'), liftChains_chainClass _ hr',
        liftChains_chainClass _ hr']
      exact (hl r hr' l c l' hs h).1 hs' hd,
    fun hs' => surfaceChains_ext fun r hr' => by
      beta_reduce
      rw [LinearMap.zero_apply, extendToChains_eq_liftChains (hr l hs), liftChains_chainClass _ hr']
      exact (hl r hr' l c l' hs h).2 hs'⟩

/-- The bilinear map on chains induced by a function of two surfaces that respects the relations in
each of them. -/
noncomputable def liftChains₂ (f : CellList α β → CellList α' β' → M)
    (hl : ∀ r, r.IsNodal → RespectsRelations K d fun l => f l r)
    (hr : ∀ l, l.IsNodal → RespectsRelations K d (f l)) :
    SurfaceChains K d α β →ₗ[K] SurfaceChains K d α' β' →ₗ[K] M :=
  liftChains (fun l => extendToChains K d (f l)) (respectsRelations_curry hl hr)

/-- The induced bilinear map takes the value `f l r` at the chains of nodal surfaces `l` and `r`. -/
theorem liftChains₂_chainClass (hl : ∀ r, r.IsNodal → RespectsRelations K d fun l => f l r)
    (hr : ∀ l, l.IsNodal → RespectsRelations K d (f l))
    {l : CellList α β} (hs : l.IsNodal) {r : CellList α' β'} (hs' : r.IsNodal) :
    liftChains₂ f hl hr (chainClass K d l) (chainClass K d r) = f l r := by
  rw [liftChains₂, liftChains_chainClass _ hs, extendToChains_eq_liftChains (hr l hs),
    liftChains_chainClass _ hs']

/-- The bilinear extension of a function of two surfaces that respects the relations in each of them
is the induced bilinear map. -/
theorem extendToChains₂_eq_liftChains₂
    (hl : ∀ r, r.IsNodal → RespectsRelations K d fun l => f l r)
    (hr : ∀ l, l.IsNodal → RespectsRelations K d (f l)) :
    extendToChains K d (fun l => extendToChains K d (f l)) = liftChains₂ f hl hr :=
  extendToChains_eq_liftChains _

end Bilinear

end ChainFactorization
