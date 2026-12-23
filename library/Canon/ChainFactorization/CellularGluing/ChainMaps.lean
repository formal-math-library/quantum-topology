/-
The boundary and the composition of the chains of cells of open–closed surfaces.
-/
import Canon.ChainFactorization.CellularChains
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Respects
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelationLeft
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelationRight
import Mathlib.Tactic.Eqns

/-!
# Boundary and composition of chains of surfaces

The chains of `G(α, β)` are combinations of surfaces, divided by the changes of orientation.  A
function on surfaces that changes with the orientation by its sign is therefore the restriction of
exactly one linear map on chains.  The boundary of a surface and the composite of two surfaces are
such functions, and their linear maps are the differential and the composition of Costello's
complexes `D^d(α, β)`.

## Main definitions

* `Supplements.restrictSurfaces`: linear maps on chains as functions on surfaces.
* `ChainFactorization.CellList.boundaryChain`: the boundary map of `D^d(α, β)`.
* `ChainFactorization.CellList.glueChain`: the composition of chains.
-/

universe w u

open ChainFactorization CellList

namespace Supplements

section Relations

open CellItem

variable {d : ℤ} {L : Type u} {α β : OpenClosedBoundary L}

/-- A stable surface has no disc to absorb, so every relation that starts from it renames slots or
changes the orientation. -/
theorem relation_of_isSurface {l l' : CellList α β} {c : ℤ} (hl : l.IsSurface)
    (h : CellRelation d l c l') :
    (∃ f : Equiv.Perm ℕ, c = 1 ∧ l' = l.map (mapSlots f)) ∨
      (∃ pre post x y, l = pre ++ x :: y :: post ∧
        c = (x.degree d * y.degree d).negOnePow ∧ l' = pre ++ y :: x :: post) ∨
      (∃ pre post q t, l = pre ++ .disc (q :: t) :: post ∧ c = rotationSign (q :: t) ∧
        l' = pre ++ .disc (t ++ [q]) :: post) ∨
      ∃ pre post a b, l = pre ++ .edge a b :: post ∧ c = d.negOnePow ∧
        l' = pre ++ .edge b a :: post := by
  have hs : (l.flatMap fun x => x.word.map Prod.fst).Nodup := by
    simpa [slots, List.map_flatMap] using hl.nodup_slots
  -- a disc with one slot can only be joined to the marked point of an annulus
  have key {a b : ℕ} {lb : Option L} (hb : .disc [(b, lb)] ∈ l) (he : .edge a b ∈ l) {y}
      (hy : y ∈ l) (ha : a ∈ y.word.map Prod.fst) : ∃ c q t, y = .annulus c (q :: t) ∧ q.1 = a := by
    rcases hl.stable _ hb (by simp) a b (.inl he) (by simp) with h | ⟨-, c, q, t, hq, hqa⟩
    · exact absurd (by simpa using h)
        (FurtherTheory.Costello.ne_of_edge_mem hl.toIsNodal (.inl he))
    · exact ⟨c, q, t, eq_of_mem_word hs hy hq ha (by simp [word, hqa]), hqa⟩
  cases h with
  | rename _ f => exact .inl ⟨f, rfl, rfl⟩
  | exchange pre post x y => exact .inr (.inl ⟨pre, post, x, y, rfl, rfl, rfl⟩)
  | rotate pre post q t => exact .inr (.inr (.inl ⟨pre, post, q, t, rfl, rfl, rfl⟩))
  | reverse pre post a b => exact .inr (.inr (.inr ⟨pre, post, a, b, rfl, rfl, rfl⟩))
  | absorbBivalent pre post a b y la lb h =>
    exfalso
    have he : edge y a ∈ pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post := by simp
    rcases hl.stable [(a, la), (b, lb)] (by simp) (by simp) y a (.inl he) (by simp) with
      h' | ⟨h', -⟩
    · simp [FurtherTheory.Costello.ne_of_edge_mem hl.toIsNodal (.inl he), h] at h'
    · simp at h'
  | absorbUnit pre post a b la lb q r =>
    obtain ⟨c, q', t, h, -⟩ := key (a := a) (b := b) (lb := lb) (by simp) (by simp)
      (y := .disc [(a, la), q, r]) (by simp) (by simp [word])
    cases h
  | absorbUnitPair pre post a b l lb =>
    obtain ⟨c, q', t, h, -⟩ := key (a := a) (b := b) (lb := lb) (by simp) (by simp)
      (y := .disc [(a, some l)]) (by simp) (by simp [word])
    cases h
  | unitAtDisc pre post a b la lb w =>
    obtain ⟨c, q', t, h, -⟩ := key (a := a) (b := b) (lb := lb) (by simp) (by simp)
      (y := .disc ((a, la) :: w)) (by simp) (by simp [word])
    cases h
  | unitAtAnnulus pre post a b la lb c v w hv =>
    have hm : annulus c (v ++ (a, la) :: w) ∈ pre ++ .disc [(b, lb)] :: .edge a b ::
      .annulus c (v ++ (a, la) :: w) :: post := by simp
    obtain ⟨c, q', t, h, hq⟩ := key (a := a) (b := b) (lb := lb) (by simp) (by simp)
      (y := .annulus c (v ++ (a, la) :: w)) (by simp) (by simp [word])
    have hn := (List.nodup_flatMap.1 hs).1 _ hm
    rcases v with _ | ⟨q, v⟩
    · exact absurd rfl hv
    · simp only [List.cons_append, annulus.injEq, List.cons.injEq] at h
      simp [word, h.2.1, hq] at hn

end Relations

open scoped DirectSum

variable {K : Type w} [CommRing K] {d : ℤ} {L : Type u} {α β : OpenClosedBoundary L}
  {M : Type*} [AddCommGroup M] [Module K M]

/-- Restricting linear maps on chains to the surfaces of `G(α, β)` is a bijection onto the functions
on surfaces whose value changes with the orientation by its sign. -/
noncomputable def restrictSurfaces : (SurfaceChains K d α β →ₗ[K] M) ≃
    {f : ∀ m, SurfaceCell d α β m → M // ∀ m c (l l' : SurfaceCell d α β m),
      CellRelation d l.1 c l'.1 → f m l = (c : K) • f m l'} :=
  .ofBijective
    (fun F => ⟨fun m l => F (DirectSum.lof K ℤ (fun m => CellGroup K d α β m) m
      (Submodule.Quotient.mk (Finsupp.single l 1))), fun m c l l' h => by
        rw [← map_smul, ← map_smul, ← Submodule.Quotient.mk_smul]
        exact congrArg _ (congrArg _ ((Submodule.Quotient.eq _).2
          (Submodule.subset_span ⟨l, l', c, h, rfl⟩)))⟩)
    ⟨fun F G h => DirectSum.linearMap_ext K fun m =>
      Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun l => LinearMap.ext_ring
        (congrFun (congrFun (congrArg Subtype.val h) m) l)), fun f =>
      ⟨DirectSum.toModule K ℤ M fun m => (reorientations K d α β m).liftQ
        (Finsupp.linearCombination K (f.1 m)) <| by
          rw [reorientations, Submodule.span_le]
          rintro _ ⟨l, l', c, h, rfl⟩
          simp [f.2 m c l l' h], Subtype.ext (by ext m l; simp)⟩⟩

variable {f g : {f : ∀ m, SurfaceCell d α β m → M // ∀ m c (l l' : SurfaceCell d α β m),
  CellRelation d l.1 c l'.1 → f m l = (c : K) • f m l'}}

theorem restrictSurfaces_symm_apply {m : ℤ} (l : SurfaceCell d α β m) :
    restrictSurfaces.symm f (DirectSum.lof K ℤ (fun m => CellGroup K d α β m) m
      (Submodule.Quotient.mk (Finsupp.single l 1))) = f.1 m l :=
  congrFun (congrFun (congrArg Subtype.val (restrictSurfaces.apply_symm_apply f)) m) l

/-- The linear map that restricts to `f` takes the value `f l` at the surface `l`. -/
theorem restrictSurfaces_symm_chainClass {l : CellList α β} (hl : l.IsSurface) :
    restrictSurfaces.symm f (chainClass K d l) = f.1 (l.degree d) ⟨l, hl, rfl⟩ := by
  rw [chainClass, cellClass_eq_mk ⟨l, hl, rfl⟩, restrictSurfaces_symm_apply]

theorem restrictSurfaces_symm_eq_smul {c : K} (h : ∀ m l, f.1 m l = c • g.1 m l) :
    restrictSurfaces.symm f = c • restrictSurfaces.symm g :=
  restrictSurfaces.symm_apply_eq.2 <| Subtype.ext <| funext₂ fun m l =>
    (h m l).trans (congrArg _ (restrictSurfaces_symm_apply l).symm)

section Reorientation

variable (K d) {γ : OpenClosedBoundary L} {m n c : ℤ}

/-- The boundary of a surface changes with the orientation by its sign. -/
theorem boundarySum_eq_smul {l l' : SurfaceCell d α β m} (h : CellRelation d l.1 c l'.1) :
    boundarySum K d l.1 = (c : K) • boundarySum K d l'.1 :=
  (respects_boundarySum K d _ _ _ l.2.1.toIsNodal h).1 l'.2.1.toIsNodal (l'.2.2.trans l.2.2.symm)

/-- The composite of two surfaces changes with the orientation of the first by its sign. -/
theorem glueSum_eq_smul_left {l l' : SurfaceCell d α β m} (r : SurfaceCell d β γ n)
    (h : CellRelation d l.1 c l'.1) : glueSum K d l.1 r.1 = (c : K) • glueSum K d l'.1 r.1 :=
  (respects_glueSum_left K d r.2.1.toIsNodal _ _ _ l.2.1.toIsNodal h).1 l'.2.1.toIsNodal
    (l'.2.2.trans l.2.2.symm)

/-- The composite of two surfaces changes with the orientation of the second by its sign. -/
theorem glueSum_eq_smul_right (l : SurfaceCell d α β m) {r r' : SurfaceCell d β γ n}
    (h : CellRelation d r.1 c r'.1) : glueSum K d l.1 r.1 = (c : K) • glueSum K d l.1 r'.1 :=
  (respects_glueSum_right K d l.2.1.toIsNodal _ _ _ r.2.1.toIsNodal h).1 r'.2.1.toIsNodal
    (r'.2.2.trans r.2.2.symm)

end Reorientation

end Supplements

namespace ChainFactorization.CellList

open Supplements

variable {L : Type u}

/-- The boundary map of Costello's complex `D^d(α, β)`: the linear map on chains that takes a
surface to its boundary.

See more: costello-tcft-calabi-yau p.33
See more: costello-tcft-calabi-yau p.38
See more: costello-tcft-calabi-yau p.39
Convention: signs, which the source leaves open, are Koszul signs of the slot markers, `det^d` entering through `d`. -/
noncomputable def boundaryChain (K : Type w) [Field K] [CharZero K] (d : ℤ)
    (α β : OpenClosedBoundary L) : SurfaceChains K d α β →ₗ[K] SurfaceChains K d α β :=
  restrictSurfaces.symm ⟨fun _ l => boundarySum K d l.1, fun _ _ _ _ => boundarySum_eq_smul K d⟩

/-- The composition `D^d(α, β) ⊗ D^d(β, γ) → D^d(α, γ)`: the bilinear map on chains that takes two
surfaces to their composite.  The source glues cells along open boundaries alone.  Here closed ones
are glued as well: the first slot of an annulus takes the place of the marked point of the circle
that it meets, and the sum runs over all ways of spreading the others, in order, over that circle.

See more: costello-tcft-calabi-yau p.34
See more: costello-tcft-calabi-yau p.31
See more: costello-tcft-calabi-yau p.18
Convention: closed boundaries are glued too, as in M_Λ (p.18), the slots of an annulus spread in order over the circle. Later surface first, as in det Σ₂ ⊗ det Σ₁, with Koszul signs. -/
noncomputable def glueChain (K : Type w) [Field K] [CharZero K] (d : ℤ)
    (α β γ : OpenClosedBoundary L) :
    SurfaceChains K d α β →ₗ[K] SurfaceChains K d β γ →ₗ[K] SurfaceChains K d α γ :=
  restrictSurfaces.symm
    ⟨fun _ l => restrictSurfaces.symm
      ⟨fun _ r => glueSum K d l.1 r.1, fun _ _ _ _ => glueSum_eq_smul_right K d l⟩,
    fun _ _ _ _ h => restrictSurfaces_symm_eq_smul fun _ r => glueSum_eq_smul_left K d r h⟩

end ChainFactorization.CellList

namespace Supplements

section Extension

variable {L : Type u} {d : ℤ} {α β γ : OpenClosedBoundary L}

theorem restrictSurfaces_symm_eq_extendToChains {K : Type w} [CommRing K] {M : Type*}
    [AddCommGroup M] [Module K M] {f : CellList α β → M}
    (hf : ∀ m c (l l' : SurfaceCell d α β m), CellRelation d l.1 c l'.1 →
      f l.1 = (c : K) • f l'.1) :
    restrictSurfaces.symm ⟨fun _ l => f l.1, hf⟩ = extendToChains K d f := by
  have h (m : ℤ) : reorientations K d α β m ≤
      LinearMap.ker (Finsupp.linearCombination K fun l : SurfaceCell d α β m => f l.1) := by
    rw [reorientations, Submodule.span_le]
    rintro _ ⟨l, l', c, h, rfl⟩
    simp [hf m c l l' h]
  rw [extendToChains, dif_pos h]
  refine restrictSurfaces.symm_apply_eq.2 (Subtype.ext (funext₂ fun m l => Eq.symm ?_))
  exact (DirectSum.toModule_lof ..).trans (by simp)

variable (K : Type w) [Field K] [CharZero K]

/-- The boundary map as the extension of the boundary of surfaces. -/
theorem boundaryChain_eq_extendToChains :
    boundaryChain K d α β = extendToChains K d (boundarySum K d) :=
  restrictSurfaces_symm_eq_extendToChains _

/-- The composition as the extension of the composite of surfaces in both arguments. -/
theorem glueChain_eq_extendToChains : glueChain K d α β γ =
    extendToChains K d fun l => extendToChains K d (glueSum K d l) := by
  have h {m : ℤ} (l : SurfaceCell d α β m) := restrictSurfaces_symm_eq_extendToChains (K := K)
    (f := glueSum (γ := γ) K d l.1) fun _ _ _ _ => glueSum_eq_smul_right K d l
  refine Eq.trans ?_ (restrictSurfaces_symm_eq_extendToChains fun _ _ l l' hr => ?_)
  · exact congrArg restrictSurfaces.symm (Subtype.ext (funext₂ fun m l => h l))
  · rw [← h, ← h]
    exact restrictSurfaces_symm_eq_smul fun _ r => glueSum_eq_smul_left K d r hr

end Extension

end Supplements

attribute [eqns Supplements.boundaryChain_eq_extendToChains] CellList.boundaryChain
attribute [eqns Supplements.glueChain_eq_extendToChains] CellList.glueChain
