/-
Relations of framed local systems that are runs of mutations on the inner coordinates.
-/
import Canon.Cluster.MTriangulationQuiver
import Canon.FockGoncharov.HigherTeichmuller.InnerCoordinates
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Reconstruction
import Canon.Lemmas.FockGoncharov.Equivariance
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.ChartChange
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.RunMap
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.SeedRun

/-!
# Cluster maps of framed local systems

A relation between framed local systems is a run from the seed of `T` to that of `T'` when a run
of mutations with a relabelling joins the whole seeds, frozen vertices included, and, outside the
zeros of a polynomial, every system with given coordinates in `T` has an image and all images
have in `T'` the coordinates after the run.  The run is tracked by a map of the positions on the
boundary intervals when the relabelling moves the frozen vertices by this map.

* `GarsideBaxter.DonaldsonThomas.ImageAt`: the relation of coordinates.
* `GarsideBaxter.DonaldsonThomas.IsSystemRun`: runs of relations, closed under composition and
  conjugation by changes of triangulation.
* `GarsideBaxter.DonaldsonThomas.IsTrackedRun`: the same, following the frozen vertices.
* `GarsideBaxter.DonaldsonThomas.isSystemRunWith_of_isRegularRun`: it is enough to know the images
  where the run meets no zero and no pole.
-/

open Cluster FockGoncharov Surface

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u

/-- The type of a relation between the framed local systems over every field. -/
abbrev SystemRel (m : ℕ) {M : Type u} [TopologicalSpace M] (P : Finset M) : Type _ :=
  ∀ (K : Type) [Field K], FramedLocalSystem K m P → FramedLocalSystem K m P → Prop

variable {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M} {F E F' E' F'' E'' : Type*}
  [Fintype F] [Fintype F'] [Fintype F''] {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {T' : IdealTriangulation ↥((P : Set M)ᶜ) F' E'}
  {T'' : IdealTriangulation ↥((P : Set M)ᶜ) F'' E''}

/-- The composite of two relations of systems. -/
def SystemRel.comp (Φ Ψ : SystemRel m P) : SystemRel m P :=
  fun K _ L L'' => ∃ L', Φ K L L' ∧ Ψ K L' L''

/-- The relation of a system to itself. -/
def SystemRel.id (m : ℕ) (P : Finset M) : SystemRel m P := fun _ _ L L' => L' = L

variable (T T') in
/-- The systems with the coordinates `x` in `T` have images, all with the coordinates `y` in
`T'`. -/
def ImageAt (Φ : SystemRel m P) (K : Type) [Field K]
    (x : InnerVertex T.side m → K) (y : InnerVertex T'.side m → K) : Prop :=
  ∀ L : FramedLocalSystem K m P, HasInnerCoordinates T L x →
    (∃ L', Φ K L L') ∧ ∀ L', Φ K L L' → HasInnerCoordinates T' L' y

variable (T T') in
/-- The relation is a run of mutations and a relabelling from the whole seed of `T` to that of
`T'`, the bijection of all vertices satisfying `C`. -/
def IsSystemRunWith (C : Quot (VertexGlued T'.side m) ≃ Quot (VertexGlued T.side m) → Prop)
    (Φ : SystemRel m P) : Prop :=
  ∃ (ks : List (InnerVertex T.side m)) (e : InnerVertex T'.side m ≃ InnerVertex T.side m),
    IsSeedRunWith T.side T'.side m C ks e ∧ HoldsGenerically fun K _ _ x =>
      ImageAt T T' Φ K x fun a => xMutationRun (mTriangulationExchange T m) ks x (e a)

variable (T T') in
/-- The relation is a run of mutations and a relabelling from the whole seed of `T` to that of
`T'`. -/
abbrev IsSystemRun (Φ : SystemRel m P) : Prop :=
  IsSystemRunWith T T' (fun _ => True) Φ

variable (T T') in
/-- The relation is a run that carries a frozen vertex at a position `key` of a boundary interval
to one at the position `r key`. -/
abbrev IsTrackedRun (r : Set M × ℕ → Set M × ℕ) (Φ : SystemRel m P) : Prop :=
  IsSystemRunWith T T' (IsBoundaryTracked T T' r) Φ

section

variable {C : Quot (VertexGlued T'.side m) ≃ Quot (VertexGlued T.side m) → Prop}
  {C' : Quot (VertexGlued T''.side m) ≃ Quot (VertexGlued T'.side m) → Prop}
  {C'' : Quot (VertexGlued T''.side m) ≃ Quot (VertexGlued T.side m) → Prop}

/-- A weaker relation of coordinates is given by the same run. -/
theorem IsSystemRunWith.mono {Φ Ψ : SystemRel m P} (h : IsSystemRunWith T T' C Φ)
    (hΦΨ : ∀ (K : Type) [Field K] [CharZero K] (x : InnerVertex T.side m → K)
      (y : InnerVertex T'.side m → K), ImageAt T T' Φ K x y → ImageAt T T' Ψ K x y) :
    IsSystemRunWith T T' C Ψ := by
  obtain ⟨ks, e, hseed, h⟩ := h
  exact ⟨ks, e, hseed, h.mono fun K _ _ x _ => hΦΨ K x _⟩

/-- A run with a condition is a run. -/
theorem IsSystemRunWith.isSystemRun {Φ : SystemRel m P} (h : IsSystemRunWith T T' C Φ) :
    IsSystemRun T T' Φ :=
  let ⟨ks, e, hseed, hrun⟩ := h
  ⟨ks, e, hseed.mono fun _ _ => trivial, hrun⟩

/-- Runs compose. -/
theorem IsSystemRunWith.comp {Φ Ψ : SystemRel m P} (h : IsSystemRunWith T T' C Φ)
    (h' : IsSystemRunWith T' T'' C' Ψ) (hC : ∀ τ τ', C τ → C' τ' → C'' (τ'.trans τ)) :
    IsSystemRunWith T T'' C'' (Φ.comp Ψ) := by
  obtain ⟨ks, e, hseed, h⟩ := h
  obtain ⟨ls, e', hseed', h'⟩ := h'
  refine ⟨ks ++ ls.map e, e'.trans e, hseed.comp hseed' hC,
    h.comp_along hseed.exchange h' fun K _ _ x y z _ _ hxy hyz L hL => ?_⟩
  obtain ⟨⟨L', hL'⟩, hall⟩ := hxy L hL
  obtain ⟨⟨L'', hL''⟩, -⟩ := hyz L' (hall L' hL')
  exact ⟨⟨L'', L', hL', hL''⟩, fun N ⟨N', hN', hN⟩ => (hyz N' (hall N' hN')).2 N hN⟩

/-- A relation equivalent to a run is the run, the equivalence being needed only at systems with
coordinates in `T`. -/
theorem IsSystemRunWith.congr {Φ Ψ : SystemRel m P} (h : IsSystemRunWith T T' C Φ)
    (he : ∀ (K : Type) [Field K] [CharZero K] (x : InnerVertex T.side m → K)
      (L : FramedLocalSystem K m P), HasInnerCoordinates T L x → ∀ L', Φ K L L' ↔ Ψ K L L') :
    IsSystemRunWith T T' C Ψ :=
  h.mono fun K _ _ x y hxy L hL => by
    simpa only [he K x L hL] using hxy L hL

/-- Runs compose. -/
theorem IsSystemRun.comp {Φ Ψ : SystemRel m P} (h : IsSystemRun T T' Φ)
    (h' : IsSystemRun T' T'' Ψ) : IsSystemRun T T'' (Φ.comp Ψ) :=
  IsSystemRunWith.comp h h' fun _ _ _ _ => trivial

/-- Tracked runs compose. -/
theorem IsTrackedRun.comp {Φ Ψ : SystemRel m P} {r r' : Set M × ℕ → Set M × ℕ}
    (h : IsTrackedRun T T' r Φ) (h' : IsTrackedRun T' T'' r' Ψ) :
    IsTrackedRun T T'' (r ∘ r') (Φ.comp Ψ) :=
  IsSystemRunWith.comp h h' fun _ _ hτ hτ' => hτ.comp hτ'

end

/-- The relabelling of a run that does nothing. -/
theorem isTrackedRun_id (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) :
    IsTrackedRun T T id (SystemRel.id m P) :=
  ⟨[], Equiv.refl _, IsSeedRunWith.refl T.side m isBoundaryTracked_refl, 1, one_ne_zero,
    fun _ _ _ _ _ _ L hL =>
    ⟨⟨L, rfl⟩, fun _ h => h ▸ hL⟩⟩

/-- **A relation that follows a run wherever the run is regular is given by that run.** -/
theorem isSystemRunWith_of_isRegularRun {Φ : SystemRel m P}
    {C : Quot (VertexGlued T'.side m) ≃ Quot (VertexGlued T.side m) → Prop}
    {ks : List (InnerVertex T.side m)} {e : InnerVertex T'.side m ≃ InnerVertex T.side m}
    (hseed : IsSeedRunWith T.side T'.side m C ks e)
    (h : ∀ (K : Type) [Field K] [CharZero K] (x : InnerVertex T.side m → K)
      (L : FramedLocalSystem K m P), (∀ i, x i ≠ 0) → HasInnerCoordinates T L x →
      IsRegularRun (mTriangulationExchange T m) ks x → (∃ L', Φ K L L') ∧ ∀ L', Φ K L L' →
        HasInnerCoordinates T' L' fun a =>
          xMutationRun (mTriangulationExchange T m) ks x (e a)) :
    IsSystemRunWith T T' C Φ := by
  obtain ⟨q, hq, hreg⟩ := exists_isRegularRun ks (mTriangulationExchange T m)
    (fun i _ _ _ x => x i) IsPositiveRational.coord
  refine ⟨ks, e, hseed, q, fun h0 => ?_, fun K _ _ x hx hqx L hL => h K x L hx hL (hreg K x hqx)⟩
  have := hq (fun _ => 1) fun _ => one_pos
  simp [h0] at this

/-- **Conjugation by changes of triangulation.** -/
theorem IsSystemRun.conj {Φ : SystemRel m P} (h₁ : IsSystemRun T T' (SystemRel.id m P))
    (h : IsSystemRun T' T' Φ) (h₂ : IsSystemRun T' T (SystemRel.id m P)) : IsSystemRun T T Φ :=
  ((h₁.comp h).comp h₂).congr fun K _ _ _ L _ L' => by
    simp [SystemRel.comp, SystemRel.id]

/-- **Conjugation of a tracked run by changes of triangulation.** -/
theorem IsTrackedRun.conj {Φ : SystemRel m P} {r : Set M × ℕ → Set M × ℕ}
    (h₁ : IsTrackedRun T T' id (SystemRel.id m P)) (h : IsTrackedRun T' T' r Φ)
    (h₂ : IsTrackedRun T' T id (SystemRel.id m P)) : IsTrackedRun T T r Φ :=
  ((h₁.comp h).comp h₂).congr fun K _ _ _ L _ L' => by
    simp [SystemRel.comp, SystemRel.id]

/-- **A change of triangulation that is a run is one backwards too.** -/
theorem IsTrackedRun.symm_id [CompactSpace M] [T2Space M] (hm : 0 < m)
    (h : IsTrackedRun T T' id (SystemRel.id m P)) :
    IsTrackedRun T' T id (SystemRel.id m P) := by
  obtain ⟨ks, e, hseed, h⟩ := h
  refine ⟨_, _, hseed.symm fun _ hτ hC => hC.symm hτ,
    h.symm_along hseed.exchange fun K _ _ x y hx hxy L hL => ?_⟩
  obtain ⟨L₀, hL₀⟩ := exists_hasInnerCoordinates (T := T) hm hx
  have hL₀' := (hxy L₀ hL₀).2 L₀ rfl
  exact ⟨⟨L, rfl⟩, fun _ e => e ▸ hasInnerCoordinates_of_isIsomorphic hm hL₀
    (isIsomorphic_of_hasInnerCoordinates hm hL₀' hL)⟩

/-- **Conjugation by a change of triangulation.** -/
theorem IsTrackedRun.conj_id [CompactSpace M] [T2Space M] (hm : 0 < m) {Φ : SystemRel m P}
    {r : Set M × ℕ → Set M × ℕ} (h : IsTrackedRun T T' id (SystemRel.id m P))
    (h' : IsTrackedRun T' T' r Φ) : IsTrackedRun T T r Φ :=
  h.conj h' (h.symm_id hm)

/-- The transport by a homeomorphism, as a relation of systems. -/
def SystemRel.pushforward (m : ℕ) (h : M ≃ₜ M) (hh : ∀ p, h p ∈ P ↔ p ∈ P) : SystemRel m P :=
  fun _ _ L L' => L' = L.pushforward h hh

omit [Fintype F] in
/-- The coordinates of a transported system in the transported triangulation are the old ones. -/
theorem hasInnerCoordinates_pushforward_iff {K : Type*} [Field K] (h : M ≃ₜ M)
    (hh : ∀ p, h p ∈ P ↔ p ∈ P) (T : IdealTriangulation ↥((P : Set M)ᶜ) F E)
    (L : FramedLocalSystem K m P) (x : InnerVertex T.side m → K) :
    HasInnerCoordinates (mappedTriangulation h hh T) (L.pushforward h hh) x ↔
      HasInnerCoordinates T L x := by
  simp only [HasInnerCoordinates, isCornerFlag_pushforward_iff]
  exact Iff.rfl

/-- **The transport by a homeomorphism is a relabelling** to the transported triangulation, and so
a run at `T` once that triangulation is joined to `T` by a run; a position on a boundary interval
comes from the same one on the preimage of the interval. -/
theorem isTrackedRun_pushforward {h : M ≃ₜ M} {hh : ∀ p, h p ∈ P ↔ p ∈ P}
    (hback : IsTrackedRun (mappedTriangulation h hh T) T id (SystemRel.id m P)) :
    IsTrackedRun T T (fun key => (h ⁻¹' key.1, key.2)) (SystemRel.pushforward m h hh) := by
  have hmap : IsTrackedRun T (mappedTriangulation h hh T) (fun key => (h ⁻¹' key.1, key.2))
      (SystemRel.pushforward m h hh) :=
    ⟨[], Equiv.refl _, IsSeedRunWith.refl T.side m (isBoundaryTracked_mappedTriangulation h hh),
      1, one_ne_zero,
      fun K _ _ x _ _ L hL => ⟨⟨_, rfl⟩, fun _ e => by
      rw [e]
      exact (hasInnerCoordinates_pushforward_iff h hh T L x).2 hL⟩⟩
  exact (hmap.comp hback).congr fun K _ _ _ L _ L' => by
    simp [SystemRel.comp, SystemRel.id]

end GarsideBaxter.DonaldsonThomas
