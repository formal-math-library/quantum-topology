/-
Building maps of a cube facet by facet.
-/
import Canon.Lemmas.DefectTQFT.Gray.CubeBoundary
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Inverse pairs of maps on the facets of a cube

Inverse pairs of piecewise affine maps on some facets of a cube, keeping every face and agreeing
on intersections, glue to one pair. A pair given on all facets but those of the first coordinate
extends over these two as well, by coning, and then over the cube.

## Main definitions and results

* `DefectTQFT.FacetPair`.
* `DefectTQFT.exists_glued_facetPairs`, `DefectTQFT.exists_facetPair_extension`,
  `DefectTQFT.exists_cubeMap_of_facetPairs`.
-/

open Set

namespace DefectTQFT

variable {ι : Type*} [Fintype ι]

/-- Inverse piecewise affine maps of a facet that keep each of its faces. -/
structure FacetPair (π : ι × Bool) (φ ψ : (ι → ℝ) → ι → ℝ) : Prop where
  pa_map : IsPiecewiseAffineOn (cubeFacet π) φ
  pa_inv : IsPiecewiseAffineOn (cubeFacet π) ψ
  map_mem : ∀ r, MapsTo φ (cubeFacet π ∩ cubeFacet r) (cubeFacet r)
  inv_mem : ∀ r, MapsTo ψ (cubeFacet π ∩ cubeFacet r) (cubeFacet r)
  inv_map : ∀ q ∈ cubeFacet π, ψ (φ q) = q
  map_inv : ∀ q ∈ cubeFacet π, φ (ψ q) = q

/-- A pair may be changed away from its facet. -/
theorem FacetPair.congr {π : ι × Bool} {φ ψ φ' ψ' : (ι → ℝ) → ι → ℝ} (h : FacetPair π φ ψ)
    (hφ : EqOn φ' φ (cubeFacet π)) (hψ : EqOn ψ' ψ (cubeFacet π)) : FacetPair π φ' ψ' where
  pa_map := h.pa_map.congr hφ
  pa_inv := h.pa_inv.congr hψ
  map_mem r q hq := hφ hq.1 ▸ h.map_mem r hq
  inv_mem r q hq := hψ hq.1 ▸ h.inv_mem r hq
  inv_map q hq := by
    rw [hφ hq, hψ (h.map_mem π ⟨hq, hq⟩), h.inv_map q hq]
  map_inv q hq := by
    rw [hψ hq, hφ (h.inv_mem π ⟨hq, hq⟩), h.map_inv q hq]

/-- Two pairs that agree where their facets meet have inverse maps agreeing there. -/
theorem FacetPair.eqOn_inv {π π' : ι × Bool} {φ ψ φ' ψ' : (ι → ℝ) → ι → ℝ}
    (h : FacetPair π φ ψ) (h' : FacetPair π' φ' ψ')
    (e : EqOn φ φ' (cubeFacet π ∩ cubeFacet π')) : EqOn ψ ψ' (cubeFacet π ∩ cubeFacet π') := by
  intro y hy
  have hx : ψ y ∈ cubeFacet π ∩ cubeFacet π' :=
    ⟨h.inv_mem π ⟨hy.1, hy.1⟩, h.inv_mem π' hy⟩
  have he := e hx
  rw [h.map_inv y hy.1] at he
  exact ((congrArg ψ' he).trans (h'.inv_map _ hx.2)).symm

/-- Pairs on facets that agree where these meet glue to one pair. -/
theorem exists_glued_facetPairs {κ : Type*} {π : κ → ι × Bool} {φ ψ : κ → (ι → ℝ) → ι → ℝ}
    (h : ∀ k, FacetPair (π k) (φ k) (ψ k))
    (e : ∀ k l, EqOn (φ k) (φ l) (cubeFacet (π k) ∩ cubeFacet (π l))) :
    ∃ f g : (ι → ℝ) → ι → ℝ, (∀ k, EqOn f (φ k) (cubeFacet (π k))) ∧
      ∀ k, FacetPair (π k) f g := by
  classical
  let glue : (κ → (ι → ℝ) → ι → ℝ) → (ι → ℝ) → ι → ℝ := fun χ q =>
    if hq : ∃ k, q ∈ cubeFacet (π k) then χ hq.choose q else q
  have heq : ∀ χ : κ → (ι → ℝ) → ι → ℝ,
      (∀ k l, EqOn (χ k) (χ l) (cubeFacet (π k) ∩ cubeFacet (π l))) →
      ∀ k, EqOn (glue χ) (χ k) (cubeFacet (π k)) := fun χ hχ k q hq => by
    have hex : ∃ l, q ∈ cubeFacet (π l) := ⟨k, hq⟩
    simp only [glue, dif_pos hex]
    exact hχ _ k ⟨hex.choose_spec, hq⟩
  exact ⟨glue φ, glue ψ, heq φ e, fun k => (h k).congr (heq φ e k)
    (heq ψ (fun k l => (h k).eqOn_inv (h l) (e k l)) k)⟩

/-- A pair given on every facet extends to inverse piecewise affine maps of space keeping the
cube and its faces. -/
theorem exists_cubeMap_of_facetPairs [Nonempty ι] {f g : (ι → ℝ) → ι → ℝ}
    (h : ∀ π, FacetPair π f g) :
    ∃ T T' : (ι → ℝ) → ι → ℝ, IsPiecewiseAffine T ∧ IsPiecewiseAffine T' ∧ IsCubeMap T ∧
      IsCubeMap T' ∧ (∀ q, T' (T q) = q) ∧ (∀ q, T (T' q) = q) ∧
      EqOn T f (cubeFrontier ι) ∧ EqOn T' g (cubeFrontier ι) :=
  exists_cubeMap_extension (.cubeFrontier fun π => (h π).pa_map)
    (.cubeFrontier fun π => (h π).pa_inv) (fun π q hq => (h π).map_mem π ⟨hq, hq⟩)
    (fun π q hq => (h π).inv_mem π ⟨hq, hq⟩)
    (fun q hq => by obtain ⟨π, hπ⟩ := mem_iUnion.1 hq; exact (h π).inv_map q hπ)
    (fun q hq => by obtain ⟨π, hπ⟩ := mem_iUnion.1 hq; exact (h π).map_inv q hπ)

section FirstCoordinate

variable {n : ℕ}

/-- Prepending an extreme coordinate is piecewise affine. -/
theorem isPiecewiseAffine_cons (c : ℝ) :
    IsPiecewiseAffine fun r : Fin n → ℝ => (Fin.cons c r : Fin (n + 1) → ℝ) :=
  IsPiecewiseAffine.pi fun i => by
    cases i using Fin.cases with
    | zero => simpa using IsPiecewiseAffine.const (E := Fin n → ℝ) c
    | succ i => simpa using IsPiecewiseAffine.id.apply i

/-- Forgetting the first coordinate is piecewise affine. -/
theorem isPiecewiseAffine_tail :
    IsPiecewiseAffine fun q : Fin (n + 1) → ℝ => (Fin.tail q : Fin n → ℝ) :=
  IsPiecewiseAffine.pi fun i => IsPiecewiseAffine.id.apply i.succ

/-- Facets of a facet of the first coordinate are where it meets the others. -/
theorem cons_mem_cubeFacet {β : Bool} {r : Fin n → ℝ} (i : Fin n) (c : Bool) :
    (Fin.cons (if β then 1 else 0) r : Fin (n + 1) → ℝ) ∈
        cubeFacet ((0 : Fin (n + 1)), β) ∩ cubeFacet (i.succ, c) ↔ r ∈ cubeFacet (i, c) := by
  cases β <;> simp [cubeFacet, mem_Icc, Pi.le_def, Fin.forall_fin_succ]

/-- A point of a facet of the first coordinate is that coordinate prepended to the rest. -/
theorem cons_tail_of_mem {β : Bool} {q : Fin (n + 1) → ℝ}
    (hq : q ∈ cubeFacet ((0 : Fin (n + 1)), β)) :
    (Fin.cons (if β then 1 else 0) (Fin.tail q) : Fin (n + 1) → ℝ) = q := by
  conv_rhs => rw [← Fin.cons_self_tail q, show q 0 = _ from hq.2]

/-- A pair given on all facets but those of the first coordinate extends over these two. -/
theorem exists_facetPair_extension [Nonempty (Fin n)] {f g : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (h : ∀ (i : Fin n) (c : Bool), FacetPair (i.succ, c) f g) (β : Bool) :
    ∃ φ ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ, FacetPair ((0 : Fin (n + 1)), β) φ ψ ∧
      ∀ (i : Fin n) (c : Bool),
        EqOn φ f (cubeFacet ((0 : Fin (n + 1)), β) ∩ cubeFacet (i.succ, c)) := by
  set v : ℝ := if β then 1 else 0 with hv
  let down : ((Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) → (Fin n → ℝ) → Fin n → ℝ :=
    fun F r => Fin.tail (F (Fin.cons v r))
  have hdown : ∀ F G : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ,
      (∀ (i : Fin n) (c : Bool), FacetPair (i.succ, c) F G) →
      ∀ π, FacetPair π (down F) (down G) := by
    intro F G hFG π
    obtain ⟨i, c⟩ := π
    have into : MapsTo (fun r : Fin n → ℝ => (Fin.cons v r : Fin (n + 1) → ℝ)) (cubeFacet (i, c))
        (cubeFacet (i.succ, c)) := fun r hr => ((cons_mem_cubeFacet (β := β) i c).2 hr).2
    have back : ∀ (H : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
        (∀ r, MapsTo H (cubeFacet (i.succ, c) ∩ cubeFacet r) (cubeFacet r)) →
        ∀ r ∈ cubeFacet (i, c), ∀ π : Fin n × Bool, r ∈ cubeFacet π →
          (Fin.cons v (down H r) : Fin (n + 1) → ℝ) = H (Fin.cons v r) ∧
            down H r ∈ cubeFacet π := by
      intro H hH r hr π' hr'
      have h0 := hH (0, β) ⟨into hr, ((cons_mem_cubeFacet (β := β) i c).2 hr).1⟩
      refine ⟨cons_tail_of_mem h0, (cons_mem_cubeFacet (β := β) π'.1 π'.2).1 ?_⟩
      rw [cons_tail_of_mem h0]
      exact ⟨h0, hH _ ⟨into hr, ((cons_mem_cubeFacet (β := β) π'.1 π'.2).2 hr').2⟩⟩
    refine ⟨(isPiecewiseAffine_tail.piecewiseAffineOn univ).comp ((hFG i c).pa_map.comp
        ((isPiecewiseAffine_cons v).piecewiseAffineOn _) into) (mapsTo_univ _ _),
      (isPiecewiseAffine_tail.piecewiseAffineOn univ).comp ((hFG i c).pa_inv.comp
        ((isPiecewiseAffine_cons v).piecewiseAffineOn _) into) (mapsTo_univ _ _),
      fun π' r hr => (back F (hFG i c).map_mem r hr.1 π' hr.2).2,
      fun π' r hr => (back G (hFG i c).inv_mem r hr.1 π' hr.2).2, fun r hr => ?_, fun r hr => ?_⟩
    · show Fin.tail (G (Fin.cons v (down F r))) = r
      rw [(back F (hFG i c).map_mem r hr _ hr).1, (hFG i c).inv_map _ (into hr), Fin.tail_cons]
    · show Fin.tail (F (Fin.cons v (down G r))) = r
      rw [(back G (hFG i c).inv_mem r hr _ hr).1, (hFG i c).map_inv _ (into hr), Fin.tail_cons]
  obtain ⟨U, U', hU, hU', hm, hm', h1, h2, e, -⟩ :=
    exists_cubeMap_of_facetPairs (hdown f g h)
  have into : ∀ q ∈ cubeFacet ((0 : Fin (n + 1)), β), Fin.tail q ∈ Icc (0 : Fin n → ℝ) 1 :=
    fun q hq => ⟨fun i => hq.1.1 i.succ, fun i => hq.1.2 i.succ⟩
  have keep : ∀ V : (Fin n → ℝ) → Fin n → ℝ, IsCubeMap V → ∀ r : Fin (n + 1) × Bool,
      MapsTo (fun q => (Fin.cons v (V (Fin.tail q)) : Fin (n + 1) → ℝ))
        (cubeFacet ((0 : Fin (n + 1)), β) ∩ cubeFacet r) (cubeFacet r) := by
    rintro V hV ⟨i, c⟩ q ⟨hq, hqr⟩
    have hVq := hV.mapsTo (into q hq)
    refine ⟨⟨Fin.cases (by simp [hv]; split <;> norm_num) fun l => by simpa using hVq.1 l,
      Fin.cases (by simp [hv]; split <;> norm_num) fun l => by simpa using hVq.2 l⟩, ?_⟩
    cases i using Fin.cases with
    | zero => exact (hq.2.symm.trans hqr.2 : v = _)
    | succ i =>
      cases c
      · simpa using hV.face_zero _ (into q hq) i (by simpa [Fin.tail] using hqr.2)
      · simpa using hV.face_one _ (into q hq) i (by simpa [Fin.tail] using hqr.2)
  refine ⟨fun q => Fin.cons v (U (Fin.tail q)), fun q => Fin.cons v (U' (Fin.tail q)),
    ⟨((isPiecewiseAffine_cons v).comp (hU.comp isPiecewiseAffine_tail)).piecewiseAffineOn _,
      ((isPiecewiseAffine_cons v).comp (hU'.comp isPiecewiseAffine_tail)).piecewiseAffineOn _,
      keep U hm, keep U' hm', fun q hq => ?_, fun q hq => ?_⟩, fun i c q hq => ?_⟩
  · simp only [Fin.tail_cons, h1]; exact cons_tail_of_mem hq
  · simp only [Fin.tail_cons, h2]; exact cons_tail_of_mem hq
  · have hr : Fin.tail q ∈ cubeFacet (i, c) := by
      rw [← cons_mem_cubeFacet (β := β) i c, cons_tail_of_mem hq.1]
      exact hq
    show (Fin.cons v (U (Fin.tail q)) : Fin (n + 1) → ℝ) = f q
    rw [e (mem_iUnion.2 ⟨_, hr⟩)]
    show (Fin.cons v (Fin.tail (f (Fin.cons v (Fin.tail q)))) : Fin (n + 1) → ℝ) = f q
    rw [cons_tail_of_mem hq.1]
    exact cons_tail_of_mem ((h i c).map_mem _ ⟨hq.2, hq.1⟩)

end FirstCoordinate

end DefectTQFT
