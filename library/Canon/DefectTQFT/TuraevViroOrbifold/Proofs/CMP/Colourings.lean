import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Colours
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.Exponents
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.PointFaces
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.GlueExponent

/-!
# The state sum of a dual as a sum over colourings

The colours that contribute to the state sum of the decorated dual of a complex are those of the
colourings of the complex; at each of them the insertions leave one for each edge, and the
contraction at a point the weight of its tetrahedron.

Everything here is a helper for the comparison of the orbifold with the Turaev–Viro theory.

## Main results

* `DefectTQFT.Comparison.exists_stateSum_eq_sum_colourings`.
-/

open CategoryTheory MonoidalCategory Finset PreAbstractSimplicialComplex

noncomputable section

universe u v₁ u₁

namespace DefectTQFT.Comparison

open Diagonal DualCells

variable {N : ℕ} {K : PreAbstractSimplicialComplex (Fin N)} {sgn : Finset (Fin N) → ℤˣ}
  {k : Type u} [Field k] {A : OrbifoldLabels (_root_.trivialRTData k)}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C} {hS : ∀ i, IsSimpleObject k (S i)}
  {ψ : Fin n → kˣ} {φ : kˣ}
  {M M' : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ}
  {μ : ObjectMarking M} {ν : ObjectMarking M'}

/-- Each triangle of a surface has one edge along a line. -/
theorem existsUnique_lineFlag (t : SurfaceCell (A.dualComplex 0 K sgn)) :
    ∃! f : Flag (A.dualComplex 0 K sgn),
      f.1 = t ∧ ∃ l : LineCell (A.dualComplex 0 K sgn), f.2.1 = l.cell := by
  obtain ⟨e, T, σ, hσ, he, hT, h4, heT, hTσ, ht, -⟩ := exists_surfaceChain K sgn A t
  obtain ⟨l, hl⟩ := exists_lineCell (sgn := sgn) A hσ hT h4 hTσ
  have hle : l.cell ⊆ t.cell := by
    rw [hl, ht, chainCell_subset_chainCell]
    exact subset_insert _ _
  refine ⟨⟨t, l.cell, hle, l.card_eq⟩, ⟨rfl, l, rfl⟩, ?_⟩
  rintro ⟨t', f, hf, hc⟩ ⟨hh, l', hl'⟩
  obtain rfl : t' = t := hh
  refine Sigma.subtype_ext rfl ?_
  obtain rfl : f = l'.cell := hl'
  obtain ⟨T', σ', -, hT', h4', -, hl₂, -⟩ := exists_lineChain K sgn A l'
  rw [hl₂, ht, chainCell_subset_chainCell] at hf
  have hTT : T' = T := by
    have := hf (mem_insert_self _ _)
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    exacts [by rw [h] at hT'; omega, h, by rw [h] at hT'; omega]
  have hσσ : σ' = σ := by
    have := hf (mem_insert_of_mem (mem_singleton_self _))
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    exacts [by rw [h] at h4'; omega, by rw [h] at h4'; omega, h]
  change l'.cell = l.cell
  rw [hl₂, hl, hTT, hσσ]

/-- The edges of lines at a vertex inside a line belong to one triangle. -/
theorem lineTriangle_eq_of_mem (z : GraphChoices.LineVertex (A.dualComplex 0 K sgn) M M' fi fo)
    {l l' : LineCell (A.dualComplex 0 K sgn)} (hl : z.1.1 ∈ l.cell) (hl' : z.1.1 ∈ l'.cell) :
    lineTriangle l = lineTriangle l' := by
  obtain ⟨d, hd, hdf, hsmall, hx⟩ := exists_chainCell K sgn A z.2.1
  obtain ⟨s, rfl⟩ : ∃ s, d = {s} := card_eq_one.1 (by
    rw [← card_chainCell, ← hd, card_singleton])
  rw [dualCell_eq K hdf (mem_singleton_self s) (by simp)] at hx
  have h3 : s.card = 3 := by
    have := congrArg (fun z : Σ i, trivialRTLabel k i => (z.1 : ℕ)) hx
    simp only [stratum_fst A (card_pos.2 (K.isRelLowerSet_faces (hdf.2.1 s
      (mem_singleton_self s))).1) (hsmall s (mem_singleton_self s))] at this
    change (1 : ℕ) = _ at this
    have := hsmall s (mem_singleton_self s)
    omega
  have hv : z.1.1 = barycentreNumber s := by
    rw [chainCell, image_singleton] at hd
    exact singleton_injective hd
  have key : ∀ {l : LineCell (A.dualComplex 0 K sgn)}, z.1.1 ∈ l.cell →
      ({(lineTriangle l).1.1, (lineTriangle l).1.2.1, (lineTriangle l).1.2.2} :
        Finset (Fin N)) = s := fun {l} hl => by
    obtain ⟨T, σ, hσ, hT, h4, hsub, hc, -⟩ := exists_lineChain K sgn A l
    rw [hv, hc, barycentreNumber_mem_chainCell, mem_insert, mem_singleton] at hl
    rw [lineTriangle_eq hσ hT hsub hc]
    exact (hl.resolve_right fun h => by rw [h, h4] at h3; omega).symm
  exact ordTriangle_ext ((key hl).trans (key hl').symm)

open Classical in
/-- **The state sum of a dual as a sum over the colourings of the complex.** -/
theorem exists_stateSum_eq_sum_colourings [Fintype K.OrdEdge] [Fintype K.OrdTriangle]
    (hline : (A.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ)
    (hpos : IsSphericalPointLabel S hS ψ φ 1 A.pos)
    (hneg : IsSphericalPointLabel S hS ψ φ (-1) A.neg)
    (d : Decoration (A.dualComplex 0 K sgn) fi fo μ ν)
    (h : IsDiagonal S ψ φ (A.dualComplex 0 K sgn) d.1 M M' fi fo)
    (htet : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, σ.card = 4 ∧ s ⊆ σ)
    (hstar : ∀ e : K.OrdEdge, ∀ T T' : Finset (Fin N), T ∈ K.faces → T' ∈ K.faces →
      T.card = 3 → T'.card = 3 → {e.1.1, e.1.2} ⊆ T → {e.1.1, e.1.2} ⊆ T' →
      Relation.ReflTransGen (fun U U' : Finset (Fin N) => {e.1.1, e.1.2} ⊆ U ∧
        {e.1.1, e.1.2} ⊆ U' ∧ U.card = 3 ∧ U'.card = 3 ∧
        ∃ σ ∈ K.faces, σ.card = 4 ∧ U ⊆ σ ∧ U' ⊆ σ) T T')
    (hw : ∀ q : InteriorPair (A.dualComplex 0 K sgn), simplexWeight M M' fi fo q.1.2.2 = 2)
    (hjoin : ∀ l l' : LineCell (A.dualComplex 0 K sgn), lineTriangle l = lineTriangle l' →
      l ≠ l' → ∃ z : GraphChoices.LineVertex (A.dualComplex 0 K sgn) M M' fi fo,
        z.1.1 ∈ l.cell ∧ z.1.1 ∈ l'.cell) :
    ∃ (σ : PointVertex (A.dualComplex 0 K sgn) → Finset (Fin N)) (h4 : ∀ z, (σ z).card = 4)
      (E : ∀ z : PointVertex (A.dualComplex 0 K sgn),
        Fin 4 ≃ {e : LineCell (A.dualComplex 0 K sgn) // z.1.1 ∈ e.cell}),
      (∀ z, σ z ∈ K.faces) ∧ (∀ z, z.1.1 = barycentreNumber (σ z)) ∧
      (∀ z i, (E z i).1.cell =
        chainCell {(σ z).erase ((σ z).orderEmbOfFin (h4 z) i), σ z}) ∧
      ∀ (x : ObjectColouring M) (y : ObjectColouring M'),
        d.1.stateSum fi fo x y = d.1.regionWeight M M' fi fo *
          ∑ c : Colouring k (simples hS) K fun _ => (univ : Finset (Fin n)),
            ((∏ᶠ z : SurfaceVertex (A.dualComplex 0 K sgn),
              ψ (surfaceColours c (d.1.anchor z)) ^ simplexWeight M M' fi fo {z.1.1} : kˣ) : k) *
            (∏ᶠ z : PointVertex (A.dualComplex 0 K sgn),
              sphericalPointWeight S hS (sgn (σ z)) fun i => lineColours c (E z i).1) *
            (((∏ᶠ q : EndFlag (A.dualComplex 0 K sgn) fi M,
                flagVec n (x.1 q.1.1) (surfaceColours c q.1.2)) *
              ∏ᶠ q : EndIncidence (A.dualComplex 0 K sgn) fi M,
                edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (x.2 q.1.1) (lineColours c q.1.2.1)) *
            ((∏ᶠ q : EndFlag (A.dualComplex 0 K sgn) fo M',
                flagCoord n (y.1 q.1.1) (surfaceColours c q.1.2)) *
              ∏ᶠ q : EndIncidence (A.dualComplex 0 K sgn) fo M',
                edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (y.2 q.1.1) (lineColours c q.1.2.1))) := by
  choose σ h4 hσ hz E hE hpoint using exists_pointWeight_eq hline hpos hneg d
  refine ⟨σ, h4, E, hσ, hz, hE, fun x y => ?_⟩
  let D : StratifiedComplex (trivialRTLabel k) 0 := A.dualComplex 0 K sgn
  have : Fintype (SurfaceCell (A.dualComplex 0 K sgn)) := Fintype.ofFinite (SurfaceCell D)
  have : Fintype (LineCell (A.dualComplex 0 K sgn)) := Fintype.ofFinite (LineCell D)
  have : Fintype (InteriorPair (A.dualComplex 0 K sgn)) := Fintype.ofFinite (InteriorPair D)
  have : Fintype (EndFlag (A.dualComplex 0 K sgn) fi M) := Fintype.ofFinite (EndFlag D fi M)
  have : Fintype (EndFlag (A.dualComplex 0 K sgn) fo M') := Fintype.ofFinite (EndFlag D fo M')
  have : Fintype (EndIncidence (A.dualComplex 0 K sgn) fi M) :=
    Fintype.ofFinite (EndIncidence D fi M)
  have : Fintype (EndIncidence (A.dualComplex 0 K sgn) fo M') :=
    Fintype.ofFinite (EndIncidence D fo M')
  have : Fintype (SurfaceVertex (A.dualComplex 0 K sgn)) := Fintype.ofFinite (SurfaceVertex D)
  have : Fintype (PointVertex (A.dualComplex 0 K sgn)) := Fintype.ofFinite (PointVertex D)
  have : Fintype (GraphChoices.LineVertex (A.dualComplex 0 K sgn) M M' fi fo) :=
    Fintype.ofFinite (GraphChoices.LineVertex D M M' fi fo)
  rw [stateSum_eq_sum_colours h x y (fun z s => sphericalPointWeight S hS (sgn (σ z)) s) E
    fun a z => hpoint z a]
  refine congrArg _ (((Fintype.sum_prod_type' _).symm).trans (Fintype.sum_of_injective
    (fun c : Colouring k (simples hS) K fun _ => (univ : Finset (Fin n)) =>
      (surfaceColours c, lineColours c))
    (fun c c' e => colours_injective htet (congrArg Prod.fst e) (congrArg Prod.snd e)) _ _
    (fun p hp => ?_) fun c => ?_).symm)
  · obtain ⟨κ, ξ⟩ := p
    by_contra hne
    obtain ⟨hflag, hsite⟩ := mul_ne_zero_iff.1 hne
    simp only [flagWeight, siteWeight, finprod_eq_prod_of_fintype] at hflag hsite
    obtain ⟨⟨⟨-, hpairs⟩, hsheets⟩, -⟩ := by
      simpa only [mul_ne_zero_iff] using hflag
    obtain ⟨⟨hlv, -⟩, -⟩ := by simpa only [mul_ne_zero_iff] using hsite
    refine hp ?_
    obtain ⟨c, hc₁, hc₂⟩ := exists_colours_eq (hS := hS) h hline htet hstar κ ξ
      (fun l t => by
        have := prod_ne_zero_iff.1 hsheets l (mem_univ _)
        by_contra hne'
        exact this (if_neg fun hall => hne' (hall t)))
      (fun q => by
        have := prod_ne_zero_iff.1 hpairs q (mem_univ _)
        by_contra hne'
        exact this (if_neg hne'))
      (fun l l' hll => by
        by_contra hne'
        obtain ⟨z, hz₁, hz₂⟩ := hjoin l l' hll fun e => hne' (e ▸ rfl)
        exact prod_ne_zero_iff.1 hlv z (mem_univ _)
          (if_neg fun hall => hne' (hall l l' hz₁ hz₂)))
    exact ⟨c, by rw [← hc₁, ← hc₂]⟩
  · have hpair : ∀ q : InteriorPair (A.dualComplex 0 K sgn),
        surfaceColours c q.1.1 = surfaceColours c q.1.2.1 := fun q => by
      have key : ∀ u : SurfaceCell (A.dualComplex 0 K sgn), q.1.2.2 ⊆ u.cell →
          ∀ {e s : Finset (Fin N)}, chainCell {e, s} = q.1.2.2 → e.card = 2 →
          ({(surfaceEdge u).1.1, (surfaceEdge u).1.2} : Finset (Fin N)) = e := by
        intro u hu e s hes he
        obtain ⟨e', T, σ', hσ', he', hT, h4', heT, hTσ, hu', -⟩ := exists_surfaceChain K sgn A u
        rw [← hes, hu', chainCell_subset_chainCell] at hu
        rw [surfaceEdge_eq hσ' he' heT hTσ hu']
        have := hu (mem_insert_self _ _)
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h
        exacts [h.symm, by rw [h] at he; omega, by rw [h] at he; omega]
      obtain ⟨τ, hτ⟩ := q.2.2.2.2.1
      obtain ⟨d', hd, hdf, hsmall, hx⟩ := exists_chainCell K sgn A hτ
      obtain ⟨hmem, hle⟩ := dualCell_mem_subset K hdf
      have h2 : (dualCell d').card = 2 := by
        have := congrArg (fun z : Σ i, trivialRTLabel k i => (z.1 : ℕ)) hx
        simp only [stratum_fst A (card_pos.2 (K.isRelLowerSet_faces (hdf.2.1 _ hmem)).1)
          (hsmall _ hmem)] at this
        change (2 : ℕ) = _ at this
        have := hsmall _ hmem
        omega
      obtain ⟨s, hs⟩ := card_eq_one.1 (show (d'.erase (dualCell d')).card = 1 by
        rw [card_erase_of_mem hmem, ← card_chainCell, ← hd, q.2.1])
      have hes : chainCell {dualCell d', s} = q.1.2.2 := by
        rw [hd, ← hs, insert_erase hmem]
      exact congrArg (fun e => (c.1 e).1) (ordEdge_ext
        ((key _ q.2.2.1 hes h2).trans (key _ q.2.2.2.1 hes h2).symm))
    have hsheet := surfaceColours_eq_sheetColour h hline c
    have hexp := congrArg Units.val
      (prod_exponents (c := d.1) h (surfaceColours c) hpair hw existsUnique_lineFlag)
    simp only [Units.val_mul, Units.coe_prod] at hexp
    have hlv : ∀ z : GraphChoices.LineVertex (A.dualComplex 0 K sgn) M M' fi fo,
        ∀ e e' : LineCell (A.dualComplex 0 K sgn), z.1.1 ∈ e.cell → z.1.1 ∈ e'.cell →
          lineColours c e = lineColours c e' := fun z e e' he he' =>
      congrArg (triangleColour c) (lineTriangle_eq_of_mem z he he')
    simp only [flagWeight, siteWeight, finprod_eq_prod_of_fintype, prod_mul_distrib,
      prod_congr rfl fun q _ => if_pos (hpair q), Units.coe_prod]
    simp only [fun l => eq_true (hsheet l), fun z => eq_true (hlv z), if_true, prod_const_one,
      mul_one]
    rw [← hexp]
    ring

end DefectTQFT.Comparison
