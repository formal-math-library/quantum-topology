import Canon.DefectTQFT.TrivialRT.SphericalPoint
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.DualMarkings
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.Expansion
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.PointArcs
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.PointLinks
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Vertices

/-!
# The points of a dual

Every identification of the link of a point of a decorated dual with the sphere of its label that
belongs to a decoration sends the edge dual to a face of the tetrahedron to the point of that
face, as the sheets keep their slots; so the contraction there is the weight of the tetrahedron
in the coordinates at the four ends.

Everything here is a helper for the comparison of the Turaev–Viro theory with an orbifold.

## Main results

* `DefectTQFT.DualCells.exists_pointWeight_eq`: the edges and the contraction at a point.
-/

universe u v₁ u₁

open Finset CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFT.DualCells

open DatumSphere

/-- The flag of a tetrahedron alone. -/
theorem isTopFlag_point : IsTopFlag [univ] ∧
    dualOrientation (fun _ => 1) [(univ : Finset (Fin 4))] = 1 := by
  simp only [IsTopFlag, List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left',
    dualOrientation, flagSign, listingSign, flagList, sort_eq_filter]
  decide +kernel

/-- The edge of a slot at a point of the sphere of the datum. -/
theorem faceVertices_of_slot : ∀ i : Fin 4, ∀ j : Fin 3, ∀ e < 15,
    IsEdgeOf (oppositeFace i) e → edgeSlot (oppositeFace i) e = (j : ℕ) →
    faceVertices e = (slotEdge i j).image Fin.val := by
  unfold IsEdgeOf
  decide +kernel

/-- Only the identity keeps which slots of two faces are one edge. -/
theorem slot_rigidity : ∀ π : Fin 4 → Fin 4, (∀ i i', π i = π i' → i = i') →
    (∀ i i' j j', slotEdge (π i) j = slotEdge (π i') j' → slotEdge i j = slotEdge i' j') →
    π = id := by
  decide +kernel

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin n → kˣ} {φ : kˣ}

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The points of the sphere of the datum, by the faces. -/
theorem exists_pointEquiv (J : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1)
    (hJ : J = datumSphere S ψ φ) :
    ∃ P : Fin 4 ≃ LineCell J, ∀ i, (P i).cell = {oppositeFace i} ∧
      (P i).label = sphericalLine S ψ φ := by
  subst hJ
  have h₃ : ∀ i, oppositeFace i ∈ faces₃ := by unfold oppositeFace faces₃; decide
  choose P hP using fun i => DatumSphere.exists_lineCell (S := S) (ψ := ψ) (φ := φ) (h₃ i)
  refine ⟨Equiv.ofBijective P ⟨fun i i' h => ?_, fun p => ?_⟩, fun i =>
    ⟨hP i, (lineCell_eq S ψ φ _).1⟩⟩
  · exact oppositeFace_injective (singleton_injective ((hP i).symm.trans (h ▸ hP i')))
  · obtain ⟨-, f, hf, hpf⟩ := lineCell_eq S ψ φ p
    obtain ⟨i, rfl⟩ := exists_oppositeFace f hf
    exact ⟨i, LineCell.ext_cell ((hP i).trans hpf.symm)⟩

section Contraction

variable {K : StratifiedComplex (trivialRTLabel k) 0}
  {M M' : StratifiedComplex (trivialRTLabel k) 1}
  {fi fo : ℕ → ℕ} {μ : ObjectMarking M} {ν : ObjectMarking M'}

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- An entry at an end of an edge of a line with the labels of the datum. -/
theorem endEntry_eq (d : Decoration K fi fo μ ν) (x : ∀ i : Incidence K,
      Fin i.1.label.rank) (e : LineCell K) {v : ℕ} (hv : v ∈ e.cell)
    (hl : e.label = sphericalLine S ψ φ) (y : Fin e.label.rank) :
    d.1.endEntry x e v y = if y = x ⟨e, v, hv⟩ then 1 else 0 := by
  classical
  have hs : e.label.IsSymmetry (d.1.turn e v) := d.turn_isSymmetry _ _ hv
  unfold GraphChoices.endEntry GraphChoices.endIndex
  rw [dif_pos hv]
  by_cases hh : GraphChoices.IsHead e v
  · rw [if_pos hh, rotationEntry_eq hl hs]
  · rw [if_neg hh, rotationEntry_eq hl (hs.mul_left _)]
    exact if_congr eq_comm rfl rfl

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- The contraction at a point reads the element at the indices of the four ends. -/
theorem pointWeight_eq_element (d : Decoration K fi fo μ ν) (z : PointVertex K)
    (hl : ∀ p, (z.edgeEquiv (d.pointIso z) p).1.label = sphericalLine S ψ φ)
    (x : ∀ i : Incidence K, Fin i.1.label.rank) (y₀ : PointColouring z.1.2.sphere)
    (hy₀ : ∀ p, (y₀ p : ℕ) =
      x ⟨(z.edgeEquiv (d.pointIso z) p).1, z.1.1, (z.edgeEquiv (d.pointIso z) p).2⟩) :
    d.1.pointWeight x z = z.1.2.element (K.orient {z.1.1}) y₀ := by
  classical
  have := Fintype.ofFinite (LineCell z.1.2.sphere)
  set E := z.edgeEquiv (d.pointIso z)
  have hend : ∀ (p : LineCell z.1.2.sphere) (y : Fin p.label.rank),
      d.1.endEntry x (E p).1 z.1.1 y = if y = y₀ p then 1 else 0 := fun p y => by
    have hrank : (E p).1.label = p.label := by
      obtain ⟨-, -, -, -, -, -, -, h, -⟩ := z.edgeEquiv_spec (d.pointIso z) p
      exact h
    refine (endEntry_eq d x (E p).1 (E p).2 (hl p)
      (Fin.cast (congrArg LineMultimodule.rank hrank.symm) y)).trans (if_congr ?_ rfl rfl)
    simp [Fin.ext_iff, hy₀, E]
  rw [d.1.pointWeight_eq_sum x z E (z.mapsTo_edgeEquiv (d.pointIso z)) fun e he p q hp hq =>
    (existsUnique_mapsTo z (d.pointIso z) e he).unique hp hq]
  rw [sum_eq_single y₀ (fun y _ hy => by
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hy
      rw [prod_eq_zero (mem_univ p) ((hend p _).trans (if_neg hp)), mul_zero])
    (by simp), prod_eq_one fun p _ => (hend p _).trans (if_pos rfl), mul_one]

end Contraction

variable {N : ℕ} {K : PreAbstractSimplicialComplex (Fin N)} {sgn : Finset (Fin N) → ℤˣ}
  {A : OrbifoldLabels (trivialRTData k)}

/-- **The contraction at a point.** -/
theorem exists_pointWeight_eq (hline : (A.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ)
    (hpos : IsSphericalPointLabel S hS ψ φ 1 A.pos)
    (hneg : IsSphericalPointLabel S hS ψ φ (-1) A.neg)
    {M M' : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ} {μ : ObjectMarking M}
    {ν : ObjectMarking M'} (d : Decoration (A.dualComplex 0 K sgn) fi fo μ ν)
    (z : PointVertex (A.dualComplex 0 K sgn)) :
    ∃ (σ : Finset (Fin N)) (h4 : σ.card = 4), σ ∈ K.faces ∧ z.1.1 = barycentreNumber σ ∧
      ∃ E : Fin 4 ≃ {e : LineCell (A.dualComplex 0 K sgn) // z.1.1 ∈ e.cell},
        (∀ i, (E i).1.cell = chainCell {σ.erase (σ.orderEmbOfFin h4 i), σ}) ∧
        ∀ x, d.1.pointWeight x z = ∑ s, sphericalPointWeight S hS (sgn σ) s *
          ∏ i, Diagonal.siteKernel S ψ φ (E i).1 z.1.1
            (GraphChoices.endIndex x (E i).1 z.1.1) (s i) := by
  classical
  -- the tetrahedron of the point
  obtain ⟨c, hzc, hc, hsmall, hx⟩ := exists_chainCell K sgn A z.2
  obtain ⟨σ, rfl⟩ : ∃ σ, c = {σ} := card_eq_one.1 (by
    rw [← card_chainCell, ← hzc, card_singleton])
  have hσ : σ ∈ K.faces := hc.2.1 σ (mem_singleton_self σ)
  rw [dualCell_eq K hc (mem_singleton_self σ) (by simp)] at hx
  have h4 : σ.card = 4 := by
    have := congrArg (fun z => (z.1 : ℕ)) hx
    simp only [stratum_fst A (card_pos.2 (K.isRelLowerSet_faces hσ).1)
      (hsmall σ (mem_singleton_self σ))] at this
    change (0 : ℕ) = _ at this
    have := hsmall σ (mem_singleton_self σ)
    omega
  have hv : z.1.1 = barycentreNumber σ := by
    rw [chainCell, image_singleton] at hzc
    exact singleton_injective hzc
  have hor : (A.dualComplex 0 K sgn).orient {z.1.1} = sgn σ := by
    have h := (label_and_orient_of_isTopFlag (A := A) (sgn := sgn) hσ h4 isTopFlag_point.1).2
    rw [isTopFlag_point.2, mul_one] at h
    rw [← h, hv]
    congr 1
    simp [chainCell, image_orderEmbOfFin_univ σ h4]
  have hlab : IsSphericalPointLabel S hS ψ φ (sgn σ) z.1.2 := by
    rw [h4, show A.stratum 4 (sgn σ) = ⟨0, if sgn σ = 1 then A.pos else A.neg⟩ from rfl] at hx
    have h' : z.1.2 = if sgn σ = 1 then A.pos else A.neg := eq_of_heq (Sigma.ext_iff.1 hx).2
    rw [h']
    rcases Int.units_eq_one_or (sgn σ) with h | h <;> simp only [h]
    · exact hpos
    · rw [if_neg (by decide)]; exact hneg
  obtain ⟨hsph, hmark, -, helt⟩ := hlab
  obtain ⟨P, hP⟩ := exists_pointEquiv z.1.2.sphere hsph
  set E' := z.edgeEquiv (d.pointIso z)
  set E : Fin 4 ≃ {e : LineCell (A.dualComplex 0 K sgn) // z.1.1 ∈ e.cell} := P.trans E'
  set ι := σ.orderEmbOfFin h4
  have hσi : univ.image ι = σ := image_orderEmbOfFin_univ σ h4
  -- the face of each edge
  have hface : ∀ i, ∃ j : Fin 4, (E i).1.cell = chainCell {(univ.erase j).image ι, σ} := fun i => by
    obtain ⟨T, σ', -, hT, hσ', hsub, hl, -⟩ := exists_lineChain K sgn A (E i).1
    have h := (E i).2
    rw [hl, hv, barycentreNumber_mem_chainCell, mem_insert, mem_singleton] at h
    obtain rfl : σ = σ' := h.resolve_left fun h => by rw [← h, h4] at hT; omega
    obtain ⟨j, rfl, -⟩ := exists_face hT h4 hsub
    exact ⟨j, hl⟩
  choose π hπ using hface
  have hπinj : ∀ i i', π i = π i' → i = i' := fun i i' h =>
    E.injective (Subtype.ext (LineCell.ext_cell ((hπ i).trans (h ▸ (hπ i').symm))))
  have hfaceCard : ∀ j : Fin 4, ((univ.erase j).image ι).card = 3 := fun j => by
    rw [card_image_of_injective _ ι.injective, card_erase_of_mem (mem_univ j)]
    rfl
  have hsub : ∀ j : Fin 4, (univ.erase j).image ι ⊆ σ := fun j =>
    (image_subset_image (erase_subset _ _)).trans hσi.subset
  have hlineE : ∀ i, (E i).1.label = sphericalLine S ψ φ := fun i => by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := z.edgeEquiv_spec (d.pointIso z) (P i)
    exact h.trans (hP i).2
  have hsymm : ∀ i, (E i).1.label.IsSymmetry (d.1.turn (E i).1 z.1.1) := fun i =>
    d.turn_isSymmetry _ _ (E i).2
  -- a slot goes to the edge of that slot
  have hslot : ∀ i j, ∃ e, faceVertices e = (slotEdge i j).image Fin.val ∧
      ∀ y : ((A.dualComplex 0 K sgn).link z.1.1).Space,
        ((A.dualComplex 0 K sgn).link z.1.1).support y.1 =
            {barycentreNumber ((slotEdge (π i) j).image ι)} →
          e ∈ edges₆ ∧ ((d.pointIso z).toHomeomorph y).1 e ≠ 0 ∧
            ∀ e' ∈ edges₆, ((d.pointIso z).toHomeomorph y).1 e' ≠ 0 → e' = e := fun i j => by
    obtain ⟨j', hT, hE⟩ := exists_face (hfaceCard (π i)) h4 (hsub (π i))
    obtain rfl : π i = j' := by
      have he := image_injective ι.injective hT
      by_contra hne
      exact notMem_erase (π i) univ (he ▸ mem_erase.2 ⟨hne, mem_univ _⟩)
    set U := (slotEdge (π i) j).image ι
    set T := (univ.erase (π i)).image ι
    have hU : U.card = 2 := by
      rw [card_image_of_injective _ ι.injective]; exact (slotEdge_spec _ _).1
    have hUT : U ⊆ T := image_subset_image (slotEdge_spec _ _).2.1.subset
    obtain ⟨t, ht⟩ := exists_surfaceCell (sgn := sgn) A hσ hU (hfaceCard _) h4 hUT (hsub _)
    have hle : (E i).1.cell ⊆ t.cell := by
      rw [ht, hπ i, chainCell_subset_chainCell]; exact subset_insert _ _
    have hnum : ((d.marking (E i).1).number ⟨t, hle⟩ : ℕ) = j :=
      number_eq (hfaceCard (π i)) h4 (hπ i) (hsub _) hline _ j ⟨t, hle⟩
        (ht.trans (by rw [hE j]))
    obtain ⟨t₀, u, hcell, hmap, hgerm⟩ := z.exists_sheet (d.pointIso z) (P i) ⟨t, hle⟩
    have hslot := d.turn_point z _ _ ⟨t, hle⟩ t₀ hcell hmap hgerm
    rw [rotation_eq (hlineE i) (hsymm i), hnum] at hslot
    have hne : ∀ {s s' : Finset (Fin N)}, s.card ≠ s'.card →
        barycentreNumber s ≠ barycentreNumber s' := fun h h' =>
      h (congrArg Finset.card (barycentreNumber_inj.1 h'))
    have hu : u = barycentreNumber T := by
      have h : u ∈ (E i).1.cell ∧ barycentreNumber T ∈ (E i).1.cell := by
        refine ⟨?_, hπ i ▸ barycentreNumber_mem_chainCell.2 (mem_insert_self _ _)⟩
        change u ∈ (z.edgeEquiv (d.pointIso z) (P i)).1.cell
        rw [hcell]; simp
      have h2 := h.2
      change _ ∈ (z.edgeEquiv (d.pointIso z) (P i)).1.cell at h2
      rw [hcell, mem_insert, mem_singleton] at h2
      exact (h2.resolve_left (hv ▸ hne (by rw [hfaceCard, h4]; decide))).symm
    subst hu
    have hz2 : z.1.1 ∉ ({barycentreNumber T, barycentreNumber U} : Finset ℕ) := by
      simp [hv, (hne (s := σ) (s' := T) (by rw [hfaceCard, h4]; decide)),
        (hne (s := σ) (s' := U) (by rw [hU, h4]; decide))]
    have hcells : insert z.1.1 ({barycentreNumber T, barycentreNumber U} : Finset ℕ) = t.cell := by
      rw [ht, hv, chainCell, image_insert, image_insert, image_singleton]
      ext; simp; tauto
    have hlink : ∀ s, s.Nonempty → z.1.1 ∉ s →
        ((A.dualComplex 0 K sgn).link z.1.1).label s =
          (A.dualComplex 0 K sgn).label (insert z.1.1 s) := fun s hs hzs =>
      if_neg (not_or.2 ⟨hzs, hs.ne_empty⟩)
    have h₂ := (hlink _ (insert_nonempty _ _) hz2).trans (hcells.symm ▸ t.label_eq)
    have hb : ((A.dualComplex 0 K sgn).link z.1.1).label {barycentreNumber U} =
        some ⟨2, A.label 1⟩ := by
      rw [hlink _ (singleton_nonempty _) (by simp only [mem_insert, mem_singleton] at hz2 ⊢; tauto),
        hv, show insert (barycentreNumber σ) {barycentreNumber U} = chainCell ({σ, U} : Finset _)
          by rw [chainCell, image_insert, image_singleton]]
      have hUσ : U ⊆ σ := hUT.trans (hsub _)
      have hchain : ({σ, U} : Finset (Finset (Fin N))) ∈ (barycentricSubdivision K).faces :=
        mem_subdivision hσ (insert_nonempty _ _) (by
          intro a ha b hb hab
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          exacts [absurd rfl hab, Or.inr hUσ, Or.inl hUσ, absurd rfl hab]) (by
          simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
          exact ⟨⟨subset_rfl, card_pos.1 (by omega)⟩, hUσ, card_pos.1 (by omega)⟩)
      rw [label_chainCell K sgn A hchain (by simp [h4, hU]),
        dualCell_eq K hchain (a := U) (by simp) (by simp [hUσ]), hU]
      rfl
    have hf : oppositeFace i ∈ faces₃ :=
      (show ∀ i, oppositeFace i ∈ faces₃ by unfold oppositeFace faces₃; decide) i
    rw [(hP i).1] at hmap
    obtain ⟨e, he, hg, huniq⟩ := exists_edge_of_arc z.1.2 hsph (d.pointIso z)
      (hne (by rw [hU, hfaceCard]; decide)) h₂ hb hf hmap
    have ht0 : t₀.1.cell = {oppositeFace i, e} := by
      have herase : t.cell.erase z.1.1 = {barycentreNumber T, barycentreNumber U} := by
        rw [← hcells, erase_insert hz2]
      rw [herase] at hgerm
      refine (StratifiedComplex.Iso.GermMapsTo.unique ?_ ?_ (by simp) hgerm hg)
      · exact StratifiedComplex.mem_faces.2 (Option.isSome_iff_exists.2 ⟨_, h₂⟩)
      · exact card_pair (hne (by rw [hfaceCard, hU]; decide))
    have he15 : e < 15 := by
      have := he.1.2 e (by simp)
      omega
    have hef : e ≠ oppositeFace i := fun h => by
      have h3 : ∀ f ∈ faces₃, (faceVertices f).card = 3 := by unfold faces₃; decide +kernel
      have := he.2
      rw [h, h3 _ hf] at this
      omega
    rw [hmark (P i) t₀ (oppositeFace i) (by rw [(hP i).1]; simp) e (by rw [ht0]; simp) hef]
      at hslot
    exact ⟨e, faceVertices_of_slot i j e he15 he hslot.symm, huniq⟩
  have hπid : π = id := slot_rigidity π hπinj fun i i' j j' h => by
    obtain ⟨e, he, hy⟩ := hslot i j
    obtain ⟨e', he', hy'⟩ := hslot i' j'
    rw [← h] at hy'
    have hbne : z.1.1 ∉ ({barycentreNumber ((slotEdge (π i) j).image ι)} : Finset ℕ) := by
      rw [hv, mem_singleton, barycentreNumber_inj]
      intro hh
      have := congrArg Finset.card hh
      rw [h4, card_image_of_injective _ ι.injective, (slotEdge_spec _ _).1] at this
      omega
    obtain ⟨y, hys⟩ := StratifiedComplex.exists_support_eq (P := (A.dualComplex 0 K sgn).link z.1.1)
      (s := {barycentreNumber ((slotEdge (π i) j).image ι)}) (by
        refine StratifiedComplex.mem_faces_link.2 ⟨hbne, singleton_nonempty _, ?_⟩
        obtain ⟨t, ht⟩ := exists_surfaceCell (sgn := sgn) A hσ
          (e := (slotEdge (π i) j).image ι) (T := (univ.erase (π i)).image ι)
          (by rw [card_image_of_injective _ ι.injective]; exact (slotEdge_spec _ _).1) (hfaceCard _)
          h4 (image_subset_image (slotEdge_spec _ _).2.1.subset) (hsub _)
        refine StratifiedComplex.mem_faces.2 ((A.dualComplex 0 K sgn).isSome_of_subset
          (Option.isSome_iff_exists.2 ⟨_, t.label_eq⟩) ?_ (insert_nonempty _ _))
        rw [ht, hv, chainCell, image_insert, image_insert, image_singleton]
        intro a ha
        simp only [mem_insert, mem_singleton] at ha ⊢
        tauto)
    obtain ⟨he6, hne0, -⟩ := hy y hys
    obtain ⟨-, -, huniq⟩ := hy' y hys
    rw [huniq e he6 hne0, he'] at he
    exact (image_injective Fin.val_injective he).symm
  refine ⟨σ, h4, hσ, hv, E, fun i => ?_, fun x => ?_⟩
  · rw [hπ i, hπid, id, image_erase ι.injective, hσi]
  -- the contraction
  have := Fintype.ofFinite (LineCell z.1.2.sphere)
  have hrank : ∀ p : LineCell z.1.2.sphere, (E' p).1.label = p.label := fun p => by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := z.edgeEquiv_spec (d.pointIso z) p
    exact h
  have hpline : ∀ p : LineCell z.1.2.sphere, p.label = sphericalLine S ψ φ := fun p => by
    obtain ⟨i, rfl⟩ := P.surjective p
    exact (hP i).2
  let y₀ : PointColouring z.1.2.sphere := fun p =>
    Fin.cast (congrArg LineMultimodule.rank (hrank p)) (x ⟨(E' p).1, z.1.1, (E' p).2⟩)
  rw [pointWeight_eq_element d z (fun p => (hrank p).trans (hpline p)) x y₀ fun p => rfl, hor,
    helt y₀]
  refine sum_congr rfl fun s _ => congrArg _ ?_
  have : Fintype {q : Fin 4 × LineCell z.1.2.sphere // q.2.cell = {oppositeFace q.1}} :=
    Fintype.ofFinite _
  rw [finprod_eq_prod_of_fintype]
  let g : Fin 4 ≃ {q : Fin 4 × LineCell z.1.2.sphere // q.2.cell = {oppositeFace q.1}} :=
    { toFun := fun i => ⟨(i, P i), (hP i).1⟩
      invFun := fun q => q.1.1
      left_inv := fun i => rfl
      right_inv := fun ⟨⟨i, p⟩, hp⟩ =>
        Subtype.ext (Prod.ext rfl (LineCell.ext_cell ((hP i).1.trans hp.symm))) }
  rw [← g.prod_comp]
  refine prod_congr rfl fun i _ => ?_
  have hidx : GraphChoices.endIndex x (E i).1 z.1.1 = (y₀ (P i) : ℕ) := by
    unfold GraphChoices.endIndex
    rw [dif_pos (E i).2]
    rfl
  have hhead := z.isHead_iff (d.pointIso z) (P i)
  rw [hor] at hhead
  unfold Diagonal.siteKernel
  rw [hidx]
  by_cases hem : IsEmitting (sgn σ) (P i)
  · rw [if_pos (show IsEmitting (sgn σ) (g i).1.2 from hem),
      if_neg (show ¬ GraphChoices.IsHead (E i).1 z.1.1 from fun h => hhead.1 h hem)]
    rfl
  · rw [if_neg (show ¬ IsEmitting (sgn σ) (g i).1.2 from hem),
      if_pos (show GraphChoices.IsHead (E i).1 z.1.1 from hhead.2 hem)]
    rfl

end DefectTQFT.DualCells
