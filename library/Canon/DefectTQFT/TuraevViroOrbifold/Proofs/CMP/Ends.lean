import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Colours
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Filling
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.GaugeLaws

/-!
# The kernels at the ends of a decorated dual

Over each edge of the dual of an end there is one triangle of a surface of the dual of the
complex, of the colour of the edge, and over each point one edge of a line, which points into the
end exactly if the triangle of the point has the induced sign.  So the factors of an end in the
state sum are a kernel of the comparison: for a triangulated bordism the incoming and the outgoing
one.

Everything here is a helper for the comparison of the orbifold with the Turaev–Viro theory.

## Main results

* `DefectTQFT.Comparison.finprod_endFlag`, `DefectTQFT.Comparison.finprod_endIncidence`: the
  factors of an end of the dual of any complex.
* `DefectTQFT.Comparison.endKernels_in`, `DefectTQFT.Comparison.endKernels_out`.
-/

open CategoryTheory MonoidalCategory Finset PreAbstractSimplicialComplex

noncomputable section

universe u v₁ u₁

namespace DefectTQFT.Comparison

open Diagonal DualCells

/-- The orientation of an edge of a line by the position that its triangle omits. -/
theorem dualOrientation_line :
    ∀ i : Fin 4, dualOrientation (fun _ => 1) [univ.erase i, univ] = -(-1) ^ (i : ℕ) := by
  simp only [dualOrientation, flagSign, listingSign, flagList, sort_eq_filter]
  decide +kernel

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin n → kˣ} {φ : kˣ}
  {A : OrbifoldLabels (_root_.trivialRTData k)}
  {N m : ℕ} {K : PreAbstractSimplicialComplex (Fin N)} {sgn : Finset (Fin N) → ℤˣ}
  {L : PreAbstractSimplicialComplex (Fin m)} {s₀ : Finset (Fin m) → ℤˣ}
  {f : Fin m → Fin N} (hf : StrictMono f)
  (hmem : ∀ r ∈ L.faces, r.image f ∈ K.faces) {fo : ℕ → ℕ}
  (hfo : ∀ v ∈ (A.dualComplex 1 L s₀).vertices,
    fo v = barycentreNumber ((vertexSetOf m v).image f)) {η : ℤˣ}
  (hside : ∀ r ∈ L.faces, r.card = 3 → ∃ σ ∈ K.faces, ∃ h4 : σ.card = 4,
    (∀ ρ ∈ K.faces, ρ.card = 4 → (r.image f ⊆ ρ ↔ ρ = σ)) ∧
      ∀ i : Fin 4, σ.erase (σ.orderEmbOfFin h4 i) = r.image f →
        sgn σ * (-1) ^ (i : ℕ) = η * s₀ r)
  {c : Colouring k (simples hS) K fun _ => (univ : Finset (Fin n))}
  {c₀ : Colouring k (simples hS) L fun _ => (univ : Finset (Fin n))} (hc : Restricts f c c₀)

include hfo in
/-- The map to the complex sends the barycentres of a chain to those of its image. -/
theorem image_chainCell_end {u : Finset ℕ} (hu : u ∈ (A.dualComplex 1 L s₀).faces)
    {d : Finset (Finset (Fin m))} (hd : u = chainCell d) :
    u.image fo = chainCell (d.image (Finset.image f)) := by
  rw [image_congr fun v hv => hfo v (StratifiedComplex.mem_vertices_of_mem hu hv), hd, chainCell,
    chainCell, image_image, image_image]
  exact image_congr fun e _ => by simp [vertexSetOf_barycentreNumber]

include hf hmem hfo hside hc in
/-- Over an edge of the dual of an end lies one triangle of a surface, of the same colour. -/
theorem existsUnique_surfaceCell_end (s : SurfaceCell (A.dualComplex 1 L s₀)) :
    ∃ (t' : SurfaceCell (A.dualComplex 0 K sgn)) (e₀ : L.OrdEdge),
      (∀ t'' : SurfaceCell (A.dualComplex 0 K sgn),
        s.cell.image fo ⊆ t''.cell ↔ t'' = t') ∧
      (∀ e₁ : L.OrdEdge, dualCell (chainOf m s.cell) = {e₁.1.1, e₁.1.2} ↔ e₁ = e₀) ∧
      surfaceColours c t' = (c₀.1 e₀).1 := by
  obtain ⟨a, T, hT, ha, h3, haT, hs, -⟩ := exists_objectSurfaceChain s
  obtain ⟨σ, hσK, h4, hσ, -⟩ := hside T hT h3
  have hca : (a.image f).card = 2 := by rw [card_image_of_injective _ hf.injective, ha]
  have hcT : (T.image f).card = 3 := by rw [card_image_of_injective _ hf.injective, h3]
  have hTσ : T.image f ⊆ σ := (hσ σ hσK h4).2 rfl
  obtain ⟨t', ht'⟩ := exists_surfaceCell (sgn := sgn) A hσK hca hcT h4 (image_subset_image haT) hTσ
  have himg : s.cell.image fo = chainCell {a.image f, T.image f} := by
    rw [image_chainCell_end hfo (SurfaceCell.mem_faces s) hs, image_insert, image_singleton]
  obtain ⟨e₀, he₀⟩ := exists_ordEdge ha
    ((L.isRelLowerSet_faces hT).2 haT (card_pos.1 (by omega)))
  have hdual : dualCell (chainOf m s.cell) = {e₀.1.1, e₀.1.2} := by
    rw [hs, chainOf_chainCell, he₀]
    refine dualCell_eq L (mem_subdivision hT (insert_nonempty _ _) ?_ ?_) (mem_insert_self _ _)
      (by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
          exact ⟨subset_rfl, haT⟩)
    · intro x hx y hy _
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [Or.inl subset_rfl, Or.inl haT, Or.inr haT, Or.inl subset_rfl]
    · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨haT, card_pos.1 (by omega)⟩, subset_rfl, card_pos.1 (by omega)⟩
  refine ⟨t', e₀, fun t'' => ⟨fun h => ?_, fun h => ?_⟩,
    fun e₁ => ⟨fun h => ordEdge_ext (h.symm.trans hdual), fun h => h ▸ hdual⟩, ?_⟩
  · obtain ⟨e', T', σ', hσ', he', hT', h4', -, hTσ', hcell, -⟩ :=
      exists_surfaceChain _ sgn A t''
    rw [himg, hcell, chainCell_subset_chainCell] at h
    obtain rfl : T' = T.image f := by
      rcases (by simpa using h (mem_insert_of_mem (mem_singleton_self _))) with h | h | h
      exacts [by rw [h, he'] at hcT; omega, h.symm, by rw [h, h4'] at hcT; omega]
    obtain rfl : e' = a.image f := by
      rcases (by simpa using h (mem_insert_self _ _)) with h | h | h
      exacts [h.symm, by rw [h, hT'] at hca; omega, by rw [h, h4'] at hca; omega]
    obtain rfl : σ' = σ := (hσ σ' hσ' h4').1 hTσ'
    exact SurfaceCell.ext_cell (hcell.trans ht'.symm)
  · rw [h, himg, ht', chainCell_subset_chainCell]
    exact insert_subset_insert _ (by simp)
  · have himage : a.image f = {f e₀.1.1, f e₀.1.2} := by simp [← he₀, image_insert]
    let E : K.OrdEdge := ⟨(f e₀.1.1, f e₀.1.2), hf e₀.2.1,
      himage ▸ hmem _ ((L.isRelLowerSet_faces hT).2 haT (card_pos.1 (by omega)))⟩
    have hE : surfaceEdge t' = E :=
      ordEdge_ext ((surfaceEdge_eq hσK hca (image_subset_image haT) hTσ ht').trans himage)
    rw [surfaceColours, hE]
    exact hc.1 e₀ E rfl

include hf hmem hfo hside hc in
/-- Over a point of the dual of an end lies one end of an edge of a line; it is the head exactly
if the triangle of the point has the induced sign. -/
theorem existsUnique_incidence_end (p : LineCell (A.dualComplex 1 L s₀)) :
    ∃ (i : Incidence (A.dualComplex 0 K sgn)) (T : L.OrdTriangle),
      (∀ i' : Incidence (A.dualComplex 0 K sgn), p.cell.image fo = {i'.2.1} ↔ i' = i) ∧
      (∀ T₁ : L.OrdTriangle,
        p.cell = chainCell {{T₁.1.1, T₁.1.2.1, T₁.1.2.2}} ↔ T₁ = T) ∧
      lineColours c i.1 = triangleColour c₀ T ∧
      (GraphChoices.IsHead i.1 i.2.1 ↔ η * s₀ {T.1.1, T.1.2.1, T.1.2.2} = 1) := by
  obtain ⟨T, hT, h3, hp, -⟩ := exists_objectLineChain p
  obtain ⟨t₀, ht₀⟩ := exists_ordTriangle h3 hT
  obtain ⟨σ, hσK, h4, hσ, hsign⟩ := hside T hT h3
  have hcT : (T.image f).card = 3 := by rw [card_image_of_injective _ hf.injective, h3]
  have hTσ : T.image f ⊆ σ := (hσ σ hσK h4).2 rfl
  obtain ⟨l, hl⟩ := exists_lineCell (sgn := sgn) A hσK hcT h4 hTσ
  have hv : barycentreNumber (T.image f) ∈ l.cell := by
    rw [hl]
    exact barycentreNumber_mem_chainCell.2 (mem_insert_self _ _)
  have himg : p.cell.image fo = {barycentreNumber (T.image f)} := by
    rw [image_chainCell_end hfo (LineCell.mem_faces p) hp, image_singleton]
    exact image_singleton _ _
  refine ⟨⟨l, _, hv⟩, t₀, fun ⟨l', v', hv'⟩ => ⟨fun h => ?_, fun h => h ▸ himg⟩,
    fun T₁ => ⟨fun h => ordTriangle_ext ((singleton_injective
      (chainCell_injective (h.symm.trans hp))).trans ht₀.symm), fun h => ?_⟩, ?_, ?_⟩
  · obtain rfl : v' = barycentreNumber (T.image f) := singleton_injective (h.symm.trans himg)
    obtain ⟨T', σ', hσ', hT', h4', hTσ', hcell, -⟩ := exists_lineChain _ sgn A l'
    rw [hcell] at hv'
    obtain rfl : T' = T.image f := by
      rcases mem_insert.1 (barycentreNumber_mem_chainCell.1 hv') with h | h
      · exact h.symm
      · rw [mem_singleton.1 h, h4'] at hcT
        omega
    obtain rfl : σ' = σ := (hσ σ' hσ' h4').1 hTσ'
    obtain rfl : l' = l := LineCell.ext_cell (hcell.trans hl.symm)
    rfl
  · rw [h, ht₀, hp]
  · have himage : T.image f = {f t₀.1.1, f t₀.1.2.1, f t₀.1.2.2} := by
      simp [← ht₀, image_insert]
    let E : K.OrdTriangle :=
      ⟨(f t₀.1.1, f t₀.1.2.1, f t₀.1.2.2), hf t₀.2.1, hf t₀.2.2.1, himage ▸ hmem _ hT⟩
    have hE : lineTriangle l = E :=
      ordTriangle_ext ((lineTriangle_eq hσK hcT hTσ hl).trans himage)
    have key : ∀ {x y : TriangleColour k S}, x.1 = y.1 → (x.2 : ℕ) = y.2 → x = y := by
      rintro ⟨a, i⟩ ⟨b, j⟩ rfl h
      exact congrArg (Sigma.mk a) (Fin.ext h)
    rw [lineColours, hE]
    exact key (Prod.ext (hc.1 t₀.edge0 E.edge0 rfl)
      (Prod.ext (hc.1 t₀.edge1 E.edge1 rfl) (hc.1 t₀.edge2 E.edge2 rfl))) (hc.2 t₀ E rfl)
  · obtain ⟨i, hTi, -⟩ := exists_face hcT h4 hTσ
    have hσi := image_orderEmbOfFin_univ σ h4
    have hcell : l.cell = chainCell
        ([univ.erase i, univ].map (Finset.image (σ.orderEmbOfFin h4))).toFinset := by
      rw [hl, hTi]
      simp [hσi]
    have hori : (A.dualComplex 0 K sgn).orient l.cell = -(η * s₀ T) := by
      refine ((congrArg _ hcell).trans (label_and_orient_of_isTopFlag (A := A) (sgn := sgn)
        hσK h4 (isTopFlag_line i)).2).trans ?_
      rw [dualOrientation_line, mul_neg,
        ← hsign i (by rw [hTi, image_erase (RelEmbedding.injective _), hσi])]
    have hnot : ¬ ∀ w ∈ l.cell, w ≤ barycentreNumber (T.image f) := fun h => by
      refine (h (barycentreNumber σ) ?_).not_gt (barycentreNumber_lt_of_ssubset
        (hTσ.ssubset_of_ne fun e => ?_))
      · rw [hl]
        exact barycentreNumber_mem_chainCell.2 (by simp)
      · rw [e, h4] at hcT
        omega
    rw [ht₀]
    constructor
    · rintro ⟨-, hiff⟩
      rcases Int.units_eq_one_or (η * s₀ T) with h | h
      · exact h
      · exact absurd (hiff.2 (hori.trans (by rw [h, neg_neg]))) hnot
    · intro h
      refine ⟨hv, iff_of_false hnot fun h' => ?_⟩
      have h'' := hori.symm.trans h'
      rw [h] at h''
      exact absurd h'' (by decide)

section

include hf hmem hfo hside hc

/-- The factors at the edges of an end. -/
theorem finprod_endFlag (g : SurfaceCell (A.dualComplex 1 L s₀) → Fin n → k) :
    ∏ᶠ q : EndFlag (A.dualComplex 0 K sgn) fo (A.dualComplex 1 L s₀),
        g q.1.1 (surfaceColours c q.1.2) =
      ∏ᶠ q : {q : SurfaceCell (A.dualComplex 1 L s₀) × L.OrdEdge //
          dualCell (chainOf m q.1.cell) = {q.2.1.1, q.2.1.2}}, g q.1.1 (c₀.1 q.1.2).1 := by
  choose F G hF hG hcol using existsUnique_surfaceCell_end hf hmem hfo hside hc
  refine (finprod_eq_of_bijective
    (fun s => (⟨(s, F s), (hF s _).2 rfl⟩ : EndFlag (A.dualComplex 0 K sgn) fo
      (A.dualComplex 1 L s₀)))
    ⟨fun _ _ h => congrArg (fun q => q.1.1) h, fun ⟨⟨s, t''⟩, h⟩ =>
      ⟨s, Subtype.ext (Prod.ext rfl ((hF s t'').1 h).symm)⟩⟩ fun s => rfl).symm.trans ?_
  exact finprod_eq_of_bijective
    (fun s => (⟨(s, G s), (hG s _).2 rfl⟩ : {q : SurfaceCell (A.dualComplex 1 L s₀) × L.OrdEdge //
      dualCell (chainOf m q.1.cell) = {q.2.1.1, q.2.1.2}}))
    ⟨fun _ _ h => congrArg (fun q => q.1.1) h, fun ⟨⟨s, e⟩, h⟩ =>
      ⟨s, Subtype.ext (Prod.ext rfl ((hG s e).1 h).symm)⟩⟩ fun s => congrArg (g s) (hcol s)

open Classical in
/-- The factors at the points of an end. -/
theorem finprod_endIncidence (x : LineCell (A.dualComplex 1 L s₀) → ℕ) :
    ∏ᶠ q : EndIncidence (A.dualComplex 0 K sgn) fo (A.dualComplex 1 L s₀),
        edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (x q.1.1) (lineColours c q.1.2.1) =
      ∏ᶠ q : {q : LineCell (A.dualComplex 1 L s₀) × L.OrdTriangle //
          q.1.cell = chainCell {{q.2.1.1, q.2.1.2.1, q.2.1.2.2}}},
        if η * s₀ {q.1.2.1.1, q.1.2.1.2.1, q.1.2.1.2.2} = 1 then
          lineCoord ψ φ S (x q.1.1) (triangleColour c₀ q.1.2)
        else lineVec ψ φ S (x q.1.1) (triangleColour c₀ q.1.2) := by
  choose F G hF hG hcol hhead using existsUnique_incidence_end hf hmem hfo hside hc
  refine (finprod_eq_of_bijective
    (fun p => (⟨(p, F p), (hF p _).2 rfl⟩ : EndIncidence (A.dualComplex 0 K sgn) fo
      (A.dualComplex 1 L s₀)))
    ⟨fun _ _ h => congrArg (fun q => q.1.1) h, fun ⟨⟨p, i⟩, h⟩ =>
      ⟨p, Subtype.ext (Prod.ext rfl ((hF p i).1 h).symm)⟩⟩ fun p => rfl).symm.trans ?_
  refine finprod_eq_of_bijective
    (fun p => (⟨(p, G p), (hG p _).2 rfl⟩ : {q : LineCell (A.dualComplex 1 L s₀) × L.OrdTriangle //
      q.1.cell = chainCell {{q.2.1.1, q.2.1.2.1, q.2.1.2.2}}}))
    ⟨fun _ _ h => congrArg (fun q => q.1.1) h, fun ⟨⟨p, e⟩, h⟩ =>
      ⟨p, Subtype.ext (Prod.ext rfl ((hG p e).1 h).symm)⟩⟩ fun p => ?_
  unfold edgeKernel
  rw [hcol p]
  exact if_congr (hhead p) rfl rfl

end

section

variable {X Y Z : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

omit hf hmem hfo hside hc

/-- The hypothesis on the tetrahedra at an end of a triangulated bordism. -/
theorem exists_end_tetrahedron (t : BordismTriangulation W τ₁ τ₂) {τ : OrderedTriangulation Z}
    {f : Fin τ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices} {η : ℤˣ}
    (hside : ∀ r : τ.toTriangulation.Simplex 2, ∃ σ : t.toTriangulation.Simplex 3,
      (∀ ρ : t.toTriangulation.Simplex 3, r.1.image f ⊆ ρ.1 ↔ ρ = σ) ∧
        ∀ i : Fin 4, σ.1.erase (σ.vertex i) = r.1.image f →
          t.sign σ * (-1) ^ (i : ℕ) = η * τ.sign r) :
    ∀ r ∈ τ.toTriangulation.complex.toPreAbstractSimplicialComplex.faces, r.card = 3 →
      ∃ σ ∈ t.toTriangulation.complex.toPreAbstractSimplicialComplex.faces, ∃ h4 : σ.card = 4,
        (∀ ρ ∈ t.toTriangulation.complex.toPreAbstractSimplicialComplex.faces, ρ.card = 4 →
          (r.image f ⊆ ρ ↔ ρ = σ)) ∧
        ∀ i : Fin 4, σ.erase (σ.orderEmbOfFin h4 i) = r.image f →
          extendSign t.sign σ * (-1) ^ (i : ℕ) = η * extendSign τ.sign r := by
  intro r hr h3
  obtain ⟨σ, hσ, hsign⟩ := hside ⟨r, hr, h3⟩
  refine ⟨σ.1, σ.2.1, σ.2.2, fun ρ hρ h4 =>
    (hσ ⟨ρ, hρ, h4⟩).trans Subtype.ext_iff, fun i hi => ?_⟩
  rw [show extendSign t.sign σ.1 = t.sign σ from dif_pos σ.2,
    show extendSign τ.sign r = τ.sign ⟨r, hr, h3⟩ from dif_pos ⟨hr, h3⟩]
  exact hsign i hi

/-- The factors of the incoming end in the state sum of the dual are the incoming kernel. -/
theorem endKernels_in (t : BordismTriangulation W τ₁ τ₂)
    (c : Colouring k (simples hS) t.toTriangulation.complex.toPreAbstractSimplicialComplex
      fun _ => (univ : Finset (Fin n))) (c₁ : τ₁.Colouring k (simples hS))
    (hc : Restricts t.inVertex c c₁) (x : ObjectColouring (A.dualObjectComplex τ₁)) :
    (∏ᶠ q : EndFlag (A.dualBordismComplex t) (OrbifoldLabels.endBarycentre t.inVertex)
        (A.dualObjectComplex τ₁), flagVec n (x.1 q.1.1) (surfaceColours c q.1.2)) *
      (∏ᶠ q : EndIncidence (A.dualBordismComplex t) (OrbifoldLabels.endBarycentre t.inVertex)
        (A.dualObjectComplex τ₁),
        edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (x.2 q.1.1) (lineColours c q.1.2.1)) =
      inKernel ψ φ τ₁ x c₁ := by
  classical
  have hside := exists_end_tetrahedron t (f := t.inVertex) (η := -1) fun r => by
    simpa only [neg_one_mul] using t.existsUnique_of_inVertex r
  refine congrArg₂ (· * ·) (finprod_endFlag (A := A) t.strictMono_inVertex t.inVertex_mem
    (fun _ _ => rfl) hside hc fun s j => flagVec n (x.1 s) j)
    ((finprod_endIncidence (A := A) (ψ := ψ) (φ := φ) t.strictMono_inVertex t.inVertex_mem
      (fun _ _ => rfl) hside hc fun p => x.2 p).trans (finprod_congr fun q => ?_))
  rcases Int.units_eq_one_or (extendSign τ₁.sign {q.1.2.1.1, q.1.2.1.2.1, q.1.2.1.2.2})
    with h | h
  · rw [h, if_neg (by decide), if_pos rfl]
  · rw [h, if_pos (by decide), if_neg (by decide)]

/-- The factors of the outgoing end in the state sum of the dual are the outgoing kernel. -/
theorem endKernels_out (t : BordismTriangulation W τ₁ τ₂)
    (c : Colouring k (simples hS) t.toTriangulation.complex.toPreAbstractSimplicialComplex
      fun _ => (univ : Finset (Fin n))) (c₂ : τ₂.Colouring k (simples hS))
    (hc : Restricts t.outVertex c c₂) (y : ObjectColouring (A.dualObjectComplex τ₂)) :
    (∏ᶠ q : EndFlag (A.dualBordismComplex t) (OrbifoldLabels.endBarycentre t.outVertex)
        (A.dualObjectComplex τ₂), flagCoord n (y.1 q.1.1) (surfaceColours c q.1.2)) *
      (∏ᶠ q : EndIncidence (A.dualBordismComplex t) (OrbifoldLabels.endBarycentre t.outVertex)
        (A.dualObjectComplex τ₂),
        edgeKernel S ψ φ q.1.2.1 q.1.2.2.1 (y.2 q.1.1) (lineColours c q.1.2.1)) =
      outKernel ψ φ τ₂ y c₂ := by
  classical
  have hside := exists_end_tetrahedron t (f := t.outVertex) (η := 1) fun r => by
    simpa only [one_mul] using t.existsUnique_of_outVertex r
  refine congrArg₂ (· * ·) (finprod_endFlag (A := A) t.strictMono_outVertex t.outVertex_mem
    (fun _ _ => rfl) hside hc fun s j => flagCoord n (y.1 s) j)
    ((finprod_endIncidence (A := A) (ψ := ψ) (φ := φ) t.strictMono_outVertex t.outVertex_mem
      (fun _ _ => rfl) hside hc fun p => y.2 p).trans (finprod_congr fun q => ?_))
  rw [one_mul]

end

end DefectTQFT.Comparison

end
