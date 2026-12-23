import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Colours
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Regions
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.PointWeights

/-!
# The points and the vertices of surfaces of a decorated dual

The points of a decorated dual are dual to the tetrahedra and, at the colours of a colouring,
weigh what the tetrahedra weigh; the vertices inside the surfaces at which insertions are anchored
are dual to the edges.

Everything here is a helper for the comparison of the orbifold with the Turaev–Viro theory.

## Main results

* `DefectTQFT.Comparison.prod_pointColours_dualComplex`: the weights of the points.
* `DefectTQFT.Comparison.prod_surfaceVertices_dualComplex`: the insertions on the edges.
* `DefectTQFT.Comparison.prod_pointColours`, `DefectTQFT.Comparison.prod_surfaceVertices`: both
  for the dual of a triangulated bordism.
-/

open CategoryTheory Finset PreAbstractSimplicialComplex

noncomputable section

universe u v₁ u₁

namespace DefectTQFT.Comparison

open DualCells

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin n → kˣ}
  {A : OrbifoldLabels (_root_.trivialRTData k)}
  {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

/-- A vertex inside a surface of a decorated dual is the barycentre of an edge. -/
theorem exists_surfaceVertexEdge {N : ℕ} {K : PreAbstractSimplicialComplex (Fin N)}
    {sgn : Finset (Fin N) → ℤˣ} (z : SurfaceVertex (A.dualComplex 0 K sgn)) :
    ∃ e : K.OrdEdge, z.1.1 = barycentreNumber {e.1.1, e.1.2} := by
  obtain ⟨c, hu, hc, hsmall, hx⟩ := exists_chainCell K sgn A z.2
  obtain ⟨s, rfl⟩ := card_eq_one.1
    (show c.card = 1 by rw [← card_chainCell, ← hu, card_singleton])
  have hs : s ∈ K.faces := hc.2.1 s (mem_singleton_self s)
  have hd : dualCell ({s} : Finset (Finset (Fin N))) = s :=
    dualCell_eq K hc (mem_singleton_self s) (by simp)
  have h2 : s.card = 2 := by
    have h := congrArg (fun x => (x.1 : ℕ)) hx
    simp only [hd, stratum_fst A (K.isRelLowerSet_faces hs).1.card_pos
      (hsmall s (mem_singleton_self s))] at h
    change (2 : ℕ) = _ at h
    omega
  obtain ⟨e, he⟩ := exists_ordEdge h2 hs
  refine ⟨e, ?_⟩
  rw [he]
  simpa [chainCell] using hu

/-- **The vertices inside the surfaces are the edges**, and the surface of a triangle anchored at
such a vertex is dual to its edge. -/
theorem exists_surfaceVertex_equiv {N : ℕ} {K : PreAbstractSimplicialComplex (Fin N)}
    {sgn : Finset (Fin N) → ℤˣ} (g : GraphChoices (A.dualComplex 0 K sgn))
    (hg : ∀ z, z.1.1 ∈ (g.anchor z).cell ∧ (g.anchor z).label = z.1.2) :
    ∃ E : SurfaceVertex (A.dualComplex 0 K sgn) ≃ K.OrdEdge, ∀ z,
      z.1.1 = barycentreNumber {(E z).1.1, (E z).1.2} ∧ surfaceEdge (g.anchor z) = E z := by
  choose f hf using exists_surfaceVertexEdge (K := K) (sgn := sgn) (A := A)
  have hinj : Function.Injective f := fun z z' h => by
    have h1 : z.1.1 = z'.1.1 := (hf z).trans (h ▸ (hf z').symm)
    refine Subtype.ext (Prod.ext h1 ?_)
    have h2 := z.2
    rw [h1, z'.2] at h2
    exact (eq_of_heq (Sigma.ext_iff.1 (Option.some.inj h2)).2).symm
  have hsurj : Function.Surjective f := fun e => by
    have hc : ({{e.1.1, e.1.2}} : Finset (Finset (Fin N))) ∈ (barycentricSubdivision K).faces :=
      mem_subdivision e.2.2 (singleton_nonempty _) (by simp)
        (by simp only [mem_singleton, forall_eq]
            exact ⟨subset_rfl, insert_nonempty _ _⟩)
    have hcard : ({e.1.1, e.1.2} : Finset (Fin N)).card = 2 := card_pair e.2.1.ne
    have hlab := label_chainCell K sgn A hc (by simp [hcard])
    rw [dualCell_eq K hc (mem_singleton_self _) (by simp), hcard] at hlab
    refine ⟨⟨(barycentreNumber {e.1.1, e.1.2}, A.label 1), ?_⟩, ordEdge_ext ?_⟩
    · simp only [chainCell, image_singleton] at hlab
      exact hlab
    · exact barycentreNumber_inj.1 (hf _).symm
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun z => ⟨hf z, ?_⟩⟩
  obtain ⟨e, T, σ, hσ, he, hT, h4, heT, hTσ, hcell, -⟩ :=
    exists_surfaceChain K sgn A (g.anchor z)
  refine ordEdge_ext ((surfaceEdge_eq hσ he heT hTσ hcell).trans ?_)
  have hmem := (hg z).1
  rw [hf z, hcell, barycentreNumber_mem_chainCell] at hmem
  have h2 : ({(f z).1.1, (f z).1.2} : Finset (Fin N)).card = 2 := card_pair (f z).2.1.ne
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact h.symm
  · rw [h] at h2; omega
  · rw [h] at h2; omega

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- An ordered tetrahedron lists its vertices in increasing order. -/
theorem toFun_eq_orderEmbOfFin {N : ℕ} {K : PreAbstractSimplicialComplex (Fin N)}
    (s : K.OrdTetrahedron)
    (h : ({s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2} : Finset (Fin N)).card = 4) :
    s.toFun = ({s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2} : Finset (Fin N)).orderEmbOfFin h :=
  orderEmbOfFin_unique h (fun i => by fin_cases i <;> simp [OrdTetrahedron.toFun])
    (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exacts [s.2.1, s.2.2.1, s.2.2.2.1])

open Classical in
/-- **The points weigh what the tetrahedra weigh.** -/
theorem prod_pointColours_dualComplex {N : ℕ} {K : PreAbstractSimplicialComplex (Fin N)}
    {sgn : Finset (Fin N) → ℤˣ} (P : Set (Fin 4 → Fin N))
    (hP : ∀ s : K.OrdTetrahedron, s.toFun ∈ P ↔ sgn (univ.image s.toFun) = -1)
    (c : Colouring k (simples hS) K fun _ => (univ : Finset (Fin n)))
    (E : ∀ z : PointVertex (A.dualComplex 0 K sgn),
      Fin 4 ≃ {e : LineCell (A.dualComplex 0 K sgn) // z.1.1 ∈ e.cell})
    (σ : PointVertex (A.dualComplex 0 K sgn) → Finset (Fin N))
    (h4 : ∀ z, (σ z).card = 4) (hσ : ∀ z, σ z ∈ K.faces)
    (hz : ∀ z, z.1.1 = barycentreNumber (σ z))
    (hE : ∀ z i, (E z i).1.cell =
      chainCell {(σ z).erase ((σ z).orderEmbOfFin (h4 z) i), σ z}) :
    (∏ᶠ z : PointVertex (A.dualComplex 0 K sgn),
      sphericalPointWeight S hS (sgn (σ z)) fun i => lineColours c (E z i).1) =
      ∏ᶠ s : K.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight
        (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d)) P
        (fun e => simples hS (c.1 e).1) c.2 s := by
  let tet : PointVertex (A.dualComplex 0 K sgn) → K.OrdTetrahedron := fun z =>
    ⟨((σ z).orderEmbOfFin (h4 z) 0, (σ z).orderEmbOfFin (h4 z) 1, (σ z).orderEmbOfFin (h4 z) 2,
      (σ z).orderEmbOfFin (h4 z) 3), ((σ z).orderEmbOfFin (h4 z)).strictMono (by decide),
      ((σ z).orderEmbOfFin (h4 z)).strictMono (by decide),
      ((σ z).orderEmbOfFin (h4 z)).strictMono (by decide), by
        convert hσ z using 1
        conv_rhs => rw [← image_orderEmbOfFin_univ (σ z) (h4 z)]
        simp [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]⟩
  have htet : ∀ z, ({(tet z).1.1, (tet z).1.2.1, (tet z).1.2.2.1, (tet z).1.2.2.2} :
      Finset (Fin N)) = σ z := fun z => by
    conv_rhs => rw [← image_orderEmbOfFin_univ (σ z) (h4 z)]
    simp [tet, show (univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  refine finprod_eq_of_bijective tet ⟨fun z z' h => ?_, fun s => ?_⟩ fun z => ?_
  · have hb : z.1.1 = z'.1.1 := by rw [hz, hz, ← htet, h, htet]
    have hl : some (⟨0, z.1.2⟩ : Σ i, trivialRTLabel k i) = some ⟨0, z'.1.2⟩ :=
      z.2.symm.trans (hb ▸ z'.2)
    exact Subtype.ext (Prod.ext hb (eq_of_heq (Sigma.ext_iff.1 (Option.some.inj hl)).2))
  · have hc : ({s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2} :
        Finset (Fin N)).card = 4 := by
      have := s.2.1
      have := s.2.2.1
      have := s.2.2.2.1
      rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
        card_pair (by omega)]
    set T := ({s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2} :
      Finset (Fin N))
    have hchain : ({T} : Finset (Finset (Fin N))) ∈
        (barycentricSubdivision K).faces :=
      mem_subdivision s.2.2.2.2 (singleton_nonempty _) (by simp)
        (by simp only [mem_singleton, forall_eq]; exact ⟨subset_rfl, card_pos.1 (by omega)⟩)
    have hlab := label_chainCell K sgn A hchain (by simp [hc])
    rw [dualCell_eq K hchain (mem_singleton_self _) (by simp), hc, chainCell, image_singleton]
      at hlab
    obtain ⟨x, hx⟩ : ∃ x : PointLabel k,
        (A.dualComplex 0 K sgn).label {barycentreNumber T} = some ⟨0, x⟩ :=
      ⟨_, hlab⟩
    refine ⟨⟨(barycentreNumber T, x), hx⟩, ?_⟩
    have hT : σ ⟨(barycentreNumber T, x), hx⟩ = T :=
      (barycentreNumber_inj.1 (hz ⟨(barycentreNumber T, x), hx⟩).symm)
    refine Subtype.ext ?_
    have e₁ := toFun_eq_orderEmbOfFin s hc
    have key : ∀ (T' : Finset (Fin N)) (h' : T'.card = 4), T' = T →
        ∀ i, T'.orderEmbOfFin h' i = s.toFun i := by
      rintro T' h' rfl i
      rw [e₁]
    exact Prod.ext (key _ (h4 _) hT 0) (Prod.ext (key _ (h4 _) hT 1)
      (Prod.ext (key _ (h4 _) hT 2) (key _ (h4 _) hT 3)))
  · set ι := (σ z).orderEmbOfFin (h4 z)
    have hP' : (tet z).toFun ∈ P ↔ sgn (σ z) = -1 := by
      rw [hP, show (tet z).toFun = ι from funext fun i => by fin_cases i <;> rfl,
        image_orderEmbOfFin_univ]
    have hface : ∀ (i : Fin 4) (f : K.OrdTriangle),
        ({f.1.1, f.1.2.1, f.1.2.2} : Finset (Fin N)) =
          (σ z).erase (ι i) → lineColours c (E z i).1 = triangleColour c f := fun i f hf => by
      refine congrArg (triangleColour c) (ordTriangle_ext ?_)
      rw [hf]
      exact lineTriangle_eq (hσ z)
        (by rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _), h4]) (erase_subset _ _) (hE z i)
    have herase : ∀ i, (σ z).erase (ι i) = (univ.erase i).image ι := fun i => by
      rw [image_erase ι.injective, image_orderEmbOfFin_univ]
    have h0 := hface 0 (tet z).face0 (by
      rw [herase, show (univ : Finset (Fin 4)).erase 0 = {1, 2, 3} from rfl]
      simp [OrdTetrahedron.face0, tet, ι])
    have h1 := hface 1 (tet z).face1 (by
      rw [herase, show (univ : Finset (Fin 4)).erase 1 = {0, 2, 3} from rfl]
      simp [OrdTetrahedron.face1, tet, ι])
    have h2 := hface 2 (tet z).face2 (by
      rw [herase, show (univ : Finset (Fin 4)).erase 2 = {0, 1, 3} from rfl]
      simp [OrdTetrahedron.face2, tet, ι])
    have h3 := hface 3 (tet z).face3 (by
      rw [herase, show (univ : Finset (Fin 4)).erase 3 = {0, 1, 2} from rfl]
      simp [OrdTetrahedron.face3, tet, ι])
    generalize tet z = s at *
    exact sphericalPointWeight_eq_tetrahedronWeight S hS c _ s hP'
      (fun i => lineColours c (E z i).1) h0 h1 h2 h3

open Classical in
/-- The points of the dual of a bordism weigh what its tetrahedra weigh. -/
theorem prod_pointColours (t : BordismTriangulation W τ₁ τ₂)
    (c : Colouring k (simples hS) t.toTriangulation.complex.toPreAbstractSimplicialComplex
      fun _ => (univ : Finset (Fin n)))
    (E : ∀ z : PointVertex (A.dualBordismComplex t),
      Fin 4 ≃ {e : LineCell (A.dualBordismComplex t) // z.1.1 ∈ e.cell})
    (σ : PointVertex (A.dualBordismComplex t) → Finset (Fin t.toTriangulation.numVertices))
    (h4 : ∀ z, (σ z).card = 4) (hσ : ∀ z, σ z ∈ t.toTriangulation.faces)
    (hz : ∀ z, z.1.1 = barycentreNumber (σ z))
    (hE : ∀ z i, (E z i).1.cell =
      chainCell {(σ z).erase ((σ z).orderEmbOfFin (h4 z) i), σ z}) :
    (∏ᶠ z : PointVertex (A.dualBordismComplex t),
      sphericalPointWeight S hS (extendSign t.sign (σ z)) fun i => lineColours c (E z i).1) =
      ∏ᶠ s : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        (StateSum.categoryModel k C).tetrahedronWeight
          (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d))
          (t.toTriangulation.signedOrderings fun s => -t.sign s)
          (fun e => simples hS (c.1 e).1) c.2 s := by
  refine prod_pointColours_dualComplex _ (fun s => ?_) c E σ h4 hσ hz hE
  have hs : univ.image s.toFun = ({s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2} :
      Finset (Fin t.toTriangulation.numVertices)) := by
    simp [OrdTetrahedron.toFun, show (univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  have h : ({s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2} :
      Finset (Fin t.toTriangulation.numVertices)).card = 4 := by
    rw [← hs, card_image_of_injective _ ?_, card_univ, Fintype.card_fin]
    exact (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i
      exacts [s.2.1, s.2.2.1, s.2.2.2.1]).injective
  let T : {r // r ∈ t.toTriangulation.faces ∧ r.card = 3 + 1} := ⟨_, s.2.2.2.2, h⟩
  rw [hs, show extendSign t.sign T.1 = t.sign T from dif_pos T.2, toFun_eq_orderEmbOfFin s h]
  constructor
  · rintro ⟨r, π, hr, hπ⟩
    have hset : r.1 = T.1 := by
      rw [← image_orderEmbOfFin_univ r.1 r.2.2, ← image_orderEmbOfFin_univ T.1 h,
        show ⇑(T.1.orderEmbOfFin h) = r.vertex ∘ π from hr, ← image_image, image_univ_equiv]
      rfl
    obtain rfl : r = T := Subtype.ext hset
    have hπ1 : π = 1 := Equiv.ext fun i => (T.1.orderEmbOfFin h).injective (congrFun hr i).symm
    rw [hπ1, Equiv.Perm.sign_one] at hπ
    exact neg_eq_iff_eq_neg.1 hπ.symm
  · intro h'
    exact ⟨T, 1, rfl, by simp [h']⟩

open Classical in
/-- **The insertions at the vertices inside surfaces are those on the edges.** -/
theorem prod_surfaceVertices_dualComplex {N : ℕ} {K : PreAbstractSimplicialComplex (Fin N)}
    {sgn : Finset (Fin N) → ℤˣ} {M M' : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ}
    (c : Colouring k (simples hS) K fun _ => (univ : Finset (Fin n)))
    (g : GraphChoices (A.dualComplex 0 K sgn))
    (hg : ∀ z, z.1.1 ∈ (g.anchor z).cell ∧ (g.anchor z).label = z.1.2) :
    (∏ᶠ z : SurfaceVertex (A.dualComplex 0 K sgn),
      ψ (surfaceColours c (g.anchor z)) ^ simplexWeight M M' fi fo {z.1.1}) =
      ∏ᶠ e : K.OrdEdge,
        ψ (c.1 e).1 ^ simplexWeight M M' fi fo {barycentreNumber {e.1.1, e.1.2}} := by
  obtain ⟨E, hE⟩ := exists_surfaceVertex_equiv g hg
  refine finprod_eq_of_bijective E E.bijective fun z => ?_
  obtain ⟨hz, hs⟩ := hE z
  refine congrArg₂ (fun (x : kˣ) (m : ℤ) => x ^ m) (congrArg (fun e => ψ (c.1 e).1) hs) ?_
  rw [hz]

open Classical in
/-- The insertions at the vertices inside surfaces of the dual of a bordism. -/
theorem prod_surfaceVertices (t : BordismTriangulation W τ₁ τ₂)
    (c : Colouring k (simples hS) t.toTriangulation.complex.toPreAbstractSimplicialComplex
      fun _ => (univ : Finset (Fin n)))
    (g : GraphChoices (A.dualBordismComplex t))
    (hg : ∀ z, z.1.1 ∈ (g.anchor z).cell ∧ (g.anchor z).label = z.1.2) :
    (∏ᶠ z : SurfaceVertex (A.dualBordismComplex t),
      ψ (surfaceColours c (g.anchor z)) ^ simplexWeight (A.dualObjectComplex τ₁)
        (A.dualObjectComplex τ₂) (OrbifoldLabels.endBarycentre t.inVertex)
        (OrbifoldLabels.endBarycentre t.outVertex) {z.1.1}) =
      ∏ᶠ e : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
        ψ (c.1 e).1 ^ (if {e.1.1, e.1.2} ∈ t.endFaces then (1 : ℤ) else 2) := by
  refine (prod_surfaceVertices_dualComplex c g hg).trans (finprod_congr fun e => ?_)
  refine congrArg (ψ _ ^ ·) ((?_ : _ = _).trans (t.simplexWeight_chainCell A
    (mem_subdivision e.2.2 (singleton_nonempty _) (by simp)
      (by simp only [mem_singleton, forall_eq]; exact ⟨subset_rfl, insert_nonempty _ _⟩))
    (mem_singleton_self _) (by simp)))
  rw [chainCell, image_singleton]

end DefectTQFT.Comparison
