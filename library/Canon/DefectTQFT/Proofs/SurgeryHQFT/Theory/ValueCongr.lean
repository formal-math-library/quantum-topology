/-
The value of a triangulation depends on the numbering only through the order on the edges.
-/
import Canon.DefectTQFT.Proofs.PL.Chains.SignOrientation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Reindex
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.MoveInvariance
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.StarEmbedding
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.MoveValue

/-!
# Numberings with one order on the edges

Two numberings of a triangulation that agree on the order of the two ends of every edge have the
same tetrahedra, counted differently, so they have the same value.

## Main results

* `DefectTQFT.TetraSystem.IsReindex.isGraphMap`: systems counted in two orders have the same maps.
* `DefectTQFT.SurgeryHQFT.triangulationValue_congr`: the value of the two numberings is the same.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Filter Function Set
open StateSum (IsFlatOn)
open Canon.Stellar (push)
open scoped Manifold ContDiff Topology

universe w w'' w' v u

noncomputable section

namespace DefectTQFT

namespace TetraSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {σ : Fin T.card ≃ Fin T'.card}

omit [Category.{v} C] [MonoidalCategory C] in
/-- A homeomorphism carries systems counted in two orders to such systems. -/
theorem IsReindex.map (h : IsReindex T T' σ) (e : V.carrier ≃ₜ V.carrier)
    (hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier) :
    IsReindex (T.map e hB) (T'.map e hB) σ := fun t => by
  refine ⟨?_, (h t).2⟩
  ext y
  exact congrArg e (DFunLike.congr_fun (h t).1 y)

variable [RightRigidCategory C] {K : Type w} [Category.{w''} K] {obj : DecoratedSurface C → K}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}

/-- **Systems counted in two orders have the same maps.** -/
theorem IsReindex.isGraphMap (h : IsReindex T T' σ) {d : T.DualData C} {d' : T'.DualData C}
    (ho : ∀ a, d'.obj (σ a.1, a.2) = d.obj a)
    (hc : ∀ t, Arrow.mk (d'.coupon (σ t)) = Arrow.mk (d.coupon t)) {n : ℤ} {f : obj S ⟶ obj S'}
    (hf : d.IsGraphMap map n f) : d'.IsGraphMap map n f := by
  obtain ⟨e, hB, q, q', hT, hd, G, hq, hq', hin, hout, hG, hf⟩ := hf
  have hT' := (h.map e hB).isRegular hT
  have hd' : (d'.map e hB).MarksMatch :=
    (h.map e hB).marksMatch (d := d.map e hB) (d' := d'.map e hB) ho hd
  exact ⟨e, hB, q, q', hT', hd', G, hq, hq', hin, hout,
    hG.trans ((h.map e hB).figure_eq (d := d.map e hB) (d' := d'.map e hB) ho hc hT hT' hd hd').symm, hf⟩

end TetraSystem

namespace SurgeryHQFT

variable {G : Type w'} [Group G] {A : Type (v + 1)} [Category.{v} A] [Preadditive A]
  [MonoidalCategory A] [MonoidalPreadditive A] [RightRigidCategory A] [PivotalCategoryB A]
  {γ : Grading G A} [RightRigidCategory (γ.component 1).FullSubcategory]
  (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding A)
  (hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y)
  {S S' : DecoratedSurface (γ.component 1).FullSubcategory}
  {V : BordismB S.surface S'.surface} {k : Type w} [Field k] [Linear k A]
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  (map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T))

/-- A numbering with the same order on the edges has the value of a triangulation. -/
theorem triangulationValue_subset_of_before {p q : NamedTriangulation V.carrier ℕ}
    {ε : p.T.Simplex 3 → ℤˣ} {η : q.T.Simplex 3 → ℤˣ} {D D' : ℕ → ℕ → G}
    (hf : q.faces = p.faces) (hco : NamedTriangulation.Coincide p q)
    (hord : ∀ x y, {x, y} ∈ p.faces → p.Before x y → q.Before x y)
    (hη : Manifold.IsFundamentalCycle V.orientation (q.T.signedChain η))
    (hpush : push p.name (signedTuples p.T ε) = push q.name (signedTuples q.T η))
    (hD : ∀ x y, {x, y} ∈ p.faces → D' x y = D x y) (n : ℤ) :
    triangulationValue c N hN V map n p.T ε (p.degrees D) ⊆
      triangulationValue c N hN V map n q.T η (q.degrees D') := by
  classical
  rintro _ ⟨hε, hh, hv, g, hg, rfl⟩
  have hflat : ∀ s ∈ q.T.faces, IsFlatOn (q.degrees D') (s : Set _) := by
    intro s hs i hi j hj l hl
    have hsp : s.image q.name ∈ p.faces := hf ▸ ⟨s, Or.inr hs, rfl⟩
    have hedge : ∀ {x y}, x ∈ s → y ∈ s → {q.name x, q.name y} ∈ p.faces := fun hx hy =>
      p.isFiniteComplex_faces.mem_of_subset hsp (Finset.insert_subset
        (Finset.mem_image_of_mem _ hx) (Finset.singleton_subset_iff.2
          (Finset.mem_image_of_mem _ hy)))
    obtain ⟨u, hu, hue⟩ := hsp
    have hue' : u.image p.name = s.image q.name := hue
    obtain ⟨i', hi', ei⟩ := Finset.mem_image.1 (hue'.symm ▸ Finset.mem_image_of_mem q.name hi)
    obtain ⟨j', hj', ej⟩ := Finset.mem_image.1 (hue'.symm ▸ Finset.mem_image_of_mem q.name hj)
    obtain ⟨l', hl', el⟩ := Finset.mem_image.1 (hue'.symm ▸ Finset.mem_image_of_mem q.name hl)
    have := hh u (hu.resolve_left (Finset.nonempty_iff_ne_empty.1 ⟨i', hi'⟩)) i' hi' j' hj' l' hl'
    simp only [NamedTriangulation.degrees, ei, ej, el] at this
    simp only [NamedTriangulation.degrees, hD _ _ (hedge hi hl), hD _ _ (hedge hj hl),
      hD _ _ (hedge hi hj), this]
  -- simplices with the same names
  have hex : ∀ {d : ℕ} (s : p.T.Simplex d), ∃ s' : q.T.Simplex d,
      q.name ∘ s'.vertex = p.name ∘ s.vertex ∧ s'.toSingular = s.toSingular := fun s => by
    refine hco.exists_simplex_eq' s (hf.symm ▸ p.image_name_mem_faces s)
      fun i j i' j' hi hj ei ej hij => (q.before_iff i' j').1 ?_
    rw [← ei, ← ej]
    exact hord _ _ (p.isFiniteComplex_faces.mem_of_subset (p.image_name_mem_faces s)
      (Finset.insert_subset (Finset.mem_image_of_mem _ hi) (Finset.singleton_subset_iff.2
        (Finset.mem_image_of_mem _ hj)))) ((p.before_iff i j).2 hij)
  choose f hfn hfs using @hex
  have hbij : ∀ d, Bijective (@f d) := by
    intro d
    refine ⟨fun s s' e => p.eq_of_name_comp_eq ((hfn s).symm.trans (e ▸ hfn s')), fun s' => ?_⟩
    obtain ⟨u, hu, hue⟩ : s'.1.image q.name ∈ p.faces := hf ▸ q.image_name_mem_faces s'
    have hue' : u.image p.name = s'.1.image q.name := hue
    have hcard : u.card = d + 1 := by
      rw [← Finset.card_image_of_injective u p.name.injective, hue',
        Finset.card_image_of_injective _ q.name.injective, s'.2.2]
    let s : p.T.Simplex d := ⟨u, hu.resolve_left fun e => by simp [e] at hcard, hcard⟩
    refine ⟨s, Subtype.ext (Finset.image_injective q.name.injective ?_)⟩
    rw [← q.image_name_vertex, hfn, p.image_name_vertex]
    exact hue'
  -- the systems are counted in two orders
  let σ : Fin (Fintype.card (p.T.Simplex 3)) ≃ Fin (Fintype.card (q.T.Simplex 3)) :=
    (Fintype.equivFin _).symm.trans ((Equiv.ofBijective _ (hbij 3)).trans (Fintype.equivFin _))
  have hσ : ∀ t, (Fintype.equivFin (q.T.Simplex 3)).symm (σ t) =
      f ((Fintype.equivFin (p.T.Simplex 3)).symm t) := fun t => Equiv.symm_apply_apply _ _
  have hsign : ∀ s : p.T.Simplex 3, η (f s) = ε s := fun s => by
    have h₁ := DFunLike.congr_fun hpush (p.name ∘ s.vertex ∘ (1 : Equiv.Perm (Fin 4)))
    rw [push_signedTuples_vertex_comp, show p.name ∘ s.vertex ∘ (1 : Equiv.Perm (Fin 4)) =
      q.name ∘ (f s).vertex ∘ (1 : Equiv.Perm (Fin 4)) by simp [← hfn],
      push_signedTuples_vertex_comp] at h₁
    exact Units.ext (by simpa using h₁.symm)
  have hre : TetraSystem.IsReindex (TetraSystem.ofTriangulation p.T ε hε.2.1)
      (TetraSystem.ofTriangulation q.T η hη.2.1) σ := fun t => by
    refine ⟨?_, ?_⟩
    · exact (congrArg TriangulationB.Simplex.toSingular (hσ t)).trans (hfs _)
    · show (η ((Fintype.equivFin (q.T.Simplex 3)).symm (σ t)) == -1) = _
      exact congrArg (fun u : ℤˣ => u == -1) ((congrArg η (hσ t)).trans (hsign _))
  have hdeg : ∀ t a b, a < b →
      (triangulationLabelling q.T η hη.2.1 (q.degrees D') hflat).deg (σ t) a b =
        (triangulationLabelling p.T ε hε.2.1 (p.degrees D) hh).deg t a b := fun t a b hab => by
    show q.degrees D' (((Fintype.equivFin (q.T.Simplex 3)).symm (σ t)).vertex b)
        (((Fintype.equivFin (q.T.Simplex 3)).symm (σ t)).vertex a) = _
    set s := (Fintype.equivFin (p.T.Simplex 3)).symm t with hs
    rw [hσ, ← hs, NamedTriangulation.degrees, show q.name ((f s).vertex b) = p.name (s.vertex b)
      from congrFun (hfn s) b, show q.name ((f s).vertex a) = p.name (s.vertex a) from
      congrFun (hfn s) a]
    exact hD _ _ (p.isFiniteComplex_faces.mem_of_subset (p.image_name_mem_faces s)
      (Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))
        (Finset.singleton_subset_iff.2
          (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)))))
  have ho : ∀ a, ((triangulationLabelling q.T η hη.2.1 (q.degrees D') hflat).data c N hN).obj
      (σ a.1, a.2) = ((triangulationLabelling p.T ε hε.2.1 (p.degrees D) hh).data c N hN).obj a :=
    fun a => faceColour_congr c
      ((triangulationLabelling q.T η hη.2.1 (q.degrees D') hflat).trans _)
      ((triangulationLabelling p.T ε hε.2.1 (p.degrees D) hh).trans _) (hdeg a.1) a.2
  have hc : ∀ t, Arrow.mk
      (((triangulationLabelling q.T η hη.2.1 (q.degrees D') hflat).data c N hN).coupon (σ t)) =
        Arrow.mk (((triangulationLabelling p.T ε hε.2.1 (p.degrees D) hh).data c N hN).coupon t) :=
    fun t => tetraCoupon_congr c N hN
      ((triangulationLabelling q.T η hη.2.1 (q.degrees D') hflat).trans _)
      ((triangulationLabelling p.T ε hε.2.1 (p.degrees D) hh).trans _) (hre t).2 (hdeg t)
  refine ⟨hη, hflat, ⟨fun a ha => ?_, hre.marksMatch ho hv.marksMatch⟩, g, hre.isGraphMap ho hc hg, ?_⟩
  · obtain ⟨a, rfl⟩ := TetraSystem.IsReindex.exists_face
      (T := TetraSystem.ofTriangulation p.T ε hε.2.1)
      (T' := TetraSystem.ofTriangulation q.T η hη.2.1) (σ := σ) a
    simp only [hre.chart]
    exact hv.free_smooth a ((hre.mate_eq_none a).1 ha)
  congr 2
  refine Fintype.prod_bijective _ (hbij 1) _ _ fun e => congrArg _ ?_
  show D (p.name (e.vertex 1)) (p.name (e.vertex 0)) =
    D' (q.name ((f e).vertex 1)) (q.name ((f e).vertex 0))
  rw [show q.name ((f e).vertex 1) = p.name (e.vertex 1) from congrFun (hfn e) 1,
    show q.name ((f e).vertex 0) = p.name (e.vertex 0) from congrFun (hfn e) 0]
  exact (hD _ _ (p.isFiniteComplex_faces.mem_of_subset (p.image_name_mem_faces e)
    (Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))
      (Finset.singleton_subset_iff.2
        (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)))))).symm

/-- **Numberings with one order on the edges have one value.** -/
theorem triangulationValue_congr {p q : NamedTriangulation V.carrier ℕ}
    {ε : p.T.Simplex 3 → ℤˣ} {η : q.T.Simplex 3 → ℤˣ} {D D' : ℕ → ℕ → G}
    (hf : q.faces = p.faces) (hco : NamedTriangulation.Coincide p q)
    (hord : ∀ x y, {x, y} ∈ p.faces → p.Before x y → q.Before x y)
    (hε : Manifold.IsFundamentalCycle V.orientation (p.T.signedChain ε))
    (hη : Manifold.IsFundamentalCycle V.orientation (q.T.signedChain η))
    (hpush : push p.name (signedTuples p.T ε) = push q.name (signedTuples q.T η))
    (hD : ∀ x y, {x, y} ∈ p.faces → D' x y = D x y) (n : ℤ) :
    triangulationValue c N hN V map n q.T η (q.degrees D') =
      triangulationValue c N hN V map n p.T ε (p.degrees D) := by
  refine Subset.antisymm (triangulationValue_subset_of_before c N hN map hf.symm hco.symm
    (fun x y hxy hb => ?_) hε hpush.symm (fun x y hxy => (hD x y (hf ▸ hxy)).symm) n)
    (triangulationValue_subset_of_before c N hN map hf hco hord hη hpush hD n)
  have hx := p.isFiniteComplex_faces.mem_of_subset (hf ▸ hxy) (Finset.subset_insert x {y})
  have hy := p.isFiniteComplex_faces.mem_of_subset (hf ▸ hxy)
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x {y}))
  rcases NamedTriangulation.before_or_before (NamedTriangulation.singleton_mem_faces_iff.1 hy)
    (NamedTriangulation.singleton_mem_faces_iff.1 hx)
    (fun e => (e ▸ hb).not_before (e ▸ hb)) with h | h
  · exact h
  · exact absurd hb (hord y x (by rw [Finset.pair_comm]; exact hf ▸ hxy) h).not_before

end SurgeryHQFT

end DefectTQFT

end
