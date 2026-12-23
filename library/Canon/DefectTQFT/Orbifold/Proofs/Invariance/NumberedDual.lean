/-
Decorated duals of numbered bordisms.
-/
import Canon.DefectTQFT.Orbifold.OrbifoldDatum
import Canon.DefectTQFT.Proofs.PL.EndSigns
import Canon.DefectTQFT.Proofs.PL.NormalDual
import Canon.Lemmas.DefectTQFT.Orbifold.DualBordism

/-!
# Decorated duals of numbered triangulated bordisms

A numbering of the vertices of a triangulated bordism numbers the barycentres of its ends. For
objects on the duals of the ends and a numbering increasing on both ends, the decorated dual of
every filling of the numbered faces of the ends, oriented with the boundary of the bordism, is a
bordism between them.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

* `DefectTQFT.numberedBarycentre g`: the numbers of the barycentres under a numbering.
* `DefectTQFT.exists_natSign_push`: signs that give the pushed chain of signs.
* `DefectTQFT.OrbifoldLabels.natDual_end`: the dual of a numbered end.
* `DefectTQFT.OrbifoldDatum.exists_bordism_of_filling`: the bordisms.
-/

open Finset Pachner CategoryTheory
open Canon.Stellar (baseFaces push)

noncomputable section

namespace DefectTQFT

universe u w

/-- The number, under a numbering `g` of `N` vertices, of the barycentre numbered `v`. -/
def numberedBarycentre {N : ℕ} (g : Fin N → ℕ) (v : ℕ) : ℕ :=
  Finset.equivBitIndices.symm ((vertexSetOf N v).image g)

/-- Renaming after numbering is numbering. -/
theorem barycentreMap_numberedBarycentre {N : ℕ} (f : ℕ → ℕ) (g : Fin N → ℕ) (v : ℕ) :
    barycentreMap f (numberedBarycentre g v) = numberedBarycentre (f ∘ g) v := by
  rw [numberedBarycentre, numberedBarycentre, barycentreMap, Equiv.apply_symm_apply, image_image]

/-- The numbers of an end in a bordism are those of the numbers of its vertices there. -/
theorem endBarycentre_eq {m : ℕ} {X : BordismB.ClosedOrientedManifold m}
    {τ : OrderedTriangulation X} {M : ℕ} (ι : Fin τ.toTriangulation.numVertices → Fin M) :
    OrbifoldLabels.endBarycentre ι = numberedBarycentre fun a => (ι a : ℕ) := funext fun v => by
  refine Finset.equivBitIndices.injective ?_
  rw [OrbifoldLabels.endBarycentre, equivBitIndices_barycentreNumber, numberedBarycentre,
    Equiv.apply_symm_apply, natFace, image_image]
  rfl

/-- Signs that give the values of a pushed chain of signs. -/
theorem exists_natSign_push {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {d : ℕ}
    (φ : Fin T.numVertices ↪ ℕ) (ε : T.Simplex d → ℤˣ) :
    ∃ σ : Finset ℕ → ℤˣ, ∀ g, Function.Injective g →
      univ.image g ∈ rename φ (baseFaces T.complex) →
      ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = push φ (signedTuples T ε) g :=
  exists_natSign_eq (fun g π => push_signedTuples_comp g π) fun g hg hm => by
    obtain ⟨s, π, rfl⟩ := exists_eq_comp_vertex_comp hg hm
    rw [push_signedTuples_vertex_comp, Int.natAbs_mul, Int.units_natAbs, Int.units_natAbs]

variable {m : ℕ} {D : DefectData.{u} (m + 1)}

namespace OrbifoldLabels

variable {A : OrbifoldLabels D} {X : BordismB.ClosedOrientedManifold m}
  {τ : OrderedTriangulation X}

/-- The vertices of the dual of an end are the numbers of its simplices. -/
theorem equivBitIndices_mem_of_end {M : DefectObj D} (hM : M.complex = A.dualObjectComplex τ)
    {v : ℕ} (hv : v ∈ M.complex.vertices) :
    Finset.equivBitIndices v ∈
        rename Fin.valEmbedding (baseFaces τ.toTriangulation.complex) ∧
      natFace (vertexSetOf τ.toTriangulation.numVertices v) = Finset.equivBitIndices v := by
  obtain ⟨σ, hσ⟩ := exists_natSign_push Fin.valEmbedding τ.sign
  rw [hM, dualObjectComplex, A.dualComplex_extendSign_eq_natDual rfl τ.sign
    ((isFiniteComplex_of_isComplex
      (PreAbstractSimplicialComplex.isComplex_baseFaces _)).rename _) hσ] at hv
  obtain ⟨hm, -, -⟩ := (A.mem_vertices_natDual).1 hv
  refine ⟨hm, natFace_vertexSetOf fun i hi => ?_⟩
  obtain ⟨s, -, e⟩ := hm
  replace e : s.image Fin.val = Finset.equivBitIndices v := e
  obtain ⟨j, -, rfl⟩ := mem_image.1 (e ▸ hi)
  exact j.2

/-- The barycentres of an end, under a numbering of its vertices, belong to its numbered faces. -/
theorem equivBitIndices_numberedBarycentre_mem {M : DefectObj D}
    (hM : M.complex = A.dualObjectComplex τ) (g : Fin τ.toTriangulation.numVertices → ℕ) {v : ℕ}
    (hv : v ∈ M.complex.vertices) : Finset.equivBitIndices (numberedBarycentre g v) ∈
      rename g (baseFaces τ.toTriangulation.complex) := by
  rw [numberedBarycentre, Equiv.apply_symm_apply]
  obtain ⟨⟨s, hs, e⟩, hn⟩ := equivBitIndices_mem_of_end hM hv
  exact ⟨s, hs, congrArg (·.image g) (natFace_injective _ (e.trans hn.symm))⟩

/-- **The dual of a numbered end** is the dual of the end, renumbered. -/
theorem natDual_end {M : DefectObj D} (hM : M.complex = A.dualObjectComplex τ)
    (g : Fin τ.toTriangulation.numVertices → ℕ) (hg : StrictMono g) {σ : Finset ℕ → ℤˣ}
    (hσ : ∀ h, Function.Injective h →
      univ.image h ∈ rename g (baseFaces τ.toTriangulation.complex) →
      ((natSign σ (List.ofFn h) : ℤˣ) : ℤ) = push g (signedTuples τ.toTriangulation τ.sign) h) :
    Set.InjOn (numberedBarycentre g) M.complex.vertices ∧
      A.natDual 1 (rename g (baseFaces τ.toTriangulation.complex))
          ((isFiniteComplex_of_isComplex
            (PreAbstractSimplicialComplex.isComplex_baseFaces _)).rename g) (natSign σ) =
        M.complex.map (numberedBarycentre g) := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := exists_natSign_push Fin.valEmbedding τ.sign
  let φ : Fin τ.toTriangulation.numVertices ↪ ℕ := ⟨g, hg.injective⟩
  let f : ℕ → ℕ := fun x => if h : x < τ.toTriangulation.numVertices then g ⟨x, h⟩ else x
  have hf : f ∘ Fin.valEmbedding = φ := funext fun a => by simp [f, φ, a.2]
  have hlt : ∀ s ∈ rename Fin.valEmbedding (baseFaces τ.toTriangulation.complex), ∀ x ∈ s,
      x < τ.toTriangulation.numVertices := by
    rintro _ ⟨s, -, rfl⟩ x hx
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    exact j.2
  have hmono : ∀ s ∈ rename Fin.valEmbedding (baseFaces τ.toTriangulation.complex),
      StrictMonoOn f (s : Set ℕ) := fun s hs a ha b hb hab => by
    simp only [f, dif_pos (hlt s hs a ha), dif_pos (hlt s hs b hb)]
    exact hg (Fin.mk_lt_mk.2 hab)
  have hfin := (isFiniteComplex_of_isComplex
    (PreAbstractSimplicialComplex.isComplex_baseFaces τ.toTriangulation.complex))
  obtain ⟨hinj, e⟩ := A.natDual_numbering (c := 1) rfl (ε := τ.sign) Fin.valEmbedding φ hf
    (fun a ha b hb h => by
      have ha' := hlt {a} ha a (mem_singleton_self a)
      have hb' := hlt {b} hb b (mem_singleton_self b)
      simp only [f, dif_pos ha', dif_pos hb'] at h
      exact congrArg Fin.val (hg.injective h))
    hmono (hfin.rename _) (hfin.rename _) hσ₀ hσ
  have hobj : M.complex = A.natDual 1
      (rename Fin.valEmbedding (baseFaces τ.toTriangulation.complex)) (hfin.rename _)
      (natSign σ₀) :=
    hM.trans (A.dualComplex_extendSign_eq_natDual rfl τ.sign _ hσ₀)
  have heq : Set.EqOn (barycentreMap f) (numberedBarycentre g) M.complex.vertices :=
    fun v hv => by
      obtain ⟨hm, hn⟩ := equivBitIndices_mem_of_end hM hv
      rw [barycentreMap, numberedBarycentre, ← hn, natFace, image_image]
      exact congrArg (fun h => Finset.equivBitIndices.symm ((vertexSetOf _ v).image h)) hf
  rw [← hobj] at hinj
  refine ⟨hinj.congr heq, e.trans ?_⟩
  rw [← hobj, StratifiedComplex.map_congr heq hinj]

end OrbifoldLabels

namespace BordismTriangulation

variable {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂)

/-- The numbered faces of the ends are those of the two numbered ends. -/
theorem rename_endFaces_eq_union (φ : Fin t.toTriangulation.numVertices → ℕ) :
    rename φ (insert ∅ t.endFaces) =
      rename (φ ∘ t.inVertex) (baseFaces τ₁.toTriangulation.complex) ∪
        rename (φ ∘ t.outVertex) (baseFaces τ₂.toTriangulation.complex) := by
  rw [t.rename_endFaces φ]
  ext s
  constructor
  · rintro (rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    exacts [Or.inl ⟨∅, Or.inl rfl, image_empty _⟩, Or.inl ⟨r, Or.inr hr, rfl⟩,
      Or.inr ⟨r, Or.inr hr, rfl⟩]
  · rintro (⟨r, rfl | hr, rfl⟩ | ⟨r, rfl | hr, rfl⟩)
    exacts [Or.inl (image_empty _), Or.inr (Or.inl ⟨r, hr, rfl⟩), Or.inl (image_empty _),
      Or.inr (Or.inr ⟨r, hr, rfl⟩)]

/-- The numbered ends have no common vertex. -/
theorem disjoint_vertexSet_ends (φ : Fin t.toTriangulation.numVertices ↪ ℕ) :
    Disjoint (vertexSet (rename (φ ∘ t.inVertex) (baseFaces τ₁.toTriangulation.complex)))
      (vertexSet (rename (φ ∘ t.outVertex) (baseFaces τ₂.toTriangulation.complex))) := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨r, -, hr⟩ ⟨r', -, hr'⟩
  replace hr : r.image (φ ∘ t.inVertex) = {x} := hr
  replace hr' : r'.image (φ ∘ t.outVertex) = {x} := hr'
  obtain ⟨a, -, ha⟩ := mem_image.1 (hr.symm ▸ mem_singleton_self x)
  obtain ⟨b, -, hb⟩ := mem_image.1 (hr'.symm ▸ mem_singleton_self x)
  exact t.inVertex_ne_outVertex a b (φ.injective (ha.trans hb.symm))

end BordismTriangulation

namespace OrbifoldDatum

variable {k : Type w} [Field k] {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided]
  (O : OrbifoldDatum Z) {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

/-- **Fillings give bordisms.** For objects on the duals of the ends and a numbering of a
triangulated bordism that increases on its ends, the dual of a filling of the numbered faces of
the ends, oriented with the boundary of the numbered chain of signs, is a bordism between them. -/
theorem exists_bordism_of_filling {M N : DefectObj D}
    (hM : M.complex = O.toOrbifoldLabels.dualObjectComplex τ₁)
    (hN : N.complex = O.toOrbifoldLabels.dualObjectComplex τ₂)
    (t : BordismTriangulation W τ₁ τ₂) (φ : Fin t.toTriangulation.numVertices ↪ ℕ)
    (h₁ : StrictMono (φ ∘ t.inVertex)) (h₂ : StrictMono (φ ∘ t.outVertex))
    {P : Set (Finset ℕ)} {α : (Fin (m + 1 + 1) → ℕ) → ℤ} {σ : Finset ℕ → ℤˣ}
    (hP : IsFilling (m + 1) (rename φ (insert ∅ t.endFaces)) P)
    (hα : IsOrientation (m + 1) (rename φ (insert ∅ t.endFaces)) P α)
    (hbd : ∀ f : Fin (m + 1) → ℕ, ∑ᶠ x, α (Fin.cons x f) =
      ∑ᶠ x, push φ (signedTuples t.toTriangulation t.sign) (Fin.cons x f))
    (hσ : ∀ g, Function.Injective g → univ.image g ∈ P →
      ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = α g) :
    ∃ V : DefectBordism M N,
      V.inMap = numberedBarycentre (φ ∘ t.inVertex) ∧
      V.outMap = numberedBarycentre (φ ∘ t.outVertex) ∧
      V.complex = O.toOrbifoldLabels.natDual 0 P hP.isFiniteComplex (natSign σ) := by
  classical
  obtain ⟨σ₁, hσ₁⟩ := exists_natSign_push ⟨φ ∘ t.inVertex, h₁.injective⟩ τ₁.sign
  obtain ⟨σ₂, hσ₂⟩ := exists_natSign_push ⟨φ ∘ t.outVertex, h₂.injective⟩ τ₂.sign
  obtain ⟨hi₁, e₁⟩ := OrbifoldLabels.natDual_end hM _ h₁ hσ₁
  obtain ⟨hi₂, e₂⟩ := OrbifoldLabels.natDual_end hN _ h₂ hσ₂
  have halt := fun g π => push_signedTuples_comp (φ := φ) (ε := t.sign) g π
  have hval : ∀ {S : BordismB.ClosedOrientedManifold m} {τ : OrderedTriangulation S} (e : ℤˣ)
      (ι : Fin τ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices)
      (hι : Function.Injective (φ ∘ ι)) (σ' : Finset ℕ → ℤˣ),
      (∀ r : τ.toTriangulation.Simplex m,
        ∑ᶠ x, push φ (signedTuples t.toTriangulation t.sign) (Fin.cons x (φ ∘ ι ∘ r.vertex)) =
          (e : ℤ) * (τ.sign r : ℤ)) →
      (∀ h, Function.Injective h →
        univ.image h ∈ rename (φ ∘ ι) (baseFaces τ.toTriangulation.complex) →
        ((natSign σ' (List.ofFn h) : ℤˣ) : ℤ) =
          push (φ ∘ ι) (signedTuples τ.toTriangulation τ.sign) h) →
      ∀ f : Fin (m + 1) → ℕ, Function.Injective f →
        univ.image f ∈ rename (φ ∘ ι) (baseFaces τ.toTriangulation.complex) →
        ∑ᶠ x, α (Fin.cons x f) = ((e * natSign σ' (List.ofFn f) : ℤˣ) : ℤ) := by
    intro S τ e ι hι σ' hsum hσ' f hf hfm
    obtain ⟨r, π, rfl⟩ := exists_eq_comp_vertex_comp (φ := ⟨φ ∘ ι, hι⟩) hf hfm
    rw [hbd, Units.val_mul, hσ' _ hf hfm]
    refine (finsum_cons_perm halt (φ ∘ ι ∘ r.vertex) π).trans ?_
    refine Eq.trans ?_ (congrArg ((e : ℤ) * ·) (push_signedTuples_vertex_comp (φ := ⟨φ ∘ ι, hι⟩)
      (ε := τ.sign) r π).symm)
    rw [hsum r, mul_left_comm]
  obtain ⟨V, hV, hVi, hVo⟩ := O.exists_defectBordism_natDual
    ((isFiniteComplex_of_isComplex
      (PreAbstractSimplicialComplex.isComplex_baseFaces _)).rename _)
    ((isFiniteComplex_of_isComplex
      (PreAbstractSimplicialComplex.isComplex_baseFaces _)).rename _)
    (t.rename_endFaces_eq_union φ ▸ hP) (t.disjoint_vertexSet_ends φ)
    (t.rename_endFaces_eq_union φ ▸ hα) hσ
    (hval (-1) t.inVertex h₁.injective σ₁ (fun r => by simp [t.finsum_push_inVertex φ r]) hσ₁)
    (hval 1 t.outVertex h₂.injective σ₂ (fun r => by simp [t.finsum_push_outVertex φ r]) hσ₂)
    hi₁ hi₂ e₁ e₂
  exact ⟨V, hVi, hVo, hV⟩

end OrbifoldDatum

end DefectTQFT

end
