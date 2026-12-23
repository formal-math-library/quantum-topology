import Canon.Bridge.Proofs.CraneYetter.Manifold
import Canon.Bridge.Proofs.CraneYetter.Moves.Independence
import Canon.Bridge.Proofs.CraneYetter.Moves.Oriented
import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterNetworks

/-!
# The state sum of a triangulated 4-manifold as the sum of an oriented family

The state sum of the ordered oriented combinatorial manifold of a triangulation, in any bases, is
the sum of the family of the oriented listings of its 4-simplices, provided that every simplex is
a face of a 4-simplex.

## Main definitions

* `CraneYetter.Bridge.topFacets`: the vertex sets of the 4-simplices of a triangulation.
* `CraneYetter.Bridge.facetSign`: the signs of an orientation on them.

## Main results

* `CraneYetter.Bridge.craneYetterSum_eq_facetSum`: the two sums agree.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Canon.Pachner Module

namespace CraneYetter.Bridge

universe w v u w' i

variable {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}

variable (T) in
/-- The vertex sets of the 4-simplices of a triangulation. -/
noncomputable def topFacets : Finset (Finset (Fin T.numVertices)) :=
  (Set.toFinite T.complex.faces).toFinset.filter fun f => f.card = 5

/-- The top facets are the faces with five vertices. -/
theorem mem_topFacets {f : Finset (Fin T.numVertices)} :
    f ∈ topFacets T ↔ f ∈ T.complex.faces ∧ f.card = 5 := by
  simp [topFacets]

open Classical in
/-- The sign that an orientation gives to the vertex set of a 4-simplex. -/
noncomputable def facetSign (oT : T.Orientation 4) (f : Finset (Fin T.numVertices)) : ℤˣ :=
  if h : f ∈ T.complex.faces ∧ f.card = 5 then oT.sign ⟨f, h⟩ else 1

/-- An increasing tuple lists its vertices with sign one. -/
theorem tupleSign_eq_one_of_strictMono {V : Type*} [LinearOrder V] {n : ℕ} {t : Fin n → V}
    (ht : StrictMono t) : tupleSign t = 1 :=
  Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ hj => if_pos (ht (Finset.mem_Ioi.1 hj))

/-- The increasing tuples in the family of the 4-simplices are those that span simplices. -/
theorem mem_faces_orientedTuples
    (hpure : ∀ s ∈ T.complex.faces, ∃ t ∈ T.complex.faces, t.card = 5 ∧ s ⊆ t)
    {σ : Finset (Fin T.numVertices) → ℤˣ} {m : ℕ} {q : Fin (m + 1) → Fin T.numVertices} :
    q ∈ Facets.faces (orientedTuples (topFacets T) σ) (m + 1) ↔
      StrictMono q ∧ Finset.univ.image q ∈ T.complex.faces := by
  rw [Facets.mem_faces]
  refine and_congr_right fun _ => ⟨?_, fun hq => ?_⟩
  · rintro ⟨t, ht, u, rfl⟩
    refine (T.complex.isRelLowerSet_faces (mem_topFacets.1 (mem_orientedTuples.1 ht).2.1).1).2
      (fun x hx => ?_) (Finset.univ_nonempty.image _)
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image_of_mem t (Finset.mem_univ _)
  · obtain ⟨f, hf, hf5, hqf⟩ := hpure _ hq
    obtain ⟨t, ht⟩ : ∃ t ∈ orientedTuples (topFacets T) σ, Finset.univ.image t = f := by
      let t₀ : Fin 5 → Fin T.numVertices := f.orderEmbOfFin hf5
      have him : Finset.univ.image t₀ = f := Finset.image_orderEmbOfFin_univ f hf5
      have hinj : Function.Injective t₀ := (f.orderEmbOfFin hf5).injective
      have hmem : f ∈ topFacets T := mem_topFacets.2 ⟨hf, hf5⟩
      have h1 : tupleSign t₀ = 1 :=
        tupleSign_eq_one_of_strictMono (f.orderEmbOfFin hf5).strictMono
      rcases Int.units_eq_one_or (σ f) with hσ | hσ
      · exact ⟨t₀, mem_orientedTuples.2 ⟨hinj, him ▸ hmem, by rw [h1, him, hσ]⟩, him⟩
      · refine ⟨t₀ ∘ Equiv.swap (0 : Fin 5) 1, mem_orientedTuples.2
          ⟨hinj.comp (Equiv.injective _), ?_, ?_⟩, (image_comp_perm t₀ _).trans him⟩
        · rw [image_comp_perm, him]
          exact hmem
        · rw [tupleSign_comp hinj, image_comp_perm, him, hσ, h1,
            Equiv.Perm.sign_swap (by decide), mul_one]
    have hu : ∀ a, ∃ b, t b = q a := fun a => by
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1
        (ht.2 ▸ hqf (Finset.mem_image_of_mem q (Finset.mem_univ a)))
      exact ⟨b, hb⟩
    choose u hu using hu
    exact ⟨t, ht.1, u, funext hu⟩

/-- The increasing tuples in the family are the simplices of the ordered complex. -/
def facesEquiv (hpure : ∀ s ∈ T.complex.faces, ∃ t ∈ T.complex.faces, t.card = 5 ∧ s ⊆ t)
    (σ : Finset (Fin T.numVertices) → ℤˣ) (n : ℕ) :
    (orderedComplex T).Simplex n ≃
      ↥(Facets.faces (orientedTuples (topFacets T) σ) (n + 1)) where
  toFun s := ⟨s.1, (mem_faces_orientedTuples hpure).2 ⟨fun _ _ h => (s.2.1 _ _ h).1, s.2.2⟩⟩
  invFun q := orderedSimplex q.1 ((mem_faces_orientedTuples hpure).1 q.2).1
    ((mem_faces_orientedTuples hpure).1 q.2).2
  left_inv _ := rfl
  right_inv _ := rfl

/-- An increasing 4-simplex is a member of the family exactly when its sign is positive. -/
theorem mem_orientedTuples_iff
    (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (oT : T.Orientation 4)
    (ξ : (orderedComplex T).Simplex 4) :
    ξ.1 ∈ orientedTuples (topFacets T) (facetSign oT) ↔
      (combinatorialFourManifold T hT oT).sign ξ = 1 := by
  have hf : Finset.univ.image ξ.1 ∈ T.complex.faces ∧ (Finset.univ.image ξ.1).card = 5 :=
    ⟨ξ.2.2, ξ.card_vertices⟩
  rw [mem_orientedTuples, tupleSign_eq_one_of_strictMono fun _ _ h => (ξ.2.1 _ _ h).1]
  simp only [facetSign, mem_topFacets, ξ.injective, hf, true_and, and_self]
  exact eq_comm

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  [Fintype ι] [Nonempty ι] {J : ι → C}
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (oT : T.Orientation 4)
  (f : (Fin 3 → Fin T.numVertices) → ι) (j : (Fin 4 → Fin T.numVertices) → Fin (frameSize k J))

/-- The map of a tetrahedron that the labels and indices select. -/
noncomputable def upOfIndex (τ : (orderedComplex T).Simplex 3) :
    UpSpace J (M := combinatorialFourManifold T hT oT) (fun σ => f σ.1) τ :=
  (canonicalFrames k J _ _ _ _).vec (j τ.1)

/-- The dual map of a tetrahedron that the labels and indices select. -/
noncomputable def downOfIndex (τ : (orderedComplex T).Simplex 3) :
    DownSpace J (M := combinatorialFourManifold T hT oT) (fun σ => f σ.1) τ :=
  (canonicalFrames k J _ _ _ _).dual (j τ.1)

omit [Nonempty ι] in
/-- The factor of a 4-simplex is its network. -/
theorem term_eq_networkValue (ξ : (orderedComplex T).Simplex 4) :
    term (decide (ξ.1 ∈ orientedTuples (topFacets T) (facetSign oT)))
        (fun _ => canonicalFrames k J) f j ξ.1 =
      networkValue k J (M := combinatorialFourManifold T hT oT) (fun σ => f σ.1)
        (upOfIndex hT oT f j) (downOfIndex hT oT f j) ξ := by
  unfold networkValue
  split_ifs with h
  · rw [decide_eq_true ((mem_orientedTuples_iff hT oT ξ).2 h)]
    rfl
  · rw [decide_eq_false (mt (mem_orientedTuples_iff hT oT ξ).1 h)]
    rfl

omit [Nonempty ι] in
/-- For fixed labels the sum over the indices is the sum over bases of the maps of the
tetrahedra. -/
theorem sum_prod_term_eq (hpure : ∀ s ∈ T.complex.faces, ∃ t ∈ T.complex.faces, t.card = 5 ∧ s ⊆ t)
    (g : (combinatorialFourManifold T hT oT).Simplex 2 → ι) (hg : g = fun σ => f σ.1) :
    (sumOn (Facets.faces (orientedTuples (topFacets T) (facetSign oT)) 4)
      (fun j => ∏ t ∈ Facets.faces (orientedTuples (topFacets T) (facetSign oT)) 5,
        term (decide (t ∈ orientedTuples (topFacets T) (facetSign oT)))
          (fun _ => canonicalFrames k J) f j t) fun _ => 0) =
      ∑ p : ∀ τ, Fin (finrank k (UpSpace J g τ)), ∏ ξ, networkValue k J g
        (fun τ => finBasis k (UpSpace J g τ) (p τ))
        (fun τ => traceDual (finBasis k (UpSpace J g τ)) (p τ)) ξ := by
  classical
  subst hg
  set P := orientedTuples (topFacets T) (facetSign oT)
  set M := combinatorialFourManifold T hT oT
  let e := facesEquiv hpure (facetSign oT) 3
  have hle : ∀ τ : M.Simplex 3,
      finrank k (UpSpace J (M := M) (fun σ => f σ.1) τ) ≤ frameSize k J := fun τ =>
    Nat.le_succ_of_le (Finset.le_sup (f := fun p : ι × ι × ι × ι =>
      finrank k (J p.1 ⊗ J p.2.1 ⟶ J p.2.2.1 ⊗ J p.2.2.2)) (Finset.mem_univ (_, _, _, _)))
  have hfaces : ∀ j, ∏ t ∈ Facets.faces P 5,
      term (decide (t ∈ P)) (fun _ => canonicalFrames k J) f j t =
        ∏ ξ, networkValue k J (M := M) (fun σ => f σ.1) (upOfIndex hT oT f j)
          (downOfIndex hT oT f j) ξ := fun j => by
    rw [← Finset.prod_coe_sort, ← (facesEquiv hpure (facetSign oT) 4).prod_comp]
    exact Finset.prod_congr rfl fun ξ _ => term_eq_networkValue hT oT f j ξ
  simp only [sumOn, hfaces]
  symm
  refine Fintype.sum_of_injective (fun p q => Fin.castLE (hle _) (p (e.symm q)))
    (fun p p' h => funext fun τ => ?_) _ _ (fun y hy => ?_) fun p => ?_
  · have h' := congrFun h (e τ)
    rw [Fin.ext_iff] at h'
    exact Fin.ext h'
  · -- an index beyond the dimension gives a zero map
    obtain ⟨τ, hτ⟩ : ∃ τ, ¬ (y (e τ) : ℕ) < finrank k (UpSpace J (M := M) (fun σ => f σ.1) τ) := by
      by_contra hc
      push Not at hc
      refine hy ⟨fun τ => ⟨y (e τ), hc τ⟩, funext fun q => ?_⟩
      obtain ⟨τ, rfl⟩ := e.surjective q
      exact Fin.ext rfl
    set j := Function.updateFinset (fun _ => (0 : Fin (frameSize k J))) (Facets.faces P 4) y
    have hj : j τ.1 = y (e τ) := dif_pos (e τ).2
    have h0 : upOfIndex hT oT f j τ = 0 := by
      rw [upOfIndex, hj]
      exact dif_neg hτ
    have hlin := (prod_networkValue_linear (k := k) (J := J) (M := M) (upOfIndex hT oT f j)
      (downOfIndex hT oT f j) τ).1
    have hup : Function.update (upOfIndex hT oT f j) τ 0 = upOfIndex hT oT f j := by
      rw [← h0]
      exact Function.update_eq_self τ _
    have hz : ∏ ξ, networkValue k J (M := M) (fun σ => f σ.1)
        (Function.update (upOfIndex hT oT f j) τ 0) (downOfIndex hT oT f j) ξ = 0 := hlin.map_zero
    refine Eq.trans ?_ hz
    exact congrArg (fun U => ∏ ξ, networkValue k J (M := M) (fun σ => f σ.1) U
      (downOfIndex hT oT f j) ξ) hup.symm
  · refine Finset.prod_congr rfl fun ξ _ => ?_
    set j := Function.updateFinset (fun _ => (0 : Fin (frameSize k J))) (Facets.faces P 4)
      fun q => Fin.castLE (hle (e.symm q)) (p (e.symm q))
    have hj : ∀ τ, (j τ.1 : ℕ) = p τ := fun τ => by
      rw [show j τ.1 = _ from dif_pos (e τ).2]
      rfl
    congr 1 <;> funext τ
    · refine Eq.symm ((dif_pos (lt_of_eq_of_lt (hj τ) (p τ).isLt)).trans ?_)
      exact congrArg (fun r => finBasis k (UpSpace J (M := M) (fun σ => f σ.1) τ) r)
        (Fin.ext (hj τ))
    · refine Eq.symm ((dif_pos (lt_of_eq_of_lt (hj τ) (p τ).isLt)).trans ?_)
      exact congrArg (fun r => traceDual (finBasis k (UpSpace J (M := M) (fun σ => f σ.1) τ)) r)
        (Fin.ext (hj τ))

/-- **The state sum of a triangulated combinatorial 4-manifold is the sum of the family of its
oriented 4-simplices.** -/
theorem craneYetterSum_eq_facetSum [DecidableEq ι] (hJ : IsCompleteSimpleFamily k J)
    (B : VertexBases k J)
    (hpure : ∀ s ∈ T.complex.faces, ∃ t ∈ T.complex.faces, t.card = 5 ∧ s ⊆ t) :
    craneYetterSum k J (combinatorialFourManifold T hT oT) B =
      facetSum k J (orientedTuples (topFacets T) (facetSign oT)) := by
  classical
  set M := combinatorialFourManifold T hT oT
  set P := orientedTuples (topFacets T) (facetSign oT)
  rw [craneYetterSum_eq_sum_networkValue hJ B (b := fun g τ => finBasis k (UpSpace J g τ))]
  have hcard : ∀ n, (Facets.faces P (n + 1)).card = Fintype.card (M.Simplex n) := fun n =>
    ((Fintype.card_congr (facesEquiv hpure (facetSign oT) n)).trans (Fintype.card_coe _)).symm
  rw [facetSum, facetSumWith, hcard 0, hcard 1]
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  let e := facesEquiv hpure (facetSign oT) 2
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl ι)) _ _ fun g => ?_
  set f := Function.updateFinset (fun _ => Classical.arbitrary ι) (Facets.faces P 3)
    (e.arrowCongr (Equiv.refl ι) g) with hf
  have hg : g = fun σ => f σ.1 := funext fun σ => by
    rw [hf, show Function.updateFinset _ _ _ σ.1 = _ from dif_pos (e σ).2]
    exact (congrArg g (e.symm_apply_apply σ)).symm
  congr 1
  · rw [← Finset.prod_coe_sort (Facets.faces P 3)]
    exact Fintype.prod_equiv e _ _ fun σ => congrArg (fun a => qdim k (J a)) (congrFun hg σ)
  · exact (sum_prod_term_eq hT oT f hpure g hg).symm

end CraneYetter.Bridge
