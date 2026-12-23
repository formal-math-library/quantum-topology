import Canon.DefectTQFT.FusionStateSum.Bordism
import Canon.Lemmas.FurtherTheory.TuraevViro.GluingSum
import Canon.Lemmas.FurtherTheory.TuraevViro.Oriented

/-!
# The state sum of a renumbered triangulation

The Turaev–Viro state sum of a triangulated bordism depends on the order of the vertices within the
simplices alone: a bijection of the vertices of two triangulated bordisms which carries simplices to
simplices, in the order of their vertices, and keeps the signs carries one state sum to the other.

## Main results

* `DefectTQFT.OrdIso.bijective_restrictEnd`: the colourings of isomorphic complexes.
* `DefectTQFT.BordismTriangulation.stateSum_eq_of_ordIso`: the state sums.
-/

open CategoryTheory PreAbstractSimplicialComplex FurtherTheory FurtherTheory.StateSumBases

universe u v u₁ w

noncomputable section

namespace DefectTQFT

/-- An isomorphism of complexes with ordered simplices: it carries the simplices of one to those of
the other, in the order of their vertices. -/
structure OrdIso {V V' : Type*} [LT V] [LT V'] [DecidableEq V] [DecidableEq V'] (f : V → V')
    (K : PreAbstractSimplicialComplex V) (K' : PreAbstractSimplicialComplex V') : Prop
    extends IsOrdEmbedding f K K' where
  exists_image : ∀ s ∈ K'.faces, ∃ r ∈ K.faces, r.image f = s

namespace OrdIso

variable {V V' : Type} [LinearOrder V] [LinearOrder V'] {f : V → V'}
  {K : PreAbstractSimplicialComplex V} {K' : PreAbstractSimplicialComplex V'} (h : OrdIso f K K')
include h

/-- The edges correspond. -/
theorem bijective_edge : Function.Bijective (OrdEdge.push h.toIsOrdEmbedding) :=
  ⟨OrdEdge.push_injective _, fun e =>
    have ⟨_, hs, hs'⟩ := h.exists_image _ e.2.2
    h.exists_push_edge e hs hs'⟩

/-- The tetrahedra correspond. -/
theorem bijective_tetrahedron : Function.Bijective (OrdTetrahedron.push h.toIsOrdEmbedding) :=
  ⟨OrdTetrahedron.push_injective _, fun σ =>
    have ⟨_, hs, hs'⟩ := h.exists_image _ σ.2.2.2.2
    h.exists_push_tetrahedron σ hs hs'⟩

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {J : Type w} [Fintype J] {S : J → {Y : C // IsSimpleObject k Y}}

/-- The colourings correspond. -/
theorem bijective_restrictEnd : Function.Bijective
    (restrictEnd (k := k) (S := S) (isEnd_of_isOrdEmbedding h.toIsOrdEmbedding)) := by
  have hg : IsGluing (⊥ : PreAbstractSimplicialComplex (Fin 0)) K
      (⊥ : PreAbstractSimplicialComplex (Fin 0)) K' Fin.elim0 id f Fin.elim0 :=
    { left₀ := ⟨Function.injective_of_subsingleton _, nofun, nofun⟩
      right₀ := ⟨Function.injective_of_subsingleton _, nofun, nofun⟩
      left := h.toIsOrdEmbedding
      right := ⟨Function.injective_of_subsingleton _, nofun, nofun⟩
      comm := nofun
      exists_mem := fun s hs => Or.inl (h.exists_image s hs)
      inter := nofun
      card_le := nofun }
  refine ⟨fun c c' hc => restrictEnd_injective hg hc (Sigma.ext (funext nofun)
    (Function.hfunext rfl nofun)), fun a => ?_⟩
  obtain ⟨c, hc, -⟩ := exists_restrictEnd_eq hg a ⟨nofun, nofun⟩
    (Sigma.ext (funext nofun) (Function.hfunext rfl nofun))
  exact ⟨c, hc⟩

end OrdIso

section Bordism

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {N : ℕ} (S : Fin N → {Y : C // IsSimpleObject k Y})

/-- An isomorphism of the complexes of two triangulations is a bijection of their vertices. -/
theorem OrdIso.numVertices_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : TriangulationB X} {T' : TriangulationB Y} {f : Fin T.numVertices → Fin T'.numVertices}
    (h : OrdIso f T.complex.toPreAbstractSimplicialComplex
      T'.complex.toPreAbstractSimplicialComplex) : T.numVertices = T'.numVertices := by
  have hf : Function.Bijective f := ⟨h.injective, fun v => by
    obtain ⟨r, -, hr⟩ := h.exists_image {v} (T'.complex.singleton_mem v)
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (hr ▸ Finset.mem_singleton_self v)
    exact ⟨x, hx⟩⟩
  simpa using Fintype.card_of_bijective hf

variable {X Y X' Y' : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {W' : BordismB X' Y'}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {τ₁' : OrderedTriangulation X'}
  {τ₂' : OrderedTriangulation Y'}

/-- **Renumbering.**  The state sums of two triangulated bordisms whose simplices correspond, in the
order of their vertices and with their signs, are equal when the colourings of the ends are read
through the correspondence. -/
theorem BordismTriangulation.stateSum_eq_of_ordIso (t : BordismTriangulation W τ₁ τ₂)
    (t' : BordismTriangulation W' τ₁' τ₂')
    {f : Fin t.toTriangulation.numVertices → Fin t'.toTriangulation.numVertices}
    {e₁ : Fin τ₁.toTriangulation.numVertices → Fin τ₁'.toTriangulation.numVertices}
    {e₂ : Fin τ₂.toTriangulation.numVertices → Fin τ₂'.toTriangulation.numVertices}
    (hf : OrdIso f t.toTriangulation.complex.toPreAbstractSimplicialComplex
      t'.toTriangulation.complex.toPreAbstractSimplicialComplex)
    (h₁ : OrdIso e₁ τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex
      τ₁'.toTriangulation.complex.toPreAbstractSimplicialComplex)
    (h₂ : OrdIso e₂ τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex
      τ₂'.toTriangulation.complex.toPreAbstractSimplicialComplex)
    (hin : ∀ v, f (t.inVertex v) = t'.inVertex (e₁ v))
    (hout : ∀ v, f (t.outVertex v) = t'.outVertex (e₂ v))
    (hsign : ∀ (s : t.toTriangulation.Simplex 3) (s' : t'.toTriangulation.Simplex 3),
      s'.1 = s.1.image f → t'.sign s' = t.sign s)
    {c₁ : τ₁'.Colouring k S} {d₁ : τ₁.Colouring k S} (hc₁ : Restricts e₁ c₁ d₁)
    {c₂ : τ₂'.Colouring k S} {d₂ : τ₂.Colouring k S} (hc₂ : Restricts e₂ c₂ d₂) :
    t'.stateSum S c₂ c₁ = t.stateSum S d₂ d₁ := by
  classical
  obtain rfl := (restricts_iff_restrictEnd_eq (isEnd_of_isOrdEmbedding h₁.toIsOrdEmbedding) _ _).1
    hc₁
  obtain rfl := (restricts_iff_restrictEnd_eq (isEnd_of_isOrdEmbedding h₂.toIsOrdEmbedding) _ _).1
    hc₂
  have hinE : Lines.IsEnd t.inVertex t.toTriangulation.complex.toPreAbstractSimplicialComplex
      τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex :=
    ⟨t.strictMono_inVertex.injective, fun _ _ h _ => t.strictMono_inVertex h, t.inVertex_mem⟩
  have hinE' : Lines.IsEnd t'.inVertex t'.toTriangulation.complex.toPreAbstractSimplicialComplex
      τ₁'.toTriangulation.complex.toPreAbstractSimplicialComplex :=
    ⟨t'.strictMono_inVertex.injective, fun _ _ h _ => t'.strictMono_inVertex h, t'.inVertex_mem⟩
  have houtE : Lines.IsEnd t.outVertex t.toTriangulation.complex.toPreAbstractSimplicialComplex
      τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex :=
    ⟨t.strictMono_outVertex.injective, fun _ _ h _ => t.strictMono_outVertex h, t.outVertex_mem⟩
  have houtE' : Lines.IsEnd t'.outVertex t'.toTriangulation.complex.toPreAbstractSimplicialComplex
      τ₂'.toTriangulation.complex.toPreAbstractSimplicialComplex :=
    ⟨t'.strictMono_outVertex.injective, fun _ _ h _ => t'.strictMono_outVertex h,
      t'.outVertex_mem⟩
  have key₁ : ∀ c : t'.Colouring k S, Restricts t'.inVertex c c₁ ↔
      Restricts t.inVertex (restrictEnd (isEnd_of_isOrdEmbedding hf.toIsOrdEmbedding) c)
        (restrictEnd (isEnd_of_isOrdEmbedding h₁.toIsOrdEmbedding) c₁) := fun c => by
    rw [← restricts_comp_iff (isEnd_of_isOrdEmbedding hf.toIsOrdEmbedding) hinE,
      show f ∘ t.inVertex = t'.inVertex ∘ e₁ from funext hin,
      restricts_comp_iff hinE' (isEnd_of_isOrdEmbedding h₁.toIsOrdEmbedding),
      restricts_iff_restrictEnd_eq hinE',
      restricts_iff_restrictEnd_eq (isEnd_of_isOrdEmbedding h₁.toIsOrdEmbedding),
      h₁.bijective_restrictEnd.injective.eq_iff]
  have key₂ : ∀ c : t'.Colouring k S, Restricts t'.outVertex c c₂ ↔
      Restricts t.outVertex (restrictEnd (isEnd_of_isOrdEmbedding hf.toIsOrdEmbedding) c)
        (restrictEnd (isEnd_of_isOrdEmbedding h₂.toIsOrdEmbedding) c₂) := fun c => by
    rw [← restricts_comp_iff (isEnd_of_isOrdEmbedding hf.toIsOrdEmbedding) houtE,
      show f ∘ t.outVertex = t'.outVertex ∘ e₂ from funext hout,
      restricts_comp_iff houtE' (isEnd_of_isOrdEmbedding h₂.toIsOrdEmbedding),
      restricts_iff_restrictEnd_eq houtE',
      restricts_iff_restrictEnd_eq (isEnd_of_isOrdEmbedding h₂.toIsOrdEmbedding),
      h₂.bijective_restrictEnd.injective.eq_iff]
  have hP : ∀ σ : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      f ∘ σ.toFun ∈ t'.toTriangulation.signedOrderings (fun s => -t'.sign s) ↔
        σ.toFun ∈ t.toTriangulation.signedOrderings fun s => -t.sign s := fun σ => by
    rw [← OrdTetrahedron.toFun_push hf.toIsOrdEmbedding, toFun_mem_signedOrderings_neg,
      toFun_mem_signedOrderings_neg, hsign (t.toTriangulation.ordTetrahedronEquiv σ)]
    change ({f _, f _, f _, f _} : Finset _) = Finset.image f {_, _, _, _}
    simp only [Finset.image_insert, Finset.image_singleton]
  unfold BordismTriangulation.stateSum
  refine if_congr Iff.rfl ?_ rfl
  refine congrArg₂ (· * ·) (congrArg₂ (· / ·) (congrArg (_ ^ ·) h₂.numVertices_eq.symm) ?_)
    (congrArg₂ (· * ·) (congrArg (_ ^ ·) hf.numVertices_eq.symm) ?_)
  · exact (finprod_eq_of_bijective _ h₂.bijective_edge fun _ => rfl).symm
  · refine Fintype.sum_bijective _ hf.bijective_restrictEnd _ _ fun c => ?_
    refine if_congr (and_congr (key₁ c) (key₂ c)) (congrArg₂ (· * ·) ?_ ?_) rfl
    · exact (finprod_eq_of_bijective _ hf.bijective_edge fun _ => rfl).symm
    · exact (finprod_eq_of_bijective _ hf.bijective_tetrahedron fun σ =>
        tetrahedronWeight_push _ hf.toIsOrdEmbedding (hP σ) (fun e => S (c.1 e).1) c.2).symm

end Bordism

end DefectTQFT

end
