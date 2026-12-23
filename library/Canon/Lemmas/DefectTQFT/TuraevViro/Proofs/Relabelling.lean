import Canon.DefectTQFT.Orbifold.Proofs.Family.Coherence
import Canon.DefectTQFT.Orbifold.Proofs.Family.Renumber
import Canon.Lemmas.DefectTQFT.TuraevViro.Renumbering

/-!
# The state sum of a bordism with a relabelled outgoing end

The outgoing end of a triangulated bordism is given another parametrisation and another numbering of
its vertices, which keeps their order within the simplices. The state sum of the new bordism is that
of the old one, with the colourings of the outgoing end read through the correspondence.

## Main results

* `DefectTQFT.FullEndsTriangulation.exists_relabelOut`: the renumbered triangulation.
* `DefectTQFT.exists_stateSum_relabelOut`: the state sums.
-/

open PreAbstractSimplicialComplex Function Set
open scoped Manifold ContDiff

universe u v u₁ w

noncomputable section

namespace DefectTQFT

/-- A map of the vertices of two triangulations which keeps their order within the simplices and
covers a map of the spaces carries the simplices to simplices. -/
theorem toSingular_eq_of_isOrdEmbedding {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {T : TriangulationB M} {T' : TriangulationB M'} {g : Fin T.numVertices → Fin T'.numVertices}
    {j : M → M'} (hg : IsOrdEmbedding g T.complex.toPreAbstractSimplicialComplex
      T'.complex.toPreAbstractSimplicialComplex)
    (happly : ∀ (y : T.complex.stdRealization) (y' : T'.complex.stdRealization),
      (∀ v, (y' : Fin T'.numVertices → ℝ) (g v) = (y : Fin T.numVertices → ℝ) v) →
        T'.toHomeomorph y' = j (T.toHomeomorph y))
    {d : ℕ} (s : T.Simplex d) (s' : T'.Simplex d) (hs : s'.1 = s.1.image g)
    (t : stdSimplex ℝ (Fin (d + 1))) : s'.toSingular t = j (s.toSingular t) := by
  classical
  have hv : g ∘ s.vertex = s'.vertex := Finset.orderEmbOfFin_unique s'.2.2
    (fun a => hs ▸ Finset.mem_image_of_mem g (Finset.orderEmbOfFin_mem _ _ a)) fun a b hab =>
      hg.lt _ _ (s.vertex.strictMono hab) (T.down_closed _ s.2.1 _ (Finset.insert_subset
        (Finset.orderEmbOfFin_mem _ _ _) (Finset.singleton_subset_iff.2
          (Finset.orderEmbOfFin_mem _ _ _))) (Finset.insert_nonempty _ _))
  refine happly _ _ fun v => ?_
  show (stdSimplex.map s'.vertex t : Fin T'.numVertices → ℝ) (g v) =
    (stdSimplex.map s.vertex t : Fin T.numVertices → ℝ) v
  rw [stdSimplex.map_coe, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
  rw [← congrFun hv a, comp_apply, hg.injective.eq_iff]

/-- A correspondence of triangulations that keeps the order within the simplices is an isomorphism
of their complexes. -/
theorem EndIso.ordIso {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {T' : TriangulationB A} {T : TriangulationB B} {φ : A → B} (E : EndIso T' T φ)
    (hE : ∀ a b, a < b → {a, b} ∈ T'.faces → E.e a < E.e b) :
    OrdIso E.e T'.complex.toPreAbstractSimplicialComplex T.complex.toPreAbstractSimplicialComplex :=
  ⟨⟨E.e.injective, hE, fun s hs => (E.mem_iff s).2 hs⟩, fun s hs => ⟨s.image E.e.symm,
    (E.mem_iff _).1 (by rwa [Finset.image_image, E.e.self_comp_symm, Finset.image_id]),
    by rw [Finset.image_image, E.e.self_comp_symm, Finset.image_id]⟩⟩

variable {m : ℕ} {X Y P : BordismB.ClosedOrientedManifold m}

/-- A bordism has two triangulations with one incoming end and corresponding outgoing ends, whose
simplices correspond in the order of their vertices and with their signs. -/
theorem FullEndsTriangulation.exists_relabelOut (W : BordismB X Y)
    (g : Y.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) (hg : Y.orientation.Preserves P.orientation g)
    {T₀ : TriangulationB X.carrier} {T₁ : TriangulationB Y.carrier} {T₂ : TriangulationB P.carrier}
    (h₀ : T₀.IsOfClass (𝓡 m) 1) (h₁ : T₁.IsOfClass (𝓡 m) 1) {φ : P.carrier → Y.carrier}
    (E : EndIso T₂ T₁ φ) (hφ : ∀ x, g.symm x = φ x)
    (hE : ∀ a b, a < b → {a, b} ∈ T₂.faces → E.e a < E.e b) :
    ∃ (A : FullEndsTriangulation W T₀ T₁) (B : FullEndsTriangulation (W.relabelOut g hg) T₀ T₂)
      (f : Fin B.T.numVertices → Fin A.T.numVertices),
      OrdIso f B.T.complex.toPreAbstractSimplicialComplex
        A.T.complex.toPreAbstractSimplicialComplex ∧
      (∀ v, f (B.ι₀ v) = A.ι₀ v) ∧ (∀ v, f (B.ι₁ v) = A.ι₁ (E.e v)) ∧
      ∀ (s : B.T.Simplex (m + 1)) (s' : A.T.Simplex (m + 1)), s'.1 = s.1.image f →
        A.sign s' = B.sign s := by
  classical
  obtain ⟨A₀⟩ := exists_triangulation_fullEnds W h₀ h₁
  obtain ⟨A, hA₀, hA₁⟩ := A₀.exists_endsFirst
  have hj₁ : Injective fun u => A.ι₁ (E.e u) := A.strictMono₁.injective.comp E.e.injective
  let key : Fin A.T.numVertices → ℕ ×ₗ ℕ := fun v =>
    if h : v ∈ range A.ι₀ then toLex (0, (h.choose : ℕ))
    else if h' : v ∈ range fun u => A.ι₁ (E.e u) then toLex (1, (h'.choose : ℕ))
      else toLex (2, (v : ℕ))
  have k₀ : ∀ u, key (A.ι₀ u) = toLex (0, (u : ℕ)) := fun u => by
    have h : A.ι₀ u ∈ range A.ι₀ := mem_range_self u
    simp only [key, dif_pos h]
    rw [A.strictMono₀.injective h.choose_spec]
  have k₁ : ∀ u, key (A.ι₁ (E.e u)) = toLex (1, (u : ℕ)) := fun u => by
    have h : A.ι₁ (E.e u) ∈ range fun u => A.ι₁ (E.e u) := mem_range_self u
    have hn : A.ι₁ (E.e u) ∉ range A.ι₀ := fun ⟨w, hw⟩ => A.ne w (E.e u) hw
    simp only [key, dif_neg hn, dif_pos h]
    rw [hj₁ h.choose_spec]
  have k₂ : ∀ v, v ∉ range A.ι₀ → v ∉ range A.ι₁ → key v = toLex (2, (v : ℕ)) := fun v h h' => by
    have h'' : v ∉ range fun u => A.ι₁ (E.e u) := fun ⟨u, hu⟩ => h' ⟨_, hu⟩
    simp only [key, dif_neg h, dif_neg h'']
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono (fun v => toLex (key v, v))
    fun a b h => (Prod.ext_iff.1 (toLex.injective h)).2
  have hlt : ∀ {a b}, key a < key b → σ a < σ b := fun h =>
    hσ _ _ (Prod.Lex.lt_iff.2 (Or.inl h))
  have hkey : ∀ a b, a < b → {a, b} ∈ A.T.faces → key a < key b := fun a b hab hm => by
    by_cases ha : a ∈ range A.ι₀
    · obtain ⟨a, rfl⟩ := ha
      by_cases hb : b ∈ range A.ι₀
      · obtain ⟨b, rfl⟩ := hb
        rw [k₀, k₀]
        exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, A.strictMono₀.lt_iff_lt.1 hab⟩)
      by_cases hb' : b ∈ range A.ι₁
      · obtain ⟨b, rfl⟩ := hb'
        obtain ⟨b, rfl⟩ := E.e.surjective b
        rw [k₀, k₁]
        exact Prod.Lex.lt_iff.2 (Or.inl Nat.one_pos)
      · rw [k₀, k₂ b hb hb']
        exact Prod.Lex.lt_iff.2 (Or.inl Nat.two_pos)
    have hb : b ∉ range A.ι₀ := fun ⟨u, hu⟩ => (hA₀ u a ha).not_gt (hu ▸ hab)
    by_cases ha' : a ∈ range A.ι₁
    · obtain ⟨a, rfl⟩ := ha'
      obtain ⟨a, rfl⟩ := E.e.surjective a
      rw [k₁]
      by_cases hb' : b ∈ range A.ι₁
      · obtain ⟨b, rfl⟩ := hb'
        obtain ⟨b, rfl⟩ := E.e.surjective b
        rw [k₁]
        refine Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, lt_of_not_ge fun hba => ?_⟩)
        have hm' : {a, b} ∈ T₂.faces := (E.mem_iff _).1 ((A.mem_iff₁ _).1 (by
          simpa only [Finset.image_insert, Finset.image_singleton] using hm))
        rcases hba.lt_or_eq with h | h
        · exact (A.strictMono₁ (hE b a h (Finset.pair_comm a b ▸ hm'))).not_gt hab
        · exact hab.ne (by rw [Fin.ext h])
      · rw [k₂ b hb hb']
        exact Prod.Lex.lt_iff.2 (Or.inl Nat.one_lt_two)
    have hb' : b ∉ range A.ι₁ := fun ⟨u, hu⟩ => (hA₁ u a ha ha').not_gt (hu ▸ hab)
    rw [k₂ a ha ha', k₂ b hb hb']
    exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, hab⟩)
  let B : FullEndsTriangulation (W.relabelOut g hg) T₀ T₂ :=
    A.transport (W' := W.relabelOut g hg) (Diffeomorph.refl _ _ _) (EndIso.refl T₀ fun _ => rfl) E
      (fun _ => rfl) (fun x => congrArg W.outEnd (hφ x).symm) σ
      (fun a b h => hlt (by
        show key (A.ι₀ a) < key (A.ι₀ b)
        rw [k₀, k₀]
        exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, h⟩)))
      (fun a b h => hlt (by
        rw [k₁, k₁]
        exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, h⟩)))
  have hB : ∀ s : Finset (Fin A.T.numVertices), s ∈ B.T.faces ↔ s.image σ.symm ∈ A.T.faces :=
    fun s => iff_of_eq (congrArg (· ∈ A.T.faces) (Finset.map_eq_image σ.symm.toEmbedding s))
  have hf : OrdIso σ.symm B.T.complex.toPreAbstractSimplicialComplex
      A.T.complex.toPreAbstractSimplicialComplex :=
    { injective := σ.symm.injective
      lt := fun x y hxy hm => by
        have hm' : {σ.symm x, σ.symm y} ∈ A.T.faces := by
          simpa only [Finset.image_insert, Finset.image_singleton] using (hB _).1 hm
        refine lt_of_not_ge fun hyx => ?_
        rcases hyx.lt_or_eq with h | h
        · have := hlt (hkey _ _ h (Finset.pair_comm (σ.symm x) (σ.symm y) ▸ hm'))
          rw [σ.apply_symm_apply, σ.apply_symm_apply] at this
          exact this.not_gt hxy
        · exact hxy.ne (σ.symm.injective h.symm)
      mem := fun s hs => (hB s).1 hs
      exists_image := fun s hs => ⟨s.image σ, (hB _).2 (by
        rwa [Finset.image_image, σ.symm_comp_self, Finset.image_id]), by
        rw [Finset.image_image, σ.symm_comp_self, Finset.image_id]⟩ }
  refine ⟨A, B, σ.symm, hf, fun v => σ.symm_apply_apply _, fun v => σ.symm_apply_apply _,
    fun s s' hs => ?_⟩
  exact B.isOfClass.sign_eq_of_injective A.isOfClass B.isFundamentalCycle_sign
    A.isFundamentalCycle_sign (f := (id : W.carrier → W.carrier)) contMDiff_id injective_id
    (fun x _ => Manifold.Orientation.preservesAt_id _ x)
    (toSingular_eq_of_isOrdEmbedding hf.toIsOrdEmbedding (fun y y' h =>
      (reindex_apply A.T σ y' y fun v =>
        (h (σ v)).symm.trans (congrArg y'.1 (σ.symm_apply_apply v))).symm) s s' hs)

section StateSum

open CategoryTheory

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {N : ℕ} (S : Fin N → {Y : C // IsSimpleObject k Y})
  {X Y P : BordismB.ClosedOrientedManifold 2}

/-- The identity restricts a colouring to itself. -/
theorem restricts_id {τ : OrderedTriangulation X} (c : τ.Colouring k S) : Restricts id c c :=
  ⟨fun e e' h => by rw [show e' = e from Subtype.ext h],
    fun t t' h => by rw [show t' = t from Subtype.ext h]⟩

/-- **Relabelling.**  For a numbering of the new outgoing end which keeps the order of the vertices
within the simplices, some triangulations of a bordism and of the relabelled one have the same state
sum, read through the correspondence of the vertices. -/
theorem exists_stateSum_relabelOut (W : BordismB X Y) (g : Y.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P.carrier)
    (hg : Y.orientation.Preserves P.orientation g) (τ : OrderedTriangulation X)
    {τ₁ : OrderedTriangulation Y} {τ₂ : OrderedTriangulation P} {φ : P.carrier → Y.carrier}
    (E : EndIso τ₂.toTriangulation τ₁.toTriangulation φ) (hφ : ∀ x, g.symm x = φ x)
    (hE : ∀ a b, a < b → {a, b} ∈ τ₂.toTriangulation.faces → E.e a < E.e b) :
    ∃ (t : BordismTriangulation W τ τ₁) (t' : BordismTriangulation (W.relabelOut g hg) τ τ₂),
      ∀ (c : τ.Colouring k S) (c₁ : τ₁.Colouring k S) (c₂ : τ₂.Colouring k S),
        Restricts E.e c₁ c₂ → t'.stateSum S c₂ c = t.stateSum S c₁ c := by
  obtain ⟨A, B, f, hf, hin, hout, hsign⟩ := FullEndsTriangulation.exists_relabelOut W g hg
    τ.isOfClass τ₁.isOfClass E hφ hE
  refine ⟨A.toBordismTriangulation, B.toBordismTriangulation, fun c c₁ c₂ h => ?_⟩
  refine (BordismTriangulation.stateSum_eq_of_ordIso S B.toBordismTriangulation
    A.toBordismTriangulation (e₁ := id) hf
    ⟨⟨injective_id, fun _ _ h _ => h, fun s hs => by rwa [Finset.image_id]⟩,
      fun s hs => ⟨s, hs, Finset.image_id⟩⟩
    (E.ordIso hE) hin hout hsign (restricts_id S c) h).symm

end StateSum

end DefectTQFT

end
