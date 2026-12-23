import Canon.Lemmas.DefectTQFT.TuraevViro.Proofs.Operations
import Canon.Lemmas.DefectTQFT.TuraevViro.Proofs.Relabelling

/-!
# The state sums of the coherence bordisms

The associator, the unitors and the symmetry of the bordism category are identities with another
parametrisation of the outgoing end.  Their Turaev–Viro state sums are products of state sums of
cylinders over the parts.

## Main results

* `DefectTQFT.stateSum_relabelOut`: another parametrisation of the outgoing end.
* `DefectTQFT.stateSum_associator`, `DefectTQFT.stateSum_leftUnitor`,
  `DefectTQFT.stateSum_rightUnitor`, `DefectTQFT.stateSum_braiding`
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex FurtherTheory
open FurtherTheory.StateSumBases BordismB.ClosedOrientedManifold
open scoped Manifold ContDiff

universe u v u₁ w

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

section Restricts

variable {J : Type w} [Fintype J] {S : J → {Y : C // IsSimpleObject k Y}}
  {V V₁ U : Type} [LinearOrder V] [LinearOrder V₁] [LinearOrder U]
  {K : PreAbstractSimplicialComplex V} {K₁ : PreAbstractSimplicialComplex V₁}
  {L : PreAbstractSimplicialComplex U} {f : V₁ → V} {j : U → V₁}
  {c : Colouring k S K fun _ => Finset.univ} {c₁ : Colouring k S K₁ fun _ => Finset.univ}
  {d : Colouring k S L fun _ => Finset.univ}

/-- The restriction of a restriction. -/
theorem Restricts.comp (hf : Lines.IsEnd f K K₁) (hj : Lines.IsEnd j K₁ L) (h : Restricts f c c₁)
    (h' : Restricts j c₁ d) {g : U → V} (hg : ∀ u, f (j u) = g u) : Restricts g c d := by
  obtain rfl := (restricts_iff_restrictEnd_eq hf _ _).1 h
  exact (funext hg : f ∘ j = g) ▸ (restricts_comp_iff hf hj _ _).2 h'

/-- A restriction along a composite factors. -/
theorem Restricts.of_comp (hf : Lines.IsEnd f K K₁) (hj : Lines.IsEnd j K₁ L)
    (h : Restricts f c c₁) {g : U → V} (hg : ∀ u, f (j u) = g u) (h' : Restricts g c d) :
    Restricts j c₁ d := by
  obtain rfl := (restricts_iff_restrictEnd_eq hf _ _).1 h
  exact (restricts_comp_iff hf hj _ _).1 ((funext hg : f ∘ j = g) ▸ h')

end Restricts

/-- The end of an end. -/
theorem Lines.IsEnd.comp {V V₁ U : Type} [LinearOrder V] [LinearOrder V₁] [LinearOrder U]
    {K : PreAbstractSimplicialComplex V} {K₁ : PreAbstractSimplicialComplex V₁}
    {L : PreAbstractSimplicialComplex U} {f : V₁ → V} {j : U → V₁} (hf : Lines.IsEnd f K K₁)
    (hj : Lines.IsEnd j K₁ L) : Lines.IsEnd (f ∘ j) K L :=
  ⟨hf.1.comp hj.1, fun a b h hm => hf.2.1 _ _ (hj.2.1 a b h hm)
    (by simpa only [Finset.image_insert, Finset.image_singleton] using hj.2.2 _ hm),
    fun s hs => by simpa only [Finset.image_image] using hf.2.2 _ (hj.2.2 s hs)⟩

variable {N : ℕ} {S : Fin N → {Y : C // IsSimpleObject k Y}}
  {X Y Z P : BordismB.ClosedOrientedManifold 2}

/-- The first part of a disjoint union of triangulations is embedded in it. -/
theorem isEnd_inlV {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (T₁ : TriangulationB A)
    (T₂ : TriangulationB B) : Lines.IsEnd inlV (T₁.sum T₂).complex.toPreAbstractSimplicialComplex
      T₁.complex.toPreAbstractSimplicialComplex :=
  ⟨strictMono_inlV.injective, fun _ _ h _ => strictMono_inlV h, fun _ hs => image_inlV_mem.2 hs⟩

/-- The second part of a disjoint union of triangulations is embedded in it. -/
theorem isEnd_inrV {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (T₁ : TriangulationB A)
    (T₂ : TriangulationB B) : Lines.IsEnd inrV (T₁.sum T₂).complex.toPreAbstractSimplicialComplex
      T₂.complex.toPreAbstractSimplicialComplex :=
  ⟨strictMono_inrV.injective, fun _ _ h _ => strictMono_inrV h, fun _ hs => image_inrV_mem.2 hs⟩

/-- The exchange of the parts of a disjoint union keeps the order within the simplices. -/
theorem sumSwapEquiv_lt {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {T₁ : TriangulationB A} {T₂ : TriangulationB B} {x y : Fin (T₁.sum T₂).numVertices}
    (hxy : x < y) (hm : {x, y} ∈ (T₁.sum T₂).faces) :
    sumSwapEquiv T₁ T₂ x < sumSwapEquiv T₁ T₂ y := by
  rcases exists_inlV_or_inrV x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases exists_inlV_or_inrV y with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [sumSwapEquiv_inlV, sumSwapEquiv_inlV]
    exact strictMono_inrV (strictMono_inlV.lt_iff_lt.1 hxy)
  · exact (inrV_notMem_of_inlV_mem hm (a := x) (b := y) (by simp) (by simp)).elim
  · exact (inrV_notMem_of_inlV_mem hm (a := y) (b := x) (by simp) (by simp)).elim
  · rw [sumSwapEquiv_inrV, sumSwapEquiv_inrV]
    exact strictMono_inlV (strictMono_inrV.lt_iff_lt.1 hxy)

/-- The state sum of a triangulated bordism without points is `1`. -/
theorem stateSum_eq_one (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    {W : BordismB X Y} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    (t : BordismTriangulation W τ₁ τ₂) [hW : IsEmpty W.carrier] (c₂ : τ₂.Colouring k S)
    (c₁ : τ₁.Colouring k S) : t.stateSum S c₂ c₁ = 1 := by
  classical
  have h : IsEmpty (Fin t.toTriangulation.numVertices) := isEmpty_fin_numVertices _
  have h₁ : IsEmpty (Fin τ₁.toTriangulation.numVertices) := t.inVertex.isEmpty
  have h₂ : IsEmpty (Fin τ₂.toTriangulation.numVertices) := t.outVertex.isEmpty
  have : IsEmpty t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    ⟨fun e => h.elim e.1.1⟩
  have : IsEmpty t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    ⟨fun e => h.elim e.1.1⟩
  have : IsEmpty t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
    ⟨fun e => h.elim e.1.1⟩
  have : IsEmpty τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    ⟨fun e => h₂.elim e.1.1⟩
  let c : t.Colouring k S := ⟨isEmptyElim, isEmptyElim⟩
  have : Subsingleton (t.Colouring k S) := ⟨fun ⟨ℓ, s⟩ ⟨ℓ', s'⟩ => by
    obtain rfl : ℓ = ℓ' := Subsingleton.elim _ _
    exact congrArg _ (Subsingleton.elim _ _)⟩
  refine (if_pos ⟨hC, hS⟩).trans ?_
  rw [Fintype.sum_subsingleton _ c, if_pos ⟨⟨fun e => h₁.elim e.1.1, fun t => h₁.elim t.1.1⟩,
    ⟨fun e => h₂.elim e.1.1, fun t => h₂.elim t.1.1⟩⟩, finprod_of_isEmpty, finprod_of_isEmpty,
    finprod_of_isEmpty, (Fintype.card_fin _).symm.trans (Fintype.card_eq_zero_iff.2 h),
    (Fintype.card_fin _).symm.trans (Fintype.card_eq_zero_iff.2 h₂)]
  simp

section Laws

variable (hC : IsFiniteSemisimpleSpherical k C) (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
  (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))

include hdim

/-- **Relabelling**, for all triangulations. -/
theorem stateSum_relabelOut {W : BordismB X Y} {W' : BordismB X P}
    (g : Y.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P.carrier) (hg : Y.orientation.Preserves P.orientation g)
    (hW : BordismB.Hom.mk W' = BordismB.Hom.mk (W.relabelOut g hg)) {τ : OrderedTriangulation X}
    {τ₁ : OrderedTriangulation Y} {τ₂ : OrderedTriangulation P} {φ : P.carrier → Y.carrier}
    (E : EndIso τ₂.toTriangulation τ₁.toTriangulation φ) (hφ : ∀ x, g.symm x = φ x)
    (hE : ∀ a b, a < b → {a, b} ∈ τ₂.toTriangulation.faces → E.e a < E.e b)
    (t : BordismTriangulation W τ τ₁) (t' : BordismTriangulation W' τ τ₂) {c : τ.Colouring k S}
    {c₁ : τ₁.Colouring k S} {c₂ : τ₂.Colouring k S} (h : Restricts E.e c₁ c₂) :
    t'.stateSum S c₂ c = t.stateSum S c₁ c := by
  obtain ⟨s, s', hs⟩ := exists_stateSum_relabelOut S W g hg τ E hφ hE
  rw [t'.stateSum_eq_of_mk_eq hW hdim s', t.stateSum_eq_of_mk_eq rfl hdim s, hs c c₁ c₂ h]

include hC hS

/-- The state sum of a cylinder over a disjoint union. -/
theorem stateSum_cylinder_sum {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    {W₁ : BordismB X X} {W₂ : BordismB Y Y} {W : BordismB (X.sum Y) (X.sum Y)}
    (t₁ : BordismTriangulation W₁ τ₁ τ₁) (t₂ : BordismTriangulation W₂ τ₂ τ₂)
    (t : BordismTriangulation W (τ₁.sum τ₂) (τ₁.sum τ₂)) (h₁ : BordismB.Hom.mk W₁ = 𝟙 X)
    (h₂ : BordismB.Hom.mk W₂ = 𝟙 Y) (h : BordismB.Hom.mk W = 𝟙 (X ⊗ Y))
    {c c' : (τ₁.sum τ₂).Colouring k S} {a a' : τ₁.Colouring k S} {b b' : τ₂.Colouring k S}
    (ha : Restricts inlV c a) (hb : Restricts inrV c b) (ha' : Restricts inlV c' a')
    (hb' : Restricts inrV c' b') : t.stateSum S c c' = t₁.stateSum S a a' * t₂.stateSum S b b' :=
  BordismTriangulation.stateSum_of_tensorHom_eq_mk hC hdim hS
    ((congrArg₂ (fun f g => (f ⊗ₘ g : X ⊗ Y ⟶ X ⊗ Y)) h₁ h₂).trans
      ((id_tensorHom_id X Y).trans h.symm)) t t₁ t₂ ha' hb' ha hb

/-- The state sum of the associator. -/
theorem stateSum_associator {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    {τ₃ : OrderedTriangulation Z} {W : BordismB ((X.sum Y).sum Z) (X.sum (Y.sum Z))}
    (hW : BordismB.Hom.mk W = (α_ X Y Z).hom)
    (t : BordismTriangulation W ((τ₁.sum τ₂).sum τ₃) (τ₁.sum (τ₂.sum τ₃)))
    {W₁ : BordismB X X} (hW₁ : BordismB.Hom.mk W₁ = 𝟙 X) (t₁ : BordismTriangulation W₁ τ₁ τ₁)
    {W₂ : BordismB Y Y} (hW₂ : BordismB.Hom.mk W₂ = 𝟙 Y) (t₂ : BordismTriangulation W₂ τ₂ τ₂)
    {W₃ : BordismB Z Z} (hW₃ : BordismB.Hom.mk W₃ = 𝟙 Z) (t₃ : BordismTriangulation W₃ τ₃ τ₃)
    {c : (τ₁.sum (τ₂.sum τ₃)).Colouring k S} {r : (τ₂.sum τ₃).Colouring k S}
    {c' : ((τ₁.sum τ₂).sum τ₃).Colouring k S} {q' : (τ₁.sum τ₂).Colouring k S}
    {a a' : τ₁.Colouring k S} {b b' : τ₂.Colouring k S} {d d' : τ₃.Colouring k S}
    (ha : Restricts inlV c a) (hr : Restricts inrV c r) (hb : Restricts inlV r b)
    (hd : Restricts inrV r d) (hq' : Restricts inlV c' q') (hd' : Restricts inrV c' d')
    (ha' : Restricts inlV q' a') (hb' : Restricts inrV q' b') :
    t.stateSum S c c' = t₁.stateSum S a a' * t₂.stateSum S b b' * t₃.stateSum S d d' := by
  let E := (sumAssocEndIso τ₁.toTriangulation τ₂.toTriangulation τ₃.toTriangulation).symm
    (Equiv.sumAssoc _ _ _).symm (Equiv.symm_apply_apply _)
  have hE : ∀ a b, a < b → {a, b} ∈ (τ₁.sum (τ₂.sum τ₃)).toTriangulation.faces → E.e a < E.e b :=
    fun _ _ h _ => h
  have hEnd := isEnd_of_isOrdEmbedding (E.ordIso hE).toIsOrdEmbedding
  obtain ⟨e, he⟩ := (E.ordIso hE).bijective_restrictEnd.surjective c
  have he : Restricts E.e e c := (restricts_iff_restrictEnd_eq hEnd _ _).2 he
  have h12 := isEnd_inlV τ₁.toTriangulation τ₂.toTriangulation
  have h12' := isEnd_inrV τ₁.toTriangulation τ₂.toTriangulation
  have h12_3 := isEnd_inlV (τ₁.toTriangulation.sum τ₂.toTriangulation) τ₃.toTriangulation
  have h1_23 := isEnd_inlV τ₁.toTriangulation (τ₂.toTriangulation.sum τ₃.toTriangulation)
  have h1_23' := isEnd_inrV τ₁.toTriangulation (τ₂.toTriangulation.sum τ₃.toTriangulation)
  have h23 := isEnd_inlV τ₂.toTriangulation τ₃.toTriangulation
  have h23' := isEnd_inrV τ₂.toTriangulation τ₃.toTriangulation
  obtain ⟨q, hq⟩ : ∃ q : (τ₁.sum τ₂).Colouring k S, Restricts inlV e q :=
    ⟨_, (restricts_iff_restrictEnd_eq h12_3 _ _).2 rfl⟩
  have hqa : Restricts inlV q a := Restricts.of_comp h12_3 h12 hq
    (fun v => (Equiv.symm_apply_eq _).2 (sumAssocEquiv_inlV_inlV v).symm)
    (he.comp hEnd h1_23 ha fun _ => rfl)
  have hqb : Restricts inrV q b := Restricts.of_comp h12_3 h12' hq
    (fun v => (Equiv.symm_apply_eq _).2 (sumAssocEquiv_inlV_inrV v).symm)
    (he.comp hEnd (h1_23'.comp h23) (hr.comp h1_23' h23 hb fun _ => rfl) fun _ => rfl)
  have hed : Restricts inrV e d := he.comp hEnd (h1_23'.comp h23')
    (hr.comp h1_23' h23' hd fun _ => rfl)
    fun v => (Equiv.symm_apply_eq _).2 (sumAssocEquiv_inrV v).symm
  obtain ⟨s₁₂, -⟩ := exists_bordismTriangulation (BordismB.cylinder (X.sum Y)) (τ₁.sum τ₂)
    (τ₁.sum τ₂)
  obtain ⟨s, -⟩ := exists_bordismTriangulation (BordismB.cylinder ((X.sum Y).sum Z))
    ((τ₁.sum τ₂).sum τ₃) ((τ₁.sum τ₂).sum τ₃)
  rw [stateSum_relabelOut hdim (sumAssoc X Y Z) (preserves_sumAssoc X Y Z) hW E
    (fun x => by rcases x with x | x | x <;> rfl) hE s t he,
    stateSum_cylinder_sum hC hdim hS s₁₂ t₃ s rfl hW₃ rfl hq hed hq' hd',
    stateSum_cylinder_sum hC hdim hS t₁ t₂ s₁₂ hW₁ hW₂ rfl hqa hqb ha' hb']

/-- The state sum of the symmetry. -/
theorem stateSum_braiding {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    {W : BordismB (X.sum Y) (Y.sum X)} (hW : BordismB.Hom.mk W = (β_ X Y).hom)
    (t : BordismTriangulation W (τ₁.sum τ₂) (τ₂.sum τ₁))
    {W₁ : BordismB X X} (hW₁ : BordismB.Hom.mk W₁ = 𝟙 X) (t₁ : BordismTriangulation W₁ τ₁ τ₁)
    {W₂ : BordismB Y Y} (hW₂ : BordismB.Hom.mk W₂ = 𝟙 Y) (t₂ : BordismTriangulation W₂ τ₂ τ₂)
    {c : (τ₂.sum τ₁).Colouring k S} {c' : (τ₁.sum τ₂).Colouring k S}
    {a a' : τ₁.Colouring k S} {b b' : τ₂.Colouring k S}
    (hb : Restricts inlV c b) (ha : Restricts inrV c a) (ha' : Restricts inlV c' a')
    (hb' : Restricts inrV c' b') : t.stateSum S c c' = t₁.stateSum S a a' * t₂.stateSum S b b' := by
  let E := sumSwapEndIso τ₂.toTriangulation τ₁.toTriangulation
  have hE : ∀ a b, a < b → {a, b} ∈ (τ₂.sum τ₁).toTriangulation.faces → E.e a < E.e b :=
    fun _ _ => sumSwapEquiv_lt
  have hEnd := isEnd_of_isOrdEmbedding (E.ordIso hE).toIsOrdEmbedding
  obtain ⟨e, he⟩ := (E.ordIso hE).bijective_restrictEnd.surjective c
  have he : Restricts E.e e c := (restricts_iff_restrictEnd_eq hEnd _ _).2 he
  have hea : Restricts inlV e a := he.comp hEnd (isEnd_inrV _ _) ha fun v => sumSwapEquiv_inrV v
  have heb : Restricts inrV e b := he.comp hEnd (isEnd_inlV _ _) hb fun v => sumSwapEquiv_inlV v
  obtain ⟨s, -⟩ := exists_bordismTriangulation (BordismB.cylinder (X.sum Y)) (τ₁.sum τ₂)
    (τ₁.sum τ₂)
  rw [stateSum_relabelOut hdim (sumComm X Y) (preserves_sumComm X Y) hW E
    (fun x => by rcases x with x | x <;> rfl) hE s t he,
    stateSum_cylinder_sum hC hdim hS t₁ t₂ s hW₁ hW₂ rfl hea heb ha' hb']

/-- The state sum of the left unitor. -/
theorem stateSum_leftUnitor {η : OrderedTriangulation (empty 2)} {τ : OrderedTriangulation X}
    {W : BordismB ((empty 2).sum X) X} (hW : BordismB.Hom.mk W = (λ_ X).hom)
    (t : BordismTriangulation W (η.sum τ) τ) {W₁ : BordismB X X} (hW₁ : BordismB.Hom.mk W₁ = 𝟙 X)
    (t₁ : BordismTriangulation W₁ τ τ) {c : τ.Colouring k S} {c' : (η.sum τ).Colouring k S}
    {b' : τ.Colouring k S} (hb' : Restricts inrV c' b') :
    t.stateSum S c c' = t₁.stateSum S c b' := by
  let E := emptySumEndIso η.toTriangulation τ.toTriangulation
  have hE : ∀ a b, a < b → {a, b} ∈ τ.toTriangulation.faces → E.e a < E.e b :=
    fun x y hxy _ => strictMono_inrV hxy
  have hEnd := isEnd_of_isOrdEmbedding (E.ordIso hE).toIsOrdEmbedding
  obtain ⟨e, he⟩ := (E.ordIso hE).bijective_restrictEnd.surjective c
  have he : Restricts E.e e c := (restricts_iff_restrictEnd_eq hEnd _ _).2 he
  obtain ⟨a, ha⟩ : ∃ a : η.Colouring k S, Restricts inlV e a :=
    ⟨_, (restricts_iff_restrictEnd_eq (isEnd_inlV _ _) _ _).2 rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a : η.Colouring k S, Restricts inlV c' a :=
    ⟨_, (restricts_iff_restrictEnd_eq (isEnd_inlV _ _) _ _).2 rfl⟩
  obtain ⟨s, -⟩ := exists_bordismTriangulation (BordismB.cylinder ((empty 2).sum X)) (η.sum τ)
    (η.sum τ)
  obtain ⟨t₀, -⟩ := exists_bordismTriangulation (BordismB.cylinder (empty 2)) η η
  have : IsEmpty (BordismB.cylinder (empty 2)).carrier :=
    (BordismB.cylinderDiffeomorph (empty 2)).toEquiv.isEmpty
  rw [stateSum_relabelOut hdim (emptySum X) (preserves_emptySum X) hW E (fun _ => rfl) hE s t he,
    stateSum_cylinder_sum hC hdim hS t₀ t₁ s rfl hW₁ rfl ha he ha' hb', stateSum_eq_one hC hS t₀,
    one_mul]

/-- The state sum of the right unitor. -/
theorem stateSum_rightUnitor {η : OrderedTriangulation (empty 2)} {τ : OrderedTriangulation X}
    {W : BordismB (X.sum (empty 2)) X} (hW : BordismB.Hom.mk W = (ρ_ X).hom)
    (t : BordismTriangulation W (τ.sum η) τ) {W₁ : BordismB X X} (hW₁ : BordismB.Hom.mk W₁ = 𝟙 X)
    (t₁ : BordismTriangulation W₁ τ τ) {c : τ.Colouring k S} {c' : (τ.sum η).Colouring k S}
    {a' : τ.Colouring k S} (ha' : Restricts inlV c' a') :
    t.stateSum S c c' = t₁.stateSum S c a' := by
  let E := sumEmptyEndIso τ.toTriangulation η.toTriangulation
  have hE : ∀ a b, a < b → {a, b} ∈ τ.toTriangulation.faces → E.e a < E.e b :=
    fun x y hxy _ => strictMono_inlV hxy
  have hEnd := isEnd_of_isOrdEmbedding (E.ordIso hE).toIsOrdEmbedding
  obtain ⟨e, he⟩ := (E.ordIso hE).bijective_restrictEnd.surjective c
  have he : Restricts E.e e c := (restricts_iff_restrictEnd_eq hEnd _ _).2 he
  obtain ⟨b, hb⟩ : ∃ b : η.Colouring k S, Restricts inrV e b :=
    ⟨_, (restricts_iff_restrictEnd_eq (isEnd_inrV _ _) _ _).2 rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b : η.Colouring k S, Restricts inrV c' b :=
    ⟨_, (restricts_iff_restrictEnd_eq (isEnd_inrV _ _) _ _).2 rfl⟩
  obtain ⟨s, -⟩ := exists_bordismTriangulation (BordismB.cylinder (X.sum (empty 2))) (τ.sum η)
    (τ.sum η)
  obtain ⟨t₀, -⟩ := exists_bordismTriangulation (BordismB.cylinder (empty 2)) η η
  have : IsEmpty (BordismB.cylinder (empty 2)).carrier :=
    (BordismB.cylinderDiffeomorph (empty 2)).toEquiv.isEmpty
  rw [stateSum_relabelOut hdim (sumEmpty X) (preserves_sumEmpty X) hW E (fun _ => rfl) hE s t he,
    stateSum_cylinder_sum hC hdim hS t₁ t₀ s hW₁ rfl rfl he hb ha' hb', stateSum_eq_one hC hS t₀,
    mul_one]

end Laws

end DefectTQFT

end
