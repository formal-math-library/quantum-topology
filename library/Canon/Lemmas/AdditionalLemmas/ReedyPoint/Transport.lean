import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Basic
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Fibration categories along isomorphisms

An isomorphism of simplicial sets that respects final vertices, weak equivalences and fibrations
carries fibration categories to fibration categories.

## Main result

* `AdditionalLemmas.ReedyPoint.isFibrationCategory_of_iso`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

namespace AdditionalLemmas.ReedyPoint

open SSet InfinityCat

variable {A B : SSet.{u}}

/-- An equivalence preserves and reflects Cartesian squares. -/
theorem isPullbackSquare_map_iff [Quasicategory A] [Quasicategory B] {E : A ⟶ B}
    (hE : IsEquivalence E) {x' x y' y : A _⦋0⦌} {f' : Edge x' y'} {v : Edge y' y} {u : Edge x' x}
    {f : Edge x y} {h : Edge x' y} (τ₁ : Edge.CompStruct f' v h) (τ₂ : Edge.CompStruct u f h) :
    IsPullbackSquare (τ₁.map E) (τ₂.map E) ↔ IsPullbackSquare τ₁ τ₂ := by
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  refine Iff.trans ?_ ((hE.isPullbackSquare_comp_iff z).trans
    (NerveSquare.isPullbackSquare_congr h₁ h₂))
  exact NerveSquare.isPullbackSquare_congr (congrArg (E.app _) h₁).symm (congrArg (E.app _) h₂).symm

section Iso

variable (e : A ≅ B)

/-- An isomorphism of simplicial sets is injective on simplices. -/
theorem injective_app (n : SimplexCategoryᵒᵖ) : Function.Injective (e.hom.app n) :=
  Function.LeftInverse.injective (g := e.inv.app n) fun _ => Iso.hom_inv_id_app_apply ..

/-- An edge between images under an isomorphism is the image of an edge. -/
theorem exists_edge_map_eq {x y : A _⦋0⦌} (t : Edge (e.hom.app _ x) (e.hom.app _ y)) :
    ∃ t' : Edge x y, t'.map e.hom = t := by
  obtain ⟨s, hs⟩ : ∃ s, e.hom.app _ s = t.edge := ⟨e.inv.app _ t.edge, Iso.inv_hom_id_app_apply ..⟩
  refine ⟨Edge.mk s (injective_app e _ ?_) (injective_app e _ ?_), Edge.ext hs⟩
  · rw [δ_naturality_apply, hs, t.src_eq]
  · rw [δ_naturality_apply, hs, t.tgt_eq]

/-- A triangle on images under an isomorphism is the image of a triangle. -/
theorem exists_compStruct_map_eq {x y z : A _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (τ : Edge.CompStruct (f.map e.hom) (g.map e.hom) (h.map e.hom)) :
    ∃ τ' : Edge.CompStruct f g h, τ'.map e.hom = τ := by
  obtain ⟨s, hs⟩ : ∃ s, e.hom.app _ s = τ.simplex :=
    ⟨e.inv.app _ τ.simplex, Iso.inv_hom_id_app_apply ..⟩
  refine ⟨Edge.CompStruct.mk s (injective_app e _ ?_) (injective_app e _ ?_)
    (injective_app e _ ?_), Edge.CompStruct.ext hs⟩
  · exact (δ_naturality_apply ..).trans ((congrArg _ hs).trans τ.d₂)
  · exact (δ_naturality_apply ..).trans ((congrArg _ hs).trans τ.d₀)
  · exact (δ_naturality_apply ..).trans ((congrArg _ hs).trans τ.d₁)

/-- An isomorphism of simplicial sets carries identities to identities. -/
theorem id_map (x : A _⦋0⦌) : (Edge.id x).map e.hom = Edge.id (e.hom.app _ x) :=
  Edge.ext (σ_naturality_apply ..)

/-- Edges are homotopic exactly if their images under an isomorphism are. -/
theorem homotopic_map_iff {x y : A _⦋0⦌} (f g : Edge x y) :
    (f.map e.hom).Homotopic (g.map e.hom) ↔ f.Homotopic g := by
  have key {a b c : A _⦋0⦌} (p : Edge a b) (q : Edge b c) (r : Edge a c) :
      Nonempty (Edge.CompStruct (p.map e.hom) (q.map e.hom) (r.map e.hom)) ↔
        Nonempty (Edge.CompStruct p q r) :=
    ⟨fun ⟨τ⟩ => ⟨(exists_compStruct_map_eq e τ).choose⟩, fun ⟨τ⟩ => ⟨τ.map e.hom⟩⟩
  unfold Edge.Homotopic
  rw [← id_map, ← id_map, key, key, key, key]

variable {S : FibrationData A} {T : FibrationData B} (h₀ : e.hom.app _ S.final = T.final)
  (hW : ∀ φ, φ ∈ S.weakEquivalences ↔ e.hom.app _ φ ∈ T.weakEquivalences)
  (hF : ∀ φ, φ ∈ S.fibrations ↔ e.hom.app _ φ ∈ T.fibrations)

include h₀ hF in
/-- Fibrant vertices correspond when the final vertices and the fibrations do. -/
theorem isFibrant_iff_of_iso (x : A _⦋0⦌) : S.IsFibrant x ↔ T.IsFibrant (e.hom.app _ x) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨(t.map e.hom).ofEq rfl h₀, (hF _).1 ht⟩
  · rintro ⟨t, ht⟩
    obtain ⟨t', ht'⟩ := exists_edge_map_eq e (t.ofEq rfl h₀.symm)
    exact ⟨t', (hF _).2 ((congrArg (·.edge ∈ T.fibrations) ht').mpr ht)⟩

include h₀ hW hF in
/-- **Fibration categories correspond under an isomorphism** of simplicial sets. -/
theorem isFibrationCategory_of_iso (hT : T.IsFibrationCategory) : S.IsFibrationCategory := by
  have := hT.quasicategory
  have : Quasicategory A := quasicategory_of_iso e.symm
  have hE : IsEquivalence e.hom := isEquivalence_of_isIso _
  have fib := isFibrant_iff_of_iso e h₀ hF
  exact
    { quasicategory := this
      isHomTerminal := (isHomTerminal_iff_of_iso e _).1 (h₀ ▸ hT.isHomTerminal)
      id_mem x := (hF _).2 ((congrArg (·.edge ∈ T.fibrations) (id_map e x)).mpr (hT.id_mem _))
      comp_mem x y z f g h hτ hf hg := (hF _).2 (hT.comp_mem (f := f.map e.hom) (g := g.map e.hom)
        (h := h.map e.hom) (hτ.map (·.map e.hom)) ((hF _).1 hf) ((hF _).1 hg))
      exists_isPullbackSquare x y y' f v hf hx hy hy' := by
        obtain ⟨x', f', u, h, τ₁, τ₂, hp⟩ := hT.exists_isPullbackSquare (f.map e.hom) (v.map e.hom)
          ((hF _).1 hf) ((fib _).1 hx) ((fib _).1 hy) ((fib _).1 hy')
        obtain ⟨x', rfl⟩ : ∃ z, e.hom.app _ z = x' := ⟨e.inv.app _ x', Iso.inv_hom_id_app_apply ..⟩
        obtain ⟨f', rfl⟩ := exists_edge_map_eq e f'
        obtain ⟨u, rfl⟩ := exists_edge_map_eq e u
        obtain ⟨h, rfl⟩ := exists_edge_map_eq e h
        obtain ⟨τ₁, rfl⟩ := exists_compStruct_map_eq e τ₁
        obtain ⟨τ₂, rfl⟩ := exists_compStruct_map_eq e τ₂
        exact ⟨x', f', u, h, τ₁, τ₂, (isPullbackSquare_map_iff hE τ₁ τ₂).1 hp⟩
      mem_of_isPullbackSquare x' x y' y f' v u f h τ₁ τ₂ hp hf hx hy hy' := (hF _).2
        (hT.mem_of_isPullbackSquare (τ₁.map e.hom) (τ₂.map e.hom)
          ((isPullbackSquare_map_iff hE τ₁ τ₂).2 hp) ((hF _).1 hf) ((fib _).1 hx) ((fib _).1 hy)
            ((fib _).1 hy'))
      id_mem_weakEquivalences x := (hW _).2
        ((congrArg (·.edge ∈ T.weakEquivalences) (id_map e x)).mpr (hT.id_mem_weakEquivalences _))
      twoOutOfThree x y z f g h hτ := by
        obtain ⟨h₁, h₂, h₃⟩ := hT.twoOutOfThree (f := f.map e.hom) (g := g.map e.hom)
          (h := h.map e.hom) (hτ.map (·.map e.hom))
        exact ⟨fun a b => (hW _).2 (h₁ ((hW _).1 a) ((hW _).1 b)),
          fun a b => (hW _).2 (h₂ ((hW _).1 a) ((hW _).1 b)),
          fun a b => (hW _).2 (h₃ ((hW _).1 a) ((hW _).1 b))⟩
      weakEquivalences_of_isPullbackSquare x' x y' y f' v u f h τ₁ τ₂ hp hf hw hx hy hy' := (hW _).2
        (hT.weakEquivalences_of_isPullbackSquare (τ₁.map e.hom) (τ₂.map e.hom)
          ((isPullbackSquare_map_iff hE τ₁ τ₂).2 hp) ((hF _).1 hf) ((hW _).1 hw) ((fib _).1 hx)
            ((fib _).1 hy) ((fib _).1 hy'))
      factorization x y f hy := by
        obtain ⟨x', w, p, hw, hp, ⟨τ⟩⟩ := hT.factorization (f.map e.hom) ((fib _).1 hy)
        obtain ⟨x', rfl⟩ : ∃ z, e.hom.app _ z = x' := ⟨e.inv.app _ x', Iso.inv_hom_id_app_apply ..⟩
        obtain ⟨w, rfl⟩ := exists_edge_map_eq e w
        obtain ⟨p, rfl⟩ := exists_edge_map_eq e p
        obtain ⟨τ, rfl⟩ := exists_compStruct_map_eq e τ
        exact ⟨x', w, p, (hW _).2 hw, (hF _).2 hp, ⟨τ⟩⟩ }

end Iso

end AdditionalLemmas.ReedyPoint
