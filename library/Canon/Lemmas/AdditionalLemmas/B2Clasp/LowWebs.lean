/-
Webs with a cut path of low weight in the B2 spider.
-/
import Canon.Lemmas.AdditionalLemmas.B2Clasp.CutPath
import Canon.Lemmas.AdditionalLemmas.B2Clasp.Highest

/-!
# Cut paths and factorisations

The tetravalent vertex between two legs below and two above is a web with one double edge from below
to above less a web without such edges.  So a web with a cut path is a combination of webs that
factor through words whose weight is at most that of the path.

* `AdditionalLemmas.B2Clasp.layersHom`: the morphism of a list of layers.
* `AdditionalLemmas.B2Clasp.strip_mem_through`: a thin strip along a path.
* `AdditionalLemmas.B2Clasp.expandClass_mem_cutOff`: webs with a cut path of low weight.
* `AdditionalLemmas.B2Clasp.mk_eq_zero_of_hasPartlyConvexClasp`: webs with a partly convex clasp vanish.
* `AdditionalLemmas.B2Clasp.span_mk_basisWeb_eq_top`: the other basis webs span.
-/

open CategoryTheory MonoidalCategory PresentedBicategory

namespace AdditionalLemmas.B2Clasp

open FurtherNotions.B2Clasp Skein Skein.B2 Skein.B2.Strand Skein.PlanarWebSignature

noncomputable section

universe u

variable {K : Type u} [CommRing K] (q : Kˣ)

/-- The morphism of a list of layers. -/
abbrev layersHom {s t : List Strand} {d : List extendedSignature.Layer}
    (h : extendedSignature.IsWeb s t d) : ofWord q s ⟶ ofWord q t :=
  expandClass q (Quot.mk _ ⟨d, h⟩)

/-- Stacking webs composes their morphisms. -/
theorem layersHom_append {s t u : List Strand} {d d' : List extendedSignature.Layer}
    (h : extendedSignature.IsWeb s t d) (h' : extendedSignature.IsWeb t u d') :
    layersHom q (h.append h') = layersHom q h ≫ layersHom q h' :=
  PlanarWebCategory.homMk_congr (expand_append d d')

/-- Strands on the left. -/
theorem layersHom_whiskerLeft {s t : List Strand} {d : List extendedSignature.Layer}
    (a : List Strand) (h : extendedSignature.IsWeb s t d) :
    layersHom q (isWeb_whiskerLeft a h) = ofWord q a ◁ layersHom q h :=
  PlanarWebCategory.homMk_congr (expand_whiskLayers a [] d)

/-- Strands on the right. -/
theorem layersHom_whiskerRight {s t : List Strand} {d : List extendedSignature.Layer}
    (h : extendedSignature.IsWeb s t d) (b : List Strand) :
    layersHom q (isWeb_whiskerRight h b) = layersHom q h ▷ ofWord q b :=
  PlanarWebCategory.homMk_congr (expand_whiskLayers [] b d)

/-- The tetravalent vertex is a web with one double edge from below to above less a web without
edges from below to above. -/
theorem exists_crossing_eq : ∃ (a : ofWord q [single, single] ⟶ ofWord q [double])
    (b : ofWord q [double] ⟶ ofWord q [single, single])
    (c : ofWord q [single, single] ⟶ ofWord q [])
    (d : ofWord q [] ⟶ ofWord q [single, single]),
    layersHom q isWeb_crossingLayers = a ≫ b - c ≫ d := by
  let X := ofWord q [single, single]
  let g₂ : 𝟙_ (Spider q) ⟶ X ⊗ ofWord q [double] :=
    PlanarWebCategory.homMk (layerProd K [([], .vertex 0, [])])
      (prod_mem_cells (show signature.IsWeb [] [single, single, double] _ by repeat' constructor))
  let h₂ : ofWord q [double] ⟶ X :=
    PlanarWebCategory.homMk
      (layerProd K [([double], .vertex 2, []), ([], .cap double, [single, single])])
      (prod_mem_cells (show signature.IsWeb [double] [single, single] _ by repeat' constructor))
  let g₀ : 𝟙_ (Spider q) ⟶ X ⊗ ofWord q [] :=
    PlanarWebCategory.homMk (layerProd K [([], .cup single, [])])
      (prod_mem_cells (show signature.IsWeb [] [single, single] _ by repeat' constructor))
  let h₀ : ofWord q [] ⟶ X :=
    PlanarWebCategory.homMk (layerProd K [([], .cup single, [])])
      (prod_mem_cells (show signature.IsWeb [] [single, single] _ by repeat' constructor))
  let N : ofWord q [single, single, single, single] ⟶ 𝟙_ (Spider q) :=
    PlanarWebCategory.homMk (layerProd K [([single], .cap single, [single]), ([], .cap single, [])])
      (prod_mem_cells (show signature.IsWeb [single, single, single, single] [] _ by
        repeat' constructor))
  let G₂ : X ⟶ ofWord q [single, single, single, single] ⊗ ofWord q [double] := X ◁ g₂
  let G₀ : X ⟶ ofWord q [single, single, single, single] ⊗ ofWord q [] := X ◁ g₀
  have key : layersHom q isWeb_crossingLayers =
      G₂ ≫ ofWord q [single, single, single, single] ◁ h₂ ≫ N ▷ X -
        G₀ ≫ ofWord q [single, single, single, single] ◁ h₀ ≫ N ▷ X := by
    refine Hom₂.mk_congr ?_
    simp [X, expand, crossingLayers, expandPiece, crossWeb, layerProd, hLayers, aLayers, whisk_ι,
      layer, sub_mul, mul_assoc]
  refine ⟨G₂ ≫ N ▷ ofWord q [double], h₂, G₀ ≫ N ▷ ofWord q [], h₀, key.trans ?_⟩
  have u₂ : 𝟙_ (Spider q) ◁ h₂ = h₂ := Hom₂.mk_congr (by simp [layerProd])
  have u₀ : 𝟙_ (Spider q) ◁ h₀ = h₀ := Hom₂.mk_congr (by simp [layerProd])
  rw [whisker_exchange, whisker_exchange, u₂, u₀, Category.assoc, Category.assoc]

/-- The weight is additive. -/
theorem weight_append (s t : List Strand) : weight (s ++ t) = weight s + weight t := by
  ext i
  fin_cases i <;> simp [weight]

/-- The order of weights is reflexive. -/
theorem weightLE_refl (μ : Fin 2 → ℕ) : WeightLE μ μ :=
  ⟨0, 0, by simp, by simp⟩

/-- The order of weights is transitive. -/
theorem weightLE_trans {μ ν ρ : Fin 2 → ℕ} (h : WeightLE μ ν) (h' : WeightLE ν ρ) :
    WeightLE μ ρ := by
  obtain ⟨a, b, h0, h1⟩ := h
  obtain ⟨c, d, h2, h3⟩ := h'
  exact ⟨a + c, b + d, by push_cast; omega, by push_cast; omega⟩

/-- The order of weights is additive. -/
theorem weightLE_add {μ ν μ' ν' : Fin 2 → ℕ} (h : WeightLE μ ν) (h' : WeightLE μ' ν') :
    WeightLE (μ + μ') (ν + ν') := by
  obtain ⟨a, b, h0, h1⟩ := h
  obtain ⟨c, d, h2, h3⟩ := h'
  exact ⟨a + c, b + d, by simp; omega, by simp; omega⟩

/-- The combinations of morphisms through words of weight at most `μ`. -/
def through (μ : Fin 2 → ℕ) (s t : List Strand) : Submodule K (ofWord q s ⟶ ofWord q t) :=
  Submodule.span K {f | ∃ (u : List Strand) (a : ofWord q s ⟶ ofWord q u)
    (b : ofWord q u ⟶ ofWord q t), WeightLE (weight u) μ ∧ f = a ≫ b}

variable {q} in
/-- Side by side the weights add. -/
theorem tensorHom_mem_through {μ μ' ν : Fin 2 → ℕ} (hν : WeightLE (μ + μ') ν)
    {s t s' t' : List Strand} {f : ofWord q s ⟶ ofWord q t}
    {g : ofWord q s' ⟶ ofWord q t'} (hf : f ∈ through q μ s t) (hg : g ∈ through q μ' s' t') :
    f ⊗ₘ g ∈ through q ν (s ++ s') (t ++ t') := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨u, a, b, hu, rfl⟩ := hf
      obtain ⟨u', a', b', hu', rfl⟩ := hg
      refine Submodule.subset_span
        ⟨u ++ u', a ⊗ₘ a', b ⊗ₘ b', ?_, (tensorHom_comp_tensorHom ..).symm⟩
      exact weight_append u u' ▸ weightLE_trans (weightLE_add hu hu') hν
    | zero => rw [MonoidalPreadditive.tensor_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [MonoidalPreadditive.tensor_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← tensorHom_def]
      exact Submodule.smul_mem _ r hx
  | zero => rw [MonoidalPreadditive.zero_tensor]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [MonoidalPreadditive.add_tensor]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← tensorHom_def]
    exact Submodule.smul_mem _ r hx

/-- A thin strip along a path is a combination of morphisms through words whose weight is at most
that of the path. -/
theorem strip_mem_through : ∀ p : List (Option Strand),
    layersHom q (isWeb_strip p) ∈ through q (pathWeight p) (pathEnds p) (pathEnds p)
  | [] => Submodule.subset_span ⟨[], 𝟙 _, 𝟙 _, weightLE_refl _, (Category.comp_id _).symm⟩
  | some c :: p => by
    have h : WeightLE (weight [c] + pathWeight p) (pathWeight (some c :: p)) :=
      weight_append [c] _ ▸ weightLE_refl _
    have e : layersHom q (isWeb_strip (some c :: p)) =
        𝟙 (ofWord q [c]) ⊗ₘ layersHom q (isWeb_strip p) := by
      rw [id_tensorHom]
      exact layersHom_whiskerLeft q [c] (isWeb_strip p)
    rw [e]
    exact tensorHom_mem_through h
      (Submodule.subset_span ⟨[c], 𝟙 _, 𝟙 _, weightLE_refl _, (Category.comp_id _).symm⟩)
      (strip_mem_through p)
  | none :: p => by
    have h : WeightLE (weight [double] + pathWeight p) (pathWeight (none :: p)) :=
      weight_append [double] _ ▸ weightLE_refl _
    have e : layersHom q (isWeb_strip (none :: p)) =
        layersHom q isWeb_crossingLayers ⊗ₘ layersHom q (isWeb_strip p) := by
      rw [tensorHom_def, ← layersHom_whiskerLeft, ← layersHom_whiskerRight]
      exact layersHom_append q _ _
    rw [e]
    refine tensorHom_mem_through h ?_ (strip_mem_through p)
    obtain ⟨a, b, c, d, h⟩ := exists_crossing_eq q
    rw [h]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, a, b, weightLE_refl _, rfl⟩)
      (Submodule.subset_span ⟨_, c, d, ⟨1, 1, by simp [weight], by simp [weight]⟩, rfl⟩)

/-- A web with a cut path whose weight is not greater than or equal to that of `s` is a combination
of webs that factor through words of such weights. -/
theorem expandClass_mem_cutOff {A s B : List Strand} {p : List (Option Strand)}
    {c : extendedSignature.WebClass [] (A ++ (s ++ B))} (h : HasCutPath A s B p c)
    (hp : ¬ WeightLE (weight s) (pathWeight p)) : expandClass q c ∈ cutOff q A s B := by
  obtain ⟨y, z, hw, hy, hz, rfl⟩ := h
  rw [List.append_assoc] at hy
  have e : expandClass q (Quot.mk _ ⟨_, hw⟩) = (layersHom q hy :
      𝟙_ (Spider q) ⟶ ofWord q A ⊗ ofWord q (pathEnds p) ⊗ ofWord q B) ≫
        ofWord q A ◁ ((layersHom q (isWeb_strip p) ≫ layersHom q hz) ▷ ofWord q B) := by
    rw [← layersHom_append, ← layersHom_whiskerRight, ← layersHom_whiskerLeft]
    refine Eq.trans (PlanarWebCategory.homMk_congr ?_)
      (layersHom_append q hy (isWeb_whiskerLeft A (isWeb_whiskerRight
        ((isWeb_strip p).append hz) B)))
    rw [expand_append, expand_append, expand_whiskLayers, expand_whiskLayers, expand_whiskLayers,
      whisk_whisk]
    simp
  rw [e]
  suffices key : ∀ f ∈ through q (pathWeight p) (pathEnds p) (pathEnds p),
      (layersHom q hy : 𝟙_ (Spider q) ⟶ ofWord q A ⊗ ofWord q (pathEnds p) ⊗ ofWord q B) ≫
        ofWord q A ◁ ((f ≫ layersHom q hz) ▷ ofWord q B) ∈ cutOff q A s B from
    key _ (strip_mem_through q p)
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, a, b, hu, rfl⟩ := hf
    exact Submodule.subset_span ⟨u, layersHom q hy ≫ ofWord q A ◁ (a ▷ ofWord q B),
      b ≫ layersHom q hz, fun h => hp (weightLE_trans h hu), by simp⟩
  | zero => simp
  | add x y _ _ hx hy =>
    simpa [Preadditive.add_comp, Preadditive.comp_add] using Submodule.add_mem _ hx hy
  | smul r x _ hx => simpa using Submodule.smul_mem _ r hx

/-- A web with a partly convex clasp is zero in the clasped web space. -/
theorem mk_eq_zero_of_hasPartlyConvexClasp {C : List (List Strand)}
    {c : extendedSignature.WebClass [] C.flatten} (h : HasPartlyConvexClasp C c) :
    (Submodule.Quotient.mk (expandClass q c) : ClaspedWebSpace q C) = 0 := by
  obtain ⟨A, B, s, rfl, p, hp, hs⟩ := h
  have key {x : List Strand} (e : A.flatten ++ (s ++ B.flatten) = x)
      (e' : ofWord q A.flatten ⊗ ofWord q s ⊗ ofWord q B.flatten = ofWord q x)
      {c : extendedSignature.WebClass [] x} (hp : HasCutPath A.flatten s B.flatten p c) :
      expandClass q c ∈
        (cutOff q A.flatten s B.flatten).map (Linear.rightComp K _ (eqToHom e')) := by
    subst e
    exact ⟨_, expandClass_mem_cutOff q hp hs, Category.comp_id (expandClass q c)⟩
  refine (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.map_span_le _ _ _).2 ?_
    (key (by simp) (ofWord_tensor_eq q rfl) hp))
  rintro _ ⟨t, y, z, hst, rfl⟩
  exact Submodule.subset_span ⟨A, B, s, t, rfl, y, z, hst, by simp⟩

/-- The basis webs without partly convex clasps span the clasped web space. -/
theorem span_mk_basisWeb_eq_top (C : List (List Strand)) :
    Submodule.span K (Set.range fun c :
      {c : BasisWeb C.flatten // ¬ HasPartlyConvexClasp C c.1} =>
        (Submodule.Quotient.mk (basisWeb q c.1) : ClaspedWebSpace q C)) = ⊤ := by
  have h := congrArg (Submodule.map (Submodule.span K (partlyConvexWebs q C)).mkQ)
    (span_basisWeb_eq_top q C.flatten)
  rw [Submodule.map_top, Submodule.range_mkQ, Submodule.map_span] at h
  refine top_le_iff.1 (h.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  by_cases hc : HasPartlyConvexClasp C c.1
  · rw [show (Submodule.span K (partlyConvexWebs q C)).mkQ (basisWeb q c) = 0 from
      mk_eq_zero_of_hasPartlyConvexClasp q hc]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩

end

end AdditionalLemmas.B2Clasp
