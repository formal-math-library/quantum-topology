import Canon.Lemmas.HigherCat.SegalPasting
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Triangles over two degenerate edges

Let `da`, `db`, `dc` be three maps from a space of triangles `C₂` to a space of edges `C₁`, such
that `C₂` is the homotopy fibre product of `da` and `db` over the objects `C₀`, and let `s` be a
degeneracy from edges to triangles. Then the triangles whose face `dc` is joined to a degenerate
edge have, over every degenerate edge, a connected space of faces `da`. This is what makes an
arrow of a homotopy fibre product of Segal spaces invertible once its two images are identities.

## Main results

* `HigherCat.hoPullback.exchange`: the exchange of the two outer factors.
* `HigherCat.isWeakEquivalence_hoPullback_fst_comp_face`: with one face degenerate the other
  face is an equivalence, for either order of the two faces.
* `HigherCat.subsingleton_π₀_faces_over_degenerate`.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

section Exchange

variable {A B C D E : SSet.{u}} (f : A ⟶ B) (g : C ⟶ B) (h : A ⟶ D) (k : E ⟶ D)

/-- A point of `A` with a path to a point of `C` and a path to a point of `E`, read with the two
paths exchanged. -/
noncomputable def hoPullback.exchange :
    hoPullback (hoPullback.fst f g ≫ h) k ⟶ hoPullback (hoPullback.fst h k ≫ f) g :=
  hoPullback.mk
    (hoPullback.mk (hoPullback.fst _ _ ≫ hoPullback.fst f g) (hoPullback.snd _ _)
      (hoPullback.path _ _) (by rw [Category.assoc, hoPullback.condition₀])
      (hoPullback.condition₁ _ _))
    (hoPullback.fst _ _ ≫ hoPullback.snd f g) (hoPullback.fst _ _ ≫ hoPullback.path f g)
    (by rw [hoPullback.mk_fst_assoc, Category.assoc, hoPullback.condition₀, Category.assoc])
    (by rw [Category.assoc, hoPullback.condition₁, Category.assoc])

/-- Exchanging twice is the identity. -/
theorem hoPullback.exchange_exchange :
    hoPullback.exchange f g h k ≫ hoPullback.exchange h k f g = 𝟙 _ := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [hoPullback.exchange]
  · simp [hoPullback.exchange]
  · simp [hoPullback.exchange]

/-- The exchange is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_exchange :
    IsWeakEquivalence (hoPullback.exchange f g h k) :=
  isWeakEquivalence_of_homotopyInverse _ (hoPullback.exchange h k f g)
    (by rw [hoPullback.exchange_exchange]) (by rw [hoPullback.exchange_exchange])

end Exchange

variable {C₀ C₁ C₂ : SSet.{u}} [SSet.KanComplex C₀] [SSet.KanComplex C₁] [SSet.KanComplex C₂]
  {σ : C₀ ⟶ C₁} {pa pb : C₁ ⟶ C₀} {da db dc : C₂ ⟶ C₁} {s : C₁ ⟶ C₂}

/-- The edges with a path to a degenerate edge are the objects. -/
theorem isWeakEquivalence_hoPullback_fst_id_comp_vertex (hσa : σ ≫ pa = 𝟙 C₀) :
    IsWeakEquivalence (hoPullback.fst (𝟙 C₁) σ ≫ pa) := by
  let j : C₀ ⟶ hoPullback (𝟙 C₁) σ :=
    hoPullback.lift (a := σ) (b := 𝟙 C₀) (by rw [Category.comp_id, Category.id_comp])
  have hj : IsWeakEquivalence j := (isWeakEquivalence_hoPullback_snd_id σ).of_comp_right
    (by simpa [j] using isWeakEquivalence_id C₀)
  exact hj.of_comp_left (by simpa [j, hσa] using isWeakEquivalence_id C₀)

/-- The triangles whose face `da` is joined to a degenerate edge are, by the face `db`, the
edges. -/
theorem isWeakEquivalence_hoPullback_fst_comp_face (sq : IsHomotopyPullback da db pa pb)
    (hσa : σ ≫ pa = 𝟙 C₀) :
    IsWeakEquivalence (hoPullback.fst da σ ≫ db) := by
  have := kanComplex_hoPullback pa pb
  have := kanComplex_hoPullback (𝟙 C₁) σ
  have hL := isWeakEquivalence_hoPullback_fst_id_comp_vertex hσa
  have hm := isWeakEquivalence_hoPullback_map (α := hoPullback.lift sq.w) (β := 𝟙 C₀)
    sq.isWeakEquivalence_lift (isWeakEquivalence_id C₀) (f' := da) (g' := σ)
    (f := hoPullback.fst pa pb ≫ 𝟙 C₁) (g := σ) (by simp) (by simp)
  have h := (hm.comp (isWeakEquivalence_hoPullback_exchange pa pb (𝟙 C₁) σ)).comp
    (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence hL pb)
  simpa [hoPullback.exchange] using h

/-- The same when `da` is the second of the two faces. -/
theorem isWeakEquivalence_hoPullback_fst_comp_face' (sq : IsHomotopyPullback db da pb pa)
    (hσa : σ ≫ pa = 𝟙 C₀) :
    IsWeakEquivalence (hoPullback.fst da σ ≫ db) := by
  have := kanComplex_hoPullback pb pa
  have := kanComplex_hoPullback (𝟙 C₁) σ
  have hL := isWeakEquivalence_hoPullback_fst_id_comp_vertex hσa
  have := kanComplex_hoPullback pb (hoPullback.fst (𝟙 C₁) σ ≫ pa)
  have hm := isWeakEquivalence_hoPullback_map (α := hoPullback.lift sq.w) (β := 𝟙 C₀)
    sq.isWeakEquivalence_lift (isWeakEquivalence_id C₀) (f' := da) (g' := σ)
    (f := hoPullback.snd pb pa ≫ 𝟙 C₁) (g := σ) (by simp) (by simp)
  have hi : IsWeakEquivalence (hoPullback.assocInv pb pa (𝟙 C₁) σ) :=
    isWeakEquivalence_of_homotopyInverse _ (hoPullback.assocHom pb pa (𝟙 C₁) σ)
      (by rw [hoPullback.assocInv_assocHom]) (by rw [hoPullback.assocHom_assocInv])
  have h := (hm.comp hi).comp (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence pb hL)
  simpa [hoPullback.assocInv] using h

/-- Over a degenerate edge, the triangles whose face `dc` is joined to a degenerate edge have a
connected space of faces `da`. -/
theorem subsingleton_π₀_faces_over_degenerate
    (hab : IsWeakEquivalence (hoPullback.fst da σ ≫ db)) (hσb : σ ≫ pb = 𝟙 C₀) (ha : s ≫ da = pb ≫ σ) (hb : s ≫ db = 𝟙 C₁)
    (hc : s ≫ dc = 𝟙 C₁) (z : C₀ _⦋0⦌) :
    Subsingleton (SSet.π₀ (hoPullback (hoPullback.fst dc σ ≫ da)
      ((SSet.const z : Δ[0] ⟶ C₀) ≫ σ))) := by
  have := kanComplex_hoPullback da σ
  have := kanComplex_hoPullback dc σ
  -- on the triangles with face `da` joined to a degenerate edge, `dc` is an equivalence
  let q : C₁ ⟶ hoPullback da σ := hoPullback.lift (a := s) (b := pb) ha
  have hq : IsWeakEquivalence q :=
    hab.of_comp_right
      (by simpa [q, hb] using isWeakEquivalence_id C₁)
  have hq' : IsWeakEquivalence (hoPullback.fst da σ ≫ dc) :=
    hq.of_comp_left (by simpa [q, hc] using isWeakEquivalence_id C₁)
  have := kanComplex_hoPullback (hoPullback.fst da σ ≫ dc) σ
  have := kanComplex_hoPullback (hoPullback.fst dc σ ≫ da) σ
  -- so the doubly degenerate triangles are all of those with two faces joined to degenerate edges
  let r : C₀ ⟶ hoPullback dc σ := hoPullback.lift (a := σ ≫ s) (b := 𝟙 C₀)
    (by rw [Category.assoc, hc, Category.comp_id, Category.id_comp])
  let j : C₀ ⟶ hoPullback (hoPullback.fst dc σ ≫ da) σ :=
    hoPullback.lift (a := r) (b := 𝟙 C₀)
      (by simp [r, ha, reassoc_of% hσb])
  have hk : IsWeakEquivalence (j ≫ hoPullback.exchange dc σ da σ) :=
    (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence hq' σ).of_comp_right
      (by simpa [j, r, hoPullback.exchange] using isWeakEquivalence_id C₀)
  have hj : IsWeakEquivalence j :=
    (isWeakEquivalence_hoPullback_exchange dc σ da σ).of_comp_right hk
  have hJ : IsWeakEquivalence (hoPullback.snd (hoPullback.fst dc σ ≫ da) σ) :=
    hj.of_comp_left (by simpa [j] using isWeakEquivalence_id C₀)
  -- the base change of this equivalence to a point
  have := fibration_hoPullback_snd (hoPullback.fst dc σ ≫ da) σ
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have sq' := isPullback_hoPullback_map_snd (SSet.const z : Δ[0] ⟶ C₀)
    (hoPullback.fst dc σ ≫ da) σ
  have hF : IsWeakEquivalence (hoPullback.snd (hoPullback.fst dc σ ≫ da)
      ((SSet.const z : Δ[0] ⟶ C₀) ≫ σ)) :=
    isWeakEquivalence_of_isPullback_of_isPullback hJ (Category.comp_id _)
      (IsPullback.id_vert _) sq' sq'.w.symm (Category.comp_id _)
  have := subsingleton_π₀_stdSimplex_zero.{u}
  exact hF.bijective_mapπ₀.1.subsingleton

end HigherCat
