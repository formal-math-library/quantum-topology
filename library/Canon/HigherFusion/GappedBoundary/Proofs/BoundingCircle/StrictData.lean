import Canon.Bridge.Proofs.HigherCat.Duals.StrictAdjoint
import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.Lemmas.CobordismLow.DimensionOne.BarPairing

/-!
# Adjunction data of strict adjunctions in a bar construction

A 4-simplex of a bisimplicial space whose two outer triangles agree, with four 2-cells whose
faces fit exactly and whose two whiskered composites straighten along triangles, maps to
adjunction data in the homotopy categories of a bar construction, with the image of the counit
as its counit.

## Main results

* `CobordismLow.DualLink.image_eqToHom`: images of identifications are identifications.
* `CobordismLow.DualLink.exists_adjunctionData_of_strict`: the data, with its counit.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLow.DualLink

/-- The image of an identification of two images of an object is an identification. -/
theorem image_eqToHom {P : SegalGamma ⥤ Cat} {m k l : ℕ} {g g' : @Quiver.Hom SegalGamma _ m k}
    (d : @Quiver.Hom SegalGamma _ k l) {c c' : @Quiver.Hom SegalGamma _ m l} (hc : g ≫ d = c)
    (hc' : g' ≫ d = c') {W : gammaLevel P m}
    (e : (gammaPr P g).obj W = (gammaPr P g').obj W) :
    ∃ e' : (gammaPr P c).obj W = (gammaPr P c').obj W,
      image P d hc hc' (eqToHom e) = eqToHom e' := by
  refine ⟨?_, ?_⟩
  · exact (Functor.congr_obj (SegalDiagram.pr_comp g d hc) W).trans
      ((congrArg (gammaPr P d).obj e).trans
          (Functor.congr_obj (SegalDiagram.pr_comp g' d hc') W).symm)
  · rw [image, SegalDiagram.cmp, SegalDiagram.cmp, Iso.app_hom, Iso.app_inv, eqToIso.hom,
      eqToIso.inv, eqToHom_app, eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_trans]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (hC : IsSymmetricMonoidal C)
  {Y : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ barSpace C)

include hC in
/-- A strict adjunction presented by a 4-simplex maps to adjunction data whose counit is the image
of its counit. -/
theorem exists_adjunctionData_of_strict (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌)
    (A B Cu D : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌)
    (hA₁ : ((Y _⦋2⦌).δ 1).app (op ⦋0⦌) A = triangleOf Y ω 3 3 4)
    (hA₀ : ((Y _⦋2⦌).δ 0).app (op ⦋0⦌) A = triangleOf Y ω 1 3 4)
    (hB₁ : ((Y _⦋2⦌).δ 1).app (op ⦋0⦌) B = triangleOf Y ω 1 2 4)
    (hB₀ : ((Y _⦋2⦌).δ 0).app (op ⦋0⦌) B = triangleOf Y ω 1 2 2)
    (hC₁ : ((Y _⦋2⦌).δ 1).app (op ⦋0⦌) Cu = triangleOf Y ω 0 1 1)
    (hC₀ : ((Y _⦋2⦌).δ 0).app (op ⦋0⦌) Cu = triangleOf Y ω 0 1 3)
    (hD₁ : ((Y _⦋2⦌).δ 1).app (op ⦋0⦌) D = triangleOf Y ω 0 2 3)
    (hD₀ : ((Y _⦋2⦌).δ 0).app (op ⦋0⦌) D = triangleOf Y ω 2 2 3)
    (hT : triangleOf Y ω 0 1 2 = triangleOf Y ω 2 3 4)
    (hA : ((Y.δ 0).app (op ⦋1⦌)).app (op ⦋0⦌) A =
      ((Y _⦋1⦌).σ 0).app (op ⦋0⦌) (edgeOf Y ω 3 4))
    (hB : ((Y.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) B =
      ((Y _⦋1⦌).σ 0).app (op ⦋0⦌) (edgeOf Y ω 1 2))
    (hC' : ((Y.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) Cu =
      ((Y _⦋1⦌).σ 0).app (op ⦋0⦌) (edgeOf Y ω 0 1))
    (hD : ((Y.δ 0).app (op ⦋1⦌)).app (op ⦋0⦌) D =
      ((Y _⦋1⦌).σ 0).app (op ⦋0⦌) (edgeOf Y ω 2 3))
    (hu : ((Y.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) A = ((Y.δ 0).app (op ⦋1⦌)).app (op ⦋0⦌) Cu)
    (hc : ((Y.δ 0).app (op ⦋1⦌)).app (op ⦋0⦌) B = ((Y.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) D)
    (hl : ∃ t : ((Y _⦋1⦌) _⦋2⦌) _⦋0⦌,
      ((Y _⦋1⦌).δ 2).app (op ⦋0⦌) t = ((Y.δ 1).app (op ⦋1⦌)).app (op ⦋0⦌) A ∧
      ((Y _⦋1⦌).δ 0).app (op ⦋0⦌) t = ((Y.δ 1).app (op ⦋1⦌)).app (op ⦋0⦌) B ∧
      ((Y _⦋1⦌).δ 1).app (op ⦋0⦌) t = ((Y _⦋1⦌).σ 0).app (op ⦋0⦌) (edgeOf Y ω 1 2))
    (hr : ∃ t : ((Y _⦋1⦌) _⦋2⦌) _⦋0⦌,
      ((Y _⦋1⦌).δ 2).app (op ⦋0⦌) t = ((Y.δ 1).app (op ⦋1⦌)).app (op ⦋0⦌) Cu ∧
      ((Y _⦋1⦌).δ 0).app (op ⦋0⦌) t = ((Y.δ 1).app (op ⦋1⦌)).app (op ⦋0⦌) D ∧
      ((Y _⦋1⦌).δ 1).app (op ⦋0⦌) t = ((Y _⦋1⦌).σ 0).app (op ⦋0⦌) (edgeOf Y ω 0 1)) :
    ∃ (W : gammaLevel (hoDiagram C) 4) (c : AdjunctionData (hoDiagram C) W),
      (∀ (a b : Fin 5) (h : a ≤ b), ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf Y ω a b) =
        (C.obj (1 : ℕ)).objZero ((gammaPr (hoDiagram C) (edge a b h)).obj W).as) ∧
      levelArrow hC (face 2 c.D : (gammaPr (hoDiagram C) (edge 0 2)).obj W ⟶
          (gammaPr (hoDiagram C) (edge 2 2)).obj W) =
        HoArrow.ofEdge (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
          (((Y.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) D)) := by
  obtain ⟨x, hx⟩ := (bijective_objZero (C.obj (4 : ℕ))).2
    (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω)
  let W : gammaLevel (hoDiagram C) 4 := hoCat.mk x
  have hS : ∀ m : ℕ, IsSegalSpace (C.obj m).zeroSlice := fun m ↦ isSegalSpace_zeroSlice hC m
  have htri : ∀ (a b c : Fin 5) (h : a ≤ b) (h' : b ≤ c),
      ((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (triangleOf Y ω a b c) =
        (C.obj (2 : ℕ)).objZero ((gammaPr (hoDiagram C) (triangle a b c h h')).obj W).as :=
    fun a b c h h' ↦ by rw [← triangleOf_map, ← hx]; exact triangleOf_objZero C W a b c h h'
  have hedge : ∀ (a b : Fin 5) (h : a ≤ b),
      ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf Y ω a b) =
        (C.obj (1 : ℕ)).objZero ((gammaPr (hoDiagram C) (edge a b h)).obj W).as :=
    fun a b h ↦ by rw [← edgeOf_map, ← hx]; exact edgeOf_objZero C W a b h
  -- the morphism of a 2-cell
  have mor : ∀ (z : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌) (a b c a' b' c' : Fin 5) (h : a ≤ b) (h' : b ≤ c)
      (k : a' ≤ b') (k' : b' ≤ c'), ((Y _⦋2⦌).δ 1).app (op ⦋0⦌) z = triangleOf Y ω a b c →
      ((Y _⦋2⦌).δ 0).app (op ⦋0⦌) z = triangleOf Y ω a' b' c' →
      ∃ f : (gammaPr (hoDiagram C) (triangle a b c h h')).obj W ⟶
          (gammaPr (hoDiagram C) (triangle a' b' c' k k')).obj W,
        levelArrow hC f = HoArrow.ofEdge (((φ.app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z) := by
    intro z a b c a' b' c' h h' k k' hs ht
    refine exists_hoArrow_eq (hS 2) _ ?_ ?_
    · refine ((edgeSource_map (φ.app (op ⦋2⦌)) z).trans ?_).trans (htri a b c h h')
      refine congrArg _ ?_
      rw [← hs, SimplicialObject.δ, SimplexCategory.δ_one_eq_const]
    · refine ((edgeTarget_map (φ.app (op ⦋2⦌)) z).trans ?_).trans (htri a' b' c' k k')
      refine congrArg _ ?_
      rw [← ht, SimplicialObject.δ, SimplexCategory.δ_zero_eq_const]
  obtain ⟨fA, eA⟩ := mor A 3 3 4 1 3 4 (by decide) (by decide) (by decide) (by decide) hA₁ hA₀
  obtain ⟨fB, eB⟩ := mor B 1 2 4 1 2 2 (by decide) (by decide) (by decide) (by decide) hB₁ hB₀
  obtain ⟨fC, eC⟩ := mor Cu 0 1 1 0 1 3 (by decide) (by decide) (by decide) (by decide) hC₁ hC₀
  obtain ⟨fD, eD⟩ := mor D 0 2 3 2 2 3 (by decide) (by decide) (by decide) (by decide) hD₁ hD₀
  -- their faces
  have arr : ∀ (z : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌) (i : Fin 3) {g g' : @Quiver.Hom SegalGamma _
      (4 : ℕ) (2 : ℕ)}
      {c c' : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ)}
      {f : (gammaPr (hoDiagram C) g).obj W ⟶ (gammaPr (hoDiagram C) g').obj W}
      (hg : g ≫ simplexMap (SimplexCategory.δ i) = c)
      (hg' : g' ≫ simplexMap (SimplexCategory.δ i) = c'),
      levelArrow hC f = HoArrow.ofEdge (((φ.app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z) →
      levelArrow hC (image (hoDiagram C) (simplexMap (SimplexCategory.δ i)) hg hg' f) =
        HoArrow.ofEdge (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
          (((Y.δ i).app (op ⦋1⦌)).app (op ⦋0⦌) z)) := by
    intro z i g g' c c' f hg hg' e
    refine (levelArrow_image hC _ hg hg' f).symm.trans
      ((congrArg (HoArrow.map ((barSpace C).δ i)) e).trans
        ((HoArrow.map_ofEdge ((barSpace C).δ i) _).trans (congrArg HoArrow.ofEdge ?_)))
    exact (congrArg (fun t ↦ (t.app (op ⦋1⦌)).app (op ⦋0⦌) z)
      (φ.naturality (SimplexCategory.δ i).op)).symm
  -- identities on the edges
  have idArr : ∀ (a b : Fin 5) (h : a ≤ b),
      HoArrow.ofEdge (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        (((Y _⦋1⦌).σ 0).app (op ⦋0⦌) (edgeOf Y ω a b))) =
        levelArrow hC (𝟙 ((gammaPr (hoDiagram C) (edge a b h)).obj W)) := by
    intro a b h
    refine Eq.trans ?_ ((congrArg HoArrow.id (hedge a b h)).trans (hoArrow_id _ _).symm)
    rw [HoArrow.id_eq_ofEdge]
    exact congrArg HoArrow.ofEdge (congrArg (fun t ↦ t.app (op ⦋0⦌) (edgeOf Y ω a b))
      ((φ.app (op ⦋1⦌)).naturality (SimplexCategory.σ 0).op))
  -- composites along triangles
  have comp : ∀ (t : ((Y _⦋1⦌) _⦋2⦌) _⦋0⦌) (z z' w : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌)
      {p q r : gammaLevel (hoDiagram C) 1} (f : p ⟶ q) (f' : q ⟶ r) (k : p ⟶ r),
      ((Y _⦋1⦌).δ 2).app (op ⦋0⦌) t = z → ((Y _⦋1⦌).δ 0).app (op ⦋0⦌) t = z' →
      ((Y _⦋1⦌).δ 1).app (op ⦋0⦌) t = w →
      levelArrow hC f = HoArrow.ofEdge (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z) →
      levelArrow hC f' = HoArrow.ofEdge (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z') →
      levelArrow hC k = HoArrow.ofEdge (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) w) →
      f ≫ f' = k := by
    intro t z z' w p q r f f' k h₂ h₀ h₁ ef ef' ek
    have hd : ∀ j : Fin 3, (((barSpace C) _⦋1⦌).δ j).app (op ⦋0⦌)
        (((φ.app (op ⦋1⦌)).app (op ⦋2⦌)).app (op ⦋0⦌) t) =
        ((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (((Y _⦋1⦌).δ j).app (op ⦋0⦌) t) := fun j ↦
      (congrArg (fun s ↦ s.app (op ⦋0⦌) t)
        ((φ.app (op ⦋1⦌)).naturality (SimplexCategory.δ j).op)).symm
    have hh := HoArrow.isComposite_of_triangle
      (((φ.app (op ⦋1⦌)).app (op ⦋2⦌)).app (op ⦋0⦌) t)
    rw [hd, hd, hd, h₂, h₀, h₁, ← ef, ← ef', ← ek] at hh
    exact (isComposite_hoArrow_iff (hS 1) f f' k).1 hh
  -- identifications
  have hTW : (gammaPr (hoDiagram C) (triangle 0 1 2)).obj W =
      (gammaPr (hoDiagram C) (triangle 2 3 4)).obj W := by
    have e := (htri 0 1 2 (by decide) (by decide)).symm.trans
      ((congrArg (((φ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) hT).trans
        (htri 2 3 4 (by decide) (by decide)))
    exact hoCat.mk_bijective.1.eq_iff.2 ((bijective_objZero (C.obj (2 : ℕ))).1 e)
  have comp_eqToHom : ∀ {p q r : gammaLevel (hoDiagram C) 1} (e : p = q) (f : q ⟶ r),
      levelArrow hC (eqToHom e ≫ f) = levelArrow hC f := by
    rintro p q r rfl f
    simp
  have eqToHom_comp : ∀ {p q r : gammaLevel (hoDiagram C) 1} (f : p ⟶ q) (e : q = r),
      levelArrow hC (f ≫ eqToHom e) = levelArrow hC f := by
    rintro p q r f rfl
    simp
  refine ⟨W, { T := eqToIso hTW, A := fA, B := fB, C := fC, D := fD
               face_A := hoArrow_injective (hS 1) ?_, face_B := hoArrow_injective (hS 1) ?_
               face_C := hoArrow_injective (hS 1) ?_, face_D := hoArrow_injective (hS 1) ?_
               unit_eq := hoArrow_injective (hS 1) ?_, counit_eq := hoArrow_injective (hS 1) ?_
               left_triangle := hoArrow_injective (hS 1) ?_
               right_triangle := hoArrow_injective (hS 1) ?_ }, hedge, arr D 2 _ _ eD⟩
  · exact (arr A 0 _ _ eA).trans ((congrArg (fun z ↦ HoArrow.ofEdge
      (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z)) hA).trans (idArr 3 4 (by decide)))
  · exact (arr B 2 _ _ eB).trans ((congrArg (fun z ↦ HoArrow.ofEdge
      (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z)) hB).trans (idArr 1 2 (by decide)))
  · exact (arr Cu 2 _ _ eC).trans ((congrArg (fun z ↦ HoArrow.ofEdge
      (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z)) hC').trans (idArr 0 1 (by decide)))
  · exact (arr D 0 _ _ eD).trans ((congrArg (fun z ↦ HoArrow.ofEdge
      (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z)) hD).trans (idArr 2 3 (by decide)))
  · refine Eq.trans ((arr A 2 _ _ eA).trans ((congrArg (fun z ↦ HoArrow.ofEdge
      (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z)) hu).trans
          (arr Cu 0 (c := edge 1 1) (c' := edge 1 3)
        (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) eC).symm)) ?_
    simp only [eqToIso.inv]
    obtain ⟨e₁, he₁⟩ := image_eqToHom (P := hoDiagram C) (simplexMap (SimplexCategory.δ 0))
      (show triangle 2 3 4 ≫ _ = edge 3 4 from SegalGamma.hom_ext (by decide))
      (show triangle 0 1 2 ≫ _ = edge 1 2 from SegalGamma.hom_ext (by decide)) hTW.symm
    obtain ⟨e₂, he₂⟩ := image_eqToHom (P := hoDiagram C) (simplexMap (SimplexCategory.δ 1))
      (show edge 3 4 ≫ _ = vertexPoint 3 from SegalGamma.hom_ext (by decide))
      (show edge 1 2 ≫ _ = vertexPoint 1 from SegalGamma.hom_ext (by decide)) e₁
    obtain ⟨e₃, he₃⟩ := image_eqToHom (P := hoDiagram C) (simplexMap (SimplexCategory.σ 0))
      (show vertexPoint 3 ≫ _ = edge 3 3 from SegalGamma.hom_ext (by decide))
      (show vertexPoint 1 ≫ _ = edge 1 1 from SegalGamma.hom_ext (by decide)) e₂
    unfold face
    rw [he₁, he₂, he₃]
    exact (comp_eqToHom _ _).symm
  · refine Eq.trans ((arr B 0 _ _ eB).trans ((congrArg (fun z ↦ HoArrow.ofEdge
      (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z)) hc).trans
          (arr D 2 (c := edge 0 2) (c' := edge 2 2)
        (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) eD).symm)) ?_
    simp only [eqToIso.inv]
    obtain ⟨e₁, he₁⟩ := image_eqToHom (P := hoDiagram C) (simplexMap (SimplexCategory.δ 1))
      (show triangle 2 3 4 ≫ _ = edge 2 4 from SegalGamma.hom_ext (by decide))
      (show triangle 0 1 2 ≫ _ = edge 0 2 from SegalGamma.hom_ext (by decide)) hTW.symm
    unfold face
    rw [he₁]
    exact (comp_eqToHom _ _).symm
  · obtain ⟨t, h₂, h₀, h₁⟩ := hl
    simp only [eqToIso.hom]
    obtain ⟨e₁, he₁⟩ := image_eqToHom (P := hoDiagram C) (simplexMap (SimplexCategory.δ 0))
      (show triangle 0 1 2 ≫ _ = edge 1 2 from SegalGamma.hom_ext (by decide))
      (show triangle 2 3 4 ≫ _ = edge 3 4 from SegalGamma.hom_ext (by decide)) hTW
    obtain ⟨k, hk⟩ := exists_hoArrow_eq (hS 1) (p := (gammaPr (hoDiagram C) (edge 3 4)).obj W)
      (q := (gammaPr (hoDiagram C) (edge 1 2)).obj W)
      (levelArrow hC (𝟙 ((gammaPr (hoDiagram C) (edge 1 2)).obj W)))
      (congrArg (fun s : hoCat (C.obj (1 : ℕ)) ↦ (C.obj (1 : ℕ)).objZero s.as) e₁) rfl
    unfold face
    rw [he₁]
    refine (comp_eqToHom _ _).trans (Eq.trans ?_ hk)
    refine congrArg (levelArrow hC) (comp t _ _ _ _ _ k h₂ h₀ h₁ (arr A 1 _ _ eA) (arr B 1 _ _ eB)
      (hk.trans (idArr 1 2 (by decide)).symm))
  · obtain ⟨t, h₂, h₀, h₁⟩ := hr
    simp only [eqToIso.inv]
    obtain ⟨e₁, he₁⟩ := image_eqToHom (P := hoDiagram C) (simplexMap (SimplexCategory.δ 2))
      (show triangle 2 3 4 ≫ _ = edge 2 3 from SegalGamma.hom_ext (by decide))
      (show triangle 0 1 2 ≫ _ = edge 0 1 from SegalGamma.hom_ext (by decide)) hTW.symm
    obtain ⟨k, hk⟩ := exists_hoArrow_eq (hS 1) (p := (gammaPr (hoDiagram C) (edge 0 1)).obj W)
      (q := (gammaPr (hoDiagram C) (edge 2 3)).obj W)
      (levelArrow hC (𝟙 ((gammaPr (hoDiagram C) (edge 0 1)).obj W))) rfl
      (congrArg (fun s : hoCat (C.obj (1 : ℕ)) ↦ (C.obj (1 : ℕ)).objZero s.as) e₁.symm)
    unfold face
    rw [he₁, ← Category.assoc]
    refine (eqToHom_comp _ _).trans (Eq.trans ?_ hk)
    refine congrArg (levelArrow hC) (comp t _ _ _ _ _ k h₂ h₀ h₁ (arr Cu 1 _ _ eC) (arr D 1 _ _ eD)
      (hk.trans (idArr 0 1 (by decide)).symm))

end CobordismLow.DualLink
