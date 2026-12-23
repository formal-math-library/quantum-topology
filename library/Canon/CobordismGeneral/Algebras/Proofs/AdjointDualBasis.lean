import Canon.CobordismGeneral.Algebras.Proofs.AdjointCells
import Canon.CobordismGeneral.Algebras.Proofs.ChainAdjunction

/-!
# Bimodules with adjoints have dual bases

An adjunction cell in the levelwise classification diagram of the chains of bimodules is, in
elements, a pair of maps of chains around each triangle identity.  Writing the image of the unit as
a sum of elementary tensors turns a triangle identity into a finite dual basis: a bimodule with a
right adjoint is finitely generated projective over the algebra on its right, one with a left
adjoint over the algebra on its left.

## Main results

* `CobordismGeneral.Algebras.Chain.exists_dualBasis_of_isAdjointPair`
* `CobordismGeneral.Algebras.Chain.exists_leftDualBasis_of_isAdjointPair`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismGeneral.Algebras

universe v u

/-- Composable arrows of morphisms that meet at equal objects have only the arrow of the composite
morphism as a composite. -/
theorem eq_of_isComposite_isoNerveArrow_eqToHom {C : Type u} [Category.{v} C] {a b b' c : C}
    {f : a ⟶ b} {g : b' ⟶ c} (h : b = b') {w : HoArrow (isoNerve C)}
    (hw : HoArrow.IsComposite (isoNerveArrow f) (isoNerveArrow g) w) :
    w = isoNerveArrow (f ≫ eqToHom h ≫ g) :=
  hw.unique_of_isSegalSpace (isSegalSpace_isoNerve C) (isComposite_isoNerveArrow_eqToHom f h g)

namespace Chain

variable {k : Type} [Field k]

/-- A map of chains whose arrow is an identity keeps the vectors. -/
theorem app_coe_of_isoNerveArrow_eq_id {p : ℕ} {C D : Chain k p} {f : C ⟶ D} {z}
    (h : isoNerveArrow f = HoArrow.id z) {i j : Fin (p + 1)} (hij : i ≤ j)
    (x : C.car i j hij) : (Hom.app f hij x : CountableSpace k) = x := by
  have hs : z = isoNervePoint C := by
    have := congrArg (·.src) h
    exact this.symm.trans (isoNerveArrow_src f)
  subst hs
  have ht : D = C := isoNervePoint_injective
    (((isoNerveArrow_tgt f).symm.trans (congrArg (·.tgt) h)))
  subst ht
  rw [isoNerveArrow_id] at h
  rw [isoNerveArrow_injective h]
  rfl

/-- The value of a composite of three maps with identifications between them, read off the first
two images of an element. -/
theorem app_coe_of_triangle {p : ℕ} {C₀ C₁ C₁' C₂ C₂' C₃ : Chain k p} {f : C₀ ⟶ C₁}
    {h₁ : C₁ = C₁'} {g : C₁' ⟶ C₂} {h₂ : C₂ = C₂'} {l : C₂' ⟶ C₃} {i j : Fin (p + 1)}
    {hij : i ≤ j} {x : C₀.car i j hij} {r : CountableSpace k}
    (e : (Hom.app (f ≫ eqToHom h₁ ≫ g ≫ eqToHom h₂ ≫ l) hij x : CountableSpace k) = r)
    (y : C₁'.car i j hij) (z : C₂'.car i j hij)
    (hy : (Hom.app f hij x : CountableSpace k) = y)
    (hz : (Hom.app g hij y : CountableSpace k) = z) :
    (Hom.app l hij z : CountableSpace k) = r := by
  simp only [comp_app, LinearMap.comp_apply] at e
  rwa [eqToHom_app_eq h₁ _ y hy, eqToHom_app_eq h₂ _ z hz] at e

/-- Every element of a composite is a finite sum of composites. -/
theorem exists_eq_sum_comp {p : ℕ} (W : Chain k p) {i j l : Fin (p + 1)} (hij : i ≤ j)
    (hjl : j ≤ l) (z : W.car i l (hij.trans hjl)) :
    ∃ (n : ℕ) (x : Fin n → W.car i j hij) (y : Fin n → W.car j l hjl),
      ∑ a, W.comp hij hjl (x a) (y a) = z := by
  induction z using (W.balanced hij hjl).induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, rfl⟩
  | tmul m q => exact ⟨1, fun _ => m, fun _ => q, Fin.sum_univ_one _⟩
  | add u v hu hv =>
    obtain ⟨n, x, y, hu⟩ := hu
    obtain ⟨n', x', y', hv⟩ := hv
    refine ⟨n + n', Fin.append x x', Fin.append y y', ?_⟩
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hu, hv]

/-- The element form of an adjunction cell: the identification, the four whiskerings on the faces
that they keep, and the two triangle identities. -/
theorem exists_triangles_of_isAdjunctionCell {W : Chain k 4}
    (h : AdmitsAdjoints.IsAdjunctionCell (levelNerves (chainFunctor k))
      (isoNervePoint (C := (chainFunctor k).obj (op ⦋4⦌)) W)) :
    ∃ (T : tri W 0 1 2 ≅ tri W 2 3 4) (A : tri W 3 3 4 ⟶ tri W 1 3 4)
      (B : tri W 1 2 4 ⟶ tri W 1 2 2) (C : tri W 0 1 1 ⟶ tri W 0 1 3)
      (D : tri W 0 2 3 ⟶ tri W 2 2 3),
      (∀ {i j : Fin 2} (hij : i ≤ j) x,
        (Hom.app ((chainPull (chainFunctor k) (SimplexCategory.δ (0 : Fin 3))).map A) hij x :
          CountableSpace k) = x) ∧
      (∀ {i j : Fin 2} (hij : i ≤ j) x,
        (Hom.app ((chainPull (chainFunctor k) (SimplexCategory.δ (2 : Fin 3))).map B) hij x :
          CountableSpace k) = x) ∧
      (∀ {i j : Fin 2} (hij : i ≤ j) x,
        (Hom.app ((chainPull (chainFunctor k) (SimplexCategory.δ (2 : Fin 3))).map C) hij x :
          CountableSpace k) = x) ∧
      (∀ {i j : Fin 2} (hij : i ≤ j) x,
        (Hom.app ((chainPull (chainFunctor k) (SimplexCategory.δ (0 : Fin 3))).map D) hij x :
          CountableSpace k) = x) ∧
      (∀ {i j : Fin 2} (hij : i ≤ j) x,
        (Hom.app ((chainPull (chainFunctor k) (SimplexCategory.δ (0 : Fin 3))).map T.hom ≫
          eqToHom (face_eq_face (chainFunctor k) W 0 1 2 3 4 3 3 4 (by decide)) ≫
          (chainPull (chainFunctor k) (SimplexCategory.δ 1)).map A ≫
          eqToHom (face_eq_face (chainFunctor k) W 1 1 1 3 4 1 2 4 (by decide)) ≫
          (chainPull (chainFunctor k) (SimplexCategory.δ 1)).map B) hij x : CountableSpace k) = x) ∧
      ∀ {i j : Fin 2} (hij : i ≤ j) x,
        (Hom.app ((chainPull (chainFunctor k) (SimplexCategory.δ (1 : Fin 3))).map C ≫
          eqToHom (face_eq_face (chainFunctor k) W 1 1 0 1 3 0 2 3 (by decide)) ≫
          (chainPull (chainFunctor k) (SimplexCategory.δ 1)).map D ≫
          eqToHom (face_eq_face (chainFunctor k) W 1 2 2 2 3 2 3 4 (by decide)) ≫
          (chainPull (chainFunctor k) (SimplexCategory.δ 2)).map T.inv) hij x :
            CountableSpace k) = x := by
  obtain ⟨eA, eB, eC, eD, eT, eT', hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, hTs, hTt, h₁, h₂,
    hA, hB, hC, hD, -, -, ⟨z, hz, hl⟩, ⟨z', hz', hr⟩⟩ :=
    (unitCounitCell_iff_adjunctionArrows (Y := levelNerves (chainFunctor k)) _).1 h
  have htri : ∀ a b c : Fin 5, triangleOf (levelNerves (chainFunctor k))
      (isoNervePoint (C := (chainFunctor k).obj (op ⦋4⦌)) W) a b c = isoNervePoint (tri W a b c) :=
    fun a b c => map_isoNervePoint (G := chainFunctor k) _ W
  have hface : ∀ (i : Fin 3) {X X' : (chainFunctor k).obj (op ⦋2⦌)} (f : X ⟶ X'),
      HoArrow.map ((levelNerves (chainFunctor k)).δ i) (isoNerveArrow f) =
        isoNerveArrow ((chainPull (chainFunctor k) (SimplexCategory.δ i)).map f) :=
    fun i _ _ f => map_isoNerveArrow _ f
  obtain ⟨A, rfl⟩ := exists_isoNerveArrow_of_src_tgt eA (hAs.trans (htri _ _ _))
    (hAt.trans (htri _ _ _))
  obtain ⟨B, rfl⟩ := exists_isoNerveArrow_of_src_tgt eB (hBs.trans (htri _ _ _))
    (hBt.trans (htri _ _ _))
  obtain ⟨C, rfl⟩ := exists_isoNerveArrow_of_src_tgt eC (hCs.trans (htri _ _ _))
    (hCt.trans (htri _ _ _))
  obtain ⟨D, rfl⟩ := exists_isoNerveArrow_of_src_tgt eD (hDs.trans (htri _ _ _))
    (hDt.trans (htri _ _ _))
  obtain ⟨T, rfl⟩ := exists_isoNerveArrow_of_src_tgt eT (hTs.trans (htri _ _ _))
    (hTt.trans (htri _ _ _))
  have hT : IsIso T := (isIso_isoNerveArrow_iff T).1 ⟨⟨eT', h₁⟩, ⟨eT', h₂⟩⟩
  obtain ⟨T', rfl⟩ : ∃ T' : tri W 2 3 4 ⟶ tri W 0 1 2, eT' = isoNerveArrow T' := by
    obtain ⟨x, y, w, p, q, r, -, e₁, e₂, e₃⟩ := id h₂
    refine exists_isoNerveArrow_of_src_tgt eT' ?_ ?_
    · exact ((congrArg (·.src) e₁).trans (congrArg (·.src) e₃).symm).trans (isoNerveArrow_tgt T)
    · exact ((congrArg (·.tgt) e₁).trans (congrArg (·.src) e₂).symm).trans (isoNerveArrow_src T)
  have hT' : T' = inv T := by
    have h := (isComposite_isoNerveArrow_iff T' T _).1 h₂
    exact IsIso.eq_inv_of_inv_hom_id (f := T) (isoNerveArrow_injective (h.symm.trans
      ((congrArg HoArrow.id (isoNerveArrow_tgt T)).trans (isoNerveArrow_id _))))
  subst hT'
  replace hA := (hface _ A).symm.trans hA
  replace hB := (hface _ B).symm.trans hB
  replace hC := (hface _ C).symm.trans hC
  replace hD := (hface _ D).symm.trans hD
  erw [hface] at hl hr
  rw [hface, hface] at hz hz'
  have hz₁ := eq_of_isComposite_isoNerveArrow_eqToHom
    (face_eq_face (chainFunctor k) W 1 1 1 3 4 1 2 4 (by decide)) hz
  have hz₂ := eq_of_isComposite_isoNerveArrow_eqToHom
    (face_eq_face (chainFunctor k) W 1 1 0 1 3 0 2 3 (by decide)) hz'
  subst hz₁ hz₂
  have hl' := eq_of_isComposite_isoNerveArrow_eqToHom
    (face_eq_face (chainFunctor k) W 0 1 2 3 4 3 3 4 (by decide)) hl
  have hr' := eq_of_isComposite_isoNerveArrow_eqToHom
    (face_eq_face (chainFunctor k) W 1 2 2 2 3 2 3 4 (by decide)) hr
  simp only [Category.assoc] at hr'
  exact ⟨@asIso _ _ _ _ T hT, A, B, C, D, app_coe_of_isoNerveArrow_eq_id hA,
    app_coe_of_isoNerveArrow_eq_id hB, app_coe_of_isoNerveArrow_eq_id hC,
    app_coe_of_isoNerveArrow_eq_id hD, app_coe_of_isoNerveArrow_eq_id hl'.symm,
    app_coe_of_isoNerveArrow_eq_id hr'.symm⟩

/-- A finite dual basis over the algebra on the right passes along an isomorphism. -/
theorem exists_dualBasis_of_iso {E F : Chain k 1} (e : E ≅ F)
    (h : ∃ (n : ℕ) (y : Fin n → F.car 0 1 (by decide))
      (g : Fin n → (F.car 0 1 (by decide) →ₗ[k] F.car 1 1 le_rfl)),
      (∀ i m b, g i (F.comp (by decide) le_rfl m b) = F.comp le_rfl le_rfl (g i m) b) ∧
      ∀ m, ∑ i, F.comp (by decide) le_rfl (y i) (g i m) = m) :
    ∃ (n : ℕ) (y : Fin n → E.car 0 1 (by decide))
      (g : Fin n → (E.car 0 1 (by decide) →ₗ[k] E.car 1 1 le_rfl)),
      (∀ i m b, g i (E.comp (by decide) le_rfl m b) = E.comp le_rfl le_rfl (g i m) b) ∧
      ∀ m, ∑ i, E.comp (by decide) le_rfl (y i) (g i m) = m := by
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  have inv_hom : ∀ {a c : Fin 2} (h : a ≤ c) x, Hom.app e.inv h (Hom.app e.hom h x) = x :=
    fun h x => congrArg (fun f => Hom.app f h x) e.hom_inv_id
  obtain ⟨n, y, g, hg, hy⟩ := h
  refine ⟨n, fun i => Hom.app e.inv h01 (y i),
    fun i => Hom.app e.inv le_rfl ∘ₗ g i ∘ₗ Hom.app e.hom h01, fun i m b => ?_, fun m => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [e.hom.map_comp, hg, e.inv.map_comp, inv_hom]
  · simp only [LinearMap.comp_apply]
    refine Eq.trans ?_ (inv_hom h01 m)
    refine Eq.trans ?_ (congrArg (Hom.app e.inv h01) (hy (Hom.app e.hom h01 m)))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (e.inv.map_comp _ _ _ _).symm

/-- A finite dual basis over the algebra on the left passes along an isomorphism. -/
theorem exists_leftDualBasis_of_iso {E F : Chain k 1} (e : E ≅ F)
    (h : ∃ (n : ℕ) (x : Fin n → F.car 0 1 (by decide))
      (f : Fin n → (F.car 0 1 (by decide) →ₗ[k] F.car 0 0 le_rfl)),
      (∀ i a m, f i (F.comp le_rfl (by decide) a m) = F.comp le_rfl le_rfl a (f i m)) ∧
      ∀ m, ∑ i, F.comp le_rfl (by decide) (f i m) (x i) = m) :
    ∃ (n : ℕ) (x : Fin n → E.car 0 1 (by decide))
      (f : Fin n → (E.car 0 1 (by decide) →ₗ[k] E.car 0 0 le_rfl)),
      (∀ i a m, f i (E.comp le_rfl (by decide) a m) = E.comp le_rfl le_rfl a (f i m)) ∧
      ∀ m, ∑ i, E.comp le_rfl (by decide) (f i m) (x i) = m := by
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  have inv_hom : ∀ {a c : Fin 2} (h : a ≤ c) x, Hom.app e.inv h (Hom.app e.hom h x) = x :=
    fun h x => congrArg (fun f => Hom.app f h x) e.hom_inv_id
  obtain ⟨n, x, f, hf, hx⟩ := h
  refine ⟨n, fun i => Hom.app e.inv h01 (x i),
    fun i => Hom.app e.inv le_rfl ∘ₗ f i ∘ₗ Hom.app e.hom h01, fun i a m => ?_, fun m => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [e.hom.map_comp, hf, e.inv.map_comp, inv_hom]
  · simp only [LinearMap.comp_apply]
    refine Eq.trans ?_ (inv_hom h01 m)
    refine Eq.trans ?_ (congrArg (Hom.app e.inv h01) (hx (Hom.app e.hom h01 m)))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (e.inv.map_comp _ _ _ _).symm

/-- The left 1-morphism of an adjunction cell has a dual basis over the algebra on its right. -/
theorem exists_dualBasis_of_isAdjunctionCell {W : Chain k 4}
    (h : AdmitsAdjoints.IsAdjunctionCell (levelNerves (chainFunctor k))
      (isoNervePoint (C := (chainFunctor k).obj (op ⦋4⦌)) W)) :
    ∃ (n : ℕ) (y : Fin n → W.car 1 2 (by decide))
      (g : Fin n → (W.car 1 2 (by decide) →ₗ[k] W.car 2 2 le_rfl)),
      (∀ i m b, g i (W.comp (by decide) le_rfl m b) = W.comp le_rfl le_rfl (g i m) b) ∧
      ∀ m, ∑ i, W.comp (by decide) le_rfl (y i) (g i m) = m := by
  have h12 : (1 : Fin 5) ≤ 2 := by decide
  have h23 : (2 : Fin 5) ≤ 3 := by decide
  have h34 : (3 : Fin 5) ≤ 4 := by decide
  obtain ⟨T, A, B, C, D, hA, hB, -, -, hl, -⟩ := exists_triangles_of_isAdjunctionCell h
  -- the image of the unit
  let u : W.car 1 3 (h12.trans h23) := Hom.app A (show (0 : Fin 3) ≤ 1 by decide) (W.one 3)
  obtain ⟨n, x, y, hu⟩ := W.exists_eq_sum_comp h12 h23 u
  -- the counit, on the elements of the copy
  let ε : W.car 2 4 (h23.trans h34) →ₗ[k] W.car 2 2 le_rfl :=
    Hom.app B (show (1 : Fin 3) ≤ 2 by decide)
  let t : W.car 1 2 h12 →ₗ[k] W.car 3 4 h34 := Hom.app T.hom (show (1 : Fin 3) ≤ 2 by decide)
  let t₂ : W.car 2 2 le_rfl →ₗ[k] W.car 4 4 le_rfl := Hom.app T.hom (le_refl (2 : Fin 3))
  let b₂ : W.car 4 4 le_rfl →ₗ[k] W.car 2 2 le_rfl := Hom.app B (le_refl (2 : Fin 3))
  have hb₂ : ∀ b, b₂ (t₂ b) = b := fun b => Subtype.ext
    (app_coe_of_triangle (hl (le_refl (1 : Fin 2)) b) (t₂ b) (t₂ b) rfl
      (hA (le_refl (1 : Fin 2)) (t₂ b)))
  have hsum : ∀ m, ∑ i, W.comp h12 le_rfl (x i) (ε (W.comp h23 h34 (y i) (t m))) = m := by
    intro m
    let w : W.car 1 4 (h12.trans (h23.trans h34)) := W.comp (h12.trans h23) h34 u (t m)
    have hw : (Hom.app A (show (0 : Fin 3) ≤ 2 by decide) (t m) : CountableSpace k) = w := by
      have h1 := A.map_comp (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
        (W.one 3) (t m)
      have h2 : Hom.app A (show (1 : Fin 3) ≤ 2 by decide) (t m) = t m :=
        Subtype.ext (hA (show (0 : Fin 2) ≤ 1 by decide) (t m))
      exact congrArg Subtype.val ((congrArg (Hom.app A (show (0 : Fin 3) ≤ 2 by decide))
        (W.one_comp h34 (t m)).symm).trans (h1.trans (congrArg (W.comp (h12.trans h23) h34 u) h2)))
    refine Subtype.ext (Eq.trans ?_
      (app_coe_of_triangle (hl (show (0 : Fin 2) ≤ 1 by decide) m) (t m) w rfl hw))
    let β : W.car 1 4 (h12.trans (h23.trans h34)) →ₗ[k] W.car 1 2 h12 :=
      Hom.app B (show (0 : Fin 3) ≤ 2 by decide)
    have hβ : ∀ (p : W.car 1 2 h12) (q : W.car 2 4 (h23.trans h34)),
        β (W.comp h12 (h23.trans h34) p q) = W.comp h12 le_rfl p (ε q) := fun p q =>
      (B.map_comp (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide) p q).trans
        (congrArg (fun z : W.car 1 2 h12 => W.comp h12 le_rfl z (ε q))
          (Subtype.ext (hB (show (0 : Fin 2) ≤ 1 by decide) p)))
    have hsum' : ∑ i, W.comp h12 le_rfl (x i) (ε (W.comp h23 h34 (y i) (t m))) = β w := by
      simp only [w, ← hu, map_sum, LinearMap.sum_apply, W.assoc h12 h23 h34, hβ]
    exact congrArg Subtype.val hsum'
  refine ⟨n, x, fun i => ε ∘ₗ W.comp h23 h34 (y i) ∘ₗ t, fun i m b => ?_, hsum⟩
  simp only [LinearMap.comp_apply]
  rw [show t (W.comp h12 le_rfl m b) = W.comp h34 le_rfl (t m) (t₂ b) from
      T.hom.map_comp (show (1 : Fin 3) ≤ 2 by decide) le_rfl m b, ← W.assoc]
  exact (B.map_comp (show (1 : Fin 3) ≤ 2 by decide) le_rfl _ _).trans
    (congrArg (W.comp le_rfl le_rfl _) (hb₂ b))

/-- The first 1-morphism of an adjunction cell, a copy of its right adjoint, has a dual basis over
the algebra on its left. -/
theorem exists_leftDualBasis_of_isAdjunctionCell {W : Chain k 4}
    (h : AdmitsAdjoints.IsAdjunctionCell (levelNerves (chainFunctor k))
      (isoNervePoint (C := (chainFunctor k).obj (op ⦋4⦌)) W)) :
    Nonempty (tri W 0 1 2 ≅ tri W 2 3 4) ∧
    ∃ (n : ℕ) (z : Fin n → W.car 0 1 (by decide))
      (f : Fin n → (W.car 0 1 (by decide) →ₗ[k] W.car 0 0 le_rfl)),
      (∀ i a m, f i (W.comp le_rfl (by decide) a m) = W.comp le_rfl le_rfl a (f i m)) ∧
      ∀ m, ∑ i, W.comp le_rfl (by decide) (f i m) (z i) = m := by
  have h01 : (0 : Fin 5) ≤ 1 := by decide
  have h12 : (1 : Fin 5) ≤ 2 := by decide
  have h23 : (2 : Fin 5) ≤ 3 := by decide
  obtain ⟨T, A, B, C, D, -, -, hC, hD, -, hr⟩ := exists_triangles_of_isAdjunctionCell h
  refine ⟨⟨T⟩, ?_⟩
  -- the image of the unit
  let u : W.car 1 3 (h12.trans h23) := Hom.app C (show (1 : Fin 3) ≤ 2 by decide) (W.one 1)
  obtain ⟨n, x, y, hu⟩ := W.exists_eq_sum_comp h12 h23 u
  let ε : W.car 0 2 (h01.trans h12) →ₗ[k] W.car 2 2 le_rfl :=
    Hom.app D (show (0 : Fin 3) ≤ 1 by decide)
  let d₀ : W.car 0 0 le_rfl →ₗ[k] W.car 2 2 le_rfl := Hom.app D (le_refl (0 : Fin 3))
  let t₀ : W.car 2 2 le_rfl →ₗ[k] W.car 0 0 le_rfl := Hom.app T.inv (le_refl (0 : Fin 3))
  let t : W.car 2 3 h23 →ₗ[k] W.car 0 1 h01 := Hom.app T.inv (show (0 : Fin 3) ≤ 1 by decide)
  have ht₀ : ∀ a, t₀ (d₀ a) = a := fun a => Subtype.ext
    (app_coe_of_triangle (hr (le_refl (0 : Fin 2)) a) a (d₀ a) (hC (le_refl (0 : Fin 2)) a) rfl)
  refine ⟨n, fun i => t (y i), fun i => t₀ ∘ₗ ε ∘ₗ (W.comp h01 h12).flip (x i),
    fun i a m => ?_, fun m => ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.flip_apply]
    rw [W.assoc, show ε (W.comp le_rfl (h01.trans h12) a (W.comp h01 h12 m (x i))) =
        W.comp le_rfl le_rfl (d₀ a) (ε (W.comp h01 h12 m (x i))) from
      D.map_comp (le_refl (0 : Fin 3)) (show (0 : Fin 3) ≤ 1 by decide) _ _]
    exact (T.inv.map_comp (le_refl (0 : Fin 3)) (le_refl (0 : Fin 3)) _ _).trans
      (congrArg (fun b : W.car 0 0 le_rfl => W.comp le_rfl le_rfl b _) (ht₀ a))
  · simp only [LinearMap.comp_apply, LinearMap.flip_apply]
    let w : W.car 0 3 (h01.trans (h12.trans h23)) := W.comp h01 (h12.trans h23) m u
    have hw : (Hom.app C (show (0 : Fin 3) ≤ 2 by decide) m : CountableSpace k) = w := by
      have h1 := C.map_comp (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
        m (W.one 1)
      have h2 : Hom.app C (show (0 : Fin 3) ≤ 1 by decide) m = m :=
        Subtype.ext (hC (show (0 : Fin 2) ≤ 1 by decide) m)
      exact congrArg Subtype.val ((congrArg (Hom.app C (show (0 : Fin 3) ≤ 2 by decide))
        (W.comp_one h01 m).symm).trans
          (h1.trans (congrArg (fun z : W.car 0 1 h01 => W.comp h01 (h12.trans h23) z u) h2)))
    let δ : W.car 0 3 (h01.trans (h12.trans h23)) →ₗ[k] W.car 2 3 h23 :=
      Hom.app D (show (0 : Fin 3) ≤ 2 by decide)
    have hδ : ∀ (p : W.car 0 2 (h01.trans h12)) (q : W.car 2 3 h23),
        δ (W.comp (h01.trans h12) h23 p q) = W.comp le_rfl h23 (ε p) q := fun p q =>
      (D.map_comp (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide) p q).trans
        (congrArg (W.comp le_rfl h23 (ε p))
          (Subtype.ext (hD (show (0 : Fin 2) ≤ 1 by decide) q)))
    have hsum : ∑ i, W.comp le_rfl h01 (t₀ (ε (W.comp h01 h12 m (x i)))) (t (y i)) = t (δ w) := by
      simp only [w, ← hu, map_sum, ← W.assoc h01 h12 h23, hδ]
      exact Finset.sum_congr rfl fun i _ =>
        (T.inv.map_comp (le_refl (0 : Fin 3)) (show (0 : Fin 3) ≤ 1 by decide) _ _).symm
    refine hsum.trans (Subtype.ext ?_)
    exact app_coe_of_triangle (hr (show (0 : Fin 2) ≤ 1 by decide) m) w (δ w) hw rfl

/-- **A bimodule with a right adjoint has a finite dual basis over the algebra on its right.** -/
theorem exists_dualBasis_of_isAdjointPair {E : Chain k 1} {r}
    (h : AdmitsAdjoints.IsAdjointPair (levelNerves (chainFunctor k))
      (isoNervePoint (C := (chainFunctor k).obj (op ⦋1⦌)) E) r) :
    ∃ (n : ℕ) (y : Fin n → E.car 0 1 (by decide))
      (g : Fin n → (E.car 0 1 (by decide) →ₗ[k] E.car 1 1 le_rfl)),
      (∀ i m b, g i (E.comp (by decide) le_rfl m b) = E.comp le_rfl le_rfl (g i m) b) ∧
      ∀ m, ∑ i, E.comp (by decide) le_rfl (y i) (g i m) = m := by
  obtain ⟨ω, hω, ⟨e, he, hs, ht⟩, -⟩ := h
  obtain ⟨W, rfl⟩ : ∃ W, isoNervePoint (C := (chainFunctor k).obj (op ⦋4⦌)) W = ω :=
    ⟨_, isoNervePoint_isoNerveObj ω⟩
  obtain ⟨a⟩ := nonempty_iso_of_isIso (C := (chainFunctor k).obj (op ⦋1⦌)) he hs
    (ht.trans (map_isoNervePoint _ W))
  exact exists_dualBasis_of_iso a (exists_dualBasis_of_isAdjunctionCell hω)

/-- **A bimodule with a left adjoint has a finite dual basis over the algebra on its left.** -/
theorem exists_leftDualBasis_of_isAdjointPair {E : Chain k 1} {l}
    (h : AdmitsAdjoints.IsAdjointPair (levelNerves (chainFunctor k)) l
      (isoNervePoint (C := (chainFunctor k).obj (op ⦋1⦌)) E)) :
    ∃ (n : ℕ) (x : Fin n → E.car 0 1 (by decide))
      (f : Fin n → (E.car 0 1 (by decide) →ₗ[k] E.car 0 0 le_rfl)),
      (∀ i a m, f i (E.comp le_rfl (by decide) a m) = E.comp le_rfl le_rfl a (f i m)) ∧
      ∀ m, ∑ i, E.comp le_rfl (by decide) (f i m) (x i) = m := by
  obtain ⟨ω, hω, -, ⟨e, he, hs, ht⟩⟩ := h
  obtain ⟨W, rfl⟩ : ∃ W, isoNervePoint (C := (chainFunctor k).obj (op ⦋4⦌)) W = ω :=
    ⟨_, isoNervePoint_isoNerveObj ω⟩
  obtain ⟨a⟩ := nonempty_iso_of_isIso (C := (chainFunctor k).obj (op ⦋1⦌)) he hs
    (ht.trans (map_isoNervePoint _ W))
  obtain ⟨⟨T⟩, hW⟩ := exists_leftDualBasis_of_isAdjunctionCell hω
  refine exists_leftDualBasis_of_iso (a ≪≫
    eqToIso (face_eq_edge (chainFunctor k) W 2 2 3 4 2 3 (by decide)).symm ≪≫
    (chainPull (chainFunctor k) (SimplexCategory.δ (2 : Fin 3))).mapIso T.symm ≪≫
    eqToIso (face_eq_edge (chainFunctor k) W 2 0 1 2 0 1 (by decide))) hW

end Chain

end CobordismGeneral.Algebras
