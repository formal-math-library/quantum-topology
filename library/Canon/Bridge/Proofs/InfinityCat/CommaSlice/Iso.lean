/-
Slices of nerves on the image of a functor are nerves of comma categories.
-/
import Canon.Bridge.Proofs.InfinityCat.CommaSlice.Basic

/-!
# The slice on the image of a functor is the nerve of the comma category

For a fully faithful functor injective on objects the map from the nerve of the comma category
over an object to the slice over it on the vertices of the image is an isomorphism, along which
the diagram of a partial section is that of the comma category.

## Main results

* `Canon.RelativeExtension.isIso_commaToSlice`
* `Canon.RelativeExtension.commaToSlice_sliceDiagram`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace Canon.RelativeExtension

variable {D : Type u} [Category.{0} D] {K : Type} [SmallCategory K] (ι : K ⥤ D) (d : D)
  (P : (nerve D : SSet.{u}) _⦋0⦌ → Prop) (hP : ∀ k : K, P (ComposableArrows.mk₀ (ι.obj k)))

/-- Objects over `d` with the same source and the same arrow are equal. -/
theorem costructuredArrow_ext {x y : CostructuredArrow ι d} (h : x.left = y.left)
    (hh : HEq x.hom y.hom) : x = y := by
  obtain ⟨l, r, f⟩ := x
  obtain ⟨l', r', f'⟩ := y
  obtain rfl : l = l' := h
  obtain rfl : r = r' := Subsingleton.elim _ _
  obtain rfl := eq_of_heq hh
  rfl

/-- Arrows over `d` with equal ends and images are equal. -/
theorem costructuredArrow_hom_heq [ι.Faithful] {x y x' y' : CostructuredArrow ι d} (hx : x = x')
    (hy : y = y') (f : x ⟶ y) (g : x' ⟶ y') (h : HEq (ι.map f.left) (ι.map g.left)) :
    HEq f g := by
  subst hx hy
  exact heq_of_eq (CostructuredArrow.hom_ext _ _ (ι.map_injective (eq_of_heq h)))

/-- A continued chain at one of its positions. -/
theorem commaChain_obj_castSucc {m : ℕ} (x : ComposableArrows (CostructuredArrow ι d) m)
    (i : Fin (m + 1)) : (commaChain ι d x).obj i.castSucc = ι.obj (x.obj i).left :=
  congrArg (WithTerminal.map x ⋙ commaCone ι d).obj (topPosition_castSucc m i)

/-- A continued chain at its end. -/
theorem commaChain_obj_last {m : ℕ} (x : ComposableArrows (CostructuredArrow ι d) m) :
    (commaChain ι d x).obj (Fin.last _) = d :=
  congrArg (WithTerminal.map x ⋙ commaCone ι d).obj (topPosition_last m)

/-- An arrow of a continued chain to its end. -/
theorem commaChain_map_last {m : ℕ} (x : ComposableArrows (CostructuredArrow ι d) m)
    (i : Fin (m + 1)) :
    HEq ((commaChain ι d x).map (homOfLE (Fin.le_last i.castSucc))) (x.obj i).hom :=
  commaChain_map_heq ι d x _ (topPosition_castSucc m i) (topPosition_last m)
    (WithTerminal.starTerminal.from _)

/-- An arrow of a continued chain before its end. -/
theorem commaChain_map_castSucc {m : ℕ} (x : ComposableArrows (CostructuredArrow ι d) m)
    {i j : Fin (m + 1)} (f : i ⟶ j) :
    HEq ((commaChain ι d x).map
        (homOfLE (Fin.castSucc_le_castSucc_iff.2 (leOfHom f)) : i.castSucc ⟶ j.castSucc))
      (ι.map (x.map f).left) :=
  commaChain_map_heq ι d x _ (topPosition_castSucc m i) (topPosition_castSucc m j)
    (WithTerminal.incl.map f)

/-- Equal functors have equal arrows. -/
theorem map_heq_of_eq {A : Type} [Category A] {f g : A ⥤ D} (h : f = g) {a b : A} (e : a ⟶ b) :
    HEq (f.map e) (g.map e) := by
  subst h; rfl

include hP in
/-- For a fully faithful functor injective on objects the slice on the image is the nerve of the
comma category. -/
theorem isIso_commaToSlice [ι.Full] [ι.Faithful] (hι : Function.Injective ι.obj)
    (hP' : ∀ v, P v → ∃ k, v = ComposableArrows.mk₀ (ι.obj k)) :
    IsIso (commaToSlice ι d P hP) := by
  have : ∀ m, IsIso ((commaToSlice ι d P hP).app m) := fun m ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · rintro ⟨x⟩ ⟨x'⟩ h
    replace h : commaChain ι d x = commaChain ι d x' := congrArg (fun z ↦ z.1.1) h
    have hobj : ∀ i, x.obj i = x'.obj i := fun i ↦ by
      have hl : (x.obj i).left = (x'.obj i).left := hι ((commaChain_obj_castSucc ι d x i).symm.trans
        ((Functor.congr_obj h _).trans (commaChain_obj_castSucc ι d x' i)))
      refine costructuredArrow_ext ι d hl ?_
      exact (commaChain_map_last ι d x i).symm.trans
        ((map_heq_of_eq h _).trans (commaChain_map_last ι d x' i))
    refine ULift.ext _ _ (CategoryTheory.Functor.hext hobj fun i j f ↦ ?_)
    exact costructuredArrow_hom_heq ι d (hobj i) (hobj j) _ _
      ((commaChain_map_castSucc ι d x f).symm.trans
        ((map_heq_of_eq h _).trans (commaChain_map_castSucc ι d x' f)))
  · rintro ⟨⟨σ₀, hσ⟩, hmem⟩
    obtain ⟨σ, rfl⟩ : ∃ σ : ComposableArrows D (m.unop.len + 1), σ = σ₀ := ⟨σ₀, rfl⟩
    have hk : ∀ i : Fin (m.unop.len + 1), ∃ k, σ.obj i.castSucc = ι.obj k := fun i ↦ by
      obtain ⟨k, hk⟩ := hP' _ (hmem i)
      refine ⟨k, ?_⟩
      exact (congrArg (fun v : ComposableArrows D 0 ↦ v.obj 0) hk :)
    choose k hk using hk
    have hd : σ.obj (Fin.last _) = d := (congrArg (fun v : ComposableArrows D 0 ↦ v.obj 0) hσ :)
    let hom : ∀ i, ι.obj (k i) ⟶ d := fun i ↦
      eqToHom (hk i).symm ≫ σ.map (homOfLE (Fin.le_last i.castSucc)) ≫ eqToHom hd
    let x : ComposableArrows (CostructuredArrow ι d) m.unop.len :=
      { obj := fun i ↦ CostructuredArrow.mk (hom i)
        map := fun {i j} f ↦ CostructuredArrow.homMk (ι.preimage (eqToHom (hk i).symm ≫
            σ.map (homOfLE (Fin.castSucc_le_castSucc_iff.2 (leOfHom f))) ≫ eqToHom (hk j))) (by
          show ι.map _ ≫ hom j = hom i
          simp only [hom, Functor.map_preimage, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]
          rw [← σ.map_comp_assoc]
          rfl)
        map_id := fun i ↦ CostructuredArrow.hom_ext _ _ (ι.map_injective (by
          simp only [CostructuredArrow.homMk_left, CostructuredArrow.id_left,
            Functor.map_preimage, CategoryTheory.Functor.map_id]
          rw [show homOfLE _ = 𝟙 (Fin.castSucc i) from Subsingleton.elim _ _,
            CategoryTheory.Functor.map_id]
          simp))
        map_comp := fun f g ↦ CostructuredArrow.hom_ext _ _ (ι.map_injective (by
          simp only [CostructuredArrow.homMk_left, CostructuredArrow.comp_left,
            Functor.map_preimage, Functor.map_comp, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]
          rw [← σ.map_comp_assoc]
          rfl)) }
    refine ⟨⟨x⟩, Subtype.ext (Subtype.ext ?_)⟩
    show commaChain ι d x = σ
    have hobj : ∀ i, (commaChain ι d x).obj i = σ.obj i := fun i ↦ by
      induction i using Fin.lastCases with
      | last => exact (commaChain_obj_last ι d x).trans hd.symm
      | cast i => exact (commaChain_obj_castSucc ι d x i).trans (hk i).symm
    refine CategoryTheory.Functor.hext hobj fun i j f ↦ ?_
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last =>
        rw [show f = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, hobj]
      | cast i =>
        rw [show f = homOfLE (Fin.le_last i.castSucc) from Subsingleton.elim _ _]
        refine (commaChain_map_last ι d x i).trans ?_
        show HEq (hom i) _
        simp [hom]
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd (leOfHom f) (not_le.2 (Fin.castSucc_lt_last j))
      | cast i =>
        rw [show f = (homOfLE (leOfHom f) : i.castSucc ⟶ j.castSucc) from rfl]
        refine (commaChain_map_castSucc ι d x
          (homOfLE (Fin.castSucc_le_castSucc_iff.1 (leOfHom f)))).trans ?_
        simp [x]

variable {I : Type} [SmallCategory I] (χ : D ⥤ I) {F : I ⥤ SSet.{u}}

/-- The positions of a chain before the end, in the chain continued by an end. -/
theorem initialFace_topPositions (a : SimplexCategory) :
    (SSet.overVertex.initialFace a).toOrderHom.monotone.functor ⋙ topPositions a.len =
      WithTerminal.incl :=
  functor_ext_of_obj_thin fun i ↦ topPosition_castSucc a.len i

/-- The arrows of the comma category to an object under the image of `d`. -/
def commaArrowsLeg {c : I} (h : χ.obj d ⟶ c) :
    (CostructuredArrow.proj ι d ⋙ ι) ⋙ χ ⟶ (Functor.const _).obj c where
  app x := χ.map x.hom ≫ h
  naturality x y f := by
    refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.comp_id _).symm
    exact congrArg (· ≫ h) ((χ.map_comp _ _).symm.trans (congrArg χ.map (CostructuredArrow.w f)))

/-- The positions before the end, carried to the cone, are the comma category. -/
theorem incl_map_commaCone {m : ℕ} (x : ComposableArrows (CostructuredArrow ι d) m) :
    WithTerminal.incl ⋙ WithTerminal.map x ⋙ commaCone ι d =
      x ⋙ CostructuredArrow.proj ι d ⋙ ι :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- Along chains of the comma category, the diagram of a partial section on the slice is that of
the comma category. -/
theorem commaToSlice_sliceDiagram
    (Φ : PartialSection (nerveProj χ) F fun {m} σ ↦
      σ ∈ ((nerve D : SSet.{u}).fullSubcomplex_o P).obj m)
    {c : I} (h : χ.obj d ⟶ c) :
    commaToSlice ι d P hP ≫ sliceDiagram (nerveProj χ) Φ (ComposableArrows.mk₀ d) h =
      partialDiagram χ Φ (CostructuredArrow.proj ι d ⋙ ι) (commaArrowsLeg ι d χ h)
        (fun x ↦ hP x.left) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x₀⟩ ↦ Φ.val_congr ?_ _ _
  obtain ⟨x, rfl⟩ : ∃ x : ComposableArrows (CostructuredArrow ι d) m.unop.len, x = x₀ := ⟨x₀, rfl⟩
  let σ : (slice P (ComposableArrows.mk₀ d : (nerve D : SSet.{u}) _⦋0⦌) : SSet.{u}).obj m :=
    (commaToSlice ι d P hP).app m ⟨x⟩
  let g := (SSet.overVertex.initialFace m.unop).op
  refine (map_mk (p := nerveProj χ) g _ _).trans ?_
  have key : ∀ (σ₁ σ₂ : ComposableArrows D m.unop.len), σ₁ = σ₂ →
      ∀ (φ₁ : χ.obj (σ₁.obj (Fin.last _)) ⟶ c) (φ₂ : χ.obj (σ₂.obj (Fin.last _)) ⟶ c),
      HEq φ₁ φ₂ → mk (nerveProj χ) (m := m) σ₁ φ₁ = mk (nerveProj χ) (m := m) σ₂ φ₂ := by
    rintro σ₁ _ rfl φ₁ φ₂ hφ
    rw [eq_of_heq hφ]
  have e : (SSet.overVertex.initialFace m.unop).toOrderHom.monotone.functor ⋙
      commaChain ι d x = x ⋙ CostructuredArrow.proj ι d ⋙ ι :=
    (congrArg (· ⋙ WithTerminal.map x ⋙ commaCone ι d) (initialFace_topPositions m.unop)).trans
      (incl_map_commaCone ι d x)
  refine key _ _ e _ _ ?_
  let i := (SSet.overVertex.initialFace m.unop).toOrderHom (Fin.last m.unop.len)
  let f := (topPositions m.unop.len ⋙ WithTerminal.map x).map (homOfLE (Fin.le_last i))
  have hlast : (topPositions m.unop.len ⋙ WithTerminal.map x).obj (Fin.last _) =
      WithTerminal.star := congrArg (WithTerminal.map x).obj (topPosition_last _)
  have hi : (topPositions m.unop.len ⋙ WithTerminal.map x).obj i =
      WithTerminal.of (x.obj (Fin.last _)) :=
    congrArg (WithTerminal.map x).obj (topPosition_castSucc _ (Fin.last _))
  have hv : HEq ((commaConeToEnd ι d).app ((topPositions m.unop.len ⋙ WithTerminal.map x).obj i))
      (x.obj (Fin.last _)).hom := by
    rw [hi]; rfl
  rw [← commaCone_map_to_star ι d f hlast] at hv
  have hr : restrictHom (nerveProj χ) g σ.1.1 ≫ eqToHom (last_obj (nerveProj χ) σ) ≫ h =
      χ.map ((commaCone ι d).map f ≫ eqToHom (congrArg (commaCone ι d).obj hlast)) ≫ h := by
    rw [Functor.map_comp, eqToHom_map]
    simp only [restrictHom]
    exact (congrArg (· ≫ eqToHom _ ≫ h) (Category.id_comp _)).trans (Category.assoc _ _ _).symm
  refine (heq_of_eq hr).trans ?_
  have hw : ∀ (a a' : D) (u₁ : a ⟶ d) (u₂ : a' ⟶ d), a = a' → HEq u₁ u₂ →
      HEq (χ.map u₁ ≫ h) (χ.map u₂ ≫ h) := by
    rintro a _ u₁ u₂ rfl hu
    rw [eq_of_heq hu]
  exact hw _ _ _ _ (congrArg (commaCone ι d).obj hi) hv

end Canon.RelativeExtension

end
