/-
The total space of a coCartesian fibration and the relative nerve of its rectification.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.HomotopyComposite
import Canon.Bridge.Proofs.InfinityCat.Rectification.PrismLift
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathStart
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationEquivalence

/-!
# The zigzag to the relative nerve of the rectification

For a coCartesian fibration with quasicategories as values of its rectification, the ends of
invertible paths from simplices with slice sections to the relative nerve form a trivial
fibration.

## Main results

* `InfinityCat.Rectification.rlp_pathEnd_elementsToRelativeNerve`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.modelCategoryQuillen

namespace InfinityCat.Rectification

open Canon.RelativeNerve

noncomputable section

variable {I : Type u} [Category.{0} I] {C : SSet.{u}} {p : C ⟶ nerve I}

/-- Every vertex of the relative nerve comes from a vertex with a slice section. -/
theorem exists_elementsToRelativeNerve_eq (y : Simplex (straighten p) 0) :
    ∃ x : (elements p).obj (op ⦋0⦌), (elementsToRelativeNerve p).app (op ⦋0⦌) x = y := by
  let i : I := y.base.obj (Fin.last 0)
  have hσ : 𝟙 (Δ[0] : SSet.{u}) ≫ constChain (Δ[0] : SSet.{u}) i =
      SSet.yonedaEquiv.symm y.base := by
    refine (Category.id_comp _).trans (NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _
      fun β => ?_))
    exact whiskerLeft_eq_const y.base (stdSimplex.asOrderHom β) fun _ =>
      @Subsingleton.elim (Fin 1) _ _ _
  have hs' : IsSliceSection p (constChain (Δ[0] : SSet.{u}) i)
      (fromArrOver i (Δ[0] : SSet.{u}) ≫ (y.fibre (Fin.last 0)).1) := by
    refine ⟨?_, fun e he => ?_⟩
    · refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (y.fibre (Fin.last 0)).2.1 Δ) ((fromArrOver i _).app Δ z)
    · obtain ⟨v, hv⟩ := he
      show IsCoCartesianEdge p ((y.fibre (Fin.last 0)).1.app _ (e.1.1, underChain e.1.2 e.2))
      rw [show e.1.1 = (Δ[0] : SSet.{u}).σ 0 v from hv]
      exact (y.fibre (Fin.last 0)).2.2 _ _
  let xs : SectionSimplex p 0 :=
    { base := y.base
      sect := arrMap (𝟙 _) hσ ≫ fromArrOver i (Δ[0] : SSet.{u}) ≫ (y.fibre (Fin.last 0)).1
      isSection := hs'.arrMap hσ }
  refine ⟨xs, Simplex.ext rfl (heq_of_eq (funext fun j => ?_))⟩
  obtain rfl : j = Fin.last 0 := @Subsingleton.elim (Fin 1) _ _ _
  refine Subtype.ext (NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_))
  refine congrArg ((y.fibre (Fin.last 0)).1.app Δ) (Prod.ext ?_ ?_)
  · exact stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
        @Subsingleton.elim (Fin 1) _ _ _)))
  refine Eq.trans ?_ (underChain_underArrow z.2 rfl)
  refine underChain_congr ((arrMap (𝟙 _) hσ).app Δ ((pushMap xs.base (Fin.last 0)).app Δ z)).2 rfl
    rfl fun l => ?_
  show y.base.map (homOfLE _) ≫ (z.2.obj l).hom = eqToHom _ ≫ (z.2.obj l).hom ≫ 𝟙 _
  exact (congrArg (· ≫ (z.2.obj l).hom) (map_homOfLE_eq y.base _
    (@Subsingleton.elim (Fin 1) _ _ _))).trans
      (congrArg (eqToHom _ ≫ ·) (Category.comp_id _).symm)

/-- Simplices of the relative nerve with one chain agree at a vertex when their initial segments
there agree. -/
theorem fibre_eq_of_pull {F : I ⥤ SSet.{u}} {m : ℕ} {b : ComposableArrows I m} {fs ft} {cs ct}
    (j : Fin (m + 1))
    (h : (⟨b, fs, cs⟩ : Simplex F m).pull (b := ⦋m⦌) (initialSegment j) =
      (⟨b, ft, ct⟩ : Simplex F m).pull (b := ⦋m⦌) (initialSegment j)) :
    fs j = ft j := by
  have hq := congr_arg_heq (fun s : Simplex F (⦋(j : ℕ)⦌ : SimplexCategory).len => s.fibre) h
  have hh := eq_of_heq hq
  have h' := congrFun hh (Fin.last (j : ℕ))
  have e : initialRestrict (initialSegment j) (Fin.last (j : ℕ)) = 𝟙 ⦋(j : ℕ)⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  exact ((F.obj (b.obj j)).map_id_apply _ (fs j)).symm.trans
    ((congrArg (fun g : (⦋(j : ℕ)⦌ : SimplexCategory) ⟶ ⦋(j : ℕ)⦌ =>
      (F.obj (b.obj j)).map g.op (fs j)) e).symm.trans
        (h'.trans ((congrArg (fun g : (⦋(j : ℕ)⦌ : SimplexCategory) ⟶ ⦋(j : ℕ)⦌ =>
          (F.obj (b.obj j)).map g.op (ft j)) e).trans
            ((F.obj (b.obj j)).map_id_apply _ (ft j)))))

/-- A family agreeing with the components of a simplex below the last vertex and over the boundary
and time `1` is compatible. -/
theorem isFamily_of_eq_constFamily {F : I ⥤ SSet.{u}} {k : ℕ} (y : Simplex F (k + 1))
    (W : ∀ j : Fin (k + 1 + 1), (Δ[(j : ℕ)] : SSet.{u}) ⊗ Δ[1] ⟶ F.obj (y.base.obj j))
    (hWc : ∀ j : Fin (k + 1), W j.castSucc = constFamily Δ[1] y j.castSucc)
    (hconst : ∀ (j : Fin (k + 1 + 1)) (Δ : SimplexCategoryᵒᵖ) (β : (Δ[(j : ℕ)] : SSet.{u}).obj Δ)
      (e : (Δ[1] : SSet.{u}).obj Δ),
      ((SSet.stdSimplex.map (initialSegment j)).app Δ β ∈
          (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj Δ ∨
        ∀ l, stdSimplex.asOrderHom e l = 1) →
      (W j).app Δ (β, e) = (constFamily Δ[1] y j).app Δ (β, e)) :
    IsFamily y.base W := by
  intro i j h
  induction j using Fin.lastCases with
  | cast j =>
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (lt_of_le_of_lt h (Fin.castSucc_lt_last j)).ne
    rw [hWc, hWc]
    exact isFamily_constFamily Δ[1] y _ _ h
  | last =>
    induction i using Fin.lastCases with
    | last =>
      rw [show initialIncl h = 𝟙 ⦋k + 1⦌ from
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl),
        map_homOfLE_eq y.base h rfl, eqToHom_refl]
      refine Eq.trans ?_ ((congrArg (W _ ≫ ·) (F.map_id _)).trans (Category.comp_id _)).symm
      exact (congrArg (· ≫ W _) ((congrArg (· ▷ Δ[1]) (SSet.stdSimplex.map_id _)).trans
        (id_whiskerRight _ _))).trans (Category.id_comp _)
    | cast i =>
      refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
      have hz : (SSet.stdSimplex.map (initialSegment (Fin.last (k + 1)))).app Δ
          ((SSet.stdSimplex.map (initialIncl h)).app Δ z.1) ∈
            (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj Δ := fun hsur => by
        obtain ⟨l, hl⟩ := hsur (Fin.last (k + 1))
        have h₁ : (stdSimplex.asOrderHom z.1 l : ℕ) = k + 1 := congrArg Fin.val hl
        have h₂ : (stdSimplex.asOrderHom z.1 l : ℕ) < (i : ℕ) + 1 :=
          (stdSimplex.asOrderHom z.1 l).isLt
        omega
      show (W (Fin.last (k + 1))).app Δ ((SSet.stdSimplex.map (initialIncl h)).app Δ z.1, z.2) =
        (F.map (y.base.map (homOfLE h))).app Δ ((W i.castSucc).app Δ (z.1, z.2))
      rw [hconst _ _ _ _ (Or.inl hz), hWc]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (isFamily_constFamily Δ[1] y _ _ h) Δ) z

/-- The map of a family agreeing with the components of a simplex over the boundary and time `1`
is constant at the simplex there. -/
theorem familyMap_eq_of_constFamily {F : I ⥤ SSet.{u}} {k : ℕ} (y : Simplex F (k + 1))
    (W : ∀ j : Fin (k + 1 + 1), (Δ[(j : ℕ)] : SSet.{u}) ⊗ Δ[1] ⟶ F.obj (y.base.obj j))
    (hW : IsFamily y.base W)
    (hconst : ∀ (j : Fin (k + 1 + 1)) (Δ : SimplexCategoryᵒᵖ) (β : (Δ[(j : ℕ)] : SSet.{u}).obj Δ)
      (e : (Δ[1] : SSet.{u}).obj Δ),
      ((SSet.stdSimplex.map (initialSegment j)).app Δ β ∈
          (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj Δ ∨
        ∀ l, stdSimplex.asOrderHom e l = 1) →
      (W j).app Δ (β, e) = (constFamily Δ[1] y j).app Δ (β, e))
    {Δ : SimplexCategoryᵒᵖ} (z : ((Δ[k + 1] : SSet.{u}) ⊗ Δ[1]).obj Δ)
    (hz : z.1 ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj Δ ∨
      ∀ l, stdSimplex.asOrderHom z.2 l = 1) :
    (familyMap y.base W hW).app Δ z = (fst _ _ ≫ SSet.yonedaEquiv.symm
      (y : (Canon.relativeNerve F).obj (op ⦋k + 1⦌))).app Δ z := by
  refine Eq.trans ?_
    (ConcreteCategory.congr_hom (NatTrans.congr_app (familyMap_constFamily Δ[1] y) Δ) z)
  refine Simplex.ext rfl (heq_of_eq (funext fun l => hconst _ _ _ _ (hz.imp ?_ ?_)))
  · intro hB hsur
    refine hB fun a => ?_
    obtain ⟨t, ht⟩ := hsur a
    exact ⟨_, ht⟩
  · exact fun he t => he _

/-- A simplex with a slice section extending the given ones and a homotopy from its image to the
given simplex of the relative nerve, constant over the boundary. -/
theorem exists_sectionHomotopy (hp : IsCoCartesianFibration p) {k : ℕ}
    (b : (∂Δ[k + 1] : SSet.{u}) ⟶ elements p) (y : Simplex (straighten p) (k + 1))
    (hb : b ≫ elementsToRelativeNerve p = (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫
      SSet.yonedaEquiv.symm (y : (Canon.relativeNerve (straighten p)).obj (op ⦋k + 1⦌))) :
    ∃ (x : (Δ[k + 1] : SSet.{u}) ⟶ elements p)
      (H : (Δ[k + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Canon.relativeNerve (straighten p)),
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ x = b ∧
      ι₀ ≫ H = x ≫ elementsToRelativeNerve p ∧
      ι₁ ≫ H = SSet.yonedaEquiv.symm (y : (Canon.relativeNerve (straighten p)).obj (op ⦋k + 1⦌)) ∧
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ▷ _ ≫ H =
        fst _ _ ≫ b ≫ elementsToRelativeNerve p := by
  obtain ⟨s, hs, V, hsb, hV, hV₀⟩ := exists_prismSection hp b y hb
  let B : (Δ[k + 1] : SSet.{u}).Subcomplex := ∂Δ[k + 1]
  let xs : SectionSimplex p (k + 1) := ⟨y.base, s, hs⟩
  obtain ⟨W, hWl, hWc⟩ : ∃ W : ∀ j : Fin (k + 1 + 1),
      (Δ[(j : ℕ)] : SSet.{u}) ⊗ Δ[1] ⟶ (straighten p).obj (y.base.obj j),
      W (Fin.last (k + 1)) = V ∧ ∀ j : Fin (k + 1), W j.castSucc = constFamily Δ[1] y j.castSucc :=
    ⟨Fin.lastCases (motive := fun j => (Δ[(j : ℕ)] : SSet.{u}) ⊗ Δ[1] ⟶
        (straighten p).obj (y.base.obj j)) V fun j => constFamily Δ[1] y j.castSucc,
      Fin.lastCases_last, fun j => Fin.lastCases_castSucc j⟩
  have hconst : ∀ (j : Fin (k + 1 + 1)) (Δ : SimplexCategoryᵒᵖ) (β : (Δ[(j : ℕ)] : SSet.{u}).obj Δ)
      (e : (Δ[1] : SSet.{u}).obj Δ),
      ((SSet.stdSimplex.map (initialSegment j)).app Δ β ∈ B.obj Δ ∨
        ∀ l, stdSimplex.asOrderHom e l = 1) →
      (W j).app Δ (β, e) = (constFamily Δ[1] y j).app Δ (β, e) := by
    intro j Δ β e
    induction j using Fin.lastCases with
    | last =>
      intro h
      rw [hWl]
      have hβ : (SSet.stdSimplex.map (initialSegment (Fin.last (k + 1)))).app Δ β = β :=
        stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
      rw [hβ] at h
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hV Δ) ⟨(β, e), h⟩
    | cast j =>
      intro _
      rw [hWc]
  have hW : IsFamily y.base W := isFamily_of_eq_constFamily y W hWc hconst
  have hsame := fun Δ z hz => familyMap_eq_of_constFamily y W hW hconst (Δ := Δ) z hz
  have hbσ : (B.ι ≫ SSet.yonedaEquiv.symm (xs : (elements p).obj (op ⦋k + 1⦌))) ≫
      elementsToRelativeNerve p = B.ι ≫ SSet.yonedaEquiv.symm
        (y : (Canon.relativeNerve (straighten p)).obj (op ⦋k + 1⦌)) := by rw [hsb, hb]
  have hlow : ∀ i : Fin (k + 1), y.fibre i.castSucc = xs.fibre i.castSucc := fun i => by
    have hi : (stdSimplex.objEquiv.symm (initialSegment i.castSucc) :
        (Δ[k + 1] : SSet.{u}).obj (op ⦋(i.castSucc : ℕ)⦌)) ∈ B.obj _ := fun hsur => by
      obtain ⟨l, hl⟩ := hsur (Fin.last (k + 1))
      have h₁ : (l : ℕ) = k + 1 := congrArg Fin.val hl
      have h₂ : (l : ℕ) < (i : ℕ) + 1 := l.isLt
      omega
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app hbσ (op ⦋(i.castSucc : ℕ)⦌)) ⟨_, hi⟩
    refine fibre_eq_of_pull (cs := y.compat) (ct := xs.fibre_compat) i.castSucc ?_
    refine Eq.trans ?_ (h.symm.trans
      (NatTrans.naturality_apply (elementsToRelativeNerve p) (initialSegment i.castSucc).op xs))
    rfl
  refine ⟨SSet.yonedaEquiv.symm (xs : (elements p).obj (op ⦋k + 1⦌)), familyMap y.base W hW,
    hsb, ?_, ?_, ?_⟩
  · refine SSet.yonedaEquiv.injective (Eq.trans ?_ (congrArg SSet.yonedaEquiv
      (yonedaEquiv_symm_comp _ _).symm))
    rw [Equiv.apply_symm_apply]
    refine Simplex.ext rfl (heq_of_eq (funext fun j => ?_))
    show (W j).app _ (stdSimplex.objEquiv.symm (initialRestrict (𝟙 ⦋k + 1⦌) j),
      (Δ[1] : SSet.{u}).map (initialSegment j).op (stdSimplex.const 1 0 _)) = xs.fibre j
    induction j using Fin.lastCases with
    | last =>
      rw [hWl]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hV₀ (op ⦋k + 1⦌))
        (stdSimplex.objEquiv.symm (initialRestrict (𝟙 ⦋k + 1⦌) (Fin.last (k + 1))))).trans ?_
      exact (straightenObj p _).map_id_apply _ _
    | cast i =>
      rw [hWc]
      exact ((straightenObj p _).map_id_apply _ _).trans (hlow i)
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun β => ?_)
    exact hsame Δ _ (Or.inr fun _ => rfl)
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact (hsame Δ (z.1.1, z.2) (Or.inl z.1.2)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hb Δ) z.1).symm

/-- The vertices of a simplex of positive dimension lie in its boundary. -/
theorem vertex_mem_boundary {k : ℕ} (v : (Δ[k + 1] : SSet.{u}) _⦋0⦌) :
    v ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun hs => by
  have h := Fintype.card_le_of_surjective _ hs
  simp at h

/-- Relative lifts up to invertible homotopy from the boundaries of positive dimension. -/
theorem exists_homotopyLift (hp : IsCoCartesianFibration p)
    [Quasicategory (Canon.relativeNerve (straighten p))] {k : ℕ}
    (b : (∂Δ[k + 1] : SSet.{u}) ⟶ elements p)
    (σ : (Δ[k + 1] : SSet.{u}) ⟶ Canon.relativeNerve (straighten p))
    (h : (∂Δ[k + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Canon.relativeNerve (straighten p))
    (h₀ : ι₀ ≫ h = b ≫ elementsToRelativeNerve p)
    (h₁ : ι₁ ≫ h = (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ σ)
    (hh : ∀ v : (∂Δ[k + 1] : SSet.{u}) _⦋0⦌, IsEquivalenceEdge_o
      (Edge.mk' (h.app _ ((∂Δ[k + 1] : SSet.{u}).σ 0 v, stdSimplex.objMk₁ 1)))) :
    ∃ (z : (Δ[k + 1] : SSet.{u}) ⟶ elements p) (K : Homotopy (z ≫ elementsToRelativeNerve p) σ),
      K.IsInvertible ∧ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ z = b ∧
        (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ▷ _ ≫ K.h = h := by
  obtain ⟨L, hL₁, hLh⟩ := exists_extension_prism h σ h₁ fun v _ => hh v
  let y : Simplex (straighten p) (k + 1) := SSet.yonedaEquiv (ι₀ ≫ L)
  have hy : SSet.yonedaEquiv.symm (y : (Canon.relativeNerve (straighten p)).obj (op ⦋k + 1⦌)) =
      ι₀ ≫ L := SSet.yonedaEquiv.symm_apply_apply _
  have hb : b ≫ elementsToRelativeNerve p = (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫
      SSet.yonedaEquiv.symm (y : (Canon.relativeNerve (straighten p)).obj (op ⦋k + 1⦌)) := by
    rw [hy, ← ι₀_comp_assoc, hLh, h₀]
  obtain ⟨x, H, hxb, hH₀, hH₁, hHb⟩ := exists_sectionHomotopy hp b y hb
  have hHL : (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ▷ _ ≫ H =
      fst _ _ ≫ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ ι₀ ≫ L := by
    rw [hHb, hb, hy]
  obtain ⟨K, hK, hKA⟩ := exists_relativeComposite _ H L (hH₁.trans hy) hHL
    (fun v => by
      refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (isEquivalenceEdge_σ
        ((b ≫ elementsToRelativeNerve p).app _ ⟨v, vertex_mem_boundary v⟩))
      exact (NatTrans.naturality_apply (b ≫ elementsToRelativeNerve p)
        (SimplexCategory.σ (0 : Fin 1)).op
          (⟨v, vertex_mem_boundary v⟩ : (∂Δ[k + 1] : SSet.{u}) _⦋0⦌)).symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hHb (op ⦋1⦌))
          (((∂Δ[k + 1] : SSet.{u}).σ 0 ⟨v, vertex_mem_boundary v⟩, stdSimplex.objMk₁ 1) :
            ((∂Δ[k + 1] : SSet.{u}) ⊗ Δ[1]).obj (op ⦋1⦌))).symm)
    (fun v => isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hLh (op ⦋1⦌))
        (((∂Δ[k + 1] : SSet.{u}).σ 0 ⟨v, vertex_mem_boundary v⟩, stdSimplex.objMk₁ 1) :
          ((∂Δ[k + 1] : SSet.{u}) ⊗ Δ[1]).obj (op ⦋1⦌))).symm
      (hh ⟨v, vertex_mem_boundary v⟩))
  refine ⟨x, Homotopy.ofCylinder K.h (K.h₀.trans hH₀) (K.h₁.trans hL₁), fun v =>
    isEquivalenceEdge_of_edge_eq (e := K.track v) rfl (hK v), hxb, hKA.trans hLh⟩

/-- The ends of invertible paths from simplices with slice sections to the relative nerve form a
trivial fibration. -/
theorem rlp_pathEnd_elementsToRelativeNerve (hp : IsCoCartesianFibration p)
    [Quasicategory (Canon.relativeNerve (straighten p))] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pathEnd (elementsToRelativeNerve p)) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {a σ} sq => ?_⟩
  cases m with
  | zero =>
    obtain ⟨x, hx⟩ := exists_elementsToRelativeNerve_eq (SSet.yonedaEquiv σ)
    refine ⟨⟨⟨SSet.yonedaEquiv.symm x ≫ constPath _, ?_, ?_⟩⟩⟩
    · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun w => ?_)
      exact (w.2 fun c => ⟨0, @Subsingleton.elim (Fin 1) _ _ _⟩).elim
    · rw [Category.assoc, constPath_pathEnd, yonedaEquiv_symm_comp, hx,
        Equiv.symm_apply_apply]
  | succ k =>
    obtain ⟨H, hH, hHw⟩ := exists_homotopy_pathSpace a
    obtain ⟨z, K, hK, hzb, hKh⟩ := exists_homotopyLift hp (a ≫ pathStart _) σ H.h
      (H.h₀.trans (Category.assoc _ _ _).symm) (H.h₁.trans sq.w)
      fun v => isEquivalenceEdge_of_edge_eq (e := H.track v) rfl (hH v)
    obtain ⟨l, hl, hl', hlp⟩ := exists_hom_pathSpace z K hK
    refine ⟨⟨⟨l, ?_, hl'⟩⟩⟩
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun w =>
      PathSimplex.ext ?_ ?_)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl Δ) w.1).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hzb Δ) w)
    · refine (hlp Δ w.1).trans (Eq.trans ?_ (hHw Δ w))
      rw [show (SSet.yonedaEquiv.symm w.1 : SSet.stdSimplex.obj Δ.unop ⟶ Δ[k + 1]) =
        SSet.yonedaEquiv.symm w ≫ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι from
          (yonedaEquiv_symm_comp w (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι).symm,
        comp_whiskerRight_assoc, hKh]

/-- The simplices with slice sections form a quasicategory. -/
theorem quasicategory_elements (hp : IsCoCartesianFibration p) : Quasicategory (elements p) := by
  have : InnerFibration p := hp.1
  have : Quasicategory C := quasicategory_of_innerFibration p
  exact quasicategory_of_rlp (rlp_elementsToTotal hp)

end

end InfinityCat.Rectification
