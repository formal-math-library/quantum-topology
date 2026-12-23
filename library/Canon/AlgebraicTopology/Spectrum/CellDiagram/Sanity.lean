import Canon.AlgebraicTopology.Spectrum.CellDiagram
import Canon.Models.CellDiagramMoore

open CategoryTheory Limits Pretriangulated

noncomputable section

universe w v u u'

namespace StableHomotopy.Sanity

section Homology

variable {D : Type u} [Category.{v} D] (H : ℤ → D ⥤ AddCommGrpCat.{w})

/-- Characterisation: if `i ≫ q` is an `H`-subcomplex, so is `i`.
Catalogue: ht-def-hf2-subcomplex-hf2-quotient-complex-and-hf2-subquotient. -/
theorem isHomologySubcomplex_of_comp {A B C : D} (i : A ⟶ B) (q : B ⟶ C)
    (h : IsHomologySubcomplex H (i ≫ q)) : IsHomologySubcomplex H i := fun k => by
  have hk := h k
  rw [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp] at hk
  exact hk.of_comp

/-- Characterisation: if `i ≫ q` is an `H`-quotient complex, so is `q`.
Catalogue: ht-def-hf2-subcomplex-hf2-quotient-complex-and-hf2-subquotient. -/
theorem isHomologyQuotientComplex_of_comp {A B C : D} (i : A ⟶ B) (q : B ⟶ C)
    (h : IsHomologyQuotientComplex H (i ≫ q)) : IsHomologyQuotientComplex H q := fun k => by
  have hk := h k
  rw [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp] at hk
  exact hk.of_comp

/-- Degenerate case: every `X` is an `H`-subquotient of itself.
Catalogue: ht-def-hf2-subcomplex-hf2-quotient-complex-and-hf2-subquotient. -/
theorem isHomologySubquotient_refl (X : D) : IsHomologySubquotient H X X :=
  Or.inl ⟨X, 𝟙 X, 𝟙 X, fun k x => ⟨x, by rw [CategoryTheory.Functor.map_id]; rfl⟩,
    fun k x y hxy => by rw [CategoryTheory.Functor.map_id] at hxy; exact hxy⟩

/-- Characterisation: being an `H`-subquotient is invariant under isomorphism.
Catalogue: ht-def-hf2-subcomplex-hf2-quotient-complex-and-hf2-subquotient. -/
theorem isHomologySubquotient_of_iso {X X' B : D} (e : X ≅ X')
    (h : IsHomologySubquotient H X B) : IsHomologySubquotient H X' B := by
  rcases h with ⟨C, q, i, hq, hi⟩ | ⟨A, i, q, hi, hq⟩
  · refine Or.inl ⟨C, q, e.inv ≫ i, hq, fun k => ?_⟩
    rw [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp]
    refine (hi k).comp (Function.LeftInverse.injective (g := ((H k).map e.hom).hom) fun x => ?_)
    rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, e.inv_hom_id,
      CategoryTheory.Functor.map_id]
    rfl
  · refine Or.inr ⟨A, i, q ≫ e.hom, hi, fun k => ?_⟩
    rw [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp]
    refine Function.Surjective.comp (fun x => ⟨((H k).map e.inv).hom x, ?_⟩) (hq k)
    rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, e.inv_hom_id,
      CategoryTheory.Functor.map_id]
    rfl

/-- Characterisation: an `H`-subcomplex of an `H`-quotient complex of an `H`-quotient complex of
`B` is an `H`-subquotient of `B`.
Catalogue: ht-def-hf2-subcomplex-hf2-quotient-complex-and-hf2-subquotient. -/
theorem isHomologySubquotient_of_sub_of_quot {X B C₁ C : D} (q₁ : B ⟶ C₁) (q₂ : C₁ ⟶ C)
    (i : X ⟶ C) (hq₁ : IsHomologyQuotientComplex H q₁) (hq₂ : IsHomologyQuotientComplex H q₂)
    (hi : IsHomologySubcomplex H i) : IsHomologySubquotient H X B := by
  refine Or.inl ⟨C, q₁ ≫ q₂, i, fun k => ?_, hi⟩
  rw [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp]
  exact (hq₂ k).comp (hq₁ k)

end Homology

/-- The identity homology on abelian groups, `H_k = 𝟭` for every `k`. -/
def idHomology : ℤ → AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} := fun _ => 𝟭 _

/-- The projection `ℤ × ℤ → ℤ` onto the first factor. -/
def fstHom : AddCommGrpCat.of (ℤ × ℤ) ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom (AddMonoidHom.fst ℤ ℤ)

/-- Non-instance: the projection `ℤ × ℤ → ℤ` is a quotient complex but not a subcomplex for the
identity homology (the two notions are not interchangeable).
Catalogue: ht-def-hf2-subcomplex-hf2-quotient-complex-and-hf2-subquotient. -/
theorem fstHom_quotient_not_subcomplex :
    IsHomologyQuotientComplex idHomology fstHom ∧ ¬ IsHomologySubcomplex idHomology fstHom := by
  refine ⟨fun _ x => ⟨(x, 0), rfl⟩, fun h => ?_⟩
  have h01 := h 0 (a₁ := ((0 : ℤ), (1 : ℤ))) (a₂ := ((0 : ℤ), (0 : ℤ))) rfl
  exact one_ne_zero (congrArg Prod.snd h01 : (1 : ℤ) = 0)

section Triangulated

variable {D : Type u} [Category.{v} D] (H : ℤ → D ⥤ AddCommGrpCat.{w}) [HasZeroObject D]
  [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (𝕊 : D)

/-- Characterisation: `ΣⁿCα` (a cofibre of `Σⁿα`) has an `α`-attaching map from `n` in itself.
Catalogue: ht-def-alpha-attaching-map-in-a-cw-spectrum. -/
theorem hasAttachingMap_cofiber {s : ℤ} (α : 𝕊⟦s⟧ ⟶ 𝕊) (n : ℤ) {C : D} (g : 𝕊⟦n⟧ ⟶ C)
    (h : C ⟶ (𝕊⟦s⟧)⟦n⟧⟦(1 : ℤ)⟧) (hT : Triangle.mk (α⟦n⟧') g h ∈ distTriang D) :
    HasAttachingMap H 𝕊 α n C :=
  ⟨C, g, h, hT, isHomologySubquotient_refl H C⟩

/-- Characterisation: the definition does not depend on the chosen cofibre: for any cofibre `C` of
`Σⁿα`, there is an `α`-attaching map from `n` in `Z` iff `C` is an `H`-subquotient of `Z`.
Catalogue: ht-def-alpha-attaching-map-in-a-cw-spectrum. -/
theorem hasAttachingMap_iff {s : ℤ} (α : 𝕊⟦s⟧ ⟶ 𝕊) (n : ℤ) (Z : D) {C : D} (g : 𝕊⟦n⟧ ⟶ C)
    (h : C ⟶ (𝕊⟦s⟧)⟦n⟧⟦(1 : ℤ)⟧) (hT : Triangle.mk (α⟦n⟧') g h ∈ distTriang D) :
    HasAttachingMap H 𝕊 α n Z ↔ IsHomologySubquotient H C Z := by
  refine ⟨fun ⟨C', g', h', hT', hC'⟩ => ?_, fun hC => ⟨C, g, h, hT, hC⟩⟩
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ hT' hT (Iso.refl _)
  exact isHomologySubquotient_of_iso H (Triangle.π₃.mapIso e) hC'

/-- For a null attaching map `Sⁿ ∪_0 eᵐ ≃ Sⁿ ∨ Sᵐ`: a `0`-attaching map from `n` in `Z`
makes `Sⁿ ∨ Sⁿ⁺ˢ⁺¹` an `H`-subquotient of `Z`.
Catalogue: ht-def-hf2-subquotient-associated-to-an-edge-of-a-cell-diagram. -/
theorem hasAttachingMap_zero {s : ℤ} (n : ℤ) (Z : D)
    (hZ : HasAttachingMap H 𝕊 (0 : 𝕊⟦s⟧ ⟶ 𝕊) n Z) :
    IsHomologySubquotient H (𝕊⟦n⟧ ⊞ (𝕊⟦s⟧)⟦n⟧⟦(1 : ℤ)⟧) Z := by
  obtain ⟨C, g, h, hT, hC⟩ := hZ
  obtain ⟨e, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ (rot_of_distTriang _ hT)
    (show -((shiftFunctor D (1 : ℤ)).map ((shiftFunctor D n).map (0 : 𝕊⟦s⟧ ⟶ 𝕊))) = 0 by
      rw [CategoryTheory.Functor.map_zero, CategoryTheory.Functor.map_zero, neg_zero])
  exact isHomologySubquotient_of_iso H e hC

variable {H 𝕊}

/-- Degenerate case: a cell diagram of a spectrum with `H_k(Z) = 0` has no node in dimension `k`.
Catalogue: ht-def-cell-diagram. -/
theorem CellDiagram.isEmpty_node {Z : D} (Γ : CellDiagram H 𝕊 Z) (k : ℤ)
    (hZ : Subsingleton ((H k).obj Z)) : IsEmpty (Γ.Node k) := by
  classical
  refine ⟨fun x => ?_⟩
  have h := congrFun ((Γ.basis k).1 (a₁ := fun _ => 0) (a₂ := fun y => if y = x then 1 else 0)
    (Subsingleton.elim _ _)) x
  simp only [↓reduceIte, zero_ne_one] at h

/-- Degenerate case: a spectrum with vanishing homology has a cell diagram (the empty one).
Catalogue: ht-def-cell-diagram. -/
theorem CellDiagram.nonempty_of_subsingleton {Z : D} (hZ : ∀ k, Subsingleton ((H k).obj Z)) :
    Nonempty (CellDiagram H 𝕊 Z) :=
  ⟨{ Node := fun _ => Empty
     finite := Finite.intro (n := 0)
       ⟨fun x => x.2.elim, Fin.elim0, fun x => x.2.elim, fun i => i.elim0⟩
     cls := fun _ x => x.elim
     basis := fun _ => ⟨fun _ _ _ => funext fun x => x.elim,
       fun _ => ⟨fun x => x.elim, Subsingleton.elim _ _⟩⟩
     edge := fun _ _ => False
     dim_lt := fun _ _ h => h.elim
     attachingMap := fun _ _ h => h.elim
     attachingMap_ne_zero := fun _ _ h => h.elim
     edgeCells := fun _ _ h => h.elim
     wedge := fun x _ _ _ => x.2.elim }⟩

/-- Non-instance: no edge is labelled by an invertible map (such as the unit `1 ∈ π₀ 𝕊`): its
cofibre is zero, so it has no nonzero bottom cell class to match the lower node.
Catalogue: ht-def-cell-diagram. -/
theorem CellDiagram.not_isIso_attachingMap [∀ k, (H k).PreservesZeroMorphisms] {Z : D}
    (Γ : CellDiagram H 𝕊 Z) (x y : Σ k, Γ.Node k) (h : Γ.edge x y) :
    ¬ IsIso (Γ.attachingMap x y h) := by
  intro hf
  obtain ⟨C, g, δ, hT, hC⟩ := Γ.edgeCells x y h
  have hC0 : IsZero C := Triangle.isZero₃_of_isIso₁ _ hT
    (by change IsIso ((Γ.attachingMap x y h)⟦x.1⟧'); infer_instance)
  have hz : ∀ z : (H x.1).obj C, z = 0 := fun z => by
    simpa only [AddCommGrpCat.hom_id, AddMonoidHom.id_apply, AddCommGrpCat.hom_zero,
      AddMonoidHom.zero_apply] using congrArg (fun f => f.hom z)
      ((Functor.map_isZero (H x.1) hC0).eq_of_src (𝟙 _) 0)
  rcases hC with ⟨-, -, -, -, -, ⟨u, hu, -⟩, -⟩ | ⟨-, -, -, -, -, ⟨-, u, -, -, hu⟩, -⟩
  · exact hu (hz _)
  · exact hu (hz _)

/-- Example B.3, abstract form: if `Z ≃ Y ⊕ Sᵐ` splits off the top node `y` (its class
comes from the summand `Sᵐ`) and the node `x` is the bottom cell of an `H`-subcomplex `Sⁿ → Y`,
then `Sⁿ ∨ Sᵐ` is an `H`-subquotient of `Z` with summands `x` and `y`: the pair is covered by the
wedge clause and the top node needs no edge to `x` (for `Cf ≃ Cη ∨ S³`: no `0 — 3` edge).
Catalogue: ht-def-cell-diagram. -/
theorem CellDiagram.isTwoCellSubquotient_wedge_of_splitting [∀ k, (H k).Additive] {Z Y : D}
    (Γ : CellDiagram H 𝕊 Z) (x y : Σ k, Γ.Node k) (e : Z ≅ Y ⊞ 𝕊⟦y.1⟧) (j : 𝕊⟦x.1⟧ ⟶ Y)
    (hj : IsHomologySubcomplex H j) (u : (H x.1).obj (𝕊⟦x.1⟧)) (v : (H y.1).obj (𝕊⟦y.1⟧))
    (hx : ((H x.1).map (j ≫ biprod.inl ≫ e.inv)).hom u = Γ.cls x.1 x.2)
    (hy : ((H y.1).map (biprod.inr ≫ e.inv)).hom v = Γ.cls y.1 y.2) :
    IsTwoCellSubquotient H 𝕊 (biprod.inl : 𝕊⟦x.1⟧ ⟶ 𝕊⟦x.1⟧ ⊞ 𝕊⟦y.1⟧) biprod.snd
      (Γ.cls x.1 x.2) (Γ.cls y.1 y.2) := by
  classical
  have hmap : ∀ k {P Q R : D} (f : P ⟶ Q) (g : Q ⟶ R) (w : (H k).obj P),
      ((H k).map g).hom (((H k).map f).hom w) = ((H k).map (f ≫ g)).hom w := fun k _ _ _ f g w => by
    rw [Functor.map_comp]; rfl
  have hid : ∀ k {P : D} (w : (H k).obj P), ((H k).map (𝟙 P)).hom w = w := fun k _ w => by
    rw [CategoryTheory.Functor.map_id]; rfl
  have hcls : ∀ (z : Σ k, Γ.Node k), Γ.cls z.1 z.2 ≠ 0 := fun ⟨k, z⟩ h0 => by
    have h1 : (fun c : Γ.Node k → ZMod 2 => ∑ w, (c w).val • Γ.cls k w) (Pi.single z 1) =
        (fun c : Γ.Node k → ZMod 2 => ∑ w, (c w).val • Γ.cls k w) 0 := by
      simp only [Pi.zero_apply, ZMod.val_zero, zero_smul, Finset.sum_const_zero]
      rw [Finset.sum_eq_single z (fun w _ hw => by
        simp only [ne_eq, hw, not_false_eq_true, Pi.single_eq_of_ne, ZMod.val_zero, zero_nsmul])
        (by simp only [Finset.mem_univ, not_true_eq_false, Pi.single_eq_same,
          IsEmpty.forall_iff])]
      simp only [Pi.single_eq_same, h0, nsmul_zero]
    simpa only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] using
      congrFun ((Γ.basis k).1 h1) z
  let i : 𝕊⟦x.1⟧ ⊞ 𝕊⟦y.1⟧ ⟶ Z := biprod.map j (𝟙 _) ≫ e.inv
  have hi : IsHomologySubcomplex H i := fun k => by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw' : ((H k).map (biprod.map j (𝟙 _))).hom w = 0 := by
      have := congrArg ((H k).map e.hom).hom hw
      rwa [map_zero, hmap, Category.assoc, e.inv_hom_id, Category.comp_id] at this
    have h1 : ((H k).map biprod.fst).hom w = 0 := hj k <| by
      rw [hmap, ← biprod.map_fst, ← hmap, hw', map_zero, map_zero]
    have h2 : ((H k).map biprod.snd).hom w = 0 := by
      rw [← Category.comp_id biprod.snd, ← biprod.map_snd j, ← hmap, hw', map_zero]
    have htot : w = ((H k).map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)).hom w := by
      rw [biprod.total, hid]
    rw [htot, Functor.map_add, AddCommGrpCat.hom_add, AddMonoidHom.add_apply, ← hmap, ← hmap,
      h1, h2, map_zero, map_zero, add_zero]
  have hxi : ((H x.1).map i).hom (((H x.1).map biprod.inl).hom u) = Γ.cls x.1 x.2 := by
    rw [hmap, ← hx, biprod.inl_map_assoc]
  have hyi : ((H y.1).map i).hom (((H y.1).map biprod.inr).hom v) = Γ.cls y.1 y.2 := by
    rw [hmap, ← hy, biprod.inr_map_assoc, Category.id_comp]
  refine Or.inr ⟨_, i, 𝟙 _, hi, fun k w => ⟨w, hid k w⟩, ⟨_, u, hxi, hid _ _, fun h0 => ?_⟩,
    ⟨_, hyi, ?_⟩⟩
  · exact hcls x (by rw [← hxi, h0, map_zero])
  · rw [hid, hmap, biprod.inr_snd, hid]
    exact fun h0 => hcls y (by rw [← hyi, h0, map_zero, map_zero])

/-- The subquotient attached to an edge is an `H`-subquotient of `Z`.
Catalogue: ht-def-hf2-subquotient-associated-to-an-edge-of-a-cell-diagram. -/
theorem CellDiagram.edgeSubquotient_isHomologySubquotient {Z : D} (Γ : CellDiagram H 𝕊 Z)
    {x y : Σ k, Γ.Node k} (h : Γ.edge x y) : IsHomologySubquotient H (Γ.edgeSubquotient h) Z := by
  obtain ⟨_, _, _, hC⟩ := (Γ.edgeCells x y h).choose_spec
  rcases hC with ⟨C', q, i, hq, hi, -⟩ | ⟨A, i, q, hi, hq, -⟩
  · exact Or.inl ⟨C', q, i, hq, hi⟩
  · exact Or.inr ⟨A, i, q, hi, hq⟩

/-- The subquotient attached to an edge `x — y` with attaching map `f` is a cofibre of `Σⁿf`:
`Sᵐ⁻¹ → Sⁿ → Γ.edgeSubquotient h → Sᵐ` is distinguished (`n = dim x`, `m = dim y`).
Catalogue: ht-def-hf2-subquotient-associated-to-an-edge-of-a-cell-diagram. -/
theorem CellDiagram.edgeSubquotient_cofiber {Z : D} (Γ : CellDiagram H 𝕊 Z)
    {x y : Σ k, Γ.Node k} (h : Γ.edge x y) :
    ∃ (g : 𝕊⟦x.1⟧ ⟶ Γ.edgeSubquotient h)
      (h' : Γ.edgeSubquotient h ⟶ (𝕊⟦y.1 - x.1 - 1⟧)⟦x.1⟧⟦(1 : ℤ)⟧),
      Triangle.mk ((Γ.attachingMap x y h)⟦x.1⟧') g h' ∈ distTriang D :=
  let ⟨g, h', hT, _⟩ := (Γ.edgeCells x y h).choose_spec
  ⟨g, h', hT⟩

/-- Characterisation: the subquotient attached to an edge `x — y` with attaching map `f` is
determined up to (non-unique) isomorphism: it is isomorphic to any cofibre `C` of `Σⁿf`.
Catalogue: ht-def-hf2-subquotient-associated-to-an-edge-of-a-cell-diagram. -/
theorem CellDiagram.edgeSubquotient_iso {Z : D} (Γ : CellDiagram H 𝕊 Z) {x y : Σ k, Γ.Node k}
    (h : Γ.edge x y) {C : D} (g : 𝕊⟦x.1⟧ ⟶ C) (h' : C ⟶ (𝕊⟦y.1 - x.1 - 1⟧)⟦x.1⟧⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ((Γ.attachingMap x y h)⟦x.1⟧') g h' ∈ distTriang D) :
    Nonempty (Γ.edgeSubquotient h ≅ C) := by
  obtain ⟨g₀, h₀, hT₀, -⟩ := (Γ.edgeCells x y h).choose_spec
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ hT₀ hT (Iso.refl _)
  exact ⟨Triangle.π₃.mapIso e⟩

end Triangulated

section ModTwo

open MonoidalCategory SymmetricSpectrum
open SSet.SymmetricSpectrum (bimorphisms eilenbergMacLane smash)

/-- Characterisation: on a symmetric spectrum `X`, `modTwoHomology` is the ordinary homology
`H_k(X; 𝔽₂) = π_k(HF₂ ∧ X)` (Schwede, Definition 6.21), given the comparison
`γHF₂ ∧^L γX ≅ γ(HF₂ ∧ X)`.
Catalogue: ht-def-hf2-subcomplex-hf2-quotient-complex-and-hf2-subquotient. -/
theorem modTwoHomology_obj_iso (S : HomotopySetting.{w} SSet.SymmetricSpectrum.{u})
    {D' : Type u'} [Category.{v} D'] (L : SSet.SymmetricSpectrum.{u} ⥤ D')
    [L.IsLocalization S.stableEquivalence] [MonoidalCategory D'] (k : ℤ)
    (X : SSet.SymmetricSpectrum.{u})
    [(bimorphisms (eilenbergMacLane (ULift.{u} (ZMod 2))) X).IsCorepresentable]
    (e : L.obj (eilenbergMacLane (ULift.{u} (ZMod 2))) ⊗ L.obj X ≅
      L.obj (smash (eilenbergMacLane (ULift.{u} (ZMod 2))) X)) :
    Nonempty ((modTwoHomology S L k).obj (L.obj X) ≅
      S.ordinaryHomology (ULift.{u} (ZMod 2)) k X) :=
  ⟨(S.trueHomotopyLift L k).mapIso e ≪≫
    (Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy k)
      (S.trueHomotopyLift L k)).app _⟩

end ModTwo

section MooreCellDiagram

open MooreModel

/-- The edge `0 — 1` of `𝕊/2` is the two-cell subquotient `𝕊/2` itself: its bottom cell carries
the node of dimension `0`, its top cell the node of dimension `1`.
Catalogue: ht-def-cell-diagram. -/
theorem moore_isTwoCellSubquotient (x : MooreNode 0) (y : MooreNode 1) :
    IsTwoCellSubquotient modTwo sphereZ mooreIn mooreOut (mooreClass 0 x) (mooreClass 1 y) := by
  obtain ⟨u, hu⟩ := (mooreIn_bijective (i := -0) (by omega)).2 (mooreClass 0 x)
  refine Or.inl ⟨moore, 𝟙 _, 𝟙 _, fun k w => ⟨w, ?_⟩, fun k w w' h => ?_, ⟨u, ?_, ?_⟩,
    mooreClass 1 y, ?_, ?_⟩
  · rw [CategoryTheory.Functor.map_id]; rfl
  · rwa [CategoryTheory.Functor.map_id] at h
  · exact hu.trans_ne (mooreClass_ne_zero 0 x)
  · rw [CategoryTheory.Functor.map_id]; exact hu
  · intro h
    refine mooreClass_ne_zero 1 y ((mooreOut_bijective (i := -1) rfl).1 ?_)
    exact h.trans (map_zero _).symm
  · rfl

/-- A cell diagram of the mod 2 Moore object `𝕊/2 = S⁰ ∪₂ e¹`, a cofibre of `2 : S⁰ → S⁰`, in
the homotopy category `K(ℤ)` of cochain complexes of abelian groups (an `HZ`-linear stand-in for
spectra, not `D(ℤ)`: `𝔽₂ ⊗ -` is underived and not invariant under quasi-isomorphism; only
stem 0 is nonzero) with `𝕊 = ℤ[0]` and `H_k(X) = H^{-k}(𝔽₂ ⊗ X)` (underived tensor; mod 2
homology on complexes of free groups such as `𝕊/2`): two nodes, in dimensions `0` and `1`, whose
classes are the generators of `H_0 = 𝔽₂` and `H_1 = 𝔽₂`, joined by one edge labelled by the
attaching map `2 ∈ π₀ 𝕊` (nonzero: it is detected by `H^0(-; ℤ)`), whose subquotient is `𝕊/2`
itself. The wedge clause is vacuous at this term and the subquotient is the whole object
(identity zigzag).
The definition followed is Hopkins–Lin–Shi–…, Appendix B, Definition B.1 (printed p. 112,
pdf p. 112), with its basis, edge and wedge clauses; the source prints no cell diagram of `C2`
(its examples are B.3 and B.4). The source names `C2` at Lemma 4.4 (printed p. 38, pdf p. 38).
At this term the wedge clause is vacuous and the edge's subquotient is `Z` itself.
Catalogue: ht-def-cell-diagram. -/
def mooreCellDiagram : CellDiagram modTwo sphereZ moore where
  Node := MooreNode
  finite := Finite.of_surjective
    (fun b : Bool => if b then (⟨1, ⟨Or.inr rfl⟩⟩ : Σ k, MooreNode k) else ⟨0, ⟨Or.inl rfl⟩⟩)
    (by rintro ⟨k, ⟨hk | hk⟩⟩ <;> subst hk
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩)
  cls := mooreClass
  basis := moore_basis
  edge x y := x.1 = 0 ∧ y.1 = 1
  dim_lt x y h := by rw [h.1, h.2]; exact one_pos
  attachingMap x y h := twoMap (y.1 - x.1 - 1) (by rw [h.1, h.2]; rfl)
  attachingMap_ne_zero x y h := twoMap_ne_zero _ _
  edgeCells := by
    rintro ⟨k, x⟩ ⟨l, y⟩ ⟨hk, hl⟩
    dsimp only at hk hl
    subst hk hl
    exact ⟨moore, mooreIn, mooreOut, moore_distinguished, moore_isTwoCellSubquotient x y⟩
  wedge := by
    rintro ⟨k, ⟨hk⟩⟩ ⟨l, ⟨hl⟩⟩ hkl hne
    dsimp only at hkl
    exact (hne (Relation.TransGen.single (show k = 0 ∧ l = 1 by omega))).elim

/-- Read-off by `rfl` of the fields as filled (no evidence; each conjunct is the constructor read
back): the cell diagram of `𝕊/2` has a node in dimension `k` exactly for `k = 0`
and `k = 1`, the class of a node is the generator `mooreClass` of `H_k(𝕊/2; 𝔽₂) = 𝔽₂`, and the
edges are exactly the pairs from the node of dimension `0` to the node of dimension `1`.
Catalogue: ht-def-cell-diagram. -/
theorem mooreCellDiagram_identification :
    (∀ k, Nonempty (mooreCellDiagram.Node k) ↔ k = 0 ∨ k = 1) ∧
      mooreCellDiagram.cls = mooreClass ∧
      ∀ x y, mooreCellDiagram.edge x y ↔ x.1 = 0 ∧ y.1 = 1 :=
  ⟨fun _ => ⟨fun ⟨x⟩ => x.down, fun h => ⟨⟨h⟩⟩⟩, rfl, fun _ _ => Iff.rfl⟩

/-- The first (basis) clause of Definition B.1 read at the term (a clause of the definition, not
a theorem of the source: it follows from the field `basis` and the order of `H_k(𝕊/2; 𝔽₂)`, so it
holds of every cell diagram of `𝕊/2`, and encodes `H_k(𝕊/2; 𝔽₂) = 𝔽₂` for `k = 0, 1`, zero
otherwise; pp. 112–113 print no theorem on cell diagrams), printed p. 112, pdf p. 112.
Read for `𝕊/2`, the clause says that in each dimension the node classes are exactly the nonzero
classes of `H_k(𝕊/2; 𝔽₂)`, that is, the basis of this group of order at most `2`.
Catalogue: ht-def-cell-diagram. -/
theorem mooreCellDiagram_cls_ne_zero_iff (k : ℤ) (c : (modTwo k).obj moore) :
    c ≠ 0 ↔ ∃ x, mooreCellDiagram.cls k x = c := by
  refine ⟨fun hc => ?_, fun ⟨x, hx⟩ => hx ▸ mooreClass_ne_zero k x⟩
  by_cases hk : k = 0 ∨ k = 1
  · exact ⟨⟨hk⟩, ((eq_zero_or_eq_mooreClass k ⟨hk⟩ c).resolve_left hc).symm⟩
  · exact absurd (((nontrivial_modTwo_moore_iff k).not.2 hk |> not_nontrivial_iff_subsingleton.1)
      |>.elim c 0) hc

/-- The edge clause of Definition B.1, by uniqueness of cones
(the edge clause, printed p. 112, pdf p. 112), at the term:
the subquotient of the edge `0 — 1` is `𝕊/2`, the cofibre of its attaching map `2`.
Catalogue: ht-def-hf2-subquotient-associated-to-an-edge-of-a-cell-diagram. -/
theorem mooreCellDiagram_edgeSubquotient_iso (x : MooreNode 0) (y : MooreNode 1)
    (h : mooreCellDiagram.edge ⟨0, x⟩ ⟨1, y⟩) :
    Nonempty (mooreCellDiagram.edgeSubquotient h ≅ moore) :=
  CellDiagram.edgeSubquotient_iso mooreCellDiagram h mooreIn mooreOut moore_distinguished

/-- Separation from the degenerate term (the empty cell diagram of
`CellDiagram.nonempty_of_subsingleton`, on a spectrum whose homology vanishes): `𝕊/2` has
nonzero mod 2 homology in dimension `0`, so no cell diagram of it is empty there, and this cell
diagram has an edge (by construction, read off the constructor; `≠ 0` is the field
`attachingMap_ne_zero`). Not claimed, and not shown: that every cell diagram of `𝕊/2` has an
edge.
Catalogue: ht-def-cell-diagram. -/
theorem mooreCellDiagram_nondegenerate :
    ¬ (∀ k, Subsingleton ((modTwo k).obj moore)) ∧
      (∀ Γ : CellDiagram modTwo sphereZ moore, Nonempty (Γ.Node 0)) ∧
      ∃ x y, ∃ h : mooreCellDiagram.edge x y, mooreCellDiagram.attachingMap x y h ≠ 0 := by
  have hn : Nontrivial ((modTwo 0).obj moore) := (nontrivial_modTwo_moore_iff 0).2 (Or.inl rfl)
  refine ⟨fun h => not_subsingleton _ (h 0), fun Γ => ?_,
    ⟨0, ⟨Or.inl rfl⟩⟩, ⟨1, ⟨Or.inr rfl⟩⟩, ⟨rfl, rfl⟩, twoMap_ne_zero _ _⟩
  by_contra h0
  have hsub : ∀ c : (modTwo 0).obj moore, c = 0 := fun c => by
    obtain ⟨f, rfl⟩ := (Γ.basis 0).2 c
    exact Finset.sum_eq_zero fun x _ => (h0 ⟨x⟩).elim
  obtain ⟨a, b, hab⟩ := hn
  exact hab ((hsub a).trans (hsub b).symm)

/-- Specialisation of `CellDiagram.not_isIso_attachingMap`, which holds of every cell diagram of
every object in every ambient whose `H_k` preserve zero maps, and no evidence about this term: no
cell diagram of `𝕊/2` labels an edge by an invertible map such as the unit `1 ∈ π₀ 𝕊` in place
of `2` (its cofibre would be zero, with no bottom cell class).
Catalogue: ht-def-cell-diagram. -/
theorem mooreCellDiagram_not_isIso_attachingMap (Γ : CellDiagram modTwo sphereZ moore)
    (x y : Σ k, Γ.Node k) (h : Γ.edge x y) : ¬ IsIso (Γ.attachingMap x y h) :=
  CellDiagram.not_isIso_attachingMap Γ x y h

end MooreCellDiagram

section WedgeCellDiagram

open WedgeModel

/-- The cell diagram of the wedge `S⁰ ∨ S¹ = 𝕊⟦0⟧ ⊞ 𝕊⟦1⟧` in the stable category
`K(𝔽₂) = D(𝔽₂)` of `HF₂`-modules with `H_k = H^{-k}`: two nodes, in dimensions `0` and `1`, whose
classes generate `H_0 = 𝔽₂` and `H_1 = 𝔽₂`; no edge (the attaching map of the wedge is null; in
`K(𝔽₂)` no cell diagram has one: every nonzero map `𝕊⟦s⟧ ⟶ 𝕊` is a unit, which cannot label an
edge; not proved here), and the two nodes, not joined by a chain of edges, span the
`H`-subquotient `S⁰ ∨ S¹` (the whole), with bottom cell `inl` and top cell `snd`. It is not a
nondegenerate term of the definition: its edge fields are all empty.
The definition followed is Hopkins–Lin–Shi–…, Appendix B, Definition B.1 (printed p. 112,
pdf p. 112), in particular its clause on nodes not joined by a chain of edges; this is a clause
of the definition, not an example.
Catalogue: ht-def-cell-diagram. -/
def wedgeCellDiagram : CellDiagram homology sphere wedge01 where
  Node := WedgeNode
  finite := Finite.of_equiv Bool
    { toFun := fun b => if b then ⟨1, .inr ⟨rfl⟩⟩ else ⟨0, .inl ⟨rfl⟩⟩
      invFun := fun x => x.2.isRight
      left_inv := fun b => by cases b <;> rfl
      right_inv := by
        rintro ⟨k, hk | hk⟩ <;> obtain ⟨hk⟩ := hk <;> subst hk <;> rfl }
  cls := wedgeClass
  basis := fun k => basis_of_linearEquiv (wedgeHomologyEquiv k)
  edge := fun _ _ => False
  dim_lt := fun _ _ h => h.elim
  attachingMap := fun _ _ h => h.elim
  attachingMap_ne_zero := fun _ _ h => h.elim
  edgeCells := fun _ _ h => h.elim
  wedge := by
    rintro ⟨k, hk | hk⟩ ⟨l, hl | hl⟩ hkl - <;> obtain ⟨hk⟩ := hk <;> obtain ⟨hl⟩ := hl <;>
      subst hk hl
    · exact absurd hkl (lt_irrefl _)
    · refine Or.inr ⟨wedge01, 𝟙 _, 𝟙 _, fun k x y hxy => ?_, fun k w => ⟨w, ?_⟩,
        ⟨wedgeClass 0 (.inl ⟨rfl⟩), (shiftSphereEquiv 0 0).symm fun _ => 1, ?_, ?_, ?_⟩,
        wedgeClass 1 (.inr ⟨rfl⟩), ?_, ?_⟩
      · rwa [CategoryTheory.Functor.map_id] at hxy
      · rw [CategoryTheory.Functor.map_id]; rfl
      · rw [CategoryTheory.Functor.map_id]; rfl
      · rw [CategoryTheory.Functor.map_id]; exact map_inl_wedge.symm
      · exact map_inl_wedge.trans_ne (wedgeClass_ne_zero _ _)
      · rw [CategoryTheory.Functor.map_id]; rfl
      · rw [CategoryTheory.Functor.map_id]; exact map_snd_wedge_ne_zero
    · exact absurd hkl (by decide)
    · exact absurd hkl (lt_irrefl _)

/-- The wedge clause is in earnest at `wedgeCellDiagram`: its nodes of dimensions `0` and `1`
have nonzero classes, are not joined by a chain of edges, and span the `H`-subquotient
`S⁰ ∨ S¹` with summands the two nodes.
Catalogue: ht-def-cell-diagram. -/
theorem wedgeCellDiagram_wedge :
    ∃ (x y : Σ k, wedgeCellDiagram.Node k) (_ : x.1 < y.1),
      wedgeCellDiagram.cls x.1 x.2 ≠ 0 ∧ wedgeCellDiagram.cls y.1 y.2 ≠ 0 ∧
      ¬ Relation.TransGen wedgeCellDiagram.edge x y ∧
      IsTwoCellSubquotient homology sphere
        (biprod.inl : sphere⟦x.1⟧ ⟶ sphere⟦x.1⟧ ⊞ sphere⟦y.1⟧) biprod.snd
        (wedgeCellDiagram.cls x.1 x.2) (wedgeCellDiagram.cls y.1 y.2) := by
  have hne : ¬ Relation.TransGen wedgeCellDiagram.edge ⟨0, .inl ⟨rfl⟩⟩ ⟨1, .inr ⟨rfl⟩⟩ :=
    fun h => by
      cases h with
      | single h => exact h
      | tail _ h => exact h
  exact ⟨⟨0, .inl ⟨rfl⟩⟩, ⟨1, .inr ⟨rfl⟩⟩, zero_lt_one, wedgeClass_ne_zero _ _,
    wedgeClass_ne_zero _ _, hne, wedgeCellDiagram.wedge _ _ zero_lt_one hne⟩

end WedgeCellDiagram

section HomologyMaps

variable {D : Type u} [Category.{v} D] (H : ℤ → D ⥤ AddCommGrpCat.{w})

/-- `H_k(g) ∘ H_k(f) = H_k(f ≫ g)` on elements. -/
theorem homology_map_map (k : ℤ) {P Q R : D} (f : P ⟶ Q) (g : Q ⟶ R) (w : (H k).obj P) :
    ((H k).map g).hom (((H k).map f).hom w) = ((H k).map (f ≫ g)).hom w := by
  rw [Functor.map_comp]; rfl

/-- `H_k(𝟙)` is the identity on elements. -/
theorem homology_map_id (k : ℤ) {P : D} (w : (H k).obj P) : ((H k).map (𝟙 P)).hom w = w := by
  rw [CategoryTheory.Functor.map_id]; rfl

/-- Characterisation: an isomorphism is an `H`-subcomplex.
Catalogue: ht-def-hf2-subcomplex-hf2-quotient-complex-and-hf2-subquotient. -/
theorem isHomologySubcomplex_of_iso {A B : D} (e : A ≅ B) : IsHomologySubcomplex H e.hom :=
  fun k => Function.LeftInverse.injective (g := ((H k).map e.inv).hom) fun w => by
    rw [homology_map_map, e.hom_inv_id, homology_map_id]

/-- Degenerate case: the identity is an `H`-subcomplex.
Catalogue: ht-def-hf2-subcomplex-hf2-quotient-complex-and-hf2-subquotient. -/
theorem isHomologySubcomplex_id (A : D) : IsHomologySubcomplex H (𝟙 A) :=
  fun k a b h => by rwa [homology_map_id, homology_map_id] at h

/-- Degenerate case: the identity is an `H`-quotient complex.
Catalogue: ht-def-hf2-subcomplex-hf2-quotient-complex-and-hf2-subquotient. -/
theorem isHomologyQuotientComplex_id (A : D) : IsHomologyQuotientComplex H (𝟙 A) :=
  fun k w => ⟨w, homology_map_id H k w⟩

variable [Preadditive D] [HasBinaryBiproducts D]

/-- The inclusion `X → X ⊞ Y` of a summand is injective in homology. -/
theorem homology_map_inl_injective (k : ℤ) {X Y : D} :
    Function.Injective ((H k).map (biprod.inl : X ⟶ X ⊞ Y)).hom :=
  Function.LeftInverse.injective (g := ((H k).map biprod.fst).hom) fun w => by
    rw [homology_map_map, biprod.inl_fst, homology_map_id]

/-- The inclusion `Y → X ⊞ Y` of a summand is injective in homology. -/
theorem homology_map_inr_injective (k : ℤ) {X Y : D} :
    Function.Injective ((H k).map (biprod.inr : Y ⟶ X ⊞ Y)).hom :=
  Function.LeftInverse.injective (g := ((H k).map biprod.snd).hom) fun w => by
    rw [homology_map_map, biprod.inr_snd, homology_map_id]

variable [∀ k, (H k).Additive]

/-- Characterisation: a sum `f ⊞ g` of `H`-subcomplexes is an `H`-subcomplex.
Catalogue: ht-def-hf2-subcomplex-hf2-quotient-complex-and-hf2-subquotient. -/
theorem isHomologySubcomplex_biprod_map {A B A' B' : D} (f : A ⟶ A') (g : B ⟶ B')
    (hf : IsHomologySubcomplex H f) (hg : IsHomologySubcomplex H g) :
    IsHomologySubcomplex H (biprod.map f g) := fun k => by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 : ((H k).map biprod.fst).hom w = 0 := hf k <| by
    rw [homology_map_map, ← biprod.map_fst f g, ← homology_map_map, hw, map_zero, map_zero]
  have h2 : ((H k).map biprod.snd).hom w = 0 := hg k <| by
    rw [homology_map_map, ← biprod.map_snd f g, ← homology_map_map, hw, map_zero, map_zero]
  have htot : w = ((H k).map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)).hom w := by
    rw [biprod.total, homology_map_id]
  rw [htot, Functor.map_add, AddCommGrpCat.hom_add, AddMonoidHom.add_apply,
    ← homology_map_map, ← homology_map_map, h1, h2, map_zero, map_zero, add_zero]

/-- Characterisation: a sum `f ⊞ g` of `H`-quotient complexes is an `H`-quotient complex.
Catalogue: ht-def-hf2-subcomplex-hf2-quotient-complex-and-hf2-subquotient. -/
theorem isHomologyQuotientComplex_biprod_map {A B A' B' : D} (f : A ⟶ A') (g : B ⟶ B')
    (hf : IsHomologyQuotientComplex H f) (hg : IsHomologyQuotientComplex H g) :
    IsHomologyQuotientComplex H (biprod.map f g) := fun k w => by
  obtain ⟨a, ha⟩ := hf k (((H k).map biprod.fst).hom w)
  obtain ⟨b, hb⟩ := hg k (((H k).map biprod.snd).hom w)
  refine ⟨((H k).map biprod.inl).hom a + ((H k).map biprod.inr).hom b, ?_⟩
  rw [map_add, homology_map_map, homology_map_map, biprod.inl_map, biprod.inr_map,
    ← homology_map_map, ← homology_map_map, ha, hb, homology_map_map, homology_map_map,
    ← AddMonoidHom.add_apply, ← AddCommGrpCat.hom_add, ← Functor.map_add, biprod.total,
    homology_map_id]

end HomologyMaps

section MooreSphereCellDiagram

open MooreModel

/-- The bottom cell `S⁰ → 𝕊/2` is an `H_*(-; 𝔽₂)`-subcomplex.
Catalogue: ht-def-hf2-subcomplex-hf2-quotient-complex-and-hf2-subquotient. -/
theorem mooreIn_isHomologySubcomplex : IsHomologySubcomplex modTwo mooreIn := fun k => by
  by_cases hk : k = 0
  · exact (mooreIn_bijective (i := -k) (by omega)).1
  · intro a b _
    exact (ModuleCat.subsingleton_of_isZero
      (isZero_modTwoCoh_shiftSphere (n := 0) (i := -k) (by omega))).elim a b

/-- The top cell `𝕊/2 → S¹` is an `H_*(-; 𝔽₂)`-quotient complex.
Catalogue: ht-def-hf2-subcomplex-hf2-quotient-complex-and-hf2-subquotient. -/
theorem mooreOut_isHomologyQuotientComplex : IsHomologyQuotientComplex modTwo mooreOut :=
  fun k => by
  by_cases hk : k = 1
  · exact (mooreOut_bijective (i := -k) (by omega)).2
  · intro t
    exact ⟨0, (ModuleCat.subsingleton_of_isZero
      (isZero_modTwoCoh_top (i := -k) (by omega))).elim _ _⟩

/-- The edge `0 — 1` of `𝕊/2 ∨ S²` has the proper subquotient `𝕊/2 ↪ 𝕊/2 ∨ S²`: its bottom cell
carries the node of dimension `0`, its top cell the node of dimension `1`.
Catalogue: ht-def-cell-diagram. -/
theorem mooreSphere_isTwoCellSubquotient (x : MooreNode 0) (y : MooreNode 1) :
    IsTwoCellSubquotient modTwo sphereZ mooreIn mooreOut
      (mooreSphereClass 0 (.inl x)) (mooreSphereClass 1 (.inl y)) := by
  obtain ⟨u, hu⟩ := (mooreIn_bijective (i := -0) (by omega)).2 (mooreClass 0 x)
  refine Or.inr ⟨moore, biprod.inl, 𝟙 _, fun k => homology_map_inl_injective modTwo k,
    isHomologyQuotientComplex_id modTwo _, ⟨mooreClass 0 x, u, rfl, ?_, ?_⟩,
    mooreClass 1 y, rfl, ?_⟩
  · rw [homology_map_id]; exact hu.symm
  · exact hu.trans_ne (mooreClass_ne_zero 0 x)
  · rw [homology_map_id]
    intro h
    exact mooreClass_ne_zero 1 y
      ((mooreOut_bijective (i := -1) rfl).1 (h.trans (map_zero _).symm))

/-- The wedge clause of `𝕊/2 ∨ S²` at the nodes of dimensions `0` and `2`: `S⁰ ∨ S²` is an
`H`-subcomplex through `S⁰ ∨ S² → 𝕊/2 ∨ S²` (bottom cell of `𝕊/2` and the summand `S²`).
Catalogue: ht-def-cell-diagram. -/
theorem mooreSphere_wedge_zero_two (x : MooreNode 0) (y : PLift ((2 : ℤ) = 2)) :
    IsTwoCellSubquotient modTwo sphereZ
      (biprod.inl : sphereZ⟦(0 : ℤ)⟧ ⟶ sphereZ⟦(0 : ℤ)⟧ ⊞ sphereZ⟦(2 : ℤ)⟧) biprod.snd
      (mooreSphereClass 0 (.inl x)) (mooreSphereClass 2 (.inr y)) := by
  obtain ⟨u, hu⟩ := (mooreIn_bijective (i := -0) (by omega)).2 (mooreClass 0 x)
  have hcls : ((modTwo 0).map (biprod.inl : moore ⟶ mooreSphere)).hom (mooreClass 0 x) ≠ 0 :=
    fun h => mooreClass_ne_zero 0 x
      (homology_map_inl_injective modTwo 0 (h.trans (map_zero _).symm))
  have hb : ((modTwo 0).map (biprod.map mooreIn (𝟙 (sphereZ⟦(2 : ℤ)⟧)))).hom
      (((modTwo 0).map biprod.inl).hom u) =
      ((modTwo 0).map (biprod.inl : moore ⟶ mooreSphere)).hom (mooreClass 0 x) := by
    rw [homology_map_map, biprod.inl_map, ← homology_map_map]
    exact congrArg _ hu
  refine Or.inl ⟨mooreSphere, 𝟙 _, biprod.map mooreIn (𝟙 _),
    isHomologyQuotientComplex_id modTwo _,
    isHomologySubcomplex_biprod_map modTwo _ _ mooreIn_isHomologySubcomplex
      (isHomologySubcomplex_id modTwo _),
    ⟨u, fun h => hcls (by rw [← hb, h, map_zero]), ?_⟩,
    ((modTwo 2).map biprod.inr).hom (sphereTwoClass 2 y), ?_, ?_⟩
  · rw [hb, homology_map_id]; rfl
  · rw [homology_map_map, biprod.inr_snd, homology_map_id]
    exact sphereTwoClass_ne_zero 2 y
  · rw [homology_map_map, biprod.inr_map, Category.id_comp, homology_map_id]; rfl

/-- The wedge clause of `𝕊/2 ∨ S²` at the nodes of dimensions `1` and `2`: `S¹ ∨ S²` is an
`H`-subcomplex of the `H`-quotient complex `𝕊/2 ∨ S² → S¹ ∨ S²` (top cell of `𝕊/2` and the
summand `S²`).
Catalogue: ht-def-cell-diagram. -/
theorem mooreSphere_wedge_one_two (x : MooreNode 1) (y : PLift ((2 : ℤ) = 2)) :
    IsTwoCellSubquotient modTwo sphereZ
      (biprod.inl : sphereZ⟦(1 : ℤ)⟧ ⟶ sphereZ⟦(1 : ℤ)⟧ ⊞ sphereZ⟦(2 : ℤ)⟧) biprod.snd
      (mooreSphereClass 1 (.inl x)) (mooreSphereClass 2 (.inr y)) := by
  obtain ⟨v, hv⟩ : ∃ v, v = ((modTwo 1).map mooreOut).hom (mooreClass 1 x) := ⟨_, rfl⟩
  have hv0 : v ≠ 0 := by
    rw [hv]
    exact fun h =>
      mooreClass_ne_zero 1 x ((mooreOut_bijective (i := -1) rfl).1 (h.trans (map_zero _).symm))
  obtain ⟨u, hu'⟩ : ∃ u, ((modTwo 1).map topCellIso.hom).hom u = v :=
    ⟨((modTwo 1).map topCellIso.inv).hom v, by
      rw [homology_map_map, topCellIso.inv_hom_id, homology_map_id]⟩
  refine Or.inl ⟨_, biprod.map mooreOut (𝟙 (sphereZ⟦(2 : ℤ)⟧)),
    biprod.map topCellIso.hom (𝟙 _),
    isHomologyQuotientComplex_biprod_map modTwo _ _ mooreOut_isHomologyQuotientComplex
      (isHomologyQuotientComplex_id modTwo _),
    isHomologySubcomplex_biprod_map modTwo _ _ (isHomologySubcomplex_of_iso modTwo _)
      (isHomologySubcomplex_id modTwo _),
    ⟨u, fun h => ?_, ?_⟩, ((modTwo 2).map biprod.inr).hom (sphereTwoClass 2 y), ?_, ?_⟩
  · apply hv0
    rw [← hu', homology_map_inl_injective modTwo 1 (h.trans (map_zero _).symm), map_zero]
  · change _ = ((modTwo 1).map _).hom (((modTwo 1).map biprod.inl).hom (mooreClass 1 x))
    rw [homology_map_map, homology_map_map, biprod.inl_map, biprod.inl_map, ← homology_map_map,
      ← homology_map_map, hu', hv]
  · rw [homology_map_map, biprod.inr_snd, homology_map_id]
    exact sphereTwoClass_ne_zero 2 y
  · change _ = ((modTwo 2).map _).hom (((modTwo 2).map biprod.inr).hom (sphereTwoClass 2 y))
    rw [homology_map_map, homology_map_map, biprod.inr_map, biprod.inr_map]

/-- The node classes of `𝕊/2 ∨ S²` are nonzero.
Catalogue: ht-def-cell-diagram. -/
theorem mooreSphereClass_ne_zero (k : ℤ) (x : MooreSphereNode k) :
    mooreSphereClass k x ≠ 0 := by
  rcases x with x | y
  · exact fun h => mooreClass_ne_zero k x
      (homology_map_inl_injective modTwo k (h.trans (map_zero _).symm))
  · exact fun h => sphereTwoClass_ne_zero k y
      (homology_map_inr_injective modTwo k (h.trans (map_zero _).symm))

/-- A cell diagram of the three-cell object `𝕊/2 ∨ S² = 𝕊/2 ⊞ 𝕊⟦2⟧` in `K(ℤ)` (the stem-0
analogue of the shape of Example B.3, with `2` in place of `η`): nodes in dimensions `0`, `1`
and `2`; one edge `0 — 1` labelled by `2`, whose subquotient `𝕊/2 ↪ 𝕊/2 ∨ S²` is proper; the
pairs `(0, 2)` and `(1, 2)` are not joined and span the `H`-subquotients `S⁰ ∨ S²` (through the
bottom cell) and `S¹ ∨ S²` (through the top cell). Both the edge clause and the wedge clause are
met with their hypotheses satisfied. The ambient is the `HZ`-linear stand-in `K(ℤ)` with the
underived `𝔽₂ ⊗ -`, as for `mooreCellDiagram`.
The source draws no diagram of this object.
Catalogue: ht-def-cell-diagram. -/
def mooreSphereCellDiagram : CellDiagram modTwo sphereZ mooreSphere where
  Node := MooreSphereNode
  finite := Finite.of_surjective
    (![⟨0, .inl ⟨Or.inl rfl⟩⟩, ⟨1, .inl ⟨Or.inr rfl⟩⟩, ⟨2, .inr ⟨rfl⟩⟩] :
      Fin 3 → Σ k, MooreSphereNode k)
    (by
      rintro ⟨k, ⟨hk | hk⟩ | ⟨hk⟩⟩
      · subst hk; exact ⟨0, rfl⟩
      · subst hk; exact ⟨1, rfl⟩
      · obtain ⟨hk⟩ := hk; subst hk; exact ⟨2, rfl⟩)
  cls := mooreSphereClass
  basis := mooreSphere_basis
  edge x y := x.1 = 0 ∧ y.1 = 1
  dim_lt x y h := by rw [h.1, h.2]; exact one_pos
  attachingMap x y h := twoMap (y.1 - x.1 - 1) (by rw [h.1, h.2]; rfl)
  attachingMap_ne_zero x y h := twoMap_ne_zero _ _
  edgeCells := by
    rintro ⟨k, x | x⟩ ⟨l, y | y⟩ ⟨hk, hl⟩ <;> dsimp only at hk hl <;> subst hk hl
    · exact ⟨moore, mooreIn, mooreOut, moore_distinguished, mooreSphere_isTwoCellSubquotient x y⟩
    · exact absurd y.down (by decide)
    · exact absurd x.down (by decide)
    · exact absurd x.down (by decide)
  wedge := by
    rintro ⟨k, hk | hk⟩ ⟨l, hl | hl⟩ hkl hne <;> obtain ⟨hk⟩ := hk <;> obtain ⟨hl⟩ := hl <;>
      dsimp only at hkl
    · obtain rfl | rfl := hk <;> obtain rfl | rfl := hl
      · exact absurd hkl (lt_irrefl _)
      · exact (hne (Relation.TransGen.single ⟨rfl, rfl⟩)).elim
      · exact absurd hkl (by decide)
      · exact absurd hkl (lt_irrefl _)
    · subst hl
      obtain rfl | rfl := hk
      · exact mooreSphere_wedge_zero_two _ _
      · exact mooreSphere_wedge_one_two _ _
    · subst hk
      exact absurd hkl (by rcases hl with rfl | rfl <;> decide)
    · subst hk hl
      exact absurd hkl (lt_irrefl _)

/-- Both clauses of Definition B.1 in earnest at one term: `𝕊/2 ∨ S²` has an edge with a nonzero
attaching map, whose subquotient is a cofibre `𝕊/2` of it and is not the whole object (`𝕊/2` and
`𝕊/2 ∨ S²` differ in `H_2(-; 𝔽₂)`), and a pair of nodes `n < m` not joined by a chain of edges,
so that the wedge clause is not vacuous at this term. The edge and the unjoined pair are by
construction; `≠ 0` is the field `attachingMap_ne_zero`; the isomorphism is
`CellDiagram.edgeSubquotient_iso`. Not claimed: that every cell diagram of `𝕊/2 ∨ S²` has an edge.
Catalogue: ht-def-cell-diagram. -/
theorem mooreSphereCellDiagram_clauses :
    (∃ x y, ∃ h : mooreSphereCellDiagram.edge x y,
      mooreSphereCellDiagram.attachingMap x y h ≠ 0 ∧
      Nonempty (mooreSphereCellDiagram.edgeSubquotient h ≅ moore)) ∧
    ¬ Nonempty (moore ≅ mooreSphere) ∧
    ∃ x y, x.1 < y.1 ∧ ¬ Relation.TransGen mooreSphereCellDiagram.edge x y := by
  refine ⟨⟨⟨0, .inl ⟨Or.inl rfl⟩⟩, ⟨1, .inl ⟨Or.inr rfl⟩⟩, ⟨rfl, rfl⟩, twoMap_ne_zero _ _,
    CellDiagram.edgeSubquotient_iso mooreSphereCellDiagram _ mooreIn mooreOut
      moore_distinguished⟩, fun ⟨e⟩ => ?_,
    ⟨0, .inl ⟨Or.inl rfl⟩⟩, ⟨2, .inr ⟨rfl⟩⟩, by decide, fun h => ?_⟩
  · have h2 : Subsingleton ((modTwo 2).obj moore) :=
      subsingleton_modTwoCoh_moore (by omega) (by omega)
    have hz : ((modTwo 2).map e.inv).hom (mooreSphereClass 2 (.inr ⟨rfl⟩)) = 0 :=
      Subsingleton.elim _ _
    refine mooreSphereClass_ne_zero 2 (.inr ⟨rfl⟩) ?_
    rw [← homology_map_id modTwo 2 (mooreSphereClass 2 _), ← e.inv_hom_id,
      ← homology_map_map, hz, map_zero]
  · have key : ∀ z, Relation.TransGen mooreSphereCellDiagram.edge ⟨0, .inl ⟨Or.inl rfl⟩⟩ z →
        z.1 = 1 := fun z hz => by
      induction hz with
      | single h => exact h.2
      | tail _ h _ => exact h.2
    exact absurd (key _ h) (by decide)

end MooreSphereCellDiagram

end StableHomotopy.Sanity
