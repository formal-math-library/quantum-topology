import Canon.AlgebraicTopology.SimplicialSpace.SemiSegal
import Mathlib.Data.Fin.Pigeonhole

universe u v

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace SemiSegalSanity

/-- Non-instance: `Δ_s` has no degeneracy `[1] → [0]`. Catches a semisimplex category with all
order-preserving maps (a simplicial, not semisimplicial, object).
Catalogue: qt-def-semisimplicial-object. -/
theorem isEmpty_hom_one_zero : IsEmpty (⦋1⦌ₛ ⟶ ⦋0⦌ₛ) :=
  ⟨fun f => absurd ((SemiSimplexCategory.homEquiv f).injective
    (Subsingleton.elim (α := Fin 1) (SemiSimplexCategory.homEquiv f 0)
      (SemiSimplexCategory.homEquiv f 1))) (show (0 : Fin 2) ≠ 1 by decide)⟩

/-- Characterisation: the face maps satisfy `dᵢ d_{j+1} = d_j dᵢ` for `i ≤ j`. Catches a face
map `δ` with the wrong index convention.
Catalogue: qt-def-semisimplicial-object. -/
theorem δ_comp_δ {C : Type u} [Category.{v} C] (X : SemiSimplicialObject C) {n : ℕ}
    (i j : Fin (n + 2)) (hij : i ≤ j) :
    X.δ j.succ ≫ X.δ i = X.δ i.castSucc ≫ X.δ j := by
  simp only [SemiSimplicialObject.δ, ← X.map_comp, ← op_comp]
  congr 2
  apply SemiSimplexCategory.toSimplexCategory.map_injective
  simp only [Functor.map_comp]
  exact SimplexCategory.δ_comp_δ hij

/-- Agreement: the face maps of the restriction of a simplicial object are its face maps. Catches
a `δ` built from the wrong coface.
Catalogue: qt-con-simplicial-replacement-of-a-semisimplicial-object-by-left-ka. -/
theorem δ_restriction {C : Type u} [Category.{v} C] (Y : SimplicialObject C) {n : ℕ}
    (i : Fin (n + 2)) : ((SemiSimplicialObject.restriction C).obj Y).δ i = Y.δ i := by
  simp only [SemiSimplicialObject.δ, SimplicialObject.δ, Functor.comp_map, Functor.op_map,
    Functor.whiskeringLeft_obj_obj]
  congr 2

/-- `F ⊣ res` (Lurie's left adjoint). Catches the right Kan extension.
Catalogue: qt-con-simplicial-replacement-of-a-semisimplicial-object-by-left-ka. -/
theorem simplicialReplacement_adjunction :
    Nonempty (SemiSimplicialObject.simplicialReplacement (Type) ⊣
      SemiSimplicialObject.restriction (Type)) :=
  ⟨Functor.lanAdjunction _ _⟩

/-- The object `([0]ₛ, 𝟙)` is terminal in `Δ_s ↓ [0]`: every `[0] → [k]` is injective. -/
def zeroTerminal : IsTerminal (CostructuredArrow.mk (Y := op ⦋0⦌ₛ) (𝟙 (op ⦋0⦌)) :
    CostructuredArrow SemiSimplexCategory.toSimplexCategory.op (op ⦋0⦌)) := by
  let L := SemiSimplexCategory.toSimplexCategory.op
  let t : CostructuredArrow L (op ⦋0⦌) := CostructuredArrow.mk (Y := op ⦋0⦌ₛ) (𝟙 (op ⦋0⦌))
  let g : ∀ A : CostructuredArrow L (op ⦋0⦌), A ⟶ t := fun A =>
    have hm : Mono A.hom.unop := SimplexCategory.mono_iff_injective.2
      (fun a b _ => Subsingleton.elim (α := Fin 1) a b)
    CostructuredArrow.homMk (@SemiSimplexCategory.homOfMono ⦋0⦌ₛ A.left.unop A.hom.unop hm).op (by
      simp only [t]
      exact congrArg Quiver.Hom.op
        (@SemiSimplexCategory.toSimplexCategory_map_homOfMono ⦋0⦌ₛ A.left.unop A.hom.unop hm))
  exact IsTerminal.ofUniqueHom g fun A m => by
    refine CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj
      (SemiSimplexCategory.toSimplexCategory.map_injective (Quiver.Hom.op_inj ?_)))
    have h₁ := CostructuredArrow.w m
    have h₂ := CostructuredArrow.w (g A)
    simp only [t] at h₁ h₂
    exact h₁.trans h₂.symm

/-- Degenerate case: the unit `A₀ → F(A)₀` is an isomorphism (the only surjection out of `[0]`
is the identity). Catches a replacement adding extra summands in degree 0.
Catalogue: qt-con-simplicial-replacement-of-a-semisimplicial-object-by-left-ka. -/
theorem isIso_lanUnit_app_zero {C : Type u} [Category.{v} C] [HasColimitsOfSize.{0, 0} C]
    (A : SemiSimplicialObject C) :
    IsIso ((SemiSimplexCategory.toSimplexCategory.op.lanUnit.app A).app (op ⦋0⦌ₛ)) := by
  have h : IsIso ((SemiSimplexCategory.toSimplexCategory.op.lanUnit.app A).app (op ⦋0⦌ₛ) ≫
      (SemiSimplexCategory.toSimplexCategory.op.lan.obj A).map (𝟙 (op ⦋0⦌))) :=
    (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _
      (SemiSimplexCategory.toSimplexCategory.op.lanUnit.app A) (op ⦋0⦌)).isIso_ι_app_of_isTerminal
      _ zeroTerminal
  exact (isIso_comp_right_iff _
    ((SemiSimplexCategory.toSimplexCategory.op.lan.obj A).map (𝟙 (op ⦋0⦌)))).1 h

/-- `F(A)_0 ≅ A_0` for semisimplicial sets. Catches the right Kan extension and a
replacement with extra degree-0 summands.
Catalogue: qt-con-simplicial-replacement-of-a-semisimplicial-object-by-left-ka. -/
theorem simplicialReplacement_obj_zero (X : SemiSimplicialObject (Type)) :
    Nonempty (((SemiSimplicialObject.simplicialReplacement (Type)).obj X).obj (op ⦋0⦌) ≅
      X.obj (op ⦋0⦌ₛ)) :=
  ⟨(@asIso _ _ _ _ _ (isIso_lanUnit_app_zero X)).symm⟩

/-- Characterisation: the first differential of `C_*(A)` is `d₀ - d₁`. Catches a wrong sign or
a missing face.
Catalogue: qt-con-simplicial-replacement-of-a-semisimplicial-object-by-left-ka. -/
theorem alternatingFaceMapComplex_d_one_zero {C : Type*} [Category C] [Preadditive C]
    (A : SemiSimplicialObject C) :
    A.alternatingFaceMapComplex.d 1 0 = A.δ 0 - A.δ 1 := by
  refine (ChainComplex.of_d (fun n => A.obj (op ⦋n⦌ₛ))
    (fun n => ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • A.δ i) 0).trans ?_
  simp [Fin.sum_univ_two]
  exact (sub_eq_add_neg _ _).symm

/-- Agreement: for a simplicial object `Y`, `C_*(res Y)` has Mathlib's differential. Catches a
sign convention or face indexing different from Mathlib's `alternatingFaceMapComplex`.
Catalogue: qt-con-simplicial-replacement-of-a-semisimplicial-object-by-left-ka. -/
theorem alternatingFaceMapComplex_restriction_d {C : Type*} [Category C] [Preadditive C]
    (Y : SimplicialObject C) (n : ℕ) :
    ((SemiSimplicialObject.restriction C).obj Y).alternatingFaceMapComplex.d (n + 1) n =
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj Y).d (n + 1) n := by
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
  simp only [SemiSimplicialObject.alternatingFaceMapComplex, ChainComplex.of_d,
    AlgebraicTopology.AlternatingFaceMapComplex.objD, δ_restriction]
  rfl

/-- Degenerate case: the comparison `C_*(res Y) → C_*(Y)` induced by `𝟙` is the identity in each
degree. Catches a chain map not given by the components of `η`.
Catalogue: qt-con-simplicial-replacement-of-a-semisimplicial-object-by-left-ka. -/
theorem toAlternatingFaceMapComplex_id_f {C : Type*} [Category C] [Preadditive C]
    (Y : SimplicialObject C) (n : ℕ) :
    (SemiSimplicialObject.toAlternatingFaceMapComplex
      (𝟙 ((SemiSimplicialObject.restriction C).obj Y))).f n = 𝟙 (Y.obj (op ⦋n⦌)) :=
  rfl

/-- Test (Lurie's `θ_A` in degree 0): `C_0(A) → C_0(F(A))` is an isomorphism. Catches a map
`C_*(A) → C_*(F(A))` not induced by the unit.
Catalogue: qt-con-simplicial-replacement-of-a-semisimplicial-object-by-left-ka. -/
theorem isIso_toSimplicialReplacementComplex_f_zero {C : Type u} [Category.{v} C] [Preadditive C]
    [HasColimitsOfSize.{0, 0} C] (A : SemiSimplicialObject C) :
    IsIso (A.toSimplicialReplacementComplex.f 0) :=
  isIso_lanUnit_app_zero A

/-- The block inclusion `[1] ↪ [3]` at offset 1 is `0 ↦ 1, 1 ↦ 2`. Catches a block
inclusion ignoring the offset.
Catalogue: qt-def-semi-segal-space. -/
theorem blockInclusion_one_one_three :
    ⇑(SemiSimplexCategory.homEquiv (SemiSimplicialObject.blockInclusion 1 1 3 (by omega))) =
      ![1, 2] := by
  funext i
  fin_cases i <;> rfl

/-- The semi-Segal square is glued at the last vertex `m` of `[m]`. Catches gluing at vertex 0.
Catalogue: qt-def-semi-segal-space. -/
theorem blockInclusion_last_vertex (m : ℕ) :
    SemiSimplexCategory.homEquiv (SemiSimplicialObject.blockInclusion m 0 m (by omega)) 0 =
      Fin.last m :=
  Fin.ext (show m + ((0 : Fin (0 + 1)) : ℕ) = m by simp)

/-- Characterisation: the comparison map records the restrictions to the first block `[0, m]`
and the last block `[m, m + n]`. Catches blocks taken at the wrong offsets.
Catalogue: qt-def-semi-segal-space. -/
theorem semiSegalMap_blocks (X : SemiSimplicialObject TopCat.{u}) (m n : ℕ)
    (x : X.obj (op ⦋m + n⦌ₛ)) :
    (X.semiSegalMap m n x).1.2 =
      (X.map (SemiSimplicialObject.blockInclusion 0 m (m + n) (by omega)).op x,
        X.map (SemiSimplicialObject.blockInclusion m n (m + n) le_rfl).op x) :=
  rfl

/-- The semisimplicial space which is a point in degrees `≤ 1` and empty above. -/
def truncatedPoint : SemiSimplicialObject TopCat.{0} where
  obj n := TopCat.of {_x : PUnit.{1} // n.unop.len ≤ 1}
  map {n n'} θ := TopCat.ofHom ⟨fun x => ⟨PUnit.unit, by
      have := Fin.le_of_embedding (SemiSimplexCategory.homEquiv θ.unop).toEmbedding
      have := x.2
      omega⟩, continuous_induced_rng.2 continuous_const⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Non-instance: a point in degrees `≤ 1`, empty in degree 2, is not semi-Segal (`X₂ = ∅` but
`X₁ ×ʰ_{X₀} X₁` is a point). Catches a condition imposed only when one block is trivial.
Catalogue: qt-def-semi-segal-space. -/
theorem truncatedPoint_not_isSemiSegalSpace : ¬ truncatedPoint.IsSemiSegalSpace := by
  intro h
  obtain ⟨a, -⟩ := (h 1 1).1.2 (ZerothHomotopy.mk
    ((Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ => Fin n → ℝ)).symm
    ⟨(ContinuousMap.const _ (show {_x : PUnit.{1} // 0 ≤ 1} from ⟨PUnit.unit, Nat.zero_le _⟩),
      (show {_x : PUnit.{1} // 1 ≤ 1} from ⟨PUnit.unit, le_rfl⟩),
      (show {_x : PUnit.{1} // 1 ≤ 1} from ⟨PUnit.unit, le_rfl⟩)), rfl, rfl⟩))
  obtain ⟨x⟩ := a
  exact Nat.not_succ_le_self 1 (show {_x : PUnit.{1} // 1 + 1 ≤ 1} from
    Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ => Fin n → ℝ) x).2

/-- A map `f` of nonempty types with at most one point is a bijection. -/
lemma bijective_of_subsingleton {α β : Type*} (ha : ∀ a b : α, a = b) (hb : ∀ a b : β, a = b)
    (a : α) (f : α → β) : Function.Bijective f :=
  ⟨fun x y _ => ha x y, fun _ => ⟨a, hb _ _⟩⟩

/-- A map between nonempty spaces with at most one point is a weak homotopy equivalence. -/
lemma weakHomotopyEquivalence_of_subsingleton {A B : TopCat} (f : A ⟶ B) (hA : ∀ a b : A, a = b)
    (hB : ∀ a b : B, a = b) (a : A) :
    DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map f) := by
  unfold DeltaGenerated.weakHomotopyEquivalences
  refine ⟨bijective_of_subsingleton ?_ ?_ ?_ _,
    fun k x => bijective_of_subsingleton ?_ ?_ ?_ _⟩
  · rintro ⟨p⟩ ⟨q⟩
    exact congrArg _ (hA p q)
  · rintro ⟨p⟩ ⟨q⟩
    exact congrArg _ (hB p q)
  · exact ZerothHomotopy.mk a
  · rintro ⟨p⟩ ⟨q⟩
    exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => hA _ _))
  · rintro ⟨p⟩ ⟨q⟩
    exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => hB _ _))
  · exact Quotient.mk _ GenLoop.const

/-- Degenerate case: the constant semisimplicial space at a point is semi-Segal. Catches a
condition no semisimplicial space satisfies (e.g. a strict pullback into an empty space).
Catalogue: qt-def-semi-segal-space. -/
theorem pointSpace_isSemiSegalSpace :
    SemiSimplicialObject.IsSemiSegalSpace
      ((Functor.const _).obj (TopCat.of PUnit.{1}) : SemiSimplicialObject TopCat.{0}) :=
  fun _ _ => weakHomotopyEquivalence_of_subsingleton _ (fun _ _ => rfl)
    (fun _ _ => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) (Prod.ext rfl rfl)))
    PUnit.unit

/-- Characterisation: composing the spine of a 2-simplex gives its inner face `d₁`. Catches the
outer faces `d₀`, `d₂`.
Catalogue: qt-con-1-category-associated-to-a-segal-space. -/
theorem segalMap_comp_segalComposition (X : SimplicialObject TopCat.{u}) (hX : X.IsSegalSpace) :
    DeltaGenerated.weakHomotopyEquivalences.Q.map
        (TopCat.toDeltaGenerated.map (TopCat.ofHom (X.homotopySegalMap 1))) ≫
      X.segalComposition hX =
    DeltaGenerated.weakHomotopyEquivalences.Q.map
      (TopCat.toDeltaGenerated.map (X.δ (n := 1) 1)) := by
  simp [SimplicialObject.segalComposition]

/-- Unit law: composing the spine of the degenerate 2-simplex `s₀ f` gives back `f`. Catches a
composition that is not unital.
Catalogue: qt-con-1-category-associated-to-a-segal-space. -/
theorem segalComposition_degenerate (X : SimplicialObject TopCat.{u}) (hX : X.IsSegalSpace) :
    DeltaGenerated.weakHomotopyEquivalences.Q.map (TopCat.toDeltaGenerated.map
        (X.σ (n := 1) 0 ≫ TopCat.ofHom (X.homotopySegalMap 1))) ≫ X.segalComposition hX = 𝟙 _ := by
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
    segalMap_comp_segalComposition, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp,
    show X.σ (n := 1) 0 ≫ X.δ 1 = 𝟙 _ from X.δ_comp_σ_succ (i := 0),
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

/-- The point `f ∈ X₁` of `Map(x, z) = {x} ×ʰ X₁ ×ʰ {z}` (forgetting the paths). -/
def mappingSpaceProj (X : SimplicialObject TopCat.{u}) (x z : X _⦋0⦌) :
    C(X.MappingSpace x z, X _⦋1⦌) :=
  ⟨fun p => p.1.2.1, by fun_prop⟩

/-- The point `σ ∈ X₂` of `{x} ×ʰ X₂ ×ʰ {z}` (forgetting the paths). -/
def simplexMappingSpaceProj (X : SimplicialObject TopCat.{u}) (x z : X _⦋0⦌) :
    C(X.SimplexMappingSpace 1 x z, X _⦋1 + 1⦌) :=
  ⟨fun p => p.1.2.1, by fun_prop⟩

/-- The point of `X₁ ×ʰ_{X₀} X₁` underlying a point of `{x} ×ʰ X₁ ×ʰ_{X₀} X₁ ×ʰ {z}`. -/
def spineMappingSpaceProj (X : SimplicialObject TopCat.{u}) (x z : X _⦋0⦌) :
    C(X.SpineMappingSpace 1 x z, X.HomotopySpine 1) :=
  ⟨fun p => p.1.2.1, by fun_prop⟩

/-- Characterisation: forgetting the paths to `x` and `z`, `fibrewiseComposition` is
`segalComposition` applied to the joined spine. Catches a fibrewise composition inverting a
different map or taking a face other than `d₁`.
Catalogue: qt-con-1-category-associated-to-a-segal-space. -/
theorem fibrewiseComposition_comp_proj (X : SimplicialObject TopCat.{u}) (hX : X.IsSegalSpace)
    (x y z : X _⦋0⦌)
    (h : DeltaGenerated.weakHomotopyEquivalences
      (TopCat.toDeltaGenerated.map (TopCat.ofHom (X.fibrewiseSegalMap 1 x z)))) :
    X.fibrewiseComposition x y z h ≫ DeltaGenerated.weakHomotopyEquivalences.Q.map
        (TopCat.toDeltaGenerated.map (TopCat.ofHom (mappingSpaceProj X x z))) =
      DeltaGenerated.weakHomotopyEquivalences.Q.map (TopCat.toDeltaGenerated.map (TopCat.ofHom
        ((spineMappingSpaceProj X x z).comp (X.mappingSpaceConcat x y z)))) ≫
        X.segalComposition hX := by
  have hφ : DeltaGenerated.weakHomotopyEquivalences.Q.map
      (TopCat.toDeltaGenerated.map (TopCat.ofHom (X.fibrewiseSegalMap 1 x z))) ≫
      DeltaGenerated.weakHomotopyEquivalences.Q.map
        (TopCat.toDeltaGenerated.map (TopCat.ofHom (spineMappingSpaceProj X x z))) =
      DeltaGenerated.weakHomotopyEquivalences.Q.map
        (TopCat.toDeltaGenerated.map (TopCat.ofHom (simplexMappingSpaceProj X x z))) ≫
      DeltaGenerated.weakHomotopyEquivalences.Q.map
        (TopCat.toDeltaGenerated.map (TopCat.ofHom (X.homotopySegalMap 1))) := by
    simp only [← Functor.map_comp]; rfl
  have hd : DeltaGenerated.weakHomotopyEquivalences.Q.map
      (TopCat.toDeltaGenerated.map (TopCat.ofHom (X.fibrewiseInnerFace x z))) ≫
      DeltaGenerated.weakHomotopyEquivalences.Q.map
        (TopCat.toDeltaGenerated.map (TopCat.ofHom (mappingSpaceProj X x z))) =
      DeltaGenerated.weakHomotopyEquivalences.Q.map
        (TopCat.toDeltaGenerated.map (TopCat.ofHom (simplexMappingSpaceProj X x z))) ≫
      DeltaGenerated.weakHomotopyEquivalences.Q.map
        (TopCat.toDeltaGenerated.map (X.δ (n := 1) 1)) := by
    simp only [← Functor.map_comp]; rfl
  have hinv : (Localization.isoOfHom DeltaGenerated.weakHomotopyEquivalences.Q
      DeltaGenerated.weakHomotopyEquivalences _ h).inv ≫
      DeltaGenerated.weakHomotopyEquivalences.Q.map
        (TopCat.toDeltaGenerated.map (TopCat.ofHom (simplexMappingSpaceProj X x z))) =
      DeltaGenerated.weakHomotopyEquivalences.Q.map
        (TopCat.toDeltaGenerated.map (TopCat.ofHom (spineMappingSpaceProj X x z))) ≫
      (Localization.isoOfHom DeltaGenerated.weakHomotopyEquivalences.Q
        DeltaGenerated.weakHomotopyEquivalences _ (hX 1)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, Localization.isoOfHom_hom,
      Localization.isoOfHom_hom, hφ]
  rw [TopCat.ofHom_comp, Functor.map_comp, Functor.map_comp]
  simp only [SimplicialObject.fibrewiseComposition, SimplicialObject.segalComposition,
    Category.assoc, hd, reassoc_of% hinv]

/-- Characterisation: the fibrewise inner face keeps the paths and takes `d₁` of the simplex.
Catches a fibrewise composition taking an outer face.
Catalogue: qt-con-1-category-associated-to-a-segal-space. -/
theorem fibrewiseInnerFace_simplex (X : SimplicialObject TopCat.{u}) (x z : X _⦋0⦌)
    (p : X.SimplexMappingSpace 1 x z) :
    (X.fibrewiseInnerFace x z p).1.2.1 = X.δ 1 p.1.2.1 :=
  rfl

/-- Degenerate case: every map is simplicially homotopic to itself.
Catalogue: qt-def-simplicial-homotopy-2. -/
theorem simpliciallyHomotopic_refl {X Y : SimplicialObject (Type)} (f : X ⟶ Y) :
    SimplicialObject.SimpliciallyHomotopic f f :=
  ⟨SimplicialObject.Homotopy.refl f⟩

/-- Non-instance: the points `true`, `false` of the constant simplicial set `Bool` are not
simplicially homotopic. Catches a relation that ignores one of the two maps.
Catalogue: qt-def-simplicial-homotopy-2. -/
theorem not_simpliciallyHomotopic_const :
    ¬ SimplicialObject.SimpliciallyHomotopic
      ((Functor.const SimplexCategoryᵒᵖ).map (↾(fun _ : PUnit.{1} => true)))
      ((Functor.const SimplexCategoryᵒᵖ).map (↾(fun _ : PUnit.{1} => false))) := by
  rintro ⟨H⟩
  have h : true = false := congrArg (fun φ => φ PUnit.unit)
    ((H.h_last_comp_δ_last 0).symm.trans (H.h_zero_comp_δ_zero 0))
  cases h

/-- The vertex `k` of `Δ[1]`, as a map `Δ[0] ⟶ Δ[1]`. -/
abbrev vtx (k : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm k)

/-- Non-instance (direction): vertex `1` of `Δ[1]` is not simplicially homotopic to vertex `0`,
since `Δ[1]` has no edge `1 → 0` (Lurie: `i₀* h = f`, `i₁* h = g`). Catches the reversed
relation `Homotopy g f`.
Catalogue: qt-def-simplicial-homotopy-2. -/
theorem not_simpliciallyHomotopic_vtx_one_zero :
    ¬ SimplicialObject.SimpliciallyHomotopic (vtx 1) (vtx 0) := by
  rintro ⟨H⟩
  let pt : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have a : (TypeCat.Hom.hom (H.h (n := 0) 0) pt) 1 = 0 :=
    congrArg (fun g => (TypeCat.Hom.hom g pt) 0) (H.h_zero_comp_δ_zero 0)
  have b : (TypeCat.Hom.hom (H.h (n := 0) 0) pt) 0 = 1 :=
    congrArg (fun g => (TypeCat.Hom.hom g pt) 0) (H.h_last_comp_δ_last 0)
  have hm := (SSet.stdSimplex.objEquiv (TypeCat.Hom.hom (H.h (n := 0) 0) pt)).toOrderHom.monotone
    (show (0 : Fin 2) ≤ 1 by decide)
  change (TypeCat.Hom.hom (H.h (n := 0) 0) pt) 0 ≤ (TypeCat.Hom.hom (H.h (n := 0) 0) pt) 1 at hm
  rw [a, b] at hm
  exact absurd hm (by decide)

/-- Degenerate case: every vertex lies in the core (identities are invertible). Catches a core
that drops objects.
Catalogue: qt-con-classifying-spaces-x-n-of-k-morphisms-in-an-1-category. -/
theorem mem_invEdgeCore_zero (X : SSet.{u}) (x : X _⦋0⦌) :
    x ∈ X.invEdgeCore.obj (op ⦋0⦌) := by
  intro α
  rw [Subsingleton.elim α (SimplexCategory.σ 0)]
  exact ⟨x, x, SSet.Edge.id x, SSet.Edge.id_edge x, ⟨SSet.Edge.InvStruct.invStructId x⟩⟩

/-- Non-instance: the edge `0 → 1` of `Δ[1] = N([1])` is not in the core. Catches a core that
keeps noninvertible morphisms.
Catalogue: qt-con-classifying-spaces-x-n-of-k-morphisms-in-an-1-category. -/
theorem edge_not_mem_invEdgeCore :
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) : (Δ[1] : SSet.{0}) _⦋1⦌) ∉
      (Δ[1] : SSet.{0}).invEdgeCore.obj (op ⦋1⦌) := by
  intro h
  obtain ⟨x₀, x₁, e, he, ⟨I⟩⟩ := h (𝟙 _)
  have key := (SSet.stdSimplex.objEquiv I.inv.edge).toOrderHom.monotone
    (show (0 : Fin 2) ≤ 1 by decide)
  have h₁ := congrArg (fun x => (SSet.stdSimplex.objEquiv x).toOrderHom 0) I.inv.src_eq
  have h₀ := congrArg (fun x => (SSet.stdSimplex.objEquiv x).toOrderHom 0) I.inv.tgt_eq
  have g₁ : (SSet.stdSimplex.objEquiv x₁).toOrderHom 0 = 1 := by rw [← e.tgt_eq, he]; rfl
  have g₀ : (SSet.stdSimplex.objEquiv x₀).toOrderHom 0 = 0 := by rw [← e.src_eq, he]; rfl
  have : (1 : Fin 2) ≤ 0 := g₁ ▸ g₀ ▸ h₁ ▸ h₀ ▸ key
  exact absurd this (by decide)

/-- Characterisation: `X_n` sits inside `Fun(Δ[n], C)` and contains all its objects: every
composable `n`-chain, invertible or not, is a point of `X_n`. Catches discarding noninvertible
morphisms of `C` before forming `Fun(Δ[n], C)`, and a diagram without the core.
Catalogue: qt-con-classifying-spaces-x-n-of-k-morphisms-in-an-1-category. -/
theorem classifyingDiagram_vertices (C : SSet.{u}) (n : ℕ) :
    ∃ ι : C.classifyingDiagram.obj (op ⦋n⦌) ⟶ (ihom (Δ[n] : SSet.{u})).obj C,
      (∀ k, Function.Injective (ι.app k)) ∧ Function.Surjective (ι.app (op ⦋0⦌)) :=
  ⟨SSet.Subcomplex.ι _, fun _ => Subtype.val_injective,
    fun x => ⟨⟨x, mem_invEdgeCore_zero _ x⟩, rfl⟩⟩

/-- Characterisation: the core functor sends `X` to its core. Catches a functor forgetting the
core (`Fun(Δ[n], C)` itself).
Catalogue: qt-con-classifying-spaces-x-n-of-k-morphisms-in-an-1-category. -/
theorem invEdgeCoreFunctor_obj (X : SSet.{u}) :
    SSet.invEdgeCoreFunctor.obj X = (X.invEdgeCore : SSet.{u}) :=
  rfl

/-- Degenerate case: the initial vertex of `τ_{I,σ}` is the minimal path `{i₋, i₊}`. Catches an
off-by-one in the vertex index.
Catalogue: qt-not-cordier-s-simplicial-thickening-c. -/
theorem chainSimplex_obj_zero {J : Type u} [LinearOrder J] {i j : J} (hij : i ≤ j) {m : ℕ}
    (v : Fin m → J) (hv : ∀ l, i ≤ v l ∧ v l ≤ j) (σ : Equiv.Perm (Fin m)) :
    ((SimplicialThickening.chainSimplex hij v hv σ).obj 0).I = {i, j} := by
  ext x
  simp [SimplicialThickening.chainSimplex]

/-- `τ_{I,σ}` depends on `σ`: for `I = {0 < 1 < 2 < 3}` and `σ` the transposition,
vertex `1` adds `2`, not `1`. Catches a chain ignoring the permutation.
Catalogue: qt-not-cordier-s-simplicial-thickening-c. -/
theorem chainSimplex_swap :
    (2 : ℕ) ∈ ((SimplicialThickening.chainSimplex (J := ℕ) (i := 0) (j := 3) (by decide) ![1, 2]
      (by decide) (Equiv.swap 0 1)).obj 1).I :=
  Or.inr ⟨0, by simp, by simp⟩

/-- For `I = {0 < 1 < 2 < 3 < 4}`, `v = (3, 2, 1)` and `σ = (0 1 2)`, vertex `1` of
`τ_{I,σ}` is `{0, 2, 4}`. Catches an off-by-one and the inverse permutation.
Catalogue: qt-not-cordier-s-simplicial-thickening-c. -/
theorem chainSimplex_rotate :
    ((SimplicialThickening.chainSimplex (J := ℕ) (i := 0) (j := 4) (by decide)
      ![3, 2, 1] (by decide) (finRotate 3)).obj 1).I = {0, 2, 4} := by
  ext x
  simp [SimplicialThickening.chainSimplex]
  omega

/-- `φ_i(S)` dominates every vertex `k ≤ n` of `S`. Catches the least element.
Catalogue: qt-not-the-simplicial-category-gluing-functor-m-and-the-maps-i. -/
theorem le_gluingVertexFunctor (n : ℕ) (i : Fin (n + 1))
    (S : SimplicialThickening.Path (ULift.up i.castSucc : ULift (Fin (n + 2)))
      (ULift.up (Fin.last (n + 1)))) (k : Fin (n + 1)) (hk : ULift.up k.castSucc ∈ S.I) :
    k ≤ (SimplicialThickening.gluingVertexFunctor n i).obj S := by
  classical
  exact Finset.le_max' _ _ (by simpa using hk)

/-- `φ_i(S)` is itself a vertex of `S` (so `φ_i(S) = max (S ∖ {n+1})`). Catches a constant value.
Catalogue: qt-not-the-simplicial-category-gluing-functor-m-and-the-maps-i. -/
theorem gluingVertexFunctor_mem (n : ℕ) (i : Fin (n + 1))
    (S : SimplicialThickening.Path (ULift.up i.castSucc : ULift (Fin (n + 2)))
      (ULift.up (Fin.last (n + 1)))) :
    ULift.up ((SimplicialThickening.gluingVertexFunctor n i).obj S).castSucc ∈ S.I := by
  classical
  exact (Finset.mem_filter.1 (Finset.max'_mem
    (Finset.univ.filter fun k : Fin (n + 1) => ULift.up k.castSucc ∈ S.I)
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, S.left⟩⟩)).2

/-- The full path `[i, n + 1]`. -/
def fullPath (n : ℕ) (i : Fin (n + 1)) :
    SimplicialThickening.Path (J := ULift (Fin (n + 2))) ⟨i.castSucc⟩ ⟨Fin.last (n + 1)⟩ where
  I := {x | i.castSucc ≤ x.down}
  left := le_refl i.castSucc
  right := Fin.le_last _
  left_le _ hk := hk
  le_right _ _ := (Fin.le_last _ : _)

/-- `φ_i [i, n + 1] = n` (the largest element other than `n + 1`). Catches a value
including or confusing the endpoint `n + 1`.
Catalogue: qt-not-the-simplicial-category-gluing-functor-m-and-the-maps-i. -/
theorem gluingVertexFunctor_fullPath (n : ℕ) (i : Fin (n + 1)) :
    (SimplicialThickening.gluingVertexFunctor n i).obj (fullPath n i) = Fin.last n :=
  le_antisymm (Fin.le_last _) (le_gluingVertexFunctor n i _ _ (Fin.castSucc_le_castSucc_iff.2
    (Fin.le_last i)))

/-- On vertices, `φ_i : Map(i, n + 1) → Δⁿ` sends the full path to the vertex `n`.
Catches a map of nerves not induced by `S ↦ max (S ∖ {n+1})`.
Catalogue: qt-not-the-simplicial-category-gluing-functor-m-and-the-maps-i. -/
theorem gluingVertexMap_fullPath (n : ℕ) (i : Fin (n + 1)) :
    (SimplicialThickening.gluingVertexMap n i).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (fullPath n i)) = ComposableArrows.mk₀ (Fin.last n) := by
  rw [SimplicialThickening.gluingVertexMap, nerveMap_app_mk₀, gluingVertexFunctor_fullPath]

/-- Degenerate case: `BTop(k)` has exactly one object. Catches extra objects.
Catalogue: qt-not-btop-k-the-underlying-category-of-btop-k. -/
theorem bTop_subsingleton (k : ℕ) : Subsingleton (BTop k) :=
  ⟨fun a b => by cases a; cases b; rfl⟩

/-- Dimension zero: `Emb(ℝ⁰, ℝ⁰)` is a single point.
Catalogue: qt-not-btop-k-the-underlying-category-of-btop-k. -/
theorem bTop_zero_subsingleton : Subsingleton ((BTop.star : BTop 0) ⟶ BTop.star) :=
  ⟨fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- Non-instance: a constant map `ℝ → ℝ` is not an endomorphism of `BTop(1)`. Catches all
continuous self-maps in place of open embeddings.
Catalogue: qt-not-btop-k-the-underlying-category-of-btop-k. -/
theorem bTop_not_const : ¬ ∃ f : (BTop.star : BTop 1) ⟶ BTop.star, ∀ x, f.1 x = 0 := by
  rintro ⟨f, hf⟩
  have := congrFun (f.2.injective ((hf 0).trans (hf 1).symm)) 0
  norm_num at this

/-- The hom space of the topological category `BTop(k)` is not discrete: the translations
`x ↦ x + t • 1`, `t ∈ [0, 1]`, form a path in `Emb(ℝᵏ, ℝᵏ)` from the identity to `x ↦ x + 1`.
Catches a discrete hom space and a hom space of all continuous maps.
Catalogue: qt-not-btop-k-the-underlying-category-of-btop-k. -/
theorem bTop_translation_path (k : ℕ) :
    ∃ γ : C(unitInterval, ((BTop.star : BTop k) ⟶[TopCat] BTop.star)),
      (γ 0 : {f : C(Fin k → ℝ, Fin k → ℝ) // Topology.IsOpenEmbedding f}).1 =
        ContinuousMap.id _ ∧
      ∀ x, (γ 1 : {f : C(Fin k → ℝ, Fin k → ℝ) // Topology.IsOpenEmbedding f}).1 x = x + 1 := by
  refine ⟨⟨fun t => ⟨⟨fun x => x + (t : ℝ) • (1 : Fin k → ℝ), by fun_prop⟩,
    (Homeomorph.addRight ((t : ℝ) • (1 : Fin k → ℝ))).isOpenEmbedding⟩, ?_⟩, ?_, ?_⟩
  · refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    change Continuous fun p : unitInterval × (Fin k → ℝ) => p.2 + (p.1 : ℝ) • (1 : Fin k → ℝ)
    fun_prop
  · ext x; simp
  · intro x; simp

/-- Agreement: the points of the hom space `Emb(ℝᵏ, ℝᵏ)` of the enriched `BTop(k)` are exactly
the morphisms of the ordinary `BTop(k)`. Catches an enriched hom differing from the underlying one.
Catalogue: qt-not-btop-k-the-underlying-category-of-btop-k. -/
theorem bTop_eHom_eq (k : ℕ) :
    (((BTop.star : BTop k) ⟶[TopCat] BTop.star : TopCat) : Type) =
      ((BTop.star : BTop k) ⟶ BTop.star) :=
  rfl

/-- Translations are endomorphisms of `BTop(k)`. Catches a category of linear maps or
of maps fixing the origin.
Catalogue: qt-not-btop-k-the-underlying-category-of-btop-k. -/
theorem bTop_translation (k : ℕ) :
    ∃ f : (BTop.star : BTop k) ⟶ BTop.star, ∀ x, f.1 x = x + 1 :=
  ⟨⟨⟨fun x => x + 1, continuous_id.add continuous_const⟩,
    (Homeomorph.addRight (1 : Fin k → ℝ)).isOpenEmbedding⟩, fun _ => rfl⟩

/-- The single object of `BTop(2)`: the plane `ℝ²`, the one object of the topological category
whose endomorphism monoid is the embedding space `Emb(ℝ², ℝ²)`. Rank-2 inhabitant of `BTop`; its
endomorphisms are the open embeddings `ℝ² → ℝ²` (`bTopTwo_hom`), among them non-translations
(`bTopTwo_neg`).
See more: Lurie, Higher algebra, Notation 5.4.2.6.
Catalogue: qt-not-btop-k-the-underlying-category-of-btop-k. -/
def bTopTwo : BTop 2 := BTop.star

/-- The single object of `BTop(1)`: the line `ℝ`.
See more: Lurie, Higher algebra, Notation 5.4.2.6.
Catalogue: qt-not-btop-k-the-underlying-category-of-btop-k. -/
def bTopOne : BTop 1 := BTop.star

/-- The endomorphisms of the object `ℝ²` of `BTop(2)` are the open embeddings `ℝ² → ℝ²`.
Catalogue: qt-not-btop-k-the-underlying-category-of-btop-k. -/
theorem bTopTwo_hom :
    (bTopTwo ⟶ bTopTwo) = {f : C(Fin 2 → ℝ, Fin 2 → ℝ) // Topology.IsOpenEmbedding f} :=
  rfl

/-- At rank 2: the point reflection `x ↦ -x` of `ℝ²` is an endomorphism of `bTopTwo`
that is not a translation (it fixes `0` and sends `1` to `-1`), so `Emb(ℝ², ℝ²)` is larger than
the translation group of `bTop_translation`. Catches a hom monoid of translations only.
Catalogue: qt-not-btop-k-the-underlying-category-of-btop-k. -/
theorem bTopTwo_neg :
    ∃ f : bTopTwo ⟶ bTopTwo, (∀ x, f.1 x = -x) ∧ f.1 0 = 0 ∧ f.1 1 0 = -1 :=
  ⟨⟨⟨fun x => -x, continuous_neg⟩, (Homeomorph.neg (Fin 2 → ℝ)).isOpenEmbedding⟩,
    fun _ => rfl, by simp, by simp⟩

/-- Agreement: `SemiSimplicialObject C` is the category of functors `Δ_sᵒᵖ ⥤ C`, and the
morphisms `[m] → [n]` of `Δ_s` are exactly the strictly increasing maps `Fin (m+1) → Fin (n+1)`
(Lurie's `Δ₀`: injective order-preserving maps). Catches a semisimplex category with all
order-preserving maps.
Catalogue: qt-def-semisimplicial-object. -/
theorem semiSimplicialObject_agreement (C : Type u) [Category.{v} C] :
    SemiSimplicialObject C = (SemiSimplexCategoryᵒᵖ ⥤ C) ∧
      ∀ m n : ℕ, Nonempty ((⦋m⦌ₛ ⟶ ⦋n⦌ₛ) ≃ {f : Fin (m + 1) → Fin (n + 1) // StrictMono f}) :=
  ⟨rfl, fun _ _ => ⟨{
    toFun := fun f => ⟨SemiSimplexCategory.homEquiv f, (SemiSimplexCategory.homEquiv f).strictMono⟩
    invFun := fun f => SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono f.1 f.2)
    left_inv := fun f => SemiSimplexCategory.homEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      exact RelEmbedding.ext fun _ => rfl)
    right_inv := fun f => Subtype.ext (by simp only [Equiv.apply_symm_apply]; rfl) }⟩⟩

/-- The comparison map lands in the homotopy pullback through the constant path at the gluing
vertex `m` of the first block. Catches a strict pullback `X_m ×_{X₀} X_n` (a strict, not homotopy,
pullback square), which has no path coordinate.
Catalogue: qt-def-semi-segal-space. -/
theorem semiSegalMap_path (X : SemiSimplicialObject TopCat.{u}) (m n : ℕ)
    (x : X.obj (op ⦋m + n⦌ₛ)) (t : unitInterval) :
    (X.semiSegalMap m n x).1.1 t =
      X.map (SemiSimplicialObject.blockInclusion m 0 m (by omega)).op
        (X.semiSegalMap m n x).1.2.1 :=
  rfl

/-- Non-instance (direction), stated on Mathlib's vertices of `Δ[1]`: vertex `1` is not
simplicially homotopic to vertex `0` (`Δ[1]` has no edge `1 → 0`). Catches the reversed relation
`Homotopy g f`.
Catalogue: qt-def-simplicial-homotopy-2. -/
theorem not_simpliciallyHomotopic_const_one_zero :
    ¬ SimplicialObject.SimpliciallyHomotopic
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{0}) ⟶ Δ[1])
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) :=
  not_simpliciallyHomotopic_vtx_one_zero

/-- For `I = {0 < 1 < 2 < 3 < 4}`, `v = (3, 2, 1)` and `σ = (0 1 2)`, vertex `1` of
`τ_{I,σ}` contains `v (σ 0) = 2` and the endpoint `4`. Catches the inverse permutation (vertex `1`
would be `{0, 1, 4}`).
Catalogue: qt-not-cordier-s-simplicial-thickening-c. -/
theorem chainSimplex_rotate_mem :
    (2 : ℕ) ∈ ((SimplicialThickening.chainSimplex (J := ℕ) (i := 0) (j := 4) (by decide)
      ![3, 2, 1] (by decide) (finRotate 3)).obj 1).I ∧
    (4 : ℕ) ∈ ((SimplicialThickening.chainSimplex (J := ℕ) (i := 0) (j := 4) (by decide)
      ![3, 2, 1] (by decide) (finRotate 3)).obj 1).I := by
  simp [SimplicialThickening.chainSimplex]

/-- For `n = 1`, `i = 0`, some path of `C[Δ²]` from `0` to `2` (the full path `{0, 1, 2}`)
has `φ₀ = 1`. Catches `φ_i` taking the least element of a path (always `i`).
Catalogue: qt-not-the-simplicial-category-gluing-functor-m-and-the-maps-i. -/
theorem exists_gluingVertexFunctor_obj_eq_one :
    ∃ S : SimplicialThickening.Path (ULift.up (0 : Fin 2).castSucc : ULift.{0} (Fin 3))
      (ULift.up (Fin.last 2)), (SimplicialThickening.gluingVertexFunctor 1 0).obj S = 1 :=
  ⟨fullPath 1 0, gluingVertexFunctor_fullPath.{0} 1 0⟩

/-- Composition in the topological category `BTop(1)` is composition of embeddings, the
second after the first: translation by `1` followed by `x ↦ -x` sends `0` to `-1`. Catches the
opposite composition order (`x ↦ -x + 1`, sending `0` to `1`).
Catalogue: qt-not-btop-k-the-underlying-category-of-btop-k. -/
theorem bTop_eComp_translate_neg :
    (EnrichedCategory.comp (V := TopCat.{0}) (self := BTop.instEnrichedCategory 1) BTop.star
      BTop.star BTop.star
      (⟨⟨⟨fun x => x + 1, by fun_prop⟩, (Homeomorph.addRight (1 : Fin 1 → ℝ)).isOpenEmbedding⟩,
        ⟨⟨fun x => -x, continuous_neg⟩, (Homeomorph.neg (Fin 1 → ℝ)).isOpenEmbedding⟩⟩ :
        MonoidalCategoryStruct.tensorObj (BTop.embeddings 1) (BTop.embeddings 1))).1 0 0 = -1 := by
  show (-((0 : Fin 1 → ℝ) + 1)) 0 = -1
  norm_num

end SemiSegalSanity

attribute [local simp] CategoryTheory.SimplicialThickening.chainSimplex
