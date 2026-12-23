import Canon.AlgebraicTopology.KTheory.StableCategory.Exact.Infinity
import Canon.Models.ChaoticNerve.Cocones
import Canon.Models.ChaoticNerve.NerveTriangle

universe w u

namespace SSet

namespace CatExInfinitySanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable def nerveVertex {C : Type u} [Category.{w} C] [SimplicialCategory C] (X : C) :
    SimplicialNerve C _⦋0⦌ where
  obj _ := X
  map _ _ := toUnit _ ≫ eId SSet X
  map_id _ := by rw [← Category.assoc, toUnit_unique (eId SSet _ ≫ toUnit _) (𝟙 _),
    Category.id_comp]
  map_comp _ _ _ := by
    have h₁ : eId SSet X ▷ (X ⟶[SSet] X) ≫ eComp SSet X X X = (λ_ _).hom := by
      have h := e_id_comp SSet X X
      rw [Iso.inv_comp_eq, Category.comp_id] at h
      exact h
    have h₂ : (eId SSet X ⊗ₘ eId SSet X) ≫ eComp SSet X X X = (λ_ _).hom ≫ eId SSet X := by
      rw [tensorHom_def', Category.assoc, h₁, leftUnitor_naturality]
    rw [← tensorHom_comp_tensorHom, Category.assoc, h₂, ← Category.assoc, ← Category.assoc]
    congr 1

theorem exists_vertex_catExInfinity {κ : Cardinal.{w}} (X : CatEx.{w, u} κ) :
    ∃ σ : (CatExInfinity.{w, u} κ) _⦋0⦌, σ.obj ⟨⟨0⟩⟩ = X :=
  ⟨nerveVertex (C := CatEx.KanCore.{w, u} κ) X, rfl⟩

theorem mem_homCore_vertex_iff {κ : Cardinal.{w}} {X Y : CatEx.{w, u} κ}
    (x : (CatEx.kanHom X Y) _⦋0⦌) :
    x ∈ (CatEx.homCore X Y).obj (op ⦋0⦌) ↔
      PreservesCardinalSmallColimits κ (CatEx.vertexHom x) := by
  constructor
  · intro h
    have h' := h (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h'
  · intro h v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, Functor.map_id_apply]

theorem homCore_zero {X Y : CatEx.{w, u} (0 : Cardinal.{w})} : CatEx.homCore X Y = ⊤ :=
  le_antisymm le_top (fun _ _ _ _ _ _ _ hK _ => absurd hK (by simp))

theorem vertexHom_homEquiv {κ : Cardinal.{w}} {X Y : CatEx.KanCore.{w, u} κ} (φ : X ⟶ Y) :
    CatEx.vertexHom (X := X) (Y := Y)
      ((eHomEquiv SSet φ ≫ Subcomplex.ι _).app _ PUnit.unit) = φ.hom.hom :=
  CatEx.vertexHom_eHomEquiv (X := X) (Y := Y) (CatEx.qmap φ)

theorem catExInfinity_eq_simplicialNerve (κ : Cardinal.{w}) :
    CatExInfinity.{w, u} κ = SimplicialNerve (CatEx.KanCore.{w, u} κ) := rfl

theorem kanHom_eq {κ : Cardinal.{w}} (X Y : CatEx.{w, u} κ) :
    CatEx.kanHom X Y =
      EnrichedCategory.Hom (V := SSet.{u}) (C := QCat.KanCore.{u}) X.toQCat Y.toQCat := rfl

section ChaoticRow

open MonoidalClosed SimplicialCategory ChaoticNerve ChaoticNerve.NerveTriangle

def boolObj : CatEx.KanCore.{0, 0} Cardinal.aleph0 :=
  ⟨⟨chaotic (ULift.{0} Bool), ⟨isStableCategory_chaotic' (ULift.up true), fun _ => inferInstance,
    fun _ p _ =>
      let ⟨c, _⟩ := h_coconeApex.{0} p (isChaotic_chaotic _) (pt (ULift.up true))
      ⟨c, h_coconeInitial.{0} p (isChaotic_chaotic _) c⟩⟩⟩⟩

def unitObj : CatEx.KanCore.{0, 0} Cardinal.aleph0 :=
  ⟨⟨chaotic PUnit.{1}, ⟨isStableCategory_chaotic' PUnit.unit, fun _ => inferInstance,
    fun _ p _ =>
      let ⟨c, _⟩ := h_coconeApex.{0} p (isChaotic_chaotic _) (pt PUnit.unit)
      ⟨c, h_coconeInitial.{0} p (isChaotic_chaotic _) c⟩⟩⟩⟩

def constHom (b : Bool) : unitObj ⟶ boolObj :=
  ⟨ObjectProperty.homMk (constMap b), fun _ p c _ _ =>
    h_maps.{0} (constMap b) p c (isChaotic_chaotic _)⟩

noncomputable def constVertex (b : Bool) :
    (EnrichedCategory.Hom (V := SSet.{0}) unitObj boolObj) _⦋0⦌ :=
  (eHomEquiv SSet (constHom b)).app _ PUnit.unit

noncomputable def constEdge :(EnrichedCategory.Hom (V := SSet.{0}) unitObj boolObj) _⦋1⦌ :=
  ⟨⟨ihomEdge (A := chaotic PUnit.{1}) (S := ULift.{0} Bool) (constVertex false).1.1
      (constVertex true).1.1,
    mem_coherentCore (show IsChaotic (sHom (C := QCat.{0}) (CatEx.toQCat unitObj)
      (CatEx.toQCat boolObj)) from h_ihom _ _ (isChaotic_chaotic _)) _⟩,
    fun _ _ p c _ _ => h_maps.{0} _ p c (isChaotic_chaotic _)⟩

noncomputable def constFunctorEdge (b : Bool) : (CatExInfinity.{0, 0} Cardinal.aleph0) _⦋1⦌ :=
  nerveEdge (constHom b)

theorem constEdge_δ_one :
    (EnrichedCategory.Hom (V := SSet.{0}) unitObj boolObj).δ 1 constEdge = constVertex false :=
  Subtype.ext (Subtype.ext (ihomEdge_δ_one _ _))

theorem constEdge_δ_zero :
    (EnrichedCategory.Hom (V := SSet.{0}) unitObj boolObj).δ 0 constEdge = constVertex true :=
  Subtype.ext (Subtype.ext (ihomEdge_δ_zero _ _))

noncomputable def constTriangle :(CatExInfinity.{0, 0} Cardinal.aleph0) _⦋2⦌ :=
  nerveTriangle (constHom true) (constHom false) constEdge constEdge_δ_one constEdge_δ_zero

noncomputable def flatTriangle :(CatExInfinity.{0, 0} Cardinal.aleph0) _⦋2⦌ :=
  nerveTriangle (constHom true) (constHom true)
    ((EnrichedCategory.Hom (V := SSet.{0}) unitObj boolObj).σ 0 (constVertex true))
    (SSet.δ_comp_σ_succ_apply 0 _) (SSet.δ_comp_σ_self_apply 0 _)

theorem constHom_ne : constHom false ≠ constHom true :=
  fun h => constMap_ne (congrArg (fun φ => φ.1.hom) h)

theorem constVertex_ne : constVertex false ≠ constVertex true :=
  fun h => constHom_ne ((eHomEquiv SSet).injective ((SSet.unitHomEquiv _).injective h))

theorem row_edge :
    constHom false ≠ constHom true ∧ constVertex false ≠ constVertex true ∧
      (EnrichedCategory.Hom (V := SSet.{0}) unitObj boolObj).δ 1 constEdge = constVertex false ∧
      (EnrichedCategory.Hom (V := SSet.{0}) unitObj boolObj).δ 0 constEdge = constVertex true :=
  ⟨constHom_ne, constVertex_ne, constEdge_δ_one, constEdge_δ_zero⟩

theorem row_nerve :
    (CatExInfinity.{0, 0} Cardinal.aleph0).δ 2 constTriangle = constFunctorEdge true ∧
      (CatExInfinity.{0, 0} Cardinal.aleph0).δ 1 constTriangle = constFunctorEdge false ∧
      constFunctorEdge false ≠ constFunctorEdge true :=
  ⟨nerveTriangle_δ_two _ _ _ _ _, nerveTriangle_δ_one _ _ _ _ _,
    fun h => constHom_ne (nerveEdge_injective h)⟩

theorem row_head :
    ∃ σ τ : (CatExInfinity.{0, 0} Cardinal.aleph0) _⦋2⦌,
      (CatExInfinity.{0, 0} Cardinal.aleph0).δ 0 σ =
          (CatExInfinity.{0, 0} Cardinal.aleph0).δ 0 τ ∧
        (CatExInfinity.{0, 0} Cardinal.aleph0).δ 2 σ =
          (CatExInfinity.{0, 0} Cardinal.aleph0).δ 2 τ ∧
        (CatExInfinity.{0, 0} Cardinal.aleph0).δ 1 σ ≠
          (CatExInfinity.{0, 0} Cardinal.aleph0).δ 1 τ := by
  have e0 : (CatExInfinity.{0, 0} Cardinal.aleph0).δ 0 constTriangle = nerveEdge (𝟙 boolObj) :=
    nerveTriangle_δ_zero _ _ _ _ _
  have e0' : (CatExInfinity.{0, 0} Cardinal.aleph0).δ 0 flatTriangle = nerveEdge (𝟙 boolObj) :=
    nerveTriangle_δ_zero _ _ _ _ _
  have e2' : (CatExInfinity.{0, 0} Cardinal.aleph0).δ 2 flatTriangle = constFunctorEdge true :=
    nerveTriangle_δ_two _ _ _ _ _
  have e1' : (CatExInfinity.{0, 0} Cardinal.aleph0).δ 1 flatTriangle = constFunctorEdge true :=
    nerveTriangle_δ_one _ _ _ _ _
  exact ⟨constTriangle, flatTriangle, e0.trans e0'.symm, row_nerve.1.trans e2'.symm,
    fun h => row_nerve.2.2 ((row_nerve.2.1.symm.trans h).trans e1')⟩

end ChaoticRow

end CatExInfinitySanity

end SSet
