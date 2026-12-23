import Canon.AlgebraicTopology.Spectrum.Symmetric.Enriched.Basic
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory HomotopicalAlgebra

namespace Pointed.Sanity

/-- In `X ∧ Y` both halves of the wedge are collapsed: `[x, ∗] = ∗` and `[∗, y] = ∗`.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
theorem smash_wedge_eq_point (X Y : Pointed.{u}) (x : X) (y : Y) :
    (Quotient.mk (smashSetoid X Y) (x, Y.point) : smash X Y) = (smash X Y).point ∧
      (Quotient.mk (smashSetoid X Y) (X.point, y) : smash X Y) = (smash X Y).point :=
  ⟨Quotient.sound (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩),
    Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)⟩

/-- `X₊ ∧ Y₊ ≅ (X × Y)₊`: the map `(X × Y)₊ → X₊ ∧ Y₊`, `(a, b) ↦ [a, b]`, `∗ ↦ ∗`, is bijective.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
theorem smash_typeToPointed_bijective (X Y : Type u) :
    Function.Bijective fun p : Option (X × Y) =>
      p.elim (smash (typeToPointed.obj X) (typeToPointed.obj Y)).point
        fun ab => Quotient.mk _ (some ab.1, some ab.2) := by
  have key : ∀ (a : X) (b : Y) q, Quotient.mk (smashSetoid (typeToPointed.obj X)
      (typeToPointed.obj Y)) (some a, some b) = Quotient.mk _ q → (some a, some b) = q := by
    intro a b q h
    rcases Quotient.exact h with h | ⟨h, -⟩
    · exact h
    · rcases h with h | h <;> cases h
  constructor
  · rintro (_ | ⟨a, b⟩) (_ | ⟨a', b'⟩) h
    · rfl
    · exact absurd (key a' b' _ h.symm) fun e => Option.some_ne_none _ (congrArg Prod.fst e)
    · exact absurd (key a b _ h) fun e => Option.some_ne_none _ (congrArg Prod.fst e)
    · have e := key a b _ h
      exact congrArg some (Prod.ext (Option.some.inj (congrArg Prod.fst e))
        (Option.some.inj (congrArg Prod.snd e)))
  · intro z
    obtain ⟨⟨_ | a, _ | b⟩⟩ := z
    · exact ⟨none, rfl⟩
    · exact ⟨none, Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)⟩
    · exact ⟨none, Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)⟩
    · exact ⟨some (a, b), rfl⟩

/-- The associator of `(Set_*, ∧, S⁰)` is `[[x, y], z] ↦ [x, [y, z]]`.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
theorem associator_hom_apply (X Y Z : Pointed.{u}) (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).hom.toFun (smashMk (smashMk x y) z) = smashMk x (smashMk y z) :=
  rfl

/-- The symmetry of `(Set_*, ∧, S⁰)` is the twist `[x, y] ↦ [y, x]`.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
theorem braiding_hom_apply (X Y : Pointed.{u}) (x : X) (y : Y) :
    (β_ X Y).hom.toFun (smashMk x y) = smashMk y x :=
  rfl

/-- The unit is `S⁰ = {∗, 1}` and the left unitor is `[1, x] ↦ x`, `[∗, x] ↦ ∗`.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
theorem leftUnitor_hom_apply (X : Pointed.{u}) (x : X) :
    (λ_ X).hom.toFun (smashMk (some PUnit.unit) x) = x ∧
      (λ_ X).hom.toFun (smashMk (𝟙_ Pointed.{u}).point x) = X.point :=
  ⟨rfl, rfl⟩

end Pointed.Sanity

namespace CategoryTheory.SimplicialCategory.Sanity

/-- A pointed simplicial category is pointed: its initial and terminal objects are isomorphic.
Catalogue: ht-def-pointed-simplicial-category. -/
theorem initial_iso_terminal (C : Type u) [Category.{v} C] [SimplicialCategory C]
    [PointedSimplicialCategory C] : Nonempty (⊥_ C ≅ ⊤_ C) :=
  ⟨HasZeroObject.zeroIsoInitial.symm ≪≫ HasZeroObject.zeroIsoTerminal⟩

/-- Every object of a pointed simplicial category has a cylinder `Δ[1] ⊗ X` (a tensor by `Δ[1]`).
Catalogue: ht-def-pointed-simplicial-category. -/
theorem nonempty_cylinder (C : Type u) [Category.{v} C] [SimplicialCategory C]
    [PointedSimplicialCategory C] (X : C) : Nonempty (EnrichedTensor SSet.{v} Δ[1] X) :=
  EnrichedCategory.Tensored.nonempty_tensor _ _

/-- Unbased simplicial sets are simplicial but not a pointed simplicial category: a zero object
would give a map from the one-point simplicial set to the empty one.
Catalogue: ht-def-pointed-simplicial-category. -/
theorem not_pointedSimplicialCategory_sSet : ¬ PointedSimplicialCategory SSet.{0} := by
  intro h
  have : HasZeroObject SSet.{0} := PointedSimplicialCategory.toHasZeroObject
  let f : (Functor.const SimplexCategoryᵒᵖ).obj PUnit ⟶
      ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty : SSet.{0}) :=
    (isZero_zero SSet).from_ _ ≫ (isZero_zero SSet).to_ _
  exact (f.app (op ⦋0⦌) PUnit.unit).elim

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasZeroMorphisms C]

/-- `σ¹ = σ`: the iterated structure map with one sphere coordinate is `σₙ` itself.
Catalogue: ht-def-symmetric-spectrum-2. -/
theorem iterStructureMap_one (X : SymmetricSpectrum C) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (t : Fin 1 → (Δ[1] : SSet.{v}).obj k) :
    iterStructureMap X.σ n k 1 t = levelHom ((X.σ n).app k (t 0)) :=
  Category.id_comp _

/-- Both vertices of `σₙ : Δ[1] ⟶ C(Xₙ, Xₙ₊₁)` are the zero map: `σₙ` is based on `Δ[1]/∂Δ[1]`.
Catalogue: ht-def-symmetric-spectrum-2. -/
theorem σ_app_vertex (X : SymmetricSpectrum C) (n : ℕ) (x : (Δ[1] : SSet.{v}) _⦋0⦌) :
    levelHom (C := C) ((X.σ n).app (op ⦋0⦌) x) = (toLevel C (op ⦋0⦌)).map 0 := by
  have hx : x ∈ (SSet.boundary.{v} 1).obj (op ⦋0⦌) := by
    rw [SSet.boundary_obj_eq_univ 0 1]; exact Set.mem_univ x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.σ_boundary n) (op ⦋0⦌)) ⟨x, hx⟩

/-- `σᵐ : X₀ ∧ Sᵐ → Xₘ` is `Σₘ`-equivariant: permuting the sphere coordinates by `τ` is acting
by `τ` (as `1 + τ ∈ Σ₀₊ₘ`) on `Xₘ`, a left action.
Catalogue: ht-def-symmetric-spectrum-2. -/
theorem iterStructureMap_zero_perm (X : SymmetricSpectrum C) (m : ℕ) (τ : Equiv.Perm (Fin m))
    (k : SimplexCategoryᵒᵖ) (t : Fin m → (Δ[1] : SSet.{v}).obj k) :
    iterStructureMap X.σ 0 k m (fun i => t (τ.symm i)) = iterStructureMap X.σ 0 k m t ≫
      (toLevel C k).map (X.act (0 + m) (Equiv.Perm.blockSum 0 m (1, τ))).hom := by
  have h := X.equivariant 0 m 1 τ k t
  have h1 : (toLevel C k).map (X.act 0 1).hom = 𝟙 _ := by
    rw [map_one]; exact (toLevel C k).map_id _
  rw [h1] at h
  exact (Category.id_comp _).symm.trans h

/-- Level cofibrations compose whenever the cofibrations of `C` do (e.g. in a model category).
Catalogue: ht-def-level-cofibration. -/
theorem levelCofibrations_comp [CategoryWithCofibrations C]
    [(cofibrations C).IsStableUnderComposition] :
    (SymmetricSpectrum.levelCofibrations C).IsStableUnderComposition :=
  ⟨fun _ _ hf hg n => (cofibrations C).comp_mem _ _ (hf n) (hg n)⟩

/-- Identities are level cofibrations whenever identities of `C` are cofibrations.
Catalogue: ht-def-level-cofibration. -/
theorem levelCofibrations_id [CategoryWithCofibrations C] [(cofibrations C).ContainsIdentities]
    (X : SymmetricSpectrum C) : SymmetricSpectrum.levelCofibrations C (𝟙 X) :=
  fun _ => (cofibrations C).id_mem _

/-- Every morphism `f : X ⟶ Y` of symmetric spectra is a vertex of `map_C(X, Y)`.
Catalogue: ht-con-mapping-spectrum-mapping-space-of-spectra. -/
theorem mappingSpace_vertex_of_hom {X Y : SymmetricSpectrum C} (f : X ⟶ Y) :
    ∃ w : SymmetricSpectrum.mappingSpace X Y _⦋0⦌,
      ∀ n, Subtype.val w n = (toLevel C (op ⦋0⦌)).map (SymmetricSpectrum.Hom.app f n) := by
  have hd : ∀ {j : SimplexCategoryᵒᵖ} (θ : op ⦋0⦌ ⟶ j) {a b : C} (g : a ⟶ b),
      (levelMap C θ).map ((toLevel C (op ⦋0⦌)).map g) = (toLevel C j).map g :=
    fun θ _ _ g => (NatTrans.naturality_apply (eHomEquiv SSet.{v} g) θ PUnit.unit).symm
  refine ⟨Subtype.mk (fun n => (toLevel C _).map (SymmetricSpectrum.Hom.app f n))
    ⟨fun n γ => ?_, fun n j θ t => ?_⟩, fun _ => rfl⟩
  · exact ((toLevel C _).map_comp _ _).symm.trans (((toLevel C _).congr_map
      (SymmetricSpectrum.Hom.act f n γ)).trans ((toLevel C _).map_comp _ _))
  · refine (congrArg (fun q : Quiver.Hom (V := EnrichedLevel C j) (X.X (n + 1)) (Y.X (n + 1)) =>
      levelHom (C := C) ((X.σ n).app j t) ≫ q) (hd θ _)).trans (Eq.trans ?_ (congrArg
        (fun q : Quiver.Hom (V := EnrichedLevel C j) (X.X n) (Y.X n) =>
          q ≫ levelHom (C := C) ((Y.σ n).app j t)) (hd θ _)).symm)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (SymmetricSpectrum.Hom.σ f n) j) t

/-- Every vertex of `map_C(X, Y)` is a morphism `X ⟶ Y`; with the previous check,
`map_C(X, Y)₀ = SpC(X, Y)`.
Catalogue: ht-con-mapping-spectrum-mapping-space-of-spectra. -/
theorem mappingSpace_hom_of_vertex {X Y : SymmetricSpectrum C}
    (w : SymmetricSpectrum.mappingSpace X Y _⦋0⦌) :
    ∃ f : X ⟶ Y,
      ∀ n, (toLevel C (op ⦋0⦌)).map (SymmetricSpectrum.Hom.app f n) = Subtype.val w n := by
  obtain ⟨w, hw₁, hw₂⟩ := w
  have hd : ∀ {j : SimplexCategoryᵒᵖ} (θ : op ⦋0⦌ ⟶ j) {a b : C} (g : a ⟶ b),
      (levelMap C θ).map ((toLevel C (op ⦋0⦌)).map g) = (toLevel C j).map g :=
    fun θ _ _ g => (NatTrans.naturality_apply (eHomEquiv SSet.{v} g) θ PUnit.unit).symm
  have hinj : ∀ {a b : C} (p q : a ⟶ b),
      (toLevel C (op ⦋0⦌)).map p = (toLevel C (op ⦋0⦌)).map q → p = q :=
    fun p q h => (homEquiv' _ _).injective h
  let g : ∀ n, X.X n ⟶ Y.X n := fun n => (homEquiv' _ _).symm (w n)
  have hg : ∀ n, (toLevel C (op ⦋0⦌)).map (g n) = w n :=
    fun n => (homEquiv' _ _).apply_symm_apply (w n)
  refine ⟨⟨g, fun n γ => hinj _ _ ?_, fun n => ?_⟩, hg⟩
  · rw [(toLevel C _).map_comp, (toLevel C _).map_comp, hg]
    exact hw₁ n γ
  · ext j t
    let θ : op ⦋0⦌ ⟶ j := (SimplexCategory.const j.unop ⦋0⦌ 0).op
    have h := hw₂ n j θ t
    rw [← hg, ← hg] at h
    exact ((congrArg (fun q : Quiver.Hom (V := EnrichedLevel C j) (X.X (n + 1)) (Y.X (n + 1)) =>
      levelHom (C := C) ((X.σ n).app j t) ≫ q) (hd θ (g (n + 1)))).symm.trans h).trans
        (congrArg (fun q : Quiver.Hom (V := EnrichedLevel C j) (X.X n) (Y.X n) =>
          q ≫ levelHom (C := C) ((Y.σ n).app j t)) (hd θ (g n)))

/-- In a pointed simplicial category the zero family `(0 : Xₙ → Yₙ)ₙ` is a `k`-simplex of
`map_C(X, Y)` for every `k`: it is the basepoint of the based mapping space.
Catalogue: ht-con-mapping-spectrum-mapping-space-of-spectra. -/
theorem mappingSpace_zero [PointedSimplicialCategory C] (X Y : SymmetricSpectrum C)
    (k : SimplexCategoryᵒᵖ) :
    ∃ w : (SymmetricSpectrum.mappingSpace X Y).obj k, ∀ n, w.1 n = (toLevel C k).map 0 ∧
      (SymmetricSpectrum.basedMappingSpace X Y).hom.app k PUnit.unit = w :=
  ⟨(SymmetricSpectrum.mappingSpacePoint X Y).app k PUnit.unit, fun _ => ⟨rfl, rfl⟩⟩

/-- On vertices, composition of mapping spaces is composition in `SpC`: the vertices of
`f : X ⟶ Y` and `g : Y ⟶ Z` (as in `mappingSpace_vertex_of_hom`) compose to the vertex of
`f ≫ g`, and the identity vertex of `map_C(X, X)` is the vertex of `𝟙 X`.
Catalogue: ht-con-mapping-spectrum-mapping-space-of-spectra. -/
theorem mappingSpaceComp_vertex {X Y Z : SymmetricSpectrum C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (wf : SymmetricSpectrum.mappingSpace X Y _⦋0⦌) (wg : SymmetricSpectrum.mappingSpace Y Z _⦋0⦌)
    (hf : ∀ n, wf.1 n = (toLevel C (op ⦋0⦌)).map (SymmetricSpectrum.Hom.app f n))
    (hg : ∀ n, wg.1 n = (toLevel C (op ⦋0⦌)).map (SymmetricSpectrum.Hom.app g n)) (n : ℕ) :
    ((SymmetricSpectrum.mappingSpaceComp X Y Z).app (op ⦋0⦌) ⟨wg, wf⟩).1 n =
        (toLevel C (op ⦋0⦌)).map (SymmetricSpectrum.Hom.app (f ≫ g) n) ∧
      ((SymmetricSpectrum.mappingSpaceId X).app (op ⦋0⦌) PUnit.unit).1 n =
        (toLevel C (op ⦋0⦌)).map (SymmetricSpectrum.Hom.app (𝟙 X) n) :=
  ⟨(congrArg₂ (CategoryStruct.comp (obj := EnrichedLevel C (op ⦋0⦌))) (hf n) (hg n)).trans
      ((toLevel C (op ⦋0⦌)).map_comp _ _).symm,
    ((toLevel C (op ⦋0⦌)).map_id _).symm⟩

/-- Composition of mapping spaces is associative and unital on `k`-simplices, for every `k`:
`h ∘ (g ∘ f) = (h ∘ g) ∘ f`, `1 ∘ f = f` and `f ∘ 1 = f`.
Catalogue: ht-con-mapping-spectrum-mapping-space-of-spectra. -/
theorem mappingSpaceComp_assoc_id {W X Y Z : SymmetricSpectrum C} (k : SimplexCategoryᵒᵖ)
    (f : (SymmetricSpectrum.mappingSpace W X).obj k)
    (g : (SymmetricSpectrum.mappingSpace X Y).obj k)
    (h : (SymmetricSpectrum.mappingSpace Y Z).obj k) :
    (SymmetricSpectrum.mappingSpaceComp W Y Z).app k
        ⟨h, (SymmetricSpectrum.mappingSpaceComp W X Y).app k ⟨g, f⟩⟩ =
      (SymmetricSpectrum.mappingSpaceComp W X Z).app k
        ⟨(SymmetricSpectrum.mappingSpaceComp X Y Z).app k ⟨h, g⟩, f⟩ ∧
    (SymmetricSpectrum.mappingSpaceComp W X X).app k
        ⟨(SymmetricSpectrum.mappingSpaceId X).app k PUnit.unit, f⟩ = f ∧
    (SymmetricSpectrum.mappingSpaceComp W W X).app k
        ⟨f, (SymmetricSpectrum.mappingSpaceId W).app k PUnit.unit⟩ = f :=
  ⟨Subtype.ext (funext fun _ => Category.assoc (obj := EnrichedLevel C k) _ _ _),
    Subtype.ext (funext fun _ => Category.comp_id (obj := EnrichedLevel C k) _),
    Subtype.ext (funext fun _ => Category.id_comp (obj := EnrichedLevel C k) _)⟩

section PointedComp

open ZeroObject

variable [PointedSimplicialCategory C]

theorem level_subsingleton_of_ihom {S : SSet.{v}} {k : SimplexCategoryᵒᵖ}
    (h : Subsingleton (𝟙_ SSet.{v} ⟶ (ihom (SSet.stdSimplex.obj k.unop)).obj S)) :
    Subsingleton (S.obj k) :=
  ((SSet.yonedaEquiv.symm.trans ((ρ_ _).homCongr (Iso.refl S)).symm).trans
    ((ihom.adjunction (SSet.stdSimplex.obj k.unop)).homEquiv _ _)).subsingleton

omit [HasZeroMorphisms C] in
/-- `C(X, 0)_k` is a point (by the tensor `Δ[k] ⊗ X`). -/
theorem level_hom_to_zero_subsingleton (X : C) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((X ⟶[SSet.{v}] (0 : C)).obj k) := by
  obtain ⟨T⟩ := EnrichedCategory.Tensored.nonempty_tensor (V := SSet.{v})
    (SSet.stdSimplex.obj k.unop) X
  have : Subsingleton (T.obj ⟶ (0 : C)) := ⟨fun _ _ => (isZero_zero C).eq_of_tgt _ _⟩
  exact level_subsingleton_of_ihom
    ((Iso.refl _).homCongr (T.homIso 0) |>.symm.trans (eHomEquiv SSet.{v}).symm).subsingleton

omit [HasZeroMorphisms C] in
/-- `C(0, Y)_k` is a point (by the cotensor `Y^{Δ[k]}`). -/
theorem level_hom_from_zero_subsingleton (Y : C) (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((0 : C) ⟶[SSet.{v}] Y).obj k) := by
  obtain ⟨P⟩ := EnrichedCategory.Cotensored.nonempty_cotensor (V := SSet.{v})
    (SSet.stdSimplex.obj k.unop) Y
  have : Subsingleton ((0 : C) ⟶ P.obj) := ⟨fun _ _ => (isZero_zero C).eq_of_src _ _⟩
  exact level_subsingleton_of_ihom
    ((Iso.refl _).homCongr (P.homIso 0) |>.symm.trans (eHomEquiv SSet.{v}).symm).subsingleton

/-- `f ≫ 0 = 0` in every `C_k`. -/
theorem level_comp_zero {X Y W : C} {k : SimplexCategoryᵒᵖ}
    (f : Quiver.Hom (V := EnrichedLevel C k) X Y) :
    f ≫ (toLevel C k).map (0 : Y ⟶ W) = (toLevel C k).map (0 : X ⟶ W) := by
  have := level_hom_to_zero_subsingleton (C := C) X k
  rw [← zero_comp (X := Y) (f := (0 : (0 : C) ⟶ W)), ← zero_comp (X := X) (f := (0 : (0 : C) ⟶ W)),
    (toLevel C k).map_comp, (toLevel C k).map_comp]
  exact (Category.assoc (obj := EnrichedLevel C k) _ _ _).symm.trans
    (congrArg (· ≫ (toLevel C k).map (0 : (0 : C) ⟶ W)) (@Subsingleton.elim _ this _ _))

/-- `0 ≫ f = 0` in every `C_k`. -/
theorem level_zero_comp {X Y W : C} {k : SimplexCategoryᵒᵖ}
    (f : Quiver.Hom (V := EnrichedLevel C k) Y W) :
    (toLevel C k).map (0 : X ⟶ Y) ≫ f = (toLevel C k).map (0 : X ⟶ W) := by
  have := level_hom_from_zero_subsingleton (C := C) W k
  rw [← comp_zero (X := X) (f := (0 : X ⟶ (0 : C))), ← comp_zero (X := X) (Z := W)
    (f := (0 : X ⟶ (0 : C))), (toLevel C k).map_comp, (toLevel C k).map_comp]
  exact (Category.assoc (obj := EnrichedLevel C k) _ _ _).trans
    (congrArg ((toLevel C k).map (0 : X ⟶ (0 : C)) ≫ ·) (@Subsingleton.elim _ this _ _))

/-- In a pointed simplicial category the basepoint composes to the basepoint on either side:
`∗ ∘ f = ∗` and `g ∘ ∗ = ∗` in every simplicial degree, so composition factors through
`map_C(Y, Z) ∧ map_C(X, Y)`.
Catalogue: ht-con-mapping-spectrum-mapping-space-of-spectra. -/
theorem mappingSpaceComp_point {X Y Z : SymmetricSpectrum C} (k : SimplexCategoryᵒᵖ)
    (f : (SymmetricSpectrum.mappingSpace X Y).obj k)
    (g : (SymmetricSpectrum.mappingSpace Y Z).obj k) :
    (SymmetricSpectrum.mappingSpaceComp X Y Z).app k
        ⟨(SymmetricSpectrum.mappingSpacePoint Y Z).app k PUnit.unit, f⟩ =
      (SymmetricSpectrum.mappingSpacePoint X Z).app k PUnit.unit ∧
    (SymmetricSpectrum.mappingSpaceComp X Y Z).app k
        ⟨g, (SymmetricSpectrum.mappingSpacePoint X Y).app k PUnit.unit⟩ =
      (SymmetricSpectrum.mappingSpacePoint X Z).app k PUnit.unit :=
  ⟨Subtype.ext (funext fun _ => level_comp_zero _),
    Subtype.ext (funext fun _ => level_zero_comp _)⟩

variable (C) in
/-- The zero spectrum, `Xₙ = 0` with trivial `Σₙ`-actions and `σₙ` the constant
1-simplex at the zero map (equivariance holds as `C(0, 0)_k` is a point). -/
noncomputable def zeroSpectrum : SymmetricSpectrum C where
  X _ := 0
  act _ := 1
  σ _ := toUnit _ ≫ eHomEquiv SSet.{v} 0
  σ_boundary _ := by rw [← Category.assoc, comp_toUnit]
  equivariant _ _ _ _ k _ :=
    @Subsingleton.elim _ (level_hom_to_zero_subsingleton (C := C) (0 : C) k) _ _

omit [PointedSimplicialCategory C] in
/-- Morphisms of symmetric spectra in `C` agree when their levels do. -/
theorem hom_ext_of_app {A B : SymmetricSpectrum C} {F G : A ⟶ B}
    (h : ∀ n, SymmetricSpectrum.Hom.app F n = SymmetricSpectrum.Hom.app G n) : F = G := by
  obtain ⟨a, _, _⟩ := F
  obtain ⟨b, _, _⟩ := G
  obtain rfl : a = b := funext h
  rfl

/-- The levelwise zero map `0 ⟶ Y` out of the zero spectrum. -/
noncomputable def zeroSpectrumFrom (Y : SymmetricSpectrum C) : zeroSpectrum C ⟶ Y where
  app _ := 0
  act _ _ := (isZero_zero C).eq_of_src _ _
  σ n := by
    ext k t
    exact @Subsingleton.elim _ (level_hom_from_zero_subsingleton (C := C) (Y.X (n + 1)) k) _ _

/-- The levelwise zero map `Y ⟶ 0` into the zero spectrum. -/
noncomputable def zeroSpectrumTo (Y : SymmetricSpectrum C) : Y ⟶ zeroSpectrum C where
  app _ := 0
  act _ _ := (isZero_zero C).eq_of_tgt _ _
  σ n := by
    ext k t
    exact @Subsingleton.elim _ (level_hom_to_zero_subsingleton (C := C) (Y.X n) k) _ _

variable (C) in
/-- Degenerate case: in a pointed simplicial category with zero morphisms the zero spectrum
(`Xₙ = 0`, trivial actions, `σₙ` the constant zero 1-simplex) is a symmetric spectrum and a zero
object of `SpC`; in particular `SpC` has a zero object.
Catalogue: ht-def-symmetric-spectrum-2. -/
theorem zeroSpectrum_isZero :
    IsZero (zeroSpectrum C) ∧ HasZeroObject (SymmetricSpectrum C) := by
  have h : IsZero (zeroSpectrum C) :=
    ⟨fun Y => ⟨⟨zeroSpectrumFrom Y⟩, fun _ =>
        hom_ext_of_app fun _ => (isZero_zero C).eq_of_src _ _⟩,
      fun Y => ⟨⟨zeroSpectrumTo Y⟩, fun _ =>
        hom_ext_of_app fun _ => (isZero_zero C).eq_of_tgt _ _⟩⟩
  exact ⟨h, ⟨⟨_, h⟩⟩⟩

end PointedComp

/-- `evₘ` keeps the `Σₘ`-action: `evₘ X` is `Xₘ` with `γ` acting by `X.act m γ`, so `Gₘ` and `Fₘ`
are left adjoint to evaluation with the action (`Fₘ` forgets it afterwards).
Catalogue: ht-con-semifree-and-free-symmetric-spectra. -/
theorem ev_obj_ρ (m : ℕ) (X : SymmetricSpectrum C) (γ : Equiv.Perm (Fin m)) :
    ((SymmetricSpectrum.ev C m).obj X).ρ γ = (X.act m γ).hom :=
  rfl

end CategoryTheory.SimplicialCategory.Sanity

namespace CategoryTheory.SimplicialCategory.Sanity.BasedModel

noncomputable section

/-- Based simplicial sets `sS`, as simplicial objects in pointed sets. -/
abbrev SPt : Type 1 := SimplicialObject Pointed.{0}

/-- A class `[x, y]` with a coordinate at the basepoint is the basepoint. -/
theorem smashMk_pt {X Y : Pointed.{0}} {x : X} {y : Y} (h : x = X.point ∨ y = Y.point) :
    Pointed.smashMk x y = (Pointed.smash X Y).point :=
  Quotient.sound (Or.inr ⟨h, Or.inl rfl⟩)

/-- Zero morphisms of pointed sets, the constant maps at the basepoint. -/
instance : HasZeroMorphisms Pointed.{0} where
  zero _ Y := ⟨⟨fun _ => Y.point, rfl⟩⟩
  comp_zero _ _ := rfl
  zero_comp _ _ _ f := Pointed.Hom.ext (funext fun _ => f.map_point)

instance : HasZeroMorphisms SPt := inferInstanceAs (HasZeroMorphisms (SimplexCategoryᵒᵖ ⥤ _))

/-- Restriction in `Map(X, Y)` along `g : d ⟶ e` precomposes the index with `g`. -/
theorem functorHom_map_app {X Y : SPt} {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e)
    (χ : (EnrichedCategory.Hom (V := SSet.{0}) X Y).obj d) (e' : SimplexCategoryᵒᵖ)
    (h : e ⟶ e') :
    ((EnrichedCategory.Hom (V := SSet.{0}) X Y).map g χ).app e' h = χ.app e' (g ≫ h) :=
  rfl

/-- The `k`-simplices of `Δ[1]` off `∂Δ[1]` (the surjections `[k] → [1]`). -/
abbrev Interior (k : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{0}).obj k) : Prop :=
  t ∉ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj k

/-- The `k`-simplices of the open cube, tuples with every coordinate interior. -/
abbrev OpenCube (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type :=
  {v : Fin n → (Δ[1] : SSet.{0}).obj k // ∀ i, Interior k (v i)}

open Classical in
/-- A tuple as a simplex of `Δ[1]ⁿ/∂`: itself if it is interior, else the basepoint. -/
def normalize {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) : Option (OpenCube n k) :=
  if h : ∀ i, Interior k (v i) then Option.some ⟨v, h⟩ else none

/-- An operation on tuples, applied to `Δ[1]ⁿ/∂`. -/
def cubeLift {n n' : ℕ} {k k' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{0}).obj k) → Fin n' → (Δ[1] : SSet.{0}).obj k')
    (x : Option (OpenCube n k)) : Option (OpenCube n' k') :=
  x.bind fun v => normalize (F v.1)

/-- An interior tuple normalizes to itself. -/
theorem normalize_of {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : OpenCube n k) :
    normalize v.1 = Option.some v := by
  rw [normalize, dif_pos v.2]

/-- Lifting the identity operation is the identity. -/
theorem cubeLift_id {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : Option (OpenCube n k)) :
    cubeLift id x = x := by
  cases x with
  | none => rfl
  | some v => exact normalize_of v

/-- Lifts compose when the outer operation reflects interiority. -/
theorem cubeLift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{0}).obj k) → Fin n' → (Δ[1] : SSet.{0}).obj k')
    (G : (Fin n' → (Δ[1] : SSet.{0}).obj k') → Fin n'' → (Δ[1] : SSet.{0}).obj k'')
    (hG : ∀ v, (∀ j, Interior k'' (G v j)) → ∀ i, Interior k' (v i))
    (x : Option (OpenCube n k)) : cubeLift G (cubeLift F x) = cubeLift (G ∘ F) x := by
  cases x with
  | none => rfl
  | some v =>
    show (normalize (F v.1)).bind _ = normalize (G (F v.1))
    by_cases h : ∀ i, Interior k' (F v.1 i)
    · rw [normalize, dif_pos h]
      rfl
    · rw [normalize, dif_neg h, normalize, dif_neg fun h' => h (hG _ h')]
      rfl

/-- `∂Δ[1]` is a subcomplex, so interiority is reflected by simplicial operators. -/
theorem interior_of_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : (Δ[1] : SSet.{0}).obj k)
    (h : Interior k' ((Δ[1] : SSet.{0}).map θ t)) : Interior k t :=
  fun ht => h ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map θ ht)

/-- The based simplicial sphere `Sⁿ = Δ[1]ⁿ/∂`: interior tuples and a basepoint. -/
def sphereObj (n : ℕ) : SPt where
  obj k := ⟨Option (OpenCube n k), none⟩
  map θ := ⟨cubeLift fun v i => (Δ[1] : SSet.{0}).map θ (v i), rfl⟩
  map_id k := by
    refine Pointed.Hom.ext (funext fun x => ?_)
    change cubeLift (fun v i => (Δ[1] : SSet.{0}).map (𝟙 k) (v i)) x = x
    simp only [Functor.map_id_apply]
    exact cubeLift_id x
  map_comp f g := by
    refine Pointed.Hom.ext (funext fun x => ?_)
    change cubeLift (fun v i => (Δ[1] : SSet.{0}).map (f ≫ g) (v i)) x =
      cubeLift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
        (cubeLift (fun v i => (Δ[1] : SSet.{0}).map f (v i)) x)
    rw [cubeLift_lift _ _ fun v h i => interior_of_map g _ (h i)]
    simp only [Functor.map_comp_apply]
    rfl

/-- Permuting coordinates reflects interiority. -/
theorem interior_of_perm {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) (h : ∀ j, Interior k (v (γ.symm j))) (i : Fin n) :
    Interior k (v i) := by
  simpa only [Equiv.symm_apply_apply] using h (γ i)

/-- `γ ∈ Σₙ` acts on `Sⁿ` by permuting coordinates, `v ↦ v ∘ γ⁻¹`. -/
def sphereActHom (n : ℕ) (γ : Equiv.Perm (Fin n)) : sphereObj n ⟶ sphereObj n where
  app k := ⟨cubeLift fun v i => v (γ.symm i), rfl⟩
  naturality k k' θ := by
    refine Pointed.Hom.ext (funext fun x => ?_)
    change cubeLift (fun v i => v (γ.symm i))
        (cubeLift (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) x) =
      cubeLift (fun v i => (Δ[1] : SSet.{0}).map θ (v i)) (cubeLift (fun v i => v (γ.symm i)) x)
    exact (cubeLift_lift _ _ (interior_of_perm γ) x).trans
      (cubeLift_lift _ _ (fun v h i => interior_of_map θ _ (h i)) x).symm

/-- The coordinate action is a left action. -/
theorem sphereActHom_comp (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    sphereActHom n δ ≫ sphereActHom n γ = sphereActHom n (γ * δ) := by
  refine NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x => ?_))
  exact cubeLift_lift (fun v i => v (δ.symm i)) (fun v i => v (γ.symm i)) (interior_of_perm γ) x

/-- The identity permutation acts trivially. -/
theorem sphereActHom_one (n : ℕ) : sphereActHom n 1 = 𝟙 _ := by
  refine NatTrans.ext (funext fun k => Pointed.Hom.ext (funext fun x => ?_))
  exact cubeLift_id x

/-- The `Σₙ`-action on `Sⁿ` by automorphisms. -/
def sphereAction (n : ℕ) : Equiv.Perm (Fin n) →* Aut (sphereObj n) where
  toFun γ := { hom := sphereActHom n γ, inv := sphereActHom n γ⁻¹
               hom_inv_id := by rw [sphereActHom_comp, inv_mul_cancel, sphereActHom_one]
               inv_hom_id := by rw [sphereActHom_comp, mul_inv_cancel, sphereActHom_one] }
  map_one' := Iso.ext (sphereActHom_one n)
  map_mul' γ δ := Iso.ext (sphereActHom_comp n γ δ).symm

/-- The inverse of a block sum on the first block. -/
theorem blockSum_symm_castAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin n) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m j) =
      Fin.castAdd m (γ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]

/-- The inverse of a block sum on the second block. -/
theorem blockSum_symm_natAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n j) =
      Fin.natAdd n (τ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]

/-- Appending a coordinate reflects interiority. -/
theorem interior_of_snoc {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{0}).obj k)
    (t : (Δ[1] : SSet.{0}).obj k) (h : ∀ j, Interior k (Fin.snoc (α := fun _ => _) v t j))
    (i : Fin n) : Interior k (v i) := by
  simpa only [Fin.snoc_castSucc] using h i.castSucc

/-- Concatenation reflects interiority of the first block. -/
theorem interior_of_append {n m : ℕ} {k : SimplexCategoryᵒᵖ}
    (v : Fin n → (Δ[1] : SSet.{0}).obj k) (w : Fin m → (Δ[1] : SSet.{0}).obj k)
    (h : ∀ j, Interior k (Fin.append v w j)) (i : Fin n) : Interior k (v i) := by
  simpa only [Fin.append_left] using h (Fin.castAdd m i)

/-- `σₙ(t) : Sⁿ → Sⁿ⁺¹`, concatenation `v ↦ (v₁, …, vₙ, t)`, as a point of
`Map(Sⁿ, Sⁿ⁺¹)` for each simplex `t` of `Δ[1]`. -/
def sphereσ (n : ℕ) :
    (Δ[1] : SSet.{0}) ⟶ EnrichedCategory.Hom (V := SSet.{0}) (sphereObj n) (sphereObj (n + 1))
    where
  app k := ↾fun t =>
    { app := fun d f =>
        ⟨cubeLift fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t), rfl⟩
      naturality := by
        intro d e g f
        refine Pointed.Hom.ext (funext fun x => ?_)
        change cubeLift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map (f ≫ g) t))
            (cubeLift (fun v i => (Δ[1] : SSet.{0}).map g (v i)) x) =
          cubeLift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
            (cubeLift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t)) x)
        rw [Functor.map_comp_apply]
        have e1 := cubeLift_lift (fun v i => (Δ[1] : SSet.{0}).map g (v i))
          (fun v => Fin.snoc (α := fun _ => _) v
            ((Δ[1] : SSet.{0}).map g ((Δ[1] : SSet.{0}).map f t)))
          (interior_of_snoc (t := (Δ[1] : SSet.{0}).map g ((Δ[1] : SSet.{0}).map f t))) x
        have e2 := cubeLift_lift
          (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f t))
          (fun v i => (Δ[1] : SSet.{0}).map g (v i)) (fun v h i => interior_of_map g _ (h i)) x
        exact e1.trans (Eq.trans (congrArg (cubeLift · x) (funext fun v =>
          (Fin.comp_snoc _ v _).symm)) e2.symm) }
  naturality k l h := by
    ext t
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    change cubeLift (fun v => Fin.snoc (α := fun _ => _) v
        ((Δ[1] : SSet.{0}).map f ((Δ[1] : SSet.{0}).map h t))) x =
      cubeLift (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map (h ≫ f) t)) x
    rw [Functor.map_comp_apply]

/-- A morphism of `sS_k` read as a point of `Map(X, Y)_k`. -/
abbrev asHom {X Y : SPt} {k : SimplexCategoryᵒᵖ} (u : Quiver.Hom (V := EnrichedLevel SPt k) X Y) :
    (EnrichedCategory.Hom (V := SSet.{0}) X Y).obj k :=
  u

/-- The iterated structure map of the sphere spectrum is concatenation. -/
theorem iter_sphereσ (n : ℕ) (k : SimplexCategoryᵒᵖ) : ∀ m (w : Fin m → (Δ[1] : SSet.{0}).obj k)
    (d : SimplexCategoryᵒᵖ) (f : k ⟶ d) (x : (sphereObj n).obj d),
    (((asHom (iterStructureMap sphereσ n k m w)).app d f).toFun x) =
      cubeLift (fun v => Fin.append v fun i => (Δ[1] : SSet.{0}).map f (w i)) x := by
  intro m
  induction m with
  | zero =>
    intro w d f x
    exact ((congrArg (cubeLift · x) (funext fun v => funext fun i => Fin.append_left v _ i)).trans
      (cubeLift_id x)).symm
  | succ m ih =>
    intro w d f x
    change cubeLift (fun v => Fin.snoc (α := fun _ => _) v
      ((Δ[1] : SSet.{0}).map f (w (Fin.last m))))
        (((asHom (iterStructureMap sphereσ n k m (Fin.init w))).app d f).toFun x) = _
    rw [ih]
    have e2 := cubeLift_lift (fun v => Fin.append v fun i => (Δ[1] : SSet.{0}).map f (Fin.init w i))
      (fun v => Fin.snoc (α := fun _ => _) v ((Δ[1] : SSet.{0}).map f (w (Fin.last m))))
      (interior_of_snoc (t := (Δ[1] : SSet.{0}).map f (w (Fin.last m)))) x
    exact e2.trans (congrArg (cubeLift · x) (funext fun v =>
      (Fin.append_snoc v _ _).symm.trans
        (congrArg (Fin.append v) (Fin.snoc_init_self (α := fun _ => _)
          fun i => (Δ[1] : SSet.{0}).map f (w i)))))

/-- The sphere spectrum in `sS`, `Sⁿ = Δ[1]ⁿ/∂ = (S¹)^∧n` with `Σₙ` permuting coordinates
and `σₙ : Sⁿ ∧ S¹ → Sⁿ⁺¹` concatenation. -/
def sphereSpectrum : SymmetricSpectrum SPt where
  X := sphereObj
  act := sphereAction
  σ := sphereσ
  σ_boundary n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨t, ht⟩ => ?_)
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    cases x with
    | none => rfl
    | some v =>
      refine dif_neg fun h => ?_
      have h' := h (Fin.last n)
      simp only [Fin.snoc_last] at h'
      exact h' ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).map f ht)
  equivariant n m γ τ k w := by
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.Hom.ext (funext fun x => ?_)
    refine (iter_sphereσ n k m (fun i => w (τ.symm i)) d f
      (cubeLift (fun v i => v (γ.symm i)) x)).trans (Eq.trans ?_ (congrArg
        (cubeLift fun v i => v ((Equiv.Perm.blockSum n m (γ, τ)).symm i))
        (iter_sphereσ n k m w d f x)).symm)
    have e1 := cubeLift_lift (fun v i => v (γ.symm i))
      (fun v => Fin.append v fun j => (Δ[1] : SSet.{0}).map f (w (τ.symm j)))
      (interior_of_append (w := fun j => (Δ[1] : SSet.{0}).map f (w (τ.symm j)))) x
    have e2 := cubeLift_lift (fun v => Fin.append v fun j => (Δ[1] : SSet.{0}).map f (w j))
      (fun v i => v ((Equiv.Perm.blockSum n m (γ, τ)).symm i))
      (interior_of_perm (Equiv.Perm.blockSum n m (γ, τ))) x
    refine e1.trans (Eq.trans (congrArg (cubeLift · x) (funext fun v => funext fun i => ?_))
      e2.symm)
    let w' : Fin m → (Δ[1] : SSet.{0}).obj d := fun j => (Δ[1] : SSet.{0}).map f (w j)
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact (Fin.append_left _ _ a).trans ((congrArg (Fin.append v w')
        (blockSum_symm_castAdd γ τ a)).trans (Fin.append_left v w' _)).symm
    · exact (Fin.append_right _ _ b).trans ((congrArg (Fin.append v w')
        (blockSum_symm_natAdd γ τ b)).trans (Fin.append_right v w' _)).symm

variable (L : SPt)

/-- `L ∧ -` on mapping objects, `Map(A, B) ⟶ Map(L ∧ A, L ∧ B)`, `χ ↦ L ◁ χ`. -/
def smashLeft (A B : SPt) : EnrichedCategory.Hom (V := SSet.{0}) A B ⟶
    EnrichedCategory.Hom (V := SSet.{0}) (L ⊗ A) (L ⊗ B) where
  app k := ↾fun χ =>
    { app := fun d f => L.obj d ◁ χ.app d f
      naturality := by
        intro d e g f
        exact Pointed.smash_hom_ext fun l a => congrArg (Pointed.smashMk ((L.map g).toFun l))
          (congrArg (fun u => u.toFun a) (χ.naturality g f)) }
  naturality k l h := by
    ext χ
    apply Functor.functorHom_ext
    intro d f
    rfl

/-- `smashLeft` at level `k`. -/
abbrev smashLevel {A B : SPt} {k : SimplexCategoryᵒᵖ}
    (χ : Quiver.Hom (V := EnrichedLevel SPt k) A B) :
    Quiver.Hom (V := EnrichedLevel SPt k) (L ⊗ A : SPt) (L ⊗ B : SPt) :=
  (smashLeft L A B).app k χ

/-- `smashLevel` preserves composition. -/
theorem smashLevel_comp {A B D : SPt} {k : SimplexCategoryᵒᵖ}
    (χ : Quiver.Hom (V := EnrichedLevel SPt k) A B)
    (χ' : Quiver.Hom (V := EnrichedLevel SPt k) B D) :
    smashLevel L (χ ≫ χ') = smashLevel L χ ≫ smashLevel L χ' :=
  Functor.functorHom_ext fun d _ => MonoidalCategory.whiskerLeft_comp (L.obj d) _ _

/-- `smashLevel` preserves identities. -/
theorem smashLevel_id (A : SPt) (k : SimplexCategoryᵒᵖ) :
    smashLevel L (CategoryStruct.id (obj := EnrichedLevel SPt k) A) =
      CategoryStruct.id (obj := EnrichedLevel SPt k) (L ⊗ A : SPt) :=
  Functor.functorHom_ext fun d _ => MonoidalCategory.whiskerLeft_id (L.obj d) (A.obj d)

/-- The iterated structure maps of `L ∧ X` are `L ∧ σᵐ`. -/
theorem iter_smashLevel {X : ℕ → SPt}
    (σ : ∀ n, (Δ[1] : SSet.{0}) ⟶ EnrichedCategory.Hom (V := SSet.{0}) (X n) (X (n + 1)))
    (n : ℕ) (k : SimplexCategoryᵒᵖ) : ∀ m v,
    iterStructureMap (X := fun n => L ⊗ X n) (fun n => σ n ≫ smashLeft L _ _) n k m v =
      smashLevel L (iterStructureMap σ n k m v)
  | 0, _ => (smashLevel_id L _ k).symm
  | m + 1, v => by
    change iterStructureMap (X := fun n => L ⊗ X n) _ n k m (Fin.init v) ≫ _ =
      smashLevel L (iterStructureMap σ n k m (Fin.init v) ≫ _)
    rw [iter_smashLevel σ n k m, smashLevel_comp]
    rfl

/-- `L ∧ -` sends the zero simplex to the zero simplex. -/
theorem eHomEquiv_zero_smashLeft (A B : SPt) :
    eHomEquiv SSet.{0} (0 : A ⟶ B) ≫ smashLeft L A B = eHomEquiv SSet.{0} (0 : L ⊗ A ⟶ L ⊗ B) := by
  ext k u
  apply Functor.functorHom_ext
  intro d f
  exact Pointed.smash_hom_ext fun _ _ => smashMk_pt (Or.inr rfl)

/-- The smash `L ∧ X` of a based simplicial set and a symmetric spectrum in `sS`, levelwise
`L ∧ Xₙ` with `Σₙ` acting on `Xₙ` and structure maps `L ∧ σₙ`. -/
def smashSpectrum (X : SymmetricSpectrum SPt) : SymmetricSpectrum SPt where
  X n := L ⊗ X.X n
  act n := ((tensorLeft L).mapAut (X.X n)).comp (X.act n)
  σ n := X.σ n ≫ smashLeft L _ _
  σ_boundary n := by
    rw [← Category.assoc, X.σ_boundary n, Category.assoc, eHomEquiv_zero_smashLeft]
  equivariant n m γ τ k v := by
    rw [iter_smashLevel, iter_smashLevel]
    exact (smashLevel_comp L _ _).symm.trans ((congrArg (smashLevel L)
      (X.equivariant n m γ τ k v)).trans (smashLevel_comp L _ _))

/-- The unique `0`-cube. -/
def cube0 (k : SimplexCategoryᵒᵖ) : OpenCube 0 k := ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- Every tuple of length `0` normalizes to the `0`-cube. -/
theorem normalize_zero {k : SimplexCategoryᵒᵖ} (v : Fin 0 → (Δ[1] : SSet.{0}).obj k) :
    normalize v = some (cube0 k) := by
  rw [normalize, dif_pos fun i => i.elim0]
  exact congrArg some (Subtype.ext (funext fun i => i.elim0))

/-- The unit `L ⟶ L ∧ S⁰`, `l ↦ [l, 1]`. -/
def unitHom : L ⟶ L ⊗ sphereObj 0 where
  app d := ⟨fun l => Pointed.smashMk l (some (cube0 d)), smashMk_pt (Or.inl rfl)⟩
  naturality _ _ θ := Pointed.Hom.ext (funext fun l =>
    congrArg (Pointed.smashMk ((L.map θ).toFun l)) (normalize_zero _).symm)

/-- The inverse `L ∧ S⁰ ⟶ L` of the unit. -/
def unitInv : L ⊗ sphereObj 0 ⟶ L where
  app d := ⟨Pointed.smashLift (fun l v => v.elim (L.obj d).point fun _ => l) (L.obj d).point
    (fun v => by cases v <;> rfl) (fun _ => rfl), rfl⟩
  naturality d e θ := Pointed.smash_hom_ext fun l v => by
    cases v with
    | none => exact (L.map θ).map_point.symm
    | some w =>
      show Option.elim (normalize fun i => (Δ[1] : SSet.{0}).map θ (w.1 i)) (L.obj e).point
        (fun _ => (L.map θ).toFun l) = (L.map θ).toFun l
      rw [normalize_zero]
      rfl

/-- `L ≅ L ∧ S⁰`. -/
def unitIso : L ≅ L ⊗ sphereObj 0 where
  hom := unitHom L
  inv := unitInv L
  hom_inv_id := rfl
  inv_hom_id := by
    refine NatTrans.ext (funext fun d => Pointed.smash_hom_ext fun l v => ?_)
    cases v with
    | none =>
      exact (smashMk_pt (Or.inl rfl)).trans
        (smashMk_pt (Or.inr rfl)).symm
    | some w =>
      obtain rfl : w = cube0 d := Subtype.ext (funext fun i => Fin.elim0 i)
      rfl

section Extend

variable (X : SymmetricSpectrum SPt)

/-- `σᵐ : X₀ ∧ Sᵐ → Xₘ` on `k`-simplices, from level `0` (no `0 + m`). -/
def iter0 (k : SimplexCategoryᵒᵖ) :
    ∀ m, (Fin m → (Δ[1] : SSet.{0}).obj k) → Quiver.Hom (V := EnrichedLevel SPt k) (X.X 0) (X.X m)
  | 0, _ => 𝟙 _
  | m + 1, v => iter0 k m (Fin.init v) ≫ levelHom ((X.σ m).app k (v (Fin.last m)))

/-- Transport of `σ` along `a = b`. -/
theorem cast_σ {a b : ℕ} (h : a = b) (k : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{0}).obj k) :
    eqToHom (C := EnrichedLevel SPt k) (congrArg X.X h) ≫ levelHom ((X.σ b).app k t) =
      levelHom ((X.σ a).app k t) ≫
        eqToHom (C := EnrichedLevel SPt k) (congrArg X.X (congrArg (· + 1) h)) := by
  subst h
  exact (Category.id_comp (obj := EnrichedLevel SPt k) _).trans
    (Category.comp_id (obj := EnrichedLevel SPt k) _).symm

/-- `iterStructureMap` from level `0` is `iter0` up to `0 + m = m`. -/
theorem iter_eq_iter0 (k : SimplexCategoryᵒᵖ) : ∀ m v,
    iterStructureMap X.σ 0 k m v =
      iter0 X k m v ≫ eqToHom (C := EnrichedLevel SPt k) (congrArg X.X (Nat.zero_add m).symm)
  | 0, _ => (Category.comp_id _).symm
  | m + 1, v => by
    change iterStructureMap X.σ 0 k m (Fin.init v) ≫ _ = (iter0 X k m (Fin.init v) ≫ _) ≫ _
    rw [iter_eq_iter0 k m]
    exact (Category.assoc (obj := EnrichedLevel SPt k) _ _ _).trans
      ((congrArg (iter0 X k m (Fin.init v) ≫ ·) (cast_σ X (Nat.zero_add m).symm k _)).trans
        (Category.assoc (obj := EnrichedLevel SPt k) _ _ _).symm)

/-- Transport of the action along `a = b`. -/
theorem cast_act {a b : ℕ} (h : a = b) (γ : Equiv.Perm (Fin a)) :
    (X.act a γ).hom ≫ eqToHom (congrArg X.X h) =
      eqToHom (congrArg X.X h) ≫ (X.act b ((finCongr h).permCongr γ)).hom := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- `1 ⊕ τ ∈ Σ₀₊ₘ` is `τ` transported along `m = 0 + m`. -/
theorem blockSum_zero (m : ℕ) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.blockSum 0 m (1, τ) = (finCongr (Nat.zero_add m).symm).permCongr τ := by
  ext i
  obtain ⟨j, rfl⟩ : ∃ j, i = Fin.natAdd 0 j := ⟨i.cast (Nat.zero_add m),
    Fin.ext (by simp only [Fin.natAdd_zero, Fin.cast_cast, Fin.cast_eq_self])⟩
  have hj : (finCongr (Nat.zero_add m).symm).symm (Fin.natAdd 0 j) = j := Fin.ext (by
    simp only [finCongr_symm, Fin.natAdd_zero, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self])
  rw [Equiv.permCongr_apply, hj]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
  exact Nat.zero_add _

/-- `σᵐ` from level `0` is `Σₘ`-equivariant. -/
theorem iter0_perm (k : SimplexCategoryᵒᵖ) (m : ℕ) (τ : Equiv.Perm (Fin m))
    (v : Fin m → (Δ[1] : SSet.{0}).obj k) :
    iter0 X k m (fun i => v (τ.symm i)) = iter0 X k m v ≫ (toLevel SPt k).map (X.act m τ).hom := by
  have key : eqToHom (C := EnrichedLevel SPt k) (congrArg X.X (Nat.zero_add m).symm) ≫
      (toLevel SPt k).map (X.act (0 + m) (Equiv.Perm.blockSum 0 m (1, τ))).hom =
      (toLevel SPt k).map (X.act m τ).hom ≫
        eqToHom (C := EnrichedLevel SPt k) (congrArg X.X (Nat.zero_add m).symm) := by
    have := congrArg (toLevel SPt k).map (cast_act X (Nat.zero_add m).symm τ)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map] at this
    rw [blockSum_zero]
    exact this.symm
  have h := X.equivariant 0 m 1 τ k v
  have h1 : (toLevel SPt k).map (X.act 0 1).hom = 𝟙 _ := by
    rw [map_one]; exact (toLevel SPt k).map_id _
  rw [h1] at h
  refine (Iso.cancel_iso_hom_right _ _
    (eqToIso (C := EnrichedLevel SPt k) (congrArg X.X (Nat.zero_add m).symm))).1 ?_
  exact (iter_eq_iter0 X k m _).symm.trans
    ((Category.id_comp (obj := EnrichedLevel SPt k) _).symm.trans
    (h.trans ((congrArg (· ≫ _) (iter_eq_iter0 X k m v)).trans
      ((Category.assoc (obj := EnrichedLevel SPt k) _ _ _).trans
        ((congrArg (iter0 X k m v ≫ ·) key).trans
          (Category.assoc (obj := EnrichedLevel SPt k) _ _ _).symm)))))

end Extend

variable {X : SymmetricSpectrum SPt}

/-- `σⁿ(v) : X₀ → Xₙ` on `d`-simplices, for a tuple `v` of `d`-simplices of `Δ[1]`. -/
abbrev iterApp {d : SimplexCategoryᵒᵖ} (n : ℕ) (v : Fin n → (Δ[1] : SSet.{0}).obj d)
    (x : (X.X 0).obj d) : (X.X n).obj d :=
  ((asHom (iter0 X d n v)).app d (𝟙 d)).toFun x

/-- A `d`-simplex `t` of `Δ[1]` acting through `σₙ(t) : Xₙ → Xₙ₊₁` at level `d`. -/
abbrev σApp (n : ℕ) {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj d) (y : (X.X n).obj d) :
    (X.X (n + 1)).obj d :=
  ((asHom ((X.σ n).app d t)).app d (𝟙 d)).toFun y

/-- One more sphere coordinate is one more structure map. -/
theorem iterApp_succ {d : SimplexCategoryᵒᵖ} (n : ℕ) (v : Fin (n + 1) → (Δ[1] : SSet.{0}).obj d)
    (x : (X.X 0).obj d) :
    iterApp (n + 1) v x = σApp n (v (Fin.last n)) (iterApp n (Fin.init v) x) :=
  rfl

/-- `σₙ(t)` is the zero map when `t` lies on `∂Δ[1]`. -/
theorem σApp_boundary (n : ℕ) {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj d)
    (ht : ¬Interior d t) (y : (X.X n).obj d) : σApp n t y = ((X.X (n + 1)).obj d).point := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (X.σ_boundary n) d) ⟨t, not_not.mp ht⟩
  exact (congrArg (fun χ => ((asHom χ).app d (𝟙 d)).toFun y) h).trans rfl

/-- `σⁿ(v)` is the zero map once a coordinate of `v` lies on `∂Δ[1]`. -/
theorem iterApp_boundary {d : SimplexCategoryᵒᵖ} : ∀ (n : ℕ) (v : Fin n → (Δ[1] : SSet.{0}).obj d)
    (x : (X.X 0).obj d), (∃ i, ¬Interior d (v i)) → iterApp n v x = ((X.X n).obj d).point
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | n + 1, v, x, ⟨i, hi⟩ => by
    rw [iterApp_succ]
    induction i using Fin.lastCases with
    | last => exact σApp_boundary n _ hi _
    | cast j =>
      rw [iterApp_boundary n (Fin.init v) x ⟨j, hi⟩]
      exact ((asHom ((X.σ n).app d (v (Fin.last n)))).app d (𝟙 d)).map_point

/-- Appending a sphere coordinate `t` composes with `σₙ(t)`. -/
theorem iterApp_snoc {d : SimplexCategoryᵒᵖ} (n : ℕ) (v : Fin n → (Δ[1] : SSet.{0}).obj d)
    (t : (Δ[1] : SSet.{0}).obj d) (x : (X.X 0).obj d) :
    iterApp (n + 1) (Fin.snoc (α := fun _ => _) v t) x = σApp n t (iterApp n v x) := by
  rw [iterApp_succ, Fin.init_snoc, Fin.snoc_last]

/-- `σⁿ` is `Σₙ`-equivariant at level `d`. -/
theorem iterApp_perm {d : SimplexCategoryᵒᵖ} (n : ℕ) (γ : Equiv.Perm (Fin n))
    (v : Fin n → (Δ[1] : SSet.{0}).obj d) (x : (X.X 0).obj d) :
    iterApp n (fun i => v (γ.symm i)) x = (((X.act n γ).hom.app d).toFun (iterApp n v x)) :=
  (congrArg (fun χ => ((asHom χ).app d (𝟙 d)).toFun x) (iter0_perm X d n γ v)).trans rfl

/-- A simplex `χ` of `Map(A, B)` commutes with the simplicial operators. -/
theorem functorHom_app_map {A B : SPt} {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    (χ : (EnrichedCategory.Hom (V := SSet.{0}) A B).obj d) (y : A.obj d) :
    (B.map θ).toFun ((χ.app d (𝟙 d)).toFun y) =
      (((EnrichedCategory.Hom (V := SSet.{0}) A B).map θ χ).app e (𝟙 e)).toFun
        ((A.map θ).toFun y) := by
  have h := congrArg (fun u => u.toFun y) (χ.naturality θ (𝟙 d))
  rw [functorHom_map_app, Category.comp_id]
  exact (h.symm.trans (congrArg (fun i => (χ.app e i).toFun ((A.map θ).toFun y))
    (Category.id_comp θ))).trans rfl

/-- `σₙ(t)` read at `(d, f)` is `σₙ(f^*t)` read at `(d, 𝟙)`. -/
theorem σ_app_app (n : ℕ) {k d : SimplexCategoryᵒᵖ} (f : k ⟶ d) (t : (Δ[1] : SSet.{0}).obj k) :
    ((X.σ n).app d ((Δ[1] : SSet.{0}).map f t)).app d (𝟙 d) = ((X.σ n).app k t).app d f := by
  rw [NatTrans.naturality_apply, functorHom_map_app, Category.comp_id]

/-- `σⁿ` commutes with the simplicial operators. -/
theorem iterApp_map {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) : ∀ (n : ℕ)
    (v : Fin n → (Δ[1] : SSet.{0}).obj d) (x : (X.X 0).obj d),
    ((X.X n).map θ).toFun (iterApp n v x) =
      iterApp n (fun i => (Δ[1] : SSet.{0}).map θ (v i)) (((X.X 0).map θ).toFun x)
  | 0, _, _ => rfl
  | n + 1, v, x =>
    (functorHom_app_map θ ((X.σ n).app d (v (Fin.last n))) (iterApp n (Fin.init v) x)).trans
      ((congrArg (fun y => (((EnrichedCategory.Hom (V := SSet.{0}) (X.X n) (X.X (n + 1))).map θ
        ((X.σ n).app d (v (Fin.last n)))).app e (𝟙 e)).toFun y)
          (iterApp_map θ n (Fin.init v) x)).trans
      (congrArg (fun χ => (χ.app e (𝟙 e)).toFun (iterApp n
        (fun i => (Δ[1] : SSet.{0}).map θ (Fin.init v i)) (((X.X 0).map θ).toFun x)))
          (NatTrans.naturality_apply (X.σ n) θ (v (Fin.last n))).symm))

variable {L : SPt}

variable {L : SPt}

/-- The extension `(L ∧ Sⁿ)_d → (Xₙ)_d`, `[l, v] ↦ σⁿ(v)(g l)`, of a based `g : L → X₀`. -/
def extLevel (g : L ⟶ X.X 0) (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    (L ⊗ sphereObj n).obj d ⟶ (X.X n).obj d :=
  ⟨Pointed.smashLift (fun l w => w.elim ((X.X n).obj d).point
      fun w => iterApp n w.1 ((g.app d).toFun l)) ((X.X n).obj d).point
    (fun w => by
      cases w with
      | none => rfl
      | some w =>
        exact (congrArg (iterApp n w.1) (g.app d).map_point).trans
          ((asHom (iter0 X d n w.1)).app d (𝟙 d)).map_point)
    (fun _ => rfl), rfl⟩

/-- On a normalized tuple the extension is `σⁿ` (the basepoint off the open cube). -/
theorem extLevel_normalize (g : L ⟶ X.X 0) (n : ℕ) (d : SimplexCategoryᵒᵖ) (l : L.obj d)
    (v : Fin n → (Δ[1] : SSet.{0}).obj d) :
    (extLevel g n d).toFun (Pointed.smashMk l (normalize v)) = iterApp n v ((g.app d).toFun l) := by
  by_cases h : ∀ i, Interior d (v i)
  · rw [normalize, dif_pos h]
    rfl
  · rw [normalize, dif_neg h]
    exact (iterApp_boundary n v _ (not_forall.mp h)).symm

/-- The extension as a based map `L ∧ Sⁿ ⟶ Xₙ`. -/
def extApp (g : L ⟶ X.X 0) (n : ℕ) : L ⊗ sphereObj n ⟶ X.X n where
  app := extLevel g n
  naturality d e θ := Pointed.smash_hom_ext fun l w => by
    cases w with
    | none => exact ((X.X n).map θ).map_point.symm
    | some w =>
      refine (extLevel_normalize g n e _ _).trans ?_
      refine (congrArg (iterApp n _) (congrArg (fun u => u.toFun l) (g.naturality θ))).trans ?_
      exact (iterApp_map θ n w.1 _).symm

/-- The extension `L ∧ 𝕊 ⟶ X` of a based map `g : L → X₀` (Schwede, Example 1.4 at
`m = 0`: the adjunct of `g` under `G₀ ⊣ ev₀`). -/
def extHom (g : L ⟶ X.X 0) : smashSpectrum L sphereSpectrum ⟶ X where
  app := extApp g
  act n γ := NatTrans.ext (funext fun d => Pointed.smash_hom_ext fun l w => by
    cases w with
    | none => exact (((X.act n γ).hom.app d).map_point).symm
    | some w =>
      exact (extLevel_normalize g n d l _).trans (iterApp_perm n γ w.1 _))
  σ n := by
    ext k t
    apply Functor.functorHom_ext
    intro d f
    refine Pointed.smash_hom_ext fun l w => ?_
    cases w with
    | none => exact ((((X.σ n).app k t).app d f).map_point).symm
    | some w =>
      refine (extLevel_normalize g (n + 1) d l _).trans ?_
      refine (iterApp_snoc n w.1 _ _).trans ?_
      exact congrArg (fun u => u.toFun (iterApp n w.1 ((g.app d).toFun l))) (σ_app_app n f t)

/-- Morphisms of symmetric spectra in `sS` agree when their levels do. -/
theorem hom_ext {A B : SymmetricSpectrum SPt} {F G : A ⟶ B}
    (h : ∀ n, SymmetricSpectrum.Hom.app F n = SymmetricSpectrum.Hom.app G n) : F = G := by
  obtain ⟨a, _, _⟩ := F
  obtain ⟨b, _, _⟩ := G
  obtain rfl : a = b := funext h
  rfl

/-- A map `F : L ∧ 𝕊 ⟶ X` is the extension of its restriction `L → X₀` on every level. -/
theorem iterApp_restrict (F : smashSpectrum L sphereSpectrum ⟶ X) (d : SimplexCategoryᵒᵖ)
    (l : L.obj d) : ∀ (n : ℕ) (w : OpenCube n d),
    iterApp n w.1 (((unitHom L ≫ SymmetricSpectrum.Hom.app F 0).app d).toFun l) =
      ((SymmetricSpectrum.Hom.app F n).app d).toFun (Pointed.smashMk l (some w))
  | 0, w => by
    obtain rfl : w = cube0 d := Subtype.ext (funext fun i => i.elim0)
    rfl
  | n + 1, w => by
    let w' : OpenCube n d := ⟨Fin.init w.1, fun i => w.2 i.castSucc⟩
    rw [iterApp_succ, iterApp_restrict F d l n w']
    have h := congrArg (fun φ => ((φ.app d (w.1 (Fin.last n))).app d (𝟙 d)).toFun
      (Pointed.smashMk l (some w'))) (SymmetricSpectrum.Hom.σ F n)
    refine h.symm.trans ?_
    change ((SymmetricSpectrum.Hom.app F (n + 1)).app d).toFun (Pointed.smashMk l
      (normalize (Fin.snoc (α := fun _ => _) w'.1
        ((Δ[1] : SSet.{0}).map (𝟙 d) (w.1 (Fin.last n)))))) = _
    rw [Functor.map_id_apply, Fin.snoc_init_self (α := fun _ => _), normalize_of]

variable (L X) in
/-- `Hom(L ∧ 𝕊, X) ≃ Hom(L, X₀)`, `F ↦ F₀ ∘ (L ≅ L ∧ S⁰)`, with inverse the extension. -/
def homEquiv : (smashSpectrum L sphereSpectrum ⟶ X) ≃ (L ⟶ X.X 0) where
  toFun F := unitHom L ≫ SymmetricSpectrum.Hom.app F 0
  invFun := extHom
  left_inv F := hom_ext fun n => NatTrans.ext (funext fun d => Pointed.smash_hom_ext fun l w => by
    cases w with
    | none => exact ((congrArg ((SymmetricSpectrum.Hom.app F n).app d).toFun
        (smashMk_pt (Or.inr rfl))).trans ((SymmetricSpectrum.Hom.app F n).app d).map_point).symm
    | some w => exact iterApp_restrict F d l n w)
  right_inv _ := rfl

/-- `homEquiv` is natural in `X`. -/
theorem homEquiv_comp {X Y : SymmetricSpectrum SPt} (F : smashSpectrum L sphereSpectrum ⟶ X)
    (G : X ⟶ Y) : homEquiv (L := L) (X := Y) (F ≫ G) =
      homEquiv (L := L) (X := X) F ≫ SymmetricSpectrum.Hom.app G 0 :=
  (Category.assoc (unitHom L) (SymmetricSpectrum.Hom.app F 0) (SymmetricSpectrum.Hom.app G 0)).symm

/-- `Hom(G₀ L, X) ≃ Hom_{Σ₀C}(L, ev₀ X)` (`Σ₀` is trivial). -/
def evZeroEquiv (L : Action SPt (Equiv.Perm (Fin 0))) (X : SymmetricSpectrum SPt) :
    (smashSpectrum L.V sphereSpectrum ⟶ X) ≃ (L ⟶ (SymmetricSpectrum.ev SPt 0).obj X) where
  toFun F := ⟨homEquiv (L := L.V) (X := X) F, fun γ => by
    obtain rfl : γ = 1 := Subsingleton.elim γ 1
    rw [Action.ρ_one, Action.ρ_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm⟩
  invFun φ := (homEquiv (L := L.V) (X := X)).symm φ.hom
  left_inv F := (homEquiv (L := L.V) (X := X)).left_inv F
  right_inv φ := Action.Hom.ext ((homEquiv (L := L.V) (X := X)).right_inv φ.hom)

/-- The explicit adjunction `G₀ ⊣ ev₀` for `C = sS`, `G₀ L = L ∧ 𝕊`. -/
def evZeroAdj := Adjunction.adjunctionOfEquivLeft evZeroEquiv fun _ _ _ G F =>
  Action.Hom.ext (homEquiv_comp F G)

/-- `ev₀ : Sp(sS) → Σ₀sS` is a right adjoint, through `evZeroAdj`. -/
instance evZero_isRightAdjoint : (SymmetricSpectrum.ev SPt 0).IsRightAdjoint :=
  ⟨_, ⟨evZeroAdj⟩⟩

/-- The explicit adjunction `F₀ ⊣ (X ↦ X₀)` for `C = sS`, `F₀ K = K ∧ 𝕊`. -/
def evZeroForgetAdj := Adjunction.adjunctionOfEquivLeft
  (G := SymmetricSpectrum.ev SPt 0 ⋙ Action.forget SPt (Equiv.Perm (Fin 0)))
  (fun K X => homEquiv (L := K) (X := X)) fun _ _ _ G F => homEquiv_comp F G

/-- `X ↦ X₀` is a right adjoint, through `evZeroForgetAdj`. -/
instance evZeroForget_isRightAdjoint :
    (SymmetricSpectrum.ev SPt 0 ⋙ Action.forget SPt (Equiv.Perm (Fin 0))).IsRightAdjoint :=
  ⟨_, ⟨evZeroForgetAdj⟩⟩

/-- The monomorphisms of `sS` (the levelwise injections) as its class of cofibrations;
used as a local instance only. -/
abbrev monoCofibrations : CategoryWithCofibrations SPt where
  cofibrations _ _ f := ∀ d, Function.Injective (f.app d).toFun

/-- `S⁰ ∨ S⁰`, the constant based simplicial set on `{∗, 0, 1}`. -/
def wedgeTwo : SPt := (Functor.const SimplexCategoryᵒᵖ).obj ⟨Option Bool, none⟩

/-- The fold map `∇ : S⁰ ∨ S⁰ → S⁰`, both non-base points to the non-base point. -/
def fold : wedgeTwo ⟶ sphereObj 0 where
  app d := ⟨fun l => l.map fun _ => cube0 d, rfl⟩
  naturality _ _ θ := Pointed.Hom.ext (funext fun l => by
    cases l with
    | none => rfl
    | some _ => exact (normalize_zero _).symm)

/-- The fold map `∇ ∧ 𝕊 : (S⁰ ∨ S⁰) ∧ 𝕊 ⟶ S⁰ ∧ 𝕊 ≅ 𝕊` of symmetric spectra in `sS`
(the extension of `∇`), levelwise `[l, v] ↦ v` for `l ≠ ∗`. -/
def foldHom : smashSpectrum wedgeTwo sphereSpectrum ⟶ sphereSpectrum := extHom fold

end

end CategoryTheory.SimplicialCategory.Sanity.BasedModel

namespace CategoryTheory.SimplicialCategory.Sanity

open BasedModel

/-- For `C = sS` the unit `L ⟶ ev₀(G₀ L)` of the semifree adjunction is an isomorphism.
Catalogue: ht-con-semifree-and-free-symmetric-spectra. -/
theorem semifree_zero_unit_isIso (L : Action SPt (Equiv.Perm (Fin 0))) :
    IsIso ((Adjunction.ofIsRightAdjoint (SymmetricSpectrum.ev SPt 0)).unit.app L :
      L ⟶ (SymmetricSpectrum.ev SPt 0).obj ((SymmetricSpectrum.semifree SPt 0).obj L)) := by
  rw [← Adjunction.unit_leftAdjointUniq_hom_app evZeroAdj]
  have : IsIso (evZeroAdj.unit.app L).hom := (unitIso L.V).isIso_hom
  infer_instance

/-- For `C = sS`, `G₀ L` is the suspension spectrum of `L`: `(G₀ L)ₙ ≅ L ∧ Sⁿ`.
Catalogue: ht-con-semifree-and-free-symmetric-spectra. -/
theorem semifree_zero_level_iso (L : Action SPt (Equiv.Perm (Fin 0))) (n : ℕ) :
    Nonempty (((SymmetricSpectrum.semifree SPt 0).obj L).X n ≅ L.V ⊗ sphereSpectrum.X n) :=
  ⟨(SymmetricSpectrum.ev SPt n ⋙ Action.forget SPt _).mapIso
    ((Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint _) evZeroAdj).app L)⟩

/-- For `C = sS`, `F₀ K` is the suspension spectrum of `K`: `(F₀ K)ₙ ≅ K ∧ Sⁿ`.
Catalogue: ht-con-semifree-and-free-symmetric-spectra. -/
theorem free_zero_level_iso (K : SPt) (n : ℕ) :
    Nonempty (((SymmetricSpectrum.free SPt 0).obj K).X n ≅ K ⊗ sphereSpectrum.X n) :=
  ⟨(SymmetricSpectrum.ev SPt n ⋙ Action.forget SPt _).mapIso
    ((Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint _) evZeroForgetAdj).app K)⟩

attribute [local instance] monoCofibrations in
/-- Exclusion: in `sS` with the monomorphisms as cofibrations, the fold map
`∇ ∧ 𝕊 : (S⁰ ∨ S⁰) ∧ 𝕊 ⟶ 𝕊` is not a level cofibration (at level `0` it sends the distinct
vertices `[0, 1]` and `[1, 1]` to the same vertex), while `𝟙 𝕊` is one.
Catalogue: ht-def-level-cofibration. -/
theorem not_levelCofibrations_foldHom :
    ¬ SymmetricSpectrum.levelCofibrations SPt foldHom ∧
      SymmetricSpectrum.levelCofibrations SPt (𝟙 sphereSpectrum) := by
  refine ⟨fun h => ?_, fun _ _ => Function.injective_id⟩
  have e := h 0 (op ⦋0⦌) (a₁ := Pointed.smashMk (some true) (some (cube0 _)))
    (a₂ := Pointed.smashMk (some false) (some (cube0 _))) rfl
  rcases Quotient.exact e with e | ⟨h1 | h1, -⟩
  · have e1 := congrArg (fun p => p.1) e
    exact Bool.noConfusion (Option.some.inj e1)
  · exact Option.some_ne_none _ h1
  · exact Option.some_ne_none _ h1

end CategoryTheory.SimplicialCategory.Sanity

namespace Pointed.Sanity

/-- The smash bifunctor is curried in the first variable: `(smashFunctor.map f).app Y = f ∧ 𝟙`
acts on the left coordinate. On `X = Y = Bool₊` with `f` collapsing `true` to the basepoint, the
class `[true, false]` goes to the basepoint (under `𝟙 ∧ f`, acting on the right, it would not);
read through the invariant `[a, b] ↦ (a ≠ ∗ ∧ b ≠ ∗)`.
Catalogue: ht-def-smash-product-of-pointed-sets. -/
theorem smashFunctor_map_app_left :
    smashLift (X := typeToPointed.obj Bool) (Y := typeToPointed.obj Bool)
      (fun a b : Option Bool => a.isSome && b.isSome) false (fun _ => rfl)
      (fun _ => Bool.and_false _)
      (((smashFunctor.map (⟨fun a => a.bind fun b => cond b none (some b), rfl⟩ :
          typeToPointed.obj Bool ⟶ typeToPointed.obj Bool)).app (typeToPointed.obj Bool)).toFun
        (smashMk (X := typeToPointed.obj Bool) (Y := typeToPointed.obj Bool)
          (some true) (some false))) = false :=
  rfl

end Pointed.Sanity

namespace CategoryTheory.SimplicialCategory.Sanity

/-- A pointed simplicial category is complete: every cospan in it has a pullback, whose square
commutes. Catches a `PointedSimplicialCategory` that drops completeness (`HasLimits C`).
Catalogue: ht-def-pointed-simplicial-category. -/
theorem pullback_condition_of_pointedSimplicial (C : Type u) [Category.{v} C]
    [SimplicialCategory C] [PointedSimplicialCategory C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullback.fst f g ≫ f = pullback.snd f g ≫ g :=
  pullback.condition

end CategoryTheory.SimplicialCategory.Sanity

namespace CategoryTheory.SimplicialCategory.Sanity.BasedModel

/-- Witness for `SymmetricSpectrum.Hom`: the fold map `∇ ∧ 𝕊 : (S⁰ ∨ S⁰) ∧ 𝕊 ⟶ S⁰ ∧ 𝕊` of
symmetric spectra in `sS`, neither an identity nor zero (not even a level cofibration:
`not_levelCofibrations_foldHom`).
Catalogue: ht-def-symmetric-spectrum-2. -/
noncomputable def foldHom_prepWitness :
    SymmetricSpectrum.Hom (smashSpectrum wedgeTwo sphereSpectrum) sphereSpectrum :=
  foldHom

end CategoryTheory.SimplicialCategory.Sanity.BasedModel

namespace CategoryTheory.SimplicialCategory.Sanity.BasedModel.Prep

noncomputable section

attribute [local instance 2000] FunctorToTypes.monoidalClosed

/-- A pointed set as a set under the point. -/
def toUnder : Pointed.{0} ⥤ Under (PUnit.{1} : Type) where
  obj X := Under.mk (TypeCat.ofHom fun _ => X.point)
  map f := Under.homMk (TypeCat.ofHom f.toFun) (by ext; exact f.map_point)

/-- A set under the point as a pointed set. -/
def ofUnder : Under (PUnit.{1} : Type) ⥤ Pointed.{0} where
  obj Y := ⟨Y.right, Y.hom PUnit.unit⟩
  map g := ⟨g.right, ConcreteCategory.congr_hom (Under.w g) PUnit.unit⟩

/-- `Pointed ≌ Under PUnit`. -/
def pointedEquivUnder : Pointed.{0} ≌ Under (PUnit.{1} : Type) where
  functor := toUnder
  inverse := ofUnder
  unitIso := NatIso.ofComponents (fun X => Iso.refl _) fun _ => rfl
  counitIso := NatIso.ofComponents (fun Y => Under.isoMk (Iso.refl _)) fun _ => by
    ext; rfl

instance : toUnder.IsEquivalence := pointedEquivUnder.isEquivalence_functor

instance : HasLimits Pointed.{0} := Adjunction.has_limits_of_equivalence toUnder

instance : HasColimits Pointed.{0} := Adjunction.has_colimits_of_equivalence toUnder

/-- The one-point pointed set. -/
def onePoint : Pointed.{0} := ⟨PUnit, PUnit.unit⟩

/-- The one-point pointed set is a zero object. -/
theorem isZero_onePoint : IsZero onePoint :=
  ⟨fun Y => ⟨⟨⟨⟨fun _ => Y.point, rfl⟩⟩, fun f => Pointed.Hom.ext (funext fun _ => f.map_point)⟩⟩,
    fun _ => ⟨⟨⟨⟨fun _ => PUnit.unit, rfl⟩⟩, fun _ => Pointed.Hom.ext (funext fun _ => rfl)⟩⟩⟩

instance : HasZeroObject SPt :=
  ⟨⟨(Functor.const _).obj onePoint, Functor.isZero _ fun _ => isZero_onePoint⟩⟩

instance : HasLimits SPt := inferInstanceAs (HasLimits (SimplexCategoryᵒᵖ ⥤ _))

instance : HasColimits SPt := inferInstanceAs (HasColimits (SimplexCategoryᵒᵖ ⥤ _))

section Cotensor

/-- The underlying set of a pointed set. -/
def carrier : Pointed.{0} ⥤ Type where
  obj X := X
  map f := TypeCat.ofHom f.toFun

variable (K : SSet.{0}) (Y : SPt)

/-- The basepoint of `(Y^K)_d`, the constant map at the basepoints. -/
def cotensorPoint (d : SimplexCategoryᵒᵖ) : (K.functorHom (Y ⋙ carrier)).obj d where
  app e _ := TypeCat.ofHom fun _ => (Y.obj e).point
  naturality f _ := by
    ext
    exact ((Y.map f).map_point).symm

/-- The cotensor `Y^K`, levelwise the maps `K × Δ[d] → Y`, based at the constant map. -/
def cotensorObj : SPt where
  obj d := ⟨(K.functorHom (Y ⋙ carrier)).obj d, cotensorPoint K Y d⟩
  map θ := ⟨(K.functorHom (Y ⋙ carrier)).map θ, by
    apply Functor.functorHom_ext
    intro _ _
    rfl⟩
  map_id d := Pointed.Hom.ext (funext fun χ =>
    Functor.map_id_apply (K.functorHom (Y ⋙ carrier)) d χ)
  map_comp f g := Pointed.Hom.ext (funext fun χ =>
    Functor.map_comp_apply (K.functorHom (Y ⋙ carrier)) f g χ)

/-- The counit `K ⟶ Map(Y^K, Y)`, evaluation at a simplex of `K`. -/
def cotensorCounit : K ⟶ EnrichedCategory.Hom (V := SSet.{0}) (cotensorObj K Y) Y where
  app k := ↾fun a =>
    { app := fun d f => ⟨fun χ => χ.app d (𝟙 d) (K.map f a), rfl⟩
      naturality := by
        intro d e g f
        refine Pointed.Hom.ext (funext fun χ => ?_)
        have h : χ.app e (𝟙 d ≫ g) (K.map g (K.map f a)) =
            (Y.map g).toFun (χ.app d (𝟙 d) (K.map f a)) :=
          ConcreteCategory.congr_hom (χ.naturality g (𝟙 d)) (K.map f a)
        rw [Category.id_comp] at h
        change χ.app e (g ≫ 𝟙 e) (K.map (f ≫ g) a) = (Y.map g).toFun (χ.app d (𝟙 d) (K.map f a))
        rw [Category.comp_id, Functor.map_comp_apply]
        exact h }
  naturality k l f := by
    ext a
    apply Functor.functorHom_ext
    intro d g
    refine Pointed.Hom.ext (funext fun χ => ?_)
    change χ.app d (𝟙 d) (K.map g (K.map f a)) = χ.app d (𝟙 d) (K.map (f ≫ g) a)
    rw [Functor.map_comp_apply]

/-- The cotensor comparison `Map(X, Y^K) ⟶ [K, Map(X, Y)]` exchanges arguments. -/
theorem cotensorComparison_apply (X : SPt) (k) (φ) (d) (f) (a) (e) (g) (x) :
    ((((cotensorComparison SSet.{0} (cotensorCounit K Y) X).app k φ).app d f a).app e g).toFun x =
      ((φ.app e (f ≫ g)).toFun x).app e (𝟙 e) (K.map g a) :=
  rfl

variable {K Y} in
/-- An element of `Map(X, Y^K)` is recovered from its cotensor comparison. -/
theorem cotensorComparison_recover (X : SPt) {k e d' : SimplexCategoryᵒᵖ}
    (φ : (EnrichedCategory.Hom (V := SSet.{0}) X (cotensorObj K Y)).obj k)
    (h : k ⟶ e) (x : X.obj e) (g' : e ⟶ d') (b : K.obj d') :
    ((φ.app e h).toFun x).app d' g' b =
      ((((cotensorComparison SSet.{0} (cotensorCounit K Y) X).app k φ).app d' (h ≫ g') b).app d'
        (𝟙 d')).toFun ((X.map g').toFun x) := by
  have h1 : (φ.app d' (h ≫ g')).toFun ((X.map g').toFun x) =
      ((cotensorObj K Y).map g').toFun ((φ.app e h).toFun x) :=
    congrArg (fun u => u.toFun x) (φ.naturality g' h)
  rw [cotensorComparison_apply, Category.comp_id, Functor.map_id_apply, h1]
  change _ = ((φ.app e h).toFun x).app d' (g' ≫ 𝟙 d') b
  rw [Category.comp_id]

/-- The cotensor comparison `Map(X, Y^K) ⟶ [K, Map(X, Y)]` is an isomorphism. -/
theorem isIso_cotensorComparison (X : SPt) :
    IsIso (cotensorComparison SSet.{0} (cotensorCounit K Y) X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    apply Functor.functorHom_ext
    intro e h'
    refine Pointed.Hom.ext (funext fun x => ?_)
    apply Functor.functorHom_ext
    intro d' g'
    ext b
    exact (cotensorComparison_recover X φ h' x g' b).trans
      ((congrArg (fun ψ => ((ψ.app d' (h' ≫ g') b).app d' (𝟙 d')).toFun ((X.map g').toFun x))
        h).trans (cotensorComparison_recover X φ' h' x g' b).symm)
  · intro ψ
    let fam : ∀ e (h : k ⟶ e), X.obj e → (cotensorObj K Y).obj e := fun e h x =>
      { app d' g' := ↾fun b => ((ψ.app d' (h ≫ g') b).app d' (𝟙 d')).toFun ((X.map g').toFun x)
        naturality := by
          intro d' d'' g'' g'
          ext b
          have h1 : ψ.app d'' ((h ≫ g') ≫ g'') (K.map g'' b) =
              (EnrichedCategory.Hom (V := SSet.{0}) X Y).map g'' (ψ.app d' (h ≫ g') b) :=
            ConcreteCategory.congr_hom (ψ.naturality g'' (h ≫ g')) b
          have h2 : ((ψ.app d' (h ≫ g') b).app d'' (𝟙 d' ≫ g'')).toFun
              ((X.map g'').toFun ((X.map g').toFun x)) =
              (Y.map g'').toFun (((ψ.app d' (h ≫ g') b).app d' (𝟙 d')).toFun
                ((X.map g').toFun x)) :=
            congrArg (fun u => u.toFun ((X.map g').toFun x))
              ((ψ.app d' (h ≫ g') b).naturality g'' (𝟙 d'))
          change ((ψ.app d'' (h ≫ g' ≫ g'') (K.map g'' b)).app d'' (𝟙 d'')).toFun
            ((X.map (g' ≫ g'')).toFun x) = _
          rw [← Category.assoc, h1, functorHom_map_app, Category.comp_id]
          rw [Category.id_comp] at h2
          rw [X.map_comp]
          exact h2 }
    have fam_point : ∀ e h, fam e h (X.obj e).point = ((cotensorObj K Y).obj e).point := by
      intro e h
      apply Functor.functorHom_ext
      intro d' g'
      ext b
      change ((ψ.app d' (h ≫ g') b).app d' (𝟙 d')).toFun ((X.map g').toFun (X.obj e).point) =
        (Y.obj d').point
      rw [(X.map g').map_point]
      exact ((ψ.app d' (h ≫ g') b).app d' (𝟙 d')).map_point
    refine ⟨{ app e h := ⟨fam e h, fam_point e h⟩, naturality := ?_ }, ?_⟩
    · intro e e' g h
      refine Pointed.Hom.ext (funext fun x => ?_)
      apply Functor.functorHom_ext
      intro d' g'
      ext b
      change ((ψ.app d' ((h ≫ g) ≫ g') b).app d' (𝟙 d')).toFun
          ((X.map g').toFun ((X.map g).toFun x)) =
        ((ψ.app d' (h ≫ g ≫ g') b).app d' (𝟙 d')).toFun ((X.map (g ≫ g')).toFun x)
      rw [Category.assoc, X.map_comp]
      rfl
    · apply Functor.functorHom_ext
      intro d f
      ext a
      apply Functor.functorHom_ext
      intro e g
      refine Pointed.Hom.ext (funext fun x => ?_)
      have h1 : ψ.app e (f ≫ g) (K.map g a) =
          (EnrichedCategory.Hom (V := SSet.{0}) X Y).map g (ψ.app d f a) :=
        ConcreteCategory.congr_hom (ψ.naturality g f) a
      change ((ψ.app e ((f ≫ g) ≫ 𝟙 e) (K.map g a)).app e (𝟙 e)).toFun
        ((X.map (𝟙 e)).toFun x) = _
      rw [Category.comp_id, X.map_id, h1, functorHom_map_app, Category.comp_id]
      rfl

/-- The cotensor `Y^K` in `sS`. -/
def cotensor : EnrichedCotensor SSet.{0} K Y where
  obj := cotensorObj K Y
  counit := cotensorCounit K Y
  isIso_comparison := isIso_cotensorComparison K Y

end Cotensor

/-- `smashMap` preserves identities. -/
theorem smashMap_id (X Y : Pointed.{0}) : Pointed.smashMap (𝟙 X) (𝟙 Y) = 𝟙 _ :=
  Pointed.Hom.ext (funext fun z => Quotient.inductionOn z fun _ => rfl)

/-- `smashMap` preserves composition. -/
theorem smashMap_comp {X X' X'' Y Y' Y'' : Pointed.{0}} (f : X ⟶ X') (f' : X' ⟶ X'')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    Pointed.smashMap (f ≫ f') (g ≫ g') = Pointed.smashMap f g ≫ Pointed.smashMap f' g' :=
  Pointed.Hom.ext (funext fun z => Quotient.inductionOn z fun _ => rfl)

section Tensor

variable (K : SSet.{0}) (X : SPt)

/-- The tensor `K₊ ∧ X`, levelwise `(K_d)₊ ∧ X_d`. -/
def tensorObj : SPt where
  obj d := Pointed.smash (typeToPointed.obj (K.obj d)) (X.obj d)
  map θ := Pointed.smashMap (typeToPointed.map (K.map θ)) (X.map θ)
  map_id d := by
    rw [K.map_id, X.map_id, typeToPointed.map_id]
    exact smashMap_id _ _
  map_comp f g := by
    rw [K.map_comp, X.map_comp, typeToPointed.map_comp]
    exact smashMap_comp _ _ _ _

/-- The class `[a, x]` of `(K_d)₊ ∧ X_d`. -/
abbrev tmk {d : SimplexCategoryᵒᵖ} (a : Option (K.obj d)) (x : X.obj d) :
    (tensorObj K X).obj d :=
  Quotient.mk (Pointed.smashSetoid (typeToPointed.obj (K.obj d)) (X.obj d)) (a, x)

variable {K X} in
/-- Every class of the wedge is the basepoint. -/
theorem tmk_wedge {d : SimplexCategoryᵒᵖ} (a : Option (K.obj d)) (x : X.obj d)
    (h : (a, x) ∈ Pointed.wedge (typeToPointed.obj (K.obj d)) (X.obj d)) :
    tmk K X a x = ((tensorObj K X).obj d).point :=
  Quotient.sound (Or.inr ⟨h, Or.inl rfl⟩)

/-- The unit `K ⟶ Map(X, K₊ ∧ X)`, `a ↦ (x ↦ [a, x])`. -/
def tensorUnit : K ⟶ EnrichedCategory.Hom (V := SSet.{0}) X (tensorObj K X) where
  app k := ↾fun a =>
    { app := fun d f => ⟨fun x => tmk K X (some (K.map f a)) x, tmk_wedge _ _ (Or.inr rfl)⟩
      naturality := by
        intro d e g f
        refine Pointed.Hom.ext (funext fun x => ?_)
        change tmk K X (some (K.map (f ≫ g) a)) (X.map g |>.toFun x) =
          tmk K X (some (K.map g (K.map f a))) ((X.map g).toFun x)
        rw [Functor.map_comp_apply] }
  naturality k l f := by
    ext a
    apply Functor.functorHom_ext
    intro d g
    refine Pointed.Hom.ext (funext fun x => ?_)
    change tmk K X (some (K.map g (K.map f a))) x = tmk K X (some (K.map (f ≫ g) a)) x
    rw [Functor.map_comp_apply]

/-- The tensor comparison `Map(K₊ ∧ X, Y) ⟶ [K, Map(X, Y)]` on elements. -/
theorem tensorComparison_apply (Y : SPt) (k) (φ) (d) (f) (a) (e) (g) (x) :
    ((((tensorComparison SSet.{0} (tensorUnit K X) Y).app k φ).app d f a).app e g).toFun x =
      (φ.app e (f ≫ g)).toFun (tmk K X (some (K.map g a)) x) :=
  rfl

variable {K X} in
/-- A based map out of `(K_d)₊ ∧ X_d` is determined on the classes `[a, x]`. -/
theorem tensor_hom_ext {d : SimplexCategoryᵒᵖ} {Y : Pointed.{0}}
    (u u' : (tensorObj K X).obj d ⟶ Y)
    (h : ∀ a x, u.toFun (tmk K X (some a) x) = u'.toFun (tmk K X (some a) x)) : u = u' := by
  refine Pointed.Hom.ext (funext fun z => Quotient.inductionOn z fun p => ?_)
  rcases p with ⟨_ | a, x⟩
  · change u.toFun (tmk K X none x) = u'.toFun (tmk K X none x)
    rw [tmk_wedge (K := K) (X := X) none x (Or.inl rfl)]
    exact u.map_point.trans u'.map_point.symm
  · exact h a x

/-- The tensor comparison `Map(K₊ ∧ X, Y) ⟶ [K, Map(X, Y)]` is an isomorphism. -/
theorem isIso_tensorComparison (Y : SPt) :
    IsIso (tensorComparison SSet.{0} (tensorUnit K X) Y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    apply Functor.functorHom_ext
    intro d f
    refine tensor_hom_ext _ _ fun a x => ?_
    have := congrArg (fun ψ => ((ψ.app d f a).app d (𝟙 d)).toFun x) h
    simpa [tensorComparison_apply] using this
  · intro ψ
    let lift : ∀ d (f : k ⟶ d), (tensorObj K X).obj d ⟶ Y.obj d := fun d f =>
      ⟨Quotient.lift (fun p => p.1.elim (Y.obj d).point
          fun a => ((ψ.app d f a).app d (𝟙 d)).toFun p.2) (by
        have hw : ∀ p ∈ Pointed.wedge (typeToPointed.obj (K.obj d)) (X.obj d),
            p.1.elim (Y.obj d).point (fun a => ((ψ.app d f a).app d (𝟙 d)).toFun p.2) =
              (Y.obj d).point := by
          rintro ⟨_ | a, x⟩ hp
          · rfl
          · rcases hp with hp | hp
            · cases hp
            · change ((ψ.app d f a).app d (𝟙 d)).toFun x = _
              rw [show x = (X.obj d).point from hp]
              exact ((ψ.app d f a).app d (𝟙 d)).map_point
        rintro p q (rfl | ⟨hp, hq⟩)
        · rfl
        · exact (hw p hp).trans (hw q hq).symm), rfl⟩
    have lift_mk : ∀ d f a x, (lift d f).toFun (tmk K X (some a) x) =
        ((ψ.app d f a).app d (𝟙 d)).toFun x := fun _ _ _ _ => rfl
    refine ⟨{ app := lift, naturality := ?_ }, ?_⟩
    · intro d e g f
      refine tensor_hom_ext _ _ fun a x => ?_
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g f) a
      have h2 := congrArg (fun u => u.toFun x) ((ψ.app d f a).naturality g (𝟙 d))
      dsimp at h1 h2
      change (lift e (f ≫ g)).toFun (tmk K X (some (K.map g a)) ((X.map g).toFun x)) = _
      rw [lift_mk, h1, functorHom_map_app, Category.comp_id]
      rw [Category.id_comp] at h2
      exact h2
    · apply Functor.functorHom_ext
      intro d f
      ext a
      apply Functor.functorHom_ext
      intro e g
      refine Pointed.Hom.ext (funext fun x => ?_)
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g f) a
      dsimp at h1
      change (lift e (f ≫ g)).toFun (tmk K X (some (K.map g a)) x) = _
      rw [lift_mk, h1, functorHom_map_app, Category.comp_id]
      rfl

/-- The tensor `K₊ ∧ X` in `sS`. -/
def tensor : EnrichedTensor SSet.{0} K X where
  obj := tensorObj K X
  unit := tensorUnit K X
  isIso_comparison := isIso_tensorComparison K X

end Tensor

/-- Witness for `PointedSimplicialCategory`: based simplicial sets `sS` (Schwede's named example
`C = sS`): zero object the point, levelwise limits and colimits, tensors `K₊ ∧ X` and cotensors
`Y^K`. Not degenerate: `sS` has objects with non-trivial maps (the spheres `Sⁿ`), and unbased
`sSet` is not an instance (`not_pointedSimplicialCategory_sSet`).
Catalogue: ht-def-pointed-simplicial-category. -/
theorem pointedSimplicial_sPt_prepWitness : PointedSimplicialCategory SPt where
  nonempty_tensor K X := ⟨tensor K X⟩
  nonempty_cotensor K Y := ⟨cotensor K Y⟩

end

end CategoryTheory.SimplicialCategory.Sanity.BasedModel.Prep

