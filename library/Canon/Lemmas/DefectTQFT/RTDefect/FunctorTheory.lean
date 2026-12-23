/-
Defect theories from symmetric monoidal functors on defect bordisms.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.DefectTQFT.RTDefect.Theory
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The defect theory of a symmetric monoidal functor

A symmetric monoidal functor on decorated defect bordisms gives a theory on defect surfaces and
cobordisms with anomaly data which forgets Lagrangians and weights.

## Main definitions

* `DefectTQFT.RTDefect.functorTheory F hF`: this theory.
-/

open CategoryTheory MonoidalCategory Functor

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {D : DefectData.{u} 3}

/-- The complex of a disjoint union is the tensor product of the complexes. -/
theorem DefectSurface.IsSum.shape_eq {S S' U : DefectSurface D} (h : DefectSurface.IsSum S S' U) :
    U.shape = S.shape.tensor S'.shape := by
  obtain ⟨T, v, hr, rfl, -⟩ := h
  rfl

/-- The complex of a defect surface without points is empty. -/
theorem DefectSurface.IsEmptySurface.shape_eq {U : DefectSurface D} (h : U.IsEmptySurface) :
    U.shape = 𝟙_ (DefectObj D) := by
  obtain ⟨E, P, T, v, hr⟩ := U
  obtain rfl : E = BordismB.ExtendedSurface.empty := h
  have hs : ∀ s, P.complex.label s = none := fun s => by
    by_contra hne
    have hs : s ∈ P.complex.faces := Option.isSome_iff_ne_none.2 hne
    obtain ⟨v₀, hv₀⟩ := P.complex.nonempty_of_mem_faces hs
    obtain ⟨a, rfl⟩ := hr.2.2.2.1 s hs hv₀
    have ha : ({a} : Finset _) ∈ T.faces := (hr.2.2.1 {a}).2 (by
      rw [Finset.image_singleton]
      exact StratifiedComplex.mem_vertices_of_mem hs hv₀)
    exact BordismB.ExtendedSurface.isEmpty_surface_empty.false
      (T.toHomeomorph ⟨Pi.single a 1, Set.mem_biUnion ha
        ⟨single_mem_stdSimplex ℝ a, fun b hb => Pi.single_eq_of_ne (by simpa using hb) _⟩⟩)
  obtain ⟨C, hC⟩ := P
  obtain rfl : C = StratifiedComplex.empty D.Label 1 := by
    refine StratifiedComplex.ext (funext hs) (funext fun s => ?_)
    exact C.orient_eq_one s fun x hx => absurd ((hs s).symm.trans hx) (by simp)
  rfl

/-- A cylinder that renames vertices represents the morphism of that renaming. -/
theorem DefectCobordism.IsRenaming.toHom_eq {S T : DefectSurface D} {f : ℕ → ℕ}
    {A : DefectCobordism S T} (h : A.IsRenaming f) (hf : Set.InjOn f S.shape.complex.vertices)
    (hT : T.shape.complex = S.shape.complex.map f) :
    A.shape.toHom = DefectObj.renameHom f hf hT :=
  Quotient.sound h.2

/-- A morphism that drops an empty first summand goes to the left unitor. -/
theorem leftUnitor_eq_map_of_renameHom {k : Type v} [Field k]
    (F : DefectObj D ⥤ ModuleCat.{v} k) [F.Monoidal] {X M : DefectObj D} (hX : X = 𝟙_ (DefectObj D))
    (φ : X.tensor M ⟶ M)
    (hφ : ∀ hf hN, φ = DefectObj.renameHom (· / 2) hf hN) :
    (λ_ (F.obj M)).hom =
      (Monoidal.εIso F ≪≫ eqToIso (congrArg F.obj hX.symm)).hom ▷ F.obj M ≫
        (Monoidal.μIso F X M).hom ≫ F.map φ := by
  subst hX
  obtain rfl : φ = (λ_ M).hom :=
    hφ (DefectObj.injOn_half_emptyTensor M) (DefectObj.complex_half_emptyTensor M)
  simp

/-- A morphism that drops an empty second summand goes to the right unitor. -/
theorem rightUnitor_eq_map_of_renameHom {k : Type v} [Field k]
    (F : DefectObj D ⥤ ModuleCat.{v} k) [F.Monoidal] {X M : DefectObj D} (hX : X = 𝟙_ (DefectObj D))
    (φ : M.tensor X ⟶ M)
    (hφ : ∀ hf hN, φ = DefectObj.renameHom (· / 2) hf hN) :
    (ρ_ (F.obj M)).hom =
      F.obj M ◁ (Monoidal.εIso F ≪≫ eqToIso (congrArg F.obj hX.symm)).hom ≫
        (Monoidal.μIso F M X).hom ≫ F.map φ := by
  subst hX
  obtain rfl : φ = (ρ_ M).hom :=
    hφ (DefectObj.injOn_half_tensorEmpty M) (DefectObj.complex_half_tensorEmpty M)
  simp

variable {k : Type v} [Field k]

/-- The theory of a symmetric monoidal functor `F` on decorated defect bordisms: it reads the
decorated complexes alone. -/
def functorTheory (F : DefectObj D ⥤ ModuleCat.{v} k) [F.Braided]
    (hF : ∀ M, Module.Finite k (F.obj M)) : DefectTheory k D where
  obj S := F.obj S.shape
  map M := F.map M.shape.toHom
  μ {S T U} h := Monoidal.μIso F S.shape T.shape ≪≫ eqToIso (congrArg F.obj h.shape_eq.symm)
  ε h := Monoidal.εIso F ≪≫ eqToIso (congrArg F.obj h.shape_eq.symm)
  map_comp M M' X h := by
    rw [← F.map_comp, DefectBordism.toHom_comp]
    exact congrArg F.map (Quotient.sound h.2)
  map_congr M M' h := congrArg F.map (Quotient.sound h.1)
  map_id S I h := by
    rw [h.toHom_eq (Set.injOn_id _) StratifiedComplex.map_id.symm,
      DefectObj.renameHom_eq_id fun _ _ => rfl, F.map_id]
  μ_natural := by
    intro S S' T T' U U' hU hU' M M' X hX
    obtain ⟨_, _, _, rfl, -⟩ := hU
    obtain ⟨_, _, _, rfl, -⟩ := hU'
    rw [show X.shape.toHom = M.shape.toHom ⊗ₘ M'.shape.toHom from Quotient.sound hX.2]
    simp
  associativity := by
    intro R S T RS ST L L' hRS hL hST hL' A hA
    obtain ⟨_, _, _, rfl, -⟩ := hRS
    obtain ⟨_, _, _, rfl, -⟩ := hST
    obtain ⟨_, _, _, rfl, -⟩ := hL
    obtain ⟨_, _, _, rfl, -⟩ := hL'
    rw [show A.shape.toHom = (α_ R.shape S.shape T.shape).hom from
      hA.toHom_eq injective_assocRename.injOn (DefectObj.complex_assoc _ _ _)]
    simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id, Monoidal.μIso_hom]
    exact LaxMonoidal.associativity F R.shape S.shape T.shape
  left_unitality := by
    intro E S U hE hU A hA
    obtain ⟨_, _, _, rfl, -⟩ := hU
    refine (leftUnitor_eq_map_of_renameHom F hE.shape_eq A.shape.toHom fun hf hN =>
      hA.toHom_eq hf hN).trans ?_
    simp
  right_unitality := by
    intro E S U hE hU A hA
    obtain ⟨_, _, _, rfl, -⟩ := hU
    refine (rightUnitor_eq_map_of_renameHom F hE.shape_eq A.shape.toHom fun hf hN =>
      hA.toHom_eq hf hN).trans ?_
    simp
  braided := by
    intro S T U U' hU hU' B hB
    obtain ⟨_, _, _, rfl, -⟩ := hU
    obtain ⟨_, _, _, rfl, -⟩ := hU'
    rw [show B.shape.toHom = (β_ S.shape T.shape).hom from
      hB.toHom_eq injective_swapRename.injOn (DefectObj.complex_swap _ _)]
    simp
  finite S := hF S.shape

end DefectTQFT.RTDefect

end
