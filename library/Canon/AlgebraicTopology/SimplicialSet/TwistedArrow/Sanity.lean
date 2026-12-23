import Canon.AlgebraicTopology.SimplicialSet.TwistedArrow
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowFibre
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowNatural
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Tests for twisted arrows

The twisted arrows of a category are the elements of its `Hom` functor.  Those of an
infinity-category `A` form an infinity-category, and their sources and targets a left fibration
over `Aᵒᵖ × A`.  The fibres of this left fibration are the mapping spaces, and over a fixed source
the identity is initial.  No other map from the twisted arrows to `Aᵒᵖ × A` is natural in `A`.
-/

namespace SSet

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  SimplexCategory

namespace EdgewiseSubdivisionSanity

/-- The edgewise subdivision sends `⦋n⦌` to `⦋2n + 1⦌`, so `(sd_e X)ₙ = X_{2n+1}`. -/
theorem edgewise_obj (n : ℕ) : SimplexCategory.edgewise.obj ⦋n⦌ = ⦋2 * n + 1⦌ := by
  change SimplexCategory.mk (n + n + 1) = SimplexCategory.mk (2 * n + 1)
  congr 1
  omega

/-- The face `δ₁ : ⦋0⦌ ⟶ ⦋1⦌` goes to `⦋1⦌ ⟶ ⦋3⦌`, `0 ↦ 1, 1 ↦ 2`: the source of an edge of
`sd_e X` is the middle edge `1 → 2` of a 3-simplex, as `⦋1⦌ᵒᵖ ⋆ ⦋1⦌ = (1' < 0' < 0 < 1)`. -/
theorem edgewise_map_δ_one :
    (SimplexCategory.edgewise.map (SimplexCategory.δ (n := 0) 1)).toOrderHom 0 = 1 ∧
      (SimplexCategory.edgewise.map (SimplexCategory.δ (n := 0) 1)).toOrderHom 1 = 2 := by
  constructor <;> rfl

/-- In `sd_e Δ[3]` the face `d₁` of the tautological edge (the 3-simplex `𝟙 ⦋3⦌`) is the vertex
`1`, the start of the middle edge `1 → 2`, since `⦋1⦌ᵒᵖ ⋆ ⦋1⦌ = (1' < 0' < 0 < 1)`. Under the
doubling `⦋n⦌ ⋆ ⦋n⦌` it would be the vertex `0`. -/
theorem edgewiseSubdivision_stdSimplex_map_δ_one :
    (stdSimplex.objEquiv (n := ⦋3⦌) (m := op ⦋1⦌)
      ((edgewiseSubdivision.obj Δ[3]).map (SimplexCategory.δ (n := 0) 1).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋3⦌)))).toOrderHom 0 = 1 :=
  rfl

/-- The `n`-simplices of the subdivision are the simplices of dimension `2n + 1`. -/
theorem obj_obj (X : SSet.{u}) (n : ℕ) :
    (edgewiseSubdivision.obj X) _⦋n⦌ = X _⦋n + n + 1⦌ :=
  rfl

/-- A map of simplicial sets acts simplex by simplex. -/
theorem map_app {X Y : SSet.{u}} (g : X ⟶ Y) (n : ℕ) (x : X _⦋n + n + 1⦌) :
    (edgewiseSubdivision.map g).app (op ⦋n⦌) x = g.app (op ⦋n + n + 1⦌) x :=
  rfl

/-- An operator `f` sends the `i`-th vertex of the first half to `n - f (m - i)`. -/
theorem map_first_half {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    ((stdSimplex.objEquiv (n := ⦋n + n + 1⦌) (m := op ⦋m + m + 1⦌)
      ((edgewiseSubdivision.obj (Δ[n + n + 1] : SSet.{0})).map f.op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n + n + 1⦌)))).toOrderHom
      ⟨i.val, by simp; omega⟩).val = n - (f.toOrderHom i.rev).val := by
  show ((edgewise.map f).toOrderHom ⟨i.val, _⟩).val = _
  simp only [edgewise, AugmentedSimplexCategory.tensorHomOf, SimplexCategory.comp_toOrderHom,
    SimplexCategory.eqToHom_toOrderHom,
    SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk]
  show (Fin.addCases (motive := fun _ => Fin ((n + 1) + (n + 1)))
    (fun j : Fin (m + 1) => ((rev.map f).toOrderHom j).castAdd (n + 1))
    (fun j : Fin (m + 1) => (f.toOrderHom j).natAdd (n + 1))
    (Fin.castAdd (m + 1) i)).val = _
  rw [Fin.addCases_left]
  simp [Fin.val_rev]

/-- An operator `f` sends the `i`-th vertex of the second half to `n + 1 + f i`. -/
theorem map_second_half {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    ((stdSimplex.objEquiv (n := ⦋n + n + 1⦌) (m := op ⦋m + m + 1⦌)
      ((edgewiseSubdivision.obj (Δ[n + n + 1] : SSet.{0})).map f.op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n + n + 1⦌)))).toOrderHom
      ⟨m + 1 + i.val, by simp; omega⟩).val = n + 1 + (f.toOrderHom i).val := by
  show ((edgewise.map f).toOrderHom ⟨m + 1 + i.val, _⟩).val = _
  simp only [edgewise, AugmentedSimplexCategory.tensorHomOf, SimplexCategory.comp_toOrderHom,
    SimplexCategory.eqToHom_toOrderHom,
    SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk]
  show (Fin.addCases (motive := fun _ => Fin ((n + 1) + (n + 1)))
    (fun j : Fin (m + 1) => ((rev.map f).toOrderHom j).castAdd (n + 1))
    (fun j : Fin (m + 1) => (f.toOrderHom j).natAdd (n + 1))
    (Fin.natAdd (m + 1) i)).val = _
  rw [Fin.addCases_right]
  simp [Nat.add_comm]

/-- The source of an edge is its inner edge. -/
theorem source_edge (X : SSet.{u}) (x : (edgewiseSubdivision.obj X) _⦋1⦌) :
    (edgewiseSubdivision.obj X).map (δ 1).op x =
      X.map (mkOfLe (1 : Fin 4) 2 (by decide)).op x :=
  congrArg (fun g : ⦋1⦌ ⟶ ⦋3⦌ => X.map g.op x)
    (show (edgewise.map (δ 1 : ⦋0⦌ ⟶ ⦋1⦌) : ⦋1⦌ ⟶ ⦋3⦌) = mkOfLe (1 : Fin 4) 2 (by decide) from by
      ext i; fin_cases i <;> rfl)

/-- The target of an edge is its outer edge. -/
theorem target_edge (X : SSet.{u}) (x : (edgewiseSubdivision.obj X) _⦋1⦌) :
    (edgewiseSubdivision.obj X).map (δ 0).op x =
      X.map (mkOfLe (0 : Fin 4) 3 (by decide)).op x :=
  congrArg (fun g : ⦋1⦌ ⟶ ⦋3⦌ => X.map g.op x)
    (show (edgewise.map (δ 0 : ⦋0⦌ ⟶ ⦋1⦌) : ⦋1⦌ ⟶ ⦋3⦌) = mkOfLe (0 : Fin 4) 3 (by decide) from by
      ext i; fin_cases i <;> rfl)

/-- On the nerve of a category an edge from `g` to `g'` factors `g'` as `v ∘ g ∘ u`. -/
theorem nerve_edge (C : Type u) [SmallCategory C]
    (x : (edgewiseSubdivision.obj (nerve C)) _⦋1⦌) :
    let y : ComposableArrows C 3 := x
    let g : ComposableArrows C 1 := (edgewiseSubdivision.obj (nerve C)).map (δ 1).op x
    let g' : ComposableArrows C 1 := (edgewiseSubdivision.obj (nerve C)).map (δ 0).op x
    g'.hom = y.map' 0 1 ≫ g.hom ≫ y.map' 2 3 := by
  intro y g g'
  show y.map' 0 3 = y.map' 0 1 ≫ y.map' 1 2 ≫ y.map' 2 3
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The subdivision of the point is a point. -/
theorem point (n : ℕ) :
    Nonempty ((edgewiseSubdivision.obj (Δ[0] : SSet.{0})) _⦋n⦌) ∧
      Subsingleton ((edgewiseSubdivision.obj (Δ[0] : SSet.{0})) _⦋n⦌) :=
  ⟨⟨(stdSimplex.const 0 0 (op ⦋n + n + 1⦌) : (Δ[0] : SSet.{0}) _⦋n + n + 1⦌)⟩,
    ⟨fun _ _ => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩⟩

/-- The subdivision of the interval is not the interval: it has three vertices, the identities of
the two ends and the edge between them. -/
theorem interval : ¬ Nonempty (edgewiseSubdivision.obj (Δ[1] : SSet.{0}) ≅ Δ[1]) := by
  rintro ⟨e⟩
  let v : Fin 3 → (edgewiseSubdivision.obj (Δ[1] : SSet.{0})) _⦋0⦌ :=
    ![stdSimplex.objEquiv.symm (mkOfLe (0 : Fin 2) 0 le_rfl),
      stdSimplex.objEquiv.symm (mkOfLe (0 : Fin 2) 1 (by decide)),
      stdSimplex.objEquiv.symm (mkOfLe (1 : Fin 2) 1 le_rfl)]
  let key : (Δ[1] : SSet.{0}) _⦋1⦌ → Fin 2 × Fin 2 := fun z =>
    ((stdSimplex.objEquiv z).toOrderHom 0, (stdSimplex.objEquiv z).toOrderHom 1)
  have hkey : (fun a => key (v a)) = ![(0, 0), (0, 1), (1, 1)] := by
    funext a; fin_cases a <;> rfl
  have hv : Function.Injective v := fun a b h => by
    have h' : (fun a => key (v a)) a = (fun a => key (v a)) b := congrArg key h
    rw [hkey] at h'
    exact (show Function.Injective (![(0, 0), (0, 1), (1, 1)] : Fin 3 → Fin 2 × Fin 2) by decide) h'
  have := Fintype.card_le_of_injective
    (fun a => stdSimplex.obj₀Equiv ((e.app (op ⦋0⦌)).hom (v a)))
    (stdSimplex.obj₀Equiv.injective.comp ((e.app (op ⦋0⦌)).toEquiv.injective.comp hv))
  simp at this

end EdgewiseSubdivisionSanity

/-- An arrow `a ⟶ b` lies over its source `a` and its target `b`. -/
theorem twistedDiagonal_app_zero (A : SSet.{u}) (e : (edgewiseSubdivision.obj A) _⦋0⦌) :
    (A.twistedDiagonal.app _ e).1 = A.map (δ 1).op e ∧
      (A.twistedDiagonal.app _ e).2 = A.map (δ 0).op e := by
  refine ⟨?_, ?_⟩
  · have h : (AugmentedSimplexCategory.inl' (rev.obj ⦋0⦌) ⦋0⦌ : ⦋0⦌ ⟶ ⦋1⦌) = δ 1 := by
      ext i; fin_cases i; rfl
    change A.map (AugmentedSimplexCategory.inl' (rev.obj ⦋0⦌) ⦋0⦌ : ⦋0⦌ ⟶ ⦋1⦌).op e = _
    rw [h]
  · have h : (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ : ⦋0⦌ ⟶ ⦋1⦌) = δ 0 := by
      ext i; fin_cases i; rfl
    change A.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ : ⦋0⦌ ⟶ ⦋1⦌).op e = _
    rw [h]

/-- The chain `0 → 1 → 2 → 3`, an edge between twisted arrows of `Δ[3]`, lies over the edge `0 → 1`
of the opposite and the edge `2 → 3`. -/
theorem twistedDiagonal_stdSimplex_three :
    let p := (Δ[3] : SSet.{0}).twistedDiagonal.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋3⦌))
    (∀ i : Fin 2, ((stdSimplex.objEquiv (n := ⦋3⦌) (m := op ⦋1⦌) p.1).toOrderHom i).val = i.val) ∧
      ∀ i : Fin 2,
        ((stdSimplex.objEquiv (n := ⦋3⦌) (m := op ⦋1⦌) p.2).toOrderHom i).val = i.val + 2 := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> rfl

/-- The twisted arrows of the nerve of a small category `C` are the nerve of the category of
elements of the functor `Hom : Cᵒᵖ × C ⥤ Type`, with the same sources and targets. -/
theorem exists_iso_nerve_elements_hom (C : Type u) [SmallCategory C] :
    ∃ e : edgewiseSubdivision.obj (nerve C) ≅ nerve (Functor.hom C).Elements,
      e.hom ≫ nerveMap (CategoryOfElements.π (Functor.hom C) ⋙ CategoryTheory.Prod.fst _ _) ≫
          (nerveOppositeIso C).hom = (nerve C).twistedDiagonal ≫ fst _ _ ∧
        e.hom ≫ nerveMap (CategoryOfElements.π (Functor.hom C) ⋙ CategoryTheory.Prod.snd _ _) =
          (nerve C).twistedDiagonal ≫ snd _ _ := by
  have := SatakeTheory.isIso_twistedChains C
  refine ⟨asIso (SatakeTheory.twistedChains C), ?_, ?_⟩
  · ext n s
    exact SatakeTheory.twistedChains_fst s
  · ext n s
    exact SatakeTheory.twistedChains_snd s

/-- A map of simplicial sets takes the ends of an arrow to the ends of its image. -/
theorem twistedDiagonal_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    edgewiseSubdivision.map f ≫ B.twistedDiagonal = A.twistedDiagonal ≫ (opFunctor.map f ⊗ₘ f) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> ext d x
  · exact (NatTrans.naturality_apply f (AugmentedSimplexCategory.inl' (rev.obj d.unop) d.unop).op
      x).symm
  · exact (NatTrans.naturality_apply f (AugmentedSimplexCategory.inr' d.unop d.unop).op x).symm

/-- The twisted diagonal is the only map from the twisted arrows to `Aᵒᵖ × A` that is natural in the
simplicial set `A`. -/
theorem eq_twistedDiagonal_of_natural
    (φ : ∀ A : SSet.{u}, edgewiseSubdivision.obj A ⟶ A.op ⊗ A)
    (hφ : ∀ {A B : SSet.{u}} (f : A ⟶ B),
      edgewiseSubdivision.map f ≫ φ B = φ A ≫ (opFunctor.map f ⊗ₘ f)) : φ = twistedDiagonal :=
  funext fun A => SatakeTheory.eq_twistedDiagonal φ hφ A

/-- For an infinity-category the twisted diagonal is a left fibration. -/
theorem leftFibrations_twistedDiagonal (A : SSet.{u}) [A.Quasicategory] :
    leftFibrations A.twistedDiagonal :=
  SatakeTheory.leftFibrations_twistedDiagonal A

/-- The twisted arrows of an infinity-category form an infinity-category. -/
theorem quasicategory_edgewiseSubdivision (A : SSet.{u}) [A.Quasicategory] :
    Quasicategory (edgewiseSubdivision.obj A) :=
  SatakeTheory.quasicategory_edgewiseSubdivision A

/-- In an infinity-category the twisted arrows from `a` to `b` are homotopy equivalent to the
mapping space from `a` to `b`. -/
theorem exists_isHomotopyEquivalence_fibre_twistedDiagonal (A : SSet.{u}) [A.Quasicategory]
    (a b : A _⦋0⦌) :
    ∃ φ : A.mapSpace a b ⟶ pullback A.twistedDiagonal
        (lift (SSet.const (opObjEquiv.symm a)) (SSet.const b) : Δ[0] ⟶ A.op ⊗ A),
      InfinityFoundations.IsHomotopyEquivalence φ :=
  SatakeTheory.exists_isHomotopyEquivalence_mapSpace (IsPullback.of_hasPullback _ _)

/-- In an infinity-category the twisted arrows with source `a` are equivalent over their targets to
the slice of the objects under `a`. -/
theorem exists_isEquivalence_source_fibre_twistedDiagonal (A : SSet.{u}) [A.Quasicategory]
    (a : A _⦋0⦌) :
    ∃ f : InfinityCat.underObjects (𝟙 A) a ⟶
        pullback A.twistedDiagonal (lift (SSet.const (opObjEquiv.symm a)) (𝟙 A)),
      f ≫ pullback.snd _ _ = InfinityCat.underObjects.base (𝟙 A) a ∧
        InfinityCat.IsEquivalence f := by
  obtain ⟨x, hx, hxa⟩ := InfinityCat.underObjects.isStronglyInitial_id a
  obtain ⟨f, hf, he, -⟩ := SatakeTheory.exists_isEquivalence_sourceFibre
    (IsPullback.of_hasPullback A.twistedDiagonal (lift (SSet.const (opObjEquiv.symm a)) (𝟙 A)))
    (InfinityCat.underObjects.leftFibrations_base (𝟙 A) a) hx hxa
  exact ⟨f, hf, he⟩

end SSet
