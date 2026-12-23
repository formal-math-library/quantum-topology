import Canon.InfinityCat.PresentableTensor.Proofs.Representable
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.InfinityCat.PresentableTensor.TwistedHomotopy
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Operations on universal families of arrows

Universal families can be restricted along a map into their source, carried along a natural
equivalence of their functors and composed with adjunctions at either end: a right adjoint on
the values composes with the unit, and so does a left adjoint after the functor.

See more: Lurie, *Higher algebra*, Proposition 5.2.1.11; *Higher topos theory*,
Proposition 5.2.2.8.

## Main results

* `InfinityCat.IsUniversalFamily.precomp`: restriction.
* `InfinityCat.IsArrowFamily.exists_changeTarget`: transport along a transformation.
* `InfinityCat.IsUniversalFamily.exists_of_natEquiv`, `exists_comp_leftAdjoint`,
  `exists_comp_rightAdjoint`: the three operations on universal families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.edgewiseSubdivision (toOp toSelf)
open Truncated.HomotopyCategory (homMk)

noncomputable section

namespace InfinityCat

open SSet.TwistedArrow

/-- Universality depends on the functor and the underlying edge alone. -/
theorem IsUniversalArrow.of_eq {C D : SSet.{u}} {G G' : D ⟶ C} {c c' : C _⦋0⦌} {d d' : D _⦋0⦌}
    {e : Edge c (G.app _ d)} {e' : Edge c' (G'.app _ d')} (he : IsUniversalArrow G e)
    (hG : G' = G) (hd : d' = d) (h : e'.edge = e.edge) : IsUniversalArrow G' e' := by
  subst hG hd
  obtain rfl : c' = c := e'.src_eq.symm.trans ((congrArg _ h).trans e.src_eq)
  rwa [Edge.ext h]

variable {A A' X X' Y Y' : SSet.{u}} {f : Y ⟶ X} {g : A ⊗ Y.op ⟶ X} {V V' : Y ⟶ A}
  {φ : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj X}

/-- Restricting a map of two variables in the second one. -/
theorem sliceAt_precomp (k : Y' ⟶ Y) (g : A ⊗ Y.op ⟶ X) (y : Y' _⦋0⦌) :
    sliceAt (A ◁ opFunctor.map k ≫ g) y = sliceAt g (k.app _ y) := by
  rw [sliceAt, sliceAt, ← Category.assoc, lift_whiskerLeft, const_comp]
  rfl

/-- Composing a map of two variables with a map of the first one. -/
theorem sliceAt_whiskerRight (U : A' ⟶ A) (g : A ⊗ Y.op ⟶ X) (y : Y _⦋0⦌) :
    sliceAt (U ▷ Y.op ≫ g) y = U ≫ sliceAt g y := by
  rw [sliceAt, sliceAt, ← Category.assoc, lift_whiskerRight, ← Category.assoc, comp_lift]
  simp

/-- Restriction of a family along a map into its source. -/
theorem IsArrowFamily.precomp (h : IsArrowFamily f g V φ) (k : Y' ⟶ Y) :
    IsArrowFamily (k ≫ f) (A ◁ opFunctor.map k ≫ g) (k ≫ V) (edgewiseSubdivision.map k ≫ φ) := by
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, h.1, ← Category.assoc, map_comp_toOp, Category.assoc, ← Functor.map_comp]
  · rw [Category.assoc, h.2, ← Category.assoc, comp_lift, map_comp_toOp, ← Category.assoc,
      map_comp_toSelf, ← Category.assoc, lift_whiskerLeft, Category.assoc]

/-- Restriction of a universal family is universal. -/
theorem IsUniversalFamily.precomp (hu : IsUniversalFamily f g V φ) (hφ : IsArrowFamily f g V φ)
    (k : Y' ⟶ Y) :
    IsUniversalFamily (k ≫ f) (A ◁ opFunctor.map k ≫ g) (k ≫ V)
      (edgewiseSubdivision.map k ≫ φ) := fun y e he => by
  obtain ⟨e', he'⟩ := hφ.exists_edge (k.app _ y)
  refine (hu _ e' he').of_eq (sliceAt_precomp k g y) rfl ((he.trans ?_).trans he'.symm)
  exact congrArg (φ.app (op ⦋0⦌)) (map_idArrow k y)

variable [Quasicategory X]

/-- **Transport of a family along a transformation of its functor.** -/
theorem IsArrowFamily.exists_changeTarget (hφ : IsArrowFamily f g V φ) (θ : Y ⊗ Δ[1] ⟶ A)
    (h₀ : ι₀ ≫ θ = V) (h₁ : ι₁ ≫ θ = V') :
    ∃ φ', IsArrowFamily f g V' φ' ∧
      ∀ (y : Y _⦋0⦌) (r : Edge (V.app _ y) (V'.app _ y))
        (e : Edge (f.app _ y) ((sliceAt g y).app _ (V.app _ y)))
        (e' : Edge (f.app _ y) ((sliceAt g y).app _ (V'.app _ y))),
        r.edge = SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ θ) →
        e.edge = φ.app _ (idArrow y) → e'.edge = φ'.app _ (idArrow y) →
        Nonempty (Edge.CompStruct e (r.map (sliceAt g y)) e') := by
  let W := edgewiseSubdivision.obj Y
  obtain ⟨φ', l, l₀, l₁, hop, hself, la, lb⟩ := exists_transport φ (fst W Δ[1] ≫ φ ≫ toOp X)
    (lift ((toSelf Y ▷ Δ[1]) ≫ θ) (fst W Δ[1] ≫ toOp Y) ≫ g)
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    (by rw [← Category.assoc, comp_lift, ι₀_comp_assoc, h₀, ι₀_fst_assoc, hφ.2])
    (show _ = lift (toSelf Y ≫ V') (toOp Y) ≫ g by
      rw [← Category.assoc, comp_lift, ι₁_comp_assoc, h₁, ι₁_fst_assoc])
  refine ⟨φ', ⟨hop.trans hφ.1, hself⟩, fun y r e e' hr he he' => ?_⟩
  have hp : (Edge.id (f.app _ y)).edge =
      SSet.yonedaEquiv (lift (SSet.const (idArrow y)) (𝟙 Δ[1]) ≫ l ≫ toOp X) := by
    rw [la, hφ.1, component_fst_comp, Edge.id_edge]
    refine Eq.trans ?_ (congrArg (X.op.σ 0) (congrArg ((opFunctor.map f).app (op ⦋0⦌))
      (toOp_idArrow y).symm))
    exact congrArg (fun t : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map t.op (f.app _ y))
      (Subsingleton.elim _ _)
  have hre : (r.map (sliceAt g y)).edge =
      SSet.yonedaEquiv (lift (SSet.const (idArrow y)) (𝟙 Δ[1]) ≫ l ≫ toSelf X) := by
    rw [lb, ← Category.assoc, comp_lift, lift_fst_assoc, ← Category.assoc, lift_whiskerRight,
      const_comp, const_comp, target_idArrow', toOp_idArrow]
    rw [Edge.map_edge, hr, ← SSet.yonedaEquiv_comp, sliceAt, ← Category.assoc, comp_lift,
      Category.comp_id, comp_const]
  rw [TwoCells.nonempty_compStruct_iff, homMk_eq_of_homotopy l (idArrow y) e e' (Edge.id _)
    (r.map (sliceAt g y)) (by rw [l₀]; exact he) (by rw [l₁]; exact he') hp hre]
  exact ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X)
    (f.app _ y))).trans (Category.id_comp _)).symm

variable [Quasicategory A]

/-- A universal family moves along a natural equivalence of its functor. -/
theorem IsUniversalFamily.exists_of_natEquiv (hu : IsUniversalFamily f g V φ)
    (hφ : IsArrowFamily f g V φ) (h : NatEquiv V V') :
    ∃ φ', IsArrowFamily f g V' φ' ∧ IsUniversalFamily f g V' φ' := by
  obtain ⟨θ, h₀, h₁, hθ⟩ := areNaturallyEquivalent_iff_natEquiv.2 h
  obtain ⟨φ', hφ', key⟩ := hφ.exists_changeTarget θ h₀ h₁
  refine ⟨φ', hφ', fun y e' he' => ?_⟩
  obtain ⟨e, he⟩ := hφ.exists_edge y
  obtain ⟨r, hr⟩ : ∃ r : Edge (V.app _ y) (V'.app _ y),
      r.edge = SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ θ) :=
    ⟨Edge.mk _ (by rw [← h₀]; exact δ_one_component θ y) (by rw [← h₁]; exact δ_zero_component θ y),
      rfl⟩
  obtain ⟨s⟩ := key y r e e' hr he he'
  exact IsUniversalArrow.of_compStruct s ((isInvertibleEdge_iff_edge r).2 (hr.symm ▸
    (isInvertibleEdge_iff_edge _).1 (hθ y))) (hu y e he)

variable [Quasicategory A']

/-- A universal family composes with a left adjoint after its functor. -/
theorem IsUniversalFamily.exists_comp_leftAdjoint (hu : IsUniversalFamily f g V φ)
    (hφ : IsArrowFamily f g V φ) {T : A ⟶ A'} {U : A' ⟶ A} (hT : IsLeftAdjoint T U) :
    ∃ φ', IsArrowFamily f (U ▷ Y.op ≫ g) (V ≫ T) φ' ∧
      IsUniversalFamily f (U ▷ Y.op ≫ g) (V ≫ T) φ' := by
  obtain ⟨η, hη₀, hη₁, hη⟩ := hT
  obtain ⟨φ', hφ', key⟩ := hφ.exists_changeTarget (V' := (V ≫ T) ≫ U) (V ▷ Δ[1] ≫ η)
    (by rw [ι₀_comp_assoc, hη₀, Category.comp_id])
    (by rw [ι₁_comp_assoc, hη₁, Category.assoc])
  refine ⟨φ', ⟨hφ'.1, ?_⟩, fun y e' he' => ?_⟩
  · rw [hφ'.2, ← Category.assoc (lift _ _) (U ▷ _) g, lift_whiskerRight]
    simp only [Category.assoc]
  · obtain ⟨e, he⟩ := hφ.exists_edge y
    obtain ⟨η', hη', huniv⟩ := hη (V.app _ y)
    obtain ⟨e'', he''⟩ := hφ'.exists_edge y
    obtain ⟨s⟩ := key y η' e e'' (hη'.trans (by
      rw [← Category.assoc (lift _ _) (V ▷ _) η, lift_whiskerRight, const_comp])) he he''
    exact (IsUniversalArrow.comp_of_compStruct (H := U) (hu y e he) huniv s).of_eq
      (sliceAt_whiskerRight U g y) rfl (he'.trans he''.symm)

variable [Quasicategory X']

/-- **A universal family composes with a right adjoint of its values.** -/
theorem IsUniversalFamily.exists_comp_rightAdjoint {f : Y ⟶ X} {G : X ⟶ X'} {GR : X' ⟶ X}
    {g : A ⊗ Y.op ⟶ X'} {φ : edgewiseSubdivision.obj Y ⟶ edgewiseSubdivision.obj X'}
    (hu : IsUniversalFamily (f ≫ G) g V φ) (hφ : IsArrowFamily (f ≫ G) g V φ)
    (hG : IsLeftAdjoint G GR) :
    ∃ φ', IsArrowFamily f (g ≫ GR) V φ' ∧ IsUniversalFamily f (g ≫ GR) V φ' := by
  obtain ⟨η, hη₀, hη₁, hη⟩ := hG
  let W := edgewiseSubdivision.obj Y
  let ψ : W ⟶ edgewiseSubdivision.obj X := φ ≫ edgewiseSubdivision.map GR
  have hψop : ψ ≫ toOp X = (toOp Y ≫ opFunctor.map f) ≫ opFunctor.map (G ≫ GR) := by
    simp only [ψ, Category.assoc, map_comp_toOp, reassoc_of% hφ.1, Functor.map_comp]
  obtain ⟨φ', l, l₀, l₁, hop, hself, la, lb⟩ := exists_transport ψ
    (((toOp Y ≫ opFunctor.map f) ▷ Δ[1]) ≫ opCylinder X ≫ opFunctor.map η)
    (fst W Δ[1] ≫ ψ ≫ toSelf X)
    (by rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_opCylinder, ← Functor.map_comp, hη₁, hψop])
    (show _ = toOp Y ≫ opFunctor.map f by
      rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_opCylinder, ← Functor.map_comp, hη₀,
        CategoryTheory.Functor.map_id, Category.comp_id])
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
  have hψself : ψ ≫ toSelf X = lift (toSelf Y ≫ V) (toOp Y) ≫ g ≫ GR := by
    rw [Category.assoc, map_comp_toSelf, reassoc_of% hφ.2]
  refine ⟨φ', ⟨hop, hself.trans hψself⟩, fun y e' he' => ?_⟩
  obtain ⟨e, he⟩ := hφ.exists_edge y
  obtain ⟨η', hη', huniv⟩ := hη (f.app _ y)
  let e₀ : Edge (G.app _ (f.app _ y)) ((sliceAt g y).app _ (V.app _ y)) := e
  have hsl : sliceAt (g ≫ GR) y = sliceAt g y ≫ GR := (Category.assoc _ _ _).symm
  let e'' : Edge (f.app _ y) (GR.app _ ((sliceAt g y).app _ (V.app _ y))) :=
    Edge.mk e'.edge e'.src_eq (e'.tgt_eq.trans (by rw [hsl]; rfl))
  have hz : (e₀.map GR).edge = (ι₀ ≫ l).app _ (idArrow y) := by
    rw [l₀, Edge.map_edge]
    change GR.app _ e.edge = _
    rw [he]
    rfl
  have hp : η'.edge =
      SSet.yonedaEquiv (lift (SSet.const (idArrow y)) (𝟙 Δ[1]) ≫ l ≫ toOp X) := by
    rw [la, hη', ← Category.assoc, lift_whiskerRight, const_comp, NatTrans.comp_app_apply,
      toOp_idArrow, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    refine congrArg (η.app (op ⦋1⦌)) (Prod.ext ?_ ?_)
    · exact congrArg (fun t : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map t.op (f.app _ y))
        (Subsingleton.elim _ _)
    · refine SSet.stdSimplex.ext _ _ fun j => ?_
      fin_cases j <;> rfl
  have hr : (Edge.id (GR.app _ ((sliceAt g y).app _ (V.app _ y)))).edge =
      SSet.yonedaEquiv (lift (SSet.const (idArrow y)) (𝟙 Δ[1]) ≫ l ≫ toSelf X) := by
    rw [lb, hψself, component_fst_comp, Edge.id_edge]
    refine congrArg (X.σ (0 : Fin 1)) ?_
    refine congrArg (GR.app (op ⦋0⦌)) (congrArg (g.app (op ⦋0⦌)) ?_)
    exact Prod.ext (congrArg (V.app _) (target_idArrow' y).symm) ((const_app_vertex _ _).trans
      (toOp_idArrow y).symm)
  obtain ⟨s⟩ : Nonempty (Edge.CompStruct η' (e₀.map GR) e'') := by
    rw [TwoCells.nonempty_compStruct_iff, homMk_eq_of_homotopy l (idArrow y) (e₀.map GR) e'' η'
      (Edge.id _) hz (by rw [l₁]; exact he') hp hr]
    exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
      (V := (truncation 2).obj X) _)).trans (Category.comp_id _))).symm
  exact (IsUniversalArrow.comp_of_compStruct (H := sliceAt g y) huniv (hu y e he) s).of_eq hsl rfl
    rfl

end InfinityCat
