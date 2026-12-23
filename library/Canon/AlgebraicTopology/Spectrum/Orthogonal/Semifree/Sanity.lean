import Canon.AlgebraicTopology.Spectrum.Orthogonal.Semifree

/-!
# Tests for semifree orthogonal spectra

* The universal property: the functor is left adjoint to evaluation at `V`, and a based equivariant map `f : A → X(V)` extends to exactly one morphism
  of spectra, which sends `Id ∧ a` to `f a`.
* Below the dimension of `V` every level is a single point.
* The product is balanced over `G`, and a morphism of based spaces acts on the second factor.
* The wedge is collapsed: `x ∧ a` is the base point when `a` is.
* The structure map of an embedding `(ψ, w)` sends `(φ, v) ∧ a` to `(ψ φ, ψ v + w) ∧ a`; at the
  zero representation and `A = S⁰` the vector `1` carries `0 ∧ pt` to `1 ∧ pt`, not to `-1 ∧ pt`.
* For the compact Lie group `ℤˣ` and `A = S⁰`: on the sign line `-Id ∧ pt` and `Id ∧ pt` agree, on
  the trivial line they differ, and neither is the base point.
-/

noncomputable section

namespace SemifreeSanity

open CategoryTheory MonoidalCategory Module OrthogonalSpectrum OrthogonalEmbeddingSpace
open scoped OnePoint

variable {G : Type} [Group G] [TopologicalSpace G] (V : GInnerProductSpace.{0, 0} G)

/-- The isometries `ρ(g)` of a representation depend continuously on `g` as points of
`O(V, V)`. -/
theorem continuous_rhoPt : Continuous (rhoPt (V := repIndex V) V.act) := by
  have h : Continuous fun g => ((V.act g).toContinuousLinearEquiv.toContinuousLinearMap :
      V.carrier →L[ℝ] V.carrier) := continuous_clm_apply.2 fun x => V.continuous_act x
  exact OnePoint.continuous_coe.comp ((h.prodMk continuous_const).subtype_mk _)

/-- Evaluation at a representation `V`: an orthogonal spectrum `X` goes to the based space
`X(V)` with the continuous action of `G` through `V`. -/
def evalRep : CoordinateFreeOrthogonalSpectrum.{0} ⥤ ContAction.Based G where
  obj X := Under.mk (Y := (⟨((coordinateFreeLevelGSpace (V := repIndex V) V.act).obj X).right,
      ⟨(X.continuous_act (repIndex V) (repIndex V)).comp (continuous_snd.prodMk
        ((continuous_rhoPt V).comp continuous_fst))⟩⟩ :
        ContAction TopCat.{0} G))
    (ObjectProperty.homMk
      { hom := TopCat.ofHom (ContinuousMap.const _ (X.base (repIndex V)))
        comm := fun _ => TopCat.ext fun _ => (X.act_base _ _ _).symm })
  map φ := Under.homMk
    (ObjectProperty.homMk ((coordinateFreeLevelGSpace (V := repIndex V) V.act).map φ).right)
    (ObjectProperty.hom_ext _ (Action.Hom.ext (TopCat.ext fun _ => φ.f_base (repIndex V))))

/-- Based maps into `evalRep V` are the based maps of the underlying objects with actions. -/
def evalRepHomEquiv (A : ContAction.Based G) (X : CoordinateFreeOrthogonalSpectrum.{0}) :
    ((basedAction G).obj A ⟶ (coordinateFreeLevelGSpace (V := repIndex V) V.act).obj X) ≃
      (A ⟶ (evalRep V).obj X) where
  toFun f := Under.homMk (ObjectProperty.homMk f.right)
    (ObjectProperty.hom_ext _ (Action.Hom.ext (TopCat.ext fun _ => ConcreteCategory.congr_hom
      (congrArg Action.Hom.hom (Under.w f)) PUnit.unit)))
  invFun f := Under.homMk f.right.hom
    (Action.Hom.ext (TopCat.ext fun _ => ConcreteCategory.congr_hom
      (congrArg (fun h => h.hom.hom) (Under.w f)) PUnit.unit))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The semifree functor is left adjoint to evaluation at the representation. -/
def semifreeAdjunction : semifree V ⊣ evalRep V :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A X =>
        ((semifreeSmashAdjunction (V := repIndex V) V.act).homEquiv _ X).trans
          (evalRepHomEquiv V A X)
      homEquiv_naturality_left_symm := fun α g =>
        (semifreeSmashAdjunction (V := repIndex V) V.act).homEquiv_naturality_left_symm
          ((basedAction G).map α) ((evalRepHomEquiv V _ _).symm g)
      homEquiv_naturality_right := fun φ ψ =>
        congrArg (evalRepHomEquiv V _ _)
          ((semifreeSmashAdjunction (V := repIndex V) V.act).homEquiv_naturality_right φ ψ) }

/-- A based equivariant map `f : A → X(V)` is the restriction along `a ↦ Id ∧ a` of exactly one
morphism `F_{G,V}A → X`. -/
theorem existsUnique_extension (A : ContAction.Based G)
    (X : CoordinateFreeOrthogonalSpectrum.{0}) (f : A ⟶ (evalRep V).obj X) :
    ∃! φ : (semifree V).obj A ⟶ X, ∀ a : A.right.obj.V,
      φ.f (repIndex V) (semifreeMk V (OrthogonalEmbeddingSpace.id V.carrier) a) =
        f.right.hom.hom a := by
  refine ⟨((semifreeAdjunction V).homEquiv A X).symm f, fun a => ?_, fun φ hφ => ?_⟩
  · exact congrArg (fun h : A ⟶ (evalRep V).obj X => h.right.hom.hom a)
      (((semifreeAdjunction V).homEquiv A X).apply_symm_apply f)
  · refine ((semifreeAdjunction V).homEquiv A X).eq_symm_apply.2 ?_
    exact Under.UnderMorphism.ext (ObjectProperty.hom_ext _ (Action.Hom.ext (TopCat.ext hφ)))

/-- Below the dimension of `V` a value of a semifree spectrum is one point. -/
theorem subsingleton_of_finrank_lt (A : ContAction.Based G) (W : LinearIsometryEquivCat.{0})
    (h : finrank ℝ W.carrier < finrank ℝ V.carrier) :
    Subsingleton (((semifree V).obj A).X W) := by
  have hx : ∀ x : OrthogonalEmbeddingSpace V.carrier W.carrier, x = ∞ := fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p =>
      exact absurd (LinearMap.finrank_le_finrank_of_injective (injective_of_mem p)) (not_le.2 h)
  refine ⟨fun a b => ?_⟩
  obtain ⟨⟨x, a⟩⟩ := a
  obtain ⟨⟨y, b⟩⟩ := b
  rw [hx x, hx y]
  exact (Quot.sound (.infty a)).trans (Quot.sound (.infty b)).symm

/-- The product is taken over `G`: `(x ∘ g) ∧ a = x ∧ g a`. -/
theorem semifreeMk_balanced (A : ContAction.Based G) (W : LinearIsometryEquivCat.{0}) (g : G)
    (x : OrthogonalEmbeddingSpace V.carrier W.carrier) (a : A.right.obj.V) :
    semifreeMk V (precomp (V.act g) x) a = semifreeMk V x ((A.right.obj.ρ g).hom a) :=
  Quot.sound (SmashRel.orbit (ρ := V.act) (A := (basedAction G).obj A) g x a)

/-- A morphism `α` of based spaces sends `x ∧ a` to `x ∧ α a`. -/
theorem semifree_map_semifreeMk {A A' : ContAction.Based G} (α : A ⟶ A')
    (W : LinearIsometryEquivCat.{0}) (x : OrthogonalEmbeddingSpace V.carrier W.carrier)
    (a : A.right.obj.V) :
    ((semifree V).map α).f W (semifreeMk V x a) = semifreeMk V x (α.right.hom.hom a) :=
  congrArg (fun z => Quot.mk _ (z, α.right.hom.hom a)) (id_comp' x)

/-- `x ∧ * = *`: pairs with the base point of `A` are collapsed. -/
theorem semifreeMk_pt (A : ContAction.Based G) (W : LinearIsometryEquivCat.{0})
    (x : OrthogonalEmbeddingSpace V.carrier W.carrier) :
    semifreeMk V x (ContAction.Based.pt A) = ((semifree V).obj A).base W :=
  Quot.sound (SmashRel.base (ρ := V.act) (A := (basedAction G).obj A) x)

/-- The structure map of `(ψ, w) : W → W'` sends `(φ, v) ∧ a` to `(ψ φ, ψ v + w) ∧ a`. -/
theorem structureMap_semifreeMk (A : ContAction.Based G) {W W' : LinearIsometryEquivCat.{0}}
    (p : OrthogonalComplementBundle V.carrier W.carrier)
    (q : OrthogonalComplementBundle W.carrier W'.carrier)
    (r : OrthogonalComplementBundle V.carrier W'.carrier)
    (hφ : ∀ u, r.1.1 u = q.1.1 (p.1.1 u)) (hv : r.1.2 = q.1.1 p.1.2 + q.1.2) (a : A.right.obj.V) :
    ((semifree V).obj A).act W W' (semifreeMk V (OnePoint.some p) a)
        (OnePoint.some q) =
      semifreeMk V (OnePoint.some r) a := by
  refine congrArg (fun y => Quot.mk _ (y, a)) ?_
  exact congrArg OnePoint.some
    (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun u => (hφ u).symm) hv.symm))

/-! ### An example -/

/-- The sign representation of `ℤˣ` on the line. -/
def signLine : GInnerProductSpace.{0, 0} ℤˣ where
  carrier := ℝ
  act :=
    { toFun g := if g = 1 then 1 else LinearIsometryEquiv.neg ℝ
      map_one' := if_pos rfl
      map_mul' a b := by
        rcases Int.units_eq_one_or a with rfl | rfl <;>
          rcases Int.units_eq_one_or b with rfl | rfl <;>
            refine LinearIsometryEquiv.ext fun x => ?_ <;> simp }
  continuous_act _ := continuous_of_discreteTopology

/-- The trivial representation of `ℤˣ` on the line. -/
def trivialLine : GInnerProductSpace.{0, 0} ℤˣ where
  carrier := ℝ
  act := 1
  continuous_act _ := continuous_const

/-- The based space `S⁰` with the trivial action. -/
abbrev zeroSphere : ContAction.Based ℤˣ :=
  ContAction.addBasepoint.obj (ContAction.trivial ℤˣ (TopCat.of PUnit))

/-- The isometry `-Id` of the line as a point of `O(ℝ, ℝ)`. -/
def negPoint : OrthogonalEmbeddingSpace ℝ ℝ :=
  precomp (LinearIsometryEquiv.neg ℝ) (OrthogonalEmbeddingSpace.id ℝ)

/-- On the sign line `-Id ∧ pt = Id ∧ pt`. -/
theorem signLine_identifies :
    semifreeMk signLine (A := zeroSphere) (W := repIndex signLine) negPoint (Sum.inl PUnit.unit) =
      semifreeMk signLine (A := zeroSphere) (W := repIndex signLine)
        (OrthogonalEmbeddingSpace.id ℝ) (Sum.inl PUnit.unit) := by
  have hg : signLine.act (-1) = LinearIsometryEquiv.neg ℝ :=
    if_neg (t := (1 : signLine.carrier ≃ₗᵢ[ℝ] signLine.carrier))
      (show (-1 : ℤˣ) ≠ 1 by decide)
  have h := semifreeMk_balanced signLine zeroSphere (repIndex signLine) (-1)
    (OrthogonalEmbeddingSpace.id ℝ) (Sum.inl PUnit.unit)
  rw [hg] at h
  exact h

/-- On the trivial line `-Id ∧ pt` and `Id ∧ pt` differ, and `Id ∧ pt` is not the base point: the
spectrum is not trivial and no more is identified than the action asks. -/
theorem trivialLine_separates :
    semifreeMk trivialLine (A := zeroSphere) (W := repIndex trivialLine) negPoint (Sum.inl PUnit.unit) ≠
      semifreeMk trivialLine (A := zeroSphere) (W := repIndex trivialLine)
        (OrthogonalEmbeddingSpace.id ℝ) (Sum.inl PUnit.unit) ∧
    semifreeMk trivialLine (A := zeroSphere) (W := repIndex trivialLine)
        (OrthogonalEmbeddingSpace.id ℝ) (Sum.inl PUnit.unit) ≠
      ((semifree trivialLine).obj zeroSphere).base (repIndex trivialLine) := by
  let F : OrthogonalEmbeddingSpace ℝ ℝ × (PUnit ⊕ PUnit) → OrthogonalEmbeddingSpace ℝ ℝ :=
    fun p => p.2.elim (fun _ => p.1) fun _ => ∞
  have hF : ∀ r s, SmashRel (W := ℝ) (trivialLine.act) ((basedAction ℤˣ).obj zeroSphere) r s →
      F r = F s := by
    intro r s h
    induction h using SmashRel.casesGenerators with
    | orbit g x a =>
      have hx : precomp (trivialLine.act g) x = x := by
        induction x using OnePoint.rec with
        | infty => rfl
        | coe p => exact congrArg OnePoint.some (Subtype.ext (Prod.ext
            (ContinuousLinearMap.ext fun _ => rfl) rfl))
      rw [hx]
      rcases a with _ | _ <;> rfl
    | infty a => rcases a with _ | _ <;> rfl
    | base x => rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : negPoint = OrthogonalEmbeddingSpace.id ℝ := congrArg (Quot.lift F hF) h
    have h1 := congrArg (fun q : OrthogonalComplementBundle ℝ ℝ => q.1.1 1)
      (OnePoint.coe_injective h')
    change -(1 : ℝ) = 1 at h1
    norm_num at h1
  · exact OnePoint.coe_ne_infty _ (congrArg (Quot.lift F hF) h)

/-- The zero representation of `ℤˣ`. -/
def zeroRep : GInnerProductSpace.{0, 0} ℤˣ where
  carrier := EuclideanSpace ℝ (Fin 0)
  act := 1
  continuous_act _ := continuous_const

/-- The vector `t` of the line, orthogonal to the image of the zero space. -/
def sphereVec (t : ℝ) : OrthogonalComplementBundle (EuclideanSpace ℝ (Fin 0)) ℝ :=
  ⟨(0, t), fun v => by rw [Subsingleton.elim v 0]; simp, fun _ => by simp⟩

/-- At the zero representation the structure maps are those of a suspension spectrum: the vector
`1` of the line carries `0 ∧ pt` of level `0` to `1 ∧ pt`. -/
theorem zeroRep_structureMap :
    ((semifree zeroRep).obj zeroSphere).act (repIndex zeroRep) ⟨ℝ⟩
        (semifreeMk zeroRep (W := repIndex zeroRep)
          (OrthogonalEmbeddingSpace.id (EuclideanSpace ℝ (Fin 0))) (Sum.inl PUnit.unit))
        (OnePoint.some (sphereVec 1)) =
      semifreeMk zeroRep (A := zeroSphere) (W := ⟨ℝ⟩) (OnePoint.some (sphereVec 1))
        (Sum.inl PUnit.unit) := by
  refine structureMap_semifreeMk zeroRep zeroSphere (W := repIndex zeroRep) (W' := ⟨ℝ⟩)
    ⟨(ContinuousLinearMap.id ℝ zeroRep.carrier, 0), fun _ => rfl, fun _ => inner_zero_right _⟩
    (sphereVec 1) (sphereVec 1) (fun _ => ?_) ?_ _
  · rfl
  · change (1 : ℝ) = 0 + 1
    rw [zero_add]

end SemifreeSanity

end
