import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ProductCone
import Canon.Lemmas.ComplementaryLemmas.Spectral.CMonBaseChange
import Canon.Lemmas.ComplementaryLemmas.Spectral.CoproductPowers
import Canon.Lemmas.InfinityCat.TwistedArrow.Symmetry

/-!
# Maps into the powers of a commutative monoid object

Let `M` be a commutative monoid object of an infinity-category `D`.  Then the functor
`(Z, ⟨n⟩) ↦ Map(Z, M⟨n⟩)` on `Dᵒᵖ × N(Fin∗)` takes values in commutative monoids of spaces.

Read in the opposite of `D`, these are the maps out of `M⟨n⟩`, the coproduct of `n` copies of
`M⟨1⟩`.

## Main results

* `ComplementaryLemmas.ProductPowers.isColimitCocone_oppositePowers`: the coproducts in the opposite.
* `ComplementaryLemmas.ProductPowers.isCMonValued_mapsInto`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat

noncomputable section

namespace ComplementaryLemmas.ProductPowers

variable {D : SSet.{u}}

/-! ### Discrete diagrams in the opposite -/

/-- The nerve of the category of `n` points is the discrete simplicial set on `n` points. -/
def pointsNerveIso (n : ℕ) : DiscreteDiagram.sset (ULift.{u} (Fin n)) ≅
    nerve (AsSmall.{u} (Discrete (Fin n))) :=
  NatIso.ofComponents (fun d => Equiv.toIso
    { toFun := fun s => ((Functor.const (Fin (d.unop.len + 1))).obj (AsSmall.up.obj ⟨s.down⟩) :
        ComposableArrows (AsSmall.{u} (Discrete (Fin n))) d.unop.len)
      invFun := fun x => ULift.up (AsSmall.down.obj
        ((x : ComposableArrows (AsSmall.{u} (Discrete (Fin n))) d.unop.len).obj 0)).as
      left_inv := fun _ => rfl
      right_inv := fun x => by
        let y : ComposableArrows (AsSmall.{u} (Discrete (Fin n))) d.unop.len := x
        have e (i) : AsSmall.up.obj ⟨(AsSmall.down.obj (y.obj 0)).as⟩ = y.obj i :=
          ULift.ext _ _ (Discrete.ext (Discrete.eq_of_hom
            (AsSmall.down.map (y.map (homOfLE (Fin.zero_le i))))))
        have (a b : AsSmall.{u} (Discrete (Fin n))) : Subsingleton (a ⟶ b) :=
          ⟨fun f g => ULift.ext _ _ (Subsingleton.elim _ _)⟩
        exact Functor.hext (F := (Functor.const _).obj _) (G := y) e fun i j f =>
          Subsingleton.helim (congrArg₂ (· ⟶ ·) (e i) (e j)) _ _ })
    fun _ => rfl

/-- The edge at a vertex of a homotopy read in the opposite. -/
theorem yonedaEquiv_opCylinder {K : SSet.{u}} (H : K ⊗ Δ[1] ⟶ D) (k : K.op _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ opCylinder K ≫ opFunctor.map H) =
      opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const (opObjEquiv k)) (𝟙 Δ[1]) ≫ H)) := by
  refine congrArg (fun z => opObjEquiv.symm (H.app _ z)) (Prod.ext ?_ ?_)
  · exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => K.map φ.op (opObjEquiv k)) (Subsingleton.elim _ _)
  · exact asOrderHom_injective fun l => by fin_cases l <;> rfl

/-! ### The powers in the opposite -/

section Powers

variable (M : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ D)

/-- The functor `M` on finite pointed sets, read in the opposites. -/
def oppositePowers : nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ ⟶ D.op :=
  (nerveOppositeIso _).hom ≫ opFunctor.map M

/-- The functor read twice in the opposites. -/
theorem nerveReverse_oppositePowers :
    nerveReverse _ ≫ opFunctor.map (oppositePowers M) ≫ opFunctorCompOpFunctorIso.hom.app D =
      M := by
  ext n σ
  exact congrArg (fun φ => M.app n (opObjEquiv (φ.app n (opObjEquiv.symm σ))))
    (nerveOppositeIso (AsSmall.{u} FinBasedSet.Skel)).inv_hom_id

/-- The edge `M⟨n⟩ → M⟨1⟩` given by `ρⁱ`. -/
abbrev projectionEdge (n : ℕ) (i : Fin n) :=
  (nerve.edgeMk (AsSmall.up.map (FinBasedSet.rho n i))).map M

variable {M}

/-- The edges `M⟨n⟩ → M⟨1⟩` of a commutative monoid object form a product. -/
theorem isProductCone_projectionEdge (hM : IsSegalCommMonoid M) (n : ℕ) :
    IsProductCone (edgeFan (projectionEdge M n)) := by
  refine (isProductCone_iff_bijective _).2 fun K z => ?_
  have h := (isProductCone_iff_bijective _).1 (hM n) K z
  exact h

/-- **Products are coproducts in the opposite.**  If `M` is a commutative monoid object, then `M⟨n⟩`
is the coproduct of `n` copies of `M⟨1⟩` in the opposite. -/
theorem isColimitCocone_oppositePowers [Quasicategory D] (hM : IsSegalCommMonoid M) (n : ℕ) :
    InfinityCat.IsColimitCocone (nerveCocone (rhoCocone.{u} n) ≫ oppositePowers M)
      ((oppositePowers M).app _ (finPointedOpVertex n)) := by
  obtain ⟨h, h₀, h₁, hh⟩ := DiscreteDiagram.exists_cone fun s : ULift.{u} (Fin n) =>
    projectionEdge M n s.down
  have hlim := (isFinalCone_iff_opCylinder h₀).1
    ((isProductCone_edgeFan_iff_isFinalCone h₀ h₁ hh).1 (isProductCone_projectionEdge hM n))
  have key : (pointsNerveIso n).hom ▷ Δ[1] ≫ nerveCocone (rhoCocone n) ≫ oppositePowers M =
      opCylinder (DiscreteDiagram.sset (ULift.{u} (Fin n))) ≫ opFunctor.map h := by
    refine DiscreteDiagram.cylinder_ext fun s => SSet.yonedaEquiv.injective
      (Eq.trans ?_ (yonedaEquiv_opCylinder h s).symm)
    refine Eq.trans ?_ (congrArg opObjEquiv.symm (hh s)).symm
    rw [lift_whiskerRight_assoc, const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
    refine (congrArg ((oppositePowers M).app _)
      (component_nerveHomotopy (rhoCocone.{u} n).ι (AsSmall.up.obj ⟨s.down⟩))).trans ?_
    exact congrArg (fun z => opObjEquiv.symm (M.app _ z)) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hv : (oppositePowers M).app _ (finPointedOpVertex n) =
      opObjEquiv.symm (M.app _ (finPointedVertex n)) :=
    congrArg (fun z => opObjEquiv.symm (M.app _ z)) (ComposableArrows.ext₀ rfl)
  refine (isColimitCocone_whiskerRight_iff (pointsNerveIso n) _ _ ?_).1 ?_
  · exact (ι₁_nerveCocone_assoc _ _).trans (const_comp _ _)
  · rwa [key, hv]

end Powers

/-! ### Maps into the powers -/

/-- The exchange of sources and targets for twisted arrows. -/
def exchange (D : SSet.{u}) : D.op.op ⊗ D.op ⟶ D.op ⊗ D :=
  lift (snd _ _) (fst _ _ ≫ opFunctorCompOpFunctorIso.hom.app D)

/-- The twisted arrows of `D` and of its opposite. -/
theorem isPullback_flipIso (D : SSet.{u}) : IsPullback (TwistedArrow.flipIso D).hom
    D.op.twistedDiagonal D.twistedDiagonal (exchange D) := by
  have : IsIso (exchange D) := ⟨⟨lift (snd _ _ ≫ opFunctorCompOpFunctorIso.inv.app D) (fst _ _),
    CartesianMonoidalCategory.hom_ext _ _ (by simp [exchange]) (by simp [exchange]),
    CartesianMonoidalCategory.hom_ext _ _ (by simp [exchange]) (by simp [exchange])⟩⟩
  refine IsPullback.of_horiz_isIso ⟨CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, TwistedArrow.flipIso_hom_source, Category.assoc, exchange, lift_fst]
  · rw [Category.assoc, TwistedArrow.flipIso_hom_target, Category.assoc, exchange, lift_snd]
    rfl

/-- Maps into `M⟨n⟩` are maps out of `M⟨n⟩` in the opposite. -/
theorem isPullback_mapsFrom_oppositePowers (M : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ D) :
    IsPullback (pullback.fst _ _ ≫ (TwistedArrow.flipIso D).hom) (mapsFrom (oppositePowers M))
      D.twistedDiagonal (D.op ◁ M) := by
  have h : lift (snd D.op (nerve (AsSmall.{u} FinBasedSet.Skel)) ≫ nerveReverse _ ≫
      opFunctor.map (oppositePowers M)) (fst _ _) ≫ exchange D = D.op ◁ M := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [exchange, Category.assoc, lift_fst, lift_snd, whiskerLeft_fst]
    · rw [exchange, Category.assoc, lift_snd, lift_fst_assoc, whiskerLeft_snd, Category.assoc,
        Category.assoc, nerveReverse_oppositePowers]
  exact h ▸ (IsPullback.of_hasPullback _ _).paste_horiz (isPullback_flipIso D)

/-- **Maps into the powers of a commutative monoid object.**  If `M` is a commutative monoid object,
the functor `(Z, ⟨n⟩) ↦ Map(Z, M⟨n⟩)` takes values in commutative monoids. -/
theorem isCMonValued_mapsInto [Quasicategory D] {M : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ D}
    (hM : IsSegalCommMonoid M) {T : SSet.{u}} {j : T ⟶ edgewiseSubdivision.obj D}
    {X : T ⟶ D.op ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)}
    (hX : IsPullback j X D.twistedDiagonal (D.op ◁ M)) : IsCMonValued X := by
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  have h := isPullback_mapsFrom_oppositePowers M
  refine isCMonValued_of_isPullback (G := 𝟙 _) (j := h.lift j X hX.w) ?_
    (isCMonValued_mapsFrom _ (isColimitCocone_oppositePowers hM))
  rw [id_whiskerRight]
  refine IsPullback.of_right (h₁₂ := pullback.fst _ _ ≫ (TwistedArrow.flipIso D).hom)
    (h₂₂ := D.op ◁ M) (v₁₃ := D.twistedDiagonal) ?_ ?_ h
  · rwa [h.lift_fst, Category.id_comp]
  · rw [h.lift_snd, Category.comp_id]

end ComplementaryLemmas.ProductPowers

end
