import Canon.AlgebraicTopology.SimplicialSet.CategoryOfSimplices
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace SSet.CategoryOfSimplices.Sanity

universe w v u

open CategoryTheory Limits Opposite Simplicial

/-- The identity functor is a discrete right fibration. -/
theorem isDiscreteRightFibration_id (B : Type u) [Category.{v} B] :
    (𝟭 B).IsDiscreteRightFibration := by
  intro x' f
  obtain ⟨c, ⟨⟨⟩⟩, h⟩ := f
  refine ⟨Over.mk h, rfl, ?_⟩
  rintro ⟨d, ⟨⟨⟩⟩, g⟩ hg
  cases hg
  rfl

/-- The Grothendieck projection `πOp W : W.Elementsᵒᵖ ⥤ C` of a presheaf is a discrete right
fibration. -/
theorem isDiscreteRightFibration_πOp {C : Type u} [Category.{v} C] (W : Cᵒᵖ ⥤ Type w) :
    (CategoryOfElements.πOp W).IsDiscreteRightFibration := by
  rintro ⟨⟨⟨c'⟩, w'⟩⟩ ⟨c, ⟨⟨⟩⟩, h⟩
  refine ⟨Over.mk (Y := op (W.elementsMk (op c) (W.map h.op w')))
    (CategoryOfElements.homMk (W.elementsMk (op c') w') _ h.op rfl).op, rfl, ?_⟩
  rintro ⟨⟨⟨⟨d⟩, s⟩⟩, ⟨⟨⟩⟩, g⟩ hg
  cases hg
  obtain ⟨⟨⟨φ⟩, hφ⟩⟩ := g
  obtain ⟨φ, rfl⟩ : ∃ φ' : d ⟶ c', φ' = φ := ⟨φ, rfl⟩
  change W.map (op φ) w' = s at hφ
  induction hφ
  rfl

/-- The functor from the walking arrow `Fin 2` to the point is not a discrete right fibration:
`𝟙 : * ⟶ *` has the two lifts `0 ⟶ 1` and `𝟙₁` with codomain `1`. -/
theorem not_isDiscreteRightFibration_toPoint :
    ¬ ((Functor.const (Fin 2)).obj (Discrete.mk PUnit.unit)).IsDiscreteRightFibration := by
  intro h
  obtain ⟨g, -, hu⟩ := h 1 (Over.mk (𝟙 _))
  have h0 := hu (Over.mk (homOfLE (by decide : (0 : Fin 2) ≤ 1))) rfl
  have h1 := hu (Over.mk (𝟙 (1 : Fin 2))) rfl
  exact absurd (congrArg (fun t : Over (1 : Fin 2) ↦ t.left) (h0.trans h1.symm)) (by decide)

/-- The face `δ₁ : ⦋0⦌ ⟶ ⦋1⦌` is a morphism `(⦋0⦌, d₁e) ⟶ (⦋1⦌, e)` of `ΔX`, over `δ₁`. -/
theorem exists_face_hom (X : SSet.{u}) (e : X _⦋1⦌) :
    ∃ φ : (op (X.elementsMk (op ⦋0⦌) (X.δ 1 e)) : X.CategoryOfSimplices) ⟶
      op (X.elementsMk (op ⦋1⦌) e), (CategoryOfSimplices.forget X).map φ = SimplexCategory.δ 1 :=
  ⟨(CategoryOfElements.homMk _ _ (SimplexCategory.δ 1).op rfl).op, rfl⟩

/-- There is no morphism in `ΔΔ[1]` from the nondegenerate edge to a vertex. -/
theorem isEmpty_hom_edge_vertex (v : Δ[1] _⦋0⦌) :
    IsEmpty ((op (Δ[1].elementsMk (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) :
      Δ[1].CategoryOfSimplices) ⟶ op (Δ[1].elementsMk (op ⦋0⦌) v)) := by
  refine ⟨fun φ ↦ ?_⟩
  have h : φ.unop.1.unop ≫ stdSimplex.objEquiv v = 𝟙 ⦋1⦌ :=
    congrArg stdSimplex.objEquiv φ.unop.2
  have h0 := congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ (f.toOrderHom 0).val) h
  have h1 := congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ (f.toOrderHom 1).val) h
  have hs : φ.unop.1.unop.toOrderHom 0 = φ.unop.1.unop.toOrderHom 1 :=
    Subsingleton.elim (α := Fin 1) _ _
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, hs,
    SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq] at h0 h1
  exact absurd (h0.symm.trans h1) (by decide)

section Source

variable {D : Type u} [SmallCategory D] {a b : D} (f : a ⟶ b)

/-- `S` sends the composable string `a ⟶ b` to its source `a`. -/
theorem nerveSimplicesSource_obj_mk₁ :
    (nerveSimplicesSource D).obj (op ((nerve D).elementsMk (op ⦋1⦌) (ComposableArrows.mk₁ f))) =
      op a :=
  rfl

/-- The face `d⁰ : (⦋0⦌, b) ⟶ (⦋1⦌, a ⟶ b)` of `el(ND)`. -/
def faceZero : (op ((nerve D).elementsMk (op ⦋0⦌) (ComposableArrows.mk₀ b)) :
    (nerve D).CategoryOfSimplices) ⟶ op ((nerve D).elementsMk (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
  (CategoryOfElements.homMk _ _ (SimplexCategory.δ 0).op
    (by refine ComposableArrows.ext₀ ?_; rfl)).op

/-- `S` is contravariant: it sends the face `d⁰` to the arrow `f : a ⟶ b` itself, read in `Dᵒᵖ`. -/
theorem nerveSimplicesSource_map_faceZero :
    ((nerveSimplicesSource D).map (faceZero f)).unop = f :=
  Category.comp_id f

end Source

/-- A constant homological coefficient system is locally constant. -/
theorem isLocallyConstant_const (X : SSet.{u}) (A : AddCommGrpCat.{u}) :
    HomologicalCoefficientSystem.IsLocallyConstant ((Functor.const X.Elements).obj A) := by
  intro a b f
  dsimp
  infer_instance

/-- The functor `ℤ ⟶ 0` on the walking arrow. -/
noncomputable abbrev intToZero : Fin 2 ⥤ AddCommGrpCat.{0} :=
  ComposableArrows.mk₁ (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of PUnit)

/-- The face `(⦋1⦌, 0 ⟶ 1) ⟶ (⦋0⦌, 1)` of `(nerve (Fin 2)).Elements`. -/
def edgeToTarget : (nerve (Fin 2)).elementsMk (op ⦋1⦌)
    (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))) ⟶
      (nerve (Fin 2)).elementsMk (op ⦋0⦌) (ComposableArrows.mk₀ 1) :=
  CategoryOfElements.homMk _ _ (SimplexCategory.δ 0).op
    (by refine ComposableArrows.ext₀ ?_; rfl)

/-- The coefficient system on `N(Fin 2)` induced by `ℤ ⟶ 0` is not locally constant: it sends
the face `(⦋1⦌, 0 ⟶ 1) ⟶ (⦋0⦌, 1)` to `ℤ ⟶ 0`. -/
theorem not_isLocallyConstant_intToZero :
    ¬ (nerveCoefficientSystem intToZero).IsLocallyConstant := by
  intro h
  have := h edgeToTarget
  have hb :=
    ConcreteCategory.bijective_of_isIso ((nerveCoefficientSystem intToZero).map edgeToTarget)
  exact (by decide : (1 : ℤ) ≠ 0) (hb.1 (a₁ := (1 : ℤ)) (a₂ := 0) rfl)

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}

/-- The homology of the empty simplicial set with any coefficients vanishes. -/
theorem isZero_homology_empty (F : emptySSet.{u}.HomologicalCoefficientSystem) (n : ℕ) :
    IsZero (F.homology n) := by
  have hc := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
    ((CategoryOfElements.π emptySSet.{u}).leftKanExtension F)
    ((CategoryOfElements.π emptySSet.{u}).leftKanExtensionUnit F) (op ⦋n⦌)
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    ((IsZero.iff_id_eq_zero _).2 (hc.hom_ext fun j ↦ (j.left.2 : PEmpty).elim))

/-- The cohomology of the empty simplicial set with any coefficients vanishes. -/
theorem isZero_cohomology_empty (F : emptySSet.{u}.CohomologicalCoefficientSystem) (n : ℕ) :
    IsZero (F.cohomology n) := by
  have hc := Functor.isPointwiseRightKanExtensionOfIsRightKanExtension
    ((CategoryOfSimplices.forget emptySSet.{u}).rightKanExtension F)
    ((CategoryOfSimplices.forget emptySSet.{u}).rightKanExtensionCounit F) ⦋n⦌
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    ((IsZero.iff_id_eq_zero _).2 (hc.hom_ext fun j ↦ (j.right.unop.2 : PEmpty).elim))

section Fibre

variable {X : SSet.{u}} (n : SimplexCategory)

/-- The fibre `Xₙ` of `π X : X.Elements ⥤ Δᵒᵖ` over `op n`, inside the comma category. -/
abbrev fibreToCostructuredArrow :
    Discrete (X.obj (op n)) ⥤ CostructuredArrow (CategoryOfElements.π X) (op n) :=
  Discrete.functor fun a ↦ CostructuredArrow.mk (Y := X.elementsMk (op n) a) (𝟙 (op n))

instance (d : CostructuredArrow (CategoryOfElements.π X) (op n)) :
    Subsingleton (StructuredArrow d (fibreToCostructuredArrow n)) := by
  constructor
  rintro ⟨⟨⟩, ⟨a⟩, g⟩ ⟨⟨⟩, ⟨a'⟩, g'⟩
  have hg : g.left.1 = d.hom := (Category.comp_id _).symm.trans (CostructuredArrow.w g)
  have hg' : g'.left.1 = d.hom := (Category.comp_id _).symm.trans (CostructuredArrow.w g')
  have ha : a = X.map d.hom d.left.2 := by rw [← hg]; exact g.left.2.symm
  have ha' : a' = X.map d.hom d.left.2 := by rw [← hg']; exact g'.left.2.symm
  subst ha ha'
  congr
  exact CostructuredArrow.hom_ext _ _ (Subtype.ext (hg.trans hg'.symm))

/-- `π X` is a discrete opfibration, so its fibre is final in each comma category. -/
instance : (fibreToCostructuredArrow (X := X) n).Final where
  out d := by
    have : Nonempty (StructuredArrow d (fibreToCostructuredArrow n)) :=
      ⟨StructuredArrow.mk (Y := ⟨X.map d.hom d.left.2⟩)
        (CostructuredArrow.homMk ⟨d.hom, rfl⟩ (Category.comp_id _))⟩
    infer_instance

/-- Dugger's formula: `(simplicialObject F)ₙ ≅ ⊕_{a ∈ Xₙ} F(n, a)`. This separates the left Kan
extension from the zero functor and from a product. -/
theorem nonempty_simplicialObject_obj_iso (F : X.HomologicalCoefficientSystem) :
    Nonempty (F.simplicialObject.obj (op n) ≅
      ∐ fun a : X.obj (op n) ↦ F.obj (X.elementsMk (op n) a)) :=
  ⟨((Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _
      ((CategoryOfElements.π X).leftKanExtensionUnit F) (op n)).isoColimit) ≪≫
    (Functor.Final.colimitIso (fibreToCostructuredArrow n) _).symm ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)⟩

/-- The fibre `Xₙ` of `πOp X : ΔX ⥤ Δ` over `n`, inside the comma category. -/
abbrev fibreToStructuredArrow :
    Discrete (X.obj (op n)) ⥤ StructuredArrow n (CategoryOfSimplices.forget X) :=
  Discrete.functor fun a ↦ StructuredArrow.mk (Y := op (X.elementsMk (op n) a)) (𝟙 n)

instance (d : StructuredArrow n (CategoryOfSimplices.forget X)) :
    Subsingleton (CostructuredArrow (fibreToStructuredArrow n) d) := by
  constructor
  rintro ⟨⟨a⟩, ⟨⟩, g⟩ ⟨⟨a'⟩, ⟨⟩, g'⟩
  have hg : g.right.unop.1 = d.hom.op :=
    Quiver.Hom.unop_inj ((Category.id_comp _).symm.trans (StructuredArrow.w g))
  have hg' : g'.right.unop.1 = d.hom.op :=
    Quiver.Hom.unop_inj ((Category.id_comp _).symm.trans (StructuredArrow.w g'))
  have ha : a = X.map d.hom.op d.right.unop.2 := by rw [← hg]; exact g.right.unop.2.symm
  have ha' : a' = X.map d.hom.op d.right.unop.2 := by rw [← hg']; exact g'.right.unop.2.symm
  subst ha ha'
  congr
  exact StructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (Subtype.ext (hg.trans hg'.symm)))

/-- Dually, the fibre of `πOp X` is initial in each comma category. -/
instance : (fibreToStructuredArrow (X := X) n).Initial where
  out d := by
    have : Nonempty (CostructuredArrow (fibreToStructuredArrow n) d) :=
      ⟨CostructuredArrow.mk (Y := ⟨X.map d.hom.op d.right.unop.2⟩)
        (StructuredArrow.homMk (CategoryOfElements.homMk d.right.unop _ d.hom.op rfl).op
          (Category.id_comp _))⟩
    infer_instance

/-- Dugger's formula: `(cosimplicialObject F)ⁿ ≅ ∏_{a ∈ Xₙ} F(n, a)`. This separates the right Kan
extension from the zero functor and from a coproduct. -/
theorem nonempty_cosimplicialObject_obj_iso (F : X.CohomologicalCoefficientSystem) :
    Nonempty (F.cosimplicialObject.obj n ≅
      ∏ᶜ fun a : X.obj (op n) ↦ F.obj (op (X.elementsMk (op n) a))) :=
  ⟨((Functor.isPointwiseRightKanExtensionOfIsRightKanExtension _
      ((CategoryOfSimplices.forget X).rightKanExtensionCounit F) n).isoLimit) ≪≫
    (Functor.Initial.limitIso (fibreToStructuredArrow n) _).symm ≪≫
    HasLimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)⟩

end Fibre

/-- In `tw (Fin 2)` there is a morphism `𝟙₀ ⟶ (0 ⟶ 1)`, given by `(𝟙₀, 0 ⟶ 1)`. -/
theorem nonempty_twistedArrow_id_hom :
    Nonempty (((Functor.hom (Fin 2)).elementsMk (op 0, 0) (𝟙 (0 : Fin 2)) : TwistedArrow (Fin 2)) ⟶
      (Functor.hom (Fin 2)).elementsMk (op 0, 1) (homOfLE (by decide))) :=
  ⟨CategoryOfElements.homMk _ _ (𝟙 (op (0 : Fin 2)), homOfLE (by decide))
    (Subsingleton.elim (α := ((0 : Fin 2) ⟶ 1)) _ _)⟩

/-- In `tw (Fin 2)` there is no morphism `(0 ⟶ 1) ⟶ 𝟙₀`: it would need `1 ⟶ 0`. -/
theorem isEmpty_twistedArrow_hom_id :
    IsEmpty (((Functor.hom (Fin 2)).elementsMk (op 0, 1) (homOfLE (by decide)) :
      TwistedArrow (Fin 2)) ⟶ (Functor.hom (Fin 2)).elementsMk (op 0, 0) (𝟙 (0 : Fin 2))) :=
  ⟨fun φ ↦ absurd (leOfHom φ.1.2) (by decide)⟩

/-- The twisted arrow category of the point is a point. -/
theorem subsingleton_twistedArrow_point : Subsingleton (TwistedArrow (Discrete PUnit.{u + 1})) :=
  ⟨fun ⟨⟨⟨⟨⟨⟩⟩⟩, ⟨⟨⟩⟩⟩, x⟩ ⟨⟨⟨⟨⟨⟩⟩⟩, ⟨⟨⟩⟩⟩, y⟩ ↦ Sigma.ext rfl (heq_of_eq
    (Subsingleton.elim (α := Discrete.mk PUnit.unit.{u + 1} ⟶ Discrete.mk PUnit.unit) x y))⟩

/-- The coefficient system on `N(Fin 2)` induced by `ℤ ⟶ 0`, written out, is not locally constant:
it sends the face `(⦋1⦌, 0 ⟶ 1) ⟶ (⦋0⦌, 1)` to `ℤ ⟶ 0`. Catches a predicate that holds of
every coefficient system.
Catalogue: ht-def-local-coefficient-system-2. -/
theorem not_isLocallyConstant_mk₁_int_zero :
    ¬ (nerveCoefficientSystem (ComposableArrows.mk₁
      (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of PUnit))).IsLocallyConstant := by
  intro h
  have := h edgeToTarget
  have hb := ConcreteCategory.bijective_of_isIso
    ((nerveCoefficientSystem
      (ComposableArrows.mk₁ (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of PUnit))).map edgeToTarget)
  exact (by decide : (1 : ℤ) ≠ 0) (hb.1 (a₁ := (1 : ℤ)) (a₂ := 0) rfl)

/-- `tw (Fin 2)` has an object receiving a map from every object: `0 ⟶ 1`, reached from
`f : i ⟶ j` by `(0 ⟶ i, j ⟶ 1)`. Its opposite has no such object (it would need `1 ⟶ 0`), so this
catches the opposite variance.
Catalogue: ht-con-twisted-arrow-category. -/
theorem exists_twistedArrow_fin_two_forall_nonempty_hom :
    ∃ t : TwistedArrow (Fin 2), ∀ a : TwistedArrow (Fin 2), Nonempty (a ⟶ t) :=
  ⟨(Functor.hom (Fin 2)).elementsMk (op 0, 1) (homOfLE (by decide)), fun a ↦
    ⟨CategoryOfElements.homMk _ _
      ((homOfLE (Fin.zero_le a.1.1.unop)).op, homOfLE (Fin.le_last a.1.2))
      (Subsingleton.elim (α := ((0 : Fin 2) ⟶ 1)) _ _)⟩⟩

/-- The sign action of `ℤˣ` on `ℤ` induces, on the nerve of `SingleObj ℤˣ`, a locally constant
system with monodromy `-1`, which is not isomorphic to a constant system. Catches the error
of reading locally constant as constant.
Catalogue: ht-def-local-coefficient-system-2. -/
theorem isLocallyConstant_nerveCoefficientSystem_sign :
    (nerveCoefficientSystem
      ({ obj := fun _ ↦ AddCommGrpCat.of ℤ
         map := fun (u : ℤˣ) ↦ AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom ℤ u)
         map_id := fun _ ↦ by ext; exact one_smul ℤˣ (1 : ℤ)
         map_comp := fun (u v : ℤˣ) ↦ by ext; exact mul_smul v u (1 : ℤ) } :
        SingleObj ℤˣ ⥤ AddCommGrpCat.{0})).IsLocallyConstant := by
  intro a b f
  unfold nerveCoefficientSystem
  rw [Functor.comp_map]
  exact Functor.map_isIso _ _

/-- With constant coefficients `ℤ/2` on `Δ[1]`, `C⁰ = ∏_{a ∈ Δ[1]₀} ℤ/2` has four elements. The left
Kan extension along `forget` would give the colimit over `ΔΔ[1]`, which has the terminal object
`(⦋1⦌, id)`, so two elements. Catches `⊕`-type (colimit) cochains in place of `∏`.
Catalogue: ht-def-cohomology-with-local-coefficients-2. -/
theorem natCard_cosimplicialObject_const_zmod_two :
    Nat.card ((SSet.CohomologicalCoefficientSystem.cosimplicialObject
      ((Functor.const Δ[1].CategoryOfSimplices).obj (AddCommGrpCat.of (ZMod 2)))).obj ⦋0⦌) = 4 := by
  have e' : (SSet.CohomologicalCoefficientSystem.cosimplicialObject
      ((Functor.const Δ[1].CategoryOfSimplices).obj (AddCommGrpCat.of (ZMod 2)))).obj ⦋0⦌ ≅
        AddCommGrpCat.of (Δ[1] _⦋0⦌ → ZMod 2) :=
    (Functor.isPointwiseRightKanExtensionOfIsRightKanExtension _
      ((CategoryOfSimplices.forget Δ[1]).rightKanExtensionCounit
        ((Functor.const Δ[1].CategoryOfSimplices).obj (AddCommGrpCat.of (ZMod 2)))) ⦋0⦌).isoLimit ≪≫
    (Functor.Initial.limitIso (fibreToStructuredArrow ⦋0⦌) _).symm ≪≫
    HasLimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _ :
      _ ≅ Discrete.functor fun _ : Δ[1] _⦋0⦌ ↦ AddCommGrpCat.of (ZMod 2)) ≪≫
    (limit.isLimit _).conePointUniqueUpToIso
    (AddCommGrpCat.HasLimit.productLimitCone _).isLimit
  rw [Nat.card_congr e'.addCommGroupIsoToAddEquiv.toEquiv,
    Nat.card_congr (Equiv.arrowCongr stdSimplex.obj₀Equiv (Equiv.refl (ZMod 2))),
    Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

end SSet.CategoryOfSimplices.Sanity
