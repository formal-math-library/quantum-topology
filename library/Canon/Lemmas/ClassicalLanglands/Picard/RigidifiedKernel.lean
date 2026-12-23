import Canon.ClassicalLanglands.Picard.Rigidified
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Scale
import Canon.Lemmas.ClassicalLanglands.Connection.PullbackTransport
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Group
import Canon.Lemmas.ClassicalLanglands.Picard.UnitAutomorphisms

/-!
# The group of rigidified line bundles

For a scheme `X` over `B` with a section `x`, two line bundles on `X ×_B S` rigidified along `x`
are isomorphic exactly when the bundles are, because a function on `S` extends to `X ×_B S`. So the
rigidified classes are the kernel of the restriction to `S` on classes of line bundles, and they
form a commutative group under the tensor product, natural in `S`.

## Main definitions

* `FurtherNotions.RigidifiedPicard.kernelEquiv`: the rigidified classes as the kernel.
* `FurtherNotions.RigidifiedPicard.groupFunctor`: the functor with values in commutative groups.

## Main results

* `FurtherNotions.RigidifiedPicard.isomorphic_iff`.
* `FurtherNotions.RigidifiedPicard.mk_mul_mk`: the product is the tensor product.
* `FurtherNotions.RigidifiedPicard.lineClass_map`, `map_mul`: inverse images.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace FurtherNotions.RigidifiedPicard

/-- Inverse image turns multiplication by a function into multiplication by its pullback. -/
theorem pullback_map_scale {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (c : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback f).map (scale M c) =
      scale ((Scheme.Modules.pullback f).obj M) (f.appTop c) := by
  refine pullback_hom_ext fun U x => ?_
  rw [pullbackSection_naturality, scale_app, scale_app, pullbackSection_smul]
  congr 1
  have h : Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ f.appLE U (f ⁻¹ᵁ U) le_rfl =
      f.appTop ≫ X.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op := by
    rw [Scheme.Hom.map_appLE]
    rfl
  exact ConcreteCategory.congr_hom h c

/-- An endomorphism of the structure sheaf is a multiplication. -/
theorem eq_scale_unitEndEval {X : Scheme.{u}}
    (φ : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf) :
    φ = scale (SheafOfModules.unit X.ringCatSheaf) (unitEndEval φ) := by
  refine unitEndEval_injective ?_
  refine Eq.trans ?_ (mul_one (X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op
    (unitEndEval φ))).symm
  exact (ConcreteCategory.congr_hom (X.presheaf.map_id (op ⊤)) (unitEndEval φ)).symm

variable {B : Scheme.{u}} {X : Over B} {x : 𝟙_ (Over B) ⟶ X} {S T : Over B}

/-- **Rigidified line bundles are isomorphic exactly when the line bundles are.** -/
theorem isomorphic_iff {L L' : RigidifiedLineBundle x S} :
    L.Isomorphic L' ↔ Nonempty (L.bundle.1 ≅ L'.bundle.1) := by
  refine ⟨fun ⟨e, _⟩ => ⟨e⟩, fun ⟨e⟩ => ?_⟩
  let s := (sectionAlong x S).left
  let p := (snd X S).left
  let θ : SheafOfModules.unit S.left.ringCatSheaf ≅ SheafOfModules.unit S.left.ringCatSheaf :=
    L.rigidification.symm ≪≫ (Scheme.Modules.pullback s).mapIso e ≪≫ L'.rigidification
  let v : Γ(S.left, ⊤)ˣ := (unitAutEquiv θ)⁻¹
  let c : Γ((X ⊗ S).left, ⊤)ˣ := Units.map p.appTop.hom.toMonoidHom v
  have hc : s.appTop c.1 = v.1 := by
    have h : s ≫ p = 𝟙 _ := by
      rw [← Over.comp_left, sectionAlong, lift_snd, Over.id_left]
    have h' : p.appTop ≫ s.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, h, Scheme.Hom.id_appTop]
    exact ConcreteCategory.congr_hom h' v.1
  have hθ : (Scheme.Modules.pullback s).map e.hom ≫ L'.rigidification.hom =
      L.rigidification.hom ≫ scale _ (v⁻¹).1 := by
    refine (L.rigidification.hom_inv_id_assoc _).symm.trans
      (congrArg (L.rigidification.hom ≫ ·) ((eq_scale_unitEndEval θ.hom).trans ?_))
    rw [inv_inv]
    rfl
  let e' : L.bundle.1 ≅ L.bundle.1 :=
    { hom := scale _ c.1
      inv := scale _ (c⁻¹).1
      hom_inv_id := by rw [scale_comp_scale, Units.mul_inv, scale_one]
      inv_hom_id := by rw [scale_comp_scale, Units.inv_mul, scale_one] }
  have he' : (Scheme.Modules.pullback s).map e'.hom ≫ L.rigidification.hom =
      L.rigidification.hom ≫ scale _ v.1 := by
    refine (congrArg (· ≫ _) (pullback_map_scale s L.bundle.1 c.1)).trans ?_
    rw [hc]
    exact scale_naturality _ _
  refine ⟨e' ≪≫ e, (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hθ).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he').trans
        ((Category.assoc _ _ _).trans ?_)))))⟩
  exact (congrArg (_ ≫ ·) ((scale_comp_scale _ _ _).trans
    ((congrArg (scale _) v.mul_inv).trans (scale_one _)))).trans (Category.comp_id _)

/-- The class of a rigidified line bundle. -/
def mk (L : RigidifiedLineBundle x S) : (rigidifiedPicard x).obj (op S) :=
  Quotient.mk'' L

/-- The class of the line bundle of a rigidified class. -/
def lineClass (c : (rigidifiedPicard x).obj (op S)) : (X ⊗ S).left.LineClass :=
  Quotient.lift (s := RigidifiedLineBundle.setoid x S)
    (fun L => LineClass.mk L.bundle.1 L.bundle.2)
    (fun _ _ h => LineClass.mk_eq_mk_iff.2 (isomorphic_iff.1 h)) c

/-- A rigidified class is determined by the class of its line bundle. -/
theorem lineClass_injective :
    Function.Injective (lineClass : (rigidifiedPicard x).obj (op S) → _) := fun a b h => by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep a
  obtain ⟨L', rfl⟩ := Quotient.exists_rep b
  exact Quotient.sound (isomorphic_iff.2 (LineClass.mk_eq_mk_iff.1 h))

/-- A class of line bundles has a rigidification exactly when it is trivial along the section. -/
theorem exists_lineClass_eq_iff (a : (X ⊗ S).left.LineClass) :
    (∃ c : (rigidifiedPicard x).obj (op S), lineClass c = a) ↔
      LineClass.pullback (sectionAlong x S).left a = 1 := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨L, rfl⟩ := Quotient.exists_rep c
    exact LineClass.mk_eq_one_iff.2 ⟨L.rigidification⟩
  · obtain ⟨L, hL, rfl⟩ := LineClass.mk_surjective a
    intro h
    obtain ⟨e⟩ := LineClass.mk_eq_one_iff.1 h
    exact ⟨mk ⟨⟨L, hL⟩, e⟩, rfl⟩

/-- The inverse image of a rigidified class has the inverse image of the line bundle. -/
theorem lineClass_map (f : T ⟶ S) (c : (rigidifiedPicard x).obj (op S)) :
    lineClass ((rigidifiedPicard x).map f.op c) =
      LineClass.pullback (X ◁ f).left (lineClass c) := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep c
  rfl

variable (x S)

/-- **The rigidified classes are the kernel of the restriction along the section.** -/
def kernelEquiv :
    (rigidifiedPicard x).obj (op S) ≃ (LineClass.pullback (sectionAlong x S).left).ker :=
  Equiv.ofBijective (fun c => ⟨lineClass c, (exists_lineClass_eq_iff _).1 ⟨c, rfl⟩⟩)
    ⟨fun _ _ h => lineClass_injective (congrArg Subtype.val h), fun a => by
      obtain ⟨c, hc⟩ := (exists_lineClass_eq_iff a.1).2 a.2
      exact ⟨c, Subtype.ext hc⟩⟩

/-- The group of rigidified classes. -/
@[reducible]
def commGroup : CommGroup ((rigidifiedPicard x).obj (op S)) :=
  (kernelEquiv x S).commGroup

variable {x S}

/-- The line bundle of a product is the product of the line bundles. -/
theorem lineClass_mul (a b : (rigidifiedPicard x).obj (op S)) :
    lineClass (letI := commGroup x S; a * b) = lineClass a * lineClass b :=
  congrArg Subtype.val ((kernelEquiv x S).apply_symm_apply _)

/-- The product of rigidified classes is the tensor product of the line bundles. -/
theorem mk_mul_mk {L L' M : RigidifiedLineBundle x S}
    (e : M.bundle.1 ≅ tensorObj L.bundle.1 L'.bundle.1) :
    (letI := commGroup x S; mk L * mk L') = mk M :=
  lineClass_injective ((lineClass_mul (mk L) (mk L')).trans (LineClass.mk_eq_mk_iff.2 ⟨e.symm⟩))

/-- Inverse image of rigidified classes is a homomorphism. -/
theorem map_mul (f : T ⟶ S) (a b : (rigidifiedPicard x).obj (op S)) :
    (rigidifiedPicard x).map f.op (letI := commGroup x S; a * b) =
      letI := commGroup x T
      (rigidifiedPicard x).map f.op a * (rigidifiedPicard x).map f.op b := by
  refine lineClass_injective ?_
  rw [lineClass_map, lineClass_mul, lineClass_mul, lineClass_map, lineClass_map, _root_.map_mul]

variable (x)

/-- The rigidified Picard functor with values in commutative groups. -/
def groupFunctor : (Over B)ᵒᵖ ⥤ CommGrpCat.{u + 1} where
  obj S := @CommGrpCat.of ((rigidifiedPicard x).obj S) (commGroup x S.unop)
  map {S T} f :=
    letI := commGroup x S.unop
    letI := commGroup x T.unop
    CommGrpCat.ofHom (MonoidHom.mk' ((rigidifiedPicard x).map f) (RigidifiedPicard.map_mul f.unop))
  map_id S := CommGrpCat.hom_ext <| DFunLike.ext _ _ fun a =>
    ConcreteCategory.congr_hom ((rigidifiedPicard x).map_id S) a
  map_comp f g := CommGrpCat.hom_ext <| DFunLike.ext _ _ fun a =>
    ConcreteCategory.congr_hom ((rigidifiedPicard x).map_comp f g) a

/-- Forgetting the group law gives the rigidified Picard functor. -/
theorem groupFunctor_comp_forget : groupFunctor x ⋙ forget CommGrpCat = rigidifiedPicard x :=
  rfl

/-- When functions on opens of every base give all functions over their preimages, the group is
the one given by classes of all line bundles. -/
theorem picardGroup_eq
    (hS : ∀ (S : Over B) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V)) :
    picardGroup x hS S = commGroup x S := by
  refine CommGroup.ext (funext₂ fun a b => ?_)
  obtain ⟨L, rfl⟩ := Quotient.exists_rep a
  obtain ⟨L', rfl⟩ := Quotient.exists_rep b
  obtain ⟨M, hM⟩ := Quotient.exists_rep (letI := commGroup x S; mk L * mk L')
  obtain ⟨e⟩ := LineClass.mk_eq_mk_iff.1 ((congrArg lineClass hM).trans (lineClass_mul _ _))
  refine Eq.trans ?_ hM
  refine Eq.trans ?_ (classOf_bundle x hS M)
  refine Eq.trans ?_ (classOf_eq_of_iso x hS
    (L := Scheme.LineBundle.tensorBundle L.bundle L'.bundle) e.symm)
  exact (congrArg₂ (classMul x hS) (classOf_bundle x hS L).symm (classOf_bundle x hS L').symm).trans
    (classMul_classOf x hS L.bundle L'.bundle)

end FurtherNotions.RigidifiedPicard

end
