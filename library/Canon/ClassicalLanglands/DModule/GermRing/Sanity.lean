import Canon.ClassicalLanglands.DModule.GermRing
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Algebra.Ring.ULift

/-!
# Tests for the inverse image of a presheaf of rings

Near a point `x` the sections of `f⁻¹P` are the germs of `P` at `f x`. For the identity and a
sheaf nothing changes. A map of two points to one gives `f⁻¹P` more sections than `P` has, and
along a constant map the sections are locally constant. The inverse image is left adjoint to the
direct image, so on sheaves it is the inverse image functor of Mathlib.
-/

namespace ClassicalLanglands.GermRingTests

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (P : TopCat.Presheaf RingCat.{u} Y)

/-- Every germ of `P` at `f x` is the value at `x` of a section of `f⁻¹P` near `x`. -/
theorem exists_section_eq (x : X) (g : TopCat.Presheaf.stalk (C := RingCat.{u}) P (f x)) :
    ∃ (U : Opens X) (hx : x ∈ U) (s : (inverseImageRing f P).obj.obj (op U)),
      (show germSubring f P U from s).1 ⟨x, hx⟩ = g := by
  obtain ⟨V, hV, r, hr⟩ := TopCat.Presheaf.exists_germ_eq P g
  exact ⟨(Opens.map f).obj V, hV, toGerms le_rfl r, hr⟩

/-- Two sections with the same value at `x` agree near `x`. -/
theorem eq_near {U : Opens X} (s t : (inverseImageRing f P).obj.obj (op U)) {x : X} (hx : x ∈ U)
    (h : (show germSubring f P U from s).1 ⟨x, hx⟩ = (show germSubring f P U from t).1 ⟨x, hx⟩) :
    ∃ (W : Opens X) (hW : W ≤ U), x ∈ W ∧ (inverseImageRing f P).obj.map (homOfLE hW).op s =
      (inverseImageRing f P).obj.map (homOfLE hW).op t := by
  obtain ⟨W, V, r, hxW, hU, hV, he⟩ := (show germSubring f P U from s).2 x hx
  obtain ⟨W', V', r', hxW', hU', hV', he'⟩ := (show germSubring f P U from t).2 x hx
  obtain ⟨V'', hV'', j, j', ej⟩ := TopCat.Presheaf.germ_eq P (f x) (hV hxW) (hV' hxW') r r'
    (((he x hxW).symm.trans h).trans (he' x hxW'))
  refine ⟨(W ⊓ W') ⊓ (Opens.map f).obj V'', fun y hy => hU hy.1.1, ⟨⟨hxW, hxW'⟩, hV''⟩,
    Subtype.ext (funext fun y => ?_)⟩
  refine (he y.1 y.2.1.1).trans (Eq.trans ?_ (he' y.1 y.2.1.2).symm)
  exact ((TopCat.Presheaf.germ_res_apply P j (f y.1) y.2.2 r).symm.trans
    (congrArg (germHom P (f y.1) y.2.2) ej)).trans
      (TopCat.Presheaf.germ_res_apply P j' (f y.1) y.2.2 r')

/-- A section of `f⁻¹P` is determined by its germs, and the unit takes germs. -/
theorem unit_value (V : Opens Y) (r : P.obj (op V)) (x : (Opens.map f).obj V) :
    (show germSubring f P ((Opens.map f).obj V) from
      ((inverseImageRingUnit f P).app (op V)).hom r).1 x = germHom P (f x.1) x.2 r :=
  rfl

/-- Some map of spaces gives `f⁻¹P` a section over the whole space which comes from no global
section of `P`: two points over one. -/
theorem exists_section_not_range : ∃ (X Y : TopCat.{u}) (f : X ⟶ Y)
    (P : TopCat.Presheaf RingCat.{u} Y) (s : (inverseImageRing f P).obj.obj (op ((Opens.map f).obj ⊤))),
    ∀ r : P.obj (op ⊤), ((inverseImageRingUnit f P).app (op ⊤)).hom r ≠ s := by
  let X : TopCat.{u} := TopCat.of (ULift.{u} Bool)
  let Y : TopCat.{u} := TopCat.of PUnit.{u + 1}
  let f : X ⟶ Y := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  let P : TopCat.Presheaf RingCat.{u} Y := (Functor.const _).obj (RingCat.of (ULift.{u} ℤ))
  let v : ULift.{u} Bool → ULift.{u} ℤ := fun b => if b.down then 1 else 0
  let s : germSubring f P ((Opens.map f).obj ⊤) :=
    ⟨fun x => germHom P (f x.1) (show f x.1 ∈ (⊤ : Opens Y) from trivial) (v x.1), fun x _ =>
      ⟨⟨{x}, isOpen_discrete (α := ULift.{u} Bool) _⟩, ⊤, v x, rfl, fun _ _ => trivial,
        fun _ _ => trivial, fun y hy => by
          obtain rfl : y = x := hy
          rfl⟩⟩
  refine ⟨X, Y, f, P, s, fun r h => ?_⟩
  have e : ∀ b : ULift.{u} Bool, r = v b := fun b => by
    obtain ⟨W, _, i, j, hW⟩ := TopCat.Presheaf.germ_eq P (f b)
      (show f b ∈ (⊤ : Opens Y) from trivial) (show f b ∈ (⊤ : Opens Y) from trivial) r (v b)
      (congrArg (fun t : germSubring f P ((Opens.map f).obj ⊤) => t.1 ⟨b, trivial⟩) h)
    exact hW
  exact zero_ne_one (congrArg ULift.down ((e ⟨false⟩).symm.trans (e ⟨true⟩)) : (0 : ℤ) = 1)

open Limits TopCat

variable {f P}

/-- The map induced on stalks by a map into a direct image. -/
theorem exists_stalkMap (R : TopCat.Sheaf RingCat.{u} X)
    (φ : P ⟶ (Opens.map f).op ⋙ R.obj) (x : X) :
    ∃ σ : TopCat.Presheaf.stalk (C := RingCat.{u}) P (f x) →+* TopCat.Presheaf.stalk (C := RingCat.{u}) R.obj x,
      ∀ (V : Opens Y) (hV : f x ∈ V) (r : P.obj (op V)),
        σ (germHom P (f x) hV r) = TopCat.Presheaf.germ (C := RingCat.{u}) R.obj ((Opens.map f).obj V) x hV (φ.app (op V) r) := by
  refine ⟨((TopCat.Presheaf.stalkFunctor RingCat.{u} (f x)).map φ ≫
    TopCat.Presheaf.stalkPushforward RingCat.{u} f R.obj x).hom, fun V hV r => ?_⟩
  exact (congrArg (TopCat.Presheaf.stalkPushforward RingCat.{u} f R.obj x).hom
    (TopCat.Presheaf.stalkFunctor_map_germ_apply V (f x) hV φ r)).trans
      (ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkPushforward_germ RingCat.{u} f R.obj V x hV) (φ.app (op V) r))

/-- The universal property: a map of `P` into a direct image factors uniquely through `f⁻¹P`. -/
theorem existsUnique_factor (R : TopCat.Sheaf RingCat.{u} X)
    (φ : P ⟶ (Opens.map f).op ⋙ R.obj) :
    ∃! ψ : (inverseImageRing f P).obj ⟶ R.obj,
      inverseImageRingUnit f P ≫ Functor.whiskerLeft (Opens.map f).op ψ = φ := by
  choose σ hσ using exists_stalkMap R φ
  have key : ∀ (U : Opens X) (s : germSubring f P U),
      ∃! u : R.obj.obj (op U), ∀ x (hx : x ∈ U), TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U x hx u = σ x (s.1 ⟨x, hx⟩) := by
    intro U s
    choose W V r hxW hr using fun x : U => s.2 x.1 x.2
    have hg : ∀ (x : U) (y : X) (hy : y ∈ W x),
        TopCat.Presheaf.germ (C := RingCat.{u}) R.obj (W x) y hy (R.obj.map (homOfLE (hr x).2.1).op (φ.app (op (V x)) (r x))) =
          σ y (s.1 ⟨y, (hr x).1 hy⟩) := fun x y hy => by
      refine (TopCat.Presheaf.germ_res_apply R.obj _ y hy _).trans ?_
      exact ((congrArg (σ y) ((hr x).2.2 y hy)).trans (hσ y (V x) _ (r x))).symm
    obtain ⟨u, hu, -⟩ := TopCat.Sheaf.existsUnique_gluing' R W U (fun x => homOfLE (hr x).1)
      (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxW _⟩)
      (fun x => R.obj.map (homOfLE (hr x).2.1).op (φ.app (op (V x)) (r x)))
      (fun x y => TopCat.Presheaf.section_ext R _ _ _ fun z hz =>
        ((TopCat.Presheaf.germ_res_apply R.obj _ z hz _).trans (hg x z hz.1)).trans
          ((TopCat.Presheaf.germ_res_apply R.obj _ z hz _).trans (hg y z hz.2)).symm)
    refine ⟨u, fun x hx => ?_, fun u' hu' => TopCat.Presheaf.section_ext R U _ _ fun x hx => ?_⟩
    · exact ((TopCat.Presheaf.germ_res_apply R.obj (homOfLE (hr ⟨x, hx⟩).1) x (hxW _) u).symm.trans
        ((congrArg _ (hu ⟨x, hx⟩)).trans (hg ⟨x, hx⟩ x (hxW _))))
    · refine (hu' x hx).trans (Eq.symm ?_)
      exact ((TopCat.Presheaf.germ_res_apply R.obj (homOfLE (hr ⟨x, hx⟩).1) x (hxW _) u).symm.trans
        ((congrArg _ (hu ⟨x, hx⟩)).trans (hg ⟨x, hx⟩ x (hxW _))))
  choose F hF hFu using key
  let app : ∀ U : Opens X, germSubring f P U →+* R.obj.obj (op U) := fun U =>
    { toFun := F U
      map_one' := (hFu U 1 1 fun x hx => (map_one _).trans (map_one (σ x)).symm).symm
      map_zero' := (hFu U 0 0 fun x hx => (map_zero _).trans (map_zero (σ x)).symm).symm
      map_mul' := fun s t => (hFu U _ _ fun x hx => by
        rw [map_mul, hF, hF]; exact (map_mul (σ x) _ _).symm).symm
      map_add' := fun s t => (hFu U _ _ fun x hx => by
        rw [map_add, hF, hF]; exact (map_add (σ x) _ _).symm).symm }
  refine ⟨{ app := fun U => RingCat.ofHom (app U.unop)
            naturality := ?_ }, ?_, ?_⟩
  · intro U U' i
    refine RingCat.hom_ext (RingHom.ext fun s => ?_)
    refine TopCat.Presheaf.section_ext R U'.unop _ _ fun x hx => ?_
    exact (hF U'.unop _ x hx).trans
      (((TopCat.Presheaf.germ_res_apply' R.obj i x hx (F U.unop s)).trans
        (hF U.unop s x (i.unop.le hx))).symm)
  · refine NatTrans.ext (funext fun V => RingCat.hom_ext (RingHom.ext fun r => ?_))
    refine TopCat.Presheaf.section_ext R _ _ _ fun x hx => ?_
    exact (hF _ _ x hx).trans (hσ x V.unop hx r)
  · intro ψ hψ
    refine NatTrans.ext (funext fun U => RingCat.hom_ext (RingHom.ext fun s => ?_))
    refine hFu U.unop s _ fun x hx => ?_
    obtain ⟨W, V, r, hxW, hU, hV, he⟩ := s.2 x hx
    have hs : (inverseImageRing f P).obj.map (homOfLE hU).op s =
        (inverseImageRing f P).obj.map (homOfLE hV).op (toGerms le_rfl r) :=
      Subtype.ext (funext fun y => he y.1 y.2)
    have h₁ := NatTrans.naturality_apply ψ (homOfLE hU).op s
    have h₂ := NatTrans.naturality_apply ψ (homOfLE hV).op (toGerms le_rfl r)
    rw [hs, h₂] at h₁
    have h₃ := congrArg (TopCat.Presheaf.germ (C := RingCat.{u}) R.obj W x hxW) h₁
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at h₃
    refine h₃.symm.trans ?_
    refine Eq.trans ?_ ((congrArg (σ x) (he x hxW)).trans (hσ x V (hV hxW) r)).symm
    exact congrArg (TopCat.Presheaf.germ (C := RingCat.{u}) R.obj ((Opens.map f).obj V) x (hV hxW))
      (congrArg (fun η => η.app (op V) r) hψ)

/-- On a sheaf, `f⁻¹` is the inverse image functor of sheaves. -/
theorem nonempty_iso_pullback (f : X ⟶ Y) (Q : TopCat.Sheaf RingCat.{u} Y) :
    Nonempty (inverseImageRing f Q.obj ≅ (TopCat.Sheaf.pullback RingCat.{u} f).obj Q) := by
  let A := TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} f
  let u' : Q ⟶ (TopCat.Sheaf.pushforward RingCat.{u} f).obj (inverseImageRing f Q.obj) :=
    ⟨inverseImageRingUnit f Q.obj⟩
  obtain ⟨ψ, hψ, -⟩ := existsUnique_factor ((TopCat.Sheaf.pullback RingCat.{u} f).obj Q)
    (A.unit.app Q).hom
  refine ⟨⟨⟨ψ⟩, (A.homEquiv Q _).symm u', ?_, ?_⟩⟩
  · refine ObjectProperty.hom_ext _ ((existsUnique_factor (inverseImageRing f Q.obj)
      (inverseImageRingUnit f Q.obj)).unique ?_ (Category.comp_id _))
    have h : A.unit.app Q ≫ (TopCat.Sheaf.pushforward RingCat.{u} f).map
        ((A.homEquiv Q _).symm u') = u' :=
      (A.homEquiv_unit Q _ _).symm.trans ((A.homEquiv Q _).apply_symm_apply u')
    exact (congrArg (fun g => g ≫ Functor.whiskerLeft (Opens.map f).op
      ((A.homEquiv Q _).symm u').hom) hψ).trans (congrArg (fun g => g.hom) h)
  · apply (A.homEquiv Q _).injective
    refine (A.homEquiv_naturality_right ((A.homEquiv Q _).symm u') ⟨ψ⟩).trans ?_
    refine (congrArg (fun g => g ≫ (TopCat.Sheaf.pushforward RingCat.{u} f).map ⟨ψ⟩)
      ((A.homEquiv Q _).apply_symm_apply u')).trans ?_
    exact (ObjectProperty.hom_ext _ hψ).trans (A.homEquiv_id Q).symm

/-- Along the identity a sheaf is returned. -/
theorem isIso_inverseImageRingUnit_id (Q : TopCat.Sheaf RingCat.{u} X) :
    IsIso (inverseImageRingUnit (𝟙 X) Q.obj) := by
  obtain ⟨ψ, hψ, -⟩ := existsUnique_factor (f := 𝟙 X) Q (𝟙 Q.obj)
  refine ⟨⟨Functor.whiskerLeft (Opens.map (𝟙 X)).op ψ, hψ, ?_⟩⟩
  have h : ψ ≫ inverseImageRingUnit (𝟙 X) Q.obj = 𝟙 (inverseImageRing (𝟙 X) Q.obj).obj :=
    (existsUnique_factor (inverseImageRing (𝟙 X) Q.obj) (inverseImageRingUnit (𝟙 X) Q.obj)).unique
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun g => g ≫ inverseImageRingUnit (𝟙 X) Q.obj) hψ).trans (Category.id_comp _)))
      (Category.comp_id _)
  exact congrArg (Functor.whiskerLeft (Opens.map (𝟙 X)).op) h

/-- Along a constant map a section is a locally constant family of germs. -/
theorem exists_nhds_const (X Y : TopCat.{u}) (y : Y) (P : TopCat.Presheaf RingCat.{u} Y)
    {U : Opens X} (s : (inverseImageRing (TopCat.ofHom (ContinuousMap.const X y)) P).obj.obj (op U))
    (x : X) (hx : x ∈ U) :
    ∃ W : Opens X, x ∈ W ∧ ∀ (x' : X) (hx' : x' ∈ U), x' ∈ W →
      (show TopCat.Presheaf.stalk (C := RingCat.{u}) P y from s.1 ⟨x', hx'⟩) =
        (show TopCat.Presheaf.stalk (C := RingCat.{u}) P y from s.1 ⟨x, hx⟩) := by
  obtain ⟨W, V, r, hxW, hU, hV, he⟩ := s.2 x hx
  exact ⟨W, hxW, fun x' _ hx'W => (he x' hx'W).trans (he x hxW).symm⟩

end

end ClassicalLanglands.GermRingTests
