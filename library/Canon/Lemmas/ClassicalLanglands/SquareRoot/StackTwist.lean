/-
Classes of determinants of cohomology under duality and twists.
-/
import Canon.ClassicalLanglands.WeilPairing.Natural
import Canon.Lemmas.CategoryTheory.CompHEq
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackDet
import Canon.Lemmas.ClassicalLanglands.StackLineBundle.TensorComparison

/-!
# Duality and twist of determinant classes on a stack

Natural duality and twist isomorphisms of determinants of cohomology give identities between the
classes of the determinant line bundles of families over a stack: `[D(E^∨ ⊗ ω)] = [D(E)]`, and
`[D(E ⊗ L)] [D(O)]^r = [D(E)] [D(L)]^r [W(det E, L)]`, the last factor being the product of the
classes of the four determinants in the Weil pairing.

## Main results

* `StackFamily.detClass_eq_of_isNaturalDuality`, `StackFamily.detClass_mul_of_isNaturalTwist`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {X Y Z : Scheme.{u}}

/-- The dual of a composite map. -/
theorem dualMap_comp {M N Q : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ Q) :
    dualMap ψ ≫ dualMap φ = dualMap (φ ≫ ψ) :=
  rfl

/-- Tensor powers of composite maps. -/
theorem tensorPowerMap_comp {M N Q : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ Q) :
    ∀ r, tensorPowerMap (φ ≫ ψ) r = tensorPowerMap φ r ≫ tensorPowerMap ψ r
  | 0 => (Category.id_comp _).symm
  | r + 1 => (congrArg (tensorMap · _) (tensorPowerMap_comp φ ψ r)).trans (tensorMap_comp _ _ _ _)

/-- Tensor powers of identities. -/
theorem tensorPowerMap_id (M : X.Modules) : ∀ r, tensorPowerMap (𝟙 M) r = 𝟙 _
  | 0 => rfl
  | r + 1 => (congrArg (tensorMap · _) (tensorPowerMap_id M r)).trans (tensorMap_id _ _)

/-- Composition of maps into a tensor product with tensor products of maps. -/
theorem comp_tensorMap {Z M N M' N' M'' N'' : X.Modules} (t : Z ⟶ tensorObj M N) (a : M ⟶ M')
    (b : N ⟶ N') (c : M' ⟶ M'') (d : N' ⟶ N'') :
    (t ≫ tensorMap a b) ≫ tensorMap c d = t ≫ tensorMap (a ≫ c) (b ≫ d) := by
  rw [Category.assoc, ← tensorMap_comp]

/-- Composition of maps into a tensor power with tensor powers of maps. -/
theorem comp_tensorPowerMap {Z M N Q : X.Modules} {r : ℕ} (t : Z ⟶ tensorPower M r) (a : M ⟶ N)
    (b : N ⟶ Q) :
    (t ≫ tensorPowerMap a r) ≫ tensorPowerMap b r = t ≫ tensorPowerMap (a ≫ b) r := by
  rw [Category.assoc, ← tensorPowerMap_comp]

/-- Composition of maps into a dual with duals of maps. -/
theorem comp_dualMap {Z M N Q : X.Modules} (t : Z ⟶ dual M) (a : N ⟶ M) (b : Q ⟶ N) :
    (t ≫ dualMap a) ≫ dualMap b = t ≫ dualMap (b ≫ a) :=
  Category.assoc _ _ _

/-- The map of tensor powers given by a map out of an inverse image, from one power to the next. -/
theorem tensorPowerPullback_tensorPowerMap_succ (g : X ⟶ Y) {M : Y.Modules} {M' : X.Modules}
    (a : (pullback g).obj M ⟶ M') (r : ℕ) :
    tensorPowerPullback g M (r + 1) ≫ tensorPowerMap a (r + 1) =
      tensorPullback g (tensorPower M r) M ≫
        tensorMap (tensorPowerPullback g M r ≫ tensorPowerMap a r) a :=
  (comp_tensorMap _ _ _ _ _).trans (congrArg (fun t => _ ≫ tensorMap _ t) (Category.id_comp a))

/-- An isomorphism out of an inverse image gives isomorphisms of tensor powers. -/
theorem isIso_tensorPowerPullback_tensorPowerMap (g : X ⟶ Y) {M : Y.Modules} {M' : X.Modules}
    (a : (pullback g).obj M ⟶ M') [IsIso a] :
    ∀ r, IsIso (tensorPowerPullback g M r ≫ tensorPowerMap a r)
  | 0 => IsIso.comp_isIso' (isIso_unitPullback g) (IsIso.id _)
  | r + 1 => by
    have := isIso_tensorPowerPullback_tensorPowerMap g a r
    rw [tensorPowerPullback_tensorPowerMap_succ]
    exact FurtherNotions.TensorComparison.isIso_tensorPullback_tensorMap g _ a

/-- The maps of tensor powers given by maps out of inverse images compose if these do. -/
theorem isPullbackComp_tensorPower {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z} {e : g₁ ≫ g₂ = g₃}
    {L : Z.Modules} {L' : Y.Modules} {L'' : X.Modules}
    {b : (pullback g₂).obj L ⟶ L'} {a : (pullback g₁).obj L' ⟶ L''}
    {c : (pullback g₃).obj L ⟶ L''} (h : IsPullbackComp g₁ g₂ e b a c) (r : ℕ) :
    IsPullbackComp g₁ g₂ e (tensorPowerPullback g₂ L r ≫ tensorPowerMap b r)
      (tensorPowerPullback g₁ L' r ≫ tensorPowerMap a r)
      (tensorPowerPullback g₃ L r ≫ tensorPowerMap c r) := by
  induction r with
  | zero =>
    exact (StackModule.isPullbackComp_unit e).congr (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _)
  | succ r ih =>
    exact (isPullbackComp_iff.2 (FurtherNotions.TensorComparison.map_tensorPullback_tensorMap e
      ih.map_comp h.map_comp)).congr (tensorPowerPullback_tensorPowerMap_succ g₂ b r)
        (tensorPowerPullback_tensorPowerMap_succ g₁ a r)
        (tensorPowerPullback_tensorPowerMap_succ g₃ c r)

end Scheme.Modules

namespace StackModule

open Scheme.Modules hiding pullback
open ClassicalLanglands.CurveBridge (HasFrames)

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-- The comparison maps of the module given by comparison maps that compose. -/
theorem ofIsPullbackComp_map {obj : ∀ y, (π.obj y).left.Modules}
    {map : ∀ {a b : Y} (f : a ⟶ b),
      (Scheme.Modules.pullback (π.map f).left).obj (obj b) ⟶ obj a}
    (h₁ h₂ h₃) {a b : Y} (f : a ⟶ b) :
    (ofIsPullbackComp obj @map h₁ h₂ h₃).map f = map f :=
  rfl

/-- The comparison maps of the dual of a line bundle. -/
theorem IsLineBundle.dual_map {L : StackModule π} (hL : L.IsLineBundle) {a b : Y} (f : a ⟶ b) :
    hL.dual.map f = dualPullback (π.map f).left _ ≫ dualMap (inv (L.map f)) :=
  ofIsPullbackComp_map _ _ _ f

/-- The tensor powers of a module on a stack, point by point. -/
def power (L : StackModule π) (r : ℕ) : StackModule π :=
  ofIsPullbackComp (fun y => tensorPower (L.obj y) r)
    (fun f => tensorPowerPullback (π.map f).left _ r ≫ tensorPowerMap (L.map f) r)
    (fun f => isIso_tensorPowerPullback_tensorPowerMap _ (L.map f) r)
    (fun f g e => isPullbackComp_tensorPower (L.isPullbackComp_map f g e) r)
    fun _ => inferInstance

/-- The tensor power of exponent zero is the structure sheaf. -/
def powerZeroIso (L : StackModule π) : L.power 0 ≅ unit π :=
  isoMk (fun _ => Iso.refl _) fun f => by
    refine Eq.trans ?_ (congrArg (· ≫ _) (Category.comp_id _).symm)
    exact ((congrArg (· ≫ _) ((Scheme.Modules.pullback (π.map f).left).map_id _)).trans
      (Category.id_comp _)).trans (Category.comp_id _).symm

/-- A tensor power is the product of the next lower one with the module. -/
def powerSuccIso (L : StackModule π) (r : ℕ) : L.power (r + 1) ≅ (L.power r).tensor L :=
  isoMk (fun _ => Iso.refl _) fun f => by
    refine ((congrArg (· ≫ _) ((Scheme.Modules.pullback (π.map f).left).map_id _)).trans
      (Category.id_comp _)).trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact (tensorPowerPullback_tensorPowerMap_succ _ _ r).symm

/-- Tensor powers of a module with frames have frames. -/
theorem hasFrames_power {L : StackModule π} (hL : ∀ y, HasFrames (L.obj y)) :
    ∀ (r : ℕ) (y : Y), HasFrames ((L.power r).obj y)
  | 0, _ => hasFrames_structureModule _
  | r + 1, y => (hasFrames_power hL r y).tensorObj (hL y)

/-- The class of a tensor power is the power of the class. -/
theorem mk_power {L : StackModule π} (hL : ∀ y, HasFrames (L.obj y)) (r : ℕ) :
    IsoClass.mk (L.power r) (hasFrames_power hL r) = IsoClass.mk L hL ^ r := by
  induction r with
  | zero => exact (mk_eq_mk_iff.2 ⟨powerZeroIso L⟩).trans (pow_zero _).symm
  | succ r ih =>
    rw [pow_succ, ← ih, mk_mul_mk]
    exact mk_eq_mk_iff.2 ⟨powerSuccIso L r⟩

/-- The class of the dual of a line bundle is inverse to its class. -/
theorem mk_dual_eq {L : StackModule π} (hL : L.IsLineBundle) :
    IsoClass.mk hL.dual (fun y => (hL.hasFrames y).dual) = ↑(hL.class)⁻¹ :=
  Units.eq_inv_of_mul_eq_one_left (u := hL.class) (mk_eq_mk_iff.2 ⟨hL.tensorDual⟩)

end StackModule

namespace DetCohomology

open Scheme.Modules hiding pullback
open ClassicalLanglands.CurveBridge (HasFrames)

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over (Spec (.of k))}
  {P : ∀ S : Over (Spec (.of k)), (Total f S).Modules → Prop} (bc : DetBaseChange f P)

namespace StackFamily

/-- A family transported along isomorphisms at the points. -/
def copy (G : StackFamily f π P) (E : ∀ y, (Total f (π.obj y)).Modules)
    (hE : ∀ y, P (π.obj y) (E y)) (e : ∀ y, E y ≅ G.obj y) : StackFamily f π P where
  obj := E
  prop := hE
  map {a b} g :=
    (Scheme.Modules.pullback (totalMap f (π.map g))).mapIso (e b) ≪≫ G.map g ≪≫ (e a).symm
  map_id a := by
    refine Iso.ext ?_
    simp -implicitDefEqProofs only [G.map_id, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    have h : (Scheme.Modules.pullback (totalMap f (π.map (𝟙 a)))).map (e a).hom ≫
        (totalIdIso f (π.map (𝟙 a)) (π.map_id a) (G.obj a)).hom =
          (totalIdIso f (π.map (𝟙 a)) (π.map_id a) (E a)).hom ≫ (e a).hom := by
      simp -implicitDefEqProofs only [totalIdIso, pullbackIdCongrIso, Iso.trans_hom, Iso.app_hom,
        Category.assoc]
      rw [← Category.assoc, NatTrans.naturality, Category.assoc, NatTrans.naturality]
      rfl
    rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  map_comp {a b c} g g' := by
    refine Iso.ext ?_
    simp -implicitDefEqProofs only [G.map_comp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Functor.map_comp, Category.assoc]
    have h : (Scheme.Modules.pullback (totalMap f (π.map (g ≫ g')))).map (e c).hom ≫
        (totalCompIso f (π.map g) (π.map g') (π.map (g ≫ g')) (π.map_comp g g') (G.obj c)).hom =
          (totalCompIso f (π.map g) (π.map g') (π.map (g ≫ g')) (π.map_comp g g') (E c)).hom ≫
            (Scheme.Modules.pullback (totalMap f (π.map g))).map
              ((Scheme.Modules.pullback (totalMap f (π.map g'))).map (e c).hom) := by
      simp -implicitDefEqProofs only [totalCompIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
        Iso.app_inv, Category.assoc]
      rw [← Category.assoc, NatTrans.naturality, Category.assoc]
      exact congrArg (_ ≫ ·) ((Scheme.Modules.pullbackComp (totalMap f (π.map g))
        (totalMap f (π.map g'))).inv.naturality (e c).hom)
    rw [← Category.assoc ((Scheme.Modules.pullback _).map (e c).hom), h, Category.assoc,
      ← Functor.map_comp_assoc _ (e b).inv, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]

/-- The transported family has the same class. -/
theorem detClass_copy (G : StackFamily f π P) (E : ∀ y, (Total f (π.obj y)).Modules)
    (hE : ∀ y, P (π.obj y) (E y)) (e : ∀ y, E y ≅ G.obj y) :
    (G.copy E hE e).detClass bc = G.detClass bc :=
  detClass_eq_of_iso bc _ _ e fun {a b} g => Iso.ext (by simp [copy])

/-- Natural duality gives equal classes to a family and to the family of its twisted duals. -/
theorem detClass_eq_of_isNaturalDuality {ω : X.Modules} {ν}
    (hν : IsNaturalDuality f ω ν) (hP : ∀ S E, P S E → E.IsVectorBundle)
    (huniq : ∀ {S S' : Over (Spec (.of k))} (φ : S' ⟶ S) {E : (Total f S).Modules} (hE : P S E)
      (β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
        detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)),
      IsDetBaseChange φ E β → β = bc.map φ hE)
    (F G : StackFamily f π P)
    (hdual : ∀ y, P (π.obj y)
      (Scheme.Modules.tensorObj (dual (F.obj y)) (fromCurve f (π.obj y) ω)))
    (e : ∀ y, Scheme.Modules.tensorObj (dual (F.obj y)) (fromCurve f (π.obj y) ω) ≅ G.obj y)
    (he : ∀ {a b : Y} (g : a ⟶ b),
      (Scheme.Modules.pullback (totalMap f (π.map g))).map (e b).hom ≫ (G.map g).hom =
        tensorPullback (totalMap f (π.map g)) _ _ ≫
          tensorMap (dualPullback (totalMap f (π.map g)) (F.obj b) ≫ dualMap (F.map g).inv)
            (fromCurvePullback (π.map g) ω) ≫ (e a).hom) :
    F.detClass bc = G.detClass bc := by
  rw [← G.detClass_copy bc _ hdual e]
  refine detClass_eq_of_detIso bc F _
    (fun y => ν (π.obj y) (F.obj y) (hP _ _ (F.prop y))) fun {a b} g => ?_
  obtain ⟨e', he', hnat⟩ :=
    hν.1 (π.obj a) _ _ (hP _ _ (bc.prop_pullback (π.map g) (F.prop b))) (hP _ _ (F.prop a))
      (F.map g)
  obtain ⟨β, β', hβ, ⟨v, β₀, hv, hβ₀, hβ'⟩, hsq⟩ := hν.2 (π.obj b) (π.obj a) (π.map g) (F.obj b)
    (hP _ _ (F.prop b)) (hP _ _ (bc.prop_pullback (π.map g) (F.prop b)))
  have hiso : (G.copy _ hdual e).map g = v ≪≫ e' := by
    refine Iso.ext ?_
    show (Scheme.Modules.pullback (totalMap f (π.map g))).map (e b).hom ≫ (G.map g).hom ≫
      (e a).inv = v.hom ≫ e'.hom
    rw [← Category.assoc, he g, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      hv, he', Category.assoc, ← tensorMap_comp, Category.comp_id]
  show (Scheme.Modules.pullback (π.map g).left).map _ ≫
      bc.map (π.map g) (hdual b) ≫ detCohomologyMap ((G.copy _ hdual e).map g) =
    (bc.map (π.map g) (F.prop b) ≫ detCohomologyMap (F.map g)) ≫ _
  rw [hiso]
  refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (detCohomologyMap_comp v e'))) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) hnat).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  rw [← huniq _ (F.prop b) _ hβ]
  refine Eq.trans ?_ (congrArg (· ≫ _) hsq).symm
  rw [← huniq _ (hdual b) _ hβ₀]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (congrArg (· ≫ _) hβ').symm)
  exact (Category.assoc _ _ _).symm

/-- Natural twist isomorphisms give the twist formula for classes of families. -/
theorem detClass_mul_of_isNaturalTwist {τ}
    (hτ : IsNaturalTwist f τ)
    (huniq : ∀ {S S' : Over (Spec (.of k))} (φ : S' ⟶ S) {E : (Total f S).Modules} (hE : P S E)
      (β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
        detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)),
      IsDetBaseChange φ E β → β = bc.map φ hE)
    (r : ℕ) (E L EL Δ ΔL O : StackFamily f π P)
    (hrank : ∀ y, IsLocallyFreeOfRank r (E.obj y))
    (hrank' : ∀ {a b : Y} (g : a ⟶ b), IsLocallyFreeOfRank r
      ((Scheme.Modules.pullback (totalMap f (π.map g))).obj (E.obj b)))
    (hline : ∀ y, IsInvertible (L.obj y))
    (hEL : ∀ y, P (π.obj y) (Scheme.Modules.tensorObj (E.obj y) (L.obj y)))
    (hΔ : ∀ y, P (π.obj y) (det (E.obj y) r))
    (hΔL : ∀ y, P (π.obj y) (Scheme.Modules.tensorObj (det (E.obj y) r) (L.obj y)))
    (hO : ∀ y, P (π.obj y) (structureModule (Total f (π.obj y))))
    (eEL : ∀ y, Scheme.Modules.tensorObj (E.obj y) (L.obj y) ≅ EL.obj y)
    (eΔ : ∀ y, det (E.obj y) r ≅ Δ.obj y)
    (eΔL : ∀ y, Scheme.Modules.tensorObj (det (E.obj y) r) (L.obj y) ≅ ΔL.obj y)
    (eO : ∀ y, structureModule (Total f (π.obj y)) ≅ O.obj y)
    (hEL' : ∀ {a b : Y} (g : a ⟶ b),
      (Scheme.Modules.pullback (totalMap f (π.map g))).map (eEL b).hom ≫ (EL.map g).hom =
        tensorPullback (totalMap f (π.map g)) _ _ ≫ tensorMap (E.map g).hom (L.map g).hom ≫
          (eEL a).hom)
    (hΔ' : ∀ {a b : Y} (g : a ⟶ b),
      (Scheme.Modules.pullback (totalMap f (π.map g))).map (eΔ b).hom ≫ (Δ.map g).hom =
        detPullback (totalMap f (π.map g)) _ r ≫ (detIso (E.map g) r).hom ≫ (eΔ a).hom)
    (hΔL' : ∀ {a b : Y} (g : a ⟶ b),
      (Scheme.Modules.pullback (totalMap f (π.map g))).map (eΔL b).hom ≫ (ΔL.map g).hom =
        tensorPullback (totalMap f (π.map g)) _ _ ≫
          tensorMap (detPullback (totalMap f (π.map g)) _ r ≫ (detIso (E.map g) r).hom)
            (L.map g).hom ≫ (eΔL a).hom)
    (hO' : ∀ {a b : Y} (g : a ⟶ b),
      (Scheme.Modules.pullback (totalMap f (π.map g))).map (eO b).hom ≫ (O.map g).hom =
        unitPullback (totalMap f (π.map g)) ≫ (eO a).hom) :
    EL.detClass bc * O.detClass bc ^ r =
      E.detClass bc * L.detClass bc ^ r *
        (ΔL.detClass bc * (Δ.detClass bc)⁻¹ * (L.detClass bc)⁻¹ * O.detClass bc) := by
  rw [← EL.detClass_copy bc _ hEL eEL, ← Δ.detClass_copy bc _ hΔ eΔ,
    ← ΔL.detClass_copy bc _ hΔL eΔL, ← O.detClass_copy bc _ hO eO]
  let EL₁ := EL.copy _ hEL eEL
  let Δ₁ := Δ.copy _ hΔ eΔ
  let ΔL₁ := ΔL.copy _ hΔL eΔL
  let O₁ := O.copy _ hO eO
  have hEf := (E.isLineBundle_detModule bc).hasFrames
  have hLf := (L.isLineBundle_detModule bc).hasFrames
  have hΔf := (Δ₁.isLineBundle_detModule bc).hasFrames
  have hΔLf := (ΔL₁.isLineBundle_detModule bc).hasFrames
  have hOf := (O₁.isLineBundle_detModule bc).hasFrames
  have hELf := (EL₁.isLineBundle_detModule bc).hasFrames
  let lhs := (EL₁.detModule bc).tensor ((O₁.detModule bc).power r)
  let rhs := ((E.detModule bc).tensor ((L.detModule bc).power r)).tensor
    ((((ΔL₁.detModule bc).tensor (Δ₁.isLineBundle_detModule bc).dual).tensor
      (L.isLineBundle_detModule bc).dual).tensor (O₁.detModule bc))
  have key : Nonempty (lhs ≅ rhs) := by
    refine ⟨StackModule.isoMk
      (fun y => τ (π.obj y) r (E.obj y) (L.obj y) (hrank y) (hline y)) fun {a b} g => ?_⟩
    let p := Scheme.Modules.pullback (totalMap f (π.map g))
    have hr' : IsLocallyFreeOfRank r (p.obj (E.obj b)) := hrank' g
    have hl' : IsInvertible (p.obj (L.obj b)) := (hline a).of_iso (L.map g).symm
    have hnat := hτ.1 (π.obj a) r _ _ _ _ hr' hl' (hrank a) (hline a) (E.map g) (L.map g)
    obtain ⟨βEL, βE, βL, βΔL, βΔ, βO, ⟨vEL, βEL₀, hvEL, hβEL₀, hβEL⟩, hβE, hβL,
      ⟨vΔL, βΔL₀, hvΔL, hβΔL₀, hβΔL⟩, ⟨vΔ, βΔ₀, hvΔ, hβΔ₀, hβΔ⟩,
      ⟨vO, βO₀, hvO, hβO₀, hβO⟩, hsq⟩ :=
      hτ.2 (π.obj b) (π.obj a) (π.map g) r (E.obj b) (L.obj b) (hrank b) (hline b) hr' hl'
    have mapEL : (EL₁.detModule bc).map g =
        βEL.hom ≫ detCohomologyMap (tensorMapIso (E.map g) (L.map g)) := by
      have h : EL₁.map g = vEL ≪≫ tensorMapIso (E.map g) (L.map g) := Iso.ext (by
        show p.map (eEL b).hom ≫ (EL.map g).hom ≫ (eEL a).inv = _
        rw [← Category.assoc, hEL' g, Category.assoc, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Iso.trans_hom, hvEL, tensorMapIso_hom])
      show bc.map _ (hEL b) ≫ detCohomologyMap (EL₁.map g) = _
      rw [h, hβEL, huniq _ (hEL b) _ hβEL₀]
      exact (congrArg (_ ≫ ·) (detCohomologyMap_comp _ _)).trans (Category.assoc _ _ _).symm
    have mapΔL : (ΔL₁.detModule bc).map g =
        βΔL.hom ≫ detCohomologyMap (tensorMapIso (detIso (E.map g) r) (L.map g)) := by
      have h : ΔL₁.map g = vΔL ≪≫ tensorMapIso (detIso (E.map g) r) (L.map g) := Iso.ext (by
        show p.map (eΔL b).hom ≫ (ΔL.map g).hom ≫ (eΔL a).inv = _
        rw [← Category.assoc, hΔL' g, Category.assoc, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Iso.trans_hom, hvΔL, tensorMapIso_hom, Category.assoc,
          ← tensorMap_comp, Category.id_comp])
      show bc.map _ (hΔL b) ≫ detCohomologyMap (ΔL₁.map g) = _
      rw [h, hβΔL, huniq _ (hΔL b) _ hβΔL₀]
      exact (congrArg (_ ≫ ·) (detCohomologyMap_comp _ _)).trans (Category.assoc _ _ _).symm
    have mapΔ : (Δ₁.detModule bc).map g = βΔ.hom ≫ detCohomologyMap (detIso (E.map g) r) := by
      have h : Δ₁.map g = vΔ ≪≫ detIso (E.map g) r := Iso.ext (by
        show p.map (eΔ b).hom ≫ (Δ.map g).hom ≫ (eΔ a).inv = _
        rw [← Category.assoc, hΔ' g, Category.assoc, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Iso.trans_hom, hvΔ])
      show bc.map _ (hΔ b) ≫ detCohomologyMap (Δ₁.map g) = _
      rw [h, hβΔ, huniq _ (hΔ b) _ hβΔ₀]
      exact (congrArg (_ ≫ ·) (detCohomologyMap_comp _ _)).trans (Category.assoc _ _ _).symm
    have mapO : (O₁.detModule bc).map g = βO.hom := by
      have h : O₁.map g = vO := Iso.ext (by
        show p.map (eO b).hom ≫ (O.map g).hom ≫ (eO a).inv = _
        rw [← Category.assoc, hO' g, Category.assoc, Iso.hom_inv_id, Category.comp_id, hvO])
      show bc.map _ (hO b) ≫ detCohomologyMap (O₁.map g) = _
      rw [h, hβO, huniq _ (hO b) _ hβO₀]
      rfl
    have mapE : (E.detModule bc).map g = βE.hom ≫ detCohomologyMap (E.map g) :=
      congrArg (· ≫ _) (huniq _ (E.prop b) _ hβE).symm
    have mapL : (L.detModule bc).map g = βL.hom ≫ detCohomologyMap (L.map g) :=
      congrArg (· ≫ _) (huniq _ (L.prop b) _ hβL).symm
    have invΔ : inv ((Δ₁.detModule bc).map g) =
        detCohomologyMap (detIso (E.map g) r).symm ≫ βΔ.inv := by
      refine IsIso.inv_eq_of_hom_inv_id ((congrArg (· ≫ _) mapΔ).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (βΔ.hom ≫ ·) ?_).trans βΔ.hom_inv_id)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ βΔ.inv)
        ((detCohomologyMap_comp _ _).symm.trans
          ((congrArg detCohomologyMap (Iso.self_symm_id _)).trans (detCohomologyMap_refl _)))).trans
            (Category.id_comp _))
    have invL : inv ((L.detModule bc).map g) = detCohomologyMap (L.map g).symm ≫ βL.inv := by
      refine IsIso.inv_eq_of_hom_inv_id ((congrArg (· ≫ _) mapL).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (βL.hom ≫ ·) ?_).trans βL.hom_inv_id)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ βL.inv)
        ((detCohomologyMap_comp _ _).symm.trans
          ((congrArg detCohomologyMap (Iso.self_symm_id _)).trans (detCohomologyMap_refl _)))).trans
            (Category.id_comp _))
    -- the comparison maps of the two sides, factored through the base change maps
    have hl : lhs.map g = (tensorPullback (π.map g).left _ _ ≫
        tensorMap βEL.hom (tensorPowerPullback (π.map g).left _ r ≫ tensorPowerMap βO.hom r)) ≫
        tensorMap (detCohomologyMap (tensorMapIso (E.map g) (L.map g))) (𝟙 _) := by
      refine Eq.symm ((comp_tensorMap _ _ _ _ _).trans (congrArg (_ ≫ ·) (congrArg₂ tensorMap
        mapEL.symm ?_)))
      exact (Category.comp_id _).trans (congrArg (fun z => _ ≫ tensorPowerMap z r) mapO.symm)
    have hr : rhs.map g = (tensorPullback (π.map g).left _ _ ≫
        tensorMap (tensorPullback (π.map g).left _ _ ≫
            tensorMap βE.hom (tensorPowerPullback (π.map g).left _ r ≫ tensorPowerMap βL.hom r))
          (weilPairingPullback (π.map g) βΔL βΔ βL βO)) ≫
        tensorMap (tensorMap (detCohomologyMap (E.map g))
            (tensorPowerMap (detCohomologyMap (L.map g)) r))
          (weilPairingMap (detIso (E.map g) r) (L.map g)) := by
      refine Eq.symm ((comp_tensorMap _ _ _ _ _).trans (congrArg (_ ≫ ·) (congrArg₂ tensorMap
        ?_ ?_)))
      · exact (comp_tensorMap _ _ _ _ _).trans (congrArg (_ ≫ ·) (congrArg₂ tensorMap mapE.symm
          ((comp_tensorPowerMap _ _ _).trans
            (congrArg (fun z => _ ≫ tensorPowerMap z r) mapL.symm))))
      · refine (comp_tensorMap _ _ _ _ _).trans (congrArg (_ ≫ ·) (congrArg₂ tensorMap ?_
          ((Category.comp_id _).trans mapO.symm)))
        refine (comp_tensorMap _ _ _ _ _).trans (congrArg (_ ≫ ·) (congrArg₂ tensorMap ?_
          (comp_eq_of_heq ((L.isLineBundle_detModule bc).dual_map g).symm rfl rfl rfl
            HEq.rfl HEq.rfl HEq.rfl |> ((comp_dualMap _ _ _).trans
              (congrArg (fun z => _ ≫ dualMap z) invL.symm)).trans)))
        exact (comp_tensorMap _ _ _ _ _).trans (congrArg (_ ≫ ·) (congrArg₂ tensorMap mapΔL.symm
          (comp_eq_of_heq ((Δ₁.isLineBundle_detModule bc).dual_map g).symm rfl rfl rfl
            HEq.rfl HEq.rfl HEq.rfl |> ((comp_dualMap _ _ _).trans
              (congrArg (fun z => _ ≫ dualMap z) invΔ.symm)).trans)))
    have w := (comp_eq_comp_of_squares rfl rfl hsq hnat).symm
    exact comp_eq_comp_of_heq w
      rfl rfl rfl rfl HEq.rfl ((heq_of_eq hr).trans
        (heq_comp rfl rfl rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl) HEq.rfl))
      ((heq_of_eq hl).trans
        (heq_comp rfl rfl rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl) HEq.rfl)) HEq.rfl
  refine Units.ext ?_
  have e := StackModule.mk_eq_mk_iff
    (hL := fun y => (hELf y).tensorObj (StackModule.hasFrames_power hOf r y))
    (hM := fun y => ((hEf y).tensorObj (StackModule.hasFrames_power hLf r y)).tensorObj
      ((((hΔLf y).tensorObj (hΔf y).dual).tensorObj (hLf y).dual).tensorObj (hOf y))) |>.2 key
  rw [← StackModule.mk_mul_mk hELf (StackModule.hasFrames_power hOf r),
    ← StackModule.mk_mul_mk (fun y => (hEf y).tensorObj (StackModule.hasFrames_power hLf r y))
      (fun y => (((hΔLf y).tensorObj (hΔf y).dual).tensorObj (hLf y).dual).tensorObj (hOf y)),
    ← StackModule.mk_mul_mk hEf (StackModule.hasFrames_power hLf r),
    ← StackModule.mk_mul_mk (fun y => ((hΔLf y).tensorObj (hΔf y).dual).tensorObj (hLf y).dual) hOf,
    ← StackModule.mk_mul_mk (fun y => (hΔLf y).tensorObj (hΔf y).dual) (fun y => (hLf y).dual),
    ← StackModule.mk_mul_mk hΔLf (fun y => (hΔf y).dual),
    StackModule.mk_power, StackModule.mk_power,
    StackModule.mk_dual_eq (Δ₁.isLineBundle_detModule bc),
    StackModule.mk_dual_eq (L.isLineBundle_detModule bc)] at e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  exact e

end StackFamily

end DetCohomology

end AlgebraicGeometry
