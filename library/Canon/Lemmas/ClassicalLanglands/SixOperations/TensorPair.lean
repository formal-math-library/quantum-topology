import Canon.Lemmas.ClassicalLanglands.SixOperations.CommutingAction
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafify
import Mathlib.Algebra.Module.End
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Modules over a tensor product of two sheaves of rings

A pair of commuting maps `S ⟶ Q`, `P ⟶ Q` of presheaves of rings over given constants is a tensor
pair when, over every open, it is universal among such pairs.  For a sheaf of rings `E` receiving
`Q` by a locally bijective map, a module over `E` is then an `S`-module with a commuting action
of `P`, so a local functor of modules lifts to the modules with two actions, with its adjoint.

## Main definitions

* `Algebra.TensorProduct.existsUnique_ringHom`: the universal property for ring maps.
* `ClassicalLanglands.IsTensorPair`: tensor pairs.
* `ClassicalLanglands.IsTensorPair.liftModule`: the module of a commuting action.
* `ClassicalLanglands.IsTensorPair.liftFunctor`, `ClassicalLanglands.IsTensorPair.liftAdjunction`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace Algebra.TensorProduct

/-- **The tensor product of algebras is universal among pairs of commuting ring maps agreeing on
the scalars**, into any ring. -/
theorem existsUnique_ringHom {k A B R : Type u} [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [Ring R] (f : A →+* R) (g : B →+* R) (hfg : ∀ a b, Commute (f a) (g b))
    (hk : ∀ c, f (algebraMap k A c) = g (algebraMap k B c)) :
    ∃! h : TensorProduct k A B →+* R, h.comp includeLeftRingHom = f ∧
      h.comp (includeRight (R := k) (A := A) (B := B)).toRingHom = g := by
  let C : Subring R := Subring.centralizer (Set.range fun c => f (algebraMap k A c))
  have hfC : ∀ a, f a ∈ C := fun a => Subring.mem_centralizer_iff.2 <| by
    rintro _ ⟨c, rfl⟩
    exact (map_mul f _ _).symm.trans
      ((congrArg f (Algebra.commutes c a)).trans (map_mul f _ _))
  have hgC : ∀ b, g b ∈ C := fun b => Subring.mem_centralizer_iff.2 <| by
    rintro _ ⟨c, rfl⟩
    simp only [hk]
    exact (map_mul g _ _).symm.trans
      ((congrArg g (Algebra.commutes c b)).trans (map_mul g _ _))
  let : Algebra k C := RingHom.toAlgebra' ((f.comp (algebraMap k A)).codRestrict C fun c => hfC _)
    fun c x => Subtype.ext (Subring.mem_centralizer_iff.1 x.2 _ ⟨c, rfl⟩)
  let l : TensorProduct k A B →ₐ[k] C := lift
    { f.codRestrict C hfC with commutes' := fun c => rfl }
    { g.codRestrict C hgC with commutes' := fun c => Subtype.ext (hk c).symm }
    fun a b => Subtype.ext (hfg a b)
  refine ⟨C.subtype.comp l.toRingHom, ⟨RingHom.ext fun a => ?_, RingHom.ext fun b => ?_⟩, ?_⟩
  · exact (congrArg Subtype.val (lift_tmul _ _ _ a 1)).trans
      ((congrArg (f a * ·) (map_one g)).trans (mul_one _))
  · exact (congrArg Subtype.val (lift_tmul _ _ _ 1 b)).trans
      ((congrArg (· * g b) (map_one f)).trans (one_mul _))
  · rintro h ⟨h₁, h₂⟩
    refine RingHom.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      have e : TensorProduct.tmul k a b = TensorProduct.tmul k a 1 * TensorProduct.tmul k 1 b := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [e, map_mul, map_mul]
      exact congrArg₂ (· * ·)
        ((RingHom.congr_fun h₁ a).trans ((congrArg Subtype.val (lift_tmul _ _ _ a 1)).trans
          ((congrArg (f a * ·) (map_one g)).trans (mul_one _))).symm)
        ((RingHom.congr_fun h₂ b).trans ((congrArg Subtype.val (lift_tmul _ _ _ 1 b)).trans
          ((congrArg (· * g b) (map_one f)).trans (one_mul _))).symm)

end Algebra.TensorProduct

namespace ClassicalLanglands

variable {Y : TopCat.{u}} {S P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {K : Type u} [CommRing K]
  {cS : ∀ U : Opens Y, K →+* S.obj.obj (op U)} {cP : ∀ U : Opens Y, K →+* P.obj.obj (op U)}
  {φ₀ : S.obj ⟶ Q} {π₀ : P.obj ⟶ Q}

/-- A pair of commuting maps of presheaves of rings which agree on the constants and are
universal such over every open. -/
structure IsTensorPair (cS : ∀ U : Opens Y, K →+* S.obj.obj (op U))
    (cP : ∀ U : Opens Y, K →+* P.obj.obj (op U)) (φ₀ : S.obj ⟶ Q) (π₀ : P.obj ⟶ Q) : Prop where
  /-- The images commute. -/
  comm (U : Opens Y) (s : S.obj.obj (op U)) (p : P.obj.obj (op U)) :
    φ₀.app (op U) s * π₀.app (op U) p = π₀.app (op U) p * φ₀.app (op U) s
  /-- The maps agree on the constants. -/
  constants (U : Opens Y) (c : K) : φ₀.app (op U) (cS U c) = π₀.app (op U) (cP U c)
  /-- Commuting pairs that agree on the constants extend uniquely. -/
  existsUnique_lift (U : Opens Y) {R : Type u} [Ring R] (f : S.obj.obj (op U) →+* R)
    (g : P.obj.obj (op U) →+* R) (hfg : ∀ s p, Commute (f s) (g p))
    (hk : ∀ c, f (cS U c) = g (cP U c)) :
    ∃! h : Q.obj (op U) →+* R, h.comp (φ₀.app (op U)).hom = f ∧ h.comp (π₀.app (op U)).hom = g

/-- The constants act in the same way through the two actions. -/
def CommutingAction.HasConstants {N : SheafOfModules.{u} S} (a : CommutingAction P N)
    (cS : ∀ U : Opens Y, K →+* S.obj.obj (op U)) (cP : ∀ U : Opens Y, K →+* P.obj.obj (op U)) :
    Prop :=
  ∀ (V : Opens Y) (c : K) (x : N.val.obj (op V)), a.act V (cP V c) x = cS V c • x

namespace IsTensorPair

variable (h : IsTensorPair cS cP φ₀ π₀)

include h in
/-- A subring containing both images is everything. -/
theorem eq_top {U : Opens Y} {Z : Subring (Q.obj (op U))} (hS : ∀ s, φ₀.app (op U) s ∈ Z)
    (hP : ∀ p, π₀.app (op U) p ∈ Z) : Z = ⊤ := by
  obtain ⟨l, ⟨hl₁, hl₂⟩, -⟩ := h.existsUnique_lift U
    ((φ₀.app (op U)).hom.codRestrict Z hS) ((π₀.app (op U)).hom.codRestrict Z hP)
    (fun s p => Subtype.ext (h.comm U s p)) (fun c => Subtype.ext (h.constants U c))
  obtain ⟨m, -, hm⟩ := h.existsUnique_lift U (φ₀.app (op U)).hom (π₀.app (op U)).hom
    (h.comm U) (h.constants U)
  have e₁ := hm (Z.subtype.comp l) ⟨RingHom.ext fun s => congrArg Subtype.val
    (RingHom.congr_fun hl₁ s), RingHom.ext fun p => congrArg Subtype.val (RingHom.congr_fun hl₂ p)⟩
  have e₂ := hm (RingHom.id _) ⟨RingHom.id_comp _, RingHom.id_comp _⟩
  exact (Subring.eq_top_iff' Z).2 fun x =>
    (congrArg (· ∈ Z) (RingHom.congr_fun (e₁.trans e₂.symm) x)).mp (l x).2

include h in
/-- The two maps of a tensor pair may be exchanged. -/
theorem symm : IsTensorPair cP cS π₀ φ₀ where
  comm U p s := (h.comm U s p).symm
  constants U c := (h.constants U c).symm
  existsUnique_lift U _ _ f g hfg hk := by
    obtain ⟨l, ⟨hl₁, hl₂⟩, hu⟩ := h.existsUnique_lift U g f (fun s p => (hfg p s).symm)
      fun c => (hk c).symm
    exact ⟨l, ⟨hl₂, hl₁⟩, fun m hm => hu m hm.symm⟩

variable {N : SheafOfModules.{u} S} (a : CommutingAction P N) (ha : a.HasConstants cS cP)

include h ha in
theorem existsUnique_actionHom (U : Opens Y) :
    ∃! l : Q.obj (op U) →+* AddMonoid.End (N.val.obj (op U)),
      l.comp (φ₀.app (op U)).hom = Module.toAddMonoidEnd _ _ ∧
        l.comp (π₀.app (op U)).hom =
          { toFun := fun p => (a.act U p).toAddMonoidHom
            map_one' := AddMonoidHom.ext fun x => LinearMap.congr_fun (map_one (a.act U)) x
            map_mul' := fun p q => AddMonoidHom.ext fun x =>
              LinearMap.congr_fun (map_mul (a.act U) p q) x
            map_zero' := AddMonoidHom.ext fun x => LinearMap.congr_fun (map_zero (a.act U)) x
            map_add' := fun p q => AddMonoidHom.ext fun x =>
              LinearMap.congr_fun (map_add (a.act U) p q) x } :=
  h.existsUnique_lift U _ _ (fun s p => AddMonoidHom.ext fun x => ((a.act U p).map_smul s x).symm)
    fun c => AddMonoidHom.ext fun x => (ha U c x).symm

/-- The action of the tensor product on the sections. -/
def actionHom (U : Opens Y) : Q.obj (op U) →+* AddMonoid.End (N.val.obj (op U)) :=
  (h.existsUnique_actionHom a ha U).exists.choose

theorem actionHom_left (U : Opens Y) (s : S.obj.obj (op U)) (x : N.val.obj (op U)) :
    h.actionHom a ha U (φ₀.app (op U) s) x = s • x :=
  DFunLike.congr_fun
    (RingHom.congr_fun (h.existsUnique_actionHom a ha U).exists.choose_spec.1 s) x

theorem actionHom_right (U : Opens Y) (p : P.obj.obj (op U)) (x : N.val.obj (op U)) :
    h.actionHom a ha U (π₀.app (op U) p) x = a.act U p x :=
  DFunLike.congr_fun
    (RingHom.congr_fun (h.existsUnique_actionHom a ha U).exists.choose_spec.2 p) x

theorem resHom_actionHom {U V : Opens Y} (i : V ≤ U) (q : Q.obj (op U))
    (x : N.val.obj (op U)) :
    resHom N i (h.actionHom a ha U q x) =
      h.actionHom a ha V (Q.map (homOfLE i).op q) (resHom N i x) := by
  let Z : Subring (Q.obj (op U)) :=
    { carrier := {q | ∀ x, resHom N i (h.actionHom a ha U q x) =
        h.actionHom a ha V (Q.map (homOfLE i).op q) (resHom N i x)}
      mul_mem' := fun {p q} hp hq x => by
        rw [map_mul, map_mul, map_mul]
        exact (hp _).trans (congrArg _ (hq x))
      one_mem' := fun x => by rw [map_one, map_one, map_one]; rfl
      add_mem' := fun {p q} hp hq x => by
        rw [map_add, map_add, map_add]
        refine (map_add (resHom N i) _ _).trans ?_
        exact congrArg₂ (· + ·) (hp x) (hq x)
      zero_mem' := fun x => by
        rw [map_zero, map_zero, map_zero]
        exact map_zero (resHom N i)
      neg_mem' := fun {p} hp x => by
        rw [map_neg, map_neg, map_neg]
        refine (map_neg (resHom N i) _).trans ?_
        exact congrArg Neg.neg (hp x) }
  have hZ : Z = ⊤ := h.eq_top (fun s x => by
      rw [h.actionHom_left a ha, ← NatTrans.naturality_apply φ₀ (homOfLE i).op s,
        h.actionHom_left a ha]
      exact resHom_smul N i s x) (fun p x => by
      rw [h.actionHom_right a ha, ← NatTrans.naturality_apply π₀ (homOfLE i).op p,
        h.actionHom_right a ha]
      exact a.map_act i p x)
  exact (hZ.ge (Subring.mem_top q) : q ∈ Z) x

/-- The presheaf of modules over `Q` of a commuting action. -/
def presheafModule : PresheafOfModules.{u} Q :=
  letI : ∀ U : (Opens Y)ᵒᵖ, Module (Q.obj U) (N.val.presheaf.obj U) := fun U =>
    Module.compHom (N.val.obj (op U.unop)) (h.actionHom a ha U.unop)
  PresheafOfModules.ofPresheaf N.val.presheaf fun _ _ i q x =>
    h.resHom_actionHom a ha i.unop.le q x

theorem presheafModule_smul (U : Opens Y) (q : Q.obj (op U)) (x : N.val.obj (op U)) :
    (HSMul.hSMul (α := Q.obj (op U)) (β := (h.presheafModule a ha).obj (op U)) q x :
      (h.presheafModule a ha).obj (op U)) = h.actionHom a ha U q x :=
  rfl

variable {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (toE : Q ⟶ E.obj)
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]

/-- The presheaf of groups of `presheafModule` is that of the module. -/
def presheafModuleId : (h.presheafModule a ha).presheaf ⟶ N.val.presheaf :=
  𝟙 _

instance : Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y)
    (h.presheafModuleId a ha) :=
  Presheaf.isLocallyInjective_of_injective _ _ fun _ => Function.injective_id

instance : Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y)
    (h.presheafModuleId a ha) :=
  Presheaf.isLocallySurjective_of_surjective _ _ fun _ => Function.surjective_id

/-- The sheaf of modules over `E` of a commuting action, on the same sheaf of groups. -/
def liftModule : SheafOfModules.{u} E :=
  PresheafOfModules.sheafify (M₀ := h.presheafModule a ha) (A := ⟨N.val.presheaf, N.isSheaf⟩)
    toE (h.presheafModuleId a ha)

theorem liftModule_smul (U : Opens Y) (q : Q.obj (op U)) (x : N.val.obj (op U)) :
    (HSMul.hSMul (α := E.obj.obj (op U)) (β := (h.liftModule a ha toE).val.obj (op U))
      (toE.app (op U) q) x : (h.liftModule a ha toE).val.obj (op U)) =
      h.actionHom a ha U q x :=
  (((PresheafOfModules.toSheafify (M₀ := h.presheafModule a ha)
    (A := ⟨N.val.presheaf, N.isSheaf⟩) toE (h.presheafModuleId a ha)).app
      (op U)).hom.map_smul q x).symm

variable {toE} {φ : S ⟶ E} {π : P ⟶ E} (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)

include hφ in
theorem liftModule_smul_left (U : Opens Y) (s : S.obj.obj (op U)) (x : N.val.obj (op U)) :
    (HSMul.hSMul (α := E.obj.obj (op U)) (β := (h.liftModule a ha toE).val.obj (op U))
      (φ.hom.app (op U) s) x : (h.liftModule a ha toE).val.obj (op U)) = s • x := by
  rw [hφ]
  exact (h.liftModule_smul a ha toE U _ x).trans (h.actionHom_left a ha U s x)

include hπ in
theorem liftModule_smul_right (U : Opens Y) (p : P.obj.obj (op U)) (x : N.val.obj (op U)) :
    (HSMul.hSMul (α := E.obj.obj (op U)) (β := (h.liftModule a ha toE).val.obj (op U))
      (π.hom.app (op U) p) x : (h.liftModule a ha toE).val.obj (op U)) = a.act U p x := by
  rw [hπ]
  exact (h.liftModule_smul a ha toE U _ x).trans (h.actionHom_right a ha U p x)

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE] in
include h hφ hπ in
/-- A map of sheaves of groups commuting with both factors is linear. -/
theorem map_smul_of_commute {A B : SheafOfModules.{u} E}
    (f : ∀ U : Opens Y, A.val.obj (op U) →+ B.val.obj (op U))
    (hres : ∀ {U V : Opens Y} (i : V ≤ U) (x : A.val.obj (op U)),
      f V (resHom A i x) = resHom B i (f U x))
    (hS : ∀ (U : Opens Y) (s : S.obj.obj (op U)) (x : A.val.obj (op U)),
      f U (φ.hom.app (op U) s • x) = φ.hom.app (op U) s • f U x)
    (hP : ∀ (U : Opens Y) (p : P.obj.obj (op U)) (x : A.val.obj (op U)),
      f U (π.hom.app (op U) p • x) = π.hom.app (op U) p • f U x)
    (U : Opens Y) (e : E.obj.obj (op U)) (x : A.val.obj (op U)) : f U (e • x) = e • f U x := by
  have key : ∀ (V : Opens Y) (q : Q.obj (op V)) (y : A.val.obj (op V)),
      f V (toE.app (op V) q • y) = toE.app (op V) q • f V y := fun V q y => by
    let Z : Subring (Q.obj (op V)) :=
      { carrier := {q | ∀ y, f V (toE.app (op V) q • y) = toE.app (op V) q • f V y}
        mul_mem' := fun {p q} hp hq y => by rw [map_mul, mul_smul, mul_smul, hp, hq]
        one_mem' := fun y => by rw [map_one, one_smul, one_smul]
        add_mem' := fun {p q} hp hq y => by rw [map_add, add_smul, add_smul, map_add, hp, hq]
        zero_mem' := fun y => by rw [map_zero, zero_smul, zero_smul, map_zero]
        neg_mem' := fun {p} hp y => by rw [map_neg, neg_smul, neg_smul, map_neg, hp] }
    have hZ : Z = ⊤ := h.eq_top (fun s y => by
        have := hS V s y
        rw [hφ] at this
        exact this) (fun p y => by
        have := hP V p y
        rw [hπ] at this
        exact this)
    exact (hZ.ge (Subring.mem_top q) : q ∈ Z) y
  have hB : Presheaf.IsSeparated (Opens.grothendieckTopology Y) B.val.presheaf :=
    Sheaf.isSeparated ⟨B.val.presheaf, B.isSheaf⟩
  refine hB (op U).unop (Presheaf.imageSieve toE e) (Presheaf.imageSieve_mem _ toE e) _ _ ?_
  rintro V i ⟨q, hq⟩
  change resHom B i.le (f U (e • x)) = resHom B i.le (e • f U x)
  rw [← hres, resHom_smul, resHom_smul, ← hres]
  have hq' : E.obj.map (homOfLE i.le).op e = toE.app (op V) q := by
    rw [Subsingleton.elim (homOfLE i.le) i]
    exact hq.symm
  rw [hq']
  exact key V q _

/-- A map commuting with both actions is one of modules over `E`. -/
def homMk {A B : SheafOfModules.{u} E} (f : ∀ U : Opens Y, A.val.obj (op U) →+ B.val.obj (op U))
    (hres : ∀ {U V : Opens Y} (i : V ≤ U) (x : A.val.obj (op U)),
      f V (resHom A i x) = resHom B i (f U x))
    (hS : ∀ (U : Opens Y) (s : S.obj.obj (op U)) (x : A.val.obj (op U)),
      f U (φ.hom.app (op U) s • x) = φ.hom.app (op U) s • f U x)
    (hP : ∀ (U : Opens Y) (p : P.obj.obj (op U)) (x : A.val.obj (op U)),
      f U (π.hom.app (op U) p • x) = π.hom.app (op U) p • f U x) : A ⟶ B :=
  homOfApp f hres (h.map_smul_of_commute hφ hπ f hres hS hP)

end IsTensorPair

end ClassicalLanglands

end
