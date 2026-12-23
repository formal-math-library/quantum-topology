import Canon.AlgebraicGeometry.Adic.ProEtale.LisseSheaf
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sheaves.Sheaf
import Canon.CategoryTheory.Sites.ProfiniteGSet
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.NumberTheory.Padics.RingHoms

universe u v w u' v'

open CategoryTheory Limits Opposite

noncomputable section

namespace LisseSheafSanity

/-- The identity family covers every object. -/
theorem coversTop_id {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) :
    J.CoversTop (id : C → C) :=
  fun _ => J.covering_of_eq_top (by simp only [Sieve.ofObjects_id])

/-- Transport of a colimit cokernel cofork along equalities of the two maps. -/
theorem cokernelCofork_transport {D : Type*} [Category D] [HasZeroMorphisms D] {X Y : D}
    {f₁ f₂ : X ⟶ Y} {c : CokernelCofork f₁} {π₂ : Y ⟶ c.pt} (h : IsColimit c) (hf : f₁ = f₂)
    (hπ : c.π = π₂) (w₂ : f₂ ≫ π₂ = 0) : Nonempty (IsColimit (CokernelCofork.ofπ π₂ w₂)) := by
  subst hf hπ
  exact ⟨IsColimit.ofIsoColimit h (Cofork.ext (Iso.refl _))⟩

theorem zsmul_id_apply (G : AddCommGrpCat.{0}) (m : ℤ) (x : G) : (m • 𝟙 G).hom x = m • x :=
  rfl

/-- The inverse system `n ↦ ℤ/p^n` of abelian groups, reductions as transition maps. -/
def zmodPowAb (p : ℕ) : ℕᵒᵖ ⥤ AddCommGrpCat.{0} :=
  Functor.ofOpSequence (X := fun n => AddCommGrpCat.of (ZMod (p ^ n))) fun n =>
    AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))).toAddMonoidHom

variable (p : ℕ)

theorem zmodPowAb_map (n : ℕ) (x : ZMod (p ^ (n + 1))) :
    ((zmodPowAb p).map (homOfLE n.le_succ).op).hom x =
      ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)) x := by
  simp only [zmodPowAb, Functor.ofOpSequence_map_homOfLE_succ]
  rfl

theorem zmod_pow_torsion (n : ℕ) (x : ZMod (p ^ n)) : ((p : ℤ) ^ n) • x = 0 := by
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- The kernel of `ℤ/p^{n+1} → ℤ/p^n` is `p^n ℤ/p^{n+1}`. -/
theorem zmod_pow_ker [hp : Fact p.Prime] (n : ℕ) (x : ZMod (p ^ (n + 1)))
    (hx : ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)) x = 0) :
    ∃ k : ZMod (p ^ (n + 1)), ((p : ℤ) ^ n) • k = x := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨k, hk⟩ := hx
  refine ⟨(k : ZMod (p ^ (n + 1))), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hk]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]

theorem zmod_pow_lift [hp : Fact p.Prime] (n : ℕ) (y : ZMod (p ^ n)) :
    ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))
      ((y.val : ℕ) : ZMod (p ^ (n + 1))) = y := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  simp only [Nat.succ_eq_add_one, ZMod.natCast_val, ZMod.ringHom_map_cast]

theorem zmodPowAb_torsion (n : ℕ) : ((p : ℤ) ^ n) • 𝟙 ((zmodPowAb p).obj (op n)) = 0 := by
  ext x
  exact (zsmul_id_apply _ _ x).trans (zmod_pow_torsion p n x)

theorem zmodPowAb_w (n : ℕ) :
    ((p : ℤ) ^ n • 𝟙 ((zmodPowAb p).obj (op (n + 1)))) ≫
      (zmodPowAb p).map (homOfLE n.le_succ).op = 0 := by
  rw [Preadditive.zsmul_comp, Category.id_comp,
    ← Category.comp_id ((zmodPowAb p).map (homOfLE n.le_succ).op), ← Preadditive.comp_zsmul,
    zmodPowAb_torsion, Limits.comp_zero]

/-- `ℤ/p^{n+1} → ℤ/p^n` is the cokernel of `p^n` in abelian groups. -/
theorem zmodPowAb_isCokernel [Fact p.Prime] (n : ℕ) :
    Nonempty (IsColimit (CokernelCofork.ofπ _ (zmodPowAb_w p n))) := by
  let S := ShortComplex.mk _ _ (zmodPowAb_w p n)
  have hS : S.Exact := by
    rw [ShortComplex.ab_exact_iff]
    intro x hx
    obtain ⟨k, hk⟩ := zmod_pow_ker p n x ((zmodPowAb_map p n x).symm.trans hx)
    exact ⟨k, hk⟩
  have : Epi S.g := (AddCommGrpCat.epi_iff_surjective _).2 fun y =>
    ⟨_, (zmodPowAb_map p n _).trans (zmod_pow_lift p n y)⟩
  exact ⟨hS.gIsCokernel⟩

/-- The system of constant sheaves `ℤ/p^n` is standard: its transitions are cokernels of `p^n`. -/
theorem zmodPowAb_sheaf_standard {C : Type} [SmallCategory C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{0}] [Fact p.Prime] {T : C} (hT : IsTerminal T) :
    ∃ hM : ∀ n : ℕ,
        ((p : ℤ) ^ n • 𝟙 ((zmodPowAb p ⋙ constantSheaf J AddCommGrpCat.{0}).obj (op (n + 1)))) ≫
          (zmodPowAb p ⋙ constantSheaf J AddCommGrpCat.{0}).map (homOfLE n.le_succ).op = 0,
      ∀ n, Nonempty (IsColimit (CokernelCofork.ofπ _ (hM n))) := by
  have := (constantSheafAdj J AddCommGrpCat.{0} hT).leftAdjoint_preservesColimits
  refine ⟨fun n => ?_, fun n => ?_⟩
  · dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [← (constantSheaf J AddCommGrpCat.{0}).map_id, ← Functor.map_zsmul, ← Functor.map_comp,
      zmodPowAb_w, Functor.map_zero]
  · obtain ⟨h⟩ := zmodPowAb_isCokernel p n
    exact cokernelCofork_transport (CokernelCofork.mapIsColimit _ h _)
      (by rw [Functor.map_zsmul]; exact congrArg _ ((constantSheaf J _).map_id _)) rfl _

/-- Agreement with the upstream pro-category (nt-def-pro-object): `op (colim_n Hom(L_n, -))` is a
pro-object, i.e. a small cofiltered limit of corepresentables in `(D ⥤ Type)ᵒᵖ`. -/
theorem isProObject_proCorep {D : Type u'} [Category.{v'} D] (L : ℕᵒᵖ ⥤ D) :
    IsProObject (Opposite.op L.proCorep) := by
  let e : AsSmall.{v'} ℕᵒᵖ ≌ ℕᵒᵖ := AsSmall.equiv.symm
  have : IsCofiltered (AsSmall.{v'} ℕᵒᵖ) := IsCofiltered.of_equivalence AsSmall.equiv
  let s := (colimit.cocone (L.rightOp ⋙ coyoneda)).op
  have hs : IsLimit s := (colimit.isColimit _).op
  exact ⟨AsSmall.{v'} ℕᵒᵖ, inferInstance, this, e.functor ⋙ L, (s.whisker e.functor).π,
    ⟨IsLimit.whiskerEquivalence hs e⟩⟩

/-- A system with zero transition maps is pro-zero: `colim_n Hom(L_n, d)` is a point. -/
theorem proCorep_subsingleton_of_zero {D : Type u} [Category.{v} D] [HasZeroMorphisms D]
    (L : ℕᵒᵖ ⥤ D) (hL : ∀ n, L.map (homOfLE (Nat.le_succ n)).op = 0) (d : D) :
    Subsingleton (L.proCorep.obj d) := by
  unfold Functor.proCorep
  let F := (L.rightOp ⋙ coyoneda) ⋙ (evaluation D (Type v)).obj d
  let e := colimitObjIsoColimitCompEvaluation (L.rightOp ⋙ coyoneda) d
  have hw : ∀ (j j' : ℕ) (f : j ⟶ j') (y : L.obj (op j) ⟶ d),
      colimit.ι F j' (L.map f.op ≫ y) = colimit.ι F j y := fun j j' f y =>
    colimit.w_apply (F := F) f y
  have h0 : ∀ j, colimit.ι F j (0 : L.obj (op j) ⟶ d) =
      colimit.ι F 0 (0 : L.obj (op 0) ⟶ d) := by
    intro j
    rw [← hw 0 j (homOfLE (Nat.zero_le j)) 0, comp_zero]
  have key : ∀ x : colimit F, x = colimit.ι F 0 (0 : L.obj (op 0) ⟶ d) := by
    intro x
    obtain ⟨j, y, rfl⟩ := Types.jointly_surjective' x
    rw [← hw j (j + 1) (homOfLE (Nat.le_succ j)) y, hL, zero_comp, h0]
  refine ⟨fun a b => e.toEquiv.injective ?_⟩
  exact (key _).trans (key _).symm

attribute [local instance] IsFiltered.isConnected in
/-- The constant system at `X` is pro-represented by `X`: `colim_n Hom(X, d) = Hom(X, d)`. -/
theorem proCorep_const {D : Type u} [Category.{v} D] (X d : D) :
    Nonempty (((Functor.const ℕᵒᵖ).obj X).proCorep.obj d ≃ (X ⟶ d)) := by
  unfold Functor.proCorep
  let G := ((Functor.const ℕᵒᵖ).obj X).rightOp ⋙ coyoneda
  let F := G ⋙ (evaluation D (Type v)).obj d
  have eF : F ≅ (Functor.const ℕ).obj (X ⟶ d) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro j j' f
      ext y
      exact Category.id_comp y)
  exact ⟨(colimitObjIsoColimitCompEvaluation G d ≪≫ HasColimit.isoOfNatIso eF ≪≫
    colimit.isoColimitCocone ⟨_, isColimitConstCocone ℕ (X ⟶ d)⟩).toEquiv⟩

/-- The successor functor `n ↦ n + 1` of `ℕ`. -/
def succFunctor : ℕ ⥤ ℕ := Monotone.functor (f := Nat.succ) fun _ _ h => Nat.succ_le_succ h

instance : succFunctor.Final :=
  Functor.final_of_exists_of_isFiltered _ (fun n => ⟨n, ⟨homOfLE n.le_succ⟩⟩)
    (fun {_ _} _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)

/-- Dropping the first term of a system does not change its pro-object. -/
def proCorepShiftIso {D : Type u'} [Category.{v'} D] (L : ℕᵒᵖ ⥤ D) :
    (succFunctor.op ⋙ L).proCorep ≅ L.proCorep :=
  Functor.Final.colimitIso succFunctor (L.rightOp ⋙ coyoneda)

/-- Isomorphic systems have isomorphic pro-objects. -/
def proCorepIsoOfIso {D : Type u'} [Category.{v'} D] {L M : ℕᵒᵖ ⥤ D} (e : L ≅ M) :
    L.proCorep ≅ M.proCorep :=
  HasColimit.isoOfNatIso (Functor.isoWhiskerRight
    (NatIso.ofComponents (fun n => (e.app (op n)).op.symm)
      (fun f => Quiver.Hom.unop_inj (by
        simp only [Functor.rightOp_obj, Functor.rightOp_map, Iso.symm_hom, Iso.op_inv, unop_comp,
          Quiver.Hom.unop_op]
        exact (e.inv.naturality f.op).symm))) coyoneda)

/-- On a site with a terminal object, the constant system `n ↦ ℤ/p^n` is a lisse
`ℤ_p`-sheaf. -/
theorem isLisseZpSheaf_zmodPow {C : Type} [SmallCategory C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{0}] [hp : Fact p.Prime] {T : C} (hT : IsTerminal T) :
    Sheaf.IsLisseZpSheaf J p (zmodPowAb p ⋙ constantSheaf J AddCommGrpCat.{0}) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine ⟨fun n => ?_, fun n => ⟨C, id, coversTop_id J, fun U => ⟨_, ?_, ⟨Iso.refl _⟩⟩⟩, ?_⟩
  · dsimp only [Functor.comp_obj]
    rw [← (constantSheaf J AddCommGrpCat.{0}).map_id, ← Functor.map_zsmul, zmodPowAb_torsion,
      Functor.map_zero]
  · change Finite (ZMod (p ^ n)); infer_instance
  · obtain ⟨hM, hc⟩ := zmodPowAb_sheaf_standard p J hT
    exact ⟨_, hM, hc, ⟨Iso.refl _⟩⟩

/-- The system `n ↦ ℤ/p^(n-1)`, i.e. `0, ℤ/p^0, ℤ/p, ℤ/p^2, …`, with the reductions: the standard
system delayed by one step. It is not standard itself (its `ℤ/p^{n+1}/p^{n+1}` is not `ℤ/p^n`). -/
def zmodPowAbShift (p : ℕ) : ℕᵒᵖ ⥤ AddCommGrpCat.{0} :=
  Functor.ofOpSequence (X := fun n => AddCommGrpCat.of (ZMod (p ^ (n - 1)))) fun n =>
    AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow p (Nat.sub_le_sub_right n.le_succ 1))
      (ZMod (p ^ (n - 1)))).toAddMonoidHom

theorem zmodPowAbShift_map (n : ℕ) (x : ZMod (p ^ (n + 1 - 1))) :
    ((zmodPowAbShift p).map (homOfLE n.le_succ).op).hom x =
      ZMod.castHom (pow_dvd_pow p (Nat.sub_le_sub_right n.le_succ 1)) (ZMod (p ^ (n - 1))) x := by
  simp only [zmodPowAbShift, Functor.ofOpSequence_map_homOfLE_succ]
  rfl

/-- The standard system is the delayed one with its first term dropped. -/
def zmodPowAbShiftIso : zmodPowAb p ≅ succFunctor.op ⋙ zmodPowAbShift p where
  hom := NatTrans.ofOpSequence (fun n => 𝟙 _) fun n => by
    ext x
    change ((zmodPowAb p).map (homOfLE n.le_succ).op).hom x =
      ((zmodPowAbShift p).map (homOfLE (n + 1).le_succ).op).hom x
    exact (zmodPowAb_map p n x).trans (zmodPowAbShift_map p (n + 1) x).symm
  inv := NatTrans.ofOpSequence (fun n => 𝟙 _) fun n => by
    ext x
    change ((zmodPowAbShift p).map (homOfLE (n + 1).le_succ).op).hom x =
      ((zmodPowAb p).map (homOfLE n.le_succ).op).hom x
    exact (zmodPowAbShift_map p (n + 1) x).trans (zmodPowAb_map p n x).symm

theorem zmodPowAbShift_torsion (n : ℕ) :
    ((p : ℤ) ^ n) • 𝟙 ((zmodPowAbShift p).obj (op n)) = 0 := by
  ext x
  have h : (p : ℤ) ^ n = (p : ℤ) ^ (n - (n - 1)) * (p : ℤ) ^ (n - 1) := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.sub_le n 1)]
  refine (zsmul_id_apply _ _ x).trans ?_
  change ((p : ℤ) ^ n) • (x : ZMod (p ^ (n - 1))) = 0
  rw [h, mul_smul]
  exact (congrArg _ (zmod_pow_torsion p (n - 1) x)).trans (zsmul_zero _)

/-- A lisse `ℤ_p`-sheaf whose standard model is not itself: the delayed system of constant
sheaves `0, ℤ/p^0, ℤ/p, …` is lisse, through a pro-isomorphism (not a levelwise isomorphism) with
the standard system `n ↦ ℤ/p^n`. -/
theorem isLisseZpSheaf_zmodPowShift {C : Type} [SmallCategory C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{0}] [hp : Fact p.Prime] {T : C} (hT : IsTerminal T) :
    Sheaf.IsLisseZpSheaf J p (zmodPowAbShift p ⋙ constantSheaf J AddCommGrpCat.{0}) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine ⟨fun n => ?_, fun n => ⟨C, id, coversTop_id J, fun U => ⟨_, ?_, ⟨Iso.refl _⟩⟩⟩, ?_⟩
  · dsimp only [Functor.comp_obj]
    rw [← (constantSheaf J AddCommGrpCat.{0}).map_id, ← Functor.map_zsmul,
      zmodPowAbShift_torsion, Functor.map_zero]
  · change Finite (ZMod (p ^ (n - 1))); infer_instance
  · obtain ⟨hM, hc⟩ := zmodPowAb_sheaf_standard p J hT
    exact ⟨_, hM, hc, ⟨proCorepIsoOfIso (Functor.isoWhiskerRight (zmodPowAbShiftIso p) _) ≪≫
      proCorepShiftIso (zmodPowAbShift p ⋙ constantSheaf J AddCommGrpCat.{0})⟩⟩

/-- Degenerate case: the `n = 0` term of a lisse `ℤ_p`-sheaf is zero (`ℤ/p^0 = 0`). -/
theorem isZero_zero_of_isLisseZpSheaf {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (p : ℕ) [Fact p.Prime] [HasWeakSheafify J AddCommGrpCat.{w}]
    {L : ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{w}} (h : Sheaf.IsLisseZpSheaf J p L) :
    IsZero (L.obj (op 0)) :=
  (IsZero.iff_id_eq_zero _).2 (by simpa only [pow_zero, one_smul] using h.torsion 0)

local instance factPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The constant lisse `ℤ_2`-sheaf on `ℝ`, i.e. the inverse system of constant sheaves
`ℤ/2^n` on the site of open subsets of the real line, with the reductions `ℤ/2^{n+1} → ℤ/2^n` as
transition maps (the case `p = 2`).
See more: scholze-padic-hodge-rigid, Definition 8.1, first paragraph.
Catalogue: nt-def-lisse-z-p-sheaf. -/
theorem isLisseZpSheaf_const_real :
    Sheaf.IsLisseZpSheaf (Opens.grothendieckTopology ℝ) 2
      (zmodPowAb 2 ⋙
        constantSheaf (Opens.grothendieckTopology ℝ) AddCommGrpCat.{0}) :=
  isLisseZpSheaf_zmodPow 2 _ isTerminalTop

/-- Every transition map of `zmodPowSystem` is the reduction. -/
theorem zmodPowSystem_map_apply {m n : ℕ} (h : m ≤ n) (x : ULift.{w} (ZMod (p ^ n))) :
    ((Sheaf.zmodPowSystem.{w} p).map (homOfLE h).op).hom x =
      ULift.up (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x.down) := by
  have := RingHom.ext_zmod (ULift.ringEquiv.toRingHom.comp
    (((Sheaf.zmodPowSystem.{w} p).map (homOfLE h).op).hom.comp ULift.ringEquiv.symm.toRingHom))
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)))
  exact congrArg ULift.up (RingHom.congr_fun this x.down)

/-- The maps of a cone over `zmodPowSystem` are compatible with the reductions. -/
theorem cone_compat (s : Cone (Sheaf.zmodPowSystem.{w} p)) (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) :
    (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k₁))).comp
        (ULift.ringEquiv.toRingHom.comp (s.π.app (op k₂)).hom) =
      ULift.ringEquiv.toRingHom.comp (s.π.app (op k₁)).hom := by
  ext x
  exact (congrArg ULift.down (zmodPowSystem_map_apply p hk _)).symm.trans
    (congrArg ULift.down (ConcreteCategory.congr_hom (s.w (homOfLE hk).op) x))

section PadicInt

variable [Fact p.Prime]

/-- Mathlib's `ℤ_[p]` with its reductions `ℤ_[p] → ℤ/p^n`, a cone over `zmodPowSystem`. -/
def padicIntCone : Cone (Sheaf.zmodPowSystem.{w} p) where
  pt := RingCat.of (ULift.{w} ℤ_[p])
  π :=
    { app n := RingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
        ((PadicInt.toZModPow n.unop).comp ULift.ringEquiv.toRingHom))
      naturality {m n} f := by
        have h : n.unop ≤ m.unop := leOfHom f.unop
        have hf : f = (homOfLE h).op := Subsingleton.elim _ _
        subst hf
        ext x
        refine (congrArg ULift.up ?_).trans (zmodPowSystem_map_apply p h _).symm
        exact (RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow _ _ h) x.down).symm }

/-- `ℤ_[p]` is the limit of the rings `ℤ/p^n` (Mathlib's `PadicInt.lift`). -/
def padicIntConeIsLimit : IsLimit (padicIntCone.{w} p) where
  lift s := RingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp (PadicInt.lift (cone_compat p s)))
  fac s n := by
    ext x
    exact congrArg ULift.up (RingHom.congr_fun (PadicInt.lift_spec (cone_compat p s) n.unop) x)
  uniq s m hm := by
    ext x
    refine congrArg ULift.up (PadicInt.ext_of_toZModPow.1 fun n => ?_)
    rw [← RingHom.comp_apply, PadicInt.lift_spec]
    exact congrArg ULift.down (ConcreteCategory.congr_hom (hm (op n)) x)

end PadicInt

/-- Sheafification exists for the trivial topology `⊥` (every presheaf is a sheaf). -/
theorem hasWeakSheafify_bot {C : Type u} [Category.{v} C] (D : Type u') [Category.{v'} D] :
    HasWeakSheafify (⊥ : GrothendieckTopology C) D :=
  ⟨_, ⟨(sheafBotEquivalence D).symm.toAdjunction⟩⟩

/-- For the trivial topology, the sections of the constant sheaf at `M` are `M`. -/
def constantSheafBotSections {C : Type u} [Category.{v} C] (D : Type u') [Category.{v'} D]
    [HasWeakSheafify (⊥ : GrothendieckTopology C) D] (X : C) :
    constantSheaf (⊥ : GrothendieckTopology C) D ⋙ (sheafSections _ D).obj (op X) ≅ 𝟭 D :=
  Functor.isoWhiskerLeft (Functor.const Cᵒᵖ)
      (Functor.isoWhiskerRight ((sheafificationAdjunction _ D).leftAdjointUniq
        (sheafBotEquivalence D).symm.toAdjunction) ((sheafSections _ D).obj (op X))) ≪≫
    Functor.constCompEvaluationObj D (op X)

/-- Characterisation: where constant sheaves have their values as sections (the trivial
topology, e.g. the one-point site), the ring of sections of `Ẑ_p` is Mathlib's `ℤ_[p]`. -/
theorem zpHat_sections_bot [Fact p.Prime] {C : Type u} [Category.{v} C]
    [HasWeakSheafify (⊥ : GrothendieckTopology C) RingCat.{w}] (X : C) :
    Nonempty (((sheafSections (⊥ : GrothendieckTopology C) RingCat.{w}).obj (op X)).obj
      (Sheaf.zpHat _ p) ≃+* ℤ_[p]) := by
  let G := (sheafSections (⊥ : GrothendieckTopology C) RingCat.{w}).obj (op X)
  have : PreservesLimitsOfShape ℕᵒᵖ G :=
    inferInstanceAs (PreservesLimitsOfShape _ (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj _))
  let e : G.obj (Sheaf.zpHat _ p) ≅ (padicIntCone.{w} p).pt :=
    preservesLimitIso G _ ≪≫
      HasLimit.isoOfNatIso (Functor.isoWhiskerLeft (Sheaf.zmodPowSystem.{w} p)
        (constantSheafBotSections RingCat.{w} X) ≪≫ Functor.rightUnitor _) ≪≫
      (limit.isLimit _).conePointUniqueUpToIso (padicIntConeIsLimit p)
  exact ⟨e.ringCatIsoToRingEquiv.trans ULift.ringEquiv⟩

/-- Degenerate case: the `n = 0` term `ℤ/p^0` of the system defining `Ẑ_p` is the zero ring. -/
theorem zmodPowSystem_zero_subsingleton (p : ℕ) :
    Subsingleton ((Sheaf.zmodPowSystem.{w} p).obj (op 0)) := by
  change Subsingleton (ULift.{w} (ZMod (p ^ 0)))
  rw [pow_zero]
  infer_instance

section Modules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The rank-one free sheaf of `R`-modules (`R = B_dR⁺`: `B_dR⁺` itself) is a local
system. -/
theorem isLocalSystem_free_punit [∀ X, HasSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasBinaryProducts C] (R : Sheaf J RingCat.{w}) :
    (SheafOfModules.free (R := R) PUnit.{w + 1}).IsLocalSystem :=
  ⟨(SheafOfModules.free.generatingSections PUnit).localGeneratorsData, inferInstance,
    ⟨fun _ => ⟨inferInstanceAs (Finite PUnit)⟩⟩⟩

/-- Degenerate case: the zero sheaf `R^0` (rank `0`) is a local system. -/
theorem isLocalSystem_free_pempty [∀ X, HasSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasBinaryProducts C] (R : Sheaf J RingCat.{w}) :
    (SheafOfModules.free (R := R) PEmpty.{w + 1}).IsLocalSystem :=
  ⟨(SheafOfModules.free.generatingSections PEmpty).localGeneratorsData, inferInstance,
    ⟨fun _ => ⟨inferInstanceAs (Finite PEmpty)⟩⟩⟩

section Over

variable [∀ X, HasSheafify (J.over X) AddCommGrpCat.{w}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Agreement: a local system is of finite type (Mathlib's `IsFiniteType`). -/
theorem isFiniteType_of_isLocalSystem {R : Sheaf J RingCat.{w}} {M : SheafOfModules.{w} R}
    (h : M.IsLocalSystem) : M.IsFiniteType := by
  obtain ⟨q, -, hq⟩ := h
  exact ⟨⟨q, hq⟩⟩

/-- Test for `IsZpLocalSystem`: the rank-one free `Ẑ_p`-module is a lisse `ℤ_p`-sheaf. -/
theorem isZpLocalSystem_free_punit [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasBinaryProducts C] (p : ℕ) [Fact p.Prime]
    [HasWeakSheafify J RingCat.{w}] :
    SheafOfModules.IsZpLocalSystem p (SheafOfModules.free (R := Sheaf.zpHat J p) PUnit.{w + 1}) :=
  isLocalSystem_free_punit _

/-- Degenerate case: the zero sheaf `Ẑ_p^0` is a lisse `ℤ_p`-sheaf (of rank `0`). -/
theorem isZpLocalSystem_free_pempty [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasBinaryProducts C] (p : ℕ) [Fact p.Prime]
    [HasWeakSheafify J RingCat.{w}] :
    SheafOfModules.IsZpLocalSystem p
      (SheafOfModules.free (R := Sheaf.zpHat J p) PEmpty.{w + 1}) :=
  isLocalSystem_free_pempty _

/-- Agreement: a lisse `ℤ_p`-sheaf on `X_proét` is a locally free `Ẑ_p`-module (Mathlib's
`IsLocallyFree`). -/
theorem isLocallyFree_of_isZpLocalSystem (p : ℕ) [Fact p.Prime] [HasWeakSheafify J RingCat.{w}]
    {L : SheafOfModules.{w} (Sheaf.zpHat J p)} (h : SheafOfModules.IsZpLocalSystem p L) :
    L.IsLocallyFree := by
  obtain ⟨q, hq, -⟩ := h
  exact ⟨⟨q, hq⟩⟩

end Over

variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- With no relations, `cokerMatrix` is the free module `R^I`. -/
theorem cokerMatrix_noRelations {R : Sheaf J RingCat.{w}} {I : Type w} [Fintype I]
    (A : PEmpty.{w + 1} → I → ℤ) :
    Nonempty (SheafOfModules.cokerMatrix (R := R) A ≅ SheafOfModules.free I) := by
  unfold SheafOfModules.cokerMatrix
  exact ⟨cokernelIsoOfEq (Sigma.hom_ext _ _ (fun k => k.elim)) ≪≫ cokernelZeroIsoTarget⟩

variable (p : ℕ) [Fact p.Prime] [HasWeakSheafify J RingCat.{w}]

/-- `Ẑ_p` itself, as a rank-one `Ẑ_p`-module, is a lisse `Ẑ_p`-sheaf. -/
theorem isLisseZpHat_unit : (SheafOfModules.unit (Sheaf.zpHat J p)).IsLisseZpHat p := by
  let R := Sheaf.zpHat J p
  have h0 : (Sigma.desc (fun k : PEmpty.{w + 1} =>
      ∑ i : PUnit.{w + 1}, (fun (_ : PEmpty.{w + 1}) (_ : PUnit.{w + 1}) => (0 : ℤ)) k i •
        SheafOfModules.ιFree (R := R) i) :
      ∐ (fun _ : PEmpty.{w + 1} => SheafOfModules.unit R) ⟶ SheafOfModules.free PUnit.{w + 1}) =
      0 := Sigma.hom_ext _ _ (fun k => k.elim)
  let e : SheafOfModules.unit R ≅ SheafOfModules.cokerMatrix (R := R)
      (fun (_ : PEmpty.{w + 1}) (_ : PUnit.{w + 1}) => (0 : ℤ)) :=
    (coproductUniqueIso (fun _ : PUnit.{w + 1} => SheafOfModules.unit R)).symm ≪≫
      (cokernelZeroIsoTarget (X := ∐ (fun _ : PEmpty.{w + 1} => SheafOfModules.unit R))
        (Y := SheafOfModules.free PUnit.{w + 1})).symm ≪≫ (cokernelIsoOfEq h0).symm
  exact ⟨C, id, coversTop_id J, fun U => ⟨PUnit, PEmpty, inferInstance, inferInstance,
    fun _ _ => 0, ⟨(SheafOfModules.overFunctor R U).mapIso e⟩⟩⟩

/-- Degenerate case: the zero module (any zero sheaf of `Ẑ_p`-modules) is a lisse `Ẑ_p`-sheaf. -/
theorem isLisseZpHat_of_isZero {L : SheafOfModules.{w} (Sheaf.zpHat J p)} (hL : IsZero L) :
    L.IsLisseZpHat p := by
  let A : PEmpty.{w + 1} → PEmpty.{w + 1} → ℤ := fun k => k.elim
  have hF : IsZero (SheafOfModules.free (R := Sheaf.zpHat J p) PEmpty.{w + 1}) :=
    (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ (fun k => k.elim))
  obtain ⟨e⟩ := cokerMatrix_noRelations (R := Sheaf.zpHat J p) A
  exact ⟨C, id, coversTop_id J, fun U => ⟨PEmpty, PEmpty, inferInstance, inferInstance, A,
    ⟨(SheafOfModules.overFunctor _ U).mapIso (hL.iso (hF.of_iso e))⟩⟩⟩

/-- Torsion is allowed: `Ẑ_p/p = ℤ/p`, the cokernel of `p : Ẑ_p → Ẑ_p`, is a lisse
`Ẑ_p`-sheaf (through its identification with the `1 × 1` matrix cokernel `cokerMatrix (p)`). -/
theorem isLisseZpHat_modP :
    (cokernel ((p : ℤ) • 𝟙 (SheafOfModules.unit (Sheaf.zpHat J p)))).IsLisseZpHat p := by
  let R := Sheaf.zpHat J p
  let c := coproductUniqueIso (fun _ : PUnit.{w + 1} => SheafOfModules.unit R)
  let A : PUnit.{w + 1} → PUnit.{w + 1} → ℤ := fun _ _ => (p : ℤ)
  have w : (Sigma.desc (fun k : PUnit.{w + 1} => ∑ i, A k i • SheafOfModules.ιFree (R := R) i) :
      ∐ (fun _ : PUnit.{w + 1} => SheafOfModules.unit R) ⟶ SheafOfModules.free PUnit.{w + 1}) ≫
        c.hom = c.hom ≫ ((p : ℤ) • 𝟙 (SheafOfModules.unit R)) := by
    refine Sigma.hom_ext _ _ fun k => ?_
    erw [Sigma.ι_desc_assoc]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, SheafOfModules.ιFree,
      Finset.sum_singleton, natCast_zsmul, Linear.comp_smul, Category.comp_id, A, c]
    erw [Preadditive.nsmul_comp, ι_coproductUniqueIso_hom]
  let e : cokernel ((p : ℤ) • 𝟙 (SheafOfModules.unit R)) ≅ SheafOfModules.cokerMatrix (R := R) A :=
    (cokernel.mapIso _ _ c c w).symm
  exact ⟨C, id, coversTop_id J, fun U => ⟨PUnit, PUnit, inferInstance, inferInstance, A,
    ⟨(SheafOfModules.overFunctor R U).mapIso e⟩⟩⟩

variable {B : Sheaf J RingCat.{w}}
  (φ : Sheaf.zpHat J p ⟶ ((𝟭 C).sheafPushforwardContinuous RingCat.{w} J J).obj B)
  [(SheafOfModules.pushforward.{w} φ).IsRightAdjoint]

/-- The `B_dR⁺`-local system attached to the rank-one lisse sheaf `Ẑ_p` is `B_dR⁺`. -/
theorem bdRPlusLocalSystem_unit :
    Nonempty (SheafOfModules.bdRPlusLocalSystem p φ (SheafOfModules.unit _) ≅
      SheafOfModules.unit B) :=
  ⟨(SheafOfModules.pullback φ).mapIso
      (coproductUniqueIso (fun _ : PUnit.{w + 1} => SheafOfModules.unit _)).symm ≪≫
    SheafOfModules.pullbackObjFreeIso φ PUnit.{w + 1} ≪≫
    coproductUniqueIso (fun _ : PUnit.{w + 1} => SheafOfModules.unit B)⟩

/-- The `B_dR⁺`-local system attached to `Ẑ_p^I` is `(B_dR⁺)^I` (rank is preserved). -/
theorem bdRPlusLocalSystem_free (I : Type w) :
    Nonempty (SheafOfModules.bdRPlusLocalSystem p φ (SheafOfModules.free I) ≅
      SheafOfModules.free I) :=
  ⟨SheafOfModules.pullbackObjFreeIso φ I⟩

end Modules

end LisseSheafSanity
