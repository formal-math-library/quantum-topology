import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorModule
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Cyclic modules over a sheaf of rings

A sheaf of modules with one generator and one relation is of finite presentation. In every stalk the
multiples of the relation are the elements of the ring that kill the generator. The stalks of the
sheaf of rings itself are free.

## Main results

* `ComplementaryLemmas.CyclicModule.isFinitePresentation`
* `ComplementaryLemmas.CyclicModule.smul_generator_eq_zero`
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite
open ClassicalLanglands.DerivedTensor

noncomputable section

namespace ComplementaryLemmas.CyclicModule

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {M : SheafOfModules.{u} R} {f : SheafOfModules.unit R ⟶ SheafOfModules.unit R}
  {g : SheafOfModules.unit R ⟶ M} {w : f ≫ g = 0}

theorem isZero_stalkObj (hM : IsZero M) (x : X) : IsZero (stalkObj M.val x) :=
  (moduleStalk R.obj x).map_isZero ((SheafOfModules.forget R).map_isZero hM)

theorem isFinitePresentation_of_presentation (P : M.Presentation) (h₁ : Finite P.generators.I)
    (h₂ : Finite P.relations.I) : M.IsFinitePresentation := by
  have hP : P.quasicoherentData.shrink.IsFinitePresentation :=
    SheafOfModules.QuasicoherentData.IsFinitePresentation.mk.{u, u, u, u} fun _ =>
      ⟨⟨h₁⟩, ⟨h₂⟩⟩
  constructor
  exact ⟨_, hP⟩

theorem isFinitePresentation (h : (ShortComplex.mk f g w).Exact) [Epi g] :
    M.IsFinitePresentation := by
  let e : SheafOfModules.free (R := R) PUnit.{u + 1} ≅ SheafOfModules.unit R :=
    coproductUniqueIso fun _ => SheafOfModules.unit R
  let S : ShortComplex (SheafOfModules.{u} R) :=
    ShortComplex.mk (e.hom ≫ f ≫ e.inv) (e.hom ≫ g) (by simp [w])
  have hS : S.Exact := ShortComplex.exact_of_iso
    (ShortComplex.isoMk (S₁ := ShortComplex.mk f g w) (S₂ := S) e.symm e.symm (Iso.refl _)
      (by simp [S]) (by simp [S])) h
  have : Epi S.g := inferInstanceAs (Epi (e.hom ≫ g))
  exact isFinitePresentation_of_presentation
    (SheafOfModules.presentationOfIsCokernelFree S.f S.g S.zero hS.gIsCokernel)
    (inferInstanceAs (Finite PUnit)) (inferInstanceAs (Finite PUnit))

theorem isFinitePresentation_of_isZero (hM : IsZero M) : M.IsFinitePresentation := by
  have : Epi (0 : SheafOfModules.unit R ⟶ M) := ⟨fun _ _ _ => hM.eq_of_src _ _⟩
  exact isFinitePresentation (f := 𝟙 _) (g := 0) (w := comp_zero)
    ((ShortComplex.exact_iff_epi _ rfl).2 (inferInstanceAs (Epi (𝟙 _))))

/-- The germ of the generator. -/
def generator (g : SheafOfModules.unit R ⟶ M) (x : X) : stalkObj M.val x :=
  moduleGerm M.val ⊤ x (Opens.mem_top x) (g.val.app (op ⊤) (1 : R.obj.obj (op ⊤)))

/-- An endomorphism of the sheaf of rings, on sections. -/
def onSections (f : SheafOfModules.unit R ⟶ SheafOfModules.unit R) (U : Opens X)
    (Q : R.obj.obj (op U)) : R.obj.obj (op U) :=
  f.val.app (op U) Q

/-- The germ of the relation. -/
def relation (f : SheafOfModules.unit R ⟶ SheafOfModules.unit R) (x : X) : ringStalk R.obj x :=
  ringGerm R.obj x ⊤ (Opens.mem_top x) (onSections f ⊤ 1)

theorem map_one_app {N : SheafOfModules.{u} R} (g : SheafOfModules.unit R ⟶ N) (U : Opens X) :
    N.val.map (homOfLE (le_top : U ≤ ⊤)).op (g.val.app (op ⊤) (1 : R.obj.obj (op ⊤))) =
      g.val.app (op U) (1 : R.obj.obj (op U)) :=
  (N.unitHomEquiv g).2 (homOfLE (le_top : U ≤ ⊤)).op

theorem smul_app_one {N : SheafOfModules.{u} R} (g : SheafOfModules.unit R ⟶ N) {U : Opens X}
    (Q : R.obj.obj (op U)) :
    Q • (g.val.app (op U) (1 : R.obj.obj (op U)) : N.val.obj (op U)) = g.val.app (op U) Q :=
  ((g.val.app (op U)).hom.map_smul Q (1 : R.obj.obj (op U))).symm.trans
    (congrArg (g.val.app (op U)) (mul_one Q))

theorem ringGerm_smul_generator (g : SheafOfModules.unit R ⟶ M) {U : Opens X} {x : X} (hx : x ∈ U)
    (Q : R.obj.obj (op U)) :
    ringGerm R.obj x U hx Q • generator g x = moduleGerm M.val U x hx (g.val.app (op U) Q) := by
  rw [generator, ← moduleGerm_res le_top hx, map_one_app, ← moduleGerm_smul, smul_app_one]

theorem exists_smul_generator_eq (g : SheafOfModules.unit R ⟶ M) [Epi g] {x : X}
    (t : stalkObj M.val x) : ∃ Q : ringStalk R.obj x, Q • generator g x = t := by
  have h : Epi ((SheafOfModules.stalkAb R x).map g) := inferInstance
  obtain ⟨s, hs⟩ := (AddCommGrpCat.epi_iff_surjective _).1 h t
  obtain ⟨U, hx, Q, rfl⟩ := SheafOfModules.exists_stalkGerm_eq s
  refine ⟨ringGerm R.obj x U hx Q, (ringGerm_smul_generator g hx Q).trans ?_⟩
  exact (SheafOfModules.stalkAb_map_stalkGerm g U x hx Q).symm.trans hs

theorem ringGerm_mul_relation (f : SheafOfModules.unit R ⟶ SheafOfModules.unit R) {U : Opens X}
    {x : X} (hx : x ∈ U) (Q : R.obj.obj (op U)) :
    ringGerm R.obj x U hx Q * relation f x = ringGerm R.obj x U hx (onSections f U Q) := by
  have h1 : relation f x = ringGerm R.obj x U hx (onSections f U 1) :=
    (ringGerm_res (le_top : U ≤ ⊤) hx _).symm.trans
      (congrArg (ringGerm R.obj x U hx) (map_one_app f U))
  rw [h1, ← map_mul]
  exact congrArg (ringGerm R.obj x U hx) (smul_app_one f Q)

theorem smul_generator_eq_zero (h : (ShortComplex.mk f g w).Exact) {x : X}
    {Q : ringStalk R.obj x} (hQ : Q • generator g x = 0) : ∃ T, Q = T * relation f x := by
  obtain ⟨U, hx, Q, rfl⟩ := exists_ringGerm_eq Q
  rw [ringGerm_smul_generator] at hQ
  have h1 := (SheafOfModules.exact_iff_stalkAb _).1 h x
  rw [ShortComplex.ab_exact_iff] at h1
  obtain ⟨t, ht⟩ := h1 (SheafOfModules.stalkGerm _ U x hx Q)
    ((SheafOfModules.stalkAb_map_stalkGerm g U x hx Q).trans hQ)
  obtain ⟨V, hx', T, rfl⟩ := SheafOfModules.exists_stalkGerm_eq t
  refine ⟨ringGerm R.obj x V hx' T, Eq.trans ?_ (ringGerm_mul_relation f hx' T).symm⟩
  have h2 := (SheafOfModules.stalkAb_map_stalkGerm f V x hx' T).symm.trans ht
  obtain ⟨W, hW, i, j, e⟩ := TopCat.Presheaf.germ_eq (SheafOfModules.unit R).val.presheaf x hx' hx
    _ _ h2
  exact (ringGerm_res j.le hW Q).symm.trans ((congrArg (ringGerm R.obj x W hW) e).symm.trans
    (ringGerm_res i.le hW _))

theorem relation_smul_generator (w : f ≫ g = 0) (x : X) : relation f x • generator g x = 0 := by
  have h := congrArg (fun h : SheafOfModules.unit R ⟶ M => h.val.app (op ⊤)
    (1 : R.obj.obj (op ⊤))) w
  exact (ringGerm_smul_generator g (Opens.mem_top x) _).trans
    ((congrArg (moduleGerm M.val ⊤ x (Opens.mem_top x)) h).trans (map_zero _))

/-- The map from the sheaf of rings given by a global section. -/
def ofGlobal (N : SheafOfModules.{u} R) (m : N.val.obj (op ⊤)) : SheafOfModules.unit R ⟶ N :=
  N.unitHomEquiv.symm (PresheafOfModules.sectionsMk (fun _ => N.val.map (homOfLE le_top).op m)
    fun _ _ i => (congrArg (fun h => h m) (N.val.map_comp (homOfLE le_top).op i)).symm)

theorem ofGlobal_app (N : SheafOfModules.{u} R) (m : N.val.obj (op ⊤)) {U : Opens X}
    (Q : R.obj.obj (op U)) :
    (ofGlobal N m).val.app (op U) Q = Q • (N.val.map (homOfLE (le_top : U ≤ ⊤)).op m :
      N.val.obj (op U)) :=
  rfl

/-- Isomorphic objects have isomorphic groups of extensions. -/
theorem subsingleton_ext_of_iso {C : Type*} [Category* C] [Abelian C] [HasExt C] {A B : C}
    (e : A ≅ B) {N : C} {i : ℕ} (h : Subsingleton (Abelian.Ext A N i)) :
    Subsingleton (Abelian.Ext B N i) :=
  (((Abelian.extFunctor i).mapIso e.op).app N).addCommGroupIsoToAddEquiv.subsingleton_congr.2 h

theorem subsingleton_ext_of_isZero {C : Type*} [Category* C] [Abelian C] [HasExt C] {A : C}
    (hA : IsZero A) (N : C) (i : ℕ) : Subsingleton (Abelian.Ext A N i) :=
  subsingleton_of_forall_eq 0 fun t => by
    rw [← Abelian.Ext.mk₀_id_comp t, hA.eq_of_src (𝟙 _) 0, Abelian.Ext.mk₀_zero,
      Abelian.Ext.zero_comp]

/-- There are no maps from a cyclic module to the ring if the relation is not a left zero
divisor. -/
theorem subsingleton_ext_zero {D : Type u} [Ring D] {N : ModuleCat.{u} D} {e : N}
    (he : ∀ t : N, ∃ Q : D, Q • e = t) {r : D} (hr : r • e = 0) (h : ∀ Q, r * Q = 0 → Q = 0) :
    Subsingleton (Abelian.Ext N (ModuleCat.of D D) 0) := by
  refine Abelian.Ext.homEquiv₀.subsingleton_congr.2 (subsingleton_of_forall_eq 0 fun φ => ?_)
  have h1 : φ e = 0 := h _ (by
    rw [← smul_eq_mul, ← φ.hom.map_smul, hr, map_zero])
  ext t
  obtain ⟨Q, rfl⟩ := he t
  rw [φ.hom.map_smul, h1, smul_zero]
  rfl

/-- A cyclic module with one relation that is no zero divisor has an extension by the ring. -/
theorem not_subsingleton_ext_one {D : Type u} [Ring D] {N : ModuleCat.{u} D} {e : N}
    (he : ∀ t : N, ∃ Q : D, Q • e = t) {r : D} (hr : r • e = 0)
    (hr' : ∀ Q : D, Q • e = 0 → ∃ T, Q = T * r) (h₁ : ∀ Q, Q * r = 0 → Q = 0)
    (h₂ : ∀ Q, r * Q = 0 → Q = 0) (hN : e ≠ 0) :
    ¬ Subsingleton (Abelian.Ext N (ModuleCat.of D D) 1) := fun h => by
  let S : ShortComplex (ModuleCat.{u} D) := ShortComplex.mk
    (ModuleCat.ofHom (LinearMap.toSpanSingleton D D r))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton D N e))
    (by ext; exact (mul_smul _ _ _).trans ((congrArg _ hr).trans (smul_zero _)))
  have hS : S.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff S).2 fun Q hQ => by
        obtain ⟨T, rfl⟩ := hr' Q hQ
        exact ⟨T, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 h₁)
      epi_g := (ModuleCat.epi_iff_surjective _).2 he }
  obtain ⟨t, ht⟩ := Abelian.Ext.covariant_sequence_exact₃ N hS (Abelian.Ext.mk₀ (𝟙 N)) (zero_add 1)
    (@Subsingleton.elim _ h _ _)
  have h0 := subsingleton_ext_zero he hr h₂
  rw [@Subsingleton.elim _ h0 t 0, Abelian.Ext.zero_comp, ← Abelian.Ext.mk₀_zero] at ht
  exact hN (congrArg (fun f : N ⟶ N => f e) (Abelian.Ext.homEquiv₀.symm.injective ht)).symm

theorem eq_zero_of_smul_generator_id {x : X} {Q : ringStalk R.obj x}
    (hQ : Q • generator (𝟙 (SheafOfModules.unit R)) x = 0) : Q = 0 := by
  have h : (ShortComplex.mk (0 : SheafOfModules.unit R ⟶ SheafOfModules.unit R) (𝟙 _)
      zero_comp).Exact :=
    (ShortComplex.exact_iff_mono _ rfl).2 (inferInstanceAs (Mono (𝟙 _)))
  obtain ⟨T, rfl⟩ := smul_generator_eq_zero h hQ
  have h0 : relation (0 : SheafOfModules.unit R ⟶ SheafOfModules.unit R) x = 0 :=
    map_zero (ringGerm R.obj x ⊤ (Opens.mem_top x))
  rw [h0, mul_zero]

variable (R) in
/-- The stalk of the sheaf of rings as a module is the stalk of rings. -/
def stalkUnitEquiv (x : X) :
    ringStalk R.obj x ≃ₗ[ringStalk R.obj x] stalkObj (SheafOfModules.unit R).val x :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (generator (𝟙 (SheafOfModules.unit R)) x))
    ⟨(injective_iff_map_eq_zero _).2 fun _ => eq_zero_of_smul_generator_id,
      exists_smul_generator_eq (𝟙 (SheafOfModules.unit R))⟩

variable (R)

theorem isFinitePresentation_unit : (SheafOfModules.unit R).IsFinitePresentation :=
  isFinitePresentation (f := 0) (g := 𝟙 _) (w := zero_comp)
    ((ShortComplex.exact_iff_mono _ rfl).2 (inferInstanceAs (Mono (𝟙 _))))

theorem projective_stalkObj_unit (x : X) : Projective (stalkObj (SheafOfModules.unit R).val x) :=
  (IsProjective.iff_projective (stalkObj (SheafOfModules.unit R).val x)).1
    (Module.Projective.of_equiv (stalkUnitEquiv R x))

theorem subsingleton_ext_stalkObj_unit (x : X) (N : ModuleCat.{u} (ringStalk R.obj x)) {i : ℕ}
    (hi : 0 < i) : Subsingleton (Abelian.Ext (stalkObj (SheafOfModules.unit R).val x) N i) := by
  have := projective_stalkObj_unit R x
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact Abelian.Ext.subsingleton_of_projective _ _ _

theorem not_subsingleton_ext_stalkObj_unit (x : X) [Nontrivial (ringStalk R.obj x)] :
    ¬ Subsingleton (Abelian.Ext (stalkObj (SheafOfModules.unit R).val x)
      (ModuleCat.of (ringStalk R.obj x) (ringStalk R.obj x)) 0) := fun h => by
  have h1 := Abelian.Ext.homEquiv₀.subsingleton_congr.1 h
  have h2 : (stalkUnitEquiv R x).symm.toLinearMap = 0 := congrArg ModuleCat.Hom.hom
    (Subsingleton.elim (ModuleCat.ofHom (stalkUnitEquiv R x).symm.toLinearMap) 0)
  have h3 := LinearMap.congr_fun h2 (stalkUnitEquiv R x 1)
  exact one_ne_zero (((stalkUnitEquiv R x).symm_apply_apply 1).symm.trans h3)

end ComplementaryLemmas.CyclicModule
