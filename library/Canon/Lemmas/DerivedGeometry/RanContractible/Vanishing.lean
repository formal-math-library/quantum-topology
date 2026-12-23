import Canon.Lemmas.DerivedGeometry.RanContractible.Fibre
import Canon.Lemmas.Algebra.Homology.ExtFibrewise
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# An idempotent union kills higher derived limits

Let `G` be a functor of sets on finitely generated algebras over a field with a union
`μ : G × G ⟶ G` that is idempotent, commutative and absorbing, such that for every additive
functor of vector spaces the natural families over the points are constant. Then the derived limit
of `A ⊗ W` over the points of `G` is `W`: it vanishes in positive degrees, and in degree zero it
is the constant families.

This replaces the coalgebra argument of Beilinson and Drinfeld for the homology of the Ran space:
no Künneth formula and no finiteness of cohomology is used.

## Main results

* `DerivedGeometry.RanContractible.exists_eq_pullback_add`
* `DerivedGeometry.RanContractible.subsingleton_cohomology`
* `DerivedGeometry.RanContractible.bijective_constant`
-/

universe u

open CategoryTheory Limits Opposite TensorProduct Abelian

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [Field k]

attribute [local instance 2000] CommRing.toRing Functor.hasLimits_moduleCat_succ

/-- For every additive functor of vector spaces the natural families over the points of `G` are
the constant ones. -/
def HasConstantFamilies (G : Algebras k ⥤ Type u) : Prop :=
  ∀ (Φ : ModuleCat.{u + 1} k ⥤ AddCommGrpCat.{u + 1}), Φ.Additive →
    ∀ (W : ModuleCat.{u + 1} k) (q : ∀ a : Points G, Φ.obj ((coeff.obj W).obj a.1)),
      (∀ {a a' : Points G} (f : a ⟶ a'), Φ.map ((coeff.obj W).map f.1) (q a) = q a') →
        ∃ c : Φ.obj W, ∀ a, q a = Φ.map (unit a.1 W) c

/-- Over a nontrivial algebra `W → A ⊗ W` splits. -/
theorem isSplitMono_unit (A : Algebras k) [Nontrivial A.1] (W : ModuleCat.{u + 1} k) :
    IsSplitMono (unit A W) := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k A.1)
    (LinearMap.ker_eq_bot.2 (algebraMap k A.1).injective)
  refine ⟨⟨⟨ModuleCat.ofHom ((TensorProduct.lid k W).toLinearMap ∘ₗ LinearMap.rTensor W f), ?_⟩⟩⟩
  ext w
  have h1 : f 1 = 1 := by
    have := LinearMap.congr_fun hf 1
    simpa using this
  change TensorProduct.lid k W (f 1 ⊗ₜ w) = w
  rw [h1, TensorProduct.lid_tmul, one_smul]

variable {G : Algebras k ⥤ Type u}

/-- The constant of a family is determined by the family. -/
theorem constant_unique (a : Points G) [Nontrivial a.1.1] (Φ : ModuleCat.{u + 1} k ⥤ AddCommGrpCat.{u + 1})
    {W : ModuleCat.{u + 1} k} {c c' : Φ.obj W}
    (h : Φ.map (unit a.1 W) c = Φ.map (unit a.1 W) c') : c = c' := by
  have := isSplitMono_unit a.1 W
  have := congrArg (Φ.map (retraction (unit a.1 W))) h
  rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Φ.map_comp,
    IsSplitMono.id, Φ.map_id] at this

/-- The family of elements of a natural family is natural in the elements. -/
def sectionOf {W : ModuleCat.{u + 1} k} (w : W) : one G ⟶ (sections G).obj W where
  app a := ModuleCat.ofHom
    ((LinearMap.toSpanSingleton k _ ((1 : a.1.1) ⊗ₜ[k] w)).comp ULift.moduleEquiv.toLinearMap)
  naturality a a' f := by
    ext ⟨r⟩
    change r • ((1 : a'.1.1) ⊗ₜ[k] w) =
      LinearMap.rTensor W f.1.hom.hom.toLinearMap (r • ((1 : a.1.1) ⊗ₜ[k] w))
    rw [map_smul]
    exact congrArg (fun x => r • x ⊗ₜ[k] w) (map_one f.1.hom.hom).symm

theorem sectionOf_app (W : ModuleCat.{u + 1} k) (w : W) (a : Points G) :
    (sectionOf (G := G) w).app a (ULift.up 1) = unit a.1 W w := by
  change (1 : k) • ((1 : a.1.1) ⊗ₜ[k] w) = _
  exact one_smul k _

/-- Two sections which agree on `1` agree. -/
theorem section_ext {N : Points G ⥤ ModuleCat.{u + 1} k} {s t : one G ⟶ N}
    (h : ∀ a, s.app a (ULift.up 1) = t.app a (ULift.up 1)) : s = t := by
  apply NatTrans.ext
  funext a
  refine ModuleCat.hom_ext (LinearMap.ext fun ⟨r⟩ => ?_)
  have hr : (ULift.up r : ULift.{u + 1} k) = r • ULift.up 1 := ULift.ext _ _ (mul_one r).symm
  rw [hr, map_smul, map_smul]
  exact congrArg (r • ·) (h a)

variable (hG : HasConstantFamilies G) (a₀ : Points G) [Nontrivial a₀.1.1]

include hG a₀ in
/-- In degree zero the derived limit is the constant families. -/
theorem bijective_constant (W : ModuleCat.{u + 1} k) :
    Function.Bijective (sectionOf (G := G) (W := W)) := by
  constructor
  · intro w w' h
    refine constant_unique a₀ (forget₂ _ AddCommGrpCat) ?_
    change unit a₀.1 W w = unit a₀.1 W w'
    rw [← sectionOf_app, ← sectionOf_app, h]
  · intro s
    obtain ⟨w, hw⟩ := hG (forget₂ _ AddCommGrpCat) inferInstance W (fun a => s.app a (ULift.up 1))
      fun {a a'} f => (congr($(s.naturality f) (ULift.up 1))).symm
    exact ⟨w, section_ext fun a => (sectionOf_app W w a).trans (hw a).symm⟩

/-- The functor of free functors pulled back along the first projection is the pushforward of the
constant functor. -/
theorem freeAt_eq (a : Points G) :
    ((restrict (pairs.fst G)).obj (Functor.freeAt k a)) =
      (Functor.finsuppPushforward k (CategoryOfElements.map (pairs.fst G))
        (CategoryOfElements.map (pairs.snd G)) a).obj (one G) :=
  rfl

/-- The generator of the pulled back free functor, on the fibre over `a`. -/
def generator (a : Points G) :
    one G ⟶ (restrictFibre a).obj ((restrict (pairs.fst G)).obj (Functor.freeAt k a)) :=
  (Functor.finsuppPushforwardAdjunction (R := k) (adjoinInl a) (adjoinInr a)
    (adjoin_bijective a)).unit.app (one G)

theorem generator_app (a y : Points G) :
    (generator a).app y (ULift.up 1) =
      Finsupp.single (α := a ⟶ (CategoryOfElements.map (pairs.fst G)).obj ((adjoinPoint a).obj y))
        ((adjoinInl a).app y) (ULift.up 1) :=
  rfl

/-- Classes out of a pulled back free functor are classes on the fibre. -/
theorem bijective_generator_comp (a : Points G) (N : Points (pairs G) ⥤ ModuleCat.{u + 1} k)
    (n : ℕ) :
    Function.Bijective fun e : Ext.{u + 1} ((restrict (pairs.fst G)).obj (Functor.freeAt k a)) N n =>
      (Ext.mk₀ (generator a)).comp (e.mapExactFunctor (restrictFibre a)) (zero_add n) := by
  obtain ⟨h1, h2, h3⟩ := Functor.preservesFiniteLimits_finsuppPushforward (R := k) (adjoinInl a)
    (adjoinInr a) (adjoin_bijective a)
  exact Ext.bijective_unit_comp_map (Functor.finsuppPushforwardAdjunction (R := k) (adjoinInl a)
    (adjoinInr a) (adjoin_bijective a)) (one G) N n

include hG a₀ in
/-- The unit of right Kan extension along the first projection is invertible on `A ⊗ W`. -/
theorem bijective_restrict_map (W : ModuleCat.{u + 1} k) (a : Points G) :
    Function.Bijective fun f : Functor.freeAt k a ⟶ (sections G).obj W =>
      (restrict (pairs.fst G)).map f := by
  let adj := Functor.finsuppPushforwardAdjunction (R := k) (adjoinInl a) (adjoinInr a)
    (adjoin_bijective a)
  let e₁ := Functor.freeAtEquiv a ((sections G).obj W)
  let e₂ := (adj.homEquiv (one G) ((sections (pairs G)).obj W)).trans
    ((Iso.refl (one G)).homCongr (fibreIso a W))
  let e₃ := Equiv.ofBijective _ (bijective_constant hG a₀ ((coeff.obj W).obj a.1))
  have key : ∀ f : Functor.freeAt k a ⟶ (sections G).obj W,
      (restrict (pairs.fst G)).map f = e₂.symm (e₃ (e₁ f)) := fun f => by
    refine (Equiv.eq_symm_apply e₂).2 (section_ext fun y => ?_)
    refine Eq.trans ?_ (sectionOf_app _ (e₁ f) y).symm
    change (fibreIso a W).hom.app y
        (((restrict (pairs.fst G)).map f).app ((adjoinPoint a).obj y) ((generator a).app y
          (ULift.up 1))) = _
    rw [generator_app]
    have h := congr($(f.naturality ((adjoinInl a).app y))
      (Finsupp.single (𝟙 a : a ⟶ a) (ULift.up (1 : k))))
    change f.app _ ((Functor.freeAt k a).map ((adjoinInl a).app y) (Finsupp.single _ _)) =
      ((sections G).obj W).map ((adjoinInl a).app y) (e₁ f) at h
    rw [Functor.finsuppProd_map_single] at h
    have h1 : (coyoneda.obj (op a)).map ((adjoinInl a).app y) (𝟙 a) = (adjoinInl a).app y :=
      Category.id_comp ((adjoinInl a).app y)
    rw [h1] at h
    refine (congrArg ((fibreIso a W).hom.app y) h).trans ?_
    have hm : ((sections G).obj W).map ((adjoinInl a).app y) ≫ (fibreIso a W).hom.app y =
        unit y.1 ((coeff.obj W).obj a.1) :=
      ModuleCat.hom_ext (TensorProduct.ext' fun x w => rfl)
    exact congr($hm (e₁ f))
  simp only [key]
  exact e₂.symm.bijective.comp (e₃.bijective.comp e₁.bijective)

variable {W : ModuleCat.{u + 1} k} {d : ℕ}

include hG a₀ in
/-- In the lowest non-vanishing degree a class on pairs of points is a sum of pullbacks from the
two factors. -/
theorem exists_eq_pullback_add
    (hd : ∀ W' : ModuleCat.{u + 1} k, ∀ q < d, Subsingleton (Cohomology G W' (q + 1)))
    (x : Cohomology (pairs G) W (d + 1)) :
    ∃ b c : Cohomology G W (d + 1),
      x = pullback (pairs.fst G) b + pullback (pairs.snd G) c := by
  obtain ⟨c₀, hc⟩ := hG (cohomologyFunctor G (d + 1)) inferInstance W (fun a => fibre a x)
    fun f => fibre_naturality f x
  let c : Cohomology G W (d + 1) := c₀
  let x' := x - pullback (pairs.snd G) c
  have hx' : ∀ a, fibre a x' = 0 := fun a => by
    refine (map_sub (fibre a) _ _).trans (sub_eq_zero.2 ?_)
    exact (hc a).trans (fibre_pullback_snd a c).symm
  have : HasLimitsOfSize.{u, u + 1} (ModuleCat.{u + 1} k) :=
    ModuleCat.hasLimitsOfSize.{u, u + 1, u + 1, u}
  let π : Points (pairs G) ⥤ Points G := CategoryOfElements.map (pairs.fst G)
  let adj := π.ranAdjunction (ModuleCat.{u + 1} k)
  have : (π.ran (H := ModuleCat.{u + 1} k)).Additive := adj.right_adjoint_additive
  have : PreservesLimitsOfSize.{0, 0} (π.ran (H := ModuleCat.{u + 1} k)) :=
    adj.rightAdjoint_preservesLimits
  have hfib : ∀ a q, q < d → Subsingleton (Ext.{u + 1}
      ((restrict (pairs.fst G)).obj (Functor.freeAt k a)) ((sections (pairs G)).obj W) (q + 1)) :=
    fun a q hq => by
      refine ⟨fun e e' => (bijective_generator_comp a _ (q + 1)).1 ?_⟩
      have := hd ((coeff.obj W).obj a.1) q hq
      let E : Ext.{u + 1} (one G) (adjoinPoint a ⋙ (sections (pairs G)).obj W) (q + 1) → _ :=
        fun e => (e.comp (Ext.mk₀ (fibreIso a W).hom) (add_zero _) :
          Cohomology G ((coeff.obj W).obj a.1) (q + 1))
      have hE : Function.Injective E := Function.LeftInverse.injective
        (g := fun e => e.comp (Ext.mk₀ (fibreIso a W).inv) (add_zero _)) fun e => by
          change (e.comp (Ext.mk₀ _) _).comp (Ext.mk₀ _) _ = e
          rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
            Ext.comp_mk₀_id]
      exact hE (Subsingleton.elim _ _)
  obtain ⟨b, hb⟩ := Ext.exists_eq_map_comp_counit adj (P := fun a => Functor.freeAt k a)
    (fun g h => Functor.epi_of_freeAt g h) (T := one G) hfib x' fun a f => by
      apply (bijective_generator_comp a _ (d + 1)).1
      have h0 : x'.mapExactFunctor (restrictFibre a) = 0 := by
        have h := congrArg (fun e : Cohomology G _ (d + 1) =>
          e.comp (Ext.mk₀ (fibreIso a W).inv) (add_zero _)) (hx' a)
        rw [fibre_apply] at h
        simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
          Ext.zero_comp] at h
        exact (Ext.comp_mk₀_id _).symm.trans h
      change (Ext.mk₀ (generator a)).comp (((Ext.mk₀ ((restrict (pairs.fst G)).map f)).comp x'
          (zero_add _)).mapExactFunctor (restrictFibre a)) (zero_add _) =
        (Ext.mk₀ (generator a)).comp (Ext.mapExactFunctor (restrictFibre a) 0) (zero_add _)
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_zero]
      erw [h0]
      rw [Ext.comp_zero]
  have hiso : IsIso (adj.unit.app ((sections G).obj W)) :=
    adj.isIso_unit_of_bijective (P := fun a => Functor.freeAt k a)
      (fun g h => Functor.epi_of_freeAt g h) _ (bijective_restrict_map hG a₀ W)
  refine ⟨b.comp (Ext.mk₀ ((@inv _ _ _ _ (adj.unit.app ((sections G).obj W)) hiso))) (add_zero _), c, ?_⟩
  rw [← sub_eq_iff_eq_add]
  refine Eq.trans hb ?_
  have hinv : (restrict (pairs.fst G)).map ((@inv _ _ _ _ (adj.unit.app ((sections G).obj W)) hiso)) =
      adj.counit.app ((sections (pairs G)).obj W) := by
    rw [Functor.map_inv]
    exact IsIso.inv_eq_of_hom_inv_id (adj.left_triangle_components ((sections G).obj W))
  refine Eq.trans ?_ (Ext.mapExactFunctor_comp (restrict (pairs.fst G)) b
    (Ext.mk₀ (@inv _ _ _ _ (adj.unit.app ((sections G).obj W)) hiso)) (add_zero _)).symm
  rw [Ext.mapExactFunctor_mk₀]
  exact congrArg (fun f => (b.mapExactFunctor (restrict (pairs.fst G))).comp (Ext.mk₀ f)
    (add_zero _)) hinv.symm

variable (μ : pairs G ⟶ G) (hidem : pairs.lift G (𝟙 G) (𝟙 G) ≫ μ = 𝟙 G)
  (hcomm : pairs.lift G (pairs.snd G) (pairs.fst G) ≫ μ = μ)
  (habs : pairs.lift G (pairs.fst G) μ ≫ μ = μ)

include hG a₀ hidem hcomm habs in
/-- The derived limit of `A ⊗ W` over the points of a functor with an idempotent union and
constant families vanishes in positive degrees. -/
theorem subsingleton_cohomology (W : ModuleCat.{u + 1} k) (d : ℕ) :
    Subsingleton (Cohomology G W (d + 1)) := by
  induction d using Nat.strong_induction_on generalizing W with
  | _ d ih =>
    have split := fun x : Cohomology (pairs G) W (d + 1) =>
      exists_eq_pullback_add hG a₀ (fun W' q hq => ih q hq W') x
    have coord : ∀ {b b' c c' : Cohomology G W (d + 1)},
        pullback (pairs.fst G) b + pullback (pairs.snd G) c =
          pullback (pairs.fst G) b' + pullback (pairs.snd G) c' → c = c' := by
      intro b b' c c' h
      have h' := congrArg (fibre a₀) h
      rw [map_add, map_add, fibre_pullback_fst, fibre_pullback_fst, zero_add, zero_add,
        fibre_pullback_snd, fibre_pullback_snd] at h'
      exact constant_unique a₀ (cohomologyFunctor G (d + 1)) h'
    have half : ∀ y : Cohomology G W (d + 1), ∃ c,
        pullback μ y = pullback (pairs.fst G) c + pullback (pairs.snd G) c ∧ y = c + c := by
      intro y
      obtain ⟨b, c, h⟩ := split (pullback μ y)
      let σ := pairs.lift G (pairs.snd G) (pairs.fst G)
      have hσ := congrArg (pullback σ) h
      rw [← pullback_comp, hcomm, map_add, ← pullback_comp, ← pullback_comp] at hσ
      have hσ' : pullback (pairs.fst G) b + pullback (pairs.snd G) c =
          pullback (pairs.fst G) c + pullback (pairs.snd G) b := by
        exact (h.symm.trans hσ).trans (add_comm _ _)
      obtain rfl := coord hσ'
      refine ⟨c, h, ?_⟩
      have hΔ := congrArg (pullback (pairs.lift G (𝟙 G) (𝟙 G))) h
      rw [← pullback_comp, hidem, map_add, ← pullback_comp, ← pullback_comp, pullback_id] at hΔ
      refine hΔ.trans ?_
      exact congrArg₂ (· + ·) (pullback_id c) (pullback_id c)
    refine subsingleton_of_forall_eq 0 fun y => ?_
    obtain ⟨c, h, hy⟩ := half y
    obtain ⟨c', h', hc'⟩ := half c
    have hψ := congrArg (pullback (pairs.lift G (pairs.fst G) μ)) h
    rw [← pullback_comp, habs, map_add, ← pullback_comp, ← pullback_comp] at hψ
    have hψ' : pullback (pairs.fst G) c + pullback (pairs.snd G) c =
        pullback (pairs.fst G) (c + c') + pullback (pairs.snd G) c' := by
      refine (h.symm.trans hψ).trans ?_
      rw [map_add, add_assoc, ← h']
      rfl
    obtain rfl := coord hψ'
    have hc0 : c = 0 := add_left_cancel (hc'.symm.trans (add_zero c).symm)
    rw [hy, hc0, add_zero]

end DerivedGeometry.RanContractible
