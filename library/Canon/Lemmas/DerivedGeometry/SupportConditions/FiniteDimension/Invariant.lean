/-
Submodules of cartesian modules cut out by maps to push forwards.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Cartesian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Cartesian submodules and invariant ideals

The kernel of the map from a cartesian module to a push forward from a point is the largest
cartesian submodule on which a given linear map vanishes. This gives finite submodules, the
submodule killed by an invariant ideal, annihilators, and the largest invariant ideal inside a
prime, all without Hopf algebroid identities.
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions

/-- An ideal of the objects is invariant when the two vertices of an arrow give it the same
extension. -/
def IsInvariant (U : FintypeCat.{0} ⥤ CommRingCat.{u}) (I : Ideal (U.obj point)) : Prop :=
  Ideal.map (U.map (vertex (S := of (Fin 2)) 0)).hom I =
    Ideal.map (U.map (vertex (S := of (Fin 2)) 1)).hom I

/-- An invariant ideal has the same extension at any two vertices of any set. -/
theorem IsInvariant.map_vertex {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {I : Ideal (U.obj point)}
    (hI : IsInvariant U I) {S : FintypeCat.{0}} (s s' : S) :
    Ideal.map (U.map (vertex s)).hom I = Ideal.map (U.map (vertex s')).hom I := by
  let g : of (Fin 2) ⟶ S := homMk ![s, s']
  have h₀ : vertex s = vertex (S := of (Fin 2)) 0 ≫ g := FintypeCat.hom_ext _ _ fun _ ↦ rfl
  have h₁ : vertex s' = vertex (S := of (Fin 2)) 1 ≫ g := FintypeCat.hom_ext _ _ fun _ ↦ rfl
  rw [h₀, h₁, U.map_comp, U.map_comp, CommRingCat.hom_comp, CommRingCat.hom_comp,
    ← Ideal.map_map, ← Ideal.map_map, hI]

namespace NerveModule

open ChangeOfRings ModuleCat

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

/-- An ideal of the objects kills a module when it kills its value at the point. -/
def KilledBy (I : Ideal (U.obj point)) (M : NerveModule U) : Prop :=
  ∀ a ∈ I, ∀ x : (eval U point).obj M, a • x = 0

/-- Evaluation of a monomorphism is injective. -/
theorem injective_eval_map {M N : NerveModule U} (f : M ⟶ N) [Mono f] (S : FintypeCat.{0}) :
    Function.Injective ((eval U S).map f) :=
  PresheafOfModules.injective_of_mono f (op (op S))

/-- An element killed by a map is in the evaluation of its kernel. -/
theorem exists_kernel_eq {M N : NerveModule U} (f : M ⟶ N) {S : FintypeCat.{0}}
    {x : (eval U S).obj M} (hx : (eval U S).map f x = 0) :
    ∃ y, (eval U S).map (kernel.ι f) y = x :=
  ((ShortComplex.moduleCat_exact_iff _).1
    ((ShortComplex.exact_kernel f).map (eval U S))) x hx

/-- The evaluation of a kernel is killed by the map. -/
theorem eval_kernel_ι {M N : NerveModule U} (f : M ⟶ N) {S : FintypeCat.{0}}
    (y : (eval U S).obj (kernel f)) : (eval U S).map f ((eval U S).map (kernel.ι f) y) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, kernel.condition, Functor.map_zero]
  rfl

/-- The evaluation of a cokernel is surjective. -/
theorem surjective_eval_cokernel_π {M N : NerveModule U} (f : M ⟶ N) (S : FintypeCat.{0}) :
    Function.Surjective ((eval U S).map (cokernel.π f)) :=
  PresheafOfModules.surjective_of_epi (cokernel.π f) (op (op S))

variable {M : NerveModule U} (hM : IsCartesian M)

section Collapse

variable {T : FintypeCat.{0}} (t : T) {Q : ModuleCat.{u} (U.obj T)} (φ : (eval U T).obj M ⟶ Q)

/-- Collapsing the added set onto itself recovers the linear map. -/
theorem collapse_toPushApp {S : FintypeCat.{0}} (g : S ⟶ T) (x : (eval U S).obj M) :
    liftAddHom (idSemilinear U T Q)
      (pushUnderMap Q (X := (appendUnder T).obj S) (Y := Under.mk (𝟙 T))
        (Under.homMk (homMk (Sum.elim g id)) (by rfl)) (toPushApp hM t φ S x)) =
      φ (transition M g x) := by
  let c : (appendUnder T).obj S ⟶ Under.mk (𝟙 T) := Under.homMk (homMk (Sum.elim g id)) (by rfl)
  have hw : inrHom S T ≫ c.right = 𝟙 T ≫ 𝟙 T := FintypeCat.hom_ext _ _ fun _ ↦ rfl
  let z := (hM.extendEquiv (inrHom S T) t).symm (transition M (inlHom S T) x)
  have hz : transition M g x = liftAddHom ((restriction U (𝟙 T)).app M)
      (pushHom (𝟙 T) c.right hw ((restriction U (𝟙 T)).app M) z) := by
    rw [liftAddHom_pushHom M (𝟙 T) c.right hw z]
    refine Eq.trans ?_ (congrArg (transition M c.right)
      ((hM.extendEquiv (inrHom S T) t).apply_symm_apply _)).symm
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (M.presheaf.map_comp (inlHom S T).op.op c.right.op.op)) x
  rw [hz]
  refine DFunLike.congr_fun (show ((liftAddHom (idSemilinear U T Q)).comp
      (pushUnderMap Q c)).comp (mapExtend φ S) =
      (φ.hom.toAddMonoidHom.comp (liftAddHom ((restriction U (𝟙 T)).app M))).comp
        (pushHom (𝟙 T) c.right hw ((restriction U (𝟙 T)).app M)) from
    extendScalars_addHom_ext fun a m ↦ ?_) z
  refine (congrArg (fun y ↦ liftAddHom (idSemilinear U T Q) (pushUnderMap Q c y))
    (mapExtend_tmul φ S a m)).trans ((congrArg (liftAddHom (idSemilinear U T Q))
      (pushUnderMap_tmul Q c a (φ m))).trans ((liftAddHom_tmul _ _ _).trans (Eq.trans ?_
        ((congrArg (fun y ↦ φ.hom (liftAddHom ((restriction U (𝟙 T)).app M) y))
          (pushHom_tmul (𝟙 T) c.right hw _ a m)).trans
          ((congrArg φ.hom (liftAddHom_tmul _ _ _)).trans (φ.hom.map_smul _ _))).symm)))
  refine congrArg (fun q : Q ↦ U.map c.right a • q) (congrArg φ.hom ?_)
  have h := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (M.presheaf.map_id (op (op T))))
  exact ((h _).trans (h m)).symm

end Collapse

section VanishingSubmodule

variable {Q : ModuleCat.{u} (U.obj point)} (φ : (eval U point).obj M ⟶ Q)

/-- The largest cartesian submodule on which a linear map vanishes. -/
noncomputable abbrev vanishingSubmodule : NerveModule U :=
  kernel (toPush hM PUnit.unit φ)

/-- The largest cartesian submodule on which a linear map vanishes is cartesian. -/
theorem isCartesian_vanishingSubmodule (hU : IsGroupoidNerve U) :
    IsCartesian (vanishingSubmodule hM φ) :=
  IsCartesian.kernel hU hM (isCartesian_push point Q hU) _

/-- The linear map vanishes on the submodule. -/
theorem map_vanishingSubmodule (y : (eval U point).obj (vanishingSubmodule hM φ)) :
    φ ((eval U point).map (kernel.ι _) y) = 0 := by
  let x := (eval U point).map (kernel.ι (toPush hM PUnit.unit φ)) y
  have hx : toPushApp hM PUnit.unit φ point x = 0 :=
    eval_kernel_ι (toPush hM PUnit.unit φ) y
  have h := collapse_toPushApp hM PUnit.unit φ (𝟙 point) x
  replace h := (congrArg (fun w ↦ liftAddHom (idSemilinear U point Q)
    (pushUnderMap Q (X := (appendUnder point).obj point) (Y := Under.mk (𝟙 point))
      (Under.homMk (homMk (Sum.elim (𝟙 point : point ⟶ point) id)) (by rfl)) w)) hx).symm.trans h
  replace h := ((congrArg (liftAddHom (idSemilinear U point Q)) (map_zero _)).trans
    (map_zero _)).symm.trans h
  refine Eq.trans ?_ h.symm
  exact congrArg φ (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (M.presheaf.map_id (op (op point)))) x).symm

/-- Membership in the submodule, from a presentation of the translates. -/
theorem exists_vanishingSubmodule_eq {x : (eval U point).obj M}
    (hx : transition M (inlHom point point) x ∈ Submodule.span (U.obj ((appendRight point).obj point))
      (transition M (inrHom point point) '' {m | φ m = 0})) :
    ∃ y, (eval U point).map (kernel.ι (toPush hM PUnit.unit φ)) y = x := by
  refine exists_kernel_eq _ ?_
  change mapExtend φ point ((hM.extendEquiv (inrHom point point) PUnit.unit).symm
    (transition M (inlHom point point) x)) = 0
  generalize hp : transition M (inlHom point point) x = p at hx ⊢
  clear hp
  induction hx using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, hm, rfl⟩ := hp
    have h₁ : (hM.extendEquiv (inrHom point point) PUnit.unit).symm
        (transition M (inrHom point point) m) =
        (1 : U.obj ((appendRight point).obj point))
          ⊗ₜ[U.obj point,(U.map (inrHom point point)).hom] m := by
      exact (AddEquiv.symm_apply_eq _).2 ((liftAddHom_tmul _ _ m).trans (one_smul _ _)).symm
    refine (congrArg (mapExtend φ point) h₁).trans ((mapExtend_tmul φ point _ m).trans ?_)
    refine (congrArg (fun q : Q ↦ (1 : U.obj ((appendRight point).obj point))
      ⊗ₜ[U.obj point,(U.map (inrHom point point)).hom] q) hm).trans ?_
    exact (tmul_eq_smul_extendUnitAddHom (U.map (inrHom point point)) Q 1 0).trans
      ((congrArg (fun w : Extend (inrHom point point) Q ↦
        (1 : U.obj ((appendRight point).obj point)) • w) (map_zero _)).trans (smul_zero _))
  | zero => rw [map_zero, map_zero]
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | smul c p _ hp =>
    refine (congrArg (mapExtend φ point) (hM.extendEquiv_symm_smul _ PUnit.unit c p)).trans ?_
    refine (pushHom_smul (𝟙 point) (𝟙 _) _ (semilinearOfLinear φ) c _).trans ?_
    exact (congrArg (fun w : Extend (inrHom point point) Q ↦ U.map (𝟙 _) c • w) hp).trans
      (smul_zero _)

end VanishingSubmodule

include hM in
/-- Translates lie in the span of values at the other point. -/
theorem exists_fg_translates (x : (eval U point).obj M) :
    ∃ N : Submodule (U.obj point) ((eval U point).obj M), N.FG ∧
      transition M (inlHom point point) x ∈ Submodule.span (U.obj ((appendRight point).obj point))
        (transition M (inrHom point point) '' N) := by
  let e : Extend (inrHom point point) ((eval U point).obj M) →+
      (eval U ((appendRight point).obj point)).obj M :=
    liftAddHom ((restriction U (inrHom point point)).app M)
  let W (N : Submodule (U.obj point) ((eval U point).obj M)) :=
    Submodule.span (U.obj ((appendRight point).obj point))
      (transition M (inrHom point point) '' N)
  have mono : ∀ {N N' : Submodule (U.obj point) ((eval U point).obj M)}, N ≤ N' → W N ≤ W N' :=
    fun h ↦ Submodule.span_mono (Set.image_mono h)
  suffices key : ∀ z : Extend (inrHom point point) ((eval U point).obj M),
      ∃ N : Submodule (U.obj point) ((eval U point).obj M), N.FG ∧ e z ∈ W N by
    obtain ⟨N, hN, h⟩ := key ((hM.extendEquiv (inrHom point point) PUnit.unit).symm
      (transition M (inlHom point point) x))
    have he := (hM.extendEquiv (inrHom point point) PUnit.unit).apply_symm_apply
      (transition M (inlHom point point) x)
    exact ⟨N, hN, (congrArg (· ∈ W N) he).mp h⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨⊥, Submodule.fg_bot, (congrArg (· ∈ W ⊥) (map_zero e)).mpr (Submodule.zero_mem _)⟩
  | tmul c m =>
    exact ⟨Submodule.span _ {m}, Submodule.fg_span_singleton m, (congrArg (· ∈ W _)
      (liftAddHom_tmul ((restriction U (inrHom point point)).app M) c m)).mpr
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, Submodule.subset_span rfl, rfl⟩))⟩
  | add z z' hz hz' =>
    obtain ⟨N, hN, hz⟩ := hz
    obtain ⟨N', hN', hz'⟩ := hz'
    exact ⟨N ⊔ N', hN.sup hN', (congrArg (· ∈ W _) (map_add e z z')).mpr
      (Submodule.add_mem _ (mono le_sup_left hz) (mono le_sup_right hz'))⟩

include hM in
/-- Finitely many elements lie in a finite cartesian submodule. -/
theorem exists_finite_submodule (hU : IsGroupoidNerve U) [IsNoetherianRing (U.obj point)]
    (s : Finset ((eval U point).obj M)) :
    ∃ (K : NerveModule U) (i : K ⟶ M), Mono i ∧ IsCartesian K ∧
      Module.Finite (U.obj point) ((eval U point).obj K) ∧
      ∀ x ∈ s, ∃ y, (eval U point).map i y = x := by
  choose N hN hx using fun x ↦ exists_fg_translates hM x
  let N' := s.sup N
  let φ : (eval U point).obj M ⟶ ModuleCat.of (U.obj point) ((eval U point).obj M ⧸ N') :=
    ModuleCat.ofHom N'.mkQ
  have hle : LinearMap.range ((eval U point).map (kernel.ι (toPush hM PUnit.unit φ))).hom ≤ N' := by
    rintro _ ⟨y, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero N').mp (map_vanishingSubmodule hM φ y)
  refine ⟨vanishingSubmodule hM φ, kernel.ι _, inferInstance,
    isCartesian_vanishingSubmodule hM φ hU, ?_, fun x hx' ↦ exists_vanishingSubmodule_eq hM φ
      (Submodule.span_mono (Set.image_mono fun m hm ↦ ?_) (hx x))⟩
  · have : IsNoetherian (U.obj point) N' :=
      isNoetherian_of_fg_of_noetherian N' (Submodule.fg_finset_sup s N fun x _ ↦ hN x)
    exact Module.Finite.of_injective
      (((eval U point).map (kernel.ι (toPush hM PUnit.unit φ))).hom.codRestrict N'
        fun y ↦ hle ⟨y, rfl⟩)
      fun y y' h ↦ injective_eval_map (kernel.ι (toPush hM PUnit.unit φ)) point
        (congrArg Subtype.val h)
  · exact (Submodule.Quotient.mk_eq_zero N').mpr (Finset.le_sup (f := N) hx' hm)

variable (hU : IsGroupoidNerve U)

include hM hU in
/-- The part killed by a finitely generated invariant ideal is a cartesian submodule. -/
theorem exists_killed_submodule {I : Ideal (U.obj point)} (hI : IsInvariant U I) (hfg : I.FG) :
    ∃ (K : NerveModule U) (i : K ⟶ M), Mono i ∧ IsCartesian K ∧ KilledBy I K ∧
      ∀ x, (∀ a ∈ I, a • x = 0) → ∃ y, (eval U point).map i y = x := by
  classical
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  let P : ModuleCat.{u} (U.obj point) := ModuleCat.of _ (Fin r → (eval U point).obj M)
  let φ : (eval U point).obj M ⟶ P :=
    ModuleCat.ofHom (LinearMap.pi fun i ↦
      g i • (LinearMap.id : (eval U point).obj M →ₗ[U.obj point] (eval U point).obj M))
  let σ (i : Fin r) : (eval U point).obj M ⟶ P :=
    ModuleCat.ofHom (LinearMap.single _ (fun _ ↦ (eval U point).obj M) i)
  refine ⟨vanishingSubmodule hM φ, kernel.ι _, inferInstance,
    isCartesian_vanishingSubmodule hM φ hU, fun a ha y ↦ ?_, fun x hx ↦ exists_kernel_eq _ ?_⟩
  · let x := (eval U point).map (kernel.ι (toPush hM PUnit.unit φ)) y
    have hx : φ x = 0 := map_vanishingSubmodule hM φ y
    have hax : a • x = 0 := by
      rw [← hg] at ha
      induction ha using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨i, rfl⟩ := hb
        exact congrFun hx i
      | zero => exact zero_smul _ _
      | add b b' _ _ hb hb' => rw [add_smul, hb, hb', add_zero]
      | smul c b _ hb => rw [smul_assoc, hb, smul_zero]
    refine injective_eval_map (kernel.ι (toPush hM PUnit.unit φ)) point ?_
    rw [map_smul, map_zero]
    exact hax
  · change mapExtend φ point ((hM.extendEquiv (inrHom point point) PUnit.unit).symm
      (transition M (inlHom point point) x)) = 0
    let z := (hM.extendEquiv (inrHom point point) PUnit.unit).symm
      (transition M (inlHom point point) x)
    have hz : ∀ i, U.map (inrHom point point) (g i) • z = 0 := fun i ↦ by
      have hmem : U.map (inrHom point point) (g i) ∈ Ideal.map (U.map (inlHom point point)).hom I := by
        have h := hI.map_vertex (S := (appendRight point).obj point) (Sum.inl PUnit.unit)
          (Sum.inr PUnit.unit)
        rw [show inlHom point point = vertex (S := (appendRight point).obj point)
          (Sum.inl PUnit.unit) from FintypeCat.hom_ext _ _ fun _ ↦ rfl, h,
          show inrHom point point = vertex (S := (appendRight point).obj point)
          (Sum.inr PUnit.unit) from FintypeCat.hom_ext _ _ fun _ ↦ rfl]
        exact Ideal.mem_map_of_mem _ (hg ▸ Submodule.subset_span ⟨i, rfl⟩)
      have h : U.map (inrHom point point) (g i) • transition M (inlHom point point) x = 0 := by
        generalize U.map (inrHom point point) (g i) = c at hmem ⊢
        rw [Ideal.map] at hmem
        induction hmem using Submodule.span_induction with
        | mem b hb =>
          obtain ⟨b, hb', rfl⟩ := hb
          refine (toSemilinearAddHom_smul ((restriction U (inlHom point point)).app M) b x).symm.trans ?_
          rw [hx b hb', map_zero]
        | zero => exact zero_smul _ _
        | add b b' _ _ hb hb' => rw [add_smul, hb, hb', add_zero]
        | smul c b _ hb => rw [smul_eq_mul, mul_smul, hb, smul_zero]
      refine (hM.extendEquiv_symm_smul _ PUnit.unit _ _).symm.trans ?_
      rw [h, map_zero]
    have key : mapExtend φ point = ∑ i, (mapExtend (σ i) point).comp
        (DistribSMul.toAddMonoidHom _ (U.map (inrHom point point) (g i))) :=
      extendScalars_addHom_ext fun c m ↦ by
        refine (mapExtend_tmul φ point c m).trans (Eq.trans ?_
          (AddMonoidHom.finsetSum_apply _ _ _).symm)
        have hφ : φ m = ∑ i, σ i (g i • m) := by
          funext j
          change g j • m = (∑ i, Pi.single (M := fun _ ↦ (eval U point).obj M) i (g i • m)) j
          rw [Finset.sum_apply, Finset.sum_pi_single]
          simp
        refine (tmul_eq_smul_extendUnitAddHom (U.map (inrHom point point)) P c (φ m)).trans ?_
        refine (congrArg (fun w : Extend (inrHom point point) P ↦ c • w)
          ((congrArg (extendUnitAddHom (U.map (inrHom point point)) P) hφ).trans
            (map_sum _ _ _))).trans (Finset.smul_sum.trans (Finset.sum_congr rfl fun i _ ↦ ?_))
        let cm : Extend (inrHom point point) ((eval U point).obj M) :=
          c ⊗ₜ[U.obj point,(U.map (inrHom point point)).hom] m
        have e₁ : U.map (inrHom point point) (g i) • cm =
            (U.map (inrHom point point) (g i) * c)
              ⊗ₜ[U.obj point,(U.map (inrHom point point)).hom] m :=
          ExtendScalars.smul_tmul _ _ _ _
        refine Eq.trans ?_ ((congrArg (mapExtend (σ i) point) e₁).trans
          ((mapExtend_tmul (σ i) point _ m).trans
            (tmul_eq_smul_extendUnitAddHom (U.map (inrHom point point)) P _ _))).symm
        let u : Extend (inrHom point point) P :=
          extendUnitAddHom (U.map (inrHom point point)) P (σ i m)
        refine (congrArg (fun w : Extend (inrHom point point) P ↦ c • w)
          ((congrArg (extendUnitAddHom (U.map (inrHom point point)) P)
            ((σ i).hom.map_smul (g i) m)).trans
            (extendUnitAddHom_smul (U.map (inrHom point point)) P (g i) (σ i m)))).trans ?_
        exact ((mul_smul c (U.map (inrHom point point) (g i)) u).symm.trans
          (congrArg (fun d : U.obj ((appendRight point).obj point) ↦ d • u) (mul_comm _ _)))
    refine (DFunLike.congr_fun key z).trans ((AddMonoidHom.finsetSum_apply _ _ _).trans
      (Finset.sum_eq_zero fun i _ ↦ ?_))
    exact (congrArg (mapExtend (σ i) point) (hz i)).trans (map_zero _)

omit hM

variable (U) in
/-- The nerve as a module over itself. -/
noncomputable abbrev unitModule : NerveModule U :=
  PresheafOfModules.unit (ringPresheaf U ⋙ forget₂ CommRingCat RingCat)

omit hU in
/-- The nerve is cartesian as a module over itself. -/
theorem isCartesian_unitModule : IsCartesian (unitModule U) := by
  intro S s
  rw [ConcreteCategory.isIso_iff_bijective]
  let f := U.map (vertex s)
  let ρ := (restriction U (vertex s)).app (unitModule U)
  let one₀ : (eval U point).obj (unitModule U) := (1 : U.obj point)
  let g : U.obj S →+ Extend (vertex s) ((eval U point).obj (unitModule U)) :=
    AddMonoidHom.mk' (fun c ↦ c • extendUnitAddHom f _ one₀) fun c c' ↦ add_smul c c' _
  have h₁ : ∀ c : U.obj S, liftAddHom ρ (g c) = c := fun c ↦ by
    refine (congrArg (liftAddHom ρ)
      (tmul_eq_smul_extendUnitAddHom f _ c one₀).symm).trans ((liftAddHom_tmul ρ c one₀).trans ?_)
    change c * f (1 : U.obj point) = c
    rw [map_one, mul_one]
  have h₂ : ∀ z, g (liftAddHom ρ z) = z := DFunLike.congr_fun
    (show g.comp (liftAddHom ρ) = AddMonoidHom.id _ from extendScalars_addHom_ext fun c r ↦ by
      refine (congrArg g (liftAddHom_tmul ρ c r)).trans ?_
      refine Eq.trans ?_ (tmul_eq_smul_extendUnitAddHom f _ c r).symm
      let r' : U.obj point := r
      let u : Extend (vertex s) ((eval U point).obj (unitModule U)) := extendUnitAddHom f _ one₀
      change (c * f r') • u = c • extendUnitAddHom f _ r
      refine (mul_smul c (f r') u).trans (congrArg (fun w : Extend (vertex s) _ ↦ c • w) ?_)
      refine (extendUnitAddHom_smul f _ r' one₀).symm.trans ?_
      exact congrArg (extendUnitAddHom f _) (mul_one r'))
  exact ⟨fun y y' h ↦ (h₂ y).symm.trans ((congrArg g h).trans (h₂ y')), fun c ↦ ⟨g c, h₁ c⟩⟩

/-- The ideal of a submodule of the nerve. -/
noncomputable def submoduleIdeal {K : NerveModule U} (i : K ⟶ unitModule U) :
    Ideal (U.obj point) :=
  LinearMap.range ((eval U point).map i).hom

omit hU in
/-- The ideal of a cartesian submodule of the nerve is invariant. -/
theorem isInvariant_submoduleIdeal {K : NerveModule U} (hK : IsCartesian K)
    (i : K ⟶ unitModule U) : IsInvariant U (submoduleIdeal i) := by
  suffices h : ∀ v v' : of (Fin 2), Ideal.map (U.map (vertex v)).hom (submoduleIdeal i) ≤
      Ideal.map (U.map (vertex v')).hom (submoduleIdeal i) from le_antisymm (h _ _) (h _ _)
  intro v v'
  rw [Ideal.map_le_iff_le_comap]
  rintro _ ⟨y, rfl⟩
  rw [Ideal.mem_comap]
  have nat : ∀ (w : of (Fin 2)) (y : (eval U point).obj K),
      (eval U (of (Fin 2))).map i (transition K (vertex w) y) =
        U.map (vertex w) ((eval U point).map i y) := fun w y ↦
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (((underlying U).map i).naturality (vertex w))) y
  refine (congrArg (· ∈ Ideal.map (U.map (vertex v')).hom (submoduleIdeal i)) (nat v y)).mp ?_
  obtain ⟨z, hz⟩ := (hK.bijective_liftAddHom (vertex v') PUnit.unit).surjective
    (transition K (vertex v) y)
  rw [← hz]
  clear hz
  induction z using TensorProduct.induction_on with
  | zero =>
    exact (congrArg (· ∈ Ideal.map (U.map (vertex v')).hom (submoduleIdeal i))
      ((congrArg ((eval U (of (Fin 2))).map i) (map_zero _)).trans (map_zero _))).mpr
        (Submodule.zero_mem _)
  | tmul c₀ y' =>
    let c : U.obj (of (Fin 2)) := c₀
    refine (congrArg (· ∈ Ideal.map (U.map (vertex v')).hom (submoduleIdeal i))
      ((congrArg ((eval U (of (Fin 2))).map i) (liftAddHom_tmul _ c y')).trans
        ((((eval U (of (Fin 2))).map i).hom.map_smul c _).trans
          (congrArg (fun p : U.obj (of (Fin 2)) ↦ c * p) (nat v' y'))))).mpr ?_
    exact Ideal.mul_mem_left _ c (Ideal.mem_map_of_mem _ ⟨y', rfl⟩)
  | add z z' hz hz' =>
    exact (congrArg (· ∈ Ideal.map (U.map (vertex v')).hom (submoduleIdeal i))
      ((congrArg ((eval U (of (Fin 2))).map i) (map_add _ z z')).trans (map_add _ _ _))).mpr
        (Submodule.add_mem _ hz hz')

/-- The largest invariant ideal on which a linear map vanishes. -/
noncomputable def vanishingIdeal {Q : ModuleCat.{u} (U.obj point)}
    (φ : (eval U point).obj (unitModule U) ⟶ Q) : Ideal (U.obj point) :=
  submoduleIdeal (kernel.ι (toPush isCartesian_unitModule PUnit.unit φ))

include hU in
/-- The largest invariant ideal on which a linear map vanishes is invariant. -/
theorem isInvariant_vanishingIdeal {Q : ModuleCat.{u} (U.obj point)}
    (φ : (eval U point).obj (unitModule U) ⟶ Q) : IsInvariant U (vanishingIdeal φ) :=
  isInvariant_submoduleIdeal (isCartesian_vanishingSubmodule isCartesian_unitModule φ hU) _

omit hU in
/-- An element is in the vanishing ideal when its image in the push forward is zero. -/
theorem mem_vanishingIdeal_iff {Q : ModuleCat.{u} (U.obj point)}
    (φ : (eval U point).obj (unitModule U) ⟶ Q) (a : (eval U point).obj (unitModule U)) :
    (a : U.obj point) ∈ vanishingIdeal φ ↔
      toPushApp isCartesian_unitModule PUnit.unit φ point a = 0 := by
  refine ⟨?_, fun h ↦ exists_kernel_eq (toPush isCartesian_unitModule PUnit.unit φ) h⟩
  rintro ⟨y, hy⟩
  rw [← hy]
  exact eval_kernel_ι (toPush isCartesian_unitModule PUnit.unit φ) y

omit hU in
/-- The linear map vanishes on its vanishing ideal. -/
theorem map_eq_zero_of_mem_vanishingIdeal {Q : ModuleCat.{u} (U.obj point)}
    (φ : (eval U point).obj (unitModule U) ⟶ Q) {a : (eval U point).obj (unitModule U)}
    (ha : (a : U.obj point) ∈ vanishingIdeal φ) : φ a = 0 := by
  obtain ⟨y, rfl⟩ := ha
  exact map_vanishingSubmodule isCartesian_unitModule φ y

omit hU in
/-- An invariant ideal on which a linear map vanishes is in the vanishing ideal. -/
theorem le_vanishingIdeal {Q : ModuleCat.{u} (U.obj point)}
    (φ : (eval U point).obj (unitModule U) ⟶ Q) {I : Ideal (U.obj point)} (hI : IsInvariant U I)
    (hφ : ∀ a : (eval U point).obj (unitModule U), (a : U.obj point) ∈ I → φ a = 0) :
    I ≤ vanishingIdeal φ := by
  intro a ha
  refine exists_vanishingSubmodule_eq isCartesian_unitModule φ (x := a) ?_
  have h : U.map (inlHom point point) a ∈ Ideal.map (U.map (inrHom point point)).hom I := by
    have h := hI.map_vertex (S := (appendRight point).obj point) (Sum.inl PUnit.unit)
      (Sum.inr PUnit.unit)
    rw [show inrHom point point = vertex (S := (appendRight point).obj point)
      (Sum.inr PUnit.unit) from FintypeCat.hom_ext _ _ fun _ ↦ rfl, ← h,
      show inlHom point point = vertex (S := (appendRight point).obj point)
      (Sum.inl PUnit.unit) from FintypeCat.hom_ext _ _ fun _ ↦ rfl]
    exact Ideal.mem_map_of_mem _ ha
  have key : Ideal.map (U.map (inrHom point point)).hom I ≤
      Submodule.span (U.obj ((appendRight point).obj point))
        (transition (unitModule U) (inrHom point point) '' {m | φ m = 0}) := by
    rw [Ideal.map]
    exact Submodule.span_mono fun _ ⟨b, hb, hb'⟩ ↦ ⟨b, hφ b hb, hb'⟩
  exact key h

include hM hU in
/-- The annihilator of the value of a finite cartesian module is invariant. -/
theorem isInvariant_annihilator [Module.Finite (U.obj point) ((eval U point).obj M)] :
    IsInvariant U (Module.annihilator (U.obj point) ((eval U point).obj M)) := by
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.Finite.fg_top (R := U.obj point) (M := (eval U point).obj M))
  let φ : (eval U point).obj (unitModule U) ⟶
      ModuleCat.of (U.obj point) (Fin r → (eval U point).obj M) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton (U.obj point) _ g)
  suffices h : vanishingIdeal φ = Module.annihilator (U.obj point) ((eval U point).obj M) from
    h ▸ isInvariant_vanishingIdeal hU φ
  refine le_antisymm (fun a ha ↦ ?_) fun a ha ↦ ?_
  · have h : ∀ i, (a : U.obj point) • g i = 0 := fun i ↦
      congrFun (map_eq_zero_of_mem_vanishingIdeal φ (a := a) ha) i
    rw [Module.mem_annihilator]
    intro m
    have hm : m ∈ Submodule.span (U.obj point) (Set.range g) := hg ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem b hb => obtain ⟨i, rfl⟩ := hb; exact h i
    | zero => exact smul_zero _
    | add b b' _ _ hb hb' => rw [smul_add, hb, hb', add_zero]
    | smul c b _ hb => rw [smul_comm, hb, smul_zero]
  · refine (mem_vanishingIdeal_iff φ a).2 ?_
    let a' : (eval U point).obj (unitModule U) := a
    let one₀ : (eval U point).obj (unitModule U) := (1 : U.obj point)
    let c : U.obj ((appendRight point).obj point) := U.map (inlHom point point) a
    -- the translate of `a` is `a` at the other vertex, times one
    have hz : (isCartesian_unitModule.extendEquiv (inrHom point point) PUnit.unit).symm
        (transition (unitModule U) (inlHom point point) a') =
        c ⊗ₜ[U.obj point,(U.map (inrHom point point)).hom] one₀ :=
      (AddEquiv.symm_apply_eq _).2 ((liftAddHom_tmul _ c one₀).trans (by
        change c * U.map (inrHom point point) (1 : U.obj point) = _
        rw [map_one, mul_one]
        rfl)).symm
    refine (congrArg (mapExtend φ point) hz).trans ((mapExtend_tmul φ point c one₀).trans ?_)
    have hφ : φ one₀ = ∑ i, Pi.single (M := fun _ ↦ (eval U point).obj M) i (g i) := by
      funext j
      change (1 : U.obj point) • g j = (∑ i, Pi.single (M := fun _ ↦ (eval U point).obj M) i (g i)) j
      rw [Finset.sum_apply, Finset.sum_pi_single, one_smul]
      simp
    refine (congrArg (fun q ↦ c ⊗ₜ[U.obj point,(U.map (inrHom point point)).hom] q) hφ).trans ?_
    refine (tmul_eq_smul_extendUnitAddHom (U.map (inrHom point point)) _ c _).trans ?_
    refine (congrArg (fun w : Extend (inrHom point point)
      (ModuleCat.of (U.obj point) (Fin r → (eval U point).obj M)) ↦ c • w) (map_sum _ _ _)).trans
        (Finset.smul_sum.trans (Finset.sum_eq_zero fun i _ ↦ ?_))
    let σ : (eval U point).obj M ⟶ ModuleCat.of (U.obj point) (Fin r → (eval U point).obj M) :=
      ModuleCat.ofHom (LinearMap.single _ (fun _ ↦ (eval U point).obj M) i)
    have hzero : (c ⊗ₜ[U.obj point,(U.map (inrHom point point)).hom] g i :
        Extend (inrHom point point) ((eval U point).obj M)) = 0 := by
      apply (hM.extendEquiv (inrHom point point) PUnit.unit).injective
      refine Eq.trans ?_ (map_zero _).symm
      refine (liftAddHom_tmul ((restriction U (inrHom point point)).app M) c (g i)).trans ?_
      obtain ⟨z, hz'⟩ := (hM.bijective_liftAddHom (inlHom point point) PUnit.unit).surjective
        (transition M (inrHom point point) (g i))
      refine (congrArg (fun p : (eval U ((appendRight point).obj point)).obj M ↦ c • p)
        hz'.symm).trans ?_
      clear hz'
      induction z using TensorProduct.induction_on with
      | zero => exact (congrArg (c • ·) (map_zero _)).trans (smul_zero _)
      | tmul d m =>
        refine (congrArg (fun p : (eval U ((appendRight point).obj point)).obj M ↦ c • p)
          (liftAddHom_tmul _ d m)).trans ?_
        let d' : U.obj ((appendRight point).obj point) := d
        let tm := transition M (inlHom point point) m
        refine (smul_comm c d' tm).trans ((congrArg (fun p : (eval U
          ((appendRight point).obj point)).obj M ↦ d' • p) ?_).trans (smul_zero d'))
        refine (toSemilinearAddHom_smul ((restriction U (inlHom point point)).app M) a m).symm.trans ?_
        rw [Module.mem_annihilator.mp ha m, map_zero]
      | add z z' hz hz' =>
        exact (congrArg (fun p : (eval U ((appendRight point).obj point)).obj M ↦ c • p)
          (map_add _ z z')).trans ((smul_add _ _ _).trans
            ((congrArg₂ (· + ·) hz hz').trans (add_zero _)))
    refine Eq.trans ?_ ((congrArg (mapExtend σ point) hzero).trans (map_zero _))
    exact ((mapExtend_tmul σ point c (g i)).trans
      (tmul_eq_smul_extendUnitAddHom (U.map (inrHom point point)) _ c _)).symm

end NerveModule

end DerivedGeometry.SupportConditions
