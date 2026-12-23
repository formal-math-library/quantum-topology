import Canon.AlgebraicTopology.TQFT.TopologicalOrder.SymmetryAction.EtaQHalf

universe u v

noncomputable section

namespace EtaQHalfSubgroupSanity

open CategoryTheory PointedTopCat ContinuousMap

/-- `ΣℝP²`, the reduced suspension of `ℝP²` based at the image of `e₀`. -/
local macro "ΣP" : term => `(suspension.obj realProjectivePlane.{0})

/-- The universal `(S, R)`-part: the unit `ℝP² → ΩΣℝP²` of the suspension–loop adjunction. -/
local macro "uP" : term =>
  `(((suspensionLoopAdjunction.unit.app realProjectivePlane.{0}).right.hom.comp
    ⟨ULift.up, continuous_uliftUp⟩ :
    C(EuclideanRealProjectiveSpace 2, LoopSpace (ΣP).right (ΣP).pt)))

section Pushforward

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {x : X} {Y : Type v} [TopologicalSpace Y]
  {y : Y}

/-- The pushforward is a homomorphism: `g_*(a * b) = g_* a * g_* b` in `πₙ₊₁` (sphere model). -/
theorem map_mul (g : C(X, Y)) (hg : g x = y) (a b : SphereHomotopyClass (n + 1) X x) :
    SphereHomotopyClass.map g hg (a * b) =
      SphereHomotopyClass.map g hg a * SphereHomotopyClass.map g hg b := by
  simp only [← SphereHomotopyClass.mapHom_apply, MonoidHom.map_mul]

/-- The class of the constant map is the unit of `πₙ₊₁(Y, y)` (sphere model). -/
theorem mk_const_eq_one :
    (show SphereHomotopyClass (n + 1) Y y from Quotient.mk _ ⟨ContinuousMap.const _ y, rfl⟩) =
      (1 : SphereHomotopyClass (n + 1) Y y) := by
  apply (SphereHomotopyClass.mulEquivHomotopyGroup n Y y).injective
  rw [map_one]
  exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ => rfl)

/-- Pushforward along a constant map is trivial (cube model): `(const y)_* a = 1`. -/
theorem homotopyGroup_mapHom_const {N : Type*} [DecidableEq N] [Nonempty N]
    (a : HomotopyGroup N X x) :
    HomotopyGroup.mapMonoidHom (ContinuousMap.const X y) rfl a = 1 := by
  induction a using Quotient.inductionOn with | h p =>
  rw [HomotopyGroup.one_def]
  exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ => rfl)

/-- Pushforward along a constant map is trivial (sphere model): `(const y)_* a = 1`. -/
theorem mapHom_const (a : SphereHomotopyClass (n + 1) X x) :
    SphereHomotopyClass.mapHom (ContinuousMap.const X y) rfl a = 1 := by
  rw [SphereHomotopyClass.mapHom_apply]
  induction a using Quotient.inductionOn with | h f =>
  exact mk_const_eq_one

/-- Pushforward along the identity is the identity. -/
theorem map_id (a : SphereHomotopyClass n X x) :
    SphereHomotopyClass.map (ContinuousMap.id X) rfl a = a := by
  induction a using Quotient.inductionOn with | h f => rfl

end Pushforward

section Projective

/-- `ℝP²` is not a point: the images of `e₀` and `e₁` differ (`p ↦ p₀²` descends to `ℝP²`). -/
theorem realProjectivePlane_nontrivial :
    ∃ a b : realProjectivePlane.{0}.right, a ≠ b := by
  have h1 : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simp only [mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]
  let sq : EuclideanRealProjectiveSpace 2 → ℝ := Quot.lift (fun p => (p.1 0) ^ 2) (by
    intro p q h
    change (q : EuclideanSpace ℝ (Fin 3)) = -p at h
    simp only [h, PiLp.neg_apply, neg_sq])
  refine ⟨ULift.up (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)),
    ULift.up (EuclideanRealProjectiveSpace.proj 2 ⟨_, h1⟩), fun h => ?_⟩
  have := congrArg (fun w => sq (ULift.down w)) h
  simp only [sq, EuclideanRealProjectiveSpace.proj, sphereBasepoint, ContinuousMap.coe_mk,
    PiLp.single_apply] at this
  norm_num at this

end Projective

section Universal

/-- The universal `(S, R)`-part is based. -/
theorem universalPart_based :
    uP (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl _ :=
  ConcreteCategory.congr_hom (Under.w (suspensionLoopAdjunction.unit.app
    realProjectivePlane.{0})) PUnit.unit

/-- In the universal case the loop extension `Ω f̃` is the identity of `ΩΣℝP²` (`f̃ = 𝟙`). -/
theorem loopExtend_universal (γ : LoopSpace (ΣP).right (ΣP).pt) :
    loopExtend uP universalPart_based γ = γ := by
  let g := (suspensionLoopAdjunction.homEquiv _ _).symm ((homLoopEquiv _
    (ULift.up (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2))) (ΣP).right (ΣP).pt).symm
    ⟨(uP).comp ⟨ULift.down, continuous_uliftDown⟩, universalPart_based⟩)
  have key : ∀ w, g.right.hom w = w := fun w =>
    Quot.ind (β := fun w => g.right.hom w = w) (fun _ => rfl) w
  exact Path.ext (funext fun t => key (γ t))

/-- Universal case: `ηq/2` of the unit `ℝP² → ΩΣℝP²` is the generator `φ` itself. -/
theorem etaQHalf_universal (φ : AttachingClass.{0}) :
    etaQHalf φ uP universalPart_based = φ.1 := by
  obtain ⟨a, ha⟩ := φ
  refine (SphereHomotopyClass.mapHom_apply _ _ a).trans ?_
  induction a using Quotient.inductionOn with | h α =>
  exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun s =>
    loopExtend_universal (α.1 s)))

/-- Universal case: `etaQHalfSubgroup` is all of `π₃(ΩΣℝP²) ≅ π₄(ΣℝP²)`. -/
theorem etaQHalfSubgroup_universal : etaQHalfSubgroup uP universalPart_based = ⊤ := by
  refine eq_top_iff.2 fun a _ => ⟨a, Subgroup.mem_top a, ?_⟩
  rw [SphereHomotopyClass.mapHom_apply]
  induction a using Quotient.inductionOn with | h α =>
  exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun s =>
    loopExtend_universal (α.1 s)))

/-- Non-degeneracy reduced: in the universal case `etaQHalfSubgroup ≠ ⊥` iff `π₃(ΩΣℝP²)` is
nontrivial (the source: `π₄(ΣℝP²) ≅ ℤ/4`, not in the library). -/
theorem etaQHalfSubgroup_universal_ne_bot_iff :
    etaQHalfSubgroup uP universalPart_based ≠ ⊥ ↔
      Nontrivial (SphereHomotopyClass 3 (LoopSpace (ΣP).right (ΣP).pt) (Path.refl _)) := by
  rw [etaQHalfSubgroup_universal]
  constructor
  · intro h
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact h (eq_bot_iff.2 fun a _ => Subgroup.mem_bot.2 (Subsingleton.elim a 1))
  · intro hnt h
    obtain ⟨a, ha⟩ := exists_ne (1 : SphereHomotopyClass 3 (LoopSpace (ΣP).right (ΣP).pt)
      (Path.refl _))
    exact ha (Subgroup.mem_bot.1 (h ▸ Subgroup.mem_top a))

/-- The lower bound reduced: in the universal case `etaQHalfSubgroup` has an element of order
not dividing 2 iff `π₃(ΩΣℝP²)` has one (true by the source's `π₄(ΣℝP²) ≅ ℤ/4`). -/
theorem etaQHalfSubgroup_universal_sq_ne_one_iff :
    (∃ a ∈ etaQHalfSubgroup uP universalPart_based, a ^ 2 ≠ 1) ↔
      ∃ a : SphereHomotopyClass 3 (LoopSpace (ΣP).right (ΣP).pt) (Path.refl _), a ^ 2 ≠ 1 := by
  rw [etaQHalfSubgroup_universal]
  simp only [Subgroup.mem_top, true_and]

end Universal

section Trivial

variable {Z : Type u} [TopologicalSpace Z] {z : Z}

/-- Degenerate case: the trivial `(S, R)` has loop extension the constant loop map. -/
theorem loopExtend_const (γ : LoopSpace (suspension.obj realProjectivePlane.{u}).right
    (suspension.obj realProjectivePlane.{u}).pt) :
    loopExtend (ContinuousMap.const (EuclideanRealProjectiveSpace 2) (Path.refl z)) rfl γ =
      Path.refl z := by
  let g := (suspensionLoopAdjunction.homEquiv _ _).symm ((homLoopEquiv _
    (ULift.up (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2))) Z z).symm
    ⟨(ContinuousMap.const (EuclideanRealProjectiveSpace 2) (Path.refl z)).comp
      ⟨ULift.down, continuous_uliftDown⟩, rfl⟩)
  have key : ∀ w, g.right.hom w = z := fun w =>
    Quot.ind (β := fun w => g.right.hom w = z) (fun _ => rfl) w
  exact Path.ext (funext fun t => key (γ t))

/-- Degenerate case: the trivial `(S, R)` has `etaQHalfSubgroup = ⊥` (so `ηq/2 = 0`). -/
theorem etaQHalfSubgroup_const :
    etaQHalfSubgroup (ContinuousMap.const (EuclideanRealProjectiveSpace 2) (Path.refl z)) rfl =
      ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨a, -, rfl⟩
  rw [Subgroup.mem_bot, SphereHomotopyClass.mapHom_apply]
  induction a using Quotient.inductionOn with | h α =>
  refine Eq.trans ?_ mk_const_eq_one
  exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun s =>
    loopExtend_const (α.1 s)))

/-- Degenerate case: the trivial `(S, R)` has `ηq/2 = 0`. -/
theorem etaQHalf_const (φ : AttachingClass.{u}) :
    etaQHalf φ (ContinuousMap.const (EuclideanRealProjectiveSpace 2) (Path.refl z)) rfl = 1 :=
  (etaQHalf_eq_one_iff φ _ _).2 etaQHalfSubgroup_const

/-- The class of `f ∘ (S² → ℝP²) ∘ η`, `η` the Hopf map, is a multiple of `ηq/2`. -/
theorem compHopf_mem_zpowers_etaQHalf (φ : AttachingClass.{u})
    (f : C(EuclideanRealProjectiveSpace 2, LoopSpace Z z))
    (hf : f (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl z) :
    SphereHomotopyClass.compHopf
      (Quotient.mk _ ⟨f.comp (EuclideanRealProjectiveSpace.proj 2), hf⟩) ∈
      Subgroup.zpowers (etaQHalf φ f hf) := by
  let u := (suspensionLoopAdjunction.unit.app realProjectivePlane.{u}).right.hom
  have hu : u (ULift.up (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2))) =
      Path.refl _ :=
    ConcreteCategory.congr_hom (Under.w (suspensionLoopAdjunction.unit.app
      realProjectivePlane.{u})) PUnit.unit
  rw [zpowers_etaQHalf]
  refine ⟨SphereHomotopyClass.compHopf (Quotient.mk _
    ⟨(u.comp ⟨ULift.up, continuous_uliftUp⟩).comp (EuclideanRealProjectiveSpace.proj 2),
      hu⟩), Subgroup.mem_top _, ?_⟩
  rw [SphereHomotopyClass.mapHom_apply]
  refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun s => ?_))
  exact loopExtend_unit f hf _

end Trivial

section Naturality

variable {Z : Type u} [TopologicalSpace Z] {z : Z} {W : Type u} [TopologicalSpace W]

/-- `Ωg : Ω Z → Ω W` for a map `g : Z → W`. -/
def loopMap (g : C(Z, W)) : C(LoopSpace Z z, LoopSpace W (g z)) where
  toFun γ := γ.map g.continuous
  continuous_toFun := continuous_induced_rng.2
    ((ContinuousMap.continuous_postcomp g).comp continuous_induced_dom)

/-- `Ωg` sends the constant loop to the constant loop. -/
theorem loopMap_refl (g : C(Z, W)) : loopMap g (Path.refl z) = Path.refl (g z) := rfl

/-- The loop extension of `Ωg ∘ f` is `Ωg` after that of `f`. -/
theorem loopExtend_loopMap (g : C(Z, W)) (f : C(EuclideanRealProjectiveSpace 2, LoopSpace Z z))
    (hf : f (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl z)
    (hg : (loopMap g).comp f (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) =
      Path.refl (g z))
    (γ : LoopSpace (suspension.obj realProjectivePlane.{u}).right
      (suspension.obj realProjectivePlane.{u}).pt) :
    loopExtend ((loopMap g).comp f) hg γ = loopMap g (loopExtend f hf γ) := by
  let e := (suspensionLoopAdjunction.homEquiv _ _).symm ((homLoopEquiv _
    (ULift.up (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2))) Z z).symm
    ⟨f.comp ⟨ULift.down, continuous_uliftDown⟩, hf⟩)
  let e' := (suspensionLoopAdjunction.homEquiv _ _).symm ((homLoopEquiv _
    (ULift.up (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2))) W (g z)).symm
    ⟨((loopMap g).comp f).comp ⟨ULift.down, continuous_uliftDown⟩, hg⟩)
  have key : ∀ w, e'.right.hom w = g (e.right.hom w) := fun w =>
    Quot.ind (β := fun w => e'.right.hom w = g (e.right.hom w)) (fun _ => rfl) w
  exact Path.ext (funext fun t => key (γ t))

/-- Naturality: `ηq/2` of `Ωg ∘ f` is the image of `ηq/2` of `f` under `(Ωg)_*`. -/
theorem etaQHalf_loopMap (φ : AttachingClass.{u}) (g : C(Z, W))
    (f : C(EuclideanRealProjectiveSpace 2, LoopSpace Z z))
    (hf : f (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl z)
    (hg : (loopMap g).comp f (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) =
      Path.refl (g z)) :
    etaQHalf φ ((loopMap g).comp f) hg =
      SphereHomotopyClass.map (loopMap g) rfl (etaQHalf φ f hf) := by
  obtain ⟨a, ha⟩ := φ
  rw [etaQHalf, etaQHalf, SphereHomotopyClass.mapHom_apply, SphereHomotopyClass.mapHom_apply]
  induction a using Quotient.inductionOn with | h α =>
  exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun s =>
    loopExtend_loopMap g f hf hg (α.1 s)))

/-- `ηq/2` depends only on the homotopy class (rel the basepoint) of the `(S, R)`-map. -/
theorem etaQHalf_congr (φ : AttachingClass.{u})
    {f f' : C(EuclideanRealProjectiveSpace 2, LoopSpace Z z)}
    (hf : f (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl z)
    (hf' : f' (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl z)
    (h : f.HomotopicRel f' {EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)}) :
    etaQHalf φ f hf = etaQHalf φ f' hf' := by
  obtain ⟨H⟩ := h
  let ev (t : unitInterval) : C(C(unitInterval, Z), Z) := ⟨fun γ => γ t, continuous_eval_const t⟩
  let c : C(unitInterval, Z) := ContinuousMap.const _ z
  have hH : Continuous fun p : (EuclideanRealProjectiveSpace 2 × unitInterval) × unitInterval =>
      H (p.2, p.1.1) p.1.2 := by
    fun_prop
  let F : C(EuclideanRealProjectiveSpace 2, LoopSpace C(unitInterval, Z) c) :=
    { toFun x :=
        { toContinuousMap := ContinuousMap.curry ⟨_, hH⟩ |>.curry x
          source' := by ext t; exact (H (t, x)).source
          target' := by ext t; exact (H (t, x)).target }
      continuous_toFun := continuous_induced_rng.2 (ContinuousMap.curry ⟨_, hH⟩).curry.continuous }
  have hF : F (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl c := by
    ext s t
    change H (t, _) s = z
    rw [H.eq_fst t (Set.mem_singleton _), hf]
    rfl
  have key (t : unitInterval) (g : C(EuclideanRealProjectiveSpace 2, LoopSpace Z z))
      (hg : g (EuclideanRealProjectiveSpace.proj 2 (sphereBasepoint 2)) = Path.refl z)
      (h : (loopMap (ev t)).comp F = g) :
      etaQHalf φ g hg = SphereHomotopyClass.map (loopMap (ev t)) rfl (etaQHalf φ F hF) := by
    subst h
    exact etaQHalf_loopMap φ (ev t) F hF hg
  rw [key 0 f hf (by ext x s; exact congrArg (fun γ => γ s) (H.apply_zero x)),
    key 1 f' hf' (by ext x s; exact congrArg (fun γ => γ s) (H.apply_one x))]
  generalize etaQHalf φ F hF = a
  induction a using Quotient.inductionOn with | h α =>
  refine Quotient.sound ⟨⟨⟨⟨fun p => loopMap (ev p.1) (α.1 p.2), ?_⟩, fun _ => rfl, fun _ => rfl⟩,
    fun t s hs => ?_⟩⟩
  · have hα : Continuous fun p : (unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ×
        unitInterval => α.1 p.1.2 p.2 p.1.1 := by
      fun_prop
    exact continuous_induced_rng.2 (ContinuousMap.curry ⟨_, hα⟩).continuous
  · obtain rfl := Set.mem_singleton_iff.1 hs
    change loopMap (ev t) (α.1 _) = loopMap (ev 0) (α.1 _)
    rw [α.2]
    rfl

end Naturality

end EtaQHalfSubgroupSanity
