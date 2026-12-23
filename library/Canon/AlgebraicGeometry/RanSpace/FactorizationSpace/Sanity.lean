import Canon.AlgebraicGeometry.RanSpace.FactorizationSpace
import Canon.AlgebraicGeometry.RanSpace.Nested
import Mathlib.AlgebraicGeometry.ResidueField

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial

namespace AlgebraicGeometry.Prestack.Sanity

open AffineScheme

variable {X B : Scheme.{u}} (p : X ⟶ B)

/-- Non-instance: over an affine `S` with `S_red ≠ ∅`, no point of `Ran` is disjoint from itself.
Catalogue: rt-def-factorization-space. -/
theorem not_ranDisjoint_self {S : (AffineOver B)ᵒᵖ} (x : (ran p).obj S)
    (s : forgetToScheme.obj (reduction.obj S.unop.left)) : ¬ RanDisjoint p x x := by
  intro h
  obtain ⟨a, ha⟩ := x.2.2
  exact h a ha a ha _ (Scheme.fromSpecResidueField _ s) rfl

/-- The constant factorization space `Ran × pt` (`𝟙 : Ran → Ran`, factorization map the
union) carries a factorization structure.
Catalogue: rt-def-factorization-space. -/
theorem exists_factorizationStructure_id : Nonempty (FactorizationStructure p (𝟙 (ran p))) :=
  ⟨{ mul := fun x y _ => (ranUnion p).app _ (x, y)
     π_mul := fun _ _ _ => rfl
     mul_surjective := fun _ x y h ht => ⟨x, y, h, rfl, rfl, ht.symm⟩
     mul_injective := fun _ _ h₁ h₂ _ => ⟨h₁, h₂⟩
     map_mul := fun _ _ _ _ _ => Subtype.ext (Set.image_union _ _ _)
     mul_comm := fun _ _ _ _ => Subtype.ext (Set.union_comm _ _)
     mul_assoc := fun _ _ _ _ _ _ _ => Subtype.ext (Set.union_assoc _ _ _) }⟩

/-- Degenerate case: a factorization space has at most one point over a point of `Ran` that is
disjoint from itself (for instance any point over an `S` with `S_red = ∅`), by commutativity and
injectivity of the factorization map.
Catalogue: rt-def-factorization-space. -/
theorem eq_of_ranDisjoint_self (T : FactorizationSpace p) {S : (AffineOver B)ᵒᵖ}
    (t t' : T.space.obj S) (he : T.toRan.app S t = T.toRan.app S t')
    (h : RanDisjoint p (T.toRan.app S t) (T.toRan.app S t)) : t = t' := by
  have h₁ : RanDisjoint p (T.toRan.app S t) (T.toRan.app S t') := by rw [← he]; exact h
  have h₂ : RanDisjoint p (T.toRan.app S t') (T.toRan.app S t) := by rw [← he]; exact h
  exact (T.fact.mul_injective h₁ h₂ he he.symm (T.fact.mul_comm t t' h₁ h₂)).1

/-- Degenerate case: the empty prestack over `Ran` is a factorization space (every field is
vacuous), so a factorization space need not cover `Ran`: its fibre at `S` can be empty even when
`Ran(S)` has a point `x` (the unit sections of a unital one are extra structure).
Catalogue: rt-def-factorization-space. -/
theorem exists_factorizationSpace_isEmpty {S : (AffineOver B)ᵒᵖ} (_x : (ran p).obj S) :
    ∃ T : FactorizationSpace p, IsEmpty (T.space.obj S) :=
  ⟨⟨(Functor.const _).obj PEmpty.{u + 1},
    { app _ := TypeCat.ofHom PEmpty.elim
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun t => PEmpty.elim t },
    { mul := fun t => PEmpty.elim t
      π_mul := fun t => PEmpty.elim t
      mul_surjective := fun t => PEmpty.elim t
      mul_injective := fun {_ t} => PEmpty.elim t
      map_mul := fun _ t => PEmpty.elim t
      mul_comm := fun t => PEmpty.elim t
      mul_assoc := fun t => PEmpty.elim t }⟩, ⟨fun t => PEmpty.elim t⟩⟩

/-- Agreement: `T_Ran` restricted along `𝟙 : Ran → Ran` is `T_Ran`, by the second projection.
Catalogue: rt-not-restriction-t-z-fiber-t-x-factorization-space. -/
theorem restrict_id_iso (T : FactorizationSpace p) :
    ∃ e : T.restrict (𝟙 (ran p)) ≅ T.space, ∀ S q, e.hom.app S q = q.1.2 :=
  ⟨NatIso.ofComponents (fun S => Equiv.toIso
    { toFun := fun q => q.1.2
      invFun := fun t => ⟨(T.toRan.app S t, t), rfl⟩
      left_inv := fun q => Subtype.ext (Prod.ext q.2.symm rfl)
      right_inv := fun _ => rfl })
    (fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl), fun _ _ => rfl⟩

/-- Characterisation: `T_Z` is the base change `Z ×_{Ran} T_Ran`: the square of the projections
`T_Z → Z`, `T_Z → T_Ran` over `f` and `π` is a pullback.
Catalogue: rt-not-restriction-t-z-fiber-t-x-factorization-space. -/
theorem isPullback_restrict (T : FactorizationSpace p) {Z : (AffineOver B)ᵒᵖ ⥤ Type u}
    (f : Z ⟶ ran p) : IsPullback (T.restrictFst f) (T.restrictSnd f) f T.toRan := by
  have w : T.restrictFst f ≫ f = T.restrictSnd f ≫ T.toRan :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun q => q.2)
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w
    (fun s => { app S := TypeCat.ofHom fun x => ⟨(s.fst.app S x, s.snd.app S x), by
                  change f.app S (s.fst.app S x) = T.toRan.app S (s.snd.app S x)
                  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using
                    ConcreteCategory.congr_hom (NatTrans.congr_app s.condition S) x⟩
                naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Prod.ext
                  (ConcreteCategory.congr_hom (s.fst.naturality g) x)
                  (ConcreteCategory.congr_hom (s.snd.naturality g) x)) })
    (fun _ => rfl) (fun _ => rfl) ?_)
  intro s m h₁ h₂
  refine NatTrans.ext (funext fun S => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ S) x
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ S) x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at e₁ e₂
  exact Subtype.ext (Prod.ext e₁ e₂)

/-- Characterisation: restriction is transitive, `T_{Z'} = Z' ×_Z T_Z` for `Z' → Z → Ran`: the
map `T_{Z'} → T_Z` over `g` and `T_Ran` makes the square over `g` a pullback.
Catalogue: rt-not-restriction-t-z-fiber-t-x-factorization-space. -/
theorem restrict_comp_isPullback (T : FactorizationSpace p)
    {Z Z' : (AffineOver B)ᵒᵖ ⥤ Type u} (g : Z' ⟶ Z) (f : Z ⟶ ran p) :
    ∃ k : T.restrict (g ≫ f) ⟶ T.restrict f, k ≫ T.restrictSnd f = T.restrictSnd (g ≫ f) ∧
      IsPullback (T.restrictFst (g ≫ f)) k g (T.restrictFst f) := by
  have hf := isPullback_restrict p T f
  have hgf := isPullback_restrict p T (g ≫ f)
  let k := hf.lift (T.restrictFst (g ≫ f) ≫ g) (T.restrictSnd (g ≫ f))
    (by rw [Category.assoc]; exact hgf.w)
  have hk₁ : k ≫ T.restrictFst f = T.restrictFst (g ≫ f) ≫ g := hf.lift_fst _ _ _
  have hk₂ : k ≫ T.restrictSnd f = T.restrictSnd (g ≫ f) := hf.lift_snd _ _ _
  refine ⟨k, hk₂, (IsPullback.of_right ?_ hk₁ hf.flip).flip⟩
  rw [hk₂]
  exact hgf.flip

/-- Characterisation: transitivity with the chosen pullback, `T_{Z'} ≅ Z' ×_Z T_Z` over `Z'` and
over `T_Ran`.
Catalogue: rt-not-restriction-t-z-fiber-t-x-factorization-space. -/
theorem restrict_comp_iso_pullback (T : FactorizationSpace p)
    {Z Z' : (AffineOver B)ᵒᵖ ⥤ Type u} (g : Z' ⟶ Z) (f : Z ⟶ ran p) :
    ∃ e : T.restrict (g ≫ f) ≅ pullback g (T.restrictFst f),
      e.hom ≫ pullback.fst _ _ = T.restrictFst (g ≫ f) ∧
        e.hom ≫ pullback.snd _ _ ≫ T.restrictSnd f = T.restrictSnd (g ≫ f) := by
  obtain ⟨k, hk, h⟩ := restrict_comp_isPullback p T g f
  exact ⟨h.isoPullback, h.isoPullback_hom_fst, by rw [← Category.assoc, h.isoPullback_hom_snd, hk]⟩

/-- Every fibre `T_x` of the constant factorization space `Ran × pt` is a single point
over each `S`.
Catalogue: rt-not-restriction-t-z-fiber-t-x-factorization-space. -/
theorem fiber_const_unique (F : FactorizationStructure p (𝟙 (ran p)))
    (x : 𝟙_ ((AffineOver B)ᵒᵖ ⥤ Type u) ⟶ ran p) (S : (AffineOver B)ᵒᵖ) :
    Nonempty (Unique (((FactorizationSpace.mk (ran p) (𝟙 _) F).fiber x).obj S)) :=
  ⟨{ default := ⟨(PUnit.unit, x.app S PUnit.unit), rfl⟩
     uniq := fun q => Subtype.ext (Prod.ext rfl q.2.symm) }⟩

/-- Characterisation: `(z, f(z) ∪ y)` is a point of `Z^⊆` (the small point is `f(z)`).
Catalogue: rt-def-factorization-module. -/
theorem union_mem_ranSubsetPairOver {Z : (AffineOver B)ᵒᵖ ⥤ Type u} (f : Z ⟶ ran p)
    {S : (AffineOver B)ᵒᵖ} (z : Z.obj S) (y : (ran p).obj S) :
    ((z, (ranUnion p).app S (f.app S z, y)) : (Z ⊗ ran p).obj S) ∈ (ranSubsetPairOver p f).obj S :=
  Set.subset_union_left

/-- Agreement: `Z^⊆` here is `ranSubsetOver f` of `RanSpace.Nested` (`Z ×_{Ran, pr_small} Ran^⊆`,
GLC II §11.2.6), `(z, y) ↦ (z, f(z) ⊆ y)`, over `Z` and over `Ran` by `pr_big`.
Catalogue: rt-def-factorization-module. -/
theorem exists_ranSubsetPairOver_iso_ranSubsetOver {Z : (AffineOver B)ᵒᵖ ⥤ Type u}
    (f : Z ⟶ ran p) :
    ∃ e : (ranSubsetPairOver p f).toFunctor ≅ (ranSubsetOver f).toFunctor,
      e.hom ≫ ranSubsetOverSmall f = (ranSubsetPairOver p f).ι ≫ fst _ _ ∧
        e.hom ≫ ranSubsetOverBig f = (ranSubsetPairOver p f).ι ≫ snd _ _ :=
  ⟨NatIso.ofComponents (fun S => Equiv.toIso
    { toFun := fun q => ⟨(q.1.1, ⟨(f.app S q.1.1, q.1.2), q.2⟩), rfl⟩
      invFun := fun q => ⟨(q.1.1, q.1.2.1.2), by
        change (f.app S q.1.1).1 ⊆ q.1.2.1.2.1
        rw [show f.app S q.1.1 = q.1.2.1.1 from q.2]
        exact q.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun q => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext q.2 rfl))) })
    (fun g => ConcreteCategory.hom_ext _ _ fun q => by
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext ?_ rfl)))
      exact NatTrans.naturality_apply f g q.1.1),
    rfl, rfl⟩

/-- `Z^⊆` is a factorization module over the constant factorization space, the action
being `(x, (z, y)) ↦ (z, x ∪ y)`.
Catalogue: rt-def-factorization-module. -/
theorem exists_factorizationModule_const (F : FactorizationStructure p (𝟙 (ran p)))
    {Z : (AffineOver B)ᵒᵖ ⥤ Type u} (f : Z ⟶ ran p) :
    Nonempty (FactorizationModule (FactorizationSpace.mk (ran p) (𝟙 _) F) f) :=
  ⟨{ space := (ranSubsetPairOver p f).toFunctor
     toBase := 𝟙 _
     act := fun t w _ => ⟨(w.1.1, (ranUnion p).app _ (t, w.1.2)),
       w.2.trans Set.subset_union_right⟩
     toBase_act := fun _ _ _ => rfl
     act_surjective := fun _ x w h hm => ⟨x, w, h, rfl, rfl, Subtype.ext hm.symm⟩
     act_injective := fun _ _ ht hw _ => ⟨ht, hw⟩
     map_act := fun _ _ _ _ _ => Subtype.ext (Prod.ext rfl (Subtype.ext (Set.image_union _ _ _)))
     mul_act := fun t₁ t₂ w h₁₂ _ _ _ => by
       have hm : F.mul t₁ t₂ h₁₂ = (ranUnion p).app _ (t₁, t₂) := F.π_mul t₁ t₂ h₁₂
       refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
       show (F.mul t₁ t₂ h₁₂).1 ∪ w.1.2.1 = t₁.1 ∪ (t₂.1 ∪ w.1.2.1)
       rw [hm]
       exact Set.union_assoc _ _ _ }⟩

/-- Characterisation: when `S_red ≠ ∅`, `t · m` lies over the big point `π(t) ⊔ y`, a disjoint
union with the big point `y` of `m`.
Catalogue: rt-def-factorization-module. -/
theorem big_act_eq_disjoint_union {T : FactorizationSpace p} {Z : (AffineOver B)ᵒᵖ ⥤ Type u}
    {f : Z ⟶ ran p} (M : FactorizationModule T f) {S : (AffineOver B)ᵒᵖ} (t : T.space.obj S)
    (m : M.space.obj S) (h) (s : forgetToScheme.obj (reduction.obj S.unop.left)) :
    (M.toBase.app S (M.act t m h)).1.2.1 = (T.toRan.app S t).1 ∪ (M.toBase.app S m).1.2.1 ∧
      Disjoint (T.toRan.app S t).1 (M.toBase.app S m).1.2.1 :=
  ⟨congrArg (fun q : Z.obj S × (ran p).obj S => q.2.1) (M.toBase_act t m h),
    Set.disjoint_left.2 fun a ha ha' => h a ha a ha' _ (Scheme.fromSpecResidueField _ s) rfl⟩

/-- Degenerate case: over an `S` with `Z(S) = ∅`, every factorization module at `Z` has no
point (its points lie over `Z^⊆ → Z`).
Catalogue: rt-def-factorization-module. -/
theorem isEmpty_factorizationModule_space {T : FactorizationSpace p}
    {Z : (AffineOver B)ᵒᵖ ⥤ Type u} {f : Z ⟶ ran p} (M : FactorizationModule T f)
    (S : (AffineOver B)ᵒᵖ) [IsEmpty (Z.obj S)] : IsEmpty (M.space.obj S) :=
  ⟨fun m => IsEmpty.false (M.toBase.app S m).1.1⟩

/-- Characterisation: the vacuum module of an arbitrary factorization space `T` at `Z`, namely
`T_Ran` restricted to `Z^⊆` along `pr_big`, over `Z^⊆` by the first projection and acted on by the
factorization map, `t · (w, t') = (t ∪ w, t · t')`.
Catalogue: rt-def-factorization-module. -/
theorem exists_factorizationModule_vacuum (T : FactorizationSpace p)
    {Z : (AffineOver B)ᵒᵖ ⥤ Type u} (f : Z ⟶ ran p) :
    ∃ M : FactorizationModule T f,
      ∃ e : M.space ≅ T.restrict ((ranSubsetPairOver p f).ι ≫ snd _ _),
        e.hom ≫ T.restrictFst _ = M.toBase ∧
        ∀ (S : (AffineOver B)ᵒᵖ) (t : T.space.obj S) (m : M.space.obj S) (h)
          (h' : RanDisjoint p (T.toRan.app S t)
            (T.toRan.app S ((e.hom ≫ T.restrictSnd _).app S m))),
          (e.hom ≫ T.restrictSnd _).app S (M.act t m h) =
            T.fact.mul t ((e.hom ≫ T.restrictSnd _).app S m) h' := by
  let P := (ranSubsetPairOver p f).ι ≫ snd _ _
  have hP : ∀ {S} (m : (T.restrict P).obj S), m.1.1.1.2 = T.toRan.app S m.1.2 := fun m => m.2
  refine ⟨{ space := T.restrict P
            toBase := T.restrictFst P
            act := fun {S} t m h => ⟨(⟨(m.1.1.1.1, (ranUnion p).app S (T.toRan.app S t, m.1.1.1.2)),
                m.1.1.2.trans Set.subset_union_right⟩, T.fact.mul t m.1.2 (hP m ▸ h)),
              ((congrArg (fun y => (ranUnion p).app S (T.toRan.app S t, y)) (hP m)).trans
                (T.fact.π_mul _ _ _).symm)⟩
            toBase_act := fun _ _ _ => rfl
            act_surjective := ?_
            act_injective := ?_
            map_act := ?_
            mul_act := ?_ }, Iso.refl _, rfl, fun _ _ _ _ _ => rfl⟩
  · intro S m x w hxw hm
    have hπ : T.toRan.app S m.1.2 = (ranUnion p).app S (x, w.1.2) :=
      (hP m).symm.trans (congrArg Prod.snd hm)
    obtain ⟨t₁, t₂, h, e₁, e₂, e₃⟩ := T.fact.mul_surjective m.1.2 x w.1.2 hxw hπ
    refine ⟨t₁, ⟨(w, t₂), e₂.symm⟩, e₁ ▸ hxw, e₁, rfl, Subtype.ext (Prod.ext ?_ e₃)⟩
    exact Subtype.ext
      ((congrArg (fun y => (w.1.1, (ranUnion p).app S (y, w.1.2))) e₁).trans hm.symm)
  · intro S t t' m m' h h' et em e
    have hm : T.toRan.app S m.1.2 = T.toRan.app S m'.1.2 :=
      (hP m).symm.trans ((congrArg (fun w => w.1.2) em).trans (hP m'))
    obtain ⟨h₁, h₂⟩ := T.fact.mul_injective _ _ et hm (congrArg (fun q => q.1.2) e)
    exact ⟨h₁, Subtype.ext (Prod.ext em h₂)⟩
  · intro S S' g t m h h'
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) (T.fact.map_mul g _ _ _ _))
    exact (Subtype.ext (Set.image_union _ _ _)).trans (congrArg
      (fun a => (ranUnion p).app S' (a, _)) (NatTrans.naturality_apply T.toRan g t).symm)
  · intro S t₁ t₂ m h₁₂ h h₂ h₁
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) (T.fact.mul_assoc _ _ _ _ _ _ _))
    exact (congrArg (fun a => (ranUnion p).app S (a, m.1.1.1.2)) (T.fact.π_mul _ _ _)).trans
      (Subtype.ext (Set.union_assoc _ _ _))

/-- `Ran^{⊆,[0]} = Ran`, by evaluation at the vertex.
Catalogue: rt-con-simplicial-prestack-chains-ran. -/
theorem ranChains_zero_iso : Nonempty ((ranChains p) _⦋0⦌ ≅ ran p) :=
  ⟨NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun c => c.1 0
      invFun := fun x => ⟨fun _ => x, monotone_const⟩
      left_inv := fun c => Subtype.ext (funext fun i => congrArg c.1 (Fin.eq_zero i).symm)
      right_inv := fun _ => rfl })
    (fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)⟩

/-- `Ran^{⊆,[1]} = Ran^⊆`, `(x₀ ⊆ x₁) ↦ (x₀, x₁)`.
Catalogue: rt-con-simplicial-prestack-chains-ran. -/
theorem ranChains_one_iso : Nonempty ((ranChains p) _⦋1⦌ ≅ (ranSubset p).toFunctor) :=
  ⟨NatIso.ofComponents (fun S => Equiv.toIso
    { toFun := fun c => ⟨(c.1 0, c.1 1), c.2 (by decide)⟩
      invFun := fun q => ⟨![q.1.1, q.1.2], Fin.monotone_iff_le_succ.2 fun i => by
        fin_cases i; exact q.2⟩
      left_inv := fun c => Subtype.ext (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun _ => rfl })
    (fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)⟩

/-- Characterisation: the face `d₁` (source, `pr_small`) of a 1-simplex is contained in the face
`d₀` (target, `pr_big`).
Catalogue: rt-con-simplicial-prestack-chains-ran. -/
theorem ranChains_δ_one_subset_δ_zero {S : (AffineOver B)ᵒᵖ} (c : ((ranChains p) _⦋1⦌).obj S) :
    ((((ranChains p).δ 1).app S c).1 0).1 ⊆ ((((ranChains p).δ 0).app S c).1 0).1 := by
  show (c.1 0).1 ⊆ (c.1 1).1
  exact c.2 (by decide)

/-- Characterisation: the degeneracy `s₀ : Ran → Ran^⊆` is `diag`, `x ↦ (x ⊆ x)`.
Catalogue: rt-con-simplicial-prestack-chains-ran. -/
theorem ranChains_σ_zero {S : (AffineOver B)ᵒᵖ} (c : ((ranChains p) _⦋0⦌).obj S) :
    (((ranChains p).σ 0).app S c).1 = fun _ => c.1 0 :=
  funext fun _ => congrArg c.1 (Fin.eq_zero _)

end AlgebraicGeometry.Prestack.Sanity
