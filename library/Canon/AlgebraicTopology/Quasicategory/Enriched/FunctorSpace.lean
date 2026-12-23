import Canon.AlgebraicTopology.Quasicategory.Enriched.Basic

/-!
# The space of V-functors

The mapping space `Map(C, D)` of the ∞-category of V-∞-categories, for two V-∞-categories `C` and
`D`, as a simplicial set: an `m`-simplex is a family of V-functors from `C` to `D` parametrised by
`Δ[m]`.

## Main definitions

* `ComplementaryLemmas.FunctorFamily C D K`: the families of V-functors parametrised by `K`.
* `ComplementaryLemmas.functorSpace C D`: the mapping space.
* `ComplementaryLemmas.functorSpace.pointEquiv`: its points are the V-functors.
* `ComplementaryLemmas.functorSpace.precomp`: restriction along a map of spaces of objects.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace ComplementaryLemmas

variable {N K L M S T : SSet.{u}}

/-- The family of functors `Δ_Sᵒᵖ → Δ_Tᵒᵖ` over `Δᵒᵖ` induced by a family `F` of maps `S → T`, both
parametrised by `K`. -/
def operatorsOnFamily (F : S ⊗ K ⟶ T) : operatorsOn S ⊗ K ⟶ operatorsOn T where
  app n := ↾fun x => ⟨(x.1.1.1, fun m g v => (x.1.1.2 m g v).map fun s =>
      F.app m (s, K.map g.op x.2)),
    fun m g v => by simp only [Option.isSome_map]; exact x.1.2.1 m g v, fun m m' θ g v s h => by
      obtain ⟨s₀, hs₀, rfl⟩ := Option.map_eq_some_iff.1 h
      refine (congrArg (Option.map _) (x.1.2.2 m m' θ g v s₀ hs₀)).trans (congrArg some ?_)
      refine Eq.trans ?_ (NatTrans.naturality_apply F θ
        (show (S ⊗ K : SSet.{u}).obj m from (s₀, K.map g.op x.2)))
      exact congrArg (fun z => F.app m' (S.map θ s₀, z))
        (ConcreteCategory.congr_hom (K.map_comp g.op θ) x.2)⟩
  naturality n n' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Prod.ext ?_ ?_)
    · rfl
    · refine funext fun m => funext fun g => funext fun v => ?_
      refine congrArg (fun h => Option.map h (x.1.1.2 m (g ≫ θ.unop) v)) (funext fun s => ?_)
      exact congrArg (fun z => F.app m (s, z))
        (ConcreteCategory.congr_hom (K.map_comp θ g.op) x.2).symm

/-- The family of functors of a restricted family of maps is the restricted one. -/
@[reassoc]
theorem whiskerLeft_operatorsOnFamily (h : L ⟶ K) (F : S ⊗ K ⟶ T) :
    operatorsOn S ◁ h ≫ operatorsOnFamily F = operatorsOnFamily (S ◁ h ≫ F) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (Prod.ext ?_ ?_))
  · rfl
  · refine funext fun m => funext fun g => funext fun v => ?_
    refine congrArg (fun k => Option.map k (x.1.1.2 m g v)) (funext fun s => ?_)
    exact congrArg (fun z => F.app m (s, z)) (NatTrans.naturality_apply h g.op x.2).symm

/-- The family of functors of a family of maps restricted along a map of their source. -/
@[reassoc]
theorem operatorsOnSpaceMap_operatorsOnFamily (f : M ⟶ S) (F : S ⊗ K ⟶ T) :
    operatorsOnSpaceMap f ▷ K ≫ operatorsOnFamily F = operatorsOnFamily (f ▷ K ≫ F) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (Prod.ext ?_ ?_))
  · rfl
  · refine funext fun m => funext fun g => funext fun v => ?_
    exact Option.map_map _ _ _

/-- The family of functors of a constant family of maps is constant. -/
theorem operatorsOnFamily_fst (f : S ⟶ T) :
    operatorsOnFamily (fst S K ≫ f) = fst _ _ ≫ operatorsOnSpaceMap f :=
  rfl

/-- The functor `Δ_Sᵒᵖ → Δ_Sᵒᵖ` of the identity of `S` is the identity. -/
theorem operatorsOn_map_id (S : SSet.{u}) : operatorsOnSpaceMap (𝟙 S) = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (congrArg
    (Prod.mk x.1.1) (funext fun _ => funext fun _ => funext fun _ => Option.map_id_apply)))

/-- The functor `Δ_Mᵒᵖ → Δ_Tᵒᵖ` of a composite is the composite. -/
theorem operatorsOn_map_comp (f : M ⟶ S) (g : S ⟶ T) :
    operatorsOnSpaceMap (f ≫ g) = operatorsOnSpaceMap f ≫ operatorsOnSpaceMap g := by
  refine NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (Prod.ext ?_ ?_))
  · rfl
  · exact funext fun m => funext fun h => funext fun v =>
      (Option.map_map (g.app m) (f.app m) (x.1.2 m h v)).symm

/-- The functor at a point of the parameters of the family of functors of a family of maps. -/
@[reassoc]
theorem lift_const_operatorsOnFamily (k : K _⦋0⦌) (F : S ⊗ K ⟶ T) :
    lift (𝟙 (operatorsOn S)) (SSet.const k) ≫ operatorsOnFamily F =
      operatorsOnSpaceMap (lift (𝟙 S) (SSet.const k) ≫ F) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (Prod.ext ?_ ?_))
  · rfl
  · refine funext fun m => funext fun g => funext fun v => ?_
    refine congrArg (fun h => Option.map h (x.1.2 m g v)) (funext fun s => ?_)
    exact congrArg (fun z => F.app m (s, z))
      (NatTrans.naturality_apply (SSet.const k : operatorsOn S ⟶ K) g.op x).symm

variable {ρ : N ⟶ deltaOpNerve.{u}} {B C D : CategoricalAlgebraOnSpace ρ}

/-- A *family of V-functors* `(S, C) → (T, D)` parametrised by a simplicial set `K`: a family of
maps `f_k : S → T` and a family of transformations `C → f_k^*D` over `Δᵒᵖ`. For `K` a point it is a
V-functor (`functorSpace.pointEquiv`).

See more: gepner-haugseng-enriched p.75 ; gepner-haugseng-enriched p.17
Convention: the source has the single V-functors, which are the families parametrised by a point; for a fixed map of spaces of objects, the families parametrised by `Δ[m]` are the `m`-simplices of the fibre on p.75. -/
@[ext]
structure FunctorFamily (C D : CategoricalAlgebraOnSpace ρ) (K : SSet.{u}) where
  /-- The family of maps of spaces of objects. -/
  map : C.obj ⊗ K ⟶ D.obj
  /-- The family of transformations. -/
  trans : (operatorsOn C.obj ⊗ K) ⊗ Δ[1] ⟶ N
  trans_zero : ι₀ ≫ trans = fst _ _ ≫ C.toHom
  trans_one : ι₁ ≫ trans = operatorsOnFamily map ≫ D.toHom
  trans_over : trans ≫ ρ = fst _ _ ≫ fst _ _ ≫ operatorsOnSpace C.obj

/-- V-functors with the same map of spaces of objects and the same transformation are equal. -/
theorem vFunctor_ext {F G : C.Hom D} (h : F.map = G.map) (h' : F.trans = G.trans) : F = G := by
  obtain ⟨m, t, _, _, _⟩ := F
  obtain ⟨m', t', _, _, _⟩ := G
  obtain rfl : m = m' := h
  obtain rfl : t = t' := h'
  rfl

namespace FunctorFamily

/-- The restriction of a family of V-functors along a map of the parameters. -/
@[simps]
def restrict (h : L ⟶ K) (F : FunctorFamily C D K) : FunctorFamily C D L where
  map := C.obj ◁ h ≫ F.map
  trans := (operatorsOn C.obj ◁ h) ▷ Δ[1] ≫ F.trans
  trans_zero := by rw [ι₀_comp_assoc, F.trans_zero, whiskerLeft_fst_assoc]
  trans_one := by rw [ι₁_comp_assoc, F.trans_one, whiskerLeft_operatorsOnFamily_assoc]
  trans_over := by
    rw [Category.assoc, F.trans_over, whiskerRight_fst_assoc, whiskerLeft_fst_assoc]

@[simp]
theorem restrict_id (F : FunctorFamily C D K) : F.restrict (𝟙 K) = F :=
  FunctorFamily.ext (by rw [restrict_map, MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by rw [restrict_trans, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp])

theorem restrict_restrict (g : M ⟶ L) (h : L ⟶ K) (F : FunctorFamily C D K) :
    (F.restrict h).restrict g = F.restrict (g ≫ h) :=
  FunctorFamily.ext (by simp only [restrict_map, MonoidalCategory.whiskerLeft_comp, Category.assoc])
    (by simp only [restrict_trans, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.comp_whiskerRight, Category.assoc])

/-- The composite of a family of V-functors out of `C` with a map `f` of spaces of objects, when `B`
is the V-∞-category `f^*C`. -/
@[simps]
def precomp (f : B.obj ⟶ C.obj) (hf : operatorsOnSpaceMap f ≫ C.toHom = B.toHom)
    (F : FunctorFamily C D K) : FunctorFamily B D K where
  map := f ▷ K ≫ F.map
  trans := (operatorsOnSpaceMap f ▷ K) ▷ Δ[1] ≫ F.trans
  trans_zero := by rw [ι₀_comp_assoc, F.trans_zero, whiskerRight_fst_assoc, hf]
  trans_one := by rw [ι₁_comp_assoc, F.trans_one, operatorsOnSpaceMap_operatorsOnFamily_assoc]
  trans_over := by
    rw [Category.assoc, F.trans_over, whiskerRight_fst_assoc, whiskerRight_fst_assoc]
    rfl

/-- The constant family at a V-functor. -/
@[simps]
def const (K : SSet.{u}) (F : C.Hom D) : FunctorFamily C D K where
  map := fst _ _ ≫ F.map
  trans := fst _ _ ▷ Δ[1] ≫ F.trans
  trans_zero := by rw [ι₀_comp_assoc, F.trans_zero]
  trans_one := by rw [ι₁_comp_assoc, F.trans_one, operatorsOnFamily_fst, Category.assoc]
  trans_over := by rw [Category.assoc, F.trans_over, whiskerRight_fst_assoc]

/-- The V-functor of a family at a point of the parameters. -/
@[simps]
def eval (k : K _⦋0⦌) (F : FunctorFamily C D K) : C.Hom D where
  map := lift (𝟙 _) (SSet.const k) ≫ F.map
  trans := lift (𝟙 _) (SSet.const k) ▷ Δ[1] ≫ F.trans
  trans_zero := by rw [ι₀_comp_assoc, F.trans_zero, lift_fst_assoc, Category.id_comp]
  trans_one := by
    rw [ι₁_comp_assoc, F.trans_one, lift_const_operatorsOnFamily_assoc]
  trans_over := by
    rw [Category.assoc, F.trans_over, whiskerRight_fst_assoc, lift_fst_assoc, Category.id_comp]

theorem eval_const (k : K _⦋0⦌) (F : C.Hom D) : (const K F).eval k = F :=
  vFunctor_ext (by rw [eval_map, const_map, lift_fst_assoc, Category.id_comp])
    (by rw [eval_trans, const_trans, ← MonoidalCategory.comp_whiskerRight_assoc, lift_fst,
      MonoidalCategory.id_whiskerRight, Category.id_comp])

theorem const_eval (F : FunctorFamily C D Δ[0]) (k : (Δ[0] : SSet.{u}) _⦋0⦌) :
    const Δ[0] (F.eval k) = F := by
  have h (X : SSet.{u}) : fst X Δ[0] ≫ lift (𝟙 X) (SSet.const k) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine FunctorFamily.ext ?_ ?_
  · rw [const_map, eval_map, ← Category.assoc, h, Category.id_comp]
  · rw [const_trans, eval_trans, ← MonoidalCategory.comp_whiskerRight_assoc, h,
      MonoidalCategory.id_whiskerRight, Category.id_comp]

end FunctorFamily

/-- The mapping space `Map(C, D)` of the ∞-category `Alg_cat(V)` of V-∞-categories: an `m`-simplex
is a family of V-functors from `C` to `D` parametrised by `Δ[m]`. Over a map `f` of spaces of
objects it is the space of transformations from `C` to `f^*D`.

See more: gepner-haugseng-enriched p.75 ; gepner-haugseng-enriched p.41 ; gepner-haugseng-enriched p.17
Convention: this is one mapping space of the ∞-category that the source defines, not this ∞-category itself; `ρ` is any map to `Δᵒᵖ`, where the source takes a monoidal ∞-category, and then this is a Kan complex. -/
def functorSpace (C D : CategoricalAlgebraOnSpace ρ) : SSet.{u} where
  obj m := FunctorFamily C D (SSet.stdSimplex.obj m.unop)
  map θ := ↾FunctorFamily.restrict (SSet.stdSimplex.map θ.unop)
  map_id m := ConcreteCategory.hom_ext _ _ fun F =>
    (congrArg (F.restrict ·) (SSet.stdSimplex.map_id m.unop)).trans F.restrict_id
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun F =>
    (congrArg (F.restrict ·) (SSet.stdSimplex.map_comp θ'.unop θ.unop)).trans
      (F.restrict_restrict _ _).symm

namespace functorSpace

/-- The points of the mapping space are the V-functors. -/
@[simps]
def pointEquiv (C D : CategoricalAlgebraOnSpace ρ) : (functorSpace C D) _⦋0⦌ ≃ C.Hom D where
  toFun F := FunctorFamily.eval (stdSimplex.obj₀Equiv.symm 0) F
  invFun F := FunctorFamily.const _ F
  left_inv F := FunctorFamily.const_eval F _
  right_inv F := FunctorFamily.eval_const _ F

/-- Restriction of V-functors along a map `f` of spaces of objects, from the V-functors out of `C`
to those out of `B`, when `B` is the V-∞-category `f^*C`. -/
def precomp (f : B.obj ⟶ C.obj) (hf : operatorsOnSpaceMap f ≫ C.toHom = B.toHom)
    (D : CategoricalAlgebraOnSpace ρ) : functorSpace C D ⟶ functorSpace B D where
  app _ := ↾FunctorFamily.precomp f hf
  naturality m m' θ := ConcreteCategory.hom_ext _ _ fun F => FunctorFamily.ext
    (by
      change f ▷ _ ≫ C.obj ◁ _ ≫ F.map = B.obj ◁ _ ≫ f ▷ _ ≫ F.map
      rw [whisker_exchange_assoc])
    (by
      change (operatorsOnSpaceMap f ▷ _) ▷ Δ[1] ≫ (operatorsOn C.obj ◁ _) ▷ Δ[1] ≫ F.trans =
        (operatorsOn B.obj ◁ _) ▷ Δ[1] ≫ (operatorsOnSpaceMap f ▷ _) ▷ Δ[1] ≫ F.trans
      rw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
        whisker_exchange])

theorem precomp_id (hf : operatorsOnSpaceMap (𝟙 C.obj) ≫ C.toHom = C.toHom)
    (D : CategoricalAlgebraOnSpace ρ) : precomp (𝟙 C.obj) hf D = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun F => FunctorFamily.ext
    (by
      change 𝟙 C.obj ▷ _ ≫ F.map = F.map
      rw [MonoidalCategory.id_whiskerRight, Category.id_comp])
    (by
      change (operatorsOnSpaceMap (𝟙 C.obj) ▷ _) ▷ Δ[1] ≫ F.trans = F.trans
      rw [operatorsOn_map_id, MonoidalCategory.id_whiskerRight,
        MonoidalCategory.id_whiskerRight, Category.id_comp]))

theorem precomp_comp {A : CategoricalAlgebraOnSpace ρ} (f : A.obj ⟶ B.obj) (g : B.obj ⟶ C.obj)
    (hf : operatorsOnSpaceMap f ≫ B.toHom = A.toHom)
    (hg : operatorsOnSpaceMap g ≫ C.toHom = B.toHom)
    (hfg : operatorsOnSpaceMap (f ≫ g) ≫ C.toHom = A.toHom) (D : CategoricalAlgebraOnSpace ρ) :
    precomp (f ≫ g) hfg D = precomp g hg D ≫ precomp f hf D :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun F => FunctorFamily.ext
    (by
      change (f ≫ g) ▷ _ ≫ F.map = f ▷ _ ≫ g ▷ _ ≫ F.map
      rw [MonoidalCategory.comp_whiskerRight, Category.assoc])
    (by
      change (operatorsOnSpaceMap (f ≫ g) ▷ _) ▷ Δ[1] ≫ F.trans =
        (operatorsOnSpaceMap f ▷ _) ▷ Δ[1] ≫ (operatorsOnSpaceMap g ▷ _) ▷ Δ[1] ≫ F.trans
      rw [operatorsOn_map_comp, MonoidalCategory.comp_whiskerRight,
        MonoidalCategory.comp_whiskerRight, Category.assoc]))

end functorSpace

end ComplementaryLemmas
