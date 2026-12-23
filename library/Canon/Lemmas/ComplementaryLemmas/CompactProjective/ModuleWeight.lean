import Canon.CategoryTheory.Enriched.CompactProjective.Cocontinuous
import Canon.CategoryTheory.Enriched.Representable
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Weighted colimits over modules

Over modules, a cocone with a weight `W` is a family of maps, linear in the elements of `W`, and it
is a colimit exactly if every such family factors through it in one way.
-/

universe u v

open CategoryTheory MonoidalCategory Opposite TensorProduct

namespace ComplementaryLemmas.CompactProjective

attribute [local instance] MonoidalClosed.enrichedCategorySelf

variable {k : Type u} [CommRing k] {D : Type u} [EnrichedCategory (ModuleCat.{u} k) D]
  {E : Type v} [EnrichedCategory (ModuleCat.{u} k) E]

/-- The composition of a category enriched in modules. -/
def comp {x y z : E} (f : x ⟶[ModuleCat.{u} k] y) (g : y ⟶[ModuleCat.{u} k] z) :
    x ⟶[ModuleCat.{u} k] z :=
  (eComp (ModuleCat.{u} k) x y z).hom (f ⊗ₜ g)

variable {W : EnrichedFunctor (ModuleCat.{u} k) Dᵒᵖ (ModuleCat.{u} k)}
  {F : EnrichedFunctor (ModuleCat.{u} k) D E}

variable (W) in
/-- The action of a map on the elements of a weight. -/
def act {d d' : D} (f : d ⟶[ModuleCat.{u} k] d') (w : W.obj (op d')) : W.obj (op d) :=
  ((W.map (op d') (op d)).hom f : W.obj (op d') ⟶ W.obj (op d)).hom w

/-- A family of maps that is linear and natural in the elements of a weight. -/
structure IsNatural {n : E} (φ : ∀ d : D, W.obj (op d) →ₗ[k] (F.obj d ⟶[ModuleCat.{u} k] n)) :
    Prop where
  act (d d' : D) (f : d ⟶[ModuleCat.{u} k] d') (w : W.obj (op d')) :
    φ d (act W f w) = comp ((F.map d d').hom f) (φ d' w)

/-- The maps of a cocone are natural. -/
theorem isNatural_ι (c : Enriched.WeightedCocone W F) :
    IsNatural (W := W) (F := F) fun d => (c.ι d).hom :=
  ⟨fun d d' f w => ConcreteCategory.congr_hom (c.naturality d d') (f ⊗ₜ w)⟩

theorem comp_add {x y z : E} (f : x ⟶[ModuleCat.{u} k] y) (g g' : y ⟶[ModuleCat.{u} k] z) :
    comp f (g + g') = comp f g + comp f g' := by
  rw [comp, tmul_add, map_add]
  rfl

theorem comp_smul {x y z : E} (f : x ⟶[ModuleCat.{u} k] y) (r : k)
    (g : y ⟶[ModuleCat.{u} k] z) : comp f (r • g) = r • comp f g := by
  rw [comp, tmul_smul, map_smul]
  rfl

theorem add_comp {x y z : E} (f f' : x ⟶[ModuleCat.{u} k] y) (g : y ⟶[ModuleCat.{u} k] z) :
    comp (f + f') g = comp f g + comp f' g := by
  rw [comp, add_tmul, map_add]
  rfl

theorem smul_comp {x y z : E} (r : k) (f : x ⟶[ModuleCat.{u} k] y)
    (g : y ⟶[ModuleCat.{u} k] z) : comp (r • f) g = r • comp f g := by
  rw [comp, ← smul_tmul', map_smul]
  rfl

theorem act_add {d d' : D} (f f' : d ⟶[ModuleCat.{u} k] d') (w : W.obj (op d')) :
    act W (f + f') w = act W f w + act W f' w :=
  congrArg (fun g : W.obj (op d') ⟶ W.obj (op d) => g.hom w)
    (map_add (W.map (op d') (op d)).hom f f')

theorem act_smul {d d' : D} (r : k) (f : d ⟶[ModuleCat.{u} k] d') (w : W.obj (op d')) :
    act W (r • f) w = r • act W f w :=
  congrArg (fun g : W.obj (op d') ⟶ W.obj (op d) => g.hom w)
    (map_smul (W.map (op d') (op d)).hom r f)

/-- A cocone with a weight over modules is a colimit exactly if every family of maps that is linear
and natural in the elements of the weight factors through it in one way. -/
theorem isColimit_iff (c : Enriched.WeightedCocone W F) : c.IsColimit ↔ ∀ (n : E)
    (φ : ∀ d : D, W.obj (op d) →ₗ[k] (F.obj d ⟶[ModuleCat.{u} k] n)), IsNatural (W := W) φ →
      ∃! g : c.pt ⟶[ModuleCat.{u} k] n, ∀ d w, comp ((c.ι d).hom w) g = φ d w := by
  constructor
  · intro h n φ hφ
    obtain ⟨g, hg, hu⟩ := h (ModuleCat.of k k) n
      (fun d => ModuleCat.ofHom (φ d ∘ₗ TensorProduct.rid k (W.obj (op d)))) fun d d' => by
        refine ModuleCat.MonoidalCategory.tensor_ext₃ fun f w r => ?_
        exact (congrArg (φ d) (map_smul (W.map (op d') (op d) f : W.obj _ ⟶ W.obj _).hom r
          w).symm).trans (hφ.act d d' f (r • w))
    refine ⟨g.hom (1 : k), fun d w => ?_, fun g' hg' => ?_⟩
    · exact (ConcreteCategory.congr_hom (hg d) (w ⊗ₜ (1 : k))).trans
        (congrArg (φ d) (one_smul k w))
    · refine Eq.trans (one_smul k g').symm (ConcreteCategory.congr_hom (hu (ModuleCat.ofHom
        (LinearMap.toSpanSingleton k _ g')) fun d => ?_) (1 : k))
      refine ModuleCat.MonoidalCategory.tensor_ext fun w r => ?_
      exact (comp_smul _ r g').trans ((congrArg (r • ·) (hg' d w)).trans (map_smul (φ d) r w).symm)
  · intro h A n ν hν
    let φ (a : A) (d : D) : W.obj (op d) →ₗ[k] (F.obj d ⟶[ModuleCat.{u} k] n) :=
      (ν d).hom ∘ₗ (TensorProduct.mk k (W.obj (op d)) A).flip a
    have hφ (a : A) : IsNatural (W := W) (φ a) :=
      ⟨fun d d' f w => ConcreteCategory.congr_hom (hν d d') (f ⊗ₜ (w ⊗ₜ a))⟩
    choose g hg hu using fun a => h n (φ a) (hφ a)
    refine ⟨ModuleCat.ofHom
      { toFun := g
        map_add' := fun a b => (hu (a + b) _ fun d w => ?_).symm
        map_smul' := fun r a => (hu (r • a) _ fun d w => ?_).symm }, fun d => ?_, fun g' hg' => ?_⟩
    · refine (comp_add _ (g a) (g b)).trans ((congrArg₂ (· + ·) (hg a d w) (hg b d w)).trans ?_)
      exact (map_add (ν d).hom _ _).symm.trans (congrArg (ν d).hom (tmul_add w a b).symm)
    · refine (comp_smul _ r (g a)).trans ((congrArg (r • ·) (hg a d w)).trans ?_)
      exact (map_smul (ν d).hom _ _).symm.trans (congrArg (ν d).hom (tmul_smul r w a).symm)
    · exact ModuleCat.MonoidalCategory.tensor_ext fun w a => hg a d w
    · refine ModuleCat.hom_ext (LinearMap.ext fun a => hu a _ fun d w => ?_)
      exact ConcreteCategory.congr_hom (hg' d) (w ⊗ₜ a)

end ComplementaryLemmas.CompactProjective
