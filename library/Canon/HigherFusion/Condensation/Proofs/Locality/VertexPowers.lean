import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Exponential
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom

/-!
# Powers over the vertices of the first index

A diagram over a simplicial index and the multi-indices after it restricts to the diagram of its
levels at the vertex `[0]`. The restriction has a left adjoint, constant in the first index, and a
right adjoint, the powers over the vertices. Into an injectively fibrant diagram the unit of the
second adjunction is an injective fibration: a degenerate simplex is determined by its vertex.

## Main definitions

* `HigherFusion.Condensation.vertexRestriction`, `HigherFusion.Condensation.vertexPower`,
  `HigherFusion.Condensation.vertexPowerAdjunction`.

## Main results

* `HigherFusion.Condensation.isInjectiveFibration_vertexPower_unit`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra

universe u

namespace HigherFusion.Condensation

open Canon

variable (m : ℕ)

/-- A simplicial index and the multi-index of the directions after it. -/
abbrev SplitIndex : Type := SimplexCategoryᵒᵖ × (Fin m → SimplexCategory)ᵒᵖ

/-- The multi-indices at the vertex of the first index. -/
abbrev atVertex : (Fin m → SimplexCategory)ᵒᵖ ⥤ SplitIndex m :=
  Prod.sectR (op ⦋0⦌) _

/-- The restriction to the levels at the vertex. -/
abbrev vertexRestriction :
    (SplitIndex m ⥤ SSet.{u}) ⥤ (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj (atVertex m)

variable {m}

/-- The powers of a diagram over the vertices of the first index. -/
def vertexPowerObj (G : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) : SplitIndex m ⥤ SSet.{u} where
  obj p :=
    { obj := fun q => Fin (p.1.unop.len + 1) → (G.obj p.2).obj q
      map := fun θ => ↾fun f i => (G.obj p.2).map θ (f i)
      map_id := fun q => by
        ext f i
        exact (G.obj p.2).map_id_apply q (f i)
      map_comp := fun θ θ' => by
        ext f i
        exact (G.obj p.2).map_comp_apply θ θ' (f i) }
  map φ :=
    { app := fun q => ↾fun f i => (G.map φ.2).app q (f (φ.1.unop.toOrderHom i))
      naturality := fun q q' θ => by
        ext f i
        exact NatTrans.naturality_apply (G.map φ.2) θ (f _) }
  map_id p := by
    ext q f i
    exact congrArg (fun t => t.app q (f i)) (G.map_id p.2)
  map_comp φ ψ := by
    ext q f i
    exact congrArg (fun t : G.obj _ ⟶ G.obj _ =>
      t.app q (f (φ.1.unop.toOrderHom (ψ.1.unop.toOrderHom i)))) (G.map_comp φ.2 ψ.2)

/-- The powers over the vertices, as a functor. -/
def vertexPower (m : ℕ) :
    ((Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) ⥤ SplitIndex m ⥤ SSet.{u} where
  obj := vertexPowerObj
  map g :=
    { app := fun p =>
        { app := fun q => ↾fun f i => (g.app p.2).app q (f i)
          naturality := fun q q' θ => by
            ext f
            refine funext fun i => ?_
            exact NatTrans.naturality_apply (g.app p.2) θ (f i) }
      naturality := fun p p' φ => by
        ext q f
        refine funext fun i => ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality φ.2) q) (f _) }

/-- The unit: the vertices of a simplex. -/
def vertexPowerUnit (X : SplitIndex m ⥤ SSet.{u}) :
    X ⟶ (vertexPower m).obj ((vertexRestriction m).obj X) where
  app p :=
    { app := fun q => ↾fun x i =>
        (X.map (Prod.mkHom (SimplexCategory.const ⦋0⦌ p.1.unop i).op (𝟙 p.2))).app q x
      naturality := fun q q' θ => by
        ext x
        refine funext fun i => ?_
        exact NatTrans.naturality_apply (X.map _) θ x }
  naturality p p' φ := by
    ext q x
    refine funext fun i => ?_
    change (X.map φ ≫ X.map (Prod.mkHom (SimplexCategory.const ⦋0⦌ p'.1.unop i).op (𝟙 p'.2))).app
        q x = (X.map (Prod.mkHom (SimplexCategory.const ⦋0⦌ p.1.unop
          (φ.1.unop.toOrderHom i)).op (𝟙 p.2)) ≫ X.map ((atVertex m).map φ.2)).app q x
    rw [← X.map_comp]
    refine Eq.trans ?_ (congrArg (fun t : X.obj p ⟶ X.obj ((atVertex m).obj p'.2) => t.app q x)
      (X.map_comp (X := p) (Y := (atVertex m).obj p.2) (Z := (atVertex m).obj p'.2) _ _))
    refine congrArg (fun t => (X.map t).app q x) (Prod.ext ?_ ?_)
    · exact Quiver.Hom.unop_inj (((Category.id_comp _).trans
        (SimplexCategory.eq_const_of_zero _).symm).symm.trans (by ext j : 3; rfl))
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The counit: the only vertex of the vertex. -/
def vertexPowerCounit (G : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    (vertexRestriction m).obj ((vertexPower m).obj G) ⟶ G where
  app _ :=
    { app := fun _ => ↾fun f => f (0 : Fin 1)
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- Restriction to the vertex is left adjoint to the powers over the vertices. -/
def vertexPowerAdjunction (m : ℕ) :
    vertexRestriction.{u} m ⊣ vertexPower.{u} m where
  unit :=
    { app := vertexPowerUnit
      naturality := fun X Y f => by
        ext p q x
        refine funext fun i => ?_
        exact congrArg (fun t => t.app q x)
          (f.naturality (Prod.mkHom (SimplexCategory.const ⦋0⦌ p.1.unop i).op (𝟙 p.2))).symm }
  counit :=
    { app := vertexPowerCounit
      naturality := fun _ _ _ => rfl }
  left_triangle_components X := by
    ext k q x
    refine Eq.trans (congrArg (fun t => (X.map t).app q x) ?_)
      (congrArg (fun t => t.app q x) (X.map_id ((atVertex m).obj k)))
    exact Prod.ext (congrArg Quiver.Hom.op (SimplexCategory.const_eq_id)) rfl
  right_triangle_components G := by
    ext p q f
    refine funext fun i => ?_
    change ((G.map (𝟙 p.2)).app q (f (i : Fin (p.1.unop.len + 1)))) = f i
    rw [G.map_id]
    rfl

/-- There is one map to the vertex. -/
theorem toVertex_ext {a : SimplexCategory} {f g : a ⟶ ⦋0⦌} : f = g := by
  ext j : 3
  exact Subsingleton.elim (α := Fin 1) _ _

/-- A diagram constant in the first index, generated by its levels at the vertex. -/
abbrev constFirst (m : ℕ) :
    ((Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) ⥤ SplitIndex m ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.snd _ _)

/-- The degeneracies out of the levels at the vertex. -/
def constFirstCounit (X : SplitIndex m ⥤ SSet.{u}) :
    (constFirst m).obj ((vertexRestriction m).obj X) ⟶ X where
  app p := X.map (Prod.mkHom (p.1.unop.const ⦋0⦌ 0).op (𝟙 p.2))
  naturality p p' φ := by
    refine (X.map_comp _ _).symm.trans (Eq.trans (congrArg X.map (Prod.ext ?_ ?_)) (X.map_comp _ _))
    · exact Quiver.Hom.unop_inj toVertex_ext
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The degeneracies are natural in the diagram. -/
theorem constFirstCounit_naturality {X Y : SplitIndex m ⥤ SSet.{u}} (f : X ⟶ Y) :
    (constFirst m).map ((vertexRestriction m).map f) ≫ constFirstCounit Y =
      constFirstCounit X ≫ f := by
  ext p : 2
  exact (f.naturality _).symm

/-- At the vertex the degeneracies are identities. -/
theorem constFirstCounit_atVertex (X : SplitIndex m ⥤ SSet.{u})
    (k : (Fin m → SimplexCategory)ᵒᵖ) :
    (constFirstCounit X).app ((atVertex m).obj k) = 𝟙 (X.obj ((atVertex m).obj k)) :=
  have h : Prod.mkHom (((atVertex m).obj k).1.unop.const ⦋0⦌ 0).op (𝟙 ((atVertex m).obj k).2) =
      𝟙 ((atVertex m).obj k) := Prod.ext (Quiver.Hom.unop_inj toVertex_ext) rfl
  (congrArg X.map h).trans (X.map_id _)

/-- A degenerate simplex is determined by any of its vertices. -/
theorem constFirstCounit_comp_vertex (X : SplitIndex m ⥤ SSet.{u}) (p : SplitIndex m)
    (i : Fin (p.1.unop.len + 1)) :
    (constFirstCounit X).app p ≫
      X.map (Prod.mkHom (SimplexCategory.const ⦋0⦌ p.1.unop i).op (𝟙 p.2)) = 𝟙 _ := by
  refine (X.map_comp _ _).symm.trans ((congrArg X.map ?_).trans (X.map_id ((atVertex m).obj p.2)))
  exact Prod.ext (Quiver.Hom.unop_inj toVertex_ext) (Category.comp_id _)

/-- The degeneracies form a monomorphism. -/
instance mono_constFirstCounit (X : SplitIndex m ⥤ SSet.{u}) : Mono (constFirstCounit X) :=
  have : ∀ p, Mono ((constFirstCounit X).app p) := fun p =>
    (⟨⟨_, constFirstCounit_comp_vertex X p 0⟩⟩ : IsSplitMono _).exists_splitMono.elim
      fun s => s.mono
  NatTrans.mono_of_mono_app _

/-- In a simplicial set over a split index, a diagram and the degeneracies of a larger one meet
in the degeneracies of the diagram. -/
theorem exists_constFirst_preimage {X Y : SplitIndex m ⥤ SSet.{u}} (i : X ⟶ Y) [Mono i]
    (p : SplitIndex m) (q : SimplexCategoryᵒᵖ) (x : (X.obj p).obj q)
    (y : (Y.obj ((atVertex m).obj p.2)).obj q)
    (h : (i.app p).app q x = ((constFirstCounit Y).app p).app q y) :
    ∃ w : (X.obj ((atVertex m).obj p.2)).obj q,
      ((constFirstCounit X).app p).app q w = x ∧ (i.app _).app q w = y := by
  let v := Prod.mkHom (SimplexCategory.const ⦋0⦌ p.1.unop 0).op (𝟙 p.2)
  have hy : (i.app _).app q ((X.map v).app q x) = y := by
    refine (congrArg (fun t => t.app q x) (i.naturality v)).trans ?_
    refine (congrArg ((Y.map v).app q) h).trans ?_
    exact congrArg (fun t => t.app q y) (constFirstCounit_comp_vertex Y p 0)
  refine ⟨(X.map v).app q x, ?_, hy⟩
  refine (mono_iff_injective ((i.app p).app q)).1 inferInstance ?_
  refine Eq.trans (congrArg (fun t => t.app q ((X.map v).app q x))
    (NatTrans.congr_app (constFirstCounit_naturality i) p).symm) ?_
  exact (congrArg (((constFirstCounit Y).app p).app q) hy).trans h.symm

/-- Into an injectively fibrant diagram the vertices form an injective fibration. -/
theorem isInjectiveFibration_vertexPower_unit {D : SplitIndex m ⥤ SSet.{u}}
    (hD : IsInjectivelyFibrant D) :
    IsInjectiveFibration ((vertexPowerAdjunction m).unit.app D) := by
  intro A B i hi hw
  refine ⟨fun {u v} sq => ?_⟩
  let adj := vertexPowerAdjunction.{u} m
  let v₀ := (adj.homEquiv B _).symm v
  have h₀ : (vertexRestriction m).map i ≫ v₀ = (vertexRestriction m).map u := by
    change (vertexRestriction m).map i ≫ (adj.homEquiv B _).symm v = _
    rw [← adj.homEquiv_naturality_left_symm, ← sq.w]
    refine (adj.homEquiv_naturality_left_symm _ _).trans ?_
    refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
    rw [Adjunction.homEquiv_symm_apply]
    exact adj.left_triangle_components D
  let a := (constFirst m).map ((vertexRestriction m).map i)
  let Q := pushout (constFirstCounit A) a
  let e : Q ⟶ B := pushout.desc i (constFirstCounit B) (constFirstCounit_naturality i).symm
  let f : Q ⟶ D := pushout.desc u ((constFirst m).map v₀ ≫ constFirstCounit D) (by
    rw [← Category.assoc, ← Functor.map_comp, h₀]
    exact (constFirstCounit_naturality u).symm)
  have hsq : ∀ p, IsPushout ((constFirstCounit A).app p) (a.app p)
      ((pushout.inl (constFirstCounit A) a).app p) ((pushout.inr (constFirstCounit A) a).app p) :=
    fun p => (IsPushout.of_hasPushout (constFirstCounit A) a).map ((evaluation _ SSet.{u}).obj p)
  have hl : ∀ p, (pushout.inl (constFirstCounit A) a).app p ≫ e.app p = i.app p := fun p => by
    rw [← NatTrans.comp_app, pushout.inl_desc]
  have hr : ∀ p, (pushout.inr (constFirstCounit A) a).app p ≫ e.app p =
      (constFirstCounit B).app p := fun p => by
    rw [← NatTrans.comp_app, pushout.inr_desc]
  have : ∀ p, Mono (e.app p) := fun p => by
    have : ∀ q, Mono ((e.app p).app q) := fun q => by
      refine Types.mono_of_isPushout_of_isPullback
        ((hsq p).map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj q))
        (r' := (i.app p).app q) (b' := ((constFirstCounit B).app p).app q) ?_
        (congrArg (fun t => t.app q) (hl p)) (congrArg (fun t => t.app q) (hr p)) ?_
      · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
        · exact congrArg (fun t => t.app q)
            (NatTrans.congr_app (constFirstCounit_naturality i) p).symm
        · intro x y h
          exact (mono_iff_injective (((constFirstCounit A).app p).app q)).1 inferInstance h.1
        · intro x y h
          obtain ⟨w, hw₁, hw₂⟩ := exists_constFirst_preimage i p q x y h
          exact ⟨w, hw₁, hw₂⟩
      · intro x y _ _ h
        exact (mono_iff_injective (((constFirstCounit B).app p).app q)).1 inferInstance h
    exact NatTrans.mono_of_mono_app _
  have hwe : IsLevelwiseWeakEquivalence e := fun p => by
    have : Mono (a.app p) := inferInstanceAs (Mono (i.app _))
    have h₁ : IsWeakEquivalence ((pushout.inl (constFirstCounit A) a).app p) :=
      IsWeakEquivalence.of_isPushout (hsq p) (hw _)
    refine (IsWeakEquivalence.comp_iff_right h₁).1 ?_
    rw [hl]
    exact hw p
  obtain ⟨w, hw'⟩ := hD e (NatTrans.mono_of_mono_app _) hwe f
  refine CommSq.HasLift.mk' ⟨w, ?_, (adj.homEquiv B _).symm.injective ?_⟩
  · have := pushout.inl _ _ ≫= hw'
    rwa [pushout.inl_desc_assoc, pushout.inl_desc] at this
  · have h := congrArg ((vertexRestriction m).map) (pushout.inr _ _ ≫= hw')
    rw [pushout.inr_desc_assoc, pushout.inr_desc] at h
    rw [adj.homEquiv_naturality_left_symm, Adjunction.homEquiv_symm_apply]
    refine (congrArg (_ ≫ ·) (adj.left_triangle_components D)).trans ?_
    refine (Category.comp_id _).trans (Eq.trans ?_ (h.trans ?_))
    · ext k : 2
      refine (Category.id_comp _).symm.trans ?_
      exact congrArg (· ≫ w.app ((atVertex m).obj k)) (constFirstCounit_atVertex B k).symm
    · ext k : 2
      refine (congrArg (((constFirst m).map v₀).app ((atVertex m).obj k) ≫ ·)
        (constFirstCounit_atVertex D k)).trans ?_
      exact Category.comp_id _

end HigherFusion.Condensation
