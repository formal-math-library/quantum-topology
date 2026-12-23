import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointwiseCore
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.CocartesianEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Quasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Sections of a diagram over presheaves of sets

For a diagram `G` of simplicial sets and a diagram `X` of sets on `I`, the functors over the base
from the relative nerve of `X`, read as a diagram of discrete simplicial sets, to that of `G`
which preserve coCartesian edges are the sections of `G` over `X`.  A map into a space of such
functors is a map out of a product with the relative nerve; so for a diagram of quasicategories
the space is a quasicategory, in which an edge is an equivalence as soon as all its values are.

## Main results

* `Canon.RelativeNerve.exists_ofFamily`: maps into a space of functors over the base.
* `Canon.RelativeNerve.quasicategory_functorSpace`
* `Canon.RelativeNerve.isEquivalenceEdge_functorSpace`
* `Canon.sections`: the sections, as a functor of the diagram of sets.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.RelativeNerve

variable {I : Type} [SmallCategory I] {F F' G : I ⥤ SSet.{u}} {B B' : SSet.{u}}

/-- The vertex of the standard point. -/
abbrev idSimplex (l : SimplexCategoryᵒᵖ) :
    (SSet.stdSimplex.{u}.obj l.unop).obj l :=
  SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)

/-- The map out of a product given by a map into a space of functors over the base. -/
def familyHom (f : B ⟶ functorSpace F G) : relativeNerve F ⊗ B ⟶ relativeNerve G where
  app l := ↾fun x ↦ (f.app l x.2).hom.app l (x.1, idSimplex l)
  naturality l l' g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    have h : (f.app l' (B.map g x.2)).hom =
        relativeNerve F ◁ SSet.stdSimplex.map g.unop ≫ (f.app l x.2).hom :=
      congrArg FunctorSimplex.hom (NatTrans.naturality_apply f g x.2)
    refine Eq.trans ?_ (NatTrans.naturality_apply (f.app l x.2).hom g
      ((x.1, idSimplex l) : (relativeNerve F ⊗ SSet.stdSimplex.obj l.unop).obj l))
    show (f.app l' (B.map g x.2)).hom.app l' ((relativeNerve F).map g x.1, idSimplex l') = _
    rw [h]
    refine congrArg ((f.app l x.2).hom.app l') (Prod.ext rfl ?_)
    exact SSet.stdSimplex.objEquiv.injective (by
      ext i
      rfl)

theorem base_familyHom (f : B ⟶ functorSpace F G) (l : SimplexCategoryᵒᵖ)
    (x : (relativeNerve F ⊗ B).obj l) : ((familyHom f).app l x).base = x.1.base :=
  (f.app l x.2).base_eq l _

theorem familyHom_comp (g : B' ⟶ B) (f : B ⟶ functorSpace F G) :
    familyHom (g ≫ f) = relativeNerve F ◁ g ≫ familyHom f :=
  rfl

theorem familyHom_comp_precomp (α : F' ⟶ F) (f : B ⟶ functorSpace F G) :
    familyHom (f ≫ precomp α) = mapNat α ▷ B ≫ familyHom f :=
  rfl

theorem familyHom_yonedaEquiv_symm {m : SimplexCategory} (Φ : (functorSpace F G).obj (op m)) :
    familyHom (SSet.yonedaEquiv.symm Φ) = Φ.hom := by
  refine SSet.hom_ext fun l ↦ ?_
  ext x
  show (Φ.hom.app l) (x.1, _) = _
  refine congrArg (Φ.hom.app l) (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective ?_))
  ext i
  rfl

theorem cocartesian_familyHom (f : B ⟶ functorSpace F G) (b : B _⦋0⦌)
    {e : (relativeNerve F) _⦋1⦌} (he : IsCocartesianEdge e) :
    IsCocartesianEdge ((familyHom f).app _ (e, B.σ 0 b)) := by
  have h := (f.app _ b).cocartesian (idSimplex _) e he
  refine Eq.mp (congrArg IsCocartesianEdge ?_) h
  show _ = (f.app _ (B.σ 0 b)).hom.app _ (e, idSimplex _)
  rw [show f.app _ (B.σ 0 b) = (functorSpace F G).σ 0 (f.app _ b) from
    NatTrans.naturality_apply f _ b]
  refine congrArg ((f.app _ b).hom.app _) (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective ?_))
  exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The map into a space of functors given by a map out of a product. -/
def ofFamily (Φ : relativeNerve F ⊗ B ⟶ relativeNerve G)
    (hb : ∀ l x, (Φ.app l x).base = x.1.base)
    (hc : ∀ (b : B _⦋0⦌) (e : (relativeNerve F) _⦋1⦌), IsCocartesianEdge e →
      IsCocartesianEdge (Φ.app _ (e, B.σ 0 b))) : B ⟶ functorSpace F G where
  app m := ↾fun b ↦
    { hom := relativeNerve F ◁ SSet.yonedaEquiv.symm b ≫ Φ
      base_eq := fun l x ↦ hb l _
      cocartesian := fun v e he ↦ by
        exact Eq.mpr (congrArg (fun t ↦ IsCocartesianEdge (Φ.app _ (e, t)))
          (NatTrans.naturality_apply (SSet.yonedaEquiv.symm b) (SimplexCategory.σ 0).op v))
          (hc _ e he) }
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun b ↦ FunctorSimplex.ext (by
    show relativeNerve F ◁ SSet.yonedaEquiv.symm (B.map g b) ≫ Φ =
      relativeNerve F ◁ SSet.stdSimplex.map g.unop ≫
        (relativeNerve F ◁ SSet.yonedaEquiv.symm b ≫ Φ)
    rw [← whiskerLeft_comp_assoc, SSet.yonedaEquiv_symm_naturality_left g.unop b]
    rfl)

theorem familyHom_ofFamily (Φ : relativeNerve F ⊗ B ⟶ relativeNerve G) (hb) (hc) :
    familyHom (ofFamily Φ hb hc) = Φ := by
  refine SSet.hom_ext fun l ↦ ?_
  ext x
  refine congrArg (Φ.app l) (Prod.ext rfl ?_)
  show (SSet.yonedaEquiv.symm x.2).app l (idSimplex l) = x.2
  exact B.map_id_apply l x.2

/-- A map into a space of functors is determined by its map out of the product. -/
theorem familyHom_injective {f g : B ⟶ functorSpace F G} (h : familyHom f = familyHom g) :
    f = g := by
  refine SSet.hom_ext fun ⟨l⟩ ↦ ?_
  ext b
  have e : ∀ k : B ⟶ functorSpace F G, (k.app (op l) b).hom =
      relativeNerve F ◁ SSet.yonedaEquiv.symm b ≫ familyHom k := fun k ↦
    (familyHom_yonedaEquiv_symm (k.app (op l) b)).symm.trans
      ((congrArg familyHom (SSet.yonedaEquiv_symm_comp b k).symm).trans (familyHom_comp _ _))
  exact FunctorSimplex.ext ((e f).trans (h ▸ (e g).symm))

/-- A map out of a product over the base with coCartesian values at vertices is that of a map
into a space of functors. -/
theorem exists_ofFamily (Φ : relativeNerve F ⊗ B ⟶ relativeNerve G)
    (hb : Φ ≫ toBase G = fst _ _ ≫ toBase F)
    (hc : ∀ (b : B _⦋0⦌) (e : (relativeNerve F) _⦋1⦌), IsCocartesianEdge e →
      IsCocartesianEdge (Φ.app _ (e, B.σ 0 b))) :
    ∃ f : B ⟶ functorSpace F G, familyHom f = Φ :=
  ⟨ofFamily Φ (fun l x ↦ (toBase_eq_iff _ _).1
    (ConcreteCategory.congr_hom (NatTrans.congr_app hb l) x)) hc, familyHom_ofFamily _ _ _⟩

theorem familyHom_toBase (f : B ⟶ functorSpace F G) :
    familyHom f ≫ toBase G = fst _ _ ≫ toBase F := by
  refine SSet.hom_ext fun l ↦ ?_
  ext x
  exact (toBase_eq_iff _ _).2 (base_familyHom f l x)

variable (hG : ∀ c, SSet.Quasicategory (G.obj c))

include hG

/-- The functors over the base into the relative nerve of a diagram of quasicategories form a
quasicategory. -/
theorem quasicategory_functorSpace : SSet.Quasicategory (functorSpace F G) := by
  refine ⟨fun n i σ₀ h0 hn ↦ ?_⟩
  have := innerFibration_toBase G hG
  let Λ : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, i]
  have hΛ : SSet.innerAnodyneExtensions Λ.ι := fun _ _ p hp ↦
    hp _ (SSet.horn_ι_mem_innerHornInclusions h0 hn)
  have sq : CommSq (familyHom σ₀) (relativeNerve F ◁ Λ.ι) (toBase G)
      (fst _ _ ≫ toBase F) := ⟨by rw [familyHom_toBase]; rfl⟩
  have := (SSet.innerAnodyneExtensions.whiskerLeft hΛ (relativeNerve F))
    (toBase G) (SSet.mem_innerFibrations _)
  have hv : ∀ v : (Δ[n + 2] : SSet.{u}) _⦋0⦌, v ∈ Λ.obj _ := fun v ↦ by
    rw [SSet.horn_obj_zero]
    trivial
  obtain ⟨f, hf⟩ := exists_ofFamily sq.lift sq.fac_right fun b e he ↦ by
    have h := cocartesian_familyHom σ₀ ⟨b, hv b⟩ he
    rw [← sq.fac_left] at h
    exact h
  refine ⟨f, familyHom_injective ?_⟩
  rw [familyHom_comp, hf, sq.fac_left]

omit hG in
/-- The cylinder traced by an edge of functors. -/
abbrev edgeCylinder (e : (functorSpace F G) _⦋1⦌) :
    (Δ[1] : SSet.{u}) ⊗ relativeNerve F ⟶ relativeNerve G :=
  lift (snd _ _) (fst _ _) ≫ e.hom

/-- The degenerate edge of the interval, as a map. -/
abbrev collapseInterval : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.σ 0 ≫ SimplexCategory.δ 1

/-- An edge of functors with pointwise invertible values is the first side of a triangle over the
base whose long side is degenerate and whose last side has invertible values. -/
theorem exists_family_inverse (e : (functorSpace F G) _⦋1⦌)
    (he : SSet.IsPointwiseInvertible (edgeCylinder e)) :
    ∃ K : relativeNerve F ⊗ (Δ[2] : SSet.{u}) ⟶ relativeNerve G,
      K ≫ toBase G = fst _ _ ≫ toBase F ∧
      relativeNerve F ◁ SSet.stdSimplex.map (SimplexCategory.δ 2) ≫ K = e.hom ∧
      relativeNerve F ◁ SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ K =
        relativeNerve F ◁ SSet.stdSimplex.map collapseInterval ≫ e.hom ∧
      SSet.IsPointwiseInvertible (SSet.inverseSide K) := by
  have := innerFibration_toBase G hG
  have := quasicategory_points.{u} (I := I)
  have := quasicategory_relativeNerve G hG
  obtain ⟨K, hK, hKb, hr⟩ := he.exists_inverse_lift
    (SSet.hasEquivalenceHornLifts (F := toBase G)) (fst _ _ ≫ toBase F) (by
      refine SSet.hom_ext fun m ↦ ?_
      ext z
      exact (toBase_eq_iff _ _).2 (e.base_eq _ _))
  have hface : ∀ (i : Fin 3) (φ : ⦋1⦌ ⟶ ⦋1⦌), i ≠ 0 →
      (∀ j : Fin 2, (φ.toOrderHom j : ℕ) =
        if ((SimplexCategory.δ i).toOrderHom j : ℕ) = 1 then 1 else 0) →
      relativeNerve F ◁ SSet.stdSimplex.map (SimplexCategory.δ i) ≫ K =
        relativeNerve F ◁ SSet.stdSimplex.map φ ≫ e.hom := fun i φ hi hφ ↦ by
    refine SSet.hom_ext fun m ↦ ?_
    ext ⟨k, t⟩
    let z : ((⊥ : (relativeNerve F).Subcomplex).unionProd
        (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex) : SSet.{u}).obj m :=
      ⟨(k, (SSet.stdSimplex.map (SimplexCategory.δ i)).app m t), Or.inl ⟨trivial,
        SSet.mem_horn_of_missing _ i hi fun _ ↦ Fin.succAbove_ne i _⟩⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hK m) z).trans ?_
    refine congrArg (e.hom.app m) (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective ?_))
    ext j
    refine Eq.trans ?_ (hφ _).symm
    exact apply_ite Fin.val _ _ _
  refine ⟨K, hKb, ?_, hface 1 collapseInterval (by decide) (by decide), hr⟩
  rw [hface 2 (𝟙 _) (by decide) (by decide)]
  erw [SSet.stdSimplex.map_id]
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- An edge of functors with pointwise invertible values has a right inverse with such values. -/
theorem exists_triangle_functorSpace (e : (functorSpace F G) _⦋1⦌)
    (he : SSet.IsPointwiseInvertible (edgeCylinder e)) :
    ∃ t : (functorSpace F G) _⦋2⦌, (functorSpace F G).δ 2 t = e ∧
      (functorSpace F G).δ 1 t = (functorSpace F G).σ 0 ((functorSpace F G).δ 1 e) ∧
        SSet.IsPointwiseInvertible (edgeCylinder ((functorSpace F G).δ 0 t)) := by
  obtain ⟨K, hKb, h₂, h₁, hr⟩ := exists_family_inverse hG e he
  obtain ⟨f, hf⟩ := exists_ofFamily K hKb fun v a ha ↦ by
    have key : ∀ (i : Fin 3) (φ : ⦋1⦌ ⟶ ⦋1⦌),
        relativeNerve F ◁ SSet.stdSimplex.map (SimplexCategory.δ i) ≫ K =
          relativeNerve F ◁ SSet.stdSimplex.map φ ≫ e.hom →
        ∀ w, IsCocartesianEdge (K.app _ (a, (Δ[2] : SSet.{u}).σ 0
          ((SSet.stdSimplex.map (SimplexCategory.δ i)).app _ w))) := fun i φ h w ↦ by
      refine Eq.mp (congrArg IsCocartesianEdge ?_)
        (e.cocartesian ((SSet.stdSimplex.map φ).app _ w) a ha)
      refine Eq.trans ?_ (congrArg (K.app _) (Prod.ext rfl
        (NatTrans.naturality_apply (SSet.stdSimplex.map (SimplexCategory.δ i)) _ w)))
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app h _)
        ((a, (Δ[1] : SSet.{u}).σ 0 w) :
          (relativeNerve F ⊗ (Δ[1] : SSet.{u})).obj (op ⦋1⦌))).symm
      exact congrArg (e.hom.app _) (Prod.ext rfl
        (NatTrans.naturality_apply (SSet.stdSimplex.map φ) _ w).symm)
    have key₂ := key 2 (𝟙 _) (h₂.trans (by
      erw [SSet.stdSimplex.map_id]
      rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]))
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
    have e₂ : ∀ k : Fin 2, (SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3))).app _
        (SSet.stdSimplex.obj₀Equiv.symm k) = SSet.stdSimplex.obj₀Equiv.symm k.castSucc := by
      intro k
      refine SSet.stdSimplex.ext _ _ fun l ↦ ?_
      fin_cases k <;> rfl
    fin_cases j
    · exact (e₂ 0) ▸ key₂ _
    · exact (e₂ 1) ▸ key₂ _
    · have e₁ : (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3))).app _
          (SSet.stdSimplex.obj₀Equiv.symm 1) = SSet.stdSimplex.obj₀Equiv.symm 2 :=
        SSet.stdSimplex.ext _ _ fun l ↦ by fin_cases l; rfl
      exact e₁ ▸ key 1 _ h₁ _
  let t := SSet.yonedaEquiv f
  have ht : ∀ i, ((functorSpace F G).δ i t).hom =
      relativeNerve F ◁ SSet.stdSimplex.map (SimplexCategory.δ i) ≫ K := fun i ↦ by
    have h : familyHom (SSet.yonedaEquiv.symm t) = t.hom := familyHom_yonedaEquiv_symm t
    rw [Equiv.symm_apply_apply, hf] at h
    rw [h]
    rfl
  refine ⟨t, FunctorSimplex.ext ((ht 2).trans h₂), FunctorSimplex.ext ?_, fun k ↦ ?_⟩
  · rw [ht, h₁, SSet.stdSimplex.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rfl
  · refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ (hr k)
    exact (congrArg (fun a ↦ a.app (op ⦋1⦌)
      ((relativeNerve F).σ 0 k, SSet.stdSimplex.objEquiv.symm (𝟙 _))) (ht 0)).symm

/-- An edge of functors is an equivalence if its values are. -/
theorem isEquivalenceEdge_functorSpace (e : (functorSpace F G) _⦋1⦌)
    (he : SSet.IsPointwiseInvertible (edgeCylinder e)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e) := by
  have := quasicategory_functorSpace (F := F) hG
  obtain ⟨t, h₂, h₁, h₀⟩ := exists_triangle_functorSpace hG e he
  obtain ⟨s, g₂, g₁, -⟩ := exists_triangle_functorSpace hG _ h₀
  have hr : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((functorSpace F G).δ 0 t)) := by
    rw [← g₂]
    refine SSet.isEquivalenceEdge_of_triangles s t g₂ ?_ ?_
    · rw [g₁]; exact SSet.isEquivalenceEdge_σ _
    · rw [h₁]; exact SSet.isEquivalenceEdge_σ _
  rw [← h₂]
  refine (Canon.isEquivalenceEdge_triangle t hr).2 ?_
  rw [h₁]
  exact SSet.isEquivalenceEdge_σ _

end Canon.RelativeNerve

namespace Canon

open RelativeNerve

variable {I : Type} [SmallCategory I]

/-- A diagram of sets as a diagram of discrete simplicial sets. -/
abbrev discrete (X : I ⥤ Type u) : I ⥤ SSet.{u} :=
  X ⋙ Functor.const SimplexCategoryᵒᵖ

/-- Over a diagram of sets all edges are coCartesian. -/
theorem isCocartesianEdge_discrete {X : I ⥤ Type u} (e : (relativeNerve (discrete X)) _⦋1⦌) :
    IsCocartesianEdge e :=
  SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) rfl
    (SSet.isEquivalenceEdge_σ
      (S := (discrete X).obj (e.base.obj 1)) (show X.obj (e.base.obj 1) from e.fibre 1))

/-- The spaces of sections of `G`, functorially in the diagram of sets. -/
noncomputable def sections (G : I ⥤ SSet.{u}) : (I ⥤ Type u)ᵒᵖ ⥤ SSet.{u} where
  obj X := functorSpace (discrete X.unop) G
  map α := RelativeNerve.precomp (Functor.whiskerRight α.unop _)
  map_id X := by
    refine SSet.hom_ext fun m ↦ ?_
    ext Φ
    exact FunctorSimplex.ext rfl
  map_comp α β := by
    refine SSet.hom_ext fun m ↦ ?_
    ext Φ
    exact FunctorSimplex.ext rfl

end Canon
