import Canon.Lemmas.ComplementaryLemmas.EtalePush.AffineLift
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Trace
import Canon.Lemmas.EtaleDuality.Engine.DerivedMate
import Canon.Lemmas.EtaleDuality.EtaleShriek

/-!
# Extension by zero along separated étale morphisms

Let `h : U ⟶ X` be a separated étale morphism. The diagonal of `U` over `X` is open and closed, so
that sections of a sheaf on `U` can be extended by zero from the diagonal. So every étale sheaf `F`
on `U` is a direct summand of `h^* h_! F`, and the same is true for complexes.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas
open ComparisonTheorems.GeometricCanonicalBasis DerivedCategory

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

section Retraction

variable {A B : Type*} [Category* A] [Category* B] {L R : A ⥤ B} {M : B ⥤ A} (adj : L ⊣ M)

/-- Let `L ⊣ M ⊣ R` be adjunctions. A section of the counit `R ⋙ M ⟶ 𝟭` gives a retraction of the
unit `𝟭 ⟶ L ⋙ M`. -/
def unitRetraction (adj' : M ⊣ R) (s : 𝟭 A ⟶ R ⋙ M) : L ⋙ M ⟶ 𝟭 A where
  app X := M.map (L.map (s.app X) ≫ adj.counit.app (R.obj X)) ≫ adj'.counit.app X
  naturality X Y f := by
    have h₁ := s.naturality f
    have h₂ := adj.counit.naturality (R.map f)
    have h₃ := adj'.counit.naturality f
    dsimp at h₁ h₂ h₃ ⊢
    rw [Category.assoc, ← h₃, ← M.map_comp_assoc, ← M.map_comp_assoc, ← L.map_comp_assoc, h₁,
      L.map_comp_assoc, h₂, Category.assoc]

theorem unit_comp_unitRetraction (adj' : M ⊣ R) {s : 𝟭 A ⟶ R ⋙ M} {X : A}
    (hs : s.app X ≫ adj'.counit.app X = 𝟙 X) :
    adj.unit.app X ≫ (unitRetraction adj adj' s).app X = 𝟙 X := by
  have h₁ := adj.unit.naturality (s.app X)
  have h₂ := adj.right_triangle_components (R.obj X)
  dsimp [unitRetraction] at h₁ h₂ ⊢
  rw [Functor.map_comp, Category.assoc, ← reassoc_of% h₁, reassoc_of% h₂, hs]

/-- A retraction of the unit, for an isomorphic right adjoint. -/
theorem ofNatIsoRight_unit_comp {M' : B ⥤ A} (e : M ≅ M') {X : A} {r : M.obj (L.obj X) ⟶ X}
    (hr : adj.unit.app X ≫ r = 𝟙 X) :
    (adj.ofNatIsoRight e).unit.app X ≫ e.inv.app (L.obj X) ≫ r = 𝟙 X := by
  rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id,
    Category.assoc, Iso.hom_inv_id_app_assoc, hr]

variable [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  [EnoughInjectives B] [L.Additive] [M.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] [PreservesFiniteLimits M] [PreservesFiniteColimits M]

/-- A retraction of the unit of an adjunction of exact functors gives retractions for complexes. -/
theorem exists_derivedPlus_unit_comp_eq_id {ρ : L ⋙ M ⟶ 𝟭 A}
    (hρ : ∀ X, adj.unit.app X ≫ ρ.app X = 𝟙 X) (K : DerivedCategory.Plus A) :
    ∃ r, adj.derivedPlus.unit.app K ≫ r = 𝟙 K := by
  let K₀ := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj ((injectiveQh A).objPreimage K)
  let e : Plus.Qh.obj K₀ ≅ K := (injectiveQh A).objObjPreimageIso K
  let r₀ : M.mapHomotopyCategoryPlus.obj (L.mapHomotopyCategoryPlus.obj K₀) ⟶ K₀ :=
    ObjectProperty.homMk ((HomotopyCategory.quotient A (.up ℤ)).map
      { f n := ρ.app (K₀.obj.as.X n)
        comm' i j _ := (ρ.naturality (K₀.obj.as.d i j)).symm })
  have h₀ : adj.mapHomotopyPlus.unit.app K₀ ≫ r₀ = 𝟙 K₀ := by
    apply ObjectProperty.hom_ext
    refine ((HomotopyCategory.quotient A (.up ℤ)).map_comp _ _).symm.trans
      (Eq.trans (congrArg _ ?_) ((HomotopyCategory.quotient A (.up ℤ)).map_id K₀.obj.as))
    ext n
    exact hρ (K₀.obj.as.X n)
  have h₁ := derivedPlus_unit_app_comp adj K₀
  have h₂ := adj.derivedPlus.unit.naturality e.inv
  have : IsIso (M.rightDerivedFunctorPlusUnit.app (L.mapHomotopyCategoryPlus.obj K₀)) :=
    M.isIso_rightDerivedUnit_of_exact _
  let r : M.rightDerivedFunctorPlus.obj (L.mapDerivedPlus.obj (Plus.Qh.obj K₀)) ⟶ Plus.Qh.obj K₀ :=
    M.rightDerivedFunctorPlus.map (L.mapDerivedPlusFactors.hom.app K₀) ≫
      inv (M.rightDerivedFunctorPlusUnit.app (L.mapHomotopyCategoryPlus.obj K₀)) ≫ Plus.Qh.map r₀
  have h₃ : adj.derivedPlus.unit.app (Plus.Qh.obj K₀) ≫ r = 𝟙 _ := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact (Plus.Qh.map_comp _ _).symm.trans ((congrArg Plus.Qh.map h₀).trans (Plus.Qh.map_id _))
  refine ⟨M.rightDerivedFunctorPlus.map (L.mapDerivedPlus.map e.inv) ≫ r ≫ e.hom, ?_⟩
  dsimp at h₂
  rw [← reassoc_of% h₂, reassoc_of% h₃, e.inv_hom_id]

end Retraction

variable {κ : Type u} [CommRing κ] {U X : Scheme.{u}}

section Extension

variable {F : EtaleSheaf κ U} {W T : U.Etale} (i : W ⟶ T)

/-- The section `y` of a sheaf over `T` is the extension of the section `x` over `W` by zero. -/
structure IsExtension (x : F.obj.obj (op W)) (y : F.obj.obj (op T)) : Prop where
  map_eq : F.obj.map i.op y = x
  map_eq_zero {V : U.Etale} (v : V ⟶ T)
    (hv : ∀ (Z : U.Etale) (a : Z ⟶ V) (b : Z ⟶ W), a ≫ v = b ≫ i → IsEmpty Z.left) :
    F.obj.map v.op y = 0

/-- Sections can be extended by zero from an open and closed subscheme. -/
theorem existsUnique_isExtension [IsClosedImmersion i.left] (x : F.obj.obj (op W)) :
    ∃! y, IsExtension i x y := by
  let C : T.left.Opens :=
    ⟨(Set.range i.left)ᶜ, i.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let Z : Bool → U.Etale := fun b ↦ b.rec (etaleOpen T C) W
  let z : ∀ b, Z b ⟶ T := fun b ↦ b.rec (etaleOpen.ι T C) i
  have hz : ⋃ b, Set.range (z b).left = .univ := by
    refine Set.eq_univ_of_forall fun t ↦ Set.mem_iUnion.2 ?_
    by_cases ht : t ∈ Set.range i.left
    exacts [⟨true, ht⟩, ⟨false, ⟨t, ht⟩, rfl⟩]
  have hC (V : U.Etale) (a : V ⟶ etaleOpen T C) (b : V ⟶ W) (h : a ≫ etaleOpen.ι T C = b ≫ i) :
      IsEmpty V.left := by
    refine ⟨fun v ↦ (a.left v).2 ⟨b.left v, ?_⟩⟩
    exact (congrArg (fun k ↦ k.left v) h).symm
  let t : ∀ b, F.obj.obj (op (Z b)) := fun b ↦ b.rec 0 x
  have h (y : F.obj.obj (op T)) : (∀ b, F.obj.map (z b).op y = t b) ↔ IsExtension i x y := by
    refine ⟨fun hy ↦ ⟨hy true, fun {V} v hv ↦ ?_⟩, fun hy b ↦ ?_⟩
    · have hvC : Set.range v.left ⊆ Set.range C.ι := by
        rintro _ ⟨p, rfl⟩
        rw [Opens.range_ι]
        rintro ⟨q, hq⟩
        obtain ⟨r, -⟩ := Pullback.exists_preimage_pullback p q hq.symm
        let Q : U.Etale := Etale.mk (pullback.fst v.left i.left ≫ V.hom)
        let a : Q ⟶ V := MorphismProperty.Over.homMk (pullback.fst v.left i.left) rfl trivial
        let b : Q ⟶ W := MorphismProperty.Over.homMk (pullback.snd v.left i.left)
          (((congrArg (pullback.snd v.left i.left ≫ ·) (MorphismProperty.Over.w i)).symm.trans
            (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ T.hom) pullback.condition).symm.trans
              ((Category.assoc _ _ _).trans (congrArg (pullback.fst v.left i.left ≫ ·)
                (MorphismProperty.Over.w v))))) trivial
        exact (hv Q a b (MorphismProperty.Over.Hom.ext pullback.condition)).false r
      let k₀ : V.left ⟶ C.toScheme := IsOpenImmersion.lift C.ι v.left hvC
      have hk₀ : k₀ ≫ C.ι = v.left := IsOpenImmersion.lift_fac _ _ _
      let k : V ⟶ etaleOpen T C := MorphismProperty.Over.homMk k₀ ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ T.hom) hk₀).trans (MorphismProperty.Over.w v))) trivial
      have hk : k ≫ etaleOpen.ι T C = v := MorphismProperty.Over.Hom.ext hk₀
      rw [← hk, op_comp, Functor.map_comp_apply]
      exact (congrArg (F.obj.map k.op) (hy false)).trans (map_zero _)
    · cases b
      exacts [hy.map_eq_zero _ fun V a b hab ↦ hC V a b hab, hy.map_eq]
  have hF := (Presieve.isSheafFor_arrows_iff _ _).1 ((Presieve.isSheafFor_iff_generate _).2
    (isSheafFor_forget F ((ofArrows_mem_smallEtaleTopology_iff z).2 hz))) t fun b c V f g hfg ↦ by
      cases b <;> cases c
      · exact (F.obj.map f.op).hom.map_zero.trans (F.obj.map g.op).hom.map_zero.symm
      · exact eq_of_isEmpty F V (hC V f g hfg) _ _
      · exact eq_of_isEmpty F V (hC V g f hfg.symm) _ _
      · have : f = g := MorphismProperty.Over.Hom.ext
          ((cancel_mono i.left).1 (congrArg (·.left) hfg))
        rw [this]
  exact (existsUnique_congr h).1 hF

variable {i} in
theorem IsExtension.add {x x' : F.obj.obj (op W)} {y y' : F.obj.obj (op T)}
    (h : IsExtension i x y) (h' : IsExtension i x' y') : IsExtension i (x + x') (y + y') where
  map_eq := by rw [map_add, h.map_eq, h'.map_eq]
  map_eq_zero v hv := by rw [map_add, h.map_eq_zero v hv, h'.map_eq_zero v hv, add_zero]

variable {i} in
theorem IsExtension.smul {x : F.obj.obj (op W)} {y : F.obj.obj (op T)} (h : IsExtension i x y)
    (c : κ) : IsExtension i (c • x) (c • y) where
  map_eq := ((F.obj.map i.op).hom.map_smul c y).trans (congrArg (c • ·) h.map_eq)
  map_eq_zero v hv := ((F.obj.map v.op).hom.map_smul c y).trans
    ((congrArg (c • ·) (h.map_eq_zero v hv)).trans (smul_zero c))

variable [IsClosedImmersion i.left]

variable (F) in
/-- The extension of sections by zero from an open and closed subscheme. -/
def extend : F.obj.obj (op W) ⟶ F.obj.obj (op T) :=
  ModuleCat.ofHom
    { toFun x := (existsUnique_isExtension i x).choose
      map_add' x x' := (existsUnique_isExtension i (x + x')).unique
        (existsUnique_isExtension i _).choose_spec.1
          ((existsUnique_isExtension i x).choose_spec.1.add
            (existsUnique_isExtension i x').choose_spec.1)
      map_smul' c x := (existsUnique_isExtension i (c • x)).unique
        (existsUnique_isExtension i _).choose_spec.1
          ((existsUnique_isExtension i x).choose_spec.1.smul c) }

theorem isExtension_extend (x : F.obj.obj (op W)) : IsExtension i x (extend F i x) :=
  (existsUnique_isExtension i x).choose_spec.1

variable {i} in
theorem IsExtension.eq_extend {x : F.obj.obj (op W)} {y : F.obj.obj (op T)}
    (h : IsExtension i x y) : y = extend F i x :=
  (existsUnique_isExtension i x).unique h (isExtension_extend i x)

end Extension

section Graph

variable (h : U ⟶ X) [Etale h]

/-- Composition with an étale morphism is left adjoint to base change. -/
def composeAdj : h.etaleCompose ⊣ h.etaleBaseChange :=
  MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ h inferInstance trivial

/-- The graph of an étale scheme over `U`, in its product with `U` over `X`. -/
def graph (W : U.Etale) : W ⟶ h.etaleBaseChange.obj (h.etaleCompose.obj W) :=
  (composeAdj h).unit.app W

instance [IsSeparated h] (W : U.Etale) : IsClosedImmersion (graph h W).left :=
  inferInstanceAs (IsClosedImmersion (pullback.lift (𝟙 _) W.hom (Category.id_comp (W.hom ≫ h))))

theorem comp_graph {Z W : U.Etale} (b : Z ⟶ W) :
    b ≫ graph h W = (composeAdj h).homEquiv _ _ (h.etaleCompose.map b) :=
  ((composeAdj h).unit.naturality b).trans ((composeAdj h).homEquiv_unit _ _ _).symm

/-- The graph of an étale scheme over `W` is the inverse image of the graph of `W`. -/
theorem exists_comp_graph_eq {Z W W' : U.Etale} (g : W' ⟶ W)
    (t : Z ⟶ h.etaleBaseChange.obj (h.etaleCompose.obj W')) (b : Z ⟶ W)
    (hb : t ≫ h.etaleBaseChange.map (h.etaleCompose.map g) = b ≫ graph h W) :
    ∃ b' : Z ⟶ W', t = b' ≫ graph h W' := by
  let τ := ((composeAdj h).homEquiv _ _).symm t
  have hτ : τ ≫ h.etaleCompose.map g = h.etaleCompose.map b := by
    rw [← (composeAdj h).homEquiv_naturality_right_symm, Equiv.symm_apply_eq, hb, comp_graph]
  have hτ' : τ.left ≫ g.left = b.left := congrArg (·.left) hτ
  let b' : Z ⟶ W' := MorphismProperty.Over.homMk τ.left
    (((congrArg (τ.left ≫ ·) (MorphismProperty.Over.w g)).symm.trans
      (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ W.hom) hτ').trans
        (MorphismProperty.Over.w b))) trivial
  refine ⟨b', ?_⟩
  rw [comp_graph, ← Equiv.symm_apply_eq]
  exact MorphismProperty.Over.Hom.ext rfl

variable [IsSeparated h]

/-- Extension by zero from the graph is compatible with restriction. -/
theorem map_extend_graph (F : EtaleSheaf κ U) {W W' : U.Etale} (g : W' ⟶ W) :
    F.obj.map g.op ≫ extend F (graph h W') = extend F (graph h W) ≫
      F.obj.map (h.etaleBaseChange.map (h.etaleCompose.map g)).op := by
  ext x
  have hy := isExtension_extend (graph h W) x
  have hg : g ≫ graph h W = graph h W' ≫ h.etaleBaseChange.map (h.etaleCompose.map g) :=
    (composeAdj h).unit.naturality g
  refine (IsExtension.eq_extend (y := F.obj.map (h.etaleBaseChange.map (h.etaleCompose.map g)).op
    (extend F (graph h W) x)) ⟨?_, fun {V} v hv ↦ ?_⟩).symm
  · rw [← Functor.map_comp_apply, ← op_comp, ← hg, op_comp, Functor.map_comp_apply, hy.map_eq]
    rfl
  · rw [← Functor.map_comp_apply, ← op_comp]
    refine hy.map_eq_zero _ fun Z a b hab ↦ ?_
    obtain ⟨b', hb'⟩ := exists_comp_graph_eq h g (a ≫ v) b ((Category.assoc _ _ _).trans hab)
    exact hv Z a b' hb'

variable (κ) in
/-- Extension by zero from the graph, for all sheaves on `U`. -/
def graphExtension : 𝟭 (EtaleSheaf κ U) ⟶ EtaleSheaf.push κ h ⋙ EtaleSheaf.restrict κ h where
  app F := ⟨{ app W := extend F (graph h W.unop)
              naturality _ _ g := map_extend_graph h F g.unop }⟩
  naturality F G f := by
    ext W x
    have hy := isExtension_extend (graph h W.unop) x
    refine (IsExtension.eq_extend (y := f.hom.app _ (extend F (graph h W.unop) x))
      ⟨?_, fun v hv ↦ ?_⟩).symm
    · exact (NatTrans.naturality_apply f.hom (graph h W.unop).op _).symm.trans
        (congrArg (f.hom.app W) hy.map_eq)
    · exact (NatTrans.naturality_apply f.hom v.op _).symm.trans
        ((congrArg (f.hom.app _) (hy.map_eq_zero v hv)).trans (f.hom.app _).hom.map_zero)

/-- Extension by zero from the graph is a section of the restriction to the graph. -/
theorem graphExtension_comp_counit (F : EtaleSheaf κ U) :
    (graphExtension κ h).app F ≫ (EtaleSheaf.restrictPushAdj κ h).counit.app F = 𝟙 F := by
  ext W x
  exact (isExtension_extend (graph h W.unop) x).map_eq

variable (κ) in
/-- A retraction of the unit `F ⟶ h^* h_! F`. -/
def EtaleSheaf.shriekRetraction : shriek κ h ⋙ pull κ h ⟶ 𝟭 (EtaleSheaf κ U) :=
  unitRetraction (shriekPullAdj κ h) (pullPushAdj κ h)
    (graphExtension κ h ≫ (push κ h).whiskerLeft (restrictIso κ h).hom)

/-- Every étale sheaf `F` on `U` is a direct summand of `h^* h_! F`. -/
theorem EtaleSheaf.unit_comp_shriekRetraction (F : EtaleSheaf κ U) :
    (shriekPullAdj κ h).unit.app F ≫ (shriekRetraction κ h).app F = 𝟙 F :=
  unit_comp_unitRetraction _ _ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((restrictPushAdj κ h).leftAdjointUniq_hom_app_counit (pullPushAdj κ h) F)).trans
      (graphExtension_comp_counit h F)))

/-- Every complex `K` of étale sheaves on `U` is a direct summand of `h^* h_! K`. -/
theorem EtaleComplex.exists_unit_comp_eq_id (K : EtaleComplex κ U) :
    ∃ r, (shriekPullAdj κ h).unit.app K ≫ r = 𝟙 K := by
  obtain ⟨r, hr⟩ := exists_derivedPlus_unit_comp_eq_id (EtaleSheaf.shriekPullAdj κ h)
    (EtaleSheaf.unit_comp_shriekRetraction h) K
  exact ⟨_, ofNatIsoRight_unit_comp _ (WebsterWilliamson.rightDerivedExactIso _) hr⟩

end Graph

end EtaleDuality
