import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Lift
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.QuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.UnaryQuasiIso
import Canon.Lemmas.InfinityCat.RelativeLocalization.Opfibration

/-!
# Vertical quasi-isomorphisms are kept by tensor products

The quasi-isomorphisms of tuples of complexes of comodules that lie over identities contain the
vertical isomorphisms, compose, and are kept by transport along pointed maps, the transport
being given by tensor products.  So the operator category has a localization at them over
pointed finite sets.

## Main definitions and results

* `DerivedGeometry.ComoduleTuple.verticalQuasiIso k H`: the class;
* `DerivedGeometry.ComoduleTuple.isStableVertical_verticalQuasiIso`.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul DerivedGeometry.ComoduleComplex

noncomputable section

namespace DerivedGeometry

namespace ModuleTuple

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} {n : FinPtd.{u}}
  {M N : Fin n.card → DGModule R.obj}

/-- A map over one algebra that fixes the positions is given position by position. -/
theorem exists_hom_of_indexHom_eq_id (f : (⟨R, n, M⟩ : ModuleTuple.{u} k) ⟶ ⟨R, n, N⟩)
    (hA : f.algHom = 𝟙 R) (hn : f.indexHom = 𝟙 n) :
    ∃ g : ∀ j, M j ⟶ N j, f = unaryHom (X := ⟨R, n, M⟩) (Y := ⟨R, n, N⟩) (𝟙 R) (𝟙 n) (fun j => j)
      (fun j => fibre_id j) (fun j => toRestrictId (g j)) := by
  obtain ⟨φ, α, maps⟩ := f
  change φ = 𝟙 R at hA
  change α = 𝟙 n at hn
  subst hA hn
  have hex : ∀ j : Fin n.card, ∃ g : M j ⟶ N j,
      ∀ x, (maps j).toFun x = g.toLinearMap (x j).val := fun j =>
    MultilinearMap.exists_hom_eq (A := R.obj) (maps j) (fibre_id j)
  choose g hg using hex
  exact ⟨g, ModuleTuple.Hom.ext rfl rfl fun j x => hg j x⟩

/-- A map given position by position is a quasi-isomorphism exactly when its maps are. -/
theorem isQuasiIso_unaryHom_id_iff (g : ∀ j, M j ⟶ N j) :
    IsQuasiIso (unaryHom (X := ⟨R, n, M⟩) (Y := ⟨R, n, N⟩) (𝟙 R) (𝟙 n) (fun j => j)
      (fun j => fibre_id j) (fun j => toRestrictId (g j))) ↔
      ∀ j, DGModule.quasiIsomorphisms R.obj (g j) := by
  let U : (⟨R, n, M⟩ : ModuleTuple.{u} k) ⟶ ⟨R, n, N⟩ :=
    unaryHom (X := ⟨R, n, M⟩) (Y := ⟨R, n, N⟩) (𝟙 R) (𝟙 n) (fun j => j)
      (fun j => fibre_id j) (fun j => toRestrictId (g j))
  have : IsIso U.indexHom := inferInstanceAs (IsIso (𝟙 n))
  refine ⟨fun h j l => ?_, fun h => isQuasiIso_of_maps_eq U (fun j => j) (fun j => fibre_id j) g h
    fun _ _ => rfl⟩
  obtain ⟨h₁, h₂⟩ := h.2 j j rfl l
  have hs : ∀ (x : (M j).carrier) (hx : x ∈ (M j).deg l),
      (U.maps j).single j l x hx = (g j).toLinearMap x := fun x hx => by
    change (g j).toLinearMap (DGModule.slot _ j ⟨l, x, hx⟩ j).val = _
    simp
  refine ⟨fun y hy => ?_, fun x hx hb => h₂ x hx ((hs x hx.1).symm ▸ hb)⟩
  obtain ⟨x, hx, hxy⟩ := h₁ y hy
  exact ⟨x, hx, hs x hx.1 ▸ hxy⟩

end ModuleTuple

namespace ComoduleTuple

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

variable (k H) in
/-- The quasi-isomorphisms lying over identities of pointed finite sets. -/
def verticalQuasiIso : MorphismProperty (ComoduleTuple k H) := fun X _ f =>
  (toFinPtd k H).IsHomLift (𝟙 ((toFinPtd k H).obj X)) f ∧
    ModuleTuple.IsQuasiIso ((forget k H).map f)

/-- A vertical map fixes the positions. -/
theorem indexHom_eq_id {c : FinPtd.{u}} {M N : Fin c.card → ComoduleComplex k H}
    (w : (⟨c, M⟩ : ComoduleTuple k H) ⟶ ⟨c, N⟩)
    [(toFinPtd k H).IsHomLift (𝟙 (FinPtd.of c.card)) w] : w.1.indexHom = 𝟙 c :=
  (IsHomLift.fac' (toFinPtd k H) (𝟙 (FinPtd.of c.card)) w).trans rfl

/-- The map of tuples that fixes the positions and is given by maps of complexes. -/
abbrev vectorMap {c : FinPtd.{u}} {M N : Fin c.card → ComoduleComplex k H}
    (g : ∀ j, (M j).toDGModule ⟶ (N j).toDGModule) :
    (⟨c, M⟩ : ComoduleTuple k H).toModuleTuple ⟶ (⟨c, N⟩ : ComoduleTuple k H).toModuleTuple :=
  ModuleTuple.unaryHom (X := (⟨c, M⟩ : ComoduleTuple k H).toModuleTuple)
    (Y := (⟨c, N⟩ : ComoduleTuple k H).toModuleTuple) (𝟙 _) (𝟙 c) (fun j => j)
    (fun j => ModuleTuple.fibre_id j) (fun j => ModuleTuple.toRestrictId (g j))

/-- A map fixing the positions is given by maps of complexes. -/
theorem exists_eq_vectorMap {c : FinPtd.{u}} {M N : Fin c.card → ComoduleComplex k H}
    (w : (⟨c, M⟩ : ComoduleTuple k H) ⟶ ⟨c, N⟩) (hw : w.1.indexHom = 𝟙 c) :
    ∃ g : ∀ j, (M j).toDGModule ⟶ (N j).toDGModule, w.1 = vectorMap g :=
  ModuleTuple.exists_hom_of_indexHom_eq_id (R := groundAlgebra k) (n := c)
    (M := fun j => (M j).toDGModule) (N := fun j => (N j).toDGModule) w.1
    (groundAlgebra_hom_ext _ _) hw

/-- Composites of maps given position by position. -/
theorem vectorMap_comp {c : FinPtd.{u}} {M N P : Fin c.card → ComoduleComplex k H}
    (g : ∀ j, (M j).toDGModule ⟶ (N j).toDGModule) (g' : ∀ j, (N j).toDGModule ⟶ (P j).toDGModule) :
    vectorMap g ≫ vectorMap g' = vectorMap fun j => g j ≫ g' j :=
  ModuleTuple.Hom.ext (Category.id_comp _) (Category.id_comp _) fun j x =>
    (ModuleTuple.comp_unaryHom_maps (X := (⟨c, N⟩ : ComoduleTuple k H).toModuleTuple)
      (Y := (⟨c, P⟩ : ComoduleTuple k H).toModuleTuple) _ _ _ _ _ (vectorMap g) j x)

/-- The identity is given position by position. -/
theorem vectorMap_id {c : FinPtd.{u}} (M : Fin c.card → ComoduleComplex k H) :
    vectorMap (fun j => 𝟙 (M j).toDGModule) = 𝟙 (⟨c, M⟩ : ComoduleTuple k H).toModuleTuple :=
  ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl

/-- The maps of complexes of a map given position by position are determined by it. -/
theorem vectorMap_injective {c : FinPtd.{u}} {M N : Fin c.card → ComoduleComplex k H}
    {g g' : ∀ j, (M j).toDGModule ⟶ (N j).toDGModule} (h : vectorMap g = vectorMap g') :
    g = g' := by
  funext j
  refine DGModule.hom_ext fun x => ?_
  induction x using DGModule.induction_on with
  | h₀ => simp
  | hadd a b ha hb => rw [map_add, ha, hb, map_add]
  | hmem n v hv =>
    have e := congrArg (fun F : (⟨c, M⟩ : ComoduleTuple k H).toModuleTuple ⟶
      (⟨c, N⟩ : ComoduleTuple k H).toModuleTuple => (F.maps j).toFun
        (DGModule.slot (fun b => (M b).toDGModule.zeroHomog) j ⟨n, v, hv⟩)) h
    change (g j).toLinearMap
        (DGModule.slot (fun b => (M b).toDGModule.zeroHomog) j ⟨n, v, hv⟩ j).val =
      (g' j).toLinearMap
        (DGModule.slot (fun b => (M b).toDGModule.zeroHomog) j ⟨n, v, hv⟩ j).val at e
    simpa using e

/-- A vertical isomorphism is a quasi-isomorphism. -/
theorem isQuasiIso_of_isIso {c : FinPtd.{u}} {M N : Fin c.card → ComoduleComplex k H}
    (w : (⟨c, M⟩ : ComoduleTuple k H) ⟶ ⟨c, N⟩) [IsIso w] (hw : w.1.indexHom = 𝟙 c) :
    ModuleTuple.IsQuasiIso ((forget k H).map w) := by
  have hw' : (inv w).1.indexHom = 𝟙 c := by
    have h := congrArg (fun f : (⟨c, M⟩ : ComoduleTuple k H) ⟶ ⟨c, M⟩ => f.1.indexHom)
      (IsIso.hom_inv_id w)
    change w.1.indexHom ≫ (inv w).1.indexHom = 𝟙 c at h
    rwa [hw, Category.id_comp] at h
  obtain ⟨g, hg⟩ := exists_eq_vectorMap w hw
  obtain ⟨g', hg'⟩ := exists_eq_vectorMap (inv w) hw'
  have e₁ : (fun j => g j ≫ g' j) = fun j => 𝟙 (M j).toDGModule := vectorMap_injective (by
    rw [← vectorMap_comp, vectorMap_id, ← hg, ← hg']
    exact congrArg Subtype.val (IsIso.hom_inv_id w))
  have e₂ : (fun j => g' j ≫ g j) = fun j => 𝟙 (N j).toDGModule := vectorMap_injective (by
    rw [← vectorMap_comp, vectorMap_id, ← hg, ← hg']
    exact congrArg Subtype.val (IsIso.inv_hom_id w))
  change ModuleTuple.IsQuasiIso w.1
  rw [hg]
  refine (ModuleTuple.isQuasiIso_unaryHom_id_iff g).2 fun j => ?_
  have h₁ : ∀ x, (g' j).toLinearMap ((g j).toLinearMap x) = x := fun x =>
    (DGModule.comp_apply (g j) (g' j) x).symm.trans
      (congrArg (fun f : (M j).toDGModule ⟶ (M j).toDGModule => f.toLinearMap x) (congrFun e₁ j))
  have h₂ : ∀ x, (g j).toLinearMap ((g' j).toLinearMap x) = x := fun x =>
    (DGModule.comp_apply (g' j) (g j) x).symm.trans
      (congrArg (fun f : (N j).toDGModule ⟶ (N j).toDGModule => f.toLinearMap x) (congrFun e₂ j))
  exact DGModule.quasiIsomorphisms_of_bijective
    ⟨Function.LeftInverse.injective h₁, Function.RightInverse.surjective h₂⟩
    fun n y hy => ⟨(g' j).toLinearMap y, (g' j).map_mem hy, h₂ y⟩

/-- Transport along tensor products keeps quasi-isomorphisms that fix the positions. -/
theorem isQuasiIso_of_liftHom_comp {c : FinPtd.{u}} {i : FinPtd.{u + 1}}
    {M N : Fin c.card → ComoduleComplex k H} (w : (⟨c, M⟩ : ComoduleTuple k H) ⟶ ⟨c, N⟩)
    (hw : w.1.indexHom = 𝟙 c) (hq : ModuleTuple.IsQuasiIso ((forget k H).map w))
    (f : FinPtd.of.{u + 1} c.card ⟶ i)
    (w' : liftObj (⟨c, M⟩ : ComoduleTuple k H) f ⟶ liftObj (⟨c, N⟩ : ComoduleTuple k H) f)
    (hw' : w'.1.indexHom = 𝟙 (FinPtd.of.{u} i.card))
    (h : liftHom (⟨c, M⟩ : ComoduleTuple k H) f ≫ w' =
      w ≫ liftHom (⟨c, N⟩ : ComoduleTuple k H) f) :
    ModuleTuple.IsQuasiIso ((forget k H).map w') := by
  obtain ⟨g, hg⟩ := exists_eq_vectorMap w hw
  obtain ⟨G, hG⟩ := exists_eq_vectorMap w' hw'
  change ModuleTuple.IsQuasiIso w.1 at hq
  change ModuleTuple.IsQuasiIso w'.1
  rw [hg] at hq
  rw [hG]
  refine (ModuleTuple.isQuasiIso_unaryHom_id_iff G).2 fun j => ?_
  rw [show G j = tensorFun (fibre f j) g from tensor_dgHom_ext fun x => ?_]
  · exact quasiIsomorphisms_tensorFun _ ((ModuleTuple.isQuasiIso_unaryHom_id_iff g).1 hq)
  rw [tensorFun_tensorMap]
  have h' := congrArg (fun m : (⟨c, M⟩ : ComoduleTuple k H) ⟶
    liftObj (⟨c, N⟩ : ComoduleTuple k H) f => (m.1.maps j).toFun x) h
  change (((liftHom (⟨c, M⟩ : ComoduleTuple k H) f).1 ≫ w'.1).maps j).toFun x =
    ((w.1 ≫ (liftHom (⟨c, N⟩ : ComoduleTuple k H) f).1).maps j).toFun x at h'
  rw [hg, hG] at h'
  refine Eq.trans ?_ (h'.trans ?_)
  · exact (ModuleTuple.comp_unaryHom_maps
      (W := (⟨c, M⟩ : ComoduleTuple k H).toModuleTuple)
      (X := (liftObj (⟨c, M⟩ : ComoduleTuple k H) f).toModuleTuple)
      (Y := (liftObj (⟨c, N⟩ : ComoduleTuple k H) f).toModuleTuple) (𝟙 _) (𝟙 _) (fun j => j)
      (fun j => ModuleTuple.fibre_id j) (fun j => ModuleTuple.toRestrictId (G j))
      (liftHom (⟨c, M⟩ : ComoduleTuple k H) f).1 j x).symm
  change ((crossing (𝟙 c : c ⟶ c) _ _).negOnePow : ℤ) •
    (tensorMap N (fibre f j)).toFun _ = _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · refine congrArg (tensorMap N (fibre f j)).toFun (funext fun b => DGModule.Homog.ext ?_ rfl)
    change ∑ a ∈ fibre (𝟙 c : c ⟶ c) b, (x a).degree = _
    rw [ModuleTuple.fibre_id, Finset.sum_singleton]
  · rintro a - b - ⟨hab, i, i', hi, hi', h⟩
    obtain rfl : a = i := Option.some_injective _ hi
    obtain rfl : b = i' := Option.some_injective _ hi'
    exact lt_asymm hab h

/-- An object in a given fibre has as many positions as the base. -/
theorem exists_eq_of_obj_eq {X : ComoduleTuple k H} {c : FinPtd.{u}}
    (h : (toFinPtd k H).obj X = FinPtd.of c.card) :
    ∃ M : Fin c.card → ComoduleComplex k H, X = ⟨c, M⟩ := by
  obtain ⟨⟨d⟩, M⟩ := X
  obtain ⟨c⟩ := c
  obtain rfl : d = c := congrArg (fun m : FinPtd.{u + 1} => m.card) h
  exact ⟨M, rfl⟩

/-- Vertical quasi-isomorphisms compose. -/
theorem verticalQuasiIso_comp {X Y Z : ComoduleTuple k H} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : verticalQuasiIso k H f) (hg : verticalQuasiIso k H g) :
    verticalQuasiIso k H (f ≫ g) := by
  obtain ⟨hf₁, hf₂⟩ := hf
  obtain ⟨hg₁, hg₂⟩ := hg
  refine ⟨?_, ?_⟩
  · have := hf₁
    have := hg₁
    rw [IsHomLift.codomain_eq (toFinPtd k H) (𝟙 ((toFinPtd k H).obj X)) f] at this
    infer_instance
  · rw [(forget k H).map_comp]
    exact ModuleTuple.IsQuasiIso.comp hf₂ hg₂ (groundAlgebra_hom_ext _ _)
      (groundAlgebra_hom_ext _ _)

/-- Vertical isomorphisms are vertical quasi-isomorphisms. -/
theorem verticalQuasiIso_of_isIso {X Y : ComoduleTuple k H} (f : X ⟶ Y) [IsIso f]
    (hf : (toFinPtd k H).IsHomLift (𝟙 ((toFinPtd k H).obj X)) f) : verticalQuasiIso k H f := by
  have := hf
  have hY := IsHomLift.codomain_eq (toFinPtd k H) (𝟙 ((toFinPtd k H).obj X)) f
  obtain ⟨N, rfl⟩ := exists_eq_of_obj_eq (c := X.index) hY
  have : (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of X.index.card)) f := hf
  exact ⟨hf, isQuasiIso_of_isIso f (indexHom_eq_id f)⟩

/-- Cocartesian transport keeps vertical quasi-isomorphisms between tuples on the same
positions. -/
theorem verticalQuasiIso_of_transport {c : FinPtd.{u}} {M N : Fin c.card → ComoduleComplex k H}
    {a' b' : ComoduleTuple k H} {j : FinPtd.{u + 1}} (f : FinPtd.of.{u + 1} c.card ⟶ j)
    (φ : (⟨c, M⟩ : ComoduleTuple k H) ⟶ a') [(toFinPtd k H).IsStronglyCocartesian f φ]
    (φ' : (⟨c, N⟩ : ComoduleTuple k H) ⟶ b') [(toFinPtd k H).IsStronglyCocartesian f φ']
    (w : (⟨c, M⟩ : ComoduleTuple k H) ⟶ ⟨c, N⟩) (w' : a' ⟶ b')
    [(toFinPtd k H).IsHomLift (𝟙 j) w'] (h : φ ≫ w' = w ≫ φ') (hw : verticalQuasiIso k H w) :
    verticalQuasiIso k H w' := by
  have : (toFinPtd k H).IsStronglyCocartesian f (liftHom (⟨c, M⟩ : ComoduleTuple k H) f) :=
    isStronglyCocartesian_liftHom (X := (⟨c, M⟩ : ComoduleTuple k H)) f
  have : (toFinPtd k H).IsStronglyCocartesian f (liftHom (⟨c, N⟩ : ComoduleTuple k H) f) :=
    isStronglyCocartesian_liftHom (X := (⟨c, N⟩ : ComoduleTuple k H)) f
  let e : liftObj (⟨c, M⟩ : ComoduleTuple k H) f ≅ a' :=
    Functor.IsStronglyCocartesian.codomainIsoOfBaseIso (p := toFinPtd k H) (g := Iso.refl j)
      (Category.comp_id f).symm (liftHom (⟨c, M⟩ : ComoduleTuple k H) f) φ
  let e' : liftObj (⟨c, N⟩ : ComoduleTuple k H) f ≅ b' :=
    Functor.IsStronglyCocartesian.codomainIsoOfBaseIso (p := toFinPtd k H) (g := Iso.refl j)
      (Category.comp_id f).symm (liftHom (⟨c, N⟩ : ComoduleTuple k H) f) φ'
  have he : liftHom (⟨c, M⟩ : ComoduleTuple k H) f ≫ e.hom = φ :=
    Functor.IsStronglyCocartesian.fac (toFinPtd k H) f (liftHom (⟨c, M⟩ : ComoduleTuple k H) f)
      (Category.comp_id f).symm φ
  have he' : liftHom (⟨c, N⟩ : ComoduleTuple k H) f ≫ e'.hom = φ' :=
    Functor.IsStronglyCocartesian.fac (toFinPtd k H) f (liftHom (⟨c, N⟩ : ComoduleTuple k H) f)
      (Category.comp_id f).symm φ'
  have hel : (toFinPtd k H).IsHomLift (𝟙 j) e.hom :=
    Functor.IsStronglyCocartesian.map_isHomLift (toFinPtd k H) f (liftHom (⟨c, M⟩ : ComoduleTuple k H) f)
      (Category.comp_id f).symm φ
  have hel' : (toFinPtd k H).IsHomLift (𝟙 j) e'.hom :=
    Functor.IsStronglyCocartesian.map_isHomLift (toFinPtd k H) f (liftHom (⟨c, N⟩ : ComoduleTuple k H) f)
      (Category.comp_id f).symm φ'
  let v : liftObj (⟨c, M⟩ : ComoduleTuple k H) f ⟶ liftObj (⟨c, N⟩ : ComoduleTuple k H) f :=
    e.hom ≫ w' ≫ e'.inv
  have hv : (toFinPtd k H).IsHomLift (𝟙 j) v := inferInstance
  have hvw : liftHom (⟨c, M⟩ : ComoduleTuple k H) f ≫ v =
      w ≫ liftHom (⟨c, N⟩ : ComoduleTuple k H) f := by
    rw [← Category.assoc, he, ← Category.assoc, h, Iso.comp_inv_eq, Category.assoc, he']
  have hwid : w.1.indexHom = 𝟙 c :=
    @indexHom_eq_id _ _ _ _ _ c M N w hw.1
  have hvid : v.1.indexHom = 𝟙 (FinPtd.of.{u} j.card) := by
    have : (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of (FinPtd.of.{u} j.card).card)) v := hv
    exact indexHom_eq_id v
  have hvW : verticalQuasiIso k H v :=
    ⟨hv, isQuasiIso_of_liftHom_comp w hwid hw.2 f v hvid hvw⟩
  have hw'' : w' = e.inv ≫ v ≫ e'.hom := by
    simp [v]
  rw [hw'']
  refine verticalQuasiIso_comp (verticalQuasiIso_of_isIso e.inv ?_)
    (verticalQuasiIso_comp hvW (verticalQuasiIso_of_isIso e'.hom ?_))
  · rw [IsHomLift.domain_eq (toFinPtd k H) (𝟙 j) w']
    infer_instance
  · exact hel'

variable (k H) in
/-- The vertical quasi-isomorphisms are kept by cocartesian transport. -/
theorem isStableVertical_verticalQuasiIso :
    RelativeLocalization.IsStableVertical (toFinPtd k H) (verticalQuasiIso k H) where
  vertical _ _ _ hf := hf.1
  iso _ _ f _ hf := verticalQuasiIso_of_isIso f hf
  comp _ _ _ _ _ hf hg := verticalQuasiIso_comp hf hg
  transport := by
    intro a a' b b' i j f φ φ' w w' hφ hφ' hw' h hw
    have := hφ
    have := hφ'
    obtain rfl := IsHomLift.domain_eq (toFinPtd k H) f φ
    obtain ⟨c, M⟩ := a
    have hb := IsHomLift.domain_eq (toFinPtd k H) f φ'
    obtain ⟨N, rfl⟩ := exists_eq_of_obj_eq (c := c) hb
    exact @verticalQuasiIso_of_transport _ _ _ _ _ c M N a' b' j f φ hφ φ' hφ' w w' hw' h hw

end ComoduleTuple

end DerivedGeometry
