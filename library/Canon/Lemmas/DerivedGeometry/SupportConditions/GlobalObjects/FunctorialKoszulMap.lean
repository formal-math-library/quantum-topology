import Canon.Lemmas.DerivedGeometry.DGModule.SemilinearMaps
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ExteriorMap
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FunctorialKoszul

/-!
# Maps of Koszul duals

A map of graded modules with operators, semilinear over a map of scalars and of the operators,
gives a map of the Koszul duals over the map of exterior algebras, functorially.

## Main definitions and results

* `DerivedGeometry.SupportConditions.GradedAction.Hom`: semilinear maps.
* `DerivedGeometry.SupportConditions.GradedAction.Hom.carrierMap`: the map of the sums.
* `DerivedGeometry.SupportConditions.GradedAction.Hom.koszulMap`: the map of dg modules.
* `DerivedGeometry.SupportConditions.GradedAction.Hom.koszulMap_comp`: functoriality.
-/

universe u

open CategoryTheory DirectSum TensorProduct

namespace DerivedGeometry.SupportConditions

/-- The map of exterior algebras as a semilinear map. -/
noncomputable def exteriorSemilinearMap {C C' E E' : Type u} [CommRing C] [CommRing C']
    [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C' E'] (f : C →+* C')
    (e : E →ₛₗ[f] E') : ExteriorAlgebra C E →ₛₗ[f] ExteriorAlgebra C' E' where
  toFun := exteriorRingHom f e.toAddMonoidHom e.map_smulₛₗ
  map_add' := map_add _
  map_smul' := exteriorRingHom_smul f e.toAddMonoidHom e.map_smulₛₗ

theorem exteriorSemilinearMap_one {C C' E E' : Type u} [CommRing C] [CommRing C'] [AddCommGroup E]
    [Module C E] [AddCommGroup E'] [Module C' E'] (f : C →+* C') (e : E →ₛₗ[f] E') :
    exteriorSemilinearMap f e 1 = 1 :=
  map_one (exteriorRingHom f e.toAddMonoidHom e.map_smulₛₗ)

theorem exteriorSemilinearMap_ι_mul {C C' E E' : Type u} [CommRing C] [CommRing C']
    [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C' E'] (f : C →+* C')
    (e : E →ₛₗ[f] E') (x : E) (a : ExteriorAlgebra C E) :
    exteriorSemilinearMap f e (ExteriorAlgebra.ι C x * a) =
      ExteriorAlgebra.ι C' (e x) * exteriorSemilinearMap f e a :=
  (map_mul (exteriorRingHom f e.toAddMonoidHom e.map_smulₛₗ) _ a).trans
    (congrArg (· * exteriorSemilinearMap f e a)
      (exteriorRingHom_ι f e.toAddMonoidHom e.map_smulₛₗ x))

namespace GradedAction

variable {C C' C'' E E' E'' : Type u} [CommRing C] [CommRing C'] [CommRing C''] [AddCommGroup E]
  [Module C E] [AddCommGroup E'] [Module C' E'] [AddCommGroup E''] [Module C'' E'']

/-- A map semilinear over a map of scalars and a map of the operators. -/
structure Hom (F : GradedAction C E) (F' : GradedAction C' E') (f : C →+* C')
    (e : E →ₛₗ[f] E') where
  /-- The maps of the pieces. -/
  app : ∀ m, F.obj m →ₛₗ[f] F'.obj m
  app_act : ∀ m x v, app (m - 2) (F.act m x v) = F'.act m (e x) (app m v)

namespace Hom

variable {F : GradedAction C E} {F' : GradedAction C' E'} {F'' : GradedAction C'' E''}
  {f : C →+* C'} {e : E →ₛₗ[f] E'} (φ : Hom F F' f e)

/-- The map of the sums. -/
noncomputable def totalMap : F.Total →ₛₗ[f] F'.Total where
  toFun := DirectSum.map fun m => (φ.app m).toAddMonoidHom
  map_add' := map_add _
  map_smul' c x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    | of m v =>
      rw [← DirectSum.lof_eq_of C, ← map_smul, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
        DirectSum.map_of, DirectSum.map_of]
      change DirectSum.of (fun m => F'.obj m) m (φ.app m (c • v)) = _
      rw [map_smulₛₗ, ← DirectSum.lof_eq_of C', map_smul]
      rfl

theorem totalMap_of (m : ℤ) (v : F.obj m) : φ.totalMap (F.of m v) = F'.of m (φ.app m v) :=
  DirectSum.map_of (fun m => (φ.app m).toAddMonoidHom) m v

theorem totalMap_act (x : E) (v : F.Total) :
    φ.totalMap (F.actTotal x v) = F'.actTotal (e x) (φ.totalMap v) := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of m v =>
    rw [← DirectSum.lof_eq_of C, actTotal_of, totalMap_of, totalMap_of, actTotal_of, φ.app_act]

/-- The map of the tensor products. -/
noncomputable def carrierMap : F.Carrier →ₛₗ[f] F'.Carrier :=
  TensorProduct.map (exteriorSemilinearMap f e) φ.totalMap

theorem carrierMap_tmul (a : ExteriorAlgebra C E) (v : F.Total) :
    φ.carrierMap (a ⊗ₜ v) =
      exteriorSemilinearMap f e a ⊗ₜ φ.totalMap v :=
  rfl

theorem carrierMap_wedge (x : E) (y : F.Carrier) :
    φ.carrierMap (F.wedge x y) = F'.wedge (e x) (φ.carrierMap y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a v =>
    rw [wedge_tmul, carrierMap_tmul, carrierMap_tmul, wedge_tmul, exteriorSemilinearMap_ι_mul]

theorem carrierMap_multiply (x : E) (y : F.Carrier) :
    φ.carrierMap (F.multiply x y) = F'.multiply (e x) (φ.carrierMap y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a v => rw [multiply_tmul, carrierMap_tmul, carrierMap_tmul, multiply_tmul, totalMap_act]

/-- The map commutes with the differentials. -/
theorem carrierMap_d (y : F.Carrier) : φ.carrierMap (F.d y) = F'.d (φ.carrierMap y) := by
  induction y using F.wedge_induction with
  | one v => rw [d_one_tmul, map_zero, carrierMap_tmul, exteriorSemilinearMap_one, d_one_tmul]
  | add a b ha hb => simp only [map_add, ha, hb]
  | wedge x y hy =>
    rw [d_wedge, carrierMap_wedge, d_wedge, map_sub, carrierMap_multiply, carrierMap_wedge, hy]

/-- The map commutes with contractions by forms that agree. -/
theorem carrierMap_contract {ψ : Module.Dual C E} {ψ' : Module.Dual C' E'}
    (h : ∀ x, ψ' (e x) = f (ψ x)) (y : F.Carrier) :
    φ.carrierMap (F.contract ψ y) = F'.contract ψ' (φ.carrierMap y) := by
  induction y using F.wedge_induction with
  | one v => rw [contract_one_tmul, map_zero, carrierMap_tmul, exteriorSemilinearMap_one, contract_one_tmul]
  | add a b ha hb => simp only [map_add, ha, hb]
  | wedge x y hy =>
    rw [contract_wedge, carrierMap_wedge, contract_wedge, map_sub, map_smulₛₗ, carrierMap_wedge,
      hy, h]

/-- The map keeps the degrees. -/
theorem carrierMap_mem {n : ℤ} {y : F.Carrier} (hy : y ∈ F.piece n) :
    φ.carrierMap y ∈ F'.piece n := by
  refine F.piece_le (S := (F'.piece n).comap φ.carrierMap) (fun p a ha v => ?_) hy
  rw [Submodule.mem_comap, carrierMap_tmul, totalMap_of]
  exact F'.tmul_mem_piece (exteriorRingHom_mem f e.toAddMonoidHom e.map_smulₛₗ ha) rfl _

/-- Maps composing to a map give maps of the sums composing to its map. -/
theorem carrierMap_comp {g : C' →+* C''} {e' : E' →ₛₗ[g] E''} (χ : Hom F' F'' g e')
    {h : C →+* C''} {d : E →ₛₗ[h] E''} (ω : Hom F F'' h d) (he : ∀ x, d x = e' (e x))
    (happ : ∀ m v, ω.app m v = χ.app m (φ.app m v)) (y : F.Carrier) :
    ω.carrierMap y = χ.carrierMap (φ.carrierMap y) := by
  induction y using F.wedge_induction with
  | one v =>
    simp only [carrierMap_tmul, exteriorSemilinearMap_one]
    congr 1
    induction v using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | of m v =>
      rw [← DirectSum.lof_eq_of C, totalMap_of, totalMap_of, totalMap_of, happ]
  | add a b ha hb => simp only [map_add, ha, hb]
  | wedge x y hy => rw [carrierMap_wedge, carrierMap_wedge, carrierMap_wedge, hy, he]

/-- The map of identities is the identity. -/
theorem carrierMap_id {g : C →+* C} {d : E →ₛₗ[g] E} (ω : Hom F F g d) (he : ∀ x, d x = x)
    (happ : ∀ m v, ω.app m v = v) (y : F.Carrier) : ω.carrierMap y = y := by
  induction y using F.wedge_induction with
  | one v =>
    rw [carrierMap_tmul, exteriorSemilinearMap_one]
    congr 1
    induction v using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | of m v => rw [← DirectSum.lof_eq_of C, totalMap_of, happ]
  | add a b ha hb => simp only [map_add, ha, hb]
  | wedge x y hy => rw [carrierMap_wedge, hy, he]

section Koszul

variable {k : Type u} [CommRing k] [Algebra k C] [Algebra k C'] [Algebra k C'']
  {W W' W'' : Type u} [AddCommGroup W] [Module C W] [Module k W] [IsScalarTower k C W]
  [AddCommGroup W'] [Module C' W'] [Module k W'] [IsScalarTower k C' W']
  [AddCommGroup W''] [Module C'' W''] [Module k W''] [IsScalarTower k C'' W'']
  {pair : W →ₗ[C] Module.Dual C E} {pair' : W' →ₗ[C'] Module.Dual C' E'}
  {pair'' : W'' →ₗ[C''] Module.Dual C'' E''}

/-- The map is semilinear for the exterior algebras. -/
theorem carrierMap_act (w : W →+ W') (hw : ∀ c x, w (c • x) = f c • w x)
    (hpair : ∀ z x, pair' (w z) (e x) = f (pair z x)) (a : ExteriorAlgebra C W) (y : F.Carrier) :
    φ.carrierMap ((F.exteriorAction pair).act a y) =
      (F'.exteriorAction pair').act (exteriorRingHom f w hw a) (φ.carrierMap y) := by
  induction a using CliffordAlgebra.induction generalizing y with
  | algebraMap c =>
    rw [exteriorRingHom_algebraMap, AlgHom.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smulₛₗ]
  | ι z =>
    rw [exteriorRingHom_ι, ExteriorAction.act_ι, ExteriorAction.act_ι]
    exact φ.carrierMap_contract (hpair z) y
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

variable {g : C →ₐ[k] C'} {e₀ : E →ₛₗ[g.toRingHom] E'} (φ₀ : Hom F F' g.toRingHom e₀)
  (w : W →+ W') (hw : ∀ c x, w (c • x) = g c • w x)
  (hpair : ∀ z x, pair' (w z) (e₀ x) = g (pair z x))

/-- **The map of Koszul duals** over the map of exterior algebras. -/
noncomputable def koszulMap :
    (⟨(exteriorDG k C W).obj, F.koszulDual pair k⟩ : DGModuleOver.{u} k) ⟶
      ⟨(exteriorDG k C' W').obj, F'.koszulDual pair' k⟩ :=
  DGModuleOver.homMk (exteriorMap g w hw).hom φ₀.carrierMap.toAddMonoidHom
    (fun a y => φ₀.carrierMap_act w hw hpair a y) (fun hy => φ₀.carrierMap_mem hy)
    (fun y => φ₀.carrierMap_d y)

theorem koszulMap_apply (y : F.Carrier) :
    (φ₀.koszulMap w hw hpair).apply y = φ₀.carrierMap y :=
  rfl

/-- The map of identities is the identity. -/
theorem koszulMap_id {a : C →ₐ[k] C} {d : E →ₛₗ[a.toRingHom] E} (ω : Hom F F a.toRingHom d)
    (v : W →+ W) (hv : ∀ c x, v (c • x) = a c • v x)
    (hω : ∀ z x, pair (v z) (d x) = a (pair z x)) (ha : ∀ c, a c = c) (hvz : ∀ z, v z = z)
    (he : ∀ x, d x = x) (happ : ∀ m y, ω.app m y = y) :
    ω.koszulMap v hv hω = 𝟙 _ :=
  have h : (exteriorMap a v hv).hom = 𝟙 (exteriorDG k C W).obj :=
    congrArg (fun F : exteriorDG k C W ⟶ exteriorDG k C W => F.hom) (exteriorMap_id a v hv ha hvz)
  DGModuleOver.hom_ext h (ω.carrierMap_id he happ)

/-- The map of a composite is the composite of the maps. -/
theorem koszulMap_comp {b : C' →ₐ[k] C''} {e' : E' →ₛₗ[b.toRingHom] E''}
    (χ : Hom F' F'' b.toRingHom e') (w' : W' →+ W'') (hw' : ∀ c x, w' (c • x) = b c • w' x)
    (hpair' : ∀ z x, pair'' (w' z) (e' x) = b (pair' z x)) {a : C →ₐ[k] C''}
    {d : E →ₛₗ[a.toRingHom] E''} (ω : Hom F F'' a.toRingHom d) (v : W →+ W'')
    (hv : ∀ c x, v (c • x) = a c • v x) (hω : ∀ z x, pair'' (v z) (d x) = a (pair z x))
    (ha : ∀ c, a c = b (g c)) (hvz : ∀ z, v z = w' (w z)) (he : ∀ x, d x = e' (e₀ x))
    (happ : ∀ m y, ω.app m y = χ.app m (φ₀.app m y)) :
    φ₀.koszulMap w hw hpair ≫ χ.koszulMap w' hw' hpair' = ω.koszulMap v hv hω :=
  have h : (exteriorMap g w hw).hom ≫ (exteriorMap b w' hw').hom = (exteriorMap a v hv).hom :=
    congrArg (fun F : exteriorDG k C W ⟶ exteriorDG k C'' W'' => F.hom)
      (exteriorMap_comp hw b w' hw' a v hv ha hvz)
  DGModuleOver.hom_ext h fun y => (φ₀.carrierMap_comp χ ω he happ y).symm

end Koszul

end Hom

end GradedAction

end DerivedGeometry.SupportConditions
