/-
Associated bundles after an extension of the field.
-/
import Canon.ClassicalLanglands.AssociatedBundle
import Canon.Lemmas.ClassicalLanglands.Semistable.AdjointExtension.Coaction

/-!
# Associated bundles after an extension of the field

Let `G = Spec H` be an affine group over a field `k` and `K` a field over `k`.  Let `P₁` with an
action of `G_K` map equivariantly to `P` with an action of `G`.  Equivariant functions on `P` with
values in a representation `V` pull back to equivariant functions on `P₁` with values in a
representation `W` of `G_K` to which `V` maps.

## Main definitions

* `FieldExtension.bundleMap`: the map from the associated bundle of `V` to that of `W`.

## Main results

* `FieldExtension.span_sectionMap`: spanning functions pull back to spanning functions, when `V`
  spans `W`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry
open ClassicalLanglands

namespace FieldExtension

section Sections

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K] {Z Z' : Scheme.{u}}
  {z : Z ⟶ Spec (.of k)} {z' : Z' ⟶ Spec (.of K)}

/-- The pullback of functions along a map of schemes over two rings. -/
def ringMap (z : Z ⟶ Spec (.of k)) (z' : Z' ⟶ Spec (.of K)) (g : Z' ⟶ Z) {W : Z.Opens}
    {W' : Z'.Opens} (e : W' ≤ g ⁻¹ᵁ W) : overSections z W →+* overSections z' W' :=
  (g.appLE W W' e).hom

/-- Along such a map constants go to constants. -/
theorem ringMap_algebraMap (g : Z' ⟶ Z)
    (hg : g ≫ z = z' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) {W : Z.Opens}
    {W' : Z'.Opens} (e : W' ≤ g ⁻¹ᵁ W) (r : k) :
    ringMap z z' g e (algebraMap k _ r) = algebraMap K _ (algebraMap k K r) := by
  have h1 : ((Scheme.ΓSpecIso (.of k)).inv ≫ z.appLE ⊤ W le_top) ≫ g.appLE W W' e =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (g ≫ z).appLE ⊤ W' le_top :=
    (Category.assoc _ _ _).trans (congrArg _ (Scheme.Hom.appLE_comp_appLE g z _ _ _ _ e))
  have h2 : CommRingCat.ofHom (algebraMap k K) ≫ (Scheme.ΓSpecIso (.of K)).inv ≫
      z'.appLE ⊤ W' le_top = (Scheme.ΓSpecIso (.of k)).inv ≫
        (z' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))).appLE ⊤ W' le_top := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z'.appLE ⊤ W' le_top)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k K)))).trans
        ((Category.assoc _ _ _).trans (congrArg _ ?_)))
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  have h3 := h1.trans (Eq.trans (by simp only [hg]) h2.symm)
  exact congrArg (fun φ => φ.hom r) h3

/-- The pullback of functions along a map over an extension of the scalars is semilinear. -/
def extendMap (g : Z' ⟶ Z) (hg : g ≫ z = z' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))
    {W : Z.Opens} {W' : Z'.Opens} (e : W' ≤ g ⁻¹ᵁ W) :
    overSections z W →ₛₗ[algebraMap k K] overSections z' W' where
  toFun := ringMap z z' g e
  map_add' := map_add _
  map_smul' r x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ringMap_algebraMap g hg]

/-- The pullback of functions preserves products. -/
theorem extendMap_mul (g : Z' ⟶ Z)
    (hg : g ≫ z = z' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) {W : Z.Opens}
    {W' : Z'.Opens} (e : W' ≤ g ⁻¹ᵁ W) (x y : overSections z W) :
    extendMap g hg e (x * y) = extendMap g hg e x * extendMap g hg e y :=
  map_mul (ringMap z z' g e) x y

/-- Pulling functions back along the two sides of a commuting square, of which two parallel sides
extend the scalars, gives the same. -/
theorem extendMap_square {Z₁ Z'' : Scheme.{u}} {z₁ : Z₁ ⟶ Spec (.of k)} {z'' : Z'' ⟶ Spec (.of K)}
    (g₁ : Z₁ ⟶ Z) (hg₁ : g₁ ≫ z = z₁) (e₁ : Z'' ⟶ Z₁)
    (he₁ : e₁ ≫ z₁ = z'' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) (e₂ : Z' ⟶ Z)
    (he₂ : e₂ ≫ z = z' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) (g₂ : Z'' ⟶ Z')
    (hg₂ : g₂ ≫ z' = z'') (w : e₁ ≫ g₁ = g₂ ≫ e₂) {W : Z.Opens} {W₁ : Z₁.Opens} {W' : Z'.Opens}
    {W'' : Z''.Opens} (i₁ : W₁ ≤ g₁ ⁻¹ᵁ W) (i₁' : W'' ≤ e₁ ⁻¹ᵁ W₁) (i₂ : W' ≤ e₂ ⁻¹ᵁ W)
    (i₂' : W'' ≤ g₂ ⁻¹ᵁ W') (x : overSections z W) :
    extendMap e₁ he₁ i₁' (overMap g₁ hg₁ i₁ x) = overMap g₂ hg₂ i₂' (extendMap e₂ he₂ i₂ x) := by
  have h1 := Scheme.Hom.appLE_comp_appLE e₁ g₁ W W₁ W'' i₁ i₁'
  have h2 := Scheme.Hom.appLE_comp_appLE g₂ e₂ W W' W'' i₂ i₂'
  exact congrArg (fun φ => φ.hom x) (h1.trans (Eq.trans (by simp only [w]) h2.symm))

end Sections

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {K : Type u} [Field K]
  [Algebra k K]
variable {Y Y₁ P P₁ : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (f₁ : Y₁ ⟶ Spec (.of K))
  (π : P ⟶ Y) (π₁ : P₁ ⟶ Y₁)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)
  (α₁ : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[k] H)))) ⟶ P₁)
  (hα₁ : α₁ ≫ π₁ = pullback.fst _ _ ≫ π₁)
  (g : Y₁ ⟶ Y) (hg : g ≫ f = f₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))
  (q : P₁ ⟶ P) (hq : q ≫ π = π₁ ≫ g)

/-- The map `G_K ⟶ G`. -/
def groupProj (k H K : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K] :
    Spec (.of (K ⊗[k] H)) ⟶ Spec (.of H) :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H).toRingHom)

/-- The map of groups lies over the extension of the field. -/
theorem groupProj_comp : groupProj k H K ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) =
    Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[k] H))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
  rw [groupProj, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  simp

/-- The map `P₁ × G_K ⟶ P × G`. -/
def productMap : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[k] H)))) ⟶
    pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
  pullback.map _ _ _ _ q (groupProj k H K) (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (by rw [Category.assoc, ← hg, ← Category.assoc, ← hq, Category.assoc]) groupProj_comp.symm

/-- On the first factor the map of products is the map of spaces. -/
@[reassoc]
theorem productMap_fst : productMap (H := H) f f₁ π π₁ g hg q hq ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ q :=
  pullback.lift_fst _ _ _

/-- On the second factor the map of products is the map of groups. -/
@[reassoc]
theorem productMap_snd : productMap (H := H) f f₁ π π₁ g hg q hq ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ groupProj k H K :=
  pullback.lift_snd _ _ _

/-- The pullback of functions from `P` to `P₁`. -/
def totalMap (U : Y.Opens) :
    totalSections f π U →ₛₗ[algebraMap k K] totalSections f₁ π₁ (g ⁻¹ᵁ U) :=
  extendMap q (by rw [← Category.assoc, hq, Category.assoc, hg, Category.assoc]) (by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hq])

/-- The pullback of functions from `P × G` to `P₁ × G_K`. -/
def prodMap (U : Y.Opens) : productSections (H := H) f π U →ₛₗ[algebraMap k K]
    productSections (H := K ⊗[k] H) f₁ π₁ (g ⁻¹ᵁ U) :=
  extendMap (productMap f f₁ π π₁ g hg q hq)
    (by rw [productMap_fst_assoc, ← Category.assoc q, hq, Category.assoc, hg]; simp)
    (by
      rw [← Scheme.Hom.comp_preimage (productMap f f₁ π π₁ g hg q hq), productMap_fst,
        Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage q, hq]
      exact le_rfl)

/-- Pullback commutes with the pullback along the projections. -/
theorem prodMap_projMap (U : Y.Opens) (a : totalSections f π U) :
    prodMap (H := H) f f₁ π π₁ g hg q hq U (projMap f π U a) =
      projMap f₁ π₁ (g ⁻¹ᵁ U) (totalMap f f₁ π π₁ g hg q hq U a) :=
  extendMap_square (z'' := pullback.fst _ _ ≫ π₁ ≫ f₁) _ _ _ _ _ _ _ _
    (productMap_fst f f₁ π π₁ g hg q hq) _ _ _ _ a

variable (hequiv : α₁ ≫ q = productMap f f₁ π π₁ g hg q hq ≫ α)

include hequiv in
/-- Pullback commutes with the pullback along the actions. -/
theorem prodMap_actMap (U : Y.Opens) (a : totalSections f π U) :
    prodMap (H := H) f f₁ π π₁ g hg q hq U (actMap f π α hα U a) =
      actMap f₁ π₁ α₁ hα₁ (g ⁻¹ᵁ U) (totalMap f f₁ π π₁ g hg q hq U a) :=
  extendMap_square (z'' := pullback.fst _ _ ≫ π₁ ≫ f₁) _ _ _ _ _ _ _ _ hequiv.symm _ _ _ _ a

/-- The functions on the group, pulled back. -/
theorem extendMap_toSpecSections (b : H) :
    extendMap (z := Spec.map (CommRingCat.ofHom (algebraMap k H)))
      (z' := Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[k] H)))) (groupProj k H K)
      groupProj_comp (W := ⊤) (W' := ⊤) le_top (toSpecSections H b) =
        toSpecSections (K ⊗[k] H) (1 ⊗ₜ b) := by
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : H →ₐ[k] K ⊗[k] H).toRingHom)
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] at h
  exact (congrArg (fun φ => φ.hom b) h).symm

/-- Functions on the group pull back to functions on the group. -/
theorem prodMap_groupMap (U : Y.Opens) (b : H) :
    prodMap (H := H) f f₁ π π₁ g hg q hq U (groupMap f π U b) =
      groupMap f₁ π₁ (g ⁻¹ᵁ U) (1 ⊗ₜ b) := by
  rw [groupMap, groupMap, AlgHom.comp_apply, AlgHom.comp_apply, ← extendMap_toSpecSections]
  exact extendMap_square (z'' := pullback.fst _ _ ≫ π₁ ≫ f₁) _ _ _ _ _ _ _ _
    (productMap_snd f f₁ π π₁ g hg q hq) _ _ _ _ _

variable {V : FDComod.{u, u} k H} {W : FDComod.{u, u} K (K ⊗[k] H)} (φ : V →ₛₗ[algebraMap k K] W)
  (hφ : ∀ v, W.coact (φ v) = TensorProduct.map φ (extendFunction K) (V.coact v))

include hφ in
/-- The coactions at a point of the group correspond. -/
theorem evalCoact_extend (U : Y.Opens) (v : V) :
    evalCoact f₁ π₁ W (g ⁻¹ᵁ U) (φ v) =
      TensorProduct.map (prodMap f f₁ π π₁ g hg q hq U) φ (evalCoact f π V U v) := by
  simp only [evalCoact, LinearMap.comp_apply, hφ]
  induction V.coact v using TensorProduct.induction_on with
  | zero => simp
  | tmul w b => simp [prodMap_groupMap f f₁ π π₁ g hg q hq U b]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The pullback of functions with values in the representation. -/
def sectionMap (U : Y.Opens) : totalSections f π U ⊗[k] V →ₛₗ[algebraMap k K]
    totalSections f₁ π₁ (g ⁻¹ᵁ U) ⊗[K] W :=
  TensorProduct.map (totalMap f f₁ π π₁ g hg q hq U) φ

/-- The pullback is semilinear over the functions. -/
theorem sectionMap_smul (U : Y.Opens) (a : totalSections f π U) (s : totalSections f π U ⊗[k] V) :
    sectionMap f f₁ π π₁ g hg q hq φ U (a • s) =
      totalMap f f₁ π π₁ g hg q hq U a • sectionMap f f₁ π π₁ g hg q hq φ U s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul b v =>
    rw [smul_tmul', sectionMap, TensorProduct.map_tmul, TensorProduct.map_tmul, smul_tmul']
    exact congrArg (· ⊗ₜ[K] φ v) (extendMap_mul _ _ _ a b)
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

include hequiv hφ in
/-- The two sides of the condition of equivariance correspond. -/
theorem twist_sectionMap (U : Y.Opens) (s : totalSections f π U ⊗[k] V) :
    constTwist f₁ π₁ W (g ⁻¹ᵁ U) (sectionMap f f₁ π π₁ g hg q hq φ U s) =
        TensorProduct.map (prodMap f f₁ π π₁ g hg q hq U) φ (constTwist (H := H) f π V U s) ∧
      actTwist f₁ π₁ α₁ hα₁ W (g ⁻¹ᵁ U) (sectionMap f f₁ π π₁ g hg q hq φ U s) =
        TensorProduct.map (prodMap f f₁ π π₁ g hg q hq U) φ (actTwist f π α hα V U s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a v =>
    refine ⟨by simp [constTwist, sectionMap, prodMap_projMap], ?_⟩
    rw [sectionMap, TensorProduct.map_tmul, actTwist_tmul, actTwist_tmul,
      evalCoact_extend f f₁ π π₁ g hg q hq φ hφ,
      ← prodMap_actMap f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv]
    induction evalCoact f π V U v using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => 
      rw [smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul, smul_tmul']
      exact congrArg (· ⊗ₜ[K] φ w) (extendMap_mul _ _ _ _ b).symm
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

/-- Functions on the base pull back to functions on the base. -/
theorem totalMap_app (U : Y.Opens) (r : Γ(Y, U)) :
    totalMap f f₁ π π₁ g hg q hq U ((π.app U).hom r) =
      (π₁.app (g ⁻¹ᵁ U)).hom ((g.app U).hom r) := by
  have h : π.app U ≫ q.appLE (π ⁻¹ᵁ U) (π₁ ⁻¹ᵁ (g ⁻¹ᵁ U)) (by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hq]) =
        g.app U ≫ π₁.app (g ⁻¹ᵁ U) := by
    simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, hq]
  exact congrArg (fun φ => φ.hom r) h

/-- The pullback of functions commutes with restriction. -/
theorem totalMap_res {U U' : Y.Opens} (h : U' ≤ U) (a : totalSections f π U) :
    totalMap f f₁ π π₁ g hg q hq U' (totalRes f π h a) =
      totalRes f₁ π₁ (U := g ⁻¹ᵁ U) (U' := g ⁻¹ᵁ U') (fun _ hx => h hx)
        (totalMap f f₁ π π₁ g hg q hq U a) :=
  extendMap_square (z'' := π₁ ≫ f₁) _ _ _ _ _ _ _ _
    ((Category.comp_id q).trans (Category.id_comp q).symm) _ _ _ _ a

/-- The pullback of vector-valued functions commutes with restriction. -/
theorem sectionMap_res {U U' : Y.Opens} (h : U' ≤ U) (s : totalSections f π U ⊗[k] V) :
    sectionMap f f₁ π π₁ g hg q hq φ U' ((totalRes f π h).toLinearMap.rTensor V s) =
      (totalRes f₁ π₁ (U := g ⁻¹ᵁ U) (U' := g ⁻¹ᵁ U') fun _ hx => h hx).toLinearMap.rTensor W
        (sectionMap f f₁ π π₁ g hg q hq φ U s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v => exact congrArg (· ⊗ₜ[K] φ v) (totalMap_res f f₁ π π₁ g hg q hq h a)

/-- The pullback of equivariant functions. -/
def equivariantMap (U : Y.Opens) : equivariantSections f π α hα V U →+
    equivariantSections f₁ π₁ α₁ hα₁ W (g ⁻¹ᵁ U) where
  toFun s := ⟨sectionMap f f₁ π π₁ g hg q hq φ U s.1, by
    have h := twist_sectionMap f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv φ hφ U s.1
    exact h.1.trans ((congrArg _ s.2).trans h.2.symm)⟩
  map_zero' := Subtype.ext (map_zero (sectionMap f f₁ π π₁ g hg q hq φ U))
  map_add' a b := Subtype.ext (map_add (sectionMap f f₁ π π₁ g hg q hq φ U) a.1 b.1)

/-- The map of associated bundles along an equivariant map over an extension of the field. -/
def bundleMap : associatedBundle f π α hα V ⟶
    (Scheme.Modules.pushforward g).obj (associatedBundle f₁ π₁ α₁ hα₁ W) :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        (equivariantMap f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv φ hφ U.unop)
      naturality := fun _ _ i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s => Subtype.ext
        (sectionMap_res f f₁ π π₁ g hg q hq φ i.unop.le s.1)) }
    fun U r s => Subtype.ext ((sectionMap_smul f f₁ π π₁ g hg q hq φ U.unop _ s.1).trans
      (congrArg (· • _) (totalMap_app f f₁ π π₁ g hg q hq _ r)))⟩

/-- The pullback of functions preserves the unit. -/
theorem totalMap_one (U : Y.Opens) : totalMap f f₁ π π₁ g hg q hq U 1 = 1 :=
  map_one (ringMap (π ≫ f) (π₁ ≫ f₁) q _)

/-- **Spanning functions pull back to spanning functions**, when `V` spans `W`. -/
theorem span_sectionMap (hW : Submodule.span K (Set.range φ) = ⊤) {ι : Type*} [Fintype ι]
    {U : Y.Opens} {e : ι → totalSections f π U ⊗[k] V}
    (he : Submodule.span (totalSections f π U) (Set.range e) = ⊤) :
    Submodule.span (totalSections f₁ π₁ (g ⁻¹ᵁ U))
      (Set.range fun i => sectionMap f f₁ π π₁ g hg q hq φ U (e i)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul b w =>
    have hw : w ∈ Submodule.span K (Set.range φ) := hW ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | zero => rw [tmul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [tmul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [← smul_tmul, ← algebraMap_smul (totalSections f₁ π₁ (g ⁻¹ᵁ U)) c b, ← smul_tmul']
      exact Submodule.smul_mem _ _ hx
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
        (he ▸ Submodule.mem_top : (1 : totalSections f π U) ⊗ₜ[k] v ∈
          Submodule.span (totalSections f π U) (Set.range e))
      have h := congrArg (sectionMap f f₁ π π₁ g hg q hq φ U) hc
      simp only [map_sum, sectionMap_smul] at h
      have h' : b ⊗ₜ[K] φ v = b • sectionMap f f₁ π π₁ g hg q hq φ U (1 ⊗ₜ v) := by
        rw [sectionMap, TensorProduct.map_tmul, totalMap_one, smul_tmul', smul_eq_mul, mul_one]
      rw [h', ← h]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

end FieldExtension

end
