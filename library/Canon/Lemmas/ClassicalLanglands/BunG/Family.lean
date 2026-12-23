/-
Families of torsors on a curve as pairs of torsor algebras over two charts.
-/
import Canon.Lemmas.AffineGroup.Torsor.Frame
import Canon.Lemmas.AffineGroup.Torsor.Hom
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Curve

/-!
# Torsors on a curve over an affine base, on two charts

For a two-chart curve `C` over `k` and `G = Spec H` a family over `R` of `G`-torsors on the curve
is a torsor algebra over each of the rings `R ⊗ A₀`, `R ⊗ A₁`, `R ⊗ A`, with equivariant
restriction maps; these are then base changes. A comatrix `c` of `H` gives the vector bundle with
rows `v`, `ρ (v j) = ∑ v i ⊗ c i j`, and a twist `m` its Čech complex `(p, q) ↦ p - tᵐ q`. A
frame of the twisted bundle is a family of global sections through which every one is written
uniquely.

* `HopfAlgebra.AffineTorsor.rows`: the bundle of a comatrix of an affine torsor.
* `ClassicalLanglands.BunG.TwoChartTorsor`, `ClassicalLanglands.BunG.TwoChartTorsor.Hom`: families
  of torsors on the curve and maps over maps of the parameter rings.
* `ClassicalLanglands.BunG.TwoChartTorsor.cech`, `ClassicalLanglands.BunG.TwoChartTorsor.IsFrame`:
  the Čech complex of an associated bundle and frames of its sections.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] [CommRing B'] [Algebra k B']

variable {n : ℕ} (c : Fin n → Fin n → H)

/-- The sections of the bundle associated with a comatrix. -/
def rows (P : AffineTorsor k H B) : Submodule B (Fin n → P) :=
  P.isAlgebraCoaction.equivariantRows c P.isTorsor.isInvariantOver

variable {c}

/-- A map of torsors carries sections to sections. -/
theorem Hom.comp_mem_rows {φ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (f : Hom φ P P') {v : Fin n → P} (hv : v ∈ P.rows c) : f.toAlgHom ∘ v ∈ P'.rows c := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
  have h := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hv j
  rw [Function.comp_apply, ← AlgHom.toLinearMap_apply, ← f.isEquivariant.apply, h, map_sum]
  simp

/-- The map of sections of the associated bundles induced by a map of torsors. -/
def Hom.mapRows {φ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (f : Hom φ P P') : P.rows c →ₗ[k] P'.rows c where
  toFun v := ⟨f.toAlgHom ∘ v, f.comp_mem_rows v.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add f.toAlgHom _ _)
  map_smul' r _ := Subtype.ext (funext fun _ ↦ _root_.map_smul f.toAlgHom r _)

/-- The map of sections is semilinear. -/
theorem Hom.mapRows_smul {φ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (f : Hom φ P P') (b : B) (v : P.rows c) : f.mapRows (b • v) = φ b • f.mapRows v :=
  Subtype.ext (funext fun j ↦ by simp [mapRows, Algebra.smul_def, f.map_algebraMap])

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG

variable {k : Type u} [Field k]

/-- A family over `R` of torsors under `Spec H` on a two-chart curve. -/
structure TwoChartTorsor (H : Type u) [CommRing H] [HopfAlgebra k H] (C : TwoChartCurve k)
    (R : Type u) [CommRing R] [Algebra k R] where
  /-- The torsor over the first chart. -/
  P₀ : AffineTorsor k H (R ⊗[k] C.A₀)
  /-- The torsor over the second chart. -/
  P₁ : AffineTorsor k H (R ⊗[k] C.A₁)
  /-- The torsor over the overlap. -/
  P : AffineTorsor k H (R ⊗[k] C.A)
  /-- Restriction from the first chart. -/
  ι₀ : AffineTorsor.Hom ((C.res₀ R).restrictScalars k) P₀ P
  /-- Restriction from the second chart. -/
  ι₁ : AffineTorsor.Hom ((C.res₁ R).restrictScalars k) P₁ P

namespace TwoChartTorsor

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R'']
  [Algebra k R'']

/-- A map of families over a map of the parameter rings; it makes the target the base change of
the source. -/
@[ext]
structure Hom (f : R →ₐ[k] R') (T : TwoChartTorsor H C R) (T' : TwoChartTorsor H C R') where
  /-- The map over the first chart. -/
  map₀ : T.P₀ →ₐ[k] T'.P₀
  /-- The map over the second chart. -/
  map₁ : T.P₁ →ₐ[k] T'.P₁
  /-- The map over the overlap. -/
  map : T.P →ₐ[k] T'.P
  map_algebraMap₀ : ∀ b, map₀ (algebraMap _ T.P₀ b) =
    algebraMap _ T'.P₀ (Algebra.TensorProduct.map f (AlgHom.id k C.A₀) b)
  map_algebraMap₁ : ∀ b, map₁ (algebraMap _ T.P₁ b) =
    algebraMap _ T'.P₁ (Algebra.TensorProduct.map f (AlgHom.id k C.A₁) b)
  map_algebraMap : ∀ b, map (algebraMap _ T.P b) =
    algebraMap _ T'.P (Algebra.TensorProduct.map f (AlgHom.id k C.A) b)
  isEquivariant₀ : T.P₀.coaction.IsEquivariant T'.P₀.coaction map₀.toLinearMap
  isEquivariant₁ : T.P₁.coaction.IsEquivariant T'.P₁.coaction map₁.toLinearMap
  isEquivariant : T.P.coaction.IsEquivariant T'.P.coaction map.toLinearMap
  comm₀ : map.comp T.ι₀.toAlgHom = T'.ι₀.toAlgHom.comp map₀
  comm₁ : map.comp T.ι₁.toAlgHom = T'.ι₁.toAlgHom.comp map₁

namespace Hom

variable {f : R →ₐ[k] R'} {g : R' →ₐ[k] R''} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'} {T'' : TwoChartTorsor H C R''}

/-- The component on the first chart. -/
def hom₀ (h : Hom f T T') :
    AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k C.A₀)) T.P₀ T'.P₀ :=
  ⟨h.map₀, h.isEquivariant₀, h.map_algebraMap₀⟩

/-- The component on the second chart. -/
def hom₁ (h : Hom f T T') :
    AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k C.A₁)) T.P₁ T'.P₁ :=
  ⟨h.map₁, h.isEquivariant₁, h.map_algebraMap₁⟩

/-- The component on the overlap. -/
def homOverlap (h : Hom f T T') :
    AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k C.A)) T.P T'.P :=
  ⟨h.map, h.isEquivariant, h.map_algebraMap⟩

variable (T) in
/-- The identity. -/
def id : Hom (AlgHom.id k R) T T where
  map₀ := AlgHom.id k T.P₀
  map₁ := AlgHom.id k T.P₁
  map := AlgHom.id k T.P
  map_algebraMap₀ b := by simp
  map_algebraMap₁ b := by simp
  map_algebraMap b := by simp
  isEquivariant₀ := LinearMap.ext fun x ↦ by simp
  isEquivariant₁ := LinearMap.ext fun x ↦ by simp
  isEquivariant := LinearMap.ext fun x ↦ by simp
  comm₀ := rfl
  comm₁ := rfl

/-- The composite of two maps. -/
def comp (h' : Hom g T' T'') (h : Hom f T T') : Hom (g.comp f) T T'' where
  map₀ := h'.map₀.comp h.map₀
  map₁ := h'.map₁.comp h.map₁
  map := h'.map.comp h.map
  map_algebraMap₀ b := by
    rw [AlgHom.comp_apply, h.map_algebraMap₀, h'.map_algebraMap₀, ← AlgHom.comp_apply
      (Algebra.TensorProduct.map g (AlgHom.id k C.A₀)), ← Algebra.TensorProduct.map_comp,
      AlgHom.comp_id]
  map_algebraMap₁ b := by
    rw [AlgHom.comp_apply, h.map_algebraMap₁, h'.map_algebraMap₁, ← AlgHom.comp_apply
      (Algebra.TensorProduct.map g (AlgHom.id k C.A₁)), ← Algebra.TensorProduct.map_comp,
      AlgHom.comp_id]
  map_algebraMap b := by
    rw [AlgHom.comp_apply, h.map_algebraMap, h'.map_algebraMap, ← AlgHom.comp_apply
      (Algebra.TensorProduct.map g (AlgHom.id k C.A)), ← Algebra.TensorProduct.map_comp,
      AlgHom.comp_id]
  isEquivariant₀ := by
    rw [AlgHom.comp_toLinearMap]
    exact h'.isEquivariant₀.comp h.isEquivariant₀
  isEquivariant₁ := by
    rw [AlgHom.comp_toLinearMap]
    exact h'.isEquivariant₁.comp h.isEquivariant₁
  isEquivariant := by
    rw [AlgHom.comp_toLinearMap]
    exact h'.isEquivariant.comp h.isEquivariant
  comm₀ := by rw [AlgHom.comp_assoc, h.comm₀, ← AlgHom.comp_assoc, h'.comm₀, AlgHom.comp_assoc]
  comm₁ := by rw [AlgHom.comp_assoc, h.comm₁, ← AlgHom.comp_assoc, h'.comm₁, AlgHom.comp_assoc]

end Hom

variable {n : ℕ} (c : Fin n → Fin n → H) (T : TwoChartTorsor H C R)

/-- The Čech differential `(p, q) ↦ p - tᵐ q` of the bundle of a comatrix twisted by `m`. -/
def cech (m : ℤ) : T.P₀.rows c × T.P₁.rows c →ₗ[k] T.P.rows c where
  toFun x := T.ι₀.mapRows x.1 - (↑(C.coord R ^ m) : R ⊗[k] C.A) • T.ι₁.mapRows x.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]; abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub,
      smul_comm r (↑(C.coord R ^ m) : R ⊗[k] C.A)]

/-- The global sections of the twisted bundle. -/
abbrev sections (m : ℤ) : Submodule k (T.P₀.rows c × T.P₁.rows c) :=
  LinearMap.ker (T.cech c m)

/-- Scaling of pairs of sections by the parameter ring. -/
def baseSMul (r : R) (x : T.P₀.rows c × T.P₁.rows c) : T.P₀.rows c × T.P₁.rows c :=
  ((r ⊗ₜ[k] (1 : C.A₀)) • x.1, (r ⊗ₜ[k] (1 : C.A₁)) • x.2)

/-- A family of sections is a frame if every section is a unique combination of it with
coefficients in the parameter ring. -/
structure IsFrame (m : ℤ) {a : ℕ} (v : Fin a → T.P₀.rows c × T.P₁.rows c) : Prop where
  /-- The members are global sections. -/
  mem : ∀ i, v i ∈ T.sections c m
  /-- Every global section has unique coordinates. -/
  existsUnique : ∀ x ∈ T.sections c m, ∃! r : Fin a → R, ∑ i, T.baseSMul c (r i) (v i) = x

variable {c T}

/-- The map of pairs of sections induced by a map of families. -/
def Hom.mapPair {f : R →ₐ[k] R'} {T' : TwoChartTorsor H C R'} (h : Hom f T T') :
    T.P₀.rows c × T.P₁.rows c →ₗ[k] T'.P₀.rows c × T'.P₁.rows c :=
  h.hom₀.mapRows.prodMap h.hom₁.mapRows

end TwoChartTorsor

end ClassicalLanglands.BunG
