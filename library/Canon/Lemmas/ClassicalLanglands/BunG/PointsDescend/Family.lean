/-
Families of torsors on a two-chart curve descend to parameter rings of finite type.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.BaseChange
import Canon.Lemmas.ClassicalLanglands.BunG.PointsDescend.Torsor
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.Basic

/-!
# Families over subalgebras of the parameters

For a linearly reductive group each family of torsors on a two-chart curve over `R` comes from a
subalgebra of `R` of finite type.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_descend`: families descend.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)

universe u

namespace ClassicalLanglands.BunG

open ClassicalLanglands.Picard (TwoChartCurve)

variable {k : Type u} [Field k] {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R']

/-- An injective map of parameters stays injective over a chart. -/
theorem map_id_injective (A : Type u) [CommRing A] [Algebra k A] (f : R' →ₐ[k] R)
    (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id k A)) := by
  have h : ∀ x, Algebra.TensorProduct.map f (AlgHom.id k A) x = f.toLinearMap.rTensor A x :=
    fun x ↦ by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul r a => simp
      | add x y hx hy => simp only [map_add, hx, hy]
  intro x y hxy
  rw [h, h] at hxy
  exact Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf hxy

/-- Finitely many functions over a chart are defined over all large enough subalgebras. -/
theorem exists_fg_subset_range (A : Type u) [CommRing A] [Algebra k A]
    (s : Finset (R ⊗[k] A)) :
    ∃ S₀ : Subalgebra k R, S₀.FG ∧ ∀ S, S₀ ≤ S →
      (s : Set (R ⊗[k] A)) ⊆ Set.range (Algebra.TensorProduct.map S.val (AlgHom.id k A)) := by
  obtain ⟨V, hV, hs⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    (s : Set (R ⊗[k] A)) s.finite_toSet
  obtain ⟨W, hW⟩ := (Module.Finite.iff_fg.mp hV : V.FG)
  refine ⟨Algebra.adjoin k (W : Set R), ⟨W, rfl⟩, fun S hS x hx ↦ ?_⟩
  have hVS : V ≤ Subalgebra.toSubmodule S := by
    rw [← hW]
    exact Submodule.span_le.mpr fun r hr ↦ hS (Algebra.subset_adjoin hr)
  obtain ⟨t, rfl⟩ := hs hx
  clear hx
  refine ⟨(Submodule.inclusion hVS).rTensor A t, ?_⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v a => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}

namespace TwoChartTorsor

/-- Changes of parameters compose over a chart. -/
theorem map_map_id {S A : Type u} [CommRing S] [Algebra k S] [CommRing A] [Algebra k A]
    {f : R' →ₐ[k] R} {g : S →ₐ[k] R'} {h : S →ₐ[k] R} (e : ∀ x, f (g x) = h x) (x : S ⊗[k] A) :
    Algebra.TensorProduct.map h (AlgHom.id k A) x = Algebra.TensorProduct.map f (AlgHom.id k A)
      (Algebra.TensorProduct.map g (AlgHom.id k A) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r a => simp [e]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
  {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)

variable [Algebra.FinitePresentation k H]

include hc hμ htop in
/-- Every family comes from a subalgebra of finite type of its parameters. -/
theorem exists_descend (T : TwoChartTorsor H C R) :
    ∃ (S : Subalgebra k R) (T' : TwoChartTorsor H C S), S.FG ∧ Nonempty (Hom S.val T' T) := by
  obtain ⟨s₀, hs₀⟩ := AffineTorsor.exists_finset_hom hc hμ htop T.P₀
  obtain ⟨s₁, hs₁⟩ := AffineTorsor.exists_finset_hom hc hμ htop T.P₁
  obtain ⟨S₀, fg₀, hS₀⟩ := exists_fg_subset_range C.A₀ s₀
  obtain ⟨S₁, fg₁, hS₁⟩ := exists_fg_subset_range C.A₁ s₁
  let S' := S₀ ⊔ S₁
  obtain ⟨P₀, ⟨j₀⟩⟩ := hs₀ _ _ (map_id_injective C.A₀ S'.val Subtype.val_injective)
    (hS₀ S' le_sup_left)
  obtain ⟨P₁, ⟨j₁⟩⟩ := hs₁ _ _ (map_id_injective C.A₁ S'.val Subtype.val_injective)
    (hS₁ S' le_sup_right)
  obtain ⟨s, hs⟩ := (T.ι₀.comp j₀ (χ := ((C.res₀ R).restrictScalars k).comp
    (Algebra.TensorProduct.map S'.val (AlgHom.id k C.A₀))) fun _ ↦ rfl).exists_finset_factor
    (T.ι₁.comp j₁ (χ := ((C.res₁ R).restrictScalars k).comp
      (Algebra.TensorProduct.map S'.val (AlgHom.id k C.A₁))) fun _ ↦ rfl)
  obtain ⟨S₂, fg₂, hS₂⟩ := exists_fg_subset_range C.A s
  let S := S' ⊔ S₂
  let i : S' →ₐ[k] S := Subalgebra.inclusion (le_sup_left : S' ≤ S)
  have hw : ∀ {A : Type u} [CommRing A] [Algebra k A] (x : S' ⊗[k] A),
      Algebra.TensorProduct.map S'.val (AlgHom.id k A) x = Algebra.TensorProduct.map S.val
        (AlgHom.id k A) (Algebra.TensorProduct.map i (AlgHom.id k A) x) :=
    fun x ↦ map_map_id (g := i) (fun _ ↦ rfl) x
  let b₀ := P₀.baseChangeHom (Algebra.TensorProduct.map i (AlgHom.id k C.A₀))
  let b₁ := P₁.baseChangeHom (Algebra.TensorProduct.map i (AlgHom.id k C.A₁))
  obtain ⟨e₀, he₀, -⟩ :=
    b₀.existsUnique_extend (χ := Algebra.TensorProduct.map S.val (AlgHom.id k C.A₀)) hw j₀
  obtain ⟨e₁, he₁, -⟩ :=
    b₁.existsUnique_extend (χ := Algebra.TensorProduct.map S.val (AlgHom.id k C.A₁)) hw j₁
  let P := (P₀.baseChange (Algebra.TensorProduct.map i (AlgHom.id k C.A₀))).baseChange
    ((C.res₀ S).restrictScalars k)
  let b := (P₀.baseChange (Algebra.TensorProduct.map i (AlgHom.id k C.A₀))).baseChangeHom
    ((C.res₀ S).restrictScalars k)
  obtain ⟨e, he, -⟩ := b.existsUnique_extend
    (χ := Algebra.TensorProduct.map S.val (AlgHom.id k C.A))
    (χ' := ((C.res₀ R).restrictScalars k).comp
      (Algebra.TensorProduct.map S.val (AlgHom.id k C.A₀)))
    (fun x ↦ (map_res C.i₀ S.val x).symm) (T.ι₀.comp e₀ fun _ ↦ rfl)
  obtain ⟨g, hg⟩ := hs _ _ P e (map_id_injective C.A S.val Subtype.val_injective) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨b.toAlgHom (b₀.toAlgHom x),
        (DFunLike.congr_fun he (b₀.toAlgHom x)).trans
          (congrArg T.ι₀.toAlgHom (DFunLike.congr_fun he₀ x))⟩)
    (hS₂ S le_sup_right)
    (((C.res₁ S).restrictScalars k).comp (Algebra.TensorProduct.map i (AlgHom.id k C.A₁)))
    fun x ↦ ((map_res C.i₁ S.val _).trans (congrArg (C.res₁ R) (hw x).symm)).symm
  obtain ⟨ι₁, hι₁, -⟩ :=
    b₁.existsUnique_extend (χ := (C.res₁ S).restrictScalars k) (fun _ ↦ rfl) g
  refine ⟨S, ⟨_, _, P, b, ι₁⟩, (fg₀.sup fg₁).sup fg₂, ⟨⟨e₀.toAlgHom, e₁.toAlgHom, e.toAlgHom,
    e₀.map_algebraMap, e₁.map_algebraMap, e.map_algebraMap, e₀.isEquivariant, e₁.isEquivariant,
    e.isEquivariant, he, congrArg AffineTorsor.Hom.toAlgHom (b₁.extend_unique
      (e := e.comp ι₁ (χ := ((C.res₁ R).restrictScalars k).comp
        (Algebra.TensorProduct.map S.val (AlgHom.id k C.A₁)))
        fun x ↦ (map_res C.i₁ S.val x).symm)
      (e' := T.ι₁.comp e₁ fun _ ↦ rfl) ?_)⟩⟩⟩
  exact AlgHom.ext fun x ↦ (congrArg e.toAlgHom (DFunLike.congr_fun hι₁ x)).trans
    ((DFunLike.congr_fun hg x).trans (congrArg T.ι₁.toAlgHom (DFunLike.congr_fun he₁ x).symm))

end TwoChartTorsor

end ClassicalLanglands.BunG

end
