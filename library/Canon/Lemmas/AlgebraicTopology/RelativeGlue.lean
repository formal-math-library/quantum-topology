/-
A class of the first relative cohomology of a space made of two pieces, from classes of the
pieces.
-/
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.RelativeCohomology.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Gluing classes along a seam

Let a space `X` be the union of two embedded pieces which meet along a seam `Y`, and let an open
set around the seam retract onto it by a deformation which keeps each piece and fixes the seam.
Classes of the two pieces in the first relative cohomology with the same pull-back to the seam
are pull-backs of one class of `X`.  This is the existence half of the Mayer–Vietoris sequence of
a gluing, relative to base points.

## Main results

* `AlgebraicTopology.relativeCohomology.exists_map_eq_of_seam`: the glued class.
-/

universe u v w

open Set Topology CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X W W₁ W₂ Y : Type u} [TopologicalSpace X]
  [TopologicalSpace W] [TopologicalSpace W₁] [TopologicalSpace W₂] [TopologicalSpace Y]
  {A : Type v} [AddCommGroup A] [Module R A]

/-- A simplex in the image of an embedding is the image of a simplex. -/
private theorem exists_lift_simplex {ι : C(W, X)} (hι : IsEmbedding ι) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (h : ∀ s, SingularSimplex.toMap σ s ∈ range ι) : ∃ τ, singularSimplexMap n ι τ = σ := by
  choose f hf using h
  have hfc : Continuous f := hι.isInducing.continuous_iff.2 (by
    rw [show ι ∘ f = SingularSimplex.toMap σ from funext hf]
    exact (SingularSimplex.toMap σ).continuous)
  refine ⟨SingularSimplex.ofMap ⟨f, hfc⟩, SingularSimplex.ext_toMap fun s => ?_⟩
  rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap]
  exact hf s

/-- The cochain of `X` which is `φ` on the images of the simplices of `W` and zero elsewhere. -/
private def extendCochain {n : ℕ} (ι : C(W, X)) (φ : singularCochain W A n) :
    singularCochain X A n :=
  Function.extend (singularSimplexMap n ι) φ 0

private theorem extendCochain_apply {n : ℕ} {ι : C(W, X)} (hι : IsEmbedding ι)
    (φ : singularCochain W A n) (τ : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌) :
    extendCochain ι φ (singularSimplexMap n ι τ) = φ τ :=
  (singularSimplexMap_injective n hι.injective).extend_apply φ 0 τ

/-- A cochain which is a cocycle on the simplices in a subset satisfies the cocycle identity on
the faces of such a simplex. -/
private theorem coboundary_eq_zero_of_eq {ι : C(W, X)} {θ : singularCochain X A 1}
    {φ : singularCochain W A 1} (hφ : φ ∈ singularCocyclesB R W A 1)
    (hθ : ∀ τ, θ (singularSimplexMap 1 ι τ) = φ τ)
    (τ : (TopCat.toSSet.obj (TopCat.of W)) _⦋2⦌) :
    singularCoboundary R X A 1 θ (singularSimplexMap 2 ι τ) = 0 := by
  rw [singularCoboundary_one_apply, δ_singularSimplexMap, δ_singularSimplexMap,
    δ_singularSimplexMap, hθ, hθ, hθ, ← singularCoboundary_one_apply (R := R)]
  exact congrFun (LinearMap.mem_ker.1 hφ) τ

namespace relativeCohomology

variable {S : Set X} {S₁ : Set W₁} {S₂ : Set W₂} {T : Set Y}

/-- Two cocycles which agree on the simplices in the members of a family of sets whose
interiors cover the space are equal. -/
private theorem eq_of_small {𝒰 : Set (Set W)} (h𝒰 : ⋃ V ∈ 𝒰, interior V = univ)
    {φ ψ : singularCochain W A 1} (hφ : φ ∈ singularCocyclesB R W A 1)
    (hψ : ψ ∈ singularCocyclesB R W A 1)
    (h : ∀ σ, (∃ V ∈ 𝒰, ∀ s, SingularSimplex.toMap σ s ∈ V) → φ σ = ψ σ) : φ = ψ := by
  obtain ⟨ζ, hζ, hδ⟩ := (exists_small_cochain_operators (R := R) (A := A) h𝒰).2.2 0 (φ - ψ)
    (fun σ ⟨V, hV, hσ⟩ => by
      rw [Pi.sub_apply, h σ ⟨V, hV, fun s => hσ ⟨s, rfl⟩⟩, sub_self])
    (LinearMap.mem_ker.1 (Submodule.sub_mem _ hφ hψ))
  have hζ0 : ζ = 0 := funext fun v => by
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt v
    obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.1 (h𝒰.ge (mem_univ x))
    refine hζ _ ⟨V, hV, ?_⟩
    rintro _ ⟨s, rfl⟩
    change SingularSimplex.toMap (SingularSimplex.vertexAt x) s ∈ V
    rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]
    exact interior_subset hxV
  rw [hζ0, map_zero] at hδ
  exact sub_eq_zero.1 hδ.symm

/-- In a piece which a deformation onto a seam keeps, a cocycle is the sum of its pull-back
along the retraction and the coboundary of minus its values on the tracks of the points. -/
private theorem apply_eq_of_deformation {ι : C(W, X)} (hι : IsEmbedding ι)
    {φ : singularCochain W A 1} (hφ : φ ∈ singularCocyclesB R W A 1) {O : Set X}
    (H : C(unitInterval × O, X)) (h₀ : ∀ x : O, H (0, x) = x) (e : C(Y, W)) (π : C(O, Y))
    (h₁ : ∀ x : O, H (1, x) = ι (e (π x)))
    (hside : ∀ x : O, (x : X) ∈ range ι → ∀ t, H (t, x) ∈ range ι)
    (g : O → A) (hg : ∀ x : O, ∀ w w' : W, ∀ δ : Path w w', (x : X) ∈ range ι →
      (∀ t, ι (δ t) = H (t, x)) → g x = -φ (SingularSimplex.ofPath δ))
    {a b : O} (γ : Path a b) {w w' : W} (η : Path w w') (hη : ∀ t, ι (η t) = γ t) :
    φ (SingularSimplex.ofPath η) =
      φ (SingularSimplex.ofPath ((γ.map π.continuous).map e.continuous)) + (g b - g a) := by
  have hφ' : φ ∈ SingularCochain.oneCocyclesSubmodule R W A :=
    singularCocycles_one_eq R W A ▸ hφ
  have hc : φ ∈ SingularCochain.oneCocycles W A := hφ'
  choose f hf using fun q : unitInterval × unitInterval => hside (γ q.2) ⟨η q.2, hη q.2⟩ q.1
  have hfc : Continuous f := hι.isInducing.continuous_iff.2 (by
    rw [show ι ∘ f = fun q : unitInterval × unitInterval => H (q.1, γ q.2) from funext hf]
    exact H.continuous.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd)))
  let K : C(unitInterval × unitInterval, W) := ⟨f, hfc⟩
  have hK : ∀ q, ι (K q) = H (q.1, γ q.2) := hf
  have hK0 : ∀ s, K (0, s) = η s := fun s => hι.injective (by rw [hK, h₀, hη])
  have hK1 : ∀ s, K (1, s) = e (π (γ s)) := fun s => hι.injective (by rw [hK, h₁])
  have : ContractibleSpace ↥(Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : SimplyConnectedSpace (unitInterval × unitInterval) := inferInstance
  let bot : Path ((0, 0) : unitInterval × unitInterval) (0, 1) :=
    { toFun := fun s => (0, s), source' := rfl, target' := rfl }
  let left : Path ((0, 0) : unitInterval × unitInterval) (1, 0) :=
    { toFun := fun t => (t, 0), source' := rfl, target' := rfl }
  let top : Path ((1, 0) : unitInterval × unitInterval) (1, 1) :=
    { toFun := fun s => (1, s), source' := rfl, target' := rfl }
  let right : Path ((0, 1) : unitInterval × unitInterval) (1, 1) :=
    { toFun := fun t => (t, 1), source' := rfl, target' := rfl }
  have hhom := Path.Homotopic.map
    (SimplyConnectedSpace.paths_homotopic (bot.trans right) (left.trans top)) K
  rw [Path.map_trans, Path.map_trans] at hhom
  have hsum := SingularCochain.map_ofPath_eq_of_homotopic hc hhom
  rw [SingularCochain.map_ofPath_trans hc, SingularCochain.map_ofPath_trans hc] at hsum
  have hga : g a = -φ (SingularSimplex.ofPath (left.map K.continuous)) :=
    hg a _ _ _ ⟨η 0, (hη 0).trans (congrArg _ γ.source)⟩
      fun t => (hK _).trans (by simp [left])
  have hgb : g b = -φ (SingularSimplex.ofPath (right.map K.continuous)) :=
    hg b _ _ _ ⟨η 1, (hη 1).trans (congrArg _ γ.target)⟩
      fun t => (hK _).trans (by simp [right])
  have e1 : SingularSimplex.ofPath η = SingularSimplex.ofPath (bot.map K.continuous) :=
    SingularSimplex.ext_toMap fun z => by
      rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
      exact (hK0 _).symm
  have e2 : SingularSimplex.ofPath ((γ.map π.continuous).map e.continuous) =
      SingularSimplex.ofPath (top.map K.continuous) :=
    SingularSimplex.ext_toMap fun z => by
      rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
      exact (hK1 _).symm
  rw [e1, e2, hga, hgb, eq_sub_of_add_eq hsum]
  abel

/-- **A class from classes of two pieces.**  Let `X` be the union of the images of the
embeddings `ι₁` and `ι₂`, with closed images, let the open set `O` contain the intersection of
the images, and let `H` deform `O` into the seam, keeping each piece and fixing the intersection.
Classes of the pieces relative to the base sets with one pull-back to the seam are pull-backs of
one class of `X` relative to `S`, a set in which no two points are joined. -/
theorem exists_map_eq_of_seam {ι₁ : C(W₁, X)} {ι₂ : C(W₂, X)} (h₁ : IsClosedEmbedding ι₁)
    (h₂ : IsClosedEmbedding ι₂) (hm₁ : MapsTo ι₁ S₁ S) (hm₂ : MapsTo ι₂ S₂ S)
    (hcov : range ι₁ ∪ range ι₂ = univ) (hS : ∀ x y : S, Joined x y → x = y)
    (e₁ : C(Y, W₁)) (e₂ : C(Y, W₂)) (he : ∀ y, ι₁ (e₁ y) = ι₂ (e₂ y))
    {O : Set X} (hO : IsOpen O) (hOs : range ι₁ ∩ range ι₂ ⊆ O) (H : C(unitInterval × O, X))
    (hH₀ : ∀ x : O, H (0, x) = x) (π : C(O, Y)) (hH₁ : ∀ x : O, H (1, x) = ι₁ (e₁ (π x)))
    (hside₁ : ∀ x : O, (x : X) ∈ range ι₁ → ∀ t, H (t, x) ∈ range ι₁)
    (hside₂ : ∀ x : O, (x : X) ∈ range ι₂ → ∀ t, H (t, x) ∈ range ι₂)
    (hfix : ∀ x : O, (x : X) ∈ range ι₁ → (x : X) ∈ range ι₂ → ∀ t, H (t, x) = x)
    (ht₁ : MapsTo e₁ T S₁) (ht₂ : MapsTo e₂ T S₂) (hT : e₂ ⁻¹' S₂ ⊆ T)
    (he₂ : Function.Injective e₂)
    (c₁ : relativeCohomology R W₁ A S₁ 1) (c₂ : relativeCohomology R W₂ A S₂ 1)
    (hc : map R A 1 e₁ ht₁ c₁ = map R A 1 e₂ ht₂ c₂) :
    ∃ c : relativeCohomology R X A S 1, map R A 1 ι₁ hm₁ c = c₁ ∧ map R A 1 ι₂ hm₂ c = c₂ := by
  classical
  obtain ⟨φ₁, rfl⟩ := Submodule.Quotient.mk_surjective _ c₁
  obtain ⟨φ₂, rfl⟩ := Submodule.Quotient.mk_surjective _ c₂
  -- cocycles which agree on the seam
  rw [map_mk, map_mk, mk_eq_mk_iff] at hc
  obtain ⟨ψ, hψ, hψd⟩ := hc
  let ψ₂ : singularCochain W₂ A 0 := extendCochain e₂ ψ
  have hψ₂e : singularCochainMap R A 0 e₂ ψ₂ = ψ := funext fun v =>
    (singularSimplexMap_injective 0 he₂).extend_apply ψ 0 v
  have hψ₂ : ψ₂ ∈ relativeCochains R W₂ A S₂ 0 := mem_relativeCochains_iff_forall.2 fun v hv => by
    by_cases hex : ∃ u, singularSimplexMap 0 e₂ u = v
    · obtain ⟨u, rfl⟩ := hex
      exact ((singularSimplexMap_injective 0 he₂).extend_apply ψ 0 u).trans
        (mem_relativeCochains_iff_forall.1 hψ u fun s => hT (hv s))
    · exact Function.extend_apply' _ _ _ hex
  have hφ₂' : (φ₂ : singularCochain W₂ A 1) + singularCoboundary R W₂ A 0 ψ₂ ∈
      relativeCocycles R W₂ A S₂ 1 :=
    add_mem φ₂.2 (relativeCoboundaries_le_relativeCocycles_of S₂ 1
      ⟨ψ₂, hψ₂, rfl⟩)
  set f₁ : singularCochain W₁ A 1 := (φ₁ : singularCochain W₁ A 1) with hf₁def
  set f₂ : singularCochain W₂ A 1 := (φ₂ : singularCochain W₂ A 1) +
    singularCoboundary R W₂ A 0 ψ₂ with hf₂def
  have hcls : (Submodule.Quotient.mk (⟨f₂, hφ₂'⟩ : relativeCocycles R W₂ A S₂ 1) :
      relativeCohomology R W₂ A S₂ 1) = Submodule.Quotient.mk φ₂ :=
    (mk_eq_mk_iff _ _).2 ⟨ψ₂, hψ₂, by simp [hf₂def]⟩
  have hf₁ : f₁ ∈ singularCocyclesB R W₁ A 1 := φ₁.2.2
  have hf₂ : f₂ ∈ singularCocyclesB R W₂ A 1 := hφ₂'.2
  have hagreeY : singularCochainMap R A 1 e₁ f₁ = singularCochainMap R A 1 e₂ f₂ := by
    rw [hf₂def, map_add, singularCochainMap_singularCoboundary, hψ₂e, hψd]
    change _ = singularCochainMap R A 1 e₂ (φ₂ : singularCochain W₂ A 1) +
      (singularCochainMap R A 1 e₁ (φ₁ : singularCochain W₁ A 1) -
        singularCochainMap R A 1 e₂ (φ₂ : singularCochain W₂ A 1))
    abel
  set fY : singularCochain Y A 1 := singularCochainMap R A 1 e₁ f₁ with hfY
  have hfYc : fY ∈ singularCocyclesB R Y A 1 := LinearMap.mem_ker.2 (by
    rw [hfY, ← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 hf₁, map_zero])
  -- the tracks
  have hlift : ∀ {V : Type u} [TopologicalSpace V] {ι : C(V, X)}, IsEmbedding ι → ∀ x : O,
      (∀ t, H (t, x) ∈ range ι) →
      ∃ (w w' : V) (δ : Path w w'), ∀ t, ι (δ t) = H (t, x) := by
    intro V _ ι hι x hx
    choose f hf using hx
    have hfc : Continuous f := hι.isInducing.continuous_iff.2 (by
      rw [show ι ∘ f = fun t => H (t, x) from funext hf]
      exact H.continuous.comp (continuous_id.prodMk continuous_const))
    exact ⟨f 0, f 1, ⟨⟨f, hfc⟩, rfl, rfl⟩, hf⟩
  have hR₂ : ∀ x : O, (x : X) ∉ range ι₁ → (x : X) ∈ range ι₂ := fun x hx =>
    (hcov ▸ mem_univ (x : X) : (x : X) ∈ range ι₁ ∪ range ι₂).resolve_left hx
  let g : O → A := fun x =>
    if h : (x : X) ∈ range ι₁ then
      -f₁ (SingularSimplex.ofPath
        (hlift h₁.isEmbedding x (hside₁ x h)).choose_spec.choose_spec.choose)
    else
      -f₂ (SingularSimplex.ofPath
        (hlift h₂.isEmbedding x (hside₂ x (hR₂ x h))).choose_spec.choose_spec.choose)
  have hsame : ∀ {V : Type u} [TopologicalSpace V] {ι : C(V, X)} (f : singularCochain V A 1),
      IsEmbedding ι → ∀ x : O, ∀ {w w' u u' : V} (δ : Path w w') (δ' : Path u u'),
      (∀ t, ι (δ t) = H (t, x)) → (∀ t, ι (δ' t) = H (t, x)) →
      f (SingularSimplex.ofPath δ) = f (SingularSimplex.ofPath δ') := by
    intro V _ ι f hι x w w' u u' δ δ' h h'
    refine congrArg f (SingularSimplex.ext_toMap fun z => ?_)
    rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
    exact hι.injective ((h _).trans (h' _).symm)
  have hzero : ∀ {V : Type u} [TopologicalSpace V] {f : singularCochain V A 1},
      f ∈ singularCocyclesB R V A 1 → ∀ {w w' : V} (δ : Path w w'), (∀ t, δ t = w) →
      f (SingularSimplex.ofPath δ) = 0 := by
    intro V _ f hf w w' δ h
    have hf' : f ∈ SingularCochain.oneCocyclesSubmodule R V A :=
      singularCocycles_one_eq R V A ▸ hf
    rw [show SingularSimplex.ofPath δ = SingularSimplex.ofPath (Path.refl w) from
      SingularSimplex.ext_toMap fun z => by
        rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]; exact h _]
    exact SingularCochain.map_ofPath_refl (show f ∈ SingularCochain.oneCocycles V A from hf') w
  have hg₁ : ∀ x : O, ∀ w w' : W₁, ∀ δ : Path w w', (x : X) ∈ range ι₁ →
      (∀ t, ι₁ (δ t) = H (t, x)) → g x = -f₁ (SingularSimplex.ofPath δ) := by
    intro x w w' δ hx hδ
    rw [show g x = -f₁ (SingularSimplex.ofPath
      (hlift h₁.isEmbedding x (hside₁ x hx)).choose_spec.choose_spec.choose) from dif_pos hx]
    exact congrArg Neg.neg (hsame f₁ h₁.isEmbedding x _ δ
      (hlift h₁.isEmbedding x (hside₁ x hx)).choose_spec.choose_spec.choose_spec hδ)
  have hg₂ : ∀ x : O, ∀ w w' : W₂, ∀ δ : Path w w', (x : X) ∈ range ι₂ →
      (∀ t, ι₂ (δ t) = H (t, x)) → g x = -f₂ (SingularSimplex.ofPath δ) := by
    intro x w w' δ hx hδ
    by_cases h : (x : X) ∈ range ι₁
    · obtain ⟨u, u', ε, hε⟩ := hlift h₁.isEmbedding x (hside₁ x h)
      rw [hg₁ x u u' ε h hε, hzero hf₁ ε fun t => h₁.injective (by
          rw [hε, hfix x h hx, ← ε.source, hε, hfix x h hx]),
        hzero hf₂ δ fun t => h₂.injective (by
          rw [hδ, hfix x h hx, ← δ.source, hδ, hfix x h hx])]
    · rw [show g x = -f₂ (SingularSimplex.ofPath
        (hlift h₂.isEmbedding x (hside₂ x (hR₂ x h))).choose_spec.choose_spec.choose)
        from dif_neg h]
      exact congrArg Neg.neg (hsame f₂ h₂.isEmbedding x _ δ
        (hlift h₂.isEmbedding x (hside₂ x (hR₂ x h))).choose_spec.choose_spec.choose_spec hδ)
  let ιO : C(O, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hιO : IsEmbedding ιO := IsEmbedding.subtypeVal
  let fO : singularCochain O A 1 :=
    singularCochainMap R A 1 π fY + singularCoboundary R O A 0 (functionCochain A g)
  have hfO : fO ∈ singularCocyclesB R O A 1 := LinearMap.mem_ker.2 (by
    rw [map_add, ← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 hfYc, map_zero,
      singularCoboundary_singularCoboundary, add_zero])
  have hH₁' : ∀ x : O, H (1, x) = ι₂ (e₂ (π x)) := fun x => (hH₁ x).trans (he _)
  have hfOapply : ∀ {a b : O} (γ : Path a b), fO (SingularSimplex.ofPath γ) =
      fY (SingularSimplex.ofPath (γ.map π.continuous)) + (g b - g a) := by
    intro a b γ
    change singularCochainMap R A 1 π fY _ + singularCoboundary R O A 0 _ _ = _
    rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath,
      singularCoboundary_zero_ofPath, functionCochain_vertexAt, functionCochain_vertexAt]
  have hO₁ : ∀ (τ : (TopCat.toSSet.obj (TopCat.of W₁)) _⦋1⦌) (σ : _),
      singularSimplexMap 1 ιO σ = singularSimplexMap 1 ι₁ τ → fO σ = f₁ τ := by
    intro τ σ h
    rw [← SingularSimplex.ofPath_edgePath σ, ← SingularSimplex.ofPath_edgePath τ, hfOapply]
    rw [apply_eq_of_deformation h₁.isEmbedding hf₁ H hH₀ e₁ π hH₁ hside₁ g hg₁
      (SingularSimplex.edgePath σ) (SingularSimplex.edgePath τ) fun t =>
        (congrArg (fun ρ => SingularSimplex.toMap ρ (stdSimplexHomeomorphUnitInterval.symm t))
          h).symm]
    refine congrArg (· + _) ?_
    rw [hfY, singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]
  have hO₂ : ∀ (τ : (TopCat.toSSet.obj (TopCat.of W₂)) _⦋1⦌) (σ : _),
      singularSimplexMap 1 ιO σ = singularSimplexMap 1 ι₂ τ → fO σ = f₂ τ := by
    intro τ σ h
    rw [← SingularSimplex.ofPath_edgePath σ, ← SingularSimplex.ofPath_edgePath τ, hfOapply]
    rw [apply_eq_of_deformation h₂.isEmbedding hf₂ H hH₀ e₂ π hH₁' hside₂ g hg₂
      (SingularSimplex.edgePath σ) (SingularSimplex.edgePath τ) fun t =>
        (congrArg (fun ρ => SingularSimplex.toMap ρ (stdSimplexHomeomorphUnitInterval.symm t))
          h).symm]
    refine congrArg (· + _) ?_
    rw [show fY = singularCochainMap R A 1 e₂ f₂ from hagreeY, singularCochainMap_apply,
      SingularSimplex.toSSet_map_ofPath]
  -- the cochain on small simplices
  have hR : range ιO = O := Subtype.range_coe
  let θ : singularCochain X A 1 := fun σ =>
    if ∀ s, SingularSimplex.toMap σ s ∈ range ι₁ then extendCochain ι₁ f₁ σ
    else if ∀ s, SingularSimplex.toMap σ s ∈ range ι₂ then extendCochain ι₂ f₂ σ
    else extendCochain ιO fO σ
  have hθ₁ : ∀ τ, θ (singularSimplexMap 1 ι₁ τ) = f₁ τ := fun τ =>
    (if_pos fun s => ⟨_, rfl⟩).trans (extendCochain_apply h₁.isEmbedding f₁ τ)
  have hθ₂ : ∀ τ, θ (singularSimplexMap 1 ι₂ τ) = f₂ τ := by
    intro τ
    by_cases h : ∀ s, SingularSimplex.toMap (singularSimplexMap 1 ι₂ τ) s ∈ range ι₁
    · obtain ⟨τ₁, h1⟩ := exists_lift_simplex h₁.isEmbedding _ h
      obtain ⟨σ, hσ⟩ := exists_lift_simplex hιO (singularSimplexMap 1 ι₂ τ)
        fun s => hR.ge (hOs ⟨h s, _, rfl⟩)
      rw [← h1, hθ₁, ← hO₁ τ₁ σ (hσ.trans h1.symm), hO₂ τ σ hσ]
    · exact ((if_neg h).trans (if_pos fun s => ⟨_, rfl⟩)).trans
        (extendCochain_apply h₂.isEmbedding f₂ τ)
  have hθO : ∀ σ, θ (singularSimplexMap 1 ιO σ) = fO σ := by
    intro σ
    by_cases h : ∀ s, SingularSimplex.toMap (singularSimplexMap 1 ιO σ) s ∈ range ι₁
    · obtain ⟨τ₁, h1⟩ := exists_lift_simplex h₁.isEmbedding _ h
      rw [← h1, hθ₁, hO₁ τ₁ σ h1.symm]
    by_cases h' : ∀ s, SingularSimplex.toMap (singularSimplexMap 1 ιO σ) s ∈ range ι₂
    · obtain ⟨τ₂, h2⟩ := exists_lift_simplex h₂.isEmbedding _ h'
      rw [← h2, hθ₂, hO₂ τ₂ σ h2.symm]
    · exact ((if_neg h).trans (if_neg h')).trans (extendCochain_apply hιO fO σ)
  -- the cover
  let 𝒰 : Set (Set X) := {(range ι₂)ᶜ, (range ι₁)ᶜ, O}
  have h𝒰 : ⋃ V ∈ 𝒰, interior V = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion₂.2 ?_
    by_cases hx₂ : x ∈ range ι₂
    · by_cases hx₁ : x ∈ range ι₁
      · exact ⟨O, by simp [𝒰], by rw [hO.interior_eq]; exact hOs ⟨hx₁, hx₂⟩⟩
      · exact ⟨(range ι₁)ᶜ, by simp [𝒰],
          by rw [h₁.isClosed_range.isOpen_compl.interior_eq]; exact hx₁⟩
    · exact ⟨(range ι₂)ᶜ, by simp [𝒰],
        by rw [h₂.isClosed_range.isOpen_compl.interior_eq]; exact hx₂⟩
  have hcases : ∀ {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌),
      (∃ V ∈ 𝒰, ∀ s, SingularSimplex.toMap σ s ∈ V) →
      (∃ τ, singularSimplexMap n ι₁ τ = σ) ∨ (∃ τ, singularSimplexMap n ι₂ τ = σ) ∨
        ∃ τ, singularSimplexMap n ιO τ = σ := by
    rintro n σ ⟨V, hV, hσ⟩
    rcases hV with rfl | rfl | rfl
    · exact Or.inl (exists_lift_simplex h₁.isEmbedding σ fun s =>
        (hcov ▸ mem_univ _ : _ ∈ range ι₁ ∪ range ι₂).resolve_right (hσ s))
    · exact Or.inr (Or.inl (exists_lift_simplex h₂.isEmbedding σ fun s =>
        (hcov ▸ mem_univ _ : _ ∈ range ι₁ ∪ range ι₂).resolve_left (hσ s)))
    · exact Or.inr (Or.inr (exists_lift_simplex hιO σ fun s => hR.ge (hσ s)))
  obtain ⟨Φ, hΦd, hΦ⟩ := (exists_small_cochain_operators (R := R) (A := A) h𝒰).1 1 θ
    fun σ ⟨V, hV, hσ⟩ => by
      rcases hcases σ ⟨V, hV, fun s => hσ ⟨s, rfl⟩⟩ with ⟨τ, rfl⟩ | ⟨τ, rfl⟩ | ⟨τ, rfl⟩
      exacts [coboundary_eq_zero_of_eq hf₁ hθ₁ τ, coboundary_eq_zero_of_eq hf₂ hθ₂ τ,
        coboundary_eq_zero_of_eq hfO hθO τ]
  have hΦθ : ∀ σ, (∃ V ∈ 𝒰, ∀ s, SingularSimplex.toMap σ s ∈ V) → Φ σ = θ σ :=
    fun σ ⟨V, hV, hσ⟩ => sub_eq_zero.1 (hΦ σ ⟨V, hV, by rintro _ ⟨s, rfl⟩; exact hσ s⟩)
  have hΦc : Φ ∈ singularCocyclesB R X A 1 := LinearMap.mem_ker.2 hΦd
  have hΦS : Φ ∈ relativeCochains R X A S 1 := mem_relativeCochains_iff_forall.2 fun σ hσ => by
    let δ : Path (⟨_, hσ (stdSimplex.vertex 0)⟩ : S) ⟨_, hσ (stdSimplex.vertex 1)⟩ :=
      { toFun := fun t => ⟨_, hσ (stdSimplexHomeomorphUnitInterval.symm t)⟩
        continuous_toFun := (SingularSimplex.edgePath σ).continuous.subtype_mk _
        source' := Subtype.ext (SingularSimplex.edgePath σ).source
        target' := Subtype.ext (SingularSimplex.edgePath σ).target }
    rw [← SingularSimplex.ofPath_edgePath σ]
    refine hzero hΦc _ fun t => ?_
    have hj : δ t = δ 0 := (hS _ _ ⟨δ.subpath 0 t⟩).symm
    exact (congrArg Subtype.val hj).trans (SingularSimplex.edgePath σ).source
  refine ⟨Submodule.Quotient.mk ⟨Φ, hΦS, hΦc⟩, ?_, ?_⟩
  · rw [map_mk]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    refine eq_of_small (R := R) (𝒰 := (ι₁ ⁻¹' ·) '' 𝒰) ?_ (LinearMap.mem_ker.2 ?_) hf₁ ?_
    · rw [biUnion_image]
      refine eq_univ_of_forall fun w => ?_
      obtain ⟨V, hV, hw⟩ := mem_iUnion₂.1 (h𝒰.ge (mem_univ (ι₁ w)))
      exact mem_iUnion₂.2 ⟨V, hV, preimage_interior_subset_interior_preimage ι₁.continuous hw⟩
    · change singularCoboundary R W₁ A 1 (singularCochainMap R A 1 ι₁ Φ) = 0
      rw [← singularCochainMap_singularCoboundary, hΦd, map_zero]
    · rintro σ ⟨_, ⟨V, hV, rfl⟩, hσ⟩
      exact (hΦθ (singularSimplexMap 1 ι₁ σ) ⟨V, hV, fun s => hσ s⟩).trans (hθ₁ σ)
  · rw [map_mk, ← hcls]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    refine eq_of_small (R := R) (𝒰 := (ι₂ ⁻¹' ·) '' 𝒰) ?_ (LinearMap.mem_ker.2 ?_) hf₂ ?_
    · rw [biUnion_image]
      refine eq_univ_of_forall fun w => ?_
      obtain ⟨V, hV, hw⟩ := mem_iUnion₂.1 (h𝒰.ge (mem_univ (ι₂ w)))
      exact mem_iUnion₂.2 ⟨V, hV, preimage_interior_subset_interior_preimage ι₂.continuous hw⟩
    · change singularCoboundary R W₂ A 1 (singularCochainMap R A 1 ι₂ Φ) = 0
      rw [← singularCochainMap_singularCoboundary, hΦd, map_zero]
    · rintro σ ⟨_, ⟨V, hV, rfl⟩, hσ⟩
      exact (hΦθ (singularSimplexMap 1 ι₂ σ) ⟨V, hV, fun s => hσ s⟩).trans (hθ₂ σ)

end relativeCohomology

end AlgebraicTopology
