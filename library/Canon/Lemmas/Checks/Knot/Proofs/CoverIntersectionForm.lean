/-
Twisted intersection matrices and the intersection form of the cover.
-/
import Canon.Lemmas.CassonGordon.Proofs.TwistedDuality.CapForm
import Canon.Lemmas.CassonGordon.Twisted.CoverCycle
import Canon.Lemmas.Checks.Knot.CassonGordonWitt
import Canon.Lemmas.Checks.Knot.TwistedHomologyCover
import Canon.Lemmas.Links3.Manifold.LocalCycleClass
import Canon.Lemmas.Links3.Proofs.Covering.CocycleCover
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Canon.Lemmas.TopManifold.Boundary
import Canon.Published3.Manifold.TopologicalOrientation
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Twisted intersection matrices and the intersection form of the cover

Let `W` be a compact oriented 4-manifold with a character in `ℤ/m × ℤ`, and `Y` the cover of `W`
that belongs to it.  The twisted homology group `ℂ(t) ⊗ H₂(Y; ℂ)` over the group ring of `ℤ/m × ℤ`
has a hermitian form, made of the intersection numbers of the classes of `Y` with the translates of
others.  The twisted intersection matrices of `W` are exactly the matrices of this form in the bases
that consist of classes of `Y`.

## Main results

* `Checks.TwistedIntersection.exists_basis_coverIntersectionForm`
-/

open AlgebraicTopology CategoryTheory TopManifold SingularSimplex
open scoped AddMonoidAlgebra LaurentPolynomial TensorProduct Manifold ContDiff Topology
open Checks.CassonGordonTau (RationalFunctions involution involution_algebraMap
  involution_involution)
open Knot.IsTwistedIntersectionMatrix
open Knot.CassonGordon
open FarTopology.CG.Anchor (functional_mk)
open MixedLemmas (IsIntersectionNumber)

noncomputable section

namespace Checks.TwistedIntersection

section Label

open SingularCochain

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G] [AddAction G Y]

/-- **The labels of the cover of a character.**  Let the group `G` act on `Y` with quotient `X` by
covering transformations, and let `a` be a cocycle of `X` whose value on the image of a path from a
point to its translate by `g` is `g`.  Then `Y` has labels that grow along paths by the value of `a`
and are translated by the group. -/
theorem exists_label {p : C(Y, X)} (hp : IsAddQuotientCoveringMap p G)
    {a : singularCochain X G 1} (ha : a ∈ singularCocyclesB ℤ X G 1)
    (hv : ∀ (g : G) (y : Y) (γ : Path y (g +ᵥ y)), a (ofPath (γ.map p.continuous)) = g) :
    ∃ b : Y → G, Knot.CassonGordon.IsCocycleCover a p b ∧ ∀ g y, b (g +ᵥ y) = g + b y := by
  have ha' : a ∈ oneCocycles X G := (singularCocycles_one_eq ℤ X G).le ha
  have := hp.toContinuousConstVAdd
  have hpg : ∀ (g : G) y, p (g +ᵥ y) = p y := fun g y => hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  -- translates of paths
  have hT : ∀ (g : G) {x y : Y} (γ : Path x y), ∃ γ' : Path (g +ᵥ x) (g +ᵥ y),
      ofPath (γ'.map p.continuous) = ofPath (γ.map p.continuous) := fun g x y γ =>
    ⟨γ.map (continuous_const_vadd g), ext_toMap fun t => by
      rw [toMap_ofPath, toMap_ofPath]
      exact hpg g _⟩
  let s : Setoid Y :=
    { r := fun x y => ∃ g : G, Joined (g +ᵥ x) y
      iseqv :=
        { refl := fun x => ⟨0, by rw [zero_vadd]⟩
          symm := fun {x y} ⟨g, ⟨γ⟩⟩ => ⟨-g, by
            obtain ⟨γ', -⟩ := hT (-g) γ
            rw [neg_vadd_vadd] at γ'
            exact ⟨γ'.symm⟩⟩
          trans := fun {x y z} ⟨g, ⟨γ⟩⟩ ⟨h, hγ⟩ => ⟨h + g, by
            obtain ⟨γ', -⟩ := hT h γ
            rw [add_vadd]
            exact Joined.trans ⟨γ'⟩ hγ⟩ } }
  let β : Y → Y := fun y => Quotient.out (Quotient.mk s y)
  have hβ : ∀ y, ∃ g : G, Joined (g +ᵥ β y) y := fun y => Quotient.mk_out (s := s) y
  have hββ : ∀ {x y} (g : G), Joined (g +ᵥ x) y → β x = β y := fun g h =>
    congrArg Quotient.out (Quotient.sound (s := s) ⟨g, h⟩)
  choose c hc using hβ
  have key : ∀ {g h : G} {x y : Y} (γ : Path (g +ᵥ x) y) (δ : Path (h +ᵥ x) y),
      g + a (ofPath (γ.map p.continuous)) = h + a (ofPath (δ.map p.continuous)) := by
    intro g h x y γ δ
    have h1 : h +ᵥ x = (h - g) +ᵥ (g +ᵥ x) := by rw [← add_vadd, sub_add_cancel]
    have h2 := hv (h - g) (g +ᵥ x) ((γ.trans δ.symm).cast rfl h1.symm)
    have h3 : (((γ.trans δ.symm).cast rfl h1.symm).map p.continuous) =
        ((γ.map p.continuous).trans (δ.map p.continuous).symm).cast rfl
          (congrArg p h1.symm) := by
      rw [Path.map_symm, ← Path.map_trans]
      rfl
    rw [h3, ofPath_cast, map_ofPath_trans ha', map_ofPath_symm ha'] at h2
    rw [← sub_eq_zero, ← sub_eq_zero.2 h2]
    abel
  let b : Y → G := fun y => c y + a (ofPath ((hc y).somePath.map p.continuous))
  have hb : ∀ {g : G} {y : Y} (γ : Path (g +ᵥ β y) y), b y = g + a (ofPath (γ.map p.continuous)) :=
    fun γ => key _ γ
  have hbg : ∀ g y, b (g +ᵥ y) = g + b y := fun g y => by
    obtain ⟨γ, hγ⟩ := hT g (hc y).somePath
    have h1 : β (g +ᵥ y) = β y := (hββ g (Joined.refl _)).symm
    have h2 : (g + c y) +ᵥ β (g +ᵥ y) = g +ᵥ c y +ᵥ β y := by rw [h1, add_vadd]
    have h3 := hb (γ.cast h2 rfl)
    rw [h3, add_assoc, show ((γ.cast h2 rfl).map p.continuous) = (γ.map p.continuous).cast
      (congrArg p h2) rfl from rfl, ofPath_cast, hγ]
  have hbe : ∀ {x y : Y} (γ : Path x y), b x + a (ofPath (γ.map p.continuous)) = b y := by
    intro x y γ
    have h1 : β y = β x := (hββ 0 (by rw [zero_vadd]; exact ⟨γ⟩)).symm
    have h2 : c x +ᵥ β y = c x +ᵥ β x := by rw [h1]
    have h3 := hb (((hc x).somePath.trans γ).cast h2 rfl)
    rw [h3, show ((((hc x).somePath.trans γ).cast h2 rfl).map p.continuous) =
      (((hc x).somePath.trans γ).map p.continuous).cast (congrArg p h2) rfl from rfl, ofPath_cast,
      Path.map_trans, map_ofPath_trans ha', ← add_assoc]
  refine ⟨b, Published3.Links.CocycleCover.isCocycleCover_of_official ⟨hp.isCoveringMap,
    fun x => ⟨fun _ _ => trivial, fun y hy z hz h => ?_, fun g _ => ?_⟩, ?_⟩, hbg⟩
  · obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 (hy.trans hz.symm)
    have hg : g = 0 := by simpa [hbg] using h
    simp [hg]
  · obtain ⟨y, hy⟩ := hp.surjective x
    exact ⟨(g - b y) +ᵥ y, (hpg _ y).trans hy, by rw [hbg, sub_add_cancel]⟩
  · funext e
    rw [Published3.Links.EdgeCocycle.singularCoboundary_apply]
    have h := hbe (edgePath e)
    rw [← toSSet_map_ofPath, ofPath_edgePath] at h
    exact eq_sub_of_add_eq' h

end Label

/-- The second singular homology group `H₂(Y; R)`. -/
abbrev H₂ (R Y : Type) [CommRing R] [TopologicalSpace Y] : ModuleCat R :=
  (singularChainComplexB R Y).homology 2

variable {W Y : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace Y] {m : ℕ} [AddAction (ZMod m × ℤ) Y]
  [ContinuousConstVAdd (ZMod m × ℤ) Y] {oW : Manifold.Orientation (𝓡∂ 4) W}
  {a : singularCochain W (ZMod m × ℤ) 1} {z : singularChain W 4} {k : ℕ}
  {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]} {p : C(Y, W)} {μ : Orientation (2 + 2) W}
  {o : Orientation (2 + 2) Y}

/-- The fundamental cycles have the class of the topological orientation at every interior point. -/
theorem relChainClass_eq_of_isFundamentalCycle {z : singularChain W (2 + 2)}
    (hz : Manifold.IsFundamentalCycle oW z) (hμ : Published3.IsTopologicalOrientation oW μ)
    (x : ↥(manifoldInterior (2 + 2) W)) : relChainClass {(x : W)}ᶜ (2 + 2) z =
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x (2 + 2)).hom
        (μ.toFun x).val := by
  obtain ⟨z', hz', e⟩ := hμ x
  have hx : (𝓡∂ 4).IsInteriorPoint (x : W) := by
    have h1 : (x : W) ∉ TopManifold.boundary 4 W := x.2
    rw [boundary_eq_modelBoundary] at h1
    exact not_not.1 fun h => h1 (((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint _).2 h)
  exact (Published3.relChainClass_eq_of_isLocalCycleAt hz.1 hx (hz.2.2 x hx) hz').trans e

/-- **The twisted intersection matrices are the matrices of the intersection form of the cover.**
Let `p : Y → W` be the cover with group `ℤ/m × ℤ` that belongs to the character of the cocycle `a`:
a path of `Y` from a point to its translate by `g` lies over a loop with the value `g`.  The group
ring acts on `H₂(Y; ℂ)` by the covering transformations, and on `ℂ(t)` by `e^{2πi/m}` and `t`.  The
twisted homology group, the tensor product of the two, has a hermitian form `B`, whose value on two
integral classes `x` and `y` is the sum `∑ (gx · y) g`.  The twisted intersection matrices of `W`
are exactly the matrices of `B` in the bases that consist of classes of `Y`. -/
theorem exists_basis_coverIntersectionForm [NeZero m] [T2Space W] [CompactSpace W]
    (hz : Manifold.IsFundamentalCycle oW z) (hc : a ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1)
    (hp : IsAddQuotientCoveringMap p (ZMod m × ℤ))
    (ha : ∀ (g : ZMod m × ℤ) (y : Y) (γ : Path y (g +ᵥ y)), a (ofPath (γ.map p.continuous)) = g)
    (hμ : Published3.IsTopologicalOrientation oW μ) (ho : ∀ y, ∃ U ∈ 𝓝 y, o.PreservesOn μ p U)
    [Module ℂ[ZMod m × ℤ] (H₂ ℂ Y)] [Algebra ℂ[ZMod m × ℤ] RationalFunctions]
    (hY : ∀ g r (x : H₂ ℂ Y), (.single g r : ℂ[ZMod m × ℤ]) • x = r • translate ℂ g x)
    (ht : ∀ (g : ZMod m × ℤ) r, algebraMap ℂ[ZMod m × ℤ] RationalFunctions (.single g r) =
      algebraMap ℂ[T;T⁻¹] RationalFunctions (r • monomial g)) :
    ∃ B : RationalFunctions ⊗[ℂ[ZMod m × ℤ]] H₂ ℂ Y →ₛₗ[involution]
        RationalFunctions ⊗[ℂ[ZMod m × ℤ]] H₂ ℂ Y →ₗ[RationalFunctions] RationalFunctions,
      B.IsSymm ∧
      (∀ x y : H₂ ℤ Y, ∃ f : (ZMod m × ℤ) →₀ ℤ,
        (∀ g, IsIntersectionNumber o (translate ℤ g x) y (f g)) ∧
          B (1 ⊗ₜ homologyChangeCoeff (Int.castRingHom ℂ) Y 2 x)
              (1 ⊗ₜ homologyChangeCoeff (Int.castRingHom ℂ) Y 2 y) =
            algebraMap ℂ[T;T⁻¹] RationalFunctions (f.sum fun g n => n • monomial g)) ∧
      ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]), Knot.IsTwistedIntersectionMatrix oW a z A ↔
        ∃ (x : Fin k → H₂ ℂ Y) (v : Module.Basis (Fin k) RationalFunctions
            (RationalFunctions ⊗[ℂ[ZMod m × ℤ]] H₂ ℂ Y)), (∀ i, v i = 1 ⊗ₜ x i) ∧
          ∀ i j, B (v i) (v j) = algebraMap ℂ[T;T⁻¹] RationalFunctions (A i j) := by
  have hW : IsTopologicalManifold (2 + 2) W := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 4) x, mem_chart_source _ x⟩
  have hpg : ∀ (g : ZMod m × ℤ) y, p (g +ᵥ y) = p y := fun g y =>
    hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  obtain ⟨b, hb, hbg⟩ := exists_label hp hc ha
  obtain ⟨Θ, h, hh, hΘ, hcyc⟩ := exists_twistedHomologyEquiv hb hpg hbg ht hY
  obtain ⟨B, hsymm, hB, hA⟩ := exists_twistedHomology_form hc hz
  refine ⟨(B.comp Θ.toLinearMap).compl₂ Θ.toLinearMap, ⟨fun x y => hsymm.1 (Θ x) (Θ y)⟩,
    fun x y => ?_, fun k A => (hA k A).trans ⟨fun ⟨y, v, hv, hvA⟩ => ?_, fun ⟨x, v, hv, hvA⟩ => ?_⟩⟩
  · obtain ⟨c, hc', rfl⟩ := MixedLemmas.exists_chainClass_eq x
    obtain ⟨d, hd, rfl⟩ := MixedLemmas.exists_chainClass_eq y
    obtain ⟨φ, hφ, h1, h2⟩ := exists_twistedCocycle_of_cycle hW hc hp hb hbg ho (z := z)
      (by rw [boundary_eq_modelBoundary]; exact hz.2.1)
      (relChainClass_eq_of_isFundamentalCycle hz hμ) hc'
    obtain ⟨f, hf, hfd⟩ := h1 d hd
    obtain ⟨h3, h4⟩ := hcyc c hc'
    obtain ⟨h5, h6⟩ := hcyc d hd
    refine ⟨f, fun g => ?_, ?_⟩
    · have := hf g
      rwa [← MixedLemmas.map_chainClass _ hc'] at this
    · change B (Θ _) (Θ _) = _
      rw [hΘ, hΘ, h4, h6, ← hfd]
      exact hB φ _ ⟨by rwa [← boundary_eq_modelBoundary], fun ψ hψ =>
        (functional_mk hψ ⟨_, h3⟩).trans (h2 ψ hψ).symm⟩ _
  · choose x hx using fun i => hh (y i)
    refine ⟨x, v.map Θ.symm, fun i => ?_, fun i j => ?_⟩
    · rw [v.map_apply, hv, ← hx, ← hΘ, Θ.symm_apply_apply]
    · change B (Θ _) (Θ _) = _
      rw [v.map_apply, v.map_apply, Θ.apply_symm_apply, Θ.apply_symm_apply, hvA]
  · exact ⟨fun i => h (x i), v.map Θ, fun i => by rw [v.map_apply, hv, hΘ], hvA⟩

end Checks.TwistedIntersection
