import Canon.ChainFactorization.ClassicalCharacterVariety
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Presentation
import Canon.Lemmas.Surface.PuncturedBasis.Basic

/-!
# Local systems on a surface and its character variety

Let `G` be the affine group with the functions `H`.  Over a commutative algebra `A`, a local system
for `G` on a connected surface with a trivialisation at the base point is a homomorphism from the
fundamental group to the points of `G` in `A`.  These homomorphisms are the points in `A` of the
framed character variety `FramedRing H g` if the surface has genus `g` and one disc removed, and of
`RepRing H g` if it is closed.  The value at the boundary circle is the moment map.

## Main statements

* `ChainFactorization.ClassicalCharacterVariety.exists_universal_holed`: one disc removed.
* `ChainFactorization.ClassicalCharacterVariety.exists_universal_closed`: closed surfaces.
* `ChainFactorization.ClassicalCharacterVariety.exists_universal_conjAction`: conjugation.
* `ChainFactorization.ClassicalCharacterVariety.exists_equiv_representation`: the complex points.
-/

open AffineGroup CategoryTheory Set Metric TensorProduct Topology

noncomputable section

universe u

namespace FundamentalGroup

/-- A homotopy equivalence reflects the representatives of free loops. -/
theorem representsLoop_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {x : X} {g : FundamentalGroup X x} {γ : C(Circle, X)}
    (h : RepresentsLoop (mulEquivOfHomotopyEquiv e x g) (e.toFun.comp γ)) :
    RepresentsLoop g γ := by
  obtain ⟨q, hq⟩ := representsLoop_iff_exists_hom.1 h
  let F : FundamentalGroupoid X ⥤ FundamentalGroupoid Y := FundamentalGroupoid.map e.toFun
  have : F.IsEquivalence :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).isEquivalence_functor
  obtain ⟨p, rfl⟩ := F.map_surjective (X := FundamentalGroupoid.mk x)
    (Y := FundamentalGroupoid.mk (γ 1)) q
  have key : F.map (Groupoid.inv p ≫ toArrow g ≫ p) =
      Groupoid.inv (F.map p) ≫ F.map (toArrow g) ≫ F.map p := by
    rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, F.map_comp, F.map_comp, F.map_inv]
  exact representsLoop_iff_exists_hom.2 ⟨p, F.map_injective (key.trans hq)⟩

end FundamentalGroup

namespace ChainFactorization.ClassicalCharacterVariety

variable (H : Type u) [CommRing H] [HopfAlgebra ℂ H] {g : ℕ}

/-- **Local systems on a surface with one disc removed.**  Let `S` be a closed surface of genus `g`
without the open disc `D '' ball 0 1`.  Over `FramedRing H g` there is a homomorphism `U` from the
fundamental group of `S` to the points of `G` from which every homomorphism to the points of `G` in
a commutative algebra arises by exactly one change of algebras.  The value of `U` at an element
that goes once round the boundary circle, in one of the two directions, is the moment map. -/
theorem exists_universal_holed {T S : Type*} [TopologicalSpace T] [T2Space T]
    [TopologicalSpace S] (hT : Surface.IsOfType T g 0 0) {ι : S → T} (hι : IsEmbedding ι)
    {D : EuclideanSpace ℝ (Fin 2) → T} (hD : IsOpenEmbedding D)
    (hr : range ι = (D '' ball 0 1)ᶜ) (x : S) :
    ∃ U : FundamentalGroup S x →* Points ℂ H (FramedRing H g),
      (∀ (A : Type u) [CommRing A] [Algebra ℂ A] (ρ : FundamentalGroup S x →* Points ℂ H A),
        ∃! φ : FramedRing H g →ₐ[ℂ] A, (Points.map φ).comp U = ρ) ∧
      ∃ δ, U δ = Points.of (momentMap H g) ∧
        ∀ c : C(Circle, S), (∀ z, ι (c z) = D (Surface.circlePlane z)) →
          FundamentalGroup.RepresentsLoop δ c ∨ FundamentalGroup.RepresentsLoop δ⁻¹ c := by
  have hne (y) : ι y ∈ ({D 0}ᶜ : Set T) := fun h =>
    (hr ▸ mem_range_self y : ι y ∈ (D '' ball 0 1)ᶜ) ⟨0, mem_ball_self one_pos, h.symm⟩
  let κ : C(S, ({D 0}ᶜ : Set T)) := ⟨fun y => ⟨ι y, hne y⟩, hι.continuous.subtype_mk hne⟩
  have hcompl : range (Subtype.val : ({D 0}ᶜ : Set T) → T) = (range fun _ : Fin 1 => D 0)ᶜ := by
    rw [Subtype.range_coe, range_const]
  have hdisj : Pairwise fun i j : Fin (0 + 1) => Disjoint (D '' closedBall 0 1)
      (D '' closedBall 0 1) := fun i j hij => (hij (Fin.ext (by omega))).elim
  obtain ⟨E, hE⟩ := Surface.exists_homotopyEquiv_compl_balls (D := fun _ : Fin 1 => D)
    (fun _ => hD) hdisj IsEmbedding.subtypeVal hcompl κ hι (by rw [iUnion_const]; exact hr)
  obtain ⟨ψ, h⟩ := Surface.exists_mulEquiv_freeGroup_punctured (m := 0) hT IsEmbedding.subtypeVal
    (D := fun _ => D) (fun _ => hD) hdisj hcompl (E x)
  let e : FundamentalGroup S x ≃* FreeGroup (Loops g) :=
    (FundamentalGroup.mulEquivOfHomotopyEquiv E x).trans
      (ψ.trans (FreeGroup.freeGroupCongr (Equiv.sumEmpty _ _)))
  let U := (FreeGroup.lift (universalPoint H g)).comp e.toMonoidHom
  have key {A : Type u} [CommRing A] [Algebra ℂ A] (ρ : FundamentalGroup S x →* Points ℂ H A)
      (φ : FramedRing H g →ₐ[ℂ] A) : (Points.map φ).comp U = ρ ↔
        ∀ i, Points.map φ (universalPoint H g i) = ρ (e.symm (.of i)) := by
    refine ⟨fun h i => ?_, fun h => ?_⟩
    · simp [← h, U]
    · have : (Points.map φ).comp (FreeGroup.lift (universalPoint H g)) =
          ρ.comp e.symm.toMonoidHom := FreeGroup.ext_hom _ _ fun i => by simpa using h i
      exact MonoidHom.ext fun y => by simpa [U] using DFunLike.congr_fun this (e y)
  refine ⟨U, fun A _ _ ρ => ⟨framedLift fun i => ρ (e.symm (.of i)),
    (key ρ _).2 fun i => map_framedLift_universalPoint _ i, fun φ hφ => ?_⟩, ?_⟩
  · exact PiTensorProduct.algHom_ext fun i => congrArg Points.hom <|
      ((key ρ φ).1 hφ i).trans
        (map_framedLift_universalPoint (fun i => ρ (e.symm (.of i))) i).symm
  · refine ⟨e.symm (Surface.surfaceRelator g), ?_, fun c hc => ?_⟩
    · simp only [U, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      exact Surface.surfaceGroup.lift_surfaceRelator _
    · have hw : ψ.symm (Surface.peripheralWord g 0 0) =
          (FundamentalGroup.mulEquivOfHomotopyEquiv E x
            (e.symm (Surface.surfaceRelator g)))⁻¹ := by
        refine (congrArg _ (Surface.peripheralWord_last g 0)).trans ?_
        simp only [e, List.ofFn_zero, List.prod_nil, mul_one, MulEquiv.symm_trans_apply,
          MulEquiv.apply_symm_apply, map_inv]
        rfl
      obtain ⟨ε, hε⟩ := h 0
      have hc' := hε (E.toFun.comp c) fun z => by rw [hE]; exact hc z
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact .inr (FundamentalGroup.representsLoop_of_homotopyEquiv E (by simpa [hw] using hc'))
      · exact .inl (FundamentalGroup.representsLoop_of_homotopyEquiv E (by simpa [hw] using hc'))

/-- **Conjugation of local systems on a closed surface.**  Over `RepRing H g` there is a universal
homomorphism `U` from the fundamental group of a closed surface of genus `g` to the points of `G`.
The comorphism `conjAction H g` is the only one that gives the conjugation: over each commutative
algebra `A` it takes the homomorphism of a point `φ` and an element `h` to the conjugate by `h`. -/
theorem exists_universal_conjAction {S : Type*} [TopologicalSpace S]
    (hS : Surface.IsOfType S g 0 0) (x : S) :
    ∃ U : FundamentalGroup S x →* Points ℂ H (RepRing H g),
      (∀ (A : Type u) [CommRing A] [Algebra ℂ A] (ρ : FundamentalGroup S x →* Points ℂ H A),
        ∃! φ : RepRing H g →ₐ[ℂ] A, (Points.map φ).comp U = ρ) ∧
      ∀ c : RepRing H g →ₐ[ℂ] RepRing H g ⊗[ℂ] H, c = conjAction H g ↔
        ∀ (A : Type u) [CommRing A] [Algebra ℂ A] (φ : RepRing H g →ₐ[ℂ] A) (h : Points ℂ H A),
          (Points.map ((Algebra.TensorProduct.lift φ h.hom fun _ _ => .all _ _).comp c)).comp U =
            (MulAut.conj h).toMonoidHom.comp ((Points.map φ).comp U) := by
  obtain ⟨e⟩ := GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x
  let V : Surface.surfaceGroup g →* Points ℂ H (RepRing H g) :=
    PresentedGroup.toGroup (f := repPoint H g) (by
      rintro _ rfl
      exact (Surface.surfaceGroup.lift_surfaceRelator _).trans commutatorProduct_repPoint)
  have hV (i) : V (.of i) = repPoint H g i := PresentedGroup.toGroup.of _
  have key {A : Type u} [CommRing A] [Algebra ℂ A] (ρ : FundamentalGroup S x →* Points ℂ H A)
      (φ : RepRing H g →ₐ[ℂ] A) : (Points.map φ).comp (V.comp e.toMonoidHom) = ρ ↔
        ∀ i, Points.map φ (repPoint H g i) = ρ (e.symm (.of i)) := by
    refine ⟨fun h i => ?_, fun h => ?_⟩
    · simp [← h, hV]
    · have : (Points.map φ).comp V = ρ.comp e.symm.toMonoidHom :=
        PresentedGroup.ext fun i => by simpa [hV] using h i
      exact MonoidHom.ext fun y => by simpa using DFunLike.congr_fun this (e y)
  have hU (A : Type u) [CommRing A] [Algebra ℂ A] (ρ : FundamentalGroup S x →* Points ℂ H A) :
      ∃! φ : RepRing H g →ₐ[ℂ] A, (Points.map φ).comp (V.comp e.toMonoidHom) = ρ := by
    have hρ : commutatorProduct (fun i => ρ (e.symm (.of i))) = 1 :=
      (map_commutatorProduct (ρ.comp e.symm.toMonoidHom) PresentedGroup.of).symm.trans
        ((congrArg _ Surface.surfaceGroup.prod_handles).trans (map_one _))
    refine ⟨repLift _ hρ, (key ρ _).2 fun i => map_framedLift_universalPoint _ i, fun φ hφ => ?_⟩
    refine (AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective ℂ (relationIdeal H g) :
      Function.Surjective (RepRing.mk H g))).1 (PiTensorProduct.algHom_ext fun i =>
        congrArg Points.hom ?_)
    exact ((key ρ φ).1 hφ i).trans
      (map_framedLift_universalPoint (fun i => ρ (e.symm (.of i))) i).symm
  have hc {A : Type u} [CommRing A] [Algebra ℂ A] (φ : RepRing H g →ₐ[ℂ] A) (h : Points ℂ H A) :
      (Points.map ((Algebra.TensorProduct.lift φ h.hom fun _ _ => .all _ _).comp
        (conjAction H g))).comp (V.comp e.toMonoidHom) =
          (MulAut.conj h).toMonoidHom.comp ((Points.map φ).comp (V.comp e.toMonoidHom)) := by
    refine (key _ _).2 fun i => ?_
    have h₁ : Points.map (conjAction H g) (repPoint H g i) = conjugatePoint H g i :=
      map_framedLift_universalPoint (conjugatePoint H g) i
    have h₂ : Points.map (Algebra.TensorProduct.lift φ h.hom fun _ _ => .all _ _)
        (conjugator H g) = h := Points.ext fun x => by simp [conjugator]
    rw [Points.map_comp, h₁, conjugatePoint, MulAut.conj_apply, map_mul, map_mul, map_inv, h₂,
      ← Points.map_comp, Algebra.TensorProduct.lift_comp_includeLeft]
    simp [hV]
  refine ⟨V.comp e.toMonoidHom, hU, fun c => ⟨by rintro rfl; exact fun A _ _ => hc, fun h => ?_⟩⟩
  have h₁ : Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft (conjugator H g).hom
      (fun _ _ => .all _ _) = AlgHom.id ℂ (RepRing H g ⊗[ℂ] H) :=
    Algebra.TensorProduct.ext (AlgHom.ext fun x => by simp)
      (AlgHom.ext fun x => by simp [conjugator])
  have h₂ := (h _ Algebra.TensorProduct.includeLeft (conjugator H g)).trans (hc _ _).symm
  rw [h₁, AlgHom.id_comp, AlgHom.id_comp] at h₂
  exact (hU _ _).unique h₂ rfl

/-- **Local systems on a closed surface.**  Over `RepRing H g` there is a homomorphism `U` from the
fundamental group of a closed surface of genus `g` to the points of `G` from which every
homomorphism to the points of `G` in a commutative algebra arises by exactly one change of
algebras. -/
theorem exists_universal_closed {S : Type*} [TopologicalSpace S] (hS : Surface.IsOfType S g 0 0)
    (x : S) :
    ∃ U : FundamentalGroup S x →* Points ℂ H (RepRing H g),
      ∀ (A : Type u) [CommRing A] [Algebra ℂ A] (ρ : FundamentalGroup S x →* Points ℂ H A),
        ∃! φ : RepRing H g →ₐ[ℂ] A, (Points.map φ).comp U = ρ :=
  let ⟨U, hU, _⟩ := exists_universal_conjAction H hS x
  ⟨U, hU⟩

/-- **Representations of the fundamental group of a closed surface.**  On a closed surface of genus
`g` there are `2 g` loops such that a homomorphism from the fundamental group to the complex points
of `G` is given by its values at these loops, and these values are the elements of
`Representation H g`.  Conjugate homomorphisms go to conjugate representations. -/
theorem exists_equiv_representation {S : Type*} [TopologicalSpace S]
    (hS : Surface.IsOfType S g 0 0) (x : S) :
    ∃ (γ : Loops g → FundamentalGroup S x)
      (e : (FundamentalGroup S x →* Points ℂ H ℂ) ≃ Representation H g),
      (∀ ρ i, (e ρ).1 i = ρ (γ i)) ∧
        ∀ h ρ, e ((MulAut.conj h).toMonoidHom.comp ρ) = Representation.conj h (e ρ) := by
  obtain ⟨e⟩ := GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x
  have hρ (ρ : FundamentalGroup S x →* Points ℂ H ℂ) :
      commutatorProduct (fun i => ρ (e.symm (.of i))) = 1 :=
    (map_commutatorProduct (ρ.comp e.symm.toMonoidHom) PresentedGroup.of).symm.trans
      ((congrArg _ Surface.surfaceGroup.prod_handles).trans (map_one _))
  have hσ (σ : Representation H g) :
      ∀ r ∈ ({Surface.surfaceRelator g} : Set _), FreeGroup.lift σ.1 r = 1 := by
    rintro _ rfl
    exact (Surface.surfaceGroup.lift_surfaceRelator _).trans σ.2
  refine ⟨fun i => e.symm (.of i), ⟨fun ρ => ⟨_, hρ ρ⟩,
    fun σ => (PresentedGroup.toGroup (hσ σ)).comp e.toMonoidHom, fun ρ => ?_, fun σ => ?_⟩,
    fun ρ i => rfl, fun h ρ => rfl⟩
  · have : PresentedGroup.toGroup (hσ ⟨_, hρ ρ⟩) = ρ.comp e.symm.toMonoidHom :=
      PresentedGroup.ext fun i => PresentedGroup.toGroup.of _
    exact MonoidHom.ext fun y => by simpa using DFunLike.congr_fun this (e y)
  · refine Subtype.ext (funext fun i => ?_)
    simp

end ChainFactorization.ClassicalCharacterVariety
