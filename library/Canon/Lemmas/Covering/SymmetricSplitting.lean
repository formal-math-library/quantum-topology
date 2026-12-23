/-
Infinite cyclic coverings of a space that is split symmetrically along a subspace.
-/
import Canon.Lemmas.Covering.PullbackPieces
import Canon.Lemmas.Covering.PullbackConnected
import Canon.Lemmas.Covering.IntegralCover
import Canon.Lemmas.SingularHomology.MayerVietorisSymmetric
import Canon.Lemmas.SingularHomology.Basic

/-!
# Symmetric splittings and their infinite cyclic coverings

A *symmetric splitting* of a space `U` along a space `Y` consists of a map `Y → U` (the middle),
a homeomorphism of `U` (the reflection) exchanging two open sets that cover `U` (the upper and
the lower piece), a map `U → U` (the folding map) that is invariant under the reflection and
fixes the middle, and a deformation of the intersection of the two pieces onto the middle along
which the folding map is the projection to the middle.  The model is the double of a manifold
with boundary, with a collar of the boundary as the intersection of the two pieces.

Pulling an infinite cyclic covering of `U` back along the folding map gives a covering on which
the reflection lifts; the lift exchanges the parts over the two pieces, and these meet in a set
homotopy equivalent to the restriction of the covering to the middle.

## Main definitions

* `SymmetricSplitting U Y`: a symmetric splitting of `U` along `Y`.

## Main results

* `SymmetricSplitting.surjective_homology_incl`: when the first integral homology of `U` is
  infinite cyclic and `Y` is path connected, the middle carries the first homology of `U`.
* `SymmetricSplitting.exists_symmetric_cover`: the symmetric cover obtained from a covering of `U`
  whose restriction to the middle is path connected.
* `SymmetricSplitting.exists_split_covering`: when `U` has infinite cyclic first homology, it has
  a path connected infinite cyclic covering `E` split by two open invariant path connected sets
  `A` and `B = r(A)`, whose intersection is homotopy equivalent to a path connected infinite
  cyclic covering of `Y`.
-/

open Set CategoryTheory AlgebraicTopology
open scoped unitInterval

/-- A **symmetric splitting** of a space `U` along a space `Y`: an inclusion of `Y`, a reflection
exchanging two open pieces that cover `U` and both contain `Y`, a folding map invariant under the
reflection and fixing `Y`, and a deformation of the intersection of the pieces onto `Y` along the
fibres of a projection through which the folding map factors there. -/
structure SymmetricSplitting (U Y : Type) [TopologicalSpace U] [TopologicalSpace Y] where
  /-- The inclusion of the middle. -/
  incl : C(Y, U)
  /-- The reflection. -/
  reflect : U ≃ₜ U
  /-- The folding map. -/
  fold : C(U, U)
  /-- The upper piece. -/
  upper : Set U
  /-- The lower piece. -/
  lower : Set U
  isOpen_upper : IsOpen upper
  isOpen_lower : IsOpen lower
  upper_union_lower : upper ∪ lower = univ
  reflect_image_upper : reflect '' upper = lower
  reflect_image_lower : reflect '' lower = upper
  incl_mem : ∀ y, incl y ∈ upper ∩ lower
  fold_reflect : ∀ u, fold (reflect u) = fold u
  fold_incl : ∀ y, fold (incl y) = incl y
  /-- The projection of the intersection of the pieces to the middle. -/
  proj : C(↥(upper ∩ lower), Y)
  incl_proj : ∀ w, incl (proj w) = fold w
  proj_incl : ∀ y, proj ⟨incl y, incl_mem y⟩ = y
  /-- The deformation of the intersection of the pieces onto the middle. -/
  slide : C(I × ↥(upper ∩ lower), ↥(upper ∩ lower))
  slide_zero : ∀ w, slide (0, w) = w
  slide_one : ∀ w, (slide (1, w) : U) = incl (proj w)
  proj_slide : ∀ t w, proj (slide (t, w)) = proj w
  joinedIn_upper : ∀ u ∈ upper, ∃ y, JoinedIn upper u (incl y)

namespace SymmetricSplitting

variable {U Y : Type} [TopologicalSpace U] [TopologicalSpace Y] (S : SymmetricSplitting U Y)

/-- The inclusion of the middle into the intersection of the two pieces is a homotopy
equivalence. -/
noncomputable def inclHomotopyEquiv : ContinuousMap.HomotopyEquiv Y ↥(S.upper ∩ S.lower) where
  toFun := ⟨fun y => ⟨S.incl y, S.incl_mem y⟩, S.incl.continuous.subtype_mk _⟩
  invFun := S.proj
  left_inv :=
    ⟨{ toFun := fun p => p.2
       continuous_toFun := continuous_snd
       map_zero_left := fun y => (S.proj_incl y).symm
       map_one_left := fun _ => rfl }⟩
  right_inv := ContinuousMap.Homotopic.symm
    ⟨{ toFun := S.slide
       continuous_toFun := S.slide.continuous
       map_zero_left := S.slide_zero
       map_one_left := fun w => Subtype.ext (S.slide_one w) }⟩

/-- The intersection of the two pieces is path connected when the middle is. -/
theorem isPathConnected_inter [PathConnectedSpace Y] : IsPathConnected (S.upper ∩ S.lower) := by
  have hsub : range S.incl ⊆ S.upper ∩ S.lower := by
    rintro _ ⟨y, rfl⟩
    exact S.incl_mem y
  obtain ⟨x₀, hx₀, hjoin⟩ := isPathConnected_range S.incl.continuous
  refine ⟨x₀, hsub hx₀, fun {w} hw => ?_⟩
  have h1 : JoinedIn (S.upper ∩ S.lower) x₀ (S.incl (S.proj ⟨w, hw⟩)) :=
    (hjoin (mem_range_self _)).mono hsub
  have h2 : JoinedIn (S.upper ∩ S.lower) w (S.incl (S.proj ⟨w, hw⟩)) :=
    ⟨{ toFun := fun t => (S.slide (t, ⟨w, hw⟩) : U)
       continuous_toFun := continuous_subtype_val.comp (S.slide.continuous.comp
        (continuous_id.prodMk continuous_const))
       source' := by rw [S.slide_zero]
       target' := S.slide_one ⟨w, hw⟩ }, fun t => (S.slide (t, ⟨w, hw⟩)).2⟩
  exact h1.trans h2.symm

/-- **The middle carries the first homology.**  If the first integral homology of `U` is infinite
cyclic and the middle `Y` is path connected, the inclusion of `Y` is surjective on first integral
homology. -/
theorem surjective_homology_incl [PathConnectedSpace Y]
    (hH : Nonempty (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of U) ≃+ ℤ)) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom S.incl)).hom := by
  have h1 := SingularHomology.surjective_map_inter_of_homeomorph_swap S.reflect
    S.isOpen_upper S.isOpen_lower S.upper_union_lower S.reflect_image_upper
    S.reflect_image_lower S.isPathConnected_inter hH
  have h2 : Function.Surjective (((singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom S.inclHomotopyEquiv.toFun)).hom :=
    (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) 1
      S.inclHomotopyEquiv).surjective
  have h3 : ((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom S.incl)
      = ((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom S.inclHomotopyEquiv.toFun) ≫
        ((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(S.upper ∩ S.lower), U))) := by
    rw [← Functor.map_comp]
    rfl
  rw [h3, ModuleCat.hom_comp]
  exact h1.comp h2

variable {E₀ : Type} [TopologicalSpace E₀] [AddAction ℤ E₀] {p₀ : E₀ → U}

/-- **The symmetric cover of a symmetric splitting.**  Let `p₀ : E₀ → U` be a quotient covering
map for an action of the integers whose restriction to the middle `Y` has a path connected total
space `EY`.  Then there are a quotient covering map `p : E → U` for an action of the integers
with `E` path connected, a homeomorphism `r` of `E` commuting with the action, and open path
connected subsets `A` and `B` of `E`, invariant under the action, that cover `E` and are
exchanged by `r`, together with a homotopy equivalence from `EY` to `A ∩ B` that commutes with
the actions.  The sets `A` and `B` are the parts of `E` over the upper and the lower piece. -/
theorem exists_symmetric_cover (hp₀ : IsAddQuotientCoveringMap p₀ ℤ)
    [PathConnectedSpace {z : Y × E₀ // S.incl z.1 = p₀ z.2}] :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddAction ℤ E) (p : E → U),
      IsAddQuotientCoveringMap p ℤ ∧ PathConnectedSpace E ∧
      ∃ (r : E ≃ₜ E) (A B : Set E), (∀ (k : ℤ) (e : E), r (k +ᵥ e) = k +ᵥ r e) ∧
        (∀ e, p (r e) = S.reflect (p e)) ∧ A = p ⁻¹' S.upper ∧ B = p ⁻¹' S.lower ∧
        IsOpen A ∧ IsOpen B ∧ A ∪ B = univ ∧ r '' A = B ∧
        (∀ (k : ℤ) (e : E), e ∈ A → k +ᵥ e ∈ A) ∧ (∀ (k : ℤ) (e : E), e ∈ B → k +ᵥ e ∈ B) ∧
        IsPathConnected A ∧ IsPathConnected B ∧
        letI := hp₀.pullbackAddAction S.incl
        ∃ h : ContinuousMap.HomotopyEquiv {z : Y × E₀ // S.incl z.1 = p₀ z.2} ↥(A ∩ B),
          (∀ (k : ℤ) (y : {z : Y × E₀ // S.incl z.1 = p₀ z.2}),
            ((h.toFun (k +ᵥ y) : ↥(A ∩ B)) : E) = k +ᵥ ((h.toFun y : ↥(A ∩ B)) : E)) ∧
          ∀ y : {z : Y × E₀ // S.incl z.1 = p₀ z.2},
            p ((h.toFun y : ↥(A ∩ B)) : E) = S.incl y.1.1 := by
  have hg := S.fold.continuous
  let := hp₀.pullbackAddAction S.fold
  let := hp₀.pullbackAddAction S.incl
  have hp := hp₀.pullback hg
  -- the first projection of the pull-back
  set p : {z : U × E₀ // S.fold z.1 = p₀ z.2} → U := fun z => z.1.1 with hpdef
  have hpc : Continuous p := continuous_fst.comp continuous_subtype_val
  -- the inclusion of the cover of the middle
  let j : {z : Y × E₀ // S.incl z.1 = p₀ z.2} → {z : U × E₀ // S.fold z.1 = p₀ z.2} :=
    fun z => ⟨(S.incl z.1.1, z.1.2), (S.fold_incl _).trans z.2⟩
  have hj : Continuous j := Continuous.subtype_mk
    ((S.incl.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  obtain ⟨y₀⟩ := (inferInstance : Nonempty {z : Y × E₀ // S.incl z.1 = p₀ z.2})
  have hT : IsPathConnected (p ⁻¹' range S.incl) := by
    have h : p ⁻¹' range S.incl = range j := by
      ext z
      constructor
      · rintro ⟨y, hy⟩
        have hy' : S.incl y = z.1.1 := hy
        refine ⟨⟨(y, z.1.2), ?_⟩, Subtype.ext (Prod.ext hy' rfl)⟩
        rw [← S.fold_incl y, hy']
        exact z.2
      · rintro ⟨y, rfl⟩
        exact ⟨y.1.1, rfl⟩
    rw [h]
    exact isPathConnected_range hj
  have hcu : range S.incl ⊆ S.upper := by
    rintro _ ⟨y, rfl⟩
    exact (S.incl_mem y).1
  have hA : IsPathConnected (p ⁻¹' S.upper) :=
    isPathConnected_preimage_fst_pullback hp₀.isCoveringMap hg hcu hT fun u hu => by
      obtain ⟨y, hy⟩ := S.joinedIn_upper u hu
      exact ⟨_, mem_range_self y, hy⟩
  have hr : pullbackSelfHomeomorph (p₀ := p₀) S.reflect S.fold_reflect '' (p ⁻¹' S.upper) =
      p ⁻¹' S.lower := by
    rw [hpdef, pullbackSelfHomeomorph_image_preimage, S.reflect_image_upper]
  have hB : IsPathConnected (p ⁻¹' S.lower) := by
    rw [← hr]
    exact hA.image (pullbackSelfHomeomorph _ _).continuous
  have hAB : p ⁻¹' S.upper ∩ p ⁻¹' S.lower = p ⁻¹' (S.upper ∩ S.lower) := preimage_inter.symm
  have hcover : p ⁻¹' S.upper ∪ p ⁻¹' S.lower = univ := by
    rw [← preimage_union, S.upper_union_lower, preimage_univ]
  have hE : PathConnectedSpace {z : U × E₀ // S.fold z.1 = p₀ z.2} := by
    rw [pathConnectedSpace_iff_univ, ← hcover]
    exact hA.union hB ⟨j y₀, (S.incl_mem _).1, (S.incl_mem _).2⟩
  refine ⟨_, inferInstance, hp₀.pullbackAddAction S.fold, p, hp, hE,
    pullbackSelfHomeomorph S.reflect S.fold_reflect,
    p ⁻¹' S.upper, p ⁻¹' S.lower, fun k e => rfl, fun e => rfl, rfl, rfl,
    S.isOpen_upper.preimage hpc, S.isOpen_lower.preimage hpc, hcover, hr,
    fun k e he => he, fun k e he => he, hA, hB, ?_⟩
  -- the homotopy equivalence with the part over the intersection of the pieces
  let h₀ := pullbackHomotopyEquivOfDeformation (p₀ := p₀) (g := S.fold)
    (ι := S.incl) (W := S.upper ∩ S.lower) S.incl S.incl_mem S.fold_incl
    S.proj S.incl_proj S.proj_incl S.slide S.slide_zero S.slide_one S.proj_slide
  exact ⟨h₀.trans (Homeomorph.setCongr hAB.symm).toHomotopyEquiv, fun k y => rfl, fun y => rfl⟩

/-- **The split infinite cyclic covering of a symmetric splitting.**  Let `U` be path connected,
locally path connected and semilocally simply connected, with infinite cyclic first integral
homology, and let the middle `Y` be path connected.  Then there are:

* a quotient covering map `p : E → U` for an action of the integers, with `E` path connected, and
  a homeomorphism `r` of `E` that commutes with the action and covers the reflection;
* the parts `A` and `B` of `E` over the upper and the lower piece: open, path connected,
  invariant under the action, with `A ∪ B = E` and `r(A) = B`;
* a quotient covering map `q : EY → Y` for an action of the integers, with `EY` path connected,
  and a homotopy equivalence from `EY` to `A ∩ B` that commutes with the actions and covers the
  inclusion of `Y`. -/
theorem exists_split_covering [PathConnectedSpace U] [LocallyPathConnectedSpace U]
    (hU : SemilocallySimplyConnected U) [PathConnectedSpace Y]
    (l : ((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of U) ≃+ ℤ) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddAction ℤ E) (p : E → U),
      IsAddQuotientCoveringMap p ℤ ∧ PathConnectedSpace E ∧
      ∃ (r : E ≃ₜ E) (A B : Set E), (∀ (k : ℤ) (e : E), r (k +ᵥ e) = k +ᵥ r e) ∧
        (∀ e, p (r e) = S.reflect (p e)) ∧ A = p ⁻¹' S.upper ∧ B = p ⁻¹' S.lower ∧
        IsOpen A ∧ IsOpen B ∧ A ∪ B = univ ∧ r '' A = B ∧
        (∀ (k : ℤ) (e : E), e ∈ A → k +ᵥ e ∈ A) ∧ (∀ (k : ℤ) (e : E), e ∈ B → k +ᵥ e ∈ B) ∧
        IsPathConnected A ∧ IsPathConnected B ∧
        ∃ (EY : Type) (_ : TopologicalSpace EY) (_ : AddAction ℤ EY) (q : EY → Y),
          IsAddQuotientCoveringMap q ℤ ∧ PathConnectedSpace EY ∧
          ∃ h : ContinuousMap.HomotopyEquiv EY ↥(A ∩ B),
            (∀ (k : ℤ) (y : EY),
              ((h.toFun (k +ᵥ y) : ↥(A ∩ B)) : E) = k +ᵥ ((h.toFun y : ↥(A ∩ B)) : E)) ∧
            ∀ y : EY, p ((h.toFun y : ↥(A ∩ B)) : E) = S.incl (q y) := by
  obtain ⟨E₀, _, _, p₀, hp₀, hE₀⟩ := exists_isAddQuotientCoveringMap_int_of_homology hU l
  have hEY : PathConnectedSpace {z : Y × E₀ // S.incl z.1 = p₀ z.2} :=
    pathConnectedSpace_pullback_of_surjective_homology hp₀ S.incl
      (S.surjective_homology_incl ⟨l⟩)
  obtain ⟨E, tE, aE, p, hp, hE, r, A, B, hr, hpr, hAu, hBl, hA, hB, hAB, hrA, hAi, hBi, hAc,
    hBc, h, hh, hhp⟩ := S.exists_symmetric_cover hp₀
  refine ⟨E, tE, aE, p, hp, hE, r, A, B, hr, hpr, hAu, hBl, hA, hB, hAB, hrA, hAi, hBi, hAc,
    hBc, ?_⟩
  let := hp₀.pullbackAddAction S.incl
  exact ⟨{z : Y × E₀ // S.incl z.1 = p₀ z.2}, inferInstance, hp₀.pullbackAddAction S.incl,
    fun z => z.1.1, hp₀.pullback S.incl.continuous, hEY, h, hh, hhp⟩

end SymmetricSplitting
